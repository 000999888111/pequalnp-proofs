import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128094__k13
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
def b4:Nat:=18374724043691139626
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
   have cert:c4.g2 (p6 7 u).words 56 (p6 7 u).bin=true:=by
    change c4.g2 h5 56 7=true;decide +kernel
   exact c4.n2 cert ⟨b,u,by change b<=7; omega,by rfl,run⟩
 · have bound:=n1 (r:=1) (xs:=[11,27,31]) run (by decide +kernel)
   have two:d5 b4 1 [11,27,31]=2:=by decide +kernel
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
def B:gb:=⟨[],(N (N (f8 0x103 0x2b8c714 0 0 0 0 0 0) (f8 0x63 0x28e1868 0 0 0 0 0 0) (f8 0x93 0x334d268 0 0 0 0 0 0) (f8 0x123 0x1547184 0 0 0 0 0 0) (f8 0x243 0x151 0 0 0 0 0 0) (f8 0x53 0x73 0 0 0 0 0 0) (f8 0x163 0x1f6eb84 0 0 0 0 0 0) (L 0x141)) (N (f8 0x83 0x223 0 0 0 0 0 0) (f8 0x715544 0x18b 0 0 0 0 0 0) (f8 0xd 0x45 0 0 0 0 0 0) (f8 0x87 0x1d67144 0 0 0 0 0 0) (f8 0x1d658e0 0x1269cf0 0 0 0 0 0 0) (f8 0x338e794 0xa7 0 0 0 0 0 0) (f8 0x359678c 0x27974f0 0 0 0 0 0 0) (L 0xb)) (N (f8 0x203 0x36f9e68 0 0 0 0 0 0) (f8 0x23 0x1a1 0 0 0 0 0 0) (f8 0x283 0x213 0 0 0 0 0 0) (f8 0x35f5d64 0x1e69044 0 0 0 0 0 0) (f8 0x47 0x1869ef8 0 0 0 0 0 0) (f8 0x7 0xd1 0 0 0 0 0 0) (f8 0x27 0x2ba68f0 0 0 0 0 0 0) (L 0xa1)) (N (f8 0x43 0x61 0 0 0 0 0 0) (f8 0x143 0x41470c 0 0 0 0 0 0) (f8 0x303 0x2c3 0 0 0 0 0 0) (f8 0x1c3 0x1f6cba4 0 0 0 0 0 0) (f8 0xe3 0x1d65544 0 0 0 0 0 0) (f8 0x107 0x181 0 0 0 0 0 0) (f8 0x1a3 0x67 0 0 0 0 0 0) (L 0xf35544)) (N (f8 0x1f6cb24 0x91 0 0 0 0 0 0) (f8 0x1f6cb0c 0xf34704 0 0 0 0 0 0) (f8 0x1d65868 0x343 0 0 0 0 0 0) (f8 0x17 0x2b8f34c 0 0 0 0 0 0) (f8 0x10b 0x278cb04 0 0 0 0 0 0) (f8 0x278f34c 0xf35d64 0 0 0 0 0 0) (f8 0x383 0xd3 0 0 0 0 0 0) (L 0x147)) (N (f8 0xc3 0xb3 0 0 0 0 0 0) (f8 0xb0c714 0x1865d34 0 0 0 0 0 0) (f8 0x4b 0x2be7144 0 0 0 0 0 0) (f8 0x33 0x1b 0 0 0 0 0 0) (f8 0xa3 0x37f5d64 0 0 0 0 0 0) (f8 0x2b 0x1de7184 0 0 0 0 0 0) (f8 0xc7 0x10f 0 0 0 0 0 0) (L 0x35f5d34)) (N (f8 0x183 0x25 0 0 0 0 0 0) (f8 0x8b 0x1e698e0 0 0 0 0 0 0) (f8 0x3145514 0x330cb24 0 0 0 0 0 0) (f8 0x403 0x35 0 0 0 0 0 0) (f8 0x2ba68e0 0xf 0 0 0 0 0 0) (f8 0x187 0x1f6cb44 0 0 0 0 0 0) (f8 0x1df7594 0x20b 0 0 0 0 0 0) (L 0x121)) (N (f8 0x19 0x31 0 0 0 0 0 0) (f8 0x2ef9e68 0x2795544 0 0 0 0 0 0) (f8 0x13 0x51 0 0 0 0 0 0) (f8 0x113 0x59 0 0 0 0 0 0) (f8 0x1e69864 0x39 0 0 0 0 0 0) (f8 0x174d268 0x1f6cb84 0 0 0 0 0 0) (L 0x278eba4) (L 0x2b87144)))⟩
def E:T8:=(N (N (N (f8 0xffff0000ffff 0xf0f0fff0f0f0fcf0 0 0 0 0 0 0) (f8 0xffff0000ff000000 0xffffffff0000f000 0 0 0 0 0 0) (L 0xffaaffaa00000000) (L 0xff00ffaaff00ffaa) (L 0xff00ff) (L 0xfafafafa00000000) (L 0xeeee0000eeee) (L 0xf0f0f0f0f000f00)) (N (f8 0xffffff00ffffff 0xfcf0fcf0cc00cc00 0 0 0 0 0 0) (f8 0xffffccc0ffffccc0 0xffffffff0c0c0c0c 0 0 0 0 0 0) (L 0xc0ccccc0c0ccccc) (L 0xfffffff0f0f0f0f0) (L 0xcccccccccccc) (L 0xff550000ff550000) (L 0xff0000000000) (L 0x1115333f1115333f)) (N (f8 0xfffffffff0f0f0f0 0xff00ff005500ff00 0 0 0 0 0 0) (f8 0xcccc0000cccc0000 0xffffffffaaaaffff 0 0 0 0 0 0) (L 0xff33ff33ff33ff33) (L 0xff00ff00) (L 0xff77ff00ff77ff) (L 0xfff0ccc0fff0ccc0) (L 0xffcc0000ffcc) (L 0x5550fff05550fff0)) (N (f8 0xffffcccccccccccc 0xff55ffff5555ffff 0 0 0 0 0 0) (L 0xfafaaaaafafaaaaa) (L 0xfff0fff0fff0fff) (L 0xff00ff00000000) (L 0x1111333311113333) (L 0xffff0f0f00000f0f) (L 0xf000f030f030f) (L 0xa0a0a0a000000000)) (N (f8 0xffff0f0fffff 0xffcc0000ffcc0000 0 0 0 0 0 0) (L 0xffffffffcc00cc00) (L 0xf0fffffff0ffffff) (L 0xaaaaffff0000ffff) (L 0x55555555ffffffff) (L 0xfffffff0fffffff0) (L 0x5fffff005fffff) (L 0xaaaaaaaa0a0aaaaa)) (N (f8 0xeeaaeeaaeeaaeeaa 0xffff0000ffff0f0f 0 0 0 0 0 0) (L 0x3f3f3f3f3f3f3f3f) (L 0xffffffff0000f0f0) (L 0xfcccccccfccccccc) (L 0xaaaa8888aaaa8888) (L 0xfffffffff0f00000) (L 0xff00ff00ffffff) (L 0xc0c0ffc0c0c0ffc0)) (N (f8 0xffffffffff00ff00 0xffff8800ffff8800 0 0 0 0 0 0) (L 0xffffffffaaaaaaaa) (L 0xaa22aa22aa22aa) (L 0xff00ffccff00ffcc) (L 0xccccccccffffffff) (L 0x3f3f3f3f) (L 0xffffff0000ffff) (L 0xccffccccccffcccc)) (N (f8 0xa0a0a0a0a0a0a0a0 0xffffff003300ff00 0 0 0 0 0 0) (L 0xcccccccc00000000) (L 0x8800880088008800) (L 0xffff0f0fffff0f0f) (L 0xf0a0a0a0f0a0a0a0) (L 0x33330000ffff) (L 0x505ffff0505ffff) (L 0xf000f00000000000))) (N (N (f8 0xffff000000000000 0xf0f0ffff0000ffff 0 0 0 0 0 0) (f8 0xffffffff0f0f0f0f 0xffffffff0000fafa 0 0 0 0 0 0) (L 0xffaaffaaffaaffaa) (L 0xffc0ffc0ffc0ffc0) (L 0xffffff) (L 0xfafafafaf0f0f0f0) (L 0xf0000000f000) (L 0xf0f0f0f0f0fffff)) (N (f8 0xfffff0f0f0f0f0f0 0xfcfcf0f0f0f0f0f0 0 0 0 0 0 0) (f8 0xffffffff0000aaaa 0xffffffff0f000f00 0 0 0 0 0 0) (L 0xf0f0f0f00000000) (L 0xffffffff00000f0f) (L 0xffff0000ff00) (L 0xffaa000000000000) (L 0xff000000cc00) (L 0x115533ff115533ff)) (N (f8 0xffffffff 0xff00ff005f005f00 0 0 0 0 0 0) (f8 0xffffcc00cc00cc00 0xffffffffcccc0000 0 0 0 0 0 0) (L 0xffaaff00ffaaff00) (L 0xff0000ffff) (L 0xffffff33ffffff) (L 0xfff0fff000000000) (L 0xfff00000ff00) (L 0x555555555555ffff)) (N (f8 0xffffff00ffffff00 0xff55ffffff55ffff 0 0 0 0 0 0) (L 0xff00aa00ff00aa00) (L 0x3300ff003300ff00) (L 0xa0a0a0a0a0a0a0a) (L 0x11ff33ff11ff33ff) (L 0xffff555555555555) (L 0xf000f333f333f) (L 0xaa00aa0088008800)) (N (f8 0x333f333f333f333f 0xfff00000ff000000 0 0 0 0 0 0) (L 0xffffffffccc0ccc0) (L 0xfaf0faf0faf0faf0) (L 0xcc00ccc0cc00ccc0) (L 0x5f005f005f005f00) (L 0xffffffff0000aa00) (L 0xaa00aa22aa22aa) (L 0xaaaaaaaa88888888)) (N (f8 0xf0fffff0f0fffff 0xffff00ffffff33ff 0 0 0 0 0 0) (L 0xaaaa000000000000) (L 0xaaaaaaaa) (L 0xff0000000f000000) (L 0xaaaaaaaaa0a0a0a0) (L 0xfffffffffff0fff0) (L 0xff00ff0fff0fff) (L 0xc0c0ffffc0c0ffff)) (N (f8 0xffffffff0000ff00 0xffffaaaa0a0aaaaa 0 0 0 0 0 0) (L 0xaaaaaaaaaaaa) (L 0xaaaaaa00aaaaaa) (L 0xff0fff0f0f0f0f0f) (L 0xccccffccccccffcc) (L 0x5555ffff) (L 0x20a22aa020a22aa) (L 0xccffffffccffffff)) (N (f8 0xfcf0fcf0fcf0fcf0 0xffffff00cccccc00 0 0 0 0 0 0) (L 0xe0e0e0e0e0e0e0e0) (L 0xaaaaaa00aaaaaa00) (L 0xffffaa00ffffaa00) (L 0xf0f0000000000000) (L 0x333f0f0f333f) (L 0x505ffff0f0fffff) (L 0xf000fffff000ffff))) (N (N (f8 0xff000000ff000000 0xf0fff0fff3fff3ff 0 0 0 0 0 0) (f8 0xf0f0f0f000000000 0xffffffff0000fcfc 0 0 0 0 0 0) (L 0xffffaaaa00000000) (L 0xffcccccccccccccc) (L 0x33333333) (L 0xfc00cc00fc00cc00) (L 0xf0ff0000f0ff) (L 0xf0f0f0f3f3f3f3f)) (N (f8 0xfff0fff0fff0fff0 0xfcfcfcfc00000000 0 0 0 0 0 0) (f8 0x333f0000333f 0xffffffff0f0f0000 0 0 0 0 0 0) (L 0x4444cccc4444cccc) (L 0xffffffff000033ff) (L 0xffff000fffff) (L 0xffaaaaaa00000000) (L 0xff003300ff00) (L 0x11ff11ff33ff33ff)) (N (f8 0xaaaa0000aaaa0000 0xff00ff00cc000000 0 0 0 0 0 0) (f8 0xffffff0000000000 0xffffffffccccffff 0 0 0 0 0 0) (L 0xfff0f0f0f0f0f0f0) (L 0xf0000000f00) (L 0x303333303033333) (L 0xffff00000f0f0000) (L 0xffff0000aaaa) (L 0x555555555f5f5f5f)) (N (f8 0xf0f0c0c0f0f0c0c0 0xffa00000ffa00000 0 0 0 0 0 0) (L 0xffff) (L 0xaaa0aaa0aaa0aaa0) (L 0xf0f000f0f0f000f) (L 0x1f1f3f3f1f1f3f3f) (L 0xffff8888ffff8888) (L 0xf333f000f333f) (L 0xaa00aaaa0000aaaa)) (N (f8 0xaa00aa00aa00aa00 0xfff0fff0ccc0ccc0 0 0 0 0 0 0) (L 0xcc000000cc00) (L 0xff55ff55ff55ff55) (L 0xcc80cc80cc80cc80) (L 0x77ff77ff77ff77ff) (L 0xffffffff0000fff0) (L 0xaa22aa00aa22aa) (L 0xaaaaaaaaaaaa0000)) (N (f8 0x5555ffff5555ffff 0xffff030fffff030f 0 0 0 0 0 0) (L 0xeeeeeeeeeeeeeeee) (L 0xff000000ff) (L 0xff000000ffff0000) (L 0xaaaaaaaaaa00aa00) (L 0xaaaa) (L 0xff00ff33ffffff) (L 0xcc00cc000000cc00)) (N (f8 0xaaaaaaaa00000000 0xffffaaaaffff0000 0 0 0 0 0 0) (L 0xffff00000000) (L 0x30f030f030f030f) (L 0xffaaaaaaaaaaaaaa) (L 0xdd55dd55dd55dd55) (L 0x5f5f5f5f) (L 0x2aa22aa02aa22aa) (L 0xececccccececcccc)) (N (f8 0xff00ff000f000f00 0xffffff00ffff0c00 0 0 0 0 0 0) (L 0xeaeaeaeaeaeaeaea) (L 0xaaaaffffaaaaffff) (L 0xffffaaaafafaaaaa) (L 0xf0f0ccc0f0f0ccc0) (L 0x3f0000003f00) (L 0xccccccc0ccccccc) (L 0xf0f08080f0f08080))) (N (N (f8 0xffffffff0000ffff 0xf5f55555f5f55555 0 0 0 0 0 0) (f8 0xa0aaaaa0a0aaaaa 0xffffffff0000ffaa 0 0 0 0 0 0) (L 0xffffaaaaffffaaaa) (L 0xfff0ff00fff0ff00) (L 0x333f333f) (L 0xfcfc0000fcfc0000) (L 0xfaf00000faf0) (L 0xf0f0f0fffffffff)) (N (f8 0xff00ff00ff00ff 0xfcfcfcfccccccccc 0 0 0 0 0 0) (f8 0x8888888888888888 0xffffffff0f0fffff 0 0 0 0 0 0) (L 0x5500ff005500ff00) (L 0xffffffff55555555) (L 0xffff33ffffff) (L 0xffaaaaaaffaaaaaa) (L 0xff330000ff33) (L 0x22aaaaaa22aaaaaa)) (N (f8 0xffff0000f0f00000 0xff00ff00ff00cc00 0 0 0 0 0 0) (f8 0xff00fff0ff00fff0 0xffffffffffffcccc 0 0 0 0 0 0) (L 0xffffffff00ffffff) (L 0xcccc0c0ccccc) (L 0x303ffff0303ffff) (L 0xffff0000a0a00000) (L 0xffff0000cccc) (L 0x555577ff555577ff)) (N (f8 0xeeeaeeeaeeeaeeea 0xffaa0000ff000000 0 0 0 0 0 0) (L 0xf0f0f0f0f0f) (L 0xcc00cccccc00cccc) (L 0xfffffff0fffffff) (L 0x22aa000022aa0000) (L 0xffffaaaa0000aaaa) (L 0xfffff00ffffff) (L 0xaa00ff00aa00ff00)) (N (f8 0xff00ffffff00ffff 0xfff0fffffff0ffff 0 0 0 0 0 0) (L 0xfffff000fffff) (L 0xffa0ffa0ffa0ffa0) (L 0xeecccccceecccccc) (L 0xa2aaa2aaa2aaa2aa) (L 0xffffffff0055ffff) (L 0xaaffaa00aaffaa) (L 0xaaaaeeaaaaaaeeaa)) (N (f8 0xffffcc00ffffcc00 0xffff03ffffff03ff 0 0 0 0 0 0) (L 0xfafafafafafafafa) (L 0x333333333333) (L 0xff000f000f000f00) (L 0xc0c0c0c0f0f0f0f0) (L 0xff00) (L 0xff33ff00ffffff) (L 0xcc00cc000c000c00)) (N (f8 0xffffffffffff 0xffffccc0f0f0ccc0 0 0 0 0 0 0) (L 0xc0c0c0c0c0c0c0c) (L 0x3ff03ff03ff03ff) (L 0xffccffcccccccccc) (L 0xe0e0c0c0e0e0c0c0) (L 0xffffcccc) (L 0x300ff000300ff00) (L 0xee00ee00cc00cc00)) (N (f8 0xfff00000fff00000 0xffffff00ffff0f00 0 0 0 0 0 0) (L 0xee00ee00ee00ee00) (L 0xcc00ff00cc00ff00) (L 0xffffc0c0f0f0c0c0) (L 0xf0ff0000f0ff0000) (L 0x55550000ffff) (L 0xe0a2e2a0e0a2e2a) (L 0xf0f0f0f00000f0f0))) (N (N (f8 0xcc00cc00cc00cc00 0xfafa0000f0f00000 0 0 0 0 0 0) (f8 0xfffff0f0fffff0f0 0xffffffff0000ffcc 0 0 0 0 0 0) (L 0xffffc0c0ffffc0c0) (L 0xffff0000cc000000) (L 0xf0f0f0f0) (L 0xfcfccccccccccccc) (L 0xfafa0000fafa) (L 0xf0f7f7f0f0f7f7f)) (N (f8 0xff00ff0000000000 0xfefeccccfefecccc 0 0 0 0 0 0) (f8 0xff00cc00cc00cc00 0xffffffff0fff0fff 0 0 0 0 0 0) (L 0xaa000000aa000000) (L 0xffffffff5555ffff) (L 0x55ffff0055ffff) (L 0xffaaffaaff00ff00) (L 0xff550000ff55) (L 0x333333ff33ff33ff)) (N (f8 0x33ff33ff33ff33ff 0xff00ffaa0000aaaa 0 0 0 0 0 0) (L 0xffaa0000ffaa0000) (L 0xfffffffff0f0ffff) (L 0xf0f0f0f0f0f0) (L 0x3ff33ff03ff33ff) (L 0xffff0000ffffffff) (L 0xffff3333ffff) (L 0x5555ffff5f5fffff)) (N (f8 0xf0f0f0f 0xffaaffaa0000ffaa 0 0 0 0 0 0) (L 0xaa000000aa00) (L 0xcccccc00cccccc00) (L 0x3f3f00003f3f0000) (L 0x3333000033330000) (L 0xffffcc0000000000) (L 0x33ffff0033ffff) (L 0xaa00ffff0000ffff)) (N (f8 0xff00cc00ff00cc00 0xffff00000000ffff 0 0 0 0 0 0) (L 0xff33ff00ff33ff) (L 0xffccccccffcccccc) (L 0xeeee0000eeee0000) (L 0xaa00aa0000000000) (L 0xffffffffa0a0a0a0) (L 0xaaffff00aaffff) (L 0xaaaaffaaaaaaffaa)) (N (f8 0xfff0fff0f0f0f0f0 0xffff0c000c000c00 0 0 0 0 0 0) (L 0xfcfcfcfcfcfcfcfc) (L 0x33ff33ff33ff) (L 0xff000f00ff000f00) (L 0xcc000000cc000000) (L 0xa0a0a0a) (L 0xff3fff00ff3fff) (L 0xcccc000000000000)) (N (f8 0x222a222a222a222a 0xffffcccceeeecccc 0 0 0 0 0 0) (L 0x3333ffff3333ffff) (L 0xa0a2a2a0a0a2a2a) (L 0xfff0fff0fcf0fcf0) (L 0xee00cc00ee00cc00) (L 0xff333333ff) (L 0x30f030f33ff33ff) (L 0xeeaacc00eeaacc00)) (N (f8 0xffffffffffff0000 0xffffffff00003333 0 0 0 0 0 0) (L 0xf0a0f0a0f0a0f0a0) (L 0xf000ff00f000ff00) (L 0xffffcccc0000cccc) (L 0xfaaaaaaafaaaaaaa) (L 0x555555555555) (L 0xe0aeeea0e0aeeea) (L 0xf0f0f0f0c0c0c0c0))) (N (N (f8 0xf0f0f0f0f0f0f0f 0xfafaaaaaaaaaaaaa 0 0 0 0 0 0) (f8 0x33ff000033ff 0xffffffff00f0f0f0 0 0 0 0 0 0) (L 0xffffff000000ff00) (L 0xffff0000fff00000) (L 0xff000033ff) (L 0xff000000cc000000) (L 0xfc000000fc00) (L 0xfff00000fff0000)) (N (f8 0xffffccccffffcccc 0xff00c000ff00c000 0 0 0 0 0 0) (f8 0xffffff00ff00ff00 0xffffffff5f5f5f5f 0 0 0 0 0 0) (L 0xccccffffccccffff) (L 0xffffffffff000000) (L 0xf0fff000f0fff0) (L 0xffccff00ffccff00) (L 0xffa00000ffa0) (L 0x33ff33ff00000000)) (N (f8 0xf0f0fff0f0f0fff0 0xff00ffcc0000cccc 0 0 0 0 0 0) (L 0xf0f00000f0f0) (L 0xf0f00000f0f) (L 0xf000f0f0f0f0f) (L 0xa000a000a000a00) (L 0xffff000fffff000f) (L 0xffff333fffff) (L 0x55ff55ff77ff77ff)) (N (f8 0x22aa22aa22aa22aa 0xffaaffff0000ffff 0 0 0 0 0 0) (L 0xff00000000000000) (L 0xf0000000f0000000) (L 0x55ff55ff55ff55ff) (L 0x3333333300000000) (L 0xffffcc00fcf0cc00) (L 0x33ffff00ffffff) (L 0xaaaa0000a0a00000)) (N (f8 0xfcfcccccfcfccccc 0xffff00000c0c0000 0 0 0 0 0 0) (L 0xff33ff33ff33ff) (L 0xffff0000aaaa0000) (L 0xf0f0f0f0ffffffff) (L 0xaa00aaaaaa00aaaa) (L 0xffffffffaa00aa00) (L 0xf000f0f0f0f0f0) (L 0xaaaaffff00000000)) (N (f8 0xffffaaaaaaaaaaaa 0xffff333333333333 0 0 0 0 0 0) (L 0xffccffccffccffcc) (L 0x3f3f00003f3f) (L 0xff008800ff008800) (L 0xcc888888cc888888) (L 0xf0fffff) (L 0xffff0000ffff00) (L 0xcccccc00cc00cc00)) (N (f8 0xff00ffff0000ffff 0xffffccccffff0000 0 0 0 0 0 0) (L 0xaaaaaaaa0000aaaa) (L 0xc000c000c000c00) (L 0xfff0fff0ff00ff00) (L 0xeeaaaaaaeeaaaaaa) (L 0xf0f0000ffff) (L 0x30f33ff030f33ff) (L 0xeeeaccc0eeeaccc0)) (N (f8 0xfff00000fff0 0xffffffff00003f3f 0 0 0 0 0 0) (L 0xf0f0a0a0f0f0a0a0) (L 0xf0fff0fff0fff0ff) (L 0xffffff00ffff0000) (L 0xfaf0faf0f0f0f0f0) (L 0x77ff000077ff) (L 0xf000f000c000c00) (L 0xf0f0f0f0f0f00000))) (N (N (f8 0xff000000ff00 0xfc00fc00cc00cc00 0 0 0 0 0 0) (f8 0xff00ff33ff33ff 0xffffffff0a0a0a0a 0 0 0 0 0 0) (L 0xffffffff0000cccc) (L 0xffff0f00ffff0f00) (L 0x33ff030f33ff) (L 0xff00ff00cc00ff00) (L 0xfcf00000fcf0) (L 0x1100ff001100ff00)) (N (f8 0x3333333333333333 0xff00cc00ff000000 0 0 0 0 0 0) (f8 0xff00ff000000ff00 0xffffffff88888888 0 0 0 0 0 0) (L 0xf0f0fcf0f0f0fcf0) (L 0xf0f0000) (L 0xff00ffffffffff) (L 0xffccffcc00000000) (L 0xffaa0000ffaa) (L 0x33ffffff33ffffff)) (N (f8 0xff00ff00cc00cc00 0xff00ffff00000000 0 0 0 0 0 0) (L 0xffff00ffffff) (L 0x333300003333) (L 0xf0f0f000f0f0f) (L 0xaaaaaaa0aaaaaaa) (L 0xffff00aaffff00aa) (L 0xffff5555ffff) (L 0x5f5fffff5f5fffff)) (N (f8 0xaaaa0000aaaa 0xffc00000ffc00000 0 0 0 0 0 0) (L 0xfff0f0f0fff0f0f0) (L 0xf0f000f0f0f000f0) (L 0x55ffffff55ffffff) (L 0x333333ff333333ff) (L 0xffffff00ffffcc00) (L 0x3fffff003fffff) (L 0xaaaa8800aaaa8800)) (N (f8 0xffff00ffffff00ff 0xffff00000f000000 0 0 0 0 0 0) (L 0xf0f00000f0f0000) (L 0xffff0f0f0f0f0f0f) (L 0xf3fff3fff3fff3ff) (L 0xaa00ffffaa00ffff) (L 0xffffffffc0c0c0c0) (L 0xf0f0f000f0f0f0) (L 0xaaffffffaaffffff)) (N (f8 0xf000f000f000f00 0xffff33ff33ff33ff 0 0 0 0 0 0) (L 0xfff0fff0f0f0fff0) (L 0xf000f000f000f) (L 0xff00ff00aa00aa00) (L 0xccccccc0ccccccc0) (L 0xfff0fff) (L 0xffffff00000000) (L 0xcccccccccc00cccc)) (N (f8 0xffff0000 0xfffff000fffff000 0 0 0 0 0 0) (L 0xcc88cc88cc88cc88) (L 0xf0000000f000000) (L 0xffff0000ccc00000) (L 0xeeeecccccccccccc) (L 0xfff00000fff) (L 0x3ff03ff33ff33ff) (L 0xeeeeaaaaaaaaaaaa)) (N (f8 0xc0c0c0c0c0c0c0c0 0xffffffff0000cc00 0 0 0 0 0 0) (L 0xfafaf0f0f0f0f0f0) (L 0xff00f000ff00f000) (L 0xffffffff00ff00ff) (L 0xfafa0000fafa0000) (L 0xaaa00000aaa0) (L 0xf00ffff0f00ffff) (L 0xf0f0f0f0f0f0c0c0))) (N (N (f8 0xccc0ccc0ccc0ccc0 0xfcf0cc00fcf0cc00 0 0 0 0 0 0) (f8 0xf0f0fffff0f0ffff 0xffffffff0a0aaaaa 0 0 0 0 0 0) (L 0xff000000ff0000) (L 0xffff33ffffff33ff) (L 0x3f3f0f0f3f3f) (L 0xff00ff00f000f000) (L 0xfcfc0000fcfc) (L 0x1111ffff1111ffff)) (N (f8 0x5555555555555555 0xff00ff000f00ff00 0 0 0 0 0 0) (f8 0xffffcccc00000000 0xffffffffaaaa0000 0 0 0 0 0 0) (L 0xff00ff00ff000000) (L 0x33ff33ff) (L 0xff0fff00ff0fff) (L 0xffccffccff00ff00) (L 0xffc00000ffc0) (L 0x44cccccc44cccccc)) (N (f8 0xf0f00000f0f00000 0xff00ffffff00ff00 0 0 0 0 0 0) (L 0xf000f000f000f000) (L 0xcc00cc00cc00cc) (L 0xcccccc00cccccc) (L 0xf00ff000f00ff00) (L 0xffff00ccffff00cc) (L 0xffff5f5fffff) (L 0xa0a00000a0a00000)) (N (f8 0xeeeecccceeeecccc 0xffcc0000ff000000 0 0 0 0 0 0) (L 0xfffff0f000000000) (L 0xf0f0faf0f0f0faf0) (L 0x5f5f5f5f5f5f5f5f) (L 0x3f003f003f003f00) (L 0xfffffff0f0f0fff0) (L 0x55ffff00ffffff) (L 0xaaaaaaaa0a0a0a0a)) (N (f8 0xffffffffcccccccc 0xffff0000cccc0000 0 0 0 0 0 0) (L 0x2a2a2a2a2a2a2a2a) (L 0xffff5555ffff5555) (L 0xfa00fa00fa00fa00) (L 0xaaaa22aaaaaa22aa) (L 0xfffffffff000f000) (L 0xff0000ffff0000) (L 0xafafafaf0f0f0f0f)) (N (f8 0xf0f3f3f0f0f3f3f 0xffff5555f5f55555 0 0 0 0 0 0) (L 0xffffccccfcfccccc) (L 0xaa00aa00aa00aa) (L 0xff00ff00ffffffff) (L 0xcccccccc0000cccc) (L 0x3333ffff) (L 0xffffff0000ff00) (L 0xccccffff0000ffff)) (N (f8 0xcccc0000cccc 0xfffff0f0ffff0000 0 0 0 0 0 0) (L 0xcccc8888cccc8888) (L 0x33ff000033ff0000) (L 0xffff00ff00000000) (L 0xeeeeeeee00000000) (L 0x22aa000022aa) (L 0x50505050f0f0f0f) (L 0xeeeeeeeecccccccc)) (N (f8 0xaaaa0a0aaaaa 0xffffffff0000eeee 0 0 0 0 0 0) (L 0xfc00fc00fc00fc00) (L 0xff00ff000c000c00) (L 0xffffffffff00ffff) (L 0xfafaeaeafafaeaea) (L 0xee000000ee00) (L 0xf0f0f000f0f0f00) (L 0xf0f0fff0f0f0f0f0))))
def p8u4d0:=d3 E 12 1 9 (L 0x1fc)
def p8u4d1:=d3 E 11 11 14 (q [0x4fc1ff,0x25fb93ec3fb0ded9,0xfb66ecddb7fae1f3])
def p8u4d2:=d3 E 10 56 25 (N (q [0x3c01,0xf51e00da8f033d47,0x819aa3c06e504083,0xcc3043e68025f240,0x12792000fc90006e,0x48019f2400cd9200,0x3749003fc40001fa]) (q [0x3012,0x5d1800ee8c006740,0x19fa08066d86037,0x6c604bb43024da18,0x1ed0c00d686033b,0x430199a080f75860,0x7facf04bd47824ea]) (q [0x7,0xfd82097e81049f42,0x27b0407bd82095,0xe81048f40003fa0c,0xcdd8013fecc049f,0x46003fa3001bd040,0x62ee7033766025ba]) (q [0x347d8004fec3049f,0x6006efb0012fd040,0x9ec0011f618037b]) Z Z Z Z)
def p8u4d3:=d3 E 9 90 35 (N (q [0x4041e4182,0xdc8004007f908,0x800272400101ee4,0x1820066c8009c10f,0x90408018b29c1003,0x3641020033483040,0x6e9040801ee20c1,0x3fc40000013e80,0x3fd0000003f9]) (q [0xf01fd4201,0xe009a8f00407b506,0x7819aa002703fd4,0x101e062aa703c0cd,0x5040780cca0c0f01,0xb94780c09724f018,0x1e48008068f2001,0x27e41820093c80,0x403779040800272]) (q [0xc06006b4000,0xc03f684018012d0c,0x80f5a0c0603334,0x4e03768603001e,0xc84030189a9c0603,0x334001e1a3a8003c,0x9f50607824ea000,0xf0ddd4101e009a80,0x100f7506078036a]) (q [0xc0dd74101,0x8008e800100c5d4e,0x60033a000903374,0x2018008e89030019,0xd0001819ba000009,0xff4001800fe40018,0x346d0003013da0c0,0x6049b4000c1bb682,0x18012d000200cda]) (q [0x2004f4000,0x23e8000c01bd00,0x825f9000001ff4,0x4e066e83030125,0xd0013824fa0c0c00,0x674004e00de80000,0x9fd180080f3a000,0x9006f400181a2e80,0x3007dd4e06024ba]) (q [0x24127,0xd000006efa000400,0x4f4000203de83004,0x123d0003824fa000,0xd1f400021b9e81,0x1c123d001a0027a]) Z Z)
def p8u4d4:=d3 E 8 7 41 (q [0x60301800,0xc6409c06006b301e,0x30024900403c066,0x480000004fe40000,0x11f20000000ff9])
def p9u3d0:=d3 E 12 1 9 (L 0x1fb)
def p9u3d1:=d3 E 11 29 16 (N (q [0x27fb17fb0bfb47fb,0x25fa24fa03fa037a,0x19fa19ba0dfa0dda,0x1ffa1fea21fa21f2]) (q [0x5fb,0x4fb7bfb1bfb63fb,0x87fb23fb51fb67fb,0x7fb35fb31fb1dfb]) Z Z Z Z Z Z)
def p9u3d2:=d3 E 10 253 28 (N (N (q [0x1e821f206821f218,0x821f221821f20882,0x1f214021f266021f,0x201821f20d021f20,0xc021f207021f2540,0x21f205821f202821,0xf251821f20800df1]) (q [0x3ffa00825f906,0x8037a188037a2180,0x37a088037a140037,0xa198037a008e77a0,0x20037a020027a058,0x37a028037a11803,0x7a0080f7a120037a]) Z Z Z Z Z Z) (N (q [0x7a3bea0581fea11,0x81fea4881fea0780,0xde901020fa19821f,0x200199fa01821fa0,0x9821f200151fa118,0x21f200147fa08003,0xf901021f201020f2]) (q [0x1803fa018037a0d,0x3fa0d0037a0c00,0x37a070037a098037,0xa05803fa02803fa1,0x1803fa0080ffa000,0xffa12003fa00049,0xfa000adfa0011dfa]) Z Z Z Z Z Z) (N (q [0x123fa07803f907,0x819f90101fea0101,0xeea1e81fea0681fe,0xa1881fea2181fea0,0x881fea1981fea07a,0x3dea0181fea0d01f,0xea0c01fea0981fea]) (q [0x98824fa09154fa01,0x3fa010037a0100,0x2fa010027a1e8037,0xa06803fa18803fa0,0x8803fa19803fa000,0xe7fa02003fa00009,0xfa02002fa00008fa]) Z Z Z Z Z Z) (N (q [0x180dda0d00dda07,0xdda0980dda7c80,0xdda0280dda1180dd,0xa0305fda0000df90,0x101efa1401fea002,0x3dfa0181ffa0701f,0xea0023bfa0281fea]) (q [0x155fa01824fa0d,0x24fa0c024fa0702,0x4fa09824fa0906ef,0xa0006efaaa824fa0,0x5824fa02824fa118,0x24fa091a2fa78024,0xfa0920afa73024fa]) Z Z Z Z Z Z) (N (q [0xc00dda001f3fa05,0x80dda0005ffa0302,0x5f903003f903019f,0x90100dda0100cda1,0xe80dda0680dda188,0xdda1400dda1980d,0xda03115da2100dda]) (q [0x6824fa18824fa21,0x824fa08824fa1402,0x4fa19824fa01825f,0xa09825fa0006ffa0,0x2abfa02825fa001,0xa3fa001e1fa0020b,0xfa001cdfa00263fa]) Z Z Z Z Z Z) (N (q [0x61b3ba7f819ba0c,0x19ba07019ba0981,0x9ba06111ba13819b,0xa5f019ba06131ba0,0x6161ba0100cfa218,0xdda0880dda00115,0xfa00085fa0180dfa]) (q [0x18277b00041eb00,0x57fa00079fb0580,0x7bb00011eb0015ff,0xa0100afb0180bbb0,0x700beb00059fb000,0x2bfa01847bb001bd,0xfa01024fa1e824fa]) Z Z Z Z Z Z) (N (q [0x13819fa0004ffa05,0x819ba02819ba1181,0x9ba0017dfa00131f,0xa00161fa06003f90,0x1019ba01018ba1e8,0x19ba21819ba08819,0xba14019ba19819ba]) (q [0x389fa00029fb00,0x3bfa0002ffb0002,0xfbb00207fa00243f,0xa01006fb01813fa0,0x13fa00157fa000,0x4deb00055fa0004b,0xbb00037db0012ffa]) Z Z Z Z Z Z) (N (q [0x8ad7a470037a00,0x83f7a00003f90101,0x8fa06819ba18819b,0xa14019fa001b3fa0,0x1fffa01819fa018,0x19ba0d019ba07019,0xfa09819fa00111fa]) (q [0x15db0003,0x3eb00069fa05004d,0xb0c804eb17004f30,0x1068fa00068fa000,0xb7fa0005bdb0021f,0xfa00083fb00203fa]) Z Z Z Z Z Z))
def p9u3d3:=d3 E 9 404 37 (N (N (q [0xa800,0xc10b900078087c82,0xc03043640004021e,0x20201410790180a0,0x86c83805043c4001,0x6021f20000133f90,0x200afc40149043,0xe54601821b202040,0x67880084087c40c,0x1001be2000805ff1]) (q [0x2700,0x80c5d1393e066680,0x9f033344e098193,0xa004f00cdd002b00,0x66e8015703374000,0x3068f90005006ed0,0x1dee80006027,0xf2001300dca00000,0xeddd00078037682c,0x301b34000400dca]) (q [0xe01,0x401b50005800de80,0x15007f206118033,0xa0037801fc810020,0x39e8000401df4060,0x80f3a0005801ed0,0x403be8003201d,0xf40000064fa0000c,0x7dd0002603de800,0x1601fb4000002dda]) (q [0x85c6d00004563a80,0x25f5e40005068d,0xa0006434750005c1,0xa3c80002355b4000,0x1212ea0000872790,0x681bbe800340dc,0xf4001a1aada000d1,0x97500068393c800,0x35bb40000351fa]) Z Z Z Z) (N (q [0xa00,0x810690c804083880,0x15a009e40016821d,0x20010410f9000280,0x87c80010077e2000,0xb821f20005c10d90,0x1006083c80026043,0xc40000409f200040,0x2af88004a086c800,0x1b043a40066151f2]) (q [0x2c,0x1fc800180ffe40,0x12aff20004819f,0x90002401fc800000,0x4fe4000a03334000,0xc819aa0a0080c4d0,0xc804062a8b802031,0x64000a019ba00098,0xcd5000360666800,0x20033544e7c018ba]) (q [0x1,0x1a7d0000003fe81,0x1a004f4000080f7,0xa0009801b50004a0,0xce8001b006b4001,0x36a000f001bd0,0x580600ce80008007,0xd4000007dfa002bc,0x1fc8100a009e800,0x4015f406028033a]) (q [0x5ced00000567a800,0x357b400000e5f2]) Z Z Z Z) (N (q [0x4,0x9fc81826085c80,0x20043c400540077,0xa000001ffc818460,0x86c80000527f4005,0x1807ba0033001fc8,0x8083e400a3007,0xf2000800ff900000,0x2bfc800140874800,0x19043c400002b5f2]) (q [0xcbedd000009e7e80,0x32637400002b1f,0xa0000cb0dd00000a,0xbfe8080c005f2006,0xc803f9003fc01fc8,0x201800be40004031,0xf20044003f90009c,0x1fc8001803fe400,0xbe007f2004c003f9]) (q [0x43,0xc01fc8008200de80,0x1407f2000a0037,0xa000041dfc802420,0xfe41002004f4000,0x10027a04004377c8,0x8013e80004008,0xf40000004fa00010,0x377c81006009e800,0x400df408018027a]) Z Z Z Z Z) (N (q [0xb,0x40fe50008207fa80,0x1403fd4040181ee,0xa0003c2af4818260,0x7da8002b03fd2001,0xe01fea0b00c0fd50,0x184607eaa440303f,0x54040780ce91103c,0x6e48181e037a460,0xf01b92160780dc9]) (q [0xa,0xc0cfc80006066e80,0x273e1f40013804f,0xa0000003fd0004e4,0xff68000027fb4001,0x3807ba0009c13bd0,0x4e03fe4000001f,0xf2001e019ba00020,0xcd50100a062e838,0x5033540016019ba]) (q [0x1,0x4377d01846092e80,0xeb049f40096024d,0xa0002801ed000140,0xd680019006d4140,0x1002da00000047d0,0x106800be42802004,0xb432010026a2e008,0x13900008009e800,0x2d007b4000006dfa]) Z Z Z Z Z) (N (q [0x301,0x40fd50005807fa80,0x9100f7404078027,0x9000100f7c8281e0,0xfa40091007f2000,0x780ff90203c0c7c8,0x181e066e4002703f,0xf2000002bf900028,0xfe50500407b28b8,0x203dc40117004ea]) (q [0xc01fc8003400fe40,0xb007f20002803f,0x90008c01fc800020,0x3fe40024007f2001,0x68199a001040cdd0,0x2e066e8000c40f,0xf2000004ffa0200c,0xc5d0004e066e800,0xc25ff206098193a]) (q [0x12ced0004c093a80,0x2a049f20012824b,0xa0006c126d00000b,0xa3e80c13048f4001,0x24ea0000c377d0,0x341bbe8003c049,0xf41601824ba00020,0x12750180a092e838,0x5049d40016024fa]) Z Z Z Z Z) (N (q [0xe01,0x406e500058037680,0xc2301b34060305f9,0xa0031c06ed000040,0x33e4000010bf2000,0x180df90002c06ec8,0x17fe4001703f,0xd4000b81faa0003c,0x9fc8004a07ea800,0x1b03f94040281eea]) (q [0x5,0x801ad02048009e80,0xa9004f4005e0037,0xa00128013d0000e0,0xfde80002007f2000,0x1002f90003401fc8,0x6200fe40011007,0xf20019803f900010,0x1fc80000027e400,0x4005f20000008f9]) (q [0x8,0xc09dd000066f6e80,0xa049b4000c824e,0xa00000377d0005a0,0x93680041049f4000,0xa024fa0005c127d0,0x2e092e8000904b,0xf20015825f900008,0x377d000041b9e800,0x1504bf200001d7fa]) Z Z Z Z Z) (N (q [0x29,0xc026d00000797680,0x4101bb4000b80dd,0xa0005c06cd000760,0x36680803019b4000,0x3157d90009406cd0,0xc4bf640c1301a,0xb4001000dca003b4,0x6cd0000c2b76408,0x5019b4060280d9a]) (q [0x39,0x801fc8003e097e40,0x12abf200000b7f,0x9000d001fc8005a0,0xd680036006f4000,0xb8037a0005c019d0,0x1000da800010fa,0xf408028027a04004,0x73d19002039e800,0x32004f42c0080f5a]) (q [0x119f50000615de80,0x193f40005813b,0xa0000c08d5800001,0x17a800032bf74000,0x2adfa00014347d0,0xa04ee8000525f,0xd4000008dfa00008,0x157d000060aee800,0xe057d4000003df2]) Z Z Z Z Z) (N (q [0xc2fdd0000063fe80,0x42049f2000003bf,0x902018013c801140,0xfe40004019f2160,0x3003d9000bc01fc8,0xc03fe400000ab,0xf2001380df900064,0x6e50000053f6864,0x2019945c0100cd2]) (q [0x1,0x247d0000600de80,0x2a5f40000179f,0xa000004a7d000060,0xfde80801049f21a0,0x824f911004127c8,0x2002093e40004049,0xf2000086ff905004,0x12fc8000e097e400,0x1347f20078003f9]) (q [0x1a6ed000002bfe80,0x87f4000008ff,0xa0005c47dd000002,0x3ee800030d1f4000,0x1012fa0002407dd0,0x604fe4000044f,0xd40000089f200000,0x65dd000001876800,0x8f5f400098137a]) Z Z Z Z Z))
def p9u3d4:=d3 E 8 118 43 (q8 [0x637f20,0x1187c8000040,0x21f880000808ff10,0x5c1011f62000000,0x227c400004030e88,0x604021a2000010,0x8bc200000699ec8,0x1ef8800408,0x2af1000c1005762,0x70200af840000e,0xc10d880060805fb1] [0x30bf720,0x1e1872480503c,0x134800002122f90,0x633f2000004,0xabe400000c15dc8,0x78b9c900080f,0x1719200001e10fa4,0x3c44f0802807,0x80dc900f00f01b93,0x60181e0362400000,0x4a7c80000034bf9] [0x644f920,0x580c04e64003020,0x6c5000017813b90,0x20060079200000c,0x1f764000001bffc8,0x3159c9000806,0x2b19200000018764,0x46406e4800a03,0x12fc900000611bb2,0xcc1f6400000,0x3bdc80160180d99] [0x2705bb20,0x403be40000c8,0x77c800000064f90,0x301f7200002c,0x3f6400000016ec8,0x363f9000004,0x221f200000813be4,0x9fc800002,0x130f90000042adf2,0x804be400000,0x8097c80000000ff9] [0x2d007b20,0x1b7e4000050,0x1bc800002004f90,0x400df2000008,0xd3e400002001f48,0x7df9000004,0x15f200000803be4,0x5801ec800002,0x48f900000011ff2,0x1f003be40000c,0x8277c80004f80fd9] [0xdb007b20,0x40b36800000c,0x16cd001400824d90,0xb401049b200006c,0x93e4014004123c8,0x40086e790000eb,0x6f200003e557c4,0x10347c800000,0x8e5f1000156006f2,0x1400f6400a00,0x8016c800000008f9] [0x307b640,0x42093e40000c0,0x126c800604024aa0,0x2834005b2001002,0x393c400000057fc8,0x43f9000c08,0x65400195e00ce4,0x64fc800002,0x2af900001e007e2,0x237e400205,0x8012d00060b0031a] [0x1c83779000000,0x81f200001711f72,0x2c04e6800002,0x9d5000001845aa])
def p9u3d5:=d3 E 7 10 31 (q [0x101e78c6d802,0x59cdb00632008393,0xc4008166c80182d9,0x900f103c2000207c,0x704022d080183db1])
def p10u2d0:=d3 E 12 1 9 (L 0x1fa)
def p10u2d1:=d3 E 11 33 17 (N (q [0x13fd,0x427e963f417fa05f,0xd377e88ff505fa3f,0xfd36fe8e7f4d9fa4,0xcfd35fe807f20df9]) (q [0x27d,0x1efe837f463fa43f,0xd08fe9e7f451fa33,0xfd38fe80ff435fa1,0x8fd22fe947f41dfa]) (L 0x5fa) Z Z Z Z Z)
def p10u2d2:=d3 E 10 381 28 (N (N (q [0x180df90d00df90c,0xdf90700df90980,0xdf9000cff97c80df,0x90580df90580dd90,0x280df91180df9030,0x5ff90005ff91c80d,0xd9000e9f9001b5f9]) (q [0x10dcfa0029ffa00,0x443fa37007fa3700,0xbea01046fa14047f,0xa0024bfa002cdfa0,0x1847fa01847ba070,0x47fa09847fa0011b,0xfa001f5fa00145fa]) (q [0xd007ba0d0077a01,0x31fa01030fa0027,0x5fa002d3fa01831f,0xa0d031fa00189fa1,0x3031ea0004dfa000,0x4dea2c831f2000b3,0xf20c055f900055f9]) Z Z Z Z Z) (N (q [0x47003f90083ff900,0x3ff95d803f90100,0xdf90100cf91e80df,0x90680df91880df92,0x180df90880df9140,0xdf91980df903115,0xf92100df900085f9]) (q [0x3080bfa000c3fa02,0x867fa0180bfa0180,0xbba0c00bfa0700bf,0xa0700bea1600bfa0,0x59fa02827fa000,0x75fa1480bf200053,0xf20282bf90002bf9]) (q [0x1a5bfa52807fa00,0x14bfa0191bfaa600,0x7fa01813f900013f,0x9000a7fa0d0a6fa0,0xa6fa0d004fa1e8,0x35fa14035fa0013b,0xfa00175fa0d007fa]) Z Z Z Z Z) (N (q [0x11803f941003f900,0x80ff90000ff91200,0x3f91f803f936803f,0x91c803f936003f90,0x8adf924003f9000,0x91f926003f935803,0xf900871f900071f9]) (q [0x7017fa05827fa05,0x811ea00011fa0001,0x1ea00137fa058b1d,0xa0100bfa0100afa1,0xe80bfa0680bfa068,0xbba1880bfa2180b,0xfa0880bfa1400bfa]) (q [0x1e807fa06807fa18,0x807fa018bdfa000b,0xdfa67007fa0019df,0xa01887fa08807fa0,0x18f3fa14007fa018,0x67fa38807fa0193d,0xfa2f807fa000bffa]) Z Z Z Z Z) (N (q [0x2003f900009f902,0x2f900008f90180,0x3f90d003f90c003f,0x922803f928803f90,0x7003f909803f9420,0x3f92c003f905803,0xf902803f937003f9]) (q [0x18b1fa0013dfa00,0x46ffa00133f90101,0x6fa002a5fa002d5f,0xa0581bba08817da1,0x4017fa05879fa000,0x79fa002c3fa05807,0xfa05807ba05831da]) (q [0x2ffa0002fba00,0x3fbfa003c5fa1400,0x4fa01066fa06866f,0xa00467fa0029bfa0,0x285fa003f1fa001,0x4dfa001dffa38804,0xfa01007fa01006fa]) Z Z Z Z Z) (N (q [0x1cbfa070d7ea00,0xf9fa000f5da0100,0x3f901002f91e803f,0x906803f918803f92,0x1803f908803f93c8,0x3f914003f919803,0xf938803f9008e7f9]) (q [0x41fa10027ea00,0x41ea09857f90005,0x7f900107fa00106f,0xa42004fa000b5fa0,0xb5ba000fdda000,0xf1ea42007fa010b0,0xfa003f3fa002d1fa]) (q [0x8829fa00029fa00,0x291fa00255fa0880,0x4fa0881afa08887d,0xa08886fa0883bf90,0x3bf9010f2fa004,0x6dfa002a1fa00451,0xfa1402ffa1402fba]) Z Z Z Z Z) (N (q [0x1c1f9010d8fa00,0x283fa018d9fa0027,0xffa001d1fa01098f,0xa14099ea0049ffa0,0x1899fa002b7fa028,0x99ea00173fa010d6,0xfa00271fa018d7fa]) (q [0x70a3ea01027fa01,0x26fa06827fa1882,0x7fa08827fa19827f,0xa098d5fa000d5fa0,0x4a1fa01827fa018,0x277a0d027fa0991b,0xfa49027fa00125fa]) (q [0x7f01bfa001fdfa16,0x81bda0005bfa0005,0xbda001e9fa18883f,0xa00083fa00257fa1,0x8804fa1881bba188,0x1afa01086fa00471,0xfa001edfa00419fa]) Z Z Z Z Z) (N (q [0xf7f2000d3f901,0xdafa00417fa018d,0xbfa00289fa070dbe,0xa00101fa01072fa0,0x8873da003b3fa002,0xcbfa01873fa0c073,0xda003b1fa00149fa]) (q [0x70a0fa000a0fa00,0x4a9fa07005fa0700,0x4fa1401dea0704bf,0xa0704bba0004bfa0,0x4bba07037da000,0x37fa00037da00253,0xfa07007fa0d01dfa]) (q [0x5004da013dafa0c,0x804fa0c804ea010d,0x4fa17004fa17004f,0x200121fa003fdfa0,0x3c7fa1e805fa1e8,0x57a1e804fa1e8b7,0xf9000b7f90101afa]) Z Z Z Z Z) (N (q [0x1104fa00103fa00,0x102fa000abfa000a,0xb7a41007fa000fbd,0xa000efea0107efa0,0x887fda002cffa018,0x7ffa0c07fda0010b,0xfa0287fea00185fa]) (q [0xc1fa000c0fa22,0x805fa22804fa0888,0xbda0017ffa22807f,0xa0012df9010a3fa0,0x10a2fa068a3fa004,0xa5fa018a3fa0029d,0xfa000ebf9000a1fa]) (q [0x9dfa0500,0x5da00015fa00015d,0xa0c805ea00033fa0,0x33ea17005f2000,0x5df2010bcfa27004,0xfa01274fa05004fa]) Z Z Z Z Z))
def p10u2d3:=d3 E 9 1080 38 (N (N (N (q [0x18e17f,0xe4000585fd901072,0x33640021073d901,0x87203764005200dd,0x90007217f6400010,0xe8f90000124fe400,0x18e9f90001c3a7a,0x4000016df9000046,0xd3e4000048ff9000,0x66d7e4000022df9]) (q [0x1406b,0x6800069a5f900000,0x697e4007f05bda00,0x6b7e4000105ad,0xa0005a6b76400188,0xaff9000822bfe400,0xaff90008206be,0x800002edf9000011,0x17e8000040ffa000,0x2210fe40005029da]) Z Z Z Z Z Z) (q [0x10e00b,0xe40a00871e90000e,0x1c7e400008c7f900,0x1e200fe40001071f,0x9000041c3e400068,0x71f9000501c7a400,0x10ff90000043be,0x40001871f90000a1,0xc7a400000c7f9000,0x8473e4005e003f9]) (q [0x8413,0xe4002a80379000fa,0xf64003b803e900,0xc7fe4040080ef,0x9000e603fe400020,0xff90200203be400,0x200ef90006400fe,0x4640080ef9000640,0xbe4060080fb9000,0x3400fe4000b003f9]) (q [0x200400b,0xe40001002f90209e,0xbe60002002f94a,0x80800be4083b002f,0x900008013e400020,0x9ef900200023e400,0x23f8f90012a023e,0x40002260f9004a60,0x23e400020ecf9004,0xa2023e40401802f9]) (q [0x347,0xc40036813f900004,0xa21e80000229f900,0x137a80001100f,0xa00006406e800071,0x1ea000005a7e400,0xa073da000720ef6,0x400002a9fa00000b,0x9fe4001c813f9000,0x721576400003e7ea]) (q [0x180a04e,0xe4001300bea00001,0x47e80002855f900,0x3602f681c2800ae,0xa0700402fa81c010,0xaea0704a02ea81c,0xd80bca0003602f2,0x80002a53ea070060,0x2ea8580680bba000,0xc2167e8001280bba]) (q [0x184009d,0xa80049041ea00004,0x107a80001040ea00,0x6107a8000d041e,0xa000409afa800102,0x69ca000d415fe400,0x66827f90182615de,0x40046857f9001241,0x5fe40009919f9000,0x4015fa40009917e9]) (q [0x50f,0xe400049b1f9003e4,0x4fe40004965f900,0x597e400f3813f,0x90000064f6800648,0xa6da000342dfe400,0x475fa000340bee,0x8000113afa000008,0xffe40029806fa000,0x3404fe41401030da])) (N (N (q [0x58037,0xe4001d00dd901846,0x36e4005100dd901,0x80c17ee4006380df,0x9000160376400010,0x5ef90001a17ee400,0x1405ff900001257e,0x4000185ff9000061,0x7ee4000705ff9000,0x2617fe4000016ff9]) (q [0x426b,0xe8000109aba0c804,0x26ba8320109aaa05,0x320132800010fed,0xa000049bba814170,0x4d20c85c0138800,0x353f900000e17e,0x400003a5f9000042,0xdfe400020b6f9000,0xb67e400002d7f9]) Z Z Z Z Z Z) (q [0x4af,0xe40001891f900000,0x5efe40005891d900,0x8263e40a26003e,0x90017200fe400260,0xff90027000fe400,0x20d6f9000f800fe,0x4003580ff9000f40,0xf640000303f9000,0x81c3e40043803f9]) (q [0x5200f,0xc400a7803f900008,0x373e40000323f901,0x4600be40092803f,0x9002cc00fe408118,0x2f90000811be406,0x11803b90011a00fe,0x4007d003f9001440,0xfe40093803f9001,0x200fe40040802f9]) (q [0x880800b,0xe40819802f900008,0x39fe400020e6f900,0x27fe400000edf,0x900008017e4001e8,0x8f90000806be400,0x18808f90000821be,0x40008808f9000083,0xcbe40014008f9000,0x819be40038808f9]) (q [0x10a01d,0xe8000015df90180a,0x1fea8004280bea00,0x10ffe80061007b,0xa00000047a800010,0xf6f2000063dfc800,0x10d2f90002234f6,0x400018d3f9000303,0x4f6400001bbf9000,0xa34fa40000241f9]) (q [0xa0ef,0xe4006280bfa0002e,0x2ee800029a1f900,0x62fe8000002ff,0xa000000bee800308,0x4fa00000687e400,0x5280bea0000a04fe,0x4040180bba010060,0x2ae8220180bba528,0x602ea80012807ba]) (q [0x500409b,0x680016827da00082,0x9de800003bdfa00,0x260efe4003f827d,0xa000003ff6800002,0x6fea00000b97e404,0x18267a0002604fe,0x4060981379000266,0xffe4000026bfa000,0x9a76800100d5ea]) (q [0x1a04f,0xe40018813f900086,0x4fe40008813f900,0xf204fe40014013f,0x90006604fe400388,0x13f900012d7fe400,0x4a013f9000004a7e,0x40001813f9000124,0x47e4000480ff9000,0x12d3fe40050813f9])) (N (N (q [0x1016033,0x64160680d9914016,0x37640021017d905,0x87803764160180dd,0x905806036641c058,0xdd9058260376400,0x58cfd9058100372,0x4004d80dd90100a0,0x33e4002100bf9018,0xa036e41c0280de9]) (q [0x3226e,0xa8000505dd200032,0x177880017004f200,0x449b680001186e,0xa0000479bc800013,0xdcfa00004a2ba800,0x140cf2000042e3e,0x4140a004da000142,0xf36814010b8d9000,0x50536800013eef2]) Z Z Z Z Z Z) (q [0xc2f,0xe422008add900008,0x2b3e40054803f900,0x15200be400038adf,0x9000a800fe4002a0,0x3b90012a00fe400,0x2090f90017a00fe,0x40112003f9058900,0xf64002400ff9000,0x4247e40001090f9]) (q [0x680a00f,0xe41a02803b91880a,0xfe42202803f930,0x80a00fe40030803f,0x90286600fe408028,0x3f90000802fe408,0x2802f90000802be,0x40602803b90700a0,0xfa40016003f9000,0x7400fe45202803f1]) (q [0xca7,0xe40419802f906866,0xbe400a6803f900,0x28400fe40070803f,0x90000070fe400530,0x379001de00fe400,0x327f90043000fe,0x40001003f90009e0,0xfe4003b003f9020,0x1a00be46202002f9]) (q [0x10201b,0xe8002a8077a00104,0x4fe400010fada00,0x63ef6800010eee,0xa000063bfa8000a0,0x7fda0007e0ef6400,0x2e3f90007e04fe,0x4001f855d90010a0,0x11e8000890bda000,0x1077e80000037da]) (q [0x64de,0xe816018b19a00016,0x4cf64000500bda00,0x3202fa800000a5f,0xa0500402b6832010,0xaea000a4013e85c,0x100af20012002ee,0x800028b7f9001e80,0x2fa8002080bfa000,0x104fe8000a00bfa]) (q [0x40df,0x680001036da0004c,0xdf2800a0037d200,0x36187640000061d,0x9000a001be81c010,0x77a07004019e800,0x1837da0001c04fe,0x40000059fa0001c4,0xefa8000d04bba000,0x340df680005027da]) (q [0x19c04f,0xe4004a007f901812,0x445e4060480fb900,0x13c04fe4002f813f,0x90025a04fe400528,0x13f90011a04fe400,0xa6013f90000650fe,0x400019b1f9000065,0x97e40001013f9000,0x404be4001e813f9])) (N (N (q [0x65bf,0xe40000381f90004c,0x37a4001280db900,0x3603764060980d7,0x900040037a400010,0xcff90000433be400,0x497f90000633fe,0x4007680db9000780,0x37e4160180db9000,0x10037a4000005ff9]) (q [0x2e7e400,0x5004da000142e76,0x40005033ca000002,0x6fe8000009bba000,0x32013a8000c89bea]) Z Z Z Z Z Z) (q [0x7e03f,0xe4003d803f100000,0xf57e400020daf900,0x10000fe4003680ff,0x900000c47e4221c8,0x3d9002ca00fe400,0x2072f90014800fe,0x4001c80ff9002820,0xfe400020d8f9001,0xd000fe4003600ff9]) (q [0x881600f,0x640805802f900008,0x5be4001e003f900,0x2c200fe41601803b,0x90583000f6416040,0x3e90001000fe400,0x4003e90013600fe,0x4000587df9000021,0xf7e4000007df9010,0xa00fe40402802f9]) (q [0x62857,0xe40000215f918804,0xbe4007b003f900,0x1017e4220a0037,0x90002800fe4000a0,0x3790029000fe400,0x95003f90880400be,0x42206802f9002a00,0xfe400003e1f9000,0x2e00fe4000b803b9]) (q [0x9f7,0x680011813f901006,0x11ae8002d007ba01,0x84604ee406098473,0xa0004615fe400001,0xc9ea000006ffe400,0x1945ba000042a9e,0x80000294fa000000,0x1fe8000021bf9000,0xaaa51e8002aa1b79]) (q [0x6046,0xe8000c011da0001c,0x47a80000093fa00,0x117e40001010e,0xa0001a046a800088,0x11ca000c4047a800,0x1811ea00006046a,0x8000c011ca000920,0x47a80004027ea000,0x38047880004045e9]) (q [0x2701c013,0xe81407004da00000,0xcfa8000702fea00,0x1c0bea800070cbf,0x9000a012ae81c128,0xcbb90000032fe400,0x104aba0004a32ee,0x40028036da0004a0,0xdf6800128379a000,0x1c187640000061f9]) (q [0x1de01e,0xe800019d3ea00006,0x9efc800019b9f900,0x66bfe400010bef,0xa000006bfe40001a,0x6df200006e7fe400,0x19c9ea000066ffe,0x400a5806fa000069,0xcf680001a5dea010,0x604be4002f013f9])) (q8 [0x2e037,0xe4000b80db900000,0xf47e4001d80db900,0x84453e400002a7f,0x9000841dee400000,0x77f9000001dee400,0x3c1f900084013e,0x40008884f9010060,0x33e40021007f92f8,0x603764002f80dd9] [0x600f,0xe43412003b912138,0xfa4004e003e900,0x24c00fe41612003b,0x91200a00ee448118,0x3b90004803fe448,0x80fb90004803ee,0x4221f803d9002ce0,0xfe4000207ef9028,0x7e00fa40061003f9] [0x4000f,0xa40041803f900106,0xbe40002108f900,0xb400fe4002d003b,0x9000fc00f64003c0,0x3e9000000ffe400,0xb4003f9000082c3e,0x400003f5f9010160,0xbe400a9003f9002,0xd400fe41606803b9] [0x500400b,0x643201002e9010d4,0xbe45c01002f100,0x800be40000008f,0x90012000fe404068,0x2f91681a00f6400,0x16803f90005a00f6,0x4001b01bf90006c0,0xfe4000006df9000,0x8200fe40095803f9] [0x660af,0xe4000ab9df900006,0xafe4000182bb900,0x300afe4000702bf,0x9000260afe4000a9,0x71f900000647e400,0x1cff9000000f7e,0x4000a83df1000000,0xf7c4000033bf9000,0xdc04fe4000b847ba] [0x101601a,0xe822058079a05806,0x4f6681601813b901,0x160c36816018319,0xa000161576400002,0xa3fa0007809de816,0x18273a0001615fe,0x4001e011ea058060,0x46a80001010fa000,0x22047680014011ea] [0x69f,0xe49c010a2fa05004,0x28b680000427fa00,0xb87e40028813f,0x9000043afe400010,0xeaf90001a3afe400,0x18ebf9000004d7e,0x4000c8a0ea000010,0xa6e800003ffda000,0x9c077e8000501dda] [0x62df,0xe40016807da00126,0x1f680061807ea00,0x1e601fc80000127d,0xa0000061fa80001a,0x5f90000020fe800,0x205f9001ec01ee,0x8000a0077a000060,0xefe4000b807ba000,0xa37e800530077a]) (q8 [0x3b800f,0xe4005d80ff900176,0xffc4000500dd900,0x32037a4000014ff,0x9050040336432010,0xce917004033c400,0x53804f90005a0376,0x400001e5f9000820,0x37e40000383f9000,0x217e4000a00df9] [0x10403f,0xe40003b05f90002c,0x3fe4000002df900,0x2c03f64000002dd,0x90000e31fe400990,0xff90000e2efe400,0xf280ff90104800be,0x4010b803f9002000,0xfe40002049f9020,0x4800be40002048f9] [0x29c00f,0xe40028003f9000a0,0xbe41c010037907,0x4009e4000201cf,0x90004a00fe400128,0x3b90003600f6404,0x98037901026009e,0x40035003f9000080,0x9fe40002026f9018,0x2600de40049003f9] [0x1c3e7,0xa800010f4da00006,0x3d7680027003f905,0x400f640005003f,0x90001400f6432010,0x3e90003200fa45c,0x1003f10005c00fc,0x40002003f9000000,0x27e4042f002f9270,0x400be41401002f9] [0x100a0ab,0xe41a0282bb9000c2,0xafe4060282bb907,0xa0afa4001602bf,0x9000520afc400028,0x3df1000040afe400,0x102af90007a0afe,0x4000682bf9000620,0xafe4002182bf9000,0x220afe4001402bf9] [0x637,0xe8000018d7a00028,0x5f68000005bda08,0x81606a68000583bd,0x90000111fe800058,0x2fba0001601ee800,0x58c9f9000041e3e,0x800010787a000783,0x27e400000c9f9000,0x97fa80005813f9] [0x227,0xc400050c0da22814,0x13680000015da00,0x8a0a7682222804d,0xa0008a0ef6400011,0x7efa00000887e400,0x30006fa0008a04fe,0x4000112df9000044,0xb3e40000195f9000,0x653e4000192df9] [0xbe7,0xe40000439fa00001,0x2fe80000371f900,0xfa7e8000046be,0xa00000cbfe400270,0x7ba0001401f6800,0xc807ea0005c01fc,0x89c01006ba000820,0x13e81401006da0c8,0x401ba85c01006f2]) (q8 [0x940ff,0xe40000095f900094,0xfbe40000094f900,0x60ffe4000d03ff,0x9000260ffc400058,0x3ff90000a0ffe400,0x1183ff90003e2efe,0x400000bbf9001820,0xffe4003603ff1003,0xcc00fe40002176f9] [0x6403b,0xe40000064f900006,0x3fe4000180fb900,0x3003fe4002280ff,0x9000a203fe400070,0xff90002603fe400,0x4200ff90003403fe,0x4002c00ff9000160,0x3fe4000280ff9000,0xdc03fe4001180ff9] [0x203f,0xe4000000ff90d006,0xee4040c0037901,0x30009e400b4803f,0x9000080c3e400620,0x3f90004c00fa400,0x2c803f1000c000fe,0x40030002f90888a0,0xf64000208af9001,0x7e00fe400020a2f9] [0x777,0xe800001ddba00000,0xfdf680402898ea01,0x80a266a800ad80be,0xa000065cee800004,0x63fa0000091fe400,0x35813f900004729e,0x800019cb7a00000e,0x47e40000041ea000,0x43e3e800018f9ba] [0x41d3,0xe80008875da00006,0x1d6e8001d031da00,0x1c1d7a80000167f,0x90105202bc81a148,0xbb20185202ec81c,0x1480be20005814fc,0x80001053f2000041,0x4bc80006853f2000,0x614fc80007053e2] [0x42d2,0xe800010fcda00004,0x3c3a80041806fa00,0x63f76800018f1e,0xa0010804fe400002,0xdff9000b004fe400,0x1d3ea000006e7e,0x400002eff9000044,0xcbe4000049bf9000,0x64cfe4000038df9] [0x62cf,0xc80013055e9000b2,0x157c4000c113e900,0x30227c40001055f,0x900004153e400004,0x99f900006157e400,0xd055f9000008c7e,0x400150add9000544,0x4fa40000113e9000,0x227e40015089f1] [0xbcf,0xe40000441fa00000,0xcafe4001408ff914,0x2e23ee400002bff,0xa0002e23fe400000,0x8ff90002ea36e800,0xaf82fba001ea0bee,0x8000bbb5ba0002e2,0x3ee40000387f9000,0x40bbe8000102eba]) (q8 [0x11c03f,0xe4000203ff900008,0xfbe40025003f900,0x9400be4000383ff,0x9000480ffe400008,0xbbf90018200fe400,0x103ff9000040fbe,0x4000683ff9000620,0xffe4000883ff9000,0x660ffe4003883ff1] [0xb00203f,0x64000b003d900004,0x3fe4000100ef900,0x7a03fe4000680ff,0x90006203fe400218,0xff90002203fe400,0x3c80ff90005003fe,0x4001980ff9000e20,0x3fe40003b13f9000,0x6403fe40000065f9] [0xbc00f,0xe40067003f900008,0x1fe40801802f900,0x801be4002f803f,0x90004800fe400298,0x3f90d0a600be400,0x29802f90d00400be,0x40002035f9020340,0xbe40002034f9001,0x3a00fe4005d003f9] [0xebf,0xe40000437fa00148,0x1ee800001c7ea00,0x4703e4000049df,0x900006707e400002,0x45f9000d804fe400,0x1a7f7a0000106fa,0x80000373f9000067,0x46e8000b899ea000,0x2e266a80026013f9] [0x1c02f,0xa8580180b3a0000a,0x237e400162bafa00,0x58013e8001604bb,0xa0000012ee800003,0xbffa0005801ee800,0x160077a00058237e,0x4000008df90180a0,0x9ce8001000bea000,0xfafe80002857f9] [0x415f,0xe40001056f90001a,0x15fe40018857f900,0x2215fe40019857f,0x90019a15fe400001,0x9bf90000615fe400,0xd057f900056467e,0x40000119f9004341,0x5fe40015917e9000,0x45fa40000004fa] [0x28013,0xe8000028bea00000,0xa7e800002ddf901,0x60c1e8000c013f,0x9000001e7e800620,0x7ba00000a1fe800,0x104dea00004133a,0x8000184dea000341,0x37a80013287ea000,0x4c2cf8800010b2f2] [0xe00a7,0xa800000e1ea001f6,0xa7c8000a043f900,0x10fe40000355f,0x900000e9fe4000a0,0x1afa000280efe400,0x103af90001a0ebe,0x4002103af9000006,0x7fe4011483bf9000,0xb6fe4000041ffa]))
def p10u2d4:=d3 E 8 855 46 (N (N (q [0x10061,0x7ae400be0185f990,0x182617ce400000,0x116ef9000580617e,0x6400001d87399005,0x20060366400061c8,0x5f990000001137e4,0x181f900000,0x606e400000d8e9,0xc900000045b3e400,0x196db9000001c,0x5b7a4000001a2db9]) (q [0x84,0x3e4000000486f90,0xc37e400281,0xc8035900002a800d,0xe4000071803e9000,0xc77e40000004,0x84f9000a0022b564,0x5480ef900000,0x82a3e4000071003,0xe900000001f7e400,0x222a003990000008,0x2a2e400a871003a9]) (q [0x68520,0xfc4000002052f10,0x122be400009,0xf003d90000000eef,0xe4000801846b9000,0x87d3e40000003,0x9f9000000893be4,0x43cf900000,0x10ebe40000020aa,0x7900000083eb6400,0x20eee90000001,0x223e4000043002f9]) (q [0x80,0xbae4000805002d90,0x500400b6400000,0x2004f900020de00b,0x6400080a00279000,0x8273e40008050,0x4d9000000805364,0x80c804e900000,0x80cba4000817004,0xf10000008173c400,0x109ef90000008,0x37b64000002082f9]) (q [0x180a0,0xf6c4001c0283de10,0x580f7c400000,0x502bd900000320af,0xa400140102ad9000,0xc8040aba4005c010,0x2af1000045e013e4,0x4802bb900001,0xe80afa400002082b,0xf900000280afe400,0xb82bb90001006,0xaee400040182ab9]) (q [0x58065,0xe641016018301a0,0x10161536400160,0x1855990000000cdf,0xe40000003a3f9000,0x10327a400000a0,0x11da00000100ef64,0x22018119a00000,0x1015764000008893,0xda000000025fe400,0x1044f90000022,0x11764000014045e9]) (q [0x50040,0x4b64003201012e90,0x1700404bc400001,0x6813d90000000d87,0xe400000a01379000,0x2e04ee40000530,0x13790000128013e4,0xf8813e900000,0x6404be400000b013,0xd9000048c04be400,0x1142f90000000,0xbafe400000123ef9]) Z) (N (q [0x16018260,0x34640004058ced90,0x580633e6400780,0x400dc91601810036,0x2400064d80d99000,0x7602ee400041d0,0xcd900000841d764,0x61d00d9900070,0x740372400065100d,0x9900058060366400,0xb85fb90000001,0x13fe4000000077b9]) (q [0x20480,0x2ae4000812046b90,0x64123e400004,0xe00fe9000204803a,0xe400480b00399000,0x603ee40000120,0x2d99000a07e00d64,0x80287ee900000,0x8613e4000004003,0xe90000000c87e400,0x3d3f90000008,0x3dbc400003d80ff1]) (q [0x22600,0x2ba40000023d6f90,0x200602ee400080,0x180ab91c0100a00d,0xa470040280269000,0x201c02ba40036028,0x3c90016004009e4,0x2058f900160,0x600ce400221d003,0xd900000081d3e400,0x30ff91a1480a,0xec400081480af1]) (q [0x41,0xb3e40000003b7f90,0xc97e400140,0xa00359003802800d,0xa401f60a00371000,0xa01a009e40000088,0x6cf9000002ec56e4,0x1b066f900000,0x470be4000037803,0xd9000205a00b6400,0xdfd90000008,0x16b6400000202ef9]) (q [0x11,0x5fe400361480bc20,0x1601a14ec800001,0x488df1000500414b,0x48000014813f1000,0x18a0afe40036028,0x2bc900160060ace4,0x41482af100068,0x520aec400061482b,0xb100070520af8400,0x40283cf1000680a,0xf6c400003083df1]) (q [0x1060,0x4be400003f013d90,0xf004fa400000,0x22ff1000000085f,0xe400006321779000,0x1610f640028058,0x1a9a000581a0ea64,0x335f900000,0x4323e400000021d,0xf900058060ee6400,0x16019b9990000006,0x876e400164f01399]) (q [0x6e,0x67c4000001ba1e90,0x12604f6400006,0x1813e900001e604f,0xc400060b01399000,0x1d204fa400009e8,0x13f1000026c04fc4,0x72013e900002,0x9604be400009c813,0xd9000025c04fa400,0x5013d90000032,0x4fa4000017013f1]) Z) (N (q [0x840,0x5364000008876b90,0x7601ee400000,0x1d5f900010be033,0x640014010ced9000,0x1810036a40000018,0x5fb9000001679664,0x160b80d9900002,0xa605f64000005877,0x9904058060326400,0x8405807990005806,0x5be640000a880dd9]) (q [0x2c40,0x3be400000b0bbd90,0x14003f6400000,0x2048f900000001b7,0xe400000206cf9000,0x204827ae40000020,0x6f90002034122e4,0x812138e900000,0x84e3a400000224c,0xf90002016122e400,0x4804003a90000048,0x1f6e400081200bb9]) (q [0x61,0xf6e400000c07dd90,0x500a00f6400002,0x9003f9140100a00b,0x6400a401002f9000,0x802be400001b0,0xbf9000006c02ee4,0x28028037900278,0xa00ee400002780b,0xb9000201a02ae420,0x9e02802b90002004,0x2be400082780ab9]) (q [0xf7c400000038ff90,0xf804ee400003,0xd013d9000503200f,0x24001417003d1000,0x112600b645028010,0x259004a81401364,0x142f002d9140c8,0x400b2400043f802,0xd9141700400b4400,0x1406802d9000105a,0xb6400001686dd9]) (q [0x1961,0x63e400001288db90,0x4233e400006,0x588cf9000000065b,0xe400000188db9000,0x48236e40000002,0xf1f90000000e57e4,0xa075da00000,0x740ef64002201875,0x9a00000741576400,0x1166f90000006,0x59ee4000007167e9]) (q [0x400,0x4fa4000010235e90,0x408df2400003,0xf857d90001826464,0xe4000010119e9000,0x182645da40000050,0x57d9000500415b64,0x16857d900000,0x10cfe4000000423,0xb9000019a013e400,0x1919b90000004,0x45ba4000001917e9]) (q [0x2e8,0x36e400000bb33b90,0x2eeb6e400011,0x502fb9000002f01e,0xe400000bb45b9000,0xd07e40000003,0x75f90000000e5fe4,0x10aef900000,0x2bfe4000001843,0x790000000897e400,0x1b77e90000006,0x8bfc40000011aef9]) Z) (N (q [0x1400,0xff640000002c4f90,0x62eee400000,0x141d9000009460b,0xe400000000ff9000,0x766e40000011,0xd8b9000001453b64,0x1ea0b80d9900000,0x2edf6e400001d914,0xb90000076756e400,0x11e077b90000076,0xf66e4000001076b9]) (q [0x640,0xb36400060b00f990,0x40b76400000,0x102cd900000500b7,0x6400000182dd9000,0x60b66400000b0,0x31d9000001c0b764,0xb027d900000,0x6431be400011f80e,0xf9000011e03f6400,0xf200ff1000002c,0x997640000190baf9]) (q [0x80,0x43e4000404002e90,0x681000ea400220,0x4003c9003101000f,0xa4000804002e9000,0x8043a40006040,0x3a9000c01000f24,0x3804003e100000,0x101f7a400000207c,0xf900000041f3e400,0x887dd900002c6,0x1f3e40000002c6f9]) (q [0x65,0xa6e4000007169e90,0x1167e400001,0xc843d90000000cc7,0xe4000000089f1000,0xd0fe40000019,0xc7aa0000001096e4,0x1a45b9000b8,0x9823ea4000000223,0xf900001dc88ee400,0x38bd90000000,0xbf7e4000001a47b9]) (q [0x501c0,0x2f280000070a5ea1,0x40700402b28001c2,0x9004ea001283602e,0x28001c02861c9000,0x103602b280000028,0x61c91c01006028a8,0x60d80b8a00000,0x58687e4001a0288d,0xb900000c2237e400,0x6580af90000000,0xea7e40000ae88cf9]) (q [0x61,0x8764000028012f90,0x700404de4001c0,0x101279000003604f,0x6400000008df9000,0x34187640000003,0xabf90001026049e4,0x9965f100000,0x8d7e4000000237,0xd900000fe1072800,0x5041ca0005004,0x103280004018406a]) (q [0x1f61,0xfc400000a1a9e90,0x28207c400001,0x8add900000426a7,0xa4000000081f9000,0x42207c40000000,0x81f1000001a10be4,0x1d83ab900000,0x467be4000000359,0xf90000000cf7e400,0x317f90000000,0x837e400000ba25b9]) Z) (N (q [0x1400,0xf64000002182f90,0x140ff6400140,0x103ed900002b8013,0xe40000002b8f9000,0x5a0ff640000004,0x2bf90000094013e4,0x25006f900000,0x940d3e400005d03f,0xf100018260fdc400,0x403fe90000000,0xbffe400002500af9]) (q [0xfc0,0x3f6400003c00fe90,0xa603be400001,0x9034f9000001003f,0xa400001900af9000,0x5203fc40000408,0xef900000aa03de4,0x3e80fd900000,0xee03fa400012080e,0xf900000040b3e400,0x182db9000102c,0x3b6400640b00ed9]) (q [0xb42,0xeee40000020fcd90,0x83c3a400000,0x94f9000018c00d,0xe400000586db9000,0xa01600d640000168,0x3d9220581a00a64,0x41e0027900000,0x81e3e4000097803,0xe9000201601ae410,0x160c002590002016,0xc364002204003d9]) (q [0x60,0x46a800003d813f10,0x2834f6400000,0x11ba7900000066ed,0xe40006028d3a9000,0x6906e40000010,0xd0f1000002234744,0x18d1f100000,0x30347440000028d1,0xe100000048a1e400,0x369f90000100,0x4ee4000001168f9]) (q [0xa2,0x3ee4000000219f90,0x23fe400000,0xb88fb9000500602e,0x68000029007ba140,0x100602a6800a4010,0x6ba000a00602ce8,0x60283bb900000,0x632ee4000012813,0xb9000180a6c6a400,0x36df9000000a,0x227c4000002861d9]) (q [0x4a1,0x8764000012861990,0x5afc400007,0xe004da000004c187,0x240000a0061d1000,0x365af440000010,0x61d9000000418364,0x180e9c900000,0x605af44009c07007,0x3a000501c01d6a70,0x1c010063a1407004,0x19680004018365a]) (q [0x50046,0x7b640000010ccf90,0x109a332e400320,0x10cce9320109a332,0xa400000044bf9000,0x5a6976400004a0,0x82f900001282bbe4,0x68aef900000,0xce7e400000036f,0xf90000022207c400,0x50e1ca0000014,0x10f64000038043e9]) Z) (N (q [0x10e0,0x13e4000043806f90,0x100a1c7a400040,0x2870e9000680a1c6,0xa4000602871a9000,0x431be40000018,0xc7b9000000047f64,0x2178f900000,0x2c47764000000008,0xf9000009403be400,0xb03fd90000094,0x123e40000020baf9]) (q [0x190060,0x3ae400040c00e790,0x4c03fa400002,0xc80ff100000c003b,0xe400005f80fb9000,0xa003be4001c010,0xf790007004039e4,0x1280fb900000,0x3603f6400040980e,0x79000182603ce400,0x1000fe90000106,0x3be400002d00fb9]) (q [0x4a3,0x1ee400040d803590,0x10360096400000,0x2036d91401026009,0x6400003f803d9000,0xec09fc40008010,0x267900020ec09bc4,0x20d4f900020,0x6099e4000002124,0xf9000104000da400,0x410002690000008,0x103a40000020b4b9]) (q [0xd,0x27e400003e813d90,0xee04fa400001,0xf843d9000007e227,0x440000001f9da000,0x10a0ef640000003,0x5bf9000000018764,0x115c7900000,0x225776400000047c,0xf90000000bdfe401,0xa0180b2a000000a,0x577a400000033ff9]) (q [0x68101,0x16a4002204045c90,0xc4117a400060,0x4045a9000c010117,0x2400000e045e1000,0x101af8400162c0,0x139900058064ce64,0x15bf900000,0x456be40000028af,0xf90000000dafe400,0x2bdfa000000a,0x10fe4000002a19f9]) (q [0x2b20,0x13e4000065004f90,0x19401be400000,0x11a6f9000000669e,0xe4000000357f9002,0x70043abe40014010,0xead900000044d7e4,0x1134f900000,0x64d6e4001c0b88f,0xa9000019012ee400,0xd8cbd90012836,0x32e64000028060d9]) (q [0xcdf900000,0x9a336e400000c8cd,0xe9000c89a336a400,0x139af900050e0,0x1328001401042d9]) Z) (N (q [0x83,0xd36400003d00fd90,0x1203e400000,0x301f9000200a1c3,0xa400004380ef9000,0x831be40000478,0x3d9000000878be4,0x7880fb900270,0x41c3e4001401070,0xd900001fa013e400,0x42df9000002e,0x1c7a400000b871a9]) (q [0x50040,0x3b6400320100ee90,0x1700403bc400004,0x3004f9000010c03b,0xe400000010cf9000,0x12003ee40000168,0xfd9000002803de4,0xb80fb900001,0x4c03de400010000f,0xd9000000403be400,0x19004f90000064,0x1be400040180eb9]) (q [0x1,0x93e400080d006b91,0x4010300096400280,0x1002790000008623,0xe400041300369000,0x104c009a40000020,0x4ce900000082cbc4,0x1430002d900000,0x1400f64008a0a003,0x599c07004009e450,0x1c01002590000008,0x12be400000204ab9]) (q [0x182a0,0xf6c400005c03df10,0x40f3c400001,0xe83df100000500f7,0xc400000183df1000,0x60f6c400000c0,0x3df1000001c0f7c4,0xf239f100000,0xb404ee4000000013,0xf90000000b23e400,0xb20aa790000102,0x4be400002a81379]) (q [0x101,0x5724009206811aa0,0x88920472800003,0x1093ea0024806044,0xa8000004097e9000,0x181009ca80000003,0xedea000001015fa4,0x40e010e200068,0x380468800220e011,0xc200018380468800,0x300e011c20000092,0xe788000404044e9]) (q [0x10061,0x51e4000001a31b90,0xa81566400000,0x1112e9000000644f,0xa4000044889e1000,0x4227c40000010,0x88f10000006227c4,0xd089f100228,0x42e364000022843,0xd900228040eb6400,0x1220f900000c0,0x4be400140112cd9]) Z Z) (N (q [0xa81,0xf6e400000a003790,0x2c00f6400900,0x4003c900000901f7,0x64001401090d9000,0x12a013e40000011,0x7af900000065eee4,0x405890d900058,0x62466400000002d,0xd900000900472400,0x802898e90000008,0x5cbe40000020f8f9]) (q [0x80,0x3be400001900ef90,0x200603ae400000,0x2034f9000202c03b,0x6400640b002d9000,0x102c00b6400000b0,0xe7d9000202c00b64,0x202cd900018,0x2c00e6400000b00f,0xd9000002c1f76400,0x500fd90000032,0x3fa400001700ff1]) (q [0x8f,0x7ba4000002028f90,0x8a3be400000,0x228eb900000043b3,0xe4000049803d9000,0x9e01ee40008278,0x6b900000082f3e4,0x64803d900648,0xa600b640000020a6,0xf90000008433e400,0xd10cf90000008,0x4ebe4000002174f9]) (q [0x88060,0xaee400001302be90,0x4a0aee400000,0xd82bd900018260ac,0xe400001002be9000,0x182a5c4e40000640,0x4f90000000947c4,0x64007b900000,0x473be40000019cf,0xb90000000927c400,0x183db90000026,0xf7c400040a83cf1]) (q [0x61,0x16e400000c045d90,0x1afc400000,0xa011ca000881a042,0x2800000403bc9000,0x1ee047a800000b8,0x11aa0000010827a4,0x4013e900010,0x6042a8002201811,0x8a0031006046a800,0x604013a90001030,0x432800060c0118a]) (q [0xa60,0x4be400000035df90,0x410be400000,0x43f90001030049,0xe40000000c9f9000,0x8afe40014010,0x4cca0001006131a8,0x13013e900000,0x4c8afa400002c813,0xf1000004c2278400,0x1401054d90000001,0x86e40000003c3f1]) Z Z))
def p10u2d5:=d3 E 7 198 53 (N (N (q [0x312008c48000000,0x147eb64000000520,0xe3d200500402870c,0x9000052008387480,0x7e80402ba40000,0x223db20000000,0x191f9900000000ca,0xcc8000000147626,0x40000000a0ed3200,0x59d59900000,0xec3acc80000047,0x6606e4000000f530,0x3320000000045af9]) (q [0x1884bf48000000,0xe4fa40000501c0,0x238400881a0e0108,0x200001c0201de080,0x2201838046080000,0x70080ab820000920,0x6839a20000111241,0xce100000003825f8,0x40000500808b9200,0x881a040448900000,0x3dc22f480000002,0xe116a401100c0808,0xb120000c401845a9]) Z Z Z Z Z Z) (N (q [0x2058182c8000000,0x4c0b724000038020,0x58b20000001282d9,0x90000000013bec80,0x102c099640000,0xc1604e320000000,0xb041c90000041bc2,0x44c800002048042a,0x4000010240593200,0x282a0031900000,0x4150e25480000000,0x40b3640000000305,0xb3200000424010c9]) (q [0xa035f08000000,0x61aec4000000180,0xd7a200000004043c,0x9000014034084500,0x68100ea240000,0x865bd20000060,0x403b890000030210,0x4d48004018300402,0x8000008080a99200,0x6040558900444,0x9034084500002481,0xef240000340812,0xf5200002204097c9]) Z Z Z Z Z Z) (N (q [0x40b0031c80000a0,0x7400d640000d8290,0x17620000001b053f,0x100000400c164c80,0x104c039a400a0,0x380201cb200010c0,0x70047900000206c0,0x72c800001040039a,0x40000c8030593200,0xb0004d900001,0x9008166480001700,0x40b3440000001705,0xb320000040182c99]) (q [0x1d0b5e08000010,0x61816400a038020,0x24b20000040d8125,0x9000002080093480,0x40d1f840000,0x2c0d085320010160,0x1854190000000202,0x1ec8000018100ee6,0x400000049077b200,0x8897d900000,0x5022ec80000880,0x611664000000020d,0x5e20000000886bd1]) Z Z Z Z Z Z) (N (q [0xd808d480000a0,0x1000d24011034080,0x51200000801810a,0x9000818020012480,0x1a0e01000e840110,0x7008007820000080,0xe010e10000000503,0xeac8000010301f16,0x400000004149f200,0x42780ab9a0380,0x20140124801c2900,0x4009a400206c0500,0x4920000080d80ac9]) (q [0x1c040f08000000,0xa810e64000000d41,0x3c200000124080f,0x1000000034407880,0x6205c40000,0x2101e20000041,0x301269000000099b,0x3f08000050042234,0x400000232009e200,0x4018887100000,0x29596c80000500,0x44d3640000023900,0x9f200000001210d9]) Z Z Z Z Z Z) (N (q [0x40f88000000,0x60f6c400a1c0020,0x4920000000506cd,0x900000005e01cc80,0x20140cb240000,0x21bdb20000003,0x7807990000041bc0,0x34c80140104c0092,0x40000002523f3200,0x1f8010025900280,0x2080012480280581,0xa008640000440b0d,0x9320000280400359]) (q [0x4d2c76200,0x3226963a100000,0xa008406880000109,0xa58ac40190084d2c,0x54200000005081d1]) Z Z Z Z Z Z) (q [0x1400c159c8000000,0x6946c4000000034,0x93620000060983d3,0x10000032e01e9880,0x1200f6c40000,0x1707b620000040,0x183cb10000000981,0xef08000000360f74,0x400000c1e4726200,0x1003de100000,0xfc40e880000000,0x84764000000141a,0x3a2000006028d1a1]) (q [0x3014219c8000000,0xd97c4000094050,0xc31200000402860c,0x900080306c050500,0x180a186240000,0x3a087b20000061,0xd03b990000290143,0xe0800006852236c,0x400006c290578200,0x6283df100001,0xb0141ee080001600,0x60f4c40000280305,0x7320050040182a99]) (q [0x207022708000068,0x38116840000441c0,0x8b820000060e045a,0x100001807022e080,0x10101ab840000,0x34080d7420000220,0x406bc10000001883,0x5f08000018101ae8,0x4000060080d78200,0x20ff900000,0x1440f880000000,0x656ee4000008032b,0x572000000af0073a]))
def p10u2d6:=d3 E 6 40 54 (N (q [0x220681,0x1aa040000007b86,0xbe100000002e1ae8,0x40088060406b8100,0x310061ae840000,0x1a0f390000018,0xa204c4001006028,0x600900000000ade7,0x400a01a04002090,0x886c04224000,0x6c0e011a100280e,0x1000d0620683804,0x2810000b001c01,0x1640000000127659]) (q [0x409,0x60ef200000380404,0x3c10028068380420,0x80068380403a8100,0x60e0100ee040000,0x437bc10022248,0x1a0e2080000920e0,0x3bc100000683825e,0x840000220e097c10,0x404410f2000a,0x1a040448900000a,0x381170400881a0e,0x448100220183811,0x6040000280406bc1]) (q [0x960ef,0x6000000011043d80,0x281af44000,0x220186b91000006,0x81010a2400100604,0x54090092068100e,0xa2400881a0409689]) Z Z Z Z Z)
def p10u2d7:=d3 E 5 14 54 (q [0x6a10f4,0x68102583a8800,0x1a0e01010a040248,0x1a0e03a810022068,0x3825a04000038258,0x3bc0001a0404410a,0x2000003811043c00,0x280683811204000,0x101a843c0002806,0x8101aa0680683804,0x20100221b03804,0x2040000011a00459])
def p10u2d8:=d3 E 4 4 43 (q [0xd0704b07501,0xa0e04410a034080d,0x421400000012f458])
namespace Cp8u4d4
def R:=k1 B p8u4d4 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d4 i n:=d2 gh ok
theorem a0:R 0 7 (p [0x6c000000000000,0x3215000000015800,0x8d491091491c88,0xa000000000000000,0x6a28ac9049000000,0x2580000,0xd4415860,0x9200000000000000,0x430440000005000])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d4
namespace Cp8u4d3
def R:=k1 B p8u4d3 p8u4d4 7 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d3 i n:=d2 Cp8u4d4.safe ok
theorem a0:Q 0 [0x1,0xa8a2b0c10c000000,0x282eab8,0x8cc5945758a0f580,0xaab158,0xac9630e2b0143044,0x5000653715,0x83392c75c03c04dc,0x3043000000000000,0x529b55526526d,0x2557536060280001,0x58000cac564b2d8a,0xc4dc552c00000000,0x20c560ce04e3a,0xe0301c8558001100,0x4189b8ac060,0x4e3ae02b2c30c11c,0xc214205840000000,0x14aa08223098ac6,0x608208390ab002b0,0x418338ac09,0xc19c060292c32c10,0x42840b0816000000,0x2caeca13098a1,0x31651414b0000000,0x332c9604e4b027,0x2580a4b0cb0411cc,0x2398428000000000,0xbbb761418cc5098b,0x8a0a58000000000,0xd8630e3ae3ae04e4,0x3014965920820584,0x2844b00000000015,0x5041041165161041,0x4b000000000020c5,0x60302f2590c072a2,0xaa0559641040e45d,0x7c565a898aa263a,0x898aa924900f0149,0x240a15242a053a81]:=by decide +kernel
theorem a1:Q 16 [0x43044,0x50000180e5,0xb0070271d700f006,0x6e19208000000000,0x2901db693a3,0x26d2557406060280,0x15800064072d9a,0x396c5600e00d2c00,0xc07007,0x70271d70190e42,0xac00088000001a03,0x8038038038138eb8,0xac92c3040b08161,0xa10000000005203,0x180c5613158cc56,0x80e1c8558005800,0xc0700700702,0x7067018034925960,0x8205842844b00000,0x144eeabc2613,0x14262ca2c2960000,0x36270ff0270,0x2702725908750a09,0x428250a09428250a,0x6a482080a9100000,0xa29000028140028,0x140a05c43144e055,0x9041042e45d0fc3f,0xc21a263a898ea263,0xb2292409c252493a,0x85490a8542a14d4b,0x2c32169000000000,0x28000a00a295410,0x49949841041052c0,0xca6e2,0xb067258eb81780a5,0xa9a6ea680000032a,0x820b29b665861041,0x4134d0821800000,0x569b04,0x126526104115368d,0x188612233cf22280,0x2aa,0xaaa93293bb255141]:=by decide +kernel
theorem a2:Q 32 [0xb000000000003,0x4b06f2587f92c564,0xa860880000000023,0xa592c09c09c9601e,0x4d9c12490000000,0x4b29cd26,0x4e8c994955d940c0,0x500000000552a49c,0xd1a962b2582f4b00,0x195706f0,0x270270270192e42a,0xc000000280032ab9,0x2c17c09c09c09c07,0x398d960a22e41bc,0x87391452296417c8,0xa29104c426202282,0x2004264956496182,0x1423984730800000,0x29f1baa70984d,0xd0988c109cb90ab0,0x2800655c09c9,0x3c09c09c0604cd4b,0x24b2169000000000,0x28000a00a290180,0xc064abc984905d85,0x2c00000000000003,0x1cb600e04e3ae05,0xe4292ccd35666800,0xc06030180c0,0x61b89c30c209b09a,0x6849040000000000,0x30180c064c,0x4c984904501a3467,0x9a48848e44500000,0x180c0,0x603244e4eec95458,0x5945158648200000,0x16176d,0xa406287c5758a0f5,0x8000000000000301,0xc01cb61fe30e2b21]:=by decide +kernel
theorem a3:Q 48 [0x105966,0x4000000000000000,0x866b75566b018208,0x20d23306bcc205e4,0xbcc9b8d20000000,0xaaa73f18,0xcc06aaaaab4826e3,0x88c124b000000000,0x5208cd515a,0xac5603158cf1079a,0xa9400a40000000ca,0xc5649e00e2b1580a,0x580000000000c6b8,0xac09c01c19c0605c,0x1a16599000000000,0x59ace693b,0x6d555555198cf320,0x12a9272d,0x4ac562b066960000,0x1062b0670,0x270070180e42ac00,0x8800000020c03c5,0x60302700701542a0,0xd6560a6322b25b24,0x92496c8ac924920c,0xc405402202280406,0x40bb29649642d200,0x50001401,0x44b2baa7255e4ca4,0x82eca96000000000,0xd2c9604e04e4b,0x2f254b33aec0000,0x1a5cabd2eb13d2b,0x20b32b2c84904000,0x12cae,0xaac9899329208b2a,0x6424524524722280,0x4b2,0x9cfc6489c9949545,0x94d4515824920000,0x16576,0x545aac50f8b28a0f]:=by decide +kernel
theorem a4:Q 64 [0x468c430914,0x91c88a0000000000,0xaaaaaa4ca48,0xc954504d4515860,0x9200000000000000,0x141755c4662ca28,0xc54dac000000000,0x5558ac564b0071,0x580a4aa548410410,0xa42aa684104853,0x12ac858048049049,0x150050c11000000,0x14001935c560ce4b,0x713701c8558015,0x800000020c19c560,0x4e00e0301c0d6400,0x35900d659cae35,0xe559ac0781041041,0x34d340a8208d02a3,0x5326b26b65504165,0x566b018208209ac8,0xcac5,0x60de00e2b1580e42,0xa0000280000000aa,0xb158ac17c01c5602,0x9600000000000064,0xd71583392c01c4dc,0x403452001580000,0x4aa49cb52b1583,0x38aac00000000000,0xcac564b2d8ac5605,0xcd34d3720cea4160,0x140000c40031,0x1ad5754e6b0182,0x820820a180ac000,0x5000031ae2b02,0x700706700f016452,0x8209914ac8338d79,0x5cabd40781041041]:=by decide +kernel
theorem a5:R 80 10 (p [0x96199675cce00,0xcae35e94d603,0xc9b641642e69a104,0x9000000000000000,0xacd60824ca4c208,0x2283cdc304900000,0x526b55,0x526526d255741e06,0x28000158000cac5,0x64b2d8ac03c55959,0xed82082c680c9b95,0xcae94d603cab20aa,0xab26e46b20338800,0x340b95c6bd29ac0,0x7936c82c81cd4b2c,0x9216900000000002,0x8000a00a29541049,0x949841041041a6ac,0xb320d00000000000,0x53482cd60b94d,0x60305a6c560d2aac,0xdccbc3618614a55,0x4a6b01a571af2b95,0x69ab2cb1a000290,0x29000a400aaa7,0x394d603555555a41])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp8u4d3
namespace Cp8u4d2
def R:=k1 B p8u4d2 p8u4d3 90 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d2 i n:=d2 Cp8u4d3.safe ok
theorem a0:Q 0 [0x18e62a,0x2e0559641042e45d,0x43e20f176898ea26,0x3a898ea92290ff84,0xa492150a92750a85,0x4280c060301f257f,0x3bbe407159cc9398,0xac524524e67b92bb,0x5dba4aecef5d9249,0x2492492492492480,0xc076dad3d1db6daa,0x80e108302940b080,0xa91873a742882,0x4c37c1209048241,0x2090000282400481,0x40a090180c076fa1,0x3f5d7e8349ae0ba4,0x1748b88b482e9757,0x6e8add24cf249249,0x2492492492490180,0xc076b4c2633198cc,0x101c3498e88a88a2,0x8a28a897eeba88a8,0x8a89248a49248a28,0xa28a296f132bf461,0x30984c261394770a,0x4b2c304102c21423,0x98000000000a43ba,0x5396c47143714271,0x4174b0000000001a,0x4bc1de0af09f817c,0x7e01e1d428250a0,0x9428250a09429a82,0x8602a440000028a,0x40000a05000a0502,0x81536a8209329308,0x2092f89229229273,0x248f1492daedd24b,0x64ba492492492492,0x4924929b54105a72,0xc30820820e218a43,0x8156590590b91747,0xf83bc21a263a898e,0xa263aa48a41be129,0x248542a48542a153,0xa9b4da6c67ccbcee,0xf901c5643248648a,0x490c9218ce490d76,0xe924317c86492492,0x492492492492aaaa,0xaad396db55553608,0x2d818a3984004054,0x8c15d3a104202609,0xe090482412090480,0x141200240a0504,0x820a6d5f427ebac1,0x7111c5789cc9159,0x273a4e78ba49cc95,0xd921f92492492492,0x49249248208cd569,0x84c6633041041c43,0x7445445445445442,0xf745445118a89248,0xa49248a28a28a2cb,0x2cb284c261309cb2,0x8ec11584e88a88a8,0x8a88a283ee8a88a2,0x3151149149149145,0x145145861dddaeb1,0x98ec270c3083482e,0x88a88a88a88a281e,0xe8a88a8ba88a4924,0x9248a28a28a28208,0xea8208ee5861041]:=by decide +kernel
theorem a1:Q 16 [0x23a5074ecf,0x4bb03baffd2ea0dd,0x11ba2374468341ba,0x832d88dd75d75d74,0xd6afbeab3580c104,0x104104d79d2fb8a6,0x1b06199949a7341b,0xdf10710710710710,0x71070e71e7924925,0x30992484c15c9107,0x984c77db66bf9fc,0x633018cc66db80e8,0x3799ce939d243798,0x2de6eb9cd0673419,0xd760b41a0d06734,0x196d06733996ce60,0xb73d5552693b6d55,0x555519820b60628e,0x61000015231c74e8,0x4144098df8241209,0x482412000050480,0x9028240a082dbab,0xe84fd01820a4b24b,0x410a102c2058000,0xac7bad788d,0x4714c7143714174b,0x32cfc5f,0xe2bf1a785fc0be01,0xe1d428250a094282,0x50a0942b28248202,0xa440000028c40000,0xa05000a050281659,0x5d55925b932920b3,0xe2b245158a48a4b2,0xe2aedd75d75d25d2,0x4924924924924924,0x996555aada713965,0x69832cb8e62b1e05,0x59041042e45d61e2,0xff176898ea263a89,0x8ec924917784a492,0x150a92750a8542cb,0x2a9fe3e4af965e40,0x7159cc9145628ac5,0x24e6b7aedd39ba73,0x75675d9249249249,0x24924924cb2a4d26,0xd3d1cb2a4d596502,0x3005691000000a91,0x8afa44288204c55c,0x1209028240a09000,0x481400481412057,0x556a7a4fd09ba13f,0x4115a8e88a2b1451,0x5115124e6bb44544,0x54fc924924524514,0x51451556abf1a4c2,0x6130984da6084e54,0x9649608239844b08,0x5000000000151775,0x37419ae298e284e2,0x82e9600000000035,0x27883c39e25f0bf8,0xfc03c3a8504a141,0x28504a1412853504,0x9040548800000502,0xb000028140028140,0xa050180c060324b7,0x26124149e9245158,0xa48a4a3e2928341b,0xa4a0c97492492492,0x4924924924060301,0x80da713861841861]:=by decide +kernel
theorem a2:Q 32 [0x21822000000,0x28003353cade41f1,0x7787fc1be37e9529,0x5210410401290ac9,0xa1041214c4eb2160,0x12012412405405cd,0xb1280184db357b2c,0xb08354841aa42ed5,0x20565ba5d521959a,0xcb54ec96c2000048,0x240001209000ac12,0x24524d3e6b35ae,0xe53580d769b99c07,0x370c124000000000,0x14d2ef375c9,0x5bc93dc919dd9dc0,0xc0500002b0001a8f,0x913c59e1df05f92f,0xc8dc20d52106a900,0xb54805aa416d520d,0x35658d14a2180000,0x902b00004824014,0x82412056aaa0b950,0x60355599c141b2f6,0x7a4174d1ecb2dd20,0xb4182d065b4196d0,0x6834190d065b41ae,0xc165b0596c1743aa,0xaa4e53580d554d60,0xaaae218b3f815659,0x410b917677937c2,0x1a263a898ea263aa,0x492497e129248542,0xa48542a750b339ad,0xb719f32f203e5369,0x600000000001993e,0x47f1df8afc39e0af,0xfc855800110000,0x364792fc8de4af,0x15786fc13d993c0a,0xe083082366478231,0x470471770471d82,0x38ec11c9242616e4,0x9208e132411c2648,0x4c24d6a98d566b01,0x820820b21e60d656,0xa63247f22ee4924,0x9177246f24924907,0x884a80440450084c,0x917e35e53ca603c9,0xb65e6cbce3306185,0x6c90e32f38838bb8,0xbb883873883913c5,0xdc9242610e4922ee,0x13245dc26488390f,0xaaa9cd276daaaadb,0x82b2c90c11cc2142,0x5840000000014be,0xe2385c46a38acd71,0x188e5b05f2156005,0x6000000cc0f20f8f,0x3c4fe19f03f8df81,0x1aa408d521d54875,0x521d54841641914a,0x3980000291880002,0x46200a4122902b6d,0xaaeaad0603041041]:=by decide +kernel
theorem a3:R 48 8 (p [0x352,0xcb2485a400000000,0xa00028028a6871,0x1c2e4b5e4a6e494e,0xe82e960000000000,0x66cf90fc77e34f,0x12f84fc03d264d37,0x5640000019abd993,0xd9b3d967d6693b24,0xb9a079a684124000,0x2ba5,0xc46ff92cb928f924,0x78b3b8750a094282,0x50a09428250a6a08,0x2480a91000000a29,0x28140028140a,0x599d50412652610,0x41468c43091491c8,0x8a00000000000000,0x2ba1de6fb92c792,0x8b92438a0b9a8a2b,0xc12400000000000,0x2d8eed7f8bde,0x2b0e2a1e28feb000,0x19abe47f,0x21f8bfc41e0ef00f])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d2
namespace Cp8u4d1
def R:=k1 B p8u4d1 p8u4d2 56 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d1 i n:=d2 Cp8u4d2.safe ok
theorem a0:R 0 11 (p [0x92cb241040b08508,0x960000000002b2ee,0xb7e5b45c537c527c,0x515d2c0000000006,0xb5f18789fc6de1af,0x978278750a09428,0x250a09428250a6a0,0x82480a91000000a2,0x9000028140028140,0xa055dd5711a0e499,0xe491e488ed7e248a,0x48a2b14969c524b6,0xbb7446e92e924924,0x924924924924adea,0x7a5e7fb4cc76990e,0xd30fd9f01f10c565,0xc0ab2c82085c8bac,0x7c61e10d131d44c7,0x5131d524922ff094,0x9242a15242a153a8,0x55dd6f49cf7e4bfe,0x47fe4371590c9219,0x228ac52486b39243,0x5dbabb755f219249,0x24924924924924aa,0xea7a3e77b4cb7698,0xeed30bd4701c16c0,0xc51cc200002a4627,0xe9d0828813137048,0x241209048240000a,0x900120504814469,0x7a4e8ffa57fa37fa,0x13e28b8af139922b,0x158b49cf174939ae,0xdd250f2492492492,0x4924924941cff3dc,0xef6994ed319da60f,0x9ce03e26fa22a22a,0x228a2a26bba2a2ea,0x22a249249249228a,0x28a28a6798e5f96e,0x5794e3b17c760b8e,0xc071593e88a88a88,0xa28a292ee8a8ba88,0xa88a49248a48a28a,0x28a291e438fe3b8d,0xe338ec5f1d81e3b0,0x1e915d1151151151,0x15113dd151151144,0x629249229228a28a,0x28a2387e1b85e138,0x3e3b05c76078ec07])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R:=k1 B p8u4d0 p8u4d1 11 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d0 i n:=d2 Cp8u4d1.safe ok
theorem a0:R 0 1 (p [0xa4ae88a88a8,0x8a88a293dd151151,0x7511492492491451,0x45145238fc6e2f13,0x87c76171d83c7607])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d0
theorem close8u4:¬b9 full b4 (b7.p6 8 4):=Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R:=k1 B p9u3d5 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d5 i n:=d2 gh ok
theorem a0:R 0 10 (p [0x124b6c924924925,0x8d5965aa672371a6,0xb26e34d676d524b2])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp9u3d5
namespace Cp9u3d4
def R:=k1 B p9u3d4 p9u3d5 10 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d4 i n:=d2 Cp9u3d5.safe ok
theorem a0:Q 0 [0x218,0x2200000008005000,0x34d6750d8209a173,0x6d041665661c920b,0x1a6e491a16c32185,0x303824900000000,0x59600000,0xd452c30,0x4b00000000000110,0x6a29608648000,0x28c0000011011,0x1b6a924082150330,0x1300f00a15a473c3,0x3cc64803c0398000,0xa320410,0xa81989401c42a94b,0xc12400e00000000,0x5960920800,0x109000000,0x16c8000e600,0x2914b0c88c,0xb000000000b00000,0x440480000008000]:=by decide +kernel
theorem a1:Q 16 [0x2,0x400000040001a8a5,0x9209200000000220,0x220221959859a,0x4000000001400000,0x124000000003510c,0x6088000000001000,0xa000b2c124100000,0x521200000000,0x1d5390b96596,0x44ddb6c8d4924924,0x92356599c6815040,0xb085413440000000,0x32482c69bb24685,0xb0cb60f819106a29,0x6182580000000000,0x11000352351db1b,0x91a360d8c4208a34,0x1acb3902d6000000,0x24800000003414,0xb0c1240000000000,0x96000000000]:=by decide +kernel
theorem a2:Q 32 [0xc,0xa296492080000000,0x114900000,0x2600000db249331,0x315b01301301300a,0x40000000000329e6,0x9943051815b00000,0xac000500000051b,0x29e6860880000000,0x28000010c0000000,0x28012296496191,0x110000,0x12496582089611cd,0xa8800008800006a,0x2960924800000028,0xc00000110110ca29,0x6486480000000000,0x114b00000050,0x1100001468608800,0x86088000,0x914b0c88c,0xb000000000b00000,0x2200490000098000]:=by decide +kernel
theorem a3:Q 48 [0xd50758013800,0x8000012082468c68,0x58485e800800000,0x160006829618248,0x10,0x8027010c016,0xd17a58609,0x2027000000000000,0x6caa5b226a4b1a,0x30402001bb000000,0x2201a81370002,0x2000000960000000,0x10c0000000,0xd46e,0xc000000000000904,0x34d181a9248240,0x430440000005000]:=by decide +kernel
theorem a4:Q 64 [0x352a860,0xb000000000000c6,0xa2b1a89ace48d400,0xdaec2e436141a,0xdca842d4c857634,0xddb246a4cad91a16,0x5b0c68d712c218e3,0x4626a37600000000,0x3502c2000000352,0xa8d34600b0150010,0xc0000001000a0000,0xd4a9a30440000000,0x40028000080c000,0x1135000000,0x2c000d4aa1802c0,0x5400000001400000,0xdc6800000220000,0x492000000000000,0x468442090020e,0x6a07000220000,0x86088000005000]:=by decide +kernel
theorem a5:Q 80 [0x6511d0c14600,0xfc0000000140000c,0xb2d5329534d68668,0x2680693791a6b0a8,0x1980980184dedb05,0x4d596c81799596c9,0x640eca9ab2d902f0,0xc8030180201b900,0x8034234dd81a3,0x2540548c954804cb,0x2924000832320580,0x8163205a49320a34,0x80010412082081,0xa8d046010d964b2c,0xaedb6c8100d4b2c9,0x46859641234d191,0x4322361b8d95c91b,0x86f953565960dac9,0x6cb2151a00000000,0x34d3553766,0x4d259a682c9a6e67,0x2a6ec0b38d341d4d,0x373395c837a9a4b3,0x5320b28d44158609,0x2000000000000000]:=by decide +kernel
theorem a6:Q 96 [0xc8,0xd358540cc04c00c0,0x2ce4004296404904,0x104284ba60200b2c,0x8492405c11600000,0xa0002800034d6,0x4d46acd955935b31,0x33580c10410760b1,0xaab2b2d902d9656d,0xb64a9ab2cb2641b8,0x6fb06c6db61b21b6,0x5924104021924163,0x4dc92342d86430a3,0x60b834d492492aa8,0x5456c00c2a013590,0x642ac0,0x412000,0x278352a,0x8604f01500000000,0x5000010c11000000,0xd5b24925550,0xa8238018550bd249,0x5542a07e00615027]:=by decide +kernel
theorem a7:R 112 6 (p [0x6e4,0x91ac1054aa1c0e1b,0x9b8d359dd3d686e3,0x7a5c1f3410b2c000,0x649326,0xb0a809801819813e,0x3724924c9ac2a026,0x606601db549234,0x600600602601e01])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp9u3d4
namespace Cp9u3d3
def R:=k1 B p9u3d3 p9u3d4 118 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d3 i n:=d2 Cp9u3d4.safe ok
theorem a0:Q 0 [0x2d,0x4000000831580cb6,0x4b2180e40b580000,0x18189b89b80c9,0x643014b5000011c0,0x831580c19ce5c8,0x602a9481786658c3,0x8e002c00000000,0xa0829b54104,0x909920fc10565824,0x1200000002b0ac04,0x22510804e014800,0x1100000dc1062,0xb0672590c03f015b,0x320000b0000102a1,0x96a054a80ba07215,0x6011000000001062,0x6e5b0192c8602856,0x9618608037000000,0x20a6d50,0x412652417930804e,0xad040040102c03,0xe82080b89014e800,0x1248005241200008,0x2402402480490412,0x9600000003031589,0xb80c964301400000,0x418ac0626e4b218,0x800548841015028,0x146201205281088,0x1416c00016c02050,0x28140a0014020102,0x811a0423480f4084,0x4102a04029148a58,0x2391196000c40000,0x580004400880028,0x68212924924e5c92,0x7900b01200100b,0x32492480b60628,0x200200a460074104,0x2016020904800000,0x1201240048040209]:=by decide +kernel
theorem a1:Q 16 [0x6baacb2dae643683,0x691cb22b32d2492c,0x654daa0820830c20,0x8269a89686582080,0x8244045800008c2,0x8aa0820824ca0828,0xd5965b5cc86d9352,0x39665ac8b4924810,0x536a820820d32c30,0xaa52cb0430000000,0x20a6d52,0x6504126104137235,0x1db2c68c30036072,0xb936083a5d0e0594,0x994765aeb90c35c4,0xb08220366877d596,0x703937837820e974,0x3810ea04a0292820,0x92229a82442180b8,0x1031000028040a00,0x140228005008040a,0x1258000000000000,0xc540203389442,0x148a59648600003,0x1000000000011041,0x7550bf1b16516104,0x14824683751aa482,0x4000a82080426c4a,0x21009a8a58218600,0x2200001,0x5db410458459410,0x59452cb0c1000000,0x110082ed,0xa0822857165161c2,0x8082002008464111,0x142110a48188000c,0x40205000a0114002,0x8a7b008045040a91,0x4b0c10c000000000,0x82eab88cc,0x5945841059452c30,0x4300000000016000,0x1101100105db4104,0x509e2c208269a4bc,0x69a69a6b3a820820,0x9a9b36d041665661]:=by decide +kernel
theorem a2:Q 32 [0x6440d84,0x9496c925a24925ce,0x492e724920124800,0x8288088088280000,0x500000830196c96,0x4315809a8a586486,0x22000,0x105db4104594584,0x1052000000008315,0x80cb64b2180e142c,0xb20822d03917447c,0x5628a2762b015549,0x2498c05249d40a15,0x242a050000140000,0x418acb9c9643018,0xa580000000c0c56,0x8780c9643014000,0x1062b0197392,0xc8603b2b80b32c86,0x4903b23b2b960b64,0x55b56591b950da49,0x2d936b0a08410005,0x881523204127522,0x5823000188a40a2,0x9000a05028140a05,0x2814d0a8d8294c8,0xac96c8ac92491492,0x4903f880c9040408,0x401910361416492,0xd924b54924924021,0x3248009888088089,0x8e142cb208207231,0x58a28a22aa049524,0x92630149240a1524,0x2ba7b40a75d6496c,0xe05b391673399d59,0xcce6733ab3837837,0xb6db020a32a6d504,0x146104144b4854b2,0xc300310000000000,0x828c22354104,0x594104d259b8e66e,0x459cce371b99cce3,0x75659671bb6db020,0x820a6d5041465461]:=by decide +kernel
theorem a3:Q 48 [0xb14b2,0xc904000000000000,0x10c203b4909920,0x3261241672651db2,0xc861900343807806,0x680f04f438165265,0x1d96a6ec303712f0,0x6c6210475659d0e0,0x1e16e680f0a7d0e0,0x52006a19d7049040,0x40066c200600602,0x62100e1404100001,0x42320888a9048524,0xa40005209028005,0x28a0014515e0502,0x8b08140000000a21,0x8600e5b027218c38,0xe142cb2085c8a11,0x8714511750a4a8a4,0x90570951242a1524,0xeba92745850b91cd,0x60000000068600e0,0xe00e09f90c052d4,0xd8600e00e0,0xe09790c05000000,0x50218600e00e04e4,0x31d701480001b0c0,0x1c01c01c09c86020,0x15220040548a005,0x14a08804a7422050,0x83000083108140a0,0x5028005028140a68,0xa7c2a172285c2a17,0xa91155390b96592,0x391376cb2d0a4925,0xa491492202869a1,0x292492412f248eb9,0xb01200100b0432,0x4924985010152200,0x48904854881412,0x4205028a1302,0x814509a451000a00,0x1420c0a522054000,0x1ce09f4ec12ea20,0x81281209048a7b04,0x8249000048140000]:=by decide +kernel
theorem a4:Q 64 [0x48,0x44000000430c,0x61c19c09c01c8603,0x90ab008800000006,0xc30072d80381390c,0x5200000020c61c0,0x60ce04e43010b308,0xe609028028240a85,0x24483bd3b102610e,0x4048240048240048,0x2412090482400482,0x70a2841014220014,0x232040548a405488,0x1d600600140e702,0x8140028140a05028,0x156607786560a3ae,0x461c914264b64922,0xee48212a40244ec8,0x21313b2012106821,0x8c105073c8ec96c8,0xc3924922924920df,0x1019208080040208,0x282c92491492492,0x402132084882c800,0x8288480104140000,0x200003300060002,0xb001000000000600,0xa00000200d701410,0x4924100809800604,0xc04c9249249007,0x2492419e80a14104,0x900aa02624428018,0x9d8a492492492492,0x1ae00ad04000010,0x2c19e82080714053,0xa000492001490480,0x20904800920924,0x17804d259b8e66e4,0x59cce34d373399c6,0xeacb2cb26edb6c8c,0x288c701da0301a30,0xa209a6acb2dae673,0x26a472ccb5914924,0xa917e0301c30d203,0x861841372cb2db66,0x71ab2ccb59149249,0x185101c30d203442,0x688269a90cb04104,0x1048848800008828,0x80c9849019213261]:=by decide +kernel
theorem a5:Q 80 [0xb6640000,0x6214a893c9504d,0x4d4a81c85580440,0x665847e4b0,0x270272580a000000,0xa06964b2581392c0,0x9c052000002200d2,0xc964b0272583fe04,0xf215601100000001,0x99611792c09c09c9,0x6020015221000540,0xa00518804a08a042,0x20505b00005b0081,0x40a0502800500814,0x20468108d243d02,0x11040a8102a05229,0x608e446580031000,0x16000110110000,0xa1a084a49249083c,0x920ff900b0120010,0xb0032492480b604,0xa9102a0000017254,0xec20e82881281248,0x4c12090482490000,0x4814000005b03141,0x52307fa0828,0x80b0104824000004,0x8009200240209008,0x4960000000000000,0x432d0eb00301310,0x8052296592180000,0x310000000022058,0x5db5d60314262c22,0x82208024a4920924,0x19c92419c9248048,0x20a20b20020a20a9,0x14b0c90400000000,0x2c2edb480,0xc5098b08a0b28a58,0x6482000000000088,0x1101100585db690,0x18a3dc5845052d82,0x920000004400077,0xc840cc04c00c4201]:=by decide +kernel
theorem a6:Q 96 [0x32ca05e596,0xdb33b2cb22d665a4,0x9248828cb2cb884d,0x109a32aa52a52c32,0xc000000310000000,0x4b2cb2e20e21309,0x84e594dc8d476db6,0x180410d2e974ac84,0xf04f4b81092c0000,0x964a02,0x60260262500a452c,0x924b000620000000,0x440000b2bb284c2,0x6284c59450522961,0x9642a00000000003,0x1000088165765098,0x4c5098b28a43d241,0x1a0d1b249001012b,0x3280989404c4a010,0x2301000000548927,0xb849284884813240,0x492000090280,0x9028240a914b049,0x2400000000000000,0x2caeca13098a131,0x65141c2808044000,0xa91155722145492,0x5111412700000504,0x8a7b005028028a00,0x140a05028a4dc000,0xa34b02725813,0x92c9602ca2964924,0x8000000000000220,0x1657650984c525e,0x2ca282914b049240,0x2c,0xaeca13098a131651,0x41c28080000440a9,0x1155720492149511,0x1400000282453d80,0x140a00140a0515,0x6582092000002200,0x964a026026026250,0xa40000008800096,0x592c9604e04e4b01]:=by decide +kernel
theorem a7:Q 112 [0x900000,0x110000cc4e2b0b3c,0x963ae00780e42ac0,0x220000000020c062,0x4e032590c071cd02,0x52dbd740814104a,0x4128102926a0910,0x9202a031000000a0,0xa00145000003a81,0x280a4a082488a6a0,0x9109202e040c4000,0xa01028028008a00,0x14020500864128e6,0xa00a1502a14904,0xc79c514553b20241,0x2090482412002412,0x241200241292a8,0xc12155642082415,0x89d5991b00900920,0x10210b8514202a44,0xa11900a91092,0x2a440a31000188a,0x40a0502814002814,0xa05643cc6c80531,0x9259127256e49248,0xbb9215f924921571,0x98a084810013154,0x2a0d58298c8ac924,0x91456449c9042648,0x440450084c453c4,0x6590141649248a49,0x2492082884c80480,0x84882e140410000,0x42320888a124852,0x40c4000620102802,0x8008a001453d8040,0xa285700a02850d04,0x4900b13a10501310,0x3149249249249244,0x4b4854b24b003100,0x2ca89,0x4796514262ca282c,0x92d605acc8673200,0xc400000000000023,0x2a20cb284c26884d,0x194d3512d2c90400,0x1008b0116000022,0x4fd1949949099329,0x20b396596db33995,0x9645accb49249195,0x196597109a213441]:=by decide +kernel
theorem a8:Q 128 [0x30c72412c90341a,0x8669504141340340,0xa07215ac00000041,0x8338ac09c01c0602,0xb1430492c0000000,0x8233545,0x6131580c10410500,0x6065b027007018a,0xc052400000440000,0x4183391b8138038,0xc072152d8802b00,0xa00000041833,0x83381380380c0721,0x5600560000014000,0x1060ce2b02700701,0x80b204a8e6100056,0x810482c130471450,0x4681881209048241,0x2090012010480480,0x41201201352351db,0x1a96a30411c1b18a,0xd46acb3a5d2e9595,0x5e14fa5c0a452c32,0x232c000000002c00,0x880057aeeab88,0x22ca2bac501e232c,0x809292482490bbc9,0x216792492082882c,0x804800828829a8a5,0x8249200000000000,0x8800595d9516ab,0x14bf8b28a0a452c3,0x490000000000000,0x20baa8208b28b,0x820e48b58000000,0x1a592c962ae09f9,0x2c05240000b78000,0x66272b70270bbc12,0xf3970158a4a3c324,0x932c16f000005000,0x280022e2657d,0x26484c9099213241]:=by decide +kernel
theorem a9:Q 144 [0x2a15,0xb05319159249229,0x6c8ac92410150091,0x10080c421c32c85,0x8298c8ac9248aa92,0x49208331018a0110,0x11080898aa1500d8,0x67d68ec8ac924924,0x56080c9028245044,0x1964264d925b0492,0xd924924833024024,0x24542a1686c32f2,0x4b6492492d924920,0xce2522522521a63c,0x1a6c360643209a8c,0x8ebb2492d901b641,0x9c19c8db90c38ce4,0x920305920b0182c0,0x4d259b8e66e67338,0xd259a6e67338ddab,0x2ce376db60414696,0x3354660304104147,0x34854b24b0000011,0x820b0,0x18cd514260820826,0x9ab2cb6bab391ab2,0x2b32d625a49254d2,0xc66a8208ac060820,0x82cb232c05c10000,0x488043000000a406,0xb54104909820820,0x9b96596cce651ab3,0x2d621ac924902082,0xd5041c4262b01820,0x9a91b8e469b91a0d,0xc4b0822cacc0ad06,0x5934104d199b1b65,0x563301820820b273,0x410c92c000000110,0x208ced15,0xb6c5558208209a73,0x430492c000000022,0x2c000015800823,0x3b456f1c56030410,0x41d4e68649258000,0x2200000000041,0x19da2b098ac66082,0x8280ad041648019,0x82085404c00c0201]:=by decide +kernel
theorem a10:Q 160 [0x9000000,0x831583383fe04,0xe00e029200000001,0x10020524e028a7a9,0x5428148000000831,0x583381380380c072,0x152d480004400000,0x8306fc61c060,0x4e00e02800000002,0xc560ce04e00e030,0x1c85580002200000,0x8303fc56030270,0x701115406704100,0x8f3415359652469b,0x3100000019800800,0x8063d25,0x50812c5564208241,0x589d4ce8c8480480,0x49008148e3ec43c0,0x5890410481d91d95,0xd364b644d3565963,0x524964a8559659d2,0x2b25b2492496c8ac,0x924920ce48da8044,0x4504867e432e6aa,0x8c50cc200018a46,0x46e0cc20a286fe1b,0x7188c40cc0ac22c6,0x20000514800d3814,0x6205643cc2c0d86f,0xe496c92492492424,0x250251d11282435f,0x83a0d4a886c36f24,0x4ec9249019159249,0x249019249032cb26,0x8531925b24262924,0x9248042640240243,0x5e6854640294c8ac,0x512722b249224a41,0x18a290108580010,0x2a1506ac1434f22b,0x2492450991872490,0x40540008a010189d]:=by decide +kernel
theorem a11:Q 176 [0x6590969158a092,0x4564924106620202,0x8212229228014054,0xb000000000000831,0x583381380380c050,0x411410592410b820,0x8540202600601cb0,0x4724164b2d4328fb,0xa541050282680681,0x4b000000000020c5,0x6030d7c964301c91,0x58000000020c40f1,0x580c09c01c052296,0x1824800000000000,0x105d54104594,0x584105600000830e,0xfc560ce04e00e028,0x4196c0604e0,0xe0315342170a1b1,0x7c877e440f24924,0x9203243ff24869f7,0x69b0d8191013513,0xde79e1df96c924b6,0x406d924924920309,0x3ae73e484c066301,0xc856b00000000010,0x60ce0ce2ae00e030,0x158a189632494782,0x8c0000140000000a,0x823354909920,0x3041041cb0482400,0x1cc00ac0404,0xc0cc0cc0201599c0,0x28c0028000158081,0x43396a09a01a0503,0x90ab000000000020,0xc19cb604e00e0301]:=by decide +kernel
theorem a12:Q 192 [0x68542d0d897e421c,0x92492490efc51452,0x4064924c1d06a218,0x46c4aea4924861e4,0x21c9249140625223,0x42a3646852991872,0x2b22b2421c924912,0x7c92448e20314101,0x212040a8541ab05,0x11fc8ac92496a84c,0x96c9241018a01042,0x4489d1098818150a,0x858298c8ac924914,0x56421c9040540220,0x20131081542a21b1,0x1bad1d9159249249,0x6c84c8a445f24524,0x468546c0d889e456,0x496c9248a44ec524,0x921300902c52c124,0xb000000000040000,0x208cd52426480c1,0x4104dc8dc71ab32,0x8601040105955919,0xb2131980c1041042,0xcb00000000120000,0x62a1b60261d60,0x1008084080890820,0x52002000000,0x4043f90ab0,0x220000000830c3,0xc560302700701080,0xc0d346342400d924,0x1504103301300300,0x8072156005600000,0x83067158138038,0xc04040208632092,0x2000033000148008,0x48000a000000,0x8188000a0000018,0x196c09c01c062b01]:=by decide +kernel
theorem a13:Q 208 [0x1a6834265,0x34860000002b000,0x5555555dca,0x7b6d55545e73f634,0x500000064d72d,0x8ac965b15889d618,0x2486140000000000,0x2935aaa92932,0x6d25574134600000,0xaab1592cb62,0xb15809b860921850,0xa4,0xd6aaa4ca4da4aae8,0x8f400000000b958a,0xc965b158acb72156,0x18248004dc99cd35,0x659646a372974208,0xd1b0466e44d1b6d8,0x5510c128504a141,0x285468ca3c245247,0x2677543800000fb8,0x40000205000a010,0x280525504804a934,0xd41589d082091a68,0x5a27f514081d93b8,0x21b2b80ab20864,0xeec0ecae096c89a6,0xacb2c6a492cb64df,0x80ab208640ec8eca,0xe592d9134d46e556,0x58d356cb0292c925,0x5008242aac841048,0x2b13ab3212012010,0x81085d95372c821,0xb2b80ab2c82190a6,0x9ab2cb1a6a49646a,0x20aa70281c8a1702,0x85c09a8a675722a9,0xc8a172285c8a1722,0x69ab2db249249249,0x654554dcb2084565,0xa898aa263a898aa9,0x24911bc44e924854,0x2a48542a750a99d5,0x69445445445452f,0xa571511517511694,0x7e23c69145145145]:=by decide +kernel
theorem a14:Q 224 [0x495410182429,0xa6a02b8950820963,0x4249042840800209,0x41043239800a42a,0xa924a00b20120124,0x95ba405401495412,0x90a12ac8410c954,0x2989564234048049,0x256e10150070a280,0x82000488aa1e4082,0x4a02280000050080,0x40a0014020500,0xa4aa548410412000,0x392af559082090a5,0x9cc849d4924ea492,0x54e9034dc6859034,0x8600000000000000,0xaaa7395556db555,0x53f83b6176431a00,0x469a954935555,0x2ab52b93ba4b0000,0xd562b,0x1592cb62b0159649,0x2185000000000000,0xa00a005555552652,0x6d25574134866834,0x8635650348600000,0x2b000005600ac00,0x15555552693b6d55,0x549e0b200c050000,0x28000158000cac56,0x24e5b15891e29fd4,0xc0000000014034d,0x71592cb62b1588fc,0x10c000635c564,0xb2d8ac46f1500000,0x8600032b1592cb62,0xb0f7c54dc30490c2,0x8000000000000002,0xaaaaa93293692aba,0x79c03410c0000195,0x8ac94f2d8ac3af15]:=by decide +kernel
theorem a15:Q 240 [0xdc68000002200,0x1a0c561bf91b92,0xc01c4dac00000000,0x5558ac564b007,0x15809a8a58609200,0x41,0x75504115562c2082,0x10c000000000018a,0x8044a2100804d452,0xc304900000000000,0xa0baae23316,0x514062a6d0000000,0xaab158ac9600e2b,0x155908209058e90,0xa19192e7111cc647,0x3c854998b2412402,0x48042a40aa688aa0,0x2b8208044980cb30,0x2092df082001496b,0xa40000000005259e,0x92a1041200a42a0a,0x9a32542090a532c8,0x49040848040200a4,0xab28208241564208,0x242989564d580480,0x49049015255f8504,0x16d0201428250209,0x40814934d082480b,0x91140000028a4000,0xa05000a05028152,0x58e9521041048029,0xa132c84104c828d,0x1201241248154d6,0x4281595864d80d08,0x2480659659659cb3,0xcc8c0a64564dc8d6,0x632680ce30d02401,0x9900ac8052552480,0x485c953420824158,0x9d64009009209202,0xa00ecae4940b5292,0xbf99534d59659651,0x4c9d181469a00030]:=by decide +kernel
theorem a16:Q 256 [0x11ac800021800001,0x162566b96cb64b2d,0x96c0721500050000,0x64d71596c96,0x5b2d80aa1506a014,0x64f22b24925b2284,0xc8ac8a41098a0124,0x1091231f5048c5c2,0x140000a00000cac5,0x64b007158ac0550a,0x840298c8ac924914,0x5dc8ac8a41015008,0x8092010108564234,0x1a086000030f0000,0x32b1592c01c541f7,0xa9a800000016000,0xc9ae2b0672580389,0xb86dc000014060e0,0xcac564b00715877,0xe2a6a61e8600b018,0x380000000280000c,0x9ae0ce2ff80389b4,0x82091a31a016125e,0xe8001564d6066250,0x309b40a00000005,0x800326b8ac19c960,0xe26e20f3514b0c1,0x2400000000000000,0x282eab88cc59450,0x18a9b400000a02ef,0x1935c560ce4b007,0x1370100000635cb6,0x4b2d96c56028600b,0xc9ae2b067,0x270071370ff9abd,0xd2c304905de00000,0xc4d68bd,0x52466484c901929b]:=by decide +kernel
theorem a17:Q 272 [0x6a05840000006,0x830cfcb60ce4b007,0x13686088000000a0,0xc9ae2b06725803,0x89b809a886000000,0x326b8acb64b2d96,0xc4ae060280001580,0xcac564b2d8ac30,0xf155821921850000,0x2800000002935,0xdb6936932936ba0a,0xc30490c280000000,0x2aaaaa932,0x93692aba0ac30490,0xc280086000001401,0x4000002935db6929,0x326d26d741586492,0x1850000000280000,0x2935db6932936,0x936ba0ec00000000,0x46b56c19a9500,0xd26e028d0033f000,0x5558cde2b2b70,0x715809a8868d346,0xb019f800860000,0x280050000c9ae0,0xce15f80389b3510c,0xd182200000000a00,0x14001935c560ce15,0x780389b80b21e60d,0x6560a6323379224e,0x492296c8a7e49208,0xc8042628e811402,0x3132f356682cd00,0x1405558a,0xc960ef8ac5402020,0x3000000000044031,0x503312875864e136,0x680001400000000a,0xab1592c61c562b01]:=by decide +kernel
theorem a18:Q 288 [0x1,0x2550482012c55642,0x82412712a995990,0x93a8048049049d08,0x1d85cb6441a30086,0xc92c954aaaaa9500,0xd2b81495480485c9,0x5342082429895646,0x4024024824802934,0xfd85c86c28341b88,0x61039a640af634dd,0xb24967a49b23352a,0x1a4de052a504024,0x284c9a3205841214,0xc4eb2c8592085090,0x9209202a4d1d255,0x90090aab210412,0x2b8955990900900,0x92010a1026e18249,0x1a0dc430822d1a11,0x668492c12c74aaaa,0xa9500d2b933a3462,0x1848a48e44500000,0x555555,0x26524064aa28292c,0x76504104cb210413,0x26a3404804904925,0x5e6a4cad91a165b0,0xc68d712c218e3463,0x81cae55e68cf4b80,0x793692cb24001480,0x28188000000000a0,0xaaaaaa8b28a03155,0x4965920820584284,0x4b00000000015504,0x1041165161041c28,0x2082da04028504a0,0x4128134d08248000,0x28a40000a05000,0xa0502814d58d08d0,0xaab1,0x58ac9600e2a01351,0xbb0000000001a0c5,0x646e19792c01c4d9,0xab00000000000c9a,0xe2b1592c01c5625f]:=by decide +kernel
theorem a19:Q 304 [0xd50340000000,0x2806b35c064b218,0x6b80847f92670340,0xa1b672b8d7a5861c,0xe04107048d08d40,0x202806b04106b,0x1288402816504124,0x540000000000000,0x2b541049849941,0x4104d34d219bb32,0x692cd34d64d37339,0x9376659d973e9591,0x9e01e4d9a433710c,0xdcce671a43c6e673,0x38dd4d64d64ddb6d,0x9554172aaadb6aaa,0xa970522965921916,0x1160000200000000,0x55576d555765555,0x118269a6ea69b99c,0xce41bd4d259a9965,0x95a5cd7d919e01e4,0xd9a8a2b0c1240000,0x282ea,0xb88cc5945018a9b5,0x5908209058e19193,0x5f1102c640bc957b,0x399810a920850924,0xd5c258dcce671b88,0x66e648799219b490,0xd666b26b26edb6c0,0xb95555554e603555,0x51e0a450cb2c1044,0x3005685458000000,0xa035555551651,0x55441596596c6e64,0x86b0acdc51692492,0x49242aaaaaaaa2ca,0x280d104dc3049000,0x526b,0x55526526d2557543,0x9a8868600b000000,0xcb7e4b0670,0x71378d456351359,0xc91a800001b5cb5f,0x2b8135b7a5c03c9b]:=by decide +kernel
theorem a20:Q 320 [0x2452c10c90000,0x20ba,0xa8208b08b2820b2c,0x8432405c00000005,0xacd6082,0x4c24ca082082cb21,0xa28000241609420,0x8e28a08d02102402,0x4004900004926b00,0x800927a601001201,0x34d092480a800000,0x56a88c,0xd64ca4c208208269,0xa304901700310000,0xa00a0000002b35,0x82092dbc98410410,0x4d34209202e00000,0x159ac1,0x499498410458595,0x9e4ce46a159c0e35,0xe9618703950410d8,0x6c649202e0000000,0x2800000000566b04,0x126526104104134d,0x64dd593400000993,0x5820b26b66586104,0x1352f841328d3410,0x5935820b32c30820,0x9a95d2591a000000,0x11ad1ac1054aa140,0xe051ac9a6ead9d93,0x4035954105935b31,0x386104104135b3a1,0x8a1ab28628000003,0x100008b000ac000d,0x6a82088e266b0182,0x8209a6eab3d4d06,0x81433ab2caccd6a9,0xacd6b396184d66b0,0x41041490c4235249,0x245084d66b008940,0xc0281340a820994,0x68151a6835935b26,0xb041665861041041]:=by decide +kernel
theorem a21:Q 336 [0x20000000063,0x5c564b0072e70670,0x14000000000418ac,0x19c09c75c06026e5,0x9659238dc99d9239,0x24922924921655ce,0xa8208b0820820b39,0x2286590a82080088,0x16139aa,0x822ca08208269a1,0x490000000000000,0xacd60824ca4c2,0x822a8708d416431,0x4000000000000000,0xb7d5765041761041,0x41412c053504105,0x82c9546b04152a85,0x38134d43014206a,0x44042a652282376c,0x92cf4ddc1054aa14,0xe05669666a00000,0x166ac061,0xae4b218080566b30,0x8245202a00000000,0xa000056abd73,0x5932930820820b2c,0xb2cb2ce59e646053,0x22a58666331bf339,0x93408681200cc640,0xac80520820820014,0x8555201401601208,0x509249202a009a68,0x41248d06a44048a3,0x52382c960963a041,0x54aa140e4ce8d09,0x1091491c88a00000,0x82082,0x4ca4c20822ab0088,0x310410080a02c8d2,0x4100000056000000,0x18800014007645,0x248d416d4201040a,0x57e0828e3a954281]:=by decide +kernel
theorem a22:Q 352 [0x328a586486,0x110,0x585db69198a4bc5,0x8450400000000155,0x62b1592c61c56039,0xab000000000046b,0x56c19a9500d26e02,0x8d40000071e00019,0x35c560ce17780383,0x380edaa491ad9c33,0xf0e3c16f0e1c0474,0x2b48e78679a49070,0xe01cc00000000000,0x51480c076920324,0x26483f24148d0000,0x418cde0ce0,0x4e00e0301c854b53,0xa800000000000106,0x2478a7e030270070,0x1d75468340000000,0xe60035580c9643,0xd70180a40000000,0x8de6b8ac960c,0xe0ce0ce029600000,0xa00011000865a06,0x6093801885028608,0x80000000000c9ae2,0xb06708fc01c4dc05,0x6582482000000000,0xa40561ac0cc04c00,0xc02700a400000000,0x6ff2335c560ce,0x4e00e01f80ad900,0x1cc000000040340,0x396a01a09a02e815,0x4a5860920dfc0000,0x189ad8f,0xaa48cc9099203241]:=by decide +kernel
theorem a23:Q 368 [0x1229619619,0x1000000000011000,0x105d5410458410,0x71976436cb248208,0x411ad2ac8cd4a80,0x693781c920b1a6e4,0x91a16c321851b3a7,0x9bba49b31b52a16,0xe837e04249000000,0x35c543,0x6c04c00c06700859,0x6000000000000003,0xd78a80987580be85,0x6964925800056000,0x158000a4d68,0x35456131580c571b,0x73e0a46eac9ac9ba,0xb2c8c80081a686cd,0x54105935b32c3082,0x820a41000d34606,0xa492090002ac9ac0,0xcc4a006136014000,0xe5c0c6b8ac960,0xe0ce1df833069a0,0x9a94901924877e49,0x24924919452c3241,0x88,0x2c2edb4b6c52fe2,0xc22826a296182580,0x880001,0x7a6edb8c6c594515,0xe282b1430492c000,0x149ac,0x66a8ac262b018ac6,0x78826a2960924800,0x28c000001101,0x102b6f75268b78e2,0x8f714278a09a8a58,0x6092000000000000,0x14176dc4662aa,0xc584584000000003,0x1ae5b2596cb62b01]:=by decide +kernel
theorem a24:Q 384 [0xd599cb1a05410a1,0x2d02d1000000000,0x96576511d2dd17ee,0xcb88292c92c10473,0x896854400004400,0x1406ec203018a4,0xfc58510525961820,0x81610a8e68800000,0xaa8208208b28,0xb08209a6acb2c911,0x4dd99db220b4924a,0x3492452450b2b5f5,0x4104584104105965,0x2286592228410011,0x58000000140140b,0x82d504116504104,0x1372cb2c9114dd99,0xcce4416924924914,0x9140820b54104594,0x5841052592582085,0x816816880000880,0x2aa0820822c20,0x828ca92c92c10473,0x896854400000000,0x554104104594105,0x184d599cce405410,0x2c21512d10000000,0x6aea820820bb2b,0xb0820b2c84104ce4,0x2142410a1249d78,0x401af02251080502,0x957834d59640d000,0x188000188000ac00,0x820b96184104106,0x954d4b2485c56000,0x140028000a00c,0x5504126104104116,0x5352c92171580000,0x28000a00c550,0x412650410411610d,0xa5964ebc5690000c,0x40000140005001ad,0x5041265261041041,0x58a5824960000000,0x16596524,0x26284c594907621e,0xc9246e3500000102,0x926082a550a07277]:=by decide +kernel
theorem a25:R 400 4 (p [0xb1c85cb2cb226e4,0xcec8d49249249216,0x596545d2c518e2ca,0x882914b2c90c8800,0x8800002c,0x2eda03018a51c585,0x1052296196191000,0x110000010,0x5d54104584105195,0x526a172cb2c89bb6,0x4cec924924924082,0xa9d5041165161041])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25))))))
end Cp9u3d3
namespace Cp9u3d2
def R:=k1 B p9u3d2 p9u3d3 404 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d2 i n:=d2 Cp9u3d3.safe ok
theorem a0:Q 0 [0x14a140a8502a440,0xa913514561821800,0x54d,0x820bb68208b28b08,0x2087521450850821,0x4d405c2308218014,0x5200028a490e7028,0x11814520000020a6,0xd504104126526104,0x13437f0a85c8a170,0xa85c8aa721455965,0x8dcb2c8d49249249,0x20410414daa0822c,0xa2c2082050124450,0x8288202a44210002,0x8240000000a05028,0x140041e550412650,0x412610416435f0a8,0x5c8a170a85c8aa72,0x172445596d72c4b5,0x932902d249229245,0x21433c10536a8208,0xaab1610410234884,0x431c2fd0a0542815,0x22914b2c85146000,0x310000000000111,0x6104175504116516,0x104154e45539142e,0x450b9154e42e5964,0x88a6e59646843a49,0x249249020820a6d5,0x41165161041342d,0xc1a69a29a8cd6086,0xc75d924901fe406f,0x80af2402782c260b,0x470594c92480829,0xb54105369b00f961,0x841072229ec0aa90,0xb2c82c858ea26228,0x58ec75d914512492,0x4924810410537682,0xe32c30820e14041,0x152200524445084,0x29028240000a001,0x40a05142bc0a0514,0x29c0041e5360824c,0xa484f930820e4513,0xd8459442cb218ac9,0x1a425e22911423e2,0x28588c8a44455124,0x9e9249149228104,0x584c768208b28b08,0x209a8a2cf6113511,0x8d8cc10d08794c76,0xb1182c4603fc924,0x82316492492411c8,0x82634d98ed04131,0xcb0c208210605291,0x2a081600501dd3b,0x1bd0a5042024906,0x7048141209140000,0x414daa082083,0xef2e18410402f814,0xa08002a44280ae82,0x813c0b011c40012,0x4800900504800120,0x5049207e0829b541,0x7d96187d0370410,0x8302948841001402,0xf4ec027410420141,0x2090480002450000,0x90414daa082083e,0xcb0c2082e80f8a48,0xa4ca2aac91491490,0x4501700fc4994509,0x922926324762824c,0xbef2fd749f7d0077,0x4124264ca4ca48ec,0x92491d920920923b]:=by decide +kernel
theorem a1:Q 16 [0x6140410,0x1423208944450,0xa0900002814,0xa00a05261e6d018,0xc90993092093085,0xd802b48815047300,0x838e9d837e80ad4,0x41024120914f6090,0x48a000000043080e,0xdf407e80fd187861,0x8410bb0104001522,0x41b74144054e840,0x249000028240000,0xa0986101dbe80fd0,0x9c30faeb8410bb00,0x560502a0800208d3,0xb06bd05104050482,0x4120000914000086,0x101dbe80fd01fa13,0x8618417469c52452,0x42628cf922922930,0x8aeb197a4918f142,0x7c8a48a48ec58490,0x9fa30feba4fbebad,0xd8491d9213247648,0x4c92491d93093092,0x3002080a1102a45,0x310094e8440a29,0x5b0830284180,0x5028140a0502814,0xa4aa0820824ca4c,0x21d4094104094886,0xd041015223000014,0x5200005028005028,0x914410536a82093,0x2930820820aa722a,0x9c8a172285c8a445,0x54e42e59648e14dc,0xb2db12d249249248,0x1041044fd5041165,0x1610410106c43529,0x5de49059e49055e,0x49051c0020160260,0x160a649249010595,0x4105917f665861c2,0x8596410a115a0bbc,0x51444c11a9221612,0xa248542a48542ba2,0xde941188c1079b41,0x799618794d8209a,0x8a2cf61135118d8c,0xc1863298ec162305,0x88c11bb059e49241,0x1c46492492411c80,0x826315f31da08263,0x9618410416c04100,0x54885055d041015,0x3a20000241200141,0x200240a00249041c,0xd754107d96184104,0x10420c0a52210400,0x1053d3b051d04144,0x504824120924000,0x120900000904112f,0x54104107d9618410,0x52a4aa890820826d,0x3a39427e0142f226,0xecaacda3d4a8555a,0x39b6d4635551caaa,0xa31db6864a6b66ba,0x318e5912fc24ec82,0xe472391c804123,0x91c8e47209008e79,0x4d80790403c8239e,0x447cd4510eaa40aa,0x902a440aa9356673,0x20d02a0581502d11,0x1702a15110f02a39,0xa220e00000000008,0x29b54104105d95d8,0x41042de915115115,0x17691690ff1510f7,0x1690ef15060be231,0x50628a28a28a9b54,0x10410407e5861041]:=by decide +kernel
theorem a2:Q 32 [0x418148140a820,0x8234ec26f41051,0x141209241209001,0x20900000004124fb,0x4104107d09c30820,0xa15924ce890821ca,0x7421ca741285e497,0xca6c329da3d568e7,0xd69a01db68b57239,0xb6d463e6860a6532,0x5740329a1c94c93c,0xa648e53847239007,0x23904824723904f2,0x304f308e4723904,0x82798413c8ee11f8,0x8bb02b827a1d7040,0x413090294c8dc730,0x4f400ca620239909,0x4c8be7b3d9efa339,0xefa039ecf67beb4e,0x3e833d9ec9019ec,0x267b3d9ecf7d01c2,0x7d867b019ec26120,0x833df489d94510ea,0x158150ac3a9102a4,0x75599cb320547302,0xa39a243e05473471,0x60542a38b0000000,0x7610180dd84060,0x37426ec2e823ce2b,0x151151151745628a,0xc85dd4483c54481c,0x55daed162aec5145,0x1451406038610180,0xc69c270c30820568,0x502a140a8502a159,0x4515864820000000,0x14062c2e,0xdb480c5098b08a08,0x75214508504a0b54,0x5c2309208014000,0x502815923fe05048,0x1412000013080ed0,0x180c984909930920,0xb23ef8542e450b85,0x42e150af21455965,0xb5cb6cb249249249,0xa0316101db480c5,0x98b08a081404911,0x42022080a9148200,0xa09000000028140,0xa05009879b406032,0x4264c24c2482c8f7,0xe150b9142e150b85,0x42bc85c911565b5c,0xb12f659239a49245,0x248a42bac584076d,0x2031467c5845043a,0x81282428a12cd049,0x152210000140ac0,0xa050000281498,0x407680c06484c984,0x9849040a02080428,0xb104904054880000,0x5048000140a29ec,0x28149879b40603,0x24264c24824c3a8f,0x38d75d45d519aacc,0x411d76483af24906,0xfe0dbc906be0b098,0x2c260b0992492184,0x6030180c0603197,0x9c30c20e4453d81,0x50ac2cb2082163a8,0x988a163b1d764924,0x492492492861a406,0x3b6901d21386184,0x1c2808202a440024,0x888a90400ac0a090,0x280050281453d,0x8140a29ec0261e40,0x603019231e48ef93,0x920e142cb208508,0xa1075e2911754524,0x42c254490a854924,0x2a7453dc30f3680c,0x7c84e18791cf841]:=by decide +kernel
theorem a3:Q 48 [0xd34f069a68,0xa6a30321911d7648,0x65f24860f2177c85,0xcf20b0470584c166,0x324924b2cb284c27,0x2ca1309cb2963839,0x114f605588590410,0x44c45131144c463a,0xea92289249249252,0xcbc9a3cb2f213e42,0x72cb8839144f6116,0x510b218a08247133,0xf88a16229114f711,0x92222c9222ff4924,0x92291490b28a66f2,0xca13098a13165141,0xc28590410a114219,0x7c5222ea92488584,0xc892150ae993a492,0x150b2cb2ca1309f2,0x13965965e41c8a27,0xb089a88590410c52,0x3898fc450b1142c4,0x64524888a9249249,0x242ca298bcb284c2,0x6284c59450418781,0x8a000a91000860e8,0x22ff02c2f7882049,0x200009001209048a,0x7b048140965965f4,0x27e84fd09cb2fa08,0x118080000a910217,0x7a0a202a74200124,0x8000240a0000902b,0xb2cb2ba13f426eca,0xe84fd0408c015a00,0xa9185ce82882,0x2c2df0000492000,0x9028240240aecb2,0xcae84fd09bb2fa56,0xfe84dd2d71491499,0x45559229229208a5,0x9e58f89328a13245,0xe4524762824cbe95,0xffaefaefa56ee824,0x84c99491d9329249,0x23b2412476482004,0x548800548a0022c,0xa11411028440050,0xe046001420c0a050,0xa05028140a0524,0x99e1848fc66484c9,0x8408d22112af2a74,0x28150a0542844548,0xa596482391000000,0xc400000000881611,0x6176d758cc5098b0,0x8a08140410242204,0x4104901522000001,0x41200005028a7b00,0x2288140a083caa08,0x24ca4c2082082028,0x204a4924909fe492,0x1378100b008c0805,0x80992492486129b0,0xca646e5329f2984e,0x1872289ec22ca216,0x590431488aca5e22,0x9114a3e228588a44,0x591491230949248a,0x4924524458458407,0x680c06284c584507,0xa02080000a11904,0x44a452000000a090,0x28140a1228814,0xa083cda0824ca4c,0x20820820a1c0c504,0x548800427f41016,0x13bc413a00009048,0x141200240241229e,0xc12482443092bdbe,0x8cfd09fa03861841]:=by decide +kernel
theorem a4:Q 64 [0xc2,0x8080a91000024092,0x42a440a090000290,0x281454270281453d,0xa451000a00a09965,0x9446ab2652463c99,0x49072289ec22ca21,0x6589682091a507e2,0x291150b1142c4644,0x8c45491249249248,0x104104c693041165,0x16104105b0314881,0x5000000b882e9d88,0x1e8288128124a038,0x2412090492000090,0x28000023899e3a4f,0xd09fb4bf461fde5f,0xa082d818a080000a,0x9187fe820a202c3f,0x7048240000048049,0x200240a090288e26,0x77eafb4bf65f5d7e,0x803fa0ae4123d048,0x27d940a4aac7a091,0xe82403e820524fbd,0x9009028000240209,0x282608e28a08d02,0x94e824120904824,0x9558249940048041,0x2090480412090492,0x7ce0904142b24f7d,0x12109558c2081eba,0x741285e4f3d9adb2,0x9312fb2a31f3431e,0xae47ab91cfad3463,0xe5262564f1ca6b2c,0x77e8c78edd9f4722,0x51c89413c98b8265,0x9401c8e412091c8e,0x4720904f23b04f27,0x5f2d6208c0ae04c2,0x2e0820231848159c,0xb71cc118e60c27a0,0x19eb274f3df4273d,0xf6973d9ec767b3d7,0x69701f418ecf63b3,0xd84ba3b9efa13927,0xb019ec267b019ec2,0x67a08309f4766a28,0x875620548875221d,0x489ab3396340a946,0x542a273e0540b47,0x160540b44e5c0000,0x1d96595d9426,0x137426ecae8269f8,0x8a88a88a8bb88a89,0xc7ba89c3ba89bf98,0x788c465b1188c514,0x5145165965942613,0x984e594b5c118a1,0x40a9102a140a9135,0x1456092480000000,0x594595d9,0x4261314262ca2821,0xd48514204a04a350,0x1708c2482188000a,0xc01408c0a09028a7,0x1377000009965942,0x61326524264ca482,0x69b7e150b8542e15,0xb8558e428ab2cb1,0xb96d964924924921,0x5562cb2ca13098a1,0x316514102348844d,0x9cd7d0a054281522,0x914b2145496000c4,0x88000155,0x62caeca13098a131,0x651410ea04a090a2,0x84ca09202a442000,0x28c40000a050000,0x2814996595d09921,0x32652652410ea04a,0x82488aca092080a,0x91000000a3100002,0x814002814996595d,0x992132652412650,0x2348847135742815,0x220542a452c32c91,0x1400000310000310,0x2202205558b2bb2,0x84c26284c59452cf]:=by decide +kernel
theorem a5:Q 80 [0x8d0410485a420b20,0xc8a4d5d800002824,0x6200158048240148,0x2410466aba131980,0xc10410410563856b,0x1c2a270ad0af0ab1,0xcb1cd642bc85a565,0x99c8d49249249204,0x104119aa2b098ac0,0x608208268ac04314,0x730000a3ae851480,0x5600ac0a40240a2b,0x49f02b14930b048c,0x40000041198cc46a,0xb11c6c6603041041,0xc7315c2c0af53985,0x9015a0b239e292f1,0xd42b8ea39930b873,0x521cc992448e6924,0x91cd239a408348cc,0x6768ac262b018208,0x20b22b119830c2b0,0x2bccc92474872233,0xc92415c264921305,0x6bb48f92484c4582,0x8ceda584c660304,0x1198cc10408c0400,0x10a51ce21228e92,0x120904800900,0x904930b048048241,0x4676ba13f406082,0x8208269cd21e160,0x566a3f886c0c864d,0x88ef8a37c76130e7,0x1171d92488cf23a4,0xc924924920208cc6,0x6335696131980c10,0x410416c0c40a1000,0x15445f4e8414409,0x8090482412002401,0x490000010466afb4,0xbf427e80c1041040,0x8c040000568128e6,0x105102602622b800,0x9048009240048,0x2410466aba13f406,0x820820820460200,0x8528e610510260,0x2622780000090480,0x4800904824904119,0xaae84fd018208208,0x2080054884001522,0x8014620128229d08,0x81416c00016c08c0,0xa05028140028140a,0x524f7f9447b5d2c,0x91a72407c0a02082,0x4846202a4424820,0x28240000028140a0,0x508a20000132cb28,0x4c264ca484c99490,0x4d43fc2a172285c2,0xa170a91156390b96,0x592391372db2c4b4,0x92481692452450b2,0x8aabb1a4d16ab146,0x7c5558a087502502,0x5221046a082480a9,0x1000000a2900048a,0x200140a05028209e,0xbaa0824ca4c20820,0x820469108d286e85,0x88a05488150a914,0xb0472232c0018800,0xb000088088005,0x453ef75278c6c59,0x45758a02e02869a1,0x292492440f9243ff,0x900b01200100b053,0x249248cc4d9adb39,0x6eca1794c65d900f]:=by decide +kernel
theorem a6:Q 96 [0x81211a69a,0x6c8bef062820a44e,0xc809924924924041,0x6545d95590994c06,0x826a2bde7b089ab,0xce0d366b01a22e3a,0xefc5d71573e3b098,0x8cc623171e3b2491,0x6fe492492492020a,0xdbad7a8faa08274e,0x1322f0182082d818,0xa3984a300002a8b4,0xe9d18a0a204c0492,0xb3e09048240a4800,0x141200000208cd5,0x41f697e80c10410,0x42cb808004a39803,0x14104b1e098b0f10,0x2602402412000090,0x904824124c2c124,0x800823357d09fa33,0xf466082082046020,0x2b4730820a202,0xb4e8260000241200,0x90480090482490,0x416daae84fd01820,0x820820841814a028,0x1420008afea2bba7,0x420a2028a0504800,0x240a09028009000,0x20a87aa083e95bfa,0x13f4060820b60628,0x200002a462b7a082,0x880b159c00482400,0x4920000504800902,0x820a83aa083e84fd,0x182082082d80820,0x2a462afa08288,0xb155c0001209049,0x200005048048240a,0x829fea820fa13f4,0x6082082caaa9eac,0xb596db233659d34c,0xa8eca9fe059c54dd,0x4bd98daaab233b6d,0x6526caa5354a76eb,0x5957293db6b2a3ea,0xaacb6d91994c66cb,0x6f36d919e517198c,0xd906360e29e6772c,0xa87e059f4a653ca0,0xe53e4a7e94c1c9ff,0xb9c9ef81c0a77839,0x39d37d35cdc7102b,0x58811a15811ac408,0xd6269baeaca068c5,0x1cce699e09429cd3,0x1c0ad02ddd4f14a5,0x18000000000208cd,0x50411184c6603041,0x41159cc567315e2,0x2347f15e297e2315,0xa5b88f14af11e223,0x1588c57496c562b1,0x18ac462319aa0834,0xb098cc0608208231,0x428250ac0ad0a094,0x2b371c4609258000,0x29198,0x208ced1584c56030,0x4104102b08e78841,0x410c51cc2884000,0x1205605609048c,0x4000004119aa2309,0x8208cc060820826a,0x53e15138542bc2aa,0x70ab1c8e78acb2c7,0x35896b3391a91491,0x49149249531b0411,0x9aa2b558ac060820,0x821768563142815a,0x140ac985a15a15a5,0x90a4a4b0000ac000,0x2b00014b6c1,0x466a8ac262b1982,0x820811a08242d21,0xac20b202b4730c8,0x158c400012056,0x2902b04119aae,0x84c6603041041041]:=by decide +kernel
theorem a7:Q 112 [0x1040b00,0x8904a2192dde24,0x5148098432616000,0x524000120900120,0x9555555f5276daaa,0xbc834a4c20812050,0x8912373a7628a,0x4048240000048241,0x2012480aaaaabecb,0x6db6daaabc821040,0x284482510c96df,0x1228a36bc8cb8430,0x24004824000120,0x90492aaaaabecb6d,0xaaabc8afdb6b67aa,0xd8eabb6b5fb5bf2d,0x5fcbad4eef20b4fb,0x4bb47b43b3faacef,0x6f29331abcaa63b7,0x9b4c6af2cdecce63,0x65f31b2bad7b2783,0xcf3cf3c83c8ef9e7,0x91df20f22bfc8218,0x7c62104002da5e78,0x5b18818804c14c74,0x520560b6165c0ac0,0x8c0ac0000a106002,0xd81416c0aa9ea820,0xdac2647e0304105b,0x41621011a023488c,0x4d5d8413281a3118,0x92c8e0902b02b04a,0x44e600005200c400,0x82db5410446135d,0x80c104104d63fc2a,0x271cd138542bc2a7,0x6958e596593b8e6b,0x2cce46a492492490,0x208208cd51584c56,0x304104180063740,0x50000094110b00b0,0x18b,0xc03150130eb00875,0x253a10411a82092,0x2e118028c400917,0x40000a05000a0502,0x81410551d5041265,0x26104104154e4522,0x2a170a85c8a170aa,0x9c91c8ac8ac85c6e,0x596d924924924810,0x41054fd504114262,0x80c1041a68469b23,0xb227649248000048,0xc4f2492020b2ab29,0xcec84ca603041358,0x7c1b89a7386c0c86,0x4d9248c0f213171e,0x630984c15c15c262,0xe3b0bc9248aff245,0x6f9157e020c6d58d,0x8cf2dc2646e03041,0x41c731616055885,0x9041644c75131d44,0xc753a4c8a489d8ea,0x492492490208208c,0xede427c80c104105,0x242582c86313a86,0x2824098919109124,0x963d249249245200,0x860f29da02600601,0xcb202d2303c5248,0xb7f2492082b10901,0x4026314480b06381,0xd6e0994c0781cbfe,0xb602080000a918e,0xa762122009048048,0x4eba000050280050,0x2927b0281410549e,0xd041f65861041041]:=by decide +kernel
theorem a8:Q 128 [0x1850b2c8208b,0x42e45d7df8faf145,0x13b1d88baa4924c6,0x12924ea150a92150,0xaeee6be554f719f3,0x2f203e53663052af,0x9eaaa4566b0f8e8d,0x60d69efc1ad0ac1a,0xd0ac026b050af6ef,0x5ecaaca4c20d2a15,0x54849a543d396d26,0x8c6aaa1979f59679,0x76410f1e9e1c0000,0x2091c877f0012011,0xc8e43bb8043b78e4,0x724bb3875f041345,0x62b0856105da0886,0xd15ea434c9ac9a0,0x944321bab8253a05,0x69d04a74f0000000,0x55555555549cb6,0xdaaaad7e0a2710d1,0x38542bc2a2710cd1,0x58ad659658868dd7,0x3399352492492495,0x55555554572db6aa,0xab5b821221921041,0x12202610e28a4000,0x12090482412090,0x1555557d95556,0xdb55579050af10d1,0x38542bc2a2710d0a,0xf22192b2cb10d1a4,0x3d73399351cd239a,0x40b4924952935555,0x5515a4edb5555abc,0x102ba3b9fa141285,0x4a1412855964292,0x90c2800000000000,0x500500136aaaaaa9,0x3293692aba085da0,0x8242d210ac32b359,0x15a21e640001205,0x600009048000240a,0xd555554e72db6aaa,0xaaab538210400085,0x2448a29013086000,0x24120000904800,0x904aaaaaafb2db6a,0xaaf20aaa9a43c434,0x4e21a270a8578544,0x3c4344e21a270a85,0x78542928dd733993,0x524924924a949aaa,0xaaa8ae5b6d55569f,0x6972190c9219228a,0xc52486e4eebcdd71,0xf6f7249249249249,0x249249499ad55527,0x2db6aaab47b439a4,0x3348668acd8690e0,0x6443487086bb7378,0xec5dc76397c21c21,0x93249210e492421c,0x9248aab6daaaa934,0x9db6aaab3783a90f,0x59ac109d4e6b3135,0x7279210c87248bb8,0xbb9098bb9248bb91,0x722ee2ec985c41c,0x26455555549cb6da,0xaaaaaacce0b2cc66,0xc20ad921c65e724,0x91d21c8bb92484c2,0x1c9245dc2649232e,0x2ed555554e72db6a,0xaaaaab2f82cb3198,0x308cb8fc25921b8b,0xb87c92491d41c924,0x9098437076ff9248,0x8384c6d791970955,0x555549cb6daaaaca,0xeb5eaaa690cd219a,0x6c36064435bde130,0x870864c2e3b0571d,0x908717722ee47507,0x249249248aab6daa,0xaa9396db555593c1]:=by decide +kernel
theorem a9:Q 144 [0x344,0x8b85a1b243e421c9,0x249249207e28a292,0x132492326b6636ca,0x6fb3294c06ca6cd3,0x4d159a4386c0c886,0xc83c916f221e4867,0x9211e08e13087098,0xec15c7608c872492,0x49247d78aaaaaaaa,0xb5b95860355567f0,0x70741a88611b23fd,0x4924923de421c924,0x91476252264d6ca7,0x7b2336652980d94d,0x9a4315c2c0a69b0d,0x81910d8ef84c21c5,0xdc762ee3b0871cf2,0x492421c21c924924,0x9224cd76ab6da939,0x6db6db59dc108204,0xa21800044884304c,0x21c5148090090090,0x2824124c6f824124,0xc2c0a4800008335a,0x4c67ecbea4fd01fa,0x9be41c4316160559,0x6411682cec74871a,0xf1d4e9319f1d44c7,0x50a4a921fe49224e,0xa4924ea153a9526b,0xa6db6de65b6db6d3,0x1821040000560508,0x9122880ae10e40bc,0x482400012092,0x631c004824124a4c,0xd76dbecb6db6db6a,0xbc8268218d91a14a,0x648bf9087245bc90,0x87249248af924914,0xe213141090212040,0xc9ad989f6466c9e3,0x94c06ca6d66225c1,0xab05223e48879249,0x21fd426487792482,0x1314020848913a21,0x313b03cf9aca6332,0x9ca5325729c3794d,0x36c879858298c90c,0xf249245057210e48,0x212a011010098844,0xe35e6de94a603d9a,0xfa17d910ae21b213,0xd68ec908f2492490,0x8721322920fe48a4,0x8b1af0cf4a5301e4,0xdb2a3e6c1b834d86,0xc0c8829a8c17c13c,0x81f843924902f23a,0x43924924920b0980,0xf80792130598c15e,0x5cd6caeaa8b8cced,0xe524701893a6d6dc,0x13410c6c0d8fff23,0xfbc908724922913b,0x1492484c0240c9ad,0x95276636cca5301b,0x29b0830294884100,0x45df11c11a76212,0x2028241229ec1205,0x480482402400000,0x82c9ea820820fb2,0xc30820e140412200,0x5488afdf20160a,0x1251114000002824,0x53d8000005028140,0xa083caa082498b93,0x820820e14041014,0x2200120885251291,0x4800fce090000281,0x40000a05028041e5,0x5041265041261041]:=by decide +kernel
theorem a10:Q 160 [0x3400090280002,0x4090469d8a208124,0xcf38240000048240,0x49201ad5041f650,0x4186104104164000,0x28240246224510,0x2502616c00000482,0x4000120904926b54,0x107d961841041041,0x7215618248014dd,0x26e69ab2cb2351ba,0x77d082346c119b91,0x346db609f3d3afb2,0x3352a01a4da15e21,0xa2710d138542bc2a,0x272329f25e856690,0xd13886439d744e15,0xbb39e8579e6eea7e,0x44868d59e67326a4,0x92492492aaaaaaaa,0x8ae51580d555b3c1,0x122e88609428250a,0x942a3469c709149,0x1d26eecdf8000020,0xdc20c0000a05000a,0x5028166dcd6a9e3,0x326524064a6c5643,0x248735e48b34e2b1,0x667e53e4be65c921,0xc4bbaf37615c8649,0x2492492492492492,0xaaaaaa7bf293380d,0x555b1c1043428250,0xa09428250a052561,0x82480b8500000000,0x255a4d76d,0xa4ca4da4dae8290a,0xd04804a934d40571,0x3a1041234d0b498f,0x514085da61c00100,0xf8ecb6c4bf89400c,0x26f6977c05590432,0x77647621e096c89a,0x6acb2c6a492c94b7,0xa35b23352a01a4de,0xd2cf80ab20864eec,0x8ec43cb25b2269a8,0xdc4359634d5b2c8a,0x4b252be9efd919ab,0x1a01a4da42b40209,0xacb21041202b89d,0x5990900900804284,0x2835e1989400c26c,0x4ab8140a10400112,0x8a24111400000282,0x40000a05000a0502,0x8141079541049949,0x841041076219b964,0x10da53f015659043,0x214d35659634d492,0xc93d3a7b76466a54,0x349b351a5539142,0xe450b9142e14d464,0xde4bf22a9c8a1722,0x85c8a172269ab2db,0x2492492490a08af5,0xed3eae2331651406,0x2a6f4a78b28e6e59,0x42483c8ef44c751,0x31d44c754924909f,0x1ffd2490a85490a8,0x54ea164fcd6a6e33,0xe65e407ca6e4de4b,0xe49e944544544546,0x43e3fc544545d445,0xa623c478d228a28a,0x28b23e0b47aaa5e3,0x33cf9497c0626e9b]:=by decide +kernel
theorem a11:Q 176 [0xea04a08202a1,0x50a286d041248815,0x2c0000028a40000,0xa05000a0504176f5,0x4104994984104104,0xdc7134dd756693f5,0x668fcd34da27d685,0xcd667dcd64d34935,0xdd49d5d6490dbac9,0x2692ceac86cd3566,0xb334d65935aa0826,0xb35c4e5861041041,0x4ac42ed0a046851,0x8930b429b8e26a1a,0xb299a37400000000,0x826b3582,0x88e586104104134,0xd428a000094216c1,0x30b7144102402400,0x904934ee0904930,0xb048240000359ac1,0x7d97da6f8610410,0x410296e99d0a0526,0x97d0a09428149a57,0x42eba8c8525202e0,0x507800000500000,0x502800984566b041,0x2652610410416693,0xd908242d2056832b,0x35902592d8400009,0x4800024122ba470,0x4824d66b0415d,0xcb0c2082bbe9820b,0x2c80000852448a20,0x4a2d82616c000120,0x9048240048241209,0x48241209359ac10,0x7d9618410410497a,0xfa3fa37245245158,0xa496e7fdd11ba496,0xc924924924924924,0x924d66b04189cb0c,0x208323ed0e0b6850,0x4a14128504a14d4b,0x2c92149000000000,0x4115aa082,0x4ca4c20820826d17,0x8c4da2710b620644,0x2d885b5dd0fc7608,0xe3b098ec2d932492,0x132490472492435a,0xa0820831389c3082,0x820eb42e208283e,0x13ad03acc49ff124,0x2d90e490b7047213,0x177249177248238b,0xb26170984c86b541,0x6272c309acd6082,0x82ccfb8820c2123,0x182312491d11c924,0x90985b92482384c9,0x2426126b54104c72,0xc30820820820b200,0x48048c448a28,0xe920000120904800,0x241209009049ad5,0x41f658610410410,0x4153de0534208208,0xb61131d44c75131d,0x50985b9247494924,0x9249235aa082083c,0xcb0c208208268005,0x4804a3988238,0xa208130b64c2c120,0x1200a48000241200,0x24126b54107d55c3,0x820820927de6804,0x814000004804a744,0x8a204a0482412090,0x29200001ad504,0x1041f65861041041]:=by decide +kernel
theorem a12:Q 192 [0x340251,0xcc000005b02130b6,0xa484a74129d76b5c,0x129d04a753ae8000,0x48000243e3aa082,0x83ecb0c2082083a,0xb3d0a09428250a09,0x4281493504124054,0x140a0000000,0x826b541049949,0x84104104d000240a,0x90202616e288,0x2000048141209048,0x240a4800006b5410,0x7d94106184104107,0x563a14128504a141,0x28502926a0910920,0x2a03100002802802,0x80281400002626f7,0xea82092ab2610410,0x41c7342816afeadd,0xa09428250a05256,0x682091480a800000,0x2802814026,0x115aa0824ca4c208,0x2082c80000012050,0x4812288129d04a00,0x48240001209001,0x20904926b54107d9,0x6184104104104d34,0xd341a4a34534d656,0x6c86d264d86c8d93,0x4d00000d029a0586,0xc81b8caa082cd57b,0x32c30820a4104104,0x1290aca4a00b009,0x85492405405093,0xc08944201154f85a,0x9fa974282da14128,0x504a141285488a69,0xa104900000051480,0x140a00140a0502,0x820bd3a4c1049949,0x84104569754a324e,0x9108acb208226228,0x588a16228588c924,0x9224924924902082,0x98d504116516104,0x18042d8820109405,0x824681a10000a400,0x280280280f,0x3eac064b21951f01,0x5b4054284284094,0x9114d4104901502c,0x28140028,0x140a0504178f5410,0x499498410410408d,0x15d0ea442082d50,0xe913504164051481,0x41205048028a4000,0x20bc3aa08208,0x2ecaec2082050101,0x50a1049116209109,0x202c118188000141,0x229ec0a00a000281,0x40a05041e5504125,0x564c208229678750,0x25014502a44208d4,0x548841240514800,0x5028140a00000,0x20bbfaa0820824ca,0x4c20820501040524,0x1211022080a91092,0x6209000028b4fe,0x5000028140041e5,0x5041265041261041]:=by decide +kernel
theorem a13:Q 208 [0x143,0x349f181e5c3c32f8,0x3af05de5bb9a8a58,0x6492000000000002,0x200005a477631f14,0x8f14c9c5b7f145bf,0xa16590410b9196e,0xf1451445d4292a49,0x24c6129248542a48,0x574f6854ebb54fd3,0xe555ff19f32f239f,0xca6f907205ac0000,0xd45f22fe5b7c,0x5a7882f071e03ba5,0xa8000b5f001b44f2,0x2de5a7cb67881f06,0xfe037aa5205e1996,0x3242d7c005800000,0x171a1f8af,0x7372567c940726d5,0xc906705b0314128c,0xa91969e86282,0x880b2d1c12480000,0x4920000924004814,0x93d8240a08313f68,0x20fa13f406082082,0xb2c1209000000044,0x44bcb3f0b2e0c3c1,0x438b1f00be900000,0x2200024742f221e,0x59bc30784ff2c5e0,0x2bad990000580001,0x8aa0f565f21fd2c7,0xa2ff561e813f2156,0x1100000000da079,0x64f21de2c3c2f784,0xef011c58f802b410,0x140b2c5d04158,0x7c51d4e800124800,0x5241200028241201,0x248249b0702d479a,0xe1bd5f467e84fd01,0xfa06fe8280000028,0xccfbc86795ff0bb,0xe0dbc15795ee0b60,0x2080000a1195ee82,0xa204a0580000492,0x5240000a0900120,0x504920830bea820f,0xa13f5d6082082685,0x964154f9352e1144,0x8c5123116bbd1209,0x16b9d12291767c22,0x2a92488b70469248,0x54ea48542a750af9,0xea820820f32c3082,0x82082da14128504,0xa14128502935be69,0xa10490170a000000,0x49ac566,0xb041265261041041]:=by decide +kernel
theorem a14:Q 224 [0x5010488a10405262,0x82480a910000062,0x9000028a00140a0,0x502820f2a8209329,0x30820820b29328ec,0xb5d72186b8961047,0x6c63ab26eac7d2c,0xfafbcd4a7c87f87b,0xf06b875025014941,0x49114d412212405,0xc23031000028a40a,0xa00a2800502814,0xa4c4e57d26238d9,0x3292eb2433c50424,0xb000000000000002,0xafe3a3863717ce0d,0x9c15780c748a5964,0x9200003100000000,0x8816addd73fbdf,0xbd714d7c52a7142f,0xc0a02080a48010a2,0xc41048a405823000,0xa0914f6000050,0x2814014502814987,0x9b58bdb64aac9849,0x845043a812820821,0x4502926a082480a9,0x1000000a29000028,0x140028140a2820ca,0xbaa0824ca4c20820,0x829040d06ea32482,0x400122e6de7861f1,0x78e0d3c0f380b706,0x9a69a9491d924903,0xf249249248c9ad95,0x598db3294c06ca6c,0xdbc7069b0d8190c8,0xa6a323aec924b879,0x941c96cf2cde4af,0xf923deefe4920b05,0x920b0582c16abcd6,0x9beaa738cd0be529,0xf018bfa6eedc105b,0x1040000548927b8,0x492a21228c4e4800,0x9240000a09001,0x205048141053bd50,0x41f4d1fd01820820,0x9a8a582192000000,0x2200005a777,0x637d1693e2dd78a8,0x4e2857e140410000,0x142320888a124852,0x40c4000620902802,0x8028a001453d8140,0xa2dd38149a6fe526,0x238d932923be484f,0x920a452c30490000,0xb4ce,0xec6be373e299f8a5,0x2e284bb28a586092,0x2c00022,0x2200b4beec67e29,0x2e2dcb8a51e2847e,0x140410088005488b,0x71f2088525251114,0x165e000282453d8,0x28005028a7b0050,0x28a0502930f36b07,0x8cc9337261261141]:=by decide +kernel
theorem a15:R 240 13 (p [0x64,0x96ce05b391673399,0xd59cce6733ab3836,0xcb3b6db235de8e4f,0xcefceba8d33d121f,0x4445d12d2152cb24,0xc4000000000000,0xb5ce8e4b88e73c5,0x4c714e7c510f0ee1,0x4504ac4128504a14,0x128502926a596490,0xb480000311480001,0x45c8f02800514f60,0x5028b90e0504175f,0x5410499498410410,0x75d56596d7321b67,0x2472c8accb4924b1,0xc7f9c79afc719f14,0xbf4590be21fe69a8,0x9686582080082440,0x45800008e3ba334e,0x4e2f9296e49c7921,0xee6e5965b6cce356,0x5996b22d2492471b,0xd199fa715e94af44,0xe1d120f342cb20aa,0x7c5752e8918a2462,0x2e33a24122e2fa24,0x522e2ba92490b704,0x6924857713d3a921,0x5dc4742a75dc3f42,0xcdbaa083ccb0c208,0x379f88ace62b398a,0xf1c37adfc2f24b76,0x7ee88cb623749249,0x249c27249249c1f2,0x49c1724d6a820a23,0xcb0c208208385140,0x4100024459bf9020,0x92888a0000014120,0x5028005028140,0xa49af95446332652,0x4064a6c505529658,0x2480000000000000,0x31ad798f7572703,0xc9647247fc90e70e,0xa08514214204a029,0x26a08249603a4401,0x4620002d20000516,0xffc0a00140a05028,0x20cbfaa0824ca4c2,0x820826e46a3b65b,0xc30086acfd2efaf,0xdcd63fc6df87df06,0xf82da02928208248,0x8a6a082480b84600,0xa450000281400,0x28140a0504196f54,0x1049559203041041])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp9u3d2
namespace Cp9u3d1
def R:=k1 B p9u3d1 p9u3d2 253 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d1 i n:=d2 Cp9u3d2.safe ok
theorem a0:Q 0 [0x30a16590410a118d,0xff145222ea924885,0x84a492150a92150a,0xeb7bb23aebf299e7,0x1e5bfc8f3f220fc8,0x5bf2dde106052910,0x2a08160011b9d3b1,0xb7d0a505102496d7,0x482412091400000,0x2dadba63a13fad,0x9fe9b7fa4dfe87bf,0xa03e1b1c0a504001,0x522046bf4104d6e0,0x58d5f10009240048,0x282400480482453,0xdb17ad7a5fa0ffa6,0xcfe8ebfa30feb53f,0xa02e0b602080000a,0x918d3e820a202a74,0x1248000141200,0x240a235a74b7417f,0x4d7fd1cff43bfd0a,0x7f5a5dd68f15a1c9,0x67f159dc966f1599,0xc9698acbe4b2b8b0,0xb64fc491491591c5,0x258fc563724b6c5e,0xe88dd2589dd61f24,0x92492585c960f249,0x24764b0392bfe48e,0xd1dd504125f96184,0x1057dd7bd79e16d3,0x5df5d785ae7ae3ad,0xfb4d6dd6be86b4f4,0x359f59769b4da6d3,0x58f58769b4f56afe,0xaeed335aa0831396,0x1841041055bd59d5,0x7d55dd54f54753fe,0x54df9754bdde549d,0x47d45d43d41d3fd3,0xdd3bd39f94df31d0,0xf96998d35f94cf31,0xd0f94c74bf31a5b9,0x8d2bd29d27d25f9e,0x79e7948fe477cf3c,0x8ef9487e51ff91da,0x3b9accfc664af28b,0xb80c25d368de8ce8,0xbe8aed344f44785a,0x1fa1ba17b4d09d07,0xe8682f4340f40769,0xb4da6d33ff69b4da,0x7ab3f73ef69aaaaa,0xaa4e5b6d5553e704,0xb67bf896cf5f13cf,0x2de3e9e388c9119d,0xfe276e75e74f89cf,0x96f1f4e5ce3f1f4e,0x1cdfcddfd69fa6df,0xe9b3fad3f4d7fd69,0xfbefbefa3bf4d5fd,0xf7d34ff477e9a3fa,0x3b04133f5493c262,0xde0304133732f327,0x31f31769987983c2,0xcbfcbdcbbe86d32e,0x72dfa196b967b4da,0x6d369eacb1da6d32,0xbf6995bb4c10466a,0xd2c263301820820b,0xa55e29229254e294,0xf9229229252e2947,0x943e2493f8ae3245,0xe452476293b923bf,0x49bfd77d77d26775,0xf648ec91d923b247,0x649248ec91d923b2,0x4764bf1325749927,0xd2e061bf03007247,0x23f23722f2271d90,0xf90b9ec83c81c7fc,0x7dc763de3cee31d8,0xef8ebbec73df638e,0xfb1d8ec763b1d8ee,0x59659426130984e5,0x946fc1746dc52452,0x45247628d7922923,0x4e29ec67f9245247,0x628cbf229231e2b8,0xc9f7d18775f7eba4,0x8efd17f247648ec9,0x2491d923b247648e,0xc91d923b861177b4,0x5bc670309c308b38,0xaf8ab8a78a389f89,0xb8979ec49cf623e2,0x2e21ee31077187fb,0x8c761ee1defb1d87,0x38ec763b1d8ec770,0xc203b406030df09c,0x30c20ba1ae292292,0x29229219e29ec91d,0x8a18e17f8922922f,0x216e2b8c91d98c2b,0xc9f7d77d0a775f64,0x8efd09f249247648,0xec91d923b247648e,0xc91d923b04109754,0x106072c308478438,0x3f83b83783382f8e,0xc15c7609e08e07e0,0x6ee31d8178ec09c7,0x603e02efb1d8078e,0xc763b1d8ec760829,0xb5410401e5861041]:=by decide +kernel
theorem a1:R 16 13 (p [0xd,0x4510eaa40aa902a4,0x43a9135667339015,0x2c0a8168bf38150,0xa8bef8151cd1c580,0x3ad1eadea,0xceebeb96ccddd247,0x7459dd08f747a454,0x4544545da45a5f3c,0x545f1dd45efc541b,0x6388cb6831451451,0x4555f5577b77af3d,0xf32f2af23f1b715f,0xd708714a140a850,0x2a440a8535145618,0x2480000000000000,0x57a715a1dd54fc,0x4c9c52371455c507,0xf0ea428a10a10251,0xa80b84610490028a,0x400051492f3e0502,0x3028240000259fd5,0x1d1bcb67ae4bcb92,0x45e48a7920ee6bc7,0xe150b9142e150b85,0x54e428ab2cb1b965,0xb649249249215e1c,0x567753f467c4f3c5,0x2271451c506f0280,0x9222841441015221,0x2400141200000005,0x28140a012cdfca2,0xf96cc7c92a725dfc,0x913f2419d9777c2a,0x172285c2a170aa9c,0x85c911565b5cb12d,0x6d9205a492452452,0x42bb78accea6e8af,0x898b8a53e289b8a0,0xbe0469108bb3bafa,0x140a8502a1522965,0x90a2a40000620000,0x1102bab8acb,0xeea279e39878a43e,0x28d78a0ae1d40941,0x48514d410490152,0x2000001452000050,0x280050292caea5e8,0x8e233072485c912f,0x2433c974f35d1c1a,0x69a29a8cd6034475,0xd9248dff246df8d7,0xf234fc82c260b047,0x584c9248c9ebee9,0xfe9ee75e74ee7ee6,0xe50e3fe33e23e17e,0x8f9114f60554859,0x641042c75131144c,0x463aec8a48924924,0x9258af7e2e5e9de9,0xcf89cfe23efc88be,0x207f850104054880,0x4911142480a40a0,0x9000028028028145,0x7270281453d804af,0x3f29be5b2ef249fc,0x971f2443c9037c8a,0x27b08b2885964314,0x1234b8bc45222b87,0xc450b11914888b22,0x49add2492292488a,0xbbe2b8398d35ce5c,0xb9c51ef1465c502f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=k1 B p9u3d0 p9u3d1 29 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d0 i n:=d2 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x3,0x9dbed767b1d7eb71,0xdabd4e7b4fa5d1ee,0x31da1cfee31d9dcd,0xefb33bec763b1d8e,0xc763b2f95c9e471f,0x8dc5e270f85c1e07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬b9 full b4 (b7.p6 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=k1 B p10u2d8 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d8 i n:=d2 gh ok
theorem a0:R 0 4 0x193=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=k1 B p10u2d7 p10u2d8 4 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d7 i n:=d2 Cp10u2d8.safe ok
theorem a0:R 0 14 (p [0x64c3f930b87c3e,0x1f0b83c2f93c99a1,0x707e4d907b2cb207])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R:=k1 B p10u2d6 p10u2d7 14 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d6 i n:=d2 Cp10u2d7.safe ok
theorem a0:Q 0 [0x3e6b2cb20b2ced,0x8ddb36ce34dc69bb,0x6659db1a6ed59371,0xa4b0be3752583a82,0xa83f03c2f990bb2a,0xda0f640e07659db6]:=by decide +kernel
theorem a1:Q 16 [0x19c8e5f,0xc9e4c6e172f8208b,0xf15f6db32ced8ae4,0xfb4104ae472793c8,0xe3ff58dc4f991787,0xc7e2fcd9a3717e64,0xd659cdb21fcdb227]:=by decide +kernel
theorem a2:R 32 8 (p [0xf59,0xbf36c9bf3669bae3,0x7534beb30d8ff1a6,0xedb62b99d9d49e67])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d6
namespace Cp10u2d5
def R:=k1 B p10u2d5 p10u2d6 40 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d5 i n:=d2 Cp10u2d6.safe ok
theorem a0:Q 0 [0x1b5d52490399,0xdb5db258dc1bd994,0x91b920de596a99cb,0x2d76653399492492,0x492d766533995924,0x92492c92492492cb,0x657b676db33b2c92]:=by decide +kernel
theorem a1:Q 16 [0x18,0xd5924a34b651a5b2,0x1d01ecb3b6cb601,0xf249241b5b248169,0x2d81692492496baa,0x492492469b99351d,0xab269a6e4b3292cb,0x2d53396cb2d754ce]:=by decide +kernel
theorem a2:Q 32 [0xdc9946e4964,0x6e4b63524928cd03,0xc0fd4d5b54924906,0xd63524816b2d7503,0xc37ae59b2ca4b265,0x9ccacd6492596a99]:=by decide +kernel
theorem a3:Q 48 [0x575476ba,0xea17cacddb5d4273,0x4d34d0dd9351376a,0xc9a69a0fe34d0dcd,0x59359669aa9aada,0xcabb5342f05f021b,0xcaed7549234d5b24,0x924925417caeb684,0xfb03ecaa0bb2ada0,0xb296652491a69bb5,0x64d371ab6492492c,0x925764c9a686d664,0xd356c924925b6492]:=by decide +kernel
theorem a4:Q 64 [0x371,0xa6b39264ddb326e6,0x415b2bb5c9240eab,0x64aeaaad96a99c95,0xc93396d59376c96b,0xae5aea69a6b3837b,0x6a1b64366ad933b1,0xa686e6ac4b46b24b,0x59d76daea179ab6]:=by decide +kernel
theorem a5:Q 80 [0x35d72c9249249249,0x24924b2d53392d92,0x492496499cc86c36,0x9b8d371acb3aed5,0x964dd81d76d52492]:=by decide +kernel
theorem a6:Q 96 [0x19f589f92d994,0x9225a5908e91a996,0x76c6e676c0828668,0x47403409b847c924,0x9267d66a46ec9241,0xfa5b24924924ca4b,0x6652492cb6baebb5]:=by decide +kernel
theorem a7:Q 112 [0x6c995b64926,0x712e96ccedb13ece,0xcce25c8f35967623,0xd24924b66524925b,0x65b64924ce1fd9cb,0x6db6d88764dcce1f,0xcd19d96416477650,0xdececca46a17d9d8,0x6717d24924b66594,0x92490ae6ea2786c1,0xd4dd4d0457b65841]:=by decide +kernel
theorem a8:Q 128 [0x25966b34924,0x8efcd820f9ee0824,0xf9df9933f1ce0bab,0x81c0e25d6473ec6f,0x98fb6cdb26f82a8c,0xc123f6c92491ae8c,0xf04bfb4109826798,0xe096f6820e2fcb74,0x924924914f7bcc93,0xe4395e53e6733b00,0xc1676db6c4bec3fe,0x4b3c90eeb3292486,0xfbded4123c67585f]:=by decide +kernel
theorem a9:Q 144 [0xb21bf6c6ed927c9,0x249667249246e34d,0x47f1a69acbeb8d34,0xf75986cafd4ddaeb,0x966779a1b9a8f820,0x94e030414a33521e,0xce4a33524902d469,0x1ce9241bd76371aa,0x3c69ac9a6e37d6ba,0x9b99db020a19a45d,0xd03922eb23532c,0xed8dc8bec92492d5,0x933d0f41ed04060e,0x43f634c73fd07dae,0x2fd941d93412dcff]:=by decide +kernel
theorem a10:Q 160 [0x6a4,0xbd994ce6524924cb,0x49258d5b2423a492,0x469b8d5b24866924,0x920d86d6c924924b,0x248dd92469a8fb3b,0x6d96c922e9248df5,0xea9bac9fa7fadef3,0x297a6f7bc93edb6c,0x924bcdd8d49d9659]:=by decide +kernel
theorem a11:Q 176 [0x4,0x92c69bb1bb634ddb,0x1acb2ce659d75d59,0x34d34d64ddb564dc,0x69a6ea2786c3669b,0xb6a8d359cb6c9249,0x2592676db2cd921e,0xacb3aacd921a0de3,0x72d52492cce972d5,0x246ed906d934d659]:=by decide +kernel
theorem a12:R 192 6 (p [0x492492,0xd92492d59359672c,0xc3643cced9249329,0x32cb3b6bab21b64d])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp10u2d5
namespace Cp10u2d4
def R:=k1 B p10u2d4 p10u2d5 198 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d4 i n:=d2 Cp10u2d5.safe ok
theorem a0:Q 0 [0x432,0x68da8480292491a,0x206,0x8c194924004b5000,0x2452c32c322000,0x2c001240,0x2600002400000,0x652641ccb2b20ded,0x830036006c02032c,0x8592c854307b0632,0x4924100004922f2c,0x8ac8ac85d8302eb2,0xc4bd9201e9249245,0x245328a586486000,0x730110880,0x51016582482001c0,0x14800000010,0x2d9918800e60,0xa000000200]:=by decide +kernel
theorem a1:Q 16 [0x1001300,0x19206e1b2413,0x4b24b20000026000,0x3251ac6a00000500,0x2600000000469a90,0x24000000,0x203044000000004,0xf800045202ac,0x8049200018800000,0x400fa0164124920,0x9a49200000001300,0x16cca0028c0000,0x900000000124,0x260000218000,0x40000019c99,0x766765b0c35c021,0xa9a914b0c88cb000,0xb000002200]:=by decide +kernel
theorem a2:Q 32 [0x1994154e40ba417e,0x596d766533995924,0x924926514b0cb000,0x62000002c0002202,0x2004b00000010000,0x2c000258000027,0x109720903,0x46c8200248dc6ac8,0x1ccec836b5149a99,0x49240d0500000000,0x1200000020,0x1229642a196002,0x2c000005ca016000,0x24b000000260,0xcb2640000000,0x2700261529658658,0x9c00000580a30,0x4824681b241,0x34920104013ec924,0x1348dd4009649000,0x11000a00000000]:=by decide +kernel
theorem a3:Q 48 [0x90c01602a000,0x140002052c3049,0x2,0x1001f854a58,0x609200fc00000000,0xdc6800000,0x440000430440000,0x500048a5864465,0x8000000005800001,0x1002cb2c904102d1,0x6e10a11cc0a4000,0x8803032eb2acc8,0x673229031a41ba00,0x800000000b2c00,0x980000000860,0x88000000000069a1,0x490150000000002,0x451000012c000002,0x700000b0001922b0,0x20304400,0x7c00022b2,0xcb241040b4417842,0x8473029000002200]:=by decide +kernel
theorem a4:Q 64 [0x6a,0x550c01602a000000,0xa0000006e34000,0x22000032ce0de,0x6592586c16556550,0x55db02a86c1cae65,0x5cae41b0db24b490,0x290490d8d409bb1a,0x91a0378960225e35,0x12d93414b0c1244b,0x82080a800000001,0x4048600b00000000,0x356351359c81a80,0x1a5690490d91b,0x90468d712c208e34,0x626a356000000000,0x3502d20000004801,0x4800000005000000,0x20d86d0c01602,0xa00000008000a005,0x8608800000100014,0x80c00000000011]:=by decide +kernel
theorem a5:Q 80 [0x123,0x50652096db0d712c,0x218a34628dd80000,0xd46e0de3329,0x486468670bf82b8,0x142412442041a820,0x8d59241149249234,0x1000082191,0xa31a050904f01028,0x4008e01a13d,0x2c3049008e000000,0x1018000,0x12542000000,0x6a20ac304900,0x1a8,0x60880000002c0015,0x4aa1802c05400000,0x500000dc6800000,0x22000000000002c0]:=by decide +kernel
theorem a6:Q 96 [0x1a882b0c124,0x220,0x2182200000005000,0x351052c304900000,0x218220,0xa00001496000,0x2202210c110,0x14001200000,0x160044d4aa1802c0,0x5400000001400000,0x1640000044000000,0x28092c99356,0xacb381671a1b0db2,0x1dc339a994b63506,0x51a810933b6c0378,0x3b83512d1a310aec,0xb2cac85482080000,0x920960000000000,0x6514b2c90c8800,0x1440000000088]:=by decide +kernel
theorem a7:Q 112 [0x352a68c1100,0xa001b0b90,0xd85068372a10b532,0x15d8d376c91a9543,0x580a8000000028,0x6a551a68c016,0x2a0021800000500,0x8d00000000500d,0xdaa40eab0399d90d,0x506f54ca49905248,0x25aed86a837ab26a,0x121a8d46482425d,0x20020000002008f0,0xc90435da8c9097,0x4843a496d4000000,0x47801fc0068974b0,0xc124047800000000,0x3510e902f0c,0xcb19201fc0071000,0x1405800,0x1100600000,0x2180000000000088]:=by decide +kernel
theorem a8:Q 128 [0x43000000000000d4,0x414b0c1240000000,0x86088000,0x28006cb61404c83,0x72bb1ace596c2e41,0x6c28341b95085a8d,0xaec6e48d4aa34d1,0x802c054004300000,0x40028000352a68,0xc11000000001000a,0x6829618248000,0x365b0,0xb91bb1b9564dc29d,0x6c6a182200000028,0xb2d800000002,0xc0000001a95469a3,0x580a8008600000,0x1000a0000d4a9a,0x3044000000004002,0x8001a68a734164d2,0x59a6aa6ecc9a4b34,0xdcce54d376cce651,0x561896124004400,0x4f8000000352,0xa8d346027c054004,0x3000000040028000]:=by decide +kernel
theorem a9:Q 144 [0x1a800000000,0x590000,0x22000024304400,0x14000000000,0xaf00d4aa06815e0,0x2a00000000010000,0x8023c054a58609,0x2023d50000000280,0xd96c2a06eb5,0x33b326b2b6c80580,0xb0000b2c,0xb00000d4a,0xa34d1802c0540043,0x400280004,0x68c1100000000100,0xa000b0c00000000,0x1400032882b0c904,0x44000,0x2182200000005000]:=by decide +kernel
theorem a10:Q 160 [0x218220000000b00,0x430058000430058,0xa00001b8d0,0x440000c6a2b,0x1a89ace48d400000,0xda9a6a26b3b63500,0x36a064b1a6808,0xd48ad40bf00d46ec,0x6a14201,0x1000000371a00000,0x3510523861920,0x1,0xc00000000006bb5,0x2200b700035,0x2a8d346a05b80a80,0x9300000002800046,0x8000000005035002]:=by decide +kernel
theorem a11:Q 176 [0x68974b0c1,0x2409780000000000,0x103412f000028,0x6c69ab558dc6eb,0x8366e1ae6584115a,0x845a20f90ffcb0ef,0x435f1a6ad493ac47,0xcdc45d2492492482,0x4087a082c0249234,0xd37000000000000d,0x20e8d346a11a8000,0xcf0000000001aa1,0xfe300000000001ee,0x172156c3bd0039,0xc0037c00000006d0,0xd748019e00000000,0xc74000002c008a18,0x2200000028002180,0x2c00000050004304,0x4000000500041000,0x2c0]:=by decide +kernel
theorem a12:Q 192 [0x8608800000014001,0xc11000000140012,0x34600b0800900050,0xc8168200000046,0x9a30058000000028,0x860000000000,0x8a998c1100000000,0x5000092090091010,0xa00090c110000000,0x2800218220000002,0x8002346088000000,0xa00010c110000001,0x400120901ff901aa,0xd464124004924350,0x9043234,0x63402d2490000000]:=by decide +kernel
theorem a13:Q 208 [0x80002201,0x2f011a16a000001f,0xe01570000ca2ae30,0x440000000007b808,0x6088000000005011,0xa300584004800280,0x200000004014040,0x6088412000a001b1,0xb6e49027e1229fb1,0x4709243bd2486088,0x2001ce0000,0xd44fc60880000000,0xa000c848360000,0x6b804dc000000003,0x3c00006d13718220,0x18e00090c,0x11082400140010c1,0x1000000040028000]:=by decide +kernel
theorem a14:Q 224 [0x356,0xa692734d29ece34d,0x52bd4d659a92d860,0x804904110011f032,0xdb2db4ac6a1e6b62,0x2f9246a1aea49d20,0x8d5a9470d9b86b99,0x610456a1e691a100,0x120002c000d052c3,0x32c2485280000000,0x5800000010,0x16021802c000000,0x500034d18d14d353,0x3ae34d6594682d21,0x822000000010010f,0x86028000000a,0x218220000002800,0x241048d18d00b090,0x9740048d4194820b,0x6d86b89610451a31,0x46ec000000000104,0x8d18d14a40a441d2]:=by decide +kernel
theorem a15:Q 240 [0x6a0000,0x5800200000005,0x8001a800022015f0,0xd40b08000000d40,0xd4aa1802c0,0x5400000001400004,0x15410411a31a0169,0x2a52492480012000,0xa00001a950150000,0x57800006aa25,0xd61824815f000000,0x1a9540d0,0x57c0000005000010,0xc0160000000d4a9a,0x3005800000002800,0x1a69b9934966e64d,0x659a6dac826edb00,0x304400000000880b,0x3462000000022c0]:=by decide +kernel
theorem a16:Q 256 [0x1556aa,0x2d998059d3288291,0xc324114000001880,0x11000441a0a58,0x6092000000000000,0xc954304400000,0x3214608800,0x550000002,0x201a816100880000,0x1618220000000,0x8005000006000000,0x6828ac104900,0x1a0,0xa296082480000000,0xd441491c,0x30490000000000a4,0x6a20ac30490,0x1a,0x88291c3049000000,0x226a20a,0x5860920000000000,0x350a8d06844,0x550000000140000]:=by decide +kernel
theorem a17:Q 272 [0x49,0x6000000011002290,0xb0022805753,0x72ab500005fc0002,0x20000d671a6db686,0x5240c7840d33e65f,0x609249229642ed99,0x30e0000626a31,0xe8d1818701860000,0x200000010150,0x410481a31a1248d4,0x29b804400000017f,0x8d05fc00000002e,0xe32ace54d371bb00,0x86c0000000005800,0x92b86088000000,0x2001400154adb682,0xde90080c00000000]:=by decide +kernel
theorem a18:Q 288 [0x352a680000,0x2008f00d46dcd0,0x4000501537,0x2b6e37667021535f,0x8000656dc1bd533f,0x8d3720cec9a0e486,0x40aa65cd7a0be020,0x3000000000044065,0x5400059f6a2ad759,0x59a91ba801b64365,0xbc1a02a05a192eeb,0x2551b6a1aad8d3a4,0xb20b248200a49244,0x490d72410452495,0x36d4355b1a748157,0x2375c01af0ca34e9,0x6435c92082292491]:=by decide +kernel
theorem a19:Q 304 [0x58218000000,0x8a0aa40e,0xfa08234d1b500b41,0x29210e9240d3553,0x4d34f786d958d059,0xa6aa69a690cd56d6,0x55356a69ff48d059,0xd74086d1a69f734d,0x59359669aa9a69a,0x7bf326b2cd355355,0xb5954dc68273f021,0xbcaa032a1bcaeb6e,0xd8d4a9a680a80086,0x2dc000b000,0x1aaa0a05e1996324,0xf3800b000000000,0x71cd4aa34d1a,0x83ce030c00000080,0x3f8000351df469a,0x300580c300000004,0x50000aa551d73,0x9e3038e02a004980,0x16800100014000,0x506a54d34600b000,0x200140001a,0x9534000000044000,0xb000415481b74104,0x91a36a0168205242,0x5d240d34dfe34d34,0xdc69a6b209b8d076,0x352a680000000880,0x160006a20a58609,0x2000000000000000]:=by decide +kernel
theorem a20:Q 320 [0x43044000000500d4,0x4158609200000000,0x1100d441586,0x920000000000000,0x3414b0c1240000,0x1b0b92,0xd91068c021b1a924,0xb2d91cb33907ad52,0xcb5d4ff864d34dc6,0xa17c68a0dc16b8d3,0x5039f764d64df9a6,0xa352a8600b000000,0xd90bedb02c,0xd372572cb1a69ef3,0x52d907a596c68468,0xd4,0x9b8d000000001a9,0x5468c01602a00158,0x2001400155,0xaed40001e7001a8d,0x9000ef800db8000,0x492c0000b0000,0x81f2a6e55536ddb6]:=by decide +kernel
theorem a21:Q 336 [0x860880,0x22f0002b0c12,0x436451a0dd6842d4,0xc845ec69bb648d19,0x13848a48e4450018,0xf00027e001401401,0x4002801944158609,0x2000000001870000,0x880881956526732c,0xec6b3b643fb6db65,0x725b2269ab2cb1ab,0x25b2cb2da8cb2008,0xc3209265600d0280,0x80591d836b06c659,0x44008d00d0b2206,0x4436836680000004,0x4006ea51a0220000,0x2c32490d91568,0x675a90b51a117b06,0xf6c836321f491491,0xc88a0000026e00a0,0x5000a00351056,0x1924800000000000,0x8800035105618248,0x28000000000]:=by decide +kernel
theorem a22:Q 352 [0x6829,0x6182480000000000,0xd54840000d0,0x86581a99db1ab6c8,0xdf6caec81a0dca80,0x914ca459c81a1967,0xa69bb6d80590000,0xb04324364532,0x10b41bad46821ecc,0xe59321223237491c,0x88a000002ae00a00,0x280001403510560,0x8648000000000008,0x8000651056486080,0x880003,0x4d05934d54dd9934,0x9669b99ca9bb02ce,0x34d35537664d259a,0x682c9a6e672a6ec0,0xb38d34dcc9b49bb0,0x3b6ac9b8d491a69a,0xca2734d0db26aa6e,0x559d8d0d86d933e5,0x3d96590165800000,0xd44158609,0x2000000000000000]:=by decide +kernel
theorem a23:Q 368 [0xd44148e18648000,0x1904d,0x41dab2b5035d4a0,0x346b89610c706c,0x63ab268092c00000,0x6510565,0x9229200003100000,0x880864120c8,0xc81a91032011a954,0x3005800000000000,0x1a6ed90c1b401d42,0x47012469bb640d0d,0xa08ea11f80920160,0x16d4320163044323,0x134d35537664d259,0xa682c9a6e672a6ec,0xb38d34164d35537,0x6d4d259a6e672a6e,0xc0b3825860b206a2,0x11a35c4b030c69a8,0xd1820da34d442346,0xb99601a0d3420824,0xb548001000000000,0x366a000000000]:=by decide +kernel
theorem a24:Q 384 [0xca20acb245240,0x6200000000011,0x69a6aa69a69ac9a,0x6e672a6eb99671a6,0x83a9a6e672b906f5,0x34966a641651a932,0xb6468596c31a35c4,0xb08638d189a95000,0x54000000017e001b,0xb8dc01a0dca842d,0x4c857634d1b0c2a4,0x3702f046a34d44,0xc006c1a683aeb99,0x59daaaa8c1b6433,0xaec1b4ae6acd921b,0x20b3aaa0e05b399c,0xceb4b399cce675d7,0x6d9676db6341082,0x8d34d4164165b25,0x74852692d2141596,0x482a062000000000,0xddae04378134,0x2a32aa9aceb966c9,0xc2149a4b46aa0e6,0x73210c4000000000,0x6a09040d40d,0x40bd502c0d7534e6,0x8d524f400d5549eb,0x2c1240047e000000,0xd04d041c6,0x9a69ab2db0346030]:=by decide +kernel
theorem a25:Q 400 [0x2350,0x41040d35106eaca6,0x718d3424921b5486,0x88000000011a304,0x40000001000a0006,0x9a6aa6e64da4ddb3,0x38dd99b76aaaac9a,0x6e082380c8565323,0xdad4863b2492655,0x651676659c591a8d,0x5554218b2aebab26,0xe641a964a8192352,0x1734d18615240664,0x50593724aea991ae,0x41fab26a18220000,0x12f800000dc01a,0x11469b81a1041249,0x900d48e482c9606a,0x550c016000a80000,0x28001a9500000,0xd527a5960,0x9200247000000000,0x1aaa0acb04900,0x9,0x2c00000000000000]:=by decide +kernel
theorem a26:Q 416 [0x2a52c3,0x4904ee000000000,0x43000000500,0x90000000000000,0x4b0000000000000c,0xb254d599c95f1b99,0x34d34d0733b6db06,0xc36a86d5d5904d0d,0x90f55413436a86c1,0x57554372b0436084,0x10411a36a0169209,0x206edb5c6e4ca6fd,0xaaaaea6e5aea6d26,0xb3a83ae672daebab,0x2686d9672cf61993,0x4d59634d59964d4c,0xfb64b2c69a69a0ac,0x925b25749234d596,0x591a31b91346db61,0xaaa0acc36a86c157,0x55436ca5986c872b,0xc1b0761b6c69b92b,0x9658d35264d4ceb6,0x410410468da805a4,0x82482baabaada82c,0x6a6b2b2a86400035]:=by decide +kernel
theorem a27:Q 432 [0x4800000000005b,0x2000000000c81580,0x10000324b328dc,0x91a30c2e1964920b,0x1b92416190c28d93,0xf83514b0c12c0000,0x44000642a,0xc00000000006daa4,0x90208540cc04c00c,0x2914b0c12c00000,0x900000,0x100059600000000,0x16580000000,0x165800000,0x1a8a58249,0x20000000a3000000,0x4404421822000000,0x40000000277]:=by decide +kernel
theorem a28:Q 448 [0x1b,0x6a92408215033013,0x300a5800000000,0x1a8dd8d48143,0x6f02682cb2cb2a3,0xd1a310c245245244,0x28080080,0x4000000010123400,0x50e90,0x10004923964,0x82081610a112c014,0x800044003551ece6,0x73399c0b6722ce67,0x33ab399659ccbdb6,0xc96d400000a1c000,0x19452c312c2480,0x2c00022002,0x2a5205e19963241,0x43800b000000000a,0xa598c8848a48,0x8488000000140000,0x1401400860000000,0x48000000000001,0x6182482000000000]:=by decide +kernel
theorem a29:Q 464 [0x960000,0x258000000,0x12c00000000,0x324b328dc932,0x6e1b6db29f6514b0,0x432c000000146000,0x1d75671a6ed4,0x104d52e6da082cc2,0x838d46e391b9634,0xd351a8d4b0000000,0x6a2960924800,0x28c000001101,0x108d188612292391,0x140043000000a000,0x28000069a09a69a4,0x3d8d370269bb326a,0x20a5860920000000,0x43044000,0x140036d52490208,0xad8b404c00c026a2,0x19a6802b60000004,0x4b0000000000]:=by decide +kernel
theorem a30:Q 480 [0x241b400,0x5be000000000136d,0x2016f80000000000,0x4b1d2cb2c1040b,0x8508e6000000000,0x82d7410410482416,0x7a082402492469ab,0xd58e,0x8d346a11a80002af,0x860000,0x2bf000b90ab2,0x160056e0000001,0x2402af0000000a9d,0x2c00000000000096,0x3510,0x5238609200000000,0x351052386,0x920000000001480,0x124000b249000,0x96000000000000]:=by decide +kernel
theorem a31:Q 496 [0xbfc05aea924,0x60000057,0xe024800000000000,0x161209200000000,0xadc00000,0x2e7012480000,0xc00000a9c000,0x16f8cb00765,0x852b2cb50caa52c3,0x4905ee000000000,0x5800005ee12,0xd8000a4900001480,0x24c800000001778,0x15296182482ef00,0x20da,0x173800000000248,0x5ce000000153800,0x5596090480000000]:=by decide +kernel
theorem a32:Q 512 [0x2,0x4327800317000001,0x600002d9900063e0,0x390ab000b000,0xc5c0cb239e67,0x6ccb0f0182cedb6d,0xb665e4b264000000,0x11092cc1c06,0xea91cf659249249,0x2d64800360b6192,0x821524853b33995,0xb2c924924b600201,0xa56646d80412000,0x10000016b848000,0x111b0081a35,0x5ff86030d41d4258,0x16781,0xaa61e00346403030,0x60fb6406492492c7]:=by decide +kernel
theorem a33:Q 528 [0x32052d,0x4b20000000003649,0x24811680433f0086,0x5e0b37b419418533,0x7182200000000000,0x1332bccb394a,0xcaa8140a05429600,0xa02,0xcf6c004193a43240,0x840000019780,0xc7c2400000000018,0xba19609208000000,0x148010196c90192,0x4924920000000000,0x13b80b6c80019780,0xb2c1209,0x216416490,0x4167a49264eb059f,0x860925900327b3b6]:=by decide +kernel
theorem a34:Q 544 [0x3503804400,0x43044000000,0x2086468c68058,0x900904000000000,0x1a0a58609200000,0x480000,0x50020000000121,0x82200000000012cc,0x6000000000000000,0x6ef7a825dda782ab,0x8410822d049a3ec9,0x4928d0482bded5a,0x382a8cd570829200,0xa3000005096,0x1852124100000000,0x49560000000000,0x5b3280000000000]:=by decide +kernel
theorem a35:Q 560 [0x35d4d341961b410,0x1839264184076832,0x83a9bacae584cf82,0x80c1469ba101997,0x41941d994924896,0x811681986de00601,0xc946b66406de0000,0x310326bf91baa6,0x76c8c7820a053674,0x3409ad9d251e192,0x483570000000000c,0xfc1cc0518c9afa37,0x33b2841050cd4a80,0x6813735fc9249204,0x10c30330d5c00c02,0x96426610d5337c06,0xca84060000000000,0x8a18000000000046,0x8468440000000000]:=by decide +kernel
theorem a36:Q 576 [0xb200000000002b,0x364905933924105,0x860b02c049200000,0xb2c00,0x63590,0x6554670b0f05905c,0xbaa3396104dda554,0x119c2c1c1ce3d504,0x672c20b870ddec16,0xfe339615fe080932,0xd1c2580000000000,0x4b00000000000023,0x4000000009240000,0x1bb84860,0x51800000a41,0xc00000000002200]:=by decide +kernel
theorem a37:Q 592 [0x3284eb23,0x98401c9201839249,0x249249fba4f3d42f,0xd99ccaca13e67330,0x3f00c1676db6cfbf,0x678fa0fac20be192,0x964730c8101f33b,0x3bf4a07880e0a000,0x180010000000007,0xce03b70961920000,0xf7c075e,0x13ff49fbe19f7a49,0x7ce03df00008b00,0xa00028a9eba4,0xf3f0cf1c677e9076,0xe03af00500000500,0x28001151a00000,0x48002b0000020,0x49cb80d0412412,0x8240b0e3c07b001,0x492000000000148,0xb721820b24000000,0x2c9270e0ba7b,0x4196104d6fe932d3,0xc619cf86d5b90c12]:=by decide +kernel
theorem a38:Q 608 [0x6caf49478649,0x265894e00000b480,0x44f073014634,0x9fda238323ed0426,0x3075664fb26c3f9,0x2e0c87b410183920,0x1831fed04260e352,0x490208e0e2d01300,0x300a91f21e3f8c01,0x6070700000000800,0xa04370000da4920,0x41168098018042ba,0x572b492481045a01,0x1311dc028361b18,0x540000000005006,0xc995b64950080404,0xc021ffa674675b68,0x8fb204ebaa814134,0xa7ef1bd9d99d19e,0x2bc3fd17f0273d5c,0xe073efda2ba4924,0x82150330130087c,0xfb32924902126011,0x13c021efe6623c3f,0x49249204110dc5a0,0x101300a4b2c10482,0x3ff01eb8]:=by decide +kernel
theorem a39:Q 624 [0x12a2e10000,0x13dd2c1,0x9de,0xa87a586a0e14ff48,0x4f70277802800002,0x8000140005d76ace,0xbacdfd4dd9fb5cb3,0x8de08269f7367382,0xc2f01820eb37d9c,0xce6732f5d27c36ce,0xdb6d19d4735cf7aa,0x8309c06082b1c94,0x78cd7cb2d826a336,0x63e525d9c9466a49,0x24a34a2fa49295e5,0x902accf042707c15,0x994924810a8b9809,0x882e01086232094b,0xf403402408492482,0x34d3560000000000,0x652df25aa,0x672541050cd04d00,0xd026ebb3d9d59d59,0x6686e2b9b31c104d,0x54d19c0f01820aca,0x5f82a8cc2701c146,0x9a683a8000040000,0x652dd6baa67,0x6c8ef820a054af40,0x3409ba5bed524902,0x861819894e00601]:=by decide +kernel
theorem a40:Q 640 [0x16a80040023c0,0x31ab252dd240820,0x1033151c4201190a,0x8e10370d9295e920,0x9235547480000129,0xc00000964b000000,0x4b0c00,0xa003510cd3,0x5600000000000000,0x1adef0281e9f830,0xd1f04218ac92a6eb,0x52f492492492bdea,0x6e0aa33868b82904,0x80000000000006ac,0xd2f0693da0c20aa4,0xe860880000000000,0x49658209040,0x50f147f,0x6672c8e799d45f32,0xcedb6db6a0e12105,0xd04100b3212494ff]:=by decide +kernel
theorem a41:Q 656 [0x24b24,0x258000,0x2580000,0x122961825,0x8000000000000003,0x621e436372cb2c90,0x410186c43c96c89a,0x6acb2c6a492c8d46,0xe36a7a34d34d3743,0xea8d369fce764323,0x2cc37ab39265941b,0xd759bf90bea9e083,0x81d0e04d405c1243,0x1c31c66b80000000,0x28a0000058240000,0x2082080,0x34606a0924823460,0x8800000000002800,0x1a6a34546e64d34d,0xa6f31d9012400158,0x22c0011a000000,0x8f011a00000000]:=by decide +kernel
theorem a42:Q 672 [0x36aafac0000000,0x442490000,0xe600000aae1,0x9452c92490000000,0x5180000022884464,0xb2bb2496cb23b600,0x90c00000000,0x50196766,0x4165564ddb6cc92c,0x1659541caec6ad90,0x6d06d24c9cc16594,0x3000000000500258,0x440000a0048a,0x5860960000000000,0xd08a48d08,0xe372cb041b468c52,0x2004965960,0x8239844b08500000,0x4b0000000000]:=by decide +kernel
theorem a43:Q 688 [0x1aabbac0,0x3570000000105,0x9200000000003636,0xdb4d490ace1019d6,0xfdb248669249246a,0xaceb000000019800,0x10c11000000,0xd48b5805180,0x19046a41619,0xc28d93fb2c84900,0x2af8000480,0x110010920000,0x1a8a58,0x24920000000a3000,0x440441b8d6703,0xad041d2e87021b0d,0xb2c9a082ccacda08,0x2cc20821b64d659c,0xb3665650f820820b,0x308209a69ab24924,0x8104022af8944201]:=by decide +kernel
theorem a44:Q 704 [0x12cb200,0x36f0000028c00,0x19452c112d248,0x880000dbc00000,0x8844044328a58625,0x84b0011000011001,0x600088440440d52c,0xcd6594b3d4db0e6a,0x2704104166104135,0x14b0492400000014,0x60000008a21106a2,0x9648248000000000,0xb000011442219452,0xc312c25800880000,0x8800b00044220144,0xdb1ab6db1ab2342,0x8e0d8c76a313596,0x5577c85cb2176356,0x25ec4bd8969b3a49,0x2492292299452c92,0x4300000000003980,0x8a35fc00ca296092,0x25ac000116000a30,0x1460008a35fc0008,0x30db2c209a6832c2,0xdb083b030823396,0x104d36584106b7c2,0xe64d5924d7d2490,0x2080456715dc4201]:=by decide +kernel
theorem a45:Q 720 [0x3,0x6350959482656db0,0xd59b3e0225a0da45,0x2350652096db0d71,0x2c208a34628dd800,0x1043234634,0xa90974004000002,0x8f002480000000,0x126506cd6703,0xb1a1b41bb2e99659,0x483380190c80565f,0x6163d04900100000,0x2000b667320000,0x640ac00,0x80010016000964,0xb000000019800000,0x12c96000000,0x33000000000201a,0x8a58225a49040540,0x14600000088088]:=by decide +kernel
theorem a46:Q 736 [0xb2090151c,0x5a74,0x800000080003514b,0x49244b000000a28,0x5180000022022125,0x9258208e6112c214,0x880004b0000,0x6514b0c32c,0x18800000b00008,0x8088036c6a656c69,0xa6a468d59258411c,0x6e25b2ad3e59142e,0x5b1a99b6eb12f1b6,0xbd249248a492355a,0x7580000000000352,0x2d600000006ac823,0x7338d3720db269a6,0xac8d3763723b6659,0x581a8034641b64d4,0x1008d34606a49209,0x11a6ac90000000,0x1a6ea6b3813,0x720dea6d9f351a92]:=by decide +kernel
theorem a47:Q 752 [0x123,0x4d59200000000000,0xc854b2c00000000,0x1a,0x6e592468676340d9,0x60322b6b9e32482c,0x69b924685b0c8614,0x6c9fc24684801980,0x5c7000190,0xab00000000000920,0x161,0x9db659666ca6a370,0x41041661041c6ad9,0x2492041008b8e211,0x28059571d6000000,0x124800000,0x73000005bf096,0x6a2,0x9608658000000000,0x88000d8d581c91,0xb920dad502d24c9c,0xc1659b6e92296191,0x1960000000016000,0x44006a29618258,0x88000]:=by decide +kernel
theorem a48:Q 768 [0x34d5ae36b7,0xb29934d52b5a9a4b,0x19b26b2ca4b6d920,0x4804000001b2db,0x2c91b2b0b5db65b2,0x46ac000004000001,0x92d9135258d18201,0x34d18d14d34d4ce,0xa6e34d198cd93596,0x596524b000000001,0x440086000010,0xd3464820,0xb2dae25a5a9a886b,0x8d,0xd80000000000011a,0x69b8000000000000,0xd443580000000,0x10080cc8c924,0x40040000000000,0x196490400000000]:=by decide +kernel
theorem a49:Q 784 [0x12c0,0x96000000,0x4b00000100000,0x258000008000001,0x6580000080000011,0xa69a680050000000,0x4b000000000000,0x2580000000000002,0x5800000000000000,0x284b000000000000,0x2212400c16492010,0x12c000000000000,0x12c0000000000000,0xd34dcc9a4b34dcc9,0xa6dace3466c9aced,0xb00b008000000000,0x2d99002000000000]:=by decide +kernel
theorem a50:Q 800 [0x2182200,0x5960000,0x4009000,0x32056000,0x400000000900500,0x12c0000,0xd90db2c92,0x64208043208d3724,0x685b0c86146c9fc0,0x4900000000000065,0x9048d069b9019003,0x6436cb248208040d,0x351a69a6e876fecb,0x209b920596595986,0xc3775d2400000000,0x2212c000000,0x12c0000000008,0x20323460ca412400]:=by decide +kernel
theorem a51:Q 816 [0x6595b065965,0x9c9fe561b376d2b1,0x990ce0ce21949947,0x64cea6e4303712f0,0x6c629907564d651a,0xcdcf676675d4dd8d,0xdab381f266ff82c8,0x3ab26e496cca48dc,0x6ebefb6d92416cb3,0x672496616196daf7,0x8cb1a360de3500d9,0xa16d82d80c92ccec,0x1b672c8361b376db,0x6d7bf1b73cdd77cd,0xcce671b79cdbae6e,0x67338ddab9f64366,0xe53fb6d8d4b2001a,0xaa79ac85b6490495,0xdf34d09109202e03,0x1000000a00a00a28,0xd4903433b1a,0x86db2000cb000000,0x86000000000,0x10c00000000000c,0x1100000000009600,0x440088]:=by decide +kernel
theorem a52:Q 832 [0x1a69b,0xb026b3b20dea6d26,0xa652496582490400,0x5216c,0xb0492080000ac007,0x3000001006171964,0x1b60b6c3249241,0x42ac0200e6732b6,0xcb249279a4960f40,0x2480392390416480,0x1b0c0606a1,0x802c000000000d04,0x134104d372cb65b1,0xf1b964924924100,0x10c3520258000000,0x2480000000000,0x19371b99ccb399c,0xcebaeac9a6edb1a6,0xb381d29b0eb70381,0x34d5b32682cd34dd,0x81c6edb6cc92c165,0x9c0f80400c996533,0x855b24824124aff8]:=by decide +kernel
theorem a53:R 848 7 (p [0x92400,0x0,0x580b2c00000000ac,0x2b0000010062f0,0x9665320000000000,0x2212cce640,0x2000000056001,0x89c2cb0490400000,0xa42675d76ca53,0x6149bd0281409a69,0xbb038dc6ec837a9a,0xb493273059670fa])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (A (s a34) (s a35))) (A (A (s a36) (s a37)) (A (s a38) (s a39))))) (A (A (A (s a40) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46)))) (A (A (s a47) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (s a53)))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=k1 B p10u2d3 p10u2d4 855 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d3 i n:=d2 Cp10u2d4.safe ok
theorem a0:Q 0 [0x81211b35831,0x410514843500b249,0x249016c043140001,0x2e2805f41440980,0x9009000000000010,0x54881520012822,0x518a0880001416c,0x8c0005028140140,0x2011408d047102ba,0x2a08a04228148a5,0x86582391000000c4,0x58011002868,0x4a492492013e4023,0x800402c04c028924,0x9202d812a440a800,0x5c953b009e828,0x812812484c120904,0x8249048009009028,0x4600ad00004,0x123008e8288202c0,0x900004800100,0x920015048800540a,0x22c04504402116,0xf8040a050,0x28008a0500500b20,0x3fc0a4406e02fc0a,0x70285c0a1702917,0x96456450b90bb079,0x65897b2492492452,0x4500957306949249,0x2480178008046040,0x2c00c92492644328,0x859625a0b12d2312,0x22809e2164891924,0x462492007a48a40a,0x2902003e00ad0400,0x148927b8017410,0x400f880b01000001,0x2012002482402402,0x4820015040220540,0xa006201282281148,0x1400002d8040a00a,0x5008a00a0500aa7,0x2a9c0a070285c0a,0x1702a9cb22b22b21,0x71b965b625a49249,0x14924020d826a524,0x924924003c805000,0x8098058019249240,0x5b01040000148927,0xb800741051016020,0x49001201]:=by decide +kernel
theorem a1:Q 16 [0x20285,0xd04402a80589d0a,0x2809881924124924,0x924920063808b405,0x48800000bf80b740,0x54e840af88128120,0x9000048049213028,0x240a092412012090,0x46411244a492080,0x592492480a792492,0x1e02d8080a9100,0x17014e80a9d0a,0x204a048240001201,0x2050481412480002,0x4011964492452096,0x48318059249013f2,0x492202850d04402a,0x80589d0a28098814,0xa44ec04c92492492,0x405b025488150000,0xb92a76027d0510,0x2502490982412090,0x4920000902800000,0xfe02080006740c2,0xd8031009829008a4,0xac16c0000023001,0x2d80003e0105b008,0x2da0b10808d042e2,0x3134209940d188c4,0x171043800560,0x38800560080004b,0x8000009401080182,0x200000000003208f,0xc0a469043e050381,0x42e050b8154e428b,0x96456456175cb2db,0x240b492492292069,0xa14d64924064805f,0x924101200100b003,0x24924340fe0dc4d8,0x6c0c886c924037c9,0x121cc601de49240,0x71064804790102fc,0x9002f2001e204848,0x2c86290c50481310,0x310512492492007a,0x483202d201bd4524,0x201201318a24059,0x1c0670104000014,0x8c49049004800000,0x5001240028040a01]:=by decide +kernel
theorem a2:Q 32 [0x12a8e518808,0xf808000f752518c7,0x4004c14c1482d84c,0x26250231282dca00,0xb605000003a821,0x4508128129135017,0x490c50c71098006,0x328000028a13f000,0x20002680a004dc0,0x5901800000130,0x12f425a402,0xe9093a08254a52e4,0x8e1960026022e000,0x2c261301460000,0xc14669a11a24464,0x913b2039e4924809,0xf0001012a4069a69,0xa1092492409c9249,0x24900bf00020241a,0x11f069a68a6c0c86,0x4045e476480ff901,0xdf2037c2613901af,0x2017e5924810f82c,0x924881212c804020,0xf122862824095244,0x22413492492486c8,0x124b2407fa92409,0xc902144264022026,0x201a0f7010c50000,0xb8ea7603bd0910,0x24909804804a7400,0x12090000016c0c5,0x28c628200005c073,0xa76037d091025024,0x1209240001209009,0x230100001522,0x28e035d0510153a,0x940004824120900,0x240a00240240a02,0x4105000008000000,0x260014006380000,0x80050003e002040,0x33c000004a0080,0x1043244000000009,0x80017e00011022ac,0x1124924924100b24,0x81392405bc92480c,0x92005e48125b2092,0x18c0a20628a44924,0x902bd24914801e92]:=by decide +kernel
theorem a3:Q 48 [0x6a9aa5240,0x87c9202400249248,0xb60208000021184,0xa89d12202c040240,0x120104804840ba,0x24020900e14040,0x152200042320405,0x823493a81000a310,0x22c020502800540,0x8140a05008140405,0x4880000423201522,0x9240540814620003,0x1008140a05028005,0x81403850101522,0x108c80581309,0x24ea040a09188006,0x201028145940a051,0x6540a20014501380,0x40a018c822480ff9,0x14900df248a21649,0x2492492498501015,0x220000108c805813,0x4924ea040a310001,0x88040a0502814002,0x8040a01496182482,0x5948a372491a910,0x10a1948800b30466,0xe1b026e000409488,0x4282523460ab848a,0x48a0522003dc0000,0x19c0205005081440,0x28040a01023408a,0x5020140815020540,0xb28a586446580031,0x16000110110,0x48112492480ef9,0x2480a80900080590,0x1924924028080a91,0x846402c0984,0x92750205188000c4,0x205028140a00140,0x20500a0e850dc148,0x91500b2080580900,0x805881924924924,0x21a085249240a7c,0x9028f00b2400c924,0x9202d818a18a5184,0x402e053d0c53a,0x2440940824120000,0x9008241209048048,0x2402090082d818a0,0x8000029181474105,0x1016020904800000,0x9001240048041201]:=by decide +kernel
theorem a4:Q 64 [0x1041452048200,0x50026e0000025c00,0x4014024000024004,0x140405488,0x523201522122,0x9015020501b70000,0x1af008140a050281,0x4014020500814040,0x5400042214412210,0x7502901880310080,0x5001140a00a0100,0xa01028080a91155,0x6104052434e11900,0xa9109202a440a310,0x188a40a0502814,0x28140a05c8a029,0x2c34e80a08411a82,0x9202a0000000004,0x8a20000328815905,0x10423998c88e3399,0x920b0272231d902c,0xf0180c09830580c7,0x603204be49204e41,0x1c9008d2211140a9,0x102a45229608e446,0x5800310000016000,0x1101100041802a44,0x2910a9082816f40,0xb816780841440514,0xd212700cf148c452,0x1148209008c4020,0xc4014861d115115,0x10bb8a88a8867c32,0xe2a22a2ea22d2127,0xc7d38d228a2815c,0x5145028082002140,0x291882092443a810,0x620102802800,0x8040140a01c8e042,0x2830c3a042208150,0x20540a4b02d64820,0x816885fc21423981,0x4800044044018144,0x16510b2cb411848d,0x2177091054524509,0x6a48902d24922922,0x9200495081004d58,0x1a90280011f00003,0xf8005002be000001,0x9c0040000020102d,0xe040b3a008904096,0x10000008b8000058,0xd34d4245249,0x2027e492492403b8,0x404c342be04a91,0x8000005c9523105,0x1026024120504814,0x1209140001200000]:=by decide +kernel
theorem a5:Q 80 [0x2a150b0531915,0x9249228ac96c8202,0xa011411412075c20,0x4320282c925b2292,0x4804264820c28596,0x41045acec8a289d2,0x602aa924922493a9,0x24964519722b1c85,0xcb2c81c4b442fe6c,0xb9142e51a172285c,0x8a045372676489a0,0xa49251a05248a052,0x281088048080a910,0x291912280b2551,0x2281080a91000a01,0x28140028040a050,0x2807028821148859,0x238968aad65a08e0,0x291a439f01488285,0x80a1603224604d49,0x1228169249148a45,0x2291b29a88756205,0x48875220174d599c,0xb055cd040a821420,0x580502d10df8000c,0x40200458046201d8,0x22012a5082201412,0x202692460200240a,0x13a014e824120024,0x209048240390411,0x52841140a491c135,0x92381084a81613a0,0x1473128a40148042,0x21108807238108a0,0xc38e810882054081,0x502924704d648208,0xa05a21bf09d08e61,0x1148000442211088,0x4604a910800002,0x8162548c41440940,0x8141205048141201,0x1400012010012010,0x480408c005104221,0x9502e955841411a,0x6212a058510a690,0x438044a081402050,0x89452284fc00062,0x25188940c86152c6,0xe656029a96050316,0x29a91082c050503,0x8d341db6db605b40,0x525048841005226a,0x82480a810310000,0x4804002840a20014,0x20500811a042348,0x21d0211040a8102a,0x5229608e4465800,0x3100000160001101,0x1006030a96029b99,0x489b8d488c05042c,0x5352202153291c0,0x105038d341db6db6]:=by decide +kernel
theorem a6:Q 96 [0xc0,0x3796411a11782cb2,0x8d08bc85576d91b,0x9248d0702a9c0a07,0x2285c0a1702688ff,0x2285c8a172285c8a,0x172269ab2db24924,0x924961406f2c8208,0xb8ac5144ec5622aa,0x92493181df492750,0xa85490a8511f828d,0x288a88a88a888dc4,0x5e2a22a2ea22d220,0x7a71a45145145155,0xa85843608de421c,0x924821f9249240f7,0xc5145240649260e8,0x411b045ea492089e,0x498c80c8439248a0,0x322530a165904116,0xb3b043f145202ea9,0x22922493a924ea48,0x17411b20d80a5323,0xe48ac9149042f24,0x1041e20310101804,0x24001b5805040f22,0xb1491490080c5201,0x424489d10988101,0x60a6322b229086a4,0x8040628044009884,0x8014c568ec8ac92,0x4843909802903fe0,0x440b602080000291,0xc43ef03df020a480,0xe200000000041388,0x79c0048046c01b03,0xbf22b24914522762,0x9249099009850b20,0x8b59059d8ac4ec51,0x480ab22924892481,0x490292a82090aab2,0x10482a10a12cc848,0x490482042150c28,0x2104001422051204,0x9274944a44000622,0x9000028140028140]:=by decide +kernel
theorem a7:Q 112 [0x2,0xa1580282c9249249,0x24804157c9200360,0xde59046845eca859,0x6411a11790bb22ae,0xdb23724965450de5,0x904117158a289d8a,0xc455524920a1e09d,0xd249d42a15242a17,0x657014dcb20864ee,0xc8ecae02acb20864,0x2ec89a6acb2c69a9,0x2596545540a6e590,0x413b917454f1596a,0x262a898ea262aa49,0x2414fc147a492150,0xa92150a9d42aa150,0x168ec360a7e45649,0x2496c92492131482,0x979229228ec98c4e,0x8d80360a3e456491,0x4522762924909120,0x1150a80a0a1d68ec,0x8ac92492421c9090,0x14827f02290d0a8d,0x81b04ef22b22b24b,0x64924522762913a2,0x3249091009064b0,0xc1235220026e11fa,0xb96cb20da6709bd0,0x82346c119b910360,0x30550428250150a8,0x11506c6133848a48,0xe12fba2570000016,0xc0200028040a0014,0x282430485554492,0x41b016824f516823,0x81d848e80036542,0xc82093bb0382356c,0x8abb6c96492c1641,0x32117903b23964ca,0xd91559db60da5b65,0x8149201048555251,0x3a92c02480480081,0x8502341048b08d4,0x5637321004d45854,0x55000000000]:=by decide +kernel
theorem a8:Q 128 [0x195155029b964,0x104ee45d153c565a,0x898aa263a898aa92,0x4906af0949242a15,0x242a153a85542a19,0xd141afc91592284c,0x924b6084c900913a,0x2226276480250586,0xc1abc92452492419,0xbc0213240a0a1490,0x1313aa85445069eb,0x4764564924925b04,0x240520d1c49228e9,0xa151b05067f22b23,0xb24b649245227629,0x13a20324920cdc00,0x24092c3065229000,0x9b85fe3640e48329,0x10cc1186608d9c88,0xbbcd186c00409405,0x428252045432f186,0x4e122923863ee9ec,0x2e700016780401,0x40008140140a0140,0x40214a80200016f,0x8000240023000040,0x18b8000004682230,0xf183a0850856514b,0x2c90072200000051,0x220d0702,0xa9c0a072285c0a17,0x268bff22a9c8a17,0x2285c8a170a6e596,0xd92492492485fe0a,0x34a22a22a228a2f7,0x74544545d4452492,0x4924514514514242,0x1b05ef24924920b5,0xe482c780402c1240,0x649241778b9c016f,0xa08244008982d741,0x161324049000001,0x24024000800914f6,0x228209068b3c04,0x10000052249ee0b1,0xd042490124000000,0x824915f800900,0x920e141082028440,0xa0090442928948a4,0x15b8118000140a,0x5028142a1506,0xac1415bc8ac92496,0xa84c96c92480a804,0x52424452075e2060]:=by decide +kernel
theorem a9:Q 144 [0xca20a270285c0a,0x1702c8f3f2a72172,0xcb6b9625adb240b4,0x9248a48a48253592,0x49249077f241d7c9,0x103002a024002492,0x4d478e0208029100,0x83bf51405021440,0x1248000041248e9c,0x48048041201035,0x1db8085282058004,0x753b075ea025b122,0x4923a70092473e0,0x1201248000000030,0xa0841008800508c8,0x101524054880072e,0x38f023005000a,0x5028aa854338283,0x9791592284c9248c,0x392080c804513a22,0x601090a8542c141,0xc7c8ac924914264d,0x63c1015000201098,0x810200a0b2492292,0x4920109900808021,0x220292a8241214d3,0x4241589d08258d09,0x92410210a02185,0x42080a110280240,0x93a9109148003871,0x480008c0a28dfc0a,0x28145542a1958,0x283879159228ac96,0xc92d924904054022,0x913a20d9c2060848,0x801a0282c9224e48,0xa49241bbc8042441,0xb3880c800101ca8a,0xa815659041039174,0x6ff1596a262a898e,0xa262aa49241bbc05,0x249d40a15242a053,0xa81ca8aa85964104,0xe45d1b7c5628a3a,0xa2b0155492483678,0xa493a8142a48540,0xa750385142080440,0x90202c154888a001,0xaf8000d3c0cfc014,0x28140140a05d95,0xc05372c82193bb23,0xb2b80ab2c82190bb,0x2269ab2cb1a924b2]:=by decide +kernel
theorem a10:Q 160 [0x30a1659,0x4103917488f158a,0x2aa28ac055524926,0x30149240a15242a0,0x53a81d887fb6c8ec,0xae5b647655959637,0x2ac826e20ba5b2d8,0x5042091000900b05,0x92888a000001410,0xbc52078000005028,0x140bb2b80ab2c821,0x903b23b2b80ab2c8,0x21903b2269ab2cb1,0xa0a49659515502ac,0xb20820722e8a9e2b,0x2d44c55131d44c55,0x4924843780a49205,0xa9215029d40aa15,0x64282c3610de4924,0x9249091212048049,0x32107cd0a8d963,0x42842f9159159159,0x2d9087249149084f,0x249083e202a49248,0x48808109020ca8aa,0x81565882e82081c8,0xba40f8ac553a4a4e,0x2a898ea262aa4203,0xc920ffe029248144,0xba7b490a814ea076,0x1fbcc821b2b92db2,0x269a8dcaacb1a6ad,0x96452596145080a9,0x102a000910a2a152,0x2224291481480001,0x40a0502814014006,0x8542d14a645648a1,0x325b24924109520f,0xbe411452075c2240,0x830546c14a6461c8,0xa28a44ec52080480,0xd0a846c529922b22,0xb2421c92483ef907,0xcf241ef88a084890,0x86a505924924524,0x9249221090004960,0x1670f3c6092c933,0x924102ca45329101,0xa1948ea35c00d82,0x9209488428252d,0x403879e30f5c2452,0x440f1c0200edc000,0xa01028040a00a00]:=by decide +kernel
theorem a11:Q 176 [0x330d0a,0xb24925b14924900,0x8481242438808849,0x7032a2aa05596410,0x40e45d247c565a89,0x8aa262a898ea9249,0x90f014ea4902854,0x93a8142a072a2aa1,0x659040e4508ac44c,0x44c4092a2924c603,0x2248142a75215029,0x2750385042028442,0x2802402a4420914,0x811fc5200000140a,0x5140028542a32c1,0x423fc8ac50992d92,0x496c924101522884,0x237840c020848804,0x141649245249042,0x37880c8042600061,0x4554041000005222,0x91de410510552022,0x8000008de0100000,0x8140028040a01d88,0xcf921b6476572cb6,0x455656591b953595,0x92c96056c45fc055,0x96410c81d91d95c9,0x25b2269ab2cb1ab2,0x4965850420910000,0x2a46402a09202a44,0xa00000a29028028,0xa00140a68546c8d0,0xa53230e456456484,0x3924913b2422bc92,0x4227880c52080810,0x90200cc34282c924,0x8a49248042640001,0x110949541241214,0xd35056274208258d,0x924904084280021,0x85042028442000a2,0x44ea442092445229,0xa05000a280,0x2aa150b05299158a,0x2b25b24924904054,0x8a21310818001003,0x4050592449c91492,0x413110190084c000]:=by decide +kernel
theorem a12:Q 192 [0x342a1686c2a3,0xc84392492492133e,0x28a2920324920351,0xc23614fe4764921,0x3210e4924912911a,0x1506e06c29bc8ac9,0x2d92491452492130,0x906545540a6e596,0x41039174a5f1596a,0x262a898ea262aa49,0x24273c0524902854,0x90a814ea05054058,0x64527902090b520a,0xc4ac920492090482,0x5274204d0a8468d,0x6147e48ac8ac8939,0x24923b2145e4850f,0x1148212240a8541a,0xa0f09ff22b2492d,0x925b249241042648,0x21320542a006e13d,0xe45649249210e490,0x4120909182a0d341,0xa0d84ef924564264,0x524524909cf24804,0x820848901a1500d8,0x4df922b2492496c8,0x2426b892080b6020,0x8000226133d58848,0xa024800900000004,0x924c700120123625,0xfe0b6c8ecae596c8,0xaacac8dd6acc9aca,0x4b6581d96cae02ac,0xb208240ec8ecae49,0x2d9134d59658d592,0x4b2c282104880054,0x8812015040582348,0x4b700504af000a,0x28140005028a48f5,0x42a1964284b79159,0x224e4924b6492080,0xc90084c84a782482,0x320342a36468509,0x5f22b25b22b2421c,0x924524253c92424f,0x880a920808109020]:=by decide +kernel
theorem a13:Q 208 [0x1a8c8e0d0a5321,0x8fe491490c6f2431,0x7c90084c00001416,0x1b0c4f24924b6424,0x900904361b14a64,0x9248a49249249248,0x48006a61f0100522,0x2940b00086175014,0xc2e3a7428812010,0x4824000120104804,0x120904824034c1e0,0xd361b03226ccd059,0x81cbff0bef2d9249,0x6c8edb2492492490,0x9858f85778497bcb,0xce0ba417482c92ef,0xe22975cb9ee971dd,0x24b7e5b774924924,0x924924924924450b,0x5f0d85a7922925a0,0x4264859f90912485,0x9710050592492492,0x48042c7c92424001,0x42c3c3615fe49248,0x430215de4856f024,0x9050c80a0b2496c9,0x1492480426490482,0x88ac408704102c69,0xa91b0ace00028000,0x16c0000d95db20,0x6ea5254614d35659,0x651451408137157d,0x1a68c06c36556c9d,0x86cae4b644d3565,0x96352496501a6957,0xf204d36951001b10,0xd541a6d38d44d366,0xb01a0d34d3523522,0xb2d4a0e1b342bb1b,0x22b24b6492452276,0x2924909bf24921aa,0x826955cd44d2a79b,0x3580362151d58ac2,0x9fc92490594c29b8,0xa52f823852794c85,0x1f84ff909ef24924]:=by decide +kernel
theorem a14:Q 224 [0xd38f834d86c0c88,0x6ff96c924b64333d,0xb249249241652607,0x2ffc90b5f0585878,0x29c5c14694454454,0x4544e1e667151151,0x75116932b88f1a45,0x145145141a69a6c3,0x61c3e421c9019249,0x2492492175e490d3,0x83834d86c0c8869b,0xfe4921a7e4048724,0x924043ae0c924861,0x72fb973e482c7903,0xdf0d06f786850591,0x492492412171e486,0xef921b9e424000d0,0x6df08d9a2321b5e4,0x92480c80c8a49245,0x1d4921025059248a,0x4920109814920211,0xa0d9e0d8e8d7e168,0x8c86b7921abe4921,0x32032492492250b7,0xf2280a4c83538642,0xd1d90d3f24924924,0x91485b7921a5e28a,0x404d068f082d1190,0xd0f2433fc90cef24,0xc640649248947628,0xa026833783510c23,0x6199e49249087249,0x2451d52210d0a0b2,0x492d8a490084c920,0x80884800034d34d0,0xa532492292197e49,0x201090001239330a,0x195e4924b6292490,0x84c020324327884,0x880800d01411c924,0x5249240212000206,0xc298c92484352490,0x84c800101131101]:=by decide +kernel
theorem a15:Q 240 [0x2a1510d87df86,0xc3ebc8ac924924b6,0x42649249243553e7,0xaa2d34d86c0c887c,0x734167bf3dbc3d7a,0xaacb624e2b1596cb,0x62b249243d3c249a,0xe4c7924879f84c90,0x982af8297849a8d3,0x41a1328004d34e2e,0x69a69b1d9469a6c3,0x4d3cbc10f1ec9b0f,0xe69a0b1a9a5ef34,0xe0e8860dee823,0x5f8353a4090cd341,0xa77f08eeeca3b79a,0x7673af9d5c000000,0x830f983cbce00,0x16780416c0221d3c,0x410402028026a182,0x20000000b00034d3,0x4d64236934d361b6,0xb28d36466c361d1e,0x4904041b4806d200,0x6886c0c834d3563,0x5134d671a91a0b49,0x206c0a0b24914900,0x94c920808948001a,0x69cfc436064280e3,0x5134d362c6a269a6,0xb38d359652341692,0x4040a0b249149240,0x21204820220a0402,0x1cdc41009b340142,0xc1100000005df00,0xcb219099159673,0x31330d8680ce3200,0x80864510e5e208,0x2013140141918220,0x500006c164,0x8a4968936724393c,0x120121a0d361b032,0xd069b0d81906c14,0xd35934d48d05a491,0xa0e05538140e450b,0x8142e04d38be4553,0x9142e450b9142e44,0xd3565b6492492492]:=by decide +kernel
theorem a16:Q 256 [0x1aa82,0x294505e1114a0800,0x208d1413a4640828,0x8522a07c52291502,0xe2900014d2000008,0xf2a2aa05372c8208,0x1c8ba8278acb5131,0x544c75131580aaa4,0x9097218fe0292481,0x42a48940a7503951,0x5502acb20820722e,0xa07e2b2d44c55131,0xd44c554924863780,0xa492050a9215029d,0x40e545540a6e5904,0x103917502f1596a2,0x62a898ea262aa492,0x4317c05249028549,0xd42a053a81ca8aa8,0x1565904103917501,0xf1596a262a898ea2,0x62b0155492481d78,0xa492050a9215029,0xd4088a882081021b,0x291b0ffe6c403805,0xb00007cf00000000,0x68ec924014926320,0x90f8f241200202a3,0xa69a69b0d819069a,0xa834d86c0c8d05c6,0xa269ac9a6a4682d2,0x4950ac8ac924924b,0x6426fc8a43dfc914,0x911aa9c7cd361b03,0x221fbe5b2492d90f,0xcf6c924924905949,0xf7cf6f241a7c160a,0x1e0bb2b80a6e5904,0x3277647657015659,0x43277644d356596,0x34d492c950a886c3,0xffc8ac924924b642,0x64521f5e48a48b2a,0x2aa05372c8209dc8,0xba2a78acb5131544,0xc751315524921fde,0x13bd2490a85490a8,0x54ea1550a886c3f7,0xc92492421c84c8ec,0x921ebe4924c1d06a,0x21846c3f3a924920,0x75e421c924914062,0x522342a1686c5299,0x158a1322b224e456,0x492492084c514841,0xf085924909109020]:=by decide +kernel
theorem a17:Q 272 [0x32a2aa0543fe5904,0x10391750ef1596a2,0x62a898aa2608ddb5,0x4924864f80a75248,0x142a75275028574f,0x681d95db2416a765,0x6674d35659651451,0x4081191669a00030,0x6550422c22104001,0x46919020a2028a4,0xa290070e9000000,0xc2859641040e45d4,0x37c96a8a3a899017,0x549c39240ebc0524,0x90285490a8142a04,0x4544104022a810d9,0x4806c37310000080,0x16c005054,0x48590208241589d,0x8124867012010081,0x490bfb2b80b32c82,0x93bb03b2b924b64,0x55b565960da492c9,0x50acd22b24924515,0x927724909eea0110,0x10082878907e1b54,0x108200018a46215e,0x414405884f00014,0xd2000051480071e0,0x5542a206e215e492,0x49210e491d901924,0x924903df10542c12,0x1640820a4480493a,0x2490383a0d44308,0xd884f91d8a492498,0xc8439249245018a4,0x8950a8583614a645,0x6282b91590872492,0x4904062884423840,0xc021204082a16192,0xfe4082090564812,0x4124924365721561,0x82480056a7656674,0xd356596596514081,0x1a93400061855554,0x28555a09428250a0,0x942ac304900708c5,0x41b841040c8e0100,0x8140028040a01]:=by decide +kernel
theorem a18:Q 288 [0xaa0,0xadaacb5536462450,0x251c21fc0269aa9a,0x680db211a91f34d5,0x4d34d34d36d56d65,0x534d8a3a353527ec,0xe0190c8b7c223c02,0x1b0a88954ada8d4b,0x2c937122d12a6a55,0x5b51a99453a59654,0x48950da4adaad4b2,0xdb2b80ba3b96410c,0x9dd81d95c124b645,0x5b564ceb5699a4b2,0xc8ac95642b686558,0x2482015497c9950,0x6ac15b51a5075964,0x10493a09024204e4,0x80921ea84123e82,0x10172440477e46a,0x4924924550aa45e4,0xd22b24925aa1325b,0x2492427fc500820d,0x7c489d1069f13b02,0x43d504241d0411fe,0x23dd2204473c082,0x46781622de20070e,0x90012dc014227c00,0x3970071e110e2a1d,0xd50a83623be239e4,0x9230e488af92491d,0x901924920b5e4920,0xb1e4811be91ae0d6,0x6688cf924463c909,0x91872491d9249018,0xa48239203160e835,0x22fc43622de47629,0x249213222be49249,0x24064924542a32c8,0xa70a227e456284c8,0xac893924b6492410,0x19094ea21112e103,0x20109821220542a1,0x11eb05110f22b249,0x2496a84c96c90406,0x4500900848109881]:=by decide +kernel
theorem a19:Q 304 [0x1a6a93cd362,0x91f4071a0b34d54d,0x34dc6a8fd6341669,0xa6aa69aa9aadacaa,0x6a81d3cec9aca65d,0x1a8d0520da342a6e,0x34d918722b22b244,0x9c924913af249134,0xe2531490a3e04a40,0x83554114a4452820,0x58004517a05c50fc,0xa0f4144294ffa73,0xc5231148a4500000,0x3051b8da1b145f,0x228a29228a292032,0x4924983a0d4a8356,0x80b9144f249083f2,0x2b2421c9248a0314,0x75488d0a846cd628,0x7e48ac8c39249227,0x1e4897f91480c907,0x5f2486850b846c51,0x41f2421c8c392492,0x26fe489779149019,0x2424080d0a834d34,0xd0a53230e4564564,0x84392492489af101,0x9208081098240a85,0x41aa078160a27fe4,0x564893922b25aa13,0x25b2492410191402,0x132084880c89d109,0x88180d553eea8b4d,0x4f79b0d4f3c4efb2,0x202682d3ae9cf89c,0x755596c4df90d271,0x58acb65b15924921,0x97e0251706492030,0x91f38e7e44dbc260,0x3042f01542a19582,0x98c8ac912724914b,0x6456492080c50084,0xc40402083c204d0a,0x9a69a68529922b24,0x9149135f24920808,0x109000542a1986c4,0xd3ad1d9159224e49,0x248ac90a1f247648,0x3df520fbe48a488d,0x5533ea834d86a65e,0x64404d4531e9878,0x97f96c4bbc56496c,0x80ab249240ebc047,0xfe0c924061279f1d,0x3c90980c107c041a,0x30487aa8df469a96,0xf892cf10177e3708,0xa882208d71094117,0xf01a95f412ae921f,0x129e000010000001,0x738000a00b3c0040]:=by decide +kernel
theorem a20:Q 320 [0x3,0x2a7c554b81565904,0x103917551f1872d4,0x4c75131d44c75492,0x4869780a7524814e,0xa49d40a7503b2b80,0xab2c8234240ec8ec,0xae8eacb288d82348,0x1d9134d59658d496,0x596545540ab2c820,0x8b40e45d153c540a,0xd120544815120552,0x4921a3e029248142,0xa49d40a750391444,0xae6a20acb2086291,0xa550f11488aa7788,0xa445537c46452488,0xba92492492291a15,0x1b2c14a6456421c8,0xac84392491492490,0xd0e202a492498880,0x810419515502acb2,0x820722eaa1e2b08,0x6898aa263a898aa9,0x24914ff0149240a1,0x524ea053a81ca8aa,0x8156590410391754,0xef1584344c55131d,0x44c554924867f80a,0x493a8142a48540a7,0x5039515502acb208,0x20722ea9be2b0868,0x98aa263a898aa924,0x90cef0149240a152,0x42a053a81c285964,0x1045a0722ea99e2b,0x14513b1580aaa492,0x4c602924ea050a92,0x1503b2b80ab2c820,0x903b23b2b925b226,0x9ab2cb1a6ac92596,0x14108202a4400240,0x80b0461242914000,0x28028140a05030,0xa020802910008aa4,0x4a40922240124824,0x200001028009005,0x82402008a37415,0x11502285c4106351,0xa96b29013ee00013,0x3e00200001000edc,0x365763720b53b2,0xb33a69ab2cb288d8,0xa475140811a93400,0x61b297f01727421,0x93bb03b2b825b226,0x9ab2cb1a924b2495,0x4164a3f012a4d350,0x55202b410469a9ef,0x34241252b80a9010]:=by decide +kernel
theorem a21:Q 336 [0x68546014a6456,0x4b645649248a4924,0x81d7101904040120,0xd95c055965020903,0xb23b2ba3ab2c8411,0xa8903b2269ab2cb1,0xa92cb2ca8aa81565,0x9045a081c8ba2a78,0xa8b5120544815131,0x5524921b3e029248,0x144a49d40a7503b2,0xb90ab0c1948a4364,0x71aaec95ef96c95a,0x99d6a665a99823d9,0x1be6c7db6c055554,0x28149577a1412850,0x292963e32c5c2452,0x4722e8011ae0006b,0xf000a00028028140,0xa064513db2882b2c,0x862824561eb0788a,0x445573c450b11914,0x888b224919e92491,0x49244d0a8d960a2c,0x3e4564b64564b649,0x2452492435bc80a9,0x2492132020410654,0x5540ab2c82081c8b,0xab078acb5131544c,0x751315524922bfe0,0x29248142a49d40a7,0x50395ee2abbc0ab2,0xc82081c8baae78c3,0x96a263a898ea263a,0xa4463c921abe0293,0xa93a814ea48540a7,0x50210400082b80a3,0x2563864656809d19,0x3a82b93b92359492,0x4953e92483212b7c,0x140142a054ac724,0x48a20ac21c353c00,0x48240240048249,0x54b8240240201252,0x55043255baac8410,0x48d642495ae8249d,0x90485d837964325,0x678c81c01d958e16,0x59043255be0886f6,0x46a496472b1c10de,0x5904abf0956e118a,0xaf8a291175492442,0xc553a492150a9215,0xaeaa3c25440dc55,0x7c92484390d3f020,0x844ec0ac4ec92492,0x461c92087e486821,0x8c85081b154f23b2,0x5b210e49248a4924,0x81d7101904060120]:=by decide +kernel
theorem a22:Q 352 [0x2,0xa1510d87ff5a3b22,0xb2492492d9099148,0x3ef92292234e3e0d,0x361b0322026a27f7,0x5bfc267cb64925b2,0x36c924924901849,0xe9c74f2426033180,0x83510c2362dde492,0x133e492490152488,0x2090272218000485,0x68c88681390fdc0,0x4e8c9d48d469a924,0x925aba4954803425,0xb78252d9c0140150,0xa488a1704c21c514,0x37bc048048048241,0x2092569e090492a8,0x249001200d87ef80,0xab2c821903b23b10,0xf25b644d351bad59,0x634d076581496585,0x4202a02a4400248,0x88a1240283c0a16b,0xe00005005005028a,0xb4702814559f8068,0x218d90516bf230e4,0xb6461c9249149249,0x3ae202a08080041,0x96ae2ad3c0ab20b2,0x81c8bab478c396a,0x263a898ea263b229,0x24377c053a9242a0,0x5240a753a81ca8aa,0x8156416410391756,0x7f1589344c551315,0x44c76452486e780a,0x75249d40a48142a1,0x503b2b80ab237208,0x240ec8ecae8ea351,0xb965ea28903b2269,0xab2cb1ab25b2ca8a,0xa8151ab2cdd04103,0x917454f1516a240a,0x898ea262aa492436,0xfc052490285490a8,0x14ea04d3565e69ab,0x2734164d259a69a6,0xaa6e05934966ec0e,0x4d373395376059d,0x9104165105658968,0x20a980b42c450b11,0x92222a9224924924,0x91a150b4529925b2,0x2b23b2492492436b,0x8514522044060020,0xc282104050050881,0x20511154000028a4,0xa05000a00a05]:=by decide +kernel
theorem a23:Q 368 [0x125524064bbf,0x34d082091a685a2f,0x5d28235a08f62af8,0x4821b2b80b32c821,0x903b03b2b96d9134,0xd59658d0524b2341,0x34d5e7838107020c,0xd600d834d541a6e3,0x577f8d466b01a0d3,0x437aa3bc3692491a,0x1535692772492492,0x43f7c5145242b3c9,0x2486aa09abc734d5,0xdf9a8cd600d88b77,0x9dc924557c9143f1,0x1cf2215e41653058,0x2382ca64924c151b,0x1b14a6461c8ac911,0xe28a48a29102203,0x20821204068546c0,0xd8567915925b2492,0x2913b1492484c024,0x1b2b80ab2c820902,0x6e5d3ecae8ea351b,0x976ea289026e44d3,0x565963564b648410,0x866f3510d1a0d87,0xe700560000000100,0x32a2aa0546acba,0xf41040e5d3ba2a78,0xa8b5131544c75131,0x55249219be029248,0x144a48940a750210,0x412071f408610411,0xa31b0fce82052490,0x34d05c46e9900d83,0x4d5d3e08c35060d3,0x66b01a1658378d34,0xd08073510d492490,0xfff24ee49249214f,0xe49243573eb973ab,0x9a8304d366b006c4,0x1602e2e3e23170f1,0x18b779dc92492492,0x49248a85420145c7,0xc8ac92496a84c96c,0x92482031402084c8,0x84262060643cc200,0x37170f22ee492490,0x86a13210e4904054,0x8221241138931081]:=by decide +kernel
theorem a24:Q 384 [0xdc30491a,0x6acb2c8d46e63ba1,0x468d82334ddb6d8,0x2a88609428250a09,0x42a346637848a48e,0x633ba2a7000001c7,0xc020000102800500,0x8140269aae34d64d,0x355351aac36d34d5,0x6d6553522f8d34d2,0xa7a36317e490d87f,0xf37155c000363655,0x6c9d086cae34d356,0x59634d492cb662bc,0xc821b2a6e469a8dc,0xaacb1a6ebb2c8a4b,0x249564255908242d,0x482b12b3321b4900,0x9008215274214d60,0xb9a0e0591e7e1590,0x72f7cd04d54d41e1,0x59470aca3958e6a3,0x977e6b13f0acb11d,0x161fe15961ba2c2f,0xcab73584e8b07f6a,0x90f64366edb6c6aa,0xc1748d2152102da3,0x578e69abbf34fce1,0x41b4052120e00a4,0xa29a581e11ee046,0x3114800006a2c075,0x50b91488abffc8a1,0x7226a20a46959658,0xd3565b6492492492,0xc28212445082900a,0x80a91092000a2900,0x28140a05019,0x457ee7b54e450b91,0x42e4594479ea9c91,0x1565b5d5625adb24,0xb49248a48a4b0a2,0x8412445024080a80,0xa9148008ff011ee1,0x1600028140a00028,0x140a1111aa115f7a,0xf9d22054881522ca,0x20acb2445480000c,0x40000000002230ab,0xdf05b41049114361,0xb0824abf4956e910,0x6229000140a0,0x5000a050888cf629,0x488152205489a882,0xb2c12445000000c4,0x1021c104,0x6ac6a46c2a38000,0x3838000000040000]:=by decide +kernel
theorem a25:Q 400 [0xd9ddb31,0x5f0156410c85d91d,0x9537234d46e55658,0xd375d964525924ab,0x29564208241589d5,0x9935201201048508,0x580d4b2084c2e02a,0xc10081b00010db1a,0x9259614108200090,0x2092088a00000145,0x2000050280050281,0x40a6b05d048d2014,0x8d2b7f0a90816d1a,0xbcf34d04d0420836,0x80a4249c01480452,0x4b25c12011880400,0xcbdf4094104122,0x2805222a99c361b0,0x824acf4814080000,0x31008000a0102800,0x5009ab3381cb1a8e,0x373399c69b165b4c,0x6ad712d2c4bc6e25,0xe05104529102a440,0xa9102a44d4415860,0x9200000000000000,0xca8210215210251,0xa6a5dfe118412405,0x2123e00028a69647,0x81408c0a29000032,0x28adff226a2c0757,0x2285c8a172285c89,0xa88291a72cb2c69a,0xb2db249249249614,0x10821420a4080a91,0x92000a290000000,0x28140a0503028839,0x16515fb9ef22a9c8,0xa172285c8b2882a9,0xc91072cb6baac4b5,0xb648169249149149,0x6141082081024082,0x2a452000028a400,0xa0500002817228,0x9ed221111aa9108b,0x21d8fe9102a440a9,0x165105659222a480,0xc400000000022,0x30a082da08208134,0xd082492add220000,0x145200005028005,0x2e451533a442223,0x3da44529102a440a,0x91351056582488a8,0x31000000000]:=by decide +kernel
theorem a26:Q 416 [0xc281565904103917,0x4f7222628ea26004,0x5524926ce0292481,0x42a48540a2502ab2,0x104120aa428d1259,0x3b90a33302480492,0x4014995eab222a20,0x8201150194198924,0x850932dc00000002,0xdecaed85c905a9d9,0x599d34d596596514,0xc9d18164d0001824,0xaa0b2090a69a824e,0x25464a8412c69a12,0x4920421520810020,0x92a82c9d49215564,0x20905429990da402,0x4824861595eaa05b,0x410401488a2a7085,0xd86c24902aab500,0xc4020000102800,0x500800500e545540,0xab2c82a42c8ba7b4,0xacb5131544c11bb6,0xa2608d554022a924,0x90e5f1249215242a,0x4ea0550a80b3214a,0x645628ac96c92492,0x48202a4920988808,0x418502acb20820,0x722ea99e2b145513,0x1454022a92493180,0xa492050a9215029d,0x409a151b206ca645,0x4016496c9248a28a,0x44e880c924c44024,0x190ab0c1240026e6,0x339a6acb2c8d46e5,0x97a10468d8233722,0x68db6c0d355371ab,0x1ae9ac9a8da4d355,0x351aac36d34d56d6,0x553525f8d34da51b,0x194f2486c0eb9b8a,0xbe0001b092a804b2,0x75242aac841216a4,0x158959990da48048,0x410a93a10a92a90,0x34d41589d082091a,0x69ab464fa8a242ec,0x557000436776cae0,0x2ac82193bb23b2b8,0xd34d59658d3524b2]:=by decide +kernel
theorem a27:Q 432 [0x6c0,0x5590436096c89ab2,0xd8d492496140a6e5,0x90410391756ff25a,0x898a3a8980115492,0x481d780a492050a9,0x215029d40ecae428,0xc12580ab0269ab2c,0xb2341a6e44d1b6d8,0x1a151b234294c8ac,0x96c8ac9249149249,0x19de202a08080041,0x85155010052228a9,0xc21420a4408a8542,0x2429008000001028,0x1402050080000b2c,0xb2d91d95cb2d9146,0xa372a96b53395d8d,0x376c96cb67db0b90,0xcce5fb9a6a372c9d,0x6591a8dcb2f4208d,0x33046ce44d341db6,0x76db6556ceaeb53,0x33f2272cb2c8b15c,0xf69536d44e673aaa,0xa27337ddb55b99ae,0xaab91551aa4f49be,0x673273f3512fd223,0x3a443f42a4854920,0xa80b04a991056274,0x20828a40a4523a8a,0x40884a000412550,0xb0485559082090b,0x6255664249009008,0x240842ecb67c8518,0x24b0059c3cf34d46,0xe5565923432ce44d,0x346db03b6c12667a,0x824a934d4154325,0x4208d4a3f34d0b0d,0x998e90408010c151,0xb20a5322b23b228a,0x28a28a44e880c800,0x20c28aa808200a4,0x4515384281208812,0x5129200620100000,0x8140000a01028040,0x542a105828c87915,0x92d91592d92496c8,0xa492487371015249,0x24d9c80810418788,0x32a2aa0559641040,0xe45d63fc565a898a,0xa2608ddb51315524,0x9232fe029248142a,0x75215d183a053a81]:=by decide +kernel
theorem a28:Q 448 [0x35a8e6ab,0x8dcce67026b4fcd5,0x4d21e55958be56fb,0x2ae69b9b99697e65,0xa3e6b11d8eec3f4a,0xf9ac9ac9dfcd076c,0x327c0e133e072391,0x48859648e052a056,0x8508a1623040d2f9,0x96186e23617a492,0x3bba05240a452281,0x5590820868964ab7,0x6b3024d2748042a,0x4924cafc8e456596,0x48e052ba7685c8a1,0x7238dccb47d6259a,0xc2711b07d2491dbd,0x29205229140e545,0x54dcb2084565a898,0xaa263a898aa92490,0xfff0ace9248542a4,0x8542a750ac67541a,0x511511511512a39f,0x9c544545d445a529,0xe23c691451451453,0x42a32d14a6496c8a,0xc8ec92492490e9f1,0x451488190100080d,0x35055214208286ac,0x9dc9a2f06ca9469b,0x60d0f000401d99f,0xe92496caec320b53,0xb1a6e4acd6acb200,0xd34492080b26b41c,0xc30546d0d0a5321,0xe4564888722aa28,0xa28a040884c90492,0x808848101aab43d,0x5169a6e360c20268,0x2d93ec8f8438ac56,0x5b1596cb62b24924,0x6132490e8f01921,0x301824f80ac285a9,0x1b200dc053400004,0x16b9965a0f99c6ec,0xaedb3bb2c6e2aba4,0xa9a6acb2c6c51451,0x1a69bb6db1a8b3fd,0x534d04d44aae2a7c,0x6eb9f32cc7cce65b,0x9b8114d54dcce671,0xa6d268381649c2b2,0xe67b9a0ed54ae94,0x749fb21b376db6d9,0x5db0b9637301cd35,0x659686aca280e04d,0x76db6495402c121,0x5564208241589dd3,0x321201201009d081]:=by decide +kernel
theorem a29:Q 464 [0xb66400,0x18a05432d40,0xa950281496592082,0x5842844b0000000,0x1100554104104594,0x5841052c00000000,0x1062b018d6792c,0x86038d771a6aa683,0x51a6b13cdca9b2d4,0x6c8cc36075f604d3,0x5534d355b5954d46,0x820a4086d1a69a69,0xf1b99ccac0ea6b1,0x1cd341d4d373395c,0x6e4cb57f06d96abe,0xa692cd4c82cad9dd,0xb2b9646ad91d87ef,0xa2a8d514c81d9134,0xdc8866e5565b1a6a,0xdb6d815915b23566,0xe69aab1bd536dcd1,0x7373399c09a4b63b,0xb0fcd6739aae3733,0x99c09a4b35536dca,0xb36eb59552de6b26,0xb2797341db2381c2,0x6fc0cc8230410040,0xa0c3755965904208,0x824d5f0016d225,0x8000011602a8aa2d,0x82000289623617c,0x565b046849208c02,0x15568752a1d0a800,0x3c780400081408c,0x26e37238dccac90,0x269ac2734d371a6e,0x57338dc1b65aaf04,0x2d9a692cd40b2c82,0x6a2c1aaa2a845e37,0x330404d2588d83f0,0x47159249208c0315,0x8bb8ec562b047249,0xf0f019203118238,0xeca9b96410d95c0,0x5596410c8534d596,0x58d3524b23510553,0x8140e450b8142e04,0xd458ceae45539142,0xe450b9142e44d356,0x5b649249249234d0,0x820a1b934de0d92e,0xfd1a6c18353c208b,0x1822f667fa49246e,0x54d4430684ca341c,0x7d604d35534d3555,0x8fb2ac34d069a6b1,0x3cd06820ea32f043,0x6365b3e4283424b0,0x59c3cf34dc96de6,0xe55659641967238d,0x346db6c0ec3d7db0]:=by decide +kernel
theorem a30:Q 480 [0x596000000000000,0x18a804369c4a21,0xa452c304900000,0x50000000000082e,0xaad9f198b28b0820,0xb28a586092000000,0x2c00022022002,0xba9304115b2e2c2,0x829609240000008,0x8560201128018044,0x2900000000083158,0x3392c01c0642b664,0x16000000102a1,0x8c340a9500d02800,0x2201062b0672590,0xc06361f215601100,0x20c6c7cd6,0x3c064b218082d808,0x200000816361d041,0x45014e8000005240,0x2090002482496,0xbf83404948939209,0x246b7c92492359e4,0x4144064105020a,0x11a312d244245244,0x5000,0xa010410499495498,0x4105000000500000,0x20c0624e4b1590c,0x72a2aa165904103,0x918ac51411baa2a8,0x12549248d7780a49,0x2050a9d48575029d,0x409a8a5864920000,0x220000105,0xdb41045945841052,0x5820920000000110,0x15808044a0110805,0x2000005000000008,0x3158d6f92c064301]:=by decide +kernel
theorem a31:Q 496 [0xc28082000008,0x464102490a480000,0x3100814000114002,0x8a7b0081456ebe40,0xb580000000030318,0x71b9f0192c860296,0xa000006e3800020c,0x5603067009f2180a,0xa5205e19963241b8,0xe002c00000000000,0xa0824575410490,0x99203041000a8200,0xa81400c40250450,0x21102800005b0081,0x40028a0114002804,0xa2811a04234b6fd,0x211040a81088a91,0x4b0c12c000000000,0x44000008d04252,0x49249236de402800,0x80580192492480b,0x60628200000a4636,0xdd04144058082400,0x900000100800900,0x824020d0125224e4,0x8248db9249241051,0x190080082800000,0xa0000004180c49c,0x564b21809a8a5921,0x9200000000000220,0x105db41045845,0x941070a165904103,0x918ac51551445540,0x92a4924c60292752,0x50a9215d3da053a,0xea05000014000000,0x83158db80c964301,0x960000000000018,0xa80400c4a0110a45,0x2cb2410000006200,0x20baab6bc0,0x62ca0822c2040125,0x2482490672419c92,0x4804804040105101]:=by decide +kernel
theorem a32:Q 512 [0xa5c8e88,0xa88a8b8fc544515c,0x6ee8ae2f44545d44,0x52497139249228a7,0xb145145100494920,0x92383e4924904144,0x640208280132122,0x3221229220000000,0x28005000140208,0x2092e1f165161041,0xc28ae1f010400001,0x8c820a2222a8812,0x400000e170081400,0x102814014500814,0x26a296086480000,0x880000417,0x6d04116116504149,0x60124800000000ac,0x4021c0e25108052,0x50000000418,0xac707c6ffc964301,0x5b32000000020543,0x2d40a6fba95021c0,0xe00ad040000108c6,0xffa0826fbc4014de,0xf009009000a48240,0x10482400402090,0x9a8dd8d5ae0106c,0x6b897a9b81c467cd,0xe7041d0e074a1d40,0x9410405491159412,0x412205c000062050,0x14014000804535,0x2351d96372186b89,0x610471a31670388b,0xf9bbe083a5d0e043,0xa8128128204a488a,0x6a082480b8100000,0xa01028000201000,0xa0102804330d0929,0x2412492483392480,0x4164000101105c28,0x800020119024844,0x4542920000621160,0x28028a7b005008,0x14026a2961824800,0x8800004,0x176d041165161041]:=by decide +kernel
theorem a33:Q 528 [0x12d400000e970000,0x4195b80cb604e430,0x1c4315d6e1659d5e,0x82081c8baea795b8,0x9d2622629017548e,0x8f92474fc0527524,0xa15d490a814ea05,0x20d8003a5c000000,0x39fc000831583381,0x38038e5780a5a9d7,0x5000058003a5c000,0x20c747cb6030270,0x7014b0000000030,0x3158e8780c964301,0x4b50000039fc0008,0x31580cb9c09c8602,0xa9481786658c9073,0xf800b00000000000,0x2820929d504124,0x26480c1052592582,0x8e6112c21400000,0x8800015504104116,0x50411614b0000000,0x418ac0639de4,0xb019080054100052,0x5cce01400c402504,0x502110016c000b60,0x1005140a00228005,0x140a2b91c026b9bf,0x2cb0a85c81156390,0xb9659038dcb6db02,0x9469248149228a45,0x171fa011a084a491,0xcbf248e5792393e0,0x100b003249249,0x1c6f30a020910000,0x2409244a04018800,0x40145028140a81,0xa281457178c43,0x15cce16590410211,0x8e5f8898898a2924,0x88580a49d48180a4,0x8580a75020b60628,0x251840011cae8628,0x48a2040001201009,0x2412002480482402,0x925c4e016c0c504,0x148c727a0828,0x80a8104804800004,0x8008040048041201]:=by decide +kernel
theorem a34:Q 544 [0x12400c90,0x150410087878,0x9442014b00000000,0x20c56031e0f259,0xc041a9e1e0291e0,0xf148248ef7923bbe,0x48eff92490080009,0x2cb241040b085089,0x60000000002aa082,0x822ca2c20829600,0x418ac063,0xbde4b2180a4b2c90,0x4102c21422580000,0x222aa0820822,0xca2c208296000000,0x831580c777c,0x9643016533b06d6b,0x90d5976be0d86f53,0x4dc0e25fe773820e,0x8739bf021d409410,0x150491159410cecf,0x480b822c01880000,0x2050280450280e,0xa04a04a04a090a29,0xa8209202a0400000,0x2804002800804002,0x8040a010cc3424a4,0x92d824906724b9c9,0x2480012473b88088,0x2818501001000232,0x4208c5490a48458,0x31000000a010281,0x40a01028aedf0924,0x72c904102c2140c4,0x14800044000575b,0x8208208a13161041,0xd7576bed59d76a0b,0x659ccebb535d9e08,0x26babcdb41059841,0x52c000000000018,0xa8043b1c4a2100b2,0x8a58609200000000,0x2c000220220020b,0xb68208aebf161041]:=by decide +kernel
theorem a35:Q 560 [0xa94b0c,0x1240000000000000,0x8286754104594,0x58410432cc0d8524,0xb6491d1249249240,0x24004c4098880841,0x20d8c6a082290541,0x436c4a21008052c,0x831580,0xc797c9643010cb20,0x86e29203249245dc,0x91e5f249249b0792,0x7be0000a00a0003,0x32d92c860315808,0x5829159148431241,0x1161402210912098,0x880a452c30490000,0x20ba,0xa8208b28b082082d,0x8082000008464082,0x51022b00000622b0,0x8140028a7b00,0x814552b000000008,0x31583380c053c860,0x29148ac332c245a4,0x8800000000014000,0x82eaa082ecaec,0x208292cb24001480,0x28188000000000aa,0x8208208b28b0820a,0x580000000001062b,0x18f2792c8603951,0x55029b9641040e45,0xd78fc565a898aa26,0x3a898aa04952484b,0x903af0149240a152,0x42a053a814965920,0x8205842844b08214,0xa000005541041045,0x945841072a2aa053,0x72c82081c8baf178,0xacb5131544c75131,0x552484b90c7f0149,0x240a15244a053a81]:=by decide +kernel
theorem a36:Q 576 [0x1045d80148d0490,0x1880,0x10058220e440591,0xa482000029400000,0x1880054e66102,0x2492406492492400,0x4003020062764924,0x91eaf201f0071531,0x5cce3ffe09189189,0x2401c7efc8fcf8fb,0x7924018ae494c7db,0xc01c9247d3c01c80,0x80e3e5defef4f800,0x4044124000000006,0x4001fee002400,0x40240003d1c20484,0x904107f7a41fce82,0x4019048924924924,0x9279fa0b301091fb,0xf145240148029008,0xfd79247c7a501809,0xdb40091f9f2485b,0x9241295140248140,0x1c8f77506045040a,0x6bf1c2cb20827494,0xe820c753a0a7497d,0xfc063ede28a48924,0x9249241f5e022d00,0x446081420008fa75,0x14e84100e2028a0,0x2410492f9f00,0x82402402402d8082,0x6205008163e5d0,0x4147c7a7603363e0,0x9048140200241,0x2010482412010087,0xc380db4100310281,0x1efe8208071eee9d,0x9000092412480090,0x90480092412297b,0x7bd9e905d20b25eb,0xf88af577a7baf477,0x4979fbcdf63e4924,0x9249249249249385,0xb2c82081c8c96a8,0xa3a8988125483392,0x40ebc05249028549,0xa814ea041a02924,0x8249248ec9248000,0x80000000a0000,0x3150db128840201]:=by decide +kernel
theorem a37:Q 592 [0x820a000080002100,0x4010b70212e,0x20080ae080a0836c,0x140000405c005000,0x2008578108f1,0xcf08405d0400080,0x2101580b24667b64,0x92492492843a024c,0xc112490bf9203209,0x3fbe00649249203,0x24853c907f812590,0x4908638401924894,0x29249284fa507748,0x12136c1103fbd042,0x201c5203242fc490,0x1324924924906f82,0x16e042bd04000010,0x2c853a0a20a13f01,0x4e80000492052412,0x12002090480492d,0x7f0092212e0423d0,0x40025421c0907f41,0x507704c837c8002,0x4900120120900120,0x2482008bb000100,0x80a08c03c078d005,0x682506709417c24e,0x800a4e8000000005,0x20401c04100c000a,0x7e3c5d8020ae0413,0xe0823c0440fc0000,0x62b000b480180002,0x1f5e0060020305b7,0xc3bdbc02040dc000,0x280a02480000,0x1ece22020,0x80aa9a1102800000,0x90040bc00014,0x5000000a4409c04,0x80a105a67b649,0x249249205a010101,0x1024900000000000,0x100900014880f84,0x9481200401c0508,0xad059fffb6c9249,0x201a4814924816a0,0x202e00000042016,0x7af8]:=by decide +kernel
theorem a38:Q 608 [0x24054b0092,0x400029000002b010,0x888b80638840313,0x7c301405928f0893,0xb2ced997b2897a05,0x14eaa052ad42814a,0x24e0000001cfe000,0x8315833910f80b7,0x90c052c000000580,0xc498042ac447,0xc42015b32c801460,0x102a196a054,0x41d02bd02222e00a,0xd04ab00000846443,0xd055a0a20f100543,0xfc1200000a010492,0x4920900100920,0x900a196092080000,0x15808044a011088,0x5b84125a1de90411,0x49200a23d5008940,0x22110af480000011,0x418ac19c9603,0x2190a75b0640021e,0xe0000008150cb502,0xa540a84fe42ad0ef,0x11000000c400000,0x20c873cb603258,0xc842082082c1b58,0x6c4b586230c5200e,0x540201128044292c,0x854b12c20a1be112,0xc225800001100044,0xaa8208208b28208,0xb08490c864904050,0x480287f5402011,0x2804429600000000,0x31001062b0190d,0x792c0642c92d06c9,0x6b3219c862062022,0x2c0000c4020,0xa3088ed041465041]:=by decide +kernel
theorem a39:Q 624 [0xb66,0x4000160000628150,0xcb502a540340ad6b,0x80000000418acb64,0xb2190bf8088d3c8c,0xf85232f22b2484c5,0x2402032402080892,0x439e406041141041,0x6d464908c38208b4,0x225108070452432,0x5965a86545bd22fc,0x10502a550a072456,0x8322ef2d,0x83392c8602914b0c,0x1240000000000000,0x82eab88cc5945,0x8410524000000000,0x8820cb6032590c06,0x463d640000020c8a,0xbc457c19c9643014,0x68000001062b0196,0xc96430134461c286,0xc8bfc91779249249,0x2426480c92486c5b,0xc1a6c36064404d46,0x2cf15f9157564915,0x924755924920b018,0xa7c9240613240603,0x228f010000000000,0x4196c96431fbf018,0xaa43000000160000,0x2201968044a210fd,0x700a0da400000000,0x44002804196c0,0x64b227f218080dac,0x148ac51412402280,0x4109122744262064]:=by decide +kernel
theorem a40:Q 640 [0x12319833392,0x49019249b4792489,0xe492492487e4920b,0x1e4890c000000580,0x88065a0110894,0x3fdc0290c0000000,0x88005000065a01,0x1217128840200404,0x4108200000116008,0x8f8000048000a012,0x20483c2410c000,0x1100cb4,0x2240e210fe700a4,0x802c6cca49225885,0x22d0089400c0268,0x6f53747fe3ee0360,0xc28df04194060e59,0x473d651bfd91b1ef,0x8f3b3b625a85235c,0x10502a540340ad99,0x23be0000628150c,0xb50cd4a80681c816,0xb66408ef8000000c,0x502a196a05475d00,0xd03ac73d205e1864,0x846dc00000000028,0xc039810f7041463d,0xa0838c71e18e0304,0x14b000000001100c,0xb40225003008851b,0xa37f808db8000001,0x643187067258038,0xa5843bc18d3da0c,0xb0b6c1c8d1b33ad7,0x8d78319fb4196104,0x2180000000002201,0x8a819894421fde01]:=by decide +kernel
theorem a41:Q 656 [0x41,0xb6204048dd20688,0x2022c0112f0,0x20014014004,0x12b58d0060c82ac,0xa1c19618678212c0,0x1100c544,0x9fc4a21101700c10,0xb72084a0246846bc,0x4000008000000005,0x1019c994764906,0xf618601b08a0d8c5,0x9c0e5749dc1074ba,0x1c08496000000000,0x3150089378,0x94420148a5964920,0x3100000000008,0x8041755933b6c594,0x5841059482282082,0xda186c86e5f2a01,0x89442011b97405,0x25025025048516a6,0x8209148038460000,0x140228000040a05,0x10081402160000,0x3100c54420112,0x80180448c6726614,0x92492d8249249249,0x82122490d71091,0x1001aa4be24ae10,0x2a82339618078232,0x8dfe40493f491f20,0x82292482a0820662,0x510880380647e02c,0x1b893c8dc15466ab,0x85ffe0a400000008,0x31590cda3c9600e0,0x2960000000000418,0xac917c913c964301]:=by decide +kernel
theorem a42:Q 672 [0x41b000000008,0x31583380d790c060,0x2b500000020c5603,0x258f257f218082d8,0x8200000171495fa,0xa204a0480480492,0x7b00004920000659,0x2f33b6664bf1ffd,0xaedb6c4b40a952de,0xaa0542a0ce814b06,0x4000000000628150,0xc5502a5505f40ec2,0xe4900c8c11c30642,0x29918c95e3ee9640,0xa95ba59d540a9542,0x81496927c7bd9d52,0x5e5b249250df12a,0x57d5008044220ae0,0x1c901b0586c10489,0x6214a8040225104f,0xb3904504321464,0x4b923c79c2186c02,0x12af4abaa0100894,0x420149644bcce656,0xcb249200a5402011,0x2884411c2c000004,0x40000062a0662510,0x881b8040012094f8,0x8440000020000000,0x140140040080000,0x62a210089440,0xbc0231a00cc82aca,0x9c19618138210d80,0xc5402,0x253e25108046b23f,0x430129701b89bb20,0xa4de51e0cb0c07c1]:=by decide +kernel
theorem a43:Q 688 [0x950dc,0x2000000000000041,0x8ac19c09c864ffe0,0x2960800000000000,0x1893008a178844f,0xdc0390ab66590016,0x5800000018a05,0x432d40a09a01a072,0x156a13a011002200,0x1400000000083283,0xf2d80c09c8602282,0xe00ad0540f048a03,0x800102c9ffa13f74,0x94038a029d00120,0x9000a01048240008,0x241209009209267d,0xe0153af4a71f9648,0x5282058428473000,0x99ba7dd504,0x10412d84e60e0304,0x154e59960b9efac0,0xb58e40bd502f29bb,0x86f240b4924924a6,0x5e0829ef54107109,0xcbfc06083acf9d9c,0xcb673399c0b6732c,0x173df673399d674e,0xce9b786d9db6da64,0xea39eb820a79d504,0x197b80c10679eb09,0xe3e1925902c3204e,0x7f4d9f653bf40a77,0xd540a09a977a056b,0xaada800000000000,0x831580c9dbc09,0xc01c0759d7ad417a,0x8d674e273e6a1387,0x4d7c4d3c000000,0x4c7c10538eace,0x5c6614f09cb9c060,0x83ace3d205e19963,0x24270e0000000001,0x4601cc098b820a6f,0xd260838cdfe5be03,0x41c855a6ef36f9b,0x3800b0002c0004d7,0xc0000130f0419357,0x96c0604e00e02836,0x1b4809a780000000,0x268e0832d80c09c0,0x1c064cfd4cdd2997,0xe1a64e90c263e04c,0x5c0004c3c0000028,0x10536ea8209213,0x41265ae260e04bf,0xd052f704a9778001,0x2c973a12df40980,0x38a029d001209001,0x2010482400082412,0x9265ae092659e01]:=by decide +kernel
theorem a44:Q 704 [0x90a3ba1a8d4,0x64a75e900a820804,0xcc047c4201375d8,0xb8c35d76a8b21bd6,0x86f3a70d9b49f041,0x35504134670c2082,0xb500000831580ca4,0x3ca4bc86020d34d0,0x7552480c93979252,0x3e4a43c9249251fe,0x4906428ee35da8c9,0x4e3d049050b82080,0x40228de21009aa8e,0xeb50001387000008,0x318701833946790c,0x4da378080a80000,0x5c8eca33c0a284a,0xc6342f9bf808b03,0x1458000c40a00158,0x1884b2c800000880,0x11000a0000000196,0x8a2f804041c42014,0x5002055b0152,0xa85029861b0269e0,0x20c065b01ff2,0x180c546c836148c3,0x922b1412499fc904,0xa2b880c400021224,0xc816b6ba80000039,0xfc000b0000000418,0xc3944f80c073c01c,0x56baad400000000,0x418ac060ce037e00,0xe0292cb041048000,0x2215808040,0x4c42282e01a23ecc,0xe5902f33a86f99a1,0x3edb6d950fd02a07,0x5502a1540f408484,0xf1d0412cc8492421,0x4085402026280e01]:=by decide +kernel
theorem a45:Q 720 [0x8da723,0x51d8dcb2db0c3018,0x607297f537c1074b,0xa1c0aa72172cb2c6,0xe596d92492492481,0x69af68208b28b08,0x20eab5dab3ad31f5,0xd753762e86ac84b3,0xd688f3e70d8209aa,0x4f3699e0820830c2,0x82a94b2c1240000,0x82a4,0x7549941049841059,0xa63e5965b5c91656,0xd902c173df492492,0x42d2fd47ea820820,0x8b082082da1296d0,0x14b74bf410481789,0xa9466d27d04ca189,0xa31a1fcf5c045804,0x8940001205000002,0xcb00000022000050,0x18a8a5b80404,0xc4201092c000009e,0x3800000c54022e60,0x26e2100a5a800073,0xf8001062b0183380,0x9f90c04d043d8d34,0x2923b249049289f2,0x49083f2410102120,0x1041040dd46412,0x4900a37c08a57804,0x4a2100a369586442,0x45a4a30000000000,0x41776fe082,0xecaec208383bb636,0x45103228a2924924,0x98874afdbf8372c8,0x2081c8c8ea96a8ad,0x881a6492481d780a,0x492050a921502854,0xaa52c332c2480a0,0xa00000000000001,0x544ea8209213240,0x60820d34d34d0a49,0x2482493b792494a7,0x9258f24920109000]:=by decide +kernel
theorem a46:Q 736 [0x496590a82081,0x610a112c00000000,0x554104104594584,0x1052596482081610,0xa112c00000004401,0x5504104116516104,0x1496590a82081610,0xa112c00000000055,0x4104104594584105,0x2c92000000001062,0xb0194ff92c860296,0x83158,0xca7bc9643014b00,0x20c56032,0x9df2590c04d14ff0,0x82d23cbe494f7925,0x3be498c922924922,0x51441d4094094104,0x9114d41049015020,0x6200005008005001,0x8005008140221a,0x12524b60924b1e49,0x2080892410110500,0x48a582192000000,0x417550,0x4116116504102808,0x2000008464102491,0x248188a000311580,0x5001140028a7b00,0x8145a738070a0208,0x29124f715489,0x4225012400000480,0x40000205000a0104,0x8040082000a01400,0xc40250a5021100b6,0x280002d88c002800,0x8a0014020500811a,0x4234821c2208150,0x20540a452c32232c,0x2c000008,0x80004084a44ec925,0x7f24814710120010,0xb10324924c28082,0x8463a912844,0x8024900002a04004,0x800a040028041201]:=by decide +kernel
theorem a47:Q 752 [0x325860920,0x137547d5c960906,0xd33aa8e8411a3622,0x1026e440c0615ed8,0x2a82141282445009,0x2836354fc2452440,0x3aa3e000002d8040,0x205000a2d43c0,0x2051504804855544,0x8041b0ce21695375,0x14081d2a5e0042b0,0x96ca859041277607,0x4b2bb24924b22b6,0xc16410c81d91cb25,0x95676483696cb029,0x6456c86400295494,0x4e80b00900904284,0x82056476574772d9,0x3a324de432155d92,0x46a4b22b64d9a882,0x91a6a4f8140e4522,0x29ef029114da8fe4,0x2e59659134d596d8,0x96924924924a8542,0xd0d9087249249249,0x2545e28a29098819,0x1924a83c9307424,0x6a9249263210e452,0x2894764819096915,0x5245099242405041,0x588a49016c0c5040,0x148ca8bc08292,0x30100008b000001,0x48009008c402360,0x6c8ac5025227645a,0xef9098042649850b,0x2c827722b45628a2,0x2aa749514920ae13,0x2248542a49d75215,0xd43d115a22a228a2,0xa350774545d118a2,0x3149249249145145,0x1454965920820584,0x2844b00000000015,0x5041041165161041]:=by decide +kernel
theorem a48:Q 768 [0x6c000000,0x220020c065b2590c,0x630d1b915804400,0x20cb6030,0x192c8603b63533b6,0xc69b91a036cd65f2,0x8e3462ce072a7f0,0x2083a5d0e05561f2,0xc8a172d8d4cd63f6,0x25ec4b4924922924,0x8554b8208208b28b,0x8209aab0eb00000,0x500831870,0x1957f92c86026a45,0xac0000000106032d,0x80c9643014860000,0xa300001100cb4,0x225108abb805945,0x2c90c90000000518,0x44105db410,0x45845ab7820a0800,0x72a900836024aace,0x8249d085692d91d8,0x1d1dcb64e8c959f9,0x390d8221bd91a92,0x5915440dc9248439,0x2abf22913b003249,0x248c392a9f2410f8,0x582892020ae24024,0x9d085612901190a1,0x364764843504524,0x924c640818042648,0x1901692abea280c8,0x20ae00a012aaf149,0x203850b2c82081c8,0xc61c51451175024a,0x92492aaf014ea490,0x29d493ae9ed3aee1,0x42cb20856115a553,0xe291175452442b84,0xc892150a92481741]:=by decide +kernel
theorem a49:Q 784 [0x6,0x4dc1bd8dc8368369,0x2659ac7e972b7f02,0x83a1c0ea9fa4800,0x5e065b2580,0xc86032a6f86181a0,0x54964502ad04152a,0x850295c96342c164,0x40c8a055a082a550,0xa05571d0402099c9,0x28c80b2402152010,0xa92480a90392c1bd,0x92c96d59f40ab410,0x54aa140aab3aa721,0x72cb2c6ed933b249,0x249249020ab5d504,0x116516104148a586,0x4920000000000000,0x4175504116516,0x1041c28082001212,0x22c8104922018080,0x5008000040a0,0x1402050086f06c2,0x40000000005802b0,0xe0830195bf92c860,0x3156456fc3216925,0xb249249249213248,0x9492afe9295b74a0,0x2a02cb2086e48a48,0x69f9249210e48f07,0x9249220e480c0021,0x12401110b2009008,0x549d4956dd204218,0x2200140,0x62a01128ad78840,0x2ca2961824800000,0xb00008808800,0x82eda0822d69c584,0x1072c1b06e1b567d,0x2ad04152a850281]:=by decide +kernel
theorem a50:Q 800 [0x1b,0x66532b6dab296a35,0x65dae10471a31d59,0x670395ef81041d64,0x7d0e05581f2c8a17,0x2db54cd99d625ec4,0xb49473d249229229,0xaaef04104116c7e,0x2c2082ca29608648,0x28c0000002,0x2082eda0822c22d9,0x7c1059452c90c100,0x39800044,0x105db41041045b2b,0x8b0e140405488000,0x423201608c2493a,0x81028c4620018804,0xa0516cbe05028b6,0x57000a2809c02051,0x6c9e01b23d8fd115,0x1151151151affd73,0xc545d45d4640f1c7,0xc5178a2f114516c6,0xe28b62f152c12000,0x1062b0195f7,0x92c8603b5b13eb0f,0x9a0c20835ef96105,0x242c0e2c2ecd83f6,0x4946fd2492108208,0x4579c4a2100eaac,0xeb00000236e0000,0x10630e032bbf2,0xbff21809a2bee2bd,0xeabce169244f24ae,0xfc92426492492483,0x39244a45014b2156,0x110000000010657,0x5e5b0192c8602b20,0x5800008150cb5,0x2a540340e48a400,0x40a065a866a55,0xa05948b58000160,0x830196c065,0x73e4301659d99359,0xdb26ed9966b2f81,0xd2eb41074381d547]:=by decide +kernel
theorem a51:Q 816 [0x24ce5ad85c18563e,0x832c20ea1bb33e0,0xdea1b40bcceb0786,0xd967595c7bc36cca,0xcc2cac5c10410598,0x410512d2152cb240,0xc40000000000000,0x20a3088d50411650,0x415b264000000000,0x40a865a8140352a,0x4d25a3496b3399c,0x8620620220000000,0x105184476da9c,0x68ca08286212c16,0x431886685a5d0480,0x322922490cd24924,0x9248149229618225,0xa400410000000000,0x82eab88cc59458,0x41050c42582c85a3,0xd0480322922490cd,0x249249205205b031,0x433080000291922f,0x8330a28a031d188c,0x40cc0ac22c6205a4,0x209000201188,0x56596482081610a,0x112c000000000554,0x104b633165161041,0x5b0314330800002,0x91922f8330a28a03,0x2d3e311881981584,0x58c4000022900020,0x1188059452c3044b,0x482000a800002c00,0x220220020bb6820,0x8b6871610414b2c8,0x477c000000,0xb00000032d008b4b,0x8b3f88402ca29618,0x225a400011000023,0xbe00011011011041,0x76db478cc5b3b8b0,0x820e451b43845944,0x2c86282091b3fd9d,0xe228588a44596488,0x8b248a3ae9249245,0x22922b0a0202a440,0x211900b110924,0x2a040a3118800620,0x1028145028140228,0x514020516cde01]:=by decide +kernel
theorem a52:Q 832 [0x36dce,0x208000029124f72,0xdbea20a280920000,0x2491d3800900,0x82402902a820cb0d,0xb3c16506c36cec1b,0x41b0db2994b4b95c,0x820e875b1f0212c,0x62a0,0x116d712884038501,0x409002145882091,0x480301000000a010,0x8140a00a0102,0x8044094924124921,0x324900820aa41015,0x109258609200165,0x2219cb24832910cc,0x4433046102c816d7,0xe06db0010250488a,0x9401255b3c6b638,0x48a488052200000b,0x5b80400002050280,0x28a0500a00009440,0x1200000201,0x2000000941249249,0x2496af8009006244,0xc00c92492d7f6b7,0x1040000148cb57a,0x8401c9014080090,0x4120900900,0x82402b225a19602a,0x820820800000118,0x410516a820a32820,0xa452c30490000000,0x20baae2,0x331651610413514b,0xc12400000000000,0x82eda0822aa,0xc5841046c30dad89,0xc1061b419610436c,0x86c96c86d93750db,0xb5d93437896cb2cd,0x87c37a3fe1b04166,0x566166d041661041]:=by decide +kernel
theorem a53:Q 848 [0x174fba3a22a2,0x2a22a22a373fb9b8,0xa23151751169907d,0x38d22bb7c5145145,0xd59cce6733816ce4,0x59cce6756706d967,0x6db646504159baa0,0x828c2083ae672dae,0xa1b659cb336e0e6d,0xcbcd541041059841,0x5925b3816ce459c,0xce675673399cceac,0xe0db2cedb6c0828c,0xab2f541051841075,0xd56acb3ab2cecb30,0x413653564e6dc9c1,0x59841076a0b5ae6,0x524ce599b71f36c6,0x6aa082082cc20839,0x1471b71fcb1cb2db,0x145651a172172472,0x26e4cec913514924,0x924924b040d06ea3,0x24824000a8208045,0xc5c4a21009b71701,0x40000148c4ec414,0x4018080482402402,0x4900000814002804,0xa0146adaa400000,0x831580cb87c,0x964301345c3c2376,0x923b249203229229,0x2492249249606eb1,0x8490009badef9640,0xe491a91010a1948b,0x391346d800101494,0x10a09481151a35c1,0xc2452475bfdd3d80,0x2dce01000028a,0x140205009a0e05,0x538140e450b8142e,0x4db7be45539142e,0x450b9142e14dcb2d,0xb2492492495bdc14,0x6944544544516dde,0xe8a88a8ba88a4924,0x9248a28a28a2848d,0x86cb77c824924924,0xb6fc400024064924]:=by decide +kernel
theorem a54:Q 864 [0x960,0x831580,0xcbd3c064b21c2808,0x80008464084445,0x493a480062004580,0x40a00028a7b02800,0x8a0516f3e01c2808,0x80008464484445,0x90a48005200a402,0x50001456eb81400,0x45028a7b00e14041,0x152200524445482,0x56050480001401,0x40140a29ec022820,0x6140410152200524,0x445092029028a400,0xa00a00a0516f3e,0x114101258609208,0x1652269b8640d06e,0x44042a6522102c84,0x4d036d8615edae9e,0x5dfd0488a094101,0x49468d7970914914,0xa440a3780002d80,0x40a00a0022800516,0xece01028b7470084,0x44611a6f1e810882,0x1114f681088b7874,0xb28a58644658003,0x1000001600011011,0x1a2efe10212524,0x92519e492eef0498,0x800442c00c924975,0xf925cfe60e848091,0xd0a29314a4524524,0x8a3b24b9ba05b031,0x41000005232eef04,0xa282c0462310000,0x22c004038800900,0x8c40385010000088,0x42c8124852622280,0x622ddbc00280,0x28028028c2808200,0xa110a4111152429,0x21002b000ac12001,0x40145028028b7570,0x2802bbb3a22a22a2,0x28a2a375f74545d4,0x454452492492453d,0x8a28a28b85010400,0x14220148c82049d4,0x8a150200031148c4,0x205005028040205,0x281403850104001,0x4221482222849d25,0x2031006229000a00,0xa28140145bab8140]:=by decide +kernel
theorem a55:Q 880 [0x35d4dc12d502,0xc0c4bc1b44bcb501,0xbd59372d9f5fbf02,0x83a5d0e05229608,0x6480000000000000,0x105d5410458459,0x410594994765aeb9,0xc35c4b082383631,0xd59370387efafce0,0x83a5d0e073a81281,0x282092229a684884,0x9017020620000500,0x8140140040200140,0x20500acb5080a3b8,0x2c0005efc0,0x4180cbefc965dfe,0x4301345f7e1a124a,0x492419c906724920,0x80a925ede497a710,0x1505000c816b0000,0x3031872faf01,0x92c8602900000083,0x1870183392c86021,0xc00000000088005,0x315008be78944,0x201db1ab2676351a,0x8d0822356497b518,0xb381cb57c0820e87,0x4b8157bfc85cb22b,0x635625a66f8fb12d,0x249248a4921569e0,0x820822c22ca0826a,0xbdfac00000000000,0x20c61c065ede4325,0x809a916b00000000,0x4180cb6032192c05,0x21800000028c0000,0x44032d008845ebc4,0xa013514b0490c000,0x1101100,0x82ea4c1045841045,0x952496582089611c,0xc214000008800015,0x5041041041165161]:=by decide +kernel
theorem a56:Q 896 [0x1b02e0200,0x8142000890223482,0x4812480480001402,0x500800500012350,0xd4a4124920ce4920,0xce4024920a1480d0,0x125224e492483392,0x49009248280004c9,0xa9496c925b249097,0x2483390092012482,0x82d8082000440291,0x9020956de2060200,0x31031008000a010,0x2802814021901252,0x5b049246dc924024,0x42415925b3816ce4,0x59cce675673399cc,0xeace0db2cedb6c08,0x28cabb7541051841,0x75673399cce05eb,0x91673399d59c1b65,0x9db6d919410575ea,0x820a30820e0e880d,0x87e70828a0164064,0x92280c4a4590a900,0x44000000040ac0,0x7c5502a550a07245,0x200000008140cb53,0x6d4aa1408cb24120,0x15808044a2,0x11807008c0380820,0x816128210071,0x4053a00048005008,0x2400010482400490,0x48052356d5200000,0x418ac065ffe,0x4b21809a2ffe3221,0x846a36492492fee9,0x29248a29245244a4,0x5b6ab2490d506d24,0xcb37c7359473d2e5,0xb7e041075e5f4381]:=by decide +kernel
theorem a57:Q 912 [0xd34d3590c829,0x2361b6b20d3646c9,0xacc36619e4904051,0xa8800006886c0c83,0x59c2f9a69ab1a89a,0x6b28d3466c9aca49,0x240d812524124906,0x7248049208088280,0x1a6e15c43606426,0x41c0534d362c6a3b,0x1aca34d34663364d,0x65965320a4920204,0x9490492492480012,0x808828100984f10,0x4026cd00508b0000,0x22006590,0xc84c8a96660cc8cf,0x4359d0d0240000c8,0x220a2611c08db104,0x20a802832b00000,0x4432c9ac,0x8a961990c8cf33a1,0xa0d86c8c480330d3,0x48669adb82080d34,0xd64d645d99359346,0x6c9aca49246a20a4,0x6940e150b8142e04,0xdc1fe591591590b8,0xd3565b6492492492,0x69a09a949019248,0x4cf9249249246432,0xc035936496c92492,0x490991d824124983,0x78240cb2c9b0d982,0xf925b24264764924,0x92498279249240c8,0x50d981f4a4924924,0x9248339050240240,0x683525224e09236e,0x419c924924905000]:=by decide +kernel
theorem a58:Q 928 [0x6886c360640,0x2c8269a0e351d990,0x593466c9aca49246,0x8209a6af3cd04182,0x80d34dc6a3a9bb0,0x6f59986d24926594,0x6c92425492492479,0x3c4a48a065964d92,0x4254924924793c92,0x635e492410d09292,0x4948792482032498,0xcf92631e4140001a,0x69a0a914904920ce,0x4924064924821200,0x24cc14948249249,0x820b2498bf9010,0x81a0052292492489,0xe492482c9368f248,0x482020081b09292,0x49249009262dc010,0x592020d58af00291,0xe0f149086248f2f9,0x2629e4989f920b24,0x8bb9201208202354,0x84a406483bf928f,0xf2480c8090009248,0x2a68435292492487,0xe482c780402c1240,0x6492401004d4a441,0xc80c924d83c81ef8,0x100b2406492435,0x1a6834265064134d,0xc1fac6d7bd90c9a6,0x9a33869b89782623,0xd936621c3209a6a2,0x68cd93591b0002c4,0x862fbe82af38adfa,0xb2cd34660dc3f8,0x58776561bd904dc1,0xf803303301b601c7,0xc66000011817000a,0x105b00c10410080,0x9ab6000000000000]:=by decide +kernel
theorem a59:Q 944 [0x1240,0x500000020c560,0x31b72590c052c000,0x831580cc6,0x7c864b014b000000,0x418ac06631e,0x32590808109491d,0x9292f24977712620,0x120b249322f24c8,0x7c06a34135292492,0x492dbf2414000480,0xc9248802f2080675,0x190400415c08c838,0x4057c4201d90701,0x488000052312950,0x4900602050000090,0x8000145000a0102,0x8052c00000000006,0x20020c5603317f25,0x80c8454d02129240,0x64925abc01200c49,0x19249263fe25800,0xa0831580,0xcc5bc96430101021,0x292032492a2e0002,0x4264064931ef2449,0x364804000a8208,0x462bc4a2100a580,0x20c5603,0x314f2590c052c000,0x1062b0198,0x9f92c86020410404,0xd34d35204d000070,0x700000000034d359,0xc826a4c864d91b2,0x6b30d98ef8a639e1,0xb31be69a88d6a600]:=by decide +kernel
theorem a60:Q 960 [0xd091b0a8f,0x2492492000012032,0x4922d56000000000,0x418ac960330cf21,0x80a5800000000010,0x62b2580cc77c8602,0x9600000000040a56,0x428158e752a05658,0x1062b01,0x80cc6fc9642a94b2,0xc124000000000000,0x82bd75499410,0x4984105629259648,0x6200000000,0x4111ab0c20822ca,0x8269a69a4a34d49,0x9061b23660200000,0x26833590d86e46a3,0xb65b0c30086072bb,0x25e083a5d0e0716d,0x2da082092229a68,0x412401c080000050,0x8000040a0014020,0x500a5a8000008315,0x80c19c964301d75d,0x50d4d64d44d46acc,0xdd762f23f0d9a906,0xcd0413724e0826e1,0x5cd96184104d341a,0x4a34d06a46b26c34,0x134da4fc8dd98083,0x46200100a0805964,0x13640dc490000011,0xc400083159,0x1b984f92c8602960,0x220014020,0xc5603323f2590c05,0x2000028000000008,0x31580cc23c964301]:=by decide +kernel
theorem a61:Q 976 [0xc28a020800,0x1100a445153c8124,0x8950114000002804,0x205000a01028,0x4dc8d476cb60820,0x100de072bb29e083,0xa5d0e0725b56705a,0x8c911823b017640a,0x49820aca3a954281,0xea04a02a08200a4,0x4d412212405c0818,0x8000140205005001,0x140028040a010860,0x2800c54,0x225193f1080512d,0x225a596486206202,0x2000000000000414,0x6111da0822ca0838,0x502acb20a9081c8b,0xb158a2a898a22aa0,0x4952492630149240,0xa15242ba7b40a75d,0x409a6a346a037627,0xd8208209aa9a333,0x65861041d75d76a8,0xb26eb9964db0f86e,0x4be1bdb604136535,0x50413712f0c20820,0x2c00000000001908,0x5402311e2500ad99,0x4180c5,0x603310f2590a5aa0,0xdab0b86c1baad410,0x4d54104d199b2c30,0x820acce4832905b5,0x1ae5764df02083a5,0xd0e04dd56b8db078,0x6f5d56a8ea96724f,0xdb2923653550410,0x41370ff0c2083b6c,0x9008040000050a56,0x281587752a0765b,0x65b55aacc6cb6481,0x4a820a0561bd4aa1]:=by decide +kernel
theorem a62:Q 992 [0x3,0xa28082011000291,0x1454f20889494045,0xa010000081,0x40028040a014b000,0x6062b333f0,0x192c86038502acb2,0xc42081c2bb222628,0x375131024a92493,0x32f0149240a153a9,0xaea053a81800933,0xa02b0000010b00b0,0x40,0x21601600000,0x32152011,0x83331f2d,0x80c9643010004145,0x2290000000500000,0x35ee00ad0ac,0x200000a1646d36c2,0x80714066c7c0ac5,0xcc49fc0ac36c0ac0,0xb480000412006002,0x1188052c0000000,0x18803100831591b,0x998792c8603922b0,0x8332ff2d,0x8db92c8602165800,0x13c7000000062a,0x32ee2e6036e21008,0x1800000000018a86,0xd8944201196f1af7,0x568e6100000523,0x2371b61056a78a03,0x32ce0562e624fe05,0x61b605600001195f,0xdaf001008cab804,0xa02091000008162,0x2a09202a0400001,0x88040140a0022800,0x5008140292582092,0x400000000002b010,0x8d7b89442015965,0x896904128c225844,0xb000000002205541,0x75eedb165161041]:=by decide +kernel
theorem a63:Q 1008 [0x4812f001b0da5b,0xc36d0ba4294802c,0xc219be340e011280,0x512d225a59648620,0x6202200000000000,0x4146111da0822ca,0x821b0dac1b25b2c,0xb21b59acd9643216,0x6c90c214acc36082,0x82cb35d9cff820b,0x32b30e1b5fbf2599,0xc89a6e590a8d46ed,0x7a1b40e99d9ff34,0xd076d81db67df6d9,0xefdafdf8559bfc85,0x796590391399b927,0x356b9390d0af2c85,0xa51b4cf947e67338,0xe053b9d26f3a40e7,0x9d0292173be7b40a,0xcebe73f38e810e80,0x8508000029188209,0x204a040245048000,0xa480050011402001,0x4020500875025041,0x42805226a082480,0xb81000000a010280,0x5008040028040a2,0xeb932805b3291099,0xd7531f54cec999eb,0x37e0828152a85039,0xcea59339134d488,0xc0504206a44042a6,0x5220e04dc0edb6db,0x1a16b8fac82cd7e0,0x5121123140942988,0xbaa16e4910b014ea,0x4ea40ba9215029d4,0x9a01280c400016d,0x85b2697f0b6a484,0xa04129d082049209,0x9001240001231c,0xd014b79b74052420,0x8d412212405c0620,0x140140145000,0x366bd02da04a082,0x488a6a0910920310,0x28040a00a0022,0x8005008140233ab2,0x590c10352212469a,0x91180a6c076da4d0,0x3a81282082488a1b,0x410492205c080000,0x500814000114002,0x8046580000000000,0x315008cd38944201]:=by decide +kernel
theorem a64:Q 1024 [0x672c8b48e4565b,0x5c916533b205a492,0x49216568baa08208,0x22c208292a12012a,0x4d4098923405a693,0xd45362af80021951,0x4235641040e45d15,0x3c5628a290155492,0x482c052490285490,0xa814ea072152c000,0x20cd27cb64b,0x190c043a0202a44,0x291880a91092,0x2a040a090000280,0x40a0502814022800,0x50081402b24b2410,0x2c20850816000000,0xd0f5410447282,0xc30820811812a44,0x200000a058952310,0x5102502050481412,0x504800024020024,0x20900edad5965b2,0x776096c89ab248d4,0x92496db64df2c6ed,0x23e596409a6acb2c,0x683b6db6c9beb4dd,0x1be596590391d1f9,0xa6da85796b55b903,0x4a3654f99cc875cd,0x52490285490a815,0x8a0564105921994a,0xad1b820a054aa140,0xe145010488000052,0x228a9e442a112808,0xa00000c402000010,0x2800500814029600,0x303159a2f80,0xc964301086000000,0x315008d138,0x944201db0ab2cb64,0xecb25b2269b9149,0x1a96cb0296456da1,0xf5aeab6a0b659675,0xd5934dd99d837a17,0x3566c90c104d94d6,0x739ba0f041661041]:=by decide +kernel
theorem a65:Q 1040 [0x92d82,0x924000000001880,0x146005602011a771,0x288402b2cb12d208,0x251844b089600188,0xa30880022055410,0x74dedb165161041d,0x901b60b0db249041,0x2658852a01008d33,0x8940269a4b48e48e,0xcce67659665accb4,0x9265a48c28aa083a,0x5f6da32820a65659,0x6d75ccbd9959248e,0x488690b2c30b4bd5,0x410410413566733,0x9015040b08508960,0xd2754104,0x105d95d841052596,0x482081610a112c00,0x554104104,0x59458410596566b3,0xcce6566ce6732b36,0x4372bc4b673243d8,0x172820b47d504104,0x186134d34dccb40d,0x20820820886043,0x82092d504104176,0x534b602198400001,0x48c8e84145018081,0x8819808b005a4000,0x205000a01188070,0xa020910000084640,0x9109202a040c4000,0x6201028028008a00,0x14020500e1404100,0xa0148c81049220,0x1808000005008000,0x40a001402051404,0x609037319cd8104,0x92c8d06a44048a35,0x226ed2be1b6d8614,0x5082000902092888,0xa000001452000050,0x28005028140b8501,0x400091156ff2041,0x2501140000000008,0x1453d80050081403,0x85010400091154cf,0x2041250114000002,0x8040000205000a01]:=by decide +kernel
theorem a66:Q 1056 [0xd25ac4b599cce4,0x621101100000000,0x520020a3088d5d4f,0xb6d194104d219a69,0xcd65966b24b3593,0x4d35666b26b26acc,0xd64d64d5986c366b,0x2c82092e50416aba,0xa0830c2b14b14916,0x9658000520000000,0x418610412da,0xa0824b94dcb2cb6d,0x99c6acb32d645a49,0x240828aa0820828c,0xa8c2b24b24102c20,0x850816000000000d,0x4f54104472820c30,0x820ac92c90428410,0x2c2058c400000000,0x8b54106184105d94,0x1052496586289610,0x40b0850000000004,0x5aa0820820822396,0x1856582412000000,0x110ac040225108d,0x4b80525964820850,0x816102c000000000,0x5541041045845941,0x52496582089611c,0xc214000000000554,0x104104104594584d,0xa5d72f59059afc0,0xa24274918a04a148,0x4454ec2dc9242dc0,0x53a9d4ea7502ea48,0x540a7503aebab269,0xacac906f51e6acf3,0x2d94b336535a8e6e,0xa1c1041059841059,0x65645acb6bb33b20,0x5a49245239a42cad,0x3754104104584104,0xd94db97875621d52,0x8754a6acce5b4fe6,0x8205410a102d02d1,0xdf8000c40200458,0x462014965920820,0x5842844b00000000,0x155041041165161,0x414964960823984,0x4b08500000000015,0x5041041165041161]:=by decide +kernel
theorem a67:R 1072 8 (p [0x1d4094,0x5252210401488a6,0xa42a446480b81028,0xc40001201028140a,0x5008a0014020500,0xebaacb2dae6436ce,0x48e5915996924963,0x2b1bd50410418610,0x41c8a32e456390b9,0x65903896885fcd97,0x2285ca342e450b91,0x372676489a0a4925,0x1a05248a05228134,0x966e519b916722ce,0x371b99cce375359d,0x839ac9b99db60414,0x658616afaa082082,0x1258000000000000,0x220014000c540235,0x6e25108052296592,0x480000c40000c40c,0x42200088041755d5,0x7b6c594584104d35,0x12d0cb0410010488,0x8b0000118515410,0x41049941052cca64,0xa50,0x2a18aa056a9d4a81])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33))))))) (A (A (A (A (A (s a34) (s a35)) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41)))) (A (A (A (s a42) (s a43)) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))))) (A (A (A (A (s a51) (s a52)) (A (s a53) (s a54))) (A (A (s a55) (s a56)) (A (s a57) (s a58)))) (A (A (A (s a59) (s a60)) (A (s a61) (s a62))) (A (A (s a63) (s a64)) (A (s a65) (A (s a66) (s a67))))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=k1 B p10u2d2 p10u2d3 1080 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d2 i n:=d2 Cp10u2d3.safe ok
theorem a0:Q 0 [0x6843f0d34d24d1,0x4d94d55b3198c830,0x217371c4d94d0994,0xca6c83ae1b641af3,0x4136534157065c14,0xf29821e6b20779ac,0x814e06f813e6826c,0xa4ca6841ee840e53,0x24a6eb2486dd641f,0xf240873417416426,0x53959017c37294ca,0x65300dcd059003d9,0x50a48ed0a0b7021,0x2a5184100502c4a4,0xca827884c7a851ea,0x1463e83ee8114137,0x1c4d9504c14d9431,0x341128c400062011,0xc894722500720118,0x8051200048141205,0x814d3518c97,0x18000e517d804130,0xb6099ec5142da041,0x209048241209241e,0xf0482491d8045040,0x48041201428a3b4,0x2e15040548848840,0x148814b60f3a140a,0x483be9116504a140,0xa48ed02282532981,0x704d0a4a48c68102,0x8051c020e00004b8,0x40a051650281401,0x40a2805e01028051,0x28212a558410250a,0x14eb20ebb225413,0x90b48e502256413,0xf29ac812cfb808f4,0x8e44a3912826594,0x13c84c0048279073,0xc72011c8047248ec,0x24820e3837e296c,0x5245245245241141,0xb706bf1e5f6284c9,0x31f22f3e826fefbe,0xba4810fe82484c92,0x47648a084c92491d,0x920923b241428a3b,0x42e1504054884100,0x522052d834e85029,0x328250a09429a681,0x704c509849231923,0xb028c40006201028,0x140a05000a010280,0x67cc4740b0910b63,0x1820808a4d067c62,0x6832e216c6303227,0xa019efa0c7c767b1,0xd9efa0c3cf491dc9,0x24f6024833d9ecf6,0x7b24f6033d8096c1,0x7fc4b72e2ab2d82e,0xf8fa0b788c911e20,0xb382bf2e213055c1,0x4fc7d051c13fc7d0,0x4df1f412f0984fd9,0x7d049fd97d01de5f,0x7df7df4077f477ef,0xbefbefb011f10b62,0x4a15704240b04040,0x22e53043c4947300,0x20f092981fe5313d,0xc967b3df649ec0,0x67be84e4b099659e,0xfa07bcf64b3d93d8,0xfa0cf67a48ee7be,0x804f012419ec065a,0xc412508b82084816,0x231640ef1251cc1,0x8424633d00c967b2,0x477d9ec063b258ec,0x9612ecb3df40e792,0x7b099ec067b019ef,0xa003c049065ac411,0x892845c104118c61,0x205640df1251cc18,0x4f46309640d792fb,0x2cf64927beb4e3b2,0x58ec967be819f24f,0x67b3d84cf67b3d84,0x96c0c7c4b605fe25,0xbc7d02dc464fa0e2,0x57814e04fe25bc7,0xd025c08fc7d021c0,0x7f07d69fa03bfbef,0xbefbefa027fbe820,0x3bfbefa013fa0fa0,0x3fa0ba0378a48a4,0x8a48a4ca2aac9140,0x67017f9245e45265,0x142648ec5f5d75d2,0x65f40577404f7492,0x4909932923b2491d,0x920920cae808e292,0x2922aac914914904,0x500fc037e4994524,0x500bf91491d8a093,0xefaefaefa013ba09,0x23b26524764920ca,0x48ec92476482e803,0xe2922922aac91491,0x49045005c00fc499,0x45245e4571923b14,0x1265f7d77d77d001,0xdd049099248ec994,0x90652491d923b241]:=by decide +kernel
theorem a1:Q 16 [0x4a92aa2,0x4208729d08200a17,0x9103ca6a94ed1ea5,0x472aaa15463b6d16,0xa5414ca6203a3194,0xd14d14c3ff298239,0x1c80000472391c8e,0x40e791d8e4029525,0x5448410413a3941f,0xbf21f78e507cfc87,0xbecaacda3d4a8555,0xa39b6d4aa31aaa86,0x4a6b2c1ebb21e7e0,0xf1d90efc00391c8e,0x472390072391c8e4,0x73c85de1db875ee8,0x74e1cff21cbf2e87,0x1ee870fc821bf86e,0xe1b786ce1afaa1ab,0xf263e4c7c869e635,0x4c60abc868e19f98,0xc33731865e193863,0xe0f3cf3c862fc83c,0x8ef9e791df20a549,0x5512104100c3d3a1,0x50bc860ecaacda,0x3d4a8555a39b6d16,0xa31aaa864a6b05fe,0x8c7960bdd90401c8,0xe400082472390072,0x11cf2177e1455c8,0x2da7499462eaad12,0x55c81503c822914,0x22f3429704d64103,0x8f81448c53a4ca31,0x142e74482450b7d1,0x22915c681241148a,0x16ba7616e49216e0,0x29d4ea753a927502,0x9d40843e5b265142,0x648a48a4837e283c,0x96c995d0b3c9142c,0x7e450aff90450adc,0x997e60bf823eedad,0xdb5818ee82484c99,0x4901bc9949249011,0xc9049007c90416c0,0xa05265088a130481,0x4120502923b008a0,0xe145080a91000008,0x46402a442480a810,0x28c4000620102814,0xa05000a01028057,0x200a48240a4aac01,0xe800fa0814d00946,0x3048c400016c0209,0x85b2417785b5242d,0x88c0bf408249953a,0xe855e094e8253a01,0x2414eba153824120,0x9048009008240382,0x9f42814995222aac,0x128504a140a4852e,0x8114105b405240a9,0x108200a44d405488,0x490150205188000c,0x40205028140a0014,0x20500a24000526c,0x600001f41029a012,0x504814000120104,0xc2d8267b1450b681,0x482412090482412,0x9028a1478009008,0x24038287428250a0,0x9428250a012410ea,0x4a02936308200a4,0x45089cd405488490,0x150205188000c402,0x5028140a0014020,0x500c318140a13f84,0xee05029213088b28,0x240a052476011410,0x28080a9102920005,0x2310152212290150,0x20500b7800002dc0,0x205028140a050050,0x81402b903d00902,0x8005240205640240,0xa000090282402098,0x238a204a7608d020,0x9048241209265049,0x2ab0012090480412,0x100920824909bd7,0x207a013eca050000,0x29212fb201205000,0x4804120504c11c5,0x1411a04129d04824,0x1209028aab001201,0x482412010482618,0xc0a052d84ce05029,0x328240a090281404,0x5488aab08202921,0x2fc4054884901522,0x5188000c4520502,0x8140a00140a05028,0x8c257441a424f091,0xc23f4411650451da,0x208a11ba20d2117a,0x22a22ca8844e2a22,0xa210b82c544262a2,0xea22d20b3822f4e3,0x48a13145019c5145]:=by decide +kernel
theorem a2:Q 32 [0xcaa46fab2d659,0x659d34c46bb2467e,0x59c48c722fd922d,0xd5559b5949b2a94d,0x529dbad655c457aa,0xab2453bce76cb253,0x6593192f0e0ec823,0x23838a799dcb244f,0xe059f4a653c26794,0xf929fa5307066f81,0xc230f1c327c0912e,0xe55d563b888f148,0x878e9b9651440ea4,0xc643fe3198c877c6,0x355535536d5ce552,0xbad56e5518f921bf,0x18d18f9219f18d18,0xf9217f0263051a53,0xcc98c96c8dfe6829,0x24814ea4635ea051,0x8d02caa42bab2d65,0x9659d34c427b2423,0x907e41bee5920bc8,0x27207d9205d5559b,0x5949b2a94d529dba,0xd6556480fb6d6592,0x9b3996463f18dc62,0xfc53cce155d9145f,0x72c900e3ff8fee53,0x2994c46f2987ff84,0x6729f383d7c17be0,0xf1f723f78fce3ef8,0xfae3e78f8e3df8f6,0xe3d78f4e3cf8f2e0,0x8f1e3c38efe3bb8e,0xde3b38e5f68ebe3a,0xb8e9e3a38e7f68e6,0xe3978368e4e38f8e,0x2e3878e0e37f8bfe,0x2eb8b4e2c38dee08,0xdde3738dbe36b898,0xe2538d9e20b8d8e0,0x8d7e1938d6e09aa8,0xd5eacb4d1a9cd1a7,0xcd34d3598cc64134,0x6971a3c6873467f5,0x5535534677b6d352,0x66aa5354a76b3686,0xd537934527298cdf,0xc8cce698d9197cd3,0x19a68cae53193cd6,0x464735918fc63718,0xbd929b21b64137d2,0x994ca7e94c1643cf,0x6414a92aa2420862,0x70872861f080285e,0x461765566d1cfa93,0x4a8555a39555463b,0x6d16a543253183d0,0xe59181f2c2ffb208,0xe791c80082791d80,0x9008e473c8bee01,0xe411cf22f78e4029,0x52554484394e8410,0x40142f22f394d529,0xda39f5268c6aaa3d,0x4a85518edb45a952,0x98bbe8c60a653453,0x453175ca608e4720,0x9e45cf00f208e790,0x2091c804f23b00,0x8e40295255448410,0xb8e1043942df8050,0xbc8b6ecaacda39f5,0x26950aab45a951cd,0xb6a31aaa8e5929ac,0x872c8b5f85a76411,0xc81cf20104f23b00,0x723904804720100f,0x2082791da5495512,0x10167d3a10410050,0xbc8b2e1b543768e7,0xd49a31aaa8f52a15,0x568b518d554362c7,0xa3180d94d3299161,0xc3608e47239e457f,0xf208039e402090,0x390480473c862e01,0x4a92aa2420857708,0x200a17915bc72856,0x7e455f65566d1cfa,0x934a855522d4aa31,0xaaa864a6b2c2abb2,0x8e59153f9151c00,0x73c8ec004804723,0x91c80472394a92aa,0x2421ca14fc20821c,0xa17914dcd54db473,0xea4c7a8c6aaa1556,0x8b52a68a5e852706,0x8a3e534ca6451737,0xd1c8e472391c81c8,0x1cf23b0012391c82,0x450f141c5418a482,0x289fe48a48a48a27,0xbd3c8293e5262b8c,0x931f22fa277ba0f3,0xe89cfefbeba48ec9,0x491d920923b2491,0xd924929525544841,0x4e84394e8050bc8,0x9be5354a768f52a3,0x9555568b52a39555,0x463e5860a653135d,0x14d14c4cf4632989,0x8e53040e401c8e40,0x2091cf20900f208e,0x40209e47601e414a,0x92aa24208097e9d0,0x8200a17912dca6a9,0x4ed1ea5473ea4d18,0xd5542a8c76da2d4a,0x82994c4af46329a2,0x9a3194c4a7298239,0xe449f1c800720104,0x8e79125c03c8239e,0x413c8ec023900a54,0x9551210413a10e50,0xbc891e394243f223,0xf94d529da3d4a8e5,0x5555a2d4aa31db68,0x2994c47745345311,0xbca7e94c4672988b,0xe072002412391c81,0xc8e791d8e472391c,0x88ae2278a2238a48,0xa48a21f9229208a2,0x1b8ec42f109f9245,0x247663b793198c1b,0x49f7d107fdf7df44,0x17f412491d924920,0x923b2491d923b241]:=by decide +kernel
theorem a3:Q 48 [0x3,0x2a693aa69a3f869f,0x5ce14fd739d468be,0x772a63fabad76d46,0x87e341d738cff5ce,0x7519ef9d4677f267,0x39aa9b6a15e552ba,0xd56e551a4a3e6732,0x4239a34ba492150a,0x92150a83f742999e,0xa83499be88228288,0x9fe28ed1045335d1,0x4ccf54c4f551331,0xe932fd132dc532bd,0x1329c5327d1325c5,0x323d1321cbef2e9c,0x544544a9f445a493,0xf45e348a28a28a29,0x8fea98eea98de633,0xf262ff2e98aee97c,0xea973f6f29331abc,0xaa63b79b4c6af24f,0xb926e63231cc641f,0x906e3478d0fcf3cf,0x3c8adfc8a6fcf3c8,0x91fc881fc87dfc86,0xe627aa0988e61f9,0x86e617984e60f982,0xe60797be5cb969e5,0x8b960e56b952e533,0x945e4f7925e47791,0x7e43f8c2e2f38b6e,0x2cb89be25b9aa980,0xeac619a69a5ff9a5,0xfb9a6b3198c82697,0xde5f397be696df3b,0x9d9ac335529aa536,0x1b254786d534d275,0xca64939ac916e6b2,0x3b7902e3b39a09bc,0x9a5eb94f92998d92,0x2bc36633412f3c16,0x4a6c86d904d13dca,0x65329884e530590d,0x7d904d2f1cbbf2ed,0xe3a690cbaf9dcb4d,0x34d3598cc64134ba,0x72e7cb97379349df,0x29971e698d92e1cd,0x31b239796fe5bb9a,0x5b7cee766a4cdb4a,0x69329dacda1b219a,0x694cd64d6472f341,0x19dc164a6c86d904,0xda4a65329f253059,0xd5d90516ce496be,0x890821ca2d5c2080,0x285e4b4f35866a4d,0x18f9a18f5723d5c8,0x349cf1c9a5a394d3,0x2991d7cd04720720,0x3c82391c8e792cf,0xc7239e4b371cf23b,0x12011c807165ee,0x964f1dca8aac7565,0x8b1f51440e44c658,0xb9a5879a4efae718,0xd738c681e4135536,0xd463e68695d6ab72,0xa8d29e67323ab9a0,0xa492050a6371a485,0x40a31a052a4aa890,0x8208729d080285e4,0xb0729aa53498f52a,0x8c7cc39e3d4a8299,0x4d0e4a657f94d14c,0x74f298200e472000,0x41239009e476011c,0x8e403c823900e2bd,0xdd2bbe3b8ae714ad,0xf8eacb2823510391,0x3195ae5331959e56,0x3e31a31f255fe31a,0xe718d18f91d94d86,0x53b573ad463e61cf,0x56e31a2994c91fc5,0x3c531d1ca60a4634,0x9028c6918d18d026,0x30518d028ab724aa,0xf4484104102a9d3a,0x1454ff254bb2547,0xb368f55a3d56a31f,0x3430c94d6408af64,0xa87c39fb208000e4,0x72011c80391cf253,0xf8e40239e434f008,0x790714eee94df1d,0xca8aac7565945046,0x81c898ca670d98ca,0x5f295f18d18f9293,0xf18d18f9291f18d1,0x8f928fc36a86c86b,0x9caa5718d18f9a1a,0xd94f33991cdc360,0xa4918d02854918d0,0x28c6813182952554,0x48410e5146e10401,0x42f25179aa9b68f5,0x2a39555463b6d0aa,0xb45a953623fe4a69,0x94c8e4e68200e400,0x472391c8e47201e4,0x11cf25138009008e,0x4026aa50fab2d34a,0x1734a0f34a0734d3,0x49ff66331904da49,0xf727bcd279d86c33,0x49df555349d75553,0x6d349cf21a4cd54a,0x6a94ed66d0daa532,0x71c9bf26dcd31b24,0xd79a63649a7267c9,0x97341149c13623fe,0x4a66b26b238f9a08,0xcae0b2536436c826,0xfa28f89ce532994f,0xd2982c868ec824c7,0xaa4c3ab2d25fc977,0x25bca64b394e14f9,0x257c957253e14c12,0x51c93f24dc92f299,0x24eaaa53b4a69329,0xaa5354a648fdb694,0xf955529922f6da53,0xb4a6a94ca653e1fc,0xca653298e2e53046,0x4f04a630794ca7c9,0x4c90f2994ca6094f,0xd2989ae5329fa23b,0x883e5304a626794c,0x907e48ff29fa2338,0x82e5307904a619f9,0x4c1cabaac7711ef1,0xd59651440e4598c8,0xefc63555c63b6d35,0x536d5ce552bad56e,0x55738c6b9c63463e,0x48e7c098c14694f8,0x7f367323879a0a49,0x2057a92f5028c681]:=by decide +kernel
theorem a4:Q 64 [0x194629e5e1659,0xa114108793c5141,0x1baa3aa216132488,0x542a492153a29e2e,0x9d42a75020f29304,0x1e65e4f1f861041c,0x886510b2c8628246,0x24624453c5e24459,0x229046ec912477fa,0x48b69148a488208b,0x98ed04116504104,0x10787818a080a910,0x8783a080a9d08e,0xff880009009240a0,0x900004814120914f,0x6090082257aa083e,0xca0830c208349dee,0x88a88a88a88a29dd,0xee8a88a8ba88a492,0x49248a28a29ec514,0x10449f54104772c3,0x820eed8bdb4723e,0x37bd138daf44e151,0xaef8540920e333cc,0x7f313cd54d21a2d9,0xf2a95c573a2adf2a,0x8bff34ee75ce3b7c,0xed73b3d738ec7319,0xd7e8aa7c75b98cea,0xfc6679d4e74fa349,0x8fcce647ef341492,0x40a143d2422ba050,0x76e81301d52ebe76,0x496be2aa4aa295be,0x4955e2aa74b9d1e4,0x9d0e73f9229cee73,0x78a73398fe6279cb,0xe72b9250f930ee91,0xbee90ae3f38d5e09,0x2492492092283924,0x92227920921d7920,0xc393c3ab90eae43a,0xb90ea0790776c5ed,0xacb20820722e998f,0x1872d44c75131d44,0xc75492483efc0524,0x90285490a814ea05,0x2a723aaad3624787,0xbc2369c206b7a00a,0xa4d0f32fcd54db41,0x7feaaa8c76da0869,0x50aab45a9506940e,0x4bf92ee993591f5c,0xd04728e3f38dce2f,0x1ca318235d18c03c,0x828e27387ce17000,0x8418004470080e,0x9c0395383d5d6bb6,0xae7141eb9cea381f,0x3a8dffe4df7c08d3,0xe0e54def575a6c48,0xf0f7acb2c81c89a0,0xe65b9aa9b6a15e55,0x2bad56e551a4b7e6,0x7323e79a0a492050,0xa921502839f40a54,0x9551212b1f210401,0x42f26579aa9b68f5,0x2a39555463b6d0aa,0xb45a95068e4d379c,0xa6994c8f8e682000,0x1048e472391c807,0x90413c9bbe002402,0x3900e375cdcf371f,0x2aeaa8dbfc507ae7,0x3a8db7cea0790722,0x29f89ff9536bd5d6,0xa369f2b1f2b2c81c,0x899fe6539aa9b6a1,0x5e2c7d5552bad56e,0x551a4ff92cf99cc8,0xf7e6828627485c74,0x8115dc142a48540a,0xe5d029525544841,0x2771080285e4c9f6,0x5566d1ea542aad1c,0xaaaa31db68b52a19,0x29a1ca367f2c3dbb,0x2080391c80010480,0x9008e47201e4104,0xf26cb8e4031531aa,0x576d8e9b1e6c387,0x5721d5c8753bc9af,0xe01741ca8aa81565,0x93b8a081c8ba64bc,0x565a898aa2608ddb,0x51315524920f5f01,0x49240a153a90ae88,0x7e814ea052a6bbaa,0xad06b7a0824ed201,0x4299ee647b2ab368,0x49a542aad16a5415,0x4eaaa8c62b618649,0x4f590235d1acf87a,0x76410001c8357c02,0x900723904804071,0xe0100f20824d5735,0x3e3a63351c0aeab0,0xd3f0eae43ab90ea7,0x7934dc02e8395155,0x2acb209da503917,0x4c878acb5131544c,0x7513046aaaa49241,0xe7e029248142a485,0x40a75d0e1d029525,0x544841041233bf93,0x39d9559b47a950aa,0xb45a954e936864a6,0xb2c427b208e5934b,0xc00002391c8e401c,0x80472391c8047239]:=by decide +kernel
theorem a5:Q 80 [0xe9fbe2922922aac,0x91491490453f5cfc,0xfc49945245e45247,0x62824cbefaefaefa,0x7e3ba09213249247,0x72920ca49248ec90,0x491d8ec002844208,0x4504e8440a40250,0x4420c20c00000281,0x40028a00a4aa0820,0x820824ca4c20821d,0x409410a10a10a6a0,0x2a442092028a4000,0x28140a05028140,0x41167d504104,0x1265261041011a12,0x90fb792487cfc924,0x2c0480008099248,0x821b54104367df8,0x2086e5861041c285,0x90a11590421f6f14,0x454511450b095249,0x10a8542a7453ebd3,0xa9d14f6927524083,0xca4c10793e9f9961,0x8410420c04054884,0x10f9f4054e8414,0x4012000481412090,0x28240a0024000822,0xc7aa082083ecb0c2,0x820040540015228,0x8b011411028440,0x7b380016c20c014,0x28140a292a8208,0x2093293082093081,0x1a089f2e7c7a0850,0x8548a596490a8000,0x31000000005841,0x5d5410459410458,0x4529114a140a8502,0xa440a8548a59642a,0x42a0000000000000,0x16104175504116,0x5161041010812924,0x921ebf243d3e0100,0xa008058047249010,0x4a6a82094cf8729c,0xb0c20830c39144f6,0x116510b2c8628244,0xf7f3dde229114f6f,0x88a4453dc450b119,0x14888b23b1247aba,0x4924524910411613,0x1b0c104594584104,0x1ece062820910008,0x7afa080b2208f570,0x924024004800,0x91402453d82089ae,0xa820fb2fa0304186,0x105b01040000548c,0x3d3d041440587a38,0x50480082,0x267aa083ecb0c208,0x3e9e7e0040524f2f,0x8848808008b4e84,0x4045044007878118,0x22c0a29dee0500,0x140a292a8208209,0x3282093082087502,0x50410a10baa080a9,0x1092000a29000028,0x140000a050281400,0x4112fd5041265041,0x261041016a1290f2,0x792490f079240201,0x60244023101321dd,0xf2480825354104a6,0x79b94e5041861041]:=by decide +kernel
theorem a6:Q 96 [0x15a18e88a88a8,0x8a28a8a17ee8a8ba,0x88a88a49249248a7,0xb145145141045f75,0x4104772820c30ba8,0x5b8a48a48a857922,0x9229208a7b429f12,0x509f149179179425,0xc5049f7d423ddf5d,0xf50877412491d8ec,0x91d924823b249247,0x63b24763b41fc904,0x29283784420910,0x1002844045808a08,0x8415c08c00000281,0x40a2800504aa0820,0x824c24ca4c208205,0x104284285101522,0x1049014120000014,0xa05028140a00000,0x20f2a82082093293,0x82080a04a492441,0x3e49201602401008,0xc092480825354104,0xa683bc3094e58610,0x41c28a8378080a11,0x800241051111540,0x28240000028140a0,0x51505f028140a000,0x28041e5260824a0c,0xe4ca4c2083910ca2,0x1643159048c488a8,0x2fc488b10b24888b,0x1491208e92492452,0x4116131da0822c2,0x2ca0821057011680,0xa9108002209e80a9,0xd082411e20090090,0xa0904814120504,0x8001201045df5410,0x7d40ffd961841040,0x2a08002a4500310,0x9411028a40a0000,0xa10605005140028,0x14954104104901bc,0x98410493f7cd40df,0x2172172c2ac72172,0xcb2471b96d9625a4,0x9240b49228540bc1,0x45c754104584104,0x5558140412200510,0x4124054880000050,0x4800000502820f2a,0x8209329308208209,0xa813e150b9142e45,0xb8542e155390b90,0xb9642e372cb6c924,0x92452490a80f8208,0xb7ea8208aab16104,0x1011b0d4a4924924,0x87f7c02800080580,0x99248082caa082ca,0x2ec80bf0c2082c9,0xf9f8501048800052,0x490888a05000005,0x205028028a00a29e,0xc0028041e5260824,0xa01e4c20824cb850,0x1040000548c82049,0x5048140000,0x140a2a00e083cda0,0x824ca4c208249ffe,0x1060529102a08160,0x10ff74ec3fbd0a5,0x5102453d8241249,0xfce0904824122800,0x120000004116bd50,0x41041f4057861041]:=by decide +kernel
theorem a7:Q 112 [0x22c16,0x8d784400820208d1,0x469c230014804c02,0xb083151670830831,0x5157023000023a40,0x45baa82082082,0xbb2bb0820811a44,0x3aa90eaa40a910ea,0x1452913504164051,0x4814520502302824,0x10488f5,0x4104105d95d84104,0x468d3a28bf8a28a2,0xa228ae88dd118a8b,0xa892e9289288a28a,0x28a2910ea8208208,0xee586104134168b4,0x6bc226d28a34e113,0x4d8cc18445de3b05,0x88c26231d88c467e,0x130584c1608e3b09,0x9248839249202098,0xc87731a32e082639,0x61841069463d1a51,0x15115114545ddd15,0x125175115d251261,0x688a28a28a2820a3,0xea8208ee5861041,0x6a45fc05222ef14,0x9222bf24453e4920,0x10104d5410410,0x4d45bcd961841069,0x459d115115115114,0x5457dd1511517511,0x4924924914514514,0x504121bd50411dcb,0xc20834a2ae8d288,0xa88a88a2a29ee8a8,0x8a8ba88a49249248,0xa28a28a29ec10486,0x754104772c308208,0x541015222a23e0,0x200620120514a088,0xb600a106001450,0x28000a05150c7255,0x4104124264c24a1,0x6e082ca28f965854,0x2e58e42e5923960d,0xe593288bec946920,0x5a49245222a27e08,0x2313aa0822c22a15,0xe082a9c8a172285c,0x8a172285c2aa7217,0x2172172dae596d92,0x4924922921513704,0x1187d504114262c2,0x82020dcd5292443,0xfe4910ef9221af00,0x201604581249221,0x7e082caa082ca25e,0xc84e1859429c1070,0xa020910020240841,0x18a9003100520002,0x8a00a2a20e050280,0x502820f29304125,0x1272612509f04165,0x1459ec22cd28a23e,0x33319445e0c2221f,0x1d8231510788c162,0x31d88c43fe4118b2,0xb249221cf249047,0x2480826343dcc768,0x2098c270c20820b6,0x6282518410110ef,0x4314208873c40004,0x920004920900124a,0x19e01209048208c1,0xea820fa13f407ea1,0x1e0821060529102a,0x81600110df4ec43,0x5d0a505101412092,0x50cf048241205009,0x240000000208c0ea,0x820820fa13861041]:=by decide +kernel
theorem a8:Q 128 [0x22c2200410,0x104611800a40260c,0x40a046050230020e,0x9000000755041041,0x417657610410234,0x1521521221d42948,0x9a820b2028240a09,0x28118141200a400,0x2091eea8208,0x20bb2bb08209a8b0,0x6d211c6c660c2476,0x49118ec88cfc260b,0x982c11c76132441,0xc92492404131aa63,0x485c104c72c30820,0x8340524924924900,0x413550410413,0x520f365861041083,0x4104044ec4109,0x1024024000000004,0x820f0d5041041f65,0xf40608211ef01040,0x2d8a60031009829,0xe8a400008e90000,0x2841800b605237d5,0x41041b5cb0c2082,0x830009038000031,0x405000c000000001,0x8062a0112884020,0x10e8082002882092,0x2c1180000000050,0x28a8ff8005028209,0x1aea820932930820,0x820aa70a89c8a172,0x285c2a170aa9c85c,0x85cb2171b965b649,0x2492492041041233,0xd504116516104101,0xb0d850d91d924764,0x924000101300b013,0x248082caa082ca3e,0xeccb0c20820821b4,0x7bc06c3703703220,0x6e49223af2475d92,0x490464c88f3927b9,0x24911b7921e9f010,0x48b7551df6d81df2,0xc30820820a048416,0x4314862824318918,0x8289249249220110,0x94ed008944201008,0x16911d791484390,0x8480a0131890160,0x2703adc0e9618703,0x91cfc082d8082000,0x2a4640825000000,0x2814002814547,0x1c1048af54104994,0x984104946ff2229e,0xc0aa90b2c8209d24,0xf71d42c75131144c,0x463aec9248438924,0x924924082082453c,0xec10719618410420,0xc040548840b00088,0xdba02a7452828812,0x904800004814120,0x5001200041227d50,0x41041f40e7861041]:=by decide +kernel
theorem a9:Q 144 [0x14f70829,0xde8200008520202c,0xcf2503d249249221,0x4e70092bea8044a2,0x109778059537f229,0x1535d4cfc8a17228,0x5c8a170a94c7c851,0x72172172d83cb2c4,0xbd9249249248a154,0xbf041255d5041165,0x1610418216c20246,0x81a1000000000000,0x500500580929eac0,0x64b21893fc06022a,0x7330a60e49244ede,0x4924800814b78058,0x2902492489878209,0x4d504129a95e5396,0x184a6937820a94ea,0x4f8a9d3338a4bc12,0x67231248a0fc89df,0xa7ef139f9248a47d,0x32290ea03a79f244,0x3be489b7c90f5f90,0xf4f899f820924eaa,0x8fe33043e58614b9,0xd2670410020a2084,0x62004d9c001,0x4770050146f00120,0x2c04a69380c962,0x8cf21892fc050242,0x482c8280e90517d0,0x5209124924924880,0x44253b4022510849,0x5c0394570a27a88e,0x102f2cb12d04a1fc,0x75286f4a85f1284f,0x2283f1488c912492,0x4d7d249337453070,0x41861247ed041041,0xe54b7c0608281212,0x82f140f814074108,0x93ff8a44fdc48059,0x24924899782094d3,0xef29da0825396184,0xa696b8209a8a7ce7,0xb089a9ef834d9ac0,0x6889ebd29e7c760b,0x1d84c46278f1189d,0xfa76f2484c924924,0x924901053af4e9c9,0x17b41040ff961841,0x406d60244e7e28a,0x48045008044e5e44,0xe842c89c782094ed,0x4129cb0c253493c,0x104a69c384dfc045,0xa02a4424ddc00226,0xde80a9d09b3a0935,0xf881209048000049,0x2867814120504920,0x48041243d5041f,0x5357f40f78610410,0x9a7809a3a080000a,0x91899fa0a2093370,0x2c4cbc0001248240,0x2401412090082483,0xaa083eca0830c3ea,0x59e993a63e8a62e8,0x8a88a28a8a61ee8a,0x8ba88a8a60e29249,0x249229ec514514f6,0x282091fea8208ee5,0x41861897f8897b8,0x8209e84bbe080824,0xa697388204b7e7a5,0x34b5ca60a608e649,0xefb2487d867b27b3,0xd92033d9ec80fa0c,0xf67bea59f3df52c7,0x80a57e95ba55e953,0xb6d29f4a5d28ff52,0x8749fc949dc124f6,0x937a4cfca4bfcfa9,0x2b80d24fe5247079,0x48ffdf7df406d3f7,0xdf616dfa03f7df7d,0x7d48dfd01fbe820,0x3f522f489d21ff41]:=by decide +kernel
theorem a10:Q 160 [0x20484b2c1059,0x1e2450a5214a0a48,0x90495ef492492008,0x84a7680402014710,0x8046c836048b1fc9,0x16378a48acbc9021,0x442620000252082c,0xda082082c827f0c2,0x82cac5e10605281,0x6294102c2022c4e9,0xd8b0fa14a1220482,0x4124800000004820,0x938ea820820fa097,0xfa030410b0b814a0,0x960f048581c0a910,0x22bfe82bee81295e,0xf02c579e20012090,0x48240048240a0900,0x12090482453d8209,0x37ea820fa13861f5,0x5df041a55d705d2a,0xe782e905ab8e4ab7,0xf88aadbab5eed2ad,0x3ba4ab3eacbba492,0x492492492492492a,0xc7820936ea820831,0xe13561c060820b60,0x209460000548c55f,0xd0c50510153a0900,0x48241200048141,0x200240a0824d7aa0,0x83e824f0c2082082,0x1060208205800451,0x5774294144090090,0x20c47ea8,0x20820faab7c30820,0x80220c000002a0a6,0x3c0a53a89f8d0294,0x12559c24aaf802a4,0xaab849d000000099,0x3c0498f56030192c,0x86257f010a4f8082,0x511c0a93df0220c0,0xaa780aa38142a7f,0x2a6e0041d2002d8,0x284dfc007b3805b,0x9a78a98f930ea82,0x820823f2c30a5fe,0x95b82080a9780000,0x541100043000000,0x442a4e019680,0x44a2109578062002,0x2ca9a1103400000,0x1200547c0140535,0xc000000262f0125f,0xd580c064b218953c,0x420d0548410b482,0xda14ea1040b0a0b8,0x6d014814d200aa77,0xa99e00c4008b0062,0x4d1c1049775410,0x4b72c30a5eedb041,0x545c04000105a679,0x1a92492491008049,0x6f5402251084a7c0,0x2020101604840000,0xa02a1e00000,0xb0129ab0192c0643,0x129780aa0e102520,0x48405c9100214a0b,0x292fb2d524928d24,0x9bba4924429fe012,0x59d500855884251e,0x180053bc0000402,0xc000000000111080,0x62a0112884250e01]:=by decide +kernel
theorem a11:Q 176 [0x14d529202e48abb,0xc820260160240024,0x920209aa8209ab9f,0x9b29ab87c3082081,0x4041015220012081,0x2405228000005005,0x28ab9b8140a29ec,0x41e55041265257,0x2f261041c88a7b02,0x9a8859641044c750,0xb1142c45131180b9,0x58a489249249240,0x838ae4e63b410719,0x6184105d5c7c5245,0x2452452452411571,0x75c3f1271245e45e,0x570714127d55bc77,0xebbebbe830ed3249,0x247649208ec92491,0xd920923b2410b578,0x2d6a714859fc0597,0xd0404118a63a00a4,0x26015841ac2eaeb,0x81182d8418418a00,0x143ea820820,0x820fcc17f8610410,0x234152102e9083a8,0x5291350416405048,0x14524adce0502302,0x824000000000104a,0x1754104105d95d84,0x104d456ff5bdf0a9,0x114f78542e155390,0xa2e59658dcb2db24,0x9249249020820941,0xea8208aab1610410,0xea0851424455b7c2,0x4ad50170150490a,0x69573c0005028000,0x82503aa0820,0x82482ee4c2083aad,0xdf902c95b9f2449c,0xb2ca9c8174e48d2b,0x6fe596d732f559df,0x2c1bc816b07ab8e9,0x28d249258adae082,0x4ffaa0820830c208,0x3000b67a0280b638,0xb2c000000160,0x70000042018a8040,0x2016f108070059a6,0x85aeb22324924589,0xe4922d7e20a40004,0x80826b0c104d5adc,0x104d057e184104d0,0x5ad5eb5383693513,0x4d8cc18488c88c91,0x63f9119f84c16130,0x582382c264924924,0x901049e761ad3eb4,0xb820833f2c30820e,0x4453d81552165996,0x8209d2568f88a262,0x31d91d8a48924924,0x9240820824efaa08,0x3884e1841041a6eb,0xa85ac924922b6f24,0x9157792482900000,0x826aa0820826ad0e,0x682af0c2083aacfe,0x35d751759aacef01,0xa24762caf248b1bc,0x8b0fabfead7c8abf,0xc8b378b249249240,0x41275d5041599c66,0xcb829f0c2083aac,0xbe0202a081600123,0xb165781442957dd5,0xa703102914000018,0x802b001049cf4982,0x82096d64f861041]:=by decide +kernel
theorem a12:Q 192 [0xc28,0x82028440a110241,0x13a9142a45200312,0xe0909cb8a40028ac,0x478140a05000a050,0x28141079b4104994,0x9849841070a16590,0x41310e118c3fc514,0x88baa49221630ee9,0xd492153a9020f368,0x20f32c30820f2c07,0xb0dec33a22a22a22,0xa22a2c2fb0ae288d,0xd45d445a584fa71a,0x45611c5145145041,0x29fed041073e5861,0x4144a0820820c1f,0xa740298376582f64,0x2090b8807d043253,0x590609d9607f302e,0x810001c8e4023900,0x7239e580f1cf2c03,0x80473c869ebffafe,0xeeafdebf3f2beff2,0xeafaeef20af9ebe3,0xaf7eaaf6fc98f931,0xf2634dabc82af2b1,0x7a70e63473cc6bd7,0xaf4ebcf83cf3cf3c,0x83c8ef9e791daf2e,0xbc7f20f251fa6d53,0x9142e450b9142e45,0xb8962aa72285c8a,0x172285c8a1712d1c,0x59b96db649249249,0x204104129dd50411,0x65161041a5787445,0x445445445162675d,0x9c51457517451492,0x4924914514514504,0x129bd50411dcb0c2,0x821141aefe91088,0xabbba44222aede91,0x4965922284102c27,0x4225800000008800,0x822aa0820822ca2c,0x20821060529102a4,0x4200088f3a76233e,0x9d0a284340504824,0x1209048141209048,0x2412000002094bea,0x820820fb2c30820d,0x2bbfa34a22a22a22,0x8a8f3ba2a2ea2ec2,0xd114924924914514,0x5145041295d50411,0xdcb0c20834aeee88,0xa88a88a88a2aebee,0x8a88a8ba88a49249,0x248a28a29ec51410,0x4a4f54104772c308,0x20d2bb7a34a22a22,0xa228ababba2a22a2,0xea229249249228a2,0x8a28a082523aa082,0x3b96184104d0bb38,0x4b0911e7922ebf24,0x5d5e49249128a280,0x820821b5410436ba,0x786e586104100202,0xa442010029028a40,0x250158418a000001,0x40140a0502804aa0,0x820824ca4ae3e4c2,0x820501042841441,0x1608c2480140000,0xa05028140041e,0x5504126504126104,0x154e150b9142e450,0xb8542e155390b90b,0x965b5cb2db240b49,0x2492292157470412,0x8dd5041165161041]:=by decide +kernel
theorem a13:Q 208 [0x64432885964314,0x12312310b2452449,0x2292491492441045,0x84c70e78208b28a0,0x3041c9618248274d,0x4886f25906d33990,0x74208d1b11085360,0x8c0c06cc37a05156,0xe8104152a850297f,0xf0c5ba08504a488a,0x836331fe1229229d,0x48800000b6106000,0x5028005028ac339,0x2557820820932930,0x82092bfba0900094,0x1b51241b010ab463,0xdd45021741180021,0x4022d04100894420,0x10bf7ecc77859041,0x2c701704b06f6492,0x4b228140ab41054a,0xa140a5f9f0590432,0x639f0172c960db3b,0x6d2d92c8a5914c6,0xfa055a082956a140,0xa5f7d0c8242b2928,0x9d58048048042842,0x8428045b81128840,0x2010beba0b215948,0x41b4124c6b84988,0x7493a0116e044a21,0x860fc021dc0941,0x410a6a486480000,0x28a40000a05158c,0xf000a05158c70412,0xa9d5041265261041,0x41023488a50a054,0x28152205429a8a59,0x6090a80000031000,0x158bf04176,0xd0411651610410d8,0x62dc2c6890872492,0x492484a8a2909885,0x9047249185f04164,0xa8f041658af66586,0x1041657bf0d86c36,0x1b81b8190c891637,0x89cfc88ebc91d21c,0x92482376445ddd3d,0xc9249248c3f82082,0xb14f683af2c3082,0xb05eae0e8482924,0x9210e48a25230ae0,0x82082cda082ccb0c,0x2082caf6e005a251,0xa024021524e8045,0xb81128840218270c,0x4f8c8508091d9210,0xd452492442c02461,0xdc1059b410410599,0x61841059607c20c0,0xa5d3d8140a820008,0x2374f69d84baa212,0x2028241209048240,0x12000000412a1e,0xd041041f65861041]:=by decide +kernel
theorem a14:Q 224 [0x469,0x673d0a11159a7428,0x150aca29618225a4,0x104111400028ae00,0x1100044584105db,0x410459458410695e,0x1d1151151151689c,0x51594f14515d45d4,0x4524924924514514,0x514104aef5410477,0x2c308208469687d0,0xa1115a17428150a6,0xa296182480000000,0x584105db,0x4104594584105334,0x9b91db329946e25e,0xcc8a533997f59328,0xecb39341e836cb40,0xf0d84bc6c25a89ec,0xb381d0e2b9f02083,0xa5d0e05228366df2,0x29115977c8a17229,0x93fcb2291156ccff,0xa659f75897b12d24,0xa23a492452491161,0x14adf04104116516,0x10411892d9ef4312,0xda18b3cecefa0b10,0xb134464b4692d667,0x3390c40c40440000,0x230820a3088,0xed04146504142909,0x658448a0ccfa0a49,0x1449250fd249249f,0xfa49200884a76804,0x33ae2510807228b3,0x9e116510b2c86282,0x445665e228588c8a,0x445d9124a1fa4924,0x5249104116131dac,0xe38cc59458410420,0xc0a5220548840011,0x4878c8bc467e324e,0x1451014521407023,0x188a40a09048118c,0x4120000020959ea8,0x2096d9bf2dcb0c20,0x834b36e88a88a88a,0x88a8a90e9eb8a8ba,0x8ba88b4a80e23c69,0x1451451450412b1d,0x566bc660f3cb0c20,0x8391459a708b2885,0x964314122ccfb32f,0x1142c46452222c89,0x250dd24922922922,0x822c263b4104566,0x3c5841070a0202a4,0x40a91000900b1102,0xc118490145205048,0xa40005028a050281,0x40a2a0be05028a7b,0x1079b41049077c,0x9661c98410597f65,0xdd11511511511516,0x4dd90f14462a2ea2,0x2d2a2fa85f4e348a,0x2b2de28acb38a282,0x957f6820b2becab,0xc30820e140410088,0x508c82215248a7,0x52200509c0031048,0x28005028028a050,0x28a78b820f368209,0x329308209309a194,0xf0ca3a64fd612290,0xf2464de492492491,0x41f89488a4a40418,0x6129b0c104a6c979,0x4e58610416408c64,0x28c24649e4454919,0x1f9248c8bc9190f9,0x2491490104106184,0xa7682094e5861041]:=by decide +kernel
theorem a15:Q 240 [0xa9c8a172285c4,0xb450b9142e155391,0x42e05a1712d16b9d,0xb9142e44ddb2676,0x4924924920410412,0xcbd5041165161041,0xa5787445058a8b5e,0xe2a228ad5b8ae8a2,0x88dd445249249245,0x14514514104b2754,0x104772c30820a669,0x3723b6656acb5aeb,0x6c6ac826733b69ae,0x25a51141b823c0e6,0xa9f2b81041c13d0e,0x5358fa942e450b9,0x159222ac8a176d53,0x2d77ac4bd8969249,0x249242b53e2aa082,0x82284c584105925,0x92dae767505b5bec,0xe67339964964b675,0x6b5d9c0b673399cc,0xb2f22ce459d59c1b,0x659db6d916b3c105,0x1b1963ea820a3082,0x9ad638080a91080,0x2276233e9d88288,0x241201200a09028,0x240a0900000104b0,0xf54107d6affd9618,0x4104d0d5b85b6b24,0x7649245249244924,0x826b50e6aa0826b,0x55e684e184105aa7,0x6a7c52d8a48b6324,0x524524115a971db5,0x1ed43e3cca3b1493,0x1f2298c11df3efbe,0xfaefad3ffa092492,0x4923b9492491d920,0x923b241496182005,0x6522906724832910,0xcc4401598230cc11,0xe03601029540820a,0x95429a4f40840949,0x11412934ee334de1,0x220548a488000142,0xc0000a05000a00a,0x525504104126526,0x125a470414000828,0x8000000900014011,0x8000000215808044,0xa210d1f80408d221,0xa67428150a054881,0x50aca296590a9200,0x31000000000088,0x15a5f04175504116,0x5161041094124924,0x9213001208e01641,0x1892490104a6a820,0x94da5729cb0c2536,0x8dc10420c0a40a10,0x40010469d84a0848,0x80a0904824120900,0x120000000104aff5,0x4104107d96184105,0xa4f691c568fc5245,0x24524524114f6d1b,0xf248a498c076f263,0xe41b49f7df7df7d6,0x8bdd049249249049,0x1d92032491d80c91,0xd920aa70a85c8a17,0x2285c23450b8554e,0x450b9142e450b896,0x8b3de85c89b96db6,0x4924924920410412,0xbdd5041165161041]:=by decide +kernel
theorem a16:Q 256 [0x1,0x850a90b2c820a3a8,0x98898a4908712492,0x49248104104b6f9d,0xe233c65861041c28,0x46acb20828a22629,0x247628a289249020,0x820820e36e32c308,0x20a4b0c00acea424,0xb56701a8672200ac,0xe6fbc042a6523a81,0xb0d9bb7d80ad028b,0x6740820a9536aea1,0x4086f7d244504a09,0x6a3380e05cdff848,0xa4880b2f81420c00,0xa00a00a0515baf,0x281456e1c024b5f,0x4104126525b4f26,0x10410280821420a2,0x1024800282400000,0xa0515bf7028145,0x3d80083caa0824ca,0x824c2082cb7df91,0x42e450b9142e450b,0x85669c85c85cb2da,0xeab12d6d9205a492,0x45245242b7ce0825,0xabda0822ca2c2083,0xa86f7c29aa4a4916,0x5792378f20929805,0x91bcf0009248dd3c,0x91b7f04135860826,0xb7ae6ca6b67f0c20,0x8383a12d448e8512,0x5248a452373f2274,0x104104d498209b29,0xad9bc30820841814,0xa440a820008de7a7,0x6378e820a2028241,0x209048240a000000,0x412d1ed041041,0xf65861041c280800,0x80a910240a222a40,0x188146200140005,0x5028adc7820f29,0x304126126525b770,0x41c28080a11080a1,0x102402a44402a452,0xddf82400a3b8c40,0x28a8838140a0502,0x8a05000a05041e6d,0x412612652610416,0xeddbaf4454454454,0x4545ba76e7c54451,0x1ba8b72f88b8a2f1,0x1596f14514514104,0xb3fb41061841ef94,0x1070a0200202a440,0x912888a10000ac0a,0x9000a0002802814,0x56e3c10794982082,0x93292db79308adb,0x8744544514544545,0xb7f75d4454454492,0x452492453d8a28a2,0x8a08259baa082082,0x3b96185120000120,0x500000814d350a28,0xe7d7d885b04c2,0xdc5142da04120120,0x2482090492dbb82,0x4124b6de002496d9,0xc020925b5f00b6ae,0xda78a48a48a48a48,0xa4822b68ed9fb66e,0x498dc6e3245e45e4,0x77ab24b6b27a8cee,0x88dd11b65ee824a2,0x4e49280792482d93,0x924923b6c7db1724,0x125b0f6c1daff241]:=by decide +kernel
theorem a17:Q 272 [0x15353069492402,0x4118924923b8e082,0x5354104a6ea794e5,0x86129bb7e0820d01,0x914924521e49249,0x148f804823024041,0x29ab0c208253751c,0xa72c308208118148,0x442080c4082348c8,0x1411a8808e94f3c1,0x20504814120052de,0x9000023000118209,0x8d57610417657610,0x4101435292400090,0x99248edb820b2a82,0xb2e9fb32c30820b,0x2ed78353b4e02122,0x2ef149047223cf24,0x767e48ecbc924118,0x10484c80821b5410,0x410436e9b86e5861,0x4135d8f869a6bb0,0xe6bafe69acc66320,0x9aebb9b8e269a532,0x9b2c5386d905d6f0,0x4d3566729a8fe6b2,0x8ef9ac8edeeb38ec,0xe6babe6baae53753,0xca6ea3b2e9f86dd3,0x764a6c86d904d74b,0xca65329ba4e53059,0x747d905d17743dd0,0x773fdcf773bdce77,0x37dcd7733dcc772f,0xc172ddcaf729dc0f,0x19dadebb55ed2bb2,0x5ec57daba7b93e0d,0xab9fad0e3352bc66,0x907a3eedb45bdc97,0x2ddc66897a0ee80b,0x9f7ee4782e43b8fe,0x7c39e6ee3b8edc6f,0x5c67717dc570552,0x682d0b9142e450b9,0x142e1552688d0b81,0x685c4b45c4f42e45,0xb91376c99d92492,0x49248104104bc754,0x1045945841040a85,0x4a14128554a5866,0x5849014500000000,0x104104bbfb,0x410499498410695e,0x1d16282c545c4715,0x1145705c575d2446,0xea229249249228a2,0x8a28a0825dbaa082,0x3b961841040aa90e,0x13a4416d22a905ac,0xb241040b08508e60,0x825d7ce,0xc104104b72c30820,0x882340511d102101,0xa816820000008e1f,0x820c065b0192c860,0x22386e80b004e178,0x410c914820000000,0x1428140cb502a550,0xa04384e020800284,0x4084a084647c0b19,0x2788000904824004,0x8028240048048141,0x4b8f54107d96187,0xd707c10416c04100,0x140b092544244e,0xc753a00001209048,0x141200240a082,0x5c3da083ecb0c208,0x208268705c640b08,0xd46c9248a4922924,0x512910208209b3b0,0x4135c0f365861041]:=by decide +kernel
theorem a18:Q 288 [0x4104101ab,0x60000000008f3f82,0xc61c063a0f2590c,0x4d34d08da753523,0x61a0b0deb530d834,0x51299ac79de49000,0x4135504104135,0xcff3658610413443,0x600d834d351a2e34,0xd0deb330da492408,0x20826aa0826b9ee6,0xcb0c208269a69a2e,0xa6a41bd6a61b1ad4,0xc01358f37c51e679,0xac797c104d54104d,0x761c104d96184104,0x3b8214214204a350,0xc92400a290001452,0x4bcae050288de4f0,0x2815931638000008,0x25ffaa0820824ca4,0xc20826886c3600d8,0x34d34d1760deb330,0xda49246bc8e0826a,0xa0826bafe6cb0c20,0x826bc7f9154e450b,0x9142e450b85369ca,0x9cb2cb1a6acb6c92,0x49249242bc6e0825,0xfbaa0822ca2c2082,0x2d6252492478be4,0x20160a400249010,0x4d54104d73bcd941,0x61841075d5e2710,0xd505c6a301a35d56,0xa2ed66da86f5d567,0x7525c36b540b4920,0xd9a6bc3e0826aa08,0x26b9ce6aae184104,0x422524924800100,0xb022c09240416550,0x4165cdf665861041,0x41804785c08f07a,0x8c1025840000000,0xc401210418ac06,0x39af2590c04d341a,0x4a01b499361b2366,0x1a00004029a299ac,0x8082caa082cb99ec,0xcb0c208208223c0e,0x477fc082a02c102,0x5806c00000000001,0x6020831580c731e4,0xb218080a6a949166,0xf924a4002491df79,0x23bde0826aa0826b,0xabe6ca6bbcf0c208,0x20d3755ac8a49245,0xafe4924924a40001,0x4d54d777c104d75,0x5cd083e184105977,0x5c0a5221040b0008,0xde7a46294a0a2048,0x240a090282412000,0x412f5d575d,0xcf04174207761041]:=by decide +kernel
theorem a19:Q 304 [0x1f0f005488152,0x210004785d385f1e,0xf8fab84133cf101,0x42d8e14ef0230903,0x8118141209023188,0x240001f2e0104d8f,0x54105f4f7d1c27f9,0x618410516f83a22a,0x22a22a22a2f9fbe6,0xe2a22a2cefba88af,0x97a9de237c9c4628,0xa28a29f1e28209b0,0xeabe3edb09de5861,0x41028082440a910,0x880a80a9109200,0xa09000005028028,0x140a050010795410,0x490992f8b9308208,0x140410000a0508c4,0x10490752200000c4,0x1200005028028140,0xa083caa0824ca4c2,0x824c391c8845f0f,0x7c1d220548815229,0x2cb12d2082518151,0x2c22580000000110,0x2c22aa0820822ca2,0xc208268596413b91,0x151210c502504454,0xe8a453da92489d88,0x349242a75242a14d,0x7754104107996184,0x104104d009400000,0x24084c2da9047490,0x9d08275d09d74f60,0x120006b7aa082,0x83ecb0c20820839,0x144f611351442cb2,0x862a988a1622858,0x8a16232292476249,0x2492490208af7f98,0xd860822ca2c20821,0x6852233da440aea,0x8208d7bdd226a08,0x2c80a29028240a09,0x14800000104d6,0x754104105d95d841,0x43a81280a9102a0,0x82d527bbd2212212,0x405148148000140a,0x502814014000826,0xafaa0824bdce4aac,0x9841040a02080a11,0x28022083a910914,0x800f6f8240000a05,0x28140a010795,0x4104994984984104,0xd440a6d28af0e11c,0x6e660c0b11e07922,0x3059216d182c760b,0x1182c2da2f6bc761,0x6d1c5c9249249202,0x98cd4731bd9e082,0x639618410420c042,0x815221000b623bfe,0x80a9d08288024120,0x240a09048241209,0x104d3f54104,0x107d961841072291,0x8348815220548a4,0xb2c912c2081610a0,0x544b000000000041,0x1550410411651610,0x41351a6835d34da4,0x6a11a96d59470d9a,0x69af63834534d78f,0xe6babd7f047adcdd,0x63d5faa94e1b0ce0,0x209aa8208209ae,0x8b9b2c30820aa416,0x1bdf41327e18b746,0x9af539ae9af4f8d5,0xe9709e8f353d0e02,0xcfe149f011ef0050,0xeeb81408c16c20c0,0x301d504104176,0x3dd0f087e5861041]:=by decide +kernel
theorem a20:Q 320 [0x3322e67339967266,0x9d99daeb816965ae,0x25a591c1bc4bd593,0x73f7f81c6ebe803c,0x1072af438165bff6,0x456696ffd787651c,0xfe3b385673399d5e,0x27d732d6fa385673,0x385d417856600745,0xae7c2b2fffa2ffbe,0x639d97fbd1c5ed56,0xef541d90db39147d,0x9037db0209b9e6e3,0xbfcefef820850f2c,0x3082087404281522,0x100044054e841240,0x12282400050492b7,0x3814120504800500,0x209b7ea82092feb,0x9329308208750250,0x41042815226a0824,0x931ce91000000a29,0x280050281400281,0x4104db7541049559,0x3082092fe7b2dffb,0x2887552054887523,0xaaccb5af99c80a80,0xa81610a11cc0a400,0x620620075fb736b,0xd50410417556ec20,0x839fc7410a284095,0xaa02e08161240522,0xadbe290001452000,0x50050012fd79b4e,0xa82082092ab26104,0x1672cb2cb2cb2dae,0x5896b6c902d24922,0x92292165041b1aa0,0x820822c208385010,0x4144101504900050,0x13147f,0x2a82093630412610,0x41cfdfa14128504a,0x1412850ea04a0292,0x1049114227350488,0x4901702062000050,0x814014004504002,0x8040a0175fb71497,0xebc52658a3c52452,0x451428f7e9de1fc4,0x915acf245637c525,0xf9f7e5c124b6b6ba,0x9fee88dd2476e824,0xa27e492817924832,0x924923b24125f8f2,0x41002080a9114040,0xc40245028a453da,0x880001420c0000a,0x500002814954104,0x1049949841041072,0x289ec226a2885964,0x31413f0f1142c450,0xb1142c464520b244,0x9249249204115f7f,0x31da0822ca2c2082,0x1060529102a08202,0x3eee918820a20282,0x40a0902824004800,0x41367d50410,0x4176576104165102,0xb34a2bc38473399c,0x28c2482c90b68c76,0x4783e3b0588c1616,0xd167be3b11924924,0x9208e02098d531be,0xde08263961841060,0x4110000b2c000000,0x2100c54,0x21f671288402046,0x9102a440a9148a59,0x6428a90000188000,0x440b0820ba,0xabebedb165161041]:=by decide +kernel
theorem a21:Q 336 [0x58,0x5433a3641041246e,0x2ed633206792440,0xa81dd5a0828152a8,0x5026a28b3d844da5,0x118d8cc184a63b05,0x88c16231d88c05c9,0x2492492492490104,0xc703798ed04131cb,0xc208204682a50b4,0x841d416a852cc0ce,0x16400a0002900024,0x6231048008271faa,0xeca082082ec20820,0x4605291081281600,0x2948c4294e85101,0x4120504814120904,0x8000241209048008,0x271baaec0be082e8,0x55eec20834c0ae0b,0xa417482c951e22d2,0xebceee92a363ddd2,0x4924924924924924,0x904138bd5813e504,0x1861041023029088,0x4101401046918820,0x8b71011a9aea6782,0x40a090282400a8fd,0x2000000230082635,0x5d84105d95d84107,0x1a8e371b8d372369,0xc365b1b96596c0e0,0x72ba047041d2e870,0x26bd3e6a26d2f4fa,0xf0e6a26c05e6e673,0x38d34d470ace651c,0xc779a6a33e682f0a,0xca385651d89a8ed5,0x51764366edb6c082,0x707ab01fc06e0821,0x4fcb0c20821d4094,0x10410a054886d041,0x2431488000148245,0x2000050280050282,0x9c0ea8209329308,0x208209af4fa440aa,0x902a443a91356673,0x39015040b08508e6,0x826f7a,0xa0820825b9618410,0x4208502809010549,0x2000000005000000,0x10410624754104,0x594584107405e821,0x4204a35017041240,0xa00005200000000,0x20c3dea820820932,0x9308208010152228,0x402005228145229e,0xc025015800508300,0x28140a05009,0x5410410499410498,0x41072289ec226a28,0x859625a082a63a85,0x88a16228588c9058,0xa489249249240822,0xc04e63b410459458,0x410420c0a5220541,0x2c002403e9d8f17,0xa082880a09048241,0x2090280000000010,0x4de754104107d961,0x841040a020284420,0x2802202a44209148,0x402e09000000a050,0x28140a00028041e5,0x5041261265261041]:=by decide +kernel
theorem a22:Q 352 [0x1093b5d,0xf482f151e20b7a5c,0x16d37b3eec7f82e9,0x847c178a8e0dfc41,0x7063aa9f4e34a2d1,0x708bca73faa08208,0x30c2082004100801,0x8824541100002841,0x8000140a2c21e000,0x5028b08392a8208,0x20932930820820e4,0x7221183fe0f74881,0x5220548a4b24712d,0x2082518245089600,0x551c120024220044,0x222c22aa0820822c,0xa2c20824b25c1df0,0x738a492d125bd1e2,0xa24b45d245245837,0xc9760bf249249249,0x86139dd50410410b,0x1e5041342cb20890,0x862812111549244e,0xc41a492153aec1ae,0x92150aec19e737aa,0x82083ccb0c20820,0x839148841a440a91,0x2a45259648a2584,0x102c2742228000a4,0xac0088442211041,0x1550410411651610,0x412592c564b44968,0x92de8739a24b4496,0x2b398ace7063a24b,0x82fc562b54df1451,0x41399d50410410a,0xfe5861350602440a,0x9108002476233f04,0x61051014854bc0c4,0x141205148c41200,0x209c9ea82096e,0xb72dcb0c2083850,0x1048815220012048,0x8152212405205048,0x140140140a050,0x280083cda0824ca4,0xc15e4c2083850104,0x2814232041248,0xa752200000c41200,0x502800502820f3,0x6820932930820930,0x539ab1b8dcb24cad,0x91a165b0c68d712c,0x218e3463a09fc0ee,0xde041074ba1c0801,0x4024a2890005200,0xa0620000000002aa,0x820820822ca2c20,0x821069102a440a91,0x2a4525964820816,0x10a112c000000000,0x58a9c5ed8208208b,0x28b082082d814120,0x5048141205c28a10,0x40009114cc790209,0x2808a08000005008,0x40a001402050,0xc13eac54e296c52,0x4524524514e9f825,0xce5779fdc3f24524,0x5e453182a925b549,0xdd11ba4c11e5b049,0x2492490491d92492,0x3b24126087241342,0x7722eacb208134a7,0x45229ed0a4581fd0,0x2512056a3b107244,0x2c1188e05742c11a,0x7608d2492391d504,0x1041041e65861041]:=by decide +kernel
theorem a23:R 368 13 (p [0xc882cf791549a85a,0x72cb2c6bc7f9d42e,0x5a2722b1c89af63,0xed72683c37924924,0x9248104104ee7541,0x719618410702f02,0xf5a416a9c0b58e51,0xac702f5d56596d73,0x21b6724732d23912,0x5c34e91ccb25c2ee,0x9249020e329dbea8,0x20820c30820e4513,0xde455390b9222e25,0xacb32df7e450b816,0x85c8a1723aec8e25,0xa67648a05a492452,0x29148a40822c37e7,0x6baa082285ce2c20,0x824b6bdc960b86dc,0x968c0fe4b4496892,0xe00725a2cb449689,0x2debf65a2d03b20e,0x4b559c16a305a288,0x20c35f29d9ea820c,0x3082087712d0a282,0x50a09428250a69a9,0x468658208002a440,0xa91461a70284592e,0x16f00000106184ec,0x7541041049941072,0x289ec22910b2c851,0x4628411c45230cfc,0x32f1142c450b1191,0x488c25c892557d0a,0x9215229245220822,0xc263541045945841,0x496d13e22c31f88,0xa88a88a896c970c3,0xc2fe88a4b4496f5b,0xa22a223258a28a28,0xa2820c309d7ea820,0x85bf2820e39e259b,0x892d0af1cd0af1cd,0x238966e5965b5cc8,0x6d935239e691ccb2,0x5c2ee91c8b25c2de,0x92490208209d6ea8,0x20820d32c3092e26,0x7c4e70b3e2892d12,0x5a3896c46e88d111,0xa2237abc46888c46,0x4b45d75d45104104,0x13abd504171cb0c2,0x6859640134a148b0,0x8fa04a240ad47620,0xe488582311c2be85,0x8e88e1574ec1188e,0x14f49248e9754104,0x104107996184104d,0x7a7d5205548851d2,0x20b69135ea75aead,0x3bb3fe1b409a4205,0x8428473000000000,0x413a3d50410412d,0xcb0c208200410080,0xa450094056001420,0xc0000000a051613f,0x2814584dc025504,0x1041265041261041,0x65bff6510eaa40a9,0x10ea47559c0765ae,0xfcce405429142142,0x398a4520003108b1,0x88a407612f3a1d50,0x41041742cf761041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp10u2d2
namespace Cp10u2d1
def R:=k1 B p10u2d1 p10u2d2 381 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d1 i n:=d2 Cp10u2d2.safe ok
theorem a0:Q 0 [0x1bddbb,0xdd6e76dfe5b5f975,0xb3dd6c76bf75adda,0xbda9da7f931f2633,0x1b8e87cabba5798d,0x7cc6d2e82ed1ed0,0xfcf3cf3c987f23be,0x79e477cb3fb3bb37,0x8208d7da0820bf2c,0x30820b33b2fa2cae,0x7b64f44f74b23a34,0xa22a22a22a38ba5c,0x6c7ec6e8b8c5718e,0xd8bd1718ae31db13,0xa2e361f058a898d1,0x31b8e862d3cd38d2,0x28a28ae314504104,0x11a754107f72c308,0x20bac2e292292292,0xc1e2b03922922aff,0xd24d24afbd2bde48,0xbc8beaa78efd77d7,0x492491d9248ec91d,0x923b247649208233,0xea820c0e581af3c3,0x820a0d77e941aeb,0xd2b9e835c7a5074a,0xdffab6e5b256bd69,0xe959f59758fa506b,0xf4faafeaef4faad,0xeaceabfebefd557f,0x5f7eaa78efdf7df7,0xdf7df7df410465d5,0x4104104703f8610,0x4154753f53752f52,0x751f51750ff541fd,0x1da7fa7ba77929ce,0x9bfca6bf3ea67a63,0xfa3b4bf4b74afe7d,0xf7d45fd5fbefa71f,0xefa3bf529fdf7d2a,0x7f7d29ff527c7692,0xe08231ea82081bcb,0xc291e90e0822347,0xf1188d1dc93dbb4b,0xb4ba23749b5a37d2,0xe3467a5da7d4598e,0x97477ebedd1dfafb,0x77df517f57efaeba,0xebaeba08230ea820,0x820df7cb0c20825b,0x457c4b7896f1f513,0xc46488d11f143f43,0x742fc4b78fa84e83,0xf888d05f140ff7df,0x7df5f6d3f7df7df4,0x77ea03fbefa53fe8,0xec1045fd504102f9,0x6184104105067ff4,0x88cfddc67de49ed0,0x74bb4ba23749b59f,0x3b8cf7e9719ebd2e,0xd3ea2cc74bafb1d9,0xe7fafb75f63b3c7f,0x5f6efbefbebeda6e,0xbaebaebafb041177,0x54104106fbe58610,0x4174efc52452453b,0x7245247629d79229,0xd3e249cf8a48a48e,0xcc672fc8a4fbe9c7,0xba48efd387f5d247,0x63b24764924923b2,0x4763b37f04115754,0x1060613861819bb8,0x20ba6de2922926ce,0x29ec914914914d7f,0x924d5c5719229229,0xa7f22fa68eebec9f,0x7d77d7491d923b24,0x763b249247648208,0xa7aa0830c3039618,0x4105d33f14914914,0xcdc914914932f14c,0x9cc7f124c5c5245e,0x4524c3c571923bf7,0xd77d7491dfa60e48,0xec924763b2492476,0x48ec10451d504181,0x80bc30820c0cbfdd,0x2f71491492ef14f6,0x48a48a48a5cf4f25,0xbe2b8c914917915c,0x7e96bbafb27df5df,0x5d247648ec92491d,0x8ec9247608227ea8,0x20820c0e58610417,0x4b3c52452452452c,0x72452476295f95bf,0x248a48ec5e452476,0x295793efa54eefae,0xfa53eebec9247649,0x248ec91d923b1d82,0x88faa0830396184,0x106185d297149149,0x14928f14f648a48a,0x50fc922f24fe2b8c,0x9149df9149f7d26f,0x75f7ebbebafb2476,0x3b26724764924923,0xb24763b041117541,0x6072820c3082092,0xfaa4aea927da48e4,0x7e46e45e44e43e42,0xe41e40e08ff8fb8f,0x78f38efaa3af68e7,0xa4c71d51bf546ded,0x1afb469d519f1971,0x8f18717f17716f16,0x715f0455c53c51c4,0xfc4dc112f12711f1,0x1710f1070ff043dc,0x3bc39c10df0d70cf,0xc70bf0b7942bd57,0x30a709f1d84b821,0x1e10e0fe0ee0df2f,0xec270306705ffdc0,0xc15c13c181ca08e0,0x7e06f7de05f7de04,0xe03f7de0c0c27039,0x60602f0396070381,0x807c0c181803c0c1]:=by decide +kernel
theorem a1:Q 16 [0x4c3c57c3,0x3bf3bdbbafb77b23,0xdcfdcbdc7dc3dbfd,0xbbdb7db3dafdabda,0x7b0baefa9fa3fa2b,0x9ff9df9b799f97b9,0x6794b92baa082082,0x1af2c30820d368e8,0x9ec5b3f44f628ed1,0x76f16cdd13dd97d9,0x3d8fd288a88a88a8,0xcbfc538a88a8ba88,0xb4a9b88f1a451451,0x4516c5ec3c10493e,0xd0410cf96184105d,0xb07a69aafaa7245a,0x572452673c5977a4,0x995faffaf72697af,0x15b9e92506b8ea5e,0xa4ee96d064b07bb5,0xdf5cf5be48eddad7,0x2511dd7d92492492,0x4820923aa0820821,0x8f2c30820d67d63a,0x27b14768ae78a3b4,0x4f62d5fa27ba6add,0x1a6abea9c5445445,0x465bc162a22a2dbe,0x88b4a8fd38d228a2,0x8a28a08208247ea8,0x2085fcb0c2082ed4,0xf8a48a2d27d23922,0x922ca3d248a4c2f8,0xb52e48bc8a4a0c96,0xf41d47a8bba5b74,0x92492491d9350e49,0x97923b2490412375,0x41042de504186104,0x1a7fa7744f62d37a,0x2b9e28ed13d8b4ce,0x89ee9a5f445a5744,0x5a4fa4715115193f,0x58a8bef8a8b6ba2,0x2d2b7ea1f4e348a7,0x6e28a66e28a2d1fd,0x1b820917aa08215e,0xab861041768bc524,0x524514f63b245937,0xc491491491d8b44f,0xc8a4fbeba48edda1,0xff5d249247648ec9,0x2492491d923b0412,0x2754106072c30820,0x82088e85d176fa0f,0xa079ff9f744f62cf,0x7a27b1679d13da2e,0x77d115115114f63b,0x15192f89f1511517,0x57751156dd41c468,0x9e2314514514b1c5,0x86104121f5410429,0xe58610417675c526,0x73c524524514f70b,0x927c4914915b3c52,0x5afc59c724b69dee,0x88dd2511dd9bf249,0x24924cbc99b72492,0x4764cd782090baa0,0x8213f2c308208208,0x8e69c53d9333e29e,0xc51d8a7b147629ee,0x9997445445445445,0x3dc2e47dd1511517,0x51c58a49249248a2,0x8a28a2820820907a,0xa0823b9618410663,0xe61e5fe5de5be59e,0x57e55e53e51e4fe4,0xde4be49e47e21e1f,0xe1de13df3de7dc3d,0xabda9d87d7fd65d6,0x3d39d37d19d0dd0b,0xcf5e45d7de43e41e,0x3fc771ef1df1ce82,0xf1befb3a735f31f2,0xe72b72870411df54,0x10635e33c1fe5861,0x4105c63c5fc5bba,0x7ba62be29e905d20,0xbc627f17691d82d6,0x7f989705b8f188f0,0x5b8e21e1fe1de11c,0x17cb83b4f82e9a79,0xa71a71e71a79e410,0x410475ed04107796,0x1841061be19c5245,0x2452617c58572452,0x4584f84731b8dc64,0x8bc8a4a0d61c95f7,0x41c1fa6bba5b7493,0x9f2493172491d930,0x6f05f04e49879303,0xe3b8172490411cf4,0x9820837cb01f00f0,0xc20828bff9edfdd1,0x3dbf7bf3a34a22a2,0xfbe2a22a34beb82d,0x67c51da2e314768b,0x8df3c166371b8c5b,0x598d1a69e69c6914,0x5145145041fdbe38,0xe3aa083fb09c3082,0xbdfbdb8af5e2922,0x922923b15e9c915e,0x7f924531b7f8ef93,0x193efbe923bf5e5f,0xdf492491d923b249,0x24764923b2476082,0x37ea820c0e586181,0xbc7820a2f0eefeee,0xe8bb7bb3bafa22a2,0x2a22a2eae2a2e9ee,0x8ee7ee6e8b8c572f,0x72771f45c62b8ba2,0xe370f70716d6636f,0xf1d98d1155fd33d3,0x1d1684e8b14534f1,0x451452770418611b,0x7b410419e5861041]:=by decide +kernel
theorem a2:R 32 1 (p [0x2cbec9e,0xc7ddb07a6addda9f,0xa697dda2f45cefbb,0x3af4ccbcc7d30def,0xdef7eecedef4bb2b,0xf4df3bb0bf4defde,0xbde7ba3b45de3ddf,0xddbbad7f4dd7b8ee,0x9dd41aa388cb6837,0x5d75d75d04125f54,0x10410437e5861041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R:=k1 B p10u2d0 p10u2d1 33 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d0 i n:=d2 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x10,0x73fcf73bce737cd7,0x33cc72fcb72bca72,0x7c9723c871fc771b,0xc6717c5713c470fc,0x370bc2707c170410,0x3d504101e5861041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬b9 full b4 (b7.p6 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.or,[2,5]⟩,⟨.and,[4,6]⟩,⟨.and,[3,5]⟩,⟨.not,[7]⟩,⟨.or,[2,3]⟩,⟨.and,[1,10]⟩,⟨.and,[4,8]⟩,⟨.or,[0,11]⟩,⟨.and,[9,13]⟩,⟨.not,[11]⟩,⟨.or,[4,15]⟩,⟨.and,[14,16]⟩,⟨.or,[12,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(18374724043691139626 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_128094__k13
open PEqualNP.Outside.V_meta_128094__k13 in
theorem PEqualNP.Outside.V_meta_128094__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
