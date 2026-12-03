import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128286__k13
namespace jr
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def b5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 if conj then (a&&&b)&&&d else (a|||b)&&&d
def b6 (d a:Nat):Nat:=d^^^(d&&&a)
def g6 (d a:Nat):Prop:=a&&&d=a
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
theorem Read.valid {d v:Nat} {bank:List Nat} (r:Read d bank v) (all:∀ x∈bank,g6 d x):g6 d v:=by
 cases r with
 | zero=>simp [g6]
 | full=>simp [g6]
 | mem hv=>exact all _ hv
theorem gk (d a b:Nat) (conj:Bool):g6 d (b5 d conj a b):=by
 cases conj <;> simp [g6,b5,Nat.and_assoc,Nat.and_self]
theorem gx (d a:Nat):g6 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g6,b6,Nat.testBit_and,Nat.testBit_xor]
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
theorem ct {d a b:Nat} (cmp:Bool) (ha:g6 d a) (hb:g6 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g6 at ha hb;intro nc h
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
theorem Step.valid {d z:Nat} {bank:List Nat} (h:Step d bank z) (all:∀ x∈bank,g6 d x):g6 d z:=by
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
theorem pull {d b4 z s:Nat} {bank:List Nat} {S:Finset Nat} (all:∀ a∈bank,g6 d a) (h:Step d bank z) (contains:∀ x∈S,x∈z :: bank) (nz:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=s+1/\(∀ x∈R,x∈bank)/\(∀ x∈R,c6 d x)/\Run d b4 q R:=by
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
theorem f5.valid {d p:Nat} {h5 bank:List Nat} (h:f5 d h5 p bank) (raw:∀ z∈h5,g6 d z):∀ x∈bank,g6 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f5.reduce {d p s b4:Nat} {h5 bank:List Nat} {S:Finset Nat} (h:f5 d h5 p bank) (raw:∀ z∈h5,g6 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h5)/\Run d b4 q R:=by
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
theorem z2 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q7:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g6 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q7 i) (b4:∀ i,C.eval (q7 i)=out.testBit i.val) (masked:g6 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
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
    have root_masked:g6 d root:=by
     by_cases rvalid:C.output < (l7 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g6,zero]
    have both (a:Nat) (m:g6 d a):a.testBit i=false:=by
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
def j8 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def m1 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem j2 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:m1 R S k) (a:Nat):m1 R (insert a S) (k+1):=by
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
theorem j7 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t6 (a:Nat) (tail:Finset Nat):=insert a tail
def x5 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q5 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j1 {d a b c ka kb tail v}:v∈q5 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q5,Finset.mem_insert,j7,or_assoc]
theorem k0 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j7]
theorem r7 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j8 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j8 d out S i j):j8 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l5 (d a i:Nat):=if i=a then b6 d a else i
theorem n5 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t6 a tail) i row):f7 d out (x5 d a keep tail) (l5 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases k0.mp hz with gz | tz | ⟨kept,az⟩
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
theorem x6 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t6 a tail) (pal:m1 (j8 d out (x5 d a keep tail)) (x5 d a keep tail) k):m1 (j8 d out (t6 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j7.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t6 a tail:=by
  rcases j7.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m2 (l5 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l5,hit,x5]
   · have it:i∈tail:=(j7.mp hi).resolve_right (fun h=>hit h.2)
     exact k0.mpr (by simp [l5,hit,it])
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
def j0 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def s0 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem l0 {a b ka kb tail i}:i∈s0 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [s0,j7,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q5 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q5 d a b c ka kb tail) (j0 d a b c i) row/\(j0 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q5 d a b c ka kb tail,z≠j0 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j1.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [j0,inside])).elim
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
    · exact ne (by simp [j0,inside])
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
    simpa [j0,d4 c dr,d4 c dq,←eb] using change
   have fact:=v6 c _ _ _ g
   exact ⟨by simpa [j0,d4 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [j0,d4 c dr,d4 c dq,←ea] using change
     have fact:=s1 c _ _ _ g
     exact ⟨by simpa [j0,d4 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [j0,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem w0 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q5 d a b c ka kb tail)) (pal:m1 (j8 d out (q5 d a b c ka kb tail)) (q5 d a b c ka kb tail) k):m1 (j8 d out (h3 a b tail)) (s0 a b ka kb tail) k:=by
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
 apply m2 (j0 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [j0,inside,q5]
   · have ti:i∈tail:=by
      rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j1.mpr (by simp [j0,inside,ti])
 · intro i hi j hj edge
   apply r7 (K:=K) (j0 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [j0,vi,wi] using oldEdge.1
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
theorem n6 (d out:Nat) (S:Finset Nat):∀ i,¬j8 d out S i i :=
 fun _ h=>h.1 rfl
theorem l4.color {d out b S} (h:l4 d out b S):∃ k,m1 (j8 d out S) S k/\k+S.card<=b+2:=by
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
    · have ext:=j2 (n6 _ _ _) hcore a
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
    · have ext:=j2 (n6 _ _ _) hcore b
      simpa [h3,s0,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n6 _ _ _) hcore a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j2 (n6 _ _ _) (j2 (n6 _ _ _) hcore b) a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g8.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g8.f6
inductive j3 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j3 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j3 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j3 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j3 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j3 d out (s+1) u (insert a (insert b tail))
theorem j3.binRun {d out b u:Nat} {S:Finset Nat} (r:j3 d out b u S):l4 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jl {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j3 d out b u S:=by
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
theorem d3 {l:List Nat} (h:b2 l=true):l.Nodup:=by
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
theorem g4 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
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
def b4:Nat:=8608491047367143664
def h5:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q7 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jv {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q7 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j3 full b4 b u h5.toFinset:=by
 have rawValid:∀ x∈h5,g6 full x:=by unfold g6; decide
 have rawBits:∀ i:Fin 64,h5.map (·.testBit i.val)=q7 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=z2 fan dom rawValid rawBits rep (by unfold g6; decide) (by unfold c6; decide)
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
theorem jf {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j3 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p4 d l,j3 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l2 d l,j3 d out b' u t.toFinset):=by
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
 ∃ b u,b<=s.bin/\u<=s.inv/\j3 d out b u s.words.toFinset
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
def j4 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match z3 out r && !z3 out q with | true=>1 | false=>0) (j4 out q rest)
theorem s8 (out r:Nat) (xs:List Nat):j4 out r xs=d5 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j4,d5,x4,ih]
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
theorem t8 {d out b u:Nat} {s:Finset Nat} (run:j3 d out b u s):w4 d out s u:=by
 induction run with
 | done=>exact gw _ _
 | unary _ _ _ _ _ _ ih=>exact gg ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fl ih
theorem n1 {d out b u r:Nat} {ws xs:List Nat} (run:j3 d out b u ws.toFinset) (h:v7 d ws r xs=true):d5 out r xs < 2^u :=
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
theorem p8 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k3 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j8 full b4 ws.toFinset i j:=by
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
 simp only [l8,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d3 ndb;have nvb:b2 vs=true:=g4 ndb;have nv:=d3 nvb;have high:s.bin+2 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;have covered:=db nvb hp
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
theorem j2 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:r1 R P S k) (a:Nat):r1 R P (insert a S) (k+1):=by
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
theorem j7 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t6 (a:Nat) (tail:Finset Nat):=insert a tail
def x5 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q5 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j1 {d a b c ka kb tail v}:v∈q5 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q5,Finset.mem_insert,j7,or_assoc]
theorem k0 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j7]
theorem r7 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j8 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j8 d out S i j):j8 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l5 (d a i:Nat):=if i=a then b6 d a else i
theorem n5 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t6 a tail) i row):f7 d out (x5 d a keep tail) (l5 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases k0.mp hz with gz | tz | ⟨kept,az⟩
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
theorem x6 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t6 a tail) (pal:r1 (j8 d out (x5 d a keep tail)) (y6 d out (x5 d a keep tail)) (x5 d a keep tail) k):r1 (j8 d out (t6 a tail)) (y6 d out (t6 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j7.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t6 a tail:=by
  rcases j7.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m2 (l5 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l5,hit,x5]
   · have it:i∈tail:=(j7.mp hi).resolve_right (fun h=>hit h.2)
     exact k0.mpr (by simp [l5,hit,it])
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
def j0 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def s0 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem l0 {a b ka kb tail i}:i∈s0 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [s0,j7,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q5 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q5 d a b c ka kb tail) (j0 d a b c i) row/\(j0 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q5 d a b c ka kb tail,z≠j0 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j1.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [j0,inside])).elim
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
    · exact ne (by simp [j0,inside])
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
    simpa [j0,d4 c dr,d4 c dq,←eb] using change
   have fact:=v6 c _ _ _ g
   exact ⟨by simpa [j0,d4 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [j0,d4 c dr,d4 c dq,←ea] using change
     have fact:=s1 c _ _ _ g
     exact ⟨by simpa [j0,d4 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [j0,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem w0 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q5 d a b c ka kb tail)) (pal:r1 (j8 d out (q5 d a b c ka kb tail)) (y6 d out (q5 d a b c ka kb tail)) (q5 d a b c ka kb tail) k):r1 (j8 d out (h3 a b tail)) (y6 d out (h3 a b tail)) (s0 a b ka kb tail) k:=by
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
 apply m2 (j0 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [j0,inside,q5]
   · have ti:i∈tail:=by
      rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j1.mpr (by simp [j0,inside,ti])
 · intro i hi j hj edge
   apply r7 (K:=K) (j0 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [j0,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp;have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
theorem n6 (d out:Nat) (S:Finset Nat):∀ i,¬j8 d out S i i :=
 fun _ h=>h.1 rfl
theorem dn {d out b S} (h:l4 d out b S):∃ k,r1 (j8 d out S) (y6 d out S) S k/\k+S.card<=b+2:=by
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
    · have ext:=j2 (n6 _ _ _) hcore a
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
    · have ext:=j2 (n6 _ _ _) hcore b
      simpa [h3,s0,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n6 _ _ _) hcore a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j2 (n6 _ _ _) (j2 (n6 _ _ _) hcore b) a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z5
theorem l4.markedColor {d out b S} (run:l4 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j8 d out S i j->c i≠c j)/\(∀ i∈S,y6 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z5.dn run;exact ⟨m,c,fit,apart,pos,cost⟩
end g8.f6
namespace b7.c4
open c3 g8.f6
def j5 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y7 {m i:Nat} {pos:Bool} (high:(j5 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j5,Nat.testBit_and,Nat.testBit_xor]
def q2 (w m:Nat) :=
 p3 (j5 m true) w||p3 (j5 m false) w
theorem bd {ws:List Nat} {w:Nat} (hit:q2 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p3 (j5 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r4 pass;have a:=y7 hr;have b:=y7 hq;exact ⟨r,q,q6 a.1,q6 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g5:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q2 a.1 a.2&&r0 a rest&&g5 rest
theorem t5 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g5 (h4 ds vs)=true):(∀ i∈vs,q2 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k3 (i,f2 ds i) (j,f2 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h4,g5,Bool.and_eq_true] at hp;have hlt:=d7 hord;have hsub:=ih (f3 hord) hp.2;refine ⟨?_,?_⟩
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
  g5 (h4 (c7 ws) vs)
theorem t3 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j8 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v3 neB;have nd:=d3 ndb;have nvb:b2 vs=true:=g4 ndb;have nv:=d3 nvb;have high:s.bin+1 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;obtain ⟨hboth,hcov⟩:=t5 nvb hp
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
theorem x7 (m:Nat) (pos:Bool):p5 m pos=j5 m pos:=by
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
theorem w3 (xs:List (Nat×Nat)):k2 xs=g5 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k2,g5,cy,z4,ih]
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
def g7 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem ch (ws:List Nat):g7 (c7 ws):=by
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
theorem dk (w:Nat) {ps:List (Nat×Nat)} (h:g7 ps):g7 (bj w ps):=by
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
theorem s9 {pds:List (Nat×Nat)} (hp:g7 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g7 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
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
theorem n0 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g7 pds) (m:Nat),let r:=b8 pds ws m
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
theorem x9 {pds:List (Nat×Nat)} (hp:g7 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l9 c5 pds ws mask budget=l8 ws mask budget:=by
 have nd:=d3 hnd;obtain ⟨hmap,_,hex⟩:=n0 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d3 (g4 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t7 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l9,l8,hnd,Bool.true_and,fh,hlen,hsens,hmap];rfl
theorem y5 {pds:List (Nat×Nat)} (hp:g7 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):m0 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d3 hnd;obtain ⟨hmap,_,hex⟩:=n0 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d3 (g4 hnd)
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
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g7 pds) (hnd:b2 s.words=true) (pass:l9 c5 pds s.words mask s.bin=true):¬b9 full b4 s :=
 t0 (x9 hp hnd mask s.bin▸pass)
theorem t4 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g7 pds) (hnd:b2 s.words=true) (pass:m0 c5 pds s.words mask s.bin=true):¬b9 full b4 s :=
 n2 (y5 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gf {b u:Nat} (run:j3 full b4 b u h5.toFinset):8<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (p6 7 u).words 19 (p6 7 u).bin=true:=by
    change c4.g2 h5 19 7=true;decide +kernel
   exact c4.n2 cert ⟨b,u,by change b<=7; omega,by rfl,run⟩
 · have bound:=n1 (r:=32) (xs:=[40,56,59]) run (by decide +kernel)
   have two:d5 b4 32 [40,56,59]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kg {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\8<=b/\2<=u/\j3 full b4 b u h5.toFinset:=by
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
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dt pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [jb (d3 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y4 large;omega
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
theorem j9 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k6 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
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
    simp only [hal] at h1;rw [m6] at hal;exact j9 hord (m8 hal) t h1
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
      simp only [hal] at h0;rw [m6] at hal;exact j9 hord (m8 hal) t h0
   · cases hal:l3 full ws (r9 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m6] at hal;exact j9 hord (m8 hal) t h1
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
   x3 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j4 b4 (rs.headD 0) rs.tail)
theorem j6 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g7 pds) (hnd:b2 s.words=true) (pass:l6 c4.c5 pds s code=true):¬b9 full b4 s:=by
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
def k1 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l6 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>k1 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l6 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>k1 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l6 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>k1 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q8x (next code) t with
      | true=>k1 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l6 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>k1 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cg {pds syms next split ebits emask ts s rest} (hv:c4.g7 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬b9 full b4 t) (ok:k1 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬b9 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [k1] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j6 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j6 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j6 hv ht_ord hcut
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
            | inl h=>subst h; exact j6 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fj {pds syms next split ebits emask s code rest} (hv:c4.g7 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬b9 full b4 t) (hnd:y2 b4 s=false) (ok:k1 c4.c5 pds syms next split ebits emask (dg.k7 s) code=some rest):¬b9 full b4 s:=by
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
 let u:=Nat.land code 7;let xs:=c8 h5 (Nat.land (Nat.shiftRight code 3) 63)++jk dict 6 (Nat.shiftRight code 9)
 ⟨dc xs [],Nat.sub total u,u⟩
def g3 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬b9 full b4 t
theorem A {bank start a b} (x:g3 bank start a) (y:g3 bank (start+a) b):g3 bank start (a+b):=by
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
def d2 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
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
     match k1 pt (c4.c7 s.words) syms next split ebits emask (dg.k7 s) code with
     | none=>false
     | some rest=>x2 pt syms bank next split ebits emask (start+1) len rest
def h7 (book:gb) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x2 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fd {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:x2 c4.c5 syms bank next split ebits emask start len code=true):g3 bank start len:=by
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
     cases he:k1 c4.c5 (c4.c7 t.words) syms next split ebits emask (dg.k7 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fj (c4.ch t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d1 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:h7 book bank next split ebits start len code=true):g3 bank start len :=
 fd later pass
theorem d0 {dict total n width pages} (safe:g3 (d2 dict total n width pages) 0 n):∀ i t,d2 dict total n width pages i=some t->¬b9 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y4 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d2,h] at get
end g1
end jr
open jr jr.c3 jr.g1
namespace r2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:gb:=⟨[],(N (N (f8 0xb 0x143 0x89 0x28e1864 0x1b64930 0x3fbed30 0x2be1844 0x1bbec30) (f8 0x83 0x2d34964 0x151 0x3392c30 0xab 0xb1 0x33d2c30 0x29841c0) (f8 0x4b 0x2880044 0x181 0x28c1050 0x13458e0 0x344080 0x37d5758 0x2d34950) (f8 0x18e2880 0x18b 0x3bbeb8c 0x1718280 0x3be68c0 0x104538c 0x3be5b64 0x33ca880) (f8 0x3beaa88 0x2b8d3c0 0x1759244 0x109 0x31d350 0x1314184 0x111 0x3be1864) (f8 0xa3 0x37 0x828e0 0x1b718e0 0x1346880 0x1756c30 0x45050 0x3ff2c38) (f8 0x213 0x2bbec10 0x3bea880 0x3be6980 0x29e7be8 0x1f3ec30 0x1046880 0) (f8 0x13450c0 0x1b66880 0x2c30844 0x38f3c8 0x2d1d358 0x29e2880 0x1710080 0)) (N (f8 0x7 0x3fbe880 0x117 0x3be2a88 0x1be6984 0x3fe2880 0x2c30964 0x1be2984) (f8 0x43 0x3fbed34 0x2880144 0x37bed34 0x105 0xb5 0x33f2c30 0x2b8f388) (f8 0x2b 0x2984114 0x223 0x2bbee38 0x1346984 0x932c90 0x37d9718 0x2d36c30) (f8 0x3be6984 0x1be2880 0x3fbe8c0 0x1b64934 0x3beaa80 0x1051754 0x3be6b8c 0x379ae18) (f8 0x1344080 0x2b8f3c8 0x17592c8 0x189 0x38d344 0x131c38c 0x149 0x3be69c0) (f8 0x2b8d344 0x1b64830 0x1718288 0x1f79ae8 0x1f79ae0 0x17beb8c 0x450c0 0x3ff2e18) (f8 0xc3 0x1ff2c30 0x3fbebc0 0x3fbe984 0x2a88010 0x1f718e0 0x10e2984 0) (f8 0x2f 0x1fbeb8c 0x3fbec10 0x105171c 0x2dbeae8 0x29e7be0 0x171418c 0)) (N (f8 0x13 0x1450c0 0x19 0x73 0x2bbed34 0xd 0x2c34964 0x1beab8c) (f8 0x47 0x1344184 0x2914144 0x3be2830 0x12c90 0xc9 0x3792c10 0x2c3cb8c) (f8 0x2880010 0x1044114 0x2cbe984 0x33c5344 0x18c2880 0xa3ac90 0x3bbea88 0x2d9eb8c) (f8 0x53 0x1aeaa88 0x1d 0x1f72c30 0x3fbe810 0x1080010 0x3be9b64 0x379ae30) (f8 0x2dbea88 0x33e2880 0x1fbec30 0x832cd0 0x38d3c0 0x1344088 0x153 0x3be6c30) (f8 0x9b 0x3b 0x1f76c30 0x2884144 0x1fbe880 0x17bec30 0x110080 0x3ffa880) (f8 0x5b 0x10f 0x25 0x3fbec34 0x2ac9258 0x1f76d34 0x12c1044 0) (f8 0x1344010 0x3bf2c30 0x99 0x10c338c 0x2e1d344 0x2a88280 0x171c318 0)) (N (f8 0x23 0x2a88218 0x131 0x161 0x3be2884 0x4d 0x2cbea88 0x1f3cb8c) (f8 0x87 0x1345050 0x49 0x55 0x936c90 0xcb 0x3796d14 0x2c3eb8c) (f8 0x3be2880 0xb3 0x2dbee18 0x33eaa88 0x1f71864 0x1044010 0x3bbebc0 0x2dbe8c0) (f8 0x183 0x37d2c30 0x38ebbc 0x2a88210 0x3ff2880 0x10c2984 0x3ff6d34 0x379ec30) (f8 0x20b 0x115 0x2b8c144 0x965870 0x832c9c 0x134418c 0x1a3 0x3bea984) (f8 0x303 0x11b 0x2bc1044 0x2bbee18 0x1fbe8c0 0x17d2c30 0x144010 0) (f8 0x63 0x1310080 0x61 0x3fbee30 0x2b8d3c8 0x1fbebc0 0x1344288 0) (f8 0x29 0x31d754 0x119 0x1345010 0x33c9344 0x2b8c310 0x171c388 0)) (N (f8 0x103 0x2bbec30 0x38f3c4 0x13510c0 0x2d 0x59 0x2dbeb88 0x1f3eb8c) (f8 0x8b 0x1b658e0 0x133 0x1450d0 0x945050 0x10d 0x3796d34 0x2c9eb8c) (f8 0x93 0x3792c30 0x38f3c0 0x3be2810 0x1f79a64 0x1044080 0x3bbebe0 0x2dbec10) (f8 0x113 0x2b8c31c 0x171c344 0x37be880 0x3ffae38 0x10c33c4 0x45 0x37bec34) (f8 0x2cbeb8c 0x1344180 0x2dbe880 0xa3ae98 0x125971c 0x138c31c 0x1a5 0x3fbec38) (f8 0x1f 0x1beaa88 0x2cbed34 0x2d14144 0x28e1844 0x17f2c30 0x144080 0) (f8 0x207 0x3bbec30 0x91 0x35 0x2beaa88 0x1fbee38 0x13658e0 0) (f8 0x2ebed34 0x2984110 0x14b 0x1345080 0x379ae38 0x2b8c318 0x1752810 0)) (N (f8 0xf 0x1044184 0x1ae2880 0x1792c30 0x39 0x69 0x2dbee30 0x2880018) (f8 0x33 0x33c6984 0x30b 0x31d750 0x9450c0 0x1a1 0x37be8c0 0x2cbeac8) (f8 0x10b 0x171c38c 0x1344110 0x3fbeb80 0x2ebe914 0x1044110 0x3bbec10 0x2df2c30) (f8 0x3ff2c30 0x31 0x33e6984 0x3bbe984 0x67 0x1259714 0xa7 0x37bee38) (f8 0x3fbeb8c 0x28c1044 0xc7 0x12cb3c4 0x1259754 0x13c1080 0x245 0x3fbed10) (f8 0x3fbec30 0x2bbec90 0x2dbec30 0x338cb3c 0x28e1870 0x1b64810 0x180010 0) (f8 0x832c90 0x2b8f3c0 0x125 0x28b 0x2c30864 0x2880218 0x13c2880 0) (f8 0x33c2880 0x37f2c30 0x251 0x138ebe0 0x3bbe880 0x2b8d044 0x18eaa88 0)) (N (f8 0x203 0x3be6880 0x1751044 0x1b65870 0x95 0x6b 0x2ebe880 0x28c1344) (f8 0x17 0x10c2880 0x13450e0 0x10e2880 0x12c2880 0x205 0x37bebc0 0x2cbed14) (f8 0x2984144 0x15 0x2dbeac8 0x3fbed14 0x33bec30 0x1044180 0x3be2888 0x2e3ac30) (f8 0x2ebe984 0x2be2880 0xa1 0x57 0x85 0x12ca880 0xd9 0x37d5718) (f8 0x4f 0x33caa88 0x193 0x1864934 0x12cb38c 0x13caa88 0x311 0x3fbee10) (f8 0x123 0x283 0x33c6880 0x33c1044 0x2984180 0x1bf2c30 0x280010 0) (f8 0x51 0x37beb8c 0x127 0x313 0x2c30944 0x2881044 0x13c9288 0) (f8 0x2ebeb8c 0x2b8c344 0x17592c0 0x13c1050 0x3bbe8c0 0x2b8d380 0x1b66c30 0)) (N (f8 0x1b 0x145050 0x2ebed14 0x29c73c8 0xa9 0x71 0x2ebe8c0 0x2984150) (f8 0x27 0x129 0x97 0x18e2a88 0x12caa88 0x249 0x37bebe0 0x2cbee38) (f8 0x107 0x187 0x338ebe0 0x1344830 0x3bbe914 0x104531c 0x3be2984 0x2ebec30) (f8 0x2dbeb8c 0x1344114 0x147 0xc1 0x31d344 0x12eaa88 0xe3 0x37dac30) (f8 0x403 0x37bec30 0x301 0x18e2984 0x12e2880 0x13eaa88 0x601 0x3fbee18) (f8 0x8f 0x1b66984 0x3be6914 0x3be2c30 0x29c73c0 0x1f3cb64 0x384144 0) (f8 0x2d34944 0x3fbee38 0x936d94 0x31d758 0x2c34944 0x29bee18 0x13e2880 0) (f8 0x2dbee38 0x3ff2c10 0x1866880 0x17510c0 0x3bf2c10 0x2b8f3c4 0x1bbeb8c 0)))⟩
def E:T8:=(N (N (f8 0x8888888888888888 0xfffff0f0fffff0f0 0xffccffccffccffcc 0xffaaff00ff00ff00 0xff00ff0088000000 0x1515ffff1515ffff 0xdddd0000dddd 0xffff00ff00ff00ff) (f8 0xff00ffffffffff 0xffffff0000000000 0xffff3333ffff3333 0x7f7f00007f7f 0xffff00ff00000000 0x5555ffffffffffff 0xff00ffffffff 0xfffff0fff0f0f0f0) (f8 0x7777ffff7777ffff 0xff00ff00ff00 0x55ffff0055ffff 0xaa88aa88aa88aa88 0x33333333 0x88cc88cccccccccc 0x101ffff0101ffff 0) (f8 0xffaaff00ffaaff00 0xf0f0f0f000000000 0xf7fff7fff0f0f0f0 0xff88ff88ff88ff88 0x2222ffff2222ffff 0xcccc00cccccccccc 0x33337f7f33337f7f 0) (f8 0xffff00ffffffffff 0xffaa0000ffaa0000 0x777777ff777777ff 0xff003300ff00 0xaaff00ffffffffff 0xeeaaeeaaeeaaeeaa 0x7733773377337733 0) (f8 0x5050f0f05050f0f0 0xcc00cc0000000000 0xfafaaaaafafaaaaa 0xff00ff77ffffff 0xffff000088880000 0xfefefefefefefefe 0xaaaaaaaaaa00aa00 0) (f8 0xffffaaaaffffaaaa 0x8800880000000000 0xf0f05050f0f0 0x80f080f0f0f0f0f0 0xcccc00000000 0xffff00fff0f0f0f0 0xcccc8800cccc8800 0) (f8 0xcccc8888cccc8888 0xffff5555ffff5555 0xaaaaaaaa88888888 0xf000ff00f000ff00 0xcc00cccccccccc 0xffffffffccccffff 0xf0f0fff0f0f0fff0 0)) (N (f8 0xaaaa0000aaaa0000 0xa0a0a0a0a0a0a0a0 0xfff0fff0fff0fff0 0xffccff00cccc0000 0xff00ff00cc000000 0x3333777733337777 0xf0000000f000 0xffff00ffcccc00cc) (f8 0xff00ff00ff00ff 0xffffffff88888888 0xffffff00ffaaff00 0xffff0000cccc 0xffff7777aaaa0000 0x55ff55ff55ff55ff 0xfff00000fff0 0xffffffff0000ff00) (f8 0x7777777777777777 0x8888880088888800 0x55ffff5555ffff 0xaaaaaaaaa0a0a0a0 0xff000000ffff 0xaaaa0000ffffffff 0x300ff000300ff00 0) (f8 0xffffffffaaaaaaaa 0xfcfcfcfcfcfcfcfc 0xffff0000fafa0000 0xffccffcccccccccc 0x3333ffff7777ffff 0xccccccccdddddddd 0x3333ff0033330000 0) (f8 0xffff00ffffff00ff 0xfffff0f0f0f0f0f0 0xaaaaff00aaaaff00 0xffaa0000ffaa 0xcccc000088880000 0xf050f0f0f050f0f0 0x7777ffff2222aaaa 0) (f8 0xffffffffffff0000 0xff00ff0088008800 0xffff00ffffff0000 0x505050505050505 0xffff8800ffff0000 0xff00ff005500ff00 0xaaffaaffffffffff 0) (f8 0xeeeeeeeeeeeeeeee 0xcccccc00cccccc00 0x3300ff0000000000 0xcc00ff00cc00ff00 0xf0f0f0f0f0f0 0xffff333300000000 0xcccc888888888888 0) (f8 0xffffff00ffff0000 0xffffff00ff00ff00 0xaaaaffaaaaaaffaa 0xf5f5f5f5f5f5f5f5 0xff00ff33ffffff 0xffffffffeeeeeeee 0xf8f80000f8f80000 0)) (N (f8 0xffff0000ffff 0x2222222222222222 0xfffffffff0f00000 0xfffaff00fffaff00 0xffaa8888aaaa8888 0x3333ffff2222aaaa 0xff000000aa00 0xffff2222ffff2222) (f8 0xcccc0000cccc0000 0xff005500ff00 0x5555000055550000 0xaa00aaaaaaaaaa 0xffff7777ffff0000 0x55ff55ffffffffff 0xffff0000ff00 0xffffffffaaaa8888) (f8 0xffff8888ffff8888 0x2222aaaa2222aaaa 0xff00ff00ffffff 0xc0f0c0f0f0f0f0f0 0xffff7777ffff 0xaaaaaaaaffffffff 0x707ffff0707ffff 0) (f8 0xffff5555ffff 0x7777ffff00000000 0x5500ff005500ff 0xffffffff80808080 0x4444cccc4444cccc 0xccccffffcccccccc 0x3333ff003333ff00 0) (f8 0xaaaa8888aaaa8888 0x3300ff003300ff00 0xaaff00ffaaff00ff 0xffcc0000ffcc 0xccccffccccccffcc 0xf0f0f0f05050f0f0 0x8888cc008888cc00 0) (f8 0xcccc0000cccc 0xff00ff00cc00cc00 0xffff7777ffff7777 0x5050f0f05050f0f 0xffff888800000000 0xff55ff00ff55ff00 0xc8c88888c8c88888 0) (f8 0xaa00aa00aa00aa00 0xf0f00000f0f00000 0x3333ffff00000000 0xddddccccddddcccc 0xff000000cc00 0xffffa0a0ffffa0a0 0xcccc8888cccc0000 0) (f8 0x888800008888 0xff0000ffff 0xcc88cc88cc88cc88 0xfaaa0000faaa0000 0xffffff00000000 0x555500005555 0xff00aa00ff00aa00 0)) (N (f8 0xff00ff0000000000 0xffaa0000aaaa0000 0xffffffffff00ff00 0xffff8800ffff8800 0xffcc0000ffcc0000 0x5500550055005500 0xff000000f000 0xffffaa00ffffaa00) (f8 0x8888000088880000 0xffffff00ffffff 0x80808080f0f0f0f0 0x3333333300000000 0xffff8888ffff0000 0x55ffffff00000000 0xffff00ffffff 0xffffffffccccffcc) (f8 0x3333ffff3333ffff 0x77ff77ff00000000 0xff00ff77ff77ff 0xccffccffffffffff 0x3300ff3333ffff 0xaaaaeeeeaaaaeeee 0x1155ffff1155ffff 0) (f8 0xcccccccc00000000 0x8888ffff8888ffff 0x5500ff5555ffff 0xffffffff88008800 0x5555dddd5555dddd 0xcdcdcdcdcdcdcdcd 0x3333ffff33330000 0) (f8 0xc0c0c0c0c0c0c0c0 0xffaaffaaaaaaaaaa 0xbbbbbbbbbbbbbbbb 0xffff00008888 0xccff00ffffffffff 0xf500ff00f500ff00 0x8888cc888888cc88 0) (f8 0xaaaaaaaa00000000 0xff00ff00ffffffff 0xffffaaaaaaaaaaaa 0x33ff33ffffffffff 0xffffff00aaaaaa00 0xff55ffff00000000 0xcc000000cc000000 0) (f8 0xaaaaa0a0aaaaa0a0 0xff000000ff 0x7700ff007700ff00 0xddddffffddddffff 0xff880000ff88 0xffffccccffff0000 0xccccffcccccccccc 0) (f8 0x8888888800000000 0xffffffffff 0xccccc0c0ccccc0c0 0xfaaafaaafaaafaaa 0xffffffffffffff 0x77ff0000ffff 0xff00ff00ff008800 0)) (N (f8 0x5555ffff5555ffff 0xff00ff00aa00aa00 0x5555ff005555ff00 0xffff8888aaaa8888 0xffccff0000000000 0x5500ff00ff00ff00 0xff000f00ff00 0xffffaaaa00000000) (f8 0xffff0000aaaa0000 0x8800880088008800 0x8888aaaa8888aaaa 0x77777f7f77777f7f 0xffffc0c0ffffc0c0 0x55ffffff55ffffff 0xffff0303ffff 0xffffffffffff8888) (f8 0xfffffffff0f0f0f0 0x8888808088888080 0x7700770000000000 0xdddd0000dddd0000 0x5500ffffffffff 0xaaaafafaaaaafafa 0x3232323232323232 0) (f8 0x5555ffff00000000 0xff00ff00ff000000 0x500ff000500ff00 0x55555555 0x8800ff008800ff00 0xd0d0f0f0d0d0f0f0 0x3333ffffffffffff 0) (f8 0xffffffffcccccccc 0xffccff00ffccff00 0xcc88cc00cc88cc00 0xffff0000f0f0 0xddddffff88888888 0xf5f5ffff00000000 0x8888cccc88888888 0) (f8 0xff000000ff000000 0xfffffffffafa0000 0xffffcccc00000000 0x4444444444444444 0xfffffffffcfcfcfc 0xff55ffffff55ffff 0xcc888888cc888888 0) (f8 0xaaaa0000aaaa 0xff00ff00000000 0xa0a00000a0a00000 0xeaea0000eaea0000 0xffff1111ffff 0xffffff00cccccc00 0xccff00ffccff00ff 0) (f8 0xcc00cc00cc00cc00 0xc8c8c8c8c8c8c8c8 0xcccccccccccc0000 0xfafa0000aaaa0000 0x505ffff5555ffff 0x88885555ffff 0xffaaaaaaffaaaaaa 0)) (N (f8 0xff000000ff00 0xffff8080ffff8080 0xff00ff00f000f000 0xffffcccccccccccc 0xffff0000eeee0000 0x5555555500000000 0xff003333ff00 0xffffaaaaffff0000) (f8 0xffffff00ffffff00 0xffaaff00aaaa0000 0xaaaa2222aaaa2222 0x8888cccc8888cccc 0xffffffff33333333 0x7777ffff22220000 0xfffff000fffff 0) (f8 0xffff00000000 0xcccccccc88888888 0x77ff77ff77ff77ff 0xf8f8f8f8f8f8f8f8 0x7700ff7777ffff 0xaaaaffffaaaaaaaa 0x3300ff00ff00ff00 0) (f8 0xfafafafafafafafa 0x7777777700000000 0x505ffff00000000 0xcccccccc 0x8888ffff88888888 0xdd00ff00dd00ff00 0x33ffffff33ffffff 0) (f8 0x5500ff005500ff00 0xffff3333ffff 0xccccccccffffffff 0xffff0505ffff 0xff00000000000000 0xf5f5fffff5f5ffff 0x88aa0000aaaa0000 0) (f8 0xffffccccffffcccc 0xf0f00000f0f0 0xffffffff0000ffff 0x7070f0f07070f0f0 0x77ff000077ff 0xff880000ff880000 0xcccc000000000000 0) (f8 0xffffffffffff 0x1111ffff1111ffff 0xaa000000aa000000 0xeaeaeaeaeaeaeaea 0x3300ffffffffff 0xffffff00ffccff00 0xdddd8888dddd8888 0) (f8 0xeeee0000eeee0000 0xcccccccc88880000 0xfaf0f0f0faf0f0f0 0xfafafafaaaaaaaaa 0x555ffff0555ffff 0xcc0000000000 0xfff00000fff00000 0)) (N (f8 0xfafaf0f0fafaf0f0 0xaaaaaaaaaaaa0000 0xff88ff00ff88ff00 0xffffffffa0a00000 0xffff0000f0f00000 0x55555555ffffffff 0xff003333ff33 0xffffccff00000000) (f8 0x5555555555555555 0xffffffff88880000 0xffaaff0000000000 0x88ff88ffffffffff 0xffffffff55555555 0x88888888cccccccc 0x33ffff3333ffff 0) (f8 0x3333333333333333 0xccccffffccccffff 0x80ff80ffffffffff 0xff00ffffff00ffff 0x303ffff0303ffff 0xaaffaaffaaffaaff 0x3333333322222222 0) (f8 0xff0000000000 0x88888888ffffffff 0xa0a0a0a0a0a0a0a 0x777700007777 0x88ff00ffffffffff 0xddddffff00000000 0x5555aaaa5555aaaa 0) (f8 0xdddddddddddddddd 0x7777000077770000 0xdddd5555dddd5555 0xffff0f0fffff 0xff88ff0088880000 0xfafafffffafaffff 0xaaa0aaa0aaa0aaa0 0) (f8 0xfffff0f0fafaf0f0 0xff00ff55ffffff 0xffffffffcccc0000 0x7700ff0000000000 0x88880000ffff 0xff88ff0000000000 0xcccc00ffccccffff 0) (f8 0x505ffff0505ffff 0xc8c8c0c0c8c8c0c0 0xaa00ff00aa00ff00 0xeeee0000aaaa0000 0x7700ffffffffff 0xffffffff5555ffff 0xeeeeffffeeeeffff 0) (f8 0xaaaaffffaaaaffff 0xf000f000f000f000 0xfafaf0f0f0f0f0f0 0xfcfc0000fcfc0000 0x1111111111111111 0xcccccccccccc 0xffff0000fcfc0000 0)) (N (f8 0xffffffffaaaa0000 0xffff0000cccc0000 0xfff0ff00fff0ff00 0xffffffffaa000000 0xffff0000ffffffff 0x5555ffff5050f0f0 0xff00ffffff00 0xffffccffffffffff) (f8 0xffffffff 0x5555ffff 0xffff0000aaaa 0xa8a8a8a8a8a8a8a8 0xfffffffffafafafa 0x88cc88cc88cc88cc 0xff00ff00ff77ff 0) (f8 0xf0f0f0f0f0f0f0f 0xeeeecccceeeecccc 0x88aa88aaaaaaaaaa 0xff80ff80ff80ff80 0x1100ff001100ff00 0xafaf0f0fafaf0f0f 0x333377ff333377ff 0) (f8 0xfafa0000fafa0000 0xf8f8f0f0f8f8f0f0 0x33333333ffffffff 0xaa000000aa00 0xaa00aa0000000000 0xeeaa0000eeaa0000 0x5555ffff4444cccc 0) (f8 0xffff000000000000 0x8888888888880000 0xf0f0fffff0f0ffff 0x33ffff0033ffff 0xffeeff00ffeeff00 0xfefe0000fefe0000 0xaaaa88aaaaaaaaaa 0) (f8 0x8080808080808080 0x5500ff0000000000 0xaaaaaaaa 0x77ff77ffffffffff 0xcc000000cc00 0xffcc0000cccc0000 0xcccc8080cccc8080 0) (f8 0xaaaaaa00aaaaaa00 0xeeeeaaaaeeeeaaaa 0xaaaa000000000000 0xeeeeeeeeaaaaaaaa 0x77ffff0077ffff 0xffffffffaaaaffff 0xf0f0c0f0f0f0f0f0 0) (f8 0xff00ff00aa000000 0xffaaffaaffaaffaa 0xffa0ff00ffa0ff00 0xff00ff000000ff00 0x1111ffff5555ffff 0xccccffffffff 0xffff0000ff000000 0)))
def p8u4d0:=d2 E 12 1 9 (L 0x1fc)
def p8u4d1:=d2 E 11 10 14 (q [0x17f,0x3ec83ec7fb1ded5,0xbbc76efeb7fedff3])
def p8u4d2:=d2 E 10 50 24 (N (q [0x4feb3c20fa3c07,0xfa3c077a3c15ba3c,0x31da3c2fea9c1fe3,0x3c20f23c07f23c07,0x723c15b23c31d23c,0x2fe2001ffa0001fa]) (q [0x28073a0831db0431,0xcb6020da6007da60,0x75a60159a082feb,0x87eb5c20ea5c07,0xea5c076a5c15aa5c,0x31ca081ff3041fe3]) (q [0x25eb0820fb0420,0xeb08077b000dbb04,0x7eb0c20fa0c0d3b,0x4076b0c207a0007,0xfa0815bb0045bb04,0x15ab2820ba2807ba]) (L 0xbfb0803e4) Z Z Z Z)
def p8u4d3:=d2 E 9 98 33 (N (q [0xa,0xff91e03034ca707,0x80ec4283c0772004,0x40fd94e0f0568a70,0x78638400481fe23c,0x2e0ad0800207fc80,0x83fc400004fea0,0x1e03fc8000017e8,0x7d4000007f9]) (q [0x4e,0x3b5000501de8207,0x82b64083c15a2004,0xe0ad51e0a01ee420,0x7863a4083c31c200,0x4e18e5040f0bf880,0x4bd4785c15a90,0x1e43f14e0f08388,0x781b65383c07e2]) (q [0x82e,0xad500220bea8021,0x82b54105c31ca008,0x618e5000021fa801,0x383fc4103c20f204,0x1e10710027083a82,0x780ee4083c07e20,0x4e03f5000002fe8,0xf01841f2083c0762]) (q [0x830,0x3ad00180366810c,0xf94c00c0d1a043,0x3a504180566801,0x1063340860158a00,0xa17f50417083a80,0x21841d4105c076a0,0x2e06d5004301fa9,0x70181a54010c076a]) (q [0x6dd04010568c009,0x2b54102820ba004,0x4105d020a082a820,0x500e740088073a04,0x1403d5020a01ca80,0x500f72001431da0,0x80218e180120c728,0x20c041b4086020ca]) (q [0xa,0x107d04010838c009,0x41d4000c0d3a000,0x22dd040101d8c00,0x900fd4100c207a00,0xc105d0203083a80,0x900ed41818203a0,0x4061035000201de8,0x80fd4001415ba]) (L 0x817c6000825e3) Z)
def p8u4d4:=d2 E 8 39 38 (N (q [0x41e0a01e,0x841382807a900005,0x56e40000825e281,0xe17056840004815a,0x901e43056841103c,0x2fa10240f0568400,0x83c07e10002701fa,0x4000000bf9000020,0xf88000080779000,0x36e40000407e9]) (q [0x412056,0x880282820b98020a,0x828a00828072202,0x40a01ea401028073,0x90002201ce400828,0x7a9002050c70801,0x4831c2802180830,0xa008600742802180,0x5608000040be241e,0x308384008140762]) (q [0x480be2002050838,0x80104820e2004120,0x1d8a0080c2062004,0x101d880081415a2]) Z Z Z Z Z)
def p8u4d5:=d2 E 7 8 38 (q [0x24050568502,0x82820a18240a01c8,0x6008280721002050,0x56840104815a1000,0x102f84010040761])
def p9u3d0:=d2 E 12 1 9 (L 0x1fb)
def p9u3d1:=d2 E 11 28 15 (N (q [0x7bf60fec1f5e,0x5fb43f483e83fd07,0x7a2bf456e98fd31d,0xa5ff4bfa8ffd1ff2]) (q [0xa3f626edcfdcb,0xfbb3f6d7eedfd9db,0xb2ff617ef1fde7fb]) Z Z Z Z Z Z)
def p9u3d2:=d2 E 10 236 27 (N (N (q [0x1403fe40407e,0xc8380ff90941ff20,0x7d1be50f07fc85a0,0xff90381fb20583fe,0x40f45fc8f20ff903,0xe89f27d03fe40f76,0xfc84e0ff909c1fe2]) (q [0xf00ff40101f,0xe80203f50c807fa0,0xaff4001afe87e0,0x3fd0007ffa01843f,0x20401ce83803bd09,0x4077a1600ef41a01,0xde80616bd0cc077a]) Z Z Z Z Z Z) (N (q [0x22ff47907f,0xe80079fd0cc1ff20,0x513f41e07fc800f,0xafd0041ff20083fd,0x40107f88640ff900,0x1dbfa0009ff42707,0xfa80027f503c07f9]) (q [0x1400ef40401e,0xe83803fd09407fa0,0xd00ff4000b7e85a0,0x3bd03807ba0700e7,0x40b01de80403fd00,0x8077a1880ef40003,0x7e80606dd0000dba]) Z Z Z Z Z Z) (N (q [0x4485fd4330bf,0xa83c17f505c87ea0,0x10fd4a40bfa8080,0xfdd0b01ff20d03fe,0x400a37e8010ffd03,0x81fba0583ff40207,0xfe8040ff90c41ff2]) (q [0x16841f40e082,0xe816107d00820fa1,0x8841f508083e8661,0x7d1b020ba0f041f,0x401083e80210750c,0x820fa08379f4a608,0x3e820b07d54c20fa]) Z Z Z Z Z Z) (N (q [0x227f4010bf,0xa86417f500087fa0,0x293f41701fe4501,0x7f50102faa1605fd,0x41a0bfa82eccf543,0x82fea1685fd40e0b,0xea80417f50c42fea]) (q [0x14041f404082,0xe838107d09420fa1,0x6041f41a083e8161,0xfd00821fa00423f,0x400366e80210fd00,0x421ea0037bf40053,0x7e800b0fd002a7fa]) Z Z Z Z Z Z) (N (q [0x5863b4020c7,0x686218ed0cc31da0,0x863b4010c728641,0x8ed0613fda1405ff,0x4040bee83817f509,0x42fea00333f40087,0x7e81617f50082ffa]) (q [0x2007760b00f,0xac0401f980025fa0,0x2007561a00f8c1c0,0x1d580803eb01007c,0x601067ac2601f587,0x803e30084bd40009,0x7a8003efd8027ffa]) Z Z Z Z Z Z) (N (q [0xab82b740a086,0xe41403dc80831fa0,0xf063b4010c7a8009,0xffd06007f914063b,0x4040c6683818ed09,0x431da16063b41a0c,0x7685a18ed038319a]) (q [0xe02fd6000a7,0xe80802dd82004fb0,0x21f60e016ec320,0x2dd81c05db0001fb,0x60202fe80005fd00,0x73eb005eff400a5,0x7e80020fd801d5fa]) Z Z Z Z Z Z) (N (q [0x500ff228056,0xe8380add09415ba1,0x602b741a056e8007,0x5dd02c15ba0102b7,0x431056e8440add00,0x45ba0f02b740105,0x6e8020ad50c815ba]) (q [0xdbf40004ee800a,0xfd00091fb00447f,0x400a3fe8000dfd80,0x1b7b00377f40026,0x7e80074dd01017bb]) Z Z Z Z Z Z) (q [0x181af403034,0xe83c03bd004077a0,0x80ed43201de8062,0xbbd00c6b7a1f80ef,0x40001fe45a0add00,0x815fa0008bf43305,0x6e8020af5002affa]))
def p9u3d3:=d2 E 9 473 35 (N (N (q [0x283ff2000,0x501fe4000005fc80,0x3c13b1002403fe4,0x80b07ec870160ff,0x10029c1ff2007983,0xfc4000f1afc401aa,0xff91382c1fe2041,0x383f441c2707e889,0xdaa0ff13c89c1fe2]) (q [0x40086334160,0x10c728080218e902,0x4318a1a0086384,0x1c010c628080218e,0x50100431c2010606,0x39426010c728007c,0x18ed008613fc2000,0xb8dbf2001704ee40,0x9017f50202c2faa]) (q [0x187e74440,0x3034e41002039d02,0x4072a1a0080ec4,0x203034a8780203b,0x10080c776a5c0080,0xed4080315ce80406,0x2bb5000186b3a010,0x18d6d47e0101d880,0x803dc8007007f9]) (q [0xd04bc4001,0x22f7a8001c12d500,0x825ea000104bc4,0x1233fa8015612f,0x50007825e2000910,0xfc400003b7e80090,0x107d0003420fa000,0x6840f4080b082e87,0x1610750005021f9]) Z Z Z Z) (N (q [0xe0780f72040,0xf01de4011603fcbc,0x83c0779003c80ef2,0x1e03036e4001e06d,0xc803e807f9010780,0xfe2020f01fa4041e,0x3f0803b407f9001,0x380ff24e0f01fa40,0x4e03f48003c6bf9]) (q [0x20c00ef2001,0x8036e4043003f480,0x27c07f90024063b4,0xd0c768001a18a,0xd0202c319a1c0586,0x39408020c6682004,0x186d0002030da0e0,0x10633432020c6680,0x2b002ed000e431ca]) (q [0x2801840f2340,0x3083e42c0610bc81,0xc2179000304372,0x6c01ee4040610f,0xc8080c21e90001b7,0xbf200a601fe40006,0xb0fc800006df9000,0x480e72010801de47,0x6069d1280c0d3a]) (q [0x200817c4000,0x102f8810020cd580,0x423ea130200756,0x16ffa8004001f,0x180005d5e2040084,0xb5400012f7a80802,0x12f10003025ea000,0x984bd4000133fa80,0x15601f50001025aa]) Z Z Z Z) (N (q [0x1383fc4003,0xe07fc80004edf900,0x1abfa001382fd4,0x4e0207f8800f227f,0x5000041fe2000209,0xf54000e13ea8004e,0xd5f50009c05ea001,0x3807c4000000fa81,0x1e03dc8043c07f9]) (q [0x20500e72002,0x201ee48814039c80,0x8807391e0500f72,0x20a01ee4041403d,0x49902807b93f0500,0xf7200033a6e4000a,0x18fc8008031da020,0x863c43c010c7080,0x2418f4800053fe2]) (q [0x10600ed4260,0x101da8040606d500,0x40daa1e0080fc4,0x11dfa800b801f,0x50084807e9001f00,0xef4013f01fe40008,0x2bdd0000457ea000,0x8d7d4000201de8f,0xc0203f1000fc03e2]) (q [0x17bf4000,0xb097a8000412f900,0x413aa0006807c6,0xd00d8c0002ddf,0x100004e9aa000081,0x7d4080200e8c2004,0x1718002002e30e0,0x100746320200e8c1,0xc0401e18001c03c3]) Z Z Z Z) (N (q [0x103fe4000,0x17e800400ff902,0x41fb20b0083fc4,0x40107f8800f201f,0x5000004fea040083,0xf44010f00f883802,0xfd1008301fe2130,0x83fc4000145f89e,0x4020ff1003e803e2]) (q [0x902b52003,0xe056e802a00ad505,0x82821b9020504372,0x22086e402100ad,0xc8082821b9010504,0x352000004ee47014,0x3dc9282807b91a0,0x500f72007501ee40,0x1416dc8102807b9]) (q [0x7f74000,0x2036e80004069d00,0x80077a007500ff2,0x80101ee82c0203b,0x5010040772000900,0xff2080101ea86802,0x3f10700407aa0e0,0x80e54040101f880,0x80203b5010040762]) (q [0x10a7b4000,0x402ee8000a1d7d00,0x380bba000289b74,0x514f68000405f,0xc8000285ea00000d,0xff40000ae7a80002,0x9dd0202c03ab000,0x853d4080200ecc0,0x205f90001025ba]) Z Z Z Z) (N (q [0xa40105fc4000,0xf04ee4001a0ff900,0x341f72040583f74,0x53fe8001e14f,0xc820081fb2080103,0xde4000807bc83804,0xfd90c8081fb2070,0x103fa4000707f480,0x720ff100001e7ea]) (q [0x1100a74002,0x2036e4000006dc80,0x8015ba0b0082b54,0x401056c800240ad,0xc8d00415a200009d,0x7540401056a80802,0xad10083015aa130,0x82b54002200ea87,0x8020ad10084815a9]) (q [0x40580e74380,0xb01da80010037d07,0x8073a000380fb4,0x80201ce82004033,0xd00020067a190100,0xe740e0201d68000e,0x3ad010140779001,0xc80ed40403034e80,0x3806dd000940dba]) (q [0x205374001,0xc0a7a8000063dd00,0xa7fa000102774,0x2283e80000507,0xd00008e9ba000126,0xf74000275f680000,0xebed000200afa000,0x1075f4001902ee80,0x426dd0001c0bda]) Z Z Z Z) (N (q [0xe0105f54320,0x20bea81c0417e500,0x1c2fca00b905fd5,0x12040bea8011c17f,0x50005c57e900a505,0xfd200200bfa80001,0x95f50022487ea000,0x210f54000e21ea80,0x443f50070c87ea]) (q [0x6d774001,0x4056e420040a5d00,0x2014ba00011d774,0xe0205668000e0ac,0xd0028c05ba020282,0xb720005056e40072,0xad5000280db9000,0x4277400220e6e80,0x4a22dd0008805ba]) (q [0x1300841d4d80,0x1082a8780210712f,0x80420ea001f041f5,0x4c0b083a80420b07,0x10053c20ea000480,0xf7200a001fe40090,0x3bd0000e23f9000,0x680ef400036efe40,0x6dd0000c0d3a]) (q [0xa3ba000008,0x7740000337e80000,0x1bfd00034377a000,0x6ef40000ad7a80,0x1609dd0002d41ea]) Z Z Z Z) (N (q [0x6600ff2010,0xe01fe4002e16fc81,0x5c0779000b81b72,0x21701fa4008603f,0xc8029007f9000005,0x3f2001704ea4001a,0x17f5000342f6a000,0x65fd408020bea82,0x41775000202eea]) (q [0x902bd2000,0xa87a8b414039c81,0x280779001100ef2,0x20a01fa400004cf,0xc8000383ba00050d,0xb7200a0056e40090,0xadd0051c15b9000,0x682b74000d054e80,0xaadd0e02c15aa]) (q [0x53fd41c0,0x2082e86404105d03,0x80820da0003841b4,0x152013e80072107,0x53600820ba001004,0x1f41601083a80802,0x10790017c20fa0e0,0x841540401083a80,0x80210710083020ea]) Z Z Z Z Z) (N (q [0x5b33d4080,0x20bee8000a17fc80,0x2e5fa004481374,0x477e8100217d,0x5010042fe2004480,0x7d4003e0bfa80000,0x43f50002c87ea000,0x90fc400a4017c81,0x2e03dc8e05c07e9]) (q [0x1280ff2001,0xa01fe4000016fc80,0x3807b9000100ff2,0x201de4000606d,0xc8007807f9000080,0xff2000101fa40064,0x3fc800fc07f9000,0x8b740005057e40,0x6fc8100415e2]) (q [0x40104174000,0x5087e400d802dd02,0x420ba0b00843d4,0x401087c800005ff,0xd0200420aa1a0084,0x1c40401087880418,0x10f50980421ea003,0x600754005f00fa80,0x14c0bf50000561e2]) Z Z Z Z Z))
def p9u3d4:=d2 E 8 438 43 (N (N (q [0x281b720,0x20501f84000008,0x5dc80000143af90,0x701772000005,0x136e400000a29ec8,0x40bf1000000,0x817d200000102f84,0x420fd8800583,0xc13b100045383f64,0xf29fc4009c1,0xe09d0801383c6be1]) (q [0x1027720,0x10ee4000002,0x9dc800000413a90,0xd0500e720000aa,0x1ce4002014035c8,0x38280799100205,0xc7200100a018e4,0x8ea039c870102,0x8071900070500e32,0x1460201ce400880,0x4039c80110700739]) (q [0x340101841c20,0x8020308584083006,0x10b4803600407a90,0x5f0080fd2000006,0x6f6e400014c06dc8,0x80d61e1000010,0x80e7200020901ce4,0x4120394840080,0xc772a085c0080e54,0x26701da400240,0x62b9c840080c572a]) (q [0x400847540,0x129f88004c02,0x9d50002005bfaa0,0x8dfc4000212,0x4ea400021601f50,0x40100425a2000200,0x97bc400021202f84,0x101812d5000003,0xbdea00130204b54,0x80133ea802ac0,0x801d5000004813a9]) Z Z Z Z) (N (q [0x1c010780f420,0x28b01f84083c06,0x6d0800083c0da10,0x791380ed200020f,0x1f8400104e03d48,0x709c07a9002701,0xed2004e03036a4,0x4e06d4800000,0x407e90001078d7c2,0x2fe400040,0xa0ff0800009c0be9]) (q [0x123382b520,0x15612056a4000044,0x12d4800f04815a10,0x122182b42000076,0x56e40003420ad48,0x42420b9160105,0x435208020a086c4,0xbe0adc820082,0x821a1020c0504352,0x4c020a086a4017c0,0x20ad4800002c13b9]) (q [0x42e007541,0x21201ea40004bc,0x3f4820084807610,0x130900ed2000012,0x1dfa400000211f48,0xedf9000004,0x8af7200080115ea8,0x242bf4800100,0x40762000d01840f2,0xd80201ce458040,0x610b4820080c2171]) (q [0x200a6f440,0x40175f08000002,0xebe100040040ae20,0x200875c4003201,0x2e8800080226d10,0x38040bc2000200,0x8a78400080102e88,0x40a1d71000700,0x40ba200010289b44,0x20514f0800080,0x205f0800083013aa]) Z Z Z Z) (N (q [0x10883fc24,0xc080107e88000001,0x19fc800009c29e90,0x1382752000027,0x8cfa40001aa01f10,0x803e2000079,0x80fd200000201de4,0xf2069c840083,0xc07b104010780ec2,0xf20101da400004,0xe03f4840083c07a1]) (q [0x10282b420,0x211056a4000414,0xdfd4801100803a20,0x220100644000001,0x36a40080020ad10,0x97815a9040109,0x2b42001812056a4,0x4c240ad4800d04,0x815a100122f02b52,0x123aea400082,0x40ad4800104815a1]) (q [0x70080f841,0x40101c88400802,0x331000400406623,0x2020080e441c0401,0x1d08001c0203a10,0x2008140761080106,0xe544c080101ca8,0x1004060691000100,0x40da200020081a44,0x400101d880005d,0x403f0800200477aa]) (q [0xc817720,0x702f64002c02,0x9d5000200429aa0,0x20082764000801,0x2ec800002409dc8,0x202c25aa000401,0x4b640000010df88,0x34021bb1000000,0x4376200020082744,0x4012838800000,0x250710001004e9a2]) Z Z Z Z) (N (q [0x890b827520,0x88e0bea8000238,0x17f4800205c57a90,0x2182752000043,0xc0fa4002c1e09dc8,0x114fba000407,0x8537200040f04ec4,0x41e09d8840580,0x41fa2000107853c2,0x20f04e8420041,0x80fd1000029c03e2]) (q [0x10a02b520,0x205056c40000bc,0xadc800584815a90,0x20902b62001a01,0x56880034020a910,0x2a803aa000102,0x82b5220040105288,0x20020a51000100,0x4eba20e020082b04,0xe0105608028c0,0x401d1020081415a1]) (q [0x4019740,0x703668002004,0x61d00038080d1a0,0x20281a7200015c,0x1fa400000037fc8,0x82407b9080b00,0x80e5410040101cc8,0x102403dc800082,0x407a9000d0080ec4,0x2036ef8400200,0x203710e010040722]) (q [0x1a1bbc800005,0x13b900000214f74,0x504ee400000,0xa74dc80000200af9]) Z Z Z Z) (N (q [0x8020b80e720,0x3817036a4000198,0x6dc80004380db90,0xb87f72100217,0x1ea410042e03b08,0x90c07e100a401,0xee20000040a6e4,0x3814f4800000,0xc7b9000000853d2,0x210bea400082,0xe09d4800005f01e9]) (q [0x627720,0x22506e4000001,0xc2dd000002044ba0,0x1101f34000022,0x2ee4002044021d0,0x1101c051a002201,0x167200002202ce4,0x3806dc800009,0x40db900000007f72,0x2036e400000,0x4069c80000dc15b9]) (q [0x19bf20,0x15a01fa4000000,0x1bfc800582407390,0x1941f2000409,0x1ce4000806503c8,0x126c073900020e,0x80cf200042601ce4,0x1c0a03ac80010a,0x4075900080181874,0xe030346800014,0x6dc800001a23b9]) Z Z Z Z Z) (N (q [0x320200863040,0x2b00200f08200418,0x18c51302004318a0,0x1085f72001617,0x4ea400082e09dc8,0x20142fb9000044,0x82772000004476e8,0x42e09d4840100,0x42fa200010285fc2,0x1120400ea800011,0xc01f100002900bf1]) (q [0xb5002b520,0x3814056a4000814,0x505c8000028a0b90,0x5500a74000002,0x136e400200a0a5c8,0x107414b9000702,0x82b3200042905664,0x14605dc800287,0x414b90000029d772,0xa290566400000,0xa9bdc800050815a9]) (q [0x6c01007440,0x45f00f880000be,0xcf5000000519ca0,0x53053d2000002,0xebe470080210511,0x90100420a20e0200,0x84184000e0108308,0x5480401716c0100,0x420a2002000841c4,0x8be0108388017c1,0x810750000a3020ca]) Z Z Z Z Z) (N (q [0x1100e720,0x2033a6a400040a,0x18f0801000431c20,0x209063c2000012,0x4ff8410043003b08,0xa7c07e1080b00,0x863141004010c648,0x340218e1000680,0x4314208020086304,0x2004010c30800200,0x218610e010043182]) (q [0x20080fc20,0x40101da4000802,0x3b0800080c0da90,0x1e0080fc200003e,0x1de400fc0203f08,0x81415e1000209,0x2bc208020a01d84,0x6dc800000,0xa3b900000519b72,0xa0dee400341,0x41b9c800000225b9]) (q [0x1004bc40,0x1b083e4003436,0x103c800201420b90,0x3601772101601,0x82a800042810f48,0x40100420b2000102,0x843e2001a0108388,0x34021031040100,0x420a2000102843c2,0x10020c082a800042,0x210f4930200420aa]) Z Z Z Z Z) (N (q [0x251100e720,0x400a01ce4100414,0x3989a0082807a10,0x13a80f5208020a,0x1e8410041403948,0x2008280721260105,0xe5200440101ea4,0x880203949e0082,0x807a1003e0500e72,0x40a01ce5f8041,0x403d0800100ce939]) (q [0x680ef20,0x801be4003804,0x39c800001c07d90,0x40100e72001002,0x19e4006404039c8,0x38080759000003,0x80eb2000403034e4,0x4003bc800200,0x407b900020080ee2,0x80101ea400680,0x203f0800700407a9]) (q [0x684bc40,0xd09588000216,0x12f50000048e9a90,0x40104b44001002,0x938800001012710,0x1048bde2000e01,0x4b4400320209688,0x1c0412e1000001,0xc25c200040919f54,0x5e33fa802ac0,0x812d5000023825e2]) Z Z Z Z Z))
def p9u3d5:=d2 E 7 203 49 (N (N (q [0x20,0x41e14d08004180f,0x4e84008010883f4,0x20130083c13a1000,0x319f08000040,0x101d840000000817,0xc2000008140da100,0x100205d8800008,0x102e84000010287,0x5c2000070040ba10,0x40a26d080000,0x20514f04000a7078,0x27620000203ca7b1]) (q [0x1c0206c100200401,0x308800e020081a0,0x4002008140d21000,0x237f08000020,0x91dea40005c00827,0x520010902407a800,0x42c0203b4a00802,0x1201c84004012f00,0xec20130204807290,0x10243bd480000,0x80108ea400001048,0xaf520000204857a9]) Z Z Z Z Z Z) (N (q [0x110,0x80203908080020a,0x1c84004010500e4,0x20020080ce921000,0x142e09dc0000008,0xe04ee4004010b827,0x42004008142fa100,0x2240209d4a00802,0x1701c84000040085,0x3520004705c13a90,0x123817d480000,0xa704ee40000f0a0,0x277000b0083c13a1]) (q [0x10,0x412039880002409,0x1ee0000000086fc,0x20000080ca0e1001,0x41203908008020,0x328184004014d80e,0x4200200874066100,0x10044c0390801c02,0x501d04004011480,0xe820010602407290,0x980412039480200,0x2030308800e01018,0x1a04000040040ca2]) Z Z Z Z Z Z) (N (q [0x80209d880000401,0x4e8400001060275,0x20000980413a9000,0x2044031c8000440,0x701c6401a010500e,0x4200055004072900,0x4004140350801c02,0xa01e06004010500,0xc420080082806210,0x1004ea0390b8080,0x20a01c0400e01050,0xe020a3010040721]) (q [0x2,0xac2409d480100205,0x82c4000010d841c,0x200d0086c2061002,0x40a10508010021,0x1082a40006c00817,0x420002f8040be100,0xbe11f4800004,0x146708000020087,0x5c200200a3020c20,0xc505c80000,0x406280e400007028,0x1a3200b008240729]) Z Z Z Z Z Z) (N (q [0x20240a508008245e,0x568400002091d74,0x2007010481581000,0x1c240ac08001460,0x2096840005e3382b,0x520004704815a100,0x880412d0800044,0x209484000200902,0xb420010882821a80,0x117c020ad08000b,0xe0c056a400001460,0x2b120000580413a9]) (q [0x42209d480000209,0x6fea400401090274,0x20000042803e2002,0x42405d08000025,0xe02f840000c09027,0x520000984813a900,0x4ce09d4800156,0x104ea400000094b,0xfd20000104813a10,0x21412f100000,0x4123a68400002092,0x6f420000919c13a9]) Z Z Z Z Z Z) (N (q [0x880e01c100004401,0x2e8401022010044,0x4022038080302011,0x80205908000440,0x102c84000020081b,0x42000010040d2100,0x46e0ad0800802,0x5e056840000c2f02,0xb520000684815a10,0x34240a9080021,0x612056a400000550,0x4b520080104814a1]) (q [0x5,0x304ee4000010a027,0x520000081413b100,0x2c2409d4800004,0x1204ec40000d0086,0xec20000081413a10,0x40a74d080001,0x102b8400019008,0x1742000038040bc1]) Z Z Z Z Z Z) (q [0x4141bd08034020a,0xdc840000000c4b5,0x200200828a0a1000,0x41450508000040,0x1136840100102829,0x420020087414a100,0x38040a0ac0800802,0x2905604000a30081,0x7420010287414a10,0x40a75d080040,0xa29056040000102a,0x6f420000408802a2]) (q [0xc8,0x8020390801c0401,0x1d04000070080e8,0x20020080c0d21000,0x800203b08000000,0x2894e40000055016,0x72000000030fb900,0x44505c800044,0x2280e4000081101,0x4720001101c0b190,0x10065c80000,0x70366400008010,0x1872000038080d19]) (q [0x68,0x406103081b00401,0x1c840045f0080ec,0x200000a3007c9000,0x824063b948170020,0x901ca4008013380e,0x520010480c572900,0x1c06068c801004,0x101cc40000d0080,0xec20000400406e10,0x700802039080000,0xe0101f0400802008,0xe42008010040661]))
def p9u3d6:=d2 E 6 33 42 (N (q [0xe0103,0x6048010040c211c0,0x4010340400902a5f,0xa802141205684004,0x8824a1004407096,0x48110082421880e,0x20940402f84415a,0x808028c056040008,0x4413a82044010188,0x6203804070102381,0x704ea000794c13b0]) (q [0x28c02,0xf04000818a0a1080,0x206280847008140d,0x102140101d85309,0x2407280024091de,0xa000902457a80802,0x8c01d04133824072,0x81c0203034040110,0x4a0a18804012808,0x48110040a21880e0,0x102c040040040ca1]) (L 0x4afbe1) Z Z Z Z Z)
def p10u2d0:=d2 E 12 1 9 (L 0x1fa)
def p10u2d1:=d2 E 11 34 17 (N (q [0x2fd,0x18fe9fff505fa3df,0xd40fe8cff501fa24,0xfd2d7e90bf43dfa0,0x1fd00fa8cbf407f9]) (q [0x4fd,0x26ea13f4b3fa15f,0xd0e7e897f459fa1a,0xfd16fe83bf41dba7,0x3fd20fe82ff45dfa]) (L 0xa3f455fa) Z Z Z Z Z)
def p10u2d2:=d2 E 10 334 26 (N (N (q [0x3036e40,0xdb9d701fe49007,0xf95a01fe50807f91,0xe01fe40cddf9a801,0xfe40407f90101fa4,0xc807f90315fe55c0,0x7f9031afe4fc07f9]) (q [0x86fe89,0x5fa007b7e8a0b5,0xfa042d6e8025bfa0,0x7ffe96805fa0068,0x7e80885fa02217c8,0x2e7fa040f6e8022,0x1fa0e0f6e87841fa]) (q [0x2516fe80,0x37bfa2d267e40099,0xf900397a80071fa0,0x1c7c80093ba0e14,0x6e83839ba25076e8,0x3859ba1a076e838e,0x5aa0e1c6e83871b2]) Z Z Z Z Z) (N (q [0x7301fe50,0x407f94101de42c07,0xf92e01fe40807f90,0x201de4c407f97f01,0xfe60807f93d01fe6,0x407f93301fe6000,0x7f903037e4000df9]) (q [0x81017e80,0x1a3fa0419ee80241,0xfa0e19ee80867fa0,0x219fc80389fa0030,0xfe800c37a80017e8,0x177ea28127e8104,0x9ba15127682c49ea]) (q [0x1a06fe86,0x81b7a0006fe8001b,0x7a1a22ee8008bba1,0xa2b7a800adfa002b,0x7a8a834fa1a026e8,0x6859f21a163e8105,0xbba00937e8b439fa]) Z Z Z Z Z) (N (q [0x2a01fe41,0x7f90401ee61007,0xf95901fe45407f91,0xc01fe49407f92c01,0xfe46807f9030b7e4,0x2df9ae01fe4b40,0x7f90e01fe43807b9]) (q [0xe18ee8c,0x405fa31017c8c405,0x7a7f017e801f9fa0,0xdf7ea0805fa00d3,0xfe8a07bfa041eee8,0x2c7bea00d67e8f40,0x5fa00b0fe80209fa]) (q [0x15022e8a,0x39fa040e6e802e9,0xfa007c7e89491fa0,0x247e894d7ba0035,0xee80173fa25147e8,0x9409ba250e7a8943,0x8fa04166e8038dfa]) Z Z Z Z Z) (N (q [0x4200fa87,0x803ea1e00f880461,0xead600fa81065ba0,0xbd7e83865ba321f,0x7e8007dfa3205fe8,0xc805fa00b4fe8c80,0x3f23200fa8a007f9]) (q [0x25afe81,0xc05fa0003fe81c05,0xda0003f680819fa5,0x8017e800b1fa0202,0xfe4000bf900e2fe8,0xc409ba00ddfe8c47,0x3ea001cfe80073ea]) (q [0x4fe4a,0x9ba04936e80075,0xba0434eeb6809ba0,0x4906e99009ba0404,0xee40013b900e07e8,0x353fa007f7e8020,0xffa00436e801a5fa]) Z Z Z Z Z) (N (q [0x2d00fa83,0x803ea0e00ea9cc03,0xea4100fa80803ea0,0x200f88c403ea0106,0x7a84c03ea7f00faa,0x803ea3300faa000,0x3ea0126fab6403ea]) (q [0x8017e80,0x11fa08013e80010,0xfa2d017e8b4057a0,0xe017e83805ba7301,0x7e90405fa0b017e8,0xb805fa025b7e8640,0x5fa19016e80033ba]) (q [0x7a146e800f5,0xba621476800c5dac,0x6147e8018dfa0056,0x7e8a06df9001b7e4,0xbbba005efa8008,0xffa0023fc800c9fa]) Z Z Z Z Z) (N (q [0x26fe89,0x3ea5a00fa87803,0xf22800fa8a803ea0,0x400fa81003aa8400,0xfa96403ea1500fa8,0xb003ea1a00fa8680,0x3e2011e7a92803ea]) (q [0x11fc8b,0x817ea28017e8a005,0x7a2a017e81005fa0,0x4016ea1005fa5901,0x7e85405fa1c017e8,0x9405fa2c017e8b00,0x5f21a017e80971fa]) Z Z Z Z Z Z) (N (q [0x1e7e92,0x803fa00257e83803,0xba4100fe82c03fa0,0xb00fa8b803ea0200,0xfe80803f201067e8,0x19fa1300fe8002,0x7fa3d00faa0403ea]) (q [0xd77eab,0xc17fa0057fe82c59,0xfa1a05fe83817ba6,0x505ee800cbba7805,0xfe800f1fa0b0a7e4,0x29f90056fe8b85,0x1fa2e026e80047fa]) Z Z Z Z Z Z) (N (q [0x107e90,0x43dda1e05fe87805,0xfa1e3efa800fbea1,0xe21768a003fa2a00,0xfe81003fa0400ee9,0x6403fa1500fe8700,0x3ea2500fa86803f2]) (q [0x41be83,0x8e7ba00446e80153,0xfa005e7a80069fa0,0x1a7c8a017fa2a05,0xfe81017fa0405ee9,0x6417fa1505fe8701,0x7fa1c05fa89417fa]) Z Z Z Z Z Z))
def p10u2d3:=d2 E 9 1053 36 (N (N (N (q [0x5e007f9070fc07,0xb90000807f900008,0x7791f80807791fa,0xdc07b9002dc07b91,0xf80c0db9000fc0db,0x90059c07f91fb380,0x7e90033807e9006d,0xc07f91f80407f11f,0x80407e91f80407e1]) (q [0x897a0000043,0xf9000106db900012,0x79b900000f7b9000,0x11d9b9005c009ba0,0x1297b90011009b,0xa00110093a004981,0x3b90008409b9001a,0x413b90036813b900,0x48013b90019013b9]) Z Z Z Z Z Z) (q [0x5cc0779001080d,0xb90207807b900440,0x7f90707807b9000,0x8007f90f08007790,0x8007792087807d,0x92087807590f0080,0x7790f00c0db90007,0x80db90f1f407e900,0x1f407e90100cdd79]) (q [0x700807790700807,0x3939808077920808,0x779058080779170,0x807790c80807b90,0x6407b90001c07f,0x90380807d90001c0,0x7d90016007f9000f,0xc07f902008077902,0x80739420080779]) (q [0x2087803c20f00419,0xe20987803e202004,0x61aa0a80461ca003,0x6c02ea0100461e20,0x3061ea0011803e,0xa0036003aa006e80,0x3ea6b00803e20007,0x803e2000c813b900,0x20dfa000020d7a]) (q [0xd03403620003403,0xe20003403620d114,0x3a21506802e20d0,0x1003a20200479aa0,0x43003ea004a403e,0xa001a803aa000680,0x3e20000499e9000e,0x3e200000a5ea00,0x12403aa0d03803a2]) (q [0x1357a000786f,0xf90001041ba001b4,0x40fa00000dafa000,0x3841ba0030c41ba0,0x1c41da000806ff,0x9000006ff9000000,0xfda0007829f90007,0x80bf900080fbea00,0x1f405ea0000003ea]) (q [0x2e00bf9000200b,0xf9040080af900020,0xaf9000083bf9010,0x143af9000083af91,0x68080b79070080bb,0x9010151779002d80,0xbf9000640bf90c80,0x80bb9000640bb900,0x84df9010144db9]) (q [0xc7b90005057,0xe900050a7f9000b8,0x6df9000b813b9000,0x1047ba000a047f20,0x1047b2002b417e,0xa1701017aa0002c4,0x7ea0002c47e2000b,0x829e9001e805ba00,0x18805da002b005f2])) (N (N (q [0x80c57e90055007,0xf90215c07b9005e4,0x7f92b87007e9001,0x5c2df92b80807790,0x3c807b90015c0db,0x90023407f92b8040,0x7e90100c6b790100,0xc6b71000186bb900,0x80c6be9020fc07b9]) (q [0x3,0x65ea001e86db9001,0x886dd9003186df90,0xa0a3b900000a3f,0x9000d8a3b900000a,0x3b9000da65d9000d,0xafff90000127b900,0x11cd1e20000089fa]) Z Z Z Z Z Z) (q [0x35c0db90209007,0xb90a89007d900090,0x2df9004340779120,0x80779000900db90,0x3d807f90216807b,0x9004b407f9001682,0xdf92d00807790016,0x80db90034007f901,0x1080779011080771]) (q [0x19407b9001e007,0xf9002b407f917010,0x7b9000b82df9000,0x8c07f90008c07f11,0x4008077915008077,0x90200807b9000200,0x7f90400806f90002,0x6f9000082df916,0x80807790700807b9]) (q [0x20049baa0037002,0xea010049be200030,0x9bea0031003ea000,0x52de9005b803ea6,0xc80803e20110803e,0x20008003ea0f0080,0x3e20207803a20044,0x3e20707803a20f,0x8003e20008003e2]) (q [0xd1ea0019003,0xe20000413e9000e8,0x3aa3201003a2020,0x4e3aa0200413a90,0x413a9003f803e,0x20041c03ea002180,0x3aa0a81002aa0003,0x403ea00034036a00,0x11403aa0d03403e2]) (q [0x1686df90016813,0xb9000037ffa00011,0xffba000022ff9001,0x680bf900009a1f20,0x1080bf90400884f,0x20380885d2000d00,0x5f2011080bf10010,0x80bf10000361ea00,0x7813b90000135fa]) (q [0x1cefca0001c69,0xd20200819ba00020,0x19fa0002018fa001,0x3c04fa0021c05ba0,0x1c19da0018005d,0xa0000823f9021600,0x5ba000007dfa0016,0x17ea140080b7902,0x80bb9160080bf1]) (q [0xa029f9000a829,0xf90001029f900010,0x29b90016429f9000,0x5429f90007029f90,0x7029e90009429f,0x9000b029f9000682,0x9f90005167f90000,0x167f90003829b900,0xc7f900050c7b9])) (q8 [0x2e00407e9020c807,0xb9005e807f9070c8,0x7b9000f807f9190,0xf80779000f807791,0x900807791900c0db,0x9000c80db9005a40,0x7f91900407e90200,0xc57b90005857f901,0xc57790001857b9] [0x7280db9001cc0d,0xb9001040db90002c,0xdb9000b80db9000,0x80db9000080d390,0xc40db9000380db,0x90001b05b9006e40,0xdb90001a61b90048,0xc0db900019c1b900,0x2e80db96b8080779] [0x70e007b10000c0d,0xb9000000db90020c,0x6f90022007b9002,0xa407f9002f007e90,0xd007f9000d007f,0x1000d00779000d00,0x7711502c07790202,0xc07b90e02c07e900,0x2bc07f90002c2df9] [0x2504c03ea0988c03,0xe20008c03e20704c,0x3aa0980803e2098,0x8036a0980803620,0x4c19ea09804196,0xa3f80803e2003f00,0x3e24100803e2010c,0xc03e20018403ea00,0x184036a4000803e2] [0x12df90209003,0xaa0a89003ca00434,0x3ea1200803e2003,0xd803e2003fc03ea2,0xd00803e20008003f,0x20f02c03e2001e80,0x3aa0018803ca002b,0x3e2000046de900,0x17403aa0011c03e2] [0x363ea0000123,0xf900185237900184,0x57a002000bf9002,0xec05ea000906df90,0x9013b90a810489,0xa0202c49aa0a82c4,0x9ca0009029e90209,0x5ba0a89005da00,0x900bf900001ebfa] [0x201c059a038b005,0xd20401c04da00020,0xeda1681c055a070,0x1c059a0c81c059a0,0x640f9a039dc05c,0xa038d005d2000a00,0xfda000100f9a000b,0x40fda000380f9a00,0x1c17da0001c05da] [0x40817ba0000091,0xfa00034177a00158,0x17ea0012417ba070,0x7017aa0041417ba3,0x287017aa021e017b,0xa0202c29b90e02c2,0x9e9002bc29f90002,0xd67f90019429b900,0x2cc7b9001e029f9]) (q8 [0x4000407e90093407,0xe96c80407e90080c,0xde9000040de9008,0xc0da9000040da96,0xb80407e92100407e,0x90f00407e90f0040,0x7e1008c007e96b00,0x407e90080cdde954,0x407e90080c77e9] [0xc3fb92080c0d,0x390100c0db90100c,0xd390003807b95d0,0xc0db9000a00db90,0xa80db9001640db,0x9000540db9000700,0xdb9000940db9000b,0xdb9000680db900,0x183fb9000003fb9] [0x682cf9000583f,0xb90005a63f90056c,0x2df90040007b9001,0xc807e9000e007f90,0xe007f1000000df,0x90012407b9070700,0x7b91283807b90d03,0x807b9000382db907,0x1c807a9070e007b9] [0x700419aa0100419,0xe24380419aa0021c,0x3aa3000419ca001,0x8003ca0083023e90,0x423e9004ac03e,0xae684c03ea1504c0,0x3ea0981003ea0981,0x3aa0996403ea0a,0x84c03ea0d04c03e2] [0x423f90001019,0xba0007019ea00000,0x23f90981003ba098,0x2c036a0000257fa0,0x4c09ba0000073e,0xa0004c057a0004c0,0x3ea020f403aa1e80,0x803e20041003ea40,0x80803e2000109bba] [0x33df9020f405,0xba000f40bf900002,0xc1fa00001d1f9004,0x10057a002040bf90,0x9a3f2000cc13b,0x90000297f9000cc0,0xbf90400866f20380,0x867d2000e005f201,0xcc0bf1000cc0bf1] [0x2f805da0000a9b,0xf90029405ea0023c,0x5ba0406404ba000,0x2032ba0c984053a0,0x3805ba0ca9405a,0xa0c8e005b2000640,0x5ba0031c04fa0030,0x5ba001dc05ea00,0x41fa1401c055a] [0x357ea000d0ab,0xe20018817da00318,0x17ea0002c6df9001,0x7417ba0002c13f90,0xe817ba0202cd3a,0xa0030817ba000018,0x5ba0202c13b90002,0xc13b90a81016ba02,0x7017aa000033bf9]) (q8 [0x1680407e90700407,0xe90700407a939804,0x7e92080407e9208,0x407690100407e90,0x100407e101004076,0x9010040761188040,0x7e90083007e90980,0x407e93f80407e941,0x407e91980407e9] [0x940df9000003f,0xf9000b40db900008,0xdf9000080d79001,0xfc0db9002080db90,0xf40db9002040db,0x9000cc0db9002000,0xdb90e00c0db91280,0xc0db90d00c0db900,0x580db9002b80db9] [0xd11407b90011407,0xb90d15807e900158,0x7f90015807e9000,0x6921f90000121f91,0x506806f90d01007b,0x90d00c2cf9005580,0x7f9000a02cf90001,0x2db9000542cf900,0x702df9000942df9] [0x380803c20001c03,0xc21180803e201004,0xbe1000040be1188,0x803e21500419ea0,0x200419ea0200419a,0xa0a80419ea0d0041,0x9e2000f019ea2500,0x419ea2780419ea27,0x80418ea0013c02ea] [0x400803f20400802,0xf20002002f200008,0x79f22500803f2070,0x803b20580803e21,0x700803e20c80803b,0x20380803d20001c0,0x3d22c00803e20008,0xc05f2010040bf100,0x40bf10200419ba] [0x3873aa000e405,0xea000c40bf9040c4,0x4f2000e405e2188,0x1c05d2188080bf10,0xc40bf1001fc0bf,0x900001f7fa000031,0xdf9002080bf9000f,0x46df9000f413b902,0x2c7baa000f429e9] [0x12405ba0403804,0xba000201cba071c8,0x5aa070e005b2002,0xc04fa0022005ba0,0x2a405f2002f005e,0xa0202c05ba000201,0x6fa0019405ba001e,0x5f20000829f917,0x1005ba0032004fa] [0x279f9000035b,0xea0001099b900070,0x99f90009499f9000,0x277f9001300db90,0xe0a5e200000f9b,0x9000386db900002e,0xbba0003891ba0000,0x259ba000381bba00,0x381b3a070e0a5a2]) (q8 [0xf00407f11400407,0xe91500407e902004,0x7e90200407a9420,0x407e92c80407e90,0xa80407e91600407e,0x90d00407e90d0040,0x7e1008f007e92500,0x407e90080c2de900,0x42de95700407e9] [0x1e80807790058407,0xf940808077900344,0x7f900001c7f9010,0xcc0779010cc07710,0x184077940008077,0x9002ec07e900001c,0x5f90100c0d79002e,0x807f9000100db900,0x2100db9000700df9] [0x21807b90034807,0xf900001cbf90a810,0x6b90207007b9003,0xe007f90012007f91,0x29ac07b9001ac07b,0x9002e407f9000959,0x5f90000195f91281,0x7b90d034077900,0x3407f9000340779] [0x400802e20002002,0xe20100479e225008,0x3e21680803e2168,0x803620700803e20,0x700803a23980803e,0x22080803e2012d80,0x3e20c80803e20c80,0x803a2012d403e203,0x80803e20001c03e2] [0x19403aa3c02c03,0xe20580429e900004,0x29e9002b403ea170,0x1003aa0200803ba0,0x40bf914008037,0x21500803f2020080,0x3f20200803b22c80,0x803f20a80803f20e,0x803e21280803e2] [0x80bf90001517,0xf9000144df900014,0x4db9000004db9005,0xb40bf90001453f90,0x1453d9005980bf,0x90001637f9003d00,0xbf9000146bf90001,0x46bf1000c413b900,0x1073ba0001073aa] [0x2008ba0403404,0x7a0410004ba041f8,0x4ea0411c04f2000,0x201afa000201a7a0,0x2080ba00020fce,0xa000208ef2000200,0x4fa000205afa0000,0x899f9040b4047a00,0x89979001c805ea] [0x2281b3a000bc1b,0x5a00036457a00034,0x3779000348bba000,0x348b3a00034adea0,0x34ad6a0015a45e,0xa0000010fa000a81,0xafa0003409ba0003,0x4093a0006813b900,0x345972000b413b9]) (q8 [0x12807f90080c2d,0xf9000042df907004,0x7b9208040779058,0x407e91700407e90,0x100407f101004077,0x90100407711e8040,0x7e94080407e90080,0xc0db9000040db912,0x407e92d00407e9] [0x12d407790380807,0x790001c077903808,0x7590001c0759010,0x3007792c00807790,0xe407e918808077,0x91880807713f8080,0x779003f007f94100,0x807790000315f902,0xf407b9000f42df9] [0x31807f9002b007,0xf90017407b9002f4,0x7e90011c07f9001,0x1c07f1000002df90,0x19007f9000e807b,0x9000e80739021a40,0x7b96d01007b93201,0x7b9000103fb900,0x317f9003f807f9] [0x380803ca0001c03,0xca0000419ea01004,0xbe9000040be9140,0x803e21400803621,0x500803e20200803e,0x20200803a2420080,0x3e22c80803e20a80,0x803e2012e003e204,0x803e20002003e2] [0x1079ba001a803,0xba0000253fa00124,0x3ba0202c03ba000,0x429f91502c03ea0,0x202c03ea0202c03a,0xa0a82c03ea5782c0,0x3ea0d02c03e20002,0xc79ea2502c03ea07,0x2c03aa3282c03aa] [0x700bf9000940b,0xf9000b00bf9000b0,0xbf1000680bf9000,0x143bf9000143af90,0x3af9005dc0bf,0x9000b40bf9000380,0xbf9000380bb9001c,0xc0bf9001040bf900,0x2c0bf9000b80bf9] [0x120057a001ac05,0xba002e405f200114,0x5ba0015805ea003,0x405ba002fc05da0,0xa93f900034057,0xa0010005ba001f80,0x5ea0011c05f20401,0x4ba040b004f200,0x1bfa000001b7a] [0x120cdf900000cd,0xf900120d7ba00094,0x6df90012009ba000,0x9413b90012039ea0,0xb013b90000367e,0xa0006837f90d0343,0x779002281bba000b,0xc1bda000005fda00,0x3437f90000037f9]) (q8 [0x18ddb90f00cdd,0xd90055407f954008,0x779003e407b9002,0xa00db91500407f90,0x200407f90200407b,0x92c80407f90a8040,0x7f90e00407e91280,0x407e90d00407f100,0xf007f92500407f9] [0x2c80807790a80807,0x790e008077912808,0x779160080779160,0x807710d00807790,0x12e0077904008077,0x90400806790100c2,0xd79000082d795700,0x80779012d807790c,0x80807790c8080739] [0xc8edf9000107d,0xba000387dba004a0,0x7dba0000005fa000,0xf8edf900000edf90,0xc829f9000c80bf,0x900002d1fa000f80,0x3f21902c03e2000f,0x803ea1900803e200,0x1e807b90018807d9] [0x70e003a200038a5,0xaa0020c02ea071cc,0x3aa0022003aa002,0xa403e2000d003e20,0xabea0200803a,0xa1600803e20d0080,0x3e20400802ea0002,0x2ea0700803aa0c,0x80803aa0006403aa] [0x46df90017403,0xba0000413f9000e8,0x3ba021a403aa000,0x10e3ba0200413b90,0x413b90a81002b,0xa0207003aa005d00,0x3ea003e003e20012,0x3ea001ac03aa00,0x3403f2000340372] [0x84db9002d40b,0xf90001c0bf903808,0xbd90001c0bd9010,0x1453d9000300bf90,0x1600bf9010146bf,0x1000a00bf9000a80,0xbf9000100bf90001,0xbb9002100bf900,0x1640bf9000540bf9] [0x86df9000086d,0x790017405ba002f4,0x5ea0000813f9000,0xe805ba021a405ba0,0x13805ba000009db,0xa0200813b9000081,0x3b90041c057a0021,0x805ba0034805f20a,0x81004ba0207005ba] [0xa013b90008413,0xb90000043b900026,0x73b90035013b9000,0x2597b9006a813b90,0x319f900001fbf,0xa00001cff9000541,0x2b9000706df90007,0x13b900001effa00,0x94cdf9005d891ba]))
def p10u2d4:=d2 E 8 1502 44 (N (N (N (q [0x407e900000,0xf80779041f80407b,0x1000100407710001,0x40769005b80407,0xa9041f80407a100b,0xc00407e10e1f8040,0x7a1000100407e13f,0x100407610001004,0x7613f5b80407a13,0xf0080c0da1001f80,0x40da100b380407e1]) (q [0x3280803a200010,0x429e1004780803b,0x2040380803920003,0x82c03c2000208c05,0xb204010040bb1000,0x40040bf100040040,0xaf100010043bf100,0x10043af1000c804,0xbb100010044db10,0x38040bd1002c00,0x40be1000008c0bf1]) Z Z Z Z Z Z) (N (q [0x10040de100010,0x40d611a0080c0da,0x100570040da90000,0x80c3fa9410080c0d,0x29020080c0da1020,0x80c0d29020080c0,0xd21000700407a9ba,0x80c0da10015004,0xda9000d0040da10,0x8f00da9002500,0x40da900000043fa9]) (q [0x27df900000,0x847bb900058f413a,0x900020f429a90000,0xc7b9001e80813,0xb900020f40bb9000,0x329f90000009d,0x17900003440bf100,0x40cc0af100038cc,0xbd100000e00bf10,0x331e9000000,0x9237900001840b79]) Z Z Z Z Z Z) (N (q [0x100040771003d0,0x407a9003100407c,0x9005600407e1002e,0x80407a9002380407,0xe100001a007e9003,0x200407e1001d0040,0x7a9001d004072964,0x200407a104009c4,0x7a9007f00407e10,0x4300407a9000000,0x5cbe9150200406a9]) (q [0x1074e0b900000,0x203af900040380ab,0x900070083ab90000,0x90bb900003200a,0xf900002f80bd9000,0x2940be900040640,0xab9000c8083ab900,0x23c0bb9000c814,0x3ab9000c9840b390,0xca940ba9000c8e,0xbb100000144db9]) Z Z Z Z Z Z) (N (q [0x1c0d9900001,0x600db900002880db,0x9000e0080d390012,0x8080d3900160080d,0x3100040080d39000,0x40080c3900000083,0xf3900038080d3900,0x38080d190001030,0xd39002c0080d390,0x510080d3900000e,0x40da900188080d31]) (q [0x2e29b900000,0x229b900059a413a,0x9000008417b9006a,0x2c13a9000049017,0xb9000000249b9000,0xa82c12b9000e02c1,0x3a900000032db900,0x2e75b90000000,0xcdf9000002cf9b90,0x2e6db9003c02,0xc13b9000030829b9]) Z Z Z Z Z Z) (q [0x9957900228,0x80739002b008076,0x9000000921790060,0x8080739005f80807,0x5900200080739003,0xf008076900238080,0x7710802008063908,0x1600806710820008,0x639083f00806690,0x8238080671000400,0x82c7900800080739]) (q [0x130207803a200008,0xc013a91502004608,0xa040100461a21501,0x461c2006d80802,0xe200008c00be1000,0x203061aa000a8306,0x1ca00000c023e900,0x2301003aa000a918,0x3ca002300803620,0x118196a000000,0x593e9006c00803a2]) (q [0x188040be100008,0x3013e9001d00419a,0xa640200419a20002,0x30e3aa009380419,0xaa040083013a9000,0x83013a915020041,0x8aa000680419621a,0x200419a200020f0,0x19aa003500419aa0,0x8080419aa4f0200,0x418aa4f8080418aa]) (q [0x44da900008,0x1453c900008146be,0x1003d00803a20031,0x803c200010046d,0xe100010046d61002,0xe80803a200010041,0x3e1001d00803a200,0x2700803a20000138,0x3a20401004e3a20,0x40100413a1000100,0x413a100838080362])) (N (N (q [0x1c07d900020,0x807390004008067,0x9000c80807390003,0x8080759000001c07,0x5900012dc0739000,0xdb9000100c0,0xd3900000080db900,0x80d390000080,0x779001f80407e10,0x233807a9000133,0x8076900003380da9]) (q [0x2e80803b200010,0x413f1001d00803b,0x2002700803b20401,0x413b1000100413,0xb1150200802b2002,0x4008036200358080,0x3a2002000803b208,0x200802b20820008,0x2b2003500803b20,0x2480803b2040580,0x803a2000402c02e2]) Z Z Z Z Z Z) (N (q [0x130100407617f010,0x40761007e00407e,0x1820100407610219,0x8040761003080407,0x6980010040761000,0x5c5e904009340,0x7a9006e00406e902,0x93407610062004,0x769d90100407610,0x669e9020080,0xc0d61005d00407e1]) (q [0x201637b900023,0xd00bb9000057c0af,0x900005780bb90000,0x5740bd900002340b,0xf100000e413b9000,0xe413a900000e40,0xbe900040e404e200,0x38e405c200040c4,0xaf1001c8080be10,0x1881c0bd100000e,0x40be100000173ff1]) Z Z Z Z Z Z) (N (q [0x150040db9000e0,0x40da900128040da,0x900000f00db90000,0x1280db900000043f,0xb900058040da9001,0x70040da900010040,0xdb100010040d3104,0x1200407a91512004,0x7c9008680407692,0x4010040761007b00,0x407e15a010040761]) (q [0x2c00813b900000,0xedf9000016029e,0x900001380bb90000,0x3040bb900002fc0b,0xd900001000bb9000,0x1f80be900040100,0xab900040b00af100,0x40340a790004100,0xab900041f80ae90,0x411c0af1000001,0x43af900020083ab9]) Z Z Z Z Z Z) (N (q [0x2bc0db900000,0x2c3fb900002b40db,0x900000b83fb90000,0x8c0db9000008c0d,0xb100150080d39000,0x200db900040080,0xcb900000200cb900,0x83fb90020808,0xd3900058080d390,0x170080d39000001,0xc0db900038080d99]) (q [0x6810373900000,0x3413b90000034133,0x90000000a3b90000,0x1276b900000e143,0xe1000000043b9000,0x311b90000038c,0xdb9000003837b900,0x7034373900070e1,0x43a100000d19be10,0x2d27b9000002,0xcf7b9000202dd9a9]) Z Z Z Z Z Z) (q [0x1681c075900070,0x1c0799000701c071,0x9000382c07590003,0x9dc07c900038d007,0xd104348080739002,0x7008073900001380,0x7390043008073900,0x6900807710000009,0xcb79150200806390,0x40e0080739003580,0x80739005c8080771]) (q [0xf0040be1000f0,0x413a1000026803e,0x200002680362000f,0x46fe1000208003,0xa2003688002e2000,0x1b402e200070800,0x3a2006188003a200,0x388003c20010004,0x6fe100000046fe10,0x1c03c2040f00,0x419a2000f00423e1]) (q [0x8143ae100bb8,0x40be100168040be,0x100070040be10007,0x40ba100398040b,0xe100208040be1000,0x81517e100008144,0xde100008144da100,0xb68040be10000814,0x53e1000081453c10,0xb30040be1000081,0x477e1007a0040be1]) (q [0x380803c200020,0x419aa000000423e,0x900040040ae90001,0x43ae9000c8040b,0xa900010044da9000,0x38040bc900020040,0xba900160040be100,0xd0040be10000814,0x3ae900000043ae90,0x70040ba9000100,0x40be100008144da9])) (N (N (q [0x2b8042de957010,0x40761007900407a,0x9002b8040da90003,0x80c6b59080100c6a,0x71070100c6b51000,0x8077900010186,0xb3900010186b3102,0x80c6b610000818,0x6ba9000003407790,0x28807b9000002,0x6f900070080739]) (q [0x1500429e900020,0x429e9000200429a,0x9000a80429e9000d,0x429e100000f029,0xe9002500429e9000,0x85167e900070042,0x9a90000850c7a900,0x4c7a90000850,0xa7e1001700413a90,0x100413b9000200,0x40bb900010046d71]) Z Z Z Z Z Z) (N (q [0x3804076107010,0x407410003804074,0x1230100407613101,0x407612a0083007,0x69040083007a9002,0x780406e900008302,0xde90200830076100,0x4380407a90030004,0x7c9130200407a90,0x98042de9001180,0x407e10e098040729]) (q [0x3cc0be900028,0x744cb90000014e1b,0x900000380bb90000,0x84db900005b00a,0xf900005880bd9000,0x2014539900160145,0x3d1000007453d900,0x287452d90000074,0x52d9000701453990,0x28985399000059,0x40af900005900bb9]) Z Z Z Z Z Z) (N (q [0x801004067100010,0xf007714a01004077,0x1020080c2d710001,0x42d71190100407,0x3107010040751000,0x3804075158010040,0x7610011808077104,0x1e80407a93d01004,0x761810100407610,0x5c7e9000080,0xc3fb9020080c0d31]) (q [0x3808995900000,0x1c6dd9000001c139,0x9000001c99d90000,0x1c29d9000013819,0xba000103013b9000,0x401018ba00041001,0x8ba000201c199a00,0x200823b90000020,0x23f9000002022f90,0x8b6f9000000,0x969b9000001c23d9]) Z Z Z Z Z Z) (N (q [0x340db900000,0x340d3900001580da,0x9000000307b90015,0x680cb900000543e,0xb900000703fb9000,0x943fb9000007ef,0xdb900006d03fb900,0x20c0cb900002f0,0xda900000d00db90,0xd00db1001502,0xc0d39000e02c0da9]) (q [0x6d63d900000,0x363579000686c2c7,0x9004503437390017,0x834375900000bc37,0x59000686c9739000,0x349739000686d6,0x359000011437b900,0x691437390000158,0x37e9000695837690,0x15a35e900000a,0x836f9000001037b9]) Z Z Z Z Z Z) (q [0x548080771005e0,0x807690405808073,0x9000402c06790005,0x8082d79003280807,0x39003c00807712e0,0x2008073900170082,0xd79000406406b900,0x401c06d90e03808,0x719000c81c07990,0x1401c0759000201,0xc0799000001c2dd9]) (q [0x9340be100020,0x309baa000013423e,0x9006201003aa0062,0x8036200000065d,0xe900020052da9000,0x4a9e90000004a,0x8e900010052de100,0x312de90000006,0x71e900b700803620,0x6c8040be1002100,0x40be100000046fe9]) (q [0x5a8040be100038,0x40be107010040bc,0x100038040bc10200,0x81453c100118040b,0xe100140040be1001,0x50040be100020040,0xbe100020040ba100,0x420040be1002c804,0xbe1000a8040be10,0x8f00be1002500,0x40be100008143be1]) (q [0xd00413a100008,0xf013a9008601003a,0xa000000627e90000,0x529a9000000143,0xe90000004f9a9000,0x4b003a200070340,0x3a20007034032200,0x3943a90000001,0x9be9000100413a90,0x2280803a2000400,0x802e2000c80803a2])) (N (N (q [0x85857e902008,0xc5761000081857a,0x900aa00407e1042b,0x8080739002b8082d,0x7900790080739000,0x5e40db9002b8700,0xda9000015c3fb900,0x2b8080d390002234,0x7b900002342df90,0x12340771000023,0x40db9042b80407a9]) (q [0x1d02c03aa00610,0x2c03aa040580413a,0x9000580413a91502,0x2c02aa008102c03,0xaa000682c0362003,0x502c03aa002482c0,0x3aa008282c03aa04,0x580429a90057804,0x29e9000580567e90,0x3280429a9000580,0x4c7a9003c00429e1]) Z Z Z Z Z Z) (N (q [0x8401004076159010,0x407611501004076,0x1025c00407610801,0x40761080100406,0x6102008f007614a0,0x10040761020080c2,0xd6100010042d61ae,0x10040761025b004,0x761190100407611,0x9010040721025a80,0x4076107010040761]) (q [0x390bb900000,0x150bb900000010bb,0x9000020c0af90000,0x2200bb900002a40b,0xf100002f00be9000,0x202c0bb900001940,0xbb900001e00bf100,0x170100bb90000020,0xaf900000083af90,0x640bb9000001,0xc0bd900005ac0bb9]) Z Z Z Z Z Z) (N (q [0x2a01004077104010,0x407b1000400406f,0x100010042df10e01,0x407310b0100407,0x612e010040761000,0x380407d104010040,0x7390401004077104,0x100407315901004,0x771150100407711,0xc010040761250100,0x4076108010040771]) (q [0x4034367900000,0x20deb9000002098f,0x9000400898790000,0x8f9b9000580813,0xb9000200829b9000,0x2028f90000008c,0x7b9001700813b900,0xa98f9000000a,0x2bb9000c80923390,0x6ff9000380,0x86d5900038081399]) Z Z Z Z Z Z) (N (q [0x570080d3900010,0xc3f39000380c0d3,0x9070100c0d190003,0x80c0d19005100807,0x3900001880d99000,0x2f40da9000011c0,0xdb9000011c0db100,0x3fb90000003,0x9b900001200db90,0x2e40db9000009,0x667b9000000267b9]) (q [0x95c3b900005,0xd8cdb90000121c3b,0x90000199c3b90000,0x1c3b900001accd,0xb90000094a3b9000,0x10cdb900001201,0x3b9000009443b900,0x22837b900000bc,0x37d9000003497b90,0x6c2cf9000006,0xc97b9000000097b9]) Z Z Z Z Z Z) (q [0x13807b900040,0x1006b90004034067,0x9000410006b90004,0x1f806e9000411c06,0xf100000202cf9000,0x403806b900390080,0x7690024808073908,0x700806390004038,0x6390e3900807290,0xe1c0080731004180,0x8067900440080739]) (q [0x130c808032213038,0x80342000981019a,0xa000004c23e91302,0x4192a003f8040b,0xe100003ec03e2004,0x10040be100198040,0xbe1000000523e900,0x3080523690030808,0x36200400040be10,0x93413a9040100,0x49ba2006e00802e2]) (q [0x40040be108010,0x40ae100040040ae,0x100010043be10200,0x8143ae100010043a,0xe12d010040b610e0,0x10040ba102008151,0x761005b0040be100,0xc8040be11901004,0xba1000c8040ba10,0x10044de1020081,0x44da100010044da1]) (q [0x1a06804376100450,0x3403a2001783403c,0x200000bc03c20006,0x80437e1000000437,0xe100450340322001,0x7834034200628340,0x3620006804376100,0x691403a20006914,0x322000002002e20,0x1503402e2000681,0x3a200068100322])) (N (N (q [0x70f8073900020,0xf8073900940f8073,0x9001f00c0d390000,0xf80db900000f80d,0x3900005a00779001,0xf004076932010040,0x761001d00c573904,0x100c57390001058,0x5779000380c57590,0x7c57b9000101,0x85739040080c57a9]) (q [0x6a00413a900003,0x3c13b9000a80412b,0x9000e00413a90000,0x3dc03e20000004cd,0xe9000000437f1000,0x6c88036200068043,0x77100000f013b900,0x529b90000002,0x27f90000004f9b90,0x580413b9000200,0x429b9000580413e9]) Z Z Z Z Z Z) (N (q [0xe01004072173010,0x407614101004076,0x1190100407a10003,0x80407e1070100407,0xc1000380407c1040,0x100407292c010040,0x7611a01004076108,0x100406691901004,0x729070100407490,0x38040749040100,0x4076104010040721]) (q [0x20700bb900001,0xac0bb900002e40bf,0x1000000341f90000,0x340b7900001140b,0xb900001580be9000,0x20143ab90002874e,0xb900005a80bb900,0x58c0bd900001c8,0xbe900001240bb90,0x70143ab900071c,0x80ba900070e00bb1]) Z Z Z Z Z Z) (N (q [0x40e00407a9007c0,0x407e1003580407a,0x9000000595e90006,0x8040771003500407,0xb90000005c9f9000,0xd0042cf100001282,0xcf9002480407b92a,0x580407690405804,0x7a900058042de90,0x3280407a92e0200,0x407a900170042de9]) (q [0x6a00813b900004,0x8405b90000009cf7,0x9000a80812b9000e,0x813b90000008cd,0x79000000a8bb9000,0x837790000008d,0xfb9000400812b900,0x37f90000034,0x3779000002012b90,0x40083679000400,0x8deb9000002036f9]) Z Z Z Z Z Z) (N (q [0x380c0d5900000,0x200cf9000001c0dd,0x900040080c79000c,0x8080d3900038080d,0x5900000f43fb9000,0x10cc0d3100001840,0xd3900002ec0da900,0x680c0d39001a00c,0xd39001a00c0d310,0x400c0cb9000380,0xc0d99080100c0c39]) (q [0x8612b900000,0x86b3b9000072043b,0x9000008673b90000,0x85a9b9000034c13,0x99000026013b9000,0x26013b100005441,0x3b9000054413a900,0x27bf90000003,0xbb9000005442b90,0x70a3b9000008,0x439b9000000281f9]) Z Z Z Z Z Z) (q [0x940db9001a1,0x5407e1001a154076,0x1001d02c07390000,0x30807b900002b42c,0xf9000208c07b9000,0x8c2df9000208c0,0x7b1000008c2df100,0x3d00807390031008,0x759005600807710,0x2e8080739005e80,0x80769001d0080739]) (q [0x99a803aa13020,0x8c03a200e584c03e,0x2000208c03a20024,0x84c03aa130200803,0xa2000404c03e2000,0x404c02e20e098080,0x322000981c03c200,0x98040be11302008,0x32a009580803621,0x3020080322080980,0x8036208098080262]) (q [0x80380802c200040,0x1c02c22d03808034,0x20e0380803821903,0x8080382000c81c03,0x820003808abc2001,0x401c03c2000201c0,0x382001681c03c200,0x701c0382000001c,0xabc2041180803a22,0x8010040b61040100,0x40ba1005c0040be1]) (q [0x4f7a900220,0x1003a20022010032,0x2009501003aa0002,0x5e1a9003200413,0xa100009c413a9000,0x8403a900008259,0x7a1006780413a900,0x3f403e20000005,0xcfe9000a80412a90,0x437e9000680,0x43769000d00437e1])) (N (N (q [0x1e0080cddc100aa8,0x407e1a801004076,0x1007c80407a90054,0x40da9040080c77,0xa9000085877e9020,0x80c776100008187,0x7a9042e00407a900,0x2e0042de9022e004,0x7610000c7407a90,0x2e0040da9000017,0x77e900004180779]) (q [0x106fb900000,0xdd3cf900000013cf,0x900000386fb90000,0xdd3bb900000013b,0xb900000dcddd9000,0x1f46fe900001f40,0xbe9000000527b900,0x4f7b90002005,0xd9a90000011e1b90,0x3480413a900001c,0x413b9000008403b9]) Z Z Z Z Z Z) (N (q [0x15407e9001a0,0x40761000400406e,0x90e010040729000c,0x80407a9000380407,0xc9280100407612a0,0x1004076104010040,0x7a1000400407e108,0x100406e10004004,0x6e100010042de12,0xd0100407610e0100,0x407a10e010040761]) (q [0x1800bd900021,0x600bb900040146af,0x100038146bd10000,0x1e80bb900001880b,0xd900002b00bf1000,0x1740bb900002f40,0xbe9000011c0bf100,0xe80bb900021a4,0xbb900002180bb90,0x3480bf1000000,0x291f9000a8100ab9]) Z Z Z Z Z Z) (N (q [0x410f00c0d1900000,0x800db900000800d3,0x900208780d990010,0x1f40769003e80807,0x6900001f40da9000,0x380cdd59001000cd,0xd59007c808073900,0x540080d39002e804,0x7b9001d00407b90,0x1d0040739043480,0x407a9150200406b9]) (q [0x202c47aa00020,0x2c47a200002b429e,0x9001701029a90000,0x8c29e9000008c29,0xe10000008a3b9000,0x8a33900000092,0x7b90000008f7b900,0x2009d9b90000009,0x39b9000000139b90,0x3480813b9000008,0x405b900000840539]) Z Z Z Z Z Z) (N (q [0x42c0080739002c0,0x82d79001c808076,0x908188080671001c,0x8080761310380807,0x5100003ec0779041,0xe808073900005800,0x7790001344077100,0x9c77908010cc,0x67107010cc07510,0x1c0080771005d80,0x807690000009c579]) (q [0x188a39,0x9000014665990000,0x125f9000011125,0x7900000131fb9000,0x1125b900220112,0x5390000084d3b900,0x5c013b90000085,0xb5b9000011013b90,0x1101339000042,0x412b9000056413b9]) Z Z Z Z Z Z) (q [0x15034067900068,0x100739000680c2c7,0x9000069407e90000,0x1882cd900000342c,0xf900000342c79000,0x7e63b9000056c3,0xfb9001c14807e100,0x5d407b900004b0,0x7b9000703407390,0x1242cb90e1c14,0x807a100000700db9]) (q [0x84569a900000,0x569a90000845ddc,0x90000844a7e10000,0x4477e90009ef003,0xaa000997403aa000,0x980413e9001d04c0,0x3aa133201003a213,0x200413a90009804,0x13a9150981002aa0,0x31403e2000983,0x403621a0981003a2]) (q [0x4400803a200640,0x802e2005f00803c,0x200010069be10000,0x8a5e2004780803,0xa2080c80802a2000,0x406402a219308080,0x322000700803a200,0xc808a5a20063808,0x2e2006000803a20,0x8abe2280380,0x8034204038080382]) (q [0x13413b900000,0x112db90000000a9f,0x90000000a8f90012,0x413a9150209002,0x8a00120040be1000,0x3d403e200000062,0xfe9002d0040be100,0x46ff1000f004,0x29e10000004a3a90,0x527a9000011,0x3e200001100362])) (N (N (q [0x1000407e11e100,0x407610010004076,0x1410f00407c1410f,0x407411e0080c0d,0xa1000f0040da1040,0x8c007a915008c00,0x7c9006d80406e902,0x8c007610023004,0x769006c00407a9d,0x6010040761000f00,0x407e1020080cdd61]) (q [0x325b900003,0x400bf100041080af,0x100011083af10003,0x9080bd100000d00b,0xf100210143af1000,0x333e90000001c,0xdf90000269cd7900,0x8013b900001b4,0x6ef900000813cf90,0x30c6fb9000008,0x13bb9000001c6fd9]) Z Z Z Z Z Z) (N (q [0x8f00407e9000d0,0x42ce100250042ce,0x9008000407a9001c,0x407e1000014807,0xe9002480407a91a0,0x700407a10e1c0040,0x7a1000714807a900,0x80c0da90000004,0xda9004180406e90,0x4400407a9005480,0x407e1001a00407e1]) (q [0x38143ad900000,0x1c3ad9001681c0b5,0x9000701c0b990003,0x8144d99000001c4d,0x9900039dc0bc9000,0x38d00bd100000145,0x3d9000401452d900,0x107452d9000c814,0x5399000109853990,0x20300bb9000013,0xc0af9000021c0bb9]) Z Z Z Z Z Z) (N (q [0x3d4077900004,0xb40db900001683fb,0x9000134007710801,0x1080671070110807,0x51001a0080771000,0x11080d3100002680,0x77900001b406f900,0x708007390002080,0x739003688006790,0x618800739000388,0x759001000c0d39]) (q [0x287f900001,0x2429b9000707029a,0x9000000337b9000e,0x50c7a9000005165,0xb9000000165b9000,0x205057a90002050a,0x7b900002cca7f900,0x18ca7b900000b8,0x43b9000008c13b90,0x8c6df1000008,0xc13b1001702c13a9]) Z Z Z Z Z Z) (q [0x19038080719000c8,0x1c0719073b808074,0x9071a00807510002,0x1c0719000380c2d,0x5900039dc0749000,0x38d0075104010300,0x7390004030077900,0x403006790027808,0x67900010302d790,0x438080739000383,0x75900300080759]) (q [0x4ede900190,0x40be100239a007e,0x1000011007790022,0x10073900001a43f,0xb900003683fb9000,0x3f4077900003dc0,0x77900000bc07d900,0x4503407390017834,0x75900000bc07590,0x69140739000695,0x8076900000352179]) (q [0x4380423a900008,0x3169a9003000423c,0x9001500423e90002,0x423e9000200423,0xa9000a80423e9000,0xd00423e100000f02,0x3e9002500423e900,0x844b7e90000844,0xb6e90000004b6e90,0x700423a9000100,0x423e10000844cf69]) (q [0x4034026200041,0x2a20000020d0e,0x2040100479a20086,0x80362009480803,0x62003500803a2000,0x40b402e200010049,0x9e10816808026200,0x100499610024808,0x3a2080700802a20,0x403802a2000700,0x8a5a2004180802e2]) (q [0x81637e100008,0x3013b9000200423b,0x9000003013b90000,0x1023b9000007023,0xe9000980413b9130,0x202c032a000004c1,0x3b90009810053a00,0x981003aa001e804,0x13a9001e8040be10,0x5d1e9008200,0x8036200408040be1])) (N (N (q [0x208040da900010,0x40da900010040da,0x100010040d290001,0x40d2100008300d,0xa900098040da9000,0x70040da9005d0040,0xda1d701004076102,0x2100407610010004,0x7691e0100407610,0x40f00407a1008800,0x407e10e0f00407a1]) (q [0x2ec0be900000,0x8449b9000a890129,0x9000589013a91502,0x2c488a000209029,0xa9000a89029c9001,0x200813b915020900,0x49a00020900bb900,0xa8900bd90000002,0x83f90000084b5b90,0x31bf900003f,0xc13b900000122fb9]) Z Z Z Z Z Z) (N (q [0x6804076900228,0x407a9000000521e,0x91a0680407610006,0x80407e1000680407,0x611a2280407a1000,0xd00521e12a0d0040,0x6e11a0200407a104,0x8f007a90035004,0x7a9000d00407e10,0x5c9e91a0080,0xc2ce100ab00407e1]) (q [0x40144cb900010,0x744cb900040084cb,0x900000204cb90000,0x8e1b900000644d,0xb9000031c0af9000,0x3000bb900001dc0,0xbe9000401c0ad900,0x38083ad9000c81c,0xb9900038084d990,0x1401c0b59000201,0xc0b9900038b00bd1]) Z Z Z Z Z Z) (N (q [0x1c80da900000,0xe00db900000e00db,0x100070080d390000,0x7e61b900007300d,0xb900918700da9000,0x48c3fb90001019c,0x13100006900da915,0x20900699000a890,0x2cd9041200807391,0x5120080759000a89,0xd9900000903fb9]) (q [0x40829b900004,0x1429b9003287029a,0x9000e02cc7a90000,0x2d65b900021e029,0xb9000018829d9000,0x31829e900001742,0x9b9000000339f900,0xe829b900021a4,0x29a9000a81028b90,0x207029a9000003,0x42979000015829e9]) Z Z Z Z Z Z) (q [0x640080679005f0,0x807590052808076,0x900478080739080c,0x8080639000406406,0x3919528080729191,0xc008073100638080,0x6790060008073900,0x3b80807690403808,0x719071600807510,0x8038080659000401,0xc065900038082d59]) (q [0x727e9006b0,0x40be1000008003e,0x200000026bf90000,0x41a6b7900000f813,0xb900000000bf9000,0x4a0edb900000fa3,0x1b90000010edb900,0x38edb900001da,0x31b9000000231b90,0x323f9001900,0x429e1000000803e2]) (q [0x2480419aa04010,0x419a2000400419e,0x2000400418e20027,0x80802e2000380419,0xc200008300be100b,0x780419aa00438080,0x3a20430004198a00,0x3000803c20400830,0x23a9002780423e90,0x2780422e9000083,0xb7e90000830b6e9]) (q [0x4300803a215020,0x802a2006080803a,0x2005f80803c20001,0x693e1000680803,0x62002000803a2000,0x8d1e208020080,0x2a2000003403e200,0x3403620004010,0x2a2080680802620,0x82000802a2000400,0x8d0e2000403402e2]) (q [0x150040bf100020,0x40bf100020040bb,0x1002c8040bf1000a,0x8040bf1000e0040b,0xe100128040be1000,0xf00bf100250040,0xbf100008143bf100,0x8143af10007004,0xbb100058040be10,0x170040be1000081,0x44db1000081453d1])))
def p10u2d5:=d2 E 7 835 52 (N (N (q [0x10040761000,0x4010040731000006,0x8040761000004004,0x6e1000e01004072,0x100000380407c100,0x401004072100080,0x1004066100190100,0x4072100070100407,0x4100000380407410,0x25b80407210002,0x80c0d210000010,0x40da10000010040,0xd210000100040761]) (q [0x3a008300729080,0x2008300721000800,0x8300761000800830,0x661004f01004066,0x10002008302d6100,0x700830074100870,0x1004072100600100,0x40741003a0980407,0x2900041180407a10,0x118042de12604,0x100407210013038,0x4074100007d8040,0x761000001005c561]) (q [0x3a010040731004,0x9010040731080b01,0x40721000805804,0x661000b010042d6,0x1006501004072100,0x7058040741004e0,0x100407312a040100,0x40631006b0100407,0x2100000100595610,0x400100407311004,0x100406311040010,0x40631006a010040,0x731000001005c971]) (q [0x6e0040ae1000,0x613413a9000002,0x13423a9000062004,0x13a90000020065da,0x9000002004a8a900,0x9512aa900004,0xc804a8c900040100,0x52da1000001004a9,0xe1000001004a8e10,0x20312da90000,0x30a9e90000000,0x30a8e90000010067,0x161000000005cde1]) (q [0xb18040bc1000,0x1480be1000024,0x8040ba1000e00814,0x3aa10000071480ba,0x10000070050ba100,0x8150ba100000,0x50ba100004180,0x40ae10000440040b,0xa10000001540be10,0xb58040ba10000,0x6d80be10001028,0x744ca1000000814e,0x1a10000070040ba1]) (q [0x8600413a9000,0x700437a1000e06,0x8043721000000830,0x13a900000200423a,0x90000228040ba100,0x87452c900000,0x1004a3a100000100,0x4a32100000100527,0xa1000001004f7a10,0x100539a10000,0x539a10004010,0x5e1a10002009c41,0x3a100001080803a1]) (q [0x1383ab9000,0x1f83ae9000000,0x1290b90000001c9,0xba90000000e10bb,0x1000002074529900,0xe9c0529900000,0x22340bb10000040e,0x40ae10000038e40b,0xc100000a88448990,0x150589012890015,0x209028890015120,0x812990015020900,0xa9900000001d3cd9]) Z) (N (q [0x2b8083f39000,0x4012340731000000,0x2343fb9085701004,0x72100f201004072,0x100002b8043fa900,0x38186b1900080,0x10186a3100070101,0x86b1100070080c6b,0x410002008186b210,0x380c0d190000,0x200cb90000000,0x1c0d990000040080,0xc390000038080d19]) (q [0x1901148072100c,0x701004066100c001,0x40721000001154,0x761080701004070,0x1100701004064100,0x803804064100070,0x10042d4132070100,0x4070100190380407,0x100070115407410,0x40380407010007,0x80c2d410000039,0x5407410823010040,0x7210023010042d61]) (q [0x1c1480da1000,0x390080d29000801,0x19c031000701019,0xc11100001c0080d3,0x12a0412008061900,0xa8903e9900080,0x11080c3100070110,0x80d1100001a0080d,0x310000001b40cb90,0x368800c390000,0x38800d1900007b8,0x40761003a058040,0x729005d010040731]) (q [0x130100413a1000,0x80981002a2000809,0x90002a200130201c,0x3820013020040ba,0x1001327008032210,0x1302008022210132,0x8022226040380,0x8030200000983013,0xa900000981023a90,0x67de10000,0x100523610000308,0x40b610002009341,0x3a10004009340ba1]) (q [0x4118040ba1000,0x3d0040ba1000031,0x40bc100002e804,0xba10000001a00be,0x100001d0040ba100,0x4009c40ba100004,0x30040ba100150200,0x40aa10004008f00b,0xa10000350040ba10,0x4008143aa10000,0x928040be10001028,0x74e0a10125008143,0xae10000b50040ba1]) (q [0x86d63c1000,0xd0086c2c61008a06,0x8043721002f06804,0x3741000017804374,0x1000d0086c972100,0x68049721000d0,0x86d634100002280,0x437a1000d2280437,0x2100001500436e10,0x200437a100c5,0x68100322000d020,0x437210000068041,0x3a10000068041321]) (q [0x3808a319000,0x1081c0519000000,0x1ca399000000084,0xf9900000003139b,0x9000010808193900,0x403012b900000,0x4030deb900000383,0x139900000013823,0xb900000104413b80,0x401022b90000,0x410022b90000000,0x229cf900000201c2,0x3990000109600539]) Z) (N (q [0x2008587761000,0x70080c7741000000,0x87c77a9000200818,0x7721003a2e004072,0x908022e004072100,0x72e004074100020,0xc74072100002e00,0x43fa900000217077,0xa900000107c57390,0x38185719003a,0x80c57290007008,0xc574100000087c5,0x7a90002008185721]) (q [0x11a00761100,0x4010040621104001,0x406210008011a0,0x6610802008f0072,0x1006a01004072100,0x1005c96100028,0xf004076100080100,0x42c6101000100407,0x2100c80100406610,0xbe0100407410000,0x11480761008f010,0x407211019010040,0x62100080c8040621]) (q [0x40083e39000,0x7160080d11000803,0x8080c19000003808,0x3f1900073b8080d0,0x900071a0080d1100,0x40300d3900000,0x40300c3900000103,0x3f390000038300d,0x190000300080d190,0x2c0083f390000,0x168c0d290008188,0x80c3100001c8080,0xd210031038080d11]) (q [0xad0a7a1000,0x204477a9000009,0x80721a9000009805,0x27a9000009804f7a,0x900008181003a200,0x133200413a100000,0x988403a900130082,0x597a100150980412,0xa900006281003a20,0x1a0980413a10000,0x980529a90013118,0x413a10000118041,0x3a1000009804f9a9]) (q [0x7010044d81002,0x8038040b41000403,0x8040b81000700814,0x3ac10000038043ac,0x1002d038040b4100,0xe038040b8100070,0x8144d8100000380,0x44d810000039540b,0xc100000081453c10,0x80081452c10002,0x87452c10019008,0x1453810002008985,0x3810000038040bc1]) (q [0x220052561000,0x200525a1010322,0x100322004402005,0x2521000002006f9a,0x900002200413a100,0x22004132100009,0x500413a9000000bc,0x4138900004c00413,0xa10000000067be10,0x4500437a10000,0x1780437c10000068,0x497a100000086c2,0xce100000086c97a1]) (q [0x2c8a7b9000,0x8447b9000000,0x8447b100000588c,0x13a900000588c13a,0x100000208c29a900,0x208c29a100006,0x9808139900000126,0x13b100000400896,0x3900000408404390,0x2096b90000,0x403496390000000,0x2042b900001082c0,0x5390000170840539]) Z) (N (q [0x821e0080c0d01000,0x100040da1000010,0x40d2100410f004,0xd812a04008c0068,0x90802008c007212a,0x2008c0074100db0,0x1004066100460200,0x4072900152300407,0x4900d80100407210,0x70080cdd410020,0x80cdd4100f9010,0x40721003a0080c7,0x72908020080c7721]) (q [0x38042dc1002,0xd038040741000e03,0x8040781000e03804,0x70100000395407c,0x1004501004072100,0x10052161004e0,0x1004072100002700,0x407210802009c407,0x2100860100407210,0x1005cb612a04,0x1004062100c1010,0x4072100bf010040,0x7410040010040721]) (q [0x40340c39000,0x41f80ca9000004,0x11c0cb1000000020,0x3eb900000402c0c3,0x90000058083f3900,0x170083f3900000,0x401c0c9900000001,0xc3f9900000382c0d,0x190000039dc0d890,0x38d00d910000,0x238080d310008160,0x80c3100083f0080,0xc290008238080c31]) (q [0x3500423a9000,0x400844b6a9000108,0x96ddea9000024804,0x23a900040100423a,0x100000400423e100,0x400422e100000,0x1004b6e100000380,0x423c1000400844cf,0x29000000845dfa90,0x100569a10004,0x845dd890000009,0x6ddcc9000400844a,0x7a100000096ca6e1]) (q [0x19008143aa1001,0x9308040b2100000c,0x9480ba1000000814,0x4da10008008144ca,0x10002008744ca100,0xc8040ba100080,0x10044ca100000400,0x44ca1000001004e1,0xa100000c8044da10,0x638040ae10000,0x600040ba10008038,0x40ac10007010043,0xac10019038040b81]) (q [0x102874e0b1000,0x248040bb1000405,0x8040ba1000032804,0xba1000000814e1b,0x1000400814539100,0x84413b800000,0x4413b800000980,0x413a9000001005d1,0x61000000010a8b90,0x1512ab90000,0x264a8d90015120,0x412890000000068,0x3e100000000525e1]) (q [0x8751b1000,0x85a79900004c,0x69813b1000000085,0x31b1000000002e2b,0x90000000bc979900,0x1786c2c5900001,0x786c971900001783,0x4971900000685962,0x590000000030db90,0x35fb90000,0x5b4c1389000005a,0x6013a9000005a601,0x3a100000000335b9]) Z) (N (q [0x8303fa9000,0x2008300d21000030,0x40d89000009804,0x3fa90000118040da,0x100001c0040da100,0x1480da9000e0,0x10040d2100004d00,0x4076100003680406,0xe1000e1000407210,0x4100040721006d,0x10004066100c3100,0x407210007100040,0x74100200080c0d21]) (q [0x82000406a1000,0x41a006e1000004,0x42ce1000807004,0x6a1004901004072,0x1100e01004062100,0x8070040621000e0,0x1148072100830100,0x4066100880100407,0x2100080c80406a10,0x80380406c11c07,0x100407010019038,0x407810028038040,0x7410004038040781]) (q [0x71c8080741000,0x528080d29000801,0xcc0c310007010cc,0xd1100001780c0d1,0x900342a80c0d2100,0x80380c0c1900000,0x380c3f1900073b80,0xc0d0900071a00c0d,0x110000239a00da10,0xbc0d990000,0x178340d1900001a1,0x540da100000008c3,0xfb900000008c3fb1]) (q [0x10616ddea9000,0x27804b6e90000b7,0x80423a9000000831,0xdfa9000430004238,0x900000084413e800,0x1d00423a900640,0x200423a10000021c,0x423a900040084413,0xa800000084413a80,0x150200422a90000,0x680423610000000,0x745e1001a020042,0x3a10000020f023a9]) (q [0x41a00ae1000,0x8143ae1000401,0x43aa1000004004,0xae1000200874e0a,0x10000040043ae101,0x25010043ae100080,0x70040aa1000e0100,0x43aa10000010050b,0xa10000640040ae10,0x5f0040bc10008,0xc8040aa10019010,0x43aa10000010044,0xda10000478040ba1]) (q [0x200040bb1000,0x8020040ab1000820,0x40ab1000401004,0x3ab1000200874e0b,0x10000040043af100,0x478040bb100000,0x1004e1b100040380,0x40b9100000208c0b,0xb100002e8040bb10,0x1d0040bb10015,0x20040ab10000358,0x40ba10000350040,0xbb10004008143ab1]) (q [0x7,0x24429900000071c4,0x2b90000000877199]) Z) (N (q [0x38040da1000,0x7010040d81000003,0x8040d81000051004,0xda10008010040c2,0x90007010040d0900,0x8010040d2100080,0x10040c210002008f,0xd21004a010040d,0x210000010043f210,0x7010040d210007,0x10040d010023010,0x40d2100a2010040,0xd21002a008300d29]) (q [0x178040741000,0xd228040721000006,0x8052161002a06804,0x661000d02004072,0x1000d0080c2c6100,0x68042ce100000,0x68042c61000e0680,0x40721007a0100407,0x2100620100407410,0x5d010040721003a,0x100407210000270,0x407a10008020040,0x6a10008068040661]) (q [0x200593a9000,0xa80593c9000001,0x5936100006c004,0xba10000000046fe,0x10000000040be100,0x1780c2c5900000,0xbc2cd900001783,0x42c5900002703007,0x3900080203006390,0x82003006390000,0x40302c790004038,0x3007190000038302,0xd5900081c8080661]) (q [0x20083013a1000,0x80200418a2000820,0x418a2000403804,0x19820004008300ba,0x10000278040ae100,0x8326fa900004,0x38040ba100600083,0x13890000300040b,0xc100009380423a90,0x10604413a80000,0x8080423a9004f020,0x422a9004f808042,0x2a9000400830b6a9]) (q [0x7010049941000,0x38099bc1000003,0x8046dc1000003804,0x138100000380499c,0x100000001d9bc100,0x230100413a100002,0x70040ba100006080,0x40ba100005f8040b,0xc10000068040b610,0x200040ba10008,0x20040aa10000010,0x43ae10008068040,0xa610008200040aa1]) (q [0x150100412b1000,0x1004cd61000001,0x4dfb1000801004,0x12b1000801004deb,0x100000100529b100,0x1004f9b1000b0,0x100413a100040100,0x429a100000400428,0xe1000001004c7a10,0x10062bb10007,0x100413910000038,0x429c10000118081,0x3b10000270040bb1]) Z Z) (N (q [0x20080c3f21000,0x70080c0d210e0200,0x80c0d0100070080c,0xd0100a201004072,0x10000238040da100,0x68040da100000,0x68040d21002a0d00,0x40ca100001a0040d,0xa10000040040ca90,0x38040d890000,0x40040da10008010,0x40ca10000040040,0xca10000010043fa1]) (q [0x25010040d21000,0x8010040d31000801,0x40c310000010f0,0xd310000010043f3,0x10007010040d1100,0x118080d312a041,0x2004068900007a80,0x4076100002200407,0x6100440200407210,0x12a0200407290000,0x7e80407610000178,0x407c1008a068040,0x721002f068040741]) (q [0x15008c01289000,0x2008c013a12a0401,0x460820004008c0,0xba10015008c00bc,0x100006d8040ae100,0x60c013a900150,0x2030608a0000020c,0x23a900000a8c023,0xc900002300413a90,0x1523010028a0000,0x230040b610000230,0x10192a00000a9181,0x94a0000001182369]) (q [0x8322da9006,0x40083013a1000006,0x1c413a9000010804,0x19a900010602597a,0x100006783013a900,0x8f80419a900150,0x83012a9000d0200,0x41922001a0083013,0xa100001e03013a90,0x83129a90000,0x831d3a9004f008,0x3012a9004f00831d,0x2a9000000830f9a9]) (q [0x4004dea1000,0x2008f013a1000001,0x62761000001005,0x29a100000400498e,0x1000801004986100,0x1004f9a100000,0x700943a100000100,0x698e100000000943,0xe10000010062ba10,0x190100523210000,0xc80943a10000000,0x99be10007010046,0xd410007010041381]) (q [0x580565a9000,0x1d00429a9001502,0x428a9000006804,0x296100000000687e,0x100003500429a900,0x2480429a900000,0x85165a900000098,0xca7a100001708403,0xa900000100527b10,0x1004f7b10000,0x100539b10000108,0x803b10000108080,0x33100009080803b1]) Z Z) (N (q [0x80200934072100d,0xc01004066100c402,0x40729000001006,0x696100070080c0d4,0x10000040040ce100,0x38040dc100080,0x10040c6100190100,0x40d210007010040d,0x41000d0080c0d210,0x340080c0d210008,0x80c0ca10007008,0xc0d8100070080c0,0xd0910020080c0c21]) (q [0x8010042c71008,0xf010040731080701,0x40711000701004,0x2d51000411808073,0x10000118082d7100,0x1005c76100020,0x80c3f3100070080,0xc0d11002a058040d,0x290000058043fa90,0x170043fa90000,0x40040cb10000010,0x43fb1000b010040,0xd210000038040d91]) (q [0x4d005cd61000,0x1000413a1000036,0x8046ee1000010005,0x3ce10000618046fa,0x10000100053ba100,0x38046fc100000,0x20046fa10000008d,0xd3ce10000070046f,0xa10000008dd3ba10,0x8dcddc1001e,0x83013a100040f0,0x423a100130f0041,0x3a10000000052fa9]) (q [0xb60040ae1000,0xb10040bc1000400,0x8145381000102874,0x52c1000e00814538,0x1000102898538100,0xb28040ae10000b,0x20040ba100040081,0x477a100047a0040b,0xa10000af8040ae10,0xaf0040ba10000,0xae8040bc10000008,0x30f7a90044020041,0x922000002031e1a9]) (q [0x108080321000,0x9080803a1000267,0x80413a1000001005,0xcf6100150100412a,0x10000010068ba100,0x1004376100000,0x1004dfa100080100,0x412a100000000437,0xe100000680437610,0x400412a10008,0x100436610008010,0x4dea10000040043,0x6e10008068043661]) (q [0x1d3b99000,0x698041389000000,0x681e1000006806,0x3561000005804f7a,0x900000580629a900,0x1082c03a900009,0x202c03a900150580,0x412a900000580675,0xa900000580529a90,0x5804f9a90000,0x58066da90000610,0x429a90000810042,0x9a900008280429a9]) Z Z))
def p10u2d6:=d2 E 6 166 59 (N (N (q [0xe200081,0xa035020080230018,0x401523010020304,0x8008070080c77010,0xe010b0ee8200,0x8021f1dc84000,0x38040c3b8080080,0x72e004070100000e,0x18e80e0200001c0,0x20615c0400003804,0xc35808000070080,0xc0d0100000008008,0x19420000000e0103,0x6040000400802061,0x800007010040d01]) (q [0x10020092,0xc420000204202008,0x8400000020024b50,0x8000080680496210,0x8108054200,0x1c040128c04000,0x1081c04018080000,0x3804a381000000,0x2103807020000844,0x60200c8400000138,0x21d508000440083,0x13210000000c788,0x2712000034020c04,0xc8400010808020c9,0x8000080083012a1]) Z Z Z Z Z Z) (N (q [0x72a81,0xb020000200468030,0x8400004008021f10,0x801007010040c010,0xe020087e0200,0x1c045503404000,0x11808021f9080000,0x8008300d21000010,0x106018420000080,0x20c0fc8400003804,0x1806808000600100,0x40d0100000023008,0x7f42000000045203,0x484000001b402065,0x80006d100040c21]) (q [0x70882,0x7300000000171122,0x6400004084040118,0x8000210580803210,0x4207010062200,0x4223014c4000,0x132954c80010,0x3220041321000000,0x2f0092f020000bc0,0x21b0b10400017804,0x364b8080002f0680,0x4970100001a010b2,0xc4820003141a0104,0xc84000000042209d,0x400000200bc41381]) Z Z Z Z Z Z) (N (q [0x2080010600,0xc42000020020c0b1,0x8400403804180380,0x800007008302d410,0x4c08070080e0200,0xbc020303404008,0x380406060080000,0x70080c3f0100000e,0x550181a020000005,0xe010360400017834,0x206808000080680,0x40c2100000008340,0x194200000010010f,0xa840000401c02064,0x800000038043f81]) (q [0x20,0x420c1c8000001081,0xc19190000000008a,0x7370000000420208,0xce00000002022095,0xc00000004044deb8]) Z Z Z Z Z Z) (q [0x2a0400b2,0x512000000100c0f8,0xe40000001c181f8c,0x8000081c8080c210,0xe390101a0200,0x20160103084000,0x5808021f9080000,0x7058040d01000010,0x20087c6200001c0,0x4010fc440000008c,0x41f9880002f0080,0xc2c410000002f008,0x59820000bc1a010b,0x10400003c780203a,0x801004008300621]) (q [0x700a7,0x9820000000e014ee,0x40000f0042209d0,0xa8052e890,0x200a5f4200,0xa808023004a04015,0x200460054080000,0x312fa900002a,0xc18025120000006,0x1104ea00000a810,0x6011448000152300,0x4128900000046060,0x26520000548c0406,0x280000011808119,0x48000000a9182349]) (q [0x2112982,0x74000000022091de,0xa00000040c0209d0,0x8000006280413a10,0x21118074200,0x20260104a84000,0x404c026f5080001,0x3038041381000000,0x1308827500000009,0xa1104ea000000264,0x295448000040100,0x4a8a1000004012a2,0x554200026404012a,0x30400000030a8955,0x48000004c830a8c9]) (q [0x2a010882,0x550000034080108c,0x840000d0042209d0,0x1e04413a80,0x108a535000,0x4225b04aa0000,0x8f804225b5400000,0x844f9a8000004,0x108827400000200,0x80108a8400004100,0x211508000000400,0x69ce100000807008,0x4702000004226704,0xca00000047c0211d,0x400000108bb81388]) (q [0x1001061b,0xd4200001c020c04e,0x40000000422e9d4,0x4f0084412a80,0x9e0108ba55000,0x24e012daa4000,0x42337d400006,0x8441388000000,0x1089ef500001100,0x80108c8400032004,0x2209d00000003884,0x413a800000021008,0x4750000004220965,0xe800000033c2209d,0x4000000008462da8]))
def p10u2d7:=d2 E 5 24 44 (N (q [0x2101004232008008,0x4412a00800844dea,0x70084413809901,0x52a81004c8312a,0x8915010052e81000,0xa8312e89000025c2,0x3a81518044128815,0x2303012090023044,0x1328152301022090,0x8008303e21070083,0x3f01070087c7701]) (q [0x40842,0x238001081c231808,0x1080418212103804,0x1901440084413200,0x7884413880d0084,0x41320000096e2ca8]) Z Z Z Z Z Z)
def p10u2d8:=d2 E 4 4 42 (q [0x2042010888,0x21038042300002a9,0x708a215230441208])
namespace Cp8u4d5
def R:=h7 B p8u4d5 (fun _=>none) 0 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d5 i n:=d1 gh ok
theorem a0:R 0 8 (p [0x824005c158924858,0x924b3394a6452940,0x2d2294c8a52805a4,0x412002e0200351,0x90140d6241241012,0x241014010d405494])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d5
namespace Cp8u4d4
def R:=h7 B p8u4d4 p8u4d5 8 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d4 i n:=d1 Cp8u4d5.safe ok
theorem a0:Q 0 [0x4a6d12041cadca2a,0x6692020ed807f619,0xe4a40944aa415304,0x906d2630080d180d,0x20a4456500c01f04,0x4834362495a94495,0xa020c20c00b80870,0x8307d000c40010a4,0x188030310160202,0xe00000d511310000,0x17008305a0628881,0x1c46704440000c26,0x20003482d0308111,0x98ce0990a9249289,0x24a04921604a20ae,0xb2488cd35c339202,0xe19cd3546698e99,0x1d9282051529020c,0x54c98660400020c9,0x3d2012085482c8,0x419a0800a451042a,0x512810c6a431a810,0x1e0a0124ad4824a,0xd5408c0038658e40,0x78283c12c288961,0x42bac4b0a0800705,0x4490000104340006,0xd40145020811c441,0x324004821520001d,0x20898a010419041]:=by decide +kernel
theorem a1:Q 16 [0x6a3,0x20281ac5013e017c,0x50f807e0b2c20d24,0x921624ad4901ba49,0x2495296752a92a62,0x4ca40445ce89fd01,0xba04f4238cb52991,0x4a500b498b9f1ebe,0x3a7040be003c65a5,0x24094805e8105042,0xc826826208326322,0x4ad2acc92b483009,0xc15304aa142562a5,0x2492402492529352,0x48042a8252929204,0xa402740828216410,0x4c41064c60800824,0xc24d742f0bfec182,0x10f39801e001a818,0x48a35fc0878a1f02,0x1c1e420d25124900,0x92dd13fa85a6bf42,0x39cc529926952016,0xc96f8f5f0bf8210f,0x1e732496610d57,0x189ff1ebec182a1,0xf197394124101225,0x47033e00fce4141,0x8f5242a49242a012,0x7524924924846328,0x10c31b925871f1d3,0xe17f0433e003c00f]:=by decide +kernel
theorem a2:R 32 7 (p [0x104904,0x4895883819f00fe,0x438201e10692482,0x492519438e80dd42,0xd20d08e007a48249,0x3282483409e9afd2,0xd08c20c2028021a,0x80a92910700be043,0xc0cf0401c20d256a,0x4854900922e7496e,0x871d20d08e003840,0x50043501525248e0,0x13cddc0cf05063d0,0x412002e026037c7,0x4fb06081fc65c00f])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (s a2)))
end Cp8u4d4
namespace Cp8u4d3
def R:=h7 B p8u4d3 p8u4d4 39 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d3 i n:=d1 Cp8u4d4.safe ok
theorem a0:Q 0 [0x880a8092443,0x1a80c6a00a932e3e,0x9ea1ef5925bc53c,0x4e0000493500012,0x4006ba4115960199,0x5fe24ee0b09e2139,0x4a7ad0d0a9249209,0x24921aa4920a218d,0x2bfa747493bd213b,0x42665e2bca0aa44a,0xd2a45654ad2a02b6,0x9152bf5527d52772,0x426a94d509e29a15,0x2492412494492510,0xa90516a6e2cd299b,0x4335abc1608e3313,0xf000030988000d20,0xd40c2082601eccff,0xf460356701827a8d,0x9708ac0188030800,0xd40d200308209806,0x8af2ce4ee0356701,0xb33a8c65e1158031,0x2220b40d400419,0x8801110222064062,0x8e5b0980c0fc062f,0xe3b15c25b34d34dd,0x7151e32bccd34d84,0xd5190e53411f5854,0x70ca680c7607f29b,0x2a8c44a320489282,0x84a32015225b678a,0x7a87bd6496f14f7a,0xc4008882d03500,0x1066200444088819,0x45964078b0370980,0xf5603f98ecb70fa9,0x2652494495a92502,0x49449448b2cc3b30,0x2f09c2cb8465e1f4,0x62b4b01068b2b52,0x25654a615395a31a,0x419551c020d0980,0x6e30c05e483a1bb0,0xf43760275105195,0x120141405190500f,0x82b08f00be25ee49,0x39e29e0274932924,0xad45256a4807d020,0xa4922926515088c0,0x1c27092e1e61158e,0xcb62902834000410,0xd028a41a2b0c0a05,0xb02e0171480041,0xd9403c0a0410d02,0x9200e202c3b0dc03]:=by decide +kernel
theorem a1:Q 16 [0x8549249049,0x2490d52490485162,0xc8d33fa7474a83d2,0x48f684c0bfdc1015,0x95a50575095a50,0x3021c15244a95fab,0xa3549dc909aa1354,0x5f013c036336121,0xa06c6023602614c5,0x766ad0d56af2417d,0x5a1aa4bc53924466,0x9ae19c901070ce69,0xaa334c74471c723b,0x28f160fe93ea35cf,0x1d81f80c96031580,0x184c40006906a0,0x610238e304c03d98,0x3be8c06ace034075,0x19ffc3ea5268aab9,0x2252a8d0e2b554cc,0x565595b268ae2703,0xfc562a0ee483a2ba,0x555551ecae955541,0xbd55546acc06c64d,0x8018d808d8098531,0x545757d6ab57922f,0xeafad5e714e48338,0x8cd35d24941070ce,0x688cd34471c72386,0x79468afeb27751ae,0x78ec5fc07c80c560,0xc40184006a06900,0x18408e38c1300e17,0xca8380d59c07ca8c,0x65e1f52493292492,0x42a4932928080419,0xc16c16c02f817f45,0xb47324a692652495,0xa8a4ad49033a0414,0x924524ca29167184,0x51cb6138415e1e61,0x2d8efd000068c46a,0x310448400017c1a2,0x106824c0c8344235,0x1082200615182788,0x64a0d80304063b05,0x7928d60292652494,0x495a925024944944,0x8e38c2cde8309c20,0x9f0b33bbec22b499,0x4924804924a27524,0xa008297f2bf0decc,0x368ae1b66f0dece1,0x1580001043400060,0x6814502083019c13,0x4b8b94272fcc865b,0x518079b434804821,0x520941066820a492,0xff0ffe4b3c41e02f]:=by decide +kernel
theorem a2:Q 32 [0x188010140,0x3100606202c5e79,0xcf149c02f8ad924,0xb07342a4924a2492,0x81242a8128a5a8d3,0xe734e66d6cd52764,0x11c1627e00006131,0x1a4168184104c,0x3a27407a6701e0e,0x104f01b2e1f40000,0xc4000000d0060620,0x2c5bf905f149c0bf,0x8bd93c8398031006,0x1001a81a40061041,0x300e17ca8380f070,0xb3380c65e1f524ca,0x492892b524a04928,0x928a1119df923c28,0xf0f2ea0e1f524ca,0x492892b524a04928,0x928a1d999784e13f,0xf8465e14180fd492,0x892152493a924921,0xa914d6cd22ba2d,0xa5c7423c53499492,0x4ea112492c9d4927,0x744eba0110a08f2b,0xf0de2c368ae1b147,0xd88c062b4994924,0x804924a27524a04e,0xba104d2e67e1bd98,0x6e161b1186f670fb,0x92c2c8961645654b,0xb015b00148a94d5,0xa1abeb24b6a84d50,0x17c534a081454a40,0x8315326198100008,0x324097c11f81ff7a,0xc92dc00748048215,0x20b2106682002923,0x4bc0779cc3bfc65e,0xa20854a250218d48,0x63502025c140611e,0x9e06fdc9273c53d,0xea48549248a690a9,0xa9520249241b492,0x4924823d249a5d24,0xa948361254a42309,0x54a9492490a12492,0x4354924284851410,0x46087d4afed49fb4,0x9dc3613a42606e2b]:=by decide +kernel
theorem a3:Q 48 [0x2b1256999256,0x9888cc1814e0a982,0x550a122b5e8c0393,0x5e8fad12775405d,0x5e64934d34b24546,0x73486d288ce69a69,0x95d9f70b7de6da77,0xb75fce500f970694,0x9028a99029d020a5,0x30cc682620832685,0xe4cfdeb279800e00,0x4d31035002ba00,0x156440a880069fe0,0xb657849df109bef9,0xc736a94952924124,0x924354ad59529020,0x85aa7fdab6f693b8,0x6f37484f77cc9a2a,0x33564d350604f832,0x4cacd72b3544ddd1,0x8072549d16af4706,0xa92d5e41a0002080,0xc20036a20575104,0x129bbcbccb9b21a9,0x3bedabcd13f92495,0x19a619c813f01074,0xd35cfb9a64723b28,0xcddd33d6dd46b9e3,0xb6070192c07ca492,0xa52492492a524a94,0x250102de0262b62,0xf68b68e64813a490,0x492a52493a924821,0x4a3a74bce96fd16d,0xb7a11839a4ca492,0x402492513a925004,0x134b99f86e89c370,0xb0db3786f670fa02,0x405012028868480a,0x44814a1d3c86790,0x5e0b6026480b8398,0x18434000d1a01,0x45030836220da53e,0x79469e5bdc25b218,0x79b5b4804821520,0x9413141052469788,0xf39083805e00004,0x90d00012400d1a91,0x2aac12b2feacae6,0x84c161394e66d6d0,0xa9249209249206a4,0x920a218d33fa699e,0x95071427484ceffd]:=by decide +kernel
theorem a4:Q 64 [0x20868000da8028,0xa0410238882694d7,0x284e5e486735194c,0xd13f006a220281aa,0xaa077c0e7813f041,0xc10ff003e00006a8,0x89880007f804182d,0x3144408e2338222,0x31470dfd180d81c,0x607e3b25c25b492,0x162493a9077a4924,0x85131aaa3df46ee9,0x79d6cd07ba11aa4b,0x4924a0352490a804,0x928132820a935d37,0x3a4dde93e7771668,0x9fa483bd24932224,0xea49689085240118,0x7c33df0d9bb86f1,0x61b1470d88c064b8,0x92b4ab324ad20c0e,0x7054c12a85095889,0xefa300e4c33a3434,0x746a80baa4b54a49,0x24804924a526a490,0x85504a56b73d427,0x6e6c375bb686689f,0xa52409481ce81050,0x42c82098820c98cd,0xc3c99f81fc90df80,0xe9254a4a941254a,0x49049654a40820d5,0xa9efdab6f6a4f86f,0x47484c31c972d94c,0x9269a59a586ca653,0x87295435e5bad86,0xda19f269a6961a48,0x63cd310e43a69555,0x1e96579e946101a0,0x6034115940302fc1,0x120d318ac2d52775,0x7064ded5f5abce02,0x7000d408158a057c,0xa7813f02fc10b70,0x3e00c401aa22003,0x5016e01060011102,0x388ce0cc444070be,0x73603607018bf8ef,0x984b6925124a9490,0x57a492485131a96b,0xd1bba5bf48aea168,0x46af293282bd2490,0x8924964ea7508524,0x1da169fe1b3770d,0xa2b86e161b1180f9]:=by decide +kernel
theorem a5:Q 80 [0x12492092a524,0x9529212f4924a3a9,0x15fa0f750b42de97,0x1d08f013a4824932,0x82422e83bd057a12,0xf424e007d2652424,0xe9201249289d49d4,0xa04eba215116ee61,0xb1470dc2c3628e1b,0x11c25b0000249a80,0x920068d20d6880,0x6773c7360b1a7c42,0x72807ea19e854924,0x90492512494a5241,0x2b6a34d668079a19,0xe6e0c175b19d0c20,0x28021a80a929045e,0x73c0a7810e088f8,0x1f48009042a4008,0xfa0411314021020c,0x820c2dc0df9cc2d9,0x200e9242a54a4921,0x5211749249080548,0xf7d2d7a3a7453457,0xe846a80ba492a521,0x45112492d13a9209,0x20b696db9db0bb4f,0x9c378ba4d72807a4,0x85492117490093a9,0x24924e84a25c350b,0x411e8b7001d0a924,0x85482492481a9215,0x2090b4c428209b73,0xa7474e6e90986c26,0x5b2da4924968a949,0x2412152412ab619d,0x29ff4b2fd257f69a,0xe9b98cc2692492a5,0x442a42a494090a0d,0x490110a7be2a7f8a,0x57e2dce462334278,0x2585112c28575896,0x141021e0a8925646,0xa86babbb24d3d529,0xaa13dea400482152,0x43d020898a0104,0x19041923818f3770,0xdc92d8101a301a4,0x1488aca01820e089,0x686c543dd5d1ab8,0x326b6ad0d525e027]:=by decide +kernel
theorem a6:R 96 2 (p [0x1049,0x40489412f810f04,0x1e05f8226e007d24,0xad4a24ad0049c08f,0x80ff016e04dc101f])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d3
namespace Cp8u4d2
def R:=h7 B p8u4d2 p8u4d3 98 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d2 i n:=d1 Cp8u4d3.safe ok
theorem a0:Q 0 [0x24994925,0x1256a49409251251,0x22cb3089b88f87fc,0x21bf085fc22ae031,0x4f49d492428e8541,0xb428c9248542aa50,0xaaa0da48541b54a0,0xdab906c3627e8368,0x368361b1370802d0,0x6c02d06c43d25e07,0xb381c2e0663ed315,0xa580834595a912b2,0xa25e15395a31a041,0x9551c020d09824e3,0xc23e483a1bb00f4,0x3761175443d50d75,0x794d96d5a92495a8,0x556a14249256a155,0xa8518a490a8554a1,0x4241ba441d0aad42,0xda1fe4a565568d55,0xf7c525d9d1b289f,0x30980f8af6d81ca,0xebb1565d8aaa3db1,0x28aa1df8d55478d5,0x70cc1caeba1565d0,0xab811d80c39f42aa,0x8c185461bea82aca,0xaeaacaacb63d986b,0xe8ec6e7ebb0a7698,0xaf6ca3c0e575d8ab,0x2ec55db3ec94550c,0xfc6aaa3c6ab81cae,0xb8d565c6ab811d80,0xc31f42aa8c185461,0x7ea82a80d5d5501a,0xb2d8e17ca27d8dcf,0xd777b698ad24ea49,0xa9954a641493292,0xb742a750a092921,0x50aa9428290a9d54,0xa74140ba0309f4e8,0x841847615e0b31f2,0xd84c1614e0bbdaec,0x5692652494495a92,0x5024944945084b84,0x3837c20af0827c21,0x3e03027145498a28,0xa286c594d145145a,0x459456d8a2d21b94,0xd0d86c25c161b058,0x6de7d25d1ff168fe,0xc5e8ff34fb311acc,0x562902834000410d,0x28a41a2b0c0a050,0xb02eb41a0010436,0x508f028104340b80,0x43c058761b81fe57,0x9f96872ccfb8cb60,0x3e00e2b0c5145145,0xb45d45145145b45d,0x41dc5145a45345b4,0x506f218ba8339e3a,0x4b9dbb3b9dba27a3,0xf84c2613298acd34,0xd361c65c65799a69,0xa0bc5466ca682fc3,0xcb0ca6a8e105796,0x1975fde2e86ceffb,0x7a75a703fd592d66,0x2b34d35e66c38cb8,0xca69a69e382f1519,0xb29b09b29b29aa38,0x413c07080f5fdb17,0xccfa27fede9d69e6,0x5cdbf9598ac51454,0x98a28b4b20364516,0x5628ae8a03058a2d,0x2280c5a5d01bb08e,0xc11d6734e5b09acc,0xfd6732e5b3199b8,0xae4803920335319c,0x6c66419c84a380de,0xb807059019a982e,0x360a0cd4c771b1d0,0x4770817c7700c174,0x604ed3d980f84da,0x7ab699b7aecb628a,0x2a4c514575935914,0x5958a286d9017145,0x15d14d15d74d7476,0x1eeacc4600e1359,0x92d67c99b98c562b]:=by decide +kernel
theorem a1:Q 16 [0x29a69a,0x59a6d3b7a71a69a6,0xda6da75a43646f4d,0xb4b4e9b597db3a9e,0x3b354eb6f2bef1ec,0x4f3efa36773b7099,0x1792c6106c460241,0x8d0410f8204c2954,0x83d51ff5475c9167,0x5433d5227c02e00c,0x401aa220035043e0,0x1060011104198888,0xc81c7bc77c0638e,0x30c71d90bc201f4,0xd2ecf4d241f4db4b,0xee5a69b69b697dd2,0x9de1b2070ddb482c,0x361ba4161b7dbee1,0x6daec4ea9ec4ef2f,0xb62f47f11fef996,0xca64b24d34d2c365,0xb25a4ede10e52a8f,0xfcb75b29934d34af,0xb1f786923df34c43,0x90e9a55547a5d2be,0xe16fb6a74ffbdf33,0x3f2803d276f4d34b,0x34db4e34d34b34db,0x4e23cf486c77e9b6,0x969d36d2fb675b6a,0x9db5e57de3d89e0b,0xd13d13cedc27bbe6,0x59406337d8cdf72b,0xeda1e5218cc75e57,0xdcafb9473c7638e0,0x35180df603518cdf,0x6337dbef5bd53da9,0xde3f63dbfdcfde9f,0xf64bfdf292493292,0x49242a493294040d,0xb81a702fe059d05b,0xa1bf2405d24ca492,0x892b524a04928928,0xa11af197187845be,0x115f7427e1027a69,0x767a691b7a6da653,0x69a6da6da65a53be,0xd0ddb4ca686c6bc3,0x60b0d82c36aff06e,0xc4ef7ec4ef2e63f3,0x4e8fe235998c0a05,0x68000c21a050283,0x45618140a069c0ba,0xd843000c21b28cf8,0x140c21a05c32e21a,0x1dc03c43955fe5ad,0xcb7b2d96dc600e2b,0xc5145145b453451,0x45145b453463c514,0x5b45345b461c5945,0xd5a678f06e76f3ee,0x76f05e1309a3f84c,0xe66334d34dd7151e,0x32bccd34d17f3546,0x4394d177d6151c32,0x9aa316f86536551f,0xedefeb73effb6ff0,0xa703f5a725accc66,0x9a6bccdd7151e329,0xa69a78e2ce6a8c87,0x29ba9aa336535462,0xbf080cd01a8ff6f2,0xf7b82ffdb7fdee65,0xd69f95998c44a320,0x48928284a3201522,0x5851f097e0efc19e,0x485be07fc02e00c4,0x8882d035001066,0x2004440888194596,0x40627e24e20e030e,0x7018638ec11e100f]:=by decide +kernel
theorem a2:Q 32 [0x92652495a8a4ad,0x49183a0414924524,0xca29167184bbcb3c,0xabe126f8485e1047,0x1d807a4904921524,0x93a917ba48082a2c,0x744ce883d0dba147,0x45ff805d265245ee,0x9201249289d49d4a,0x10a0095b94f86c9,0x5c3640e1b13f0d97,0x7c201f82585112c2,0x857589614105ae0a,0x89254b1d524f547f,0xc91a7544bd50f7c0,0x2e0000410d0001b5,0x5140820471104d,0x295fca5cf28fb90c,0x67d4611e696fa400,0x48215200b5d02089,0x8a010419041856f0,0x8fe0f7c12724b3d0,0xaa915868554aa50a,0x8b1d0a259aa4924a,0x9b4afd0b952924a9,0x42e88add2a50a12a,0x506c2d2a96de1db0,0xbb55fc43de7e5007,0x249a80009200,0x68d20d68806654f8,0x8f382c63f1077949,0xff524742a4921520,0x9249206a48548288,0x504134a7e9237a47,0x7e91070d95794780,0x78a28a28a2d254e2,0xca2b0c5145169a65,0x34529f16d14d16d1,0x4d165c656b6f2b6d,0x795c1ba4ba4bc8c4,0x678e13148141a000,0x2086814520d15860,0x50280581714b8a40,0x2086ca4fe050208,0x6814928f10161d86,0xe01cb23948be5ddb,0x8ce603e53020d8e0,0x20a641b10413b820,0x4c295499d524f547,0x5c917f543bd5287c,0x2e8549249049251,0x2494a52412b6a349,0x7cd27f3491cd1cf0,0x58bb8cc17c0000d5,0x1131000277008305,0xa062888208880c95,0xc8fc8dc0638e030e,0x71d937c201f4d34d,0x24cf4db492fbee5a,0x69b4376d2fb94364,0xae1bb690586eda41,0x61bd5f7fbe1adbb1,0x3aa7b13bdfecf168,0xfe23fd92e5b29924,0xd34b34b0d94ca610,0xe52a927cb75b0db4,0x91e4d34d2c34923f,0x9a621c874d2aaa3d,0x2caf3d2bef86fb6a,0x74ffad86bd0e5007]:=by decide +kernel
theorem a3:R 48 2 (p [0x28821528940,0x8635218d40830f05,0x18bff07be287c44,0xe48dfe07fc02e925,0x6a41256aa0bdc16b,0x8277043e0c3c1307])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d2
namespace Cp8u4d1
def R:=h7 B p8u4d1 p8u4d2 50 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d1 i n:=d1 Cp8u4d2.safe ok
theorem a0:R 0 10 (p [0xa20a32a2402,0x8280a320a1870561,0x77c2cf849f07b921,0x8f823f0c7a499492,0x56a292b52430e810,0x5249149328a845bc,0x55c4fe1117843be1,0x871d8bf8a2a4c51,0x45145dc594d14514,0x5a459456d8a2d21b,0x94d0d8b786c161b0,0x586c53c4dcbfc43c,0xbfc39cbfc2dc1dc0,0xfd6600e290283400,0x410d028a41a2b0c,0xa0500b02e167148,0x410d9457c0a041,0xd02922ae202c3b0,0xdc039453e5107943,0x7dc615e0de06e2b0,0xc5145145b45d4514,0x5145b45d451c5145,0xa453450d89f8a431,0x65b491c4dc8dc3fc,0x8dc35cbfc29c19c0,0xbc4bc01cd34d361c,0x65c65799a69a0bc4,0x49cd94d11f861961,0x94d1d88bc32c32eb,0xfb10f1070fffd867,0xa1384f82f813acc0,0x1cd34d799b0e32e3,0x29a69a48e0bc43dc,0xd94d84d94d94d1d8,0x77c2038407afec39,0xc37c35ff619e84e1,0x2e0ae03eb3007145,0x152628a2d2c80d91,0x45958a28638a0305,0x8a2d2280c5a5d01b,0xa030bf756616e15e,0x14eb309f5984b827,0x80b8db803c900724,0x66a6338d8cc8339,0x947047c1700e0b2,0x335305c6c1419a9,0x8ee363a08ee10878,0xee0182e80c1fda60,0xee0de0ced305f698,0x2baec13c5145498a,0x28aeb26b228b2b14,0x50db20314515d14d,0x15d74d7406e823ac,0xc0fc0dc0bd6604eb,0x301f1b701700f007])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R:=h7 B p8u4d0 p8u4d1 10 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d0 i n:=d1 Cp8u4d1.safe ok
theorem a0:R 0 1 (p [0x28a2a4c51,0x45759359145958a2,0x86d904f14515d14d,0x15d74d747608eeac,0xc0fc0dc0bd6604eb,0x301f07701700f007])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d0
theorem close8u4:¬b9 full b4 (b7.p6 8 4):=Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d6
def R:=h7 B p9u3d6 (fun _=>none) 0 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d6 i n:=d1 gh ok
theorem a0:Q 0 [0x15,0x4800154800aa4150,0x324954954925524a,0xa2fe980002a00015]:=by decide +kernel
theorem a1:Q 16 [0x2492,0x8924148249154965,0x94922a1241248001,0x115080002a00552]:=by decide +kernel
theorem a2:R 32 1 0=true:=by decide +kernel
theorem safe:∀ i t,p9u3d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d6
namespace Cp9u3d5
def R:=h7 B p9u3d5 p9u3d6 33 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d5 i n:=d1 Cp9u3d6.safe ok
theorem a0:Q 0 [0x4900924082,0x204482028021a80a,0x9288248202448002,0x88904c02422410,0x1144924001824124,0x4d5011200412418,0x900104980007007]:=by decide +kernel
theorem a1:Q 16 [0x7c21000170,0x914918a532454a01,0x60ac8a532294a016,0x90436410d00082e8,0x80f1312490259240,0xf00f0001e2600]:=by decide +kernel
theorem a2:Q 32 [0x6a0440503556201,0x13ab000000007c4,0x17114a644,0x331152880a045593,0x5880000002314902,0x48a28401f811464d,0x64520891450802f2,0x4519359244a528a,0x410a123224a94a95,0xa949241248a20dca,0x532294c410a16912,0x94c9114821424644,0x9254ac95292c9245,0x106e080a10162494]:=by decide +kernel
theorem a3:Q 48 [0x35002ba89a8011,0x4600575441155469,0x1500be00d4640503,0x5110b4003508a007,0xe22310b400151350,0x228c009eaea208a,0xa495a90b12b44c00,0x1108924815d288a4,0x9e10a924811e24a,0x480fe2451006a00,0x550a40d620370275,0x648a817c1159d103,0x7caaa05eacf95542]:=by decide +kernel
theorem a4:Q 64 [0x125502070,0xfe005c60d104f09,0x2425a92280892495,0x13e01dc60c04ba2,0x8e9254103806f18,0x3011e881f84004b8,0x46a10d40047886a4,0x5145142a49206849,0x2829a90342288000,0x43801188000fe8a1,0x680003be10d00037,0xe102288145d80120,0x12002e022a245412,0xc00001a801546214,0x806c406a02a26a00,0x351460a551045405,0x419d249242a29000,0x228023803588c42d]:=by decide +kernel
theorem a5:Q 80 [0x4a,0x4412452085830112,0x94c88661454a28a0,0x859a508a326b1000,0x3514804904fc493,0x2924991244924829,0xc4a524b44822c8c3,0x3006a24406aaa124,0x1119040979a50889,0x3582206818813542,0x418888c82047c991,0x126b2492cc21aa89,0xa841208540442212,0x440d800020024005,0xc209349a6d21b300,0x209041701124a80a,0x7010e007c60d1057]:=by decide +kernel
theorem a6:Q 96 [0x40500435015,0x250240509014406f,0x8a49142a4928924,0xa057a42a89146455,0xc1240af811004151,0xc101401350854945,0x82c2680d46249042,0xa816405440402012,0x49053a4b24904fa4,0x92924420991012e8,0xc9221049022023d1,0x9000064800870064,0x80001ff6db2201dd,0x1c96db644037a392]:=by decide +kernel
theorem a7:Q 112 [0x248d,0x4900932a24920804,0x5002021a80a9289,0x6417f14417eebeaa,0xb6b482dd20b74a49,0x240af9928920280b,0x1402151484d5048a,0xa100100854914440,0x8741228840500435,0x152502010085091,0x44407f402451080a,0x1014435015250009,0x144077480a8a491]:=by decide +kernel
theorem a8:Q 128 [0xaa42103c0af9ca,0x283095e0055281df,0x398ab4506125c00a,0xa5081e73039d1418,0x4af122ae09441207,0x3cd2845110545141,0x240240489067e003,0x5c2dc33c09c2a964,0x948964037e441ae1,0x9e00004e0063a0c7]:=by decide +kernel
theorem a9:Q 144 [0x1246be,0x18f1348049042a48,0xa02449242a490890,0x7ba4924a28a53245,0x294805a4490a9077,0xa490a92422894a64,0x52942053483092a0,0x2a105494529914a5,0x81690d880aa2d4a,0x9839e4c8a46294c9,0x34a84142c9241af2,0x4573bbedda283810,0xf007e48ae91e7674,0x50701fe00b80154a,0x7bc55ce51418497]:=by decide +kernel
theorem a10:Q 160 [0x33c0491a9240000,0x55124a329235246a,0x4001526544994929,0x8a1048300b0024c6,0x4810012410004d62,0x483ffd567440df61,0x185f81787fa2f949,0x51265216ab23e18,0x8c45c47ea492483d,0xd289241de924904a,0xe1b6d1181ce8ed92]:=by decide +kernel
theorem a11:Q 176 [0x2483,0x5668aab125efa1b,0xe4b99a0d24aa0004,0xac0d7d005b840ce0,0x1a8190140d64492,0x1171074182f8a7fa,0xd46405035885a0,0x1a8c80a06b101a2]:=by decide +kernel
theorem a12:R 192 11 (p [0x10,0x1e0412002405016,0x29042a0854511354,0x26a91444c2012002,0xe024d40104820b80,0x800080440135426a,0x9148240200091200,0x2650088026a8088a])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d5
namespace Cp9u3d4
def R:=h7 B p9u3d4 p9u3d5 203 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d4 i n:=d1 Cp9u3d5.safe ok
theorem a0:Q 0 [0x18,0x4068c3020aa01ba4,0xc22b2806011c1124,0x92010490dcf2020c,0xd4e9808e3080020a,0x8863528940863521,0x8d403f00379da012,0x480080352a80447a,0x4805e10022410aa4,0x9866940863502004,0xe0a00080d180d241,0x159403003e08926d,0xb04478180d045650,0xc00b82248807e02,0x4902084910020404,0xa88164240009d48,0x8100013140098a,0x101440a000dc0008,0x802f16814009c004,0x1766268008801f00,0x880170c820b28515,0x24854824928924a2,0x1520a2d400000100,0xc00f880ab16130,0x7fac00e5bf400e0,0x8408288408408501,0xa041000c40c263,0x8006906a0610413,0x291280c4145102a4]:=by decide +kernel
theorem a1:Q 16 [0x2242092619,0xc40831530400020c,0x9004e941028a9481,0x64c3302006020c8,0x4f1a6986041c35d,0x35334901076c047d,0x2488cd35c3392020,0xe19c19cd6946698e,0x88bac668a3b0cd29,0x12481534130cc100,0xc8941028a9481062,0xa64c330200010648,0x4f4804821520b21,0x668200290241002,0xcc20b20800a4d92,0xc28c96142bae4b0a,0x802b8281c921208,0x248a810582483600,0x308330001b582d,0x140c2045d78c1b24,0x482152000ae810,0x44c500820c820a82,0x50188280400c051,0x9009ea20854a2502,0x18d4863502009e0a,0x482110080c921a,0x2619882619880144,0x18a409d4a0214106,0xc541b140802782a4]:=by decide +kernel
theorem a2:Q 32 [0x37830,0x4211041041041060,0x23300c0466010410,0x4118b45aac0cfeb4,0x5fa00402040021a8,0x40102f888180040,0x4c50080220280,0x3103098c2001a41,0xa818408e38c13001,0x81000833402008,0x17c40624914950e5,0xf07ef0c570e57005,0xf05069256a41256a,0xa04600ae19639004,0xf05069009042a416,0x420cd04005260961,0x444b0a15d6258504,0x15c151240000490,0xd00018dd60140920,0x471904d4a09a6e78,0x48815a2129e03f89,0x4a60894a609a54a5,0x300284081c0c9120,0x249000570500262,0x10052012085482c8,0x419a0800a44a0814,0x54a41355c54c130c,0xc080015ad1e48037]:=by decide +kernel
theorem a3:Q 48 [0x41208014e2,0x49044634fb829ef7,0x5304ffa09f110210,0x4444229014010645,0x220a28a452000620,0x613184003482d030,0x8209a45018828a20,0x54808708179812f0,0x11e96cc26097e7d2,0xd8af01fc001e49d8,0x23e6036330c24340,0xd8c40b8d80985311,0x46001100875502e1,0x1551800c11c72204,0x10258b09821fe607,0xf2dfa07f02004020,0xa204046600800060,0x90192419a334d70c,0xe1900ee067c339a6,0xa8cd31d11c71c8e1,0x9e002c584c0eff32,0xd81bfd49245218b0,0x7ef0c571f31e825b]:=by decide +kernel
theorem a4:Q 64 [0x25102dd29eb2,0x6e78104902830030,0x9009241210a086a2,0x49a1b2000018086,0x8000484820924014,0x1022349a440b74a7,0xc41346230d4e882b,0xc16e81a74181d060,0x54681a7400aa4154,0x8880da02941028a9,0x481062a64ceb0200,0x1064805fc16140c,0x15d42c28200aea24,0x40200086a0102b,0xc4f6048040082440,0x8000104340006100,0xa041023888260578,0x81020805110038a1,0x2067a81890a2a49,0xa94492502485502,0x514b500001880020,0x28006200d13880b2,0x28a40229866a2282]:=by decide +kernel
theorem a5:Q 80 [0x1a8102b1485,0xcddcc1ce4134f836,0x7a495a904a8858dd,0x8c18f47209a7c047,0x27cdccfe7cf3eab0,0xe4fbbddccfd7cfa0,0x820020004104aa,0x120120c00112ae04,0x800b241019e9579a,0x205c037e480c7353,0x882760df00000000,0xd71000817e8d6130,0x6bf263a98ad19822,0x1100cf4abc4417ea,0xcc1108e198c04d11,0x6305b833ef60,0xc7a9fa018e008002,0x230100180022080,0x29015157f4260bfb,0xd8acb69241202301,0x30cb1c8158283512,0x4a28165902009ea4]:=by decide +kernel
theorem a6:Q 96 [0x2,0xa524924024925293,0x5248042a82528090,0x4824073804110590,0x4131808304900804,0x9049049a00661311,0x19318001a81220a,0xc5217399839c8269,0xf1e8000188400182,0x400c41104c500,0x401880054441681a,0x8008331002220469,0x19c6628c914a609,0x2482696294833451,0x520280e9128040a2,0xa520418a9530cc01,0x200410649880727c,0xdccf9f9f3e800e4f,0xbb99def9e7d0001a,0x8001a8e80231485c,0xddce660c134f8f40,0xd46a1510006a28c1,0x4aa208a8ce17c9e5,0xc66707759a7f1f40,0x1ac0201aab14393c,0xddc99ce7934f8f40,0x2200d5156216c8,0x5c5d7cc1ce4134f8,0x3438d40d42ba8800,0x35146054411519c2,0xf77bb19a43dd6edf,0xc4efe000689a290b,0x9839bb9c8269f14b]:=by decide +kernel
theorem a7:Q 112 [0x24b1f4,0x9250249049294c8a,0x2a625520a90a6120,0x3df4922069c0e910,0x34e054d3020aa418,0xb6c0e9029ea4826a,0x94a6443309228a08,0x5811464d62524094,0x811f4082840a3c90,0x4826208326324902,0x7f2090107080ff90,0x26f00204c4106437,0xbc91294c922529d3,0x86829042840c924,0x9484bc24e0cc11f9,0xa592521170878334,0xd0105dd020f0da70,0x2082a3c0e7d2a488,0x29029d4902082082,0x8208400404c5000,0x1fe81040410b4105,0xa92485480490a92,0x829a90a901054282,0xa5241203dd28a90,0x41410b04c6619804,0x19318948944aa415,0x2148349125695664,0x95a4180ef054c12a,0x850958949025203b,0xc105042c82020c98,0xc802a6c5760a9a0c,0x738215c1501556d]:=by decide +kernel
theorem a8:Q 128 [0xc20d8e004,0x14c836217f017789,0x8130a50a2a490a90,0x492512494a52412b,0x6a45102044061d50,0xbfc4c2a881001119,0x20006206a8898c20,0xbb80b7859e0b40,0xc5110419888a5299,0x22018515312a9054,0x8504814f83693182,0x900010434000610d,0x3408200428e24221,0xba29240944aa4205,0x7e09027f06d26322,0x904512a908157920,0x9026f06d26315555,0x555495a41812f052,0xaa84aa1425554952,0x952952b529249209,0x534849d25924aa06,0xe892b4cc92b4aa0c,0x8f8295c12a85095,0x555495a555555418,0x117052aa84aa1425,0x554924952b254a54,0xa4b254d210f49649,0x2a81b95092a28892,0xa282020e0a0aa892,0xc10c15f106562182,0xae20201fe08041d0,0xd492492482482402]:=by decide +kernel
theorem a9:Q 144 [0x221,0xcf80104151820820,0x830020a208cc0301,0xcaa1105100821c7,0x8a82082082082ad4,0x924952aa495a95c9,0x20df8a1b7408295a,0xaa56d518006a0222,0x62006bc01a820c16,0xa38bae0444111924,0x4669ae19c901070c,0xe68a346698e991d8,0x4100900a609209a4,0x36000018434000d1,0xa402818408e22098,0x140340900a68006,0xd440281043423888,0x2051250412061d25,0x129241240bfc8001,0x2490c90098661198,0xd088c44914b24520,0xcd48905f3086c10d,0x906702226198819f,0x9205dd25140432e2,0x40b7869d44918ae0,0x42ce8a31547608e0,0x1867e2a197551451,0xc78451758888000,0x200061c44e4405]:=by decide +kernel
theorem a10:Q 160 [0x10d920330a9e6b,0x853f24041870ce5d,0x4ee6895c19852f3,0x1d01071c0e147e44,0x1821008208208208,0x20c0466010496082,0x833181a74414402,0xa8c104104105108,0x807104188a492143,0xa488484fe8835812,0x7807f8c1813b821b,0xf42a492137c49409,0x99e245134d66891,0xcdc1897c4ae030db,0x80001aa226200024,0xf3448e01045a2818,0xa220831451006a00,0xc85206aaa9c380f7,0x823f9830435e3d45,0x10a808c8446e22f8,0x4b55144238a215d4,0x88e5417582046e0,0x1041c0305551820e,0x1a20bac10080414,0x5d60a23304180c05,0x1001c445e0820820,0x8200388208208301,0xc82a844144028ba,0xc020c54104060820,0x8208235113887c01,0xaababae6a00d4054,0x4d4008a3052a8822,0xa8a2150119087dc3,0x9f042eaa28847145,0x1442bac440000d51,0x840003de01060107,0x818a220c51c46706,0x311000031000280a,0x3100c08831064,0x1a0003510387fc3e,0xe207bc000a8c1803,0x7e686dc0c43ce1df,0x44008cc1803af01]:=by decide +kernel
theorem a11:Q 176 [0x4d0020c05180,0xcd00389601c30331,0x82400020c0118087,0x64008c01c7480032,0x490c900821a8c,0x201200202082010,0x404080180866490,0xe30104600c840,0xe3010348200600,0xd4008e885201a8,0xa86b814f82ff9830,0x444e3d0350151350,0x1a8a3052a8822a3,0x3358bddace33383b,0xac43f8fa92492151,0x4173e05de028e0e7,0xe202e0883c490422,0x4801900164986626,0xd01464c60011404d,0xe00d5156216c173c,0x97cc1c167822070,0x6871a8015d44d400,0x8a300a1d51045466,0x2df09f849c6690f7,0x587ff13bf8035110,0x140d42a85b105f02,0x3f0e7f053e087bc7,0xa001a84501338455,0x885b15ff022f3070,0x57e0879c7a000a89,0xa801146013faba88,0x22a33e184dc21e33,0xc1bac3bf8fa9256a,0x4284ad541ac041c6,0xc0b5c0abc10ebc9,0x20b3e0163880cd28,0x825f920afe615b80,0x41c20abc106437bc]:=by decide +kernel
theorem a12:Q 192 [0x1a0d,0x410d940036a201,0x40824a11c4418048,0x20100104a8012492,0xa7f03470b1f073f,0x15b87f7492512143,0x819f818f80af8c18,0xadca1a4a24909fc1,0xd5c0c5c055c60c56,0xe50e28821529866a,0x20e485810c6a040,0x9dc140490488a137,0xa3866f861fb060d6,0xf50f0cbe48244509,0x9d1c757c307d8306,0xb7a87864fb29865e,0x16b26575ca619385,0x7580812f820820ec,0x6aa52492a50d6249,0x242ea75495286b13,0xa2895d020ea4d000,0x24022208000301,0xd00009000034080,0x36a00a2810408e,0x22098610618fe181,0x4036690618b8204,0x9e089b0cc0006a26,0x187cd40125130c1e,0x8033448e0106092,0x856db44068900900,0xa44c2411fc10486c]:=by decide +kernel
theorem a13:Q 208 [0x904c04,0x60120120904d840,0x62490cdd54927521,0x73a492493b153554,0x9249219f894a4925,0xa275d16fa4827520,0xad18069088408547,0x2e7f0d5f1cfc142b,0xe3fbe1a78106c701,0x2483620816b82248,0x2edb03741a4c32fd,0x15198060b3c11b6d,0x3180443500084016,0x38106d8c4051b410,0x8d06930c9f6caca0,0xc15f8236da631555,0x58a8cd5934d4182b,0x70669b63959aac82,0x15454a5820aea810,0x2af052d8d0009221,0xa8917ce00153c124,0x21a00101a00d261,0xa788aca303053e08,0x93686c555562f9e2,0xb22bb4d41c297066,0xda2ba5c04068c069,0x35222b28060a3c11,0xa4c0000610d00034,0x6900a06102388826]:=by decide +kernel
theorem a14:Q 224 [0x1d384001cf8,0x8204127a0072e1,0x283208200480a00,0x480a21a02405880a,0xa481038f000028e,0x1d56088680001bf8,0x221a36712380051b,0xb8dbc110020ba051,0x41040624820920d9,0xc020882c82098c04,0x1480090428035f48,0x2141044c50419131,0x4082120901449520,0xb2480512002410a9,0x5704102628040,0x822402080d824800,0xb20334c201019000,0x6210068c1014000,0x100621408032294c,0x124901934b14a605,0x501d2434000082,0x1a00036a00a28104,0x8e220980000821a,0x36a2014082047,0x11040a4812544104,0x83690d8945220944,0xaa415304d28905ff,0x4121b1294c9100c,0x28a9895482a66198,0x905ef06d26300a00,0x20868004230d5c0,0x1450208011778826]:=by decide +kernel
theorem a15:Q 240 [0x901400a148215,0x428592420cd0400,0xebc2902000402152,0xb21063e820074e1,0x49825851b6575916,0x141039f054490402,0x10a105908317400,0x400e5c29304b0a22,0x5850aeb12c28edc0,0xe3ccdea24b6db258,0x5ca8c3f2585040e1,0xc15925825851b657,0x5916141037f05449,0x6c961764b0b95183,0xec081bb82b2490a9,0x249289249283bf48,0x54855121451b7a8b,0x2822a6bf995c22a3,0xbf981836706020ab,0xa5180555b4240509,0x14419a0850b2484,0x400d7e209a1db99b,0xc23ea2889d8edc04,0x8b2000c8080c040,0x8b0142020a142912,0x2410a90038f413,0x5581314020833eda,0xc01d7a00216a4050,0x1629042a48a226a8,0x2451090080131080,0x1cfa04101042d041]:=by decide +kernel
theorem a16:Q 256 [0x48,0x7fe9249328248d49,0x2000a932a249298a,0x9246a4421aa4d2a9,0x34b041fb886c0009,0xd1a0fbe486dcd24,0x20146b84900004,0x2152007ee810401,0x5de804106410502,0x87df1235d11f3828,0xfaad7140a0104126,0x924200000d400901,0x808c22044011401,0x80d001064344c33,0x12000820c93154d2,0x9529240249252935,0x248042a825292492,0x492492490f1d2496,0x45784a94a9495348,0x495292412b5654a4,0x3df1eb8355cc7bf9,0xb0984fd09a5731eb,0xe6c263cf09dac79e,0x8829029022820829,0x2069408208208208,0x3b60821e3a196092,0xb98f1f361309fa13]:=by decide +kernel
theorem a17:Q 272 [0x40a,0x4613227f2b47b596,0xd10dc264271e784d,0x188907cb68b20b91,0x1d02885e8d7443f4,0x4044b68821ba05d0,0x410bc6041008c0a8,0xd02e820100829d05,0x520c40e040781018,0x29109d1492053a81,0x410410410410410,0x483e8a2810410410,0x5140a2810410482e,0x88213a8104104104,0x100e28104038a041,0xf4105009048010d4,0x1001092482201404,0xf9a448d613207f2,0x2b203a71c80e1140,0x80415522822a4050,0x6402084050043501,0x525248e03be6ee1b,0x9c1418f5242a48d4,0x92480093aa2490ff,0xd24920b6096146c9,0x6172a35789614103,0xf7054495cd048020,0x29246905b0220024]:=by decide +kernel
theorem a18:Q 288 [0x10080,0x42848a2211fd0091,0x4648e04de720a0c2,0x2840510d4054949,0x2384df9bb86e721b,0xa0c7a00480a211dd,0x202a29246135e04b,0xe2ebe2ac1418343a,0x1524855054925092,0xe9209144d663d212,0x7a776ea0c74e77f0,0x80a0086a02a4a491,0xc267cddc68f82830,0x6cf090142405108d,0xe11492313bf022f1,0x47f096e0a0c7a854,0x92512494247a42a8,0x9144d91d210fa596,0xeea0c72fec922ae0,0x263892468fcc4bf1,0x3119e484b79895e0,0x1044141041495cc9,0x4f9b0984c27ea918,0x4c93fbb55909fd90,0x92f049091f022008,0x2a3b48f6ef1b9c14,0x1c127c07f800121c,0x8c40023fa285b0,0xd706cf3980470506,0xcbe000477c21a00,0x237e102288145da5,0x35cb33233f8d4683,0x34cbe10140135085,0x4945a48e03de1b9e,0x720a0c7a941028a9,0x5152083153261981,0x2619806020c908be,0x6b09915f915907fd]:=by decide +kernel
theorem a19:Q 304 [0xc90,0x487851f86bf9cc3,0x9e2984f380324000,0x47f875783bf9cc39,0xe2984ffedb64411d,0xd1c92a51757904e6,0xa94d555e4f3edb64,0x411bd1c92a757579,0x4e6a94d5287e4ff,0xaa32aab806795546,0x54a1f1119e06119c,0x104105556555556d,0x4804821520b21066,0x8200291008548048,0x10d48440117c208,0xa0e89fe94f8881e8,0xa3226893dd2b9941,0xf36130984fd4a252,0x327feec16e6e7a9f,0xa826aa71308901d1,0x444ec9ee94924094,0x84df44a724fa0859,0x68262457227c98c,0x223a0280b1402151,0x484d5048ab07ff1e,0xdf029f3760a0c7a0,0x436400301080d001,0x64364c331200082,0xc9213bc2002010a,0x92288848741228c2,0x73c09fcdd8283080,0xa0086a02a4a491c0,0x73cddc373828314b]:=by decide +kernel
theorem a20:Q 320 [0x8,0x8258010d4100a4,0x4804821520b21066,0x8200291201049042,0xa41640086a10d401,0x3bc20a44a489141e,0x6094f482a4289215,0x249211228fa49244,0xe74924a25624ad2a,0xc99256927fc26fa5,0x3d4c12a850958924,0x2a451749242a44d7,0x4924928a8aa24ad2,0xacd92b483099e0a5,0x55c1554509554240,0x5444198080a0131c,0x2916c2a5224ad2ac,0xc92b483097e0ad86,0xc28515d764055b25,0x69595287ed95a418,0x4b7056d92aaaa95a,0x55ca2b2c44660c25,0x782b61b0a1492484,0x979b333f2ebf355d,0x555c18fc0afc9248,0x48f9b277f32ff35f,0xd56c7c18bc0ab810,0x49200a0464904914,0xa01041049a48347]:=by decide +kernel
theorem a21:Q 336 [0x49256a,0x482492b550a2f03f,0x70987073f054f050,0x6a854a6e0463ef0c,0xfccca8e8b45a55ba,0x22346b865e662b2d,0x94fd5cae29baadd5,0x551118f9c268863d,0x115a28b479002000,0x10084030880a4904,0x92155492752297a4,0x24652412b504a46a,0x46a16ba690629692,0x924ca0948d30fd4,0x2d08d20c1b3d2412,0x4ca49041949df4af,0xf50b4234831ea56a,0x4900925132995004,0x647237786ec2dd76,0x3e3ea4824932048c,0x70c42c14bc08f20d,0x24124932820a4690,0x5e981e945e9063d4,0x9241249941291ae1,0xa11a85a418f64089,0x49d48f870b11999c,0xccfe8657ab9f0e17,0x8b76b88fd54a4eca,0xf451451464773078,0x60e2c1333822347d]:=by decide +kernel
theorem a22:Q 352 [0x9256a496495a,0x20c20c06bc20c1a,0x7c1f5246a4924000,0x54a9512a52456f4,0x924a3a9246a48d49,0x2000a93aa24ea48a,0xce92494850c06804,0x5651108aca215de1,0x57e26241a4314882,0x154894120d8a431a,0x81054f050005ccd6,0x727463e2cb7ea31d,0x28a0324000123359,0xc9cc6577a9fa8aee,0x92481102092d5248,0x216a4b541043ff45,0x6f46b50b4831ea5a,0xa5aa405a92506294,0x112b3a17dd35bb0,0xb74ccf8fa0400629,0x18a46292386b872,0x7855f333a0c7a11b,0x242afa914c132209,0x2002e82153f08042,0xa3c98c005ccd6727,0xc596caafe955d28a,0x320253f0034e8c9,0x1c8cd6727c5999fd]:=by decide +kernel
theorem a23:Q 368 [0x2492b524a949,0x5452548083083083,0x227069f07d4ad56,0xa49549529528a292,0xa9558999d07e3c44,0x3f89a7dd7ea46672,0xd796c42e69f2dfa0,0x6a8898800165c,0x208b4503144408e,0x23383188e29256a5,0x12b52b404184182d,0x3834f841a2fd4924,0x8a4ad495a1108308,0x30207069f08304d0,0xead4ad492b6a4a94,0x91452552ab173fa0,0xd07887ff176fbace,0xfeac0aa2cf999d06,0x1f734fa0d168b492,0xa544a901060b2e10,0x60d3e1060d2d24ad,0x4a24ad01061060b1,0xe0d3e10609b3d249,0x5a92292b504420c2,0xc079c1a7c20c1f5,0x256a49549529228a,0x4aa56d58bb1d0683,0xc43bf8b9ddd7ec40,0xcce5b2c3f25bb596,0xe28c396c39fc96ed,0x65b466720f84cafe,0x69f2dfa924100830,0x1301c7069f08307d]:=by decide +kernel
theorem a24:Q 384 [0x55,0x70997ff903796fd0,0x8221282381384b9c,0x825b07ef561acbee,0x49f99819cb8fec52,0x30997df768b45fa8,0x248048091282386e,0x7823f9c82831ea2a,0xa2110882f7973cb8,0xe5bf2dbaa8a21108,0xa233462311223a11,0xfa43f25f22b2daa2,0x6555066721b97bf9,0x2efaa1545e733390,0xbc46f332eba0fd45,0xdf04175c25502082,0x9d053a0a20100804,0x1008051051059441,0x7582922d84cb9fc9,0x6cb7ea76ba35c45f,0x332d96fd54199d16,0x4272e3f28bf62117,0xf1e796ff95a396ed,0x68d7e84cb6fc8acb,0x6001881aa2263080,0xb4e0b0e57f82d03,0x144408e233833111]:=by decide +kernel
theorem a25:Q 400 [0xd44405035550,0x1187f099f307051e,0x963c1b3c0006a02,0x200d515501217147,0xf3073904d3e3d006,0xa1510006a28c0a88,0x22b68ce17cb2dc67,0x8375b9df1f400100,0x88026a84d522a08e,0x2ae0b3e720a0c1a1,0xd2414499485a098e,0x58e39402f483023,0x41201000489411c6,0x8fc147ce41418367,0x8035122035550823,0x84bf9cc00f828306,0x5f002650088026a8,0x88a82384b782bf9,0xc82831e8006a040a,0xa16c11c257c15bc0,0xb82831ca1120808,0xa250abf0dcf0c4f3,0x92efa0c7a92000c1,0x206e702a71ca41a2,0x97c1184901354044,0xa74e187e1b9e720a,0xc52c01049060308,0xf1b9f720a0e0b5e0,0xabe400412618478d,0xcf852e0a0e7b3900,0x61708a5e800443,0x40060f105ae80060,0x713d408208202359,0x29e660772e797ffd]:=by decide +kernel
theorem a26:Q 416 [0x14410aa44a09263,0x50c6a04183c14049,0x2754814106c5493,0x1a0830382a408d65,0x799993c10e63ff4,0x46384cc9fc81fcb,0x7e8001ac9ff33067,0x991cc6fea2bb9b9c,0xc8fc831ea7ea2881,0x220c7ea98de2615,0x44081103488c9242,0x7ba2d84cc7fc96cb,0x7ea4aa75331bf353,0xa9fa900920854914,0x48942b7c7b7c17f,0xce41418f520280b1,0x48215042a2889aa1,0x3548a30acf05ef39,0x5068549240d4924,0xd490352289a85fa,0x5acf49e5ddf198bf,0xd000d40880a06aac,0x50d709bf2670c4e5,0xef2d38f524124ca4,0x9329201135d0b9d4,0x2d08d20c1a1d2b52,0x4801524a26528022,0xc939d98ee8b7dd85,0xbae7fc4efe00d444,0x5035550b4491c07,0x3cc1c30f8259714b]:=by decide +kernel
theorem a27:R 432 6 (p [0x1202801429042a0,0x850b2106684c5006,0x2f0a492082090480,0xc9f3432be931808f,0x1e84ccafc98c00fe,0x8c22b28c00d20a44,0x5650647862789890,0x698c06f8101a301a,0x4d488aca01861f04,0x693492442c814106,0xc541b140830b82a4])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp9u3d4
namespace Cp9u3d3
def R:=h7 B p9u3d3 p9u3d4 438 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d3 i n:=d1 Cp9u3d4.safe ok
theorem a0:Q 0 [0x369,0x802e683680dd34d6,0x699551cd34caa8e6,0x84c047c241c4e043,0xec6ed84068d36d1b,0xd8925518dcada22b,0x28ca81fe08aca342,0x601dc904932686e9,0x4c806f921335331a,0x676dc665300bf21,0x24e82d3807ac84cd,0x4cc6815de705266a,0x663409ef38e92047,0x1f80de13db25dc6,0x9a69a69af3871971,0x95e6b334d013e2a3,0x3653405f0c32c329,0xaa38401e038407aa,0x492492490a925021,0x8b0130531431f305,0xb9ea492492499492,0x801f18b01300271f,0x305b05315fa92492,0x4921502316026286,0x3e60b60a64fa01f4,0x8105205148148140,0xa64022bc59213268,0x64fac900b925b27d,0x4932924a24ad4928,0x124a24a28ca661d9,0x94c270d0e1707c25,0xb01fa2900d000124,0x340a2906800636d0,0x5a4002086814092,0x1a05c4801e02c3b8,0xa66a492492485492,0x4933014862c04c50,0xc7ac14c16c9f5249,0x249265240118b013,0x10771eb0830fa727,0xd492652892b524a0,0x4928928a1d9be9c2,0x70803e1707c28301,0xfaad492494492b54,0xb5249409458f2f18,0x3bbe9e378faf1418,0xce96924920524994,0x94046cc04c41dc7a,0xc20c3e9c91584004,0x102800449b380079,0x94790779eb24b73d]:=by decide +kernel
theorem a1:Q 16 [0x648,0x834d8619551e44a,0xca94c2a72b463408,0x342603fc61818e4a,0x3a1bb0cf437602fa,0xaae495b55d15c92b,0x6aba22335724adaa,0xe26047f129525505,0xfaa15d763428aeaa,0xa5841a2cad489255,0xa9106372aa3820d,0x980f7c304fc9240,0xd0ddb025d2c24992,0x48959529e0041955,0x1892131c7f31381b,0xf36a74370140a0d0,0x124340140a0502,0x8058171a13786ea0,0x104365097802480,0x908bc826a690ac9a,0x2b950a924aa894e0,0xd5518c565cadb268,0xae2703be2b1505b9,0x24aba555551e555d,0x2aaa81ff2bb6c0e5,0x75c33565c335547b,0x624954a63329e355,0x51e354612fc33b41,0xcaeb806acb806ae0,0x47603073e01aaa30,0x476a3057820ab2aa,0xa356555469000048,0x2142a421520b2004,0x1a00410d41d0020,0x1e8e1489049c9800,0x5144a0da4492132,0x506c926aee090592,0x836493000491d824,0xc00020e04bd1c924,0x560923b00980b249,0x85f824920474a490,0x40a2a529023f1524,0x931522045e482601,0x892082604f890938,0x21e493243200fe53,0x298107921334943e,0x1cc65301ff4b8fe,0x532924264aaf03de,0xdf1c71fc84cd300c,0x1de0e79093347a3e,0x1c8497a3be9c915,0x9329fc03c08f03b8,0xdd2c20d1656a44a,0xcadd3d6568c6c195,0x51c1069012081b60,0x1e86eddb48000048,0x2152002610a004c2,0x149400020ed00004,0x9101683a097a381,0x3d41d2414b61868b,0x2b5225655f4f1539,0x5b3037f0c32aa398,0x61a1301ae483b001,0xf601ec03d810e290,0x280678000c200c32,0x2900c71636050280,0x981702fe52001840,0x182dc15e1d030908,0x7497a3829e0ac3bb,0xdc035849345b054e,0x568880834124d098,0x9f989de920ec097]:=by decide +kernel
theorem a2:Q 32 [0x2499,0x49251256a4940925,0x125143b37d384e18,0x3bc2e0f850603f52,0x49251242a494490d,0x98298a18f582982d,0xcf44519022814642,0x308f5d3f673f724,0xa0f5d1f7a9249205,0x242a492499052042,0x9e04602619639016,0xf07324a692492493,0x2924082008c04c32,0xc72206e02ce4be9c,0x44a33040604a3312,0x8cc0501b679f4fa0,0xefbd64a0f3e9f7a1,0x1040a100040054,0xd9cf6037e6ae7ac9,0x2dc158031002220b,0x40d4004198801110,0x222065165901e2c1,0xae1301eac07f31d9,0x6e1f524994a24ad4,0x928124a24a245966,0x1d9833c270857e17,0x7c3e80c56ad4924,0x94492b54b5249409,0x44adb6e3d3c5c9e0,0xc78de3ce34b19f2d,0x249240a493292408,0x53c1036602619639,0x1037015725f4ea40,0xa32a02140a33028c,0x82828e0ac23c0bfc,0xcbdc93037cfa7c08,0x74932924ad45256a,0x4829e81052491493,0x28a8716f477a3c33,0xaf87e70fa3b41a49,0x949256a292b52414,0x740829248a499454,0x22305384e125c3cc,0x22b1d96d2c041a2c,0xad4826b2a530a9ca,0xd18d020caa8e0106,0x812781071860678a,0xc1d0dd807a1bb01b,0xd0a5014034000082,0x1a83290002410a90,0x59083341012870a4]:=by decide +kernel
theorem a3:Q 48 [0x225190244,0x9414251900a912db,0x3c53d43deb24b78a,0x7bd5105195120141,0x4051905051c15847,0x826f897b924e78a7,0x812e924994928921,0x524ca412486cc14c,0x50c14c7ac16e7a8a,0x2124a869d5853a45,0x10924424a2459481,0xc5849c26086bc1f9,0x828b05160fa1a701,0x205020800e280481,0x488b10218748578b,0x24264eac9f99219f,0x24b64fa000310800,0x4435003108018840,0xa280326ce047e6ae,0x7ae023c92d8f5249,0x2492414705549205,0x118f4045c6ac720,0x56496d24ca492892,0xb524a04928928916,0x59876610f09c2cb8,0x5c1f0fa031580062,0x8882d0350031e177,0x9880111032888194,0x5964078b08384c06,0x19701fcd165b87d4,0xca56a4ad555a92b5,0x24aab52a52451495,0x4aac7dc447287943,0xe3a17c7e6eb418d4,0x2a20a40575135,0x20cd42a20b55b,0x6d19f2c6715f07fb,0x8fc67ebb196f1a58,0x63c1801c51041041,0x600710600710410,0x410430e2bc592132,0x7564fcc92d9217f2,0x7d5405dd14422019,0x8aa0820820820822,0xbc5928b25564eac9,0xf5928b27d0062004,0x441681a800820222,0xc5110328baf101d,0x6dc1efe301b2c075,0xaf1da0e1c9800200,0x550011102262e0,0x27e38fe6ae7ac92d,0x8f524ca4ad485452,0x56a65240829248a4,0x5328a661c5bd1de8,0xf0cebe1f61e47683]:=by decide +kernel
theorem a4:Q 64 [0x9,0x24994924926406f3,0x8cbf8cc78bda41ab,0x9793eedb28c1caeb,0xb1565d8aaa305ec1,0xcf4550dbe35551e3,0x55c33072bae85597,0x42ae0435e030cbe8,0x5551830a8c2bea82,0xa80d5d5501ab2a49,0x24ca492b524a0490,0xa92b520921b30530,0x531431eb05b9ea4c,0xa65249465256a56a,0x5024944945194cc3,0xb32984e1a1c2e0f8,0x4b603f6069d429c4,0xe3ecc261cfe4b61,0xbf0e3a40829020a4,0xa40a05320820821,0x87f446484c9d593c,0x93e925b24561bf24,0x834249448240209,0x20c4a8e12041a12,0x4867c12090b39249,0x24805f1203c480c9,0x27b6225190244946,0x4251910a75225b67,0x8a7836fbd7532de2,0x9ef649248128cc4a,0x33015201a49f8a7a,0x87bd6496f14f377d,0x32932924ca8ca4ad,0x4928124a24a28ca6,0x6174794d570da9e1,0xf5c2edf01b77e04a,0x5a24892968054896,0xaf7ea1e29ef5925b,0xc53d4b1128c89229,0x128c8054896927e2,0x9ea1ef5925bc53ce,0x279128cc9204a332,0x4054806927e29ea1,0xef5925bc53dea499,0x49251256a4940925,0x1265465465330d85,0xca74e786870fae12,0xd80fd490a9248048,0x549282a492092022,0x2c9b8b34266eacdf,0x982cb603f524ca49,0x2892b524a0492892,0x891659509ac27e13,0x85970f30c47c062b]:=by decide +kernel
theorem a5:Q 80 [0x492,0x4ad492492b528089,0xc78ad8398bda2da3,0x9934b49249949249,0x24994a021bce1f8e,0x2b62f68b68e64b89,0xd249265249249949,0x28086f387e38ad8b,0xda2da3993ea49949,0x251256a494092512,0x65465465330b79ce,0x74d786b70dedd2dc,0x3e809008042c5000,0x2417e081e453e56e,0x5ed1a98f4201041f,0x740010c703cf229f,0x3ff2f65ba98f43e,0xe2204208c8a440a0,0x632098dbce4c53c9,0xad937b26a6487bc9,0xf6481e79269a621c,0x16421c84cc03b64c,0x69934d310e0ba698,0x705de938864bb88,0x643495292495285c,0x92a5254a54a17449,0x216954db924a942e,0x40d1417508710d24,0x9329249242a4994a,0x4906f387e38ad83,0x98bda2d8f524ca49,0x2892b524a0492892,0x8a3299844703775f,0xc35b8727ee96e1f4,0x201040a02463e7b2,0x91f2b72f64d4c447,0xd24994a24ad49281,0x24a24a287d81bbaf,0xe10efc3cba8387d5,0x6a4924a2495aa5a9,0x24a04a2c7a78c1fe,0x6f48fc7965078d2,0xd249265248149265,0x2499808118cd7883,0xf8e520d40dc9f420,0x1040a008904703af,0x291f20ff3925063d]:=by decide +kernel
theorem a6:Q 96 [0x128040,0xa2a529205e895152,0x202e0984de2086c0,0x4810486686c06486,0x434005a028068000,0xc043506520004821,0x520b2104ce820108,0x949028249200a082,0x612f88208011310c,0x486680c90c80b13f,0x922244d24e848c91,0x3493a1243246489a,0x49c49224f04930bf,0x44d24924aa488ff0,0x2552493577089264,0x9209de1cf4c26f82,0x67c25f92421c2192,0x43988701731a610e,0x10f4c4380bd011dc,0x8734e10f0ec151e0,0x710f10d212bcc090,0xa28941b4892449e,0x892617f092192836,0x49213c0900923b06,0x604804127091c120,0x923b009c43249797,0x8248ec92443e9482,0x81454a5204e2a49,0x5152202e08261d88,0x208212247004de89,0x920c90c816f4b00,0x34595a912b2b81f0,0xa9ca88fd019551c0,0x684805380483a1b,0xb00f6c030008dc00,0x45e208686400580,0x2c524484d0002c,0x410d21889c0a0162,0x86874910f880b21,0x93e920334d34d79e,0xb8a8f195e735734d,0x1079aa30ffca6885,0xf585470ca6a8c3bf,0x80cd01a8d249265,0x2495a92502485495,0xa94090398398398a,0xd8bda2d8f5265329,0x24ca892b52b52812,0x4a24a28ca661319c,0xdc3f0d6e1bdba5b8,0x7d4932924a24ad49,0x28124a24a28ca661,0xc7f9cdc3f0dcfe1a,0x4fba5b87d4924994,0x924926524994a4ec,0x1cc3f1c083c5ed16,0xd1ccc7ea49249249,0x32924ca5010de70f,0xc715b17b45b47325,0xbbe9949949265465,0x256a494092512514,0x65330b79ce74af86,0xd6f0dedd76fc2ddf]:=by decide +kernel
theorem a7:Q 112 [0x82000,0x5002589e40be5cf,0xe527e1cc92d8f400,0x2a76ff88214e6313,0xf8b3f9a98b1c0b1c,0x9420341301249200,0x30924942120304c2,0x508480c13092453e,0x8925e5e098642712,0x2872642493db4924,0x92485480495105f1,0xe8098957899831a3,0x5349249242b74921,0x4b8358f404c0afc7,0x20c62ba98add0408,0x2a20100810451e08,0x2bd11921324964f2,0x498c9a9922b44448,0xa5454edff088a5c4,0x48a11229198a4813,0x1895c2608abc1bd8,0x28b05160fb054e01,0xc6050110140c0803,0x8c08147106629231,0xb79c912792ecf26f,0x648a7c9a993eaa85,0x2e9148a408a3d020,0xa05020a88fc63c9f,0x490992ecf26f648a,0xc92da4924a248549,0x2812118f07315b17,0xb07345b1ea499492,0x51256a4940925125,0x1422381bbafe183f,0xc3cba8387d090092,0xc84802908238139,0x7f9cc81b92831e8,0x31002220b40d400,0x4198801110222065,0x16590188c48e1301,0xb2c07c8ed070bd1d,0x44a32a25128c8282,0x8eb08f08ff32f724,0xdcbf5d1f0a1d2904,0x1028a94a409c5489,0xfd4548813820984b,0xe2082012b8983ce2,0x433406486411ba50,0x81454a410b1524a,0x8a9904c277104180,0x1310c0164064822f]:=by decide +kernel
theorem a8:Q 128 [0x220400aa33f54,0x66edc70881001119,0x202e7fe7360ccc1b,0xd83f307907d19f80,0x2020804007180800,0x844d82473fc2c9cd,0x938327927e64f24f,0xb066e00071901040,0x800301020051c603,0x1cff0b27764e0c9b,0xd93c93c93e8006a8,0x8803006a063e05de,0x2e7800c511041988,0x880dcffbbcd80e66,0x3f9f3cc3e8d465e,0x327035106600d46a,0x1510006a28c0a882,0x2a33f98ce6dfbbcd,0x8cdcbeeb6fbe3e8d,0x40001aa8806a15d4,0x40060e010609288a,0x8ce16338e7f33771,0x9faec7ce34b00000,0x6200008000c60051,0x88332173773073d7,0x392791e834018f80,0x3518b8c3c1100340,0xc1c104070002ff04,0x40082eb83302f780,0xb9fe17bbdde0f07c,0xf3cb7dfdf45de883,0x38820820830038,0x820c0432e7f85939,0xb27064fcc9e49e49,0xf5502e745100a2eb,0x11504104060820cc,0xe164eec9dd92e5f2,0x7d64f24fa0000080,0x340d200242e6ee6,0xe732f7bd63d920c,0xe2334174d6494107,0x4c3388cd34c88b91,0x75a8e17bbcda8d96,0x3b96f80fd01f2a48,0x208a49208a082621,0x88209806011310c0,0x16604490c86c9200,0xe00e63a601cc700f,0x5920b5e0cc59f300,0xe0aff416fc01c874,0xc0390e808abe4380,0x70078060a8f4c03c,0x349249289215248,0x41bce0260e62b62,0xf68b63d090112419,0x906ffa40439c09c,0x16bcbdc3996cb63d]:=by decide +kernel
theorem a9:Q 144 [0x2aaab1256957455,0x5c92b4aba2233255,0xc8bed548da95a515,0x49834f252a4aaacd,0x705552aa14255592,0x4b25934d2c374b24,0xb2591519cd2c361b,0x4c21c21e7dc51e7d,0xc94101cc4380bd32,0x8e6b95d2e9529248,0x20515315315320d3,0xd124c54842c904c0,0x312477b932601890,0xcc34710486124932,0x43242949040a2a52,0x895515215304ca30,0x209048347820da43,0x64018000034001a0,0x690090b99b9ccc1c,0xbdef98f40000c400,0x6a0690000d03488,0xa00cbe42e6ee733,0x72f7bd63d031188,0x3622003503482d0,0x30811c7119388260,0x1c2f977780dcbe03,0xbda8dc1f0fa00800,0xc467e1b8f208e,0x7f99b93397b9cf3f,0x31e800000006c00c,0x85ccdc72fce6724f,0xcc7a041b15460241,0xb119b818fb71c098,0x52ab9fd5ddab33e6,0xf6afad5e77bb6db4,0x1a0d882062e08d30,0x65585ab19757064d,0xed5f5abce6ef8c40,0xc40c46c44006a069,0x18408e388c3c41,0x300e17ccc1c06e9f,0x1ded47eb85bbf80,0x836bb00081838204,0xc295616ae0d5e49b,0xdabeb579d4b1841b,0x1d80d8102ff04098,0x52ac2d58cbab8326,0xf6afad5e7389f6d9,0x66564805a9050bdc,0x149585abbb57064d,0xed5f55f5abc800d0,0x490006818d10010,0x408e320c2585cb9b,0x95cbe43e547f337d]:=by decide +kernel
theorem a10:Q 160 [0x1554955119aa8d,0xaad243f21ba242f5,0x5119aa4aa8bed546,0xd569213907d15515,0x491f78f3c78ea930,0xbf26944924945119,0xa2fb47146d4482f4,0xcad1c594470e88cc,0x1a0520d000821a05,0xc21b2bcc520d0,0xb00bc40f1481043,0x40a48edc40580dc3,0x70cd5aa9492495aa,0x91152a941b54a655,0xbadd52495aa91152,0x906d06f456ab75ab,0x5b2bcd5b4c9de9a6,0x92038ffeda75369a,0x4361bb6995e6e670,0xd86eda7534363afa,0x4860b95b6f6a5248,0x241fbc54a8a98954,0x82a64966934a2431,0x59946241d3c1b490,0xc489934241452249,0xd1928364923ef449,0x30bf8490d128364c,0x9a020c9892492582,0x48ec90491dec4e21,0x924bd5c124760ca6,0x532483e72661efcc,0x398ca65307ae3cf,0x1e3ca49d1923bfd6,0xc1dbd23af9074e4c,0xd300e43a625c8471,0xecbc4924b2597806,0x3776f7e01a524812,0x9073f15312a9054c,0x906934a243241b49,0xc4a4caab9224955,0x11cba315ab2b74ca,0xe2644be13071e492,0xae964574aaaaa356,0x6b0d924d34b0dd2c,0x92c3610e1aa8e1e6,0xb0d946ff269a586e,0x848dde621c874974,0xaaa8f2b28db080d1,0xa0db01a69b08aca3,0x4270575d15946849,0x836f246264d853a4,0x3a1a000310244003,0x40d22000d9c485ce,0x660e732f7bd63d00,0x31080020400080,0x1882111314018238,0x34f8cb836f246be0,0xc401aa220035036,0x7008305a02220988,0xce2203acfbbde2fe,0x398b80eb7e3b6fb,0xc3e8021021188188,0x224219031108c40d,0x7c124c8432211080,0x890874422185bee,0x8ec420c2039080c,0x6ae1d90823b00620,0x151105a06a0020c,0xc400888110c86718,0x8bac06231a384c06,0xcb01f23b1abc2f47]:=by decide +kernel
theorem a11:Q 176 [0x10e30e,0x30e252728fe20328,0xbe30e250f283e24f,0xf27b80f1277c3093,0x9c77080e11dc1fc9,0xbe0384063b000110,0x340034880a04e1c1,0xcfcc1c26bcadea18,0xf40000c21a00068d,0x20140c20471104d2,0xf0e5d1cae5f01ead,0xa64cf37d5248b86a,0x2a6401a515324104,0x92025fc824abe00f,0xb086cc0313582484,0x878866aaaaa510cd,0x656c5406aa7c3ab2,0x69aaba6bb45406ae,0x25bc253c01e2a4c5,0x559ae566aae01aba,0x5555548fe0d3498e,0xd068341a0d06b11,0xd792864003086814,0xd23b8006d44340a0,0x410d02a3888db719,0xe783314834d06834,0x34080670d00d068,0x58c728c1b25029a,0x477000da88050208,0x11c4410204904141,0xb89d513b906e0203,0x506c125fa24b780,0x3c44144193404193,0x20e018208ec1c03,0x760700c1c4af041,0x48df08700708700,0x7037066eb8dc10dc,0x1e0186df0f00724,0x253c24f925f4c700,0xe63200c19a601c87,0x4c0351b2e4381c03,0x491f80780603233,0x9a69a6bce1c65c65,0x79accd3490f891fc,0xd94d23bc30cb0ca6,0x91bc8cf080e101ea,0x949204a4d1a8998a,0x92520880f2404c12,0x1d34988621b01921,0x9268d4a64564d2c9,0xa51314a4902512a9,0x43ff82413498c90,0x8bea532492c9a593,0x4a26294a649128c2,0x512a9054c120f9e0,0xda4c64b653249a69,0x61b2994c21ca5521,0x7cb75b0d948af269,0xa4ba586923df9a62,0x1c872ba55547a595,0xe7a592ca64964d14,0x7a59248a8ce686c3,0x69934d34b0d04073,0x4c4390e9a55547a5,0x95e7a55559a2a44f,0x555caaa49315951c,0xa903f68a911d5c4c,0x1eb9309262ba5572,0xb3555551aaab7bd5]:=by decide +kernel
theorem a12:Q 192 [0x54a49254a10,0xc9e92490a9035086,0x47108a55f4083a9a,0xf5307eb8305d6f5a,0x198fcc6e0d068000,0x104340a0d0680580,0x5e518340036a00a6,0xcac0821a05471101,0x60370dc3334d34d3,0x17989e519ca61f34,0xd34160b30b983cd3,0x656c30582e501ca6,0x8ecaae032182e551,0x8006200886a00c40,0xd2202800a9f38707,0xef0c0f3072b7a863,0xd004041008200808,0x844d8086612ff8,0x64e8c9c1925ff275,0x64979c9f60001c60,0x208101908001c602,0x400a3883096fc32,0x47de4e0c9767925f,0x724bbe4fa0a20a20,0x8ed1c4147104bde8,0xe208ed105124bce8,0xd8c92efa24bd5c90,0x5828d8c11d830820,0xc2080c18410411d8,0x30c20a8c06080c11,0xd820301820832824,0x31a975cb9e00d66a,0xd40544d4008a30,0x52a8822a339538cd,0xc6e3e7b938cdcbee,0xb293e3e80001aa23,0x100169c020c05c70,0x3144418c18c4406f,0x871efc9dc073301c,0x71c7651787d00003,0x1000280a00031801,0x4620cce1c1e7cc1c,0xd5c2df9250f1e834,0x6a5b72d782216,0x9c000820380ace69,0x57c0c4b3e5970440,0x82eb80b1f01253f,0xc7ae3c765e0cb0e,0x57f29f941d97ea20,0xc00e20820820820c,0xe20c043249fe19,0x3a327064eac929b9,0x257727d54220a201,0x45d622a082030410,0x4124bf0c92b7923b,0xf25cbe4eac929793,0xeab5249254aa9256,0xa57248ace2957d02,0xa56aab135e25571,0xdb8ebf1c1e3777b1,0x93bc003501113100,0xa9e00d41060b6044,0x411101f0c74f71f0,0x1b2c073171d939e1,0xf4144144145d608e,0xd1c412a3a38823b4,0x4144929fa2494dc9,0x29792cb24960a363,0x411d823b0610476,0xc208208ec76cb04,0x1040608ec101823b]:=by decide +kernel
theorem a13:Q 208 [0x2,0x492152412490a944,0x924125122ca3716e,0x6e8cdc19a22705d6,0xc074392486f79a69,0x6638872490866933,0xe5d01708734d2c,0x87424bff310da7a1,0xc92592a3d310e57,0x9e976da098c9fa0d,0x8820b6e08d306553,0x77aa43f57064d6d5,0xa1aa6cfcddf18800,0x623622620003480c,0xce0610238e25af10,0x4c03373913c86e03,0x74f80ed6ea3b53c2,0xddf020d88131b7e4,0x1b1c082d38234c19,0x55f0ea90bd574b92,0xfaf55e9ea9a7f7bb,0x41b1d04c647d8105,0x9f0469832ac95d52,0x13ab8326b6ad0d53,0x5fef40000c262000,0x3480cbe311b11023,0x8e2597104c0392b9,0x11c83e03c180eb6a,0x3a1c3eac82ccc54a,0x402cc828b1e0a4a9,0xad520bab8326b6a9,0xb5d5a1aa6af55557,0x2a6cf541b1f2b955,0x5119e54c7eaab953,0x5faa89adf130b0e4,0x92492aab2aaaaaa9,0xabd555dfeaed76c4,0xe575caca6a759ec5,0x534fed89255c6eaa,0xa8c66ae32bea6372,0x72bae56534bc49f4,0x2ae24bee5bf2bfe2,0x5eae4c2a92acb2aa,0xaeaa9a3e579ab280,0x12434000634402,0x812408e320825e1c,0xba395cbe43343a8f,0x566fb249269a586e,0x961b248a8ce696d8,0x6c369934d2c374b0,0xd040734b01788721,0xd2cd74aaa8f4b2a4,0x2a15241242a42a40,0x2494a52412b6a349,0x8e699fcd93b9b33c,0xefbebc66f4f49249,0x249254206b062f04,0x711cf14f7067746,0x86919bd249449248,0x53dc475c189c0ffc,0x60c56e50e2882866,0x74a020a4280a197c,0x1456705635e30be2,0x7ec1935bd43c657]:=by decide +kernel
theorem a14:Q 224 [0x4231000,0xc411210c88462003,0x9f82499086442211,0x88411d884084112,0x10e83080e421d908,0x23b490a924a24854,0x90aa049289289165,0x1a233426692cde61,0x1590ee6ead54a492,0x4ad422a5529954ab,0x55aa9b46ff0da524,0x92115292d12d6ad6,0x9a955624ad2ae8aa,0xa4ab917daa91b52b,0x4c4466ae495a55c4,0xc39b9295255566b8,0x2aa9550a12b15d55,0x28554aa524920153,0x4a150a8368556aa6,0x526aa552836836ad,0x548d40b4a4900855,0x4a525248208a98a,0x94a439ba2498a908,0x5924264c03121904,0x10412184924c90c9,0x800d000104340a0,0x1a28006d4436d000,0x821b29cbc0821a05,0x61101605868a50a,0x9249209215248249,0x294a48256d469acd,0x3939ba335cbe0bad,0x8ce872532c9269a5,0x9a57dc922a339a1b,0xa5664d34d2bee24f,0xd040734c4386e8a,0xa8e6ba595e7a5924,0x931874c0305e01c9,0x21bfe1334b017a19,0xde4d300e1ba023b9,0x80603d300e6ba697,0xc0000190006910,0x14435cd1c38fcc1c,0xadea18f64924db18,0x74a0bd2c9245659a,0x586e86c8aed2c374,0x407b28e43a2a03b,0x74d2e940000c4000,0xd221a8035034880,0xa0175e1ae117e1c5,0xe60e56f50c7a0620,0x1b1131006a06906,0xa0610238e25cf104,0xc03359c3f460372f,0x80eb6a3a1c3ea152,0x15249049251249d5,0xdbe920812e3a365,0xee69c1cd22b9ae97,0x5bebeedef4f0000,0x8006c00a9c39a38e,0x5f86ff86f726863d]:=by decide +kernel
theorem a15:Q 240 [0x9a0280,0x6803010d41948001,0x2085482c84313a08,0x42007ff40500d00,0x6810d419480a00,0x8069042a416420c,0xd0401e3c2901a050,0x6800d02001806800,0x6d40145000821b29,0x87c0a0410d028308,0x80b0ec3700c1a052,0x5000821a05001a3,0x1a21b29cbc1a0500,0xb02e3f78a40821a0,0x524f0e202c330dc3,0x3db0831fdf4db1fb,0xf624918d906372a6,0x17920c7e7d09077f,0x24124e86ed8078fb,0xfb6272bae569c29f,0x5dc2eaebb6272b2e,0x569c29f3d86aea7b,0x7307e272b2e569c2,0x9f1cf7eae24f3e77,0x73b7e25c5e48a492,0xacaadaadb6cd64b2,0x49a6961ba593592c,0x21c21aa7b79ac365,0x61c9a6961ba12767,0x9887017a695551e5,0x520004821403d784,0x2a0850b200401a00,0xd021a83a30803401,0xd7c29123d3920400,0xa28941b48924264a,0xd9249e7d124b8bc,0x120b24400923b049,0x2004100927d0491,0xd920923b2602c927,0xb6050283cb80003c,0x792242190283c38b,0x1b028141dfceee76,0xf029213255600048,0x909d9caae1d00ebe,0x48908767a1d3a7e4,0xc9f49b5a40009042,0xa401d5c2142c8010,0x6800843507400a4,0x4b0134595a9124e5,0x426ea854c565132a,0xa3904d090f2f0483,0xa7924e86a1524924,0x124944925294904a,0xda8d359a72f346fe,0x6e0c175b19d0c6c2,0x346986b80d3414e,0xc4e0aeba2b28c688,0xaca34261d1c91899,0x3614e86e86800d06,0x800410d028341a2b,0xc0036a00a28341a,0x160d928340821a0,0x506110161d86e018,0xc4200d1020280,0x200c4244200c35,0xc39bcc1c3a39273f]:=by decide +kernel
theorem a16:Q 256 [0x1a80048001,0x2400d1a41ad100ce,0xe78e6c26e1fc4272,0x987f541f8d46a000,0x4935148d46a0160,0x16311aeb5f6e6700,0x926a29068d202c0,0x6f5a26a2d4924924,0x9049249201d29131,0x73483759b4134134,0x133d3fa90a90a904,0x9242a40d490a9051,0xa82740f9b73a505,0xf4e6e90984c26797,0xf50a92160a8542a4,0x9206a49206a48245,0x135ebe6bede9b93d,0x39b75ebe78ff4000,0xd02486800d024835,0x20d80d041825b9eb,0x9bd4260b099d9caa,0xe68ebd0a92152482,0x492481aa215206a0,0x4136e74dc7e909d3,0x17f0d84cebfea09d,0x108108108104175f,0xdcc9d1939b242648,0x4c9f4909a07d1481,0x40d2810414814811,0x4104105d7f732746,0x4e6c909928172426,0x4dae05820900e845,0xae7901fb37a29e13,0x9cf604d00f02042,0x814054141041408a,0xebfb993a32736484,0xc90993e921349249,0x5a8449248454a4b4,0x851b5c70eece1bc,0x3795f67c76b6de50,0x97c8825a90a04a02,0xad23da3dbbce3f2,0x4273d811742a4921,0x5209242a481a9215,0x208104dc2fd34bfa,0x70af4f8c37e33a7e,0x4c520500d0208681,0x4520d15860502809,0x8171f7c520010436,0x530f8140821a053d,0x39e5c4f43b0dc034,0x8001208548009a0a,0xd0852500218bd001,0x1210760101680a01]:=by decide +kernel
theorem a17:Q 272 [0x10,0xab51586855a8ae67,0x42a150a85469a29d,0x52492433506a9249,0x408d4904b541636d,0x49227d2152a52494,0xa92a52750491a924,0x9002949d512490fe,0x9249290a92e6a48a,0xe682144352ca010d,0xd0405c020447e104,0x817cec0121a05b04,0x8aab234aaa944334,0x10a1536223358054,0xd888cd5caa25f00a,0x9aae443c43bcec2a,0x4e0aab3501586aa2,0x95559ac964b2592c,0x35c8ebe7dc774afb,0x35c96491519c869b,0xa586c9a69a586820,0x39a642bc427e5728,0xe6ba5d2ca67f1481,0x41a6800410d02834,0x1a2b0c0a0500b02e,0x44b8a41a00c21b29,0xc1c0a0410d029286,0x710161d86e01a123,0x49284a088f08879d,0xc08127d06120c913,0x90104234436491a9,0x14487f5262185088,0xd02443b8437bafe,0x434016601882219e,0x41041219908e3db5,0xc42fc90c90812280,0x2101a040a890d10d,0x990ae2086c104826,0x9a436405a4000024,0x10a901a8428102f4,0x4a004427a0016020,0x482c080b4052420e,0x804089401080d020,0x54486814cca31043,0x60824423c106d21b,0x200c014d06800082,0x1b28068006d4436d,0x821b29c9c0a04,0x10d95e6050611016,0x5c0314d34b95e9a,0x59a6d72bb95f1a69,0xa6da6da75a506e82,0xfa6da501f4dacbed,0x9d5ccecaa6954a4a,0x9492a4014554aa45,0x61a150a8368556aa,0x6526a49243549250,0x2154129400004004,0x90297319b0130130,0x13862f0407000d04,0xd400028ebf8fb719,0xb0e1f013862703ff]:=by decide +kernel
theorem a18:Q 288 [0x24fd10,0x5204505204504105,0x2045041041050df7,0x327464e6c9099213,0x24264fa924dd1492,0x53a810410410410,0x5d7f23242648efc9,0xdd92ab251be4fa24,0x8209224bc020882c,0x82098c041d23dbbc,0xef24b7076e00006,0xa8898800249cd48f,0x8041168a06288820,0xc5144066b3b384c0,0x7c80c1ce3b2de2db,0x7480090428091748,0x2141044c50419131,0x4083247074f121f1,0xdee4a0d20e8a2810,0x4104105140a2bd11,0x921324964f248ac9,0x46b93ea3fd148104,0x1040608208201c50,0x20840a28166d7232,0x4264b2c9e4994f93,0x6b24b6923dc12423,0xbc028a2506d22494,0x73a24909924a37c9,0x2502e49213241201,0x2476092482402092,0x4891c90491d924a3,0x5c924b64928b2494,0x678482405125482c,0x92014923839f9bb8,0x13873c531ea52081,0x454a512aa2a44360,0x9946208241021f06,0x9b486c88c7010092,0x8245b890d702711,0x7f3981e7158ac7a8,0xb708a04020aa9141,0x140a0c82882cfa23,0x2426492c9e491592,0x8af2623e80090081,0x48201028c11c09c2,0x5ce6027c92d8f704,0xb0a225850aeb12c2,0x82114e0a8925646a,0x8e5d5dd92fc754a6,0xa84f7a9001208548,0x453820813140204,0x1923838f9bb80f72,0x50692652495a8a4a,0xd49051c504149329,0x149328a84d674ff1,0xc2cb86670e4c7683]:=by decide +kernel
theorem a19:Q 304 [0x1a040001,0xb500514082047110,0x4d29ae509cbc897c,0xe6a3299a47718419,0x3ff8604100d9a419,0x3ee084938226c335,0x4d6a9edd5e4939aa,0x53540ff9b6e00035,0x1327be6a00928993,0xcf04019a91f00830,0x4942b6da33358cf9,0x219cc66534ef84f5,0x6db8480a12028833,0x410a1649088048bc,0x92383f78139cc7e3,0xe298f529040a2a54,0x54c4aa8a910d8265,0x180a89328c4890f8,0x2275e003690d9139,0xe937e936edc708a2,0xdd1444ee469c7e44,0xae1274d7a6fd2112,0x4580a4202102153,0x10301447dcc9d193,0x9b2426484c90993e,0xa6dc0408b2000c80,0x80c0408b0142020a,0x1429110f23247de4,0xeec912792e3f26a6,0x4fa926bc90200514,0x4a0da4492132506c,0x926a68925eae0905,0x92200491d8248100,0x20920684928af049,0x1dc848248ec980b2,0x49eda40048215201,0x2ee927e937026280,0x4106520e8ff92389,0xa79bb810747b96c0,0x4cfa00216a405016,0x29042a48a226a824,0x518997887f83e79b,0xb050612010026210,0x987408202085a08,0x324706ef3980ff24,0xb68549242a412485,0x4855053521528a21,0x4104d9bf9b1ba66e,0xf4b8fc371b3c3d2c,0x263c200261c00,0x4102249d0097f081,0x41904192383d79bb,0x8077250600480a00,0x480a21a02405880a,0xa48192383cf9bb8,0x11f81324b63d0977,0x2a5bd2ce0886,0x80004af8221a92f4,0x8f80054aba53c110,0x20ba05141040687,0x7919cdc78e34fdda,0x51dc7e8e7419dffd]:=by decide +kernel
theorem a20:Q 320 [0x241202c09,0x26fe26e3a4a5ce29,0x9e66e04e04c26131,0xe840081016440a52,0xe734733702702648,0x4c7a10002010a905,0x9089ff410098f0a4,0x8a5f844f9cc39e29,0xe096146d95d64585,0x4261c15124ac8d5,0x1c3abc927354a6ac,0x6f52c2010085082c,0x844fba002012fe14,0x9226f088f39873c5,0x3c12c28896142bac,0x4b0a9b709776e3a8,0x925646aa95d5dd89,0xfdf8ea94d509ef76,0xdb2585caa7bf2585,0x425bc15924aa93d,0x521fab19725f8ea9,0x4d555e6efa152485,0x48550549249450fa,0x492090a2a59d4591,0xb427a486f4cc1e9a,0x57daab3fbb77f04b,0xa36caeb22c28212,0xbe0a8925646aa91d,0x58cb92fc754a6ac6,0xf389f64b0bb2585c,0xaa79f604255c1592,0x4ac4dd5213ab1972,0x5f8ea94d5517ef50,0xa924928924928a17,0x4854855121454a7a,0x8b23626f4907e9a0,0xbd34d7b69ce7e7f5,0x5555caaad50a3fca,0xaaae5636aa2a37ca,0xa29df555caa8bd54,0x544f898947249249,0x55595555556d54a4,0x92482492486a9248,0x242a822a75b9dba3,0xb7361b70fda1337d,0x822aa1f995c22aa1,0x7981892f06020aba,0x5180555b5191a3bb,0x25f8e894d109aa61,0x75481e0000048044,0x410435c09ce609de,0x283c12986db80060,0x21a000121140f23a,0xf02739873c530db7]:=by decide +kernel
theorem a21:Q 336 [0x49249d411,0x4952924148d48d70,0xd42d62d36ffdf526,0x524aa749409d49d4,0x924ea50084006191,0xdcc36f870dcd9c36,0x2b0dc61e1f52652a,0x7d258a402492513b,0x692800323b986f,0x861bc586eb3e1b6d,0xfc3ea2a9748aa3d1,0x500610410550e81,0x40baa0228123b993,0xc326164e2c96df92,0xdbf07d4920921524,0x924024a46b86a168,0x46a31eb663d49249,0xa90a82b9ae1a85a,0xb13a80fac58f40c4,0x24908000c21821,0x3481d808b03b23b,0x982f860b8582e5ce,0x3f6111a4ca48d49,0x924944ea49409d,0x429434b730df0c37,0xb0de2c36dbf37d9,0x6ca64964d34b2e96,0x1b2994c533ca5552,0xbcb75b0db507f269,0xa6961a9c74d3cd32,0x2fe43a695551e965,0x79e9528041028a94,0xa409a25454841b82,0x6507882026482430,0x4064864352012085,0x482c928821220f02,0x73473370278263d0,0x2450042034081512,0x1a21b3281c410d82,0x900934d21b229fd,0x202801429042a085,0xb248419a0804cf8,0x52444fc09c22fcdd,0xc39e298f4086c4a0,0x698084068102a243,0x44366518821b0412,0x265e08229df60a43,0x6453780001043400,0x6d40145020811c4,0x4134a6b94272f243,0x39a8ca66b6dc0000,0x926a00024801a348,0x35a2019dcf1cd82d,0xc3f884e5397ea37f]:=by decide +kernel
theorem a22:Q 352 [0x1242a492b624854,0x90aa049289289165,0x1a233426692cde61,0x158ecb6924824932,0x92b3d24041548d48,0xd42d4e3d57bd74f5,0x2d248249249d4958,0xe92020aa46a72ea1,0x69bcea49e8479c4e,0x9259249d4924abf4,0x9011d5137525750b,0x4de7524f423dea4c,0xa492402492513a9d,0x49d50275d55ba082,0x89bc4dc372570dc2,0xc36de70dd85e1f50,0x49001016041d8955,0xe129239c390b8de7,0x9b3555af04690a92,0x485402492510a925,0x2750015373a7874,0xc2e96df86f166fa9,0x2412490a924ea4aa,0x74801055234f8753,0x67560f589f5187de,0xa49209215249d492,0x80a9254fa91ae1a,0x11a85a6f3ad98f52,0x4924ea492492490a,0x8ae6b86a16846b,0x16847efa92494492,0x4924ea490490a245,0x235c350b4de74234,0x23f7d92202251d98,0x6802b3a80405416,0xb9ee1e85e6f3938b,0xcdbf9ea499499513,0x292567a4804994a0,0x18a08bb2391cdfdd,0x85bbcb77a78d2d24,0x904924ea4924e849,0x41d5235c350b5b3,0x4234231eaa52b3d2,0x4a900d492563a512,0xa9d27557eab74a04,0x9d108557854bc8e4,0x66be188e16231188,0xd07efa924924ea49,0x24e8547811d5735c,0x350b58b423423f7d]:=by decide +kernel
theorem a23:Q 368 [0x180120d0c520d,0xc5a38593c4c09a1,0xaac8d535aae7f319,0xcd5d9aab67de85ae,0xd96ceb6482d54565,0x9d180d341488aca,0x34cb5f1159468b3f,0x8b1f898c4c9b0a74,0x8743548828cc8948,0x14140519052bfc15,0xa30f912f9e1f9d2e,0x49cf14f2d7d15aba,0x2b47898040815408,0x100204064923b992,0x6b25cfe498c9c592,0xdbf07d5aba090040,0x40223c97ee7f5a78,0xacb6968e90401010,0x110e4b773f98d67,0xf530104920000104,0x2629110548a65411,0xc817c257c99c3182,0x2b88b031002c9c2c,0x5d60f000042080eb,0xa0420881d8031019,0x1dcc866b21b9fc87,0x8b6dfb6fe1f532b3,0x7597a4ca4998cc29,0x6a92405a92506294,0x1186b8e87f7dbba,0xe37766deeb6ff1f4,0x23400b2740203140,0x810140415fe0621,0x2226282bde21de12,0x9e39fe2c7d168358,0xba4800402aef010d,0xe49f73f8acb6b0f4,0x160e910ac04145ba,0xfc92f3315a2d24cb,0xa9256a2994ad492b,0xfd020a6526522926,0x5150c61d0ceebf85,0xe1f0cce1158ecb68,0xa2110aa322555ee1,0x5577a291451573a4,0x5175a044685f8178,0x248f066608ac1458,0x28b49249249d40ba,0x811881789578a4f,0x839856f925300620,0x44322d640d40041,0x9880111062888198,0x8bac0623423bafc0,0x6cb01f23b41e3287]:=by decide +kernel
theorem a24:Q 384 [0x15abff5fb,0xa56a4ad56d75a56a,0xb524aa4a94914525,0x52ab141e2dbf41bd,0x7f1293e2df775fa8,0xa2914aa4aaf1d72e,0x17de8a45148b28a2,0x8a56d05b7e5b0982,0x51f05bee0a2c1458,0x28b56a4924a95524,0xad4ada924bbf4082,0x95aaa56dd71e9e2b,0xe72dc6f1e712dd8e,0x9692492652481492,0x4ca4926502882046,0xb60a1e3905b05b2,0x7d42a4bdf49256af,0x5d79ebc74854bbf4,0x810182924bb70524,0xcaebd74e0a071050,0x68341a0ce7e5071a,0xfb7dd068345fab9f,0x4572e10208203041,0x420590410810510,0x7145b6df925b249f,0xe4f2496c9b5925b5,0x52e3d14522810570,0xe082082082096db7,0xe4a35c909924f725,0xbee496c9f524ca4a,0xd491495a96fe92b4,0x105249148b2eb454,0x2dbf4184e1273c28,0x385bee3bf4018801,0x1105a06a0020cc40,0x88811103203973a,0xc260326f80e5be3,0xbf6141a012090021,0xa820021208e04e13,0x5e730e78a63d4920,0x921524920124a20e,0xa20e8d6a169bceb1,0x63d4962924904194,0x90a92c5248201259,0xba489f4b7746b50b,0x4735b31ea58a58a4,0x900ca49250429250,0x275d597a082756de,0xfb70d9ac370b0d98,0xc37b387d00000429,0x12d5c44e412e70,0xd71cff0e7203fb3c,0x58f52492490a9241,0x2b9ae1a85a8c7a11,0xac58f549203ea488,0x46929a5085904904,0x9a510405c8205a7c,0xd0456ffba092190d]:=by decide +kernel
theorem a25:Q 400 [0xce7099be800,0x443400cd71199e80,0xcc71197e8104106,0x8e251e161e724a0,0xc0a032dc00088caf,0x16814329c0041766,0x2680088c9f0088c9,0x70c820b2b1f1181d,0xdc7e7472bf8dbf96,0x1ba0d91fea4962e9,0x3f6438bbc31ec2f6,0x3fb1fd1042750208,0x208208201c502080,0x714082c770415878,0x8c90992577279242,0xfe496c9f550b0763,0x3a4dd8de2e70bbb0,0x7d8ce8a281041018,0x20820a2814522816,0x410517232426495b,0xc9dd928b25164fa9,0x256a494495aa854f,0x848b82a7862f81b3,0x82b7f00620044416,0x81a81a820cc40088,0x811019c5175e203c,0x5a43c26036580eb7,0xe3b41c3ea2aa2914,0xab11d85ec1f60bb0,0x3d14522914522914,0x7105b7e8f70982c5,0x707905168a2914aa,0x4ab0fd84e189e8a4,0x5148b28a56d4816d,0xfa3bc260951c1998,0x28b05160fb188ea8,0x2eb0530fd4041064,0x20e0182082814882,0xeb05028105175828,0xe20a2c464a39c929,0xf93c92c37617a290,0x2cb09c1041052059,0x414816410410412,0xd88c909925372792,0x4b6496c9f554c1f4,0x5148a05175a04104,0x10610410410516db,0xf25164a37c929793,0xc928b27d60ba2084,0x82080c104108164,0x1042441c5020dac4,0x64a05c96593c9329,0xf24b64dad54c0f45,0x148a041147820820,0x82083e88c9f49099,0x24b2792456496d24,0x994ad45256a497be,0x973eb8f492651493,0x28a459c616df96c2,0x70b01e1e612da2fd]:=by decide +kernel
theorem a26:Q 416 [0x412480,0x104101510904a36,0xfe04e17be4ce22c1,0x45cf5a8e9200820a,0x4816424802904080,0x5b11921324bce4f2,0x496c92d93e869fa4,0x8164004151240849,0x2c8052802a988c9,0xa9925df27926a64d,0x4c9f40031035444c,0x6100347c321d8df0,0x5a06288820cc4440,0x66b4d3a0bc073301,0x865d8aec0787d492,0x56a49529239254a2,0x166e133e1a6e0bae,0x65e0affd2b55a92,0x55254a54a28a4aa5,0x562b2f697b49f12e,0x7e232775afdc0c46,0x200440b590350010,0x6623101110628881,0x945d7880eb8e9977,0xaf80e54e03f98ed0,0x78fa00006a889880,0x341c0208b450314,0x44106311c407231b,0xbc6c071cf01c57c7,0x6be7c69680013a90,0x102000262801314,0x2028c11c09c2dfce,0x6023c92d8f524ad4,0x8256a56aa164e12e,0xe1a3e063e196ec47,0x5efa49245256a4ad,0x4550d17096f05b70,0x3170ce7057aead4a,0xd492b6a4a9491452,0x552ab1687a63d2cf,0x896bf1187bad79e9,0x254a095382b3c341,0xc261c0c1c329c15d,0xfa495a90495aa856,0x384af867f817f866,0xb82bb749256a48a4,0xad48aa157e12ae0b,0x3e19ee198e0aebd2,0x56a49549529228a4,0xaa56d58aadd2fe94,0xfc4b2f8b3bdd6ba7]:=by decide +kernel
theorem a27:Q 432 [0xdb61,0xb11809063410cbf0,0x449195446aa89d53,0x5b927354a6a813d5,0xe54431a944a0431a,0x90c6a6ab865bced0,0x196cf8279b2fb916,0x39cf14f7a9240040,0x1a95403f9d24caf0,0x8000260d4e390730,0x534ad75447120855,0x24c334a0431a810c,0xa70501ba79b1fa37,0xb924e78a7a960406,0x8c069208aca018c9,0xf04491511aa13579,0x24e6a94d536baa6a,0xfdb60fe70301a08a,0xca018c9704491511,0xaa1354d2e49cd529,0xabeabcedb4cd87c9,0x5af369b2baed335f,0xf2a6d79b4cd77caf,0xb090c8f249249d8d,0x490a924a2485490a,0xa0492892891651ad,0xbf35c3e69a1cde5d,0x2d82fd4021520120,0x43521100c5f0828,0x2381386079cc39e2,0x98f524ca492892b5,0x24a0492892891659,0x50ecd3ae1384970b,0xefe1f4062b451020,0x4435bd56afc4c2a8,0x810011192026b4e3,0xa0dc199822af0435,0xe0b53c1f525aba6f,0xdade33f6b3869da8,0xed6710204100a220,0x7142040c63ba062,0x5a788c909925ff27,0x92433e496c9f5249,0x68e9b76af8cdc54e,0xd5769fa6ab809240,0x82124400810102a2,0x590967e2325c7e4,0x97dc9e4914f93532,0x7d45148255a8eab4,0xfe76914824520914,0xa00016dfa6bc260b,0x53c1e4145828b07d]:=by decide +kernel
theorem a28:Q 448 [0x10080021a804,0xd6711b3f2407e04e,0x369e730e61bf298f,0x424020041220608e,0x4e1bde730e6494c,0x7a0000410d000184,0x2810408e2209a51,0x1ca13979219cd465,0x335b6ed9f0420410,0x4204204204163b80,0x57a232426492c9e4,0x9319201727d1841b,0x1c00829906c5abe1,0xa3f1302614aa6b55,0x4aeaccc59e20f543,0x6eab65f7a9259249,0xd4924ea4d1749218,0x54a4f46ef50b4de7,0x524f423cddf49949,0x248015249289d492,0x813aeb43d04e854a,0x97e84e1b37386e16,0x1b6f386dd1f0b77c,0x8363809a9906c41,0xd07046db0cd591a,0xa38757064d6d5a1a,0xad8fd4b020d8e026,0xa641b10433fc11b6,0xd4ab3975548eae0c,0x9adab4354d1f9c4f,0xb68363b41a0d8821,0x9ee08db6a5585ab1,0x9757064ded5f5abc,0xef40188030800d40,0xd20030811c716778,0x8319a901c2f9a0b8,0xf0603bda8fd70fb,0x24910b205041b150,0x6c50219ce0a9308f,0x2af1b3f7249cf14f,0x377d2482490aaa49,0x3a9337d21232147e,0xd8e390730534067,0x5446a20855225049,0x31a86350219ae0a0,0x308f46f1a3f7249c,0xf14f389c08363809,0x241b104333c11241,0x5511aaa3757924e6,0xa94d502baadb7920,0x4ea902820d8a9263,0x410cc70549847945,0xf8d7fb924e78a7bd]:=by decide +kernel
theorem a29:R 464 9 (p [0x10,0x4340006d44028104,0x8e22082535ca139,0x79219cd465335b6e,0x8515248548249289,0x24a5292095b51a6b,0x34c3e6a0fcd998b7,0xc42e33017a002096,0x435040292441e0,0x4e1c7e730e78a63d,0x480412410a905900,0x21a843500d370828,0xb7781387179cc39e,0x298f520280142904,0x2a0850b2106684c5,0xd2f0a48b6f870f,0x9cc39e29a1524921,0x5035249243549240,0xd48515a4ea2c8d7d,0xbd3a3a5ddf4b87ed,0x9b6bfd4932924a2,0x4ad4928124a24a24,0x596542e3753b84e1,0xd5c2e0f84c603158,0x20035bc44e4,0x40586b8a6793382d,0x78da70e7809c7a10,0x844000421231f02,0x70dff3987324b63d])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29))))))
end Cp9u3d3
namespace Cp9u3d2
def R:=h7 B p9u3d2 p9u3d3 473 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d2 i n:=d1 Cp9u3d3.safe ok
theorem a0:Q 0 [0x85,0x150a924824854928,0x8542a14595a150a2,0xcad5299068c52482,0x4828a13716684cd2,0x99b4337e7532d90f,0xd14514549bac9ac8,0xa2cac5140aec80c5,0x14575d35d75d35d0,0x1ba01f59e2ca6135,0x9819d67f3a996c57,0xea49d49265d09265,0x2404f4a94c829249,0x3a850924ea142053,0xa0d4e82f16530982,0xe860bf982ea60ba9,0xaefd405f42a64549,0xa150a998034ca499,0x49265d092b524a24,0x920920a266115c22,0xb2984e1a1c3f384b,0x603f40341a000232,0xe8068006a44340a0,0x104340a0690d029,0xa93c080e1a1d3527,0x2e2e509cbab97e6b,0xb2db4c57a8ad4285,0x4c8a9342a15329d4,0xca499492519752b5,0x24a04928928a3299,0x845708aca6138687,0xbc9e12d80fd490a,0x90a85492090a2a49,0x442a49048542aa53,0xa0d42a414509b8b3,0x4266d0cd299bf33d,0x96c87e8b2b145145,0x159b4db45159958a,0x33958a28a1bb4662,0xb2c9ac8cd900bbcf,0x96f3a194deaef3f5,0xc83cb7cba5a480ae,0x92404f4a94c84906,0xd241b1494920da54,0xa1436930906d2a53,0xa112804e480c9023,0x94f167b099ee867b,0xf99ecb67b298afd9,0x200e480cd4cc6c66,0x419c849305364066,0x366360a03498331b,0x31b1dc0304078060,0xba0301fb4f665309,0xb4e86d3793aecb6d,0x3c9b4c568542a152,0x15249008542a150a,0x8369942a1524a0a6,0xa4904901090039b8,0xb3406e6bd5cda19b,0xeb3d96c57e800d00,0x124340a01a0018d,0x10d02800414d0248,0x6817020386874d49,0xcb8b94272eae5f9b,0x8cb6d39d7ea2b493,0xa90a994994a24995,0xa1524a042a1524a,0x24ea7528e9b1d4e8,0x2f66530982e860b8,0x3382ee2e0b2d90c5,0x72401c9019a338d8,0x2c8339094700e601,0xc16406698d828334,0x771b0505d85a78b2,0x984da7ab69fcd765,0xb69fad315a49d492,0x75329d4c82926524,0x2f4ca013a641252,0x4ea153a9d052753a,0x9d4e828176105e2c,0xa61305d0c17eb05d,0x4c17535dfb0b2e80,0x7d975975901b30b2,0x17759007b203003,0xbaebae80dd75d01b,0xa2bd9c2fc2718f8c,0x7ea7de4e83418afd]:=by decide +kernel
theorem a1:Q 16 [0x12401c9019,0xa998d8cc83390927,0x6b059019a998d828,0xd260cd4cc6c7411,0xdc219798060ba031,0x3c145699ac1de13,0x69b2da7caece6d31,0x5b4f272488012484,0xa3307fe48a0b31a9,0x4800480c7884c0a,0x7ed9e043e073ed5e,0xf5a6cb68542a1521,0x5249008542a150a8,0x36998287dd0a8549,0x282a152482480243,0x9e0d119be9a0df37,0x566f27b2d8ac5692,0xa52492a50a2254a4,0x92a50ba949243582,0xa4a942888369dc08,0xe0a2eb8bd66ffae,0xaf5f99ecb76eada7,0xe800d000124340a0,0x1a0018d10d028004,0x960a0490d02830c8,0x6874d49c14594d72,0x84e5d5cb3371e13d,0xa62bd675e9275215,0x32925124ca0f7a15,0x2652810a85492893,0xaea4d3b1d3528ea7,0x63a9d05ecca61305,0xd0c162b05bc9c165,0xb21fa92752153293,0x2944932a142a4940,0x8542a49449d4ec74,0xd4a3a9d05d7430e8,0x17b306384c164b05,0xfa0be41673218ac1,0x4410f3a20a208ed1,0xc411da2c828b20a3,0x63051243be8d8c98,0xeb921b0476482082,0x3b061043608a0820,0x8ec184174174105d,0x4060ba3b08f82eb,0xa2bc582fc26bbc83,0xaefe6bb45aed16bb,0xf401080042310448,0x432062000eb8c492,0x642039e008442089,0x8744221044843a0,0x8ec061c721ecc16e,0x1321eac86f275d96,0xe1c610dfe30e23bc,0x407886de1c435f0e,0x21a70cf80c32e18f,0x8611dc2038477080,0xe10c38ec23e17f15,0xe2c15e13d5eac57f,0x34596c57ea49d492,0x1532944932920bba,0x15281242a152890a,0x9d4a28e80e3a9d05,0xecca61305d0c16f2,0x7058ac165b21fb24,0x1c9019a338d82c8,0x339094705be601c1,0x6406698d82833477,0x1b050618ec75d698,0x8c14e136992da7ca,0xecb6d315b4fd493a,0x924ea653a990524c,0xa482ce99415f4c92,0x8a49d42a753a0a4e,0xa753a9d0502e8ec1,0x747611f4e82c4609,0xf0982c960be417e8,0x2cc6bb15c9007240,0x6601c6700e3320ce,0x4251c15798e01c0a,0x7c80cc038ee01c74,0x198071dc038e823b,0x8428ed3d9825c26d,0x3d5b4de4ebb2dc2c,0xba13f65d65d6406c,0xc2c84ddd6425ec84,0x9f175d75d01baeba,0x3747611f08bfbb3,0x4784d96cbf5e4fe,0xfa2b15eb75b821fb,0x64de575c53565c10,0x755a7807adc0ffb6,0x37add6a6c269b81a,0xa5307b94f1b684d5,0x77b213c6839c1bf,0xb26f2bae355971aa,0xb4c1ae0cfc434de5,0x75c53565c0c755a7,0x8869b05f82dc15f8,0xa6a829d3609f04b8,0x23d362b4daed5043,0xca03755a65315aad,0x39456a81fc0ee06f]:=by decide +kernel
theorem a2:Q 32 [0xb7,0xc0a0016b80208002,0xc0a2102922cf0280,0xb00913134082082,0x82a724c6eff718b,0x1dc726771d6dc77b,0x2dd4cf7ea4a94924,0xa942e495292a52a5,0xba2485a72495285,0xc8175601a77577fe,0xaf37d6b7adec365b,0xb457ee3f524ea42a,0x6524a249942b742a,0x4ca502150a925147,0x4062af42ab5d8a3a,0x9d05bbfce6f3705d,0x6c165b05e03c365b,0x5fb2401c9019807,0x19c038cc83390947,0xe0a9f00e02e406,0x601c7700e0a0cc03,0x8ee01c74176169bb,0xfce6f3769bf9da77,0xb5dd4c87e90cc6eb,0x2e8a7d975975901b,0x2eb2297759147b20,0x3143baebae80dd75,0xd01bbe88e29efd78,0xcbc65f59fc96d07e,0xfa9275248542a4c8,0x2926525db42a13fa,0x49490a854814854,0x2a4e828176105bbf,0xce6f3705d6c177b0,0xd96c365b5dfb2480,0x3066a6338d8cc833,0x904be8e123c1700e,0xb2033531dc6c741,0x9a98ee363a0879e1,0xdfc7700c1740613,0xf69ecc21e136989d,0xda6f274596d254a4,0x9201b8ca54a492a5,0xba94924a9428492,0xa50ba21da7702038,0xcb3a88f57abebabd,0x7e6bb2dda2b69fa9,0x9137899d0a991526,0x8542a6532ea4d331,0x93526532924a3299,0x4ad4928124a24a28,0xca66115c3b32984e,0x1a1c2f2784b603f4,0x341a000206e3201,0xa0018d10d0280041,0xd0281a4340a6a4c,0x1864343a6a4e32cc,0xbb394272d8be599a,0xecb6d315ebea850a,0x9915268542a653a9,0x98c9a92652494653,0x295a925024944944,0x8b2c86dd43ec2230,0x8384e125c2f2784c,0x60315c19c924466a,0x65b8d96c888ce619,0xc170ce0b212ae117,0xc170ce0a8cd4c671,0xb1946c7886be3386,0x68b23309ba8fa6a3,0x93b83fe36a3e5f3e,0x5b12f93a241124c2,0x51289d0901a4113a,0x241124877d12890a,0xf924c75c99093806,0x4922571588d36134,0xdead37ca6cb69b12,0x78da69807a0d01ba,0x6b34d300f4d34c03,0xd0901d7848389c12,0x79055446a83dd5d5,0xabca6cb6a81fe1b2,0x91e484cd4c6447e,0x237c6c86c117c849,0x3a582c84cd4c1444,0xe93c6c266a63a21f,0x10be36131d725dc1,0x6f242af0514a7b32,0x994e8743833faea6,0x5b2994c57ea150a9,0x215249008542a150,0xa850d883d0b0501a,0x42a494150a924124,0x4471371668acd09,0x9bab37e67b2d80fd]:=by decide +kernel
theorem a3:Q 48 [0x87ce854,0x90f7d24904836854,0xea1506c3648f5d0a,0x906d241b4c929248,0x24822477ebd119ef,0xd3d84cf6fe73df27,0xb318aea60a208f3d,0x1051051c411da2c8,0x23b459051b182892,0x3c7449823920b047,0x648efc1041041218,0x22823b05d0418410,0x182e823b05d04760,0x31cf82e82eba6377,0xf8d5c26bba87aeef,0x6bb45aed16bbf524,0xea490a994a249949,0xedd0a94092150a9,0x44854ea51474063a,0xf8ea74162339bcdc,0x175b05f20b3186cb,0x60bf401080042190,0x448432062001d38c,0x49464203600843a0,0x890814421d044843,0xa0c23b1cf8743ae9,0xc4634f0990c9643,0xe486635dd4c17ec9,0x724066a60ba332,0xce4251d1d782e1c,0xbc9019a982e80cd4,0xc1747411dba11705,0xd8eb4c4634709b4c,0x96d3e5766369fad3,0x15c09ca60e3e4907,0xf0e7a61bfc1bbe1,0xb7c8640e38e981bc,0xa6531c6e309c71d3,0x374d8d9e40f38ed,0x81bc3db8c272471c,0x374ce386e71c2dc6,0xbf0171c71c7a671c,0x3de21c05a6c6af0e,0x79c70b7163c05b8d,0xddf869e9b1a3e71a,0x6d77886e3777e71b,0x8c67e85150a924a2,0x485490aa042a1459,0x5a150a2cad529906,0x805a49449451d46c,0x5dcd099a7336b66d,0xec365b31fa28a28a,0x93a5901b228b2b14,0x518b8a0316b8a2d2,0xe80dda5d01ba0314,0xfbab3319cde6eb31,0x9bacef65b2d98fd4,0x952924cbb9254a48,0x54a942e8924a942e,0x492a50b902eac034,0xeeaeffd5e6fad6f5,0xbd86cb7696d77ea6,0x465e32742a64549a,0x150a998c80c63e85,0x4994ca4932ec495a,0x925024944945194c,0xc26384c67379bc35,0xb86f6e96e1f64803,0x92691976419c84cc,0x398d80b934d300e,0xba698070501a4f0,0xc1c0305d01a4da6,0xeff39bcdda6fe769,0xded77532198c8663,0x40b42a64549a150a,0x994ea1524ca4928c,0xba95a92502494494,0x5195098e1319cde6,0xf0d6e1bdba5b87d4,0x90a90a85492890a2,0xa48550249448542a,0xa50a0d00b4a28ea3,0x62ee6bcdcdad9a73,0x36f61b2d9efd1656,0x28a28a2d368ced14,0x5665628ce5628a28,0xbfc51982e96466c8,0xcc52ecbce94ef3ad,0x9ce4cef3bd96cb72,0xfa5a15218ba490a,0x952991878c1c9485,0x42ff490a2924a4a9,0x4a9428bdd264a54a,0x54a745de2e725122,0x8f427f24064f6ce6,0xeff39c37eb75b863,0xdecb65b399ccc7ea,0x150a921524944854,0x2a150b0501a4d0a9,0xa921458124a24a2,0x45946bbfcd2d9af3,0x736b66dedd2d9efd]:=by decide +kernel
theorem a4:Q 64 [0x4c70097e06a31,0x8200016016692200,0xb0350682de70404,0x91dc400b25e8e480,0xe00c1b03e5e16e3c,0xdb8f06e3bdb8f9e7,0xe67bf76bb12df139,0x5d72b2ec495e4a75,0x76d7127c9271baab,0x89cacb95971a4977,0x9ab89237913c88f8,0x97a3930aa4aaaeaa,0x80d5247eb31f7cbc,0x2f9dde0f07cdef9f,0x5f3cfbe8341a0034,0x12400d068341648,0x706c941a01a06375,0x80082047190612c2,0xe5793cb9b95eeee3,0xbda8fe66fb249649,0xb6961ba492c8acb3,0x4b0dd24c6cba030e,0xc4390e8acd2cd5f7,0xb7de6df72e785bd,0xeec7f37df32fa0a2,0x91fd104768e20a3,0x8823b471051051b1,0x9247746c6491bd12,0x5e8e482c14411d83,0x820824304d04106,0x184101823b040608,0x20304073385f39b5,0xdbddd777b5dfcd77,0xcaefd871848cf8c3,0x8917c77880f18712,0x2b913c88f890fc86,0xe03c618477080e10,0x1909e1018ee670bd,0xde6e66f77793fcf9,0xe7df40108068c40c,0x20031042f0681a40,0xd06818410060d06,0x186098870be73643,0x7bb90de4e43e5a6f,0x2705fb2401c9159a,0x63a598c833915da6,0x1c3645669a58682,0x301909e69807215,0x75b5a70be736d325,0xb4ef763b8b90fd21,0xf200082000080188,0x3140503188886a0,0x1b082082050922ef,0x27083f1fcf3926a,0x6001088433048432,0x62002038c47ee24,0x207be00843b04843,0xa210ec1210e823cf,0xec8410190cc638f,0x990c82e43e51753,0x42008206c32062,0x14624890800420,0x5820108160820ec3,0xa196642090c46387,0x990dfce43beb90c,0xc6bba982fd440f42,0xa64549a150a994ea,0x6632034932924a32,0x994ad4928124a24a,0x28ca84c70bbfce6f,0x3786b70dedd2dc3e,0x80210000d8660031,0xffc1221a03600,0x104840a0412102c2,0x930476032cc84101,0xc29321bbfc6fe132,0x1cf1c87332198d77,0x5305fa836854c8a9,0x342a1532997600d0,0xa926524994c8495a,0x9251249049048b2a,0x1f61118ddc27092e,0x1e613180c5600203,0x8000a19820ffc000,0xb00912501b000a05,0x5a4e080b0050ec1,0x160982392e80d82,0xe0e9c939ca9dc613,0x71d6dc77b719ccb6,0x5b3dfa07ee4a1013,0x93012492012492a,0x404c24c254809849,0x84923c7449304704,0xc24e2472e4c84926,0x3ae6311a6c6ce9b7,0xf3a6f94dd4d363ef]:=by decide +kernel
theorem a5:Q 80 [0x6a0d9a6a00,0x6a0d5751052049,0x41b341086697bc1a,0xc3a0575b467c319,0xe8c66f7771d6c67a,0xbb1eaf59d7ca6b97,0xf72c23e5fd90f860,0x3abbbef86037a7be,0xff71df84fcbfb965,0x2f380cbbf2bee52e,0xbbeff72973c86437,0xd90df72beff72acc,0xb8e5bf21bec86d32,0x590e78efb19b4c96,0x33b17beff6fbfdfe,0xcb6f2e8e57b7cb29,0x6bcb4efb2cfbecb2,0xf2becb1f2bce57b7,0xcaf6f71e8dc70372,0xc395fe5d1beea2f2,0x95dcade56771b8df,0x655f7dcafbfdcab3,0x2ab953ca8efb71c2,0xdc96e3777bec66fb,0x2594fd96fbfd94dd,0xe0efb7678db08343,0xa0db01a6d20c6e84,0xe8acba2b28d0920a,0x3e48c4ec29d21c29,0x5446a93fd525a6e1,0x8eac19d529780210,0xd18818400620a4e,0xd034831068340c2,0x10c2f310c84060c,0x30945c4121d090c4,0x700f94b90e85e438,0x6b90f01ed379382f,0xd004204231031044,0x84320622118828f8,0x2499086442210011,0x210e884430945c11,0xd886420328387642,0x8ec862327784c86,0x4b218ad7650f0042,0xc40c21a1903100,0xd24205000c21a05,0x352210ec20c3094,0x1c4843a4311939c2,0x6432590f9219cda7,0x67058ae5b2992c9,0x2c964d34b0dd2c36,0x5b25a5edf25a5edf,0x25a5edf1c729549f,0xf2dd2daf6f86d2c3,0x92c964d34b0dd2be,0xc9ef0d8e38e3cfb9,0xfd2beff70d9566,0x9b277cce387bce38,0xbc4e79ae95569e9,0x6559e96559834d06,0x8020800340da8801,0xa0d35efe3518c960,0xce4a053656041003,0x882096172e6e5e6,0x57bbf37b69fccdf4,0xd361c65c65fd9a69,0xaf7f263e24b73653,0x61865865348fe467,0x8407080f5fdbe5f7,0x79bfdccf9bdbc9fe,0x6b3f4010818c3040,0x62097e06a312440,0x841b04008ec410,0x762192886021c2f7,0x79b21bddc877d721,0xf2bbf982fd04df06,0x8c4d7983728c6300,0x60d00620630c1001,0xa818400410238882,0x1dec076bfdde6c,0x6f7701ded47f387,0xd924b24d8c3a492c,0x8aeb34b0dd24d34b,0xdd018761dc87455,0x5d2cd5f70b7de6df,0x6f775ddeec7f37df,0x32fa3126b933c1a3,0x135e60d18c2f318c,0x18340c46200d8c3,0x1a81a400610238,0xe245f104c0379380,0xe90fbbcd80deee03,0xbda8de4f0fa00340,0x341a0410034d036a,0x20020806a2192836,0x4a0d06110412c2e5,0xcdcb8397971deda7,0xf337d35efe69a6e3,0xacbaca6e2f7f35f6,0xf7f3653417a927cd,0x94db1915f119e233,0xd647f0b91fcb9f9a,0x47e4fef7cfade74b]:=by decide +kernel
theorem a6:Q 96 [0x25b2992,0xc964934d2c374b0d,0x92da76f92d2f6f94,0xca638e52a9d9e5ba,0x5b5edf0db4ebf259,0x2c71c973ee4ba57d,0x9a9e1b2ace4d34b0,0xdd2c35367579a587,0xbce380bd2cd74aab,0x4f4b2acf4b29d3c1,0xa6800410d0001b51,0xa0d069af7f1a8c,0x64b06725029a7470,0x20801844104a6b97,0x4729cfe57bbbf9eb,0x6d3a19be8000c618,0x2420007070351892,0x2034b802106c1002,0x3b1041d8864a2180,0x87c32d7e8c86f772,0x1bf9c867375dd0c1,0x7e83978341a31ca3,0x18cc657983400063,0xc131000184068f0,0x20811c441000dfce,0x3abb969f46037bb,0x80eb6a3a1c3ec924,0x9b1874b24915d669,0x61ba1b22bb4b0dd0,0x18761dc874d34b35,0x7df0df7a37dbddd7,0x75bb1eadf672797d,0x189c7ce2e0d068c4,0x630bcc633195e60d,0x31000d8c3310001,0xa41a818408e38991,0xc41300f56037a796,0x7f46037bb80eb6a3,0xa1c3e9a69a6c38cb,0x89a682f136f9b29a,0x70f86196194d798e,0xcc7f0cb0caa3fdc2,0x7cb2f38ffdcce2bf,0xc796fc19d67e800,0x38381a8c6080b00,0x59a48803601606,0xa2182024cbe20059,0x306f24072501b34d,0xff0179f86e3d1b8f,0x6e3adb8cdefaba1,0x9efddaed89caeb95,0x97626ef373aa6dfd,0xb124e375571a1f53,0x3f9395972b2e84da,0xe6cf571265731b98,0xbf1306f261549555,0xd55955363eb31f2e,0xff0cb0e57f25e0df,0xcf5bd5d0cd7e6b72,0x5fa0d06800012434,0x341a0d059abc1b2,0x5068006375805024,0x811c64104bc39757,0x2e8e57bbb8eb6a3d,0x59be8341a0000410,0xd028341a01631ca3,0x68006d4436d0208,0x68151c443406e1a2,0x9978729a9e52b7cb,0x8371d6d474335962,0x9a7c514514534b9a,0x3cdd4514361b198a,0x28a1b0d9a1ccfe28,0x6c366e36330be25d,0x73599dccde5772b3,0xbb3f0760fade23e8,0x6003462001848403,0x338340c40d20c443,0xbcc43250681a151,0xc00c30983c41310f,0x8655fd190c9643a1,0x790eb6d3a182fd05,0x105104768e20a388,0x23b4710476882892,0x65f46c64995d1260,0xde482c146c608ec1,0x84106104060c2082,0xc30820304760820,0xca090cb8fc32abe8,0xd76f775dd43d7790,0x75d993d77ec38c38,0xc38991c77880cc7f,0x8c3898dcc5f8989c,0xc3e03c4c2f0c260f,0x1dc2038407080c76,0x5bfe1953f464b7bb,0xeaf566072ff92fd0,0x68c40c2420005,0xf70681a418834420,0x6104941a0c30c131,0xf86547d190deee4,0x3d590eb6d3a182fd]:=by decide +kernel
theorem a7:Q 112 [0xd46a00004935028d,0x46a016016311ac17,0x5000921a05068d20,0x2c0bad10d168cee7,0x8e8f1cd9ede6f884,0xe53c7ea75fd75447,0xa21f1d46728cd0ff,0xa82c178ea339467a,0x82d0afab4c864305,0xbed04f88cf17ebdc,0xc279b09bcdc26133,0xe799bd0ee56742a4,0x2a152492090a8549,0x2486a90a2b0d0b25,0x42a485b46a90a2a1,0x3d4591b73a747484,0xe994bd2f37b4267c,0x7f521bd248368548,0x541b4284920da152,0x41b42805a41b42a4,0x2aa50a121452505e,0x8364a0d9243260de,0xfd7b9c0f4703cdc0,0xc270309c0c267bff,0x454338a28a28a85f,0xd8a68a28a28a1b1,0x4d42b8a28a84f0d8,0xa68a81f1502e8474,0x1fbf5ee7a3d184f3,0x6130984c267b7f50,0xa9242a152482490a,0x854921aa42a15248,0x292a150a2c591b73,0xa7474e6e909d2f37,0xb4267aff620de492,0x69a605c164934cd3,0x981705934d31b052,0x505f20a6e2710c9b,0x5faf7385be8e16f9,0xb85bc99c261371fa,0xe309c964926dad98,0xd82c9269ad7da09e,0x6360b26da6360a4a,0x7f698870556dd5f,0x7237de8df7bb85bb,0xcdc26f5797d941be,0xad49248542ab5049,0x24a965ede8556a18,0xa49528556a0906c5,0xb3ba1506c540ba24,0x956dd71b9b3a3673,0x70379bb21364267a,0x7c99a1335866a03c,0xd34d4039ffe53fbc,0xa7ef3526684cd3f3,0xb0e366b0cd619ec2,0x67b7df9f7cfae684,0xcd34f66ca6ca78f3,0xe799bcd6d9ecf729,0xf1e5599adb3df9ed,0xcf5ee3f4f6ee797d,0x3d3e4c0068340020,0x868000da8968141a,0xd1a8864a0d029a7,0x9f020801844104a6,0xb94edf2bb3e5c1b8,0xeb6d3a19be8d841a,0x1d30d701a0a76274,0x565d159463641a1d,0x9078724627614e8,0x6e14aa6b54eceae0,0xd375b5686a9e5d0a,0x85490a85492090a2,0xa150a8369980342a,0x150a2cad24a5290a,0x8541b428350a9048,0xb28d359a78f34ebe,0x6b2cd999eeb603a1,0xc9249b6961ba5924,0x8acb34b0dd0d936d,0x2c374061d88721d1,0x5b66b35d5f66b7de,0x8df72e785bd6ec7a,0xb7deae5f40108c40,0x310448432211880,0xf0e092642191088,0x4422104762102104,0x4843b210ec8411d9,0xcd6757d190e6643,0xd5aecefe92a52492,0xa50a2254a492a50b,0xa949240dd46b0548,0x1a851002c53bba14,0x1766a6bd427a92f5,0x999eeb7acebda62b]:=by decide +kernel
theorem a8:Q 128 [0x48,0x12085013ce10a8,0x2142c80100680340,0x86a0e8c200d0095f,0xa4923855f89df90,0xf873c53493ae481,0x28a2506d22494e,0x7928364929c74492,0xf470482c9100248e,0xc124080104024949,0x38248ec90491d930,0x16493db467c8d365,0x574df29b1aba6c17,0xe9b4df8140a136e0,0x135e48908640a1,0x34e2a67c0a050997,0x4c7a61c0a4a5fc94,0xbb8001224296f4b3,0x87404af922421d89,0x1f0ea43d20e4a55c,0x94a7a31e467572a7,0x93bf760b7057a51c,0xb690002410a90093,0xf0850b200401a002,0x10d41d0029248e15,0x1e73126f0e78a600,0x49780008202c0a00,0x2c000b0292032280,0x410160502090814,0x9493880b2407e88d,0xc6137192dc7cb8c5,0x8e2b159efd148068,0x921a051483400,0x31a2902d20010434,0xa0490d029291f90,0x161d9447284e525c,0xbcb8cc608701b9be,0xa5809a2cad489272,0xa917542a62b28995,0x51c8268488238242,0x43c927435591aa53,0xf57769b39aa0ef54,0xa72401c9019a98ce,0x3648339092707ded,0xd6c1640663546f38,0x2e360331b1dc6c04,0x76ee47e3a08edd48,0x3c699acf4e1369b2,0xda7caece6d3c9b4c,0x5735951ff0d95eff,0x2596472992c9648e,0x487f3ee23df4afb9,0x1c36559cd64a6bdf,0xe1b0d88ef86aa8e7,0x9ae9657bfc37544b,0xc9269a57da37e1ba,0x586ca8d7934d2c37,0x4b0d467a31e6f602,0xf22fe22df4aab4f2,0x2be6ba59567a5951,0x4e28ac3145b45d45,0x145145b45d50fe28,0xa2d229a2a1bd0ce2,0xa0dc596d7bfdcded,0xe89f7b7e6c26f370,0x984d01fea1524851,0x52092490a8548223,0xd248542a4120da88,0x541b42805a16236e,0x74e8e9cdd213a427,0x309a01fd428ac34,0x2a150aad42c950a8,0x5492145482492482,0x21d249048551446b,0xf5cd867d3a3a7374,0xbcded099fffd56a4,0x92428a124924ad42,0x8c52492a50a12152,0xda172cad06ab71b,0x9b3a367370379bb2,0xf576704f2fa85158,0x68542a150a2b0d0b,0x595868542a49242,0x8a35492490d52490,0x485150bea2c8d099,0xb0cfa7474e6e979b,0xda133fbfa35006a0,0x1ac14d000020cc4,0xd46687f02800690d,0x28346901605d688,0x68b46773c7478e6c,0x26f37c42729fbf54,0x4bab524924ad4284,0x92485a4629249528,0x5090a906d0b96568,0x355b8dcd9d1b39b8,0x1bcdd99bfb3a397d]:=by decide +kernel
theorem a9:Q 144 [0xa9492490d40aa954,0x8ac342aa4561ab50,0xaa9548145492486a,0x924a042a8252b547,0xfda13b7476e6c261,0x3b4266fa29028068,0x104340a29068ac30,0x281429fc0b94ae29,0x821b2a7fc0a04,0x10d02a75d36e224b,0xc3b0dc0396472aaf,0xe5dd8e3ce610f29a,0x40009042a4029dd0,0x5684292801141e80,0x89083b0080b4050,0xc91c2d7cddc1c3c,0x55ba6ca602abd014,0x34018086a0ca400,0x9042a41642281d0,0x402122a9e487e169,0xe6ee1cf14c054fa0,0x2806800034086a0c,0xa405000403482152,0xb21066820135e14,0x9152f11ef0b3f377,0xe78a60d02834006,0x81000c0340036a00,0xa2800410d953fe05,0x208681418440587,0x61b8072c8e509ca5,0x8f966636f39b4ca6,0x6faa94a942a49240,0x249243502a150aad,0x42aa552051524804,0x2a8252b5b9da76fb,0x4276e6e06f37b426,0x6fa0d02902800410,0xd02800d18d10d955,0x1e0d02805817299c,0x520410d02929a710,0x161986e19cb2394a,0x6f2f2e33983fca62,0xb0c5145145b45d45,0x14515862dac31656,0x1aa1c51691651436,0x99f14862cb6bdfe9,0x2ef7f8dbdbe91f03,0x7933c6deae7e7a58,0x53f80029dc0b40b0,0x40000581681416c3,0x8210c00580281608,0x94e788430292f47,0x269028b09477dcdc,0x7a371e6dc6137184,0xc26133dfbb610653,0x7e9b6533ec49231b,0x20c6e553ef24194b,0xfa12132e48249d0d,0xdb00d591aa587579,0x4d9cd529aa077ca5,0x7db1395d72b4e154,0x9ea47575db139597,0x2b4e1547ec357550,0xba7bf1395972b4e1,0x546ea2f57129c74c,0x7a61f12f47245249,0x56556d56db51cf23,0x3b395fc9ffbb1b3c,0x37c1ee5351384cfb,0xfeaa50aa94924904,0xa942a150aa90da87,0xd0b299524921aa49,0x2090aa094aa75b9e,0xa13b7476e6e06f37,0xb4266fa00341a001,0x4340a0d068ac300,0xda8028a0d068058,0x364a0d0208681418,0x44058761b80729ae,0x509ca6a79666e339,0xb4ca66b2e6b25924,0xd34b0dd2c9ac9610,0xe10d550bcd61b2b0,0xe4d34b0dd094b7cc,0x4380bd34aaa8f2af,0xb91bef770b739835,0xca7295dcd34d3541,0xea0794672a7fcd34,0xd0582d3ee9ef34d9,0x5b0c160b940729a3,0xb4b380c860b95468,0xdf359f3c264f7e46,0xbe7306794cceeecf]:=by decide +kernel
theorem a10:Q 160 [0x10a,0x2a49215009249442,0xa150a8542aa50a0d,0x6a4940836820a9b,0x9d26ba4d74c2e98b,0xbc0f166fa28a2a4c,0x575262ca2a4c5145,0x156ee2ca68a2d2ec,0xa6bab1f761761d61,0x4f2391d25e14f0b8,0x53d29fa7cb79d2d2,0x152428a900921521,0x50a2b6d288542a42,0xa152812cdd04ad75,0x28741b068d42a6e7,0x4f0e985d32a7a446,0x23c5fbea152ddd24,0x90a28daa492a52a5,0xab6f6daa968e92a,0x52a506d6ceb5f572,0x597ac5d61e94a1d0,0x6c20b500b556af2b,0x6e472335f0c470b1,0x1bbfc47b31188fdf,0x50a8542a150a2ad3,0xd0a2542a42a49214,0x5012492885492813,0xa820a9d9d373a787,0x4c2e977f86f166fa,0xd068a93068140a0,0x5c1b028068006d44,0x36d0008203408201,0x4184410532c8e5b9,0xcbc396162377fb4f,0x166fa952924a94a9,0x428892485a720da4,0x92a50ba20da54a14,0x2081ba5b6e769aed,0x85daeff81e2ed11c,0xbe8a2a4c51451568,0xe2ca68adb1451436,0x28a2d21b94d0dabd,0xc360b0d82f591dce,0x6f09f81bd1fe06f,0x72794f8ad67ea4ea,0x59fa15285248042a,0x15249288368362b6,0xd06e10d06d24c86e,0x41b0dabbd04148e,0xe703e1c0f670311c,0xddff03d982fd49d,0x492cdd3a965e94a1,0xd0a014906d06d254,0xa14941b41b41b483,0x6a942924a0d86c02,0xd06c02d0349593c8,0xee703e1c0e170377,0xfc0f170311fbe86d,0xd58f86e158bac3dd,0x583abfc87086c361,0xb0d86c36430dabdc,0x361b57786c364305,0x82d59e1b05ab9e47,0x7335f0c470bd9e2c,0x46ed7f7d49d492b7,0xd0a9240248542a49,0x441b42a0da494001,0x68368361b08291dc,0xe07c381c2e07b381,0x88e07b305fa04200,0x490d0280001802,0xe1a0505b6c003486,0x81402c40d9b04340,0x6e47733df0cf70b3,0xd98cf78b21fa0b11,0xa4ea4b542a56ba48,0x490a85492883685,0xdb6d06d24a041b0,0xdb6d06d06d40d9a0,0x48ee703e1c0e1703,0x77fc0ddff03c582f,0xd02100002480b028,0x1802e1a0505b6,0xc00348680d80582d,0x59e208680daa1bb6,0x47733df0cf70b3db,0xbfcf62b21fa0b11a,0x5aa492950ab54052,0x924a942a506a92a4,0x370a741b4a041b0d,0xab1d06d06d00a86e,0xd19dce07c381c2e0,0x6eff81ece078bd7d]:=by decide +kernel
theorem a11:Q 176 [0x246a492d50b40a8,0x5468a9342a35d79a,0x153aa94e814d4924,0xa03524a040b41052,0xa3fe535ca6b96171,0x778bbc2df166fa69,0xaf334d60bc2bff36,0x534d34160b94166b,0x6db60b05ca0b94d6,0xdaf9d78e0b2182c8,0x7ac8ee708f35c23d,0xf2e6331ecf16b3f5,0x27524c0f48542a40,0x2492150a9441b490,0xa854a041b4016036,0x8368360361b0a477,0x381f0e070b8188e0,0x62381e2c17ea617a,0x153a2b6d0a854ea0,0xda763a0b49949248,0x4924a27524a04ea,0x8ea7400588e43f0c,0xf0dd5dc376bf0dbb,0xfc362b87d49d4925,0xaa54a14449249528,0x5c836924a942e883,0x6906d0a10b606e06,0xc36fbb9c0f870385,0xc0ddff0311c0c472,0xfa9d613b07d0a9d1,0x5b68542a753a1b59,0xa763a0b4b1492480,0xc52492821492813a,0xeaefd011d4e82de9,0xe8f786786de9e1ba,0x4386cc61bd9c3ea0,0x305d001303d0428,0x10a40008000d0806,0xc0012f7c20b8f89c,0x1214290a23be179e,0x3e5e1ce301c56530,0xb5db2ffd6c905aa8,0xa91a1180d05320c6,0xe997df20d0e8bd70,0xbb7898c4ec29d21d,0xd551cea977d57cb,0x98ce6a94d55fba14,0x542a150a921520b1,0x42a14595a150a836,0x9980342a42a494a5,0x249049048b28d119,0xa7ef3512e6973cd9,0x998ce603298a28a9,0x36d8a2bac9ac8a2c,0xac51436cafbc5152,0x62ba280c575d35d1,0xdae7dd59ca7d1aef,0xd759c09d67337779,0x8c562b40824af9d1,0x208283613a827620,0xd8061457be8af5e2,0x60144110020823b0,0x4080104006420823,0xb064208321062f3d,0x19efd724b8e4ccc9,0x31922b2516016211,0x82d78e1d00b1080,0xd8c5d5df821b1081,0x880176e175eba790,0x86400011210ec2b9,0xf021044843b2101a,0xe1c3b210572e8c77,0xeb90cb7e439990c5,0x68b2d8021000843b,0x65d031000c2420,0x5000821a05852604,0x10d0e830890e0190,0xc468bf0990c9643e,0x48663698ae1f524e,0xa493a1b41b4c8493,0x292a532971e89492,0x750a9049d762ae85,0x48205d1dc55d0a08,0xed02c468b78a382e,0x78e0b9982cc60b31,0xaec5600840006a43,0xa19740c400349081,0x4003086816149818,0x4343a0c30ae1c484,0x3a4311a2bdfae432,0x590f92198da62b87,0xd4a954a4920686c0,0x6e329529240d42ea,0x52490350a1240dd5,0xe685d00ec55bfa14,0x1766a23d427ad8bf,0x599aecc7a8ada62b]:=by decide +kernel
theorem a12:Q 192 [0x4514,0x8255b4eab65e7691,0x482452092057ce9d,0x743782daf048fe08,0xf3c10f382d876d3a,0x48020a0520590920,0xa40a4455efacdc9,0x4e79265f248ee4b6,0x7c90ef92d770d974,0x902c800829048109,0x205900a40a2caf5d,0x65e4a71c932b9246,0xf2478e4b63c96b78,0x2882d874414411da,0x2c828b20b5fd1641,0x46c60a24b5dd1b19,0x2d6f449ed921b041,0x4760ba082082c11,0x411d82e820ba0c20,0xba08ec175d040708,0x30c28b11a6fc26bb,0x327aef95da2d768b,0x5dfa924ca56a292b,0x524d374cef66fa49,0x328a4994542bc74d,0xba19e16b3c246784,0x37ecbf643ab5abed,0x574ad495a95aad49,0x2a92a524514954aa,0xc5a9f8aefd35e85f,0xc4c8f8917dd6c7f5,0x6a4924a95524ad4a,0xda924d1f408295aa,0xac563f8b51d34e99,0xfc48af886bec6c6f,0x49249329240a4926,0x5249320a2162e131,0xe0c6e089e03ae1a7,0xe4b19d0a934dd249,0x5ad2f6938290a9a3,0xe9020c2924d17052,0x4cb43da0e0a04175,0xaedd61e9974c39e1,0xcc5e51f223b3fd9e,0xecaf62fb3bd10420,0x5904104104205904,0x10816575eb07252f,0xe4989c921f921a72,0x594e4b39d54cdf45,0x148a05175a041061,0x410574eaff259ae,0x4a5dc930f9243724,0x33e4b27d24ca4ad4,0x91495a999e92b410,0x5249148a855de95f,0x427c260f8598f094,0x5c76c470510597e8,0x828828bac11da2c8,0x2cb7459051b18289,0x2caf44965392c9f2,0x592e4b23c1041041,0x1d82e823b05d0411,0xd823b05d04760ba0,0x8ec7639f4588d28e,0x135d981d77caed16,0xeb2eb21d97597596,0x3fb1dd9759637bac,0xb19d8becb15d89ee,0xbaeba3b75d7588e3,0xb74763af61f96dda,0xe5b099dfcbfe50fe,0x4b65b45fa9249209,0x21524a0482b7c24f,0xc17dc10bc30dc0ed,0xe05dc0108000c21a,0x19031000d2420500,0xc21a05030868741,0x86101d8438f80709,0xf669370990f5643,0x79390cc6d31582fd]:=by decide +kernel
theorem a13:Q 208 [0x124924924,0x2804303c29dc1c1c,0x12fc3a1c39dc9027,0x801cfe000e771043,0x432002c000162922,0x42680016208690dc,0xde0500b104343a4b,0x67c40590c9733920,0x360388dc613719bd,0xdc7cb8ce624f299e,0xfd51051951201464,0x5196cba69bced65,0xffe52be72fe25b8f,0xdc62f848f9bef249,0x205028cc0a320a69,0x782b395f293f1bbf,0x12bc9187e11fe713,0xa652652499519495,0xa9250249449448b2,0xcb49d42e4f537a91,0xe1373c24a78460e0,0x311bc48296c8900a,0x5a0a68f82b2ddf39,0x1f299f127c917fe1,0x17e6f3a8828cc894,0x8028c829a2e0acb6,0xfca3fce3fc497245,0xef844f9c2f240a33,0x205028cc80a68782,0xb2d9f28df1b5f38d,0xc9177e10fe703a49,0x949251256a494092,0x5126546522cb2d07,0x50ad7d4bea2f84d9,0xf0b8be117380c42f,0xb6d3389f270fcda6,0xcaebb4ce17cab83e,0x6d3381f2adff8486,0x7f924924ec6aa235,0x544ea9afd5e53673,0x54a72991bef24266,0xa6635bdedb8cca63,0x79e4249d05a700f5,0x9099a998d6efbce0,0xa4cd4cc6b75de71d,0x25b1ed3f67bc27b6,0x4bb8d357ee2303b8,0x4cf2e6b7297f23ef,0x3981fca6dcff5242,0xa4920121524a0a92,0x48248045906ad3cd,0x50f9a6af3490e0b6,0xe380c41e00340004,0x90d0280680063750,0x534002086814092,0x1a0506190d0e9a93,0xc03365d9ca139757,0x2bc9dc65b698acdf,0x40068000921a0500,0xd000c68868140024,0x14d86ca0490d0283,0xc80b0ee36994472,0xe8e5d5cbcb8c57ed,0x3d5cbea492652482,0x4854932940926678,0x59f84f3833386df8,0x293815bc0f780210,0x18434320620620,0x692102800610d028,0x1a95180ec20c30b3,0x1c4343b0b6df5349,0xf669df0990c9643,0x86b90cb6d31582fd]:=by decide +kernel
theorem a14:R 224 12 (p [0x29a0d00010436500,0xd000da886da00104,0x3657638140821b2b,0xcc0a0c2202c0b806,0x2994d7284e539fcb,0xc907ce6d3299be9a,0x69a6bce1c65c6579,0xaccd35d1f8b97cd9,0x4d75fc30cb0ca6b6,0xbdacf080e101ebfb,0x35aafd13ffb99905,0xc66e277033acfd00,0x42000197609086c0,0xc400e870488680d8,0x4121028104840a,0x8ec4861908a4862,0x355b84c8673721f2,0x4331aeea60bf5249,0x24a2485492810617,0x8557875b8397826f,0x8207c02f80210008,0x436200cba0620018,0x4840a00104340b0a,0x4c0821a1d06101d8,0x6438064311aa9dfa,0xe437f390ef64331b,0x4c570fa003400048,0xcbb0d0d806800634,0x4340a00104340a06,0x90d02830c8030ee8,0x6994472e09e5393c,0xbcaecb6d315cbea4,0x924ca492b524a049,0xa92b528126af861,0x3854f8757838f826,0xb8197c137a4ca652,0x49465256a56a5024,0x9449448b2cb55d42,0xc1f753ba7e138bc2,0x4cf8464e03133810,0x8840006a436032e8,0x18800692102c2930,0xc21a0585260610,0xd0e830c2d4f10d0e,0xc2e97d4d2437a7aa,0x5c2643d590de4e43,0x31b4c570fa003400,0x410d028068a001b,0x510db4002086caa8,0xf020868141844058,0x161a2994d7284e57,0x67cbcb8ce6d3299b,0xe9a69a6c38cb8caf,0x334d34178b91cd34,0xf3ef386196194d1d,0xb51e196179caa379,0xfee465378dfee5cf,0x15fadc9de86f3a5a,0x49249249949369e7,0x60305c29fc3a3c13,0x1c101c39fc4be057])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp9u3d2
namespace Cp9u3d1
def R:=h7 B p9u3d1 p9u3d2 236 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d1 i n:=d1 Cp9u3d2.safe ok
theorem a0:Q 0 [0x493a9,0xa99492892651a3d,0xa9329408542a494,0x49d75269d4a3a030,0x5d74c4e81653f23f,0x8fbc1631f059a1c1,0x62df0585bc860d70,0x5104cfe8828823b4,0x590516411da2c828,0xd8c144933ba36324,0xcde893db24360820,0x8ec1741041058228,0x23b05d0417418417,0x4175d2d794dc8ee3,0xe75d8c5d7625f5d8,0x7dd760c75d999dd6,0x5d32fb2eb2eb2657,0x1db2eb264f759323,0x98fd931b98bdd75d,0x7476ebae989c76e9,0x69ca5e46f1ef8e3c,0x61e2d712b82fc16e,0x61f30ba49d492153,0x294493292307a152,0x81242a152890a9d4,0xa205d74165272338,0xf5c1630705893c16,0x6070587bc860af34,0xbfe6accd59a07cbe,0xe6b6cd40f9ab3059,0x7be12f3ca5df84ba,0xe69af334d2e7c25c,0x7365599a5bf34d05,0x9b29b2accd6daccb,0x6e0b05ca0b95666b,0x6cb5e5a70590cb3e,0xb2cb90cb1fa961c,0x87e86f4938bdd24f,0x333198c562b2bfb6,0xcaee8575995bdb65,0x672afa49caae8574,0x2ba15d0ae54f42ba,0x49d0ae54742ba15d,0x19e53f493a07ca6e,0x52f293947ca2e50f,0x283c8ee66be188e1,0x6233cbecf17efa69,0x3fcd619a4f734d34,0x9de4e7949bf2935c,0xd499a4cf3498ec32,0x5f9ac335867b25b9,0xed0ae4af2539a49f,0x34d3d9b29b2925c9,0x1e48735b67b3dca4,0x7f95666b6c8ee46f,0x233b8c8be7b3bfca,0x457227911c87f231,0xbf8bbc58fbb0eb9c,0xc10e536190dd86c3,0x6190bc84e41f20b9,0x3d86c361a15d864,0x7618ffc7eec342b,0xa15d00e3ef40bb0c,0x7ce3df1eb8f3d0ae,0x3c71dfa1bee7a3d1,0x84f36133e784c263,0xb7f4d34d599af334,0xd05c32c32accd499,0xa3af35e669a7b847,0x4e6cab33473e6acc,0xd5982cf0e6ace51c,0xb9ab30582e505cab,0x335b6bb1c782e559,0x82ceff2acf51c3a4,0x9cd637fd1a49e66c,0x77adeae8637779ac,0xde636f1b38d7c6af,0xfb1a7bcd66f31a3a,0xa9c67e337fd8cbc6,0x4e7873c3fec63ffb,0x598c5c61e307fd9e,0x1ff62ff17bf0c5df,0xa325a03d0ff5bd5d,0xc97e9a69ab334d5,0x99af305c32c32acc,0xd499a6bccd599af3,0x3dc22e7365599a93,0x35666acc166ca6ca,0xb335b60b3c382cf0,0xf2fec162df5d8b5c,0x16433c382cefe431,0x67ea93f49388c58e,0x1349392d8ee95f15,0xa3fc57ef3598adde,0x62af1538a7c52ffb,0x798a3de628713faa,0x9c4ee26ffdbccf0e,0xb3133acff6b312f8,0x95c49e9f73c3891d,0xa0f3385eef373340,0x7f37b3dffcfdf447,0xf082c46f082e1058,0x8be1113aee121887,0xe110b9ee155382e1,0x3d883e1553881cf6,0x433c39ec3fe0b058,0x2cf0e0b6db8c1643,0x3c382db60b3c382c,0xf0e430590cf0e0b3,0xbfaec3ee0b0f790c,0x3cebb0ef98c461d7,0x9b1dd0fec77e517,0x530e7a4db61c749b,0x6d261bf0db86bc34,0xe19f49865db6930c,0x7861d3ee17f6db6c,0x2eedb4fbb6d27e16,0xf4fb9e1c2ce15f0a,0xb98cf2e733e7d6eb,0x695fbd96cb663f48,0x60321853c064301a,0xec06d30a380c27ed,0x309b80c25e430184,0x9c860308fa0dc22e,0x10f01841da60ff07,0xb83bc86435d90da6,0xe721b6da60df21b,0x6d764369a4fc860d,0x769acc860cf5d831,0xc17e0b72182bda60,0xa75d827c12e08f15,0xecc10e13d5eac567,0xbf4596c0fe936d81,0xdd26db4981bc0ce0,0x5f02b813d260476d,0xa4c07e9bf01b80bd,0xb6db3bfb6c04edb3,0xbf9dfd6601f00b80,0x3c00e2bc594c2743,0xa1a3ffe7532d8afd]:=by decide +kernel
theorem a1:R 16 12 (p [0x214542a4920921,0x524a5290a8516568,0x5428b2b54a641a31,0x492092081751a5ff,0x349fe69d7cd1bb9a,0x2bf11f873c8607f1,0x4514549bac9ac8a2,0xcac514e0ec9bbc51,0x4575d35d75d35d33,0xf997dd5997dc9ee4,0x37599d5d662b711b,0x871c29e077493a92,0x4cba124ca48dfe95,0x299252492750a124,0x9d428408ed01da74,0x165ef27790bc1636,0xf058abc1622f059d,0x3d7606f474742a64,0x549a150a998034ca,0x49949265d092b524,0xa249209209165427,0x3f84bce4e7213c23,0x678454f0889c0606,0x7001a000232e8068,0x6a44340a001043,0x40a0690d0282ec83,0xb0eca5df9483f28d,0x7e514faec37ed30a,0x3ca7374c9cbce4e8,0x54c8a9342a153299,0x7526994994ca4928,0xcba95a9250249449,0x448b2c995d4271f8,0x4bae4df20bc23578,0x452f086dc0613f49,0xa90a85492090a2a,0x494a5249048542aa,0x53a0d42a4102ea34,0xafe6933cd1d79a71,0x73451e7b0cf90c09,0xe2cac514514566d3,0x6d145665628ce562,0x8a286ed36b8acb26,0xb363327b2f32bbbc,0xce1e4c725fbcc50e,0xaa70cb849c08e923,0x83a491bfd2a53212,0x41b4906c52524836,0x952850da4c241b4a,0x94e84499dd13db26,0x12e795bcf64b73d8,0xd1cf627f3d883cf6,0x6f708f80fe5321bb,0xe484cd4cc6c64dce,0x6df94c36bc849305,0xa64266366360a6cf,0x499331b31b1d3639,0xafc9337991cc7f09,0xed92e971cace4af2,0x538e9c67e2e713b8,0x81c31e1170879adc,0xd5e8542a48549240,0x2150a8542a14366a,0x742a42a494169492,0x92011641a55f34d,0x3e6927cd19b9a26f,0x3d861c06107001a0,0x24868140340031,0xa21a05000829a049,0xd0282ec80b0eca5,0x4f9480f28e5e5133,0xb8c2eed3073ca697])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=h7 B p9u3d0 p9u3d1 28 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d0 i n:=d1 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x1be936d86ba4d,0xb6930cf0c70bf0b7,0xaf49853b6d2613e,0x67e12e11edb6d87f,0xb6c21db61fe1feb3,0x7f07706f06705f0,0x5704f04703f03702,0xf02701f01700f007])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬b9 full b4 (b7.p6 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=h7 B p10u2d8 (fun _=>none) 0 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d8 i n:=d1 gh ok
theorem a0:R 0 4 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=h7 B p10u2d7 p10u2d8 4 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d7 i n:=d1 Cp10u2d8.safe ok
theorem a0:Q 0 [0x1f0170,0x1f01f01792000f00,0xf00700f007007007]:=by decide +kernel
theorem a1:R 16 8 0x1f01701f017=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R:=h7 B p10u2d6 p10u2d7 24 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d6 i n:=d1 Cp10u2d7.safe ok
theorem a0:Q 0 [0x55,0x24b289003803a558,0x3803ab849245649,0x15924564915002a9,0xaa4000aa400552]:=by decide +kernel
theorem a1:Q 16 [0x552,0x5405520000ba4005,0x5200007a4000aa4a,0xaa02ea80baaaaaaa,0xa02e003c455500f5,0x5555500048202808,0xa928000aa400552]:=by decide +kernel
theorem a2:Q 32 [0x100ba402e9200f40,0x1e248ac924564800,0xf248aaa000aa4005,0x52002a900aa40001,0x7480015480001e90]:=by decide +kernel
theorem a3:Q 48 [0x84ef805c03e4,0x8aa524552002a900,0xaa402e01e1018,0x24925124948900ba]:=by decide +kernel
theorem a4:Q 64 [0x5104265413c11,0xe604fc3693027a04,0x703f02f008e06e06,0xe04e07e03e06f848,0x5e05e04f3327702,0xf6df01f01f02701f]:=by decide +kernel
theorem a5:Q 80 [0x210f0,0x5f057c07caa59559,0x505fd817f6057057]:=by decide +kernel
theorem a6:Q 96 [0x370004784784384,0x383b83f833887800,0x1dc000de82000067]:=by decide +kernel
theorem a7:Q 112 [0x15e103780,0xa740ce10e0009f09,0xf07f10f09710f087]:=by decide +kernel
theorem a8:Q 128 [0x154924,0x905780154800aa49,0x2482bc00aa492414,0xe02a8249053a1804,0x80413e12e0208f0a,0xf414e81fc2bc2077]:=by decide +kernel
theorem a9:Q 144 [0x16e0c,0xe9258057a4829d00,0x9548001549003012,0x48a8015480010da6]:=by decide +kernel
theorem a10:R 160 6 (p [0xaf0bf0a70b70bf0b,0x707f0bf0770bf06f])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp10u2d6
namespace Cp10u2d5
def R:=h7 B p10u2d5 p10u2d6 166 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d5 i n:=d1 Cp10u2d6.safe ok
theorem a0:Q 0 [0x2028021a80a,0x9289449014058a01,0xa8a426a82455080,0x8042a48a22007d0,0x48a21014010d4054,0x9408040214245110,0x2e8048a21014202,0x886a02a4a0012028,0x800f480a8a491080,0xa0086a02a4a0480a,0x12028800708a4914,0x2a4928924a009d21,0x5448a280a0240508,0x21514843523a455c,0x124013c088020a8e,0xf8011880001,0x7450b400001f8434,0x7c20451028bb,0x405004d42152516]:=by decide +kernel
theorem a1:Q 16 [0x91288281,0x512080a1015010d,0x4949b6c8c017a226,0xdb6451db6db6d914,0x40db4814c02f0a44,0x11522ae41200be04,0x44091d2492480279,0x8000648000f80324,0x17db6c88007a,0x392db6c88003a392]:=by decide +kernel
theorem a2:Q 32 [0x2a,0xd015c0bf0019c0be,0x1228813c245148a2,0x5755a2ab02be08a,0x204fc11451451451,0xd12417aad59808e8,0xaff008e1231101fa,0x451491c8a322ae41,0x200fe04441424748,0x6cc105f249249222,0x3708c457f520530,0xdc291045402455c,0x82401bc0888123a4]:=by decide +kernel
theorem a3:Q 48 [0x9240,0x13c92488800023c0,0x11c800017450b40,0x4380a89a8000fe8,0xa229155102aa8000,0x5c008a4101dcdce,0x6f5555b3aa07741,0xc94080eeb650202,0x8021a80a92806f49,0x1bd2080a0086a02,0xa4a41029a50a0432,0x2a086c934a00105c,0x1014202840510d49,0x4417aad502b819d4]:=by decide +kernel
theorem a4:Q 64 [0x2dc2a0c744,0x17e8c088cc16e8a2,0xaf4604414e8a28a,0x28a28a5dc00014e9,0x13f0027c226a2,0x8e40229001006a45,0x240042d88008004b,0xa480540405000441,0x2e1015251014058a,0x10a8a426a84d522,0xa840040215042a28,0x8808f426a9144202,0x8026a10a928b2028,0x80a26a10a928b00,0x120288087410a8a4,0xa2442028026a10a9,0x28b0480a12028807,0xf11229246455c124,0x13a20082cd28455]:=by decide +kernel
theorem a5:Q 80 [0x6a0045200222000,0x10f00228a01145,0xb400111020e001f,0xc220af44522a20ff,0x10228a4020803523,0x1201012000002045,0x200000408a400c68,0x10d000088101de00,0x31d201107b880ef0,0x39d110220bf440,0xa2a28a2264704623,0x16c0000434002001,0x200d001df8000dfc,0x2005b833c0a2ec00,0xc6880044408a4,0xe744406f8441,0xae204415e8814545,0x1811067e08e08a28,0xa288090142002028,0x41104b8451451451]:=by decide +kernel
theorem a6:Q 96 [0x922ae090,0x28f02ac010502be9,0x2492088c9a59a232,0x40a7c12408a22082,0xa28c88cd3051e221,0x3f9a59a2204f4514,0x4240508202840435,0x645245100007c000,0xd452000000001f00,0x2390a4009ba28520,0x49c0544d40012f4,0x51148aa881554000,0xf800001148000035,0x148000b800000000,0x1e1148080000000,0x38452004006a0000,0x220408b8063a4,0x228a000087a2,0x8a168093801108f8,0x811700220bf44522,0xa220451000011700,0x16f100020e09f42d]:=by decide +kernel
theorem a7:Q 112 [0x4864a008,0xa0086a02a4a2482,0x2802086a02a4a49,0x1488c52409108800,0x4021514804404aa,0x2004021422900880,0x12a8800001015101,0x149101014001104b,0x840549400000202a,0x202292322ae01989,0x2055d10041604559,0x2480279248223248,0x2488a220b0228c90,0x491144416408a324,0x9249805f34464124,0x814f811444105451]:=by decide +kernel
theorem a8:Q 128 [0x241870a805b,0x85bc151e061d1482,0xee818e82fe885dd1,0x4911514417e8a488,0xa8a28a210140020c,0xd0152502ee002dc2,0xce205bd1491142ce,0x8a488a8a20af4514,0x5144202800435015,0x250202802029d014,0x24a240a8e09f46a7,0x13e8d4eabd02be,0x11415f45248a28a8,0x8a21014013508549,0x2c1014010d405494]:=by decide +kernel
theorem a9:Q 144 [0x202802025d015,0x2502028021a80a92,0x81014010d4054940,0x101400043501424a,0x480a1202880df01,0x6f49321c00901440,0x73845248a1524855,0x54925029e90aa24,0x51010150101be02c,0xe9321c2405004003,0x845248a152494492,0x1541404e90aa2451,0x1202809014080d7,0x45248a42a5124940,0xa3a42a880ce04792,0x25a60a3a90202f80,0xc7a15242a42c4924,0x2c09fa891452067a,0x45473afa40cf475f]:=by decide +kernel
theorem a10:Q 160 [0x2028004,0x3501525000901440,0x77a4050c3a48ebe0,0x480a203bd20285f,0xd24bef01202880f7,0x480a8a4914b25100,0x1014202886a02a4a,0x80a0086a02a4a2,0xae60c7a2bf890009,0x202880ef480a1774,0x92fbc202840510d4,0x5494080a1010d40,0x5494080a1010d405,0x494080a0002025d0,0x15250202840510d4,0x54940001001e101,0x5149228549215415,0x248550555a4a2451]:=by decide +kernel
theorem a11:Q 176 [0x12000016748,0x4083a012ac7f0144,0x9245201101040400,0xb848a20245142a49,0x289242a82809d0aa,0x2451080010085091,0x44080ff412288405,0x80a21a80a928101,0x4010d40549400040,0x500434202aa9277f,0xa42a42a505492154,0x152512aaa5928020,0x2840510d40549408,0xa8010d405494405,0x10144350140ef12,0x502028021a80a928,0x1014010d40549400,0x202840510d405494]:=by decide +kernel
theorem a12:Q 192 [0x20,0x2010a905fd56204,0x5d046575f3840201,0xa92288811f41228,0x858a000010a905dd,0x148408ba0915f380,0x8040400f848a2122,0x8840511940510d40,0x54940001001e1015,0x1492285492154152,0x48550555a5122884,0x500404ba02a4a04,0x50043501624a040,0x5004350152502002,0x10a122881003e82,0x45108008042848a2,0x2043d00914424050,0x400384524884020,0x10a122881002e804,0x8a212010a8215229,0x40110804021420b7,0x857c4083a017ac7f]:=by decide +kernel
theorem a13:Q 208 [0x92152,0x5034e9242a82a4a0,0x55d228a0280b1410,0xa10a8a426a824554,0x501628042a2909a,0xa0915524b1490a92,0x81014098a0850855,0x5a426a82f5549069,0xd2420a00cd608249,0x6a924924833e90b6,0x25aa4197485a2a49,0x41984a00884050b5,0x404d421514824704,0x500435015250202,0x846a028021a92802,0x28021a80a928020,0x28021a80a9281001,0x412b80416c10010,0x854830eab1022e8,0x2f6d60058a010a82,0x1514521024e82451]:=by decide +kernel
theorem a14:Q 224 [0x10d00009,0x41200886fc18e884,0x437e0228a2882fc4,0x45144244231188c4,0x429000dfc0036f01,0x6e240d785004510d,0xba211451057888a2,0x884884435f11889a,0x8a28c45148151d55,0x52d9c2028021a80a,0x92880a02010a8a42,0x6a82455405010428,0x42aad2135417aaa4,0x90405004d421524b,0x40501067d040201,0xa8a2204dd228840,0x50b5404d5042a290,0x48e080a020cba010,0x85451484097a451]:=by decide +kernel
theorem a15:Q 240 [0x106f,0xd05dd24a24906dc2,0xde920db859d20d7a,0x54741af01014010,0xd4054949248a4924,0x92601bcd1144073c,0x2a09f0000000eb84,0x5202001cf0000004,0x43af039e004438f1,0x101110d451451451,0x80000071c2290020]:=by decide +kernel
theorem a16:Q 256 [0x28924a24000e7800,0x402405103ae9229,0x24400e7801014002,0x1a80a92812090144,0xe384114922a2552,0x4a051040508086a0,0x2a4a040500435015,0x25128920dfa0c3a4,0x837e82fe92512512]:=by decide +kernel
theorem a17:Q 272 [0x240,0x8004ba452410b5,0x10b0a22c2a2012ea,0x25b6d91476d85db6,0xc8a206c284b0a245,0x8544025d15124900,0x547880092a24db6c,0x8a382db6d914705b,0xda69a0351890000,0x1920011e00032400,0x438000c90007f08,0xa0086a02a4a2512]:=by decide +kernel
theorem a18:Q 288 [0x6db60df80778,0x7df25b6c8a3b25b6,0xd9100e74725b6d83,0x6e01be1efc96db64,0x4035d1c96db64403,0x5d1c9228a21f7063,0xa2887dd145145105,0xfa28a2887dc07bc0,0x2dc228a21ef45145,0x1057a28a288c04d0,0x29e241af0101404,0x508825e24a49244,0x43cfa229000481e7,0x8680240efc08a306,0xa6992488877f4452]:=by decide +kernel
theorem a19:Q 304 [0x64800,0x93800648008f8006,0x48008f8000c90011,0x70000110ebc45200,0x39e006bc00001920,0x8780324000107,0x110e3c452000,0xc90001fe00192000,0x3fc69b4d01a8c4b6,0xd914764b6d9100f7,0x4725b6c8807ba392]:=by decide +kernel
theorem a20:Q 320 [0x249260efc4520b0a,0x22c2a2012ea25b6d,0x91472142d36db228,0xe4285a0924902af3,0x4924813f92088a32,0x49249029f3492481,0x479a492409fcd249,0x204fe600047c000d,0x452000000c900137,0x324004bc0000,0x6a29000ff0110d7,0x804f80006bd204f8]:=by decide +kernel
theorem a21:Q 336 [0x7fe04,0xd541ff561b9f488c,0x930cd18885220920,0x8091241240240489,0x2092080912480c90,0x69c049249289067d,0x24925120cba4aa0f,0xba0c3a0fba0bfa0f,0xba0bba41ef0b7a0f,0x7859e49260f3c452]:=by decide +kernel
theorem a22:Q 352 [0x655112b88fc,0x44f95555133895d5,0x122aa897f09a6607,0x712b893d16937127,0x841093d009208091,0x211f887c091c46e2,0x1753337388fd01e2,0x2f49b88bc41e2371,0x17881c44ea8d043f,0x9010bccc3fe06f11,0x3ad3ceae92492480,0x48a22173584c43fc,0x8ac41e21799fa6e7,0x473ad3c40e20f103,0xaa91451451451451]:=by decide +kernel
theorem a23:Q 368 [0x120280b148215042,0xa2889aa13548a200,0xd400064290355620,0x400488023ed09a,0xa4524920a2427f48,0x5a82400480024480,0xfb00688013baa80,0x109fd0012200827,0x7404455422402404,0x5124924001824124,0x4d4240448012012,0x4180900104816002,0x13780009bd5d9513,0x3e54097c48f95555]:=by decide +kernel
theorem a24:Q 384 [0x1049040489,0x15b8add51225454,0xe9141148a4595453,0xe28fa5a28a22af45,0x54425452e2875510,0x8a22af5554a8a9c6,0x542153aa15592482,0x429f49914ba48aaf,0xb4924851e90a1d22,0x10140421a80a9248,0x49042a091404891]:=by decide +kernel
theorem a25:Q 400 [0x16b8163fa8,0xb558b5f945995ccb,0xeab167f265f3179d,0x5c2be2c7e4eaf934,0x587783bc3f92c399,0x1cb0e81f53ff2ab4,0x5961dc5ea7fe5566,0x5f2c3bcbde6fc961,0xceae57f15f9a9d51,0x5fa0920901224101,0x42021a80a9288248,0x2004d624ac8aaa82]:=by decide +kernel
theorem a26:Q 416 [0x102,0x22002f7562b1588d,0x6ab458bbf9458bbf,0xb7c68aab11ad16a,0xb173f28b173e4559,0x150a8057f16f88ac]:=by decide +kernel
theorem a27:Q 432 [0x1afc906afb0d,0x3c00068e33713018,0xf8353819fa2066e8,0x8402232f4464e994,0x514514514423aa44,0x23aa451490512652,0x16a231f44265228a,0x28a28a211d5228a3,0xaa28c18bc9061e00,0xd44880d555241838,0x3012482ff006092]:=by decide +kernel
theorem a28:Q 448 [0x403d7090400,0x3cf010000f1c56e,0x150077e076e001d7,0x8e9c75e3a71bf8db,0xc6ce35719f8afc62,0xe39f13788dc60e2f,0xf1cb8bdc71e38700,0x45e00dfd11bba213,0x29145145145108ea,0x9108ea9144048222,0x4090ddc0006de367]:=by decide +kernel
theorem a29:Q 464 [0x407040f1fb82bf,0xa19fa5e861c80fca,0xc66e9195c2fe3ff,0xe50632f48c5e16f1,0xfbf28318f8010012,0x4101224021e7a090,0x80122410f1d0490,0x4041121eb80070e3,0xe71e38c3c0007de0,0x3e70001ef8f5c2]:=by decide +kernel
theorem a30:Q 480 [0x870e,0x84e10ebc0e9d103,0xd0e7e42bf8039750,0x83e57f1c7a430f02,0x3f086fe9235f8c82,0xfca0c6ee41744043,0x6f0367010d7c043e,0xf087ce10f7c00347]:=by decide +kernel
theorem a31:Q 496 [0x24100129,0x1241241012253082,0x930000924544804,0x9a54661a4d36d220,0x9002251241241011,0x44901e3000412004,0x8924824820228920,0x920809120151dfa4,0x8d7e3213f2831dba]:=by decide +kernel
theorem a32:Q 512 [0x12410122480,0x4804009124044844,0x80892031c8001208,0x2422add011201200,0x22ab708048418888,0xc904d28455000544,0x228c0a88155404,0x9008091241241012,0x2480092080104490,0x4904009ac4904824,0x4888924500c2602,0x4830012404d50112]:=by decide +kernel
theorem a33:Q 528 [0x8a55541,0x2484404490090890,0x4044808904048900,0x124101224008809a,0xa0224920920808a2,0x422402004424f892,0x4801120808a24209,0x261860004429b6d1,0x5922890490404512]:=by decide +kernel
theorem a34:Q 544 [0x1a846208aa85a1,0x200221402220098a,0xb0e009aa027a92,0x40003159001256a4,0x900925066932a008,0x80a244200220056a,0x26a880044548311,0x119b093220001513,0x500228c14aba8815,0x540002650088004d,0x5088a90010498492,0x911926942200106,0x26a833201223349,0x849259b054413500,0x2650088026a8088a]:=by decide +kernel
theorem a35:Q 560 [0x1240040,0x6090490135404490,0x900801224008248,0x301241119b09a508,0x8122031026a84412,0x100048900118801,0xaa2aa168d400aea2,0x6a004518295440aa,0xa001ac880d5542d4,0x101aa00009009208,0x912412410122400,0x99011004d501354,0x5248249989242d00,0x2650088004d4088a]:=by decide +kernel
theorem a36:Q 576 [0x4022009aa135,0x48a4900060901200,0x42f880c52285a000,0x80440135426a915b,0x6120cc2226a210bc,0x2640000440426a82,0x452088450002026a,0x88022f5d2294412b,0x52148006a118801a,0xa2aa082482022892,0x920808a24000804,0x40026a22f5d22924,0x14499485a00d4488,0xd55410890404512]:=by decide +kernel
theorem a37:Q 592 [0x202001c2212492,0x4ad492292b514884,0x5001008802111d01,0x354aa000d55135c4,0x1fb8b1e021faba8,0x822a020822008017,0x12a9256a4a95594,0x9529228a4abed2b6,0xeaac21baa57f5400,0x4217a00b0e00104,0x403ac90490404892,0x920809124004ca4,0x22009aa13548a40,0x890404512000802,0xac0135426abd4920,0xa24ca42d00264008,0x8026a84d52280020,0xab004d509aa32ba]:=by decide +kernel
theorem a38:Q 608 [0x1a8035575,0x135c401ff8b3e022,0xfaa208aab22aa841,0x404350162090006,0xa044050355620004,0x12200801f0954004,0x400784424100350,0x220281aab1249529,0x2312a42482893290,0xb524ad49448a5680,0xd40880a06aac41,0x14010d405494492,0xb52512295a12495a,0x928914ad00201010,0x8ae222120001a80f,0x374089e07eeac42d]:=by decide +kernel
theorem a39:Q 624 [0x10,0xa2a42a4477892812,0x227c440f21ba4925,0x6a4284ad55552454,0x90e0201010d42209,0x3510440503512b,0x8562006a24406aaa,0x90142480a21a901,0x6229244003502202,0x81aaa1000053fa04,0x77006a40756216a4,0x248215245012249,0x14058a410a82151,0x444d509aa4511a80,0x35575135c402038b,0x5e022faa208a8012,0x405108fe90162292,0x4400029fd023b803,0x51ffab10b4200040,0x2152451004237a13,0x548a200588085410,0xa8a22119d09aa451]:=by decide +kernel
theorem a40:Q 640 [0x2a2,0x482404d42450112,0x90142d50135010a,0x8a2252d22880891e,0x48f4124101144,0x80180000d4008c88,0x447450001b8434,0x457c20451805c0,0x35110140d55400,0x1a8880a06aaa1680,0x101a80f0f405406a,0x954021525aa53109,0x2500a90015d55153,0x8ca8564555492491,0x17d220784887e2df]:=by decide +kernel
theorem a41:Q 656 [0x82400,0x4885744492645246,0xa4896e9082803358,0x24fa0824050b540,0x4d4042a28894b48a,0x2101404197404d40,0x42a28884a748a292,0x1525096e9242a829,0xa94257a451122ae0,0x198824257a28882c,0xd28451008ce02a26,0xa00253a288a45544,0xaab04364049f024,0x42ba28882cd28451,0x48049042a48a0228,0x9240501629042a08,0x5451135426a91440,0x850829124808904,0x2a5e340451235a2d,0x56497e5169014098,0xa410a8217c6ab135,0x426abdb58000d408,0x105f442900d173c,0x406a06aa89a8cc03,0x482e497829544115]:=by decide +kernel
theorem a42:Q 672 [0x480a02c52085410a,0x8a226a84d5228a42,0x24125e340451235a,0x2d564c7e51690140,0x98a410a8217c6ab1,0x35426abdb5c4001a,0x8100213e885206a2,0xef880d40d5513519,0x806909c98f052a88,0x22aa89b2aaa24872,0xfe5555550a8057f,0xc244124120244824,0x12080a0409140448,0x20020cfa08080215,0x14401097e9140000,0x8de004744290097e,0x8a09235248008609,0x100802224820b80]:=by decide +kernel
theorem a43:Q 688 [0x8824824020,0x48900837899e1ca,0xff3b9da0de7648f4,0x17c4cddf13560405,0x1086a02a4824944,0x80a8c804267c4520,0x202133d10aa3844,0xf2a150ac41241012,0x2490490492280912]:=by decide +kernel
theorem a44:Q 704 [0x4004004a80a40,0xaa01200200200049,0x5412412410114490]:=by decide +kernel
theorem a45:Q 720 [0x401040086a02,0xa0900013bc101c04,0x4ef03ff010000000,0x2738080000000080,0x4401354122801a89,0x101aaa8000137c7e,0xe02002011004d500,0x91409ae015fd2a02]:=by decide +kernel
theorem a46:Q 736 [0x12a040000132,0x80440426a8245041,0x1022400024088800,0xb7d0000002a00482,0x273a490012277809,0x244df040f44d7412]:=by decide +kernel
theorem a47:Q 752 [0x40002775,0x42a015ff08824820,0x2448001328044013,0x5426a9141501139d,0x2102082410400000]:=by decide +kernel
theorem a48:Q 768 [0x20084,0x9144a8217c592926,0x4697d9041248855b,0xa09048248855b859,0x5136ca8000400122,0x20200080045227ba,0x492c0401006c4d40,0x20049124dc21138,0x11a5c0482892427f]:=by decide +kernel
theorem a49:Q 784 [0xc36c88,0x22ba39492412137d,0x113ca4e00c800088,0xe924a24910fc040a,0x3e52f4527440f28b,0x94bc101c143ca5e0,0x7fe0a0e0a4e3f704,0xff80628f943ca2e4,0xff19fc4cdde0019b,0x943c0032f283a090,0x19380063e4ff26ba]:=by decide +kernel
theorem a50:Q 800 [0x109ae85be9249,0x226b8b7cafe00457,0xf4150009e840afe1,0xafe02db6c8823,0xfa392924824277a2,0x3b94bc0006480237,0x8000c90046749249,0x4488be9139d226ba]:=by decide +kernel
theorem a51:Q 816 [0x2492592492c1,0x57f49249649215,0x281215294a44f740,0xd4ada80000c9004b,0xf48019225b810492,0x49095f3000019200,0x94e00430049f4020,0x924925400115fd15,0xfc008aff104124a8]:=by decide +kernel
theorem a52:R 832 3 (p [0x215249449449,0x4a56a52492c92496])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (A (s a42) (s a43)) (A (s a44) (s a45)))) (A (A (s a46) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (s a52)))))))
end Cp10u2d5
namespace Cp10u2d4
def R:=h7 B p10u2d4 p10u2d5 835 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d4 i n:=d1 Cp10u2d5.safe ok
theorem a0:Q 0 [0x12002410a9000,0x3fa0411314020832,0x82120901449520b,0x24805178d00ee111,0x6b003b8081164001,0x9010180811602840,0x4142852001202801,0x2028868090162028,0x292052002480009d,0x2085041010083226,0x281052002410a900,0x27f8d560098a016,0x4ed6000de0240501,0x629042a48a226a82,0x4510900800181310,0x80017c1040408200,0x67080002f8008,0x204005d0002b840a,0xc82080120284000,0x4e1202886a012028,0x4082082004f00002,0x808eab0443400000,0x7e0886803e007800,0x500dc02f0440082e,0x814504101a400490,0x13a08504101098,0xa0411241049001f0,0x411059002080001a,0xa226200000b9a007,0x8208b4503144408a,0x2900120850000741,0xa08204c5098a041]:=by decide +kernel
theorem a1:Q 16 [0x4020,0x10a10590804ba002,0x570a4c12c2889,0x6142bac4b0a03b80,0x13da2f5125b6d92c,0x2e5408fc96141002,0x382b24b04b0a36ca,0xeb22c282003f0544,0x96c961764b0b9502,0x1f604006e0ac9242,0xa4924a24924a014e,0x90a90aa2428a017a,0x8b2892b4ab06495a,0x6004004e0c041cae,0x942555a145758000,0x410d0001b500514,0x820471104d0455a,0x7f995c22a053cc0c,0x7c18082ae94601,0x556d1841809fc302,0x806cd20c04b8200,0x17044d8660003513,0x11f35004944c043,0xc10066801e010609,0x2856db4240509014,0x419a0850b2484400,0xf12002410a9000,0x3f82081314020414,0x8048215209d17699,0xc4c50402699da670,0x1202809014434240,0x50080ff102920400,0x444c4000d00822,0xd14044408e220451]:=by decide +kernel
theorem a2:Q 32 [0xa0035,0xc100738081164008,0x1be0190101808116,0x280285041912002,0x490428006fa04101,0x131410641040100,0xd704104101821540,0x80800cd82ca819e,0x16d90300b70521b6,0xdb2a063ed81040d8,0x5db6d9502ff6c082,0x6c2e0961444b0a1,0x5d625850400fe0a8,0x929965636f566d96,0x540cf9818057e041,0x41caaaadb15924d,0x80c7d2cd2c93602f,0xf4d2c041d300e2ba,0xeaaeb6e974915720,0x93015f04805bc008,0x820a0820a9240a48,0x57a041102904041,0x91202801429042a0,0x850b248419a08001,0xbc2912134c810550,0x8554216682001820,0xed0dda1b82000402,0x1520b21009f41000,0x338526096146d95d,0x645850400be0a892]:=by decide +kernel
theorem a3:Q 48 [0x5010f0,0x11088922ae412604,0x1e09011780110414,0x104155c043d100c0,0x4107041041041888,0x80898820a20e28c4,0x8009042a4000fe81,0x44c500820c820a5,0x501fe80f768bd01c,0xe9003fe45424a8a2,0x24a8a08037c14ac4,0xb0a15d6248003000,0x648000005200c800,0x7fa40003bc0,0x1af06040207f8c0c,0x602030082202030,0x4106020a407bb45e,0x80ef08a22769403b,0xc2288040f7081164,0xc8080c20458802,0x80ff32142901100,0x1de082082030410a,0xa044008441c4020c,0x504c0e7000d7b58]:=by decide +kernel
theorem a4:Q 64 [0x480024a1,0x592402812090144,0x9520b24805024001,0x25082c9201412082,0x4122a00105920d80,0x68800068832,0x18494000610,0x1b582915551ea20,0xd82412028833482c,0x924028120120289a,0xa40001fd02924290,0x40080a00021a0202,0xc0929248a49a2881,0x1f5229012f91d178,0xa025f24d2053024e,0x1491404117401524,0x12404bc4120043e4,0xd2480c6de097c1a0,0x2093c00820838301,0xc0e0180410418a82,0x3f1d17408780d338]:=by decide +kernel
theorem a5:Q 80 [0x2092012425f20,0x33e0104416619882,0x6208290012085480,0x1fd020898a01041,0x9041002028001970,0x434202821014449,0x4480092410a0032e,0x81040404c5041904,0x100000000d052006,0x2880018f061c26ab,0x5bf2609b800bf82,0xde0a288061d560aa,0xc17f04020820b382,0x104177040208208,0x20ba0820355a20b7,0xa201041059c10410,0x4104144020a3015f,0x55c26ab809f8b58,0x26e96809f8041055,0xd560aac007406020,0xa380702a380820a7,0xc00e80804504186f,0xc10410406a490292,0x28e8105082c8241,0x3104193188800827,0xe082a30410410410,0x6004100e208209ba,0x2082082030410410,0x4104144148048215,0x20b248419a0800a4]:=by decide +kernel
theorem a6:Q 96 [0x46e100022f003a0,0x820407dd0002b828,0x3227a81040090140,0x90144d6214a0850,0x5251020227000a10,0xfaac0044d40010b8,0x89a840e0f78002,0xf1402f041745228,0x22033e2d04151840,0x4000ae04c404280,0xea041101e7410b41,0x5242a4854a2490a,0x2805e90aa0a6a494,0x7fd4150a0822482,0x4810381203fe0822,0xb04c64c33008200,0x1a808898800fbea0,0xf78001e7041168b0,0x6288811441df081d,0x709a06fc228dad10,0x81df45039ede7836,0xeaab027aa1001208,0x5480071d020898a0,0x10419041075c1cf4,0xba08041c7c08201,0x6bf02a340ba0105,0x4053b1604060e86a,0x40df836e8a050a90,0x29d40a1414402082,0x8820820a40048215,0x2001af4082262804,0x10641040080a0002,0xc202c080a01892,0x8900120850000748,0x2141044c50419131,0x40832086c824d2c1,0x2034f0400082e041]:=by decide +kernel
theorem a7:Q 112 [0x66e0,0x238880000d052001,0xe70000000032f000,0x6820a0000032780,0x1050641a0d0000c7,0xc3170c3c11030700,0xd068213b820314b0,0x91c00bfc2f70bbc1,0x1002084be1cef0b9,0xdcef041001a0d002,0xdfc21a06a0d002d7,0xc20928341040a2ec,0x69ba859e163857e1,0x5bca1579ba854e14,0xfa8c0729a13b852e,0x147b9dee9fa8d461,0x43a20c00bac27f04,0x1042770410410418,0x109bc104105e5f5,0x422133a2010425f0,0x8804101820820820,0x8202402000095c00,0x424f0100123a0410,0x1042d04100003544,0x4c40000173400f00,0x822d140c51102288,0x1014000020086a0,0x2a4a0080a000009a,0xa028010a92044429,0xc120280120280262,0x8214001fc2141490,0x11442d0400901400,0x90144360480b0149,0x290012085002274,0x821426ab0262820c,0x898af6d60047e804,0x2d480a02c5208541,0xa8a226a84d52288,0x4804009880117a01,0xa08210b44a5a041]:=by decide +kernel
theorem a8:Q 128 [0x1eb,0x8401a0048e003100,0x4001e7840a0c8,0x208341a0001e3e10,0xd00d068d4077f946,0xd003b7c20041028,0xbb00e40ebc4826b2,0x915700cc4111444,0x160451000006a880,0xd45200492012,0x40dfc04d5620b208,0x263016f04fc49248,0x1d3880d9249203ff,0x249240649039f824,0x8082200bf2072f00,0x2262200c10641234,0xff0490481c7c1301,0x5e21ba0208020a08,0x3248ab0e1d560cd2,0xc3706ff240ddc36f,0xd9c19a586e8082a,0xb869b035f74fdd3f,0x416705460821201,0x26210002fa0410,0x1042d04112410490,0x1f008220b208262,0x820001ab808e204,0xc400000cfc0001a1,0x43a400d434f0d1c0,0x1acd46a0067e02a2,0x6a00451148aa8815,0x55511107057e0c05,0x548a211451000000,0xd44c40000800015b,0xa400006206a88000,0x60e6855e027f099c,0x5a2818a220831451]:=by decide +kernel
theorem a9:Q 144 [0x8107d560aae,0x402010418080c0,0x20882f0020820830,0x1840010140004350,0x1420282204944800,0x904280207a481044,0xc500832102080101,0x4000810d000021a8,0xa92810140080135,0x40500042a481110a,0x724004821520007f,0x4082901314020832,0x820040500082038,0x4043501525120024,0x10a900203a041480,0x98a01041904141ff,0x84d07de1146d6884,0x8009042a4007ee81,0x44c500820c82087,0xfe817410087ef811,0x302a340ba0805405,0x3b1604060e86a41f,0x7a28142a40a75028,0x505101105d051041,0x41002028000103e,0x7000821a80a92880,0x8215001f3829010,0x4c500820c828c922,0xae0824901821b207,0xbf04008020a0e041,0x48009042a4000fe8,0x104098a010419041]:=by decide +kernel
theorem a10:Q 160 [0x42a48542a,0x15289242a15281bb,0xa42a162153a8580d,0x3a1410409be00028,0x144d7133c1104c70,0x140a25f896e088,0x1db86de14f8044af,0x100222782e814504,0x185bc5129c514574,0x5127c51457450f7c,0x36715d125c5069c5,0x5dc14f123c10902,0xe890e08481741042,0x9704240ba0820504,0x17ebc104105c4700,0x202800010086a02a,0x4a3f8e0820a4143a,0x23f88eedb7809fc,0x64fdb5840009042a,0x4008be8104475a01,0x41904140457013f,0x80414447711bc111,0x9c1801117c457041,0x801111c104277041,0x113c180110fc105f,0xaf04104104101a40,0x402142004474082,0x4c500820c820a40,0x4821420043f4082,0x204de800820c8208,0x85fe886e20fb6de1,0x33e4ed69084e8a81,0x33836b05085e0427,0x541053a900407f04,0x105faf0410425f44,0x2288208641041753,0xd569220a04104148,0x14ea041041041041]:=by decide +kernel
theorem a11:Q 176 [0x1,0x21a0040500086a0,0x2a4a001014000435,0x142028220494005,0xaf010141020b4e00,0x167c0405021a0086,0xa02839f125000280,0x165c4d5014002c,0x7a4a0280b80161c0,0x115fc086800577,0x2820414fc240,0x5102cf480a237a49,0xc4702b78001159c4,0x14fc0005028a1e28,0x3822078e1c3858e0,0xa05135c4cf04400,0x88ce0ba05141060d,0x7157d02e89810460,0x42bf40ba08054053,0xb1605c47070a4015,0x5c0010144153c001,0x14410502056e80a,0x929248ab8149a513,0x6fe24127e081560,0x8282ff81151c1a0,0x3401453f55e0280,0x1b843650abc0026,0x3e1008ae2438145d,0x9c47005370004050,0x4040508086a02a4a,0x405000a5e001354,0x5000a4e9280a14e,0x4050000451f02,0x1a0000102077e101,0x52500a2e00005143,0xc5070443400089fe,0x2077e00f801e0014,0x4bf12dc110020ba0,0x5141063e7080a001,0x3dc00009de26a00a,0x9280a14e00009014,0x2405102a70089,0xce2000504400a481]:=by decide +kernel
theorem a12:Q 192 [0x197,0xc0000a32b8c9e088,0x68001191c4091c01,0xf003c01461f179c1,0x10020ba0514105e5,0xf00018fd01400063,0x7021a00b10000078,0xa092800080a0000,0x89ce04021a80a004,0x9400003178400017,0xc004102002e80185,0xc205064104200008,0x4280003a0050850,0x410040bfd0010641,0x27a83208200000c,0x4e100061f0010400,0x30b8817ba01020a0,0xc8208183c0a06070,0x220bfe2d02fb81,0x7bc5179c041e0504,0x44f04417001103cf,0xe5c2ef0c822ef89,0xe8641f41859c0090,0x140090144340480b,0x10142692711c2028,0x10d0101420282,0x2202a4a002eb8004,0x173c0480a1240510,0xd480a8a491000002,0x405102df01202c40,0x5052408012028000,0x8680101620282920,0x400901400901440b,0x5c01101414902854,0x92150a94492150a9,0x40e3d2150a855140,0x2dd0a08200405000,0x1ff810d00040504,0x8684054940059f0,0x515dd562af88680,0x145c716fc5b710,0xd0dfc2af000a26f8,0x94e0eb880477123d,0x560514187055dc47]:=by decide +kernel
theorem a13:Q 208 [0x48000241,0xa100273a0410262,0x800820c820a15242,0xa42a512492503a74,0x90a2805e90b12150,0xb10a082100004021,0x5200047085041004,0xcbd00108d9fa0c8,0x2080120280008680,0x1016202829205200,0x2010a10001fa0410,0x4c500820c820840,0x8042840006e10a,0x82008193a000427,0xa832082001423500,0x6b7000d5e0001be,0x28010d400c1e102,0x903001a9c000115f,0xc0868080a00021a8,0xa928000068f0800,0x34f8023b883e00d2,0xe2060e80181c210b,0xd067db580037a000,0x85a00a80a00d1e0,0x408337a1680854,0x846f558818fa0bdb,0x58000400195c0041,0xc5e2062e80031,0x3840828320820687,0x2819fc0008cee20,0xcde2d0ab03338a32,0x78140a088ce0aac0,0x440f5c39f0c3c32,0x89886416cfc1833,0xc2340000cde00068,0x22bc4008183a005,0xff0842741906d600,0x1561010d4001014,0x17dc2052060000,0x199c202002e00208,0x2f7840a16820800,0x2028000228f810d0,0x4081238405494]:=by decide +kernel
theorem a14:Q 224 [0x8547052ae221,0x100a2b11b3c6c74b,0x1496296a9242d152,0x4a0cc25004504162,0x215288200240048,0x215200537408204c,0x500820c820a40040,0x21420007f4082008,0x12ba010010641052,0x4021420051f40,0x8204093d00820c82,0xa405004c5240502,0x62820065f4135580,0x8216d2de5f01d600,0xd7e80429090142d5,0x135091442451090,0x8010257080017d0,0x208080085a082120,0x202049e100323a0,0x4101042d04112410,0x49001f008220b208,0x26301040000d5113,0x1000005cd003c020,0x8b4503144410628a,0x210012085410a00c,0x7e81044c50131410,0x641052002410a900,0x31ba041131402083,0x2082900120850000,0x7482141044c50083,0x2262810420004021,0x420007f40822066e,0x80015c0400419041]:=by decide +kernel
theorem a15:Q 240 [0x9014001429042a08,0x50007f0850414801,0x31400427a8320829,0x12085480175d02,0x813140208320829,0x12085480173d02,0xa42628041064104,0x1bdc0020dde85a9,0x14058a410a82151,0x452135412288006e,0x700067010d9e8003,0x5f80082001c5c142,0xd1034f410208028d,0xeab036f80011311,0xb5c6c71680387803,0x838a37f820aac5a2,0x800898875e1a3864,0x11310c83e836b006,0xf740216a40501629,0x42a48a226a82451,0x6ef40240501629,0x42a48a2909aa091,0x440019c00b1006e7,0x40042d010a902088,0x19fa0810401b7d00,0x85a9014098a410a9,0x378eab135417b6b4,0x2af84d2ad146d68a,0x480002410a9002ab,0xa09aac098a010419,0xf6d6000de80085a9,0x14058a410a92288,0x9aa0914500020801,0x53d569098a010419,0x51486d74924b149,0x1a92420a00cd6082,0x48009042a4000fe8,0x104098a010419041]:=by decide +kernel
theorem a16:Q 256 [0x4050,0x475842809240,0x8a0542402480a26,0x282006b740820208,0x5a082901400b1410,0x904280357a04113,0x5410b41042405016,0x28001bd0085a8215,0x204113541020a400,0x9042a400d4e9fc7,0x55898a0104196ffe,0xd610000670100854,0x8001fd020881aba0,0x1001064104200048,0x21520057f4082262,0x8041064105200200,0x7374821520410020,0xc898a08104040040,0x988400d3e847f10,0xdc0410b696f2fa15,0x242a42a505492152,0x15414d4854a28850,0x63c15f4800801cbd,0x208549ecf5580832,0x26282f6d685b709a,0x1c9d146d68848009,0x428038fa481044c,0x5008321020a40048,0x2152005af408204c,0x500820c820a00041,0x2d3829098a0104,0x1905108048215042,0x802cfa09aac01314,0x3be262820cfb6b]:=by decide +kernel
theorem a17:Q 272 [0x2201442200f6f226,0x440221a0aa9101,0x103144226a202200,0x1310000077f48,0x24907678028119,0x2400000d18086800,0x800482288100f5e,0x3d38f2f075f89855,0x220400228a3111ed,0xc0107af0410478f0,0x820802020021134,0x105d60c5401e9d10,0x8212f844004d041,0xc8006400023cfc1e,0x5e40411e3c434112,0x104100023c3c0408,0x820c20838c921b0,0x77fc3bb8edf87679,0x875f90d803c08eaf,0x807340427704dd2c,0x18208e9e0b9de03,0xc03c3a3849068bd1,0x114ad687474520d,0x17aaaa813d249249,0x24ea485480292408,0x202800086a0288,0x80a083024a240048,0x21520073f4082262,0x80410641040080a0,0x200c2102028494]:=by decide +kernel
theorem a18:Q 288 [0x102,0xe08047ff01204504,0x10476f0120450410,0x446740580820a142,0x418103249876706,0x30142852101e084,0x40384a2530f8f248,0xc5248021ffc5880,0x9261d7c01f9e08ae,0x241f5c2907f70102,0x2c80804104060204,0x580a101050a1483f,0x7809022823f38090,0x22820823ab820104,0x1113d01602082850,0x81050a9242a15289,0x242a15283dfa42a1,0x50aa2808ba141040,0x80a00021a0202c0,0x9283ef8481147d78,0x90228208e9f12045,0x4101fc105faf40c,0x4105241a2f08845,0x29d8010140021a02,0x2c4010604940020,0x28000107cf00086a,0x2a4a2002085400f,0x9e0a426280410641,0x4426ab1f1dc6f881,0xf035d19139202ab,0xda0f8f24047bfda0,0x320381078080f020,0x82038010690700f6]:=by decide +kernel
theorem a19:Q 304 [0x221c10,0xc512043f90de001,0xe5c073fc22020000,0x8042a4010ce10a08,0x20083cfa00211b3f,0x4190414210be00f2,0xe00211043b808116,0x404020820301022c,0x508082850a421bc,0x90cf085f00121,0x5c180823c7800121,0x3e02002013410410,0x6104180801014000,0x804350152502000,0x4021420084f08504,0x10041e1d000213d4,0x190414a201341a2f,0x4e23a02401489107,0xe02207c590044238,0xb20f8e3af8087ef1,0x608ee84039c7df42,0x8522880510202041,0x20fd481441014000,0x868080b10141060,0x4940083700040420,0xbc040500083bfa02,0xa4a104e0806103e0,0x2047ff43bba11bd2]:=by decide +kernel
theorem a20:Q 320 [0x920d17a20229,0x4ed2002410a90044,0xba04113140208320,0x829001208548020d,0xd020813140208320,0x82800820082f0521,0x3140208320a280a0,0x14280428081480,0x11d680084f506414,0x504d101ed17847d4,0x5113b44038441451,0x8a50a4924924a24,0x208209289001229,0x109a21dda2f14b55,0x513b7f1c10421edd,0x111e437803d78472,0x6110be07af088212,0x2010a10042ba04,0x1026280410641044,0x2ff5068bc7a74dc7,0xa4213a280f4e9b8f]:=by decide +kernel
theorem a21:Q 336 [0x1248053c8ac9,0x249203ff3000022b,0xc0000d1000012e06,0x88320007dc0229c0,0x3083300113e06d6,0xb45030cc408baf1,0x7bc41b000012e06,0x6480001e709014,0x2405106682142c92,0x1100003a98258511,0x2c28575c96141003,0xf82a2480000821a0,0x36a00a2818408e,0x2209a0814c330a40,0x8480d3c4b2821b24,0xc3300082c80cfec1,0x2c288961444b0a15,0xd4100cb82a24861b,0xd15944824d01a0c,0x493f8e888768bc22,0xdffa2889da2447a2,0x1fe26296aaa27692,0x4924924904924902,0x3e9489a48345e880,0x8a53b4826883f68b,0xc223a3c47d45116b]:=by decide +kernel
theorem a22:Q 352 [0x480a1202,0x892a405016490039,0xfc03010d00240000,0x96100032c2c9a4,0x5406161620400ff9,0xa149b6db6ca918e,0xb020e4285a6db6db,0x2a45fe041c850b4d,0x82585d12c2e548b7,0x9a2c28204e705449,0x492c9b118fa59a59,0x26c45fe808380734,0xca916eaeb6e97240,0x501429042a0850b2,0x48419a13140047e1,0x4810002010a82142,0xc8422bd098a00237,0xa4090140020cc04,0x285924220022f890,0x140480a20cd04285,0x9242200227800090,0x144229d042859242,0x20021f8120280041,0x980850b248440042,0xf02405090144227c,0x882c920020f8246,0x9fe0824029e45400,0x20b2619890207836]:=by decide +kernel
theorem a23:Q 368 [0x50008,0x21a001401711ee00,0xa2810400849e2066,0x648083040aca91be,0x15395d42a6282004,0x4ae01012789b4d8,0x660502800410d00d,0x28840b88df14814,0x502080123fc4130c,0xc6096140d8123df6,0x548df122c2820247,0x544948248209022,0x24d2434003000240,0x2411820000002,0x400442224926c477,0xe9669649b11cfa69,0x6020e980715d7554,0x8df9586000022262,0x68041168a0222,0x471102288412085,0x1bcf482148d7404,0x233d0e8e1066098a,0x880004808467a22,0x4235f241068be248,0x8d74100d17c40002,0x119e004951200467,0x800d000480088820]:=by decide +kernel
theorem a24:Q 384 [0x3084df8044,0xf804db8c043c168a,0x9af189a710023c3,0x864e177883600012,0x800148000c220008,0x4809a4408395d421,0x550a98a09a0221bf,0x80b9c107637686,0xe00020080c868224,0x1d9c406089000421,0x5c26a00184d00eff,0x12000989979a8024,0xa2625de083b38041,0x822a4cfc942b6da3,0x61aeca933e34d76c,0xeca932fb2b9525f,0xf6c3bb80b3c94fc9,0x6c0931f95261f2a4,0xbfe072a463e5712d,0xeae0476f0b7c2c7c,0x928e0820aa477aa,0xadb681a80351312f,0xe04944c4b3c1075f,0x342af049f924f049,0x42b6da36db6c35d9,0x522dc4c0eca917fb,0x2aae04054e0e4b60,0x72a4bbe5712dea92,0xcf81257f2a4abe57,0x23ab85ae14fe049,0x37041055239d556d,0xb410494f04947801,0x8493f04104124de0,0x492f04109dc1041,0x4104105e5f18104,0x9271810410474f13,0x209a08208208232,0xa92b68532b92b6aa,0x81048fe04051e082,0x82aaa46f8555d50,0x1243400063752,0x43c0169024811c64,0x131a0d00012122f0,0xd00d00d8490f1250,0x48483c008306a69]:=by decide +kernel
theorem a25:Q 400 [0x346021a000000,0x1200000004eba000,0x1ebe44e20c800000,0x820012540000050,0x7940e20009cf487a,0x700405078208208e,0x9e303a8554100208,0x4be1107100c06600,0x20850380043080,0x474f02d140820042,0x5f1043011b0d7654,0x99f1a6bb0d36d340,0x6c4e2400cc0001a0,0x6340868000000c04,0x279c0c90018fedb6,0xd81066245e6d0627,0x1c1018b8236c3304,0xff80013ee313de21,0x3ce0004ef8c047c1,0x68a0610023cf865e,0x18788361b08313ce,0x313ae4e7806cd20c,0x4df8f2e03078989b,0xcc6c36c35d9522d,0xc4d34da034189020,0x93be4eb820400,0x936e0823c7804104,0x3411a5041808230,0x49cf1810474f134,0x602682083010400,0x3300019200d03,0x1a20006100017fed,0xa0c4e3ed81066241,0xe6d81017b8236c33]:=by decide +kernel
theorem a26:Q 416 [0x9f0000344,0x2d00144e06885a00,0x69e013fe00186620,0xcc0050f81b582d14,0xc2045d78868e20d,0x80000c21a00036a0,0xa2810408e220980,0x821a00036a00a,0x2810408e22098002,0x7c00000001920033,0xf000c00340da8028,0xa08cf12512508e22,0x980000090088820,0xc000121241041,0x6044498000001200,0x2211100000c21a00,0x340da8028a041023,0x88826000340821a0,0x36a00a2810408e,0x2209b010600e548b,0x7195d4450683012e,0x80cdc2231134c00,0x681043403408462,0x2dc0145020269e00,0x4a17104c0000c200,0x7b791348000,0x10828000d901419]:=by decide +kernel
theorem a27:Q 432 [0x30c15d44804da,0x680d4624ac11569f,0xe6c22a523cc3e3c0,0xdfdc6f809781feae,0x94601556d124906b,0x22b28904924564c3,0x39a481bbccae8a94,0x9eae555555c0c0db,0xc18082aaa05faaaa,0xaaaaadb248acd314,0x8f2147f1528de619,0xcd011efc38f0d9e6,0x49e68a819eaaaaa,0xaaa4ada12aaa56d5,0x500406be082082aa,0xaaea95575490001a,0x410d000184006d4,0x145575104c00004,0x10d0001b50051408,0x20471104c2010602,0x7f0395267c657511,0x410020357088c44d,0x3034000404f7c340,0x211899f00514082,0x4a2f104c000681,0x6d4014502081,0x1c44130000104340,0x6d40145020811c,0x441300000320001a,0x2168c20d84384420,0x11188d300060000,0x90000020868000da,0x8028a04102388826]:=by decide +kernel
theorem a28:Q 448 [0x1245248ac5,0x2481481efc0b0400,0x2010a324001804,0x7ae14800402140,0xc9000600040079e1,0x49b6db607654a6fc,0xaac2ec080f1c1c92,0x18258503604a77d9,0x5237c48b0a080efc,0x15125b6db607654a,0x67caac2ec080edc1,0xc920000024022841,0x10a6493629bf4b34,0xb24d8a67d2cd0107,0xe6995237ed61ab,0xadba5d2800010434,0x6d40145020811,0xc441300001043400,0x6d40145020811c4,0x413091a7f9000c41,0x214bf22a00105824,0xebe0d9590457454,0x4540a780c0e9e086,0xc055d2ab95904564,0x964d34d2c93428df,0x4b3404a57980734d,0x2ab95924824922b8,0x41609039f8369209,0x248ae10592090397,0x836555572aae8a94,0x9eae06070e0c0415,0x55031d555555556d]:=by decide +kernel
theorem a29:Q 464 [0x12249d0fbe1a,0x2f44938fae30896a,0x44096a42bac896a4,0x1003fc050316a529,0x249202543cd26245,0xe02903400048543c,0x34000406c365243c,0x1214ff0020c1a9a,0x649248094ff34989,0x780a412028480a0,0x419a0850b2482004,0xf8b208345f12090,0x480a049520b24805,0x32c2c81691501ac2,0xc40801ff21429305,0x850ac5850aeb1614,0x103e7a892db65b2a,0x537ec08390a169b6,0xcb654a67d8107214,0x2d304b0a268b0b95,0x237e4585040a3e0a,0x892c12c28c96142b,0xac4b0a0801fc1512,0x5825851154b0a15d,0x6258504080e0a892]:=by decide +kernel
theorem a30:Q 480 [0x364b0bb6ca8,0x10fb0204bf056492,0x1524925124854855,0x5029d2152154485,0x144b75165b64b0bb,0x2585ca92bf810257,0x82b24b6c961764b0,0xb95255f0204af056,0x49242a4944924942,0x91d2152154485144,0xa75165224b4c523a,0x92052093f02c1215,0x242a49449249428f,0xd215448514497516,0x485490a925124925,0xa37485512145125,0xd459155f8ab7c49f,0x952f847768bdc476,0x8bc104aaf04148a9,0xf44a7a11bcaa7041,0x2a7c105204504125,0x1c1052045041119c,0x1041076d961744b0,0xa158625850408be0,0xa8922a7f024fca8f,0x22b8c12c28db2c2,0xe575916141022382,0xa248a9704148114a,0x8f04148114104937,0x41041113c104107,0x4b0a225850a925f,0xb658504087e0a892]:=by decide +kernel
theorem a31:Q 496 [0xc12c2889614,0x2bac4b0a0814bc15,0x12582585112c2857,0x5896141029382a24,0xb04b0a36cb0b9529,0xde4585040a3e0a89,0x2c12c28096142bac,0x8b0a3fb8145da2f5,0x125b6db65408fd16,0x141028782b2490a9,0x242a42a82a490a90,0xaa0ad3fa492890a2,0x8a0ea2cb04b0a365,0x4a77916141027f82,0xa24b04b0a36548df,0x916141027f82a24b,0x6cb0ba25850aeb12,0xc28204f705449609,0x61444b0a15d62585,0x409de0a892d8258,0x5112c28575db2c28,0x204e7054496c9617,0x64b0b95259f61fbc,0x9be54bac92cb6db,0x2a4bbec082b0b925,0xb6d92c2e5496fd81,0x26b82b2490a9242,0xa42a82a4924a149e,0x90a90aa2428a267a,0x8b2db2585db2a4b3,0xec3f38131ca8fc92]:=by decide +kernel
theorem a32:Q 512 [0x305851305758,0xb0a0820bd4496096,0x1444b0a15d625850,0x40bae0a892d92c28,0x896142bac4b0a080,0x1fc1512582585112,0xc2857589614102e7,0x82a24b04b0a02585,0xaeb22c282059705,0x44960961444b0a15,0xd76585040b1e0a89,0x2db04b0a225850ae,0xb12c2904e058768b,0xd4496db2c2e89614,0x2bac4b0a0815fc15,0x125868b0ba2585ca,0x933f12c282057f05,0x4496db64b0b9525f,0xf2585207c0aee557,0xac92db6d95265f60,0x41585c92db6c9617,0x2a4bfe4b0a40b815,0xbcaa75925b6c9617,0x2a4c7e4b0a08159c,0x15925b6c96172a4c,0x3e4b0a08159c1592,0x5b6cb2585ca92ff9,0x2c28ffe053f2a7d6,0x4960961444b0a15d,0x62585040a6e0a892]:=by decide +kernel
theorem a33:Q 528 [0x51,0x249249000017dc40,0x10400804b8416400,0x400bde1488549249,0x4492152154140a74,0x2a42a890a28bcea2,0xc80480480a2136e0,0x2001213e20524100,0x10085082c8426bd0,0x80177c290200201,0xa1059084d3a0100,0x2ef852241068be25,0xb6d96176d95d7458,0x5211c0b8e55bac92,0x42a15215242a82a4,0x90a90aa0baa49289,0xa28b7ea2cb04b0a,0x225850aeb12c2820,0x5af0544960b0982b,0xac5814b0b12582c2,0x8982bac585040b4e,0xa24b6585da25850a,0xea46bc5654b0aa90,0x7e059f68bd449241,0x68be2582585112c,0x28575896141041b8,0x2a24b40b0a260ac3,0x16141003fa585892]:=by decide +kernel
theorem a34:Q 544 [0x4100831a2036,0x29814b60961444b0,0xa15d645850409ce0,0xa8921813ae086f11,0xa2f000400480a213,0xbe120090cf102920,0x9d7042f81825851,0xb6585caeb22c2820,0x857054494100831a,0x2406c8921f7d139e,0x8345e90fae4e7808,0x10085082c80100,0x9f41003178520400,0x8042841642138e8,0x80189c29364b0b,0xb6ca810fb02061f0,0x56490402010a1059,0x2012e80080185c,0x290240215042a492,0x500000c1e2040201,0xa1059084dfa0020,0x6070a4480400c90,0x84dfa002005ff0a4]:=by decide +kernel
theorem a35:Q 560 [0x10000402,0x1420b2004350400d,0x2e14810002010a90,0x59084f3a0801a3c2,0x90001428042a0850,0xb248427fd0400d0e,0x14810002010a9059,0x84f3a08019fc290,0x2002010a9059084f,0xba08019dc2902002,0x10a9059084f7a08,0x19dc29028500020,0x10a905924213ce82,0x66f0a401001002,0x13e10590400cce1,0x49825851a4585ca9,0x1ef22c282051f054,0x496096142ae84b0a,0x15d6458521dc0cbe,0xd17a892db6db2a04,0x7e8b0a08195c1592,0x4854921521541524,0x8548550569fd24a2,0x428a327a8b2c12c2,0x8d9523de4585040c,0x8e0a892c12c28d95,0x237e4585040c8e0a,0x892db2c2e896142b,0xac4b0aa82063f054,0x4960961444b0a15d,0x62585040c6e0a892]:=by decide +kernel
theorem a36:Q 576 [0x3,0x10d000090080002,0x10a100273a04102,0x142e80177c041064,0x1050a92152152162,0x492485852ba48514,0x4974858a21410400,0x1000401111f144d2,0x410002010a105901,0xd41008449240549,0x251249b6f1f7d605,0x7885e111931101f,0x5c141e2138440220,0x402010a900db7a1f,0x7c08503a0842f083,0x232690002007d748,0x4281d04213841919,0x3c12c28096142bac,0x8b0a081adc151258,0x25850b5d961744b0,0xa15d41035782a248,0x4502020364831b01,0x4b60961444b0a15d,0x62585221c0d4ed17,0xa892c22c2e896142,0xbac4b0a0815fc151,0x25b08b0bb6caeb22,0xc290fe069f89a892]:=by decide +kernel
theorem a37:Q 592 [0x12494,0x2921525121b9c240,0x5004852085410a16,0x490833410036f852,0x248acf4908280035,0x82486d7082480482,0x152081044c504020,0x414924928123525a,0xa028a925250b1410,0x492c524924924563,0xa419890d9e962915,0x7e92419152492803,0x925028611b1d041,0x492082408c9a4000,0x4800884624000,0x80428400a3e81040,0x108ff40208320821,0x2010405021a820b2,0x80420480a027504,0x50043504164100e,0xb0a409014058a004,0x1980850b2482006b,0xf0a4005000820140,0x33a00a2810402a3,0x88826090010847f8,0x400c8e81040410b4,0x1040000090088820]:=by decide +kernel
theorem a38:Q 608 [0x4,0x48040802628041,0x51400490010004,0x2211040019dc040,0x21520057f4082214,0x5e80410641052028,0x12085410a164901,0x6682007370a4480,0xa004821504285924,0x419a0801cbc2900,0x10a120114208852,0x480c0009014,0x480a20cd0428592,0x410038fc09014048,0xa24a90142c92008,0x9750202808ac7410,0x100850b210a2740,0xe2e148120280b14,0x833402142c9208,0x1c3c29020280115,0x7e80080428592421,0x43e801c1c291242a,0x4928567a490a90aa,0xa924a14be90a28d,0xfea2c92028014290,0x42a0850b248419a0,0x801bdc2912028010,0xd2085410a164908,0x3341000378522405,0x1050a410a82142c,0x92106682006ef0a4]:=by decide +kernel
theorem a39:Q 624 [0x4ea0100,0x40131400884f5029,0x12400080024419,0xc4924ad492892b,0x55023000386582b7,0xc720a0d201208548,0x2c8010d410010890,0x9042a416420cd04,0x52000002206800,0x691014051042a512,0x810c6a431a81056b,0x828040201200010d,0x80084000122000d,0x1014040241200435,0x400420410020cd2,0x20021041209208,0x2482600002086800,0xc20140820471104,0xc8048248010d4100,0x10802001020427a9,0x24ad4824ad5408c0,0xfe19639056b8283]:=by decide +kernel
theorem a40:Q 640 [0xac35a2d565c78a,0xdb5f45aa896feaa2,0x11c5105bb969f0b2,0xf55108a28c4512e1,0xf62dbcb472c9d555,0x546660efb79e896f,0xe8b9ee8a2d1787cb,0x6f550c9554d60eb9,0x6efc96ce8bf716df,0x8699fa0e7bb9e5af,0xa2de1f492b52092b,0x5502300e388bfc72,0xb57065d745b396b,0xe0804b574aa04150,0x1458fa2010095ce0,0x804145104144325a,0x3962e8d6132d3f91,0x5967fe968e587a99,0xfade7bb9ee7b966e,0xf0f967e59ba20828,0x104104b070410410,0x4105020828b274aa,0x58b9acaff06fcb2,0xfe4568b2c9f20587,0xccfd2bdc1b7773e0,0x3770fc0088000442,0x30470aef84b9c825,0x8fc45962e587aa8a,0x28a28a3e88c10982,0x4b07904560960e57,0xf95ee8a281408257,0x782084d54882eb40,0x828a4502c8041492,0xb52092b5502300d7,0x8995c720ae7065df]:=by decide +kernel
theorem a41:Q 656 [0x80013a90000,0x20002628413140a0,0xd40c511318417e,0xe00d4b9f2e3e0b60,0xcc222088a492b524,0xa949239254a20d60,0x23f06038658e4141,0xa56ab524aa4a94a9,0x4514954aac4d65ff,0xf8f165e33375a0d0,0x27520020850400,0x4c5082628145256,0xa492895a95aa8358,0x89c17ee0bc71ca2,0xd069249245256a4a,0xd455023010f8723c,0x17de390506ad4ad4,0x92b6a4a94a945149,0x54aac5d7708dd578,0xbc9f8f2eb6d1d24a,0x94944a9c3a61ab70,0x11782edc720a0d24,0xad492892b5502301,0xb86adc17be39050,0x6924ad49245256a4,0x55023010786c7c72,0xbcf05060000bef0,0x8be74000089a800b,0xdf10bd74002f3c10,0x44f502081402f1c0,0x885df8b40a0bb7,0x1462820bb313400,0x442ebc022174e190,0x4165256a49549529,0x228a4aa56d5888c0,0x5700bf16c7f1e5d6,0x83491ac265cf8adb,0x5f41972e5cba2084,0xea04104104104100,0xe28107d04038a041]:=by decide +kernel
theorem a42:Q 672 [0x119,0xe0804c7f4aa0415,0x14e6ba20404100a,0x28820a21946b0998,0xefc8acc6f309cc6f,0x4410502082082082,0x8104104105255035,0x98be1f798cfc8ad1,0x60220001230471d0,0x784b9c82e6bc4598,0xbe8a29028105d070,0x4155044140a29140,0xb20105155104c574,0xa987e61385514114,0x5228a451c4048a20,0x98ae81452a9948aa,0x61b983e1508a2914,0x522ca295b4249949,0x185e9182e8229249,0xa0989e927520413,0x11c264230c3f5417,0x5986e8c2f501060c,0x6820a0082882eb05,0x288471040309d10,0x4c1f460b820820a0,0x4104104104100a00,0x2090060782001314,0x208149256a48249,0x5aa8118303c32c72,0x3c60a0d001203c61,0x400100124490002,0x4800900041102220,0xca40009d48040204,0x4c50022110051]:=by decide +kernel
theorem a43:Q 688 [0x8808c11c8f,0xbe36cf390637f8d9,0x7a265fa28a28b4de,0x230641705b4f0790,0x5a6f05c3f6e3cd65,0xb6dbccb7e4566578,0x2657a28104105d4f,0x417582082082082,0x820830ffb8bee2f,0xf2e2fa2da6f40009,0x20020009102220ca,0x492b5251256aa046,0x40f0cb06538e414,0x1a002410a1040022,0x4892002480090,0x220220444124004,0x82480327d0208004,0xc500820082900120,0x85480327d0208131,0x40208320829256a4,0x124ad5408c193e19,0x639064b828340048,0x325c20800041318,0x922aa21144191e63,0xbc319d545108c462,0x28aa325553587fe6,0x47f2643a2cc3f492,0xb52092b5502301fb,0x88bfc720c7f065cf]:=by decide +kernel
theorem a44:Q 704 [0x2a0d,0x68b559a3fc8ad160,0xd68b559a2fca2d16,0x8e5efa8b55b2f945,0xaab26e3d244d6217,0xaad1343d1e5145a2,0x8bc0d6683b65eabe,0x796d9799ee219ce6,0xb45883e67ff266fa,0x2d1d919efefa8b55,0xb2f945a29133bd14,0x52a914516cfdd770,0x5b4705560b99e0f2,0xb68e0220233a71a,0x578d97ce41735e36,0x5e8a339d14aa4514,0x51de88c170fc1105,0xc16c7c1e4170fc10,0x919be91040201072,0x6814e6ba40820820,0x820820b4dee83b86,0xfc8ada6f45808220,0x230d71d078e1bc99,0x83e388b00ccf066b,0x997f1a6f8e83c70d,0xe72d37b9af116880,0xccf69bda6f741dc,0x37e5568b44cc7451,0x45145a6f118318b8,0x2fb383c82ab05b47]:=by decide +kernel
theorem a45:Q 720 [0x11060,0x841b5e0820820820,0x830119804135fc10,0x41000035444c4000,0xda7008305a062888,0x20451367d1060365,0xc020820820830119,0x8041f4104104d8f0,0x60361c2208208208,0xc106026bf80603e,0x804104104d774402,0x820820820820820,0x820aa0468b559adf,0xc8ad16a811a2d566,0xb3f22b45a2110ac0,0x70e99abed97886fc,0xf2db2f355f1ad16a,0xb7e5cd4fe516aa21,0x10ac353fd541a6e6,0x938211068ba26878,0x8a99fee1bb86e65b,0xb8be6a3971e69faa,0xa835a2d5669bb5fe,0x2b45ac697a2ad48a,0x28fa6b05160aac16,0x583c828bc91caa55,0x445154d6aa2c18d9,0xd565abcaa8b34bf7,0xad4fa2d56693f28b]:=by decide +kernel
theorem a46:Q 736 [0x737a2084ea041,0x410410410710410,0xb51e8105a8f0414,0x41801c4e67041041,0x41801c4104164e5,0xf44109d408208208,0x2080714082083882,0xfa082dff820a208,0x31bc204108039,0x5ce27383ce0706fb,0xc28e4f377ccaf69b,0xed66db9c8e71f836,0xbf145cb967e0d9fc,0x57a6c7fbe9aee71b,0x9c5e0a2084713805,0x9b8088270fa28a20,0x9c2e09c1e884ca45,0x145145108ea9108e,0xa9144e0745204104,0x1041041041041041,0x46ffa211001bee92,0x86d7c88829240202,0x146f7a401b2e8036,0x1d001265246e3a48,0x4924a00d24ea500,0x4c844de744109940,0x82082eb041041041,0x4034b40834b0410,0x4ddf375c1373c108,0xdc74082082082030,0x41009b4e8104dbf0,0x403ea041753c1071,0x4136dd104020820,0x82082080c1041041]:=by decide +kernel
theorem a47:Q 752 [0x12,0x46b3c1c27cf2cb66,0xf39deeb23b9d371e,0x6b11dceffe4edf41,0x9bbe89dee88497be,0x88decbe5066eba27,0x77a28a28a28848da,0x8848dad9fbaee088,0xce0b99e0f20a0c13,0x73d24ad490495aa8,0x118117c391e39076,0xb828344ee744246d,0x45145144246d47d1,0x18222782d8f83c82,0x8304dbf04edf0600,0x4ed7488208208208,0x3002763820c009d6,0xe082082082ca48d6,0x133b3f9719cb6737,0xa495a90492b55023,0x22386adc720ec70,0x5069362e133aff91,0x596ce5f492b52092,0xb52a046043f0d8f8,0xe41d6e0a0ce973a1,0xed67579cce72ffbe,0xfa7539d3e8820e97,0x44139dd000e8f441,0x39dd3a0820820820,0x8071408201c5020b,0x48e082743a48e770,0x73384414924924e9,0xcfe9249d40139dd9]:=by decide +kernel
theorem a48:Q 768 [0x824000264,0xd040489031de000b,0xc4e11cae974cf971,0x1ff9e596ce4f47c7,0xa46b7b3df973ddf9,0x419c8e8d6133dbf9,0x159c7e7c3a4d4784,0xcf7fe5c672d9d5e1,0x13ddcf6f807af138,0x471b9e8e79b9e5f0,0x1e2f8820eff32ddc,0x5f3d9cb9f2d3e03a,0xff13d7cf5787a786,0x4ea738bd22d1d1ac,0x267a3b5fe2b2d9c4,0xe89e7e8848da8a28,0xa28848da8848dbe9,0xac1f182cb0790506,0x9c3e79fa4bd6a7d,0xbc73cdf9419c1e91,0xac26797f22b2d9c0,0xe923584cf27e4565,0xb37fd246b099e3fc,0x8acb674fa5e84cf1,0x7e4565b3a5d2691c,0x26787f2fc396ce8f]:=by decide +kernel
theorem a49:Q 784 [0x46a419d2,0x49cd7003944b1248,0x202eb212e9207f3a,0x77409d0847802808,0x4380107f00800201,0x1004d509aa452400,0x4804814040203044,0x8040240005077026,0x2020000441120837,0x8028001110671480,0xa0be220ae827a08,0xe0020b9af3534110,0xfdf16820da000103,0xf49001000040de45,0x188328040240005,0x2f0262800808224,0x4800620101a0020,0xcc33104409e61988,0x1041880f8900820,0x36092434480c1308,0x20c36480cc80bc,0xd7201f24041870ce,0x5d2c401c198fd798,0xe80838820a00fff0,0x12005010001fee01,0x244a49008049049,0x49a00608010678e,0x43fbe0331fcf35d2,0x1b0fdf041870ce5d,0x198fd79a020e208,0x20007e7809d40002,0x820007e381314081,0x1409f7e11040208,0x20820820ba082010,0x41008209f6e21f5e,0x109d4082083e304,0x1041009f4e0100e2,0x8027cf804038a041]:=by decide +kernel
theorem a50:Q 800 [0x8d,0x3a48200008cfc8a0,0x28328000009d4000,0x20000098a00a05,0xe040409ea0c82800,0x232e1231e800443,0x4008c3888bfa027a,0x8208211770116f0,0x22628b3a2be2d0,0x8ab8453c004169be,0x626800898a28e89f,0x864144dc4f512f07,0xd0599248893c088f,0x89019a592222f322,0x1e01044441c10414,0x3fc108a755041008,0x2e820820821105d6,0x8821105d68820828,0x82c8012410a10280,0x21ee0043be0310,0xb64480439c000143,0x7c09880008904048,0x92004410a0214200,0x321c40002220cc4,0x80a0042fd0b7110a,0x71681421ae01dbe6,0x6fb9af31340433c4,0x403c325b3887f786,0x4fbf3edd94050002,0x2040049040489200,0x4480080024408883,0x280f18010c700888,0x5a80085f80224020,0x42d7e2490b7112a,0x810540539ae88040,0x2080514410510c81,0xe300215e00885a80,0x489040489046c9,0x10a752281082490d,0x1a6403c61000509f]:=by decide +kernel
theorem a51:Q 816 [0x25,0x5e004a9c0001437c,0x800a004a7c00081,0x125742d0156009aa,0x1355ea000494b800,0x88680121f111c740,0x465c4691d020820,0x84a3c04a1c000a4f,0xe224ae93b8558491,0xc004155cc4d00113,0x1477d1bf0c822628,0x93b67e1905b3f059,0x8d0024de804024a,0xe80104350111b740,0x6212285a0fa92025,0x9247fc0475d6492,0x2ce0223e92112670,0x91a923f49269bc4a,0x12492174a24be927,0x518f457d28127434,0x8e92bb67e124f010,0xab08d4801443520,0xc97044352011571,0xd40820820001247,0x923f40448dc110d,0x229e252d020820,0xc021b04a2010d9a5,0x12010d9a50082215,0xae0820e4000917a4,0x8202200244f14050,0x48001200c97000a1,0x50770200081,0x11af112000090f84,0x90ba00110d02241e,0x461c46a3d02082,0x8140481c000888f,0xf8b423ee10070010,0x637f989a0028f788,0x8d7a3ce08888b864,0x1059000188401a20,0x86a00008d78200c4,0x2450041924477e04,0x75c406697092228f,0x3221e01044473c10,0x41a00035471d1bf0,0x4446dc0008203928,0xa5818a2fe89f8220,0x417586a3d1af041]:=by decide +kernel
theorem a52:Q 832 [0x12492292b522a811,0x8135c4afe3908cb8,0x28356a56a495b525,0x4a48a292a95b5622,0x3189c4cfc656fc79,0x75caee92492b5148,0x811876fc25fe3908,0xab828349254a4523,0x874c405e061f1c84,0x53c141a492b52452,0x455023025f880bc7,0x21187050692b524a,0xa54aa52451495b52,0xb6ac44630b896f8c,0x5f8f2eb41a49256,0xa491495a915408c0,0x95e1b1f1c844dc14,0xbdd2492292a52548,0x4506c5c0c1e12ef0,0xd8f8e4141a495aaa,0x4a948ee7339d2552,0xb6ac5b17181c4a7c,0x52e7c7970fd06924,0x922904506c5c0bee,0x1dbf096f8e4141aa,0x52496496a5248a3a,0x95af4f580bc5ef17,0x9f5e54683495a92a,0x5556a54a48a292aa,0xdc4462ef892f8b63,0xf8f2eb4b5d50aaad,0xc79ac48f4b3f945a,0x1fe8b08014235001,0x9578221a920288,0x6a0022ee27a81041,0x4000253e224de80,0x69bc43400963888d,0xba0022de27a8edf4,0x3ffdf50490400012,0xbf8004ade280a16a]:=by decide +kernel
theorem a53:Q 848 [0x492b,0x52092b55023031b8,0x6adc721037050692,0x56a4124ad5408c0a,0x5e1c8f1c848bc141,0xa495a90492b55023,0x29386c7c7212270,0x50600188499fa020,0x86802241e06227a9,0x110149256a482495,0xaa8118147c32c721,0x7705337492b5209,0x5a95aa8358145c26,0x5e390903b65e8349,0x248a495a8aa04605,0xf11678e4243e0a0,0xd5a95a9256d4a954,0xa48a292b6a556305,0xf8c5e283e315fe3c,0xbae2c7492a504a9c,0x461ab709938e423,0xee0a0d24a9412a70,0xe986adc00be39080,0x38283492b52412b5,0x5023027f86adc721,0x1ef0531f492b5209,0x2b55023027b8723c,0x7211a705069256a4,0x1256aa04604ef0d5,0xb8e4233e0a0d2495,0xa9209256a5408c09,0xce1963908178298b,0xa492495a8a4886c5,0xc261e1b1f1c845dc,0x141a492b5232fd25,0x6a3b9d50d8b8137c,0x260e3908b7b87e83]:=by decide +kernel
theorem a54:Q 864 [0x56a495b52,0x54a54a28a4aa5562,0xd9fa70eabc5ccfc7,0x96d1db4756a4ad56,0xd495291dde677a4a,0xa5562d9f8cfeabc5,0x37fc796d1db4756a,0x56a492a524514954,0xaac5d7719dd578b9,0x9f8f2eb6d1d51955,0x4d62afa6efca16e8,0xb45808a0004608e3,0xa0f1c379c82e6bc4,0x5a4924924ad092b5,0x506b09b78658e478,0xc141a49256a412b5,0x2b5506b02ab84d9c,0x7210af45a0d24924,0x8a4110ebb8558769,0xc26be39050600013,0x5f08000030402002,0xe025be1021029249,0x256a2910230ed384,0xd5c721560a0c1a00,0x1357c21a0000dc2,0x1b2801e025ff8400,0x8300b852924a9492,0xa4254e06b09a7819,0x7c72106f6cbd0692,0x48a4a9470e988b3c,0xcae390923828354,0xa54a4b5292d4a491,0x472d64ffd62bf199,0xc64fd7951c58e925,0x4a0953874c356e06,0x471c8417c14d1d24,0xad490495aa811818,0xfc3c9e39081f8283]:=by decide +kernel
theorem a55:Q 880 [0x2495a904a,0xd4ad541ac0b5e196,0x3908638283495a92,0x92b52b4b6f541ac,0xb3e13df0d7f842f,0xd1683492b52092b5,0x502302cb86adc721,0x2bf05069256a4125,0x6aa046058f0d8f8e,0x4256e0a0c0031092,0x97020868113d7406,0x227a911310524925,0x6a491495a92b5154,0x1ac279e196390957,0x82834924ad48256a,0x56aa0d6058709e38,0xe4254e8b41a495a9,0x2092b5502302bf86,0x58e421be0a0d2491,0x99e92b52569deea8,0xf40aee13bf1c84a7,0xd168349256a49529,0x239254a20d6006f0,0x9db8658e4141a56a,0xb524aa4a94a94514,0x954aac4d69d7f8f1,0x65e33375a0d5a92b,0x55b5254a477b99ee,0x92a9558fa347aaf1,0x4e9f1e5168349248,0xa4ad495a8aa1a470,0x9cf8723c72128f05,0x69248cc7495a92b,0x4eef54348e056f09,0xcb8e4250eda3a0d2,0x491495a92b515408,0xc0ace1c8f1c849fc,0x141a4924a9491452,0x54a4a94510d9f81a,0x1c271e1c8f1c8283]:=by decide +kernel
theorem a56:Q 896 [0x1aa,0x2262000907804182,0xd03144410628a324,0x90289e0490032493,0xcc4da028c804120,0x3309a0c200082925,0x4a48254e100786ad,0xc0d6e39087b82834,0x9254a4a9482c0d63,0x9035786c7c21de0a,0xc0000c42001a003,0x402288e804bbc4f,0x5022628140d00002,0x9b8436500037086c,0xaa1f80130fc24a01,0x65205c2949256a4,0x1256aa04606a70a1,0xb8e421ce8b418010,0x31000344080a000,0x6478100c42444c50,0x789d249528254e1d,0x30a1781a7c7210d7,0x6cbd0692492b5233,0x5d24adca86a3c0b8,0xe14271c84b1db2f4,0x1aa5256a56e4a949,0x6896b5658b9de34b,0x8b7f8a83f8f2d97a,0xd519554d62dba81,0xfca19e8b505c0031,0x11d4700d10202800,0xc540f0062122262,0x83c4e0d0027be06a,0x9dfa74e9bb88ea3b,0x7de01dfe67fb86f0,0x280e6a7fe062983a,0x5ce5bb880eff4b3c,0xd0f83309fbc4fbd2,0x492492b4249506b0,0x9f38658998f18283]:=by decide +kernel
theorem a57:Q 912 [0x12,0x495a92292b522a81,0x1800dc363e390883,0x8283491ac26a33f2,0x2b2da8bea2fa2084,0xea04104104104038,0xa04100e28107d041,0x13a000810001,0x1d68013142367e0a,0x2924824927624927,0x4249065000275000,0x204000098802351e,0x8405100001d60006,0x20000eb801450640,0x27500020400047,0x5a0009889e828a00,0x90a4004d3780009,0x8a004c509ea28049,0x12000804408885,0xa804abc00a2b8004,0x4004ca411004d509,0xaa45249240048085,0x6480513d00104932,0x924a5d2402492500,0x6927528026402100,0x1328002620204000,0x4a5a1015400024ce,0x1252e8004434008e,0x788907a00220e27a,0x8104104490422480,0x19209261989b4051]:=by decide +kernel
theorem a58:Q 928 [0x6a,0xa47a90e00d66a337,0x51c0d40d55135198,0x79b9a4f052a8822,0xa8aa114426ee797c,0x51fd545108c88aa8,0x1ad16ab51ff915a2,0xd00004820136f040,0x131404c509ea0500,0x6206a8898c20009,0xb383c9cd1f82d031,0x4441066222926524,0x95a8ba92b52499ba,0x4149245d6926514,0x8b3880c81881aa22,0x63080134f07839a0,0xf05a06288820cc44,0x524a94b254a4b529,0x2555cb5a5eb32fba,0xe137d797da0d2492,0xa5248c4854452c35,0x6e06bf0a3b8e4141,0xaa5254a5925a9490,0xa8a396b4bd5ab751,0xbdd3fd796cbd06ad,0x4924952ab29256a5,0x6d75a49347408295,0xaaa56dd524ca4ad4,0xad45d495a924c5d0,0x20a4922eb49328e2,0x916710000062000e,0x1ba028000c60519d,0x188329256a412b52,0xb5506b02eb87c3c7,0x2145705069249149,0x5a92b515408c008e,0x1c8f1c8499c141a4,0x95a90495aa811800,0xfc356e3908e78283]:=by decide +kernel
theorem a59:Q 944 [0x14,0xb70008377a405016,0x29042a0854511354,0x26a91452492a5254,0xa491890a88a586ad,0xc0e1e15271c82834,0x924a9492490a8a29,0x215144362e390383,0x8547c363e0a0d24a,0x954ac95292d4a485,0x451cb56c5f5e4717,0x1bff56c7dc3f4180,0x9c78086cf4005,0x1bc0041131002a4e,0x547c1044545d09,0xea041028154af0a5,0x380011150f168142,0x8ee2ba7e050283e3,0x6367989a00222a0,0xe01114ff0c820b75,0xea9495296496a524,0x2a28e5ad2f56add4,0xef74ff5e5b2f41a4,0x952a95925a9490a8,0xa396ad8bebca9cea,0x6fead8fb87e83c91,0x527d54aa451451f4,0xd60a2c15582cb079,0x5160502a70eab0a,0x4b800113153dc6c7,0x1681429de2ba7e05,0xa738aa6f83e3055,0x6002262a6ba99e19,0x44c54c7f4320fa0,0xdad2495a9254a48e,0x4a94a9441ac0dee1,0x4bf0f878e4141a56,0xab524aa4a94a9451,0x4954aac4d6a5bf8f,0x17c3f199bad06ad4,0xad492b6a4a949145,0x2552ab175dc06755,0xe2e67e3cbadb4749,0x2495383ebe06e70a,0x5787d7c449e8a0d2,0x495a9254a479fe4a,0x94a934bc1ac0dbe1,0x4a70a478e516834a,0xd4ad55254a549e7e,0xa4fa4aa55626b525,0xfc78a90f8ccd1683]:=by decide +kernel
theorem a60:Q 960 [0xa00c40,0xd5113100050bc1f2,0xe6af8b4503144410,0x6311c524ad49248f,0x8fc95a95a6ab8358,0x1cbc2aee15571ca2,0xd0695a95aaa4a94a,0x93e3d56f4954aac4,0xd6ab3f8f1553f199,0xa2d069540d6aaf8e,0x4eaa3f22b45a2aa2,0x98aeaa82e7c3855,0x141145145228e200,0x6a062889880c2a,0xafaaa9e003ddcd4f,0x82d031988cd11044,0x515510a079edf154,0x755144231145156d,0xa9256a54aa9256a5,0x7249407153ff47b3,0x9a8e95aaa92419a3,0x30cc07a6b21ebe69,0xfe9ae19c4669a639,0x1865f22a9ba2aa20,0xba882034fbc2a7ab,0xaa8a28aa7e114515,0x4dc228c32e8c492b,0x5251256aa046071f,0xcb0a978e4141a00,0x4804027ce080262,0x80884f5028003544,0x4c40606a13df07a3,0x9a6f05a3118a25bf,0x8831833111480002,0x482152013cf08504,0x100013140098a110,0x41480a000a14821,0x5042809e78428208,0x26280131427a832,0x820275e80a0297e,0x1120280b148215,0x2451004d509aa451]:=by decide +kernel
theorem a61:Q 976 [0x2,0x4120920102314900,0x8ad7a00049088244,0x90015af4024900,0x211040544209215,0x242a42a0124928ad,0x3a4928159f4ea082,0x551565d108e21101,0x50e8faa0228a2062,0x8844d88c5b26f5d5,0x4aa5523331d1dbcf,0x4559745ed745cf74,0x5168001240040010,0x4408310652495a90,0x495aa81181cfc32c,0x72158f0506004100,0x40131400427a8148,0x92002000910654,0x4900124020100040,0x1451065001000100,0x4c509ea026281400,0x6a8898800288e6,0xa87e01060b40c511,0x4088000c40d5113,0x100050dc37fe6b3c,0x16818a2208222925,0x6a49248e495a8835,0x81cdc2b0e1963905,0x695aad492a92a52,0xa51452552ab135aa,0xffe3c5978ccdd683]:=by decide +kernel
theorem a62:Q 992 [0x900824066834,0x18400105188a2ae7,0x821147df42b9ee8f,0xc4e089e208699e76,0xe8fc113c546789c8,0x9c35c6f571db7f9d,0x8899aa76dc7ceda2,0xf9d8899a9b7f0d17,0x9a945f9db4cfeba1,0xf13571e769020820,0x820820820a041455,0x45c5f921ff717dc5,0xfe5a6f717d160000,0xd011c4400070d,0xd2b7e1a6f741dc37,0xe611f15b4dea835a,0x2d56adff22b45a28,0x8411015113551011,0x11089b114644500,0x1240040080440831,0x6520020900adb82,0x13140208149256,0xa482495aa811856d,0xc32c723c60a0d001,0x203c610400102912]:=by decide +kernel
theorem a63:Q 1008 [0x162f040,0x28a480402492c3e0,0x2581d2589d5ef092,0x2004aefa012baea2,0x3edd908049020800,0xa587c24804900100,0x4022041883280f1,0x80161700442d4124,0x8202449249249241,0x4082102b0782104,0x9607490577c40424,0x9240049057fd2410,0x49d0820afba01240,0x804105d608495002,0x5440da102af7809,0x204140820800abce,0x81010281408b102c,0x8402090000993410,0x122424002bbe0c01,0x1901900230071c0c,0x101575e404000830,0x464801c01c70304]:=by decide +kernel
theorem a64:Q 1024 [0x925,0x6a4124ad5444de08,0x570d5b8e42bce0a0,0xc15afc02b5bc0810,0x4020820c00ad5e80,0x2b4bc08106106628,0x189248d63fbad4fc,0xbc2eb27d4d23b9d2,0x6c5c7ef5a7f931ac,0x7f53492491495a92,0x455023042786c7c7,0x216970506924dc79,0xac7df5a3f931d4d6,0x3759dd6678b43ac8,0xeb1ffa76f81eac6e,0x159fc100a59dc00,0x565740040acde080,0x5657408208041440,0x8071400201c503,0x1b3f40b208292cce,0x92caea2c8e002104,0x92482492cbe924ea,0x490490a0acaec84b,0x2780920410424880,0x4020820205440b21,0x400038c591c10260,0x4000e30102020a38,0x820c0563f00109d4,0x820804144000807,0x14080410419ea059,0x414800920020008,0x442205637410a81,0x4140820a00e2900,0x71408256b8281640]:=by decide +kernel
theorem a65:Q 1040 [0x49,0x8c8875cbf931ac5,0xf531001004004974,0xd72721ff96abd627,0xa9a5926a3c8475c7,0xf9785d687a984600,0x4010022dfe005b9,0xf18085b1c08b8bc5,0xc3c00b4fe30eff02,0x5a3d1c62e0f1248,0x235907eb7fb5fe63,0x587ea6924924824a,0xd54374e16f70cb1c,0x8f18283492b52092,0x56aa1ba7041b89a7,0xc72161705069246b,0x209d6efe4c6b3fd4,0xd23bdd2f481f5b9f,0x931acef5348eef49,0xa47205d6dfe5adf5,0x9bea69246b203d6d,0x7e4c6b07d4d248d6,0xb6790efcb55eafbd,0x4d24923590deb63f,0x2b5fabde83492492,0x292b524550ebb821,0x9c399e390b5b8283]:=by decide +kernel
theorem a66:Q 1056 [0x1bff0,0x414401021020bb78,0x812eeeb5f869bd10,0x205d1f14205ecf57,0xb102010976f02000,0x2ece008bafa0004c,0xa088026a824540a4,0x1209a0312eae0244,0x5174780c5d3c408,0x104105d608055020,0x40ca5a0629a05d1c,0x180820833400e5cf,0xc0386000035444c4,0x16af008305a062,0x8882045190080cd2,0x65cfc400100aa150,0xa8442a89a1e22a1a,0x675cdc445c370885,0x19d189a2882d37a2,0x88f510a00a488092,0x601800cc08801424]:=by decide +kernel
theorem a67:Q 1072 [0x2e9afbe447f2bbb,0xf2cb69416e135f5f,0x95e5dc672da20080,0x2017bf004042d8e1,0xc5f5f3c011467014,0x67089b17c70cc890,0x46b09af7ed7faede,0x2b2da4dd384d7b7e,0x578f1596d2492492,0x48a4ad491541ac78,0xc32c721767050691,0xac26bd7f2bab8acb,0x69235af4e13e574f,0xe596d23584d79fe5,0x787719cb797975df,0xc00178f008080482,0xefe1021787102041,0xa201041c440819,0x31fa0620045dfc10,0x820080800844d04,0x16600800408109ea]:=by decide +kernel
theorem a68:Q 1088 [0x8a2,0xba1101511355145,0x7f70114553712499,0xd9a1920130cc0466,0x344888c422910110,0x882aaf7eaadfee8f,0x855145597088888c,0xc220446488808a20,0x2a226aa202206288,0x44d88c89256a4125,0x6aa04608970cb1c8,0x5fbc141a0004100b,0x7b820098a0109ea0,0x52400092410a901e,0x3085050004022883,0x292495a9245256a4,0xad45506b1e30cb1c,0x85f9c141a4050000,0xa14821504281e308,0x504100475a004c50,0x9ea0c820c0209201,0x231488a2040885e,0xbd55b5e261544080,0x88c910002412c00,0x86a10d4028922881,0x2217a7556cf8985,0x5102002232401189,0x844223df44020080]:=by decide +kernel
theorem a69:Q 1104 [0x2021a90090021,0xa908802f1c209249,0x35640248bbf0,0x824854924804924a,0x4a924a04ea082082,0x150020cc24021100,0x5db841080d124124,0x2612175f0400000,0x410d000184028104,0x8e2209a40041205,0xa42e9c2010a90092,0x4350110056f842,0x2882152894086354,0x986681056b828045,0x102045bff5572f89,0x8551020022322451,0x20457df55727898,0x55220400445188a2,0x1105d6a8699c2a10,0x45108a4662804045,0x6bc0012420488012,0x2110151135510110,0x3144226a28c88c82,0x480408c522aaaaaa,0x412b95552f9eb9ba,0xe2e170f9da552092]:=by decide +kernel
theorem a70:Q 1120 [0x20,0x868000c201408204,0x71104ca24944a058,0x2c81056ba0a49245,0x20504d9020c49241,0x2552c9242c824914,0x8141348010629220,0x8552250218d4a0c6,0xa04205e0a0124800,0x82a1648209215242,0xa51242a485502494,0x1a4a24594900124,0x10a820b200435088,0x301c21120280a14,0x8215042859083342,0x62802ffc29000310,0x110d401881a440,0x50017ee00010a004,0x8011d68098a00bef,0xa249241242c4930,0xe924832922f9d00,0x8540048000435088,0x2f7c208001d6009,0x10017ff034405001,0x7ae004c03a002400,0x8bffa00400bcf0a4]:=by decide +kernel
theorem a71:Q 1136 [0x14,0x410a944a0930cd21,0x8d4082b5c1402493,0x5e9215249249254,0x2000444c40618270,0x6ac0b88182f4559,0x7104198831800609,0xc000040400d747d4,0x9249215bd702661,0xbcf0c138607c466e,0xe7bc04e0303e0008,0x24522f4400303e,0x200801244f0fb02f,0x8201d1f9024937ae,0x14cc8d7605cc6f6b,0xc04ec07b01f00012,0x9b7f603c0090402,0x15208010d484402b,0x1e10492492494492,0x4020960043504029,0x80034880a0,0x8240086a0100a4]:=by decide +kernel
theorem a72:Q 1152 [0x2010a904804,0x21a90880329c2092,0x4924924924950804,0x8006c4e288000,0x400110917a00004,0x10d0001840281040,0x8e22098202272042,0x12090090480421,0xa820020b05850a2c,0x15d62c28215b7510,0x4a24944a00b25902,0xad7414924520506,0x53020c5245205065,0x2400831288215489,0x40a0c6a431a81083,0xb8280490a924a248,0x5490aa0492803494,0x48b2b04b0a325850,0xaeb12c2820c9f054,0x4928821528941261,0x9a431a81064b8280]:=by decide +kernel
theorem a73:Q 1168 [0x227136e3e0,0x1004e0818473edc2,0x89282218d4863520,0x85581f5f900a2085,0x4a250218d4863502,0xfa70500a20854a2,0x50218d48635020f9,0xf050098470924084,0x9101021028104ad7,0x8820000000004000,0x8c811900001a0490,0xd340031a20140920,0x4719060a2013a140,0x62502431a9018d00,0x82b5c02880000004,0x608e150f1c8f9c83,0x2c7c60fc000008c1,0x1c29fe363f390507,0x183700008000b07e,0x262001203221183f,0x8d124c6a50518d4,0x8460dc6340208208,0x1000160dc4c4002,0x142a42a492068,0x42a1524a0a6a4903,0x5240d00822202802,0x4910c6a031a00441]:=by decide +kernel
theorem a74:Q 1184 [0x290275,0x28085041b1506c50,0x20ad705480492212,0x3e3e00405e092454,0x61159401a4822b28,0x577e201f13124890,0x42a92619a50218d4,0x8401c1400106c70,0x124836208483c112,0x415289411042a431,0xa90c6a441ffe8a01,0x4410a944a0431a90,0xc6a041fee0a036ca,0xb0ae30c06822b285,0x75e1fdedc78926c0,0xc06815044106d98,0x570000aed8456510,0x1104c00124123e3e,0x1100fe7824900713,0xc0026800015613c4,0x144f1041040aabb,0x6c1c4f1b655f6365,0x4187ef82248aaaac,0x7c7e2b22bb6071fa,0xe0cdb6512504431a,0x9042a931a9507e7a,0xa8051042a512810c,0x6a431a8107e38280]:=by decide +kernel
theorem a75:Q 1200 [0x9120a4,0x80b0cf26617e2502,0x81082b828043610,0xcd06926cabee0310,0x4f051d8dd2488cd4,0xcc6c901574174151,0x9a99a22ebc504788,0xa38d92489d4a44a0,0x431a90c6a04207e0,0xa014410a944a0431,0xa90c6a04206e0a01,0x490400510428021,0xa0a91042a512810c,0x6a431a8108178280,0x10057be762251042,0xa912824986690c6a,0x42bce0a01049040,0x28a042880858df26,0x524910b205041b,0x1506c50212670548,0x9241248555249d49,0x2974848ca8821548,0x94124c6a18d40847,0x3c14049027548141,0x6c54931a08441c1,0x5228821528941261,0x9a431a8108138280]:=by decide +kernel
theorem a76:Q 1216 [0x12094410a9,0x44a0431a90c6a042,0xc2e0a01409251281,0x659020ad7414410a,0xa4431a8200a09492,0x2752902820d8a836,0x281095782a451046,0xa512810c6a431a81,0xa2b82805244ea51,0x2810c6a431a81056,0xb8280180d208acb1,0x59b2ac2b88b03c42,0x9e2624922bb6caaa,0x8b09f32bff909771,0xbe6db28821528940,0x8635218d408421c1,0x4049221528940863,0x5218d40841fc1402,0x882154894110c6a4,0x31a81083b8280522,0x18d4a218d4940863,0x52bee106f9da0120,0x2155200201c4f492,0xce10022410aa4cc,0x33a50218d408417c,0x14044821549985f4,0xa0431a81082f8280]:=by decide +kernel
theorem a77:Q 1232 [0xa20854a2502,0x1b1524c6a041d6e0,0xa0000b1bcec29241,0x24904d3404190492,0x413492404189042a,0x510c6a4a0431a810,0x87b8280522099524,0xc334a250218d4084,0x3bc1402400428490,0x4280801202a4431a,0x944a0431a90c6a58,0xbc21cf3b40488235,0x289408635218d408,0x437c14048a042a91,0x2810c6a431a81086,0xf828092218d524c3,0x34a0431a9627086b,0xced00000904a2085,0x4a250218d4863502,0x10c70500a24944a0,0x59640a0a48c37c83,0xaa48a0c6a6dff0c,0x6a00a0a49986f4a4,0x4a088635301eb523,0x1a961f085fb6fe80]:=by decide +kernel
theorem a78:Q 1248 [0x9240,0x404295480713d24,0x59c20024ca492402,0x492500693a93aa04,0xeba8afa082922990,0x4149002115706492,0x4ca926758504931,0xa08453c1526d0423,0x4d95566d9594188a,0x38236c0000613100,0x1a4168c46c4408e,0x2eb44fc41a49204e,0xa902820d8a93439e,0x844dc15249204ea,0x902820d8a931a084,0x4dc1526db0713c0c,0x6822b2806225e08,0x926db60e27ed069a,0x2a3300c449c11b60,0x8000e27a20223e,0x49b6283bb6c1c4f,0x1b0d95db2b283111,0x70449155558a8cd5,0x93606221e0cdb637,0x6c644e44e345e76f,0xb4cea49221528940,0x86c521b14083b5c1,0x402882154894124c,0x6a431a8107638280]:=by decide +kernel
theorem a79:Q 1264 [0xdb606e9b,0x2aacd151980623be,0x8db012200084047,0x5c0936c50155db69,0x959a0d88211c7046,0x9191880062362262,0x3482d030811c5,0xd68df88341841b10,0x24906c564708dbc4,0xc49194020a41984a,0x40405fb7131b104,0x846bc140292442a,0x512810c6a431a810,0x8d3828051042a512,0x810c6a431a8108cf,0x82805220854a2502,0x18d524d0e7a04205,0xe0a0249227640a08,0x362a49b104232e0a,0x912482493aaa4923,0x1e909199204ea902,0x8249b192634108c3,0x82a4da0d8e9959b0,0x2117f04691991292,0x414d24c0845dc19,0x248342a40a08362a,0x498d58fc22dfea92,0x44a40a09a4981062]:=by decide +kernel
theorem a80:Q 1280 [0x126d,0x95562a03cb2fc497,0xdc6f9b6d8ecc3fc4,0xe880d5044c3ba885,0x5205028362a04b2b,0x8495c15229248859,0x267585041a527408,0x491c15224aa41249,0x94923f484968da67,0x5e824da675821237,0x51d20aa20854a25,0x218d4863502122f,0x500a20854a25021,0x8d48635021227050,0xa2085522504933f,0x6e90c6a0420ee0a0,0x249221640a0926c6,0xd29ba04243e0a91,0x24824aa493a9242e,0x90919510c6a51281,0xc6a431a964f0903,0xced0092400480355,0x40389e9247fc2004,0x482154930cd2810c,0x6a0423ee0a014410,0xaa44a0933f6e8635,0x211ef0500a20855,0x2250498d431a8108,0xf782800203460349,0x456500c479c1124]:=by decide +kernel
theorem a81:Q 1296 [0xc4385a3c44d2012,0x90021a820021000,0x10006113106492,0x4cc3fa90282498d8,0x3351e96870963b51,0xea451042a512810c,0x6a431a81095f8280,0x51042a512810c6a9,0x31a81095b8280524,0x431a944a0431a90c,0x6a59fc254f3b4049,0x244c3ba512810c6a,0x431a81086f828092,0x498d902820d8a836,0x29677094ffaa4924,0x520504d3020c5248,0x9d9205041b1506c5,0x2128f054924931b,0x205041b1506c52cd,0xe1287691d4924898,0x77902820d8a83628,0x1093f82a492442c8,0x14106c541b140849,0xfc152249001006a5,0x500e27a492770800,0x301249987f566c34,0x316670937c4c4919]:=by decide +kernel
theorem a82:Q 1312 [0x36db2195021f,0x60425fe0e4120020,0x600463bd0026280,0x4bbc288003103098,0xc2001a40c738c46c,0x4408e38a5ce20980,0x4101801009700201,0x2df0a20004004001,0x66800802b4b880c,0x4b351e55bb1bfc9c,0xca6c5bb19f98d762,0xff1dff136f5f315e,0x91defe955ec67f27,0x329b14e91dded239,0x54ec63f2d6fb5eec,0x4fa4773b62e54bb1,0x7fc9cca6c47b14fa,0xd6c5be623f1bbf3b,0xf4315e0cec104314,0xe0831006eb82c4f8,0x20b12e9d04104104,0x104100e28104038a,0x41373c104105248,0x2490aaa493a91b8e,0x901232041b1c0492,0xd8820da7044920a,0xb11e08213a81041,0x4104104038a0410,0x41c4104dbf041041]:=by decide +kernel
theorem a83:Q 1328 [0x14202150428,0x5908c8fa13140270,0xe148310062311b11,0x3184003481917030,0x811c714dfc413000,0x410c00804f84026,0xbe145b6d90ca811f,0xb021357072082c20,0xd8e00414c8362b67,0x84d3e2604d0d0c87,0x85b1c4898880c16b,0xf1e8800010010004,0x19a010056b710180,0x4186781024906198,0x216af0449b0cc2d1,0xec8380d33a492092,0x42aa924ea499fa40,0x40c8c20d8e00414c,0x8362b5384cbe2604,0xc29c12c28db2bac8,0xb0a084c9c1512480,0x42a40240086a4220,0xadf082d90cb6cab,0x1ffb2a084c3c1c82,0xdb41b1c20998f7d9,0x69f0983b17e34c19]:=by decide +kernel
theorem a84:Q 1344 [0x82,0x651c327f8089a5b6,0x416662a520166570,0x749fbb7ae9608053,0x5758b2a084f9d44,0x16d86c72b8082960,0x5e2b2c1b1cb7f84f,0x7dd1f0261484044e,0x40b20b0982bac585,0x42deea208083638,0x9241b10427ae089,0x201764b0a164b0a1,0x5d7258554109e782,0xb2486106c70020a6,0x41b15bbc278f1302,0x614edb6104cc97e8,0x362b7384efd8cf1a,0x60ca402092085482,0xc8010d421a804edc,0x209202801429042a,0x850b2106684c500,0x9d78520c40188c46,0xc44c61000d20645c,0xc20471c53a7104d,0xb6cb2585cab26f92,0xc2aa084e7c15925b,0x6d8413325fa0d8ad,0xbe1397631c698321,0x4021520b2004,0x649d098a0138f0a4]:=by decide +kernel
theorem a85:Q 1360 [0x6e3cd,0x6db7b2cfcb2ae2b2,0xda49b8f06b0db786,0x57c72194f911d060,0x2004800808000655,0xd94f131004f59570,0x2020808882030406,0x7a0820bac00ca780,0x20800840044c4d02,0x80310400fa08c20,0xd8e181040364120c,0xc778214470449852,0x35136b3500494,0x4cc7fc10066a87e0,0x106092882d1841b1,0xc0414c8362b97850,0xde2604c29d841b1c,0x4d4c8362b93850b,0xe2636d866110034c,0xe82db61b1c209a9d,0x6c571f0a13b1be3,0x6da9148031035221,0xb08000d201690308,0x11c71507c418cd48,0x4044e40a45220a32,0x2e94643d90748501,0x4639d7174a03ced2,0xa694a949528464bd,0x249215206a118f70,0xb878a9ffa635d887]:=by decide +kernel
theorem a86:Q 1376 [0x80,0x402021a804015d7c,0x440c00086a004350,0x4000974f12970240,0x828400910200005,0x104340000a088050,0x2882045d621a1144,0x924c26c30324124,0xc240ba3cd997fc00,0x68100006100a041,0x238882692482693,0xd8cbfcf640997f80,0xc00165fe00410418,0x18010573f060201,0x91249249265dd96f,0x492641d737440811,0xcb3ad1e3065de08,0x1144d0f08a388820,0x400410008024284c,0x5021228003102098,0x9a00657c2d1e2065,0xbc082044d0f10400,0x32cecaf84d33a]:=by decide +kernel
theorem a87:Q 1392 [0x10080021a80,0x4bc788dffc004350,0x80021a804bc388d,0x47c0900800209102,0x1000d90140000,0x4005dfe44e20cc1,0xe800009940201000,0x4350220300000044,0x4040010080021a,0x804dff88dffc4004,0x1001010d40244448,0xc000080119870800,0x12eee252e0010110,0x917a0200200010d4,0x303f04352ede27b,0x44020044245e800,0x4ea002010106680,0x4015d9c406001528,0x40010d40204440c]:=by decide +kernel
theorem a88:Q 1408 [0x10017d71138,0x80a00188c4410d00,0x18402810408e220,0xc6600008006c4e28,0x824924924990f492,0xf9f3b00014008066,0x7c332ecc7c4e2492,0x4924924be3b7ae12,0x485428a9049242a5,0x1249049448b28002,0x100c138031817b,0xf0e8fc880a000004,0x36089c40000410,0xd00018402810408e,0x2208000000800bdb,0x889c880a80082580,0x10d4100a44000990,0x4005e9c44e4429,0x548002002f3e2,0x2722028100002010,0x43404bcb88dffc]:=by decide +kernel
theorem a89:Q 1424 [0x480a0090a,0x410a82142c8419a1,0x3140292e14800006,0x2008001a4435006a,0x6910140523c0c40,0xc40d889880c0d40d,0x20d40c20471c5487,0x104c0000410d0001,0xb5100a0410238882,0x5000c28800020,0x8050208054611040,0x92652495a8ba95aa,0xd49266e810524994,0x5d69265148b38a14,0x54921520924a2492,0x94a48256d401a001,0x4340006d4402810,0x408e220c02010023,0x35e9600201481208,0x2400833082c8010d,0x4028ee104120280b,0x1400833010a16425,0x2d00a378522b5249,0x254aaca495b5d693,0x49268e81052b554a,0xdbaa499495a95a8b,0xa92b52498ba04149,0x245d6926594b5d17,0x5a459c400000800d,0xff889c880a800000,0x80017df11388334e,0x8288901034ce10]:=by decide +kernel
theorem a90:Q 1440 [0x209,0x2400491b81512493,0x4a2453fe09800027,0x5001000419a02628,0x2bf3880c491a926,0x73d248414001ac03,0x36e9253dc2082405,0x16280106602142c,0x84a5a014ef0a4080,0xa00455fa004c4042,0x85908cdfa014e70a,0x4490a9242a8ce7a4,0x90a90aa0a6a49467,0x1d2145537d459091,0xa7f9000c412338f2,0x2a041667d8914d78,0x360191f000c33106,0x60066fc0dac168a0,0x61022ebc54cf106d,0x4364819b70248dc,0xa810599f624531e,0xd9201049042a416,0x40086a10d40297e1,0x4901400a1482150,0x4285908334262805,0x2dc291200049042a,0x41640086a10d4027,0x6e10890140080690,0x42a0850b2106684c,0x5009d78520015280,0x40010d4043502203,0x10a10522014af,0x4900844821520b20,0x435086a014a7082]:=by decide +kernel
theorem a91:Q 1456 [0xc,0x434000201008010,0xd4b00100a4000006,0x4001a2028920922b,0x308241b000010434,0x6d4402810408e,0x22099001042a5801,0xd4100a4000c0434,0x2080082152c00,0x86a080520000000d,0x1000691014251e7a,0x4944924920904120,0x80a0086841640086,0xa015270820800115,0x8e82004340428590,0x233ae80547c2880,0x649c0000d2216,0x8019d70344050151,0x7491a92490010c12,0x4a87a12080412454,0x49041669448a83c1,0x104340006d4,0x4028a04102388826]:=by decide +kernel
theorem a92:Q 1472 [0x854944924,0x28ad0ba402494a52,0x412b6a4924924924,0x92aa849a0f4924d0,0x3a4ab3fe924b0000,0x40041011249242a4,0x921524933ee92acf,0x3a540000c60989a1,0x99f00328e2067dc0,0x457f710410408810,0x22199764fc60a810,0x228aa6e114711209,0x31020989a0066,0x3c33de20679c0820,0x4553710662090410,0x4920104088911ca4,0x340c21b0800d1,0xa402818408e22522,0x641042a412004352,0x10d402a5e1040000,0x410d0001b5100a04,0x102388826428acef,0xa494490a94490a94,0xa5260bd0352b6a00,0x2011820492492,0x4924950904124120,0x435086a017ef082]:=by decide +kernel
theorem a93:R 1488 14 (p [0x340821a0003,0x800da8805575104,0x1249a6966922a339,0xa1ba22339a69a69b,0x2410490490590084,0x35086a0158708248,0xa0050a410a82142,0xc80833420cd00abf,0x8522002092c0010d,0x4100a448210d4824,0x82c80421a843500a,0xbb841240500401a4,0x10a82142c8083342,0xcd00ab385224924,0x92495a9254200000,0x1a2000d22028092,0x4924924944800062,0x8001a443500620,0x6910140555c01881,0x881b11310181a81a,0x41a818408e38aa9e,0x209b100034d6b3c0,0x921a05000da89681,0x40821a11c4410000,0x400450464405])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (A (s a24) (s a25))) (A (s a26) (A (s a27) (s a28)))) (A (A (s a29) (A (s a30) (s a31))) (A (s a32) (A (s a33) (s a34))))) (A (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))) (A (A (s a41) (A (s a42) (s a43))) (A (s a44) (A (s a45) (s a46))))))) (A (A (A (A (A (s a47) (s a48)) (A (s a49) (A (s a50) (s a51)))) (A (A (s a52) (A (s a53) (s a54))) (A (s a55) (A (s a56) (s a57))))) (A (A (A (s a58) (A (s a59) (s a60))) (A (s a61) (A (s a62) (s a63)))) (A (A (s a64) (A (s a65) (s a66))) (A (s a67) (A (s a68) (s a69)))))) (A (A (A (A (s a70) (A (s a71) (s a72))) (A (s a73) (A (s a74) (s a75)))) (A (A (s a76) (A (s a77) (s a78))) (A (s a79) (A (s a80) (s a81))))) (A (A (A (s a82) (A (s a83) (s a84))) (A (s a85) (A (s a86) (s a87)))) (A (A (s a88) (A (s a89) (s a90))) (A (s a91) (A (s a92) (s a93))))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=h7 B p10u2d3 p10u2d4 1502 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d3 i n:=d1 Cp10u2d4.safe ok
theorem a0:Q 0 [0x47c0,0x340001a120280142,0x9042a416420cd040,0x8e149920269b2a,0x8becaa8f2249ca8,0x20ea854c1342460d,0xe09001f924e86ed8,0x41810fd36c083ec4,0x9231b20c6e540b79,0x20c07fe84800dc90,0x493a1bb601e03df6,0xc4e575cad38503be,0xf57575db1395972b,0x4e140e761aba817e,0x57e272b2e569c28,0x1be06bab89019c05,0xf009f137b7922924,0xab2ab6ab6daaab95,0x495b42551033f2a9,0x2b684714ae55256d,0x890047e24005e49,0x2492aabaa526555c,0x9124aa8819e8c56a,0xcadd32b891937c24,0x3e49395d2aaaa8,0xd596ca64934d2cd2,0xc365b29843843540,0xcf96e661b6b0e4d3,0x4d2c349015e69887,0x1795d2aaa3d2ca0,0x63e942b26572a152,0x4955102fd1835cad,0xba65713326f84c00,0x5c9255d2edb6072b,0xae19ab2e5547b624,0x9540b7c40af571c6,0xe19da0e565c03565,0xcae04770810f8060,0x8ee1003f020ab2aa,0x90002410a0014e82,0x142c80340803401a,0x90a000070a4480,0x2410a900047808,0x52490326f0048500,0x204813e24249205,0x28025c000122421,0x9028c1bc5da7c0a0,0x500478149c9bc9c1,0xbc0009121c9bc087,0xe804890874901fc,0x4f43a4e0de4e0de9,0x2410a90003b85,0x900681006800800a,0x44806f00405144ac,0x85d2249f18245249,0x19c90482c026024,0x8ec1004041240266,0x4c926d64c0592900,0x9042a4000be00,0x5e10a492000ae00,0x1214000109932490,0x2814009e00000472,0x44843205001f8b90,0xb8140a003700bc02,0x727c64aac0000f82,0x4484017003c3a000,0xe48908749c9936b]:=by decide +kernel
theorem a1:Q 16 [0x4,0xaac20780ff824824,0x926364930907dc92,0x49c9bc92490d9248,0x3de4922124920926,0x64c9101e72492706,0xf2492706f4b01345,0x95a9124e54147085,0x542a6099551c8268,0x48c1bc1201e7249d,0xdd807a1b8200008,0x42a4004c04283be,0xd40101b7400081,0xa700c38908b58013,0xd0060100100854,0x82c84071d0402102,0x2010a90013010a,0x4800406fd0089824,0x2812900004100003,0xae901a802036e800,0x1033e017f1214090,0x77f6242448a0ebaa,0x4839f89891229248,0x35eae262448a4920,0xcbe249bdbd614924,0x17725122924c2492,0x45a050001a8826a2,0x90281402c0a19068,0xac3541cf16800413,0x51480482de202c3b,0x4d65031c5b35554,0x60000d00e3806fc4,0x101b70000582c02c,0x2c906bc06451a80,0x580588202418f003,0x2416710862124a06,0x9c910033e8924a0d,0xa44928364920cb92,0x4937b78269260249,0x63c124400824824,0x901fc1248ec12492,0x4764c34927b64a06,0x1c01017f4492506d,0x22490992482ee492,0x90582416f109241,0x6704010104900924,0x9b593212559b656f,0x57555da68acaaa20,0x9fabb6d95057d5c4,0xc04bf124924aaaea,0xaab6c964926c0abe,0x96696492692e95f6,0x9bcd2c936053f4d,0x2c249d310e2baeaa,0x828f2b0e5b25924d,0xb4b34b0d96c9610e,0x10d59413f04de5b0,0xd961b6c9b69a5869,0x2093ed310e02f2b2,0xe974b249041248dc,0x92025f0924416604,0x9c4120804c992492,0x4a5809a2cad4826a,0xbca81eea854c5651,0x32aa3904d2260097,0x378013f276bd0d]:=by decide +kernel
theorem a2:Q 32 [0x4aac2b7,0x40242af0492498d,0x924924854e492484,0xc924955c2429f049,0x24852e4930124924,0x82409f24926d6492,0x147a40009042a400,0x4ee10a1640080340,0x421a83a00520014,0x3a02806800435065,0x2012085482c8419a,0x800a40900100008,0x308009fc2142c80,0x843506400a40000,0x100027f000d00068,0x812fa00203441d00,0x2900090012028928,0x944290b24805004,0xee00148140c24a00,0x1481426f61818494,0x267095c0140a0610,0x5817028f29148a,0x4e2ae123882dda5d,0xb64b0a36c96142ba,0xed92c2ab89011f92,0xb24849208248133c,0x1ac8a81059209a51,0x7a4906c0000d03,0x3030803000097e50,0x95c1a06d60645068,0x181841250030477,0xc1b240009042801,0x27842a4164008034,0x21a83a1001489000,0x482152002470850,0x23f44920090a000,0x427a83a107492649,0x412408de4902702,0x2f820b3042e20820,0x81c48664e612410,0x364902271049821,0x71041003ff048613,0x3480b90d08be684d,0xeae11393b68490c9,0x2420f276d09087c9,0xc4920fb924e4df09,0x27124e21aa492492,0x1b9157249a6085e6,0x21c36421c21c2192,0x107c80b21c0590e4,0xd34c4386920f7cd0,0x8789c432547887a5]:=by decide +kernel
theorem a3:Q 48 [0x90000,0x4009ae10a8215200,0x4cf4492008263a0e,0x8024280410749252,0x12fc1241225b828a,0x2506d224912bd124,0x84c98a9249129c40,0x491d824920104904,0x91d924936b0491d9,0x32d6900004004c21,0x5042a40093e89240,0x4125d07401041d,0xa01041d249124904,0x101b246c49048f04,0x9220b2484c121904,0x1048608243924924,0x8021188006208908,0x644203c716360011,0xfcd11dc124864510,0x8844221047607604,0x20890876421d8726,0x8ec11dc362ae490,0x46f26601c119f08b,0xf21b04578227888e,0x21fc3490992ab821,0xbc6e37206ae4cc03,0x816fe9812790802e,0x7e82179215f921,0x4b924c2213c38c38,0x883e20b881e03101,0xf1843ff0fdc3ef0f,0x9c3dfc43d70f3c3c,0x7a5c6e18434f1d8e,0xc07080e10efc763b,0x480002005010a100,0x1dba249000240908,0x820e924a4000024,0x10a9001d7a085085,0x249004850002083a,0x4812141d24948000,0x4821400e9c21504,0x2801cf8429248000,0x90a13d41d0048509,0xea0e9248140a0397,0x71e0122421902,0x80e1c5d81c06fe1b,0xb86de050280d9c50,0xd7c90992ab000244,0x843570d3c3b3d0e8,0xf93244842fff43,0xa4fa4dad20d1c33f,0x4904866e0a28941,0xb4892432f4492132,0x62a4924327241218,0xf8248ec124120824,0x8248ec9249b58248,0xec996b480002410a,0x4c2150428018ba,0x2490041da00061e2,0x7a83a002441da083,0xa4930492080491b8,0xd92060e09244166,0x188240bfe090c12,0x18205ee492492100,0x40214014042801,0x77a249002e70205b,0xe800003920090841,0xd249255616b82167,0x8248249263649249,0x2163924921324925,0x5649215f92482492,0x4904924e4c92428f]:=by decide +kernel
theorem a4:Q 64 [0x400002005,0x4001a5d124890a00,0x84a0e80820e9248,0x900020001d7c024,0x757024200a100343,0xa24900024081e3a0,0xc80820c92481d3c0,0x140a0003a3922622,0xd000e7e091cdc40f,0x1c72f1c9c46c0a06,0x8f1b9c67f02931b2,0x450700387244a586,0x652c3201fe38e4d2,0xc9ccdc20001c7c04,0x808d8028033ba249,0xe2e2428090a00,0xe1f0941d083a492,0x40008000707009,0x1bfc090808500500,0x66f4492207fe800d,0x9c04190832492854,0x2a15242a42a51215,0xa85146f742a1436,0x1342c14d4924a08a,0xe921450d7d2160a8,0x58852490000001bb,0xc2000dce0002af92,0x480001b7c40fdd00,0x1b5c213d432649,0x283a49206cf03638,0x1afc0000d6e3578d,0x4e48834f8f40d2e0,0x68f1a1c67f033b81,0x9bc914dc913fc000,0x66724411fc44f0fb,0xc7a00cbe32b8c9e4,0x89e8b59248a1e326,0x4fe4c9f49b58191,0xc00063f031b8140a,0x317deae488680009,0xbe04cf028146278d,0x9221a22387ce0075,0xe039f0281461f185,0xc910404bc0a017ea,0x2e484c90d8145249,0xc47c60f181c5ff17,0xdc5ef179c5df558b,0xaeab173c5c716fc5,0xb716bc4f7139c5a7,0x167c59712bc49f12,0x3c47710fc3df0edc,0x58f161c57f15dc56,0xf0cbc3170c1c2ef1,0x4dc56755805fa8bf,0x8c2c70a9f11f0120,0x200013d410a9002,0xaf924898a0104192,0x4924557153c12602,0x454714fc12492636,0x49249229b9249382,0x39301229792487ae,0x4924c048a4e49249,0x24e4c927d24926d6,0x48255628f8228b82,0x48241248a1e0927d,0x2492450724924913,0xfc9249c11c9243cf,0x2492492492726492,0x4dad200001208548,0x214214013dd12480,0x2428040013bc9024,0x283a107492520000,0x8214215042a4009c,0xe8924024090a0e80,0x48500820e924a40,0x12085480137d04,0x2842924800485000,0x2083a4812141d249]:=by decide +kernel
theorem a5:Q 80 [0x9,0x48214021fd20,0x85002610a4920083,0xb400083a00107684,0xf507492401400816,0x90428000d9e89240,0x43b80086f0010cf,0x9419121402083a4,0x92010be000085700,0x9213c0908028000f,0x7e020c80854801b1,0xd0aaeab104274020,0x833edad200008214,0x21421421520060f4,0x1355800097e04850,0x74000108e4812141,0xd01041df6d605028,0x403803db8f5e242,0x1902820fc520dc0a,0x5035f8c8e303814,0x54f098a3eab00020,0xbc827121117c4070,0xe801cb868e2421d9,0xe87404fc985afe85,0x6f6b405405000240,0x90a0ca4000120854,0x8017fd020898a010,0x419041480002410a,0x9042842802fbadb1,0xd560090a0100081f,0x24090a0e841dc63e,0xd6004d0140205c00,0x38f2408407a0ca4,0x500807000121482,0x15042802f7a09aac,0x98a0033f1314106,0x7db5a40001208548,0x18fd04284292480,0x2428001041d24090,0xa0e924803ffa0280,0x3fb80041fbd06520,0x2800285208548018,0xdc21410401314004,0x27a83208207e71f7,0xc7d70281f3c001c7,0xc1f1c5a023fa0502,0x8f7eab03db800113,0x11e3c777168140e8,0xe2ec1e05028384f8,0x2ab00113111bc41f,0xc822621907d06d6,0x90f5e0880a28941b,0x489245cf44921326,0x2a49255648049105,0xc1249008248248ec,0x9249b58248ec916b,0x2680a00f4e0000,0xf3e20f2e8329014,0x820ede9042a4,0xb8e826ab1040f4,0x20833edac236491,0xf1f0284406c920b,0x7e026ab105980626,0x117c48208243041e,0x1c2cf0abc91dfc02,0xc0a21004206308ee,0xe081dbc0c40034f9,0xa2db814fc5170c8a,0x89080c4070e8,0x10822421d908761c,0x9823b06d600a00ec,0xe0000008e48080a0,0x50808548016bd02,0x88233a010419041]:=by decide +kernel
theorem a6:Q 96 [0x1340500d000068,0xc043506520280008,0x2147e9042a416421,0x1be820108944026a,0xb259f147881243c1,0xff05fc92412644e4,0x4d20410404523c00,0x947e8943e50393cf,0x95f898450220041,0x235c104080104004,0x11d8208ec10411d8,0x321041d23ca37489,0x204552412482491,0xd928926364a0d924,0x93be8926f6f0482c,0x9020251009269689,0x363251271c72602c,0x927b692492492483,0x690a906d241b4854,0x1248949215242a49,0x129424928bca2700,0x4287c12492636492,0x4924eb9248241601,0x250bc249233c9004,0x249240241269248e,0xc9249c9930164920,0x945078281d524120,0x92450f0493e924a0,0xda409273c9249bdb,0xc9249231d108a249,0x2192492722f249ff,0x27dc00493df09e70,0x49249277c9249249,0xd704939e48241601,0x309248bf24004938,0xf092490099e924e3,0xae4920b2491d9301,0x64937e482414890d,0x93a120925224364e,0x8490c904929121b2,0x712023f24909a243,0x64924824164937b7,0x9283611249388f93,0x6e4d7824d3933e49,0x32e0931e4930e292,0xfeab2497725bc967,0x257c124924927249,0x1f249255c9219249,0xc90722dc9248972,0x48872491494f251c,0x9219249248a6e48a,0x49f920fb920bb924,0x926e1b6d920b0d92,0x4324869125e4800a,0x28941b48214941b0,0x4924e8926f6f2400,0x491d824800824804,0x824d0491d8207648,0x21d24927b6900004,0x4c215042a40123,0xe89240004245d074,0x83b402083a49215,0x64c9a020921e0924,0x909924aac9249070,0x493b5fc24864921b,0x264d0126424907bc,0x9241672492412476,0x49388649384be241,0x23fc144123dd123b,0xc145d6091ce891be,0x91ae88249246792,0x4639245f90c8b744,0x9c25c90593630d82,0x3b04760823b04860,0x82c10411dc208ec1,0x1d8208ec121823b4,0x88af229c90014512,0x836904292889f049,0x12e8926f6f249009,0x23b0402410490088,0xf241268248ec11dd,0x39208749249b5a40,0x12085002610a90,0x443a2490041da00,0x9ea0e801041d249]:=by decide +kernel
theorem a7:Q 112 [0x924964d34b34b,0xd92c964546721b2,0xc36593451e928203,0x9a621c05e574aaa8,0xf4ba58248049d6bc,0x855f8815020b328c,0x48243205ff06d92c,0x4d1656a44aca828,0xe10aa854c132aa39,0x4d09183782405ee,0x483a1bb00f4376d8,0x2585db156fa2585c,0xa955e4e8acba2b4a,0xc2c8b0b952405de4,0xa892148140068020,0x8681452051483456,0x1805817156e29000,0x821a0502086ca063,0x81490b9c4058761b,0x80600341a0010434,0x34d0683402c62ab,0xc014500b00b92801,0x81040485be2098aa,0x724124805008a28b,0xd13ff13047ffa8a2,0x2769241344dbde0e,0x92f100209204008,0x3e82089da454394f,0xe0400a28a9f454ba,0x451384c26507a559,0x3ee4df935ea26130,0x9855aaca8f020049,0xf235c122bc08010,0x40f4207f41061f1d,0x7f4101bf27ecf6d7,0x13b5a4b6c744d3de,0xe012408010718f0,0x4116b25124804825,0x14543805209a267e,0xf0708914f11f5144,0x5ad229fc000a2894,0x1b4821494ab04932,0xe89242649201248f,0x704900104900a772,0x41268248ec118eb9,0x208749249b580134,0x500a6f000004299,0xd065200048215200,0x98f4082211de8041,0x641040297d00000,0x83290140002291d2,0x85480c27c214104,0x11d680084f50641,0x528040a20da5204,0xd4249775152202e0,0x988e710404c10770,0x183b92190d2514ae,0x480527a2840504d1,0x2df783847d45113b]:=by decide +kernel
theorem a8:Q 128 [0xa942aa525,0x4a4944a942a150aa,0x90d84d0aa9b586a9,0x949a924949524953,0x29485504a5532492,0xc8aed2c374b24915,0x94665a3cd2c361b4,0xc9866a3d0187621c,0x5e995974ba54800,0x1208500b27085410,0xa16400803401a043,0x507461006800e5c2,0x9002cfd014034006,0x810d419480a0201a,0x410a82142c8419ac,0x262800e3c2902400,0x4000200c02cbc214,0x42859006810d419,0x184a5a003870a400,0xb370800597800,0x36068003442bdd00,0xff03441d027a80,0xdfc290009014009,0x144198056f8885a,0x82142c921a200377,0x80b2702902963f7a,0xb80061066052052c,0x5d860018419960e5,0x7780282c3c5035c0,0x2c0b8147948b4503,0xcc42afc32490fe1,0xd386de20d8661001,0x7f81840180850,0x3682c842b9d0083,0x2006ce1489215242,0xa494492145035d21,0x5216d505d5249285,0x7fa42a82a150a286,0xbea2cb6d92c28db2,0x5850aeb892b5f2bb,0x2a9615524073e4ac,0x921248248583c1a8,0x90aff915020b24b2,0x694401e915994624,0xd5e0d8006819800,0x61006015ee332bbc,0x1a015ce06d606450,0x305959e00725003,0x30cd470023b8434,0xf106c90002410a01,0x5be10a82142c8010,0x684350746100680,0xc3c290520506800,0x821a05148345618,0xa40a01605c56b8a4,0x2086ca5678140c,0x21a052407f10161d,0x86e01aaacc153555,0x7611596223357654,0x454ac7ca93030724,0x124e0ae95501556d]:=by decide +kernel
theorem a9:Q 144 [0x68340020868069a,0x1b5005141a0d00,0xb06c941a04100308,0x8264802ebc006848,0x215200268214214b,0x9f40010b87400445,0x7841d804850a4021,0x1240500baf0217,0x4e904281853a410a,0x5cba02171e88a708,0x3304c5045200174e,0x35000048010b87,0x40041d0420ec0242,0x8520142a150a9215,0x24a242a150a85428,0xac342a1436db42c1,0x4d4924a10d249415,0x2227d4150b092e7c,0xb972704891413a24,0x48a0905e262448a4,0x9244b924dede8984,0x90f2569448a4ab12,0x40005c7800160d82,0x170e0000b03500b2,0x416032280582e080,0x11d8801708600708,0x63580a40009042a4,0x16fe10a16400803,0x40008034086a0e80,0x4478522400090428,0x13085482c8010b6,0xf58086a0e8010084,0x2680a01a3010d4,0x194804821520b210,0xb774020108900020,0x48010b6f58086a,0xe8010084db04b0a,0x36896142a0bca96c,0xfb2b7b7ac2abb131,0x2c29208872544900,0xd05bb800410b6f0,0x160d000c0b01917,0xec00e4a0160160b,0x820047620992c20d,0x1656a44aca96ceb2,0xb7b7854c1951dcc2,0xd002400fe09076c,0x3d0dd806aaaae49,0x5b55d34495a55d11,0x19e55256d24075f8,0x944ec15d5554aaad,0x958aeb25924b22b,0x8b5fd2cd2c924d25,0xd2cd2becb47926c2,0x96afa124e21cd32a,0x5a7dac3575b74ba5]:=by decide +kernel
theorem a10:Q 160 [0xd,0x68341a0160bd792,0x8198068340104365,0xda8028a041023,0x8882600006834d34,0xbc0821a01a681b50,0x53408201a805c96,0xc0a6a4c1844130,0x341a000681043403,0x4166938371a68f9a,0x2e0d928341a68058,0xc6538028a040573c,0x6921ff882600d0f,0x1a0e06a0cff821,0x9ee000580582c932,0x7c00d82c02c0d402,0xe0809233c4218270,0x9724060360bc5fe1,0x20cef06800010433,0x9c00583490599be6,0x6b83610c1a000582,0xc9325c0b45020809,0x231c400b84ed7199,0xfb1395d72b2e331c,0xcbf32dd532bf6d71,0x94e4993e4992f8dd,0x4c07d4b2f9c9cacb,0x9597191e64398fea,0xe248bf0fdc3efc4e,0x12e498ee492acaaa,0xb8e398df8e3eba98,0xce62fe262bea3331,0x3cc4719987fa82c1,0x6332d1f519986e61,0x78cf521916e1f387,0xbfa984e60f90c163,0x32eff1305f1c78d8,0x341a0000490d00d0,0x6834166078364a0d,0xc6ea603816902,0x4811c64131a0d068,0xa40a00104340a0d0,0x6834165ff8371a5f,0xb97de0d0681402c0,0xb8be7148104340a4,0x878e202c330dc339,0x24964d34b34b0d92,0x4546721b2c36561c,0x9a4365040734c438,0xbcae95551800d06,0x800410d00d068068,0x1b50051402c02e4a,0x60410d94184413,0x49249a62f7e621c3,0x648438490e40590e,0x2c86db934d310e1,0xa08ee40590f03886,0xa8c0001a0bd705e,0x7882178e0000b068,0xb241603228d402,0xc02c410023b00304,0x76202c8701924936,0xd2cd2c3649159466,0x5dfc86cb0d963726,0xda6961a080f69887,0x16aa8e5db6072ba,0xe19ab2e5547b6249,0x540b7c40afc6ab8e,0x370ced072b2e01ab,0x2e57023b84bb7c03,0x4770877f8105551,0xcbb6096146c4e8ac,0xba2b4ac2c8b0b95d,0x6458524076e4a892]:=by decide +kernel
theorem a11:Q 176 [0x2,0x6b25925934d2c366,0xb258138ab54df79a,0xc36561c9a6961ba1,0x21e22fcc10bc06df,0x4d2aaa3cacd64b24,0xb269a69649486139,0x2ab29c4e70fcd74a,0x33c3392c9a15ffa5,0x92e929222bcc439a,0x6955caaaacd15385,0xd5caaaa924c565ca,0x820fb454e0f57130,0x44f26124aba5572a,0xaa8d554117555255,0x4466aa38aaab381e,0xf574466a9bfe89be,0xea92aa2fb551c553,0x7bcde7377d119aa5,0x57a2a92483888e21,0xfaa4ed7e4aac9083,0xc906bc925104fdf6,0x9ba38a2fb451c71,0x44dd78dc6c1a0520,0x5000821a05001a31,0xa21b2818e0d02805,0x817020e290208681,0x4910dc4058661b86,0x615932b950a924aa,0x8817f06a8c1ae56d,0xd32b899937c26085,0xe492ae9555546ae9,0x5557034d000821a0,0x36a00b48341a69,0xb9e3516392c19814,0xd95810400c220981,0xa0d0682cdc706e34,0xdbf36dc1b0d94daf,0x6834d00d020357e,0x1a0d001a1e3199e0,0xa28104047f884e2,0x980069a0410d068,0xd0681b50051408,0x2000b00b92801c94,0x1a0c220981a0d00b,0x5bbe51819c36536,0x9c1a01a0d340821b,0x29aae00340da8028,0xa0b8f12512508e22,0x9800065cfc13c10,0xd4f000341c0d402c,0x9319c06450002c1b,0x40091ee202f3e11,0xce0070860d808367,0xc1a0d05bbe365c0c,0xe1b1f29b0e0bd700,0x1973f04f04351c0,0x6317c0b4502081,0x123bc41349249867,0xe964922bae262bc,0xd2c361b6c8aed2c3,0x74061d88e780bd32,0xb2e966a0666bf9ae,0xe0d068198198ecd6,0xf03383394d670330,0xd5f000c33860cc0,0x6d60b450308117,0x5e220f8836924964,0xd21b2c922a3390dd,0x61b2b0e4d34b0dd2,0xc34101cc5efc2f1f,0x10e02f4aaa8f4aaa,0x8cd34d34d57353cd,0x47946669a67b99ce,0x657987e69b2b6197,0xe5b7ca0394d235c,0x407019a7e69bcaa3]:=by decide +kernel
theorem a12:Q 192 [0xd00d03010d4,0x1900008042848002,0x8042000d068068,0x100341a001b50051,0x41a0d07278364a0d,0x208681418440587,0x61b80600341a0010,0x4340006d40145068,0x346a0172506814d4,0x9810400c220986d8,0x418e77d30d762f9c,0x624900d9b6274565,0xd1594636418e6fd0,0x9023f9209274376c,0x31a8d40006a2639,0x9e6a06a3500b00b9,0x28cce471ac19e14e,0x5f618125131caf04,0x219a23b8249824a2,0xd56db4000d068340,0x821a000683456181,0xb500514082014d00,0xb00b92801c940a6a,0x4c184413000d0680,0x410d00d068006d4,0x14500b06c941a04,0x10d00c2209800000,0xb06c10e4f000058,0x1a8058adb2416032,0x2800160d82004762,0x74170860070861d,0xd734780800d06800,0x410d00d068006058,0x28a0d06e1d83408,0x20047621a2692493,0x6d2c374b24915946,0x6723cd2c36d8dc36,0xd936d2c374061d88,0x7017a655472e974b,0x2bcc006834002086,0x8069a71f8340036a,0xa28341a0d059c6,0xe0d02080184410dc,0x2490412409c83190,0x864810592026080d,0xfcd2621886e90190,0x2724b22b26944071,0xe696092410491502,0xb0482690e2f1359,0x24964d288339a582,0x4bd5e4814620922a,0x41609046f83692c,0x964964d147a592c9,0x22a3390d961b6c9a,0x6961ba0203988701,0x7a695551e574b29b,0x5fa5069a0d068058,0x71e4a0660d06800,0x410d000098c6ff80,0x28a0410022338826]:=by decide +kernel
theorem a13:Q 208 [0x1d8e4e091228,0xcac48914120b2744,0x8914924927249bdb,0xd130921e4ad28914,0x9562492000482152,0xebf0850b200080,0x3400401a04350740,0xa4db04b0a36ca9d,0x6fb2b7b7ac2e54ea,0xfd95896142a0b896,0x149048f92a2492c2,0xd1656a44aca9d6e,0xb2b7b7854e106547,0x7041a004801fc120,0xed807a1bb00c0141,0xa000208681403456,0x1802802e3abc0145,0x6a2086ca063814,0x821a05249171016,0x1d86e01ab324adaa,0xe995495b62233d92,0x56d571204dfc4a27,0x60aeaaaa555684ac,0x57592c924d8ea7d2,0xcd2c924d85974afb,0x391e49b1d3fa59a1,0x24e21cd32a74bdac,0x3575b74ba5148141,0xa0002086814520d1,0x5860502805817028,0xe29028a0018d10d9,0x4e3f028104340a48,0x9ae202c3b0dc03db,0x4b0a36c49d1fb2a,0x743ecaa5850aeb12,0xc29204cf254490a4,0xa0d000104340a29,0x68ac30281402c0b,0x8e8f14800610d94e,0x37028104340a480f,0xe202c3b0dc031481,0x41a0002086814520,0xd158605028058171,0xd0e29028a0012510,0xd940c7028104340a,0x4898e202c3b0dc03,0x555822b7abccae55,0x5255c8bed508e315,0x972bae11539fe657,0x13048f26124924ab,0xa50ae95501556d4b,0x134595a9124e541,0x47085542a62b288a,0xe5547209a12306f0,0x48121c927437601e,0x86e000340821a053,0x41a0d1586001b500,0x5141a0d00b00b928,0x1c36536bc0a6a4c,0x821a0506113d0ec,0x3700c1a0d0683402,0xc1b2506800010434,0x6d40145020811,0xc441300004021400,0x12000001601b0001,0x210760101680a01]:=by decide +kernel
theorem a14:Q 224 [0x15,0x5554ad2ae54fbf57,0x28acaae54fb7888c,0xf6569240b1e4a549,0xc02555d76db64b0b,0xb6db2585ca986f89,0x3ebf654b4fcae276,0x54b57d95a55c4816,0x1c959248548542a1,0x50a92512150a8542,0xa49437bd214561a1,0x50b6b0d0b0d42a15,0xa85b50b0ac742a1,0x4515fd45963e9f6c,0x4e54f9fcad3853e5,0xcf8f54f87db13953,0xa7f2b4e14f7f3ddd,0x5395cde730bf127b,0x7e54f67cae2494f1,0x87c577c49e1e48a4,0x92a829eadaadb68a,0x7af8a28a28b68a7a,0xb8a28a28b68a73f9,0xbbe28a7a78b69e8e,0x2958e286c947185c,0x56f1421f1415fb4f,0x3f24924f3724f2f5,0x7127939e3e492492,0x4dedeae24f172493,0x9c92492493c3d5c,0x49e0e49229b924de,0xde4924924924e23e,0x77f938948914ef72,0x7129122924983e4e,0x25224524924df138,0x92493f249bdbc924,0x9249148a41a00024,0x86814520da636291,0x4805805e34eef3b7,0xc5200104365303c0,0xa0490d029203fc80,0xb01b86e019b93db0,0x896a42db6c49ddfb,0x2b025a90aeaa44b5,0x2112055f8492493a,0x1ab5290340340004,0x8773c34034034034,0x1676f886ca00101b,0xd94c07004876bc0,0x49306a69db609614,0x6d12c28575896149,0xd159725695855712,0x4f7254492400090,0x4280767842a41640,0x10068000d021a83,0xa02004ef0a4db04b,0xa09d15972569585,0xaebb6896142bac4,0xb0a48139c9512400,0x34000410d028068a,0xc3005036a00a2834,0x104365031c0a041,0xd02830880b0ec37,0xd200009042a400,0x4d0568429d8e8000,0x1a21c9e800892f08,0x3b009ea148052000,0x400012004393d001,0x210760101685201]:=by decide +kernel
theorem a15:Q 240 [0x6,0xd825851b44b0a15d,0x62585274565c95a5,0x6155c4d3817def07,0x5125b216f89d9542,0xbf656f6f585caa14,0xfb6427f6096142ba,0xe896142ba972f159,0x52c2aa4cf817bef0,0x7512484bec122450,0x4e89122824c67274,0x4891492499724909,0xa26124bbe4ad2891,0x49d125b211fb6caa,0x10fb2b7b7ac2e550,0x7fdb60961444b0a1,0x5317e258504131e0,0xa892574495b440ae,0x495b4238ab95c92b,0x692063fc4e2544ad,0xa95a52b6aa95b521,0xa800098540be6a00,0x24a20d66a33315c,0x1250ae3e7e084bb,0x8249822b6a07ec39,0x28b55b6dd9077db6,0x2506fd95419f6d12,0xc2854e4b0a15d725,0x85040c6e0ac92566,0x569992569572a82f,0xc4466aaa95a55caa,0xae48179c94a9380,0x4aab6ec827edb128,0x23ecaa07fb2baed9,0x37db13b2a817eca,0xd395403f64b0b953,0x13f2585261c0bbe7,0x9bac92c813ed8940,0x7f2a80be5500fdb1,0x3953a9f2b4e14fdf,0x3f5d5399ce07311f,0x13952d7f2b4e14f9,0x73e3d5c492fe3178,0xbaf893cbc9149255,0x55d5b55b6d55588,0x456f57cb00aeb111,0x9855137df6d153d5,0xd5cae259e0b7f8a3,0xc089c1d7249574a1,0x5d2aa02aada35006,0xa00d45330a807dea,0xe00125106b351998,0x7e00928571f0f042,0x57cd16dc1e3e77bc,0x12516ab6dbb200fb,0x6270575d15a56170,0x8b0b944b0b9537fe,0x2585040b5e0a8925,0x624ad2ae54fff9b2,0xb4c446792569572a,0x7fb9205a7252a4e0,0x12aaebb6c12c28db,0x127f7eca9d2fb2ba,0xed89d95976569ca9,0xcbfa4585240b3e4a,0x892c7f3ed89caeb9,0x5a70a7ef9faeaebb,0x624fcfca9f8f9539,0x7c0bf02bf1395972,0xb2e14f7f3ddd5c49,0x2ae3138b2f89bdbc,0x9149255955b55b6d]:=by decide +kernel
theorem a16:Q 256 [0x36d82,0x5851b6251bfd953a,0x5f6575d89d159745,0x69585ca97cfa4585,0x240d0e4a892c8dbe,0xd89caeb95a70a8d7,0xa34eaebb62519fca,0xa32f952f9c0bf02b,0xc9cacb95970a893a,0x1deae249df1b9c67,0xfc4dede48a492aca,0xadaadb6edb231e22,0xc2edb230f10c6857,0x5886a558a92acc8b,0xfa569180a7989033,0xb92a24b6d82585db,0x625177d952d3f656,0x2585ca994f34585d,0x89033792a24916f2,0x55c2025167457c95,0x7128abc809059249,0x93e4aba404a1ce49,0x24eb9209c11c9249,0x27229e4937b78c03,0xb924c249249c8a38,0x4891513f27138924,0x937c493122452493,0x25e2448a4924e792,0x4dede892612493b6,0x10644df4db020fb1,0x248c6ed9502de483,0x223fa12066724124,0xe86ed80629028340,0x410d028341a2b0,0xc1a0500b02e039c5,0x200346344365031c,0xa0410d029236f88,0xb0ec3700c200001,0x85000a70850290,0x850b200010c8f401,0xa0634086a0e80301,0x3d41d0065f0a4db6,0x83225fa6d9127d89,0x2663b5f41911fca9,0x90f36d09032b9209,0x276f76c03088b814,0x221e000308883864,0x21fe10f7150ef058,0x781421ce05c06fca,0x4003087379c1e63f,0x87421be321ae27a1,0xd249c71b5c64f13d,0xeef700c20004021,0x5200077085030474,0x49200863ba002048,0x2c080b41d04841d2,0x494b0134595a9124,0xe54147542a62b289,0x9551c826848c1bc1,0x2009f249d0ddb04b,0xa363b1f4565c95a,0x56142baed89d1597,0x25695850aeba2585,0x26dc0c1f783a892d,0x909f425f2bae569c,0x2a06f7ababaed90c,0xfcacb95a70a863a1,0x7eaea6fb987f8b9f,0xcacb95a70a7d39eb,0xeae26fc9af191c60,0x7c79f84ceff1422f,0x77d5955b55b6dd8,0x9c15d725695850ae,0xbb60961444b0a15d,0x62585040bfe0a892]:=by decide +kernel
theorem a17:Q 272 [0x29028,0x34000410d028341a,0x2b0c1a0500b02e45,0x5c520034610d940c,0x7028104340a4942e,0x202c3b0dc034a010,0x28a948401dc2a492,0x66453d01300c0104,0x6890d01d24124c9,0x21480a00492ba429,0x405000020101680a,0x821520026894219d,0xe822420c84400804,0x124f48fc09e80,0x85480c11d1470219,0xce82283c20c8c984,0x92b8480400012474,0x8dc080b40508044f,0xd210ce741140e106,0x4124a493c0812474,0x492506d2249c11d1,0x24926e090de24147,0x482e080924cdf06,0x8010492450f0492,0x3f824124764c059,0x24e4c980b2700c2a,0xc0a123f00010448d,0xc320160162b6c0a0,0x500b05e08e052493,0x700b0008202c8666,0xb874082421d2450f,0x10161d05e2ff0164,0xe4f0435216b36c91,0x7ed9227549566487,0xd2b48c08fcd12d48,0x575520c88be8481b,0x3c90493a1a92d921,0x7db62520fd9540ff,0x6575d868b0bb44b0,0xb95333e258527fc0,0xd8f135125b610647,0xdf4db240fb22de8a,0x38c6c8323ff9532b,0xe483221fa13ee06b,0xf898f71d7d0ddb00,0xc0047d0140340001,0xa0634086a0c814a0,0x2808fb800018088e,0x7a0c8085482c8433,0x1d0400d6e149b6db,0x4db235fb124cc773,0xe83226f9532fe683,0x225fa1206af24124,0xed78fed80611ef02,0x8479c0011df191d7,0x111cf0c8bd5c238e,0x2a34e05028459c0b,0x80ef94800610e773,0x85ccb70e8184843a,0x493de3778d4e25e3,0xe1dd78fe0185aed8,0x283239e30d76457d,0x13f00d9a418dca99,0x5f2419107d09e703,0x4fc4c124e86ed807,0xb6086bd5c4886a42,0xbacd9525518d4ad2,0x31b344321fe21206,0x9724124e86a4b6c2,0xc8e3e9b6540b7d8,0x9246364190f7d090,0x3479209274376c33]:=by decide +kernel
theorem a18:Q 288 [0x1a,0x5205000821a0500,0x1a21b297de0d0280,0x5817232e29020868,0x1494a3c4058661b8,0x673592c9269a586e,0x964d64b087086a81,0x7f3586cac3934d2c,0x3742472f9887017a,0x695551e54d34d352,0x8749fe519ca6d79a,0x69a0b05816e0579a,0x6cad860b05ca0394,0xd1d8e4e032182e55,0x18340a0d00018434,0xa29068ac3028345,0x61805817231e2900,0x821b29a5e050208,0x6caf3029238f880b,0xec3700c52050680,0x821a0514834561,0x8140a01605c8c38a,0x4002086ca0638140,0x821a052471710161,0xd86e01a500814548,0x8053854a8a9254c8,0xbfa0260180203448,0x680ec98060903879,0x20c921148141a003,0x40821a0514834561,0x8340a01605c8bb8a,0x4002086ca6938140,0x821a05246ff10161,0xd86e01e5b01069b2,0xb7225654b4f085ca,0x828e15304195347e,0x41a0c07fe8481c1c,0x1206ff0483a1bb00,0xf4376018340a0d00,0x1a0410d028341a2b,0xc1a0500b02e2d3c,0x5200104365345c0a,0x4086bc340a4a4ee,0x202c3b0dc0356a4a,0xd495a8556a155492,0x4ad42ab50aa9c4e9,0x256a16d54a16d035,0xd5483628dee8541b,0x142685252b2ab553,0x55a2b0c5145618a2,0xda2ca28a28a2da2c,0xa70f8a28b68a7a3c,0xa286d26f14862cb6,0x801300000b009058,0x10001000240510d0,0xf09145f144d24000,0x400499c0030474,0x5bc00024be219ee8,0x1144e27aa27107,0x464c00004008d800,0x5920010d074020,0xd8202d1283a0900,0x2680a01a0000d180,0x86a0c802a0000106,0x5042a4164219fe82,0x1088000040008af,0xa000068867ba0004,0x50f880b513883a09]:=by decide +kernel
theorem a19:Q 304 [0x201a5a,0xe967a4034900d00d,0x243349254a0c8a92,0x49451849281148f0,0x8eee80d0a92c9649,0x64d147248a8ce436,0x586cac3934d2c374,0x4073258f12bfd34,0xaaa8f2a248248208,0x2cc9638820801121,0x80cc900000000120,0x350044afd0002040,0x224201148141a000,0x2086814520d15860,0x502805817200e290,0x821b2818e05020,0x8681491d9c405876,0x1b80629028340004,0x10d028341a2b0c1a,0x500b02e46fc5200,0x6c10d94bff02810,0x4340a48eae202c3b,0xdc034b01069b2b7,0x225654e970a9ca82,0x8e15306831b952fd,0xe41068481d7c1207,0x570483a1bb00f437,0x6018a40a0d000104,0x340a0d068ac30681,0x402c0b8e97148004,0x6c3652fbc0a0410,0xd029295b880b0ec3,0x700c006834002086,0x8141a0d1586001b5,0x5141a0d00b06c9,0x41a0410d02830880,0xb0ec3700c5205358,0x601a0410d9529702,0x8a40a6b0c002086c,0xa6d78141a0501302,0xe46dc520410d0294,0x6e3a7894b0cc370c,0xc240040002250e10,0x11b415a10a4a0022,0x420cc0202d014220,0x255e008da0281808,0x6a1684800801127f,0x82c8201080254e0,0x4a7d014000d021a,0x85a12028010cd002,0xcc20b20801d1c29,0x1a6a52e01a0500d,0x2019800d18d10d9,0x4daf028006d40145,0x20868151c440586,0x61b8660d02902800,0x410d02818d10d94b,0xff0681402c0b919f,0x148104340a48e6e2,0x2c330dc33c90106,0x986ca97ef912b2a8,0xcb854e541070a982,0xd09039f8240e6e0,0x947437619e86ec33]:=by decide +kernel
theorem a20:Q 320 [0x98ba,0x28001a043506520,0x2800201a410a9059,0x83341003e78520a,0x40a0d000104340a2,0x9068ac30281402c0,0xb907714800410d94,0xd67028104340a48f,0xee202c3b0dc03013,0xf40500d00086a0c,0xa405000403482152,0xb21066820079f0a,0x4480000482152002,0x610a002c21494000,0x20ed000044813d41,0xd24080b41d008a40,0xa0d000184340a290,0x68ac30281404c0b9,0x6f14800410d94d6,0xf028104340a480fe,0x27a1d86e0180983a,0x280680003424050,0x4034821520b248,0x419a0801f1c29052,0x5068000821a0514,0x8345618140a01605,0xc8338a40a2800410,0xd94d67028104340a,0x48fde202c3b0dc03,0x10f0000806025f,0xe8001064042a4164,0x21abe82007bf0a40,0x12f740500034086a,0xca4050308034821,0x520b2106682007b7,0xa4492ef49249429,0x2d524921050146b0,0x490f1e10492c04d1,0x656a449395051c21,0x550a98aca2655472,0x9a1212e70481e1c,0x927437601e86e48d,0x4925aa028a91a91a,0x6a5be92403029a93,0x4924a4a124a040b4,0x1040d0280681000c,0x345618006d40145,0x821b29b5e0502,0x868141844f43b0d,0xc030680680300180,0x680681b5005141a0,0x821b29aae0174e2,0x4a21b28061104c90,0x200042848010d4,0xf40040841d80405a,0x2804000d0060900,0x1210d47410084]:=by decide +kernel
theorem a21:Q 336 [0x1481,0x41a0002086814520,0xd158605028058172,0x16e29000821b29b4,0xe05020868149205c,0x4058761b80696106,0x8b2b52256550af59,0x5bdbc2a60caa8e08,0x340090483b601e86,0xec03005068000821,0xa0500d005005c853,0x8028a00104365369,0xc0a0410d02924078,0x80b0ec3700c1a050,0x3086814520d15860,0x5068ac301302e427,0xc520d00410d94d57,0x282ebc494436579,0x814a87201c4f43b0,0xdc03480012085480,0x9a0ad085425d000,0x4353d00114fe1076,0x13d40500a400012,0x854804cfc2142c8,0x10068008034086a,0xe8053b852000001,0x2360018000d000,0xd10644367d040210,0x9a02818086a0ca,0x40009042a416421b,0x1e82010829028340,0x410d028a41a2b0,0xc0a0500b02e423c5,0x200104365361c0a0,0x410d0292537880b0,0xec3700d2d841a2ca,0xd489595421d656f6,0xf0a9832a6cbc1068,0x12007f0483b601e,0x86ec03080a01a00c,0x10002096484363d0,0x402100141a000208,0x681403401401720f,0xe00a2800410d94d8,0x7028104340a494ce,0x202c3b0dc0300268,0xa06021a83290002,0x410a9059086a3a08,0x420098b80004c3c,0x8983a0ca4050004,0x348215042859242,0xcd0400fce148004,0xbfc0008780125ae8,0x94f80068003400,0x99b81a20c886bfa0,0x801f7c290520547b,0xef57097b8000c031,0x6977a59e191484,0xcbc561814264e2a6,0x3e01605c0a3ca432,0x2800610067179aee,0x1d030908749297c7,0xff1f5c4f43bbdc03]:=by decide +kernel
theorem a22:Q 352 [0x48008009a028,0x120405a0ca0854,0x8009a25096341121,0x642202529922018,0x8011f42900080d12,0x1a032a2a52249992,0x1f530cc4048219c9,0x264988a40a0d001a,0x410d028a41a2b0c,0xa0501302e485c52,0x10436536bc0a04,0x10d02954e42f89e8,0x761b8060d0283400,0x410d028a41a2b0c,0xa0500b02e483c52,0x104365371c0a04,0x10d0292427880b0e,0xc3700f2d0083021f,0xa6cad48959540fc2,0xa72a0a3854c10654,0xdbf9041a12085704,0x8213c120e86ec03d,0xdd8060d02834000,0x408ebc340a0d068a,0xc30281402c0b903f,0x14800410d94db702,0x8104340a4a6de202,0xc3b0dc03068141a0,0x340800601a001b5,0x514002086ca6d7,0x8140821a05061101,0x61d86e01a4000100,0x9b3842a085482c80,0x340001a043507441,0x682008470a4068,0x68140340821a050,0x1a31a21b29b5e0d,0x28499c0b9207148,0x104340a54f907e25,0x2c330dc33158628a,0x2b0c516d165618a2,0x8a2b0c5b5862cac3,0x98a2da2ca2952e4,0x1b8a11b8b2da9009,0x42a4004d056842a,0x19e8011357400454,0x7841d804f50a4029,0x4004c215042a,0x416406021a83a008,0x9a7a080422400010,0x9af842a085482c8,0xd021a83a20803,0x41004178520001a0,0x400d068ac3000da8,0x28a0d0684d5c269,0xf250030208681418,0x44f43b0dc0300506,0x8000821a0500d158,0x6001b50051400208,0x6ca0638140821a05,0x6110161d86e01a4,0x1208501347085,0x482c8010068000d0,0x21a83a020081f0a4]:=by decide +kernel
theorem a23:Q 368 [0x10002,0x40042a4000200d00,0x1086801489249209,0x26524a0481ac04ee,0x13d71c84edc1ce14,0xd24924124a04874c,0x5e5e027f1c84ebc1,0xce14d24924124928,0x1202301378c0fc72,0x13c7073853510519,0x5120141405190527,0xe0ac23c0a3e25ee,0x4939e29e4f3c0002,0x413500278e2277,0xe80080d000a41480,0x9db8000c21a19148,0x4ebc0005d29909a0,0x184353a74e7c0a0,0x610d0e938aba6fe2,0x2c3b8dc03000080,0x100001006800109,0xe82538f1098a4902,0xda5240a0920d0a9,0x20d0a9bb6484ddc9,0x522492490490a925,0x24046024f0cb09c,0xb8e41ce14d24924a,0x24924408c62ae34f,0x71c8c55c18c9a9a4,0x92052488118c55c6,0x9ee3918ab84e3c92,0xda4924920524ca49,0x24e1d0288118091c,0x12c72137f02b24b6,0x924932924124924c,0xa2046023f04b1c8e,0xdbc26ee496c1a052,0x5000821a0514814,0xd61800410d940c70,0x28340a01605c9178,0xa40821a052487710,0x161986e198029029,0xac306802086ca96f,0x8141a05000c21a05,0x1483456180981724,0x4e2902086ca6e781,0x4921bc4f4330dc33]:=by decide +kernel
theorem a24:Q 384 [0x12495a92,0xa55492b59525d2b6,0xa4a94a315020a4aa,0xc4478e06e1b386bf,0x8dfef8e67f88ba0d,0x48f4410816410410,0x41042059042059f4,0x46484c965922b270,0x3725064a90eaa51f,0xd145028bad228104,0x10182083e88c9459,0x2ab259648ac9c0dc,0x945aa8a8deaa2916,0x55519d4470a17a28,0xa29165148826b0d1,0xc260a8ee0f208ac1,0x4583eab955554546,0xfcaaaae517d43f50,0x9d555199a3e867f8,0x53a3953a38e7a28b,0x472f74932924ad45,0x256a494574082924,0x8a4994542230cdc2,0x70dfbf0f308ac77d,0x3bc519d45f541758,0x281515e020c00c50,0x7c10502a03a20bad,0x20a20145d7e88c9,0xcbc92593c92a279,0x28b27d511d43f441,0x41041041505c104,0x105020a2cfa23242,0x6492c9e491592a1b,0x93eaa942f509d144,0x156a28145d681459,0x414410541f04150,0x5c107d1192a07921,0x93924b27924564a2,0xd24ca492b51495a9,0x2501d020a4922926,0x515088c31f09c381,0xfc3cc22b1df5ce92,0x4ca4920524ca4994,0x9320a29011809865,0x84ffc72056496d24,0x9265249049249949,0x940a204603170cb0,0x8b1c1784fdc941a4,0x99495a92292b527d,0xe92b4105249148a8,0x44618784e165c22b,0x870ff1da0c002106,0x8c40c2420b0027ae,0xd034831068840c2,0x80306830c304c92,0x49256a4940921524,0xa0481ac050e13e70,0xcb1c839c29a49949,0x251256a494092512,0x5122cb2a135a7be1,0x384970f3098c062b]:=by decide +kernel
theorem a25:Q 400 [0x8,0xaa8a455563d5770a,0xb3a2822916514502,0x6b12fc260ab2e0f2,0x8ac14582aa7a499,0x49256a292b524ac3,0xa0414924524ca2a1,0x11896e1386fdf879,0x8745f1df4df158f5,0x41758281561e020c,0xc557c141105d60,0xa05100a2ebf44648,0x95e4ddee4f24aafe,0x4a2c954dd5774410,0x4104104140820820,0xa2cfa2324264ddee,0x4f248ac955bc954b,0xd54ab3a2882ad450,0x28bad028b20aa0a2,0x82aaf820a07d119,0x2aab92253924b279,0x24564a2c1441553d,0x10510517582882aa,0x386d53f459051b18,0x2892a9ba24aa5e49,0x36b46c6082082082,0xec208ec760823b04,0x104760ba08ec77e8,0x30c292492492a3e0,0xa4994920514808c0,0x4c2a4e1963902b24,0xb692493292a3e920,0x9249209328811812,0x7c22c32c72151725,0x692499492494492,0x4ca4932882808c07,0x5e096390a878f492,0xda49265249249029,0x265249329270e932,0xa2901180e9c32c2,0xa0e3902b24b69249,0x2652490292499493,0x20a2046039f0cb02,0xb181b853fc941a49,0x5a9328a4ad4a6ba4,0xad523d47f4994914,0x8a84d61cb84e153d,0xe115c387fa2d06ad,0x53bd4e74ad495aad,0x492a92a52a514525,0x52ab1f71bddc38fc,0x27f165e387fbad06,0xad49254a4aa56a49,0x5b5252fd254820aa,0xb1e9e37c7870fb03,0xe3cbc7037b1a0d24,0x924ca49242829249,0x949320a204603770,0xcb02b0a6f8c0dc94,0x1aa52535d256a99e,0xa63a40a54a52fd25,0x1d208203494b7481,0x49295eca92e082eb,0x57a230dfc36f65b,0x2d4a7527fde51683]:=by decide +kernel
theorem a26:Q 416 [0x5502b3fa2951efa8,0xb5592f915a2c1556,0x7759bc1551541041,0x841041f4464a2c95,0x5924b27925164a2c,0x1551599d5455455b,0x5154155468aa0a70,0xe083913828a28a28,0xa28a2ca28fa23143,0xd563b258ef91da2c,0x768b597f24414082,0xaa05551a0410563f,0x410697d326f2f27,0x72450727927964,0xe00e0a01657593c1,0x591c140a00858fc0,0x4104105637041f4,0x464a2c913fc96593,0xc92b17928b0b1384,0x4100850030104106,0xf4711938ef938879,0x3c922b26f4725161,0x61f01617004583d6,0x780420002057fe0,0x80abef0020de8e23,0x21e3be43c43c87cd,0xe8f8d790d160abde,0x8820820839138208,0x2082083e88c92d93,0x82392cb27924564a,0xbceaefa208208208,0x37a388c9c4dc9df3,0xc9e49c4dc945937a,0x3a49249949209249,0x949320a4408c09ee,0x196391e8575c941a,0x499495a92292b52b,0x9e920414924524ca,0x2a11189de1385970,0x8ae1e47683492499,0x4854904814924932,0x88358139c643e196,0x2fd70ae392834926,0x5249251249329249,0x9441404604df177b,0x8e42b7e356496d24,0x92492492b4e81052,0x4ca49270e8105202,0x3026b856dc32c720,0x56496d24ca492b51,0x495a92569d020a49,0x948a49945422356b,0xc27092e1e61158ec,0xb692493292b4e920,0x92493288118133c6,0x8de196390acf9283]:=by decide +kernel
theorem a27:Q 432 [0x17ff441081b,0x41041041041081b6,0x97d326f2f26364f2,0x4f2c92d92b8b82bf,0xbafde0afce0840af,0xbe082082082102bd,0xf820afae0840af5e,0x83913fa23245372,0x5964f24af9e4a0c9,0x5c3d7c7441081641,0x4104104108166f6,0x71192132703f2792,0x713f24b64aefe926,0x52495a8a4ad492f7,0xe810524916524ca2,0xa1118a5e138703f8,0x798713f1d96d7b74,0x4108164104104108,0x164107d119213270,0x272792456496c95d,0xbd24ca492b51495a,0x925ebd020a492292,0x651654223149c270,0xe04f0f308ac765b5,0xe9c12495e7c95e5d,0x78f4bc3824924924,0x936b2492495dfc92,0x57772492492495db,0xc927d24927d249f4,0x95d9d75f5d5c1c63,0xd74f2415d1c95cfd,0x7375cbe15c9d71f0,0x592495c5c92495c3,0xc9249579ef4726d6,0xb8392492492ab792,0x4c2b7fadee4ba492,0xa4392a1b924c2b77,0xfa4ba4fab73fa4fa,0xb6faaae481452291,0xcad455c08587c155,0x135a28b2426892d1,0xe5115a28b5b5c14a,0x8f4468b5592f915a,0x2c14b6782aaa0aa3,0xd11a2d564be4568b,0x452291009ad16ab2,0x5ad8fc8ad16aa5a7,0xd687452296774566,0x74b5facaeb13ac2e,0xaf7abbeb5ba8ffe9,0xad168b147d56b57a,0xd4fef22b15a2d168,0xa44022345aac97cf,0xa2b45aa810514b4f,0xaaa8f7d45aac977e,0xb8ad16882b4ba441,0x5a3d147205687552,0xa9145107df6f7705,0x160aac16583c828b]:=by decide +kernel
theorem a28:Q 448 [0x1351e9,0x350e924cab5a7f69,0xdc149a6f4d33a408,0x2afba4994cb4bed2,0xb8281693d02beb82,0xebf44632b8aef7fb,0xdfefc7ff2cb7b2cf,0x88ba0da47b5968fe,0xd66d75dad1bdad17,0xa95f6afaeb1bb2cb,0xad975b44ecfa2319,0x3c56fbfdeff7e3ff,0x9c45d060b43e0a45,0x505d608208308208,0x2914417582914417,0x5820e44fe88c9159,0xc92593c928b25957,0x25161a1701a0f000,0x681c33fecfbb3de4,0x88cf3b3beceb8f43,0x39e19c700926f479,0x9366ff260066dc33,0x5ecd3b33e488ccbb,0x31ecc38f432fe197,0x765bd967244f595f,0xf46cbe4af9e4b2ae,0x4fa4faca7f8d9476,0x4fd93764bd927647,0xd917643d90763fd8,0xf7cf1d8eff1b1cec,0x6fb1aec67af9eb17,0xe35ec63e4fc6aeba,0xb8eabfaa2ec5fb16,0xec57a89e9fbb14ec,0x4fb12f843b11ec43,0xe10e92495a924904,0x95aa8118e43c0abe,0x196390c3f925bc35,0xc1041497a23155c9,0x7c8acb6bb3a55dc2,0x41091ac264b61df,0x91596d75f60fd82f,0x609c2603d961bd7f,0x757bd5df619d85f0,0x98576548f511c25e,0xdd9f4d62a784d84f,0x611fde4562b4596d,0x7a75d5c14410983f,0x4943f5efa1325dfa,0xe2b2dae9e882c1ba,0x2882c17a21236a28,0xa28848da8848da0f,0xbedeee0e13e0b2c1,0xe414182ba3b04e8a,0x410410410410414,0x4167d11921324964,0xf248ac92d92b9fb0,0x3e8a4bdf4264be45,0x65b5cdd817441603,0xd10425efa1325f22,0xb2daf3ec03a20820,0x82082102c820840b,0x378f88c909937ef9,0x3c93a2f925b25797,0x4932924ad459495a,0x925f7d020a492292,0x6515088c54709c37,0xefc3cc3a2f8ef01f]:=by decide +kernel
theorem a29:Q 464 [0x4dcfa4dcba4816e,0x3d26cdd363e9020a,0xc0e926532d67b58e,0xa4ca65a7f69dc14,0xafce0baef1f118d,0x5e2ebe2cf8b3de3f,0xcb3eecf7e03e836e,0x1db7fb596dded66d,0x75b6df6b68f6b62e,0xcdabf3ac8ecb2eb6,0x5d6ce02f9278d4ea,0xbc69f1a7c05f9c07,0xf01f8db3aa0bad08,0x830031b5f041488,0x2eb05028805175fa,0x23245cf24964f24b,0x22e4a2c945a4daba,0x49b4f4924ad49249,0x5a8241256aa3d1e8,0x171c32c72190f45a,0xd24924da3a49021,0x249005268dc106b0,0x34b8bbdc367e390c,0x77928342a42a4926,0xcde2492162492569,0xc085269be204134d,0x66ddee6b65e6ccd9,0xcff190d0692492b5,0x240b5be9209240a4,0xad5408c32c0d0e19,0x6390c7392834d93a,0x42a492a5b1f6c5c1,0x4902d87a4810563f,0x4ad699da2f05020a,0x8e97d3be3ef8f1a3,0xc67fa5f2ce3b1bf8,0x3a0d249360e9329,0x24124d7fa4994927,0xde014408c0cee196,0x391e8635c941a492,0x4ad4902d4ba49209,0x2b52a046321f0337,0x8658d0bc319e4a0d,0x24994935ee944926,0x524d77a20102302d,0x38bbdc7219b70d73,0x9283492493292b4e,0x921504902d6fa492,0x524ca2046059f0c,0xb0cb1c866bc941a1,0x526b5d2495ad67b5,0x8e0a4d5fa6add204,0x157fd205aaf4932d,0x2fb4ae0a04175dec,0xe23199c597be3ef8,0xfbd9f9669d99fc01,0xd06924ca49aa74a2,0x49353e932880408c,0xb1e196390cbf8f4,0x941a492492652492,0x524924ca05a9749,0x320a05102302c386,0x58c87c643e197725,0x69265256a655a8a,0x4ad49f7a4cab4105,0x24ca65148b29945d,0x699844632f8aff0b,0x2e1c87e1c87c7683]:=by decide +kernel
theorem a30:Q 480 [0x124924ca4902,0x9249949028811818,0x7c604e39199f8731,0xc92da499492655a8,0xa4ad4939fead0414,0x9329945265328b2a,0x1118dae30bc3813c,0x3cc399f8ecb6e7ba,0x20840b2082082084,0xb2082102cfa2324,0x26492c9e4915925b,0x25cef0000039ce13,0x9be8000910d0000e,0x6b88e67a0000e638,0x9ea13d2492490280,0xe5f800396e1caf24,0x485ca7727c32050e,0x4b801c8f0c3f8a49,0x37a3c84d002b7e15,0x9f24485c8771fc3a,0x150f0a7f92242e3b,0xfa1d9eb8de4fa48e,0xd249329215204249,0xc674938be926edc0,0x292691c106b03678,0x715c32c72194f250,0x685492568b12150a,0x90a932debb75e042,0x9242c49351f10209,0xa6b35c4f35966ccd,0xa17f1a2d069388e9,0x240b78e92492b524,0x1256aa3d02303638,0x658e4328e8b41a49,0x24ca42a485412495,0x8f4924990524ca20,0xd6060f0cb0e1f899,0x864fd168342a49bf,0x74ad6efdba76d9d2,0x15386e92feeb2bac,0x2e924cb85ee13b83,0xe9265a8768fd4674,0xbfbb43eb33fa6b1a,0xfc607705dc0ff796,0x83d93745a0d21524,0x90292495a92092b5,0x51e811817fc32c4c,0xc325e0a0d2492652,0x4824926524c82910,0x2302fb8658e47a19,0x2745a0d2701d24df,0xfa495a0a4926fdd2,0x4ad49209256a8bea,0x8f47a05ef0cb17eb,0x8647d16834926528,0x924df7a4ca49be74,0x40204605e70cb1c8,0x681c37be4a0d26f5,0xd24de7a4902de3a4,0x8549377e92499052,0x4b07a4ad495abf7a,0xa3d1e8177c32c721,0x9ff45a0d5addbb75,0xe95a92b55b55aad6,0x55aad65ba756a655,0xaabad5a95292fdeb,0x27a4aa5563ee3e8d,0x6eabc5978ccd1683]:=by decide +kernel
theorem a31:Q 496 [0xad4924952aa,0x495b50a926add020,0xa56aa95b55b8f4f1,0xbcbc73f8de3ce394,0xfd8cb6ad4924952a,0xab5256a49361e810,0x52b5558f4f1bcbc7,0x378de3ce3cbb1ba5,0xe92652495a8a4ad4,0xad4d83a041492452,0x4ca2a1118e3e1387,0x32787984563bc07d,0x24ad492481492b42,0xa3a62f8f11b1c8a5,0x8e5925b4932924ad,0x45256a49aff40829,0x248a4994542231c5,0xc270de5f0f308ac7,0x65b493292b524525,0x6a4fbd256820a492,0x2926515088c70f09,0xc2cb84570f23b2da,0x499495a95a8a4ad4,0x9270e81052491493,0x2ca92e8a65165330,0x88c7071bde125c3c,0xc39838ecb6926525,0x6a56a2994ad49352,0xe810524914ca4ca2,0x99844637f84e125c,0x3cc22b1dba4e9249,0x2652496274924ca4,0x9265cf7441ac0c8e,0x1d1f1c815872fd16,0x5b49265249209249,0x26524c8291023031,0xf8258e40ac396e49,0x6d26f5d24e8ba492,0x492b5245256a4ad4,0x551e8bddc0c6e196,0x390e578283492492,0x40a49265249320a2,0x46062f17ef8e45f,0x9e1ce724b6994994,0x92655a8b292b524e,0x87ab410524ca6514,0x994ca2a1118ddf7a,0xbc37efc3cc37e78e,0xf01f492495a92481,0x4925682a8e98bcbc,0xdce391cb0e4b925,0xb49249329240a492,0x49320a2046062718,0x1f8e472c39ae496d,0x24ca492b514ad56a,0x49d074082926522c,0xa4994542231b7e37,0xe07f0f30f2c765b]:=by decide +kernel
theorem a32:Q 512 [0xad65da756a,0x655a95aad492a92a,0x52a51452552ab1f7,0x1bddddffc27f165e,0x33375a0d32ad765d,0x2b5b87767d3b1e92,0x52653a7f6ba6e99,0x5682c1b82b47a4ef,0xba4ef7daef3820ad,0x2e902815e9ac7df1,0xf5dddf775d96cbf7,0x945a0d9b5b7f65d8,0x7b59b5d76b36bb9e,0xcdaee3b06eedfb2c,0xbad975b3e9addb7f,0x1b2d97eccd168356,0xbb5eed3a4ad4ad56,0xa49549529228a4aa,0x5563ee37bb8f9f84,0xfe39f3e33375a0d5,0xb6bb3e95a9256d4a,0xd765d2b5256a54a4,0x8292a9558e02f8e,0x49e3dfaaf1c69f1e,0x701fc07d5aec7bb0,0xe92b52b52b554952,0x9305eb43a4aa5563,0xee37bb8f6f84fe2e,0xbfe33345a0d15522,0xab6cec13875bd148,0xa451409ac7af0982,0xebb83c822b05160a,0x2d548bade8a45228,0x145d681459041041,0x6d7c1041f4464a2c,0x955924b27924564a,0x2d24932924926d5c,0x1495a92b525682aa,0x6b0130eb38658e4,0xac92da4994ca4ca,0x56a292b524da7a60,0x7d67f49265149328,0xa84d63d384e1757e,0x1e6115a2cb6ad6ed,0xdbaf4ad495a95aad,0x492a92a524514954,0xaac7dc6f771e7f09,0xfc5978ccdd683004,0x2000310448432062,0x2801b3f35b2f0493,0x21a40001121018e4,0xe0420890876421d0,0x4761d4932924ad45,0x2155a924e1d020a4,0x9328a15265148b29,0x984463afc6e125c3,0xcc3ab1d96d24ca49,0x2b514ca56a49adf4,0x829248a65265150,0x88c75709c24b8798,0x4563b755d2b52b52,0xa55495a9254aa924,0xd93a5ffd65f4ad55,0x626bc5d4f1d3c278,0xf38f2f0072daa697,0x51d2a5d3f74dd254,0xaa5254a5925a9492,0x28e5ad2f5a5eb7c7,0x8e8fb07ebce00e83]:=by decide +kernel
theorem a33:Q 528 [0x4932924ad4,0x53295a926f1d020a,0x4922926515088c84,0xf09c24b87984563b,0x2da495a99492293d,0x1f6bd0e92b520414,0xca49949148a84d64,0x23e74f0e8df0b2e1,0x998ed06008462e81,0x818822420b108c4,0xe1f861dd6c7908,0x644221108841565c,0x432101810822421d,0x9080fd0ec841cbfd,0x5a95a92b52a55492,0xb52b6a49386e986f,0x5afd2b5558f4f179,0xfc83f20df1e71e5e,0xe5b492b5265149,0xe77b5e6f495a930c,0xeb5ba4ca48a45426,0xb20bf3a78746f85e,0x5786668b41a2aaae,0xfb0be1e67450451,0x409ac8270982f278,0x3c822b05160bcbe0,0x108188224243c13,0xc423100382e184f5,0xabe4219108844221,0x85e5705e4f108108,0x22421d9080fd0ec8,0x41cbfe1c61c5e1f8,0x7175fdd77c407827,0xe18f0e2e8fb81f8b,0x8eb5380f1791e18,0x54f751de101c2037,0x8fe101bc6e926525,0x6a48a4ad4f17a481,0x5249149328a8446,0x40f84e165c22b879,0x1da0d24932924927,0x1c1495a92b52568,0x550358098789c32c,0x72056496d24ca492,0xb51495a926ffd020,0xa49328a49945426b,0x205c27092e1e6115,0x8ecb69256a292b52,0xb537ee983f5a7d32,0x926514994ca2a37a,0x84d640384e1787e1,0xbf5e115a2cb69249,0x3292495a924deba5,0x6820a4ad495a9270,0xe95a0829240d607f,0xf0f0b8658e40ac92,0xda4ca65249956a29,0x2b52b537aead0414,0x9329945265328a84,0xd6f0784e125c3cc2,0x2b1d96d24ca492b5,0x1495a92745d020a4,0x9328a49945426b1f,0xdc270eae1e61158e,0xcb695a93b5e92495,0xa92b524a94914525,0x4a4a94511e8bddc0,0xfce1e070cb1c8283]:=by decide +kernel
theorem a34:Q 544 [0x3dee0,0x2231eefa5ee702,0x8188001609058868,0x64001d80c0590c08,0xc840a08ec180b84,0x18436aa2f6ba2916,0x52a95582ba28a492,0x28a4ca2911413591,0x5e1305edf07907d0,0x4560a2d54aaaaa2f,0x6baa95d9615eaaa9,0x548ccd1f48a7c29d,0x1ca9d1cebd1c73d1,0x45aa95c9148a5517,0x5a551655d1029544,0x468f73e4913e892d,0x1e5115a28b492493,0x2924124932824c82,0xa2046089704b1c8,0xf43d9e4d4d24ca49,0x2b51495a927b1d02,0xa4922926515088c,0x88f09c24b8798456,0x3b2da49248149329,0x24814520230130cb,0xf5f8e40ac92da49,0x24ca490492492652,0x204608870cb06319,0x9787adc941a49329,0x2492592493292452,0x4046087f0cb0f578,0xe418c9a9a4924814,0x932924932814408c,0x4c32c0ac606e1ea,0x72506ad4924952aa,0x4ad49255249c6740,0x8295aaac74e7c6f2,0xf21dc278f38f2ec6,0x5b492b55a92a5549,0x24952aa4a94e2fa0,0x41495589af1e486f,0x9e39e7e399fd8cb,0x695a95aad492a95a,0xddbb75e924ad4a94,0x81052552ab135e3c,0x8790ce13c5978f36,0x32d802c221000188,0x2242430310038ae6,0xb89e092643480002,0x242037a7c3a04208,0x9080fd0ec8407e87,0x411d87524ca4994a,0xd45256a49c47586b,0xad9e9248a4994542,0x23217c270bd2f0f3,0x8ad165b42a4ca49,0x2b59767d14ca56a4,0x938740829248a499,0x4522ca6611190aea,0xb84970f308ac765b]:=by decide +kernel
theorem a35:Q 560 [0x3ede4,0x820933b0506d1249,0x2492492416492492,0x4920923b04924924,0x90491d82492493e9,0x24fa4920bc15e761,0x4ed99de0cf3b0a76,0xce0ae14ed973de26,0x6b8984e26fb3f2af,0xcc4ce62b29c4df5f,0x9da0410410410414,0x8b1311921324964,0xf249cc92992fab93,0x3b9dbebe0e6af82b,0x92fab8248313372a,0xf6d82c924f6c9249,0x2722f24927b77b79,0x2493db2492493709,0x779922939af92492,0x49b7b7bcc974973b,0xc927b783793ee3fe,0x8aa8be8e01ad16ab,0x7d3f9318ad16fa3a,0x20820a041055e8e2,0x327137277cf27926,0xf472713725169249,0x24900924a8358458,0x98258e418d115a4,0x924921524594924f,0x9bbe5e0d61161561,0xf3f1c8318ac56921,0x52490090a9250549,0x24124022c8344668,0x4cd259bc82cb6031,0x5a7cdd0281050041,0x4030806f4711938,0xef9388793c93afb9,0x22b26f47553e5e8a,0x29140a2eb40820c2,0x820fa2325164aac,0x92593c922b25168a,0x2954aa554ed148b2,0x9245245245222826,0xb24bc260be4e0f20,0xea6e08ac145a4924,0xca49049249909020,0xa20460927177b8e4,0x601e1f1f26a69249,0x2493e1e0a4994920,0x514808c04c3e2e19,0x63902b24b6924932,0x93e1e920924924ca,0x2046091f1c838658,0xe43e0e4a0c040001,0x2410142461ae04e3,0xdff3986304571ef7]:=by decide +kernel
theorem a36:Q 576 [0xc16e0a0,0x4415e920525fbd2f,0x7d261c97c98e047a,0x9830538281041050,0x20a4902c829240b2,0x820afce9320828b,0x378f88c925fc9bf7,0xc9e49bedc980fc9a,0x9a65265249956a2c,0xa4ad49410ead0414,0x9329945265328a87,0x24f27bd570e34f0f,0x30df6e3bc07c0481,0x20002010433047,0x97784b9cc3192fe,0x3ca98304f8292497,0xbe92de4be4c6fdfd,0x4e09709206d00a04,0x1482481b402902ad,0xb4be993797924ef9,0x3c937c392fd39353,0x608f49030438041,0x40a40c0fe0849030,0x2f805205022820bb,0xe88c9275c96593c9,0x303b92fcf9283492,0x4ad4924824ad5408,0xc64be09cf0cb1c87,0xe5c9a9881bd240b2,0x10414802814902c,0x805205166f671192,0x4ab9381f93c93977,0x9301393530606749,0x2059041041408292,0x40b2082810415f5d,0x264105167d11924a,0x79381393c9263260,0x1726a69265249956,0xa292b52502fab410,0x524ca6514994ca2c,0xa84464e3928f0f6c,0xf0f3098c77534924,0x9949209249265102,0x3049f8258e418c40,0x1e4d4c1815d040b2,0x820a04040b20205,0x90414e1c1072275e,0x88c924dc92593c92,0x6326a64c00e4c09e,0x130239301f9301b,0xa80bc12492412492,0x490c024926027249,0x2601f24024926017,0x24927d249257cf24,0x401e4cf4927d2492,0x600724905924f8df,0xff7fddfef05fe77f,0x7c97f5c17f3c97f1,0xdfbf7eddfaf05924,0x364bf4e4924bf3e4,0xbf2e4921b0d923b0,0x592492f8f92f8392,0x1b2497e3c925ecf2,0x5eb72436492fc392,0xe92fbf92eb10f843,0x920b25d442289ac2,0x6fbbf26315a2df6f]:=by decide +kernel
theorem a37:Q 592 [0x92652495a8a4,0xad4940fe81052491,0x6524ca2a1dd1ca17,0x9c3da7c3cc389f8,0xecb6924814922046,0x31571a7b8e462ae2,0x18724b70d7930d38,0x90cf824920924969,0x924930cbc249863c,0x924910924904c30e,0x4824164cf492602c,0x92617f85de16f071,0x8f859c90615f2615,0x7853e14784164926,0x13f2492607724924,0x177a3923b0592492,0x492432498613784b,0xc974925ea7248649,0x3092e93ec24fe92e,0x93e90c97555524aa,0x29148a56a2ae40a4,0x4d68e4be484d125a,0x3ca22b4516aa5522,0x914aa2b33acb0674,0x9135a392f941eab4,0x611f47944568a2d1,0x7cdd14539ee8ced1,0x35937f08bf26315c,0x21e8b50879209049,0x80a0da2892492494,0x4924de8e08241249,0x3012476092092498,0x923b04909bb924f,0xa0923b2492490582,0x4ba1240001240b28,0x240240805030d721,0x784b9cc3193e395,0x383fc140a4bd1193,0xfe4be4c6fffd4d00,0x9049048d64db92e0,0xf7e4c6ffbd4c419e,0x9282bd9020ef823d,0x2092839d9092819d,0x90bfba502ba2cfa6,0xb27dc9af837e0d7f,0x793198e04f7fbd17,0x534924108c9a725f,0x3e98dfe7a9820a48,0x1833d2417be933e4,0xbbf5cc6fefd4d249,0x94924124924c8499,0x414408c132e0963,0x90630feb93534a0c,0x749417e92492495a,0x92092b551e8c1fc1,0x31e196390fe78283]:=by decide +kernel
theorem a38:Q 608 [0x24,0x92082461ae04e,0x446f398630457116,0x8a28a2904ac38eac,0x13f3b48a41229049,0x26b295c260c45e0,0xf2098c115828b492,0x4ca49289215256a5,0x206b01311138658,0xe41ce14d55554825,0x5548286ff412f3b4,0xaa412489ad1887ca,0x3709a3ca37c3a3cb,0x4700748a46768d61,0x3885f931c41e2b45,0xc41e482200512492,0x5124824160824980,0x1247609248801041,0x29c7924fa493e824,0xc0582480f0d70414,0x97a2328bc97cc2fe,0x2b2da412411ac264,0xb881f985dc565b87,0x7d2421ff823d3e8e,0x943eeca0920e7ba4,0xe7ba445f4d651384,0xe1ef879fde61af85,0xbc562b4596c14903,0xefa482f7d0992ef,0xd7859c565b875d02,0x925ee0fe1325f30d,0x38acb69439e92492,0x495a92292b524551,0xe8bddc613e196391,0xaf8283090080001,0x40582381384b9cc8,0x55c915c2dc38e0a4,0x92f7d0992f9853c5,0x65b86fd240104140,0xa4802902951697d3,0x26f2f26364f24c27,0xe4f2c92dc36e9200,0x8281052401481488,0xb7b388c9099381f9,0x3c930cb9389f925b]:=by decide +kernel
theorem a39:Q 624 [0x81,0x4102005224924c8,0x41c900a04400823b,0x410200411d82002,0x8ec10e8208ec106,0x420c351451482570,0xd7560ff9da45048a,0x4124088caa709831,0x5b83c826304560a2,0xc145020810020146,0x207460f789805104,0x10417c9c030820c0,0x5eff009a08208100,0x20800c84104760c8,0x4106420ccbfd5555,0x5520954aaaa1ffd0,0x77ced2a904923d34,0x62af2a7ca9747946,0xf8747968e00e8a55,0x2aa7692452452651,0x488a09aca8f09831,0x4b83c83153822b05,0x160001241230d702,0x7228f9cc31822b91,0x4f8208100248ec14,0x61ef460df8980510,0x410418a5c0308201,0x8603147806104080,0x10400642083a8f83,0x21041908332ff051,0x5189bc1899d1c41,0x4710623747104760,0xb051885e1e74611f,0x845e0d745f777d9d,0xf4f7cfc14628705e,0xdf06104184101830,0x820830c2080c189f,0xc10182080c189dd1,0x4914aab0efab067e,0xae9145209145ed7,0x48a08e29204d6543,0x84c189bc1bf5c131,0x822b05168a48aa95,0x53b45248a48a4ca2,0x911413594fe13062,0x6707904c608ac145,0xaa9555245229545d,0x6954595720522234,0x725f2556892d1e51,0x15a28b4932924ad4,0x5256a4a25f408292,0x48a49945422329dc,0x27092e1e61158ecb,0x69249249418e0a4a,0xd49240aa860fe026,0x22570cb1c815925b,0x4932924ad45256a4,0xa0bf4082924ca292,0x65150e0fe53784e1,0xee5e1e61158ecb69,0x2499492495a9250e,0x7a5682aa4ad49029,0x240d60a5f1127865,0x8e418c9a9a4ca652,0x49956a2ca4ad4ad5,0x123ab410524ca651,0x4994ca2a135c47fe,0x384970f3098c7753]:=by decide +kernel
theorem a40:Q 640 [0x24ca652,0x494495a95a940925,0x125122cb2a73a84d,0x719b84e125c3cc26,0x3018ad00020da400,0x42842a0001006808,0xb1c0868c200d00a6,0xf852249329248249,0x9493294092535c1a,0xc164e232f117f8e4,0x1ce14d2492482499,0x493294092533c08c,0x163e332711938e45,0xf6f2fcf4ca4ca493,0x2a3292b52b528124,0xa24a2459654c7508,0x8cb37bd5e1cc9e1e,0x61bedc077e7a492b,0x524824ad4a049297,0xe3a62f8f059788b9,0xc720e70a69249949,0x20924994a049296e,0x460b1717c788c5c,0x720e70a692499492,0x926524a0494af02,0x305878bfdc722307,0x738530001193851,0x8fa0008262008c5c,0x48c3d00230703402,0x7a80529c29052045,0xfe0003086c5ef177,0x8645222e702c6281,0xa532134003086c5b,0xf16b8140d4886c59,0xe1d25eaf541d49f1,0x161dc6ea524ca49,0x2892b524a0492893,0x2a3291659525d422,0x303fc0d787027879,0x84e6032980004000,0x1000010068005813,0xd4050091006812f5,0x3884c5248106d292,0x40a0920d0a84c57f,0x263669806890a7f9,0x2a44924ca4920921,0x524ca502493ef023,0x56f86588b1c720b,0x70a6a20a32a24028,0x2c8a320a4e1c1584,0x78ad7c4bdc925bc5,0x3d15fa49949256a2,0x92b5249c3a041492,0x4524ca2a11180fe1,0x384970f308ac765b]:=by decide +kernel
theorem a41:Q 656 [0x100004000100,0x202d60202d014012,0x1402880068c40840,0x8242688e3c1a0018,0x411cfe5188600c1a,0x2186080184410249,0x24a2485492810358,0x988e5c32c720e70,0xa692492499492812,0x6b01311c788e1c7,0x20e70a6008e1c000,0x410d0c800b005005,0xc2426800410d21c6,0xfe0500b104343a4b,0xd7e202c0bbdc0352,0x4410a94912824434,0x2a68dde4d9afa8ec,0x250d0a243d6e4a00,0x4519022102519081,0x49c3c82e11e2d9f1,0x2f7249cf46efaa6b,0x6d34c83716c968a9,0xc12d22b289a2b2c2,0x42a1f09848304c6c,0x8ec9249009140419,0x19c23c5afebf7f72,0x4df6fa36fd847c92,0x490092020c8ce11e,0x2d5f604fb924e7a3,0x5fd847c910519912,0x141440a320a6a5c,0x158478b4fc4bdc92,0x73d847e8d5f6da68,0xdbf651b3cda6caca,0x96a745650a68d7e2,0xb2c249249256d1ab,0xcc6c54a54a4a9495,0x2b469f152a949248,0x5a753aa492a50d52,0x4358ea0da24906c7,0x5242a48548048549,0x282a492142480459,0x688cd099a4b3790,0x5c68e0315800d188,0x1081848416232f06,0x81881a4188861798,0x8600c1a068547003,0xc2a7b8826492499,0x492b524940921525,0x6a5024a7783582cf,0xc467e19639073853]:=by decide +kernel
theorem a42:Q 672 [0x1242a492012152,0x4a0a924850920116,0x41a233426692cde4,0x1720b80c56290283,0x4000410d028a41a2,0x8140a01605d2078a,0x61a68006a4436503,0x1c0a0410d0292adb,0x880b0ec375229028,0x34000410d028a41a,0x2b0c0a0500b02e90,0x3c520018d10d94e3,0xf028104340a4ab5e,0x202c3b0dc0351051,0x9512914140519052,0xb4e0ac23d207e25e,0xe4939e29e901d491,0x42a924078a25049,0x98ffe4c6cd300d2,0x18d448567c940288,0x28ca8948a0a028c8,0x2938705611e3a3f1,0x2f72496f14f47fe8,0x40000200405a,0x48502140242852,0xa000c618fbc0108,0x36179c12134011f3,0x81a8c63c71047ee2,0x186080300bdbe208,0x310c94430249229,0x2b547be92b63bf49,0x265048bdae862a19,0x9975f853c31f7c26,0x3873afc73f1cf4a3,0xdf49249249217057,0xd602623e71c88f,0x5c61de2b15a4928f,0x7d2492490b857813,0x31e8c29c654e23cf,0x1c07e39fa7f8023d,0x700479e016208000,0x580002c524484d00,0x2c41086208430ec,0x2188430e93e931df,0xc492c15c046b2e7e,0x3c7e4c7e8ae3b751,0xdfa4b0af0a67e972,0xf95398f3afd3fe3a,0xf51dbc75e4c410a9,0x124e252041310261,0x50940985124bd9e4,0xa25d4486e026151d,0x12493290490a926,0x525024f6381182df,0xc12c7223a7073853]:=by decide +kernel
theorem a43:Q 688 [0xd00,0x104340a01a00184,0x36d000821b2c8be0,0x410d02830880ba70,0xc52a24a7602359d,0x8f22bf263c03ca72,0x27a913c988215224,0x9c4a40899026144c,0x40985124be3e4a25,0xd4486e026151d012,0x49241242a4928120,0x23075f8258e4488e,0xe70a600a0d00010,0x4340a01a2802802e,0x90fc434d001a2086,0xca0638140821a052,0x5f1710160586e01a,0x8946544941605028,0xc829f0f5847a43fc,0x4bdc9273c53c1352,0x4410aa409c512824,0x9a4379376d416643,0x4290c6a243e0e4a0,0x45190220940a321,0x29387905c23c75b,0xe25ee4939e90df54,0xe4925936d2c365d2,0x82e4915966961ba1,0xb26da586e80c3b3d,0xff21d15b66ba59ae,0xa0034000490da403,0x40031a21a0500080,0xd86ca0490d02830c,0x80b0ee869594d220,0xdc5b254e8a9c268a,0xcb14d22b2c242b7f,0x9848304c6c82c92,0x480292020c8ce11e,0x3a9f64ffb926fb7d,0x217ea1c924802920,0x20c8ce11e3a7f652,0xfb924e7a427d4351,0x5199121028280a3,0x20a6b7c158478e97,0xc4bdc9273d43d20f,0xeca690bf452cda6c,0xacaa6a62b2c53484,0xfa2b2c249249256d,0x20fcc6c54a54a492,0x54a1ac54aa524921,0x69d4ea9243582a4a,0x9435883689241b05]:=by decide +kernel
theorem a44:Q 704 [0x4,0x2a492480490aa0a9,0x24a0a92015b41bd3,0x36f2f36366f20b2d,0x8cf96a2004c54052,0x82828004c4149c3,0x8051c23c777e25ee,0x492de15e92fe44a2,0x11a24921325fc9b,0x26a2a522499a0486,0x352031a090c3f824,0x900000000c96e000,0xc11ce97e1dcf316,0x79c937dbc929d0a9,0xa9248092dd0a854,0x9249208548092bc1,0x4d119a76f9acb37,0x905a0e49f923c000,0xc95e0000c11c2,0x9c3b5e5fef3924e7,0x2497922124a708d1,0x242649f9b2724c6a,0x50518d484925c634,0x124924a152152152,0x4903421521521437,0x247a82c90e9342a1,0x524a0a6a49035240,0xd0492a491042a524,0x4a0910c6a431a898,0xb53063547490aeb9,0x2804924ca4824854,0x926528124ae78118,0x3b3c32c48fe39073,0x853001a000208681,0x40345005036a21b6,0x800410d940c70281,0x4340a0c2202c0b0,0xd14a922085515314,0x4a0262d4c18d5059,0x10c6a431a890ae39,0x2804000100000801,0x168012140850080,0xb429050004200841,0xaec121340123781a,0x8c64571048ee0084,0x1b0400be4e200c3b,0x1eff10c943b0c092,0x4924924859d806b0,0x1312378e448ce2b6,0x2b29802467000058,0x82000160000b1491,0x213408210c0a0162,0x8210c4218149f49]:=by decide +kernel
theorem a45:Q 720 [0x1b6d34b4f9,0x4b3f369b2baed34b,0x2f95957e6d34b1f9,0x5f6121c8f249249d,0x8d036c1a734186a0,0x124ab01bb2aa39a6,0x961f655473426318,0xe49389d2bfec6c82,0x8d84068d30d701a6,0x9acd89c15d74c688,0xaca3426317e48249,0x934366d76c4e575c,0xacb2bbacf62acadf,0xb6249571baaaa319,0xaa33d2b39395d72b,0x2ca2f933e855c4bf,0x1ee43b16f89c25c9,0x849255965565c69a,0x69b0e32e32bccd34,0xd05e32af9b29b2b8,0x6196194d1db8ff08,0xe19406a4955e441,0xaa4a644a09254f8,0x4c9a9931a8635121,0x8af2501b6db0c8bc,0x6836c069a6c22b28,0xd09c15d74c69318a,0x724124c9a1b304f6,0x951f139594ff2b29,0xbca5f293ec55db5d,0x28f924ab8dd55518,0xcd5c4e575cacb28b,0xe4cf8d5712fc3b8e,0xec4fe2722f261249,0x565955974924a1f2,0x41b524948504928,0x3c83428993532634,0x90c4b92a4264ff26,0x2636770498492492,0x4924e249249c25c9,0x2612493917924c24,0x97dfc92612492490,0x5c264f79a4ef8492,0x106d12492484c924,0x924984c9cf092413,0xa84c9bf0924130a,0x249935c925887249,0x8492761209669b61,0x8dcadb352045651a,0x91596684c71be12,0x4924834034000496,0x4340341a0018d940,0xa680049443401259,0xd049301601a0d00,0x340921a68341a0d,0x933e4c706c941a00,0x18dd601409204719,0x609249249249249,0x2442201ac04c499e,0x3906308b04569242,0xa40242a494152490,0x9008b20d359a133,0x64c73794596c062b]:=by decide +kernel
theorem a46:Q 736 [0x14cff22,0x8369124e2520413,0x1026144c40985124,0xbfae4a25d44bf8f0,0x130a8e81204e4933,0xbc92699be4d333a8,0xca92209d4a25021b,0x1486c5021fcf0500,0xb41106e2d92a7454,0xe0969159469a6554,0x7090e5bc26120c13,0x1b232a94a9492435,0x8caa55292490b4ea,0x7549254a1aa4952b,0x4a7f13f8e89241b1,0x99265f924caf2484,0xcc9f263549044034,0xa05041b1506c5021,0xcaf054816bb6991d,0x6c905aa885180d34,0xd608aca32b2b7cd9,0x594dc68fdbc641e2,0x609264d0d8b5530b,0xa49246ea1a633033,0xc924b540d95dd668,0x55663f4928d3d0c8,0xbe52f949d06d5c9f,0xaf729d8ff4367741,0xb084b28950a2a4c5,0x1451659f36534514,0x514362cbfb145143,0x61b94d0db93e1b05,0x86c1603929926379,0x24c5f09935324885,0x902820d8a8362810,0xc7b82a4524882154,0x8a124e485810c6a9,0x31394146354150c6,0xa2431de4a0245220,0x855242662793483f,0x2601c894121316a6,0xc6a82a18d448639,0xc9404987e4a6484c,0xd4cc6cc2e9396c84,0xcc1f34c0f34bff2f,0xbcbdf2124e82d386,0x7a9335331b28fd2e,0x324bf4ee4bb1bf09,0xed92ce34d92492f3,0xa0854a4894124977,0xd0c6a431ab138497,0x5c63547490c6b928,0x924882154909973,0xe4d1abc980724894,0x86352831a890c67,0x9280265c7274410a,0x8924925124924e84,0xcb7e8120b44e8812,0xb4492fcf924f6d1,0x24c96dc9c0344ba0,0x130996bd042a2613,0x926007849393249,0x24944924a04e2902,0x714492fcb9289640]:=by decide +kernel
theorem a47:Q 752 [0xdaed89caeb959,0x7633f7cfceacfbfb,0x6249c6eaa8cf52c9,0xcacb9597433cfcea,0xeae2601f733d987c,0x4e12e4c2492acbb5,0xecf3eba4f6da69f3,0xf2cabc2c960b4d3e,0x3c5650a2b2c2432f,0xf89244123b249240,0x836a49240a092483,0x42a133dfc9a35793,0x1a4c9a35f937aa3a,0x4865dc9526db4d3d,0xbe53d7cda6caebb4,0xd3d3e5679f9b657d,0x2432de492493b7b2,0x7979278f921334f0,0xf3433bfceef1993b,0x7c9d9e4249d2497a,0x700f59099a4279a1,0x9d7e7578e933a7cd,0x3a3cdece7ef32601,0x7731d96784fa4bbb,0xd9b9d5555572b39b,0xaa272fcaab955511,0x9aaae567275519c7,0xf13195f249249555,0x955da58f26717249,0xd099c3e26b2af049,0x249249249249d099,0xc1c9270972492742,0x66ff249bdbc92495,0xf3c92706f2492492,0x5d266f72612106d1,0x24c2492492492612,0x985130904c28926,0x78493db249803c,0x944ba493b09a6ef8,0x259b6cacb3018d8a,0xca309a6e78acb312,0x492493b279f24411,0xa9454c8493921609,0x24dbf249b5f13849,0xb3c6354650c6a431,0xa890ca79280926c7,0x924266bf934d6f26,0x1c922831aa44a04,0x31a90c6a7ffc328f,0x3b40292218d51532,0x2a625049227c5a98,0x31aa0b21316a60c6,0xa8ea18d4ffb864fe,0x768094c9268799fe,0x6a663664759c6653,0x26af925c796bf416,0x9c03d649a9e6a663,0x656f79c763b79a99,0x8d951de71d843dfe,0xf72fd937927ffb27,0xbbb8d354a6484c5a,0x9831aa0aa4410a94,0x4a0431a90c6a0432,0x5e0a014910c6a524,0x4a0910c6a431a898,0xb530635475fe70c9,0x3e6ae809027249a7,0xe13269a5e4d347a8,0xca924d0f2218d4a4,0x4a088635475eb523,0x1a9fdf0c8fe0ae80]:=by decide +kernel
theorem a48:Q 768 [0x59454c592c169a,0x8df8aca369a8d7ca,0xdede090d03e24910,0x48cc932fc928cf92,0x4268c7934d6f2636,0x4a64945fc9099351,0x6f26a1dd46640a08,0x362a0d8a811c33ff,0xea936db2967f69b2,0xbaed3507f959fbe6,0xd34f6f95bc7e1219,0xf7249249daf1f945,0x7c9453c909a27e6a,0x25e6a1de88f6dc55,0xca1be4249d24a7a7,0xf59099a42f9a19,0xffe7e78e93346df3,0x4339bde3f1d2603f,0x739d9ef84de3e4bb,0xaf1f9bbc2d76d443,0xad920b55153350ee,0x301a6b2418dcacfb,0xf361a1d20370cf3c,0x4c124e86c9194920,0x66124a827027f74,0x8a494efe04e5e926,0x77d2080946d2d3ad,0x550ce9248dd40cf2,0x492952a50b41bb6d,0x5a1fd24a3674b2af,0x41b9ebe77757280b,0xdcdf675d2cabd06c,0x212ad78fd0ef78fe,0xd94cab0b5994d485,0x759329a4070aeb32,0x9a76f0aeb090ce79,0x24924ec6edb4d437,0xe5433cdb2b42fcd9,0x5d769a767cad2e12,0x19c7249249d8d555,0x15d60198555015d,0x622330aaaa80aeb1,0x119826337e492492,0xaaaacbb6c9e7acb4,0xd42bc548592c1456,0x58b4d427c5650486,0x6df1248824154922,0x8552480f24a6250,0x4909a11e4d20fc98,0xd9099353269f5d41,0x50c6a24335e4a036,0xda6a0ff2a0de6d36,0x575db2b2afed34f4,0xf95bd9e1219a7249,0x249d8d94c9417c90,0x99a998da09db7199,0x40fc959e4249d05a,0x700f5909a05e6a03,0xe69f5e8077993353,0x31b393decf1d2602,0x7735d99f84f6c977,0x1a68d841a1d30d70,0x1a6b36274565d159,0x669f5e41a1d090cc,0xb920927436482aaa,0xab959ffd513fbe57,0x2aaa233472aae567,0x5f5519c7f13198f2,0x49249555955da597]:=by decide +kernel
theorem a49:Q 784 [0x49329,0x2b52892b524a0492,0x8a3291659689d422,0x3437cf4f87027879,0x870ef0194d24ca4a,0xd4a24ad4928124a2,0x4ca45965a275088d,0xd73d1e1c09e1e61,0x3980f08fa51e52af,0x29378bfbcecd679f,0xd29fc9cca738bd25,0xe0cec10694704109,0x25fbfdf4f3725f27,0x329d24e0d27e0820,0x82082082102c8208,0x40b2082bf3de3e23,0x24f2f26fdf27926f,0xb726fcf2691f9248,0xa32a24028c80a320,0xa5f7c158478f27d7,0xefee49bedf68bfa7,0xf51051991292282,0x80a320a5efc15847,0x8f17d81fee4939e2,0x9e9c1c1a4dc10420,0x5904104104108164,0x1041057d7f44649e,0x1e4e04e4f249cc92,0x993483a8828ca890,0xa3324519052f5e0,0xac23c783ec09f724,0x9cf14f4dfe4d25e4,0x924d24e4d23f9522,0xf09249249249b592,0x492493dbc4d21f09,0x249249a41f13ec24,0x95c3c9249ed92492,0x4fa4930a4a05753b,0x359dff47ff263319,0x4e6f7492490490a9,0x25024046007704b1,0xc8a3dc1ce14d2492,0x4817410231823825,0x8e41cc51de494f65,0x35216b36d329a65f,0xaeb325a90aeab69,0xa797cafb090d0b92,0x4924ec6edb4d45fe,0x568879b4d95d769a,0x8e7cacfbf369a78f,0xcafb204f0d07ce2f,0x37bfbeec6eca6a2d,0xc2d66d36575c96a4,0x2baada69e1f2bec2,0x49249256d35b8c6c]:=by decide +kernel
theorem a50:Q 800 [0x9205199028146,0x64819d350f49bad7,0xf7e3e9f530fb9319,0xcf14f4f1f2292052,0x480832338478f9fd,0x813ee4939e29e9e1,0xe49240a05199014d,0x3f82b08f1f2fb7c7,0xdc9273c53d3dba65,0x2652499519495a92,0x50249449951948b2,0xcb4eea111a25e7c7,0xc3be3c3cc37db80e,0xfcf9248904a33202,0x9a6f0708f652fa97,0xfdc9273c53d3b7c9,0x296c81480a699c1,0x5ba7b897c893ee49,0x39e29e9d9e481466,0x40a49014d2f82b08,0xf1effb89fdc9273c,0x53d3d3a499492512,0xb55a925024995194,0x9951948b2cb4aea1,0x11a23e7bbc3c4fc3,0xcc2730194e49028c,0xc8140a33014d2782,0xb08f1edfb027dc93,0x877e29e9d3e49028,0xcc8140a33014d278,0x2b08f1ecfb027dc9,0x273d847e9d1d2492,0x892b5256a4024934,0x8e2fef088b8a5dc5,0xfee3907385349265,0x2892b524a0492893,0x2a329165968fd437,0xf7a21e7afc34b7c3,0xcc2730194d249251,0x248049268dc08c21,0xfe329714b38e41ce,0x14d5a9249289256a,0x96a492815aa5a95b,0x6d68bd63d3c78974,0x3dd0efc79c4e6332,0x9a49249249265249,0x302f82008c21ce3,0x271c8398a57c929,0xc9028cc8140a3320,0x29cff05611e037f6,0x4fb924e78a7a58f]:=by decide +kernel
theorem a51:Q 816 [0x51051951201,0x41405190535de0ac,0x23c7fbec09f7249c,0xf14f509e30834395,0x35f06032bac931b9,0x5957e41a1cafb090,0xd7392099b1bb1aa2,0xa33225245050146,0x414d6f82b08f1fdf,0x897b926b78a7a847,0x5105195124146405,0x1981bd35af3b58d7,0x8fe7d4d3ee72ef39,0xe29ea0be49240a48,0x146414d6782b08f1,0xfbfb7b7dc93bc7ed,0x37f507e994994926,0x54652b55a9250249,0x951949448b2cb58e,0xa111a26e7ebc3bdb,0xc3cc3bc780f4df89,0x52d912014b414d5,0xf82b08f607fa99fd,0xc9273c53d40fc482,0x96c8900a5a0a6adc,0x15ba7af2fc083ee4,0x939e29e959d44146,0x644a00a320a6abc1,0x58478fcfd81fee49,0xade29ea05d441466,0x44a00a320a6abc15,0x8478fc7d81fee493,0x9ea1ea03d4414664,0x4a40146414e8382b,0x8f01cfb03fdc927,0x3c53d2cbc9228ca8,0x900a0a028c829aa7,0x5611e3eff5fbfb9,0x24e78a7a7cf51051,0x9512014140519053,0x53e0ac23c7dbec0f,0xf7249cf14f4f8ea4,0x4146544805059228,0xc829a9705611e3eb,0xf12f724e1df8a7a7,0xbf4924ca490490a9,0x265281249f781180,0x29c32c532e390738,0x539129204a332480,0xa6a3c1d7f7ea63f6,0x4fb924e78a7a797]:=by decide +kernel
theorem a52:Q 832 [0xa4,0x414b54414b52014b,0x60974d93ced635ea,0x77f236fb9be1ce78,0xa7a61f924902814b,0x414d8f82b74f6f5f,0x91afdc93bc3ed37f,0x50dead4ad492b54b,0x524ad52d49250251,0x2b6dad8bac7a78ef,0x5e8e3a34f8f38ef0,0xe33d37e2414b6240,0x296829b0f056e9eb,0xcbf233fb926b78a7,0xa60f89052d8900a5,0xa0a6c3c15ba7af2f,0xc8cbee4939ea1e98,0x1e49146548900a0a,0x28c829b0705611e,0x463f664fb924e78a,0x7a5e751051951201,0x41405190535fe0ac,0x23c8c3ebcbf7249c,0xf14f4bbe82082082,0x8500182388bfc65,0xc29ce4939c975d48,0x828ca8900a0a028c,0x829a9705611e45df,0x12f724e1df8a7a5c,0xf512823d09da35a2,0xdf4ebf273a73ca72,0xe3a4924924924ca4,0x90304382008c22ce,0x2fdf1c8bedc538e4,0xdf9ea20a33225245,0x5014641503f82b0,0x8f22afb03fdc9273,0xc53d2dfa08209040,0x214411c453e12e73,0xa649ce4b6e4d39e,0x48809a71f4249249,0x49249320241789a,0x6fe13202695fd092,0x6077241347792492,0x4fb8990e2406a057,0x4960ce6b31a28f4d,0xbf26329cb5ea20a3,0x2a24028280a320a6,0xbdc158478fffd7ef,0xee49bedf5f9fa857]:=by decide +kernel
theorem a53:Q 848 [0x99493299,0x519495a925024944,0x9448b2cb74ea1f51,0xf7bd5e1a87e1e613,0x180c57249205028c,0xc0a320a6e7c15af1,0xfd50bebf7f724df6,0xfafcfd457c924814,0xa33028cc14e9b97,0xa4fd6bc7f204faa0,0xfdcdf6f7dbebf3f5,0x14f2490281466051,0x905371e0ac23c80f,0xebf7f724df6fafcf,0xd44fc9240a051981,0x46414dc782b08f20,0x2fafdfdc937dbebf,0x3f512e9249256a49,0x4092b5256a5024dc,0x38bc7c23de2a0718,0xb38e45f6f2fcf4ca,0x4932a3292b52b528,0x124a24a245965b7f,0x50de3f4ffdeaf0df,0xbf0f30df6e03bf3d,0x32926532a3292b52,0x4a04928928916596,0xddd4378fa3cf7abc,0x34fbc3cc37db80ef,0xcf4ca4ca4a3292b5,0x24a0492892891659,0x6dbd4223477ef578,0x6fdf87986fb701df,0x9e9949949265256a,0x4940925125122cb2,0xdb7a84468ebdeaf0,0xdfbf0f30df6e03bf,0x3e49240a05198146,0x414e8782b08f01df,0xafdfdc937dbebf3f,0x4b4e924924a24900,0x9368e0462f57193f,0x8a7bc722fb797e78,0xd841a9efd06c3124,0x806e56418dca816f,0x20d4b3e8486cfc90,0x4cd0dda1b8532491,0x209466405366e0e1,0x1ec9ff53cfb926fb,0x7d7e7e558d40000d,0x44d4f3cd40004944,0xc2eb3519815e0494,0x4d4bfc10866b65e0,0x9260928b55b45aa2,0xa33225005050146,0x414d6f82b08f237f,0x897b926b78a7a627]:=by decide +kernel
theorem a54:Q 864 [0x148945125191028,0xc82a0c75b07fd52b,0xe25ee4939e29e09a,0x8828ca8900a32028,0xc82a0bf056c1ff21,0x1fb00fdc9273c53d,0x33ba8128ca890814,0x64149c3a905c23c8,0x43e25ee4939e29e9,0x9bd4414654480519,0x146414e8b82b1af,0x20efb57b924e78a7,0xa657524519512014,0x14051905270e0ac2,0x3c837e25ee4939e2,0x9e993d4414654490,0x5050146414df782b,0x8f20bfb03fdc927,0x3c53d46fa8828ca8,0x900a0b228c829be7,0x5611e415f604fb9,0x24e78a7a8d71849a,0x1ca59f180caeb20c,0x6e56a4f9b0d0e57d,0x8486f7c904cdbdda,0x15248a32a40a0519,0x8146414deb82b1af,0x548f897b924e78a7,0xa65f524414654480,0x519014660b74de7c,0xed635e413f547fb9,0x319cf14f519f2491,0x4654480505014641,0x4de382b08f208f89,0x7b924e78a7a8c791,0x40a33224028280a3,0x20a6f1c15847903f,0xc4bdc9273c53d35b,0xc9248140a33028cc,0x15e9bbfa51d6f720,0x6faa37dc98ce78a7,0xa8bf92481492020c,0x8ce11e40bf5fbfb9,0x26fb7c53d45ba492,0x4ca492b524a0490a,0x92b528126edc1ac0,0x23e2a2f0cb1c839c,0x29a4ca6524946525,0x6a56a50249449448,0xb2cb75ea135d44e1,0x384970f3098c062b]:=by decide +kernel
theorem a55:Q 880 [0x1b6,0x10601e430d762490,0xdcac831b95ab3e4,0x8352ef95f6121c57,0x241336f7690e148d,0x40000d44c2eb3519,0x80049441acd46756,0x38024a15d4c7c198,0x90839ae278249824,0xa2d56d16a9105195,0x1201414051983fd3,0x88f3b58479217d55,0xfee4c673c53d363c,0x8828ca8900a0a028,0xc829bc705611e483,0xf12f7249cf14f4d7,0xe365841a1c30d701,0xa0a76915f4565d15,0x946372b20d0e907b,0x870fe26313b0a748,0x70a6488296c8900a,0x5b077a70de76b74f,0x556f9207dcdf0e73,0xc53d357a494ec046,0xb433ea97e4c75579,0x4e6a79249146640a,0x4814660e74e17d2a,0xeb5ecf90c7d553ee,0x72ef39e29ea39d32,0x90a994994a3295a8,0x54928124ca8ca4a2,0x45965c2750dece8f,0xfa17f0d53f0f30e5,0xde03e58c20d0e570,0x4fc35c06829daa97,0xd159745651a19068,0x74837c382f131b51,0xfd853a43853b5db5,0x4cf52fe575cacbb1,0xa8dea1f5704fc31f,0x6a75e9b7c6eaaeaa,0x3f5aa1e3c7cacb95,0x97434c3d2deae845,0xe0d7747dc0fd4a7b,0xecf47fc2ad4feaab,0xaaa0356a77d73475,0x224948928c881405,0x380eb1af54df897b,0x924e78a7826a20a3,0x2a24028c80a320a6,0xffc158d790b7c4bd,0xc9273c53d34fa894,0x51210280a905c23c,0x857e25ee4939e29e,0x9a5e48a32a44a00a,0x331df8c68519833d,0x37ef82bac6bc84fe,0xa99f5fae6339e29e,0x9a1d24a760235a12,0xf52ff2633194e67f]:=by decide +kernel
theorem a56:Q 896 [0x1a69a68,0xec6728ce5ad3cd34,0xd0582e9bf3653656,0xb05ca0394d1dc25,0xe032182e551c92b4,0x79269a621c908721,0x3300e580b21c9a66,0x9cc439a6988709f4,0x9c4326b3f26b3706,0x249249249809249,0xacbc980924980926,0x127249f612430492,0x301001000026b17,0x27a100480202d09,0x8a242450c41a0018,0x8104c4d108351c6b,0x1fac3c1b2518802b,0x7369b710564e041,0x2308f8820452095,0xabfe057510410412,0x28acce91459409ad,0x24f558358f83c826,0x304560a2d249240a,0x4ad495a9004106b0,0xab158b8658e418c9,0xa9a493290495a92a,0xbdd40ae924824824,0x5667509ad23f55c3,0x587c3cc26345d4d2,0x492412041ac1cc04,0xc32c722aef24a692,0x4aaffabdd2c19c1a,0xc1cc608e2b071c8a,0xb9c5653abfd20082,0x9021008020e44e81,0x7d1193823924b27,0x926adf2456496d25,0x57ba492092752052,0x493a12410391383e,0x88c1782382d960be,0x41756bf23e831577,0x80055ce0082000b0,0x160905d5bf56b88,0xb21ed5e002c0244,0xc4d02084310404fa,0x4c48296a88282a40,0x296829c67056d39f,0x5e5f922fdc9273c5,0x3d36fa91052d9229,0x6a8900a0a0a717c1,0x58d7b9c913ecf3c9,0x39e29e9b5d200009,0x2085400061ae14e2,0x43f1973924e726cf]:=by decide +kernel
theorem a57:Q 912 [0x8d4000488000,0x5802bcf00578f091,0xd419021a8044884,0xc02bbf00000b0090,0x5812bb7000002002,0x86a0142fe27b0,0x2000080000919,0xc4021a80a0000b10,0x86a0e80a17713d8,0x15cf8ae5c410d0,0xc815d780055ce2d3,0x9e2426802ba71043,0x6b57ad3c3a23d710,0x4343b107c2de27b5,0xa3d67fee15e03000,0x8001000010d4020,0x162010d41dc63c4,0xc63e00002c000b04,0x810d41900573e001,0xd400400021a808f,0x3e086a859c4f6000,0x20da002010a00000,0x83b4000112048040,0x5a0c920802b97004,0x1368f0c815b78000,0x2c524484d0002c41,0x2b5f0016208242ae,0x210c324fa480002c,0x4810d000402000,0x8334020440648041,0x221041209a512080,0x99a1571313a43407,0x40ae3c000b00015c,0x3812b7f405000013,0xa804001066804018,0x57c4062922da3d04,0x2c926824d289ab57,0x120821479a6218ac,0xdf4241a01a003406,0xc40e806800610d02,0x800410d96b4f0281,0x4340a0c2202c330,0xdc0315bb800015b7,0x8821a2d0002c120b,0x101643ad9c000162,0x9226268058821a19,0x2613f10164326964,0x8cc0068340020868,0x141a0d000c21a050,0x683402c02e4a0160,0x410d02830880b02c,0x3700e49256bf34d2,0xc8756af249086432,0x6621b4f405c21cd3,0x4b017a1309bcc436,0x9e69c26b2f254789]:=by decide +kernel
theorem a58:Q 928 [0x2,0x492492493292875e,0x7601ac04c585e390,0x7315ff8aca692492,0x51242a494081ac04,0xc584e19639073853,0x4924924924994926,0x52481873c100d602,0x60963907315c7925,0x3492492492152492,0x141050118098258e,0x41cc570e494d2492,0xb52495a924a1bf9d,0x806b160f8098e41c,0xc56efcb29a492492,0x4280474c5e5e2363,0x907315b792534924,0xca49249949436f3b,0xd60262c171c839,0x8afdf13f29a49249,0x24280408c04c607e,0x3907315f79253090,0x3584ec0fe45673af,0x5c56000100043400,0x2c0712bdf4000a1a,0xf13d89d7afef26e0,0x1a3f85b3fa00086,0x80057de257ce8001,0x170405a249249,0xaffc00002c120,0x43400068fe020c80,0x80020cd00a1a713d,0x8800b67f08508001,0x1a257be800143,0x3e202d44e20c8240,0x15fb80057de20868,0x6400580002c52448,0x4d0002c12202c872,0x2f8058821a1d2619,0x710164326f672406,0x2be7035033825,0x7be0000b0592200d,0x80581a805c10130c,0x7884304e12e480c0,0x6c169384d7ae0130,0x1201249249201309,0x1800980900b0493,0xe924c30e4924c261]:=by decide +kernel
theorem a59:Q 944 [0x49,0xa9248048549282a,0x492092811641a233,0x426692cde4765b01,0x8ad24ca4ad4ad453,0x295a926a5d020a49,0x229949965a274533,0x88d27749be125c3,0xcc39838eec9f4924,0xad49249248504100,0xd63901319e78398a,0xf3c929a49240a408,0x358398098658e457,0x8e494c0000108400,0x4880006880b4001,0x168910168982428,0xa4a492492492152,0x586bcec0118098b2,0x5c720e62bbfc63ca,0x6020000000020009,0x1bc01a806c020002,0x881c201b89c12140,0x50924924924943ff,0x3b03a62c8f09338e,0x41cc575fcb29a492,0x492167601ac04c58,0xde3915d38b21c565,0x349249249287de76,0x6b1e0262c7f1c83,0x98b01f13f29a4854,0x9329941242a49449,0x265449048b2a1d63,0xd25f09c363bc3cc3,0x7c380f13f0001210,0x8002c6f006a04,0x30000287bc21a8fc,0x4e090a0284001623,0x8b0fc0d46304059a,0xac1cda75c41633,0x88f9c0d44304110b,0xc3ce20b17f1f77d9,0xec0f01c018b15cdb,0x13e0492492492652,0x8f7d24c8877f0570,0xd60262c4717eb83,0x98ae7c5653492492,0x4ca48513b06b0131,0x61f8e41cc572e2b2,0x9800d00010436900,0xd000c21b6800410d,0x96c3702810436579,0x814184405d380629]:=by decide +kernel
theorem a60:Q 960 [0x1a0,0x2086d201a001b5,0x10db4002086cb673,0x8104365798141844,0x581700c52921524,0x90090a9250549251,0x24022c83446684cd,0x259bc82cb6031580,0x1a0410d96cdf028,0x68a001b510db400,0x2086ca6d78140821,0xa0506113d02c3452,0x8200008011287,0x204280405a0284,0x6803010d40500,0x41008449fc20104,0xd00d36cdf001a04,0xe8068006d44340a,0x10436536bc0a04,0x10d02830880b0ec3,0x43b249269a586e96,0x4922a339a5c61b4c,0x9a6961ba02039887,0xdd34b35caa49949,0x256a29956ab524d6,0xfa0414926514ca4c,0xa2a111a56f1b8497,0xf30eac7766b9a6a,0x4cd35e70e32e32bc,0xd6669b60fe34ef9b,0x29b667c30cb0ca6c,0x43eea7c2038407a8,0x340029a001043650,0x1a31a21b2d98e00,0x1b510db40821b2df,0x4e05471101605c33,0x14a152492b50490a,0x92b54492512412b6,0xac74c7c7b3f4abc2,0x78f38df0e33e5a49,0x24928925021a638b,0xe3c46c597e390738,0x5342a4ad49296a56,0xa15256a96a492812,0x895b6d751d634bc7,0x29f4a9e378f38df0,0xe33e5a4924ad4924,0x94092a5281274fc5,0x2c5f1e129f165b8e,0x41ce14d5a92b524a,0x5a9256a96a4a94a0,0x4a256db5d3758d2f,0x1bcbecaf8de3ce37,0xc38cf96ad4924952,0xaab5249361e81052,0xb5558f4f1bcbd28f,0x8de3ce394fd8eca7]:=by decide +kernel
theorem a61:Q 976 [0xad495a9252d492b,0x54b5254a502512b6,0xdaee7ac6978de5f6,0xb3c6f1e71be1c67c,0xb492b55a9296a495,0xaa5a92a52812895b,0x6d771d637f7e3cda,0xbf6abe39e7e27319,0x94d2492652492493,0x2924ca0624704035,0x8098258e41cc5aee,0x494c5205a7fef571,0x67f8000db178803b,0x5bd2cf0c8a45ace2,0xc6c0a2d5f16d5701,0x302ea91e52001840,0x1da9f6a38740c243,0x69ffa1d2623f783d,0xdb713d0eef700d24,0x92652495a925024a,0xd495a94093b5e0d6,0x1317169b8d58e41c,0xe14d26532924a329,0x2b52b528124a24a2,0x45965da7509aed2f,0x9c3ab87984c6031,0x5a4924ca492b524a,0x490a92b528126ed,0xc1ac261e2d270cb1,0xc839c29a4ca65249,0x465256a56a502494,0x49448b2cb75ea135,0xda3e1384970f3098,0xc062b4924ca49248,0x5492641040118098,0x258e41cc5a2e494d,0x32932924ca8ca4ad,0x4928124a24a24596,0x5d9f5088c10fbd5e,0x1bf7e1e61bedc077,0xe7a492495a12765c,0x6efe12ff16878ddf,0xc6e4e3a0797e7a49,0x24ca492b524a0495,0xa92b52812763c1ac,0x25ee2d07167b8e41,0xce14d26526528ca4,0xad4ad4a049289289,0x1659761d426bb3fc,0x270d9df0f3098c06,0x2b18d9ef6778341a,0x3118c2f318cc4078,0x2781881881b151cc,0x406001a41a818408,0xe38bafe209924ca4,0x924ad4ad4a049289,0x289165426bd8bfc7,0xf24f0cce1e37c06,0x2b001a0d14034082,0x1a68006d44b40a0d,0x68d4432506c940a,0x6d99e04100308820]:=by decide +kernel
theorem a62:Q 992 [0x20061,0x21005bee001a096f,0x7a080520028b71c0,0x38d710434320597,0xe00a00baa5712134,0x2086dbcf6ef814,0x821a1d262571016,0x5dee01a4924854a,0x24ad492810358098,0xb75c601e39073853,0x34018080b4000,0x1001096e7a131402,0x89249256a51256a4,0x94081ac04c5b8e2d,0xbf1c839c298b6fc1,0xa0d18e518c66203d,0xabc003118c304c61,0xc20b6dc082047,0x11040924944a206b,0x131c6b8e45c720e,0x732e7924964d8a8f,0x4a0b9245759a586e,0x86c8aed2c374061d,0xa23790e8adb34b35,0x490a924804854928,0x2a492092011641a2,0x33426692cde4165b,0x18ac0a89d0140b4,0xdc0005a4e0435202,0x800201a410a90590,0x20cd098a01e070a,0x402d2f000168f811,0x307480a000806904,0x2a0850b2106684c5,0xeff85224924ad4,0x92b5249281254a50,0x24efb8a58be3c265,0xe2daf1c839c29a49,0x256a492492a52812,0x54a5024ef78bfbc7,0x2132716d38bfdc1c,0xe14d24ad56a4a256,0xa495aa5a92a52812,0x895b6d779d637f7e,0x3ca66e98fe39e7e2,0x731994c0000a81c0,0x92d7400b2bc0034,0x121005b5e00b69c0,0xd04b67d09ea01ddf,0xa414816d0f16838,0xd4886db2e1914,0x8b2dc58d8140a026,0x5d523ca64268006,0x10db63ed87028184,0x36d7f798749893de,0x17775c4058771ba9]:=by decide +kernel
theorem a63:Q 1008 [0x1a68068104365000,0xda8968141a0d36fa,0x71a8c64b06725029,0xb667810400c22080,0x1a6dd1e000681043,0x65068345d0e31ca3,0x68006d4436d0208,0x68151c44b99c5cbf,0x6629178a7b9fc51,0x4516e1fb83edb737,0x5145b9dee6f198a2,0x8b633d64f547d50e,0x2c7ef1cf9b8c50ef,0x23e3248038039a60,0x190f4b3192456697,0x33e01c364d34d2c8,0x4101c9080f4c0355,0x46001088416db020,0x9082c0068c458be2,0xa7f105cbe2186e57,0x6810400c3727dc8,0xe0d0627f12101c12,0x4803915b660190f4,0xb31924576833c038,0x6c8acd34b2104060,0x378fe69807215547,0x68006a00d71c31e6,0x9a8cc0006a0d5751,0x520494679338366,0x825c7e6dc6e0d061,0xd02aa3b40141a000,0x20868140345000da,0x886da00104365031,0xc0a0410d02830880,0xb02c345292499492,0x921524ca50249e2,0xf02309a38658b8bc,0x720e70a600a68340,0x410d940a01a01a,0x2802ea9bc434d000,0x821b2dc4e0502086,0xca0525e27101605d,0xee019a6c38a8f195,0xe7fb34dbe9ec47c6,0xa6736536e1f863ef,0x865c99e194d79c4d,0xef0fc2038407aa00,0x80010a02004b85,0xd00242811076a010,0x1680a0a00084630c,0x12105802c3f03518,0xd4be20b83c010836,0x801899c4018911b,0x8864a21812493292,0x41242a4994a04a25,0xf023099f8258e45c,0xe0e70a610140b75,0xc018086a000412c0,0x96ffa0805224924,0x928925021a638be3,0xc04c5bee39073853]:=by decide +kernel
theorem a64:Q 1024 [0x126532924a3292,0xb52b528124a32928,0x916597a1d426bbb5,0xc27092e1e613180c,0x568515242a152152,0x90a2a150a836998,0x342a150a9252948,0x542a91dd0a0d42a4,0x122ca00534034082,0x1b28068ac3000da8,0x86da0010436536bc,0xa0410d95e605061,0x13d02e018a4000d0,0x2086cb66f8068a00,0x1b510db4002086ca,0x6d78104365798141,0x844f40b806293586,0x69a6bce1c65c6579,0x9a69b647e355b9a6,0xd99ef386196194d8,0xabde7f86585e72a8,0xde6001081048487d,0xc3818802c8715578,0x868f4001d8609080,0xc0824205062a7121,0x8642294924925124,0xca494090358098bb,0x3c5d5e3907385300,0x340921b2f6fe01a,0x18d10d0280048e,0xc30d940921a05061,0x90061dd0d2924994,0x9249250249949329,0x409279dc1ac26be2,0xec7174f8e41ce14d,0x26526528ca4ad4ad,0x4a04928ca4a24596,0x5e6f509aeebf09c3,0x74bc3cc263018ac0,0xd02086ca001b51,0x2d028341a6bcc6a2,0x192c01814db33c08,0x200611040851721f,0x492152090a2a150a,0xbd4cc01a150a8516,0x569252948542abad,0xd5d4e0d58a4122ca,0x84082420b0058,0xde06a31aa5c4175b,0x802106c100314b88,0x30ec8a3c421d860,0x1a310211088242,0xb1757834003082e,0xa70688728c432101,0x810400c224221824,0x925936d282e49159,0x66961ba1b26da586,0xe80c3b451f21d15b,0x66b35d40068c4084,0xd089090c5d3f8dd,0x2e0d000d20c41a21,0x10c2f310c8406061,0x30c2f2b88243a1]:=by decide +kernel
theorem a65:R 1040 13 (p [0x24854925,0x242a49415249049,0x8b20d119a13349,0x66f23b2d80c560d0,0xa6800410d94034,0x2086cb6738006d,0x4436d02086cb7d38,0x151c44058170cc52,0x29a0d00410d95,0x2df00003086caf30,0xd036a21b6810436,0x5bbbc0a8e2258c0b,0x8662901000200000,0x10202c0010963426,0x29108328a069a001,0x4340006d4402834,0x1a6ddde3516392c1,0x9814d95810400c22,0x800068340020868,0x141a0d000da88681,0x41a0d00b06c941a0,0x410d02830880b02c,0x345324b2c9269a57,0xde964922a339a567,0x4364d34afbbb9e1b,0xa020398870dd1551,0xcd7434d34db85edc,0xf946729b5e69a682,0xc17567d58e6ca6ca,0xc160b940729a3b7a,0x7c0643365d643659,0x2c934d2bef492591,0x519cd2b3a49a695f,0x7773c3740407310e,0x1ba2aa39ae924904,0x1248a09886209886,0x20042141101a69a6,0xbce1c65c65799a69,0xb64be355f9b29b66,0x7c30cb0ca6c56ef4,0xbc32c32ea9949949,0x256b2db7a2994ad4,0x9378e81052491493,0x28a84469b7aae125,0xc3cc22b1d96d2493,0x2924924a0490a926,0x528124f4783584d9,0xc5dbe19639073853])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32))))))) (A (A (A (A (A (s a33) (s a34)) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40)))) (A (A (A (s a41) (s a42)) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48))))) (A (A (A (A (s a49) (s a50)) (A (s a51) (s a52))) (A (A (s a53) (s a54)) (A (s a55) (s a56)))) (A (A (A (s a57) (s a58)) (A (s a59) (s a60))) (A (A (s a61) (s a62)) (A (s a63) (A (s a64) (s a65))))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=h7 B p10u2d2 p10u2d3 1053 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d2 i n:=d1 Cp10u2d3.safe ok
theorem a0:Q 0 [0x9,0x4272aae594627187,0xdf630bbec60f9460,0x77d8bff2ca13945f,0x77184dc6ab17bc5e,0x7942728bbf1b8db8,0xdc6fb109df61ffca,0x1ebbee50c7c1d704,0xfe2d7041dc605fc5,0xaee37d812e023807,0xefb175c5cf171c5b,0xf16dc5af169c59f1,0x65c58f161c57f15d,0xc56f159c55f155c5,0x4f151c53fa5c6c4c,0xf127c477107c5371,0x4bc317073c137149,0xc51f145c50f14814,0x1a0d068000821a05,0x69a130683456183,0x40a0f605c2838a41,0xa0d07b06c941a001,0x436513fc0821a05,0x4d838e21ec06e1b8,0x8602605027b8004e,0xf001ec1b04139c3a,0x2060f62c3be05028,0x3d9ec26051a8b2b0,0x7b144df4d89ae206,0xf60d821edc62,0x6780d83d9ee080b0,0x1b4d861e21ec06cf,0x7083c718131e02dc,0x708780deb6b87b4d,0xaec04c0a04bf00d0,0x25b8004104af0e88,0x183d8b0ef83d9ec2,0x60d1586050283d81,0x7094e29068340020,0x87b71893e0378497,0x97c3dcbe80d9ee,0x10707b3dc1016036,0x9b0c1c43d80dc3de,0x21cb65325924b22b,0xb4b0dd2c365b25a6,0x18f94cb638e52aca,0x247890f2dd2db0c7,0xc36d11fe4934d2c3,0x74afb11de1b2619c,0x45fa586a6c1bfd9c,0x70f79c7017a555a7,0x2e4f4b2acf4b2dac,0x520502378068119c,0x308430e8a408be,0x2c6c08ae227888e0,0xd158629021f8a21b,0x809817085f290683,0x40030843109c41f0,0x1b020b9ec40f0097,0xcf65f406c037c981,0x867117c2187efe80,0xda6c2ff06dc1af13,0xd01bdee21c961b25,0x924b269a586e961b,0x3592cb1b929b0cfc,0x9638e1aa880f3586,0xcac3924d34afb0ff,0xe1ba586c9a07ef0d,0x95669b065e671c05,0xe71c3de95569e955,0xfbc1a0506806834,0x20868141a0d158,0x60d35860d068ac30,0x7b02e0f9c520d343,0xdf06800410d943d7,0x283d83dc94006e0,0x410d95669b063c43,0xd80dc3710d36130f,0x3d561e3877e4876e,0x1d7a6c3a72439f4d,0x921cba6c38f0e1c3,0x7f0ddc36f27d4dc0,0xd361b3c0e369b81a,0x6c35f4d86ae1309a,0x6c34f81aad361a38,0x67e19ba6e069b90d,0xc26134d9ed56ab4d,0xa6d36197a6c3274d,0xa6d36e34d9a9b5d8,0x63e18ba6d769b0c3,0xd36183a6d3617fa6,0xdc69b3da6d769b9c,0x9d371a7824e9bf40,0xfff536bb02be3cf4,0xdfa9b5d802f934df,0xae3f5376b90ded61,0x7b84c2ef5585ce16,0xf85ae167858e15f8,0x56e157854e14f852,0xe147850fe84fe130,0x9dc26f8dc6c26709,0x84be12b849e12384,0x7e11b845e13089c2,0x610faac217083c20,0x707fc1f707bc1e70,0x77c1d7073c1c7f41,0xbf06dc1af069c19f,0x65fd063e727023f,0xd003f26003e4c187,0xf417fb58a40a0177,0x3402de0610861,0xd148059c58d8140a,0x15f055c14f068ac,0x301302e051e52003,0x41a06108609f826e,0x360d00978184058,0xdcf65f406c01fc9,0xa6e34f049e7a037b,0xdc438138ab808fc9,0x24d3022f3dce386c,0x71c71b8e371c71c7,0x1c6e309c71a6c10f,0x8e387b71c3bf249a,0x671c5ae083c3de71,0xc364d338e1ef38e1,0xa9b03fe43db8e10f,0xce34de4f38d3607b,0x80981401de000680,0x39c01be20806b874,0x1ec1ec5877c0a050,0x7b3d84c1ec1ec587,0x7d3606783d80353d,0x818e0d07b1043db8,0xc0bf01b1a83d83d8,0x8202c06d3605b800,0x7d36057887b71c21,0xf0f69bb5c964b259,0x249b6961ba586c96,0x4b2c6e4b258e38e3,0x565029c09f92c365,0x9c9269a57d812f0,0xdd2c364db4b0dd2c,0x3536047ece387bce,0x387b57272e4f5bad,0xc043ed93795d700f,0xeacb9569e01eb700,0xef6c6f5bad4d84d3,0x6ab5406f017c0675,0x405fc6da13d93795,0x94057013f1aacb95,0x69808e01fe21a6f2,0xb2e00dd5972ad3c4,0x34dc86e017804f80,0x1f4d802e007800f9,0x37934ddad5c9cb93]:=by decide +kernel
theorem a1:Q 16 [0x68141a0006834d2,0x59c0821a0514834d,0x8d834d6183d81710,0xde29001a0d3495f0,0x2086ca2bb8140821,0xb2acc0a3507b92c2,0x55c0a6b6d3613388,0x7b01b86e218341a0,0xd028340068104340,0xa0d06834f64a7837,0x1a4a3927e0d86cab,0x306834561834d618,0x3d81710ce2900082,0x1b28ade0502010fe,0x1a0535269b097c43,0xd8761b8062b0c561,0x8ac3145158628b68,0xb28a2b0c5618ac38,0x77c262b0ed61926e,0x4978ac395870cf8a,0x28a2da2ca2fb8a28,0xb68a21bcac315861,0xaf84ae2b8c596d01,0x304938247c000917,0x350487c109071e8,0x3d83d9ee360f60f6,0xf67b88fd3642f83,0xd800f606a0d3d91f,0xf043db8c56710307,0xb03507b821ec40d3,0x61ab887b71fa2069,0xb90dd3647b8819ee,0x10787b4de4c11de0,0xd0ab028239c00041,0x8df0c83d8341ec1,0xa9b3d91ae4678361,0xedc7e83d83d8b0ef,0x8140a0f67b88fd36,0x42b83d800410f6e3,0x157c3a041210ea6c,0x34f10f61d3dc68f0,0xf69bc9e231f117f8,0x8b7db26f2bae565c,0x457914e44faa44be,0xf7111f888721fc87,0x7c437e219d3642fa,0x6c857c68e7e39bec,0x9bcacb95971a4279,0x8ea8cce2f78aafb,0xd4de565cacb883f2,0xdc82f57dd393a6c,0x347093c247c9b90d,0xd36413a6fd4dc79e,0xafb2faae4d5c9903,0xf93205c80f201c7f,0xf1fdc7ef1f9c7df1,0xf5c7cf1f1e18f1ef,0xd563dbc29e3d78f4,0xe3cf8e5e38f8dfe3,0x778dae3678d7e3cb,0xc31e3c7b0c7878d8,0xd4e32f8bce2a78a0,0xe26b894e247890e2,0x178eff0c78eee3b7,0x8ece3af880e1f386,0x7e19b847e11b828e,0x3ab84c74f55821e0,0x67814e04f80bf387,0x80bf38784c1a0d14,0x8a41a00024868141,0xa0d068341a7b1d1c,0x1b0d97d1483698d8,0xa4520f60f78d1cfc,0x737000821b28a8e0,0x50248681536117c8,0x7b10386e019b9314,0x8141a00341a0d020,0x86814520d1586050,0x283456183456183d,0x8170e5e29069a041,0xd94657028104340,0xa0f60f7250393c36,0x559814d6da6c2171,0xf60370dc4314814,0x1a0d068000821a05,0x6d213068ac31483,0x45618140a0f605c3,0x8f8a41ec1b2506c3,0x651c5c0a6b6c1a68,0x104365193c0a0410,0xd02a6c20f10f6037,0xdc430130281c3c0,0x3d83608383874,0x40c1ec5877c0a050,0x7b3d84c0a358184c,0x1ec5877d3637f881,0x800dd6087b718c8e,0x36003d836080b01,0xb4d865e21ec06cf7,0x83c7181bde1edc7,0xe80deb083c3da6d7,0x629028341a0d0001,0x4340a0d34260d15,0x862060d158605028,0x3d8170dde2906837,0xdce0d86ca36f814,0xd6d800dd6086ca31,0xf8140821a054d864,0xe21ec06e1b8872d9,0x6c964926da586e96,0x1b2d92db1b96cb63,0x8e40d5946d71b3e5,0xba56618f86db1b92,0x4c6cba57d8c6f0d9,0x36d2c374b0d4d840,0xfb38e1ef38e1ef4a,0xab4e5c9e96559e96,0x5c98a40a0d068340,0x410d02834d1b1c,0x1a2b0c520d158605,0x283d8170d7e2906,0x8341a7b1adc1b0d9,0x46af029adb000c6c,0xb0d9462f02810434,0xa9b07fc43d80dc3,0x710e6b2592c96493,0x4d2c374b0d92ea13,0x92cb1b9ac9638e38,0xd51a9e6b0d958725,0x92c71c973ee4b0d9,0x44ff934d2c374b0d,0x4d83cf338e1ef38e,0x1ef4aab4f4aa8d3e,0x69a68d2e68d1e69a,0x3438cff280e519dc,0xd499a3379a29fb0e,0x3669a7b3d8cce32f,0x9a6a4d8668cae68c,0x9e7b191cd18fe518,0xdcd18bcf67b94872,0xaccd6daec1df21b8,0xfd3dc20f2acda793]:=by decide +kernel
theorem a2:Q 32 [0xd34b,0x6f068341a0d3d96c,0xe0dc696be5ab8361,0xb2969e0d35860d00,0x1a040523c340a6a4,0xc1a0d15860502824,0x9c0b88bf14800410,0xd945c7028104340a,0x1e785de27a1d86e0,0x18a40a0d34034082,0x1a0506d213068ac3,0x6d213068ac30281,0x404c0b8817148341,0xa070f06c941b0d94,0x697029adb068341e,0xc1ee4a0b4786ca33,0xb814d6d8104340a1,0xe385ce27a0370dc4,0x334266b0cd34ae72,0xb7ca9f94a3f94a1f,0x3526684cd2cfd865,0x9b9ac3358648f84c,0x8e755916e4079a13,0x34d2cbcb2794b1f9,0x4b1717fc58735b62,0x7b897f288df2accd,0x6d877e16f82ee08f,0xfa077c79f2fa043e,0x4c52684c0a6b0c1a,0xd07b06c941b0d94,0xb0f029a93148141a,0x6800410d028a41a2,0xb0c0a0500b02e201,0xc52001043651a3c0,0xa0410d029216b880,0xb0ec3700c5205068,0x69a0410d028a41a,0x2b0c0a05068ac306,0x8ac301302e1ffc52,0x341a0410d945bf,0x28104340a0f60f7,0x250583c36559814d,0x6d876e16789e80dc,0x3710c1a684c0a6b0,0xc1a695fe0d07b025,0xbe2bdc08cf0d94ae,0xf029a9314814d618,0x34d2b9c034d02086,0xca50b814520d1586,0x5068ac301302e1f,0xdc520d00410d945b,0x702813bc49443657,0x98143af0b1c4f43b,0xdc030130282b7c0,0x24df90fe0850787,0x404c135e2c6c0a05,0x48b84c26051ac0c,0x260f62aad363f788,0x180003d836083438,0xc4e2d780d800f60d,0x8202c06d361d389e,0x80d81bf1e7c0e3c1,0x5af176e3f406cd8f,0x3e7a9b5d809959e1,0x3029ac305639a55f,0x8341a04b7c55b805,0xbe155f2954e19039,0xfd0130282a7c0024,0xdf90fe0850386404,0xc134e2c6c0a05013,0x2e1f9c520010419,0xfc61f169c3a04121,0xe921cf89e8767b8,0x72d96c96492671c,0xf7fa586cb64b6c6e,0x5b2d8139035751f7,0xc7d796e959863e1b,0x6aae4934d2c374af,0xb167e1b22bb4b0dd,0x2c353615fec1c7c3,0xdef62ef4aab4e5c9,0xe96559cd75c982a5,0xca8f2a1c0a6b0c14,0xfe694ee0d068119c,0x14de53394be016f8,0x52bca52786407ff4,0x5205291e14f051f8,0xce39efe00ca37,0x27fc322904cf8b1b,0x281404c0b87cf94,0x8006100630b8b2e1,0xd0309087490e5c2b,0x70abc4f43bbdc039,0xaca1392c96492c9a,0x146f0d95673592eb,0x1b92c9604e2ad51e,0xbe6b0d9587249a69,0x5f6307c374afb17f,0xe1b269a586e961a1,0xbb852f3022f00d7c,0xe387bd2aad3d2aa5,0x179a5139ac334a1f,0x34d34a17283ca079,0x4064ff9a6932e69a,0x48391be44b8f4e69,0xa93619a68e0e6ca6,0xca33b93ee2c39adb,0x139c4af94872accd,0x6d86de14790c9eff,0x49e7841e559b4f26,0xd34260d349df068,0x341a0f600e792801,0xfc1a0535860d0001,0x4365598341a2b0c,0xa0501302e1e7c52,0x104365181c0a04,0x10d029214389e876,0x1b80629068340341,0xa00104340a0d3586,0x290683d83de223c5,0x20010436519bc0a0,0xd068d41ee4a0d029,0xadb020868153613f,0x887b10386e218341,0xa29028341a001043,0x40a0d06834f64eb8,0x371a4e7938e0d86c,0xa4df834d618340a0,0xf605c43f8a41a0d0,0x7b06c941b0d9453f,0x29a930208681536,0x13b887b0ec3700cd,0x26dcd36366b0cd34,0x9af269e5267e5265,0xcd959a69ec98f349,0x8725fcd9453f25dc,0x96f36366b0cf71b3,0xdc3be44390ee6c6c,0xf67b9445f96966a4,0xc36709bc16771d2c,0xf71a3cb4b01de3bf]:=by decide +kernel
theorem a3:Q 48 [0x124ea499499,0x4ea64149329232fd,0x275324929249d4e8,0x293ae829d04769d0,0x588c1bf0982c960b,0xe4162b05fabb2da4,0x9d49d4ca49d4c829,0x265196e994994657,0xa649253a9d493a9d,0x5275d0502c460db,0x84c164b058ac1717,0xb82c56bb2dbacba6,0x53b2eb264fbac8ed,0x9759325cc8f321d9,0x75931fcc7731bdd7,0x5d7476e8eddf4460,0xd784d96cb158afd8,0xbdd168305104c674,0x4144c5f051758288,0x23b4591d98ae0a36,0x305124c4f449311c,0x906124c3f0410410,0x4104760ba3b30dc1,0x4760ba3bf4460d3,0x84d764b5df2bb15a,0xed16bbf524ea4ea6,0x524990524ca30bd3,0x29328c2744929d4e,0xa490293a9d74c1f4,0xea74174760b11833,0xe130592c1712382e,0xa27058ad765b4927,0x50a994a24994917e,0xe854a0490a9d4a24,0x2a75288175d059ac,0x1770982cc1705f20,0xb1582cc64315a64c,0xf301d0a99152685,0x42a6524ca492892b,0x524a049289289165,0x950fb0c2de0b784e,0x125c3cc263018ad3,0x292490aad4a24932,0x854ca8ca4917de85,0x4a042a6528916598,0x7a70c24e0b3c6e1e,0x61e5c30bf80f9692,0x492490a824927524,0x9281202300ab8258,0xe40ac17fe0e70a68,0xd48bf74921532944,0x8d45f7a495301a92,0x150a5f3a4d2890a9,0xd4a241b4ec2f7c42,0x4975e5cfaf4460af,0x829e4b25fbc97ae5,0xe798ce62b29a4924,0x9249249275249224,0xba7240118098258e,0x40ac1cc178e9b29a,0x9240a3aa48149028,0xec9028e928b97256,0x11e051f12f738c69,0xb39e29e2efd24ea4,0x2a6524a249945dba,0x1524a042a1524a24,0xa205d7502c460978,0x4c164b058ac1717b,0x82cc64315a49d492,0x4ca4c829265245d7,0xa45d3a2494924814,0x93a93a0a0588e34f,0x8d3c1737782f905c,0x69e0b31aeea69275,0x249d4ca4c8292652,0x45cfa65172e89252,0x4ea752052753a93a,0xa0588c1270982c9,0x60be41663058ad76,0x5b069ac306800082,0x1b2944e051483698,0xd8341a02615788c7,0x148341a6971e0d06,0x9a5c38d416ff2585,0xbb814d49800410d9,0x45cf028104340a9b,0xbdc4f4479f0dc43]:=by decide +kernel
theorem a4:Q 64 [0x2,0x49d49d4ca49320a4,0xcda923b7c53b5d12,0x4a490293a9d4ea74,0x4208ed274140b358,0x4fe1305c1de0b409,0xc17c82c56bb2da65,0x3292655a9256a293,0xa994cba80fa65164,0x7680ba65336a48ec,0xf4492994ca65328d,0x8d329328a8447092,0xc2778dc24b879845,0x70df96ed403ed66d,0x66d66d401ec76b36,0xb27ffdb633fded3f,0x9ed3e5cec7b4dff3,0x59d964c97b1b34be,0x9c24f09384df1ba5,0xf3cbe5c3fe5b493a,0x924ea65d3fbd2641,0x491fce99a51d7e89,0x2524ea75d3f7d205,0x24e8293a9d74fd71,0x823b0588c267098,0x2d960be417e82c56,0xbb2da65329265256,0xa56a293a994cba7e,0x7a65164767e3a652,0xb5334a3add124a49,0x229265931fd14cc2,0x2386247097c25784,0x970cc4f08ad165b4,0x2a47dfa491f6e8fa,0xf4ea64fa73e7c948,0x547cba48e5714924,0xd57491a3e8d074ea,0x74f8f3e1c948cbf4,0x657a753a7bf9eee4,0xa24f6f2477e88c24,0xf08fc964bf79158a,0xcf673d7d165b3d5c,0xf4f3d1cf3f3cdcf2,0xf3c9cf1f3c5cf0f3,0xc1ceff3bdceef3b9,0xcedf3b5cecf3b1ce,0xbf3adcdf7357cd4f,0x34dcd273abcea73a,0x7ccef331ce973a3c,0xe8739fce77313cc2,0x737dce6f35bfd118,0x48e11bb2d97ef273,0x39cbe8b41a653292,0x652495a8a4ea653a,0x994ad491cae2924a,0x4922926515088e11,0x5845e1384970f308,0xae1bf2d927279c8e,0x71f831c39c6e4827,0x17927139c3e4c270,0xbb27079c0e4926ff,0x924926fb9249a8e6,0x9f92492492673924,0xc24ba6f79bce4926,0x3b92623924c24ba6,0xef9bafe88c227099,0x2c97ef22b15a2cb6,0x6e79b8e49b7e6dbb,0x249b5e6d39b3e09b,0x2e6c79209b0e49af,0xe48ec96491d92c92,0x6bb8ecd6f2592493,0x59c9249357cd5735,0x3c924d4734fc9249,0x24924924c6f249f4,0x468b45843eab2592,0xfde4562b45a2d24e,0xa4994ea652641493,0x29275328d3744929,0xd7520524e8293a9d,0x74d2f04769d0588c,0x2170982c960be417,0xe82c56bb2da49d4c,0xa75249320a4ea652,0x6524693a2494ea74,0x11da753aea40a752,0x74140b35841e1305,0xc48e0b2582e9b705,0x8ad765b493a92499,0x4ea641493292347d,0x275324929275d053,0xa93a9d4e82811da7,0x41623081c260b83b,0xc17c82c560bd5aec,0xb69275329d4924c8,0x291a2ec9a1e99499,0x491a0e89253a9d49,0x3ae829274140b118,0x3fe13058ac164b05,0xf20b15aecb60a209,0x9fe8828828bac144,0x11da2c8eccf7051b,0x182892677a2499ce,0x48309266f8208208,0x2ec20823b0410476,0xbbe88c1f709aee0,0xef5df2bb15aed16b,0xb335d24ea653a924,0x99052333d3293292,0x331d124a753a9d4e,0xa4ea7502ec293a0a,0x588c1ef0982c960,0xb2582f9058ad765b]:=by decide +kernel
theorem a5:Q 80 [0x4,0x61c00044602c0a0b,0x4981880016090588,0x680d8003b0102032,0x102823b07d11b8c2,0x6e383bdc7cb8cc6b,0xb15b8d17f0510517,0x74414516f04768b2,0xa2c828828d8c144,0x1751459c9457d126,0x5572410411d82e82,0x820820ba082e8ec,0x11d82eba8ab823b0,0x5d1da4fd11861e13,0x5d92d77caefd5d8a,0xd768b493a93a9949,0x26414932914f4ca4,0x914744929d4ea490,0x293a9d7527417502,0xc4618384c164b059,0x8c1729382c56bb2d,0xa49d49329275320a,0x499489fa499489ba,0x649252493a9d0527,0x53aea753a0ba8162,0x30bfc260b2582c56,0xb88bc16635dd4d3,0x2ea75249320a4994,0x91eae29e9e89253a,0x996512f4ea659449,0xd3a996511f10a363,0x4920524e828166b0,0xbdc260b445c16cb0,0x5f20b15a2cb69975,0x10f4ca7532997510,0x74ca2c8ed0ff4ca6,0x5d4ca4994ad6505f,0x453295a923d1d1c9,0xe6d7a49229265150,0xfb088c2ef55c24b8,0x7984568b2da49975,0x275264149d4ca753,0x2923cfd1c8e6d3a7,0x53a9d4e8267fa753,0xa9d4ea75d43dc11d,0xa75274140b3585ce,0x130592c1687782e6,0x60b15a2cb6eb2eb2,0x853baca0ae827b2e,0xb2873bac9f7e79bb,0x271f9b3eebaeba86,0xfa1aeebae994e633,0xbbe9ac2df09a19e8,0x63fbc8ac568b2da7,0x5329d4ca753288ed,0x329265d492b514ca,0x56a48f2f40829248,0xa4994543ec2230b5,0xc27092e199c22b1d,0x96d24ea4cba9320a,0x499493a994793a8e,0x1cd97493a9d48149,0x3a0a4ea75d42fc11,0xda7416230b3c260b,0x2582f905fa0b15a2,0xcb690b74ca65d42b,0xd329d56b264fa23b,0x4ca4ca65d429d265,0xd4ad453295a95a8f,0x1f471b9b1e994922,0x9329944c5f50fb0f,0xa16384e125c30e7c,0x22b4596d24ea4932,0xe829d499491f6e93,0xa992494924ea7414,0x93a9d4e82811da74,0x16230afc260b2582,0xf9058ac162b5d96d,0x3284fa12e994cba8,0x47a653a994994ca4,0x932ea292b5247d7a,0xb410524ca6514994,0xca2a1f6185bc2b70,0x9c24b87984563b2d,0xa10e83fa0ee837da,0xca0cf6b36993ecda,0x82fb282bdacdaebb,0x59b500766d38bcd8,0x765975b2eb67df7d,0x85bc2af8a5d96cbf,0x6668b4182882827a,0x20a20a2eb4598414,0x6c60a249dde89271,0x3920c24a08e08208,0x208208ec17410476,0x8208ec177d11854,0xe135d92d77caec56,0xbb45aed16903f4ca,0x65d40dd329d4ca75,0x5aca05e932994ca4,0xca755a8b30a56a48,0xee7470f9afe9248a,0x4994543ec3e853e1,0x384970f308ad165b]:=by decide +kernel
theorem a6:Q 96 [0x4dfc0003,0x311640b180131f04,0xa4ce21a036001040,0x581400419081411d,0x83e88c38f09aec96,0xbbe576635d8ad768,0xb2514414ddd10514,0x411da4590522ca28,0xa28a20ba8148830a,0xa98baa92fced2282,0x45209207d07d0e1c,0x26092c1e4131822b,0x516936f42a64549,0xa150a994cba934cc,0x1a6526532994994,0xcbaa4292b524a249,0x20920916543ec3e8,0x6fe1384970f3098c,0x62b553675515515,0x51b1ab6a2ada8d8d,0x5b51551b1ab6a363,0x551b1aa292a92987,0xaad325257549ed92,0x1b46c68b28a2ca38,0xa2ca2cb34be9c37f,0x9386cf1b86ff986,0xfe17f86ff970dfc3,0xfe8a28aa8a41028a,0x208ed22ca208ed14,0x411da445551c4aa4,0x92914122922c848b,0x290223062474d86b,0xe092c1989c131822,0xb05169af920828a0,0x8926124a24364920,0x8248ec2249041412,0x24ba72490476493d,0xb4086fd11a6c269b,0x25a6f94d98d369ab,0xa6c569b45929a7a6,0x8e99f831c3a66e4b,0xa997b24829939298,0xfa62e49298792492,0x927924921b475c92,0x49749753074bfc92,0x4905924ba4ba4928,0x9b920b2493dbc94b,0xddd24f6f24363b46,0xffd1186ae132592f,0xde52ef4b9c562b45,0x96d54b7d56495514,0xb5d5455455b51551,0x1daaca23b55946c6,0x3b35bd564955a68a,0xa4a48e493213928a,0x28a28a28a2ca28fa,0x2386fe4570d3d570,0xdf92e1bfe61bf15c,0x37e8b09679289041,0x4491d93012492482,0x49251b7251248209,0x23b2612892410491,0xd930945cb9249ede,0x923b249ed9208ef,0xd11a6c33f4d92d37,0xca6cc69b15a6d2c7,0x4da2c94afd2b74ab,0xd2a70529f4a5c94a,0x3c14a1c949fd949d,0xd26f25267497c905,0x9292b92492927929,0x2392486c164924a3,0x3e4a31e49291f920,0xb249457c9451c925,0xd48dd22f24164926,0xfb92ea44e49290f8,0xee377f4461a3866e,0x4b25fbc98cc690ba,0x41e8ba9a40e48209,0x33b0512476492492,0x4920b24924904124,0x764924924820923b,0x249f4469b09a6c96,0x9be536634d8ad368,0xb4da3fe4cee768fb,0x832a7c49e4a3de09,0x20926ced9edc6ee4,0x93db249249909c92,0x49249ed9249249a4,0x8bdb49932ab92492,0x49a4bbdb8ddc93db,0xc9f44721b84e4372,0x5d6ffcc86e731594,0xe437479d1451df24,0x10420510512411d9,0x28d8c90476892492,0x8eb924920b249059,0x2484492484493e88,0xd368b4daad364b4d,0xf29b31a6c569b45a,0x473d0a92471d2490,0x506d0a9d42a0d86,0xd1bf4c921b1dc6ee,0x854836920d86d121,0xb46dd24904902494,0x6bc9f4467b459ed5,0x67b259ef93d98c56,0x2b051051a7441441,0x1da2c828b20a20a3,0x6305105d46c64a33,0xe893db2410410410,0x457411d82e820ba0,0x8208ec175d04760b,0xa3b49fa230cbc26b,0xb83bd77caee72f5d,0x8ad768b493a994ea,0x492641491974ca4c,0xa4918f44929d4ea7,0x53a9240ba9274140,0xb11864e1305d5fe0,0xb2582f9058ad765b]:=by decide +kernel
theorem a7:Q 112 [0x16a928de90,0xa99519d45f492896,0xa94574ac76a506a8,0x542a89e93492890a,0x94477542f41b4ec2,0xf7c4294d51289f99,0x6e643af44622b888,0xecb65a87ea1bfbc9,0x8ce62b29a4926525,0x6a5124997542f499,0x51901a4ad563a525,0x249449948b2c98f,0xea111c3117887e21,0xbc310fc3423c2730,0x194d249249249249,0x27520da483693a92,0x4ea251289b92008c,0x4c12c0ac445e0e6,0x14274d94d492051d,0x5248149028ec2540,0xf93451d25195e4ac,0x23c217e25e15e88b,0xd3673c53ca0fa49d,0x4854ca4944932941,0x742a4ca502150a92,0x51251d0182eba60f,0xa0588c4170982c96,0xb1582e2f70596c8,0x62b145152628a2ba,0xc9ac8a2cac51436c,0xa81e28a2ba29a2ba,0xe80dd1da80eeacc4,0x620784d664b59f30,0x8796c562b9200e48,0x330669a483390947,0x4d319019a68080e0,0x2ec0634eb9f88bec,0x8769cc9ed38bdd77,0x60fb4c56d38bdd10,0x4105209124924257,0xe4a05146c60a28d8,0xd02ea28d8c1451b1,0x804d48d8c1410290,0x49126b4d84c94ffc,0x92593c926324564a,0x2d1053f744145104,0x769165104768a208,0xed222a20a28a2922,0xc848b2aa69eaa56f,0x3b48a091482481f4,0x111879eab04960f2,0x98c115828b45504,0x14820510514d1d14,0xabe7681041051a74,0xba08201461d0228,0x208208ed02e82817,0x4020b40ba0a41244,0x9ac3c709924b253e,0xf27924c648ac9458,0x28828a77e0a76e8b,0x20a2c829bfa2c828,0xa7ce0a29afa67e8a,0x5ae967a54e8a40e8,0xfba3be8e3820829e,0xf82e820ba0a7ae0b,0xa0a2ee0ba082e830,0x82e82ebbe9ac3bf0,0x9a79e9e3fbc98cc6,0x2b15a2d160a20829,0x48828c70e8a53f2,0xa7a04105040a4102,0x8ed02e828174030,0xa05d48911876e132,0x4964f24fa498c915,0x928b2514411da288,0x23b48b20a4594411,0xda459451053bf441,0x4520916555533755,0x297893d228a09145,0x16f48a08e29207d0,0x7d0ebc26092c1873,0xc131822b05160a20,0xa76e8828828b20a2,0xcba0a36305105d45,0x3af2528f44947bc9,0x4104760ba082082,0x8ec174105d04104,0x760baea74e08ec17,0x47693f4461d384d7,0x64b5df2bb31aec56,0xbb45a4e7d3299753,0x974ca75329d56b29,0x2652495a8b292b52,0x4943a0414924524c,0xa2a1f6189dc39f09,0xc24b87984563b2da,0x6538f4e1d26524ca,0x655aca4ca6524995,0x6a2ca4ad49264ead,0x414932994526532,0x8a87d8616f0e5e29,0x784970f3098c7753]:=by decide +kernel
theorem a8:Q 128 [0x1328549,0x3292b52093a854ea,0x1532ea4d328b23b8,0xddd0a95aa948362a,0x25249049048a2cea,0x111c36c39ec4df84,0x970f3098c562b4a8,0xfaa2e4c4112ea249,0xc4a44c0112ec2404,0x4ba4928af924caae,0x8120b831a8977d11,0xa6c4d74d92d37ca6,0xcc69bf5362b4daa1,0xe927524854ca5124,0xca4950742a502485,0x42a512153a947527,0x5d49a74175d455d0,0x2c4626384c164b05,0xf20b1582cc64315a,0x492492493290a932,0x9265201289240d60,0x2614ff0cb0631293,0x839c29a4854ca4ea,0x4124ca539d0a9251,0x2153a9241401a753,0xae840ba8166b12fc,0x260b53dc166305ca,0x4e0b3190c5694ef4,0x2a64549a1600d329,0x2652490495a92512,0x4904994122ca87d8,0x627712dc27092e19,0x49e13180c5692539,0xd215329241241b4a,0x94ad890a850da4d2,0x48242a7506d3b3b6,0x2141b41128a7af44,0x67b099ed967b537c,0xf7c9ece62b29a922,0xa3aa48948028ecc,0xa67c9bb6a3b09014,0x74948a392b08f094,0xf8978c7a5274d9cf,0x14f29af2401c9019,0xa338d8cc83390947,0x299f376e0b20334c,0x6c14101cd1dc6c74,0x1763a08edd501e3a,0xd311892e136992da,0x7caecc6d315b4d16,0x36d34c03d0603414,0xc1063749a4c03251,0x97f090499a1bb00d,0x511aa247aa4b5794,0xd98d515aaa63abe8,0x3403400681a297f0,0xd00d068004029a00,0x101b0d0048ea96e4,0x930162652bcd49ca,0x239448794972f2e3,0x31a94ea4fcb143a1,0x50a9215242a40215,0xa8542a1436a4ba1,0x60a0349a152150a9,0x282d292482480c51,0x641a23364ff3447f,0x34966f27b3180c56,0x92153293a9449329,0x46f42a4ca502153a,0x9251275d49a7528e,0x80c175d329d02cd6,0x23784c16a4782c56,0xb8bdc1663218ad3,0x2a43a8fe854c8a93,0x42a65d49a6526532,0x924a24ad4ad4a049,0x289283348b2c993e,0xa1f6185bc46709c2,0x4b862f784c60315a,0x65248556a4944994,0x2a4995194945742a,0x56a50265995a6528,0xc8cd1659325d43d3,0x86127117e370f2e1,0x88be185fc07cb492,0x493a9254a5484924,0xea4a0ba493a940a2,0x46478118113c32c0,0xac28ee222f073853]:=by decide +kernel
theorem a9:Q 144 [0xa48828ec8aebc51,0x2926571e4ddb5059,0x8050501474948c79,0x2b08f0ddf8c7897b,0x94d9cf14f2b9f240,0x1c9019a338d8cc83,0x3909472b8f376e0b,0x202039a0b8d82833,0x4771b1d05d8e823b,0x754078eb4c463738,0x4da64b69f2bb31b4,0xc56d3458001a0490,0xd029a01a0018d10d,0x280048ec30d029a,0x9302486814176446,0x1c3b29ae509caadf,0xcbc98cc6d315cbab,0x1a0002400d000c,0x6886814002034092,0x1a0505d90161d944,0x7284e583be5e5c66,0x3698ae556dc1a000,0x921a05001a31a0,0xd000c68868140921,0xa054599310ccbd39,0x612796372f2e385f,0xd462b96963092601,0xe83006e8299a4c6c,0x92601e84a347e120,0x933437601aa23546,0xd7560ef5794d9cd5,0x15aaad7abab06806,0x8000915a78680683,0x4002014d00090534,0x9159f86824980b1,0x32b2e6a4e511ca36,0x7cb077cbcb8ce6ac,0x7ab0f2d0d0a85490,0xa9248042a14595a1,0x50a850daafe85828,0xd268542a1524a0b,0x4a49208548045906,0x88cdd59b1b34966f,0x27b3180c568542a1,0x50a85492412150a2,0xa150a836998ab3a1,0x50a8515268542a0d,0xa7617be8549282a4,0x8224d174688cd1b1,0xcd55dcd659bc9ece,0x62b298a28a931451,0x5d64d645165628a1,0xb6556714515d1406,0x9315d74d7476687b,0xab311aade135992d,0x67cc21e63158ad49,0x1051d915678a2524,0x2555793450501474,0x9468392b08f0d7f8,0x57897b94d9cf14f2,0xabe28a2a4c514575,0x9359145958a286d9,0x555c5145745018ae,0xba6ba3b501dd5988,0xc6b709acc96b3e61,0xf2d8ac569249249,0x24932926524a9499,0x8a4902103580985,0x53c12c720c63d245,0x6924cbaa9fa49d42,0xba930926524a9ba5,0x4a6551f493a92750,0xa1275d08145dd085,0x3a0b3589ee1305aa,0x8e0be4166305fa2b,0x15a49949328a4994,0xcbaa9fa4932824ad,0x4a97a4ad545d2499,0x41228b7a18a86670,0xfa277c53f0c93f09,0x8e1969e3c78f1d24,0xa9ba4952f4906d04,0x906d248374929248,0x368368249d0d8490,0x6dd49932ab92016b,0xd119ec267b259ef9,0x3daa4e7b8b9c562b]:=by decide +kernel
theorem a10:Q 160 [0x10a90a8549,0x248042a15242a82a,0x42a150a1b59fd0a9,0x2505a52015b41bd3,0x3612737966c6cde4,0xf70bf8cf97225100,0x2632490959de28a9,0x4892420a0a001312,0x51cae092708f0af0,0xe7f897b94d9cf0af,0x2cde854854854924,0x2cce854854850da,0xcbe90a8549249208,0x5480595c924d119a,0x533473735966f27b,0x39ac9eb23aa52a52,0x492a5054aa524a94,0x9240d41529041520,0x54493a88f5b55f5b,0x3df5e4f73f7ea2ba,0x83c26a491051d524,0x4a401414051d260c,0x6c18d51d251a6e4a,0xc23c397e25ee77a9,0xb31e15e58fd24ea4,0x2a6524a24994b1ba,0x1524a042a1524a3a,0x90a9d4eba934ea51,0xd40bae9a5e816231,0xc9c260b2582c560b,0xe41663218ad242a1,0x50a9248248515215,0x294a42a14549a150,0xaa94e8350a924124,0x102ea34d6684cd58,0xbcd659bc9ece6432,0x9a9220a3b1531448,0x9831b06354164014,0x14051d251a4e4ac2,0x3c38fe891f12f439,0xe9b39e29e589c006,0x8000d21a0500d000,0xc68868140024161a,0x5024761a0505d90,0x161d9447284e525c,0xbcb8cc6d315cb27f,0xa4924924926524ca,0x4952932114920420,0x6b0130b0f883bc72,0xc6220724a6924ea,0x49d42ba124ca4960,0xf4a94cabee9249d7,0x53a8575261249d42,0x840a34e8230e9d05,0x9ac70f0982d61705,0xf20b3182e207158a,0xd24b07a49241b412,0x41b4920dd24a4921,0x436124836824836e,0xa4c9ed92016bd119,0xec267b83bcf7c9ed,0x6073dd6c56534952,0x92495285092a524b,0x249209254a14205d,0x40d90ea23d427ac1,0xdfaf27b39eaaffb4,0xca695f7262089751,0x24e25298044ba4c0,0x112e924a33e493db,0x40905c18d44bbe88,0xd3637fa6e0ef4df2,0x9b31a6e2074d94d3,0x6af7a49d49215329,0x4493292579d0a940,0x92150a94752153a9,0x449d75269d05d750,0x2c4637b84c164b05,0xf20b1582cc64315a,0x42a150a854924124,0x28a90a93315d7485,0x428a9342a1506d3b,0x3b685490a8248225,0x1974688cd099aaef,0x9acb3793d9cc5653]:=by decide +kernel
theorem a11:Q 176 [0x1b6c343a6669c602,0x418dd3333f268494,0x74b92312a88d51df,0xd525abca6ce6a94d,0x55fdd5f649248147,0x649240a492051d84,0xb32f2652be132652,0xde4d0928e8f25611,0xe1ddf12f448fa247,0x4d9cf14f2fde9275,0x215329d4ca5124ca,0x663d0aa14ca50215,0xa9d4ea51275d49a,0x763a0349a753a9d8,0xe80d3a0bae9d0e81,0x62320fc76f0592c1,0x712382e2470598c8,0x62b8cc3c8cbfc909,0x999779a18cb2decb,0x3c657e32af2124c5,0x95e99099959f9a18,0xeb29eca392c9fccc,0x9bc252373dfce7f8,0x4b18e4bbe88c8371,0xd9e21f887e847e4c,0x67394dca6bf3afbe,0xc97b2eb24ecbacba,0xc80d9647d9645d44,0x76590f65907c5d75,0xd7406ebac7fba036,0x3ddd1da45e7bb9ce,0xeefa2320bc75f887,0xe21fa11f9319ce53,0x72992c7792492c73,0x92c6fe84b1ae4924,0x92492492493dbd09,0x633c9249249631f4,0x258bf24937dc927b,0x7e88d363aba6c969,0xbe536734d94d36be,0x7a6d8b7258af2612,0x112e924c24924926,0x12112e9309089749,0x2521f8492913924f,0x6fd11a6c74f4d92d,0x37ca6cc69b31a6ca,0x69b5f1d24ea493a9,0x9481493292629d32,0x989f449292750a90,0x293a9d48140ba3b8,0xddd3a0ba3b40b119,0x4eab0592c17c82c,0xc60b31aec579897d,0x988fdb26f2ac43e5,0x587fcc3bb0dec33a,0xac2fb0aec27ef730,0x8f983fd9369bcb27,0xd41eae4d837c9ec9,0xbcaab1f9560bf304,0xec0fb02eab01ec03,0xafffbd4de554a7ca,0xafef97ef5f9d7df5,0x7d5f5fdd42ba6d21,0x73d9ce67c9b5f3d3,0x6be3a6fd4dfaafab,0xdffabdb84d7af5e9,0xd79f5e5d78f5e1d7,0x7f5ddd76f5d9d75f,0x5d5d66ba7ae8eb9f,0xfab9b84d72f5c9d7,0x1f5c5d70f5c1d6ff,0x59bd64709adef930,0x9ac7eb13abdeae7a,0xb5eac3aabeb77acd,0x6e75b7d6d76daa1e,0xa6ba98ea4fa83eb6,0x7acd6c7f56bfa15d,0x2c7483cf5f397cbb,0xf5adfd5abfd5a9fd,0x5a7d2150a9248065,0xa8542a150a8543b,0x4c8346290a92505a,0x5249049008b20d35,0x9a2b3426692cde4c,0x663018ad0a854921,0x52010a8542a150ab,0x47ad0e8548549282,0xd2924024022c834d,0x668acd099ab4b9bc,0x98cc60315a485485,0x42a490090a8542a4,0x94169492410a8542,0xa0da141a8548005d,0x69acd099b0779ba,0xb3793d98c862b42a,0x15242a492010a854,0x2a1521524a0b4a49,0x49008b20d119a2b,0x3426692cde4f65b0,0x18ad24b47a490ed6,0x28769908a41b4906,0xd06d06d06c90da49,0x6d0a836850906d0,0x6d3a9d00823b0610,0x4760c3e88cf6133d,0x92cf7c9ecc67b45a,0xec5628a2ad0e28a2,0x8ef137114559fc51,0x4361b59dd65f1451,0x43629a286c366c23,0xb501e1f4463a384c,0x964bf794596c562b]:=by decide +kernel
theorem a12:Q 192 [0x48d9f,0xc91b3792425b2f93,0x364f24a648d8fc90,0x993362f268640a05,0x198146527f4787b1,0xceb7bbdc3dfe25ee,0x4c673c53cc3ba65b,0xf6c1d0a99152685,0x42a6532ea4d33190,0x1a4d329985329975,0xaff4ca75329d4cc6,0x406994ad4928124a,0x24a245964f0750fb,0xfa457aae125c3cc,0x263018ae35ef235d,0xf2425ae799adf91a,0x978d3bc84931667a,0x64266569e6863ace,0xfb3ae4cca5fcd0c7,0x596f659c949dcfa7,0x3bfe12c6f92ec22e,0x23229c7b7875e1d7,0x845f986be1af871e,0x1c761bd8676b5dac,0xf65d6b1d975975ab,0xf6406d5bb2d53b2d,0x37bacb45ecb55f8b,0xaebae80dd75d01ba,0x3b49bcf9f3bddd84,0x5c4644fc29f0ebc3,0xaf08bf30d7c35f0e,0x3c38ea491051aa79,0x14249485014164c4,0xe50518d505014647,0xc9476f92b08f111f,0xa0efcd4fee53673c,0x53cb9baa52a52492,0xa508d4ba49035082,0xd292410b4882aace,0x93481a84657c02c5,0x3b5d124ea23d60ef,0xd5a8fd793d9cf529,0xb08e139148828cc9,0x96a1e4cacbc9129,0x9831b0635414051,0x9251d9e4ac23c4bc,0x43fe25ee53673c53,0xcb97c69fe4a6484c,0xd4cc6cb5a7769be4,0x25a6799a5f92124c,0x1692663663632cab,0xb22e4a4ae7cb9d8f,0x9ed92cd2fa7093c,0x24e44390ef4be617,0xf39f2ca6c1fae4f2,0x491a574147549129,0x2349e028280a4389,0xc2348e31aa331e4a,0x3afc95847886fccb,0xdcef53673c53cb8f,0xc92441466484b47f,0x2652be4922402828,0x814649475b92b08f,0x448f8867c4bd313a,0x6ce78a7971725a37,0x2744112d17924924,0xa249d09689c04486,0xc9d0044b21e49292,0x79289627c926343e,0x493db518a7f4469b,0x217d364b4df29b39,0xa6da174d94d36b87,0x9309683d044b24c2,0x6124a43f09249251,0x2022590112c924a4,0x8e493213af4469b3,0x1a6c8574d92d37ca,0x6cc69b29a6d70718,0x41a1d3340e301263,0x641a1d333fe4a3ab,0xc91895446a8f2eac,0x1deaf29b39aa5355,0x82f559f75248828e,0xc8ab3c9298949096,0x7be4cacbc909931b,0x2634051d251d4e4a,0xc23c3c7e25e25ee5,0x3673c53cc13ca646,0x79e484cd4cc6c659,0xdf675e339f19c790,0x9260b4c84b37f333,0x6f0998d98d8eb29e,0xca39291f9f1e74fc,0x27b64bb0af88c84f,0x1e1e23788de15fe6,0x4e739f2ca6c0fb02,0xe28a2a4c51457593,0x5916562cac51436c,0xb35e28a2ba931406,0x9315d74d74767c3b,0xab311908f1b59c46,0xeb3e610f939f97cb]:=by decide +kernel
theorem a13:Q 208 [0x389ecbae23,0xb2eb2eb23b6436cd,0x66eeb21b709d9487,0xc36ebaeba0b75d76,0x174766b7bbe88c8c,0xf55c21e4b843f984,0x3cc68ba9a70fd249,0xc374924120da41b4,0x486dc2f709d241b4,0x8949241b09208990,0x9c9f4467b399ee23,0xf3db2cf7c9edc1f1,0x594e488290a8a990,0x92521648e0bc91c0,0xfc4e11c0718d51b0,0xf0141405192f251e,0xae4ac6bc463e6fff,0x32f729b39e29e5ed,0xd529249528466954,0xaa52a52085a4485b,0x3f6c1d2481a82a52,0x6ad1987095f8a7a,0x7a249d4d7ab7efa9,0x2f5e4c673d4a6c4b,0x84e46fbe49096f9e,0x4cd93c9245028cc8,0x900a0a028ca56e8f,0x479dadee11e22ff1,0x2f726339e29e5ebd,0x491051d8a9915312,0x915f7831b0635416,0x4260c6c18d51d014,0x752af479fced635e,0x205f12f37bfb9319,0xcf14f2f4f2992371,0xedc3cd4cc6c65b1f,0x6bfe531bd791a376,0x83e0b4c8de7cc6cc,0x6c75bc76efd51f98,0xd98d8eb2fec93a59,0xe9539f7e79bc63bd,0x1f762bddf4d645b9,0x1eddbb75fef2633,0x98aca6c47af3ea53,0x24262d4c18d50552,0x20a32a24028280a3,0x20a3cbc15bdc23c4,0x3e25ee4939e29e5,0xe5d491051d5244a4,0x1414051d260c6c1,0x8d51d4a7d1e4f2a7,0xac23c3ffe25ee77a,0x6331e15e5e3e46e9,0xe48dcfc264cdcbc9,0xbb6a32a48dc7c882,0x8ca91280282aa2e3,0x1a1465297478fc49,0xeb7bbdc3fbe25e87,0x3cc673c53cbc3a6e,0x1e44112ea249c4a4,0x4c0112e930044ba4,0x92947924a3de8129,0x33c18d44bbe88d36,0x3f7a6c969be53663,0x4d98d36534daeff2,0x36ff246dde49336d,0xf26eda8ca9220a32,0xa24028c80a320a4a,0x1c15bdd13be1f9f1,0x2f7249cf14f2eeeb,0x412601ac953a2a42,0xd20c6e9a698064a3,0xede130906637601a,0xa23547df5496af29,0xb39aa2b5456aaede,0xa94a94924232d8ba,0xa55292410b4a4903,0x5054a40d5a32ee12,0x67449231ad93a4f5,0x11ea3ebea4bd7931,0x9cf529b10ebb3c8d,0x9fc91b6792425b5f,0x8a48228ca8140a33,0x28c828faf056f74,0x2df87cfc4bdc9273,0xc53cbaf8c2684602,0x418dd336afb0d0e9,0x9b4f251e2e48c4aa,0x23547c75496af29b,0x39aa535587f55b47]:=by decide +kernel
theorem a14:Q 224 [0x1254a4,0x92092a524b249254,0xa169498492a50b4a,0x4c205d40d90ea23d,0x427a92f5e4f673d5,0xd876994d249d7f49,0x241b44a49252f7a4,0xea4924932924cbe7,0x607a227701304b1c,0x8398749c56534ebb,0xa15322a4d0a854ca,0x65d49a6600d329d4,0x994932997504ca56,0xa4944924124122ca,0x87d86277243c2709,0x2e1e613180c56000,0x9001040006840008,0x91131f44c10d4037,0x47027097398738e,0x5ba6c5705693ade9,0x20da492759d241b4,0x994924994924924c,0xa49029938207a216,0xf01304b1c839872b,0xc929a757d2492755,0xd2a55a124836890d,0xa4906c52520da54a,0x6422530f44f6c9c6,0x97d33dc24e7b8d9e,0xf93d9ccf6e4bf2ca,0x692753d249d474a9,0x4c84906d241b1494,0x920da2520da54a74,0x22530744f6c98615,0xf119ec267b88dcf7,0xc9ece67b745e3372,0x98a28a9314515d64,0xd645165628a1b65a,0x2714515d498a0315,0xd74d747697fbab31,0x191fe1359c46eb3e,0x610f85fe3378cddd,0x3f48980948924948,0x98098522602506d1,0x24a5ee4920bf4469,0xb09a6c969be5362b,0x4d9cd36e83a6c560,0x8400050c8220031,0x314e052498d0f8,0xa050440050e82,0x200610da37e1d047,0x6e82188c8f70990c,0x9643e4862b5d98c8,0x62b003a6e000e978,0x7b0e93c11d1f01b,0xf6003d9ed3621e,0xdc70d3800f601ec1,0xecf6e8bc10f6e374,0x3c40c1ec03d83dc1,0xf62069b4bbc43db,0x8fd4dc86e9b741d3,0x7ea6eb7773fdcf77,0x3bdce705b9bee6bb,0x99ee63b97ee5bb95,0xee53b93e0b8ddcf6,0x7b725cf67b3d9edc,0x1f877da173db8e10,0xf869cf67b3dac0e7,0xb719edc6e47b90ee,0x3f9edb67b549cf6e,0x3509dc6b33dc20e9,0xaba5ce5e3b8fd71d,0xdc6ff68c7adbd265,0x3292499090a994ea,0x153a854ea640ed32,0x95a9270fd1292482,0x482452df509ae131,0x91de1384970f3098,0xc562b49249248971,0x3d2491292b5256a4,0x9241ac18c2ac38c,0xe196390634d94d32,0x85492652093a854e,0xa15165c57711d0a9,0x5a9270dc5683d249,0x49048a5aea135c2,0x63239d570b8bf0f3,0x98c562b25105c57,0x4414414411da2c82,0x3b459251b182892e,0x17a24a43e486c92f,0x7c90d820820820b0,0x5d041608a0820c20,0xba0c20ba08ec766b,0x782e823b1da80e0b,0xbe88c8d755aec96b,0xbe576635d8ad768b]:=by decide +kernel
theorem a15:Q 240 [0xa28a9314,0x515d6406c8a2cac5,0x16561b65a5714515,0xd14d15d74d74767f,0x7bab31192ce1359c,0xa3eb3e610f318ac5,0x685492485428b2b4,0x82490aa0a90a2a51,0x2412a5320d18927f,0x3a37a66c30e6c6cd,0xe4da59ee17fe5f2c,0x5145498a28aeb26b,0x228b2b1450db2d27,0x8a28ae8a68aeba6b,0xa3b3f7dd5988c95f,0x9ace12759f30879,0x8c562b004200a190,0x1100188663c0a06,0x24a31a4700502800,0x8800a1d0611dbbfe,0x1d044d4023b74fd7,0x431192ae132192c,0x862b21f2bb3190c5,0x628a2a4c514595ba,0xc9ac8a2cac51436c,0xb47e28a2ba29a2ba,0xe9ae8ecfc7756623,0x253c26b325acf984,0x3e2e7158ae480392,0xcc19a98ce363320,0xce4251ca57c1717b,0xf0590198d82e360a,0xcc6c74078d8e80d,0x42f0476e9f9f1d04,0x76e9f8f1d6988c94,0x724dda64b69f2bb3,0x1b4c56d393fc5145,0x498a28b2b7593591,0x45958a286d952bc5,0x14574534575d35d6,0x3dc76efbbab31192,0x7e497acc96b3e610,0xf31c9ff143a49249,0xd49225241b493bde,0x92779d2a5275dc12,0x9242a48924035809,0x8777c32c720e61cf,0xf4d94d2775d24906,0xd224369249249249,0x248549269f3b03d0,0x2304938258e41cc3,0x9ee2b29a49249249,0x2492c1e92a521424,0x920da4a949d09249,0xa3cec03580982587,0x73c720e61cef1594,0xd249d974ec7a54a6,0x4249dc749386e2b4,0x6e924edfa54a75db,0x776bc24a9ba54a74,0x24d7d33f5153a3ee,0xe9fc3e9ac91f09bb,0x4eecffbc98ce6e9b,0xb9ce2b29a4924924,0x924921524906d254,0xa4e851c3ca9e008c,0x4c12c723d0630e6,0xfd70e2b4920da483,0x692a52649492765d,0x2492652492490a92,0xa5e9264266f12781,0xe8f404c12c439e0e,0x61cd71594d249275,0x24921524924ea492,0x44a4a949d0890408,0xc04c12c720c60c61,0xccf4d94d24ec7a49,0x2665ef092755d248,0x362929241b493a8e,0x120da48249d0da4c,0x263e8947bc9f4464,0x8b84c964bf79319c,0xdd2f731c56534920,0xda4894924924924c,0xa481040f444ee026,0x96390730e5f9253]:=by decide +kernel
theorem a16:Q 256 [0x49,0x215242a42a512492,0x492490487a250f01,0x310778797c720e70,0xa692150a85492402,0x14549a1521524a0b,0x4a42a150a854286d,0xe7742a4941524002,0xe83446684cd159a4,0xb3793d98c862b001,0xa01a0d000821a050,0x69a001b510db5e60,0x10436519bc1a0d1,0xa83dc941a0410d02,0x920b10f605868a4d,0x34d79bcd34d799de,0x5f94072bcae6a4cd,0x35e6c334d3d9eda9,0xf6a3cd95670cf9a6,0x9ecd94d949bf793c,0x96f3d9ee521cab33,0x5b6bb409c86e3f4d,0x6dcbeeb1638a28a9,0x314515d64d645165,0x628a1b65a8714515,0xd152668aeba6ba3b,0x405dd5988c9d709a,0xcc96b3e610fad8ac,0x572401c9019a98ce,0x363329833909472b,0x2f05c5efc1640663,0x60a03c6c14069306,0x6363b8d8e823b750,0x1f8e823b750178eb,0x4c464e7c6da64b69,0xf2bb31b4c56d3d58,0xa28a9314515d64d6,0x45958b2b1450db2a,0xcb8a28ae8a68a937,0x5d35d1dbc8eeacc4,0x64e3c6d664b59f30,0x8798f5743145958a,0x2cad9b4db4516562,0x8acda6da28aeafda,0xd3f8acb26b29b3a0,0x1ecbccd6f378fc9b,0x709bcf985fe17fe5,0xf2d0a90a2a490492,0x154152494a52150a,0x2b0d52ad068d5209,0x1651a6b361873636,0x6bc6e6f30bf9cc06,0x534ca49256b21249,0x949942a2ca493aae,0x952ad25249942848,0xd8d0b1a661e9c309,0x3935f1b8798617f8,0x617f86ff96adb5e2,0xf42a789d0a8556c1,0x9ab55a92495ac849,0x2b54b524944904ad,0xab1a5e335fe30939,0x34f1bc79c617f19f,0x2c1a0000096e2003,0x46a44340a001a910,0xd0281a4340a8b325,0x8c332f4e5849e58d,0xcbcc37f0bfa8f972,0xf2d5b6bc3e8556bc,0x2ef07a150aad56b3,0x2b56ab5256a494b7,0x1495aa5a924a04a2,0x56db500758d2f1a5,0xe3093933f1bc79c6,0x17f19f2c5958a28a,0x28acda6da28a3395,0x8a28a1bb5a671596,0x4d66c67fbb2f3e9b,0xce127263e36f3e64,0x2fadf2f970672491,0x19a996e365b22233,0x90519c84ab9a5f82,0xe671e0a8cc6c671b,0x1946c6c9fff1946c,0x6c9fef1951f4d470,0x93930f1b51f30dfc,0x2fea3e5a8e497165,0x628a28a2b369b68a,0x2b32b14514376b4b,0xe2b2c9acd8de0765,0xe7d379c24e4bfc6d,0xe7cc85f0bfc92f43]:=by decide +kernel
theorem a17:Q 272 [0x93293dbe9249ec,0xf4926524ca49256a,0x494092b5256a5024,0x8438f442de0a970f,0x9b8658e41ce14d32,0xebdae994ea6532eb,0xd8e994994ca4928c,0xba95a95a94092512,0x5122cb283fa87d86,0x16f7cbc27092e1e6,0x13180c56a14cbd5e,0x854cb5aef5ba7a9d,0x2494c52853c2ecbc,0x1e9d4ca75bd331b3,0xf18a153e4e2cad0a,0x9f1f65f1741b4cc2,0xf7c629251251129c,0x7a13e83baf4d6547,0x950ef87be0ecb65f,0xbc98ce62b29c2cb5,0x9eebd3ecbacbac80,0xde8f66165eff7597,0xbddeef65b3fc5d75,0xd7406ebae80dd1da,0x70e84ba0deefa6b7,0xb9c264b25fbc98cc,0x62b15a65edf7b5d0,0xa854ca65d49a6526,0x532924a32ea56a49,0x40925125122cb283,0x3a87d8616f29fc27,0xeae1e613180c562,0x8a2a4c5145759359,0x145958a286d96d9c,0x514575d35d75d35d,0x1da11eeaccd653b8,0x4d67ab59f308798c,0x562b4cbd9ef63a15,0x322a4d0a854ca4ca,0x65249465d4ad4928,0x124a24a24596502f,0x50fb0c2de53784e1,0x25c3cc263018ad24,0xea493a994ea64149,0x3292759d32836992,0x5249d42a750a1275,0x3a9d4e8408ed0a08,0xed3a0b1194ce1305,0x92c17c82cc60b31a,0xec5628a2a4c51457,0x5901b228b2b1457a,0xfd96d7c514574534,0x575d35d1da80eeac,0xc4652f84d664b59f,0x263318ac569965eb,0x7499492654640693,0x2f57a4ca4994ca4a,0xd4928124a24a2459,0x6505f50c22f088ca,0x47853e1875e1e618,0x6bc070e3a65ea77a,0x7d0a854ca65d49a6,0x526526528c80d2b5,0x24a0492892891659,0x415d43ec30b7947e,0x1385e9787984c603,0x15a6717a3d265249,0x949265249256a494,0x925125122ca8682,0x78616f71c52f0d63,0xf0cce1ab5c062b4e,0xa4ea493a92c52482,0x314920a0482803a,0x8005c2df3dfd91e0,0xbb35c175db82ec27,0x58ac870b7a48542,0x8a90a90490a2a494,0xa52150a2a4d24824,0x2a15529d06a15208,0x1751a6b34266bd0e,0x6bcde6f2633990ca,0x692152490490a925,0x29492412150a2a4d,0x529d068852081751,0xa6b34266c1de6bcf,0xe6f27b3990ca6924,0x92492492492a5274,0x2481081ac04c41de,0x1e671c8318319253]:=by decide +kernel
theorem a18:Q 288 [0x1457590,0x1b228b2b14595bb2,0xecb71e28a9315d74,0xd75d54fdd35e6ea7,0x7e853bab33595ce1,0x359bf5eb3873cc66,0x3158ad2492492652,0x499493292652a526,0x4229240840d60261,0xfa704b1c83183192,0x534927532e849329,0x2763d2a532dc3a49,0x2753a850924ea142,0x53b74137f4e82cd,0x656f84c16fcf82f9,0x598c1663158ad32,0x854ca4ca492093a8,0x54ea1532ea4d328b,0x23b8ddd0a95a920d,0x8a8949241241229d,0x7a8447098cf6ab84,0x970f3098c562b493,0xa9242a6528ea4994,0x93f2e854a0490a85,0x4a242a752893aea4,0xd3a0baea74e81623,0x2b5c260b2582f905,0x8ac1663218ad2152,0x7dbd251249249289,0x2b524a043d113b80,0x987e3c32c720e70a,0x6932854ca7d7d249,0xf4f4124f13a4ca4c,0xc6dfd2153f0e2cad,0xa9941b4cced8c52,0x4824822539f5e9ac,0xacf09befefbbb2d9,0x7ef263398aca69f6,0xf42a153300699493,0x2924cba1256a4944,0x924124122ca87d86,0x2772b1c270c40f0f,0x3098c062b1451526,0x28a2bac9ac8a2cac,0x51436cb6ee28a2ba,0xe9aebae9ae8ed397,0x75666b2afc26b388,0x1d67cc21e63158ae,0x48039202039a338d,0x8cc8339094736df3,0x76e0b20334c6c141,0x9a3b8d8e82ec7411,0xdbaa03c75a6232ad,0xc26d325b4f95d98d,0xa62b698ad2485494,0x492492495a92b520,0x10f44a1e0261f670,0xcb1c839c29a7d7d0,0xa854cc01a6524994,0xcba1256a49449241,0x24122ca87d87d2a7,0xc270beaf0f3098c0,0x62b4fa7a4ca4a00d,0x2499490495a92512,0x49049041950da7f0,0xc4ef26fc9bf0d61f,0xcce13180e4df493,0xa928926524928924,0x920924828820588e,0x43faf1c1767f82eb,0xbf0598c1713b90eb,0xdf0003408c80c034,0x35221a0500091d,0x868140d21a0505d9,0x137f0eca6b94272b,0xe8f2f26331b4c572,0x8ad0a8542a42a492,0x3142a150a854286,0xdf3f42c14069342a,0x42a4941694924124,0x22c8344668acd55,0x9a4b3793d98c062b]:=by decide +kernel
theorem a19:Q 304 [0x1a69ab335e,0x6db34d5982e19619,0x5670d39af439af33,0x4d773e16f7cd9566,0x6c0ee6accd5982d6,0x1735672ab7e6ace5,0x59fec160b94172ac,0xcd6da7de87782c87,0x8782e10721fbacb,0x9e85152152092145,0x95a494a52150a2ca,0xd0a851656a94c834,0x62924124102ea34d,0x6684cd81bcd7ffcd,0xe4c6732194d24854,0x82428a9252949241,0x2150a2a4d529d068,0x852081751a6b3426,0x6c05e6c0ce6f2633,0x990ca62cac516562,0x8a2cad9b4db45159,0x958a33958a28aee3,0xdadeb8acb26b29f3,0xa1cecbcfa6f3817c,0xb3f2cdde7cc2ff0b,0xff2f96924ea4124c,0xa49dbf4a94cb79e9,0x24eba1249d42840a,0x7be827ae9d059acb,0x2f0982e01f05f20b,0x3182e057158ad242,0xa652753a825027a1,0x526524a242a7600d,0x3a9275d092081750,0x2cd659384c166305,0xc02e0be41663218a,0xc000d02400d000c6,0x8868140023b08124,0x340a0bb227ae1d94,0xd7284e5803e5e4c6,0x63698ae5811d242a,0x6527528ea501fb30,0x1ba1526524a042a7,0x53aea4d3a9251d85,0x288175d437d02cd6,0x58f84c162b05c00e,0xbe41663218acd34,0xd35660b86586559c,0x55f1239b0179af33,0x4d769e16edcd9566,0x6c04e6accd5982e0,0x1f05c02f2c01e0b8,0x1c160b94172accd,0x6da79e86782c87e8,0x2e71721fbacb9eff,0xfbcd66f37ebdf9f7,0xd5df477a5ff7123c,0x57eb379bb3ee2fb7,0x5eb4bfedff77fbd5,0x4753dff6a47fed66,0x9e3a18e60bbfcefe,0xfbfaefe7a42a150a,0x85492412428a9252,0x9485428b2b42a155,0x29906a1524824820,0x5d469acd099afe39,0xacb3793d9cc86530,0x1a00024661a0500,0xd000d48868140024,0x161a050348681417,0x641d876511ca1394,0x972f2bb31b4c5728,0xad24ea42a6524a3a,0x92653f7e85492810,0xa85492890a9d4eba,0x934ea51d40baea17,0xe816232c1c260b25,0x82c560be41663218,0xad214542a14549a1,0x52490490a90a2a4c,0xc6e9d2150a2cad0a,0x851656a94cced8c5,0x2482482250b7469a,0xcd099afdb9acb379,0x319cc56531451526,0x28a2bac9ac8a2cac,0x51436cb73e28a2ba,0xe9aebae9ae8ed0af,0x75666b2bfc26b325,0xacf9843cc62b15c9,0x7240668ce360b2,0xce4251cdcbcddb8,0x2c80cd31b050668e,0xe360a0bb1d04771d,0x6988caf709b4c96d,0x3e57663698ada62b]:=by decide +kernel
theorem a20:R 320 14 (p [0x10a90a2a490490a9,0x2412494a52150a2b,0xd52ad068d520916,0x51a6b3618734266c,0x1be6f30bf9cc0653,0x165628a28a2b369b,0x68a2cac515914d14,0x514376b82e2b2c9a,0xcd8d12f65e736fbc,0xe1272e3c26f3e642,0xf85ff97cb490a2a1,0x5241249251242a52,0x9485428ac354ab41,0xa35482459469acde,0x4d099b06b9b0f7d5,0xbe730194c5145165,0x62cac566d36d1451,0x4566d19da28ac377,0xbed703c5645345b1,0xa24ecbccd6f3e4b8,0x709bce5c7ab7ce72,0x9b94d24924924814,0x92495a92b52642a8,0x8358318098833c32,0xc720c6094d329949,0x32924ca093aee994,0xea153a994476994a,0xd493bce894924124,0x12363509ae13196f,0xe1384970f3098e1b,0xf158143206231002,0x2262062d87b60e05,0x28140a194711dc1,0xce1903500926380f,0x4801110222046c6c,0xa23e0066b018acb7,0x70980c9603e61bf3,0x180c560d341a0002,0x86ca5138068006d,0x4436d598341a6c1b,0xe0d069b06b8d4419,0xf25803000821b2c1,0x8e0502086cbe8149,0x589e81710c5269a,0xc3599b0379a69afd,0x3becf280e52d3e46,0x69af1b9a6bbbee33,0xb7fedfb9b2ace19f,0x34d587cd94d960bf,0x82de0af35b6aa7a9,0xff290e559c14fe9a,0xdb4ffd11721c13fe,0x9adb69fbac58e28a,0x2a4c514549bac9ac,0x8a2cac515dd765be,0xf14515d14d15d74d,0x753f7443dd5988cb,0x6f09ace09759f263,0x318ac5628a2a4c51,0x45759359145958a2,0x86d96f9c51457453,0x4575d35d1da1feea,0xcc465b384d664b59,0xf308798c562b94c8,0x3920331b1901e36,0x32037ade419c84a3,0x9b2782e2f7e0b203,0x31b05c6c14198d8e,0xe363a08edd441e3a,0x8edd43fe3ad3119,0x6beab6992da7caec,0xc6d315b4c562a4c5,0x152628a2bac9acb5,0x6e28b2b1450db2d9,0x38a28ae8a68aeba6,0xba3b823dd5988cb5,0x755acc96b3e610f3,0x18ac569215329d49,0x251d4a0876607f42,0xa4ca49409d152685,0x42a753aea4d3a925,0x1d8525102eba87ba,0x59acb470982c560,0xb2582f90598c862b])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20))))))
end Cp10u2d2
namespace Cp10u2d1
def R:=h7 B p10u2d1 p10u2d2 334 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d1 i n:=d1 Cp10u2d2.safe ok
theorem a0:Q 0 [0x6e,0xf3739b7cdae6cf36,0x39afcd6e6af3539a,0x7cd2e68f343acccf,0xe677337999ccbe65,0x7327991cc7e63731,0x7989caee56f2b395,0x7ca8e51727f935c9,0x9e4af30faccc2edb,0x307981c8ee44721b,0x90bc7ce5ff5997dc,0xbde5e72ef8cfc66e,0x257127869cbae327,0x2e7971fd11835c19,0xe4b25fbc98ce62b2,0x996fcb6e296bc549,0x8a28a5a71451568f,0x89b88a59f15262b6,0xc549c0cb2e58f2c3,0x8a931452bf8a2c0e,0x65772b7959c5160,0x629a2c0e066c2b47,0x123c3e88c562b063,0x84c964bf793198c5,0x62b14515b628a2a4,0xc56d8a930dba6ba2,0x8a9314515b62a4e0,0x6e957c515b6db0d8,0xa68a1b0d9a1b0daa,0x3c36a8f35661b2ab,0xaec45e1b59788c17,0xe1359792d65fcacb,0xfd61f98c562b1451,0x5b62a4c56d8a28a1,0xb74d7452a78a9314,0x5498a2c0dd2a38a1,0xb5478adb34a7e2b6,0xc56db6c3629a286c,0x36686d762270dacb,0xcd60b709acbd79eb,0x2f25acbe67ec3f31,0x8ac56537743652f7,0x436e86dd0daa3dd4,0x9aedd81baccf0dbb,0x3293bb0328fbacc,0xf28bc0c361b0db6d,0x89e7b0d86c361b54,0x786db60b0daec61e,0x1b3d8bfc3650ff44,0x60af09b0fd4eec3f,0xe587e6361fae3c56,0x2b14515b62a4c56d,0x8a28a1b74d745283,0x8a93145498a2c0dd,0x27f8a2b6c56d90c9,0xee2b6c51436db627,0x9ec50d86cd0daec6,0xe1b59788c14e135,0x9798d65e4b597f2c,0x3f318ac5669a693b,0xcd34d5d80e501ca4,0xe7352669a4df34d3,0xd9ec9ae4cf365599,0xa4c734d3d9ec86db,0x599ecf7290e5599a,0xdb5d887c86e317f9,0xed51fe88c13e1325,0xa9dfde4c663158af,0x57ab14515b62a4c5,0x6d8a28a1b74d7452,0x5fa4c96e2a4c5152,0x628b037495e28adb,0x15b61b6daa3c94e2,0xb6c51436290db6b3,0xd86cd0daec42e1b,0x59788c12e135978a,0xd65e4b597f2c3f31,0x8ac5649f74364977,0x436e923c36e86d51,0xeea4d76ec0dd6678,0x6dd81921dd0db13d,0xd23f91de061b0d86,0xc361b54786db67b0,0xd86d51ea8f0586d7,0x62f70d82d52e1b23,0x7fa2303384d87e4b,0x61ff2c3f31b0ffd1,0x58ac8cee86c8bee8,0x6db6e915c36e86dd,0x21bb037599f03227,0xba930dbb037488f0,0x30db6c36db0d86c3,0x61b3d86c8643f0d8,0x67c36a8f54782c36,0xbb17786fd11817c2,0x6c3f25b0fcc6c3f7,0x57b0fcc62b159a69,0xab334d35e60b85a6,0x395666a4cd35e66,0x9a7b8486e42f3655,0x99a42734d059b29b,0x2accd6d82c164380,0xb8f3d761ff2190d5,0x2e0b547b0dc46057,0x9b0dc96c37e5f0e,0x63158ad86fe82dd0,0xd907dd0db6dd20b8,0x6dd0dba437416e90,0x3c80e3ff75260b74,0x7ee3ef747cf086db,0x61b6d86c361b0d90,0xc361b1efaa3c7ae1,0xb0cf86c364380b8f,0x3d762e70fb87bc37,0xe88c09e132592c56,0x2bf58fe63318ac56,0x3c71df8edc75e3b1,0xd38e7d763971d8e3,0xd763b1c3aec6fe37,0x71b7aed68e3675d8,0xd7c6ae34f5a38d1c,0x67e3375a38cbc64e,0x31f18baed76bb187,0xaec60ebb5daec5fe,0xbb6daec5eebb177a,0xed762e75daa5d76a,0x8f5d865c31fe88c0,0x6e132592fde4c663,0x158ad168b16f8b5c,0x59e2c715f8adc55e,0x2a714f8a5c51e287,0x13f89dc4de26712f,0x895c49e24711f88d,0xc45e22710f885c41,0xe2070ff87dc3de1e,0x70effa2301784c96,0x4bf79158ad165b05,0xba1b0ebba1b7436d,0xb7439e1b7486e82d,0xd0e386dd0df86ddd,0x4986bdd0d3c21b0d,0x86db61b6d86c3643,0xd86db61b0cf86c3,0x6430daec32e18ff4,0x460270992c97ef22,0xb1598cc62b15861c,0x2617f5585dc2de16,0x70af855c29e14709,0xf84dc25e12708ffa,0x11709843c20f1b8d,0x83fc260f7077839c,0x260df55835c19e0c,0x70982fc16e0af053,0x827c12e08f04381f,0xc0ee06ff40ce05f0,0x2b813c08fe80fe15,0xe037017809c03fe8,0x5daae00ff400f93]:=by decide +kernel
theorem a1:Q 16 [0x28a2a4db,0x628adb0dba6ba2a2,0x5c5498a88f152628,0xa7b774dae28adb15,0xb61b2978adb349de,0x2b6c56d8adb0daa3,0xc36a8f349ce1b503,0x86c36686c76e2cf0,0xdacbcd617709acbc,0x96b2f4ffacbe6663,0x318ac569f749b6d2,0x697f4b7a49d21e8a,0xf4f7a4d3cedb499e,0xbce1e6cf2d3b6db6,0x9df4eba73d38e497,0x22facc83e3af1638,0x75fd3585bc269bf4,0xdbfbc98cc62b158a,0x9af15262b6c549ba,0xa8f15266a69c5498,0xa28a936d8a2bac9a,0xc8a2cac51436c9b1,0xc514574534575d35,0xd1d8afdd59fab311,0x859c26b325ace66a,0x97318ac5628a2b6c,0x51526db0dba6ba28,0xa9314515b62a4cf4,0xee9afc514515b62b,0x6c3629a286c36686,0xc36a8f0daa3cd598,0x6d33e3a715b86d65,0xe230af84d65e4b59,0x7f2b2ff4c663158a,0xc54cb8a931526db4,0xc78a937551ec915c,0x69876482e28a931,0x526db4bf8a2a4db6,0xeb26b228b2b14595,0x9e7d935b8a2a4c57,0x453457491ee9af37,0x473e2af7567eacfd,0xab84d664b59ad5c,0xc663158ad2eee86d,0x2dee86dd7523e917,0x5dba8877506e1b74,0xf2e78f757677f752,0xce6af5a386c361b0,0xd86d51e1b6daec36,0x1b0d86d51e1b6d82,0xc36bb1cb86d7637f,0xda57fd11853c264,0xb25fbc98cc663318,0xac569574a7b29375,0x28edb49fb29375b6,0xc915c069376439e9,0x2f65d493b2eb2ea4,0x7d22e03650feca0b,0xdd64f0ec9a9f175d,0x75d01baebb0ba3b1,0xc7bbefbeaffc28e1,0x32592fde4c663158,0xacd34d4879a69abb,0x180d14e89f34d41,0x39a69d9d68e69f34,0xb9b2accd4839a6ae,0xcd94d949ce6b6d76,0x436990e5599adb5d,0x8a9c86bb1bf90d51,0xfe88c27e132592fd,0xe4c663158ac562b4,0x7fa3dd1de8e76526,0xea37db68d76526eb,0x6d920bba8cf463a2,0xfd90e7c2ca2ddd45,0x7b2eb2eb203453a2,0x7e16503eeb275f64,0xd1f8baebae80dd75,0xd01ba3b1c38a7c52,0xeefbefaaf709b84c,0x964bf793198c562b,0x1451512e28a88f15,0x2628a88743f9b08a,0x93958a2c0e0665f3,0x2b8a28b0314d1456,0xd8adba4a3f035479,0xab3150ef03819a0b,0x5d89fc17e9ac22e1,0x365a9dd0de867f79,0x319cc565315262a4,0xc5145498b2b14575,0x935915b62a4dd49a,0xa3d0be2a4c069342,0xba13c5498a93958a,0x2c0d93278a2a4c54,0x9baccf15266937c5,0x49bae9aead1c4eee,0xacc46b325843e36b,0x325acf97bf98c562,0xb95a11e5683f95a4,0xe56837417a09d03e,0x9395b33d02f2b407,0xa01e567f7959d5db,0xe6472bfb33d99ef,0x32078d9c4de1c7a5,0xf4d55eaaf083c6e9,0x7cac1d60fcbe58a2,0x8adb1451456d8a93,0x6d9ffc36e9ae8a29,0xfdc549b0e06e98fc,0x514515b62b6db67e,0xf0d8a68a1b0d9a0b,0xa589e1b5479ab305,0x9f9d762670dacbc4,0x60ff09acbd96b2fe,0x565feb0fcc62b158,0xa93152628a2a4c51,0x4595bac9ac8adb15,0x26ea4d51e7df1526,0x3499f5cf9e2a4c5,0x16562a4d870364c6,0xe28a2ba29a2bae9a,0xe8fdc6be25f75662,0x359af3c1ee0ef599,0x2d66faf3198c562b,0x3e39efcf6e7af0d9,0xe9cf3e7973c79e1e,0x677f3bb9dbcece7,0x5f81c0ceaf0381c0,0xcdeeb67317c0e070,0x381949e070328fc0,0xdb674f3a39ee0703,0x243c0e06c4f81aa3,0xcf63ef1ab8d3c35f,0x24f1939cfce6fe88,0xc1ce132592fde4c6,0x733979c9c565364e,0x3eca4ce2ecba70f6,0x5d65d6568ecbaa8f,0x6526eaa3d949ad1d,0x99e70737fb29381b,0x2d87759819bdd6ce,0x62781baebae9edd7,0x5d85d5a38d1ddf44,0x6f7f31837d56f7f2,0x5bdff97bf98c562b]:=by decide +kernel
theorem a2:R 32 2 (p [0x15,0x26db153ee28a2a5d,0xd25e6c228a83f145,0x3e39c5cdde6e7145,0x4478aa6f49a99c56,0xd8aa5f49a95e93bf,0xa93d48e6ace151f8,0xa294dc534524f919,0xcd058f1c5be0bf4d,0x618709a8dd45ecb6,0x5fbc98ce62b298a9,0x36da89c5498adb15,0x26ea4d51ea1f1526,0x349a85d41e2a4c5,0x49b6c5498a28a937,0x5935945b8a2cac51,0x4f7ec9b7c5145745,0x34575d35d1df8b5d,0xd59fab31185fd56b,0x325acf93198c562b])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R:=h7 B p10u2d0 p10u2d1 34 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d0 i n:=d1 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x43c41c3fc3dc,0x3bc39c37c35c33c3,0x1c2fc2dc2bc29c27,0xc25c23c21c1fc1dc,0x1bc19c17c15c13c1,0x1c0fc0dc0bc09c07,0xc05c03fd1180384c,0x964bf793198c562b])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬b9 full b4 (b7.p6 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.not,[5]⟩,⟨.and,[0,1]⟩,⟨.and,[4,7]⟩,⟨.not,[3]⟩,⟨.or,[4,9]⟩,⟨.or,[6,7]⟩,⟨.and,[2,11]⟩,⟨.and,[5,10]⟩,⟨.or,[12,13]⟩,⟨.and,[0,4]⟩,⟨.not,[8]⟩,⟨.or,[14,15]⟩,⟨.and,[16,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(8608491047367143664 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_128286__k13
open PEqualNP.Outside.V_meta_128286__k13 in
theorem PEqualNP.Outside.V_meta_128286__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608491047367143664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608491047367143664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
