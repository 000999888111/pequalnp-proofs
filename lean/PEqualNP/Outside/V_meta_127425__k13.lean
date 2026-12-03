import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127425__k13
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
theorem cp (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d6 d w g):=by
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
def l6 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d6 d l g]) w
theorem w9 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l6 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d6 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cp d supply g)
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
theorem dv (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d6 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval,hi]
   · simp [d6,op,h,GateOp.eval,p5]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p5]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval]
   · simp [d6,op,h,GateOp.eval,p5]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p5]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d6,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d6,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p5]
theorem bz (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l6 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l6 d gs (w++[d6 d w g])).map (·.testBit i) =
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
theorem j0 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:m0 R S k) (a:Nat):m0 R (insert a S) (k+1):=by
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
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h8 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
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
def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j5,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q3 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q3 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h8.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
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
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jy c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d1 c dr,d1 c dq,←eb] using change
   have fact:=v4 c _ _ _ g
   exact ⟨by simpa [h7,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d1 c dr,d1 c dq,←ea] using change
     have fact:=r8 c _ _ _ g
     exact ⟨by simpa [h7,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:m0 (j6 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):m0 (j6 d out (h3 a b tail)) (r7 a b ka kb tail) k:=by
 let K:=r7 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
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
  (wi:w=a\/w=b) {r} (sv:f7 d out (h3 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m1 (h7 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q3]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h8.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r4 (K:=K) (h7 d a b c) _ _ _ hi hj edge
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
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem l3.color {d out b S} (h:l3 d out b S):∃ k,m0 (j6 d out S) S k/\k+S.card<=b+2:=by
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
    · have ext:=j0 (n5 _ _ _) hcore a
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
    · simpa [h3,r7,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j0 (n5 _ _ _) hcore b
      simpa [h3,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j0 (n5 _ _ _) hcore a
      simpa [h3,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j0 (n5 _ _ _) (j0 (n5 _ _ _) hcore b) a
      simpa [h3,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g7.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g7.f6
inductive j1 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j1 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j1 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j1 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j1 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j1 d out (s+1) u (insert a (insert b tail))
theorem j1.binRun {d out b u:Nat} {S:Finset Nat} (r:j1 d out b u S):l3 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jk {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j1 d out b u S:=by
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
theorem d7 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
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
      · intro x hx; exact d7 h x (g8 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=18446613011357469647
def h5:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q5 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jt {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q5 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j1 full b4 b u h5.toFinset:=by
 have rawValid:∀ x∈h5,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h5.map (·.testBit i.val)=q5 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y9 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
 have ess:∀ x∈h5,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h5,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h5.toFinset:=gp run sub (fun x hx=>by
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
def l2 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !p0 z l
theorem m5 (d:Nat) (l:List Nat) (z:Nat):l2 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l2,d8,h0,hd,cj]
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
    | inr m=>exact Nat.lt_trans hlt (d7 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply f0 _ (ih (f3 hl) ht_ni);intro x hx
    cases bv hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d7 hl x m
theorem y0 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply f0 _ (ih (f3 hl))
    intro x hx;exact d7 hl x (List.mem_filter.mp hx).1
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
def l1 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem jz {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p3 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bf k,rfl⟩
theorem fw {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l1 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bf op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bf ka,List.mem_map.mpr ⟨kb,bf kb,rfl⟩⟩
theorem kh {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l1 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fw (d:=d) hb ha lt op kb ka (by simpa only [fm d a b] using pass)
   rwa [fm d a b,hh] at h
 · exact fw ha hb lt op ka kb pass
theorem jd {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j1 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p3 d l,j1 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l1 d l,j1 d out b' u t.toFinset):=by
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
 ∃ b u,b<=s.bin/\u<=s.inv/\j1 d out b u s.words.toFinset
def y1 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n6 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p3 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l1 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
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
theorem t6 {d out b u:Nat} {s:Finset Nat} (run:j1 d out b u s):w2 d out s u:=by
 induction run with
 | done=>exact gr _ _
 | unary _ _ _ _ _ _ ih=>exact gf ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fk ih
theorem n0 {d out b u r:Nat} {ws xs:List Nat} (run:j1 d out b u ws.toFinset) (h:v5 d ws r xs=true):d2 out r xs < 2^u :=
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
def h4 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f2 ds w) :: h4 ds ws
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
theorem w7 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h4 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cz {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q2 (h4 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k1 (i,f2 ds i) (j,f2 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h4,q2,Bool.and_eq_true] at hp;have hlt:=d7 hord;intro i hi j hj hij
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
  q2 (h4 (c7 ws) vs)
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
def s1 (b u:Nat):State:=⟨h5,b,u⟩
end b7
namespace g7.f6
def y5 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z4
open b0
def q9 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem j0 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q9 R P S k) (a:Nat):q9 R P (insert a S) (k+1):=by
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
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h8 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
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
def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j5,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q3 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q3 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h8.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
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
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jy c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d1 c dr,d1 c dq,←eb] using change
   have fact:=v4 c _ _ _ g
   exact ⟨by simpa [h7,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d1 c dr,d1 c dq,←ea] using change
     have fact:=r8 c _ _ _ g
     exact ⟨by simpa [h7,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:q9 (j6 d out (q3 d a b c ka kb tail)) (y5 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):q9 (j6 d out (h3 a b tail)) (y5 d out (h3 a b tail)) (r7 a b ka kb tail) k:=by
 let K:=r7 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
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
  (wi:w=a\/w=b) {r} (sv:f7 d out (h3 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m1 (h7 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q3]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h8.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r4 (K:=K) (h7 d a b c) _ _ _ hi hj edge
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
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem dm {d out b S} (h:l3 d out b S):∃ k,q9 (j6 d out S) (y5 d out S) S k/\k+S.card<=b+2:=by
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
    · have ext:=j0 (n5 _ _ _) hcore a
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
    · simpa [h3,r7,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j0 (n5 _ _ _) hcore b
      simpa [h3,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j0 (n5 _ _ _) hcore a
      simpa [h3,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j0 (n5 _ _ _) (j0 (n5 _ _ _) hcore b) a
      simpa [h3,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z4
theorem l3.markedColor {d out b S} (run:l3 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j6 d out S i j->c i≠c j)/\(∀ i∈S,y5 d out S i->0<c i)/\m+S.card<=b+2:=by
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
theorem t3 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h4 ds vs)=true):(∀ i∈vs,q0 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,f2 ds i) (j,f2 ds j)=true):=by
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
     | inr mj=>exact t9 hp.1.2 _ (w7 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h4 (c7 ws) vs)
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
theorem t5 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k6 c5 out ins).1=m8 ins/\(k6 c5 out ins).2=h4 ds (ins.map Prod.fst):=by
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
  simp only [k6,m8,h4,List.map_cons]
  change (d|||(k6 c5 (out|||d) rest).1=d|||m8 rest) /\
   ((w,v3 (c5^^^(c5&&&(out|||(k6 c5 (out|||d) rest).1)))&&&full) :: (k6 c5 (out|||d) rest).2=(w,f2 ds w) :: h4 ds (rest.map Prod.fst))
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
theorem gd {b u:Nat} (run:j1 full b4 b u h5.toFinset):9<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s1 8 u).words 58 (s1 8 u).bin=true:=by
    change c4.g2 h5 58 8=true;decide +kernel
   exact c4.n1 cert ⟨b,u,by change b<=8; omega,by rfl,run⟩
 · have bound:=n0 (r:=0) (xs:=[4,6,14]) run (by decide +kernel)
   have two:d2 b4 0 [4,6,14]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kf {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\9<=b/\2<=u/\j1 full b4 b u h5.toFinset:=by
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
  let cur:=match l2 full ws z with | true=>x9 st ws bin u ds a a z nd x7 | false=>[]
  cur++n2 st ws bin u nd ds rest
theorem dg (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n2 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r0 ws bin u ds a a z r3 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l2 full ws (p8 full a.1) with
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
   cases hal:l2 full ws (p8 full a.1) with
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
   let c0:=match l2 full ws z0 with | true=>x9 st ws b1 inv ds a b z0 nd v7 | false=>[]
   let z1:=r6 full true a.1 b.1
   let c1:=match l2 full ws z1 with | true=>x9 st ws b1 inv ds a b z1 nd v7 | false=>[]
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
   · cases hal:l2 full ws (r6 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m5] at hal;exact j7 hord (m7 hal) t h0
   · cases hal:l2 full ws (r6 full true a.1 b.1) with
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
 let u:=Nat.land code 7;let xs:=c8 h5 (Nat.land (Nat.shiftRight code 3) 63)++jj dict 5 (Nat.shiftRight code 9)
 ⟨db xs [],Nat.sub total u,u⟩
def g9 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:g9 bank start a) (y:g9 bank (start+a) b):g9 bank start (a+b):=by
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
def l0 (book:fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fc {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x1 c4.c5 syms bank next split ebits emask start len code=true):g9 bank start len:=by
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
theorem d4 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:l0 book bank next split ebits start len code=true):g9 bank start len :=
 fc later pass
theorem d3 {dict total n width pages} (safe:g9 (d5 dict total n width pages) 0 n):∀ i t,d5 dict total n width pages i=some t->¬c2 full b4 t:=by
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
def B:fz:=⟨[],(N (N (f8 0x103 0x187 0 0 0 0 0 0) (f8 0xc3 0x14b 0 0 0 0 0 0) (f8 0x143 0x91 0 0 0 0 0 0) (f8 0x1c61a48 0xd 0 0 0 0 0 0) (f8 0x8b 0x1618400 0 0 0 0 0 0) (f8 0x1a3 0x1a6d71c 0 0 0 0 0 0) (f8 0x25 0x133 0 0 0 0 0 0) (L 0x47)) (N (f8 0x43 0x29 0 0 0 0 0 0) (f8 0x171c504 0xb5 0 0 0 0 0 0) (f8 0xa3 0xeb 0 0 0 0 0 0) (f8 0x113 0x37 0 0 0 0 0 0) (f8 0x123 0x51 0 0 0 0 0 0) (f8 0x1c74d24 0xf 0 0 0 0 0 0) (f8 0x45 0x1a7 0 0 0 0 0 0) (L 0x73)) (N (f8 0x83 0x15 0 0 0 0 0 0) (f8 0x29aea88 0x12b 0 0 0 0 0 0) (f8 0x53 0x147 0 0 0 0 0 0) (f8 0x4b 0x1d3 0 0 0 0 0 0) (f8 0x1d 0x8d 0 0 0 0 0 0) (f8 0x27 0x1f 0 0 0 0 0 0) (f8 0x107 0x1cb 0 0 0 0 0 0) (L 0x87)) (N (f8 0x23 0x383 0 0 0 0 0 0) (f8 0xb 0x117 0 0 0 0 0 0) (f8 0x10b 0x31 0 0 0 0 0 0) (f8 0x1575c60 0x2c3 0 0 0 0 0 0) (f8 0x283 0xa1 0 0 0 0 0 0) (f8 0x193 0x2f 0 0 0 0 0 0) (f8 0x3b 0x313 0 0 0 0 0 0) (L 0x163)) (N (f8 0xe18400 0x17 0 0 0 0 0 0) (f8 0x63 0x213 0 0 0 0 0 0) (f8 0x1a49618 0x65 0 0 0 0 0 0) (f8 0x93 0x67 0 0 0 0 0 0) (f8 0xcb 0xf3 0 0 0 0 0 0) (f8 0x49 0x4d 0 0 0 0 0 0) (f8 0x20b 0x323 0 0 0 0 0 0) (L 0xe3)) (N (f8 0x183 0x153 0 0 0 0 0 0) (f8 0x2a8a000 0x85 0 0 0 0 0 0) (f8 0x24d1440 0xa7 0 0 0 0 0 0) (f8 0x1c3 0x127 0 0 0 0 0 0) (f8 0x403 0x109 0 0 0 0 0 0) (f8 0x231 0x69 0 0 0 0 0 0) (L 0x1649a60) (L 0x1b)) (N (f8 0x203 0x5b 0 0 0 0 0 0) (f8 0x303 0xc9 0 0 0 0 0 0) (f8 0x7 0xb3 0 0 0 0 0 0) (f8 0x261 0xc5 0 0 0 0 0 0) (f8 0x1efae98 0x16b 0 0 0 0 0 0) (f8 0x18b 0x97 0 0 0 0 0 0) (L 0x89) (L 0x243)) (N (f8 0x13 0xc7 0 0 0 0 0 0) (f8 0x33 0x57 0 0 0 0 0 0) (f8 0x2b 0x223 0 0 0 0 0 0) (f8 0xd3ce18 0x343 0 0 0 0 0 0) (f8 0xd3 0x207 0 0 0 0 0 0) (f8 0x6b 0x111 0 0 0 0 0 0) (L 0xab) (L 0x2e9a4d0)))⟩
def E:T8:=(N (N (f8 0xaa00aa00aa00aa00 0xffff0000ffff3333 0xfffffffff0f03030 0xff00000fff 0 0 0 0) (f8 0xff00ff00ff00ff 0xfffffffffcfcfcfc 0xcccccccccc00cc00 0xabafabafabafabaf 0 0 0 0) (f8 0x33333333 0xcccccc00cccccc00 0xffffff00ff00ff00 0xff33ff33f333f333 0 0 0 0) (f8 0xffffffff 0xfffffffff000f000 0xcc000000cc 0xffffff33f0f0f030 0 0 0 0) (f8 0xcccccccccfcfcfcf 0xfcfcfcfcf0f0f0f0 0xaa00bbffaa00bbff 0 0 0 0 0) (f8 0xf000f000f000f000 0xffccffccffccffcc 0xff003300f0003000 0 0 0 0 0) (f8 0xcc00cc00cc00cc 0xaa00aaffaa00aaff 0xffff0033ffff0033 0 0 0 0 0) (f8 0x33ff030f33ff 0xffff0000cccc0000 0xffffffff0f0f0f0f 0 0 0 0 0)) (N (f8 0xfffffffff0f0f0f0 0x3030303 0xffffffffffffcc00 0xf000f030f030f 0 0 0 0) (f8 0xffff3333f0f03030 0x30f33ff030f33ff 0xeeaaeeaaeeaaeeaa 0xcccccccc88888888 0 0 0 0) (f8 0xaaffaaffaaffaaff 0xff00ff00ff33ff33 0xffffff00ffffff0f 0xff33ff33ff3fff3f 0 0 0 0) (f8 0xff000000ff 0xffffffffff000000 0xff0f0f0fff 0 0 0 0 0) (f8 0x333300003333 0xff003300ff003300 0xaa22aa22aa22aa22 0 0 0 0 0) (f8 0xf0f03030f0f03030 0xffffaaaaaaaaaaaa 0xff00ff00ff0fff0f 0 0 0 0 0) (f8 0x303030303030303 0xaaaaaa00aaaaaa00 0xffff00ff000000ff 0 0 0 0 0) (f8 0xff000000ff0000 0xffff3333ffff0000 0xffffffffc0c0c0c0 0 0 0 0 0)) (N (f8 0xcc00cc00cc00cc00 0x3333333300000000 0x1133113311331133 0x3f003f003f003f 0 0 0 0) (f8 0xf0f0f0f 0xcc88cc88cc88cc88 0xeecceecceecceecc 0xfcfcfcfcfcf0fcf0 0 0 0 0) (f8 0xf0f0f0f0f0f0f0f 0xfff0fff0fff0fff0 0xffffff33ff00ff00 0xffc0ffc0ffc0ffc0 0 0 0 0) (f8 0xffffccccffffcccc 0xff00ff00 0x3300ff003300ff 0 0 0 0 0) (f8 0x30f030f030f030f 0xff00ff0000000000 0xcc00cc00ff33ff33 0 0 0 0 0) (f8 0xffffcc00fcf0cc00 0xffffffff00ff0000 0xff33ff3300000000 0 0 0 0 0) (f8 0xffff0000ff000000 0xccc0cc00ccc0cc00 0xffff0303ffff0303 0 0 0 0 0) (f8 0xff00ff00cc00cc00 0xffff3333ffff3f3f 0xffffffffcccc0000 0 0 0 0 0)) (N (f8 0x3333333333333333 0x5555555555555555 0xa800a800a800a800 0x3030303030f030f 0 0 0 0) (f8 0xffff0000ffff 0xccccccccc0c0c0c0 0xf0f0f0f000000000 0xff00ff00aa00aa00 0 0 0 0) (f8 0x33ff33ff33ff33ff 0xffff3333ffff3030 0x3333 0xfff0fff0fcf0fcf0 0 0 0 0) (f8 0xcccc0000cccc 0xf00ff000f00ff 0x333f33ff333f33ff 0 0 0 0 0) (f8 0xffffcc00ffffcc00 0xfff0fff0f0f0f0f0 0xcc00cccccc00cccc 0 0 0 0 0) (f8 0xfcfcfcfcfcfcfcfc 0xf0f0f0f0 0xff33ff33f030f030 0 0 0 0 0) (f8 0xfc00fc00fc00fc00 0xcccc0000cccc0c0c 0xffff030fffff030f 0 0 0 0 0) (f8 0xfff0ff00fff0ff00 0xffffbbbbaaaaaaaa 0xfffffffffc00fc00 0 0 0 0 0)) (N (f8 0xffff3333ffff3333 0xf3f3f3f3f0f0f0f0 0xaa0faaffaa0faaff 0x333f333f333f333f 0 0 0 0) (f8 0xff33ff33ff33ff33 0xee00ee00ee00ee00 0xffaaffaaff00ff00 0xff0fff0fff0fff0f 0 0 0 0) (f8 0xfcf0fcf0fcf0fcf0 0xffffff00fff0ff00 0x33ff 0xfff33333fff33333 0 0 0 0) (f8 0xffff0000ffff0f0f 0xaaaaaaffaaaaaaff 0xa8a0a8a0a8a0a8a0 0 0 0 0 0) (f8 0xffffaa00aa00aa00 0xffffffff00ff00ff 0xcccccc00ccc0cc00 0 0 0 0 0) (f8 0xffffaa00ffffaa00 0xff000f00ff 0xff33ff33ff30ff30 0 0 0 0 0) (f8 0xfcf0cc00fcf0cc00 0xf3f33333f3f33333 0xffff3333fcf03030 0 0 0 0 0) (f8 0xffffbb33aa00aa00 0xffffcc00cc00cc00 0xfffffffffff0fff0 0 0 0 0 0)) (N (f8 0xffffffffffff0000 0xff00ff00f000f000 0xaaaaaaaa00000000 0xaa00aa00a800a800 0 0 0 0) (f8 0xffff000000000000 0xff00ff33ff00ff33 0xffff000033330000 0xff330000ff330000 0 0 0 0) (f8 0xff000000ff000000 0x55ff55ff55ff55ff 0x3f3f3f3f 0xffff333333333333 0 0 0 0) (f8 0xffff333300000000 0xc0c0c0c0c0c0c0c0 0xaa00aa22aa00aa22 0 0 0 0 0) (f8 0x3333333330303030 0xffffffffaaaaaaaa 0xccccccccccc0ccc0 0 0 0 0 0) (f8 0xffff 0xf000f000f000f 0xffccff00ffccff00 0 0 0 0 0) (f8 0xffffffffcc00cc00 0xff00ff00fc00fc00 0xffffff33fff0ff30 0 0 0 0 0) (f8 0xfffffffff0f00000 0xffffff0000000000 0xffffffffffffcccc 0 0 0 0 0)) (N (f8 0xffff0000f0f00000 0xffff3333f3f33333 0xab03ab03ab03ab03 0xaa00aa00ab03ab03 0 0 0 0) (f8 0xffffff00ffffff00 0x30f030f 0xffff0000aaaa0000 0xff333333ff333333 0 0 0 0) (f8 0xf0f00000f0f00000 0xffffccccfcfccccc 0xcccccccc 0xffffccccff00cc00 0 0 0 0) (f8 0xffff0000aa000000 0xcccccccc00000000 0xaa00aaffaa0faaff 0 0 0 0 0) (f8 0xaaaaaaaaaa00aa00 0x33003300330033 0xcccccccccccc0000 0 0 0 0 0) (f8 0xffff0000 0x333333ff333333ff 0xfff3fff3f0f0f0f0 0 0 0 0 0) (f8 0x33ff000033ff 0xff00ff00ff000000 0xffffff33ffffff33 0 0 0 0 0) (f8 0xcccc0f0fcfcf 0xffffff00f0f0f000 0xf000f 0 0 0 0 0)) (N (f8 0xffffffffcccccccc 0xfffff3f3f0f0f0f0 0xccc0ccc0ccc0ccc0 0xab0fbbffab0fbbff 0 0 0 0) (f8 0xffffffffaa00aa00 0xbb33bb33bb33bb33 0xfffff0f0f0f0f0f0 0xff33ff3333333333 0 0 0 0) (f8 0xffffffff0000ffff 0xffffffff33333333 0xff00ffff 0xffffff00fffff000 0 0 0 0) (f8 0xffffffffff00ff00 0xeeeeeeeeeeeeeeee 0xaa00bb33aa00bb33 0 0 0 0 0) (f8 0xcccc0000cccc0000 0x333333333f3f3f3f 0xfcf00000fcf00000 0 0 0 0 0) (f8 0xff00ffffff00ffff 0x5500550055005500 0xffff0000f3f30303 0 0 0 0 0) (f8 0xfffffffffcf0fcf0 0xfff00000fff00000 0xfffffff0f0f0f0f0 0 0 0 0 0) (f8 0xffaaffaaffaaffaa 0xffffffff000000ff 0xff000000f0 0 0 0 0 0)))
def p9u3d0:=d5 E 12 1 9 (L 0x1fb)
def p9u3d1:=d5 E 11 16 16 (q [0xdfb05db11fb1ffb,0x7fb03f333fa32fa,0x19fa197a13fa13ba,0x27da09fa09ea89f2])
def p9u3d2:=d5 E 10 99 25 (N (q [0x809,0xfc86027a81013956,0x9ea1e04f505027,0xa80813c43409ea08,0x9f480027e43113e,0x40889d21044f90f2,0x27c81913e400e1f2]) (q [0xb9,0xed0f09f68184fb40,0x427d22609ec9304e,0x643013f40809da10,0x4f5002c7e80017f,0x40c09ea0204f9000,0x6fe82067f21019f9]) (q [0x1e09,0xdd001d7e81827740,0x413b20031fd00097,0xc84833f21813ba04,0x9cd0804eeb28277,0x42475ba1231dd120,0x4ec8304fb42027da]) (q [0x1e0c,0xbd03067e80833e40,0x61fa001cfd02065,0x684032f460197a06,0xcbd01065c98032f,0x430397a0c09fd020,0x4f684027f400cbfa]) (q [0x619,0xfd010cfc8016ff40,0xd9da0097fd0f0cb,0xe8c8bdf40c32fa02,0x1979192dbe8c9b1b,0x4652efa0c0cbd020,0x67684033f40031fa]) (q [0x40f,0xed800d7e8300ff60,0x807db0015ed800a7,0xe83007e60803d310,0x1f98300ecc015be,0x41832fa04196d080,0xcbe87867f4005ffa]) (q [0x1,0x77e8002fb40023fa]) Z)
def p9u3d3:=d5 E 9 192 34 (N (N (q [0x20404e8,0x4004809e10014027,0xa4001809f9000202,0x76400000bf900030,0x27a4000409f10000,0x6fe4103c89d20c0,0x3227c8100c89d200,0x15227480018e1f20,0x2387480020e1f2]) (q [0x1001067c,0x8006003f20601066,0xc8000861da000052,0x7a800c007ba00020,0xe768002039ea0003,0xe7a8000439f2041,0x8061684060187a04,0x306568c00c197a0,0x150656810041952]) Z Z Z Z Z Z) (N (q [0x504fe,0x4001075f9020404e,0xc4004809f1040f02,0x728101409ca00580,0x2fa8300409e20401,0x2708280409e2040,0xd02728680409a200,0x418fa4301013e90,0x40404f24281013e9]) (q [0x150cb6,0x808645ef206010ca,0xc87864b6ba000c05,0xf64003023f900020,0xc368002030fa040f,0x6568300c197a040,0x306768006007fa00,0x1506768005019f90,0xc01065c8100419d2]) Z Z Z Z Z Z) (N (q [0x580cbe,0x4001433f9000417f,0xe4181033e902040c,0xfc4003433f900043,0x6764000023f90404,0x6764006009f9060,0x4067a4081019f100,0x30027e4301013f90,0x40404f64401013e9]) (q [0x32b6c,0x8103c32da001a0cf,0xe400085eda000817,0xbe8300c32fa04030,0xcb68000c5ffa0c01,0xcbc8100432d2100,0x10cbc800045ff206,0x10cec8003cb7ba0,0x1a0cbe418645efa]) Z Z Z Z Z Z) (N (q [0x260918e6,0x4904c13910004177,0xe400080bda000802,0xfa8300c09ea04030,0x2728001407ea0015,0x2728300409f2040,0x102748400409e200,0x500fc8180409a20,0x206f68003403b2]) (q [0xf05f6,0x8000835da0003177,0xe8000c17da000011,0xf68001829fa00020,0xa76800045df20001,0x5f48000423f20c0,0x300ecc100c039300,0x10a6c80018adf20,0x22b7480020adf2]) Z Z Z Z Z Z) (q [0x1409f6,0x4300427d2100109f,0x48180427920c1304,0xf64404c13d91e130,0x4e64184c13990213,0x4e44004c63d9001,0x209f44304c139910,0x1304e6402e41399c,0xa1304e6498247599]) (q [0x90e7e,0x4004819f100000d7,0xe40024179904091d,0x66801ac13ba00300,0x4ee41024639a0c12,0x4ec810481392101,0x204ec8019425b200,0x121d6c8004c5dd90,0x130d764300c27da]) (q [0x35fe,0x8300c13ba040304e,0x68000c75ba001504,0xe68300413b204010,0x4e48400413b20002,0x18f68000463b2000,0x6097c8000825d200,0x8097c8102419d91,0x9067e4006013f9]) (q [0x1001065c,0x8c00419720601064,0xc810c0195a00a406,0x5a9800c193a040c0,0xe5684030396a060c,0xe5a808303972000,0x9177e4002417d900,0x908fe4103c139a0,0x6507ee8000875da]))
def p9u3d4:=d5 E 8 160 41 (N (N (q [0x8,0x2404e0800a120278,0x40060a013d200105,0x9c900000a14f48,0x21402684000010,0x17b200300c09e900,0x80604e480000501,0xfa400600813e2001,0x409d100000a01f,0x8800601026840000,0x1037b200003403b1]) (q [0x345bdc8c021917ac,0x801a0c96d7200006,0x16d9000030117c8,0x1e0c05d64003060,0x2fb200106006da00,0x460cec80041406,0x7640000c053f2000,0x83017d100041811f,0x880041800b480080,0xc005e46018041932]) Z Z Z Z Z Z) (N (q [0x1004,0x809c8a0020404e8,0x400609013e200104,0x809d100202404f08,0x5097c4000050,0x139420280409c210,0x340204c100040418,0xf24001020c742202,0x81013c930040809d,0x88020404e04a010,0x20274200304809e1]) (q [0x340bec800014177e,0x40000a02fb200180,0x45db2000c020bc90,0xc010a6c8002008,0x532400300cadb200,0x80656c900041a0c,0xb64002018bdb4001,0x45ed20020022f7,0x91806010cac84030,0x865240018045fb2]) Z Z Z Z Z Z) (q [0x14,0x219f880020417fc,0x4601020674200680,0x433b100000a6cec8,0x108fc40020c0,0x11b220181019c900,0x600604f488020406,0x74401800813e2300,0x81019a100c00604d,0x480040504f640080,0x2827d260081013b1]) (q [0x4048,0x2609c880ca1209e4,0x4012098eb2200000,0x15da000c082ef48,0x40501f28000028,0x57940008105df100,0x80a01e900100500,0xf88c030081344201,0x804098200140601d,0x100040d00e480050,0x1867d20018105fe9]) (q [0xd612d9000030096c,0x4003098bbb200305,0x27d900000023ec8,0x21317744c03008,0x4f24000850279130,0xc2609cc98021304,0xe450010982722000,0x84c639100182413e,0x880101209f4406b0,0x98273260904c1391]) (q [0x2411f880041804b6,0x40080c025f200102,0x439d90020121cf48,0x41206744008090,0x33e200006025f100,0x241cf88000020d,0x7640091d02f32000,0x2531b900086009c,0xc80123105e640120,0x482f220010487592]) (q [0xc00c,0x20c9908060c0e52,0x8015060729420083,0x39524004181cb10,0xc020c0e48800f048,0x2f320000e817d900,0xc120bcc80002304,0xe640010482f22000,0x82423b10000620be,0xc80040118e480000,0x90bbe200004817d1]) (q [0x100c,0x20cc900300300ec,0x80010a033620000c,0x17d900006014dc8,0x1c05f64002018,0x739400005439ca00,0x281cf48004010e,0x74800800873c4001,0x80439a21060060c2,0xd083001061490180,0x830e42018041912]))
def p9u3d5:=d5 E 7 63 47 (N (q [0xa0081384,0x8020418e040002,0x80809e4c05008101,0x3810040509013820,0x4050a72403004,0x2804d08020085009,0x8100005008534200,0x5764000080,0xa03e48000101403d,0x100c030081342008,0x601026040001406,0x1d0800010340391]) (q [0x6b0904f22,0x1ff640000,0x1403e5000000280,0x3d200601020bb420,0x80a0300e080280c,0x219d0803008105f,0xa100418018119200,0x8300102346018040,0x80cc08180180409a,0x10000005027b2000,0x40509744000200a,0x12f0800000107fc9]) (q [0x10e02fa2,0x806010e6080000,0x4281cd0c18018041,0x8128060106072040,0x23105e4400008,0x3012688000406024,0xf10000209073a200,0x10120e784000487,0x40bc88000004931b,0x1000021804b22000,0x2813177600180426,0x2ec8806008502791]) (q [0x214176c40000,0x4280bc8802018045,0xe92000180182db20,0x280c05f6000008,0x30146c8000c00416,0xd10001800845e200,0xc020c05e44010600,0x6014900200850199,0x1000180085362000,0x61c05f240000046,0x1ce48000105039c9]) Z Z Z Z)
def p9u3d6:=d5 E 6 22 47 (N (q [0x4010a07302,0x42813176400000,0x63fe4800000047,0xfd10000a01807050,0x6006010220400000,0x1412e8800008107f,0xc100004048ff9002,0x8020404e04000282,0x404e08000002829c,0x9004050085302000,0xa01f240000014,0x1e88020280c0381]) (q [0x602,0x80b6c01801804169,0x1002140602f20008,0x30010a2440005038,0xbe4003008701781]) Z Z Z Z Z Z)
def p9u3d7:=d5 E 5 8 41 (q [0xc0,0x4280b4804281c05,0xe00003008ff02102,0x247f800048083fe,0x141ff2000a0,0x8530200500c0381])
def p9u3d8:=d5 E 4 1 28 (L 0x8507f80)
def p10u2d0:=d5 E 12 1 9 (L 0x1fa)
def p10u2d1:=d5 E 11 27 17 (N (q [0x16fd,0x7fe85ff451fa1bf,0xd14fe94ff407fa69,0xfd00fe807e481fa5,0xefd167e983f409f9]) (q [0x77e81bf4c7fa20,0xfd467e80bf405da5,0xffd047ea1bf4cdfa]) Z Z Z Z Z Z)
def p10u2d2:=d5 E 10 179 26 (N (N (q [0x58027e45,0x809f90f027e45c09,0xf928027e41409f90,0x2fe4a409f95302,0x7e40c09f903027a4,0x409f901027c5000,0x9f90d027e4001bf9]) (q [0x46ee80,0x11ffa00667e80195,0xfa0e0b7e8182dfa0,0x2d7e8082dda080b,0x7e83cfdfa0f077e8,0x181ffa0f31fe8801,0xfba0207fe8081fda]) Z Z Z Z Z Z) (N (q [0x2307680,0x9bfa0026ee98003,0xf20e027e41809f96,0x3027e48009f98c02,0x7e40809f90202765,0x7c09f908027e6180,0x9f966027e41087f9]) (q [0x2267692,0x405da02073681805,0xda20017680817d90,0x30f6820f3fa081d,0xfe80077fa08073e8,0x1811fa20047e8081,0x1da0808fe40023f9]) Z Z Z Z Z Z) (N (q [0x8207e80,0x97fa022f7680175,0xfa0069fe97803f20,0x6167e80093fa0216,0x768b02fda001a7e8,0x69ba5316768b00,0x3f200197e418c1fa]) (q [0x63bfe80,0x14ffa00327680067,0xfa0044fe8004ff20,0x6107e8000ffa0003,0xde8008dfa00267e8,0x17f90203f68080,0xf5a022376af405da]) Z Z Z Z Z Z) (N (q [0x200fc80,0x803d25f00fc82003,0xf21000fc83c03f21,0x700fc8a003f21b00,0xfc8b403f20300fc8,0xc03b26900fca2c0,0x3f206207e80881da]) (q [0x12,0x3ba004876800d5f2]) Z Z Z Z Z Z) (q [0xafe85,0x407da000af680115,0xfa0634fe808d3da0,0x33fe41803fa0200,0xf682003fa6600fc8,0x21fa0300ee8380,0x3f20600fc98c03f2]) (q [0xe01fe81,0x807fa2001ee80807,0xfa0201f682007fa3,0x601fe8006dfa1601,0xee83c07fa1701fe8,0xa007fa1b01fa8900,0x7fa00127e8a407ba]) (q [0x1b077e81,0x837fa200dfe80837,0xda080dfa86c2dfa0,0x117e41853fa0214,0xf6800b3fa0814fe8,0x18a7fa0229f6800f,0x1fa00447e800ddf9]) (q [0xf2ffe82,0x1ffa6607fe800a3,0xfa0f397c83c35f90,0xd7e4082fda001f,0x7e8202ffa001e7e8,0x851da08147e8017,0x7fa00577e8017dfa]))
def p10u2d3:=d5 E 9 426 34 (N (N (q [0x1a01026c,0x400381bf9000606f,0xe4003557f9002006,0xee400081bf900020,0x6f6400201bf90000,0x5bfe400342db9000,0xd517c4003453b900,0xd01fa4003403f10,0xd00ee4003403b1]) (q [0x226f6,0x800189bba000226e,0x68318003f2046000,0xf48013403b200910,0x26e4024009d9006a,0x27c40001adf90c7,0x7027e4019009d900,0x687e400cc09f90,0x89027a4009c09f1]) (q [0x3801f6,0x800902bda000311f,0x6400182bda00001c,0x768003c2bda00155,0x4768005451da001b,0xaf2800553bd2001,0x511f64000047d900,0x6457e8000915da0,0x633fe40008cfd9]) (q [0x20ef6,0x400083b590002557,0x64000843d900006a,0x768001877fa00081,0x9fe800204ff20002,0x1df6801e423f9003,0xb08fe4002083f900,0x8297e4003822f90,0x608fe4008023f9]) Z Z Z Z) (N (q [0xa01027c,0x4001403f10601027,0x84180409b1060102,0x684014003f10c400,0x27e4110009d90005,0x207e4012c09e90c0,0xd027e4103409d900,0xd21fe4033809f90,0x506fe4000c09e9]) (q [0x34426c,0x801e059da00000af,0x6800b0ddd90c2c00,0xfc8012403f2042c0,0xf49605c03d20034,0xec8001865f9000,0x219764005c65d900,0x59fe4014c65d90,0x1197c400189bfa]) (q [0x401b01ea,0x8106c07ca361601e,0xa8000c45e9008201,0xfe8109007da00361,0x27e8000c6ff90002,0x1276800006ff90c2,0x901ee810a4079a00,0x5901ee800542fda0,0x11fe4305407da]) (q [0x45703d2,0x80009b1da0002537,0x2800097fd9000234,0x7640008edda00023,0xb66801240fda0049,0x3d68000885d9000,0x219f6800084fd200,0x705f64001c17590,0xbd05f64013017d9]) Z Z Z Z) (N (q [0xc01027e,0x4100409d90010027,0xe4001403f9060102,0x6a4700409f10c010,0x27c4100409f10401,0x2744400409f1200,0x1027c4081087f11e,0x1027c4b80409f15,0x1027c5680409f1]) (q [0x61fe,0x4117803d200ba00f,0xc8000085f9000716,0x768001c595a00490,0xbf6800f859da003c,0x16768001869fa000,0x5e7e8000869da00,0x61a6e802f069ba0,0x21a6680054699a]) (q [0xc0201f6,0x90008079a040305f,0x64000c23f9003607,0x3e8705807ba0c160,0x1ee8016807ba0416,0x1e68000c35f9041,0x701f6800f807fa00,0x1afe810a007da3,0x60e01fa8306c07ea]) (q [0x6,0x5f6800184ff20057,0x3da80000d1f9000,0xefe400003b7900,0x10fe40008abda0,0x22bf2811540f5a]) Z Z Z Z) (N (q [0x6fe,0x4700c09e90c03027,0xa5000c09a9040302,0x7a4100c09c96c030,0x27a4181087e92c03,0x26a4780c09e92e0,0x3027a5200c09e90a,0x3027a4001407e95,0x203026a4a80c09c9]) (q [0x2e0300ec,0x9400c03b2360300e,0x89200c03b25a0300,0xec8a80c039204690,0xf480004cff10c8b,0xfc8122c03d2000,0x141fc4010023f900,0x625fe8000897da0,0x5e05f6400012df9]) (q [0x2908fe,0x4014c17d9000062f,0xe40018ddf9000237,0x7640000fbfa0c770,0x1ee800cc07ba0003,0x13ec8308007ba000,0x305fe4101c07da04,0x701d681118079a0,0x44c01f28103806da]) Z Z Z Z Z) (N (q [0x5317e,0x4001455d900050b7,0xe430a409f9042902,0x764016409f900051,0x4fe401e009f90005,0x29fe4022009e90c0,0x3027e4100c09d910,0x3027a5400c09e90,0x501fe4005409d9]) (q [0x1117c,0x410b403d2102d00f,0xc800405bf20c0300,0xfc8100c03d200360,0xfc8780c03b20015,0xf48700c03b20c0,0x300ec8100c03b204,0x300e48400c03b26,0xc0300ec8800c03b2]) (q [0x4dfe,0x4000129f9001b357,0xc80001affa041b07,0x368406c1cea0c1b0,0xb5e8106c2dda101b,0xb7a8003845f9000,0x6117e4008045f900,0x211764005845f90,0x277e400009db9]) Z Z Z Z Z) (N (q [0x521fe,0x401600bf9002a027,0x6400143df900050f,0x3e400141df900060,0x2fe40014c7f90020,0x2fe4001519f9000,0x202fe400080bd900,0x52ffe400200bf90,0x5437e401980bf9]) (q [0x101000bc,0x8103c03d2005100f,0xc8000435f1041700,0xf4800f803f210170,0xfc800f003b20428,0xf4840a003f200b,0xb00fc802f803f236,0xe00fc8306c03f20,0x41b00f48406c03e2]) (q [0x20d7e,0x4000835d9005f0d7,0xe4002035f900660d,0x7e4020035f900300,0xd6e4000133f9005d,0xd7c4005c17d9001,0x708fe4000879da00,0x39fe80000b9f90,0x2808fe400095dda]) Z Z Z Z Z) (N (q [0x8e027e,0x4705809f90c16027,0xe4016809f9041602,0x76400019ff9400f0,0x26e4103c09d90051,0x27a4105c09d9003,0xe027e400f009f900,0x3afe410a009d90,0x2fe4101409d9]) (q [0x920200f4,0x8103802d20c0200f,0x48100417d1006100,0xf4841e403f2103b0,0xec800ec03b2100e,0xbc8302003f2040,0x800f48400423f100,0x108fc4007c03f20,0xc1000bc8104002d2]) (q [0x40f0736,0x900081f9a040f05f,0x64003cc3da000f08,0xfe40080a3ba00022,0x8f680000dff9040f,0x3974801f835f9040,0xf0d76401c835f100,0xe0d7e4001835f90,0x630d7e4008035b9]) Z Z Z Z Z) (N (q [0xc20027e,0x4001c09f90007025,0xe400004df9040702,0x764101c095904460,0x276400084dd9040e,0x2364300809d9400,0x202764018409d900,0x8d026e4023c09f90,0x7a027e4011409d9]) (q [0x58fe,0x4000423f900000ff,0xe8001820fa000208,0x368002020fa0c030,0xee8100c039a0010,0x1ee800004bf200a,0x700fc8019003d200,0x105fc4101c03d20,0x40700d48113003d2]) (q [0x208f6,0x4016022f9004108f,0xe4000083f9005208,0xfe40000a5f9040e0,0xb36840382cfa0016,0x8fe402e01fda000,0xf327680000fffa00,0xf05fe40008ffda0,0x40f03d68103cfcda]) Z Z Z Z Z))
def p10u2d4:=d5 E 8 467 42 (N (N (q [0x40d51,0x74400003403b1000,0x40d14e640001641b,0xb900040d01f24001,0x3403d100040d00e,0x640000401bb9001c,0xd00ec400303403b,0x1001aab00ec40010,0x3403b100040d00e4,0x400403403b100200,0xd00ec400680c03a1]) (q [0xf40302,0x7a402280c09c9382,0xc03026a460b00c09,0xa900b403026a420b,0xc0989082e03027,0x2401f00c09e90000,0x35027a40001d407e,0x9010403027a42120,0xc09c9006c24027a,0x420280c09c9000a0,0x321fa401500c09c9]) (q [0x60108,0xec400f80c03b2182,0x300ac820800c02,0x92082e0300e4801f,0xc03b200003500e,0xc821400c03926c1c,0x300e8860d80c03a,0x208360300e080018,0x445a101040300ec,0x821200c0392006c2,0x400ec80018046fb1]) (q [0x1d01,0xfe40000740779000,0x2101fa400000857,0xda00042b03d68001,0xcd1c900043301e,0x6800100c4f92000e,0x305f6400380c175,0x900980305f240010,0x7407d900041d01d6,0x40012a8079900042,0x101f2400010407f9]) Z Z Z Z) (N (q [0x181a0102,0x6c42068040991001,0xa0121ec400283403,0xb100060102684000,0x2bc1bd900000d13e,0xc400000159f90004,0x706d6400000959d,0x900040d236640010,0x381ad900400206e6,0x40000096fd900005,0xa06ee40010342d99]) (q [0x100501,0xfa40000142bd9000,0x206f640001f409,0xe918ee03026a4019,0x80c09a9000627026,0x8461000c09a90000,0x3137a420380c09c,0x9080e03025242230,0xc09890004031372,0x420700c08c918040,0x30272600100c0989]) (q [0x41016,0xb480040405af2000,0x6010d6c400305403,0xd200003800f48007,0x854039200000111f,0x440001f403b20000,0x2501ec800180417b,0x1080e0300e482038,0xc031208980300e0,0x820700c029218040,0x300e482018041791]) (q [0x802e,0xfc40000c0bbb1000,0x1d0bd6400005c43,0xd900003c05f64000,0x139f90000022e7,0x6400000937d90000,0x6a117c400103844d,0x9000416117640000,0x89dd9000006276e,0x40000089d9900004,0xe4f6c400300c4fb2]) Z Z Z Z) (N (q [0xb4060102,0x68450180409a1000,0xa0300e8550180409,0x81000c5000fc4001,0x14003d1000010287,0xc400101481d9000c,0x4b027a400112c09c,0x900000525fa40000,0x348bd900040506f6,0x400300c09e900040,0x30272400001407e9]) (q [0x530,0xf640000151bb9000,0x547de4001014c5,0xd900001e15764000,0x7854d900008102f,0x640028382d790000,0x5a02fe40010142dd,0x900040514f640001,0x640bf90000006afe,0x400001511e908500,0x30272400101407d9]) (q [0x2e0105,0xf4400b80423f1000,0x43c00e480001cc03,0xb20000012e6c4014,0x423f10000014a7,0xc400006c4bf20836,0xe00b4880d83802e,0x2001c01117c40030,0x445f10004011174,0x400013803b100000,0x507c401680423f1]) (q [0x2037,0xee4000008dfd9000,0xb80d7640011f834,0xd90004720d744000,0x165f90000640d7,0x6400101c35590000,0x26076400103834d,0x90040020d6640001,0x8435d90004800d36,0x40010c0359900000,0x24cf6400117435d1]) Z Z Z Z) (N (q [0x3c060102,0x68400280c03e1180,0x601026c420180409,0x9120060102686801,0x80409a1000a0300e,0xc4e0180409a11806,0x10268420180409a,0x1080601026076018,0x409a14006010268,0x430081087a15c060,0x10268640180409a1]) (q [0x9002,0xf640001a80bf1000,0x53276400001467,0x7900000544fa4000,0x144ff1000000057,0xe40000140f790000,0x20576400001415d,0x9000000057640010,0x140f590004052376,0x40010143cd900040,0x5073640100080bd9]) (q [0x760108,0xec400410403f1001,0x5200ec400700422,0xf1000c0108fc4001,0x423d100820108f,0xc400010403f100a4,0x108ec400014803b,0x100041f00b480040,0x7c02f200200108bc,0x4000004dff100040,0x10d744000000e3f1]) (q [0x710,0xd6400000185d9000,0x411dfe40000cc23,0xf900002708fc4000,0x23822f9000002297,0x6400705822f90000,0x410b5e400000135f,0x900000f0ede40000,0x935d900007f05f6,0x400781c175900000,0x24976400103c3b59]) Z Z Z Z) (N (q [0x85a0102,0x7440080b409f1080,0xa010274400280487,0xf100540102744002,0x87803f1000a1e00b,0xc400283803f1000c,0x500fc400101403f,0x100040500f440040,0x1403f100200500fc,0x40028a803d118060,0x10278420180409c1]) (q [0x81c1602,0x36401014409a9000,0x4510272400005c4d,0xd9000073027a4000,0x80bd900000a027,0x640000148bd90000,0x5475e400024c0bb,0x900004802f640001,0xf00bf10126050f2e,0x40240143cd900f80,0x50f3c40002440bb9]) (q [0x40134,0x7440011d80392009,0x20700f4802481c03,0x5200040121744000,0x84ad2000e0105f,0x4400380417510098,0x105f4400107403d,0x100041d00d440010,0x8403d100000812bc,0x80030ec03b200043,0xb00e4803c80423f1]) (q [0x236,0xf6400101cdb59000,0x260f64000008f7,0xd900000269764001,0x1d98d92000007217,0x6400001c85590000,0x5505f6402a81c175,0x900ae0705d240002,0x9817c900001d03d6,0x40012483b5900041,0xd3a56400001c43d9]) Z Z Z Z) (N (q [0x80e0102,0x5440010044dd1081,0xc010234460100409,0xd1003e01027c4608,0x408f1082001023,0x4403d00409f1008a,0x10274402880409e,0x1082e010274401f0,0x409f1007801026c,0x40001d403f108500,0x10274400001403f1]) (q [0x43,0xfc400313403b2000,0x44d00e4800309c09,0xf100000023fe4000,0x11c0f790000002a7,0xe40000088fd90004,0x4703d64000009a3d,0x9000007137640000,0x1c4d590000022a76,0x40000095bd900043,0x30276400109c09d1]) (q [0xcd11,0xe6400032447d1000,0x258f640000083e,0xda0000080fbe8000,0x4022f900001f01e,0xe800304006ba0004,0x1001a6800007403f,0x100001d00dc40000,0x8403f100045500e4,0x800115c03c208aa0,0x700c4822b81c0342]) (q [0x189d900009,0x20ede4000074e979]) Z Z Z Z) (N (q [0x182a0302,0x72401c00c09c9004,0x8150272400285407,0xc900001f027e4003,0x4008f9000410023,0x6400101403d90000,0x1002fe460180409a,0x9080601026240080,0xc09a9000a0300ea,0x400009409f100000,0x1137c420380409d1]) (q [0x11,0xf6400000485f1009,0x21700f4801f0b003,0xd200782c00e48003,0xd003b200043400e,0x4800001c65d90000,0x7195640000f865d,0x900003c197640001,0xe065d9000c01197c,0x400100465d1002e0,0x1197440002cc03f1]) (q [0x1711,0xf6400000c9fd9000,0x38127680000546f,0xd9000c0311f64000,0x9047d900000027f,0x6400005435d90000,0xa811f640002d02bd,0x900009d11f440000,0x1847d900000f11f6,0x40000a047d900001,0xb11f240002d047d9]) Z Z Z Z Z) (N (q [0xa1e01,0xfa400287806e9000,0xa0e01fa400301407,0xe900400501ea4001,0x1407e900040501f,0x2401b01407e9000a,0x6201ea40028a807c,0x9000a1601ea40120,0x140769185203026a,0x421480c098900b20,0x3026a40028a407a9]) (q [0x85a0300,0xe480080b407b2182,0xa0300e4801c00c03,0x9200481500e48001,0x804479100040133f,0x4400300507f10004,0x141f4402f00417d,0x10000014b7c40000,0x5c85d900002c2e76,0x40000d04799000c3,0x4426c80010d10992]) (q [0x51,0xfe4207058069a002,0xe0305f640000086b,0xda000000257e420d,0x83806ca08361601e,0x2800700c45e9000c,0x3117a401000c45a,0x90004031172400b0,0xc45a90000034afe,0x400100c6fd900003,0x61bfe40000086fd9]) Z Z Z Z Z))
def p10u2d5:=d5 E 7 266 48 (N (N (q [0x101407c90000,0x6914039100202834,0x3910060180409a1,0x20180409810000,0x280c03a100001034,0x4f9100000001b3d9,0x103403910000,0x10401a9900000094,0x1bb1000578340391,0x20383403110020,0x7034029100208034,0x2910020680c0381]) (q [0x111c07c90021,0x581c09490022381c,0x7490000380c4dc9,0x380c4d490000,0x115007c90021980c,0x9890020189c0981,0x40e0b00c08890000,0xb80c4dc9000010d4,0x9c90000500c09c9,0x291407c90002,0x401407c904802878,0x6c9000028cc0729]) (q [0x2c0,0xf59000001fc3b59,0x964d90000,0x1200bad1000010c0,0xbb91000011393d91,0x873d90000,0x101c7359000011ec,0x7c9000000ac17d9]) Z Z Z Z Z) (N (q [0x20280c03a10020,0x280c03810360280c,0x3a10100280c03a1,0x51500c03810240,0x280c0321c1501804,0x981038018040981,0x240a80409810050,0xa80c03810000007c,0xa1f100003040a0f1,0x1040a0d10000,0x2881d900001014,0x97c9000000281bd9]) (q [0x101467590000,0x10144fd100000080,0x15d900000028c5d9,0x1f055d10004,0x9878549900000028,0x3cd90003e07854d1,0x15d90000,0x282dd900202838,0x2c590000002853d9,0x2807d90060,0x189c09a100000150,0x7e9000010ac09c9]) Z Z Z Z Z Z) (N (q [0x41701804098103e0,0x180409a10001a804,0x9a10003a80c03a1,0x820180409a14240,0x1804098103612004,0x9a142d018040981,0x101680c09a14050,0x1804098100501804,0x87a102a018040981,0x50f00c03a10050,0xf00c02a10050700c,0x3a10060280c03a1]) (q [0x18049f910001,0xc09003920000a804,0x6f91006018044791,0x1200447910000,0xb80485d100016004,0xb9910001f00465d1,0x1e00465910000,0x190ff100000009,0xfd10000002953d9,0x2d815d90000,0x280f5900000028,0x8dd9000000281cd9]) Z Z Z Z Z Z) (N (q [0x4280180409810020,0x280c03910080280c,0x3a10003e80409a1,0x1280c09a10000,0x18044da140701804,0x981407018040901,0x2018044d8140e0,0x18040881c0201804,0x98101f0180409a1,0xc100180408a14100,0x1804088107a01804,0x9a1045018040981]) (q [0x2080c03b10000,0x28c03b10020f80c,0x292017018041791,0x10d403920000,0x495b10000d894,0x7a241b0700c0282,0xe0180445a10060,0x180445a100201804,0x4581000018052bb1,0x2018046f910001,0xb0046fb10000000d,0x43b1002080b40692]) Z Z Z Z Z Z) (N (q [0x480287802d10001,0xe8143cf100000094,0xbf10000002803f1,0x102803d10000,0x282803d100000028,0x3d10020281c0351,0x20287802d10020,0x283802d10000287c,0x3710020801402d1,0xf0a803d10000,0xf0a802d100040814,0x3d10020280c03c1]) (q [0xa80435910000,0x300447d100007804,0x47910000e80c03b1,0xe80c03310001,0x80c03a1000010ac,0x3920021581c0312,0x201804d1810000,0x1094069200701804,0x1791007018041711,0x4c0180417810020,0xe80c03910020e80c,0x3110021080c0381]) Z Z Z Z Z Z) (N (q [0x111c03d10022,0x381c035100003804,0x4dd1000038044d51,0x115003d10000,0x12b4039100001094,0x8d10020f80408d1,0xb8044dd10003,0x980409a100001014,0x3d1002080b408d1,0x500409d10000,0x291403d100024014,0x3d1000000f40bf1]) (q [0x8e3d10000,0xe85c03510000b884,0x3d10001e0041791,0x539b10000,0x1004b99100000001,0xbb10000106c4ad2,0x406c4ae20000,0x9445f100207004,0x44d1000011380391,0x941d10000,0x80b422f10000000c,0xe3b1000000049fd1]) Z Z Z Z Z Z) (N (q [0x20285807890020,0x28a407890002c814,0x7a90001c09009c9,0x1c01407c90001,0x20142b490000107c,0x8d90000002803d9,0x143f790000,0x10400ad90000f80c,0x9a90060800c08a9,0x20800c08890020,0x280c038900008014,0x7a90000015003f1]) (q [0x203804db110000,0x11ec03d100003804,0x85d1000038048551,0x98fd10002,0xa804179105503804,0x1711057038041741,0xe81c03510020,0xe9d0035100003884,0x3d1000038840351,0x208ec03b10000,0x9422f100001148,0x3910000f80422f1]) Z Z Z Z Z Z) (N (q [0x280c4fa10000,0x2807e900001028,0x7c90000282807c9,0x2807c90020,0x281c074900202918,0x7890020287806c9,0x20283806c90200,0x1014078900202988,0x7890000f0a807c9,0xf0a806c90004,0x81407c900507058,0x7290002d01407a9]) (q [0x1581c17590000,0xe81c075900003884,0x7c9000038840749,0xe85c07590000,0xb88407c9000000d4,0x17d90000000895d9,0x20700c44c90020,0xb00c458900000090,0x9fd9000000e06fd9,0x7c22f90000,0x107c069a0000e9d0,0x37100001004db91]) Z Z Z Z Z Z))
def p10u2d6:=d5 E 6 114 52 (q8 [0x4050380c0301040,0x50f00c0281040507,0xc028100050f80c,0x32104100280c028,0x1001e1500c038100,0x1e1500c028100810,0x280c038100381200,0x4098100380280c03,0x8100000107ca0d10,0x2897c90000,0x2807c90000050,0x34039100020280c0,0x3810000010941a91] [0x21280c0881041,0xf018040881001701,0x8044d8100021a804,0x98104101680c088,0x1000a01804098100,0x52280c038100480,0x280c038100001e81,0x407a190050f00c02,0x81003d0287806a10,0x1281407a10000,0x500c03a10002050,0xc038100050500c0,0x38100000500c0381] [0x10940ad1000,0x802802d1000202,0x87c0251000005078,0x2d100001e87854d,0x100000002803d100,0x500c03c100000,0x500c039100002a00,0xc03a100021580409,0x8100022380c03810,0x42b0380409010447,0x380c03010007018,0x44d810007018044,0xd0100022a00c0381] [0x507806c9000,0x50580789040507,0x5806090000050a4,0x7890000002d407c,0x900000004014d900,0x10143e5900020,0xf80c088900000500,0xc038900000287c07,0x2900020801406890,0x240f40ad10000,0x5b02803910000050,0x1c03510000010f40,0xad100000503802d1] [0xb10b91000,0x294bc9000000,0x286759000000028,0x4fd10000050382c5,0x90000000ac4dc900,0x1581c4d4900000,0xd44dc90000052a,0x4078900000501c07,0x4900000511807890,0x503806c90002,0x28cc07090002028,0xc4f810000100280,0x7890000051880789] [0x158041791002,0xb038041711001d03,0x80c031100071080c,0x38100071080c030,0x1001d0b80c031100,0x171080c038100001,0xa804179100000100,0x4959100000000191,0xb100020d89406820,0x1280c45a1040e,0x180444810000120,0x49f9100001c0046,0xf910000000554391] [0xac3b59000,0xac43c9000015,0x81c4349000000074,0x6b590000000d443c,0x900000012817d800,0xdc9fd800000,0x93f9100000101,0xd3f1100005801c03,0x510000000090b910,0x109444d10000,0x54e3910000010,0x473910002038047,0x31100023d80c0381] [0xe41,0x7d80000038e41758])
def p10u2d7:=d5 E 5 37 47 (N (q [0xa0f804a2,0x3d05344000a,0xc0226c082b038044,0xd01000350089b021,0x207a0501a040501c,0x601808021e81406,0x810140e018050200,0x84a0501a04080280,0x60140c050f80c020,0x10141e01805020f4,0x3c2a01a04002d406,0x1c08000500c0381]) (q [0x11c82f20,0x1c023905c40000a,0xc4201c082b038840,0x3010003510807020,0x24a05e4001094,0x62240800008dc9f,0x900000a1980e1200,0x140313e04050382,0xc0304800000283e5,0x9000100500d12008,0xa1f01824000294a,0x1c08000009414d1]) (q [0x74735,0x800000108e790000,0xe211cd20000003a,0x4aac0000008495c8]) Z Z Z Z Z)
def p10u2d8:=d5 E 4 7 40 (q [0x10804,0x7380710804730001,0x804958000507c06,0x90128280681a0f8,0xc020101e8280681])
namespace Cp9u3d8
def R:=l0 B p9u3d8 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d8 i n:=d4 jc ok
theorem a0:R 0 1 0=true:=by decide +kernel
theorem safe:∀ i t,p9u3d8 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d8
namespace Cp9u3d7
def R:=l0 B p9u3d7 p9u3d8 1 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d7 i n:=d4 Cp9u3d8.safe ok
theorem a0:R 0 8 0x70381c0e07=true:=by decide +kernel
theorem safe:∀ i t,p9u3d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R:=l0 B p9u3d6 p9u3d7 8 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d6 i n:=d4 Cp9u3d7.safe ok
theorem a0:Q 0 [0x6,0xe2f0b8bd262f0583,0xd56271387c2e0f13,0x87c1e170781c0e07]:=by decide +kernel
theorem a1:R 16 6 (p [0x3f1f,0x8fc6e3f1b85c5e37])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp9u3d6
namespace Cp9u3d5
def R:=l0 B p9u3d5 p9u3d6 22 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d5 i n:=d4 Cp9u3d6.safe ok
theorem a0:Q 0 [0x3247646e23,0x7e5b6d86e131789,0xc7e37c1f17ec2734,0x3f96583fb20fc914,0x869a6b26b382e0f3,0x42ec81c1f80fb658,0xfb6c80f249265b6]:=by decide +kernel
theorem a1:Q 16 [0x12,0x251d41bc6adb1bcc,0xfb17d266f058ec4e,0xab2fa4cce0b85b2a,0xb2f80d26082c3eab,0x49c49c34ae577426,0x5705e4571dc2cd27,0x93f6592cb11f6c3f]:=by decide +kernel
theorem a2:Q 32 [0x6a1cce87,0x413f82073fc9249,0x24ad820b05820d6c,0x10582082e24924eb,0xaea4eba09b33aee3,0x56db434dc8d523ae,0xbaeeceba69dcee77]:=by decide +kernel
theorem a3:R 48 15 (p [0x1de24b2492,0x493e030526a820a9,0xf2bd5e9ff1a3f25d,0x5f21a69aa7754eea,0x1d3ea70412ba5c10,0x9a5c267f4fc4ba1f,0x1bd1e6c92490fe8f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d5
namespace Cp9u3d4
def R:=l0 B p9u3d4 p9u3d5 63 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d4 i n:=d4 Cp9u3d5.safe ok
theorem a0:Q 0 [0x9acf259e5965230,0x9ac735964b30984f,0x217d32b349251190,0x5f80220099800000,0x484fc92823ca,0x6596c2ba423a4925,0x20af000032000007,0xe000209e108e1451,0x7e0044000,0x2202269a1be359c6,0x8269aca3565960bc,0x27340c0fe4964ca9,0x9648d0bd205d2492,0x902f340000000007,0x805b01480fba965a,0x2c9667209d205d24,0x807492501813b200,0x12800000003c080f,0x840b841440000000,0x7808800008845101,0x14b28b604d49240a,0x49201e3b10403841,0x11040000]:=by decide +kernel
theorem a1:Q 16 [0x25968b2,0x59dca169243ba492,0x492a104108822a64,0x42d240291259699,0x65904f225d249249,0x2082082126c0223d,0x249446425c8f0110,0x18c000000000034,0xd351aea1fcd37338,0x87cc8de3bc23c1b8,0xff996446c8ce2309,0xf2c994cb2ca1dd08,0xd00e92d32cb1a90e,0xe9249259a51d0877,0xa20800000000000,0x22884511bd2759c,0x3384c5f15c212408,0x475d09ba27ba1bcb,0x2cb219bab06d6593,0xa86737249661b484,0x7511833c00c60000,0x3f09846041,0x48204c261309b213]:=by decide +kernel
theorem a2:Q 32 [0x21a9364d34,0x19e024d9c639a000,0x1261449882086798,0xea088c920904801a,0x2051262086a92011,0x18208a030d340000,0x4a000000808a20,0xec022224806d8dc0,0xc98dc0e371a5f9a5,0xbe776db04cbf05ac,0xb2bd86b28202ff1,0x4f8265bb213c0b2b,0xcd11a4084216ec82,0x53ba130595f0a700,0xb000000000,0x888c30000022022,0x4fa469b8770b3,0x4971042c8f0a4755]:=by decide +kernel
theorem a3:Q 48 [0x1051050,0xdb4ce9421a49229,0x2851ab2452c73924,0x512492d84ce229c8,0xc7f8000000006a00,0x1a9a69ae9aee3bce,0x73724f1ef8164f8e,0xf339566f8411dee9,0xae0349820b1d8aea,0xb4ea9262d80402c0,0xec16c2acdf34480e,0x7c6b80d26082e16c,0xaae265905985b2ab,0x37d260b0189eab07,0x6cb1afb6c8069265,0x782d08e9568146bc,0x924867a4c0201600,0x603f0abcb6c80692,0x6682d2a994ab09a4,0xf19e300934638400]:=by decide +kernel
theorem a4:Q 64 [0x248a3b0d49cd54,0xd059a7f8ec76682e,0xbaec198751f0eb10,0x228800000c6018c0,0x3190c000043c2091,0x70920f9179820824,0xa5000b4000008801,0x1000011031a6e590,0xf00402043c07280d,0x794188384145142,0x6a0000008845100,0x440088181a108a0,0x426376c1051208a8,0x2d9253041250840,0x45100d,0x8c08290435d34dc,0x68410514c0659248,0x608250286ce40db1,0xfe104a61aa10d376]:=by decide +kernel
theorem a5:Q 80 [0x48,0x5220ec900124801,0xa69a69a0c869b813,0x4d04d1d9a6e859a6,0xe04d354f10b51d1a,0x3b85a3727f9090b4,0xdcd34d371a6e0cd3,0x53a6a9e69a0b3704,0xf1a0e4e9a8fa7e8d,0x40d3504d470584dd,0x69b881d833082083,0xaebaea9ea3bae826,0xc4fd370e83180000,0x18c0011006db,0x46e952d8d076496,0x552d124928a1492f,0x494290d94c821309,0xb24e00069b8d46a5,0xb1a131da355ab634,0xd351f092492ca249,0x250a4a6b92492b54,0x30a4924bd2d0c8a4,0x892509a69ae9b92f,0xcae1d8ec7781351f]:=by decide +kernel
theorem a6:Q 96 [0x459c10,0x650582c1072bfab6,0x82c160820bca44a,0x20162b601008059,0xa6abf5b04160b041,0x5c11820b9410595,0x7e492480822500b0,0x80402d6876133ab,0x28564b69b646cdb6,0xf1edb25a18b42b04,0x92896f1c5229248a,0x19240984144b3080,0xd400000000004404,0x40466b924a149430,0xa4b24b42a255e48a,0x1852482022881a24,0x9240008884929169,0x244abc9149ca596d,0x92ae95c0b43ba550,0xe01a6ba69a8d341,0xc01a631040210cd8,0xad8a250f339372ca,0x1bcc939864e64924]:=by decide +kernel
theorem a7:Q 112 [0x9b5e135ddb70,0x4af69c18d7820832,0x94ecf821305b4f19,0xf000133000000000,0x5bc0000361b0d926,0x34d56c367311b133,0x4d8c300000008800,0xb2cad8924932eb,0xfa35249247b9abb9,0xacb8208ed87042f3,0x649248810081d863,0xc020b71878000000,0x16f000000033abba,0xfe0830b118213c11,0x820c2e50595de492,0x4920208044a16f00,0x803f2cf5b04160b0,0x58209b0d59f56f03,0x8160b67020832b60,0x82e5641042613098,0x4d67355f09bb5b04,0x10582c160b041041]:=by decide +kernel
theorem a8:Q 128 [0x3,0x4408080d2,0x6a82083108825425,0xadb51ab2cb5a6e59,0x65ad77f671cd46a4,0x92402896c1bf4925,0xa0a289285249649,0x3aefbaea4dbc4d97,0x493ae6b5eef8208e,0xcbf73c14b2c00016,0x6000000031e00002,0x9b9e0b09acd3b0d,0x87c9d780273d33fb,0x60ded0dce3cdb275,0x659b786aff2699d6,0xfdd06811c0eba93a,0xd79ae38208209b0b,0x2dd90418df820c2e,0x564104194160b041]:=by decide +kernel
theorem a9:Q 144 [0x41,0x656c4a24b1a92494,0x293ee1208b849291,0x252491ef5249148a,0x14eb820a1e6fbee0,0x831259249401b6f5,0xb8038f7c01a05f75,0x4168389ea83b258d,0xdb64f7a55a705a11,0xd2a8104106555aa0,0xed9237640340820a,0x55a5502920944960,0x524924aa481cf380,0xc15526a8209b1e73,0x700f039549b38104,0x14982acac8208208,0xd26a820a494cf3a,0x4a00c10624e2b014,0xbce8106531d5041]:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp9u3d4
namespace Cp9u3d3
def R:=l0 B p9u3d3 p9u3d4 160 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d3 i n:=d4 Cp9u3d4.safe ok
theorem a0:Q 0 [0x18c4f8a3,0x312e28cc8688a8fb,0x88be8a23c5788a28,0xa28a28a28b9b1d8a,0x285799887151a8e2,0xc8c3f8a898d11736,0xf379e2f3c450ee2e,0x6c5159cd8a28a28a,0x28a280de02220670,0x2211000a4930425,0x9908242f81401450,0xae00a28140a00145,0x640a00140a001129,0x8e4c8080384a0659,0x659608f817a75249,0x24b42a250a65250a,0x66b9250a65240a9,0x664cab5240e09f01,0xfc66027881803d42,0x9940a5703a8225d9,0x5827acca0483bd4,0x6b965c0a14140e54,0x9cb21742b138906f,0x8903e4a45b492640,0x47011101f8163200,0x52498052446202,0x41b814014502e00a,0x50281452d800014,0xa0514000bc01013,0x8163220042209261,0x2ccc41201240f800,0x5140b81402051403,0x8140a00140205028,0x40a1d0084404440,0x1e2004824fa05249,0x84c100a010282050,0x41028140140a0514,0x3800000dc6e36d3,0x4d1b1aadd93b8078,0x1cabc09aae11e040,0xd8104156555aa0a4,0x9656ccb2c8d4924a,0xe02083158ab8ac,0x66092b42080000b,0x4008800220008800,0x1041045545b4e2aa,0xc105d08c08210475,0xd75d041041041355,0x3655588cd55d0de4,0x1bcb2c866eac7359,0x641b74dc9d492e40,0x6082082aaaab11aa,0xa8410414d805928a,0xb80820c564b15715]:=by decide +kernel
theorem a1:Q 16 [0x100a09045c87,0xa04814924564922b,0x83084e15e8a92488,0x4e2492491d924930,0xb24925124a24d649,0x248d7f192ce02264,0x92493892491d9249,0x209248ad12493812,0x4124c259048b8900,0x91460613d3041c41,0xfe0583dc40a84402,0x613ecc4120526164,0xc028140028140028,0x140a28af028140a0,0x5140a0515503bc04,0x441ce05837c00a84,0x40a4930979cc4980,0x5246b8140140a051,0x40a0502814002814,0xa0502814dc6e36d,0x34d06ab7237209e6,0x7338479974778478,0x134d19f8d771b69a,0x6ba8d59218e69b99,0xcce11e64538ef08f,0x4f811004813b206,0x732250c81d86408c,0x40849040984c26cb,0x2cb2cb2e89f65909,0x88c17821359e5965,0x948c26b2cb35904d,0x4d0c7485fa4cb2c,0xb2cb23312e231182,0x7054460c78001330,0xcb2488c964,0x911e4b2488c903e9,0x6516c69a92b5242f,0xd28cc659660b783b,0x823803e04e2085f8,0x5100000000000032,0xcb2c8a2bc5645118,0xa01c3a02220b7000,0x2c640a493040492,0xc9223028028a2bc0,0x145005140000a050,0xa0517360515d02,0xba0764c000749f70,0x44075d7532ebace7,0x5d75d13ee84dd653,0x2137443a0dee8cd4,0x19a0dc51411a6618,0xdd83341b8a290a66,0xcdd1dc50539aca1,0x1c198cc4bc19c91c,0x1dc9199231987f8c,0xc0cf00a09029c204,0x814927d249f60849,0x2ce90924804e2492,0x4911e4924bcc9249,0x44924921dd12485f]:=by decide +kernel
theorem a2:Q 32 [0x1,0x2b900a440a81028,0x2014884450a28a10,0xa200013300000044,0x2228090297294,0x9cc92732662094e,0x508129ce4084b18f,0x2fe4e4915f492652,0x5228938a33002948,0xa230e8bbc3429248,0x2491910590010193,0xa64a4c981264c093,0x48a8224824008c7,0x9878002de0002800,0x2200a00000140440,0x9499209812609f,0x6064900906099b30,0x17f2ef002de00059,0xc000000500002802,0x300000ab80092682,0x414112604993024f,0xc1206c000001002,0x20020000b3802800,0x50000100114c8401,0x50a8450a32a10802,0x8afc405028140040,0xa00140a05028040a,0x14023142050814,0x54124510a28a1080,0x28360000ab800814,0xa01000288040,0xa92cb24948d2cb2c,0x8a782d28ce423894,0x7205947c4dd1aa2,0x6924234994924a14,0x8140081411e08808,0xb80296453d64ca8,0xe59627f897a7524,0x9248260b051e204f,0xc924164924c25944,0xe2492492482c9249,0x24e89049247e424b,0x6488492488293190,0x122921305937259,0xc012f24924924964,0x9244649389049241,0x649249c904924560,0x9249c09209249244,0x609171209048a4e0,0x408992c820008924,0x124904ce99205240,0xa0902828124923e4,0x92482493e9249209,0x24824804c00903b7,0x483aa6ba877a5645,0x145108a289281375,0x422fe3520ee491c8,0x3fe48ac83b92416e,0xa43249073a90c8a9,0x3201504440208054,0x1111291281321eca,0x9241ef248a4837d4]:=by decide +kernel
theorem a3:Q 48 [0x84,0x440440aa47204,0x14c54c51ac0000a2,0x8005028140a2d0c0,0x140a05d5038a7fc5,0x45146562a27df1c7,0x184535e27be11451,0x45145145145a1c8a,0x28948a250efa38f0,0xd04c9241248c888c,0x80088c809a69e7c6,0xbb8db4d35d46acb2,0xc75cdf9b80792781,0xc0b22e3bcce55880,0x1b01b09ae9a6df33,0x99c0e64878ef3395,0x60635f8efa4c163b,0x186f558292cad53,0x2c91a75d234e9249,0x401c4994705c1dc0,0xcf1570190eb9a000,0x33e01cf063d,0x26482482c91d9203,0x242f92ab9824ad09,0x200000039e110110,0x44000225b2d82c,0x51d8a5b155628214,0x86bdd38e93059070,0x1aad2cb4592c13c8,0xdfa469d248cba494,0x1c4993705c1ff15,0x61208a082126401b,0x75198cb2cc1ef198,0xab80a88c37e6dc00,0xc60000000cf805f,0xd26482482c985920,0x325925570d78469c,0x20a200000033e022,0x221144044b7a,0x4c9382c5018a15c5,0x558a0a5945b1a6a4,0x92b5249197803893,0x34171583b8cc55c7,0x6208cb8410000000,0x114400002ce9315,0x82c5545018ac8aab]:=by decide +kernel
theorem a4:Q 64 [0x133,0x8088800442202205,0x24998884c3210480,0x28a0515238028a00,0xa00145000a05000a,0x2a5f02881092086b,0xa93f257c03d2e46e,0x3674a6821208a0a,0x2802d9401c01cb2c,0x45f1992c0624f082,0xa2840d400000110,0x4404400180e594,0x5018a91c59450701,0x70d54000c8d78220,0x6c6a376d91fec91b,0xe5b2db21f5b48054,0x1100080541111009,0x281352a92445f248,0xa4885d4d08d76413,0x41021a1292f3d8a3,0x58b43d0a171ad4b8,0xa256594b85449391,0x29246b4823f100b2,0x4600088089331029,0x26b10124cb00000a,0x5028140a0515360,0x514002814017546e,0x2a2f161451958a8e,0x388a6b14d78c228a,0x28a2a27145145a1d,0xc51460111000110,0x2c840b9410650e01,0x8140a05151380050,0x28a00000140a2a6c,0xa0521a1f151958a,0x85c547545b62a6c5,0x66bc4d788a2b1451,0x65a18a2a6c514514,0x5153cf2cd0b9148e,0xd56391daea826b2c,0x735904d659641309,0xe41349240e904cd6,0x9670548c99a460a9,0x193309c4458a259c,0x4134b38a04ebfa92,0x492490ffc9cf28c2,0x8c28c3c9ce159a36,0xa36eab346dd6d451,0x45145195835a440a,0x9102a440a9198209,0x2b52228000005a00,0x1100008a27dc04a,0x57f820d6082a41f0,0x98a250e309254c49,0x98922e343924c713,0xdf0582e343920b31]:=by decide +kernel
theorem a5:Q 80 [0x1,0x2173adf801a48ac9,0x2492415092492491,0xd924930b24122924,0x8ac9266048a49309,0x4124957e0698804,0x13706682c904324d,0x5af967e195356392,0x2b0582c915922b24,0x178164bcf1ac9059,0x22b24927026bc293,0xe8ad3be271385648,0xa4924abf245c2bc2,0xa5010e256f141015,0x29228aa28a24ae24,0x924ac2b249071924,0x92c06498c060305c,0x55d6361b44668c28,0xc30cadb63319a30a,0xaf8510db6d131a97,0x3190cc68a2a3d145,0x1476d91bb6cb5bb2,0x874b5a957a550ec7,0x63b4ae0729f06841,0x414068069a6a7fc,0xa9f2b8179078ec77,0x9534134d35504324,0xd53fa2786048a292,0x4e271389c7124564,0x8a48ac763b245c2b,0x153648bb1f71389c,0x4e270ac9d8562b4e,0xe92d32db1a92492b,0x52974aa05c1da562,0xb07610411a086843,0x5d34dc3bcae05e40,0xe3b1de54d54db72c,0xb2b72e4d59658e7b,0x6d943e4928547aaa,0x8ec163b1daaaaaa8,0x410414c06cc34a0e,0xe2a3b05c3ff07715,0x8ac31a48a492293a,0xb1cd648a92491249,0x24555551d82d13ee,0x88ed154d341aa1c3,0xc406a7f00000000,0x10c00010d554763b,0x359ef1d8ed504569,0xdd430a992492b54b,0xe4924928614de92,0x57cb2170ad491431,0x1490a8548a852835,0x49040868552e1454,0x92492c7125235e5b,0x4b8a922c60a92150,0xb8a6d0aa10324fc9,0xbc072a3f01a67941]:=by decide +kernel
theorem a6:Q 96 [0x1840820a40e87,0x5bae8208208209aa,0x9b2c4d9041068098,0xed505a3f1daaa829,0x2c966a2db2358692,0x492519fc54760b83,0xb8ac5602c3758000,0x880000410412652,0x4764aa0820830271,0x2cc2082000d40000,0x880880000115551,0xd82c566e28ec5545,0x4208408434d34d3,0x742f2b81791b9071,0x3f9534136dcb2cb2,0xe4d596b56d91bb24,0x98ba56db0b2f5558,0x582c7f8975555410,0x82090454c02c928c,0x9e2b0b05c45f07bc,0x560292d32cb1a924,0xc5d24906e31f8ae0,0x5c560b78ac01f0d0,0x98b8410400000000,0x1145554d60b1,0x5138a2bc554500ee,0x8460410423aebaeb,0xa69ac3cd54d059aa,0x9a87c77887341743,0x7906f2cb219bab1c,0xd65906dd371b9241,0xbb52e583aaaad705,0xaaa8e70fea821041,0x5360164928bfe2a,0xb3c1715885e0df80,0xedb6d96cb3db2361,0xb97bec0bd876826b,0x640ec0b1deca17a2,0x54dca7f25cf36cb5,0xe4c95bcc0ec48c30,0x9aef05ba130542e,0x44d6facf50906814,0xd043241200585608,0x4934d34d357baef,0x4e9a6838d347669b,0xa1669a8d409a6ac7]:=by decide +kernel
theorem a7:Q 112 [0x13,0x1338026268130026,0xe3c26d7ddad82082,0xc172ca0b64104104,0x4104069a6b9771e3,0x37fc0e0702f4a0b6,0x702082026e1c04c0,0x4c04dd6fe0013300,0x861ab80266000,0x832ca0b0582c160,0x820826e371a69aad,0xc6e39ea4e69a96ad,0xe07038160b670208,0x2205684144000086,0x2e38000000008,0x20b05cb282d90410,0x41949c0004cc0001,0x4104994905920b0,0x41041c9656e4b2b5,0xbbb6746a49295b80,0x82c170170140a058,0x4964135f50470105,0x82e4b0140a663774,0xd5c00036f0000,0x3904124164ca482c,0x104104905b676be0,0xd04301ab80000730,0x82482c994905,0x820820920bdb6d0d,0x376d94db0ef650bc,0x10a4e15e986986d9,0x8781a623020d786b,0x2110408ce623a8d7,0x34f5044d1e7236a1,0x9f8318d5165e3508,0x8d400c7c2200d46b,0xab07002235244810,0x800765df40d00001,0x9380050050000000,0x2ff00014014dc6e,0x36d34d813c6ab71b,0x8d46e69f95c3bc3b,0x98ef2a683001000,0x125503b12894321,0x534dc6a74d358669,0xa69b91b6a46db9a3,0xe070395f1b381041]:=by decide +kernel
theorem a8:Q 128 [0xd06a09c0f09,0xbaf83e0c2e564110,0x40820e875d760bc0,0xf7ee0820820826c2,0xcd9497b20821380e,0xffe3f70001330000,0x1d3800000824c,0xa492725f7820baee,0x753a9235dc734ea0,0xda75bae9af9c1041,0x4104d53f1364107,0x6106398c20000000,0x3180283800020,0x8208ac772cbd3641,0x63ac00000022002,0x8208209329247c9,0x7be0838ddb5b8d46,0xe39edb3cf76e9dc9,0x27ae8140ae71da11,0xa0704f034c68db3a,0xfc8468140adf1da9,0x503998f3f0000000,0x74e000f1c0003608,0x208248ec994977e0,0x82483776eebc3a0c,0x600003a700001100,0x20820930b265244,0x6082481fd6e372cb,0x2b7235659cfece5c,0xd46a49250d6c1041,0x60b05b2082082922,0x9441c7a95b8082c1,0x7258cc05021309ac,0x135984c26b39fd82,0x61370f49dbba09a4,0xed6c104160b0582c,0x160b04104180273e,0x9bfa04105ca0b058,0x208912cc20a20b30,0x99800012300001,0xb7800104160b79d6,0xc160b04104134d09,0x84f1b8e669a6e09e,0x37078d72e1370e6e,0x3704db39bb06eb60,0x820b0582d9041041]:=by decide +kernel
theorem a9:Q 144 [0x2714508510d40026,0x6000022022000000,0x415551526296c104,0x104dd1dc1a8dc0dc,0x640a5500d26ca07,0x38109c09c918098,0x9c778001330018c,0x4300099800020a,0x4c069349aaa82082,0xbba48946f40a01b,0xaca07039550c2db5,0xcc9249156c319d4,0xb0e0da8ae9143348,0xa8522a189e9427cb,0x5cf9d6523d788c89,0x148a49150c8638a0,0xa45f11d82050462,0x400a9cc1f163e130,0x49208c4804902320,0x269ccd34e66ba6e3,0x71a6f3ce771b8d74,0xdc6e36239a6c1777,0x6b633820820af71d,0x94f641076d66d260,0x6c0f517d02815de3,0xb52a6503b6dadc32,0xd95b92356515d028,0x178769940e040501,0xd02082e50582c107,0x4e2384c26b3ff75,0xbcf5a27823b28f0d,0xc180488f9fbe0410,0x477293f85e0a5960,0x2cc00000000f,0x1c0101247721fc2d,0xc04260b10de010bc,0x92416492492492f3,0x249848289c495892,0x5f7c24124bdf84c3,0x918924977e21201,0x331101101a0d1063,0x4d06c07c0e0702f4,0xa0b670208269a6e3,0x4dc19a6a74d82e69,0xb8278d7fe9d76e91,0xba13e0742c9bb381]:=by decide +kernel
theorem a10:Q 160 [0x1263852fc20a20,0xd4000001100220,0x2201041045945558,0xaa820e5824b28565,0x6a4b1b900d4b740e,0x553281c0c8365985,0x25b882000a9c80a4,0x5819947f50446b90,0x4804464931801d6e,0x372cb2b71b965a57,0xed29cdd924928406,0x82aaa9364104105,0x241693e1449c0555,0x64b1980a040525d0,0x20aa0349aa083244,0xa42044b4af92491f,0x144800c1042a1261,0x500c0657a90e1000,0x105594c3aa0820d3,0x6680d371a24be370,0x381cae01a4d9c082,0x9bca8a28a23ac37,0x286e94ea48f92492,0x49cea0304155549b,0x20820826c8267041,0x527e4020498208,0x5400c3201809a69a,0x6ca793ee9b21c000,0x6e070395d29776,0x70208224b8524788,0x208a43a822320904,0x1010400c16f0a805,0x1a000060747fc0e9,0x49670215c6b0dc10,0x4122a1b13609c4b3,0xd8159a8df00006a0,0x1033000598040008,0x1566a803500c7710,0x4101540693541041]:=by decide +kernel
theorem a11:Q 176 [0x2d0ec264b2852c,0x963500d4ff515f34,0xf4ca01e076d82371,0xcd2d8d776496b54f,0xf52dd02f0ed08d2a,0xf0339c208104769b,0xcefcf70410925225,0xa4924df914517200,0x713eb619f80189de,0x7019820824ad00,0xb40000088011000,0x1145270feb62b37,0x14b62da7141094d7,0xd3dd505aa99c37aa,0xa494e74cb2db249,0x4cf4924a4ef8ac37,0x5c560678ac04034,0xd74d46ce7004100c,0xe0742f25738ece0,0x410610cd8a28b950,0xf30dca1b0de64df9,0x249249a80e13d6f5,0x65e0367501f20840,0x4510760111124002,0x4e0fd6c3270030c8,0x55c0673c9780e93c,0xd7cd798fb658dd94,0xdf523dffb87469d4,0xcf52fe4d70a67841,0x44001a8000000440,0x884510115557de0,0xb15238a15c554504,0x408208474d98ee9a,0x820820826aa6caa,0xb11820ba1bcb2cb2,0x19bab2cb9c9d371b,0x94bf48376a5c80c1,0x410555556230410,0x90450414c04c928a,0xb80820c564b15701]:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp9u3d3
namespace Cp9u3d2
def R:=l0 B p9u3d2 p9u3d3 192 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d2 i n:=d4 Cp9u3d3.safe ok
theorem a0:Q 0 [0x9,0x22e4d2052410f269,0x41c904aa0524502,0x934a2c768b08b818,0x3d920955163fd163,0xdc14c9a49a49a691,0xd934d363269a4779,0x3492ad2a934d23b2,0x6926924926925526,0x9245269269269a44,0xf922d24b26925526,0x9269a473922d24b2,0x69555098bb558e85,0xb9148ed76baa09a,0xc7359609e5965827,0x82631c2682692493,0x2cb2cb2c8971db2c,0x88c4619c139e2fb6,0x476c36c36f3db39c,0x2b386d86d918df86,0xd846bc8c5fc8e115,0xf0c2cb2cb2cb223c,0x76231185f042ce6a,0x548815220548cc1,0x2568491440000006,0x7801100000002b28,0xb2cb228ec5645118,0xb2e846bb2133586f,0xa082c7428d62d0f4,0x285c6b2711565962,0x4925e64a25249265,0x91188d966063b659,0x1188ca60e875a18d,0x764161ae82033c91,0x71ad1af1c1fa142e,0x849cb2c85149c48b,0x7251ac949235a46b,0x6591188d964438ed,0x964462329857998c,0x715116462fc59198,0xd115e6f3c45798a2,0xdc514514538a28a2,0x8a2b2cb2cb4c3fb2,0xc88c4611c10131a8,0x44044415e0004acc,0x9358149260809028,0x140a2d0c0a050051,0x4538028a000032cb,0x2cd227e91db2cd22,0x3a41ffa25e91d8a8,0x3a4c623e914562d2,0x23159a5a7031dc0c,0xc7498e910fc364c6,0x23a5a748ee969b4c,0x3fd23ba6c748ee9a,0x69a696692dd34d2c,0xd36369877a59a437,0xe219c5145442f8a2,0x3459145141165a4a,0x67b44f6ca2231511,0x4129857a69a427d2,0xcd211e9141a41f8a,0xc8a4b14516514114,0x462b22822aae8bb5,0x58e8563a142e476b,0xaa75639acb3b9659,0x67702fc681775249,0x2041041041555965,0x5588c104e6fbb467,0x6c36c36f39339c21,0xb86d86d19837b6d8,0x6d04fcf203c670c3,0x2b01820820aaaaac,0x46083bd50c152285,0x50a152335c9256a4,0x454a6492b5292480,0x1e249248aac10410,0x5555195155820e84,0x6bb2063581bac82c,0x742b1d0af4541e84,0x9c45596589249c4f,0xa4a4924082535582,0xaaacb294c460820,0x178088809c402c84,0x2924c26620527d,0x100a00a28140a001,0x40a281f000028141,0x4105556596955aa,0xa82098c0b8a8b6c5,0x1980f14038a88a83,0xf7dc45788be8a831,0x4514514514514104,0x1055565955623555]:=by decide +kernel
theorem a1:Q 16 [0xe4668c,0x28c28c3c9ce1861b,0x51b46663b6d46d45,0x145b68a28ca080c0,0x72ca9b42e0366597,0x422dd9021ac82063,0x58e850ac54de850b,0xad27115659627615,0x9389492480603a9a,0x8f965c3e93c06ccb,0x2ca0850e02220164,0x2000881492662052,0x45620240a281454c,0xe00140000a050281,0x4541800301cb2d29,0x1e901d29fe596504,0x869dc54454de2f3a,0xa2db14566bc45158,0xa2b15338a28a28a2,0x8a28a0301cb2a8d1,0xf80d996594135a5f,0xa7562d0e94af48b8,0x8a9ba4062cb4a8f0,0xfa4fa99ee9d69c3f,0x5397501d291e9b1d,0x2a325a3fa547492e,0x951d34d34d28de99,0x69a6996951a8d17d,0x2a3a65c1e89f3687,0xc9791f374342e4b4,0x1ff3f992e764bc9e,0x81e764bb1d8ec67f,0xec64b2592c967dc9,0x64b022531ca10104,0x70d40cb2cb2c75f1,0xb74ea4924943df12,0x701645c77007157a,0x1512855a92855b35,0xc92855a92855b325,0x9ab5250e3cf0e7ce,0x61af8a1863d42a15,0xa85101a29327e0b,0x21e3b45578d6a182,0xa450aa142a45428c,0xd72495a928543324,0x92c77e4869e28924,0x922ca2cb2c9071da,0x2ca2ab4411ecd40a,0x9102a44222815233,0x495a11508400005,0xa000004400000282,0x897f96514762ca2b,0x22cba1d50635d905,0x8f3ac77d0245dea3,0x5e31bd0a17142e84,0x9cb21742b138938f,0x8933e4a46b492359,0x774994c12982c7f8,0xeea60329b2535583,0xae02221cf02c8400,0xa49300a49ac404,0x9c7028028a65c014,0xa05028a6fc0000a,0x5028a01674992f0,0x5d23ba407486fa55,0x74820db8021af02c,0x34e2021844124c25,0xe73104814933e001,0x4532e0502814530e,0x5028005028140a0,0x50295f4992705d23,0xbe901d2ab0e8d422,0x22218f10027d27d,0x2924c2608050281,0x45028a8302814014,0xa0514c3800000ab,0xa4d960ba55a47748,0xe966955c3dc498a,0x424c5211152605a4,0x4611159148140348,0x21114bf93000c844,0xc2ee0b7844984,0x9678c9257c900925,0x5c9a652050280050,0x814529e05028140,0xa2b2051446010281,0x40a0514a38141064,0xce02c12213f0238c,0x8801928161374582,0xe1ec5301619a5982,0x33d88c530f601a41,0x8530582d171164be,0x328b24e8b00a2d96,0x294591f0c82d8025,0x83d81408c320f6,0x2311815964020f60,0x502814f64b07b041]:=by decide +kernel
theorem a2:Q 32 [0xde410cd34,0x935cbe09e1838f24,0x564e24bcc9c70ac5,0x4d938e159ac92713,0x89c2b245c4e27138,0x9c4ec2b5551d8ec7,0x63bd3e93c763b555,0x54134d24126b87d1,0x3c30a6b7f245648a,0xc927138924925b39,0x385648ac9f45789c,0x4e15922e277248a2,0xb41e170a2b418208,0x20aaacb28f764104,0x10437711b7880592,0x300044984cc40a48,0xac425b3c000a0515,0xaf8005000140a050,0x2814502815554760,0xba523d23b5555555,0x4121b5717969e2b4,0x717915115e26bc45,0x159af11451451451,0x45159b8a2a6d36aa,0xb0b05a8d1f8ef0fe,0xaaaa820d011119f8,0x8001642052499a09,0xb927d028028140a2,0xb37005140000a050,0xa051506aaa5305,0xaaad28de913eaab4,0x83f31b2f1516d8a3,0x364e2b1f1511507e,0xfb88af115e22a0c5,0x14515069b1451451,0x455555ee0b5555da,0x2f1ce1dd5072cf02,0xf06f1af662e987ac,0x81d2a57307c53058,0x2f0eca63bd87f02d,0x2d17a7d02f14d03,0x530714c160bd0bc3,0xb458ef14d14e170b,0xc3b4a8ed5ccb29ac,0xf48b594b81587f2a,0x9168a68b0516bff2,0xa8145329af754a55,0x14ca6bbd2a08268a,0xcde72ccd39e14d47,0x1acd44d1590cd34e,0x78278dc69a6e09e3,0x71b8278dc6e09e09,0xecafc363b5550d82,0xd6689c763b555541,0x39e2fb646b386d86,0xde7b67385670db0d,0xab359c36adfb6191,0xac791c30ab76dae7,0x5551d82c763b5555,0x41098ad1ce0aa470,0x548c152326613896,0x7111628826826967,0x178d4924924922af,0x1d8ed554760b99a1,0xf1d8ed5555040ad2,0x20548815220548c3,0x62b420a222800000,0x6a0000001100228a,0xa71555551d82c541,0xe28ec5545576d96f,0xaf1a082172d7d912,0xb6c7d44acb235e15,0x128d64a0d9229ad3,0x691acd6a7d0a8535,0xa6d554763ba9a071,0xd8ed555504a6b3c6,0x116388000881648f,0x450446b883785600,0x5005028005140a,0x50281454daaa8ec,0x1749ffa476aaaaab,0x48ec86afc5e55b8a,0xabc544545538af13,0x5e26bc4d6a7f1145,0x145153628a28a2aa,0xa8ec16a33ee3b1da,0xaaaaa9a2eb543a14,0x2e4523add6da8d59,0x658e66e5965943ec,0x9dcd46a49250a978,0x4070ca97d1380d98,0x65941d6a860a9142,0xa4522919ae49222a,0x495b3256a4b49137,0xc5124924406880e5,0x952ba1f459465441]:=by decide +kernel
theorem a3:Q 48 [0x5c8460,0x21c52fe282282ac6,0xab1988a9b58c145,0x2492561593052719,0x249249240412982c,0xa63b9653db208208,0x21396e257c425392,0x4bcc924924925e70,0x9d513892492b124c,0x6f049315e4264f92,0x9261f8848829339,0x105163b9654592,0xf45c9704137066c8,0xf24126c87d1ff1b8,0x866c77245648ac91,0x5922bc6b25e78d64,0x8ac92498de4e149f,0x71389c2b245c4930,0xdc9170b856082538,0x5cb292764105d75d,0xd418c904bb19c9e5,0x920914524527d249,0x24924927d24527dc,0xaf17c9149f454192,0x29249315c927d27d,0x2492492490410410,0x4165acf96523ec82,0xa504513e288f041,0x506f18d92a298ac6,0x250e24a261fa261b,0x930527d931926305,0xc5b7263058282082,0xaff1dcb29ec4608,0x2530ae7339c8d670,0xdb0e2fb7939c2b38,0x6d86d85f07d66b38,0xe730dbe78646f3f,0x98616dd6c104160b,0x5b20820821379a4,0x60aa470548cd5230,0x2712ce23ac514270,0x9a09a09bff09cc4f,0x2492491e3c90c75b,0x410582e59416c82,0x820c159a4382b5c,0xccee919aae61b15b,0xcc2f8a13c531d4d5,0x5d67ee6c3649249,0x2490104104160b96,0x505b208208248999,0x21383e484c9d4272,0x3243b05c979924e2,0x2b25e6f37de4924b,0xd724924525e6f381,0xe4924924924bbf24,0x91497992293a9248,0x2082c172ca0b0582,0xc1608208273218ac,0xe701d66ffcd7830d,0xbf7158ade6fbc57e,0x8acd6f3358acd62b,0x35bcddb8afd35820,0x82c172ca0b641041,0x4de410c9049af9f,0x627c31a48ac9e491,0x5e777be4e38566bd,0x593c92492f5c9c2b,0x245785171389c4e2,0x492760410410582e,0x59416c8208208023,0xcf11e3802016722a,0x6c984bbf84bb7241,0x205245600a000050,0x28b9b005028a0014,0xa0820b05cb2d20b,0x410410582cd029a,0x864cd00370af044,0x34d353a69a6e34d,0x6ee69b9ab9a6a351,0xa69acbf3afcae05e,0x4be45c4be54de54e,0x55b1453956c219b3,0x956c5148506e726b,0x97ca2ce1d06e36f9,0x239cc2d3e732467f,0x219cce7964faba75,0x5562e0b21e23d554,0x9900a82220100a82,0x2224025026a26a49,0x2468f228a48c7c39,0xf0ab0f0584ae0838,0x547a91088a054881,0x5220548c74229188,0x36104038f0000000,0x8808844000014155,0x5965155165159155]:=by decide +kernel
theorem a4:Q 64 [0x1355c982664c153,0xc900915044902055,0x1e0000a3e00a0008,0x8028000005011001,0x49549019259c954,0x1040acda7e057086,0x573921d3706b94b,0xc1ae10c1a6cd01ba,0x93c198028f802814,0xbaa6c18c0028,0x3181410c105554d6,0x32bec8208340b05,0x139100888a09a2e4,0xcd040293e8005005,0x28000140a00140a,0x502820820aaacb2,0xd2c8208aadb6a28a,0x308b0c2fb4d8ac57,0xc22c30c228a2a6c,0x5145145145145041,0x4155529ec820cb2,0x8400508150a02845,0xa28a10a72bd0000,0x28028140000a0500,0xa05041041555165,0x15904116584348c9,0x9a4648c54da466a9,0x134862b8a28a234d,0x9ad83374e752490,0x372492459d0f0415,0x554980d26c820820,0xe820824e75d283c5,0x3df28bd983000088,0x218d40a000431a81,0x4002814105557101,0xa4d904104104125e,0x6130980989992284,0xe4648a0e0979924e,0x22b25e6f39de493e,0x9249248a48af39fe,0x4924fa4924924922,0x92f3245245249041,0x5554980d26935550,0x4104115e0f064359,0xcccd7839ee43158a,0xde73bde7e8ad66f3,0x358afd8d8acd6f3f,0x457e9ac105555260,0x349b2082083b4e7c,0x104105eee7627dcb,0xddee17d44acb1cbd,0xc2a249c48b85497a,0x850415552980d26c,0x820820aaa86c368a,0x22a28a28a3ee38c6,0xfdc61c7114514514,0x514514504155549b,0x20820831b0193000,0x110001ace4984c27,0xd249805988000140,0x140a00145000a050,0x41555a4074b20820,0x82297f34569182ae,0x60ab982a4663ac36,0x2b628a62b9354b75,0xa479b0d924924924,0x410410582e59416,0xc820820eb75a6e59,0x656eb75b6eaf5a8d,0x59650e39db33cdc1,0xe97ea1cb350eb657,0xed21cd5c9b19d251,0x3d42a150c337c105,0x8b8ec9fb20829629,0x72488a05394114a4,0x6b08b298e13514c9,0x67147f5cb49288e9,0x2935e02c3c77258c,0xc077baa15d31af72,0x2b2be450b91dee0d,0xa7563986e67ad31d,0x6772cb2cee94f8d8,0xeeea492408208208,0x2c1c772ca4dd9041]:=by decide +kernel
theorem a5:Q 80 [0x371b8db4d346c6,0xab764eebffabbebe,0xfa5f9ae5f0dfc0dd,0x2808715f78a082a0,0xd9228aa28a258e24,0x924ac2b249f71924,0x98c16498c160b05c,0x5075be8794c16531,0xd9ed479ec4653559,0x4c1035afd7beabcb,0x76eea1cebdd705e9,0x2595b32cb23524ad,0x3a52f3ca9f2be0fc,0x6df0e7cb9f013cc1,0x2568410000168011,0x44001100233fe,0x4fc0f15af8b77c53,0x7e281f175c0444b9,0xe200110881492613,0x31109e64205000a2,0x8145b3e00a280001,0x454d8140028a0502,0xaaac9705aaad29fe,0x90deaaaa82204108,0x23aedaf36e39b4fc,0xd91e6b57353b9b71,0x8e6d977437965964,0x337565960da74dc9,0xd569d25cdbfe69bc,0x8780fcb4f35e2ff9,0xb1e1208a08298059,0x4b6f297c7f7ff1a3,0xc4df0d3cb0f2d785,0x69c2082000d40000,0x11000440468fcef,0x8defbc54ce299716,0xcf8b5fcc765c5445,0x19d8f16c390d117d,0xf7115e22bc45145a,0xfe28a834d8a28a28,0xa2820820aaacb2aa,0xc4608268ad730869,0x19aa460a919cea6a,0x8a28a72b1355575a,0x9f9b949248649248,0x82082aaba80d26c,0x820820db2b84870a,0x30a30a29b8d90ebb,0xc30a30c359e1a9fa,0xeb4dc87ada8a28a2,0x8a29301820aaaa4d,0x90410415ca443cd2,0x2054881522051428,0xa2842957d0000a5e,0x88000a0500,0x549820aaa8a03159,0x410414914b94a12,0x6e0e655de28a2890,0x4529ce50a0b1a4ea,0x2f9215a49295be03,0x958038cc0572b986,0xc56f359e2abf120d,0xf26a8a288d551d6a,0x4e6e157b2493982c,0x93982c160a082082,0xaab2ca5bd9041041]:=by decide +kernel
theorem a6:R 96 3 (p [0x1638a,0x86c56c5120df26a8,0xa28943c9aaf7ad71,0xcd829bec924c6232,0x4c6230582820820b,0xaf1deaa5cf7b2082,0x836eaed47946146,0x185b72b21dff8614,0x6146d95de7d75b7e,0x4344868a28a28a20,0x301cdfadba75ce03,0x6406039582314205,0x81454124510a28a,0x1080a8360002db80,0x28140000a1100228,0x8140a2a4e6bd6dcf,0x8ec5018ac8aab441])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp9u3d2
namespace Cp9u3d1
def R:=l0 B p9u3d1 p9u3d2 99 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d1 i n:=d4 Cp9u3d2.safe ok
theorem a0:Q 0 [0xe8bb558e856,0x3a142e476baa7563,0x9acb3b96596772ef,0xc6acf752492e58bf,0x2a9f943e67ca3f24,0x3c67877e4179cdf7,0x68ced86d86de7267,0x384370db0da335ff,0x6db0dab9f9e5638c,0xe18656c3e56a7d0b,0x9d732e4fc6386f95,0x827dea860a9142a8,0x50a919ae492b5222,0xa532495a9492457f,0x124924583a2a5d07,0x9cf31e4dd120e88b,0xf440fe846bb20635,0x97fac82c742b1d0a,0xf4541e849c455965,0x89249c4fa4a4924a,0x3d2b94d7b94cffb2,0xcbfd4c7b94c2f94c,0xb85de02222e7100,0xb21000a493099881,0x49f44028028a0515,0x5b8000a05156f800,0x140a9fd239f737f,0x496fa477d229e95a,0xf480f31acf151146,0x6b1c557e28cc5f7d,0xc45788be8a28aadc,0x51451451454ee8fc,0xf79b75d9675d8e71,0x3e13d76abf1c5f2a,0x9c55d90f562aed19,0x5a6d4f8aa3454b8a,0xa345362b51e43475,0x44547550e8b6c578,0xa7fc4d69dc566b4d,0xf8b4c51451454dd0,0xd338a83145152f8a,0x8315362a6c105555,0x460311ec820eed2b,0xbef4db27cda8d369,0x3d37bbdda47f9b67,0x47fbb46f8bb1d8d4,0x6bb51a2f5da8ec68,0x9d76a351820aaaa4,0xc0693641041079ed,0xf287c862b21f285f,0x541faf3aa6f940ec,0xbdd94cff90d77ce2,0xf55194fe7aa8f9c5,0xf0d967dca6533dec,0xb29aed9679f53dea,0x43d7164325ea7b3d,0x9df2192f525ea4b0,0x4129e3b96510ec82,0xeaf57bbed9d764e,0x73d93f6e3671f77b,0xb37ff36ce6df77b3,0x35ea3b1a8d76a35d,0xa8ec669d76a35182,0x82c172ca0b64104,0x1045667e9d58a9ba,0x48665e931f48b4a6,0xc530f4aed965ff86,0x43299ee92194cbb9,0xf474aee95dd25be,0x9b1d2bb51967a577,0x4d34d34aee969d34,0xd257e925d2bba576,0xbb2aeaaa53c1707c,0x6f87f07eaabab28e,0xbbed93f64e4dd47d,0xb5192fdde2db3fcd,0x478b24f8bb1d8d46,0xbb51aed476323f63,0x51a8c8baaa8ec170,0x1c6b8ec76aaaa83a,0xb21e9b4dd0c83a8e,0x57434d8ff5d8f79d,0xcec972b25bff1dea,0x3518e75da8d764b2,0x592c964b2580c072,0xca37c6b80d996594,0x1c4678a28a88c717,0x3688bf145153628b,0x7a4a67b44f7f3467,0x62a2292ca62be9a6,0x914f4a8e913f48a4,0xba44b8a4b149628a,0x292c5258a4b14962,0x92c52588f4988705,0x87f1ddec077b55ea,0xc3be6f37636be1be,0xc6d7d0619ec617fe,0x73b25cec9615ec76,0x3b184fb192c2392c,0x964b2592c96cb2cb,0x20fc76cb22311837,0x6360bd068341b6c,0x13a6c0fa6d06d302,0xfa36de2e764b6db4,0xda603d46bb00ed32,0x592c964b2592c104,0x1055565955623041]:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d1
namespace Cp9u3d0
def R:=l0 B p9u3d0 p9u3d1 16 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d0 i n:=d4 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x8d9,0xfd068341b6cee9b3,0x7a6db6d333e8db78,0xb9d92db6d36997d4,0x6bb2bb4c964b2592,0xc964b2791c7e3717,0x89d6e1f0b83d6e07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬c2 full b4 (b7.s1 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=l0 B p10u2d8 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d8 i n:=d4 jc ok
theorem a0:R 0 7 0x5cee773=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=l0 B p10u2d7 p10u2d8 7 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d7 i n:=d4 Cp10u2d8.safe ok
theorem a0:Q 0 [0x1e07d8d340e6,0x81c2e170783c0e07]:=by decide +kernel
theorem a1:Q 16 [0x38c6f6b718b,0xed786f85e689dc62,0x7b59b6b0f87c3e17]:=by decide +kernel
theorem a2:R 32 5 0xe31b8bdc627=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d7
namespace Cp10u2d6
def R:=l0 B p10u2d6 p10u2d7 37 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d6 i n:=d4 Cp10u2d7.safe ok
theorem a0:Q 0 [0x4f341f11c3f,0xdc2741784e680f8,0x1fc0be4900f8d03c,0xd740701c0735d341]:=by decide +kernel
theorem a1:Q 16 [0xd34d65dc1b9a68,0x4e6bb85f718be69a,0x6b2e301c47c0f8ae,0xb8aec86e2783ec8,0x3e1f85e27b373359]:=by decide +kernel
theorem a2:Q 32 [0x4386e3f85e3f84e3,0xb83e3b82e03dccd1,0xbf1a038cf8d13cd4,0x3780eb0ce27ed807]:=by decide +kernel
theorem a3:Q 48 [0x7caf2bdd,0x3ca727ca725c972,0x7d925d13e4b8ee2b,0x91f84f1dc4721c3f]:=by decide +kernel
theorem a4:Q 64 [0x5cd244797e5b95e8,0x6f5b0ce68bece13d,0x92bc3f2fcb72fcb7]:=by decide +kernel
theorem a5:Q 80 [0x17ecef3fd,0x7ece73dcdfda34ef,0x58d39f7ef1bfbf66,0xf9ae13b99af73492,0x40333c105533f19f,0xb231c277331ee692]:=by decide +kernel
theorem a6:Q 96 [0x7ed274,0x77a3eb1ce8bfed0f,0x34df41d0f35d0731,0xddb9baedcdd74dce,0xdcdd74d33cdb9a48,0x27733fc27733dc07]:=by decide +kernel
theorem a7:R 112 2 0x49cff47d273dd17=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp10u2d6
namespace Cp10u2d5
def R:=l0 B p10u2d5 p10u2d6 114 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d5 i n:=d4 Cp10u2d6.safe ok
theorem a0:Q 0 [0xfb203e6490,0x17c03f6cb00fdb64,0x3e4924cb6db1a69,0xb0d75dcb6db6771b,0xb6db237007c8dda4,0xcb24b2ceed965b00,0x74b6ce84f6db659d]:=by decide +kernel
theorem a1:Q 16 [0x9f825c478870fe0,0xdc3b86f0beeba6b2,0xdf0670bf82ba09e,0x11e49216e6374914,0x5219b6581f837db6,0x40fe492251431206,0xf2492432205f1d4e,0xedb02fd8d09ec73d,0xb604e09cd03e6817]:=by decide +kernel
theorem a2:Q 32 [0xefc39dc6b61c,0xf2492491c7249244,0xff2ce9b01fad86f,0xbb86fe1af98633d9,0x96b61c90b724903b,0x85718ec8bf5027a4,0x2dd915f920df20a7]:=by decide +kernel
theorem a3:Q 48 [0x3ca3e351b24916,0x370ffc8d350a7db4,0xc87793f492491174,0x83f93725fb221eb1,0x2723fb6d88b90fd9,0x620fb6c9241bf6c3,0xff24921ee19e4d1d,0x4eedb61ee37c2fed,0xb6c73526433d2492]:=by decide +kernel
theorem a4:Q 64 [0x2ce69c5b95f34ec,0x8afc5fd99453a526,0x13e5b32ecece8972,0xce23cb3ba61d92ee,0x65ccfb38a794710e,0xc997d83f96731e1d,0xcc397f0de5bdd419,0xcbbe2de130bf942a,0xe130ae8b3a2bea48,0x13e42af82394f65d]:=by decide +kernel
theorem a5:Q 80 [0xabb,0x3b3a692f32ece74d,0x23f2d655c8bccb5a,0xf1974887a5b157c4,0x1f2db6c6e04dc6e3,0x5911825ff61ffb6c,0x1d92df87bba1305,0xf9863bdd76b92492,0x157c03f04c266e1b,0xe13c86b8174eb19f,0x8ab8c7c63d9098bf]:=by decide +kernel
theorem a6:Q 96 [0xfb9,0xef3ceeccb6341f9d,0xf341be46c9149143,0x1939e71dd09aa75c,0xdfb269cf751b73af,0x8e79a6bd1c736e96,0xdb638f8d35fb6d8d,0xf9af64dbc35ea13f]:=by decide +kernel
theorem a7:Q 112 [0x242f2490f3,0x89f351ba2f644b9f,0xf40ec88f3fe89d07,0xb28dd1fb2e33ef8a,0x79bf10eca37c1fd1,0x7b27fd90ee89d93d,0xe1bd0fa1741e81d2,0x407c2ba3fe945240,0x9f2403ec8473df14]:=by decide +kernel
theorem a8:Q 128 [0x1f64d25f927e5b1a,0x49d1bb2691f892b8,0x1f22f36493d1ba44,0x3d2480fb241d0fed,0xb2c85f6c7bcdc3bd,0x23baf247370e7cce,0x1ae6bac67b207d91,0x8e7fd916e90fc924]:=by decide +kernel
theorem a9:Q 144 [0x137a,0x1f4cf90ba6f3533a,0xf40e9d924494522,0x46b26c65d34ff967,0x354d1dd9234d3593,0x59c07cab9a97cfba,0x5f3de69e735c7b14,0x727e6e4af96db137]:=by decide +kernel
theorem a10:Q 160 [0x22cb2974924965,0x2e0a8f041f821351,0xf249249249143caa,0x59248a24a675876b,0x924913fa96592493,0x658ddb23f64d353b,0x9a67cd34d659ceeb,0x51b99734d45ec9ac,0xa5f37475d44e61cd]:=by decide +kernel
theorem a11:Q 176 [0x134d1248d018,0x208f75414b5d2c75,0x9e6ac704157e39c1,0x9abf9249248add5,0x782a9c1065555780,0xd4f820aa0a9f9153,0xe4eed94fed807edb,0x6c738a3c2729ae35,0x1e1371b8dc7248a1,0xe435d018208237d5]:=by decide +kernel
theorem a12:Q 192 [0x5ae4924918,0xfcb2c924cb5f4c96,0xbe492992cfc924b2,0xff058b824dc1cbdc,0x161e0927076c9660,0xfb634d34d7557ec0,0x3c0820e1ff95932e,0xfcbfd73c5965eebb,0xd2496fa516592492,0x4bbd234dcbbf6cb1,0xbb65ceb7f2d96376]:=by decide +kernel
theorem a13:Q 208 [0x1d75d75d75d71,0xe75d75d756b9aee7,0x5acf34d351a6b0dd,0x76b924921b6b34d3,0x4d34d65eebb1d65f,0x1c71d9249244ff24,0x813355780d93820a,0xa2311b2082acac9d,0x95953e64f94fa596,0xdb2db1cf659c6e39,0x2463f24595af2492]:=by decide +kernel
theorem a14:Q 224 [0xb59a69b8d,0x34d34d67e55f3079,0x9db5c595af337492,0x4b658ddb1a69a8d3,0x5866b8cd34d74d61,0xe74d71c8b2c8dc92,0x753aebb9d4eaef99,0xc6b9e2c9c7b2496f,0xa9b08c26924b2da2]:=by decide +kernel
theorem a15:Q 240 [0x2892c,0xdfd7bb6f70fb37f5,0xdf166eeb9e6cb36f,0x492df4b5db3e59ed,0x7f3674b1d26bed5c,0x266abfcd5cd4a7d6,0x5164a5da784cd51f,0x9a7c018209c75413,0x6d669a69a69a6b47]:=by decide +kernel
theorem a16:R 256 10 (p [0x6a34d773bad66,0xe69a6c373a69aa3b,0x8d74d354ce9a6cd9,0xd772db04cd62f9c7,0xa099ac3f38703ec1,0xd44926febfdbbb8f])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp10u2d5
namespace Cp10u2d4
def R:=l0 B p10u2d4 p10u2d5 266 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d4 i n:=d4 Cp10u2d5.safe ok
theorem a0:Q 0 [0x12ca2d8,0x1352492407f1d882,0x3f0820000000022,0x80000a649249083,0x2020c124924a6752,0x4801d2cb459640ba,0x9d492007496516c8,0xdd64924924e8090,0x45d9901ba4324921,0x2802f0d086a10d4,0x2088480be4902084,0x11d75d7410a04207,0x6412013840208a88,0x20a209dc924924e8,0xfe5965900bbab2c,0xb007bae9b93a801c,0x1482501082980592,0x4ec08209d99007a4,0x26928ec41003841,0x63000000011000]:=by decide +kernel
theorem a1:Q 16 [0x52033a5968b259,0x9c81bd205f492080,0x81d90480ee801115,0x1180dec80018c000,0x5702033840b,0xe105100000002b80,0x8800008845101101,0x449026c924920324,0x9009e3b10409e104,0x44108844,0x110086c00901,0x80924539c945b02,0xea49240a49201f46,0xf2a458026a4b2492,0x9364924948a026bb,0x124a4901924802f9,0xdc81db204fc10586,0xdb1a6823e371a09a,0x68371a81d9d74408,0x98049249dd92492]:=by decide +kernel
theorem a2:Q 32 [0x5051c4,0xfc00000630000000,0x144609b897c0049c,0x47c4,0x5e08788380ff0f70,0x1de039c06f800c60,0x18c00035c0002dc0,0x19819f106384144,0x17e00016e1100,0x88451011900539,0xaea4b28b6413f93a,0x92b52407e92415e0,0x2480214e3209f4a6,0x9a41b4920974b20,0x8f0124b29964b047,0xa492492520479a00,0x1125b45,0x24881924901dc21d,0x2351a0fe68378181,0x9f24b2654cb24683,0xfa40be9249480fe6,0x80000000015c02d8]:=by decide +kernel
theorem a3:Q 48 [0xa5ad90000630002,0xd80041081d90018c,0xb60291d,0x4b25a2c961ffc87d,0xd24901fa41041293,0x2407bd2490ff8618,0x2b80028,0xc1f703de04a0000,0x6a000001141b7,0x83410f086a101e70,0x90ef843592481015,0xf124106bc67c41c3,0x3d97593504504128,0x3aea2085ff07fa49,0x2492439e38f960c7,0x590dfe436e35eb2c,0x32eb2157428e84dc,0x3dd265003b295a05,0x7c6418e14532080a,0x7877a4921a781041,0xcfe432e90827e1c,0xe924920d851412f0,0x31f209061e492330,0x88e17f02ee00000,0x2de000059c0010a,0xfc15714f00044000,0xc6000035c00bf000]:=by decide +kernel
theorem a4:Q 64 [0x115384f2772147,0x75153b2084c27909,0xf84ca7d33909b837,0xc8989782976430c3,0x3138000001270003,0x1800000223f6487c,0x147b250e23e24042,0xe801113fb24ee148,0x22f2423765d00137,0x88783027441c99d0,0x653b83fcb64be4ae,0x49f891d9c47e0ba4,0x6ec913a75029d588,0x1c7dc3dd9042970f,0x7a845f1113b2e84c,0x39c87e10bc20f640,0x1be008197,0x4b6965932a2cb256,0xb41320749003a492]:=by decide +kernel
theorem a5:Q 80 [0x164ca8,0x5cfa2c96b5b3917b,0xa438e92403e9248b,0xbcb9d4ca64b22df4,0x86fd245aeb64a451,0x3223048dd449167c,0x520dbc9200bc9204,0xf2746bdd058ec82c,0x91780020069dd098,0x5785067dd09853a4,0xb258b1d6599c54e8,0x89d219749200f484,0x692413e0281418f7,0x428a44ca852f20c3,0xc9203bc524924618,0x64000008800c6000,0x64aff30c5fdd65,0x275841482eee96cd,0x6186418000015b80,0x18c005b02500012,0x3ac320000031802c,0xe0094000000b601b,0x87fcd2af501855ec,0x8004a000000015c0]:=by decide +kernel
theorem a6:Q 96 [0x3067a494cb246ce6,0xbe9063a4924b486c,0xe022000110000000,0xd5c0017e0486be0,0xd00000000d5c0016,0xe00069ec82c99f80,0xcbdd09aa1432,0x77426aa4b258d3d6,0x4b33b233748c7d24,0x920374846924a9a3,0xa337591a62ec9aa1,0x9fc08cdd97718784,0xc9cd4964a2d918f,0xac8c5d2493292491,0x97848220c9f231f4,0x84c61e9249431710,0xc3c0000000000000,0xcac8b3d64ca80e1,0x9659911824de90ef,0xa49017a4904a4457,0xe0c1e483ae044648,0x2406240325df2339,0x123dad9c8bfc73dd]:=by decide +kernel
theorem a7:Q 112 [0x478e69d,0x384176408f9b2407,0x3e2240f6540a4822,0xf216e1df9a71e000,0x21e68020e688101c,0x407fe8ede4921fb8,0x69bb87f9a7de7ce,0x7be7ae79ec9afb27,0x8e77e76ec9d7ba9d,0x37f5881cc5c3dd98,0x6bf83bcd90ebc000,0x1d3c39f872e68,0x1be016c43,0x8f38737f00000053,0x600000001ae01ab8,0x1925323774ad4924,0x80c8403036f49286,0xee6de000000010c0]:=by decide +kernel
theorem a8:Q 128 [0x30c31f,0x824945907e4830f2,0x29198a4810fce3c0,0x6c0210600e1d24,0x92490ff646fe95a9,0x2496437c85fd217b,0xac0430bbed1642f0,0x220002de0008,0x80880008eb180000,0xb3800000b6000,0x2bf8d9d449d4b0ab,0x8c01b3a89614f427,0x352469a26e6c4c4b,0xc641f644618d1300,0x9380002d8000]:=by decide +kernel
theorem a9:Q 144 [0x161ef35406,0x1a0d00094000002d,0x96516c09a,0x92481492407e94c0,0x19005a00000000,0xf380b4489e000101,0xc01080000224b848,0x8e10510000001ff8,0x880000884510108,0x92e12510dd23e490,0x75e05219243519e4,0x48d3d74921d1fc73,0xd2c995117e659247,0x746f4871d2492512,0x9b23cf4994924923,0x3a2fa59333648ae9,0xdfa4929228cc43f,0x86ce4efd4494836f,0x24922469a35f913f,0x2447586c86076fb6]:=by decide +kernel
theorem a10:Q 160 [0x50,0x1869a0012a000000,0x14061a68004a000,0x90d80094000,0x4400004e758ebd6,0xc20375a0dcc89b08,0xc60dc97e0dc0d09,0xbf8e9c87f6d844d7,0x1933c66444c71001,0x21100073e010b803,0x500064d352fcd359,0x34db4d35974d5b1a,0x8d39720f352bdd00,0xe3d401074e1d2dd2,0x57e37f494e91a6ee,0x6a80d353a6df1030,0xd340040000128000,0x2d850134d0000,0x2d8d8d1ff58,0x1fd27cd491b8d1f7]:=by decide +kernel
theorem a11:Q 176 [0x1b903190,0x2500000000003206,0x3ac8000000940000,0xa030d6409400000,0x489ff0002500,0x2038004869a00,0x94400000b6140627,0xbb2001280000003f,0xf000581db034dc01,0xc06129a8106a031a,0x929cd3f7267db16f,0x6ca030d800128000,0x220000d3545cd5,0xf37326b38dc6826,0x9ac9a0826a773396,0xc7de4be69a6a679a,0x69a6b29ce69bb1a6,0xb269a7ce4ae69a99,0xe6ca6a839b93bf1a,0xce34d5173549d47f,0x1ace352dcdc6db8d,0x49f3df34d1c93c25,0xf664d3545f33b1a0,0x9a6b28d5967752cf,0x5c91cd50f48d3cf6,0x4d3533f1aca36658,0xd8cbb0d3c723f34d,0x3541d1acc366892b,0xe1ba3ae9df91b9b8,0xd4ff353dd3bf03b7]:=by decide +kernel
theorem a12:Q 192 [0x194af43,0xf761ba00a0000036,0xdb046ac69a8d61ba,0x91a6a50edb44d0dc,0xafd24a15d6d18630,0x2b70004400,0x1a6a5fe359c6826,0x9aca35659607f2af,0x376d8dc6ec6e371a,0xadca13509cd29fc1,0xfb6cb03b1a6cd94,0x2ba8925120f94b9b,0xa4340004a0000080,0x149000000c600000,0xd371a09a6b269a,0x97f8d651ab2cb20b,0x9479b32063ac8004,0x4df0000024920,0x135c000080000d35,0x33f1aca36658d0cb,0xb0d40f27f3525324,0xa263a503acac9400,0xa480000128000000]:=by decide +kernel
theorem a13:Q 208 [0x229b8412,0x9785100001a80004,0x4004220000020832,0xaac83b2c6ec80681,0x414aa650214892e,0xea80c341a0020002,0x5000000b400002d8,0xa030d068004a000,0x2d00000b602c0,0xec69a0612a080c92,0x3cc1f634d4bfc69a,0xc9ace34134d4c9a0,0x826a756593b8468f,0xe8bfd1a69aa2f8d6,0x4d671a09a6a653ab,0x2c9dd4b46f45ee8d,0x4b28b004dc924924,0xa6d56c69b1249235,0x30d1a6e4bf4672ef,0xc09b35c924ca494b,0x18695a92ca2f117e,0x42e78a24ca05948d,0x352ff1a6b38d04d3,0x5946ecb64572df35,0x2ca2d81352592052,0x4916bc653fd2cb22,0x7ba965a2c966724f,0x74911d249204f492]:=by decide +kernel
theorem a14:Q 224 [0x4c,0x10412528005a0000,0x440088000088514,0x55741d83390088c9,0x2480444d71aab820,0xaa0b20a041055547,0x2d82e39240410085,0x4f0a7e0b60104105,0x594b60ed92c6ed90,0xd020829545b40c5,0x8d000168000b4000,0x9820824a5000,0xb400350022004400,0x8a202382301b0437,0x4a69aa8fb6d24a00,0xa7e000b1a00b,0x40000000124aea9b,0xa08a412ca2594b93,0xa9241b4924a5f951,0xe500053f00000001,0x4064740000000000]:=by decide +kernel
theorem a15:Q 240 [0xcb0e69a0304104,0x51d5072c39a08208,0x3289faa0820ab386,0x7aa0ed96355df64a,0xfe81041418e9540a,0x5779248945102085,0x6f00855f017e018a,0xce104145281a80ab,0xe000022000884510,0x114b44b2752480fd,0x24ad10d7525a25b2,0x752b52407e924908,0xa29949249240108a,0x7601048200943b2,0xd906e26aae924925,0x1878000054f00002,0x608209294002d000,0x22022880000882,0x82aca5b076d9637,0x201a041052a8b681]:=by decide +kernel
theorem a16:Q 256 [0x1,0x114417fe0924922,0xfb8097be49810419,0x469d5050208328cf,0xaa0edb65ef3561f6,0xd900d02082865d2a,0x81d977d79c104117,0xf541581041945dd5,0x72efc9249240410,0x85d712816f0080c,0x1047fc15415c7917,0x3c15bf0419550410,0x56dc195504d34d35,0x71cd34d34dc03c0e,0x5af041cae056fd6d,0xc25af08288000044,0x2ba202200002211,0x4404516da5a70419,0x457d5055df23700c,0x159f0455d5062bba,0x54159706514f0426,0xb3eb2f250000000a,0xde0000860000058f]:=by decide +kernel
theorem a17:Q 272 [0x2613342783c13ce,0xe3561dd018208208,0x20aaa953b331ad2e,0x820ab2b2c361894,0x67f000043000,0x1a3c1041559dcb6,0xedb2d7337268740,0x820a553281b9c920,0x20867f00866f05b0,0xc6770820a294066,0xf035000088011000,0x113629224085402,0x2503ce01c6e637db,0x1ab9eb20502082a5,0x43be951028a2f3a4,0x199e32fc92492412,0x32bc10048d3593d8,0xbc10411cf541db2c,0x6b23ec989d020828,0x71d2a81d96376c98,0x7d0208298fd2a814,0x92e3adb66374a00c,0x1060306de2b01040,0x608235ea8298bd89,0xd28c3ea28a2ca5c9,0x85d307a49303a492]:=by decide +kernel
theorem a18:Q 288 [0x31b6c34,0xd361ae9adef0d35b,0x9d79f69cc35d35bb,0xf3b13020e5bae375,0xd75c66b738208209,0xadaec364105c7249,0x1040225056e1b7c,0x269a0d6d70c3068,0x34000000054f0000,0x10c02190db3c034,0x28a3b20111124022,0x39b1dafc27973c16,0xb704156511baeb63,0xae380dabc1055118,0x2d7e236410559416,0xaf64001add2dfc82,0x4756ddd75659abf2,0x594ab22af492d7a4,0x9a9d249269f8ec41,0x3538410000000011,0x4000011d08269f0,0xa200000000228b6c,0x42200004697010]:=by decide +kernel
theorem a19:Q 304 [0x4045,0x1071f92488892081,0x38fc9460940420a6,0x165846ec8248e2e,0x23aea4b451,0x6593a924e1e92422,0x694763b1d75d7407,0x44a82023aa2ff840,0x451076092011d882,0x70f0820000000002,0x75d75d3426e,0xba827b06bdee9a03,0x410413552c76410,0x7383820ab2b20b83,0x8022697760924824,0x61c8000000000000,0xd34dc69a6a74d94,0xd371ac304d351a6b,0x7fbae88330eb7f87,0x587418c160000000,0xc61a3c00418c0000]:=by decide +kernel
theorem a20:Q 320 [0xb25264b277,0x7498fd24925b6cb1,0xbb640340820a5532,0x8146dcddbc104155,0x90765ae66e4ece81,0x414aa65029dbdd9,0xd28b28b29727506d,0x248369249d7cd342,0x783371b8d0984f1b,0x1ff8d0984dd6c7cc,0x6f83603041041555,0x2cf661a43361a033,0x4d74d86e50d8e9ae,0x7f0d35d5f440386b,0xa6b17b97c219b145,0x172a5e61ae9f93a3,0xc34d73fe6313c924,0x91c9e40a28a65246,0x1f92492480baebae,0x7f9d4e82ea7466eb,0xa9d072753a6e4eb0,0xbba0b9facb2c1b43,0x37565960da75cdf2,0x75307a49397b93a5,0x26516c81c9029260,0x7496d8d6bfc9c5d0,0x20829552a6410415,0x65641db2c6ec8068,0x10414aa6502104e8]:=by decide +kernel
theorem a21:Q 336 [0x9920,0x8248002d00000220,0x466082492b40,0x2d0000022004400,0xdc6e341351bca37,0x658dc6baebae9a68,0x4dd41379775d74d0,0x18208209aa9a7b20,0x82f3e082acac82f3,0xe040927648249208,0x9e5d020832997aa0,0xa041065327541db6,0xcf2f8d376c806810,0x41463e9540c76474,0xc6ebae80e841011d,0x75d6f746a8eb33bb,0xc6ec5106e288671,0xd75bdd3c7a8ec919,0x7e4920ce408251bb,0xc282022465712490,0x8edcdd75d75c66b,0xab8209af0e0836b6,0x410725b1bb201a07,0x32814aa06e6ebaeb,0x8cd35d3c104d77f0,0x41b5b20826a58dc6,0xe4e8e81cca052a81]:=by decide +kernel
theorem a22:Q 352 [0x8,0x6c00000011000002,0x494893d7c92457f9,0x14939996372bbbd7,0x82f4e0aa6ce084e3,0xd3ac000000000ade,0x881a556,0x7cb4928088005a02,0x2000000000abe04d,0x724924a58630d2b5,0x25a192343c521492,0x8528630c60000006,0x7f0000000114b602,0xd0000000880000a0,0x321a000000001680,0x2608209294002d00,0x2200440002288,0x8104a086e94d677d,0x949280022000000c,0xde00d800000001b1,0xa68822d28b40b400,0x5a35005a05aa,0x2321a00000168000]:=by decide +kernel
theorem a23:Q 368 [0x900a0d20808917dc,0x20a0041a03041050,0xfd5053efc5e789f3,0xdf5d6372efecf9e0,0x82abe3a1782138f8,0xeb00000005d70000,0x8bab8e037b,0xf04155504060bdb8,0x20aa0bdfe0004b7f,0x3000b5b7d804115a,0x24924964ca7bfd93,0xdba07f492d7a56a4,0x902d3db800000044,0x2d38483d384e5,0x352cf826e403d3a8,0x13cb2eb6db2cc237,0x4a92db1a81d92595]:=by decide +kernel
theorem a24:Q 384 [0x10d1f7d,0x2cccf824947df4b4,0x92465f4a42a04947,0xd75209232bc5219b,0x2db664f8070607c1,0x5521c1d96d991dff,0xc1817055477052c9,0x49b280f498fd2496,0x18208289ea83b65,0x8dc80681041488e9,0x5408112cfef12807,0x62f7efc124a449ff,0xdfde492313c91f9d,0x45172125229248c3,0xf148648a3fb9b22c,0x8d591ac2e9fdd259,0x5b32cb23524983d2,0x4a2595b365924814,0x9fbdf9d2532b66cb,0x249303a0068b2ffe]:=by decide +kernel
theorem a25:Q 400 [0x4404,0x19841058444dd06f,0x82776506634178c2,0x45100000006300c,0x600000c1bc9d58e6,0xb2cee59675d7dfc6,0xb7bba95a924943a6,0xdcb7d76ef49246c3,0x71b0dda1b1386a86,0x2c6e6e73797186a0,0x36f80000000,0x69ac3d8d351a6ca9,0x63736b8269a92355,0xdb608d4b6341d925,0x95c69ab000054000,0xb40006372d11,0xba1a69bad7bf6afd,0x373b6d32a9eddd49,0x25968b2c8d74d492,0x40a4ad49353a9020,0x8210d773a6db9659,0x65c9ab2cb3a6ecb2,0xb528274947620a09,0xc208000000008820,0x41065497541]:=by decide +kernel
theorem a26:Q 416 [0x800,0x1b6d8235658d6,0x1a0764b046810000,0x15db686e952,0x371a0ec92caedb04,0x6e952d8d0765b2ab,0x606e83fd00100001,0xa1559dc21a000000,0x456d82374a9,0x6c683b24b2bb046e,0x956c683b24b2bb28,0xb2374869ba0fcd07,0x6926542340000000,0x2a30c000000000,0x23b637048dc6bbb,0x6db41bec325b1a6e,0xda0bf6d81c11ba54,0x6e34d072595db608,0xdd06e96c6bba0bf2]:=by decide +kernel
theorem a27:Q 432 [0x2,0x6b924a14ad4a3ad2,0xb52b52923f3c8e4f,0x124a19820824a500,0xb40000088011000,0x110009938f9a1d4,0x8401011441d92011,0x1124014990c02692,0x5945b23524902924,0xe1e300920ec92483,0x800000000000016,0x876068c0ec83692c,0xa1486776db2c11ba,0x54b63503924b43b0,0x376d0e86a491b91b,0xa11cd772d0ec0dc9,0x650a592371a8134d,0xc68269a36350393a,0x69b08f81371b69a6,0x804d04dd8d56ec9d]:=by decide +kernel
theorem a28:Q 448 [0xd3587b1a6a,0x34d95258d373c382,0x69a923553587b1a6,0xa34d95258d373bf8,0x269a92355db608dd,0x2ad8d40e491a6a5f,0x9ace34134d651a6e,0x5b407bbb9a945160,0x9a9240a4b6d9637,0x201a041052a9940c,0xdaad8dd12355a923,0x71cd868d373b7edb,0x4d724924a58630d2,0xb52d09f0c91d9e29,0xa4a1852851b0e34,0xd869ba1d1346a852,0xc91a6e75735d68d8,0x71a6ba6c4d1aa14b,0x249d34dce9e6bae5,0xba10d249296d56a5,0x6e5a971290676a74,0x7492535c92492861,0x86a492d0c9398a42,0x9250a469ccd84d39,0x9a73cee371ae9b8d,0xb71aebb8d19e35fd,0xcd35cfddd8d3611c,0xd371b69a68d8d56e,0xc9ddb6d91bb235cd,0xd29b55b436246ab5,0x249d68d46bf7b97e]:=by decide +kernel
theorem a29:R 464 3 (p [0x2,0x608209294002d000,0x22004400110115,0xa1d81b906d259429,0x2ceacb249678f492])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=l0 B p10u2d3 p10u2d4 467 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d3 i n:=d4 Cp10u2d4.safe ok
theorem a0:Q 0 [0x7,0xf80207b81632200e,0xf089249309666209,0x2921ce001450df0,0x28140028140a0502,0x8140048324014e36,0x74d001931126224c,0x4082893100000100,0xff007095d028,0x26130003675dce83,0x9d59d05d40aaebb9,0xd340dc9811835926,0xc1d0000002000280,0x35c4000000178f6,0x45050150452211,0x1433d47603aa0827,0xc208031800000044,0x1088440000848b20,0xc74018050200225,0x6d1d51432032440,0xc901be492013c923,0xa17ea05ba06057a8,0xa2814eec054b104f,0xc513a0ba12f021dd,0x3545017c180fe083,0x1580bf3980ae09e0,0x3f24264008411100,0x112406d1292440c9,0x24802f303a8225d9,0x31ac12eb20bd965,0xc0af415e820e549c,0x72cb2c4924fb89f4,0x949249d7401023c4,0x87100249c498492,0x20005040a0502800,0x5028000003a01088,0x8880fe2004824fa,0x524984c04814020,0x5040a00a05028a0e,0xe000000e80203788,0xce2004924c02924,0xc100040a08140a00,0xa050007400111,0x17c400927d02924,0xc048800140140145,0x7000a0001d0084,0x40a111015c410904,0x9f40a4fa4c260240,0xa010282050281450,0x702800000d00404,0xf100a111011c9249,0x9a01662052400282,0x5028a00140a0500,0x50280281f81b817a,0x2281380f8a02e280,0x7fbefb88af117d14,0x51401c1145145145]:=by decide +kernel
theorem a1:Q 16 [0x2,0x1413792c9338049,0x2492fc2496412493,0x31240a4922ee4924,0x921ce49249249249,0x24ae092782252472,0x3f241246e45e4913,0xb2490f92093e9242,0xf2ca48248a092093,0xe924924922938924,0x924923ee39e2de49,0x2496c9249259041e,0x5088840e058c880,0x1491ff260149118,0x24123ee05028140a,0x28038140a296c000,0xa05028a00a07bc4,0x1e702c1df1040084,0x49848ebcc4120900,0x9239e05028028005,0x8140a00a05141d,0xc02051c71bf146dc,0x6bc51a71467c65d1,0x18fc45187145fc51,0x7716f14516714514,0x5145645007645153,0x6057c01055c40084,0x4414f04930998804,0x9f40a48005153600,0x205141dc0028040a,0x228140a0026002,0x7f92b22914422514,0x514654147904de46,0x6206456492492480,0x1180147670074549,0x924932c0089b12,0x22c49225f8924924,0x92409f8088826e05,0x8c80001492601662,0x20244bc0a00a0502,0x8a00140a05000028,0x140a280280098021,0x17583fd48a451089,0x4516d195047e410f,0x8a19246640f78a19,0x2424293448074000,0x400000ef000a00,0x12790002a0b2c828,0xa33965e800202e50,0x8080380a4924824a,0x492494028c008fb3,0x80b89f490292493e,0xc048989f71222c49,0x220e4a3592493892,0x439c92408b808882,0x1e058c8000149260,0x1491188091070280,0x28a1be00a0502814,0x52d8000140a05140]:=by decide +kernel
theorem a2:Q 32 [0x4c00000d5ccdcd0,0x9b2902aa5228a288,0x451250d3e2654534,0x34790cbe492404f9,0x47232a42a332032,0x2b1031426be00020,0x15046014400a089a,0xb850d3e28cc10029,0x94a19fc864f24920,0x23c9248239245600,0x41a3b248467e0924,0x9960c480498a9201,0xc4fa2124938924c7,0xc92492492512492c,0xa44b20cdc432f100,0xa1110c9c0260240b,0x3102920931f00502,0x8140a00028145005,0x159028a05028140a,0x405de2064120ccc,0x88c1247126224c40,0x164c44862e003262,0xe380001f800000,0x4c09925b663200,0x201744a017384d92,0xd70656446091f907,0x8f78dfb20ba1fe06,0xec96cd0426c822bf,0x9160100aa320406,0x1e802208a4455e99,0x508de4906de49009,0xe46642dc924b2032,0x4860e5fea28234cc,0x50bdd030bbcb9e28,0x234cc459f0152c61,0x947b284709fe024d,0xe45f081c79c6be33,0x180ae1ee03f0471,0x980c157264028100,0x8010a01645256542,0x279077e49005e492,0x490b7c000402a08c,0xa0896b850b3e28,0xcc10029944ef087e,0x419f92400f924904,0x724829e4c04fb040,0x43660267058e00cb,0x8000778005000001,0x5f81232000058030,0xc964104c2492b726,0x320804927d241248,0x24924923fe482493,0xe924920924824e2a,0xf054e4b208271248,0x24824929f24918f2,0x41249f492492d924,0xca0924b248141208,0x4924a5c924124a3,0xc96444f024915ec0,0x924923ae48241249,0x1592492302492092,0x49287c4c04fe4b24,0xee0804930925e64c,0x64100924fa092663,0x201249245fc904,0x927d249241249049]:=by decide +kernel
theorem a3:Q 48 [0x1d0084404444ef10,0x24127d02924c260,0x8050081410282081,0x40a00a05028a0ee0,0x24092e20649,0x46fc30d4fbc49889,0x310059139c498893,0x1000e38000d40013,0x7c0a09880b90bd90,0x131d23d646758,0xf9ce7c83ccdc6ff3,0xa91bf96d32eb2135,0xe01504454cf40551,0x31c248708a0a2000,0x118001ef80880000,0x8845102122c80508,0xaa3204097e02812,0x889e963d790e5e48,0x36f228ca90c92292,0x25ba57a894ea08d3,0x26eecc5127d44974,0x8f8921e42998a288,0xaec38ca1388e2882,0xe79f081ccbc6be48,0x602fc8633017d990,0x21784110a1bb8000,0x9402c9120f9e3c9,0x69e44a42a484c81,0x400240f08fe00197,0x280110004770,0x19000a8de8ce2,0x22f888ae20001301,0x388a21249d781400,0x28a2302802814014,0x140a2810061a,0x649848160249f490,0x4e2492491ffc4a24,0x92da24927044f088,0xf1124e8892412292,0x49231f899092d930,0xa49287e00249437,0x84924c42f0109d20,0xf920524984816024,0x9f49029205049274,0xe49248c3e251249b,0x7a24926014041759,0x3c12052492501e2,0x2e2591095891192,0x9249177270ac948,0x92d924a24924924f,0xfcfdc1f79f3920f7,0xc93d73cf24f1d924,0x1277e4fa49db9248,0xa4fa49249d792492,0x48a49d39249270e4,0x923ee63e2de49249,0x6cd9cb6492492c83,0x9f10e5c438f10000,0x980524122024e1c0,0x14500000514b6050,0x5028028145001bf,0x808886ee05908000,0x14926014936f1012,0x6ce050051459c014,0xa05000140a05140]:=by decide +kernel
theorem a4:Q 64 [0x40084159d9c4,0xc24932c241131389,0x24924efc9249c4a1,0x71389272afeaaae2,0x5d905953d6650265,0xdea16552ef49cb21,0x71ad624924edf124,0x2e4a45b492660042,0xa3a53f5376462712,0x49960044c4824924,0xebc9249c10b89c49,0x21130039f7524a08,0xa2094514cca8a5f2,0x1cbc92480df13314,0x31440c50c9212800,0x94300a9320400a08,0x8014522654527921,0xc7c92480cf249249,0x214bd293b20924,0x9961201c49ac0221,0x384d8924e1c92494,0x4a2d928941659049,0x650a00e04c0a3380,0xa0200e4a3e4e2512,0x922da52a49280118,0x1a6ed2e808272960,0x426c264a2fb235ed,0x892762de0800a102,0xa64000804c519508,0x4128b8140140a050,0xa05028a5b000a0,0x1028140228009810,0x68f7829d9224a43,0x1051251450f4b450,0x79399079e40648a4,0x89df213020888040,0x124a48b27fc9077e,0x44a42a48143c44e2,0x2622714492092456,0x4923af892448496e,0x161388049220f09,0x2498010141c94ff5,0x8900924932c24140,0x1c4fa21249331589,0x359249249239e492,0x9129ee492890800a,0x102a840008441314,0x2da84200a4f70280,0x28140a0020502814,0xa00a01028140205]:=by decide +kernel
theorem a5:Q 80 [0x4814b4c129,0xd3420412c81e4ce8,0x946b4926475b3292,0x358d0c128cc7e104,0x2414461a0dcc800,0x4a00000168000012,0x822f678234cc13a6,0x252545194238a4a8,0xd64924a03a64925f,0x264a4fb1998c9259,0x8cc6332598e88ec2,0x372cb8373224d92,0xafa092d90258dd1b,0x98bd1b9946e62718,0xffc95f600cd46b8a,0xabc0432080623b08,0xc3e330b8cc88c1e2,0x8199088003f7009,0x3c01a80033303b63,0x72c79b991b296042,0x2a3a19204b03a372,0xffa370ad1b97dcfb,0xc91f6d81c25242d1,0x6b90d81db1a683b2,0x9744b4c7ce47fb20,0x80b6090072f5495,0x812c1124ad97bd6,0xccac9024182504af,0x382404bbe012bae1,0x40604b0ec800c604,0xa00000001ef80020,0x8cb04a4a900720d,0x8812c1224925248d,0x692d973d00765c7c,0x4846e650581db236,0x6ca535031258d894,0xbcd3d7237db16f6c,0x6adfadbad79a09ab,0x4e6acf9b8d671a68,0x2b2e09b29ab1e6e5,0x87c6b38d56704d09,0x7cc8381355537373,0x26db8d5073cf34d1,0xc8bc51f6650046c8,0x2525422008128412,0xc8d64a24949257f4,0x96c0ec48590581d8,0xdca6ca559258d56a,0x7f9a44fb6c802360,0x82525420480397a1,0x2c492894aee9246b,0x49264605044656f0,0x484140ca80c34d08,0x25000015000000]:=by decide +kernel
theorem a6:Q 96 [0x41,0x65932a0214519cb2,0x63f102405ca10900,0x72849c4a25249248,0x33fb20b2a8f01301,0x30188dee8c813001,0x1828ceeacb12800a,0x152640801411014,0x5224ca8a7f222fc9,0x24811f249249228a,0x267f4a289264460a,0x9bc88af2492043c4,0xcc9cc91032732483,0x422009c88c8181,0xc6b04a899c20040a,0x500814100814002,0x8028005000144442,0x8012090600cee,0x18c000000003,0x2d8dc0ad0ec4e371,0xb93379a99ca15902,0x6e0974b1b8d619ac,0x3ceedb25033bc4cd,0xf054cc10122a8a32,0x8471446b2492454c,0x9256e4c27d8cc164,0x920b055eb3224b26,0x54667c942a659659,0x691344fc55e9d499,0x4a1492052e9f4924,0x85404ca150479320,0x200e128132cb6596,0x447c54e9d4916d29,0x5249002264b20848,0x124824c0492cbe48,0x1490280402493e92,0x49249253e0924924,0x96c9265049241252,0x8202258ba7e42998,0x950146b8a328471,0x12093e92894374c9,0x252e4cc659603190,0x603058ccc712dc92,0x18ca592592cb2d95,0xaa03943f2c51e8d4,0x92d995d2c0ea0897,0x6416657599409077,0xa8d72cb81428281c,0xa939642e85627122,0xf892872522da493,0x3b327ad8dc6ad0ed,0x8dc6cd93296355b9,0x4282e6937e11fdb6]:=by decide +kernel
theorem a7:Q 112 [0x1000a40b373a,0xc98ee80165900a64,0xa339421200e4b8e0,0x99942a339421200e,0x4dbe4e2512922da5,0x2a4920800a102a64,0x8441314319508,0x4014dae00140a050,0x1028140a296c002,0x8b28040a05008146,0x2840a10990802a10,0xa333a88200a6cf03,0x5097e01878008142,0x211000a014410114,0xb20102ad8dcce4d,0x5e0cdae9b5d8dc6c,0xd9326ab52c81372d,0x3c61e4c9aad4b204,0xdcd8e96e6983e776,0xda250a66165250a2,0xd4e819ae49429949,0x2a58c34cab5240e,0x6bf895f1985ff103,0x2fd429940a56051,0x44125145332a2cfc,0x894f2492057c4239,0x199220646b7924d0,0xb57b53a8a148a652,0x9ae49265240a9664,0x9240e69f893f217b,0xc40c69749940b281,0x4aed608358c88358,0xb3fe4ce11a881cb,0x1e222199c89c8067,0x2125c320bbc00405,0x38d432010ae53645,0xb353296409ba5d8d,0xc0c98dc6e371a91e,0x6973e776d9268fc9,0x43932a343a481ca5,0x4965a28b25896725,0x874921d249209f49,0x20800a102a840008,0x4428a16d4210052b,0xf8005028140040a0,0x5028005008140a01,0x284005081532100,0x422145195084014a,0xee00140a05001028,0x140a001402050280,0x40a02cb20a28cec9,0x64ade20480b94232,0x850072849c4a2524,0x9211a492a90a82cb,0x2c144a339321200e,0x46b594280391ff16,0x3a7524924862840a,0x108a64200a8428a3,0x2a10802991c008ee,0x19057e002049c229,0x9002201088440211]:=by decide +kernel
theorem a8:Q 128 [0x2596516591a,0x8dc924dde9248369,0x401c041062b158cc,0x4210208435d6f73,0x70381c0e95557338,0x136dcb2b72cb9356,0x59646ed4b5924dde,0x95aa101820820aaa,0xc2c82084dee0820a,0xb2aac82965164eec,0x9377a4a00e020831,0x58ac66031bdc26ef,0x82080000d400000,0x220220104104594,0x5545641040102842,0x2990802212645314,0xccc50057a00646a0,0x43038442200440,0x2110880422943320,0xa14ca08112e85449,0x956a4a140cc9956a,0x481cbff318ccc620,0x662a14ca052a84c9,0x256a85328112e505,0x4928532814acc926,0x708d0397de498c65,0x3314ca85428140a,0x208466412b522998,0x5943038d68158a15,0x28505029599242e,0x11a524c60b318855,0xa4854c826009bee,0xacb0c24220163200,0x423a0c99988801c,0xbde00140a0014020,0x5028140040a05028,0x40a300422022272,0x5806077a328a622,0x40a05008141008,0x1400280280000280,0x234792c821224925,0x92412495e704c442,0x240a4a84204024a8,0x492535c924904927,0xd249241249049080,0xa102a64001104c4,0x54230825df000a0,0x50280050281452d8,0x50050284510037,0x3802343816322004,0x22092612ccc41201,0x2575c0028a99e050,0x281402051433c0a0,0x5000a01028140205]:=by decide +kernel
theorem a9:Q 144 [0x8f1e1,0x4f0e104880001a8,0x22110000880082,0x822aa2ca296c105,0x634002d000002050,0x2812554e4e8b6819,0x824ad08200002d00,0x2200088002200041,0x4115515dfc52d82,0x840050840050826,0x28a1080280a28000,0xa00a28140040a000,0x40a00a1075d5dd04,0x105571f94b60a08a,0x4114822a64edf924,0xa3bbc041062b258c,0xc05045208e414532,0x77649d3d24836a00,0xe02083158e2f0b70,0x135dbdd9c0003af8,0x4104125525c3,0xc10492d820c75708,0x274f082000035000,0x4422022110004400,0x4104115516514b60,0x820298a880401c25,0x32ca5596ce3e9d4,0x1b4924924ae85d1d,0xcfd448a845492050,0x28cd7249248152c3,0x2cc95a92071ce48e,0x2f1030670bed250b,0x2814ac2aa8541139,0xbc5045292a235c51,0x6c925cbc944b879,0x309c6633192638c9,0x25664c703a8225da,0xe41639ac8120ef50,0x6c1c0a074281ca93,0x906f42b42b1389c4,0xb839292490c02200,0x80092e7278095311,0x6028a00a0020500,0xa00205000a28028,0x71f00471710400c9,0x4124b87c26620900,0x92e0e00a05001028,0xa83028a001402280,0x514020515bfc411,0xbddd041055955641]:=by decide +kernel
theorem a10:Q 160 [0x800a10800084,0x41314410057a0500,0x5005005140140028,0x400080402051554,0xa2c8dc924a3dbc07,0x3158cc960210432,0xd84141824a3d7c0,0x41062b258cc04628,0x40a108250a2147a7,0x5142100506d16d81,0xa801ddc0040a8a0c,0x220000a200451008,0x151562c68000005a,0x205028125,0x54e8e8b6819824ad,0x82000b40b400880,0x220220004104115,0x515cfc52d820edb6,0xd69a6baddbf64f4e,0x8140aaaa053281c1,0x180d02234d34d767,0xc8140a0555539ba2,0xda06475800000075,0xf00820824bcf92a9,0x2e5e496c104419d5,0xf3a0820aaaca5b04,0x6411432b42411500,0xc064928ac041062b,0x258cc052c9656a8b,0x2c8d46e49274f492,0x41b5007010418ac5,0x616e0230410421a6,0x9af1e8140a055554,0xa8b6811865684822,0xa0180c9251580820,0xc564b0b70136dcb5,0xaadcb2e4d596591b,0xb52d6493c3a4a101,0x820820aaac25b041,0x86c568410400006a,0x1100044000820,0x822bcb8aa8a5b041]:=by decide +kernel
theorem a11:Q 176 [0x1,0xa17c42b800000220,0x84f000041041265,0x412463c95410611,0xc3ac000000000104,0x10499491d7041255,0x41da0fe0dc682f1,0x86006a3500003503,0x5000d41071827041,0x965555041503f205,0xe03c0006a0220000,0xfbe00209300e08,0x24ca48c392a820a8,0xffefee00035000d4,0x41041041265,0x245fc9541063f7c4,0xfce10410006a03ef,0x8000440088088208,0x208afae28b38aa82,0xa5a2c9dc9401c04,0x1063e7c563301068,0x23e788200422092,0x668090093e800514,0x145077000028040,0x8a051686137bba,0x820ab2be3b20a59,0x4593bb24dde920da,0x5007010418ac7bf8,0xcc043e38023df882,0x42209261331048,0x49f40028a830010,0x28a0ee0000500814,0x5001140a29214830,0x1081d0000010050,0x8104156,0x513feff0524b4cb2,0xcb249249401c0410,0x62b04de77fc04428,0x40822a1092288492,0x8542104880111a87,0xb700000221108845,0x100628402a840a82,0x48a21451040141b0,0xf5e0020501100,0xa88040008040205]:=by decide +kernel
theorem a12:Q 192 [0x92f92700,0x491f119100325249,0x2612282e024524a1,0xc5000a2c13800814,0x5917005000a01005,0x8a01028b21eee7,0x73a1b75d09bb1fe9,0xd372d93ff9a03041,0x4104135527f6410,0x420a3df48382082a,0xcac83826b3413180,0x4c04c271ff1ee9d5,0x9fdc104104104105,0x555d949dd9103b1c,0xe0820ab2907aa0a5,0x92ca37e2cb24e3c9,0xd4925007010418ac,0x2078ac043a822865,0x1be10510c138f28a,0xc041062b258cc054,0x71b8c00000046b80,0x824c77820932923,0xfe4aa083239c28a3,0x7c20808d7000d400,0x8808800220004104,0x11551633c52d8208,0x8a44bc9a0fe04350,0x86a108c70945fc90,0x2082011281c70a8,0x420840f882447c3,0x7c1bbf7badee0820,0x820832ca3de37eaa,0xa082822904504144,0x142fec92492522de,0x208325836f1580c,0x57c53e513f967e75,0x944bc47acb2d0cf0,0x8fa0bd40ba7ff483,0x69377c4380c10410,0x479c6bd554104208,0x2990592521fe0208,0x32583bf1580881f1,0x93f38414c105a03d,0x251580820c960d3c,0x56030ef0208286fc,0xa19d2433fba49280,0xc041064b067e2b01]:=by decide +kernel
theorem a13:Q 208 [0x1245208a4,0x269c0d1ee9499f80,0x820c564b1980bb9d,0x773a1b75d75d75e7,0x538cd018209b31e0,0x826aac3641063ac3,0xac00000022000002,0x82092a9329256e4,0xccb8209a69208649,0xb31fa278dc09b292,0x2b059249389c492a,0x82c924564c779248,0x22bc4e274a48389c,0x2b241c2b15cc3bae,0xbb79aed2d075d4eb,0xb2df0be69a8369d3,0x65fc104104d54104,0xabd90417422e881d,0x41b084103aebb0ae,0xece0820820826aa6,0xca54ec82080ede11,0xaeb52ee082aca0b2,0xbaebb03b2de1d61,0xd000000004b3801d,0x7c000104104572bf,0x2ca53ec8209a6e35,0x3a6a3611d3a9dc03,0xc0e072a51ece0702,0x4ab820ab2b20821,0xd1020848e8753ac1,0x4104104d54d9626,0xc820a08a090454c9,0x494f80820c564b19,0x80c93f93775d004a,0x3c1f8325e082aca2,0x30420ebaec1b820c,0x9382aca23076c6ec,0x1bd27e6ec837b20d,0xe46eda0bf201a054,0x8f820a5508d03822,0x61ae8349b9bb6c8,0x46814c820a554a81]:=by decide +kernel
theorem a14:Q 224 [0x33a1bd,0x953bec837b537d33,0xecb2c6e54be80681,0x414aa6502e8cd45,0x144eba6c9f9aec41,0xb8a189661ba57912,0xf242180c10410555,0x4bbd904177274dc9,0xd7427623c104d018,0x208209aa973b2082,0x6f349f48eb98035c,0xca3f4039aae610cd,0x8a28b952f32c3728,0x6c04da37e68be443,0xc80c19c901944f01,0x9cc7428836104000,0x44000000820,0x822aa280c511820a,0x106a070410559590,0x42082990592527fe,0x20831592c660328,0x5c20a83c20910000,0x3500044220044000,0x41041155165159,0x41921b26e904950,0xfc13ce082010a894,0x3201750942e0cef8,0x20ab2b20edb3bb2a,0xfcb24b1b900d4eb,0xa041052a9940d03c,0x827fe08204045255,0x27de4927be490190,0x4f3cef8824eb814d,0x70499f88ccc44e5d,0xe4abc11890700ce7,0xce38021fc0040b37,0xf36e000050080011,0x18040b244ea2ebb3,0x5f34eeba684dd0e8,0xd43a351022026967,0xeee8208208209aa,0x9b296fb2082ea442,0x4e890270dee82082,0x8209aa9b296bb20,0x838379d0de59641b,0xcecd7bab2c9d3727,0x63fd433a41b5c80c,0x104105554b3d9041]:=by decide +kernel
theorem a15:Q 240 [0x6044bb5c82d5d,0xeb20483bd52e0503,0x8140e549deacb42b,0x1389f713e9292491,0x30210415ae041020,0x6800002800000000,0x802800802c913,0xa8baed73d6fe74d0,0x9874421d16881101,0x316d67baeba08208,0x20826aa6ca6bec82,0xba91093a2474275,0x8eebae8208208209,0xaa9b29abb2083837,0x9d0de59641bced73,0xbab2c83793a6e5b0,0x6aafd20da0da0dae,0x406082082aaa69ec,0x820a48a41215be02,0xd924a56bc041062b,0x258cc042158e6820,0x83299baa08292594,0x5b2abfcb24924925,0x6c01c04106197c56,0x301acf09208d63e,0x557e921b24940602,0x8325864f1580ec8,0x26b3596c1ace95d6,0xa1f0984d238e6b2c,0x130984f3b28e928b,0xf49020820820aaac,0xb298bb2680e80000,0x181c0e574a496f,0x3818ec41b082091,0x22000,0x4104114062aa2b20,0x820566880062b9c8,0x8210e2243069b2ff,0x39d01a0136adc875,0x5e00608622dc0040,0xa1edc00c6a086010,0x18001154e0102e76,0x9bd3a33753a3375d,0x4e9b93a9d76a7cd5,0xaa5d3b15e6d27820,0x8208209aa983b208,0x2b2d4ceb219bab2c,0xb06d3b51e6ea874e,0xa8a7497348e08208,0x2aaa5fec820aca65,0x91b9289f492528fe,0x20831582394ff01]:=by decide +kernel
theorem a16:Q 256 [0x492996595b7a49,0x3f3a52dde0208315,0x86ef1580ad25b780,0x8800016808800000,0x1f7c020936ce08,0x24aa4dab926de082,0x2d7c044402c84012,0x502924cc40a4dab8,0x809028a0515f5c00,0x28000140a0516500,0x5102082111a69b1c,0xf9028140aaaab274,0x5b409b6e56e56e56,0xe5c9ab2cb271ed4b,0x59251be9286d3c10,0x410555616410548e,0x30000110000046b8,0x4126d1c1049549b,0x1f24b6082b2c0001,0xb000000088101809,0x2acb3f80c2dc070c,0x80c04956,0x58bc2dc0603b1a68,0x8b52c4168005a000,0x1b000d40d40b4020,0xc25b04155586c3c1,0x66092b42080000b,0x4008800220000104,0x1045545b2f14b608,0x2100115084000542,0x9967ea18a10802a,0xcdc0a2bcb8140028,0x8145940a05028b,0x65e0500020500814,0x5575b27151161151,0x461945b1fb1786c3,0xc5845b071451633c,0x5145aff145145145,0xaf7011a0820ab2aa,0xc8292ca6592d92b5,0x249280380820c562,0xb1980811440200e1,0x2819659635d49249,0x25742a249250a066,0xb9249240a9664924,0xeaef90c323e7c89,0xdf0a481850295855]:=by decide +kernel
theorem a17:Q 272 [0x41a9b240a,0xa045db8044a1500e,0xd8dd4bd7ae69bb6b,0xcf5b417e40340aba,0xf0414aa5502e3d79,0xe0000000824dd382,0x82093292a820de3,0xddf8176e25d788c8,0x21374e493091490,0x49220e2814014582,0x7000a2d0c01452d8,0x281450050207,0xf5cf820ab2a17aa0,0xdb7a8b24a05c060d,0xcb82aa13aa08c05b,0x7a8b280f541b8f05,0x59507c1098b97971,0xe25249059249248a,0x898492b124c03804,0x906124db39209245,0x621209208048a6e3,0x71b69a8de41aad37,0x6355bb2c9dc03c0e,0xb87c09aae11e0548,0xd40438ae1e28202a,0x5245154505516295,0xc4924958564c0490,0x7192492c06498c06,0x305c55181041955,0x39f541494cb2495a,0x9401c041062b0e5e,0x2b01032400c32515,0x80820c961c7c5602,0xb0c0000000044080,0xc049565bfc0616e0,0x2100055084000542,0x996fea18a10802b,0xd028a05000a00205,0x140a050281402280,0x1028040a2aa067e,0xf041055b5f37f541]:=by decide +kernel
theorem a18:Q 288 [0x2469b11e080,0xc105548f541d89fb,0x2c47d86431a32550,0xd02082921d2a819,0x87f86f2001c830be,0x21aa9088124a4b12,0xd309e60fc92443c9,0x305e4981ea440c5c,0xc84c810400810c07,0x10fe002000880,0x5ff80229cc46,0x8482435815408042,0xa250c8045fb8000c,0x820832a37aa0b8f,0x20820ca8cea8202,0x40618250180820c9,0x622fc56029257efa,0xf3f2492b52803808,0x20c0622bc5602227,0x2262524927284924,0x924931de0920c249,0xb472413856212092,0x8048bb285f4af9e,0xfbc10550513d5040,0x4342be0410559511,0xd50745af9c000008,0x800084f002200440,0x44004104125526f7,0xc994943f041d8d84,0x75806082aa8782a8,0x37ae680041f9a0de,0x3820ab2aa080e383,0x734106efc1565541]:=by decide +kernel
theorem a19:Q 304 [0x2608300140e80000,0xa0000000808800,0x15e168ae4220824,0x475d6c841aa0836a,0x11168d51018d4028,0x8b400430011a8006,0xa004005081500010,0x882628a10802bd02,0x8005028008140145,0xa28040008a010,0x2811440200e12819,0x652ac91aea492492,0x5742a422a4a14902,0x81466b9249240a96,0x1961a92481c73927,0x324b0a48150a052b,0xaa94c00021005a0,0x44000000463c062,0xa0831592c4e780ac,0x820832a6faa0c58,0x9e00000004200041,0x410412652535c95,0x41066438588e1041,0x6a00000088000,0x88208208b28a99e,0x2aa08284c8705504,0x19531d5049809810,0x2fbe40863f8c770,0x600022dc002800,0x2202200000c6f000,0x4021806c8b23565,0x8cf15f87e0820aa9,0x6ea8292595b32cb2,0xc5f4928a74a61bc0,0x41062b12be2b014a,0x29b2c9256a500701,0x418ac4a78ac052c,0xa6cb24944fa56a98,0x5f010418acc578ac,0x64914e6fdef5e1b,0x394a2524912f2001,0x8208042a125c2a01]:=by decide +kernel
theorem a20:Q 320 [0x128087166,0x3c504044a48aa28a,0x280a54924915ac2b,0x24907192492c0649,0x8c060305c5558a10,0x2842094288514412,0xda2000253c0040a,0x8c6c0000a0100028,0x8040a8abb1aeba01,0xcc01680000000303,0xb2ff0381255d2e11,0xa430000440000088,0x1018a820c564b,0x4701351ae9aed2d,0x1ba968d5a3aedebc,0x9f9b807b2df03815,0x55c23c0a069a69ba,0x3aec9be11e670381,0x555d2e0438c10416,0xa83288c1752bcf40,0x3072bc1541118200,0x1182c82a83282965,0x96f9322039413282,0x2232866508cb2ff2,0x86f1e4bd05aa4124,0x8254089415008038,0x4a96cb29416a2cae,0xfe49d3ab27d24924,0x92a4800014002800,0x1411012880000176,0xe0001100000008e8,0x544932928503b2df,0x2493292054b0cb95,0xf9330a5b32bc32eb,0xe491f881994f0e4b,0xa4ca05940a561541,0x72657b20c5092492,0x49249ba72490493e,0x804c140449229201,0x2092012287402110,0x88444ca710024127,0xd27d27d261304028,0x40a08040a082050,0x28140a2d0c0a0516,0x45c0a00006b93e8a,0x22c392e2c22a3efb,0x8c38c22c228a2d0c,0x51723c5145145145]:=by decide +kernel
theorem a21:Q 336 [0x121,0x5a24450298a00a25,0x4594aa2c91a69a0a,0x4924a54814924aed,0x47c69ab2cb4ff03b,0x4df2374bd65903a5,0xd1f94de79cb2d950,0x5c4f698f34d0745d,0x25a1e8140a5741d5,0x8408089484cc703,0x249a4f0412080c92,0x81054891140a6280,0x289c22ca55325130,0x5249249508560910,0x402028224e106000,0x4508482,0x1c10408902bcb47d,0x298a991aea492496,0x7fa5010e2d178a08,0x891458a289638924,0x922b58564c924924,0xc6498e39ee940438,0xb43e28202a5c6524,0x5514512571249245,0x6b0ac9241c64924b,0x1c41920305c554a,0x21c5a0f1410559f,0xe48a2a8a2892b892,0x492b0ac927dc73de,0x492630592630550f,0x32b50d8890d5b144,0xa5e4d5145106f9ce,0xf34066e6fdf7ad2f,0xe6c3643214407118,0x8c19f32499cf249a,0xa0a0114514198f27,0x97784c9259204408,0x193bbe491d373ae,0xb753a6ba69a9d69d,0x56a74d96f3737c10,0x4104dccf35589b20,0x831d63000000012c,0xe0008800820824aa,0x4ca4b2f939ae0826,0x9a4821926e67e89e,0x1813652452492713,0x89c092a922b24927,0xacd72be49208af1,0x2f3f89d2920e270a,0xc907038515ab1400,0xa845220a55e1304,0x920127321a6e351a,0xd35646ab51aee01,0xe0703b31cd573381]:=by decide +kernel
theorem a22:Q 352 [0x6,0xa3723672963724eb,0xb807b4df0381355c,0xce04dd68ce800000,0x35524060824e978,0x2092c820edb3eb43,0xb6cbe34d5965a1d8,0x9374a9650ac81376,0xc7a58ddb0e682eed,0xb280d00001100040,0xad274092aa01a11a,0x524522728145120,0x8a401cbd432d1344,0xa492402800002a08,0x2011286771afe01d,0xb6c11ab634d46bad,0x240340a05555337a,0xd7740a506bfc5aef,0x1410112922a8a2c6,0x280a549249423266,0x5c980920c9249603,0x24c7180c14dc6e36,0xd34d1b64ee01e076,0xafe04d5733814481,0x5e5ace9407250122,0xb996b7c51652a991,0xa0a492492bb6c0ed,0xacfb138dd2ad96af,0xe48dca9a0e076db2,0xa940438b57e28202,0xa5245154514495c4,0x924958564920e324,0x92580c93180c5715,0x52272d37430914ca,0x24573215c085997,0xb96ab9a0a410012a,0x891445140a038229,0xcb2951b91a0a492,0x492a4a4101128483,0x225a9f14494b0400,0x41410c56040010e0,0x610c9009d2f0482,0x40248ac00000a82c,0x10c00890d5]:=by decide +kernel
theorem a23:Q 368 [0xd0a89,0x429250a066b9248a,0x29252c33256a481c,0x73924ebc40cdcf49,0x30a052ab75d0410,0x1450828a28420800,0x4cc000000001144,0xb1496532094e9a,0x9942109942104673,0xd3a924960437a5c1,0xbc1b4eac73596741,0xdea0dcb2e0503814,0xe55ddbfc8679685,0x239dd80f8d9c7752,0x492242906002103a,0x2200026fc014,0xe8042202226,0xe78800049f47a493,0x982014020100814,0x1040a05000a05166,0xdc00000eba9635d8,0xec09dfbbaec34d86,0x80c104104d541059,0xfd904186ee3820aa,0xcac83b8e2418040,0x461d1b7e00007a00,0x350000404400003,0x71a0000016800607,0xf6b7e049573381,0x469a000004400060,0x76a7e0700c957338,0x1581a02200005a00,0x102b6dd024aa,0xa54ca052452254c1,0x29ce50c482290072,0xf505965b5e69a682,0x4a492492469a69b8,0xdb4d341a6da6a776,0x593bb67f03b69f02,0x6ab99c09bb636d34,0xd1b1aadcb3bb65f0,0x3b51f026ab99c09b,0x8dd8d56e356cee01,0xed67c0e04d573381]:=by decide +kernel
theorem a24:Q 384 [0x6827334e67,0x3e1f36d74dc6e34d,0x4e609b29bc9cf26,0x69cf3b8dc6ba09bb,0x1f8136dc09aaba33,0x3761f5a6dba136dc,0x2734da377763983c,0x3e33b61b61b79c99,0xce10dc36c368cf85,0xf83ed86dc1fe79a2,0xf19c30ba3350101c,0x1ab6201c50c6ec0,0x54b106e28a02eec7,0xc74d514067306608,0x315982f20ce0ce4d,0xf03effa8a140a29,0x156a535c92054a95,0xa94c8156a4940673,0x303e4a278814aa50,0xc362b42082000035,0x22000880022000,0x41041177dc554564,0x1040d42e682082aa,0xb2b2080845b79c10,0x4156564109045041,0x4c02c929bbf01041,0x8ac96330149656a9,0x9648dc92a0f49280,0x380820c562b1980a,0x4162b29909942100,0x70514ca10b20dd03,0xa252492260506000,0x506f78004ff80080,0x6a00000a00006c0,0xe5a1defcb2d303b6,0x3429b29523502944,0x6ab54fb932004208,0x8800492016894922,0x64924f7ee3a9a88,0x8470441b80583582,0x8d60d51af1251289,0x9e72613249203240,0x71902894c5048039,0x4a96532cb20dcefa,0x752492de741402a8,0x377d400a48881011,0x4250764904444900]:=by decide +kernel
theorem a25:Q 400 [0x69b4b5964333,0x50cf2cb6a5e41b35,0x649543ab78bc106d,0x64105554104dc6e3,0x6d34d08dd964ee01,0xe07737e04d573381,0x36dcadcb5ab2e4d5,0x96593bb2c920da4a,0x1e27041041555859,0x41d0a90a2928524,0xc335c9249296196,0x1a92481c7385f724,0xe6419c29205430be,0xd0295855d0a89266,0x149428cd72493292,0x54b3249207733cc,0x57929fe20672fa4c,0xa05940a552c9656a,0x8b2c8d46e492a774,0x9241b5007010418a,0xc56330136dcb5aad,0xcb2e4d596591bb52,0xd64972ba4a101820,0x820aaac2c8209b8d,0x34d46f38d3564eea,0x5ace3ced37ee4fc0,0xe0702aab99c0ab72,0xb72e4d5965938f6a,0x5ac92a674943c8e0,0x82082aab0b2083a1,0xe4fe475142a14524,0x81866b9249252c32,0xcc95a92071ce17dc,0x9297e2060ce17da4,0xa185029585575dce,0xba9de73aee34d4ee,0xb565b13dd74d0182,0x8208209aab47b20,0x82e86f2cb2c866ea,0xcb2c1b4e9b93ab11,0xd20da0da5c80c104,0x105555a1d9041d6d,0xbd5fadd6da03d6a3,0x565b4b69a43db2ea,0x1d0a474291c73b78,0x7cd019bc7ea1c438,0x40691d0e39db87fb,0x5279a8d492e074ad,0xeafb51e518518619,0x65643e37861e2f46,0x1b787c0786faeb48,0xe4344868a28a3bfe,0x8a3a1b656a150a3c,0x4ea150a20350a051,0x9ae49249430c3524,0x968649cc40c8524a,0x14862840a108a842,0x50a2145215084122,0x30bc0d46a28fc000,0x2211088442211440]:=by decide +kernel
theorem a26:R 416 10 (p [0x130495a1,0x400005a00440011,0x11011000208208a,0xa8bd2e296c104408,0x210475dc8775d041,0x410413553656e76,0x41066882483610b4,0x43088000d40002,0x2000418590411551,0x650410800a109100,0x2110a288200a358,0x5005001028028a,0x14500802804500,0x817021bd2ed4371b,0xc1b4eac73596741d,0xea0d838140e85039,0x574c7b6bd06c679d,0xfa15ce8523a17763,0xfe36addd4924b58d,0x86d119a30bed1851,0x84c7d1e33cef87a1,0xe146131eb8efa90e,0xabcc68a28a28a231,0x4205080522142105,0x339d4054310406a0,0x1028c6f02a9c0051,0x8442200040a022,0x6e75d71e76d35d75,0xd36d35d79d56ec9d,0x36a7cde3f041379f,0xc104d5586c8209a6,0xa0de596433350cf2,0xcb20d9ba97906cd5,0x92552ead01820dac,0x820aaa8209b9d71e,0x76d35d75d79d56ec,0xb3a6d479bc6e0826,0xf3b8209aab0d9041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=l0 B p10u2d2 p10u2d3 426 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d2 i n:=d4 Cp10u2d3.safe ok
theorem a0:Q 0 [0x237,0xf188140a05028145,0x118140a100142054,0xca2c801115361451,0x950841145ee00140,0xa05005028140a001,0x40a05028140a6ee6,0xde4824506ce4835f,0x2690c9209040a8b2,0x9d28b08b65162324,0x22c145937924934d,0x237e4b24d24d2482,0x4d3481b93493492c,0x8ac934d223269269,0x241141269a4d5c96,0x49a49249949049a4,0x96490495522b14a1,0x269f11a3c11a6628,0xa961ed230a67b33,0xf4ca2cc298a4b48c,0x450532ca607e8b2,0x9d3146508e280a65,0xa2d168b1b74ca2c4,0x7d170145c0e330b7,0x2496030471980c56,0x6b012219b8161978,0x11c64400c9517254,0xf50cc11880195345,0xc45d28b327458d7c,0x651622e8b00a2e06,0x1905b3d96c0129ee,0x500864f6c83d8a4b,0x2814022820f67b3,0x1f0230c8042b2024,0x431705b8c81674c4,0xc95170485321e2,0xc400d20c29a2e22c,0x85e320585345887a,0x2c028b6586416c1e,0xc0a0094020f61902,0x81614ca661e010aa,0x47125ac5284c460f,0x46998a17fa2f745,0xd28a70a67b2ef48c,0x64f6cc15228b5146,0x508d111c50a6292d,0x1691633e994587fa,0x2e14d1611f1985b9,0x254e54e08e330a70,0xa65ce096f826b94b,0x5cb3cb1cafcadcab,0xca9ca7ca5d928f28,0x727f059607f53277,0x9656582536412982,0xcb549bd9753d6f29,0xb2cb9d94d9649e47,0xe41e32ecb1670f70,0xbfa9d4cb753a994c,0xa6c924ce482412f9,0x2282572690c92090,0x40a4a2d1609a5165,0x345b204648241459,0x27934d24d348c792,0xc934934920934d20,0x4e4b24d24924ca48,0x24b22b24d2292c9a,0x49149045049a4525,0x93492c92092aa4b1,0x2c106b290cc1010,0x2a24708928b82323,0x5820288fe52291ba,0x6696652292d53251,0x6540d20934d24d29,0x926926024d31994d,0x25b924b4cb0194c6,0x60315248bc902920,0x89c9a410f9228449,0x4820526945a2c22,0xc85c1ec915165324,0x120a2c83c9a49269,0xa5764d3487392483,0x4824d24d24d248a4,0x8b49039249329209,0x34934922934934d2,0x3fe4824aa3ee3df4,0x8a3cf48ef8ebd223,0x1cf6691471c5a46f,0xc6dc6bcf74b234e2,0x3a4f748cf8cbd231,0xf4d21de2be1bf4d2,0xa3a407e96692d8c3,0x96e9a69a6911d2cd,0x203ecd34922fe482,0x40bb9348649a40a4,0x8a05bc9040a4a2d1,0x6116c81193483d93,0x4a2ca64828b16724,0x9269a457c9649a69,0x241269a403c9649a,0x49a49a49a4914994,0x9049a6911934b2c9,0x22d223245659241a,0x41255a5524114126,0x914962ae29f48b48,0xa389fd2231376691,0x2f12704596911f11,0x73d887b27b11d220,0xf4821fe1ef4d3487,0x787386fd2cd20d20,0x2e0fe00f4b3496e9,0xa6996906911d2cd2,0xd21ae4867934814,0x90292031c9a43248,0x241029348449a516,0x8b08b6408c904828,0xb0bf245269269a42,0xdc96696490450495,0x69549a4926925926,0x9a49049a49649a49,0x249949049a496490,0x495490af27102920,0x5240539348649048,0x4f8151612e8b2993,0x4a2d16116c811920,0x9a51611e48a4d24d,0x348439348a4b2692,0x69249a49669649a6,0x907f249a452592c9,0x3492493493493492,0xc93493483b837833,0x822cb48a0bf482b8,0x27d208f48b030606,0x7f481bc0e067b65,0x9ee93dd32d20d203,0xe0d205e0834ab481,0x3d3480fd2a3a405c,0x3c01e9a69a69a69]:=by decide +kernel
theorem a1:Q 16 [0x1a1512855aa14,0x94d724a156a494c8,0x36ad4ad4a23ff28d,0xf399222fc50c2880,0xc104105555155164,0x10424381422223f8,0x14222000524564c0,0x293e9331100a0502,0x8140a2a2b8140a05,0x28140a2a0c0a,0x50082082aab2caa,0xab4b208243477179,0x46f15117915115e2,0x28acd78c6c5c4514,0x5145145145457145,0x418a0820832caaaa,0xa36410423380222f,0x81422208092613ec,0xc49988240028a8ae,0x5028028140000a0,0x1041055565955569,0x64105638c106b89d,0xfcc4338b30404f60,0x894ddd4d446508e0,0x80a2d782814f689f,0x51aa288f191591a,0xa33b828d5143f808,0xa08d5143725123ee,0x992455c980920ef1,0x998c92580cc63301,0x8aa17d2b187b48c2,0xd9ecb69945982a16,0x2282a5c6558e30f,0xfe23b78234cc5015,0x29b7a8a328471405,0x167933a22f1ef4c8,0xbf8a7867c042bc1b,0xe330b72496030471,0x980c564028a02205,0x88001029300b0a6,0x64220006163930,0x9a6324d248049a40,0xb29a509c0a288e33,0x4b20594804506534,0xa0f8140a00140205,0x28040a4a0b8c452,0x5028a81e1115902,0xd280e05008a08445,0x941ff814510ebc0b,0x19100211049a7930,0x96608c4009257e00,0x1451e7028140a010,0x28a0be0502800500,0x8140a0102c800445,0x284400084498001,0x614c321100030adc,0x98052692698c9349,0x2012690281400280,0x40a2b20514960502,0x8045040a292c0a05,0x815227ee7de911,0x4a1422288d328b20,0x54284453e7408a08,0xc508111422990802,0xa10a19ba8632a108,0x28abc12f8d40ef8,0x640a3800805708a2,0xc84512d844221146,0x500a208442201089,0xef9ebc279f0a2238,0x5946144f1e10753b,0xf3b744ebd111c2ca,0x30a20c329af9a398,0xbb3088d185104c1c,0xa9c89c75f5645dc4,0xfc31d10429c13d11,0x1a2ca20a2ac80008,0x8445cd8001a41029,0x30005b0881614c00,0xc29f26134ca40a4,0xd24d248049a40a05,0x281453a7000a010,0x28140a05028b2804,0xa8a69114a140a91,0x2a1402282314205,0x8445cd840150a32,0x85146542100514b8,0x87c3204dc00402,0x3844220044021108,0x8042320002205088,0x1450081498006422,0x1614c030a3c984,0xd319269240a4d229,0xcf8049a40a05000a,0x5149605008140a0,0x5144605159008140,0x22820514968e5c0a,0x29028140a0514461,0x1159008a08445542,0x102840a99028a010,0x8851465421420145,0xe00140a05001028,0x140a001402051446,0x5008145561ee000,0x2205a4461100222a,0x6c98006422000617,0xf8161c793091c78c,0x9224e4804909f029,0x348a4b0281400280,0x40a0514e1c0a0508,0xa2c8040a05028a4b]:=by decide +kernel
theorem a2:Q 32 [0x13201504,0x4010011240451292,0x4902d38041042a15,0x1286402167c04445,0x97100b21000a4930,0x9988166220140028,0x140a051400050280,0xa0502820820aaa,0xcb2d216f4edb820e,0x854494294b724928,0x55a94c92b55a948a,0x19cc57789285428a,0xc7820820aaaa2ca3,0x2820ef5428548a15,0x5b0bed0aa142a466,0xb9242ab50a929924,0x929248adf1285249,0x1587041041555465,0x459041180a11004e,0x44037b2104a8a080,0x5028140a05150605,0x280280280050000,0x41041a55fd556596,0x9641041a008aee20,0x162b788092669857,0x3104800500502814,0x5000028141041055,0x5659696659410405,0x31ca153151000283,0x3d96594df28fec9b,0xe906d250180c0555,0x625bc9616e03a1f5,0x6a1908b4348a845,0x41a466b924ad4929,0x92a7a4ad4a4e6489,0xaf14292491567041,0x41555465459041d,0xaafaaba891508ad,0xb56a845494d724a1,0x455a925320dab52b,0x528a4fca87ce6489,0x9f1430bed4292203,0x41041555452bd12,0xd820ae54112a7c4a,0x8f1404a883711ae2,0x24d689254fc944a6,0x3933193198c92020,0x820aaa9ed29c104f,0x65b0410a6e050881,0x629788a4e2000524,0xd60527d261331100,0xa05140a05028a97e,0x50281454ef02814,0xa2a0c0a00000208,0x20aaaaaacb2d25b0,0x41d547c551716150,0xf16115114d78c38c,0x3ace2c228aa0e28a,0x2a7f8a28a28a28a0,0x82082aab2ca4b2d8,0x208c022009c88064,0xf7809514c44028a9,0xde00a28028028a00,0x280280010410694,0xe7555a525e92d820,0x84df0018e26b8899,0xe2080927d989298f,0x9988240a2a5f814,0x140a00a2a0c0a05,0x140140041041555a,0x523e59692d820e29,0x6e28a2a295e2a228,0xa2828cb4d4cf694e,0x89ed19d8a88a0d4d,0x27e9a525e9a6948f,0xa450696992fd62b2,0x4b145145049628a2,0xcac8a08aa92d5022,0x531c11880032cb64,0x87351df233a49406,0x30155592c563301]:=by decide +kernel
theorem a3:Q 48 [0x3a33f5,0x68670548c1526bc,0x15230c6ec50662c5,0x10ce3aeb6fa0d9aa,0x3b067067189e4577,0x899f398339086f3e,0x82082aab2ca28ec,0x820bcbbc786c661b,0x78777fe436337777,0x6f1986f972fe436e,0xe336f76bf68fe59,0xdd95d87d73f95b77,0x6701820820aaa89f,0xb20820d004e62228,0x80926680527d0480,0x5005028005028ae,0xbe0000502820820a,0xaacb2d2230410417,0x57f5353c74f15d1d,0x230549af0548c73f,0x7378a272f888b137,0xfc75b67a6b74d0f1,0x9be48c2f24924727,0x71f0410415559651,0x3764105d71774c70,0x548c15230548c75c,0x3e0aa20d8cdc1e26,0xff833163aea35475,0x99e48c0f24920ce0,0x20820820aaacb289,0x7b2082e8cc18dd74,0x906325d6f725d64b,0xa4fa4e24b7793893,0xe8a492492492493e,0x92c8e49249249248,0x20b2db9c10555659,0x447d90417696e920,0x975b7c915d6d725b,0x3c9749249f7d2492,0x4924924527df5b1c,0x95ff2492531c9249,0x15926b153648a4fa,0x492082082aab2ca0,0x8222ec8209a69209,0x35aff35be14d6afc,0x6924924922fb8924,0x9257dc9c293ee270,0xac9171389c293e82,0x820aaacb2887b20,0x820828669a9da7da,0x5e089a3e26878a62,0x2a0d630558cc4541,0xac49249448bec271,0x92638af7c931924c,0x4104f6cfe082aab2,0xca7b11820ba33063,0x75d2412eb3b92cde,0x4bacce48a4fa4fa4,0xe248ac9c49149249,0x249c49c452492577,0xc924924924904104,0x1041555965107641,0x432f81422232b88,0x58c9e2014964726,0x13310293e8240a05,0x28a00140a2b1f80,0xa0502820820aaa,0xcb2d21deaaa082c6,0xec5e2b13b0f8ac2e,0x2b078ac0ebff8afb,0xe2bde2af38abbe28,0xa28abae28a28a831,0x454570410419650e,0x70df5550410e8142,0x2008b9e2084fb310,0x4930980902814002,0x8a0000020820d2b8,0xeaab2cb4b208216f,0xc0116dc0a1110404,0x9309f6624cc41200,0x1454570281454180,0x28140000a2820820,0xaaacb2d2b5f4b208,0x380b822e81413098,0x1b3aeeceacb3f9,0xd74d041041041355,0x3553650cf64105d1,0x9a9cab60cd451431,0xbb3956c41b8a2833,0x56c19ba6a8a2cbce,0x64833e642180c104,0x10555555431d9041]:=by decide +kernel
theorem a4:Q 64 [0x4004542055084,0x267aa1912ea18a,0x1080a2d0c0a05140,0xa00140140a051506,0x5028140a0500104,0x105554588f16514b,0x6082221c044487f1,0xb21000a4930998,0x8149877100a00a28,0x1455d70001400050,0x2820820aaad30df4,0x8c3aaa820eb0ce2a,0x28c30be2c22a22c2,0xbc27c308f0c1f8b0,0x8aa0e28a28ac7e28,0xa28b06e28a282082,0xaaac17c1390396c,0x10440f8088902e05,0x888001492601642,0x4cc44028028a9b02,0x8005140140a00005,0x2814020820aaacb,0x2aaad2c820ec1bc1,0x10145000363765b2,0xdec6ba8140a0540,0x79aaa95328137953,0x956c51450866ce55,0xb14511a7356c3728,0xa730bee7339e62e7,0xc93501820820eb00,0xeaabab20838c078a,0x28a8c038a88a28a0,0x8b2d2533da253445,0x298a094dffe9a692,0x58ee9a571e9a47fc,0x7628a28a2ca28228,0xa2824b14115525aa,0x1334340ae844d02,0xe1a8069aea74d7e7,0x35d373e7ba69ae9a,0x8d4674b0381c0e57,0x4a2fece07026f2a2,0x8a728373956c219b,0x1453941b90a0df2f,0xbf0dca7283739369,0x71f1e419f33988bf,0x2190ea0304104155,0x5177641041049900,0xa048054114054110,0x808928faea29a492,0x452241fdc0208215,0x1286402011ea440a,0x9102a440a918e851,0x6c208a000000398,0x110000110082082,0x822aa2ca2b2082e,0xbf7bbac15230548c,0x15230662a0d231d7,0xe782a8836337df89,0xf5e0cc551d751aa2,0x59c91efe419c19c9,0x2419c04104104155,0x596516f641043e78,0x8f8e208050888f7e,0x4c26620902cc40a4,0x8000a05028140140,0xa00a28140a28028a,0x9b041041965a457d,0x554104105df4c620,0x83331bbb88e7e23a,0xebb4b86b4f9ae816,0xcf18d8160cf18d8,0x16238d0c0b246337,0xb70031b800000104,0x10410555659455d9,0x4174574c6efae8c,0xcd7af75a9cd15d31,0xbbe98dd75d75dbcd,0x73735d70f75d75d3,0x5a5cd75d7597d8bd,0xd3537cd74d5bf041,0x4104155596514f6,0x41043b1114419882,0xa090293e9309809,0xa00a0515e9c0a,0x502814000004104,0x1555041965a59041]:=by decide +kernel
theorem a5:Q 80 [0x2,0x4130e0412bf2afa4,0x3c61a8931126224c,0x401649d712620001,0x8dc01a8008208208,0x24aa4ca48fb92a82,0xce78141309880ba,0x37c3600136f2feb4,0xa7c83ad15f8d65f7,0xcf62f4a21e19d40f,0x820820820aaacb29,0x178f7aaa82089c78,0x5412211166fd49b,0x70a5dc208a080023,0xfc03180000880000,0x88aa8208208b28a3,0xce2aa08309164028,0x805880aa42005025,0x24bd25a48a79248c,0x4f2290a90c8a09af,0x8208544a077c2a,0x19a799f5265d498,0xf53956c3fc2fc526,0x1e5fe29778a42ad8,0xa49fbae45d47bc86,0x35e2fe29cf3195df,0x1d87e4921902f2de,0x30410415552271d,0x7555041260411100,0x900944b49246174,0xa42a096700820854,0x4a087c2a0111be10,0x44290fe200024201,0x644a33e492307a52,0x1502a010410a8940,0xe78540335c1b82a4,0x50aad8617d0aa142,0xa464afe82a4ad42a,0x4a18eb492b529248,0xc9f1249245504104,0x1555465459041957,0x94f1251c493f1040,0x984931de09c4510,0xa00145005150605,0x280000282082,0x820cb2d237eaaa0,0x830075a759309264,0x2481612092712492,0x492c8e892615d120,0x828b937041555965,0x458dbaaa820e125e,0x249e2249c4c44824,0x52512492bfe4c84c,0x4b92481601492647,0xc084820820aaacb2,0x820a2c6bd5541044,0x8b8e5c44924c44e2,0x49248249f49257dc,0x9121308f00b09c40,0x84820820aaacb2a2,0xc85c105554105290,0xf907823fe28f78ad,0x8262a18a62898ef2,0x49448a4c26632638,0xaf7c921c60fe4931,0x413dc73820aaacb,0x2aaa820c8df0235d,0x4679205249849331,0x240b090292492050,0x4e2492579d124c3b,0xa241051718e082aa,0xb2ca8b1a7555041d,0xe0ded720635a2fd,0x6409f4541ef563a1,0x58e857a2a0f424e2,0x2e596396149249c4,0xfa4a4924082538b7,0x415559652988c10,0x44578914e244f882,0x4c02924cc41220,0xa28000a28028b,0x4302800014104106,0x595556918f555041]:=by decide +kernel
theorem a6:Q 96 [0x136d763752,0xf9ba95f3a1b8a641,0xb990482d51aad46a,0xb51ba9be43da7f64,0xaa3740a055554a8,0x4681dbdca18128a1,0x486c1bdb1a6e7437,0x96c837a93e2d20ed,0x2fb20502a8bd02aa,0xaa542340854ce822,0x48802840988482d8,0x4400022000047f8,0x45603289c1062b,0x2582380eb75a6db9,0x65a96b6b6d7deb4d,0xa5f3565a96b2b466,0xfbd6ab617deb691c,0xdd6da8d51ee9347a,0x4ad84060830d0f82,0xaaac223041d6da9,0xbc6da2e58e5ad5ad,0xd6db8da573565a96,0xb2b72cadd47e6ec8,0xd49343a4a111820c,0x2c820aaac32820bb,0x293d2a47a3f240a4,0x8848162448249263,0xbc92640859312482,0xa2e85c105554106,0x5951623041a37a2f,0x1689c54687c54591,0x51141465a17299ed,0x13db20b4452994cc,0x3c174d34c73d34b3,0xfd22834d0792e81c,0x5149628a2ca28228,0xac8a0b22822aa4b5,0x40263a05ce86c980,0xea75ddb457baea,0x46a0410410413553,0x6535526764105d19,0xa8918a286376290a,0xdc514760cdd399a,0xa2914f20ce0ce432,0x19cc8642180c1041,0x555555497d90417,0x7d74370548c1506e,0x17dc15430548c31b,0xb0550541b8a2c63a,0xea3545273227e419,0xc19c9248aaa08208,0x2aab2ca4aec82093,0x20140880aa420049,0x132924894427fc0,0x208215128543201d,0xbdc110145000360d,0xe3765b20ded9dc81,0x40a054f39aaa9532,0x813795391726ad98,0x8aa2e62843367243,0x56c514469cd5b1dc,0xa290ce6730bee732,0x419c9359f7041041,0xd677d55756410743,0xb6b83682c7359024,0x9f5685685624527d,0x58e15738542e149c,0x4e27d2524f749204,0x1041041555965247,0x641042002840a80a,0xa100131450ce5421,0x140028140a05000,0xa28140a2a7780001,0x40a082082aaa2ca2,0x91b8b3de0838cf38,0xa28a8cef8a88a28a,0xa32d2cbe1a25344,0x54450597b3a4964b,0xa69a695dd34cabb1,0x454e71451415d8a2,0x8a08b28a08aaaed5]:=by decide +kernel
theorem a7:Q 112 [0x4060a2890,0x172f501520b2257a,0x4a4ad9d280caef80,0xe564b0470180ec6b,0x411d890b20b43b12,0x6849259429235d6a,0xd7d02ab9d02aaaa5,0x4ca046850446f412,0x1041424d08000084,0x40a0556fa049,0x554a9940a505abc5,0x69f14156abc048aa,0x28b198af62249257,0xa48abd25bbc99263,0x592482c14104105,0x556594f667e7bb47,0x41d08d7640c6b59,0xfac82c742b1d0938,0x8ab2cb1249389f49,0x49248104a764e082,0xaab2ca536410559b,0xac52848ae2b2f8a2,0x80a961ed14e1ed14,0xe14ca764e8a6690c,0x871451254a6a9a6a,0x2d6659a682530649,0x24b019214e03018a,0x94d5b1fb17b0f15d,0x83f0ebfebdebbeb9,0xca75be5306b5e565,0xaec16533dd4ca653,0x2994ca6a82f86cb9,0x372994db9d96cb06,0xb3cf67b299eca729,0xec1299eca758e7b0,0x4a6094d5abf5706f,0x6ddcb2a7adad0db,0xef27543ee39acb3b,0x9659d19bb54f25f8,0xd6df755aad85f6a1,0x50a5cd5b820820aa,0xa82099bb2083837e,0xa0f06dd1718d638e,0x70bed73a142e476b,0xae4eaf71cd659dcb,0x1cd659dd24f8d6d7,0x7525474920410410,0x4155596532f64105,0x2c512264a9ea6294,0x3025ce584cb4e5b6,0x7a494294aaf80c05,0x5564b018cc05d75d,0xd418c906325daa72,0x7964827d27d24524,0x9249249249c49149,0xa9f24527d150648a,0x4fa492493e8adb1c,0x924953f249249041,0x4165d4baaacb299,0x3b2083adc6e595ba,0xd5b5b91ab2871cd6,0x376b6d5a45f28754,0x3e6bf35250a86101,0x820820aaa98bb208,0x2082912228165141,0x764b35ba494a8f80,0xc055564b1980c077,0xb83685daac742b1d,0xa1723b5c9d58e6b,0x9cb3b965ad59ddcb,0xc6b57ba924902082,0x820aaacb2f4d904,0x1db0a3540c6b543a,0xc86f77a48b965965,0x8e1563855e8a83c2,0x92493ee27d252492,0x4104129d3faaacb,0x294d9041908a8348,0xa1542a1150691dae,0x492b524a64924a49,0x2353c492491a7704,0x1041555465459041]:=by decide +kernel
theorem a8:Q 128 [0xd436,0x2a22c2fb16116117,0xdf61e61161145145,0x150628a28a28a282,0x820aaacb29cfb20,0x83b6bb5d0a756a5a,0xc813bd5ee5ce58e7,0x922938a174285c2,0xc29b42e39c3afe4e,0x2713e92924bd4082,0x82082aab2ca72ec,0x8208744440b06620,0xcc4028048149f498,0x4c131000a00a0502,0x8140a05028a83028,0x14020820aaa82,0xcb2d2c820840050,0x8488154200514405,0x5084000050281400,0x5028000a0502820,0x820aaa8b28a23041,0x41003ae98dd76f3,0xef1e274d0e93e802,0xba4fa1d988048a02,0x73195775d740c680,0x4104104135504136,0x5377641040261300,0x13aee7693e53dd7,0x5dcb1b8104104104,0xd54104d94dbd9041,0x77d74370548c1543,0x550c1522e98dd82,0xa88371458c7436ea,0x3545249479067067,0x2492020820820aaa,0xcb29b3b2082e8cd4,0x5066ad8a276f3dd8,0xa42837144e86c366,0xd23c524fe419c19c,0x8673399cc8430182,0x820aaa8209afb20,0x8309164028405521,0x100bc74900951fc9,0x24527320bbf00820,0x85402250c8074471,0x33d375c3e492ca15,0xb284fa8dd76eb2c9,0x3a81566e81409aaa,0x9532819b624dd6ff,0x94530d644b2509f5,0x1bbd53628dcf3750,0x2ac7d028135552a6,0x503b7b86b89c42cb,0x21b06f6c0d596c83,0x7b3aea0502ac5d02,0x6aaa54ca0522768a,0x2405502c4adaebd6,0x5a032c3e026ab019,0x2c660235f5b6018f,0xd02000c709f7d048,0x4dbb8241200b570,0xc63500000000055,0x504115d83820cb29,0xa7b2083b5d3a08ed,0xee242c82d0ec4e59,0x6cd56a594292c6b,0xaebbb6cae7d02abf,0xd026aaa54ca04db9,0x736d36e3cd75dc6e,0x34db6e1df669ccdb,0x7f373b6ef8dc6eb4,0xf36dd67f0becdb5d,0xd86f1b8d759a6b7,0xbbbb5b780c106cbe,0xbdc105554d1d9041]:=by decide +kernel
theorem a9:Q 144 [0x6854,0x4ad8529ae492b542,0xad4a6495aad4a4c7,0xc5cce63c3c4a150a,0x851c870410415554,0x4468e6f8209b69cd,0xf7ad56e6be67eb55,0xb0bef5a6db98f97f,0x96b55b0acb935659,0x646ed4b5924efe92,0x872de101820820aa,0xac2c8209cf27c98f,0x9d79b79bcfb7fb69,0x7ede7519b6ede5b7,0x6f3c1f30e4321bbb,0x98edd759c0608208,0x2aaa77ec8209a733,0x6d746669cf5a6dba,0x136d34e66ba6e371,0xa6f3ce771b8d74dc,0x6e365fcd35dbddd8,0x106d01820820aaa9,0xdbb2083837ad772b,0xdd39a875a837ce53,0xeb5d0de41bcb2c86,0x6eaf466b2c1b4edb,0xb9b9652ee906d06d,0x2555e406082082aa,0xa75ec820db2bc9fc,0x9784064301c391e8,0xe43c20344070caed,0xd67b51e518518619,0x657290edbe185185,0x106dc7f95e3bcb7e,0xbabb390d104878de,0x8a28828e33a20a2a,0xea1b1514617d8b08,0xa88b6ce338798458,0x4514514575f14514,0x5145141041055553,0x6033a711820ac892,0x164369b5c68511aa,0xd4b248d56a4eaeb0,0xdd028140aaaa9532,0x8126288880049202,0x2ca491d3d49cc8a0,0xc2f008208542a250,0xc80462b888816422,0x61f88001490293e9,0x309988805000a051,0x5d1c0140a2e2f814,0xa05028000008208,0x2aaaaab2cb4b2083,0xb6a209a8978f9731,0x6a57504444e40b39,0x1390000e7e00000c,0x705c104105556597,0x16410760de50cc90,0x5aa4b6d762be596d,0x8d08d73740ac0f40,0xa055554a9940a50a,0x48e27e892452988e,0x82511410514c0227,0x24a2b301e0208315,0x92c6603add69b6e5,0x95b9634e7ad587fa,0xd50eb5726aca1856,0x46ed4b5924e5e928,0x4070dff820820aaa,0xc2c820ac37488c2f,0x488152205488c508,0x1420514250a32851,0x4508401584e0001c,0x9c00460f80004402,0x51040211c705f,0x3c5c07151bff144,0x6a344545196fdeef,0xed7eabd1a8f44462,0xa22837df7cf3ff8c,0xb3e2feee3eb4e283,0x7bf7ae28a28a2ca2,0x8228a28223141155]:=by decide +kernel
theorem a10:Q 160 [0x675126130001d4e,0xbb9dd39eebaee58d,0xc0820820826aa082,0x6ca85ec820a50456,0xc5ac1506e0254514,0x3315ec44a254157b,0x9ebc992630592482,0xc14104105556594f,0x65b041041219cc87,0xcbec5198bc8a89cf,0x116ebedc45c45145,0x1451451457a71451,0x410410759c06aaa8,0x4ec820bae98ddd5d,0x19ba09772bc9c4f2,0x5d249f7d27d24915,0x9249248a4fb8b6c9,0x1498491498491498,0x492499c7249f49f4,0x9249249241041041,0x555659505d90410,0x800a109102a84004,0xc51420546b080005,0x28140a00a00a051,0x753c0000a0504104,0x15551651503c5541,0x4c7a8e2a228cf29,0xc5c4714662fbee22,0xbc45f451459bf145,0x418a831451451450,0x4104155596540764,0x105d433d35762302,0x8275d31e772ce9b,0xa8f89743aeba26dd,0xd74104d54104104d,0x54d94ffd9041dae0,0xded706d058e6b204,0x8bbd5eef615ce850,0xba124527d58ef617,0xdae70b0a6d0ba127,0x1389f494957d2481,0x4104105556594fd,0xd9041d4362a28c2f,0xb16115117df617df,0x30e9f8b08a28a28a,0x831451555c514514,0x104105556594fbd9,0x410e8888160cc41,0x98800240a4fa4c26,0x800a28140140a05,0x28b93028140a050,0x104105555556,0x5969641042002842,0x440aa10028a29ca8,0x42000a00a0502800,0x5140a0515b600028,0x140a082082aaa2ca,0x288c5d37041c717c,0x8a431406bb46562a,0x22a28ca9b15dcf90,0xeadd101ea88a88a0,0xf3a5e9bd271580f1,0x9f79afc4d6f3e2b1,0x4115b4c558f14062,0x80c54d8a080c5145,0x45d1f14115536d3,0x9ba6e3731f1a6f27,0x3c99a7337939e4cd,0x39e771b8d74666dc,0x7eb4db7426dae8cd,0xdd17d69a33b743f4,0x26db34e69af2eeed,0x6e4f820820820aaa,0x9efb208233b61b72,0xfe1b79c99ce10dc3,0x6c368cf41edb73fe,0x1b667f9e5e3c670c,0x32bc970410415553,0xd764105d19a56c31,0x450c6ec41b90a0dc,0x514760cddcf73545,0x265e419c19ce6733,0x99cc84301820820a,0xaaaaa9e7b20826da,0x737deb55b0e77eb5,0x5b0bef5a6db95b0a,0xd6acb93565964eec,0xb24836928739e1c8,0xf041041555859041]:=by decide +kernel
theorem a11:R 176 3 (p [0xd7544668c2f,0xb461461f7dc61c61,0xc637efba8af54754,0x5145145104155504,0x196544f64106db5f,0x7c9ce10dc36c36fa,0xfbb71b61b61b71f6,0xdb61b71c718de30c,0x20832ca082aaa88e,0xc820db6f27385670,0xdbc0f0da73b71cd9,0xae1b61b7179acedf,0x69bf1c71c6184104,0x1041055565950fd9])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=l0 B p10u2d1 p10u2d2 179 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d1 i n:=d4 Cp10u2d2.safe ok
theorem a0:Q 0 [0x45f8af4fb4a0cc7,0x13fd31c47a61fd22,0xc0f46d38198d96d5,0xe931d34d2afe9a5a,0x74b4e969d2d3a537,0x4a8e95dd2d3a69a6,0x9a69041041555041,0x9650eec820c376df,0xb1b85f09e0ffb05e,0x703e03bff7eecb7,0xdf03d1b2db6537ce,0xcb9d94def92fd6cb,0x9dc0f46d381c0ca6,0xcb29b2e070356ecb,0x659d781d4ea6cb81,0x94ca6082f5de7820,0xaaacb286f6410467,0x931998fd318cde39,0x8d063377e4376e43,0x19c0e0633d9e2c87,0x53218ce070381b4e,0x6ebd57c0f8673e0,0x6433d9372198c878,0xb3dcec9787c864b3,0x192c867b04104155,0x59650410cec820f3,0xc90c5643e5d3eae7,0xf54df2e5f5e59653,0x21f25351e2f5e786,0xcb54e53d5365371e,0x5338ecbd4f7ae2c8,0x64bd487a9ef52590,0xc96082082aab2ca1,0x7d904104185b70b8,0x76feddd16de8c2d9,0xd185afa309ee76d3,0xf5c33b44970b6d19,0xd92fd70cedabb2ea,0x7094d478b45967bd,0x4f6a7f53d9bf3da2,0x8ced145146760837,0x5da7820aaacb2dd7,0x11820fad1e916931,0xb3fa4966366f4b2f,0xa45a6070331d2d38,0x1ecf867ba4c74a8d,0x474a87a6969d2d3a,0x69a69a497492e95d,0xd24ba69041041555,0x96555508ec820fac,0x9fd8d8a83a45a756,0x3f4eb48b0362fab6,0xe981c0f565eb4eb4,0xb0fa5474b4c97eba,0x5a74a8d474d34b4e,0x9a6923f4d34d2082,0x83a5d83aaacb283,0xf641057faf7a455d,0xf4ae75bf4ad7a536,0xb3d63d22d2afd5ba,0xaf3daa73da9fa536,0xa5d47d27ba543d34,0xa8d7749af43e69e9,0xa69a4974a7f4ee9b,0xe9a69a6925d299c1,0x41055565941b82f,0x55504135a5fa6362,0xc6e9169d52bd3ad2,0x2b2f67acee965c0f,0x529eb49ee925d2a3,0xa5464bf5d2a3a69a,0x546bba4cfd34d34d,0x34d20820837dd27a,0xaacb2df764104569,0x1e916921a3fa51bd,0x2bb1517d24b21a27,0xa597c32194cf74ae,0xc87a3a576cbd9d34,0xd287e9a5a6bba69a,0x5774b4e95dd24ba5,0x7748e7a497492c10,0x410555659413b208,0x208285d07a0741b4,0xcff9f73de79d7677,0xda675ce7e8ce39bf,0x5d9b769b4cd79a73,0x3e55c8baeda6bb32,0xe082082aab2ca07d,0x9041f4c7d31b1507,0x48a83a4c661e92ff,0x48b4b4cc73ba5a70,0x38198d967ba4c749,0x2e969d25de951d2d,0x3a69a6969aee9a69,0xa69a410410555555,0x65940bb20838f228,0xa2a25bc544525a25,0x9c5169a990d1d51d,0x7168cec5469a69a4,0x525d257e92af48a4,0xb258a28a28a4b149,0x6082082aab2cb7b6,0x6594107129e28a2a,0xd128e2a24fc5445,0x169a99ef468b6cf6,0x4dd13da33b151a49,0x7a8c93d2a3a6923f,0x4d34917a452592fd,0x6292c52592c51451,0x4104105556f643e5,0x96f65b041c4838a2,0x8a88ff15062d0c54,0x45169299ed13de8d,0x19d9ed19d8a8d34d,0x23dd763be951d34d,0x239e91496292c514,0x51452592c1041055,0x56595556f6c8208d,0xf1ae33c638bf16e2,0xbc5388c4fb225c47,0x887043fca1dc3786,0x7bae17d9bae23bdd,0xd7bd8215c2784707,0xe0dc17df7641381f,0x2f7b0407807bdb3,0x7b2ddeef77b96f60,0xdec477b66f60ded5]:=by decide +kernel
theorem a1:R 16 11 (p [0x1b8d,0xc6f131e3ae4e373b,0xf1d657e3ac5f85e3,0x3c9ebcb7fe75c506,0x6341e8ecbe283d72,0x6dbb1f8a6f54dcef,0xfe29bd7b6dbb0fe,0xfabfcd62b42fee38,0xe38e38820820820a,0xaacb28df64106bfb,0x4c371b19e8c36dbe,0x6bb86dc3f24b0da0,0xc371b8d8cea78cc3,0x739f994fc86e2bc2,0x71986f96efc86da3,0xb275ee97d23a0f31,0xfc94fe467c907041,0x410415559651aec,0x820e23331a0d062a,0x2db151145a60f8a8,0x319eccc6890d1a51,0xa69a69a503d2292e,0x98dc6eb78a9ba546,0x292e98d8a28a28a2,0x820820aaa820cb28,0xcf64107dace638d8,0xad345062d5f46362,0xa0d7755d14198ea7,0x98d0683146737c59,0x3e28cfdf60bfbe8a,0xdb78be8a28abbc51,0x5062a0c514514515,0x5541041055565946,0x3b208388cc51516d,0xa0c544547d8198d1,0x150633d990d1151a,0x6914974b4e9a6969,0xd228a28a292c5258,0xa9b149628a082082,0xaab2ca0822fd9041,0xdb6ea3d3f85b663,0xa6f0a0d1a5f09474,0x4970b6f58d86d119,0xa2db41a30a3098e0,0x78cde3c2fbe61461,0x31b3fd58fae7d486,0x7fcc6896f449fa32,0xb45b68a29ba4e082,0x82aab2ca2dd9041,0xa3f45df743e83cff,0x9ef2b7de4e77ce76,0xdcdf95c9795bee23,0xc0774ed9e56fb5be,0x95d1f9f730f2b1ff,0x35c06082082aaa2b,0xd9041c7914515195,0xa33b4d8a2d2ffc86,0x8ea88a9be7662a34,0xd34d22a6e969d27b,0xe914514962a0d373,0x3c5145145258a830,0x4104155596514e23,0x4104198fb385c3c,0xbf96f0c6d125c251,0xd125c343d657ca74,0x64fa30c9746769b4,0x6187efdddbc2e7e1,0x6be8c2cbf55afaa3,0x73ce5fd145145146,0x47c8704104155596,0x513ec820e3c8a28a,0x8cac545141a0e965,0x90d1d511511537ce,0xce9a69a695dd2292,0xe969a6e3f8a28a28,0xa9b14969bf58a28a,0x4b1496082082aab2,0xca25d90410410dc7,0x745062c6f4506292,0xd16d8b19d1a1ea1b,0x14668c2fb1614506,0x8315f78ce1e61461,0xb8e28a28a2a2f145,0x1451456d8a082082,0x82aab2ca23d9041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp10u2d1
namespace Cp10u2d0
def R:=l0 B p10u2d0 p10u2d1 27 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d0 i n:=d4 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x35d9ec75fad,0xd5ea74fa5d1e873f,0x9dcdf6f3397e1f6f,0x2b93c8e3f1b8bc4e,0x1f0bc3f9f0f07820,0x820aaacb281d9041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬c2 full b4 (b7.s1 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[1,3]⟩,⟨.or,[2,5]⟩,⟨.or,[6,7]⟩,⟨.not,[8]⟩,⟨.and,[0,3]⟩,⟨.or,[3,4]⟩,⟨.not,[11]⟩,⟨.or,[10,12]⟩,⟨.and,[1,13]⟩,⟨.or,[4,14]⟩,⟨.or,[5,13]⟩,⟨.and,[15,16]⟩,⟨.or,[9,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(18446613011357469647 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127425__k13
open PEqualNP.Outside.V_meta_127425__k13 in
theorem PEqualNP.Outside.V_meta_127425__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
