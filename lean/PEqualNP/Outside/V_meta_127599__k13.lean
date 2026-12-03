import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127599__k13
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
def b4:Nat:=17242012787963546176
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
   have cert:c4.g2 (s1 8 u).words 39 (s1 8 u).bin=true:=by
    change c4.g2 h5 39 8=true;decide +kernel
   exact c4.n1 cert ⟨b,u,by change b<=8; omega,by rfl,run⟩
 · have bound:=n0 (r:=16) (xs:=[20,22,23]) run (by decide +kernel)
   have two:d2 b4 16 [20,22,23]=2:=by decide +kernel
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
def B:fz:=⟨[],(N (N (f8 0x13 0x8b 0x25 0x301 0 0 0 0) (f8 0x103 0x151 0x544124 0x31 0 0 0 0) (f8 0x1c60824 0x163 0x2c8a384 0 0 0 0 0) (f8 0xa9 0xc1 0xe3 0 0 0 0 0) (f8 0x89 0x8d 0xbb 0 0 0 0 0) (f8 0x243 0x9f 0x4f 0 0 0 0 0) (f8 0x107 0x15 0x1db6584 0 0 0 0 0) (f8 0x111 0xad 0xcd 0 0 0 0 0)) (N (f8 0x23 0xb5 0x55 0x311 0 0 0 0) (f8 0x33 0x121 0x718440 0x6b 0 0 0 0) (f8 0x63 0x95 0x75 0 0 0 0 0) (f8 0x223 0x69 0x147 0 0 0 0 0) (f8 0x161 0xb3 0x245 0 0 0 0 0) (f8 0x2b 0xab 0xd9 0 0 0 0 0) (f8 0x279a480 0x99 0x34c334c 0 0 0 0 0) (f8 0x91 0x263 0x12f 0 0 0 0 0)) (N (f8 0xb 0x3b 0x11f 0x481 0 0 0 0) (f8 0x43 0x2cb6584 0x1759448 0x9d 0 0 0 0) (f8 0x35c734c 0x29 0xb9 0 0 0 0 0) (f8 0x1f 0x65 0x159 0 0 0 0 0) (f8 0x1fbe798 0x115 0x291 0 0 0 0 0) (f8 0x53 0x10d 0x13b 0 0 0 0 0) (f8 0x10f 0xb1 0x35 0 0 0 0 0) (f8 0x207 0x73 0x171 0 0 0 0 0)) (N (f8 0x141 0x127 0x131 0x1559448 0 0 0 0) (f8 0x7 0x129 0x119 0xd3 0 0 0 0) (f8 0x2c1 0x211 0x14b 0 0 0 0 0) (f8 0x213 0xc9 0x229 0 0 0 0 0) (f8 0x93 0x8f 0x411 0 0 0 0 0) (f8 0xc3 0x22b 0x155 0 0 0 0 0) (f8 0x11b 0x165 0x57 0 0 0 0 0) (f8 0xc5 0x253 0x199 0 0 0 0 0)) (N (f8 0x203 0x283 0x181 0x2380040 0 0 0 0) (f8 0xf 0x47 0x153 0xe9 0 0 0 0) (f8 0x1f79c60 0x117 0x34d758 0 0 0 0 0) (f8 0x143 0x241 0x285 0 0 0 0 0) (f8 0x27 0x97 0x501 0 0 0 0 0) (f8 0x105 0x1544124 0x1a1 0 0 0 0 0) (f8 0x4b 0x14d 0x6d 0 0 0 0 0) (f8 0x45 0x824144 0x1c9 0 0 0 0 0)) (N (f8 0x37db4c0 0xa3 0x183 0x238a480 0 0 0 0) (f8 0x123 0xa1 0x189 0x137 0 0 0 0) (f8 0x113 0x51 0x174e384 0 0 0 0 0) (f8 0xa5 0x2a1 0x2c9 0 0 0 0 0) (f8 0xe1 0x125 0x1759440 0 0 0 0 0) (f8 0x10b 0x2f 0x1c1 0 0 0 0 0) (f8 0xd24144 0x205 0x71 0 0 0 0 0) (f8 0x169 0x59 0x215 0 0 0 0 0)) (N (f8 0x83 0x49 0x191 0x2cb4d24 0 0 0 0) (f8 0x334c718 0x2388248 0x221 0x2a9 0 0 0 0) (f8 0x20b 0x12b 0x2384144 0 0 0 0 0) (f8 0x109 0x37 0x2d 0 0 0 0 0) (f8 0x133 0x21b 0x2480040 0 0 0 0 0) (f8 0x281 0x61 0x1d1 0 0 0 0 0) (f8 0x2586388 0x249 0xaf 0 0 0 0 0) (f8 0x2388218 0x87 0x231 0 0 0 0 0)) (N (f8 0x1b 0x2384124 0x24b 0x1d 0 0 0 0) (f8 0x149 0x289 0x248a384 0x421 0 0 0 0) (f8 0x145 0x9b 0x67 0 0 0 0 0) (f8 0x403 0x4d 0x5b 0 0 0 0 0) (f8 0x85 0xd 0x19 0 0 0 0 0) (f8 0x17 0x233 0x225 0 0 0 0 0) (f8 0xdb6584 0xa7 0xcb 0 0 0 0 0) (f8 0x209 0xd1 0x269 0 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xaa00aa00aa00aa00 0xfefcfefcf0f0f0f0 0xffffffff44444444 0xececececa0a0a0a0 0 0 0 0) (f8 0xffffffffffff0000 0x444444444c4c4c4c 0xfffffafafffff0f0 0x131313135f5f5f5f 0 0 0 0) (f8 0xc0c0c0c0c0c0c0c0 0xcccc0000cccc0000 0x5555555555555f5f 0xaf05af05af05af05 0 0 0 0) (f8 0xcfcfcfcfcfcfcfcf 0x10301030f0f0f0f 0xaaaaaaaaaaaaa0a0 0 0 0 0 0) (f8 0xffccffcc00000000 0xbbbbbbbbb3b3b3b3 0xffffffff0f0f0f0f 0 0 0 0 0) (f8 0x303030303030303 0x50f050f050f050f 0x3030f0f03030f0f 0 0 0 0 0) (f8 0xa8a8a8a8a8a8a8a8 0x3333333330303030 0x5555555555550000 0 0 0 0 0) (f8 0xfffffaf0fffffaf0 0xdddddddddddddddd 0xafafafaf00000000 0 0 0 0 0)) (N (f8 0xfffffffff0f0f0f0 0x55555555ffffffff 0xf0f 0xeeeeeaeaeeeeeaea 0 0 0 0) (f8 0xfcfcfcfcf0f0f0f0 0xb8b8b8b8b8b8b8b8 0xfffffefcfffff0f0 0x151515153f3f3f3f 0 0 0 0) (f8 0xcccccccc00000000 0xeecceecce0c0e0c0 0x5555555577777777 0xaf0faf0faf0f0000 0 0 0 0) (f8 0xeeeeeeeeeeeeeeee 0xaaaaaaaaaa00aa00 0xc8c8c8c8c0c0c0c0 0 0 0 0 0) (f8 0xeecceecc00000000 0xccccc0c0ccccc0c0 0x5555505055555050 0 0 0 0 0) (f8 0x555555555f5f5f5f 0x1515151515151515 0xf0f0f0f0f0fffff 0 0 0 0 0) (f8 0xeeeeeeeeeaeaeaea 0xaaaa8888aaaa8888 0x5555555555555050 0 0 0 0 0) (f8 0x4444444440404040 0xe0e0e0e0e0e0e0e0 0xafafafaf0f0f0f0f 0 0 0 0 0)) (N (f8 0xfffff0f0fffff0f0 0xe0c0e0c0e0c0e0c0 0x1f3f1f3f1f3f1f3f 0xfbfbfbfbf0f0f0f0 0 0 0 0) (f8 0x4444444444444444 0xbbbbbbbbb0b0b0b0 0xaaaaaaaa 0x1537153715371537 0 0 0 0) (f8 0xeecceecceecceecc 0xffff000000000000 0x5555777755557777 0xafaf0000afaf0000 0 0 0 0) (f8 0x3030303030303030 0xbb33bb33bb33bb33 0xcfcfcfcfc0c0c0c0 0 0 0 0 0) (f8 0x8888888880808080 0xf0f0f0f0fffff0f0 0xbb00bb00bb00bb00 0 0 0 0 0) (f8 0xfffff0f0 0x5757575757575757 0x111111111f1f1f1f 0 0 0 0 0) (f8 0x474747474f4f4f4f 0xaaaaaaaa88888888 0x555555555555ffff 0 0 0 0 0) (f8 0xeaeaeaeaeaeaeaea 0xeac0eac0eac0eac0 0xb030b030b030b030 0 0 0 0 0)) (N (f8 0xf0f0f0f0f0f0f0f 0xffccffccff00ff00 0x8888888800000000 0xffffffff0000ffff 0 0 0 0) (f8 0xaaaaaaaa00000000 0xbbbbbbbbbfbfbfbf 0x505050505050505 0x5f5f50505f5f5050 0 0 0 0) (f8 0x7777777777777777 0xffffaaaaffff0000 0x575757575f5f5f5f 0xafafafaf05050505 0 0 0 0) (f8 0xfcfcfcfc00000000 0xffff0000 0xf0f0f0f0f0f00000 0 0 0 0 0) (f8 0xf8f8f8f8f8f8f8f8 0xfafafafafafafafa 0xff44ff44ff44ff44 0 0 0 0 0) (f8 0x333333333f3f3f3f 0x5f5f5f5f5f5f5f5f 0x113311331f3f1f3f 0 0 0 0 0) (f8 0x777777777f7f7f7f 0xaaaaaaaaaaaa0000 0x5555575755555757 0 0 0 0 0) (f8 0xf0f0f0f000000000 0xeecceecceac0eac0 0xbbbbbababbbbbaba 0 0 0 0 0)) (N (f8 0x5555555555555555 0xff00ff00ff00ff 0xc8c8c8c8c8c8c8c8 0xfffffffffffffaf0 0 0 0 0) (f8 0xbbbbbbbbbbbbbbbb 0xfafafafaf0f0f0f0 0x50505050f0f0f0f 0x5f5f5f5f50505050 0 0 0 0) (f8 0xffffffff 0xffffccccffffcccc 0x7777777770707070 0xafafafafafafaaaa 0 0 0 0) (f8 0x3f3f3f3f3f3f3f3f 0x707070707070707 0xf0f0f0f0f0f0ffff 0 0 0 0 0) (f8 0xfaf0faf0faf0faf0 0xffffffff0f0f0000 0xffff0f0fffff0000 0 0 0 0 0) (f8 0x5050505050505050 0xaa88aa88aa00aa00 0x153f153f153f153f 0 0 0 0 0) (f8 0xa0a0a0a0a0a0a0a0 0xab03ab03af0faf0f 0x55555f5f55555f5f 0 0 0 0 0) (f8 0xfefcfefcfaf0faf0 0xeeeeeeeee0e0e0e0 0xbbbbbbbb33333333 0 0 0 0 0)) (N (f8 0x8888888888888888 0xf0f00000f0f0000 0xccccccccccccc0c0 0x50f050f050f0000 0 0 0 0) (f8 0xccccccccc0c0c0c0 0xbbbbbbbb00000000 0xc0c0c0c0c0c0c0c 0x5f5f5f5f5f5f5050 0 0 0 0) (f8 0xaaaaaaaaa0a0a0a0 0xfffffefcfffffaf0 0x777777777f7f7070 0xbbbbbbbbbfbfb0b0 0 0 0 0) (f8 0xffccffccffccffcc 0x5555555550505050 0xfcfcf0f0fcfcf0f0 0 0 0 0 0) (f8 0xffffffff55555555 0xffffffff50505050 0xffff5050ffff5050 0 0 0 0 0) (f8 0xffffffffaa00aa00 0xffffffffaaaaaaaa 0x1f1f1f1f1f1f1f1f 0 0 0 0 0) (f8 0xb8b8b8b8b0b0b0b0 0xaf0faf0faf0faf0f 0xaaaaa0a0aaaaa0a0 0 0 0 0 0) (f8 0xfffff0f000000000 0xf4f4f4f4f4f4f4f4 0xbbbbbbbbbabababa 0 0 0 0 0)) (N (f8 0x3333333333333333 0xf0f0f0f00000000 0xcfcfcfcfcfcfc0c0 0xf0f0f0f0f0f0a00 0 0 0 0) (f8 0x30303030f0f0f0f 0xffff0000ffff 0x3333303033333030 0xaf00af00af00aa00 0 0 0 0) (f8 0xffffaa00ffffaa00 0xffffffffcccccccc 0x8f8f8f8f8f8f8f8f 0xff50ff50ff50ff50 0 0 0 0) (f8 0xfffffcfcfffff0f0 0x55ff55ff55ff55ff 0xfffffcfcfffffcfc 0 0 0 0 0) (f8 0xb0b0b0b0b0b0b0b0 0xffffffffc0c0c0c0 0xffffffffffffaa00 0 0 0 0 0) (f8 0xf0f0f0f 0xffff 0x333333333f3f3030 0 0 0 0 0) (f8 0xeecceeccaa00aa00 0xbabababababababa 0xaaaaa8a8aaaaa8a8 0 0 0 0 0) (f8 0xffffffffff00ff00 0xffffccccffff0000 0xeac8eac8eac8eac8 0 0 0 0 0)) (N (f8 0xfffffffffffff0f0 0x1111111111111111 0xffffc0c0ffffc0c0 0x1111151511111515 0 0 0 0) (f8 0xfcfcfcfcfcfcfcfc 0xa8a8a8a8a0a0a0a0 0x33333f3f33333f3f 0xaf00af00af00af00 0 0 0 0) (f8 0xaa88aa88aa88aa88 0xfffffffffaf0faf0 0xaa00aa00ffffaa00 0 0 0 0 0) (f8 0xf0f0f0f0f0f0000 0x7070707070707070 0xffffffff00000f0f 0 0 0 0 0) (f8 0xafafafafafafafaf 0xf0f00000f0f 0x1030103050f050f 0 0 0 0 0) (f8 0x1133113311331133 0x1111111115151515 0x373737373f3f3f3f 0 0 0 0 0) (f8 0xff55ff55ff55ff55 0xcccccccc44444444 0xaf0faf0faf0faa00 0 0 0 0 0) (f8 0x5577557755775577 0xfffff0f0f0f0f0f0 0xeaeaeaeac0c0c0c0 0 0 0 0 0)))
def p9u3d0:=d5 E 12 1 9 (L 0x1fb)
def p9u3d1:=d5 E 11 16 16 (q [0x137b05fb19fb077b,0x3bb0dfb2bfa2afa,0x9f7a8bba09fa09da,0xffa0fea0bfa0bf2])
def p9u3d2:=d5 E 10 91 24 (N (q [0x5bfa180bf20017,0xfa142bf91409f914,0x9d9140ff9240b72,0x80bf2980bf20c0b,0x72145bf21417f214,0x9f11409d1000bf9]) (q [0x1c2bf91c09f9240f,0x6a080fea300fea0c,0xf6a040faa340fea,0x1c09e9000ff9240b,0x7a080bfa300bf200,0x4dfa0c0b7a040bb2]) (q [0x409ba1809fa0051,0xfa102bf924095a30,0x9da04099a1809da,0xa009da102bd90009,0xf9080ffa0c0f7a04,0xfba180fea001bfa]) (q [0x182afa5516fa089f,0x7a309f7a01897a04,0x9f3a189f7a248b3a,0x88bba308bba0c8b,0x3a188bba24097a08,0x9da3009fa0c095a]) (q [0xbfba080dfb0c0d,0x7b040db30029fa24,0x2a7a082afa302afa,0xc2b7a00b97a042b,0xba182bfa0117fa0c,0x2a7a54b87a042aba]) (q [0xdf7a005ffa24187b,0x818fb0085fa0011,0x7b0c197b00d17a24,0x33b0803bb0c033b]) Z Z)
def p9u3d3:=d5 E 9 188 33 (N (N (q [0x80a,0xbf9060505dc8902,0x812e2101409d10c0,0xa04a88a2d0274450,0x5813e24814095198,0xa04e88a0b027440,0x4816f200080bf90,0x605bc800102ec4,0xb7f2000017f9]) (q [0x818,0x4f3d040127ce8062,0x67410189f7a040,0xc4f99120c228e820,0x61157400208b3a0c,0x18459d040622ee83,0x3116740000417a0,0x86fbc920c021e8,0x206011b4010809f9]) Z Z Z Z Z Z) (N (q [0x180a,0x4f8800b027e4902,0x812b2601409d1040,0xa04c88c050274400,0x5813b3401409d108,0xa07fc802603fe43,0x281ef208140fb10,0x14fc9226029c8,0x4016e400a00bf1]) (q [0x63bd12010a8e8200,0x8557418042b3a000,0x25c9d04060abe830,0x3056f408182bb200,0x2815fc8009459e80,0xa8acf4018c2a7a0,0xc02151d02152e0e8,0x303054f408182ab2]) Z Z Z Z Z Z) (N (q [0xc0c,0x5b9000205fe8001,0x82ef4000417b2000,0xdfc86050ade400,0x2972f208142bb100,0x5a15fc800b0afe49,0x2812f2101409d93,0xa04f8860502564,0x1028136200b409d9]) (q [0x10,0x19d8001344e8004,0x97e740008bfba000,0x65f9d000617fe800,0x31a2f410040db30c,0x2069980062fec80,0x1053f4000c297a0,0x214d900080a9e8,0x306054f40000577a]) Z Z Z Z Z Z) (N (q [0x340e,0x4f4800203fe4001,0x81ef200040fb9000,0xc07f4800517fe490,0x6014e410300af200,0x12263d000802de83,0x6016e448040b320,0x80205d9060102cc8,0xa3f210180bf2]) (q [0x9dbd000c379e800,0x60bdf40024847a00,0x4427d0000415e80,0x4030f6000c857a0,0x1868bd0000505e8,0x9be7400045fba]) Z Z Z Z Z Z) (q [0x1a,0x4fc920c039a8206,0x1dd401080fe9001,0x7b5060c03da890,0x81e5410040faa0c,0x20795040d03fa83,0x681ed468040fa22,0x40e04b4840702724,0xc03813d2081c09a9]) (q [0x802,0x7dd060103ce8203,0x1fd418180f6a040,0xc07d1000206fe800,0x1836f4003403b20c,0xe15bc82070aee46,0x3857d200342bf90,0xe8bfc840702764,0x10381372301c09e9]) (q [0x2418,0x42d004202764900,0x8123408180992002,0x804ec98040ab6410,0x20573230102bd9a0,0x815ec800417f640,0x4812f2000809d90,0x1804fc8001026e4,0x3013f2001c5ff9]) (q [0x10,0x4ad060c02568900,0x812741004099a0c0,0x2048d04060276830,0x3012b4081809b200,0x2804fc98040abe43,0x2056b20010b9790,0x40815dc8c040afe4,0x14057f20010415a]))
def p9u3d4:=d5 E 8 153 40 (N (N (q [0x3008140f31000008,0x29f900000c297900,0x429b100401409,0x5120282c09d13028,0x2c09510028104151,0x9130140851000020,0xb790048040b3100,0x10040bb10018040b,0x3100000817f90000,0xc177900000417b1]) (q [0x1018bfb2001818,0xbf320000505ff900,0x50d17900100429,0xb200180429320040,0x42a3a000004573a,0x18c033a000001,0x313a000018577a20,0x8182ab23008182b,0x320018502b790008,0x502bb1000854563a]) Z Z Z Z Z Z) (N (q [0x20601408d1004014,0x959306014095190,0x814093120081409,0x9130081409112030,0x1409d13030140951,0x102c09d900182c,0x95900082c09b100,0x2810415990601408,0x5190081409110008,0x2c09912008140fb1]) (q [0x31047a,0x20847a000274,0x33a000005053a00,0x280033a000020bf,0x3a0002800d7a0008,0x185fb2000818d132]) Z Z Z Z Z Z) (q [0x8145fb1004004,0xb3200002c5ff900,0x100417b200180417,0x320000081bf90000,0xc1b7900003403b1,0x14577900018c,0xb793008142b3100,0x814b93100182c2b,0x7900082c2bb10000,0x1441799060140871]) (q [0x3068040f2200001c,0x416990601c086920,0x601c08c990081c09,0x2920081c09892068,0x1c09c9d0081c09a1,0x10040fb9001804,0xf390010180fe900,0x18180f690008180f,0xa10060145ef10000,0x1505790040300a72]) (q [0x1834033200001c,0x577930081c2b3930,0x301c2b6910301c2b,0xa10018342b790068,0x42bb120081c0999,0x20301c09c910301c,0x9a100103409d900,0x680409b10040300e,0x6a0019080f690040,0x40f2a2068040fa2]) (q [0x60105ed9000810,0x5f990030105fd900,0x417900483008,0x7900103008d90048,0x409390010040999,0x101809d9000818,0x9b100081c5fb900,0x301c5fe92008180f,0xa23008180f220000,0x345ff900103403b2]) (q [0x105009d9001850,0x95900085009b130,0x60102a5900001057,0x5900018c09593008,0x102b19000810b939,0x3030102b59103010,0x2bb100a0102bf800,0x274095900490808,0x59000810411a0008,0x5009911030102b91]) (q [0x318042a3a000260,0x2a3a003054567a30,0x8182a322008189f,0x320040308a3a0060,0x10de790049080879,0x110808d9004030,0x85a001908095900,0x4413a000810df,0x39004004091a2008,0x1809923008180912]))
def p9u3d5:=d5 E 7 54 47 (N (q [0x1028ae62,0xc60102cc40000,0x13005988000002c5,0x7790060105856620,0x2018050214400004,0xa20988080081409,0x1100401058132200,0xc020b02444008140,0x820888000100429b,0x1000030085262000,0x100102cc40000802,0xbd8800018041731]) (q [0xd008bf62,0x20715ce40001,0x80e2bb4e010301c2,0xb2100000068aef20,0xc1a010acc600818,0xe04c08020680409,0x9100001038825303,0x4020702604010040,0xc07d0803008180f2,0x10000102a0a62000,0x20b17ec4000081a,0x1d8800018340331]) (q [0x2060a8ac64,0x1042021640100,0x42804c8803008500,0x91100001020ae320,0xc6010246400001,0x30049c8000301057,0x59c0206020562200,0xc28040ad60008500,0x815d80004e804091,0x900206020bf22000,0x1104e4010040c,0x4c88010301c5fa1]) (q [0x2800,0x20699000008505fb,0x1000010a1a262000,0x20615cc80000028,0x2bbc803008502b31]) Z Z Z Z)
def p9u3d6:=d5 E 6 7 47 (q [0x21415cc4008180,0x82b888000a010575,0x8c02140205620004,0xc0715c840003402,0x2b988000082c5731])
def p9u3d7:=d5 E 5 1 37 (L 0x10a0105710)
def p10u2d0:=d5 E 12 1 9 (L 0x1fa)
def p10u2d1:=d5 E 11 26 16 (N (q [0x7fa077aa3faabfa,0x3dfa03fa03ba23fa,0x21fa6bfac9fa0dfa,0x35fa09f90ff90bf9]) (q [0xa7fa13fa,0x137a7ffa79fa05fa,0x25faaffa19faddfa]) Z Z Z Z Z Z)
def p10u2d2:=d5 E 10 208 26 (N (N (q [0x1e02fe40,0x40bf10102ee4040b,0xb13802ee4440bf91,0x2fe5900bf90516,0xfe4005bf90602fe4,0x680bf91a02fc4141,0x7f90005fe5e40bf9]) (q [0x900ce8f,0x3ba0200ee84803,0xba5700ee83003ba2,0xe00ee80c03ba0300,0xce94403ba5500ee8,0x5c033a2500ee84c0,0x3ba1300ea824237a]) Z Z Z Z Z Z) (N (q [0xd03fe40,0x1bf95302fe4240b,0xf90902de4fc0bf93,0xc02fe4080bf91202,0xfe55c0bf90c02fe4,0x980bf90302fe40c0,0xb795102fe5540bf9]) (q [0x4f7e80,0xe5fa032ade80043,0xfa020f7e80c3d7a0,0xc7e80031f20900,0xde8fc03ba0200fe8,0x4803fa0300de8780,0x3ba5300ee82403ba]) Z Z Z Z Z Z) (N (q [0x3c03fe40,0x80ff91203fa4300f,0xf96e03fe40c0ff90,0x303de4780fe90103,0xfe4040fb91003fa4,0xd40ff96403fe4003,0x7f90603fe4180fe9]) (q [0x329de82,0x4077a03067e80c7d,0x7a0801de800117a3,0xf01de808077a0309,0x5e95c077a03065e9,0xb8077a03315ea7c0,0x77a035b5e80ca37a]) Z Z Z Z Z Z) (N (q [0x1e027e40,0x409f901026e44409,0xf911027644009f93,0x5027e41809f91a02,0x7e4111df919027e4,0x33f928027e4005,0x1f90903de4fc0ff9]) (q [0x227e80,0x15fa000576800e7,0xfa09065e82418fa0,0x9061e80819fa0206,0x3e950197a002a5e9,0x3419fa0026fe824d,0xd7a6e067c80011fa]) Z Z Z Z Z Z) (N (q [0x247e54,0xc09f909027e42409,0x793f027e40809f90,0x2027644809f95702,0x7e43009f96e027e4,0x108ff903025e5440,0x9f955027e4108d79]) (q [0x407e80,0xe9fa094e5e82013,0x7a093a5e800b5fa0,0x8015e8081dfa0207,0x7a8001dea020b7e8,0x2dfa09015e8242,0x57a02097e800ff7a]) Z Z Z Z Z Z) (q [0x427e80,0xc0dfa03035e8040d,0xf201036e8040db21,0x1037a8900dfa0012,0x7e81829f9000a7e4,0x835fa1a097a80c3,0x57a1a00ee800f5fa]) (q [0x1008fa80,0x53f9091ade8086b,0xfa121afe80c6b7a0,0x367e424c97a6406,0x7e99003ba0042fa8,0x119f909035e8f00,0xdfa02037e8300dfa]) (q [0x208fe80,0xcffa11067e80c23,0x7a00445e87823ea1,0x100fe84403ba001d,0xfe8003bf9000e7e8,0x821fa02087680c2,0x17a1000ee80063fa]))
def p10u2d3:=d5 E 9 664 35 (N (N (q [0x902fd2000,0xc05fe401020bfc80,0xc17f9000182ef2,0x1e05fa400020bf,0x88000417b9000082,0xf6200a405ee40020,0xbf4801f817f9000,0x302fd2047902fe40,0xcf205bcbc8040bb1]) (q [0x7017d2000,0x22f7e400005efc84,0x8080b790909016f2,0x41202fe400fe05b,0xc801100bf9000501,0x7f2000a02f642418,0x53c810300af9002,0xa016f2004d02fe40,0xf005f4848980a79]) (q [0x190081372320,0x6027a4000419fc80,0x833d9000c84bd2,0x30cde4003201d,0xc800640de9091401,0x2f20428027640050,0x47fc800a08d79000,0x48a2f2003f147e40,0x428fc800a173f9]) (q [0x85372000,0x10a6c4002860fc80,0xfbfa000506bd4,0xa0d7280c3412b,0x50106803ba030d00,0x674007a00ee80000,0xaefc8000891f9000,0x9123d20003245e40,0x248dc8020009d9]) (q [0x1100774261,0x200ea80c26019d00,0x10c03ba00008c372,0x121300ca8082601d,0x50988803aa030980,0x654264300ea84c30,0x1d10980461a9000,0x885bf41211061e80,0xce0c7d0000181fa]) (q [0x20503b94040,0xe11fa808640ef501,0x3859e9000405af4,0xe0b7e8001c16f,0x50000855f900000a,0xbf20009075a80000,0x6dfd00024157a000,0x143f4000007fe40,0x120aad0007c155a]) Z Z) (N (q [0x30d016f2340,0x102ec400f405fc80,0x17f9020d017e2,0x341202f84983405f,0x8818680b71020282,0xff2002605fe40c0a,0xbbc8081417b1001,0xc02f72000905de40,0x780bfc8000817f9]) (q [0x6a8f72000,0xd00fc4001a01dc80,0x3403b10008037d2,0xd13fe4000027f,0xc800340de9004001,0x7f2129c02de42012,0x5bc800256379002,0xd017e2100202de40,0x81c05fc810380be9]) (q [0x60211ff2060,0x6025e4180846bc80,0x81809f1010301372,0x206026c4440c04f,0x48881809c9004b81,0xbf2041a027646824,0x4f48d00409b9003,0xd013b20404477640,0x4088edc8106409d9]) (q [0x3177f2000,0x212768004801dd00,0xbbf90203053f2,0x6060a5e4040c14d,0x88009029f9000318,0x3f200090a5e40078,0x14fc8000829f9000,0x6053f200030a7e40,0x614bc8000429f1]) (q [0x331006753e0,0x300ce80ca2019d00,0x27803ba003900764,0x65500ce8014e019,0xd0105c033a170900,0x674122500ce800b0,0x1dd01094039a250,0x900774003900ce80,0x269dc8104c03ba]) (q [0x2c,0xff20009555e40010,0x74bd000256779000,0x403af40002197e80,0x42cfc800201d6a]) Z Z) (N (q [0x1c0b772000,0x916de4007e2dfc80,0x85bf900060b7f2,0x6616fe400cc2d7,0xc8000c5b7900530b,0x6f2000116ee401ae,0x2ddc810180bf9030,0x3016f2020602ec40,0x4805fc810680bf9]) (q [0x240301fd2002,0x403fa4000c1bf481,0x340ff9030681ef2,0x1a0103ec4000c07f,0x4800241b79001e03,0x7f2000206fe40024,0xdf4800349df9000,0x6833f2000306fe40,0x60dbc800781be9]) (q [0x1100813b2220,0x102664003804fc81,0x4009d9100081372,0x31027e4402204e,0x4848d40979021a81,0x3b20635025640000,0x28fc848180979020,0x3013f20406027643,0xc04fc8021009f9]) (q [0x90081a64780,0x1036c8080206d917,0x40db2030081b64,0x601034c85c02069,0x9128040db2000c00,0x7641211035a80822,0x6f5018440d6a110,0x81b4400060efa40,0x84806ed120040db2]) (q [0x3980764120,0xc008e80818015d00,0x150033a002680774,0x800ee80ca6019,0xd0480c033a031f00,0x674100300ce80010,0x19d0100c033a030,0x900674ae0300ce80,0xc18019d1700c033a]) Z Z Z) (N (q [0x1d817e2001,0xc02fe4082005fc81,0x400bd90308016f2,0x200102ec4402205f,0x4b20300bf1640081,0x762008502fa40000,0x2dfc800985bf9003,0x3017f2006602be40,0x14c05bc808145bb1]) (q [0x86f72000,0x3bfe4080c07fc81,0x8180f79010301f62,0x6fe4240c07b,0x49e0180fe9020301,0xfd2180603fa40108,0x7f4818180fe9030,0x301ed2020603f840,0x40c07d4808180fa1]) (q [0x5500813722e0,0x1024e40408469c92,0x8040999130081372,0x2601026a400ec01d,0xc8104409d9030881,0x2b22201026e40076,0x4fc848440959003,0x3813b2220c027644,0x40847ec8f04409c9]) (q [0x80101af4040,0xe037a8000423fd04,0x8080d7a0206019f4,0x63e035e8001006b,0xd0100c0d7a030601,0xaf40003425e80cc4,0x6b5010040df2030,0x81ae40401036e83,0x206d9018040d3a]) (q [0x4000774129,0xc00ce82012019d04,0x8033a020700774,0x40e00ea8001c01d,0x50105803b2000b00,0x764120200ce82424,0x19d0104803ba003,0xf80674000a00ee80,0x1401cd000dc03ba]) Z Z Z) (N (q [0x250081762260,0x102ec44c0205d084,0x8e00b39021c01772,0x261c6e40c70059,0xc800040bb1090881,0x6f2041102fe400ce,0x5fc818440b79004,0x4016f23c1102fa44,0x40205f8888040bb1]) (q [0x170081e724a0,0x103ee44c0207d480,0x16c03b9000e01fd2,0x41003fa4082007e,0x4818400f69100081,0xf52003103fa4246a,0x7bc890d40fe9000,0x106ff200020df640,0x241bf48000c3779]) (q [0x3f0081372040,0x102764480204fc8f,0x409b9530081372,0x1201026e42402049,0xc8100409b9020081,0x3322401026e55c02,0x4dc8600409b92e0,0x81372020423ee40,0xc02049ca880409b9]) (q [0x10a7b2000,0x314de4000229dc80,0x386bea00050d7b4,0x60fe8001035b,0xd00024d97900011b,0x3f20012367e40006,0x6cbc8021419ea004,0x2807540009465e40,0x188cfc8000519b9]) (q [0x1862f4000,0x207e4000418f900,0xc3172000c103e2,0xe00fa8008801d,0xd0002803fa000500,0x7b400001bfe80010,0x1bd1f80c033a030,0x9006f4002100ee80,0x83c01dd01878033a]) Z Z Z) (N (q [0xc0081762060,0x102ce54c0205d884,0x8040bb1090081662,0x780102ec4080205d,0x8890040bb1570081,0x7625c0102ec49802,0x5d8818040bb1030,0x81662a20102ec55,0x40205d88b8040b31]) (q [0x30f01ed2001,0x803fa4003007f09f,0x8040fb9020081ff2,0x240103fa40c0207b,0xc8f0040fa9090081,0xe72780103ee40802,0x7dc890040fa90c0,0x81f725c0103ee40,0xc0207dc818040f39]) (q [0xc0211df200a,0x5025e4000404ec80,0x2009790201812b2,0x60c025e400e404f,0xc810108d590c0211,0xaf20047235e400ca,0x4bc8008409f9020,0xf013b20018027e40,0x3004f8848040979]) (q [0x1872f4040,0x308568003801dd01,0x4003ba020800734,0x61000ce8000431f,0xd0000c637a00008c,0x764000035fe40038,0x11f50804403aa000,0x88c7d400101dfa80,0x201df48000853f9]) (q [0x801830f4000,0x8061e808060c3d00,0x224197a0000226f4,0x3615e8000690b,0xc8000d6f7a00042d,0xaf400035ade40000,0xa9fc8000127f9000,0x19caf4000210be80,0x621bd0000831fa]) Z Z Z) (N (q [0x1a8af2065,0x102de4013c05fc81,0x9540b790010817f2,0x41e02fe40c3c05b,0xc800600bf1090081,0x6e27e0102ec40802,0x5f8890040bf1030,0x816e23c0102ec42,0x402059c810040bb9]) (q [0x501fd2000,0xa03f242418073c81,0x300ef9002681ff2,0x5efe40c7c07b,0xc800200f793f0181,0xef2040303de40c24,0x7b4818300f796e0,0x181ef2000347de40,0x4207f4810780fe9]) (q [0x209013b2007,0xf025e4008804fc80,0x2809d90039813f2,0x120c025e42418047,0xc848300879020601,0x3b2040c023e40818,0x46caa0300979002,0xa012f29a0c027640,0x9a04ec802e819f9]) (q [0x18eef4001,0xe1dfa800006afc80,0x243b790001077f2,0xc0efe400061db,0xc800783be9000087,0x7f200010eee40020,0x16fd0000838fa080,0x1042b40002057680,0x8200ee5010402dda]) (q [0x19d2f4000,0x8063e824060c3d00,0xd337a000421ad4,0x84cde800065ab,0xd00000117a000183,0xad400030b5e80010,0x12bd000003f7a000,0x1912f40003055680,0x673bd00020197a]) Z Z Z) (N (q [0x213015f2000,0x802fe40ca605bc84,0x80c0b79000028bf2,0x63e02de4200605b,0xc800200b793f0181,0x6f2040302de40c24,0x5bcab80c0b79030,0x6016f24c0302de40,0xcc405bccf80c0b79]) (q [0x142e5f2002,0x8067e4000628bc80,0xa1a779001434372,0x2800ee400b407f,0xc840080f79020701,0xfd2041603fe4002c,0x7fc80008e3f9090,0x101ef2121203da40,0x82407f4801100fe9]) (q [0x3a013f2000,0x107e424e804bc80,0x2441790002082f2,0x105e400b404f,0xc8003809e9000b01,0x3f2100202564081c,0x4ec8103809c9000,0x7013920416027642,0x40404ac848480979]) (q [0x44032f4002,0x108fa8002218f500,0x4431e21e0880754,0x3dfe82422019,0xd0104403ba003380,0x7745c1100ee80c22,0x19d00220033a170,0x880674261100ea80,0xf601dd0000877fa]) (q [0x5143b4000,0xa07f6400000fec80,0x125f90804830f4,0xe067a824040c3,0xd04008187a020703,0x1d40009061e808a8,0xc3d04934187a000,0x1031f4009a067a80,0x188dfc800011bf9]) Z Z Z))
def p10u2d4:=d5 E 8 894 44 (N (N (q [0x1a90173900000,0x417b1000007017e,0x9000104017e90001,0x4017c9000184017,0x69000800417a1000,0x11f817d900019f81,0x759003f00417b100,0x101817e90001818,0x1769000081817a10,0x9017e9023c80,0x40bb1033c8040b31]) (q [0x2e018040b3126018,0x40b3103310040b3,0x19f018040b310328,0x8040b31004f0040b,0xb1032a8040b31005,0x38040b31020b8040,0xb3117090040b3109,0x128040b31002c004,0xbb102128040b912,0x5090040bb1001c80,0x40b3102098040bb1]) (q [0x103418f900018,0xf81b7900000201b7,0x9000100c1b790001,0x8481b6900018349d,0x7900018341979000,0x841be900010781,0xbe900018781b6900,0x103547b90001835,0x4739000003403b10,0x103403f1000183,0x40371000103403b9]) (q [0x18840f6900010,0x600fe900018600f6,0x900010600fe10001,0x8600f6100220040f,0xa900050040fe9000,0x50040fc900000dc0,0xfe93f018040f3903,0x90040f690010804,0xfa9020f0040fa90,0x30f0040f29080100,0x40f3902070040fa9]) (q [0x2008108d1900009,0x1c8d390032804093,0x909128040919002c,0x40999250900409,0x9902098040999001,0x100409b913090040,0x9a90021804099909,0x980409290209804,0x989131100409a91,0x3218040989130c00,0x409a100049d80339]) (q [0x10183be900018,0x183b6900008183ba,0x102120040d920001,0x18bbd90000818bb,0xb10001090039a000,0x8bbd90000004b,0xbb9020081829b103,0x81829310001090,0x29d9001200429b10,0x1018c1d9000081,0x8c1b100040082979]) (q [0x4804d33900010,0x4d3990009004d3b,0x9000108802ba0005,0x4c03aa000504c03,0x8a0001888033a030,0x9848032a00218480,0x3aa000000507b900,0x100461b90009004,0x61a9000180461390,0x994803aa000014,0x803aa020988802aa]) Z) (N (q [0x1804177100010,0x417b9000600417b,0x1000180417390004,0x8041731001e00417,0xb1000100417b1000,0x900417a100170041,0x7b1004080417b100,0x180417b10001804,0x1731000b80417310,0x1280417b1000980,0x417a1000129017b9]) (q [0x3f8040b3100050,0x40bb100050040b9,0x1001b8040bb1003c,0x40ba109130040a,0x3102130040ab1000,0x40040bb103298040,0xb3109018040b3103,0x1f0040b310801804,0xb3100040040b310,0x2018040b31030900,0x40b3157018040b31]) (q [0x2068040fb103068,0x40f3100010180fe,0x900018180f690000,0x8180fa100040081b,0x7900010381be9000,0x897f900000009,0x7f900048081b7900,0x48481b690001048,0x1be900000281be90,0x281bc9000103,0x49cf9000030c1bf9]) (q [0x97df900001,0xb40fe900048280f6,0x900001400fe90004,0x8280f49000f8280f,0x4900051400fc9000,0x19680f7900018580,0xf7900040480f6900,0x19100f690001828,0xf4900040300e790,0xd7b79000000,0xd797900010840ee9]) (q [0x3f804093900050,0x40999001b80409b,0x9003980409b10906,0x40839020600408,0x99002a0040939002,0x6804099900528040,0x9390001004099900,0x400409390201804,0x919003900409b10,0x538040939020b80,0x4091917090040939]) (q [0x3310040d22020b8,0x40d32002c0040db,0x202128040d92001c,0x8040d320000818d3,0xb1000106003b2000,0x1860033200000048,0x1b109088040d2202,0x88040da22e08804,0xda203088040d221,0x7088040d22000886,0x3a200048183b69]) (q [0x18dc033a00019,0xcc03320004030023,0xa0000224033a0001,0x80521390001adc03,0x32000000553b9000,0x527b100019c80,0x332000b838032a00,0xb828033a000b828,0x31a00000f403ba0,0x5094039a000031,0x4033a001c848033a]) Z) (N (q [0x4848176900010,0x4817e9000002817e,0x9000002817c90001,0x3016f9000120416,0xf900018f81779000,0x201779000100c1,0x7790001848176900,0x18301779004080c,0x1779000008417e90,0x107817e9000187,0x81769000100417f1]) (q [0x2a0040b3100268,0x40bb100040040b3,0x903060040b310040,0x40bb1094e0040b,0x3108048040b31080,0x10040b3102070040,0xbb102070040ba100,0x70040ba10001004,0xbdb10000004bdb10,0x9010040b31090900,0x40b3102090040bb1]) (q [0x2008180fa12e008,0x180fa103008180fa,0x103008180f211700,0x8180f2125008180f,0xa1000c0040fa1002,0xd8040da102120180,0xfc924008180fa100,0x10900fc90012004,0xfa9000101837e90,0x101837c9000181,0x83769000081837a1]) (q [0xc84803a900018,0x64033900010640de,0x900010640dc90001,0x8640d69000c8040d,0xa100000a04179000,0x194517900000a0b,0x5f10000020517900,0x1403003b10004038,0xf6900040580f790,0x70580fe9000000,0x8c3f90000038e3e9]) (q [0x20f004099900400,0x40999000000441b,0x9000480441390000,0x8104139000000441,0x39000700409a9000,0xb00409b108010040,0x9190207004099902,0x700409890007004,0x989020b00409910,0x9010040919090900,0x4093902090040999]) (q [0x1a3b900040,0x380d6a000101859e,0x90000020477a0000,0x869f9000181921,0x6902060040cb2030,0x60040d3208010040,0xd3202070040da200,0x100447b20901004,0xd32031f0040d320,0x40040d32020180,0x40d322e018040d32]) (q [0xf828031a00050,0x4a192001e828039,0xa00050041f990000,0x41f99000000525,0xb100000051bb9000,0x1a64033200042180,0x32a0004264033200,0x20033a0001838,0x32a000185803320,0x4048033a000007,0xc033a0001828031a]) Z) (N (q [0x50680be100050,0x680bc102130680af,0x1030d0480b612601,0x8680b71000109816,0xf9001300c1779020,0x81417b100130041,0x7b10300814173100,0x10e017b900018e0,0x1739000400817790,0x103817e9000000,0x875f900048081779]) (q [0x18840b7900010,0x600bf100018600b7,0x100070040be10022,0x40bb100050040b,0xf100050040bd1000,0xdc0bf100040040,0xb713f018040b3103,0x90040b710010804,0xbb1020f0040bb10,0x30f0040b31090600,0x40a3102060040ab1]) (q [0x1018e3e909010,0x180f6902060180ee,0x9031f0180f690004,0x180f6902018180f,0x6903060180f69000,0x1a100f6900018191,0xf6902008180fe103,0x8180f610200818,0xfa90c008180fa10,0x3008180f29090081,0x80f213c008180fa1]) (q [0x1f409d900050,0x6809c9020d004099,0x9003d00409990200,0x8111d99000026c09,0xd9020c8040999020,0xc81809c919008180,0x9a100000642df900,0x400833590001064,0x1dc900010642dd90,0x100c3359000106,0x403b900010640399]) (q [0x1858095900040,0x3008790201830085,0x902060108c590000,0x4179000119408,0x5900328300879000,0x108408d900010600,0x9d9000106009d100,0x441790007004,0x9c9002200409b90,0x500409d900000d,0xc09f9001080409b9]) (q [0x80043ba900000,0xc43be9000005853f,0x9000400853590001,0x5853d9000100c53,0x59000100453b9000,0x1004539900018045,0x33900000d41fd900,0x193f90000038,0xd9e900000019bf90,0x20d979000000,0x199790000001a9f9]) (q [0x4038033a00010,0x459b90004038032,0xa0205038038a0207,0x447a2020700459,0xa900001f003aa000,0x4058033200070580,0x3a2000100455b100,0x455b10004838,0x32a0004828033a0,0x4a1b2000000,0x41fb90004828031a]) Z) (N (q [0x530040b3100001,0x9871b9000019870b,0x900001685bf10000,0x205b7900060045b,0xb102008180bb1030,0x8180b3100010900,0xbd900120040bb100,0x1f40bf9020d004,0xbb1030d0040b310,0x3d0040bb1000000,0x817f9000000c1779]) (q [0x42180b6900000,0x21657900019680b7,0x100000200b790001,0x8380b6900040480b,0x79000007c0b79000,0x19100b7900018280,0xb5900040300a7900,0x2240b7900019e0,0xb6900040980a790,0x1b080b71000002,0x1457900010840af9]) (q [0x103837c900010,0x5837d9000100c375,0x9000100437b90001,0x43799000900437,0xa900018043739000,0x8eff9000000ce,0xf7900001dc03b102,0x8180fb10300818,0xf3100000081bf90,0xc1b79080101,0x80f69000108c0fe9]) (q [0x2e0081809b101030,0x108fb10300818093,0x1170081809310103,0x108d31250081809,0x91000c00409b1003,0xb0040db102088180,0x9c90308818094911,0x81809a10908818,0x94911030108fc91,0x1008180981000125,0xc0dd90000a5c0db1]) (q [0x1b409f900048,0x2809590006010407,0x9000003040790007,0x3009c9090103008,0x5908010300859020,0x703008c900048300,0x879022a030085909,0x268300859004d030,0x9c90004ae818790,0x528300879000103,0x8d900018380949]) (q [0x1028039a02080,0x38038a0208058039,0x20001870033a0201,0x840031a000100463,0xb200018046332000,0x8d7f9000000cd,0x7790000004d7b100,0xe04403aa0008804,0x63a20000044d7e90,0x7077ea000004,0xd5e900000703be9]) (q [0xd277900000,0x881f9000000c817,0x9000106081f10001,0x86081710000000f9,0xea00000041ff9000,0xf828035a00050041,0xfd900000041fd900,0x1910033a0001828,0x35a000000c6f7a0,0x108402ba000188,0x4033a00048055539]) Z) (N (q [0x10700af908010,0x400b5900010280bd,0x902080380bc90001,0x40bdd900018700b,0x7902018400b59000,0xe0040bb102080040,0xbb102080040b9103,0x80040b31000e044,0xbe900080ec0be10,0x428040ba1003300,0x40bb100330040ab1]) (q [0x901be900000,0x21637900040380b7,0x900010c80bf10004,0x380b6902050380b,0xc902190380be1000,0x103875e90000020b,0xd7900048380b6900,0x1b40bf10004828,0xb7900000141ff80,0x48280b59000f82,0x80b5900050141fd8]) (q [0x8010400f4900010,0x280fc902080580fc,0x900018700f690201,0x8400f49000e0040f,0xa902080040fa9020,0x80040f8903080040,0xf2900010c40fe900,0x18c40f6900008c4,0xfa100050d40fc90,0x3040fe9000005,0x837f900040083759]) (q [0x18417908010,0x180959020701809c,0x9000108c09d90901,0x180959020601808,0xd9000101809d9020,0x1818095902030108,0xd590032818097902,0x81809d10200818,0x9990c0081809b10,0x9008180931020081,0x809b102008180991]) (q [0x2891e900000,0x2891c90001848916,0x9000100491b90001,0x8049139000035441,0x7900040380959000,0x10c809d900040380,0x949020708c09c902,0x1903809c90004058,0x959000705809d90,0x705809c9000000,0x8415900048380949]) (q [0x48043b3900010,0x43bb900170043bb,0x900018043b39000b,0x8043b3900098043b,0xa9000004055f9000,0x20155a00000081,0xfd9000104065ca00,0x104059c90004040,0x2d5a000104055d90,0x18402d5a000107,0x2ba0801040031a]) (q [0x4838186a00040,0x38186a0004a68186,0xa000003161e90004,0x8311a79000000d23,0x7900000212379000,0xc5579000000cd,0xb7a000000c1f5900,0xd25790004218,0x186a0000020187a0,0xd9179000000,0xd697900000216b79]) Z) (N (q [0x18040b3100108,0x440be900088600be,0x100001ec0bf10908,0x8040b3102088040b,0xb100338040bb12e0,0x88040bb103088040,0xb3100440040b3117,0x88040b311308804,0xba1003d8040bb10,0x10ec0bf100018e,0xc0b71000f0ec0be1]) (q [0x18401b6900080,0x3403a1000000095e,0x900010344fd90000,0x1384ff900018344f,0x59000689c03b1000,0x244f7900000084,0xfd9000009c19f900,0xc4f59000009c,0x3b900010340de90,0x18340d69000680,0x40da1000009c0de9]) (q [0x18051f39020b8,0x40f3917090040f2,0x9002c0040fb90212,0x8040f9925090040f,0xa9001c8040f39020,0x98040fa900110040,0xfa903098040f2900,0x116c03b9000196c,0x33900002ec03b90,0x4cb7a9000805,0x80fe900010700ee9]) (q [0x2e08804099911008,0x108f991708804091,0x913088040989003d,0x8040999000107008,0xd9000e00409b9020,0x8004099900010c40,0x9d900008c409b100,0xe04409c91008804,0x98900088c409c90,0xd4417900070d,0x409c900040d40959]) (q [0x100429b100170,0x429b1000180429b,0x100018042931000b,0x8042931001280429,0xb10001050c1d9000,0x850c1b100000015,0x7f900000681fe900,0xf828354a0005068,0x1fc900000681fc90,0x1828354a00001f,0x403ba00000055db9]) (q [0x2fc31e200088,0x6081e1001084403a,0xa00000015bf90011,0x4403aa00000055b,0xb9000008477ea000,0x8d5f9000000cd,0x5790000078d5e900,0x583bf90004830,0x3a7900000843be90,0x603be9000006,0x3be1000f0043ba9]) (q [0x5859f900050,0x382dca00190382de,0x2000705859e90000,0x205579000003855,0xf9000003855e9000,0x893f900000012,0x9f900000241f7900,0x2929d90004828,0x1f59000007c1f590,0x1401fd9000002,0x41f5900002841fd9]) Z) (N (q [0x110040bb113090,0x40ba103098040b3,0x100218040bb10909,0x8040b2102098040b,0xa113110040ba1030,0x98040b2113218040,0xba100000e0f1a900,0x489870390001098,0x70b900040e00b390,0x1300c7139000480,0x40b3100010040bb1]) (q [0x683003b100018,0x3403390004834033,0x1001e03403b10001,0x3403b1000903403,0xa1000693803b1001,0x703403b100018340,0x3b10001834033100,0xb83403310012834,0x3b1000983403a10,0x701be9000104,0x1be900010401bc9]) (q [0x20b0040fb100010,0x4e3b909010040f3,0x909090040f290209,0x40fa900050040f,0xa900050040f89001,0xb8040fa902060040,0xeb900268040fb903,0x1f0040f390004004,0xf3902018040f390,0x3090040f29030600,0x40f392e018040f39]) (q [0x11d8039900091,0xd803b9000885809d,0x9020880409990308,0x804091900010ec09,0xd909088300859003,0x383008d900003000,0x9d9001084409c900,0x886009c90008860,0x9c11e0880409890,0x1ec09d9090880,0x4091900338040999]) (q [0x103829e900000,0x92bf90004808297,0x9000103028f90001,0x8f82979000002029,0x79000100c2979000,0x1830297900019882,0x969000100429f100,0x180429710001004,0x29b9000600429b10,0x18042939000480,0x42931001e00429b1]) (q [0x2084c03aa00208,0x4c038a000404c032,0xa0309888032a0011,0x10c03aa000980507,0xa9020986003a2030,0x9860032200218600,0x3a2000980481a102,0x980461a90011004,0x61a9030980461290,0xc00461a1000004,0x455f9000000195f9]) (q [0x8e1f,0x9000002059790000,0x899f900040281d,0x4a00010381fc9000,0x4038476a00010386,0x9e900040c81d6a00,0x102865ca0001038,0xe1e9000403859690,0x102859c9000108,0xc59e9000103899e9]) Z))
def p10u2d5:=d5 E 7 549 51 (N (N (q [0x30082e6,0x20020041005d2400,0x8140be4800001,0x4075c90000030e0,0x2ed20008061005d2,0x4000070020bd0800,0x20800417a1000410,0x82f02000c20010,0x5c840011f8020bc8,0x80033f0041711000,0x4010302f42000c02,0x605c84000008480,0xbe480001200417a1]) (q [0x31381a9,0x200004e010368400,0x8480de4800012,0x3403a100100a070,0x169200081c0507f2,0x40c81c05b0800,0x2050c80bc1000008,0x70ead20000040a1,0xd7240000240a0fbc,0x9050141f58000,0x1f0283eb0000006,0x6d02dc400000c0a0,0xfac0000001f00be1]) (q [0x3d0081f5,0x200284a0103e2401,0xc848020794800211,0x40ea9000622008,0x1e52000004132dea,0x400000c265b94800,0x40280f49001010,0xb01e92000004103,0xf240018402c07a4,0x80020e0040ea9200,0x4100081e12000814,0x103e24208058020,0x7c080030e0040f29]) (q [0x5c03008526,0x2000cc4010a48400,0x105c02149880002c,0x429b1000425008,0x5322000072010a4c,0x40010042860c8800,0xf8681f49000003,0xd03e92000000015,0x5ee400007c1448a4,0x8000018289149000,0x678827200201c,0x2302524001038680,0x4e40008190380949]) (q [0x2260076,0x20020140e00c2800,0x1038020fc4800807,0x4472200040e008,0xd34200201c01164a,0x4001028022cc4800,0x20088c59a100040e,0x2600742000010011,0x54c4000038022ad0,0x80000100493b1000,0xa5362000012,0x107ce4000000ea0,0x1dc8000050052991]) Z Z Z) (N (q [0x63e0082e6,0x20000100105cc400,0x100c020b98800309,0x41721005c03008,0x2e620204060105cc,0x400105c020b98801,0x7090041721000058,0x82f6200084a010,0x5e44012848020bd0,0x80001c8041731000,0x4130082f42000044,0x105e8400184c020,0xb9080000100417b1]) (q [0x192ad,0x20000004a00e8400,0x89c276c800001,0x9384f5900040d138,0x72200009c2700ec,0x40018344e0188800,0x109c18d9000000,0x409eb2000006270,0x65640000084e01cc,0x80001383003b1000,0x3138063200081a,0x103684001834020,0x69080000109c0dc9]) (q [0x10160081e6,0x20000046100ec400,0x380271d4800001,0x2f803b100120a008,0x1e520000025003e8,0x4004828020784801,0xf050040f09001401,0x2801f0200f414010,0x3e24004048020794,0x8003050040f09000,0x6370081e52000006,0xbc00cc400b828020,0x7948017050040f09]) (q [0x18008774,0x2000802062ee4400,0x8025dcc800212,0x42991000401031,0x83220000100e0a5a,0x40000001c95f4800,0x20600428b100060c,0x85262002004010,0xa4c40010380214d0,0x8000010052bb1001,0x2020085262000c7c,0x10a4c4000020021,0x4988002018042931]) (q [0x2051c39,0x20000000e57da400,0x20142ca4800004,0x8c5969000008071,0x32d20000040a2672,0x40000382c0fe4800,0x505859c900000a,0x70ab920000640e1,0x57840000001049bc,0x800004a841e59000,0x9062c0d200003e,0x107d6400000c020,0xfac8000040045939]) Z Z Z) (N (q [0xa0583f9,0x101205da400,0xc140ba4800001,0x884176900040c008,0x2d62000c180105cc,0x4004008020b98800,0x20700417a1000002,0x8eb62002404010,0x5cc4004848020b90,0x80020900417a1000,0xa0082f42000014,0x105e040000dc020,0xbd080024080416b1]) (q [0x4a12068074,0x20000720d00cc400,0x104c1a01d0800011,0x3403a1000613068,0x6420020041006d2,0x4000008140de4800,0x104097c9000003,0xe036d2000806100,0x6d240000701a01d0,0x80020803403a1000,0x4100680702000c20,0xd00c84000000044,0xaf480000000895c9]) (q [0x4030c8063,0x2002004190352400,0x83223e4800201,0x8640d49000419008,0x1b42000832010360,0x4001864020690800,0x20c379000003,0x3681ed2007c14010,0x3d24001910020794,0x8003050040f49000,0x31b81ed2000842,0x103aa4001884020,0x7948008070040f29]) (q [0x33af,0x200001006165a400,0x1034bc800807,0x40d22000401030,0xb3420000100111cc,0x80000080234d8800,0x3008192121000401,0x31a722000004012,0x6c400000c024098,0x8009008183b21000,0x401030774200b802,0x60ee840018040c1,0xd908017008183b21]) (q [0x40381f49000,0x8070d2d2000010,0xa19528000008640,0xfe4800004038e169]) Z Z Z) (N (q [0x8200e008170,0x2000820012f64400,0x1870020598840308,0x40b1100001c1d8,0x17c20008480102e4,0x40001f40205d8801,0xf050680b4100060a,0xd0168200084c010,0x5ac401300c020b98,0x8000040381769000,0x90502ed2000000,0xb07fa0000024140,0xba480000f8281749]) (q [0x412068074,0x20000140d00e8400,0x281a01c080001b,0x83403a100040d270,0x5620001860d00ec,0x40018f81a0198800,0x40340331000403,0x680662000c240d0,0xc840018349c0198,0x802e018340331000,0x4170680662005c24,0xd00c840001601a0,0x1d88002128340391]) (q [0xb82201030130,0x288040c0423e0570,0x88040c048080110c,0x409810004014b8,0x1b220000fa010266,0x400026c0204cc800,0x4d81809c9083201,0x301302000000024,0x3d64000020320ea4,0x8000040642d59000,0x30c85ab2002004,0x1900c640010641c0,0x1c480020c8580391]) (q [0x20083f3,0x2000820011662400,0x40402c0189000208,0x45591000002009,0xaf620000060135cc,0x4000000386af4800,0xe0043ba9000001,0x18877420000002a1,0x4fe00000202c29ac,0x8000010a853d8000,0x30b0a6b2002004,0x114c64001058022,0x9c88002018045319]) Z Z Z Z) (N (q [0x8213008174,0x20104260102e0400,0x404c020590861311,0x40b21004443008,0x1742000006383c4a,0x40000204c381c800,0x40040b31004411,0x817420000423b0,0x2f840000201405ac,0x8000010141fd8000,0x4101901782000838,0x102ac4801040020,0x5888002050040b91]) (q [0x9050369,0x200003e0a06d2400,0x1436e4800004,0x481b69000003050,0x36920000062106da,0x40000081a01d8800,0x1834033100040d,0x600562000c1a0c0,0xcc40040081a0198,0x80020703403a1000,0x22580762000000,0x4b00ec40048081a0,0x1988009090340321]) (q [0x1030826,0x2400802060244420,0x70040c04c0800200,0x88c0991240401030,0x1222000802060264,0x42018040c0488841,0x7008180911080206,0x211a22019402060,0x24c402c0040c04c8,0x80020c0040991000,0x4760081b22104402,0x6026043088040c0,0x4809211008180901]) (q [0x41008c31,0x2000c4401184a400,0x10600230d080030c,0x461210000000c3,0x2fc2000000bf2078,0x4000000426af4800,0x108043ba9000022,0x87752000000080,0x7d640000082070e4,0x80000104099c9000,0x8080aab2000004,0x1024f2400000c202,0xaac800004028031a]) Z Z Z Z) (N (q [0x2e0e008164,0x2005c140102cc400,0xb82802058880001e,0x8040bb1001425008,0x172200018a0102cc,0x401c848020598800,0x2110040ab1001413,0x81742002826010,0x2e04001888020598,0x8613090040b21008,0x6120081742004ca4,0x102e84000148020,0x5d08413110040aa1]) (q [0xbb0081b4,0x21090020603e0400,0x10900207c4800801,0x183749000002118,0x6f92000806060dd2,0x40010040c1bd0800,0x2008183781000601,0x306e42000802060,0x3e840018040c0790,0x8000040381b69000,0x412ef2000000,0xe25fa4000024140,0xdb48000000006de9]) (q [0x82622008111,0x2010426010262401,0x110c0204c484130c,0x40981008618008,0x1302000000d200ce,0x40108440204c4802,0x208804098900041c,0x81132000802310,0x264400e0440204c4,0x8011008c40981001,0xe0301292000010,0x2302564000008680,0x4ec040c008180891]) (q [0xa008c31,0x2000c2401184a400,0x4c02acd4800009,0x804b3a9011441098,0x614010426012ce2,0x400004c0259c4800,0x32084c030a000022,0xa0f520000a4180,0xe880000600283d0,0x80020980481a1000,0x61300902420000a4,0x1186a4001088023,0x5480002080461a9]) Z Z Z Z) (N (q [0x120e008164,0x20024140102cc400,0x40a0fd8000905,0x40b11003e0a008,0x162200f4140102e4,0x40050040a0fc8000,0x8430040b21000008,0xaca62000c1c010,0x2c84004048020598,0x80000f8040b31000,0x60a0081622000c6e,0x102cc40019e0020,0x5908008130040a31]) (q [0x4011181f4,0x20008020638e8490,0x10040c0790863e00,0x8180f21001001030,0x1e42100c020603c8,0x6e018040c0790800,0x3008191f21082e01,0x301e42016002060,0x3e842128040c07c0,0x8039008180f21000,0x4180081f42000c30,0x103c8400116c020,0x6d080032d8040d21]) (q [0x120a008123,0x200001801100e400,0x183802048480030b,0x4091100000000b,0x1e72005c1c010242,0x400b82802048c800,0x44139000465,0x8103200007a010,0x266400108802044c,0x800a098040989008,0x6120081312000026,0x1104a4009948020,0x4c48000290040989]) (q [0x170083e7,0x20000ac0a00c6800,0xb828020f8c80000b,0x8041f1900000000a,0xa37200004a0107e6,0x40000e414018d000,0x58d3900000a,0x9a732000026010,0x7ea400f828260185,0xa098041f89000,0x130083f12000c14,0x1300c28000048028,0x3d480000500461a9]) Z Z Z Z) (N (q [0x10283fe,0x7c140102d4400,0x50040a0fe8000322,0x40b3100060a008,0x16a20000063702dc,0x4001084020558800,0x3108040b3100100c,0x81462000112010,0x2cc4004038020598,0x8008070040b21081,0x40e008170200081c,0x11d6840001f0020,0x5d0800004004bd31]) (q [0x806100081e1,0x20008023103e8400,0x1804620790800004,0x3837490000080b0,0x6eb2000006160dd6,0x4004008021b8c800,0x2070043789000416,0x86f22000806010,0xdc64000008ee01d8,0x8000019dc0331000,0x81181ed2103002,0x603a843060040c0,0x7909002008180f21]) (q [0x640e0b0138,0x200241c0c0212400,0x403818042480094d,0x300849000000002,0xe2f20000007c0272,0x400108402044c800,0x2e0033900100e,0x8123200201c010,0x24242070044604c0,0x80003e0040989001,0x16008122200382c,0x102604000008022,0x8c8009070040909]) (q [0xa00aa33,0x20024140107c6400,0x7c020f8c800000,0x9401f9100003d008,0x3f320000147500e6,0x4000024020f8c800,0x508041f99000075,0x83f32000006014,0x8cc4000020029198,0x8000018045531000,0x30083e32000006,0x1494c400000c02b,0x4988000018052731]) Z Z Z Z))
def p10u2d6:=d5 E 6 177 53 (N (N (q [0x4,0x48020b908000c14,0x105c04000637008,0x2e42001705004172,0x1000b828020b8080,0x7a0105e840072,0x120082e420003110,0x417210000020140,0xba480000040b07f2,0x2004100082e0200,0x205004178100010,0x40023ac08000c380,0x105c840806100082,0xe020002120041781]) (q [0x4,0x40022a888000820,0x124e04000008150,0xa6b000000112453c,0x8000000c5429ac00,0x202c0114c440004,0x1150a7200008008,0x1859210000020023,0x498800201c010a48,0x400000e00a574200,0x8070d0094808070,0x446048081038023,0x40260000a4180081,0x3020000040d00958]) Z Z Z Z Z Z) (N (q [0x200a0fac0002014,0x102c44000401028,0x3f2000000482c1f6,0x800000000033f400,0x24140b07d200000,0x1f0583e900000000,0x2867c8000000c160,0xfa4000201c0105c8,0x400120a0082e4200,0x82c1fa000048,0x28020b808007c140,0x105c04007a0a0082,0xf02000a0082c1f80]) (q [0x5c14758c800002e,0x7507c64000039008,0x3e32001f098041f0,0x9000184c020f8480,0x7c1401184240006,0xa008c212008a098,0x4b309000184c025,0x9848000030015668,0x4000052009034200,0x8a20804610900019,0x402308480000101,0x24d240000080083,0xe320002081300381]) Z Z Z Z Z Z) (N (q [0xf,0x8040a0f88000f402,0x507e40000601028,0x3e200017008141f3,0x2b0280205888b,0x828020507c40004a,0x10283f200039050,0x40b1100098040a0,0xfd00f828260102c0,0x42826010283f0006,0xa098040b0100098,0x40a59d045104260,0x102c050426010296,0x7000641098040b01]) (q [0x20640fa48000010,0xa38524000000073,0x5ad2000004028994,0x90000038540fe400,0x201c0107c240010,0xe008d2420000070,0x55f290004028022,0xc848002002231648,0x400100e260064200,0x205130038100000,0x2002499880025420,0x1078640000000b9d,0x67200002b0041f19]) Z Z Z Z Z Z) (N (q [0x1,0x9c0206c08000c4e,0x103404000424068,0x7020008070141f4,0x800040286405a080,0x8640507f000000,0x8050ea920000010,0xe81fc8000f8040a0,0xfa80000c020507d4,0x20140e008160204,0xe008141f8000040,0x38023a9080008140,0x11d6040012010283,0xe60120a008141f10]) (L 0x392d69) Z Z Z Z Z Z) (q [0x1,0x8881a01908000010,0xa06d24000008081,0x2e92100208034030,0x100010281a01c080,0x8204b00e040006,0x1c06806420403080,0x3403010000020044,0xaa48000000021b72,0x40000020192a9200,0x112803a100000,0x89401c080000064,0xa00c8400064e1380,0x6220003138300311]) (q [0x4,0x381a01908000010,0x4b00cc400000e258,0x742000905034032,0x100000006c01d080,0x24140d00c04003e,0xa06806020000050,0xd80381001e8281a0,0x1c080020240d00c8,0x400060a068060200,0x31b8340321000b8,0x281a01908005c140,0xd00c0400003d0680,0x7420039090340321]) (q [0x1c,0x8280207848000010,0x1030d2400100a008,0x1e1210100b0040f0,0x10001040c201c080,0x201c010dc240010,0x160086e220008008,0x8c0f210000020461,0xba48400802060dc0,0x40004011186f0204,0x300818370100000,0x1236b480000120,0xa1b5240000000f8d,0xa9200000000c6d49]) (q [0x807,0x40c04808002002,0x23024440004011a0,0x1320009b00818098,0x100000010e16ac80,0x48700c640010,0x19070061200080c8,0x58031100000090e0,0x6a480000101911d2,0x40000020c8d39010,0x20c8040d0100010,0x640223c08100c320,0x1034040000083080,0x6620056050040f09]))
def p10u2d7:=d5 E 5 59 53 (N (q [0x3e33a40000000,0x319d20001201058,0x3e4000000000467a,0x905004160f8000,0x7c020b07c00007a,0x10583f000000050,0x467800001804160,0xf800005c020b07c8,0xac0a0082e022e,0xa0082c1f0000000,0x20160fa400000000,0x219f2000100a0082,0xe0200020082c1f80]) (q [0x86c01c08000806,0x4a00c04001032028,0x3e800000040e81f4,0x808070040a0f8000,0x2014011d4040004,0x11d03f000056008,0x141f10001c8040a0,0xf880f84c020507c0,0xc26010283e0114,0x1300814b30003098,0x40a598000020020,0x507c40000000048c,0xed00000048286748]) (q [0x4,0x640223808000832,0x11a600001010308,0x60200080088c370,0x100000246c019080,0x24143600c040000,0x1f1b0060200001e8,0xd80381000000c6c0,0x180800002e3600c8,0x400ac0a068060200,0x17050d8030100040,0x281a018080020204,0xb00c04000000040d,0xa920008011280301]) (q [0x1c014b4840010,0xa26006020008080,0x493010000020922,0x9a400020022a14c4,0x401248a70000,0x7258094808070,0x468048000020023,0x4024400000080c8d,0x2900002438040d01]) Z Z Z Z)
def p10u2d8:=d5 E 4 17 43 (N (q [0x1c014b012002,0x32011a40001586c,0x18080040d803011,0x11d03e00001201,0x19c8048280233800,0xf8046700003d00,0x8cf0000060119c00,0x5c023390560082,0xc1f002e0a008ce00,0x819d2040041,0x60f8000010046780]) (L 0x8009245300) Z Z Z Z Z Z)
def p10u2d9:=d5 E 3 2 34 (q [0xa,0xc0119c0040046700])
namespace Cp9u3d7
def R:=l0 B p9u3d7 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d7 i n:=d4 jc ok
theorem a0:R 0 1 0x143=true:=by decide +kernel
theorem safe:∀ i t,p9u3d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R:=l0 B p9u3d6 p9u3d7 1 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d6 i n:=d4 Cp9u3d7.safe ok
theorem a0:R 0 7 (p [0x14301e,0x860380e03e4e8743])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R:=l0 B p9u3d5 p9u3d6 7 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d5 i n:=d4 Cp9u3d6.safe ok
theorem a0:Q 0 [0x1208200e02419c00,0xc7200c841031a41,0x4cb21bd9400380e,0xc6c0392000024024,0x480924a24c80ca6c,0x9665649309264262,0x52004b2232592492,0x6124920001991911,0x924b263249249249]:=by decide +kernel
theorem a1:Q 16 [0x19751205c07,0x98c017740ba01f1d,0x8d80f25974964c6e,0xc49984a259749259,0x4896492492492494,0x104894024cba9324,0xb44b29b249245249]:=by decide +kernel
theorem a2:Q 32 [0x143399cc58d8a28,0x8080329b2496492,0x49809249807d9099,0x5ecb2c897882525,0x69240c6eb2994631,0x5949200bc13ba0bc,0xf82703e07f57f34,0x24492a3a4928008,0x94994dba4b2e932b]:=by decide +kernel
theorem a3:R 48 6 (p [0x28b4f4c5,0x59eca4b3c9448249,0x2613431417817141,0xb8a01b827741b81f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d5
namespace Cp9u3d4
def R:=l0 B p9u3d4 p9u3d5 54 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d4 i n:=d4 Cp9u3d5.safe ok
theorem a0:Q 0 [0x4c8c9c36d8,0x228e476db9d22db6,0x3e4ec0138264c22,0x380f8470d26d225a,0xa209f2cb2c881fcb,0x225e5b9591cb611e,0x11f3900c0868401a,0x681000680a206804,0xc102276004270006,0x9b6031a061808c00,0x1054034034080d40,0x810010101a00811,0xa02a0086801441b6,0x12488101040b182,0x14202f041088212,0x49228005c9082a80,0x182082a4a410595d,0xae069a0002e308c2,0x108c0010030003e,0x4000b80530821820,0x7b4114504163de00,0xf843093b0803e684,0xe124c8e00e268749,0x85db64b54407e11a,0xcb2c8807cb225e59,0x1ef2391d8978064b]:=by decide +kernel
theorem a1:Q 16 [0x805749041244,0x490414402b8011a,0x8908e10469309810,0x805700208d41052,0x124823a4884f09,0x240924944a449380,0x492490474c3f5ac9,0x625a5164926503fc,0x24823c8d6593291,0x5908f2da88f2223c,0xdd1451469bb6c4e,0xc30260c868a6da69,0x2276001f884e000,0xd32381b818dd3483,0x1192883f91b24a2,0x8a20dd1d977b6467,0x791c8a39154fa4c8,0xe4423421154a405e,0x2086c10202242000,0xd004484204080,0x8d34448944a4192,0xa02f4ea651290711,0x24a0c9e1924928d3,0x612492e93c377d64,0xe773b09476467791,0x823d919da2234518,0x619b6272d86dc827]:=by decide +kernel
theorem a2:Q 32 [0x2499,0x412499d43a82425d,0x64a80924950000cc,0x884fa8da08e4f2b1,0x428c25c3a104c88c,0x9244bc6e160ff9c4,0x47b2632492492490,0xbf1bd4dd106fb9d8,0xe10e4e50011f9d27,0x9a618588e10fb62,0x5cdb64b54447e25a,0x65659110f965908f,0x23da28e470a23d84,0x6900024c87f08235,0x2000c60678104008,0x2041de0821104104,0xc5d298a928da51b4,0xca6524c87f0820be,0xb009249128944a4a,0xeb23c4a651283b92,0x4ea4b0f249251a69,0x24eba86f24975360,0x670be0603667864,0xc6d92636c92c92c8,0x5f6712c3d24533b3,0x2239333994840c00,0x8d08909e1046a000,0x48c460410002b810,0x3000000890100480]:=by decide +kernel
theorem a3:Q 48 [0x3249,0x24924c4ce7b9469d,0xcec7087000356a10,0xd020bf00008202,0x1352222400a40d40,0x804224044004290,0x904220a494c805fb,0x3228ec9212493095,0x9c4c929921924d0,0xc82492402dd3b897,0x46005b8c4a22dd16,0x494514694765dec8,0xe476450ba391c8e4,0x51789cb61b0af11e,0x494c9c36d8228e17,0x614fb6db08758951,0xaf989104c8e14e2,0x986d92d5115f965,0x964453e423cb2c8e,0x4708d1d917b08f08,0xf94804a209009041,0x7b8010a12444f841,0x1a800169a2082024,0xbdc6202b8c56285]:=by decide +kernel
theorem a4:Q 64 [0x329b249249,0x2491ae73dd3469dc,0xe00fb100010003dc,0x400090778000df01,0xd8dc750f71cf30d7,0x4037501de39c0d99,0x3992732592592591,0xcece2516994532ce,0x659676d9d4da037d,0xd7980d993992736,0x498db24b24b235d9,0xc49ef49142b2cecc,0x88d9d9925871d450,0xcfc31f138619e094,0x467b24a28a34a3b2,0x2f647228ea51451c,0x8a28edb22a9c9ce8,0x4863825118e53649,0x4514694765ded91a,0x72391451472223c8,0xec880391c8a462a3,0x6050236240026dc7,0x441000196590c89c,0xc39ca49e49e49159,0x4a2673e45bf3888f]:=by decide +kernel
theorem a5:Q 80 [0x11,0x2482505024c924b2,0xca659261303447d9,0x759459a666696633,0x8fbb80c0006c016,0x6001404911700440,0x14d460810029016,0x6000000120224101,0x484104c889254a48,0x91709040924944a2,0x50b9249254a29a17,0x49941ac944ce4932,0x43d644ec087e04a2,0x43d9151451a51c8a,0xef228fad14514511,0xb22234723b12eba4,0x1e61ff96c41c3a36,0x65224839ce1633f1,0xe456492492492491,0xce73dd3469d8ee70,0xab21feec43324b44,0x8ff39c2c63f203f1]:=by decide +kernel
theorem a6:Q 96 [0x276,0x5bf4240c0688a25,0x9c4036c0004dc944,0xb7b24a28a259d1c8,0xaef228fad1451451,0x8a3b2223991d897,0xa09540904a082080,0x800104a806aa032,0x57c2082a51c20820,0x9946a00036000014,0x5115700480014d9,0x1c10265964e6a5d9,0x2592592596490c92,0x57d13f659459d996,0x7464949929c8cc64,0x264abead91491591,0x5965929ec8a2b2ea,0x51c9f804ddd8732,0x4527e4eafe68bac8,0xa892f26ee1c9798c,0xd8036c00280a2,0x24e0091002aa8c10,0x20004942830ab004,0x8420040801155444,0x9252120e72980be5,0x28917849dd2786e9,0x28ba8bb0947228ce,0xd14608f2289ed19d,0x92d146768a30c451,0x46490c92481d8201,0x1a2a4464762247d1]:=by decide +kernel
theorem a7:Q 112 [0x2662974c8,0xd9399cce6cc6c51,0x50a6364944a65128,0x3c92492492492492,0x49399cc96735dc6c,0x514514bf814e673c,0x63628aeba5fdd0e8,0xa2ba7374e628aec6,0xc51656ca145e9c2c,0x5858a0014523918a,0x181404000844806,0xd802208002800177,0x805980200044808,0x240005dc2002499,0x100000029148a405,0x745dc0a017708041,0x2a02640100010011,0x291273469245f921,0x3c9cda1632894914,0x6446224a849d1445,0x2454454514451494,0x9281944d2c9cc9a4,0x908e4d2856536e92,0x47ce7d319f9b2de2,0xb24924c04924fce6,0x8d28d28d28967445]:=by decide +kernel
theorem a8:Q 128 [0x324b,0x428a2e6f1c456492,0x49260a2e151a763b,0x1c2e34e1040447c8,0x99f111116036c000,0xc88c934f1b8596fe,0x7115924926124926,0x1e378cfa259f73b1,0xc2a4932ea50564e6,0xe9cd98d8a2a15208,0x197491e714564af8,0xf789b21fc5150a00,0x31842a01a2ae5389,0xa0ee850190820634,0x820c9e7653290a29,0x4fa99ef89ea1bc51,0x419714528e3bf131,0xe2bb4364514e6731,0x6362ba65c527e39c,0x530ee8063cc3884d,0xf667864c6c964964,0x964c3b38961e8dfa,0x2832cecb33b12f48,0xbfb2cb2ca0f24e67,0x339931b145145145]:=by decide +kernel
theorem a9:R 144 9 (p [0x1452,0x390bdd00c0a00400,0x180182ee236b102,0x8082085445d12747,0x950b428082252485,0x151a51e5113e28a8,0x500006bc2150aa9e,0x9f29e3a140499640,0x42a15524f2b142c3,0x5e28a2d3d3d9c476,0x51228a47c838a69c,0x535e4a241249228a,0x8d28f4c515133f85])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp9u3d4
namespace Cp9u3d3
def R:=l0 B p9u3d3 p9u3d4 153 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d3 i n:=d4 Cp9u3d4.safe ok
theorem a0:Q 0 [0x4ec24d3678c2f,0x1057c405f1270926,0xd84d0e9343263882,0xc1e0e20827838820,0x1e0e200341a682fc,0x35585f10800d0,0x6c001a0d108341aa,0x2068341b2c72113b,0x6a30630960d4a83,0x41a682f8341b0db5,0x7bc1aa506834d00d,0x68800341a0d0100,0x2a1440d0015e08e,0x308d3417cd36d365,0x35534d36d365355d,0x9dce565ca6a73aa6,0x827da0bb559409d8,0x292a0d9539d00,0x492a0d9539d4a0,0x54a9506ca33401,0x81621401544a259,0x510415da606c0820,0x8278008243041041,0x4100137204105c6,0x820105804d00107,0x1c0e041a08b4d361,0x350669a08e69a6c2,0x6a0cd03f34d86141,0x9a3334d9dc27b855,0x418341a0d06c3611,0x98342a0d00d340fc,0x811aa8540080015,0xa20db01d74409dd,0x3b05d74378174195,0xd366041041041055,0x4d8cb04105c6086,0xc10d82a82686c670,0x106105836820820a,0xa082c0000df04a83,0x52a05000642575c4,0x1a9502aa28092575,0x2f06a141aa80d14,0x9510a45817638979,0x17850001b803d358,0x95821081700a000,0x163040281040809e,0x8210441317405c5,0xdc001a6162214,0x3028008588855a0,0x50102817280f8850,0xa210580c10562215,0x68141c410d8201e0,0x8aaaa05e0b027b55,0x955955b41603f6ab,0x2ab6b955b6594172,0xab286ed643007b55,0x1e2022c0020401a,0x5b45000b50001a0,0x5b4501452802836d,0x1c825108305b050,0x2c2922d2c02f8d6b,0x2caa15204100f056,0x409a85cb205e96d0,0x758546ca030502f,0x20da08ba5d2e165]:=by decide +kernel
theorem a1:Q 16 [0x88219f06c0820863,0xa0083682082a020e,0x40821b05030c06d0,0x41060381964c2505,0x2c1c88217ed3036,0x41042dc00412182,0x8208208578009b9,0x2082e30410082c0,0x26830104d7a4c082,0x5045a92291851a8,0xd28d814e9275330b,0x6c27d1a8d28d41d4,0xe2472283e184ba35,0x1a51a8319c48ced1,0x8519da30a28c5519,0xda2aa2834a18427d,0x2886a8d06a4a290a,0x36119840d524851a,0xca84290c85d82234,0xd06c959650683097,0x53f41da830da0e06,0x237186ed9579c372,0xdafcf2dae35e7718,0x47b8f76e3946633b,0x6d2186ddd3b05d77,0x3b0e341766041041,0x6104d0418cb0410,0x41841841a410dc04,0x10d830820b8c1861,0x86832820bba760ba,0xe86f3b8195d36604,0x104104105504d8cb,0x4105c60b8dc611e,0x82a82686c670104,0x360c20da0830c301,0x55041694ed28a42,0x68cd1a0a0928a424,0x35974684016a4909,0xd65d1a0a94296c8,0x418202aaa0ab15de,0xad01584810f01071,0x9cc98c077492894b,0x4235042508549171,0x49088008602042a,0x49669e90404020c8,0x20201041041fe030,0x165a041064101041,0x7180da083cc06d0,0x45a0838822d04106,0xfd976084393a3dc8,0x2c8381b72a0820fe,0xda0ca0836820836,0x82a83ce941041c0d,0xa0eec1b41b41b79e,0x41b74b2832836836,0x8243b419d245a581,0xdf2cb4a85481041b,0xc159026a172cb4b6,0x833ac2a0183cac08,0x26a176965d2cb859,0x41a00521401a0081,0x1a1000034900246c,0x2cdd99b89a07f8e2,0xa8b2130c12491d82,0x4320244849244249,0x37666e26e2682fe3,0x881b8a022c001d09,0x587110a00000b412,0xb2dac42800814acb,0x6b06a00b0414aaa8,0x426838832820a34d]:=by decide +kernel
theorem a2:Q 32 [0x13a610,0x23b61b6db1c4160f,0x710431c1c41c411,0x49d841679a0b7c6e,0x179b0bfe71157270,0x926470af89a1d268,0x76d847e360c27839,0xb042dc1e41c4114f,0x4b54459f08d65964,0x457f2c8979647bc8,0xe47625e2592c45e3,0x76c2c2bc23ede437,0x8da28e922d2c2af8,0xd6b2a85c9204114f,0x502aa172cb205e1,0x6d151ba50d8a3a05,0x2c10d822e070b2e,0x974a928da4930d26,0x7108d0c80c215001,0x3227e13225e1046a,0x800863047e20503,0x52c5015001a49128,0x9c51a4ea854aea91,0x2c93aaec49d1a48a,0x8dd4064ad5a6c938,0xa35965f429284dc9,0xb49b49d192292492,0xa93a92293aad56ba,0xb6ba11a8d931b5a9,0x2bb5a924b5aa425e,0x4a256a4a2755d893,0xa5657894ca6654a9,0x24ea488b924ea4da,0x8d349949d49949d4,0x13b000019412a00,0xa000284cbe19001a,0x200082009002806,0xb2cb33b67131bc4c,0x6f13813a8c288f80,0xc93a34b1222e0637,0x24002b4db4b26d80,0xb82a920f74004088,0x7849010700235049,0x221ce1046a08a291,0x418468467611a8c4,0x6239035245a06a0a,0xa483dd249b0da4ca,0xc235032846a8926,0x43fc008d4900194c,0x86f8411a19f02fe0,0x21008083a483fc04,0x310920ef411a86a1,0x241212290846b2a4,0x98040d48169241ee,0x934d321de8d06546,0xb29205032a341951,0xa0cb682083286c35,0xd1a0ca8d9539c140,0x8638368216e0d208,0x20aa0ca0aa0ca907,0x3a9506ffed02814c,0xea8f6a552ca1ae0a,0x54a0a06521b77a0,0x582a7e0b8c1b54a0,0x90d4a08328215e08,0x3a304368d3419419,0x419419409d800329,0x2a0d9539d0000492,0xa0d9539d4a000486,0x92a0d9466802102c,0x428234d065542965]:=by decide +kernel
theorem a3:Q 48 [0x4411cf001d810,0x41a4004121820820,0x1340208e38390041,0x6013410410410d82,0xd045a060703282a,0x411a525b11ba412c,0x82c924824920920d,0xf87648cb819628d7,0xc82af208e4925b21,0x105b05925b21105b,0x5924319608dbc02,0xc01cb65a20b60a08,0xd3cb40a08a7ecbb0,0x46fc9b7724e05906,0xdc28208db8368328,0x2082090c1b41141b,0x74a082082090c114,0x1b48633e0da0f209,0xc11410dda28e08a,0xda922d2c35f9655,0x1b92408234f96551,0xb965a5218cfacaa3,0x72c0e541b74a0e57,0x4ba5952493232e00,0x4284900133a84c8b,0xf8411a83a80016ce,0xb7c592a81a902d0,0x1525400061e00004,0x90015890034101a6,0xeb0bc7110709fc71,0xc71d450061c00004,0x448865d42d6283fe,0x62b14283400a4280,0x3401023403554000,0xa8240890a28a28a2,0x9b5345f2ae204102,0x1878208421778208,0x44109249250c7a8d,0xacda0f7dc8030e04,0x1042201369162983,0xd6283be62b142802,0xee48415400c10415,0x252082caed7034dd,0x617ab6b87384baef,0x9d71d45000bb8c23,0x80423000400c00b,0x3c885fd46d42d06f,0x843f2b142802ee01,0x4c2086081ed04514,0x1058f7857f086112,0xf8dcadbf286b83ff,0x32e328a022c001d0,0x9584060540000168,0x2565758150010285,0x94506a94020a1554,0xa8860a0ca0824e51,0xdd9e30bc433f1c45]:=by decide +kernel
theorem a4:Q 64 [0x88245ed34,0x3604106940106d04,0x104140ca010489f2,0x4106980da013410,0x4104180826bc0834,0x181bc080010fa400,0x16610004400100d,0x79d791efa79c757a,0xf598a010fc003a02,0x5135cae50f3bb8a8,0xd81405557af0008d,0xa50c295d50000217,0x492bac4c1a801b86,0x12a0d433ab906a10,0xd3564aa564260864,0x92021f82484907c1,0x410126f269ccde4,0xda79c44628043e24,0x1042e88208a26b95,0xcaa5dc510b814964,0x83f2cb5cb3b966b2,0xcb1389c4edaccaf3,0xcc0ce63bf4f3cf3c,0xaec54e9241eee119,0x39d7708dd7722ea2,0xebaee20712270e73,0x983aeef2ef237e2b,0xa4907a2eba4a2ee7,0x76c892f228a28a39,0x1d87fe63dc4ce76f,0x2cba79e79e46dc52,0x5452103c899cf9e4,0x73f9c455c9934934,0x311c3ffa611cd044,0xce60f20f20d20f20,0xe208a7a5aa240eca,0xcb08d6447ff2c917,0x9228e4723ebd8971,0x339f3c8e3d3cf3ce,0x368a3800d069b4a0,0x803551f710800d06,0xa1ef08034420d06c,0x1df000341aa106aa,0x41ed220d1ca55720,0xd069b48341b2106a,0x365a41a0d340341a,0x10f38401a0d01000,0x2a20eb8000439e02,0x5a407bd243ce021,0xa8495282350d4251,0x42452108d654750,0x40d0214a41df90c1,0xd792406081ce6432,0x965d3248cb105a0b,0x89ce6432990c6583,0x482a7e08238e2d96,0x806516c718243079]:=by decide +kernel
theorem a5:Q 80 [0x9cb61b,0x14f9439579ce1648,0xe10eb1e494c9c36d,0x8228e476297db6d8,0x9fd626f3983d3069,0x41fc166f254453f,0x31539ce16b1e47f8,0xf229220991c52e20,0x986d899ce60f4c16,0x6f0690710790454b,0x544a7f2cb2c894be,0x423cb2c8e4708d1d,0x917b08f08c464be7,0x321c2c8de921e243,0xe6d149ca0050f9d2,0x8f39c2f3645fc80b,0xe24e134c312e2389,0xff6c4b9b6c4ae730,0x7a60e6c1a41e4100,0xf0714b544a1f12d3,0x2b2c893fe596423c,0x8f68a391c2311ec2,0x324f39db0b227a6d,0xe6d00721e2003980,0x11b00d40201802,0x800044ef0026f104,0x41099c006c1682,0x57100140b4924939,0xa2732518dc24e789,0xc49380689149be42,0x4944e65f06278914,0x1c4924be4c249103,0x49b4524924f2411,0x4904904514926d65,0x964e6ce24e64e44e,0xa31a4e26741924d6,0xb124be86486052db,0x6d81b92bb32cb273,0x671273c4c6f22751,0x852712ba0c936a48,0x91462493f25002b6,0xd36d2e02e4aec01c,0xc000008000008024,0x2080104d80360976,0x502d00520001b0,0xd74054806840008,0x10048e211f8,0x5032c11780cb0882,0x48ffb80a25104106,0x990105020b2b8208,0x2a7e083482082082,0xd2082afe08246e0,0xc041074608243041,0x489c10410410410,0x4860836a2091fa1b,0x20834a008243041,0x41048dd0c810503,0x8069041a4140e04,0x107254140bc0826b]:=by decide +kernel
theorem a6:Q 96 [0x12,0xab0006d84000100,0x440d6cf369a696d,0x84fa0cc7cb7c5010,0x7098f800246c2a54,0x1a558000492a83a9,0x8352ac00cf0c2541,0xa83a106c42845558,0xca552a4a25129070,0xc5d3a996da65444f,0xc924941924c2613,0x36cf819ce9a7861,0x2f4d259e2ba4f0dd,0x25175d26128e4519,0xda28c11e4513da28,0xced1467711889839,0xcd9753a69a697198,0x795b8aee9d82ebb9,0xdc0d38d981041041,0x415413632c10410,0x5c6e330f04154186,0x2083082c10d86c1,0x5c60d20b8083482,0xaa49493546aac660,0xf681ed4294b1a90a,0x3420a28ab46b2820,0x48d542154b3509a4,0x97fc87390384e721,0x9e432c72190c3983,0x9b3c392492060f6c,0x8819eea729860f24,0x81c37c1039482440,0xe520914ce1925ef2,0x99243249228ab10d,0xea020a9832183a1,0x1d0a40602140682a,0x92ef04007300000d,0x152594003420aa6,0x803412120204ac10,0xa4c82000a854008b,0xfc2542a0d5400105,0xa846eb530680c97b,0x8411a0d2ef084295,0x10ab4a095665001a,0xd36980006aa5ce0,0x5001a0d8016f8068,0x141a0d5116780283,0x658e421060d46016,0x12c0a9160d069b48,0x341b0db57bc1a906,0xd069a01a0d1002d,0x700d0680800150a2,0x2c70015fc11c6100,0x5be002d7082d4002,0x9001a16a00640000,0x6504a8068822400a,0x902d22cf52a2c7ad,0xa650299d50aa552c,0xb4828140a9419486,0xeb4282afe0d2086d,0x4a0d2a504adc1041,0x941141b411419411,0x4195104afc0d8104,0x1a40041218208208,0x256e2640821b0410,0x402ac069001c0cb8,0x1c05041a00002020,0x12ce0055e204,0x6d84db88153800,0xd825051e0100502d]:=by decide +kernel
theorem a7:Q 112 [0x8684,0x1a681003b700288,0xe5c004c10256954e,0x6ad34d21ee0be68a,0x1db84800684c802,0x48d9d52a954b21d,0xe8ebc0a923974913,0xa709040924944a25,0x139249139f64e688,0xefa21ce8e6d2472e,0x8a6a5e9328359289,0x9c9264e3d64c97bb,0x27367a648e3aec86,0xfb39b42a472e534c,0xac9948acb225ed51,0x689c3a39125a28ed,0xb1a79ce9a69a4361,0xaf4d328a4ec0e3f0,0x2ef39f4f3647e19e,0x6fe2920603445138,0x7100c019f9cc1a41,0xa41a410c704ddc11,0x4944e3d925145138,0x74722bbc8a3eb451,0x451446c888d1c8ec,0x66e7307a6091b839,0xb04dbd104dfc0d81,0x413770010486082,0x8209b789902086c,0x104100ab01840041,0x70328181045b81a,0x65e92367412a895d,0x824244a082519521,0x9524241a080aca0,0x90a0420242a0a855,0x5398542a3d61546c,0xe155a85400104aaa,0x95d4d7c1a03269e1,0x4a834cfc209514a,0x9512a552a00342a,0x209502835506834,0x64d1c2141a82a16,0xdc1aa06154a83553,0x5769f08516a0850d,0x2e994a8a2a559659,0x39c6606cb2735af6,0x4964964924069916,0x32c9a7b2492bb4c9,0x268e9d9e46632092,0x43510666ec8a4b20,0x8acb208ac82cb228,0xa0932bb0e6812299,0xf92d3e66e6340177,0xb8cbd2473492,0x894d42159494d420,0xd2e1414328000202,0x20501525520004ab,0x1a01a043170801,0x2002022a7356996,0x90a704754b9cd327]:=by decide +kernel
theorem a8:Q 128 [0x100c80024,0x2a1574d72cc2d00c,0xa8a6a0e913aac91,0x95499c1140f7d21,0x4514567a70be5985,0x8a2a140559082542,0xa0608209b482193d,0xf2ca8a28a2f4ea70,0xbe75858a2ec11efc,0x14517a70b85c2c52,0x4f7c924964924965,0x3dd1627c4a24e470,0x8c924f6492492bb2,0x495d9248a2f4ea70,0xb858a2c2e1628a01,0xeb80900004800020,0xd62028b9ba4f7c,0x9ef10180c51403d7,0x8000242a1566d72,0xce28060586840002,0x7ae00900009800,0x350a28a2ab49ef9c,0xde228a01eb808006,0x8020090a8554ae59,0xc500c0a4ec20a28b,0x9b58fc563c5240c0,0x22201b0028a08a0d,0x20b3783882cde08a,0x6c01660034049,0x1d3802200426a304,0x9539ab9b569058f,0xb887c2f9a2800d0a,0x808f3c2540a0d541,0xa0d00139f08506a0,0x160d5030aa941a6,0x9938210a2d410a21,0x682545152a003b70,0x1660000001202241,0x3cf19b03de041d1,0xe38076e104132224,0x5feba6b36879d90f,0xf477e0500f1c0077,0xe10016a00075e12a,0x2d400c80000ca09,0x500d10401200d00d]:=by decide +kernel
theorem a9:Q 144 [0x1,0x2490c86bb049240e,0x843f8eba23ae8853,0x74514514d019a6ae,0xd2f13137c5244f25,0x12895a93aa2ddc4a,0x253289e192493a92,0x493a9249228a7339,0x9cce6bb6d7145145,0x49227a31a93a44ea,0x894a24ca29242749,0xa28a2b273399cd9,0x8d8a2a152489e92b,0x3a6532926511c208,0x3e9649214564d3c9,0xbe26c8978a2a44a2,0x51292ba94f128944,0xa43f2589c9249d49,0x249249275d50dc51,0x4d1ea6cbf135d893,0x8a28a2ba9bc109e0,0xa28a7339e31b15d0,0x10bd07c414533f26,0x7c505f667864a139,0x2c92c92ca0fb3896,0x2749ae8a1b3399d8,0x514cdcc1c925f145,0x2503d96599db3898,0xd9389c09018c2a0b,0x80c93a358940f0b2,0x4d7081406db01b60,0x2e00332f00036046,0x80680125a8022400,0xd84345145155399c,0xce7aecc514001940,0x70820a808206a069,0xf78410413228ba9c,0xce6738de228a28a0,0xa23ff004800544,0x8003430e0810a2aa,0x354e67339c6f114,0x57532994836501d3,0xaeb299513a7ceeb2,0xea0d9759663228a7,0x3399cce71b8d8a28,0xa294c9259cc92492,0xc9ffa22347228bdb,0x22492493b6c8b459,0xfb9cce67339c6e36,0x28a28a28ae807dee,0xba7ce23a20000a28,0xa2ba7374e6ee2ec6,0xc514974f9c964966,0x764b2488d9758df1,0x2e92ecc492b32492,0x499dc24924514e67,0x3259cc514971b145]:=by decide +kernel
theorem a10:Q 160 [0x4c8495e913d1c,0xb9241e85dd24fa45,0x34cac91494fb6592,0x54968a43a39145a2,0x8edb22c514874f4f,0x921b6f8a28a28093,0xe48416a00c16a102,0x52086d76d4234d14,0x5145cdd2bbe75c45,0x140093e312c04a84,0x805923fba0215,0xa8559b58fe56285,0x127c0618410c104,0x8b08a282191df625,0x8469a28a28b2d2cd,0xfccb88a2e48f8861,0x4514bbca9f668de2,0x8092f91487111116,0x30028a08a0d20f4,0xc160f0519c115911,0xa48f4273df38f29f,0x47f45f64924984a0,0xf9f3e48744e1f14b,0xe477c8ae96a8a3fe,0x5932b228ef965976,0xb12d64515847b08f,0xa28a2e6e9b71c71,0x14527608be11be37,0xb58f37fe7114993,0x88e45708e1a4da4,0x4178d828ce0b3782,0x6ee0f20e208a96a8,0xa2fe596591457cb2,0x25e5846b2396c23c,0x2345e47b40f8ddb0,0xb36f30fb79b71218,0xa0434200d5405122,0x7802400076080d42,0x8a28aa9cce6738de,0x228a003506400008,0x1248542a36751367,0x1403028001b00021,0x34051223800d9000,0x2142f820428a28aa,0x9af93bc4c4ff1145]:=by decide +kernel
theorem a11:R 176 12 (p [0x20,0x6a90a01561080009,0x6e10011022428a28,0xa69739a64eabe617,0xb00007b08000048,0xab0100005aea28,0xa79ed9e7be4f70b0,0x180c514041900001,0x8542a2ff513646,0x5d46c0a00097f000,0x15d40496a0089003,0x4111a6ea03d40678,0xe63eb37afd71d450,0x12fc00004200046c,0xc00c1df88dac40,0xa001004c70213405,0x1257802400426e82,0x1a10a28a2ab482f9,0x18fd98a284131c1e,0xb83b7043e861c25f,0x8097e20000362104,0x980003003003075e,0x85d62050100c800,0x2049b68542aa57,0x2cb07a0181643243,0x5d8249242ec1240e,0x84a78eba224bba28,0xa28a28a6d3d3e5b7,0xf66912893da25257,0x547128948a4b7257,0x64924ea492492493,0xa8a29cfb67c2f95d,0xc2c51451524cb212,0x499d43a8248f4b25,0x5244b4851451592f,0x72af89b22fe28a85])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp9u3d3
namespace Cp9u3d2
def R:=l0 B p9u3d2 p9u3d3 188 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d2 i n:=d4 Cp9u3d3.safe ok
theorem a0:Q 0 [0x1160010200d1,0xdb6b000b50001a2,0x1b6d6028a500d06d,0xa33904a21060b64a,0x21844fe37ec2c579,0xb15883fbcfb8fa31,0xe922d2c30f9635a3,0x72481045fc159546,0x82b2cb2a817a5528,0x26b59504360ad2e9,0x74b2e38fb0bc710f,0xf0d7c71c71f45491,0x696177c6b596551a,0x90208b782b204d46,0xe5902f4b68b3ac6a,0x36519828178106d0,0x61d2e974b289bc6f,0xd85a8f361ee19fef,0x3ee3e8afad56babf,0x7ad56a906a364c6d,0x6a4e2bbc51bac6c9,0xd5760342ea2a490a,0xb9289c51a4aa8527,0x55d8a7a552259275,0x5d8a3a349151ba80,0xc9d52aecec938a35,0x913f42b22b4a9389,0x303244dc9149d49f,0x49d55d993ae3893a,0x8a293aea03484bd2,0x42b424f0ce9911f4,0x6b22b46b3aa05a48,0x568562b117653213,0x46b2aa359d547e34,0x3b42b42b64b6c8ad,0x4621e8d64568d15b,0xed9d52a5b8272dcc,0xd909a8ef68d15bed,0x915a8c41d1a2b7d9,0x6c3fcb6132d87b96,0xc265bf4b6a367555,0x26cfa1308767d55f,0x6cea2b49a0c361de,0x2b41c1386f861cf2,0xb33a8e941d4e0728,0xac573341a8de62b1,0x9a8e9158cc26fbe2,0xb51ccd477b80f0df,0x158cd4748ac677b6,0x87098ae661af3379,0xccc33e674f6e6613,0x49a8c31d474a8ea6,0xc8243671217e4fba,0x5271d293ee0b727d,0xcaec496c2bc9f772,0x4e2c84c9f704c9d5,0x9549649e591592a3,0xc1853b3893eb213f,0x57dc9d591596f964,0x564e38265bf59099,0x2a3cc5e4e3ee24fb,0xcf24fbcf24fbed2c,0x9f7da593ee3893ef,0xb4b27df427cd3618,0x423c966aa69a6c30,0xa0cd54d09784d549,0x6a9a339d9ed166a2,0xc977385e38e38837,0x823e388178b0d90c,0x211f0d86bb086ed7,0xd00b86c90c86486,0x176090c924220920,0x74485d75c6203fba,0x6eccdc4d859b89a0,0xcf8e204e28341a0d,0x6c841a8d0d8cc1a,0x1a684b80a428034,0xd01484001000035d,0x246eccdc4d859b,0x89a07f8e2a8b0c21,0x1f0c30c21b84170c,0x3086e1b6186105b8,0xc170b2f86c376c20,0xee1bc717db93e38b,0xec17f1c407c50116,0x10200d10db6b00,0xb50001a21b6d602,0x8802c1a0db467208,0x4160c16c971c7d85,0xe388ac15f1c7d00f,0xf421d245a581ff1a,0xd659546a40820ee0,0xa05026a372c817a5,0x52e351b28cc140b0,0x5036830e965c71f6,0x178e209e06f8e3e8,0x3e389a68379a69a,0x333419fb668acd57,0x1376669a68ccd7db,0xec17c266aa6aa934,0x9eccdc4d199a3309,0x84c566bed5499b88,0x4db9c26f31582b9a,0xfb04f098ef109ded,0x57d84f1198cc11c6,0x6336e719dec0fee6,0xbfe3319bcc669319,0xa4e11df6f379dec6,0x6d0e931981bbce05,0xde693bdaaa817aaa,0x8ec09fd575c55d9e,0xa03545555f47603f,0xaabae2a8cf549aa2,0x8ed5d457aa4fc602,0xeae3a8aa80d2603f,0x457ae23b79fa01ea,0x8bee3edefd007f45]:=by decide +kernel
theorem a1:Q 16 [0x7,0x30b3399cc2cc1cc1,0xec1cc2ccf71b0686,0xce6b160368064b01,0x81566280015f8341,0xa82540abdc5c5b80,0x9800d0a9256e10a0,0x687615622615412,0xcc0a876156495785,0x9af55898f5674b42,0x9254e8a7c7abd145,0x5e80c06002c01482,0x9710ae0d410ec1a9,0x662d0052291dd20d,0x6a09506af456f4e,0x262903b0681d96c,0xa3c25404d0ec04c0,0xec7713e0774d2856,0x2943ba690131db73,0x96ca1c0ed7a2b917,0x131dafba1d96c9f,0xd0ec7a8763b5f75e,0x8ee9669b0c24bea9,0xaa9a69b0c2a93bc2,0xa9b09a8324f34d35,0x70ab635517cf313,0x39f3c90fd3ce2d1e,0x2c3643092fc361ae,0xa0e4221546721921,0x90c90c209be09249,0x88248e923c10400,0xb808dcd899a73379,0x3793485f9c47dc50,0x15549dc0009bd430,0xa00004ae92541aa8,0xcd00370c2541a867,0x52a214164a835eb1,0x3d79d7920fa79c75,0x267598b0c24bf0c3,0xc24af082e186105,0xc20b86185c647f09,0xacb05c20bb41645f,0x1339f3cf3cbee9e7,0x11ef15062324f719,0x23f0c461b4190c47,0x6b8c8fed94372dac,0x87286dc61b7190f7,0x643b489edb593e26,0x73e79207a79e79e4,0x79c5491696237c83,0x46e5a54902091783,0xa372cb2d0dad5e8,0xdd2da44eb2058368,0x30e0703a3d2ab133,0x9f3cf3c8ffd3cf3c,0xe3e8af9a690f9a69,0xb49a42e41e68acd5,0x6e66f269a6d26d2f,0xba4266aa6aa9349c,0x4cde4da4d1984c81,0xcd5476af268cc26f,0x336915d23b89f158,0xffaafb09f22b498a,0xf955cad1e135584c,0x7dfda5cbcace5f40,0x768a1309fa131eff,0x62613e7d09faeb09,0x8a1309fbc84df6a3,0x1e7098ec50980fde,0x426fb1d84c76bee1,0x317d1dff79f45f45,0x7c0006df04a8352a,0xd0006425751cf06,0xa541aa8df8092575,0x1a706a541aa8cd14,0x9510a4583722f12f,0x22f12f585eafdfae,0x6c4bc3bc87c8006d,0xc01e9ac04ac10840,0xb80d0000871e0821,0x20810cfc1042088,0x20c3ba2eeea1d751,0xb50b59b424e17fc8,0xaaa39e00038f825,0x41a00035e82541aa,0x8cd00124a835055d,0x49510a18d7a5d81a,0x6e38eb0bc7111f0e,0x7c71c71d45068341,0xa0d908351a1b1983,0x41aa8069a37e0290,0xa00d0680a4200080,0x150e81121451451,0x4514536a616fcab8,0x8036e000d3086bc4,0x2816210010816215,0x6884040a05ca32e2,0x140b1082d97c1050,0x2c42ad10822fe086,0xc116f04362af1b15,0xbfb8af362b1170af,0xe555469c1633f6ab,0x2ab2ab682c65ed56,0x556d72ab6cb282e5,0x5650ddac862cf6aa,0x33198a3c6e970b10,0xf0df0a7e7c78f8c5]:=by decide +kernel
theorem a2:Q 32 [0x123ef52a3e7a,0xda650299d51ed4aa,0x594f7c140a054a0c,0xa4380740b05a5c17,0x1821b52821b52827,0x8e0820ca0da0da0c,0xa0ca0ca0ca73e735,0x1f4ca3c81d4621ea,0x3cda209eb81b0208,0x279e002090c10410,0x413c71320410d820,0x820156036800e065,0xc0e12820d3973996,0xfa65bcd96ca1cb61,0xfe5b3bf0116000e8,0x4ac23310a00000b4,0x12b2dac42800814a,0xcb6b06a94020a555,0x4a8865a0ca08271e,0x73f61613cd84e9f7,0x9f403fd0870a8555,0x398542a0d56e6155,0x4e6195c2a8edc2a9,0x5d40605545001a15,0x54ebc0412babac0a,0x95d4e9c1a0d0680c,0x9cf8428352a0d0d9,0xe0d5030aa5754983,0x4d199cb842881a54,0x4d0a0e3d2a05695,0x1454aaa0334d84d4,0x19a69c39a69b09a8,0x337f34d36185066d,0xe69a6cee13dc2ace,0xee6fcf7339d34d34,0x8778239978a020e1,0x37f00046c2956000,0x124a83506334ab00,0x33c309506a0e841b,0x10a11946895566ae,0xaba9d34d34f0c39d,0x66ee63e2a0d066d,0xed2e83e192c36838,0x1e2dc61b0dca1b96,0xd76c7fcae3367718,0x6dc76b79f71da43b,0x48669e73a5d4e9a6,0x3c37e9a4c5c5774,0xec175dcee74378d9,0x8104104104154136,0x32c104105c6e3367,0x4154186020c20b0,0x4171c061a0aa68e7,0x309d4e9a69a6661a,0xf3335f30f1529da5,0x1484d19a35941251,0x48486d5e8d0802d4,0x92121b57a34121a0,0x802e420c10155533,0xf398eea74d34d23b,0x1075186384c63cd3,0x99b73199ccd199a7,0x33665cd19aacd5d5,0x39aa73558dcd34d3,0x75355717555a9b8b,0xd4cda4d360669e6a,0xa6ab49a3334735b5,0xcd56e66d3a99feb5,0x3369d4cdf5a4d34c,0xbcd34da4d327ed9a,0x63e6aa0334534d36,0x93697dd213355355,0x49a4dd668a6d268c,0xc26131598b9aa8a6,0x80c26dce13a45753,0x36930f098ec509de,0xd5142631ea411a52,0x5b11ba412c90c924,0x8249209217f87648,0xcb8196e977c85ae0,0xc1c1cc42c3538297,0xbfc6411c924b642,0x20b64324b64220b6,0x43248632c12f780d,0x8e396cb4416c0d82,0x5cf2d168259e57e7,0x31df4c76f0e3ba42,0xbf1d976097f936e1,0x19381641b72a0825,0xee0da0ca08208243,0x6d05506dd282082,0x8243059bc1b4865,0xbe0da086c1218368,0x21bb4b1c1941b4ad,0xce78385947d3830a,0x7c1b53a48b4b177e,0x59546e49020973e5,0x9546e59694865beb,0x2a8dcb039506dd28,0x395d2e9652af39fb,0xb51b53943d3ee3e,0xf3e8a922d2c5af8d,0x6b2a8dc920412cf0,0x502aa372cb205e56,0xdb5a374a1b2c740a,0x5821b061c0e965d,0x2e94a9ce7ec2d479,0xb27fa7de7d007f71]:=by decide +kernel
theorem a3:Q 48 [0x3625d48f2712c9,0x2ab269223c4b24b2,0x486fd690ec92ab30,0xc65d9db24e255761,0x8c93086c92492495,0x49598a28a29cce64,0xb39c6f125c6c5140,0x150105a8352a0d0,0x25769046834024,0x206a341a49282544,0x2adcc9b55145145d,0x4e67339aee3628a2,0x8a0d06c36d9a706a,0xd41a15109a330680,0x69b0047f00420289,0x1dc01232c0021467,0x800428a28a28aaf4,0xe17cc2e1628a0008,0xfe0237547b0a8001,0x2bb09506a001292a,0xd415242598b5024,0x2546b6b1b8a28a2f,0x4ea70be5770b0180,0xc514d199b09a3325,0x9aa9a69b0c24b355,0x3613556daa8de692,0xdb6ac223258a28a2,0x8a2f4ea70be6170b,0x951ddebf55dea43d,0x517aa37bd786c872,0x90e521cac9eede8b,0xeede4376f80745e2,0xc86432190e01c517,0xa75385f30b858a28,0xa283814672713895,0x9e341c2304104106,0xd76f45f041541941,0x41d1820e0550596,0xe941b4160820820,0xaa0aa28a28bd3a9c,0x2e170b85c2e1628a,0x69a88ebb37535534,0xd36066ea8ae6aa6d,0x8c47a9aa9abb5d9e,0xcd56e7a8a28a2e6e,0x999fe73788a28341,0xa6a23c36d70706ad,0x41a1506806834d80,0x227800d00d400024,0x6580021bc001a851,0x45145155cdb53f39,0xbc45140d75457011,0x3c046ea80087e024,0x9506eb7340025254,0x1a812106c5a82d49,0x4a894514517374e2,0xf95de203018a29a6,0xa239a6b4b9a87e6a,0xa6da6ca6aa6b2d97,0x29aa9a85ecb059aa,0xaffca28a28a93a5e,0x1f9cde228bb2ec14,0x372713890de349c0,0x8285e0820820aa09,0xa082086f02082a82,0xcb0703682c10410d,0x83683682a8a28a2e,0x6e9c1b53e0f1c1b5,0x38a2800d069a7ff0,0xd5509c4200341,0xb0041700d108341a,0xa23ef00d06cb1c84,0x20c1a8c16384b06a,0x45aa83ea9cd5cd82,0xc87c4bc1bc1a0d34,0xffc1a0d86dae0e0d,0x48306834d00d0688,0x20780683404000a,0x8511f3800f5e08e3,0x9533754e6af4d5c,0xd94b90b8938339a2,0x8082e0040f082d40,0xfdc00685a80190,0x19412a01a2089,0x6a40b476eba6b3,0x6883d911f480e69a,0x7fe69b69a7ee6aa6,0x9a6da6ca6ab07f73,0x959729ef9aa9a79f,0x682ed5653af39d34,0xd34d3488b82fbec5]:=by decide +kernel
theorem a4:Q 64 [0x55556f05ab386,0xd5d55d550582d57e,0xd56556580754372c,0xa0b9550da9bdb6da,0xed96e76b145145cd,0xd2d4fce6f1145272,0x8a8eeaaba6ba33a1,0xb9eb9778c3a97932,0x6111ca7e11c34899,0xe91e0aa78285e09e,0x7825ce08bf82a4e9,0x6a8aa3e59659153f,0xcb225e5846b2391d,0x847b08d31d21ed45,0xf3c7367b4b7ed537,0x21a8fa48b4b297e5,0x96951a9020a9382b,0x204d46e59696d51f,0x58d40b04d6b0209a,0x817b4b2e965d2ca9,0x7f1bf616a36a73bf,0x35ff79f71f4534d3,0x4d51784dd4d56e6e,0x2e69b0c3aa7b9aa9,0xb0c3a9aa9b3b8558,0x554b7d4514514e67,0x3399cdfbf1145068,0x34d517068361b3b8,0xe706ad41a0d34000,0xd4000a801449de01,0xa2465800d06a6bc1,0x1a8514514515539,0x9cce71bc45140014,0x3c0492a0dd6e6976,0x15000257612a0d40,0x252541a82a484b3,0x10a04aa351aea28a,0x28a76e6af8b89aef,0x10180c5141a0d354,0x5c1a0d0683632383,0x4287834080006aaa,0xe2101449ce01a21,0x9000688533e03606,0xc1a81628a28aa9d7,0x95fc4c55f134d34d,0xb4dd4d34677334db,0x557aa6f9aa9b73b5,0x57a9aa9a9ffa3b55,0xb55d4514514e9ea7,0x16f1314fc45156ab,0x5d53dd20d27792c8,0xeb52576b52496b54,0x939c944a256a4da8,0xb4df4a98f12894cc,0xa952531c9249d49b,0x49b49d49949949d4,0x514e7cd3cade26bb,0x1471456596676ce2,0x535c9c4e04acc635,0x33c0649d1ac4a638,0x592f7880a036db03,0x7094514514e5cd1c,0x92af271252fc034d,0x4b7000360468341a,0x68001a8000d06809,0x2d40341b1200d10e,0xc0d929a331451451,0x4556a653f13d7662,0x8a69b09a833554af,0x34d361850693e69a,0x6c30a0cd34d48f85,0x5855418a28a29cce,0x67339c6f11455553,0xdacd1692eaeaaeaa,0xb8bb67acd76aeaae,0xaaa5388cf7a9ef53,0xdea7bd57628a7339,0x9cce71bc45145149,0x68349f5deabbd497,0xabffa2d25f56470d,0xaed064b41c0f5f5a,0x43fac97eb7ff45fa,0xd76bb11a2c514e67,0x3399ce371b145145]:=by decide +kernel
theorem a5:R 80 11 (p [0xd34d36066eaba,0xe69a33b99a6db2ea,0xb1e6aa6b2e5d4d54,0xd5df21daadaaea28,0xa28a83efcf0be617,0xb14500d068069a2,0xb9e04268001a80,0xd56e6210144b0e,0x1a0d921001a6aab,0xc06c94d1983502c5,0x1451451553373078,0x98ebecc5140016be,0x496a00890024,0x1355d7d515d05cdf,0xd664efa8e7eab8e0,0x2d780021005cf08f,0xe113c207826f438e,0x16fc05555c70005b,0xf8003550ada000b4,0xe8000dd6e60d0125,0xa8068362401a0dd0,0x1ae4a8d37501ea03,0xd40680e6eeb3267d,0x71d459098609248e,0xc0b5f2404857f849,0x221249ab6e6a8b9a,0x88e69ff88c97c6dc,0x23c05af100821420,0x93050f0b3e10fc1f,0xb8257435e169cd34,0xd35ebcd59f355356,0x5cd365b655773553,0x596cb94d34663354,0xf65ab6ab28a28a2a,0x4e9e9f2feee4e28a,0x2bf92104150305a,0x84094821b5cb2baa,0xc7ea9ee7de6debb2,0x4fd469f556f002bf,0x8c4b012a10002406,0xa8e12c3a4ef48ee,0x8f9cbfc91d0cfa56,0x7015fc0618410c10,0x40f68a282194ff2c,0x7b4e749f955de53d,0xf2f723f9465e555f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u3d2
namespace Cp9u3d1
def R:=l0 B p9u3d1 p9u3d2 91 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d1 i n:=d4 Cp9u3d2.safe ok
theorem a0:Q 0 [0x34d86155e,0x4b35534d36185066,0xaab1cd84d5496aa9,0x736767b5614592ee,0x6b5ee695ee671ccf,0x95f70e3bc5784786,0xc86155f0d86bb086,0xed70d0ac86486432,0x430bb02bf9249088,0x2481d0a3e3aeb8c4,0x4eee9ab3cd49e69e,0xf34df9a65c938e71,0x4e0fc055558e000a,0xfe006aa000a9d000,0x1a0d5466024b500d,0x6c4803443a035c9,0x7548fa9e7d4db98f,0x2aeb31bfa89fd55b,0xc30aaf8618610dc2,0xa9e18610dc36c30c,0x20b7182d43c21b0d,0xdb0a6f0da3f42efb,0x53efb35efb30e47c,0x6b88f05eaaaa5c16,0xa3c36aeaacaa82c1,0x6a1ed56556555a38,0x6e59417282ed4cf6,0xcb6b4745e81fc675,0xcbf94f22e33fc621,0xfc69fd245a593be5,0x9635a3520414de0a,0xcb1a8dcb2d2da99d,0x63502c135ac0e341,0xde96544e7ffd39e,0xa334e5dca3fa43fd,0xefea5f36e66dcee,0x695cd199b7334666,0xa4f81dff36e7aa47,0x35979a69a6a3fd4d,0x54d569703d1b9a33,0x34dd557aa2f35549,0x9a3362eabd4d55f6,0x68cd13c0d5a5c0ef,0x6aa1fd52628a28a5,0x9c9b8ff89867c466,0x33198cd0bd7fb9b2,0xf19c0f41f73198cd,0xd3ba79ee81c6773b,0x9dff74f3dc6773b9,0x9ffaff03ebf9f79e,0xe28a28a73399cce7,0x1bc451527737d9ef,0xc3f733ced1e07dcc,0xefbed274b5dfe33a,0xe9349a4f0faeff1b,0xed26936fe73e6bc0,0xfa6e93a58a28a2f4,0xea70be6170b145b9,0xdcce3becdfbdfb99,0xb768f03ee6fb7d9a,0xfd0f7349a4d26937,0xbebbfc6fb49a4cd3,0xcd793efb49d3fa58,0xa28a2e6e973fce6f,0x114534d33e69a68c,0xcd32fdb34c79aadc,0xcd6ae69a68ccd7db,0xecc384cd54d55269,0x3a7e6bccd199a330,0x984c565fcd552668,0xcc26f7c26f315dec,0xd7d977098ee9613b,0xdaa930996f2ce737,0x6fd376f9b1ee2fc2,0xf817198ccaf8cc66,0xf7c6655dafdcd7b8,0xcc66f319a4c6693a,0x7efb79bcef653c66,0x931994779d0f79a4,0xc9f93739d4ea74d3,0x4d215c0792f15572,0xb8709aac2649fda5,0xca3359cbed2ed198,0x4c27e84c8ffb4b09,0x8cfd09fb4b098cc2,0x613f5e6137da8c8b,0x84c769309adff696,0x137d8ec263b5de13,0xb2fe90ff697ed2fd,0x20e3fce705e1705d,0xcf8f7a427e233198,0xef198cde639c6fb5,0xf498cc663379bcc6,0xba4c669319bcc677,0xb19e3349beef6f34,0x9d0f498c7899cf9e,0x79e45fd3ce22dc55,0x5515eaaa3b14feab,0xa89f557bea93544b,0xaaafa3b11faabaa4,0xd519ea9354663b57,0x515ea93f18875467,0xaa4d519a4dbffa2b,0xd5263b79fa1fd579,0xfa1dfdbdfa1bfdbd,0x8678dc0785c07cd8,0x5f0ae13f9198cc23,0x8cc66f307ef5c669,0x306e3319bcde60be,0xf633498cde63349a,0xdf498cdbfbd75be0,0x9de607ef78e3b385,0xe3881701f8e201c5]:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d1
namespace Cp9u3d0
def R:=l0 B p9u3d0 p9u3d1 16 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p9u3d0 i n:=d4 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0xcc661fc663379877,0x2fe330de27c66337,0x9bcc33dec669319b,0xcc669310e930be33,0x2fe21d26f30af7b0,0x9e11d9b83f66e0dc,0x1782703e05c07807])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬c2 full b4 (b7.s1 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d9
def R:=l0 B p10u2d9 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d9 i n:=d4 jc ok
theorem a0:R 0 2 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d9 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u2d9
namespace Cp10u2d8
def R:=l0 B p10u2d8 p10u2d9 2 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d8 i n:=d4 Cp10u2d9.safe ok
theorem a0:Q 0 [0x1c0f01c0701c07,0x1c0ff981e03aeff,0x35dc0f03c0701c07]:=by decide +kernel
theorem a1:R 16 1 0x7=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp10u2d8
namespace Cp10u2d7
def R:=l0 B p10u2d7 p10u2d8 17 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d7 i n:=d4 Cp10u2d8.safe ok
theorem a0:Q 0 [0x5f2793c984702,0xf93a1d0c1b80f0ae,0x15c03d0f260dc178,0x97a1e4c0796f09e0,0x3c1389712e25c238,0x27a183f09e01f279,0x308e07c4b83fc980,0xfa1e4c4b837a182f,0x4e09e8607c07817,0x2e01c0780fa1807]:=by decide +kernel
theorem a1:Q 16 [0xce01,0xfe617c0b85f0be17,0xc03827a1897a1897,0xa180f02e15c0b84f]:=by decide +kernel
theorem a2:Q 32 [0x3b87700e19c33867,0xae19c278670df93,0x8e1bc1f8673dff3,0xc9837f982f0de1bc,0xf8670ce19c0b867]:=by decide +kernel
theorem a3:R 48 11 (p [0xfe0338871,0xe05c4388700e1fc,0x3f8772de1dc3b817])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d7
namespace Cp10u2d6
def R:=l0 B p10u2d6 p10u2d7 59 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d6 i n:=d4 Cp10u2d7.safe ok
theorem a0:Q 0 [0x3c,0x78c99e7c9e4dd76,0x560fe1e706e0005e,0xf38009cf38c980f,0x3e07c9601c0b80f,0x1f9300f93593c98]:=by decide +kernel
theorem a1:Q 16 [0x25c0f8,0xf12e25d369b00e0,0x7c3788f11e05cc66,0x30ef2b3198c3388c,0xf85f57e21c0fcae,0x572b0af2b95cac3f,0x88702e633187f959,0x8cc611c4607d369b,0x7e9b31cac3b80f0,0x1e03786f00e9b958,0x3f06fcb4d92e572b,0xce03c2423b8017c,0x7ba0bf2793c9bae,0xcac2b82fc984f0be,0x1e572b0ae09f961,0x3e564b68f2b95847]:=by decide +kernel
theorem a2:Q 32 [0x12f2b18,0xf2b16f2be585795c,0xac63a6d3613c4b8b,0xf15f2b4d83f4dcac,0x5f83705e31c63a6d,0x3609c5fa6cf38bf1,0x5f2bc98b716f2b4d,0xcaf262bc4fcaf262,0x9c53cad372bc989f]:=by decide +kernel
theorem a3:Q 48 [0x9959,0x3659643237c778e7,0x1de3bc9635c738e7,0x19e05e569b1ae37c,0x6fa6c678d71ae33c,0x4b86f12eafd5f85f]:=by decide +kernel
theorem a4:Q 64 [0x50c8f90f22e43c8f,0x91720e47c0ff22e0,0x7faa1d0e863dc879,0x721e3fc0bd0c7ba,0xa18f720e3fd32cb2,0xca1eecb2c8193993]:=by decide +kernel
theorem a5:Q 80 [0x47c8b82,0x3e0af95f1ff43a19,0x3fa1937a1e4c18c3,0x391f0922ae47d3bd,0xc97d0e8653cab8f,0xfa1d0ca7d0c93947,0x6308e4bc14723e4,0x7d50cf3d0e864fcf,0x39370812f24e01e7]:=by decide +kernel
theorem a6:Q 96 [0xf3,0x96f21e47cb796f03,0xfcb39672ce59c879,0x6720e59c7fe4c7b9,0xf2be23c8795710e,0x43e874329e630fe4,0x3e8743a193f31877]:=by decide +kernel
theorem a7:Q 112 [0x2,0xfe65ccba6cbba774,0xee61cbfa772fe61c,0xbf98f31e5dc0b987,0x2fe5fcbbd0cb792f]:=by decide +kernel
theorem a8:Q 128 [0x38e6dce,0x3835e6dcdf9bf35e,0x5cc69b36e6dcd7a,0xf999734e67cc797f,0x33e67cbbd0ccb98f]:=by decide +kernel
theorem a9:Q 144 [0x251d740bf,0x16e2be874314e27e,0x874338e6fc4bd0d9]:=by decide +kernel
theorem a10:Q 160 [0xef,0x801cf21f2b258df3,0xae67d2473d167873,0xce781fe71dd740c7]:=by decide +kernel
theorem a11:R 176 1 0xeb9a7=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u2d6
namespace Cp10u2d5
def R:=l0 B p10u2d5 p10u2d6 177 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d5 i n:=d4 Cp10u2d6.safe ok
theorem a0:Q 0 [0x32632,0x4924924903f02f03,0xf3181381b98c07d0,0xb98cc601e02a4a0,0xb84636d700064,0xc64a00f02f0270da,0xe03ec92492492492,0x4b202e01e4924924,0xb2812c98c9251249,0x24b2890076656492,0x49249309149000ec,0x800724924904a249]:=by decide +kernel
theorem a1:Q 16 [0x32c,0xb20fecb2cb2cb2c9,0x8c900f07f06304f3,0x198c1dcc60de6375,0xd64c6498d904b3cb,0x44924a4013d033a0,0x5f49264464a44827,0x82bf2d904f249249,0x24964c6482505400,0x8e918d36ba49320,0x8e4924924b223249]:=by decide +kernel
theorem a2:Q 32 [0x35c0de47833f57,0x2391843edb12f60c,0x707f03f807e0c70c,0x6630773198cc62bb,0x82fd9048265616ec,0x81785b88c09d9118,0xfb3f365907f4cb2,0x82bd04fa4903f88c,0x9c2bc2027463463,0x3183b83382b98cc6,0xb972b4ebb230a700,0x27d013a0836d18c2,0x5d005f41047cadb5,0xcc6806db08748006,0xf4815d24692c8259]:=by decide +kernel
theorem a3:Q 48 [0x4603e2301f641,0x8c05cc601e900380,0x4baebaebaee2ebac,0xbaebaee24b24b263,0x649816f00fe01f80,0xaf0e70e703761e0b,0xfd5c8e4614fb6d83,0x7c0fc240209f104e,0x6b81fba633198c,0x25cc663318aee0cf]:=by decide +kernel
theorem a4:Q 64 [0x10700,0xc623e845d18f9693,0x6b8021e000199001,0x704742409b76492,0x82320001991065d,0x143ddd740fc3fc3f,0xf60ef03795b283dc,0xbc3dc46230270ef]:=by decide +kernel
theorem a5:Q 80 [0x3963972014700033,0x8b3a42bfcb5cb490,0x2f802ae000571471,0xcb14f0000cc8051c,0x13d0024e018c4fd0,0x9ba31f2d26d7004b,0xd0318047024e6301,0x18c9000318063900]:=by decide +kernel
theorem a6:Q 96 [0x43e63e7200f740,0x578c78c7877c8e4,0x62de2cfab618a7b0,0xc4fe47ab0a791c8c,0x3dd32caf9fcd2413,0xe00c387b98c57cc6,0x633189b98e5612ee,0xbb2317f15f1188c2,0x3c5dc61c3be47231,0x7f157d5c8d87eb17,0x791b0fd625f23d58,0x43c8e46000cc8000,0xcc80031831c81ee0,0xfe00009903dc18d9,0x1473198c49cc72b0,0x7775d918b7800df0,0x63063900000664]:=by decide +kernel
theorem a7:Q 112 [0x6de46ebae9,0x8c6fc6fd86c391ba,0xeba631b79248cb20,0x4c81e,0xe16ec80101af033f,0x20d788c65c69c67c,0x65c00072e4000664]:=by decide +kernel
theorem a8:Q 128 [0xc9,0x8c9247dc92591ff3,0x19248fb924924928,0x94b32401ef25903d,0xe4924a59924a7451,0xaf7477c73c79c79f,0xd38eb8e3c83be3b,0xeecac75e0cfc1cf8,0x39e32e38e1fe31e1,0xce1fe30f43a186b8,0x7fec37f2317fdb60,0xcfda07640ff1b791,0x8b7edb05fed24824]:=by decide +kernel
theorem a9:Q 144 [0xc91792490b924,0x80aa22721f410449,0xba082cc9251292c,0xc2011241e636501f,0xf240041e634ca6c8,0x3c92491f72497632,0xebacb2cb2e9240e6,0x36541ff9081cc699,0x4d9039249248fb92,0x4b290ff8f7b26324,0x92491f7249647fc9]:=by decide +kernel
theorem a10:Q 160 [0x143947,0xf2d9287249245249,0x653681282a1027f4,0x9369bdd2649fc924,0x914927726f26723f,0x27704be46e4de095,0xc8dd127a6dd4da6c,0x91c8bc054948024f,0x936dee8329b4da2,0x4722726725f0dee4,0xaec9249249249243,0xe4b249e48e492490,0xb924b29b22f22723,0xf23764924924921f]:=by decide +kernel
theorem a11:Q 176 [0x2b7,0x44be5ce112fb29b4,0x9b4d95794fa6d365,0xbe51e896b96016ba,0x25f4fbe1049b2cf4,0x102974d963d0d15f,0xa48153a451ea2241,0x24b4196592b78cb2,0x2b2cb29b4d92395b,0xa4d943a6d3655e9b,0x31953c4490798d94,0xdb3cb489252450e8,0xa7d14ba4c92d2489]:=by decide +kernel
theorem a12:Q 192 [0x4e,0xe124822d7317277c,0x9a6cc69b4d967a6d,0x3661e62e46e9b4d9,0x87a6d369b2c77460,0xc72b7277749dd26d,0xd31a6d3655e9b319,0x83b2eb24b44b29b2,0x4924524984c84903,0x98cbfcbdc99cbfcb,0xbc97cbdcbbc95d24,0xda49b4924cb77a64,0xadd32cb25ce8b5d2]:=by decide +kernel
theorem a13:Q 208 [0x224949249669123,0xde87bccfccdc8fcc,0xfccbc8dcc664e45e,0xccacc9c89ccdccbd,0x92492492492487d9,0x3272492492492176,0x5225924924924924,0x2ff2777417b937b,0x22177804ee0b9cc7,0xc18f91b98d3660e9,0xb4da6cb7d36ee0df]:=by decide +kernel
theorem a14:Q 224 [0x347465eca259,0x4996596596596596,0x6564993b2c924924,0x924b292249652489,0x6492492492496522,0x6324924924932165,0x2263249249249221]:=by decide +kernel
theorem a15:Q 240 [0xc66,0x3247652259249249,0x24926035733f161a,0x799f98cc66ae69e6,0x6e6ae8cbcd3d1979,0x8cc664ec92d12ca6,0xc924914924d1e19f,0xa2512498cd1d9337]:=by decide +kernel
theorem a16:Q 256 [0x4a28f37f497,0x2c937f28748224c6,0x4feca8c804884526,0x480dbe13b9b39bb9,0xbb835f23731a6d94,0x8dbcd9c99cdbd225,0xf36746bec926324f]:=by decide +kernel
theorem a17:Q 272 [0x6ce69e68e71e,0x71e4b46be484912d,0x925a25936f49173a,0x95a494ad248dbd32,0xcb29245ae8dbcc67,0xe639598d36632cf,0x4da95a4a56924dee,0x70e922bf36f2b736,0xf74c66fe639598d3,0x6632af4d9254f194,0xd924922924926fe9,0x229f48e1d24914ba]:=by decide +kernel
theorem a18:Q 288 [0x4d98c,0xe5cefcedce9cedce,0x7cebcc672ec80cc6,0x72e74e03073ec924,0x930964e5c925d648,0xa49309071e6eecc2,0x5d89b7644dbb098c,0xa64936f3573472ff]:=by decide +kernel
theorem a19:Q 304 [0x3249f3b24,0x924824124a649249,0x24904a84a49247ce,0x7cec9f3cac925d3d,0xf75d8e9ebba77eeb,0xaec3cf3b73df3c73,0xb73198cf5cf3cf1c,0xe9cf3c1cf9e3839f]:=by decide +kernel
theorem a20:Q 320 [0x9448a482492,0x493ff3f73a73ff4d,0x927ee9b39f3ef649,0x66f7596536e92cca,0xe5672eca6c974924,0x47195972592565d9,0x66f4ca6dd6536e92,0x4c65364b24924824,0x92494cb2486432ca]:=by decide +kernel
theorem a21:Q 336 [0x104ca7532,0x9940f74964924924,0x904a4808012932ca,0x6594dba4b2c92492,0x4920924ffc03f73b,0x7407407c7de75e89]:=by decide +kernel
theorem a22:Q 352 [0x2659153a9,0x12820098924ccad2,0x6d24a4ad18d24102,0x520894924ca6d04c,0xa75240044a4918d7,0x9d32834a259744a4,0x9d642653a9240208,0x94903c3a9264c682]:=by decide +kernel
theorem a23:Q 368 [0x990104c888264,0x402082484400492,0x6d9404401291ff9e,0x79fba499659483e8,0xf3d07ce7d05d2499,0x4da49965947ee8f1,0xd249265368249224,0x944a4932cb299bd0]:=by decide +kernel
theorem a24:Q 384 [0x32c9,0x249309259e5a2496,0x4464a4c924930924,0x952410c7348218e6,0x44c8639137248639,0x13714012252483e7,0x6e109d09d05cebc0]:=by decide +kernel
theorem a25:Q 400 [0xc924,0x92a124a2500074ea,0x1b8885e0004a1bb2,0x86e85eca17b3f365,0x96596632cb2c98c9]:=by decide +kernel
theorem a26:Q 416 [0x51081223fcd0fd01,0xc514ffd11c543744,0x795a24514fdcd1c5,0x43f43f11927dec92,0x4924924924924b3c,0xb259249241249249,0x2cb24c5196596656,0x8965924927584924,0x924b24924c509249]:=by decide +kernel
theorem a27:Q 432 [0x91e63743bc4,0x690e28a8ae6ce8fe,0x2a3fa47744f64c64,0xb24924924924a659,0x2492542492517e47,0x915d1bd1bd13d19c,0xc68be8ae8ae89e63]:=by decide +kernel
theorem a28:Q 448 [0x24a74924dee9,0x22527c9fd94898c9,0x24924924930b2492,0x480492c924924c91,0x9654820891f207fc,0xad3690e4a3fa4ba3,0x7a4b84774673198d,0x17c51523cdbc3dc5]:=by decide +kernel
theorem a29:Q 464 [0x2,0x4d74924dee91299e,0x9b496e4a5fa023e2,0x8a98e94e22e2a63b,0x2637572c43dd763a,0xeba9b1454bf49f10,0x7150a2a07a5ba578,0xac92492095092594,0xaf25924924924924,0x94926d204a4fa49b]:=by decide +kernel
theorem a30:Q 480 [0x13bd050f167145,0x50738715f1541d94,0xdbaeae5a7f8abbae,0xc75d75d4da7ba09d,0xe29e28a9de6fe28e,0x2a0022524cba937d,0x13f1454e74d7137,0x1539d931bab9625e,0xebb1d75d4d8a2a6f,0xa678938a4a67a49b]:=by decide +kernel
theorem a31:Q 496 [0x32ea25a47b2,0xe8ac4eea6ef18748,0xf3198d41d992b31a,0x7398cc72317f75d7,0x63aebb2b74031a83,0x98dd1776594ff089,0x6ec75d51775d75d6,0x2775d51775d4f774,0xc60204c002019802,0x318063891eca77a9,0x2b31a6f98cc72316,0xf00130000980004c]:=by decide +kernel
theorem a32:Q 512 [0xc92d2438a2aaba9f,0x8d78aaae631a7145,0x41f5371553d53d0b,0xd05d51d4fcd5d4dd,0x4bd4fcc6949d4dd1,0x97a97977a938012d,0xb8411fc051f80008,0xc6008e28f88c9477,0x4634c98d3a921234,0x8f640c7a50f08c69,0x931a11ba926d7123]:=by decide +kernel
theorem a33:Q 528 [0x2b,0xb81228220a8f2434,0xaa272406c814fe0,0x5674a6f0cfd5bc05,0x2f5677559c29391b,0xc31bb157e18d370c,0x60c6abf028fa4bc9,0xc1242ea8bc813a0,0x2906fe41b76511d9]:=by decide +kernel
theorem a34:R 544 5 (p [0x820,0x8aaeafeec1e75875,0x4f084e28a2abfabb,0x8efabfc7475e4577])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25))))) (A (A (A (s a26) (s a27)) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))))))
end Cp10u2d5
namespace Cp10u2d4
def R:=l0 B p10u2d4 p10u2d5 549 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d4 i n:=d4 Cp10u2d5.safe ok
theorem a0:Q 0 [0x9c2,0x6991c07fda6876d9,0x2d51043e11acb2c8,0x81ff2c8979647bc8,0xe47625e0192c0572,0xbe0202785a42e,0x84009d9015c08e07,0x7037890b819c9db2,0x3b601fed8902f815,0xe64700df6d36c02c,0xc013c202380fd040,0x4880dd03da081ed,0x6d900cf64a0200be,0x62709b4c8e01389a,0x1db6c4a402f29a48,0xa202747647bcb647,0x64514495803e00f8,0x4ec8e00bedb69b61,0x52d5100fe5a43eb2,0xc8805f245e596472,0x2007d21f47645e01,0x92f0a2324003f047,0x1f2c165b1386c4,0x94c01b045148edb6]:=by decide +kernel
theorem a1:Q 16 [0x4a26329a28a28a3,0xb23a230a28e44468,0xa24ec4e015f18007,0xddc16615f6700abe,0x58479629e4f690fe,0xdb6db12530ab9286,0xdb0c8a38617600be,0xdb6c0325907b93aa,0xcb525609be097acb,0x2d494b3c4924edae,0xd75d916514724446,0x8ac91ef2c9145141,0x4f241ee147c23581,0x7e13fc234137c884,0x9d108383bc19e047,0xc03f05b80bc13eeb,0xa904bd9093b2b211,0xe29839f211e40c7c,0xb14c23e2308bb20a,0xfc53d821fb08f00d,0x692d5105fac2359,0x2452c81be8248069,0x229611ac92d420eb,0x8d2c0d741247b44,0x94c929e591cb6c8e,0x47228a28a2883fc9,0x7ba20ef29839c94,0x41bf81afb64414f9,0x145101ba28e4404f,0xb023f00e4fe96a88,0x33f031d625acb220,0xa7cb2c8f791c8ec4,0xbc034592817e0b70,0x57a2914414e8a3b2,0x3de5b64514514b54,0x413ec825d6596441,0x1f9644bc9147bc8e,0x4700c964ec2021f4]:=by decide +kernel
theorem a2:Q 32 [0x2eeb,0x6082c12f419f418f,0x89242a4177c12703,0x7c0cf8406f5914f0,0x5bc205329847f2d9,0x6996cd30cb8018f0,0x101bd041b6022986,0x1d0410521711845c,0x212175b485f215b6,0x17f815f088171220,0x41e68203fe424981,0x7782122924920f71,0x984990914924524,0x9da4077c02bc0bbc,0x1a14ca653073ed82,0xdf36db0bb4c15703,0xb89001af200b30c,0x801671ab40210027,0x579984859e64708f,0x65a6d8948a68a334]:=by decide +kernel
theorem a3:Q 48 [0x74,0x27727706fc20eeda,0x11b08b601b602750,0x4004e871d0410423,0x836f62304dbc712,0xec273b3675ddb60d,0xfed9dc4c47121b79,0xa62435f213b2c036,0xe30752452c235925,0xa86dd201af41247b,0x2647835e86c8e1b2,0x3863ded91db49fc9,0xd84043e84e134c8e,0x3fed343b6c1a726,0x40a7c03bc0d3e902,0x8f00df213a409fc0,0x33c27e648813784c]:=by decide +kernel
theorem a4:Q 64 [0x455c0c,0x104003de081ed0c8,0xa082c7bc23c21844,0x90c124deb0249286,0xf249a09209286f24,0x9bd704924b188249,0x9102317613602014,0x80354882100a84,0x10850589093b8010,0xa92432c9a0002761,0x90a1d700f9323185,0xd90c2a291c2ed802,0xf96476c9047075dd,0x7401e4a01d701145,0x1c23491c96db228e,0x3a38073dd0360e,0x8a4873c6c3021c90,0xa786446d80ffb6d,0x8900a688089ed1c9,0x1d91caad8228a3b1,0x3b080879a1384932,0x380fe26874985db6]:=by decide +kernel
theorem a5:Q 80 [0xc885dd745484,0x5f88ae8a20f75d03,0xb88bf2770745103b,0xae81bc44f91c1ff7,0x443e067c28a1f7c0,0x676407bddcec02ba,0x5fd88a8e0f3bae8,0x15d2d7085c2012a1,0xef4192988f249298,0x3a4809e012530534,0x442e1e7004710788,0x1d08c3fe03ee4e45,0x1db6db00ff6243de,0x3ce0228a45147b4,0x7228a28e01becccc,0x1dd7450efc243bfb,0x6db63b6920115703,0x41000f68207b432,0x28211858f7847843,0x8022ae00c230804,0x230008ab81820100,0x7ce4022ae061184,0x108c007b4103da19,0x141058f7847808f1]:=by decide +kernel
theorem a6:Q 96 [0x123805308218,0x207b4114504163de,0x3fe10c24ba2cc3d,0xd11bc25d82ed05db,0x23807a6dac7308f0,0xb89454d5a2a230a2,0xb08c6c8e88e451b0,0x228924a04c55c9c9,0xa049209249449209,0x249d80022ae00c23,0x80423000480187c,0xe427200929a08e45,0x145148e1b0115703,0x41000f78207b432,0x2820b1ef08f08612,0x7208a2863de1b65b,0xd8911fa08a18f7b,0x6cb65b1206451031,0xef22323b6570db6c,0x892ecda484c9b413,0x8e6da61b4384d89,0x11bec8eb1ec36d24]:=by decide +kernel
theorem a7:Q 112 [0x32d,0x458e0322af019559,0x53644623fcce556,0x49965904ba580a9d,0xcae14fa15fe15be,0xc235964891578153,0x8c30c8a28a3b01fd,0x1cb6047ed890053e,0x88089ed1c91c8e55,0x6c11451d80137921,0x550032cc2082a4a,0x410daa069a001378,0x14b8a3c2011ec000,0x50e8018027e4c166,0x287019133a0caac8,0x97d09fd913bb2c82,0x5d6492004de0099c,0x2086081ed0451410,0xc08f4400ec64897d,0x45044f68e08a396,0xc3600d0144000141,0x2b8004080345d844,0x8960d002824f401a,0x811a01aac08034,0x524036248b92c720,0x93e4924920906848,0x1040b18201278424,0x7104249249924926,0x12bc824127c92482,0x220091c9082a8018,0x2082a4a410595dae,0x69a001238c23080,0x423000400c0021e4]:=by decide +kernel
theorem a8:Q 128 [0xb5c02984000,0x10001bf20000298c,0x3c2000c1c00800d7,0xc8494d01b2288db2,0xd86c004023d8180d,0x2241241641000000,0x7b000c9041008c,0x8000046060004023,0xd808c800b5c90801,0x825420a929041657,0x6b81a68005ae30bf,0xc04a808f6000023d,0x8180067c9806459e,0x8657217be177ed81,0x8eb2c90005ae0000,0x4a40200990002d,0x7184602118002000,0x5fc800540400002,0x5401802de41678c8,0x5ce2df057802d700,0x59e11ec218208a28,0x20b1ef029f086124,0xa630c2c7d810e09f]:=by decide +kernel
theorem a9:Q 144 [0x150304100064f820,0xaa192082cae11e06,0x9a37741910380531,0x93e2994c63e2f729,0xe11a42e729a11a29,0xe4c8b7f322bf29c8,0xc23eeefd8dbd21b3,0xb2207c99596298d7,0xf2c85df9611a646a,0xf846b615be11c87c,0x22f900f11a7e640c,0x317032b80b9f6d95,0x486d821e91a02a06,0x82540030f410550,0xc53410595c23c0d3,0x42a001839210552a,0xca84094820b2bb,0x5c0d340118030700,0x200203001b790611,0x8402118000082080,0x2640004104014e40,0x150048e00c104000,0x908200990000008,0x208007fc831ec201,0x1ec0009082009909,0x1a38405ae867e001,0x978410183924a082,0x244de483dc910c20,0x1238298cdc2011e,0xc0002003ce003be4,0x197805340a632716,0x794d14ca631f1539,0x4e460e7431745377,0x2011ec0000264]:=by decide +kernel
theorem a10:Q 160 [0x150304,0x100076f820aa1920,0x82cae11e069a0000,0x1db80308c201040,0x539120904077e1,0x42a08124a245021,0x4077e920821dba48,0x291e415748000000,0x7bc10400048053,0x9000000920802520,0x4c55c201455c0048,0x4100199000075e3a,0x70804387002020f0,0x29f20ebc601ff10,0x3851c27e001d3a01,0x8c0010000e7c01c,0xbc800dfc0c104001,0x9ba023405fe86298,0x8d04161c7e11e10c,0x2001c38c23080010,0x7dc009fc80455,0xc0c10404601ed040,0xf6808f22820b1ef0,0x8f086100091c0032,0x637f080515700204,0x801379065f89009d,0x934377c367db04bd,0x6592197ec040e127]:=by decide +kernel
theorem a11:Q 176 [0x90ec028f1d,0xd742ce4ead4c1d14,0x3aec84bb20b8482a,0x18f68e4700f0d36d,0xa1d8478544002000,0x821016ad410eac4,0x1ab040729c890400,0xf9d05925ab092000,0xf7dd0994e80e84eb,0xa531ffa490487ee8,0x26db2b2c100f569d,0xd5a49b69485c01f7,0xa4801eba08d58460,0x46a77569234048d,0x82100080044a8,0x2110122126400029,0x840000c720750f9d,0xd1efba5303d74b51,0xe784025478e814f2,0x492987a48024a635,0x688f3c123c700228,0x845147b470451c8a,0x200efc0435400252,0xa4ee09086a96609,0x250aa85554077e92,0x4aa4914820afa000]:=by decide +kernel
theorem a12:Q 192 [0x10,0x40b18201421a3c10,0x4220849248a028a0,0x8050867e20860848,0xb200241042023dc8,0x21106c5390082058,0xc100a1091e082110,0x4249245020804102,0x19bc104384136d9d,0x1465ee88bdd0bbbb,0xa0410082043278,0x20844136d882f00a,0x3e775d2988bdd760,0xa36cec147be5318f,0xbb9dc03db6db60df,0xec16fcd3207a4100,0x77e104030101240,0x50208041021dbc1,0x42209b6c0410410,0x2187c10095f0826d,0xb0020802c42183c1,0x93c41092491499,0x3682611cdb4db438,0x4d8048402a104284,0x82c84ba28f3dd659]:=by decide +kernel
theorem a13:Q 208 [0x1208df8647,0x119f23dac8968042,0x80542084402c8e8,0xa3af7445f8ba1a71,0x71249149766d2087,0xe082001630402843,0xa7820848be209891,0x3c87e2917f1770ae,0x8a39f7488e43722b,0x913dd9a422390fe4,0x1cbc21bc114100a1,0xe1c410c10916400,0x41000b18201421bf,0xc10431ff104c63ff,0xf315240105c046a1,0x950100f561d89235,0x2340022f4e8a3777,0x428027627433e42f,0x217889e2ded3207d,0x23c7fffb1b7b4d36,0x9b4db4da6d30cbb4,0xda622f410596c420,0x85586ce104038ffa,0x763fe124db4831e8,0x84e22f75d82ecee1,0x47ee531afbb9dc03,0xdb6db60e3ec187cd,0x320f909c44f16f69,0x907e91e3effd8d3d,0xa6d34d86d36d34d8,0x6da6d36985fda6d3]:=by decide +kernel
theorem a14:Q 224 [0x494f,0xca6fb647145f627f,0xed89780598297845,0x2728fa08009128ba,0x81ed1ed164f740f,0x7b2c02cc0450f283,0xa08009127fa08208,0x23da2c9ee36d9225,0x277ba4df243e04e,0xf409cf8135ddc113,0x89ce4ed91deb451c,0x4cfd88ffb4249bec,0x326ba2914499f922,0x8b476c8a28a2477c,0xb1ed1d992497e480,0x48aeba03a4804924,0x92012484e924bf77,0x8c9751746263bae,0x92bf3a4877498e09,0x6e3129ddc8274925,0xfa2ee25939d25b92,0x8a3b4d91f5e45124,0xfa3312f11ff4c492,0xbd868129d14493e8,0x222a3b64514b2289,0x1dd148e11ac4a449,0x724391bc9db23891,0xfb623fe4b54492ec,0xacb08d64491f9648,0xbc9123ba391c8919,0xf64592487c8e23fe,0x45123be9b12d647b]:=by decide +kernel
theorem a15:Q 240 [0xd20663f646,0x31be58979129f30f,0x6d847b6c4b0d031b,0x9386db23893e1147,0x6d891fb12c971c9d,0x512b2d7183f181d6,0x81ac894b3249c4e1,0x75db5d9165147244,0x468ac91ed1590a8a,0x28c5e4971cc4f896,0x8c3ec985c9c58f30,0x7e44bfe5df44b7e5,0x9f293e28f937cb0e,0x2925cade9181d92f,0xfb31874cacc32dbe,0x44bcb22cbe6197dc,0x965ef61b0d92bfe1,0x1ad8bcfa40cbbec9,0x31875192d7e4c92d,0x944d744baecb3991,0x1a676496a8963d62,0x5ac9229958b4e824,0x912c3258796d91db,0x2391c8a288a8a25c,0xf24b8e896fd865b7,0x24b5e4a25a7db6c8,0x95dd144a2e8933d1,0x451c2923f62afa5a,0xa259fc5974cac235,0x912bbe59647b451c,0x8e1517b08c9458f2,0xc395fd148a257745,0x1d91ef2391d85451,0x4b544adec959d32b,0x2c8957f2cb211a28,0xf68a391c2a2c0572,0x40a7e10452f5bd69,0x3a4e61a29b949ca1,0xee955ca9e3d65472,0x76c8a3b628fec507]:=by decide +kernel
theorem a16:Q 256 [0x1d46,0x3f4498e202e7ba49,0x30cce2431d24122c,0x2492e3924924bf82,0x924924e61c00b7e5,0x3774ccea6cc329b0,0xd865b7d8cbfb12f4,0xda21916bc9cf9dc8,0xc6e4b7c02cc32819,0x5c6ad2413a4eac32,0xea74932bec2e4712,0xf6176dbd64e642ce,0x993c929a186477ac,0x6db6d8c8e96a8993,0xf12d32b2c8991f2c,0xb211e47b451c8e14,0x47b08c9498691d09,0x4536c34514514764,0x7445144547222327,0x323128c7f895e497]:=by decide +kernel
theorem a17:Q 272 [0x4e4ce25ec6b,0x724a64e4dedb228a,0x28e476357edb12a2,0x35bcc48826471abc,0x4130db25aa26b7cb,0x2cb226afc8479659,0x1c8e11a3b22f611e,0x11f26a734fc00c5e,0x55774d4e69780189,0xca9ee9a7cd2e2187,0xca8eea4030c04280,0x13261761e8904113,0x28f50030792e999d,0x6c30cb181cd1e8cf,0xeea09199d17fca9e,0xe9a3c22a7b3930f1,0x97c205361b0cbefb,0x1a1d644bcb0067f0,0x1153d4dfc2002619,0x9dd04104230bd64b,0x2f78c66f4dad1045,0xdf449df8175f281d]:=by decide +kernel
theorem a18:Q 288 [0x8f0e49,0xd7f1cdceffa43e49,0xddf08e5676fc8a27,0x5739f9cbcdee6cfc,0x6c738f9c3c92fca4,0xb544e6f9649158e9,0xe9249226464e4722,0x8e11a3b647239145,0x145144ece49d7d13,0xaba274fd593a5791,0x393e471d1d145145,0x1c6bf47638bec707,0xc48fe52d5139fe11,0xacb2c89c9f2cb239,0x1c2347645ec4bc8b,0xe494737397a29144,0xe4e8a3914708d1d9,0x14514514b544e3f9,0x659644e2f9648bcb,0x2391c8b47645f3b0,0x8c46334b544e1e8a,0xcb2c89c1f2c89792,0x26ff472391db911e,0xc23546681bdf11bc,0x9449bdd228a39147,0x8d1d91c8a28a246,0x7921a2492406ef80,0x8de4a24dde914514,0x708d1c8ec8edb644,0x8ce8938dae6cf850,0xf3739b7c9c88db1b,0x1e6c50724dae11c6,0xbf9b4db13fd2d513,0x679b1d14cacb226b,0xfc84796423451451,0xd917b12f08c464f7]:=by decide +kernel
theorem a19:Q 304 [0x2543bbcc4a88e,0xdf0900f2e11821d9,0xc984810924ebe208,0x48249249d31d5e1b,0x5c0c78f1b0104224,0x62080463484888e3,0xa3c9b6c4a4923a12,0x8cad145145147447,0x228a384611451271,0x389c797377e24be5,0xa9e5f2478fcb22f6,0x91e676db73b611ed,0xb1278f26464edb23,0x91451476d891fb6d,0x8964ebf96b9658ed,0xf965962713b5276d,0x76d76baec8a28e48,0x88d1472cb2451451]:=by decide +kernel
theorem a20:Q 320 [0x90fce02924024,0x87c736f8b0fbe843,0xdf9b7e490467d792,0x4021edcdae2c24a6,0x533db8c6cf3d79f3,0xcf8e8467bf272396,0xdb1b1f6db6c0a6cb,0x2c94d911b392cc92,0xf127b729a1b6db1a,0xff0b96c7a7589ca2,0x101ebf3a4e126930,0xc2c471e9f6c4b936,0xd364b544f5f89699,0x59644f4f965908f2,0x3da28e470a235b08,0xc9cb617632793232,0x70bb6c2a28e176db,0x6c64727280193f3a,0x4e134c30b11c647d,0xb12e6db1e7e12787,0x86e73cfa877f86df]:=by decide +kernel
theorem a21:Q 336 [0x124884741f,0xc924081f80aae244,0x2380a406c9241102,0xf0153d07e84407a0,0xde255c82490c9100,0xf2411882429fc920,0x8d05f24924121ffe,0x29ba5ae413ac92e,0x500e9164a623cb28,0x92452f4494d14d20,0x9cffe7f7c52740fa,0x5d08d01fb139145,0x1db6db147f128072,0x4ffe8e451471fbd1,0xc8ec8e4722517449,0x8a207f7989824132,0x38fde24130c364b5,0x44fef9659644fdf9,0x8f2cb2391c23476,0x45ec4bd917c80000,0xd64001048969011,0x46a0ca88d512002,0x3eba0535905243f3,0x9f7e4021f3cdce2c]:=by decide +kernel
theorem a22:Q 352 [0x24a6823b238,0x6c747c32d912eb13,0x96d823b1cfcb3f99,0xc10df96e7223f221,0xd9db60b62cbe272d,0x81cdcb1fb6d8e5e5,0x87437a390ff90ee5,0x7f250de4a386d822,0x8e176393edb6c577,0x58929ad8219f638f,0x95bd0af96a867670,0x42fe4cf2ce29b223,0x676da04cb2567649,0x42f9386db0451c2e,0xc717ca6d8abeb642,0x793822323b1c3d0a,0xe64f258611186191,0x451152d8e0f96c84,0xfdb191f665045044,0x545245248a26ff45,0x23846b25aa285765,0x22b2c8a13f2cb245,0x228e470aae25aa33,0xd85c23417829a034,0x4ab80d92209e4082]:=by decide +kernel
theorem a23:Q 368 [0x8ff29a6420,0x3cf7e77f47b928ef,0x4c8d8eee8e72726b,0x6049276f307a2bf1,0x249248c8dfc8cfdb,0x6c16c607c8af6597,0x502f8bfe8df4eb28,0x174894f9c5329a29,0xd11f23c8d74721fc,0xa79d673287729b22,0x3cc32997dd869233,0xd940bb2994cac534,0x63e59221f26517e5,0x36516ec88c47b12c,0x465efd8979958227,0xf2dcec87fdb40b62,0xf3ecab08a279731f,0xecb60b48d86ee40e,0xce5cf2592492422b,0xd90482492452493a,0xf924922924971d12,0x494c929e07ff3db9,0xd5cb7e8afc1d44a7,0xca1bca78a6534539,0x4e47b227c3ac3299,0x6dd8631e3e478c6f,0x986494c9c0e9e5a7]:=by decide +kernel
theorem a24:Q 384 [0x1240d4124864,0x92082243e195c951,0x4501c7dd99d26412,0x413238e2f11dccc2,0x986c4b1b0920602,0x901b2490438fc905,0x8dd9207248209208,0x472444e2f041188,0x470625a482492f5,0x96512492351493c4,0x994841130f248049,0x26e0235941648449,0x7ac24db490091f41,0x1ab72304a2480091,0xa5327095a6d19925,0xe927091f61e4b548,0xbac92e521eb14f2c,0xa249224a69248b9c,0x7f42521e4a391451,0x451c717474d91464,0x2907651fe4840f9f,0x3cf0e62f48394d1d,0xe1d40b9f1cefe627]:=by decide +kernel
theorem a25:Q 400 [0x27288408e7,0xcea40049f808dc16,0xe4202249b6121242,0xa4423c10d8a40020,0x8df52082406c347a,0x600235646b8000,0x88dc824028847000,0x684ab8150020919,0xe00501b0233fc884,0x7924104934023922,0x4dd18f04d008e0c6,0x77400c0046a6517e,0x1904bd7348c461,0xcd0a682f3ebe9349,0x9222be48847809,0x90ccf249249127f0,0x4497c8c39108f248,0x209248608c402392,0x249d14f04d008e0c,0x65f0000008008020,0x1d11dc268e88c3da,0x4986270934986162,0x3912fb625c9b4da4,0x81880d9240917819]:=by decide +kernel
theorem a26:Q 416 [0x1b061,0x92cb3830d925b3b3,0x3894bf80c3c8baf0,0xa8a391c85cb6c94f,0xc480f259d2beea5d,0xc0612de4e4623b25,0x5f129679b08d1c94,0xfdb6da25aa295f4a,0xbb2914cac8a53f2e,0xd644bc9114468a28,0xa3b08f611a40d102,0x515611000084012b,0xc12b1042840051,0xa0410402802542,0x8620858824a12946,0x1d3212652480b929,0x2490492241c3b244,0x23c07e714f3e4c90,0xd4e11fe83f3ef9e7,0xe44a3bb0a6925264,0xa3e5023dd06eec00,0x28248a484482a08e,0xf0ec90d80d156926]:=by decide +kernel
theorem a27:Q 432 [0x10080434011,0x3af21b1610052216,0x208b16429a121b90,0x8a12d6253ae8a6ea,0x25229a48d28ed91a,0x7239148a28e47644,0x929c8e2510103a80,0x86802273e4362c04,0x4e3804a73ca653c9,0x149bf2538fb229bf,0x2514dfb24a28a34a,0x28e45779147d68a2,0x8a21145147267c26,0x1a01675d4dbbaeba,0xeba9af4d3bb1d8ea,0x65d2ef1d7535f23a,0xe875d7668eba8a63,0xd2de9a713261d2de,0xebaebaee25a67c97,0x518ec75d752fe967,0x2406c361a5fc6095,0xf4cb80d263c12d30,0xe48c8a28edb64abe]:=by decide +kernel
theorem a28:Q 448 [0x94545ec8a,0x8ea594ffa8cd24a2,0x9f752bb28928a93c,0x62a28a28aed1454,0x1e8a28a288172294,0xf445445c4a2a4745,0x9151451a722bbc8a,0x29ef451451446c89,0x2d1c8ed147e492a3,0x745111c88c451469,0x48928aed14494512,0x51251517a22a28a3,0x4a28a28fad1451d0,0x228ec4a2a2764545,0x14694722bbc8a29e,0x74514514514423b2,0x223db224a87d9003,0x151c8aef228e4b6c,0x888d1d9127285c62,0x464514541f3698dd,0x8225150b80c54514,0x541e8a39175e4514,0x5108a2888d1151c8,0x92110092540f0926,0x1268242c9f709c7c,0x1864a81d1907a29f,0xf61929f725147d68,0xa29ef45144479144,0xf68a34a223a51453,0xce8a28a38b513bf8,0x94efb22c8f6c8aef,0x228e2f0186d847b6]:=by decide +kernel
theorem a29:Q 464 [0x440091254fe,0x12220a4808a2022a,0x9f54b853ba5dc2a7,0xf05378c152f8299d,0x2de151e4a3437429,0x7c9002a1d104ec14,0xaf813b0527a59c14,0xe02656a3f44128ca,0xc651bd0c448128ba,0xc3751d0961ba4ba9,0x50f92543934a24c8,0x3d191b2cac8a2592,0x69249454fe2baa5f,0xc2924a81c9249249,0x2e2752713892647,0x23651ca4f75a85d2,0xbeea9dc9a54dec3f,0x5928a8bd4ceed4c9,0xd14be8eca4751f8c,0x9bf4aba89d43e9df]:=by decide +kernel
theorem a30:Q 480 [0x1253c927,0xfd9453ee534e792c,0x3cb65a9451453df9,0x1191c88449563e59,0x6a7228a29e7476d8,0x625261a29234a3b6,0x469c8c45144f7b23,0xa2a608200abf0285,0x912abfca96514f05,0x57a24a68a65355fe,0x4556f89d300ab718,0x94556ec8a8a28d28,0xe4577914554e8a28,0xa28a28a22e44468e,0x476895684822abe0,0x14c84aabf6451455,0x4fb23b0c4c1a228a,0x2aa79b5335230000,0x1100000080d4950,0x1a9900406809,0x201000900406c092]:=by decide +kernel
theorem a31:Q 496 [0x24924aa49,0x901a3195943e8944,0xb0f60a14f3a21253,0x29a50be24a796c8a,0x28a83f228e47228a,0x24c19d0000052000,0x20040000290904c,0x811402010d0048e3,0xc86c584014903504,0x8240159f4c84c834,0x88a28a79e2306db5,0x23082481c9208249,0x208c407b92229e78,0x20d4c861109567ec,0x8a28a79d1d862510,0x1860226a211a46c8,0xa31186ac2228a249,0x289a494638e4a049,0x2a07249049249209,0x49528a718f49941a,0xca24996724cc83d6]:=by decide +kernel
theorem a32:Q 512 [0x64a72178cc,0x81931944044d24e4,0x726567ea3f651659,0x8893113aa4512492,0x4924ec4924924ad1,0xd254a48ad1c24967,0xe5365267511c7759,0x4ca51ba159492495,0x2922904092494a12,0x92492a514e31e932,0x834a2656499517aa,0x514f2cdc12534c34,0xeacbd44f866565e4,0xd289453563ac19a5,0x12b1fcb27d91292c,0x7d2469476c8d391c,0x8a45144f791c8a4a,0x949158b849040924,0x944a245c92492a52,0xc3d60e9328359289,0x5fece4932ae7c92b,0xfc9a512aefcaf767,0x255df965a9c8a28,0xab7d11b6c11c4a2a,0xe76454514694722b,0xbc8a2adf45145144,0x5c888f6c8a48ab5c,0x2486a22490171292]:=by decide +kernel
theorem a33:Q 528 [0x924,0x1254a48ea1145148,0xa456c924b7f75322,0xa453a569fa46eb14,0xa6538c7a32376a6b,0x2cdf49194d64f992,0x992c5c2b0e944a59,0xbb0d0a3249049529,0x23a845145229142e,0x492400a404b77402,0x55304b2820208230,0xe2b2232296590ce8,0xcb24aa1d9446c8a4,0x904952923a845145,0x22915b24924924a9,0x4ca29c63d26506b2,0x5246b24924104952,0x922b4708a28a4522,0x85c92492a514e31e,0x93283592899c9265,0x4aeb24924568e904,0x924944a250a4a49,0x24a94535b7a4cad9,0xd6499499c924ca93,0xd25fd24904952923,0xa84514522915b249,0x24952915af848240,0x924944a250b92492,0x54a61ad5d2650696,0xa528932b62d26548,0xeb2a512c3cb4f670]:=by decide +kernel
theorem a34:Q 544 [0x24a6986eaf3,0xd44f924925494d32,0xb251267591a25248,0x2092a4944a252275,0x850915b24924a92,0x51289482011285c9,0x251944a48c251251,0x44d28a28928a28a2,0x8a4b8f2512b7744a,0x250a8a28a4521692,0x54fe4924ac5c9249,0x2492578e924124b6,0xf4932eb05329b299,0x5235986924924124,0xb674933a82994d94,0xca91a15869249249,0x95c7a5dfaedd2657,0x3e89499659494ee9,0x32e977e8a694de98,0xf533e492edd32b97,0x4ca4ca6594926575,0xe931e925c394d329,0x94ca65463d94ca5a,0xbb32174c3f594d96,0x1ae9ca65325b2cb2,0xca4973e8a6b974ca,0x5132ca4932a67498,0x749254a4cae3d471,0xd70e9328344a5196,0x5252fa25524ba2c7,0x1c95bfec2929bab0]:=by decide +kernel
theorem a35:Q 560 [0x4000023544c,0xad9c0d133e02002c,0xc000001202241014,0x8410013222410029,0x250000558001b005,0x980050124b470044,0x14d46081034006,0xc367742f090601a6,0x810000d0a259f802,0x5704258400a400b3,0x32000194803408,0x9002a92950410001,0x79f1184b0dd9840a,0x27430925324918f8,0xec8241204a279a49,0xfdd49000244a2112,0x80091111a125efa4,0x8049008d6596184c,0xa61861a5eb80a9c9,0xd1430d2993a2a4e8,0x912d48c046185112,0xbcfca96514f0567a]:=by decide +kernel
theorem a36:Q 576 [0x148,0xc9860409d42086a0,0xab1649080858288b,0x7f424363a109146d,0xa740400084405200,0x810000016ee10000,0x905981690100045,0x9a1a80bf70120003,0x53200802005211ec,0x17ee1941322201,0x1ec0017de1941322,0x2017de8201322200,0x5202cc0000002404,0x4820290824c88801,0x484b30190005f386,0x50510402f9c04800,0xd4c802008253501,0x4143200080122400,0xa400b30000000901,0x12080a4208264440,0x1a0400000406800d,0x5544b6f006c212c2]:=by decide +kernel
theorem a37:Q 592 [0x20,0x5229184e1029c520,0xd01b3400d0140000,0x1461780020846003,0x5606c5eb3649214e,0x48c27834d09db018,0xc9ee92534361b0db,0x6db191f625a40d02,0x2cc22583e0900001,0x88a104120804514,0x5dfaa7e07626bd52,0xe48761306c000100,0x6aa0d1005f7800d5,0x12edc00c17603889,0xaf0982e175e96f0c,0xf603c0bff0104ca,0x6406690932b9f015,0x2f134e0250a7a0da,0x20020023594cae5c,0x5ffe80040434200,0x1a0d1003d800d512,0xe3c008c102020340,0xa8068802fdc006a,0x8970e00a1d0c4842]:=by decide +kernel
theorem a38:Q 608 [0x996e4b23d95f846,0xb319d94f846993f9,0x14590ec6fe7317d8,0x9f010fcba92d5163,0x3e59245663fae524,0x11253251c23591cb,0x6c8e47228c451459,0x2e4b23d164394c94,0x58ff8c798efb22c5,0x7c8a3ca28a391dac,0x780ffce440696a8b,0x1bf2c4b596458af9,0x65b9591cb625e25f,0x3900c94c6762fa29,0x1458ae8a28ee5648,0xed114720c4f2589f,0xb7cf6c8e11a28f3b,0xdb6e56c8c82400d,0x9186e048800a0d24,0x52461f89214c4906,0x1244d375d7536ec1,0x60b058c478c2fc1c,0x79221648c4741162,0xc90a6848239b4509,0x6b34e4864903a249,0x20741b2431d8c7c1,0x486675d65d4dbb0,0x582c1630fe309f06,0xfc0028a9d761bf21,0xcf14929a08a2b6a3,0x2211d11451c88596]:=by decide +kernel
theorem a39:Q 624 [0x335d99f195e0966,0x7c653827e64864f8,0x9198e208c9724992,0x4249647824902c84,0x93213b464388332f,0xe484cd11cc77476d,0xb490948a68a2e928,0x98d14514514723b2,0x203464451989d89c,0x198eb059b31f20cb,0xfcb08f738a6b6d36,0xdb048965f9386db2,0x8a28a176db6d922,0x4b2c8f2565a92b32,0x7f2cb2279589256d,0xaed75c807b228a39,0x2223451cb2ca228a]:=by decide +kernel
theorem a40:Q 640 [0x9c9,0xa3f3123224b45168,0x7c9b6d869192d274,0x5a3e8b45f131ff27,0x22d0fc8b41f23917,0x9147230a223a7667,0xfec23d84680a28ac,0xf737b8ace7419ef8,0x12cf7c2ed8545111,0xa28ac36c23db6c85,0x1456779bbc3ae2c9,0x4920919df34259d,0xf86c86c8a2b6d96d,0x96589d89c99cecdf,0xf9323270bb6470,0xa8a28e146c017db2,0x2806738007928967,0x3a451451c23591d9,0x1c23da228801d159,0x9be292cdf91e176c,0x2e15147168e1b487,0xd6c88b99ae4c65b8]:=by decide +kernel
theorem a41:Q 656 [0x64,0x9249849228b85469,0xcd47c2e63bb3cb48,0x91451548e73f158d,0xec88d0a28aa2f39b,0x8ac6748514569f9c,0xbc562fb24924c245,0x170a8d38e4f85cc5,0x725a7e8b22a28e45,0x7791451488d9125a,0x28a3b33cb428a2a8,0x9ce3ed3715924924,0x9241228b85469c71,0x7cd2fc2a5aa2d37c,0xb2cb22d2fcb225e5,0xb9591cb2b897847c,0xe403c59659119645,0x14514950392d2714,0x5279644628a2a85d,0xa3e2f2c8a28a9ff6,0x8b8bcb248849228a,0x28a8a83d16878a2a,0x3cb249248849228b,0x85453df9a0f85dcb,0x249249248a2e1514,0xf3e67fee70a48440,0x249693c84a849209]:=by decide +kernel
theorem a42:Q 672 [0x4dfc0c104,0x3da082191411a1,0x63dec854d67828a2,0xaa7daef8b35daefa,0x26afccd577451455,0x4b9e7f16b7b5bf60,0xd4f0a8f244db239a,0x8f26d86028aa873c,0xb80c56638240a2d2,0x78f018acbf6b3b55,0xc514553b9e1c565b,0xb59c4628a2a9bdab,0xe2b2bdaae2314515,0x4ce77f15a9ecfcd0,0xa28aa5f3b78ac9f1,0x451693b38ac97659,0x6598c8a28a293492,0x75f1452591ec98cc,0x628a2a93ceae2b21,0xd91451693a78ac7f]:=by decide +kernel
theorem a43:Q 688 [0x1,0x2dc7db239b7f91c2,0x3536260d3239b7f2,0x453619b3e8a6920d,0xb79246d7c9048d97,0x8ec6d788d8f8da79,0x246cfc9241240d87,0x8ec24a653c0361c3,0x65e5be9b1fb128a3,0xb6db6db12d87c364,0x36445db6db2c7b58,0x820853a20104200,0x821003432044004,0x240080006c42400,0x821800010805020,0x15000482142001af,0xe844240008218000,0x40800280a245802,0x400d005d000008ab,0x808d800802004500]:=by decide +kernel
theorem a44:Q 704 [0x1c0e4b428a2b,0x7fd02e207149628a,0x2cb7dbee1ff15bde,0x851456c7a03dbce2,0xb213628a03a500e1,0xef15366314515b0e,0x7ff0f38ac98d0a28,0xaab73fb8addf6492,0x49249249145c2a34,0xe3f7e17375c9c4e1,0x1bbe49326c2239ba,0xe11d86db69225aa2,0xddf65659645baf96,0x44bc91a0bac8e5b0,0x8f08d17b201b228a,0x3557b71e60e2b24,0x9249249228b85455,0x4f9b7f85d4172499,0xb647505f6db1ef69,0x10a28a03a5b9e1df,0x25b9fb6db63301b4,0x4ab42411b8f0001d]:=by decide +kernel
theorem a45:Q 720 [0x1249291d4,0x64c20493a124b49c,0x914944a249c53656,0x68f93904d1724a68,0x228e5de476451687,0xa22a2b2449c8a08a,0xda8db4d9a0fb6596,0x25c7e82396d46d36,0x67fecb2ce0f45303,0x36ddd75d8e0775d8,0x2c160b1c6f108e22,0xfc648e3792411c76,0x41209037fe682279,0x58a28a2d29dc5e21,0xf9208e092401bef0,0x389dbde28a2b6bd0,0x7f8b87dc3eb46f3b,0x85db4e6314515b3e,0x82fc5c1ec8a280d5,0x7e82710b8ae076f7,0x8a28ad9740f883c5]:=by decide +kernel
theorem a46:Q 736 [0x19249249028b85,0x145d4e72fe72b92e,0x9305db230547728e,0x4700f69b6ce57984,0x79914501ab3dc8f3,0xf149475622231b1,0x1db008a28228c450,0xc80a2ab1c06e3f11,0xf8a4e450472da8c8,0xe1b1ef6d82db3228,0xa0316972788dc9c9,0x909c26936134394,0x9b0db625c9fb23b6,0xc301b4453c06000d,0x4000000040274492,0x6a090480391c074,0x9906932399ff3412,0x29b425ed240e4904,0x1249046203dc9116,0x7fc104069ba12c97,0x23edb2399fe2e536]:=by decide +kernel
theorem a47:Q 752 [0x3,0xb1c2145773abddd0,0xe27f153b7d26d242,0x8b8576bbb3f39ff0,0x9df0a0009942a155,0x24f284de8501d8e2,0x8b4b9dc062671501,0x4557780dd7e25f14,0x975fa08a2b6a3228,0xe88a2eaf15159665,0xd6e85145573b9bdd,0x4e2b249248a2e151,0xa7399f3a7f0ac924,0x9201248a28a2a2ad,0xf45d5e8f228a96a8,0xba9d959659174fe5,0x912f2479591cb12f,0x94033d92e975b074,0x78d9cde56f42be5a,0xba3d9c1cef933cb3,0x9d0ecb9fd9db6099,0x64acecb24b9dc9c3,0x6d8228e176733edb,0x157f6427a5aa2e6f,0xcb2cb22e67cb245e,0x591c8e45a3917ce1,0x188c66214f28a412,0x6c993024400506]:=by decide +kernel
theorem a48:Q 768 [0x924,0x8bd1c20902512112,0x85c924926506b249,0x158969265a7eb248,0x979fec10a2acbc06,0x8671638a1e2e10a2,0xbcdd64ef0715f8a9,0xe5e93692145c2bc9,0xde3f9dff856f8541,0x360516901a17c55e,0x2878b8a2d2ef7018,0xa9c5028ab1f78780,0xc53e292f0f411456,0xd46451d1144f68e4,0x42cb1396c06c0c9f,0x83bdf2dcecf07cef,0xfdb6c36c4bd8977b,0x9386db0451c2ec7b,0xdb61b6c647d8275b,0xa145587ba5ddde29,0x7140013613610a85,0x4b0729c4d0a3d0a0,0x5155fee8f018a1c5]:=by decide +kernel
theorem a49:Q 784 [0x145a65a,0xe89f18b8a0120215,0xaa9dca7cba15240,0x2028a472077ec80c,0xa0004842a1553b9,0x43b7429253411db2,0x28e1b351f28b2c00,0x24042a1553b94f8f,0x42a482492446442c,0x9649201503041001,0xf0f820aa192082ca,0xe11e40d001202150,0xaa9dca7c3a140039,0x7cb08542a5abe89a,0x17fa143d3c2028af,0x7f5a7a23c5ee2a4f,0x77e5a492145c2bdb,0xdecf910f85df8501,0xa2bd7d66e87f173,0x8af4f08515eaef3f,0x43b8b7c501064215,0xaa927942d74287a,0x78a2d286f018b3c5]:=by decide +kernel
theorem a50:Q 800 [0x381d,0x369b7bba6cc6634d,0xbcbc514514a6fef2,0x9a31ca635f145463,0x48c6924851451646,0xfe76517e28acc01d,0xeee4b48515ffefdf,0x45b8d5c57fbbadff,0x64574a6537f7bdbf,0x48dd6294ca718f76,0x46ebf9ca6ebf7e46,0x53793e64a64b1714,0xc962bf5ff634f75d,0x7e7baebaebaec7e3,0xbaebaebaebd9e485,0xca6efadd8c7baebc,0x7ca6ec63e14e31f1,0xf7e02a032104007c,0xba082a8229041657,0x8f206a482499d43,0xa920a46964aa4920,0x1202150aa9dca7d,0xba1404c842a15524,0xf2868e8501320215,0xaa92794faf42801,0x3210a855493ca123,0xa14009b31842a152,0xdbca713433742800,0xc60c602150a96ce5,0x3e53e9d0ae07145a,0x515e031978a00048,0x42a1553b9432742b,0x81c26d97a7a6cc66,0x34dbc5c514514a6f,0x9f29a29ca631f145]:=by decide +kernel
theorem a51:Q 816 [0x703b59daae28ab,0xbf483c21c75e2c21,0xf3a53c9bef9abf07,0xf0025077833842a1,0x52ede0af1343a742,0xc1dd3628a2c1be09,0xe39f160ce28a2aeb,0xe08e2c17e0ae5347,0x7baa09e7c7823c0f,0xc00072d0a854ba7d,0x13438f4280126f78,0x6ab808542a5cfa3f,0xf950374280004d81,0x1808542a5cb94e26,0xa05e850040dc14e0,0x5e100846004004de,0x70204f0054064208,0xfa7410556a0a65,0x34154165708f2068,0x2528ff9842a152,0xe1f2713437f42870,0x3a0851602eb7f46f,0x8ddc546348c69249,0xa2e164753c8d7c2,0xe80fc05dd6ffe0e9,0x4ca6f9f7bfa91ea0,0xa65375d29baf574e,0xc8ca6f3758a7914c,0x96a01ffb1b7b81d3,0x2cb328f492145c2b,0xfddf9f919f86cf85]:=by decide +kernel
theorem a52:Q 832 [0x40204f87,0x1049a004ead1383b,0x1a6e09749936c224,0x734bd108edb0db6d,0xa484ead1383a2b4d,0xdd763b0974982ec8,0xc15239a5e8e4700f,0x6d36d897b08f4920,0x12b028140a17afab,0x898203c23e275d48,0x4803a3ff75d14516,0x12e9371fb8b09799,0xd7454c37448b569d,0x1f7baeba23ae88ec,0x31d763b1d75d11d8,0x5d618828a03a525e,0x3e715d745145847a,0x49c7be2c905145a6,0x5ae91f1ebb228a03,0x5e7a45c79e2b2051,0x4074a43c78e2a491,0x2b474104492b0492]:=by decide +kernel
theorem a53:Q 848 [0x420028142fd,0xc44d620068400502,0x85f7889ac400c042,0x28142f9c427d62,0x60427c47501042,0x9d104420016a0320,0xc8400815492104,0x802813edc4826c00,0x8025040284faf120,0x848a008240917027,0xd388e0f826c04105,0x145a527e41796bc8,0xe379241049208e08,0xd364908f7cfc134,0x61f88231881e2090,0x409f2e24126c0202,0x8145239588018405,0x28a472b10032709,0xa4d84d0e9361b6c2,0x820813e3c4826d0,0x420150804900]:=by decide +kernel
theorem a54:Q 864 [0x2229e89675361,0xd1451619f0c7c617,0xf00a28abffc6270b,0x776229c31d44f416,0x61024580a080281b,0x88e1f8242bc50042,0x9ac2ac84100811b0,0x2817890bf8242df0,0xa042bf61204ee178,0x82180c685a03e060,0x860924934e48e374,0x472490292480b81,0x241048144085e821,0x8264461330074305,0xb24a42e9269c91c6,0xe82ac5924302160b,0x23fdd0926ff1d922,0x8db51ff213c8e379,0x241049208e680466,0xc90977f7c1346238,0x8231883eec1209a1,0x8ebafe71369a1c00,0xd2482036486481b7,0x4853c8ebf3e08ec,0x8448450e486490c9,0x1d92429c401f8f34]:=by decide +kernel
theorem a55:R 880 14 (p [0x13921238b,0xe48047248249210e,0x1d92402b5de00292,0x4e40083fb89dd75d,0x907788bc160b0591,0x2790ef22fe324893,0xc90cf904824820df,0x10f76115e0cee8a2,0x8ac17873e311f88f,0xb33c417c303e488b,0x8a28ac07883c4c89,0xf117740a28a2c43e,0x1fe447883e32490f,0xf821ef24824920ae,0x1d9243be03f38b0e,0x7898b0df9243be48,0x63c80d92410413e0,0x86bc39d4823c36fc,0x37cd2e0081fc35dd])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55)))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=l0 B p10u2d3 p10u2d4 894 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d3 i n:=d4 Cp10u2d4.safe ok
theorem a0:Q 0 [0x482fe960bbe590a6,0xb499ad84df235e4c,0xacb2ed7eddda0c75,0x91af34c2de6b0b3e,0x69fb6b4f1af1af61,0x4d62e14d6cc81857,0xf28004bd65a50162,0x41df901955cbd5be,0xb8db635e9b61524,0x814b1ad64922c2ae,0xb1ad2c6849c00990,0x5b808d122492d5bd,0x5b11205606036c42,0x820e04104104026c,0x450410415e20308,0x32022820820853f0,0x51c1298213f6984d,0xf04bf02030938a08,0x20820820da08a082,0x8210f041fe0e705,0x38208a0c207f0182,0x815c1041b411407,0xe282027043608a1b,0xf6023e00411741,0x40843d040100,0xb40b9781e1040b94,0x21402d020b2c1428,0x2d2c5a9508f041f6,0xed6592954a0820ff,0x565282b06d4bad4,0xb975a8d94060a05,0xe041076965e3be96,0x5d976083dc9b7120,0xefc2305906564504,0x1073820836832820,0x90c1941141d28243,0x7760820da08a090,0xc8601f06d0412182,0x2da080c8603dd88c,0x1be0d7067da0c711,0x86c17e4305bda0af,0x53db286e504f90e,0x5b6502786c12fa30,0x1b86c3608f2180fa,0x1e922d2c087c6b59,0x6551a902081fc159,0x26a3415902f4b68,0x1dd028178104d60c,0x3a5d2e96500f6000,0x378406702fa08000,0x2040ae820002d040,0xb9409e1005a94020,0x836828505a29011d,0xa622408203f11204,0x10406e2030e0502f,0x204104104d041041,0x491696017e58d6b2,0x4810404f9640acb4,0xa4300fac81794b81,0xc0805c1358385970,0xb28bbd1eec0a7450,0x7bb8bb334c3ba0a,0x20830100820801,0xc104104060104106,0x20838820821b041,0xb765d8200f26dca9,0x381641c08200706d,0x550410410d82083,0x6e941b7020838197,0x4a0821b06d21e965]:=by decide +kernel
theorem a1:Q 16 [0x300d37741410,0x83010082c020822,0x1f04104101820104,0x180820881c104360,0x8208bb2ec111392b,0x3ca936e059070208,0x87c1b41541041043,0x60820885f2a0e941,0x41c0da4303b8208,0x6c1b41b74b2a2034,0xddd0504004160830,0x100104110b820820,0x80c14082086e0368,0x208395052a0826b8,0xda0814107104104,0x115245a5841f8d6b,0x2caa15204110382b,0x204d42e5902f4b68,0x1dd6151b280c140b,0xc0836822e974b859,0x53ba7693aee311ae,0xba6b40a7410418ec,0x31d0f7bb247618eb,0xaec74171bb8baea4,0x834b3b91b124cba1,0xe765646b8b2da359,0x36f235bb8ace87fc,0xd61f78b1af198d69,0x240a5b158d692458,0x7bd04a077d059560,0x40bc40492774ec1,0x74175d8742e879f4,0xef820838830820c,0x4104185c7c6f061,0x4171820b8c1c418,0x4104370104378821,0xb0437bdd81408c43,0xae038e1af008c63a,0x9240a58d69649161,0xd749001cf002c1bf,0x11a1489259a78e0,0x439e802082082010,0x410db820820869d0,0x416082082082010,0x5820e20820da0821,0xbd9760871c9d1e05,0x90487837e0cacaa0,0x821b704104121824,0x3065065055074a08,0x20e8f4a0e8c10582,0x90c1b487a594121,0x90fa1e922d2c1afc,0x6b596551a9020869,0xc159026a3415902f,0x4b681dc140bc0826,0xb061d2e974b2a489,0x2147c8b596550a93,0x2187642fe9981aca,0xa15162a2b23dec5a,0xec1beb0a8d4580d1,0x47b451c8b445c8bc,0x4bc292d9041c1039,0x6942c96041ae1685,0x499205e431a90bb6,0xc833f828e9065fd3,0x5ad831e09ae21430,0xe082085dc2be2055,0xc509f8811708383d,0xc19e2021e1033820,0x5f9008e280bdd15d]:=by decide +kernel
theorem a2:Q 32 [0x116001e842c69502,0x770589bc00016821,0xa34420b01800828,0x172820a944208209,0xac194430800097e0,0x401a05458a00102e,0x1780681516280a2e,0x1780283516039020,0xc43a045c140b0800,0x401099c006802800,0x4028100a80068514,0x40012f8021ac2000,0x84028100a108218,0x141624b85e82010a,0x800ad010a9912b80,0x2559007b382f000,0x50022c000435840,0x8b00081000d020,0x1508210a0b1008b0,0x86b080005a8000,0xd02da280a2940144,0x36dae412884182d8,0x28161004be001020,0xd02da281000028a,0x500510da03904a21,0x60b60a058404580,0x4080340b68a0016,0xc0000a2940144368,0xe412884182d8281,0x614b85e918d32257,0x40a06542ca2a5282,0x8140a941950b28a0,0x82086d02c140e8c1,0x41941b41150a0b4,0x30580c045800408,0x34436dac002d400,0x6886d0181229448,0x25108305b2510c3b,0xddb005622893c062,0x3f7405e2ec734c02,0x2820828020820891,0xc140820820304105,0x20820821b041013,0x820822ecbb0449e4,0xe059274795040785,0x4112382082090c1,0xd415412182283a3c,0x820ca088dc1d1e1,0x410486090c8601f0,0x450650487a594116,0xd45011fbba0a0020,0x83010810446e0820,0x820304105a074a08,0x841568285041074a,0x820e1410410d820,0x805c1c22f1eec0a0,0xe8a044ee8220f745]:=by decide +kernel
theorem a3:Q 48 [0x731,0xf22c1d582317e0be,0x3a1f4d781e638208,0x208c3c1841841041,0x410419747c9f04d,0x411838209ac1c41,0x8410453e082c104d,0x78e20ca082ed04d6,0x9ad2d4117f84100,0x12a2d74100961638,0x4100c6699af25b10,0xd495085153a7604,0x936d2037a45a61a7,0x8e04517fba28b3c5,0x7eee300aebb05740,0xce2f7177a358b9c6,0x2e8b7c5441041041,0xc4180822820c0410,0x456e082082030410,0x4104105c608205f0,0x5116b8167bba0a00,0x208301008208abc1,0x410406083882210,0x502c1045041041c4,0x180822820821b041,0x2b82962d0b1d2b8,0x57e2b7cb2c92a950,0x4115782b29415a55,0x2e965b5a941ee7db,0x81041da5d2ca04fc,0x8078a22a77741410,0x4106020820f73c10,0x4104060838820820,0x8a083010410453f0,0x1b41004600340800,0x104202a0401dc404,0x200e83cb90011854,0x8c0ad84100a8058,0xb41005a0082ed1,0x4b85502e50414102,0xc02d020b07760886,0x10116001e8588850,0xc0a0000b4162214,0x6814040a05ca2971,0xa14420b01820ac4,0x428160507104d609,0xac11404580040803,0x40b68a0016a00034,0xb68a028a500506d,0xa03904a21060b60a,0x584000012d01008,0xb000805020154001,0xaa6314800458000f,0x4d60256084205c02,0x80116001e80b1821,0x8d805020810a3e0,0x804ee2098bbf3140,0x458007a6b0b110a0,0x58140001682c4428,0xd02808140b9450e3,0x14286582c4de082b,0x110ab40a0e2086c1,0x35822808b000f42c,0x4428060500005821,0x622156814040a05c,0xa27f10a14420b018,0x20ac442ad0283882,0x1b04d608a9753d26,0x9a05032a065428f9,0x450e94a0a054a0a0,0x6540b944fe0820a4,0xb9410650746083a,0x306d40bc502c17b3]:=by decide +kernel
theorem a4:Q 64 [0x85e1504270083e4,0x170816100a80582c,0x81e002d040168036,0x832a942a0828172a,0xb4082c104b8221,0x8765d82407247ff9,0x5247ef9505907020,0x8fbc1b41541d4154,0x1043608208f9f4a0,0x8c9f4a0820e04364,0x303be9410dca086c,0x8608f0437a595554,0x7be0b1eb8f3d5955,0x9550582c78faab2a,0xb6b9551dfcb282e5,0x548608f95501f1dc,0x73f82541a9506,0x8003212bae20d4a8,0x3551d781925751c7,0xa292a2148b06ec72,0xf22f00c0039f007,0xa6b012b042102e03,0x40002c608074e041,0x21c3822098ba1af,0x741a0d0683632c1a,0x8d358edc1a0d5403,0x4d1d7834283a7401,0xa0d0141cb8004080,0x345e63806c481600,0xe7c001a61622c680,0x6072e0021622140b,0x108008281728dfc1,0x5622140b1083882,0xe30434e080d55471,0xe0b1c3daacaacaad,0xa0b1bfdaacaadae5,0x56d96505caaca1bb,0x590c0ef6aa03c514,0x50451689305e0ba0,0xecc4982a22e41144,0x6bf8545101a21146,0xa8a38a288a88a8a,0x551c8b991628151f,0x71c08ae8a06aeee2,0x2818bc800458000f,0x4d60256084205c02,0x80020b1820140820,0x434f82001822098b,0xbf315169a0ee8282,0xc0414010467e082,0x820304104180820,0xe2082082282b1041,0x187c06d040a022c0,0x3d0b110a0181400,0x1608588855a0501,0x281728cdc428510,0x82c06082b110ab40,0xa0e2086c135822e1,0xbbbba0a082083010,0x41046de0820822a0,0x41eeb82082080c10,0x60208208c1e02cb0,0x510770dd005d0410,0x500416082086c104,0x1041eeba06500aa0,0x82080c1008208208,0x6c10414a8208d9c1,0x835b446be08d5c,0xc76a20cb931a7823,0x47072608233f0410,0x65041768cdc10465,0xe0820f73ed041041,0x411938368368328,0x231f07460da080f1]:=by decide +kernel
theorem a5:Q 80 [0x12d752c7a4,0x5872512b527542a4,0x56725136a5752bf9,0x2b52518f132a2bb9,0x29912ba27464da49,0x3a920ef249949d50,0xaaa55548ade956d3,0x256747b05032a141,0x40ca8160a941950a,0x820ca8160a06542,0x822470443e083282,0xe70454030580c2a,0xa818208004bf4105,0x501682afab42aa50,0xaa942b5b4820b2bb,0x7781a68058263eb4,0x2aa50aa942a15540,0x642082a166096eb5,0xaad42ab50aa2904,0x165708f034d2ab95,0x3c93ebb5755488fa,0xaab328b943d5d55d,0x5526b8d7f17a90bf,0xa9eaeabb1efaec1b,0xebb5407880b300b0,0x5921005a0002c5a1,0x505dad0401680390,0x414ba5528554a154,0x82c106b8221842a,0xa8e4c724f94fca6,0xf694bc2aa5042745,0x2794a3e1500a2e01,0x60b28385284099e0,0x125d04087e80d5c5,0x7e2b74083e822038,0xf5c38e0cf0078861,0xcc943c9283b2ada4,0xb24b24d6c91e4b24,0xdacab693fc96486e,0x4b263b7132d6c9ef,0x693bc920bb4f1248,0xfdc9b7460c724994,0x9273932936e01e21,0x50a8058554a154ac,0xb6b0a80a80cab6a0,0x8004874105504520,0x82cae11e069a150a,0xaa44700b042766d0,0xaa942a02a0161909,0x595054023fa082a8,0xd1d20826556417e,0xc834d0a85402c2b9,0x5b49be1552854055,0x526b804cf6420aa5,0x65008ee820aa1934,0x820b2b837f81a685,0x4131c12fc12dc0ad,0x841006d0aa9402d4,0xa1500b05a22f8227,0xa9402d4a01608282,0x8105820af044309,0x2bc94e49f05925c9,0x1e487948ff291dc8,0xde467941640f9416,0x33f157ca0b941728,0xfbc78e1b7053801c,0x1603c52d5225136a,0x54140a488be0ab68,0x2b505020832a22b8,0x2814083a836820ca,0x8360caad4aaa150a,0x80a80c8410168554,0xa154acb6b0a8044f,0x55b505500520820,0x55065041a6aaa911,0xc1643f21bab2dad5,0x9550582c81faab2a,0xa32f96505caaca1b,0xb590c13e1b540633]:=by decide +kernel
theorem a6:Q 96 [0xc1e0010200d02da2,0x800b804a21014528,0x2886d01c80422d0,0x28305b0502c29041,0x482082048be1040,0x3410401041052c40,0x65a4680280008200,0x160010400222bc1,0x420a0958210ad80,0x5412b04028208208,0x41000580088200,0xb1821081700a1,0x113e082110404104,0x14b168c0e104004a,0x97fd04021c37c96c,0x403525421562d384,0x100c6ee9d8124db4,0x823eb70dc771d220,0x8303ba297de014b3,0xeeba117c5ff0ea30,0x500104180804104b,0xde0884140b041141,0x4082597041041018,0x20830104105c6082,0x10f052c5a58bef96,0xc51ba542a40825ef,0x56551a0ca85cb4a,0xb2a43b5ac70a8072,0x80c11b7aca821b06,0xd42e974b28cf4b2f,0x3f0a85c42a1500b,0x7f82541aa8cd00a8,0x540642541a82a166,0x155aac5ad41aa80d,0x149510a095c4b546,0x7b1781a68542a016,0x15d68554a1501503,0x4a84002dba082a8,0x64820b2b84781a68,0xb7e02a02a386e5,0xe7012b042102c000,0x16000b1800020840,0x459f5042088210e8,0x8420f233b019664b,0x5e86572c83271391,0x32ac5df25601f0dd,0x175f173f3bb641ed,0xbbc95d8b8eb24016,0xfc02c16dc02d7858,0x885000b00b042c44,0x20bd9a0016016a50,0x4b2ea51082c06082,0xb110a0b104360be3,0x7820ff04430a58b4,0x5a74ae2cfe596495,0x4a820965c1594a0a,0x416a5d2cb6b5283,0xdd7581056574ba59,0x7201e2915bc944ea,0x95256a4ea8548944,0xea7b2c7a54944ea8,0x5d454713aa119291,0xe17a1495d92bb249,0xd495d922a55501a4,0x8ade8c76a44ea108,0xc14819421524992c,0x3805042a41200a09,0x127889d03dc5021]:=by decide +kernel
theorem a7:Q 112 [0x160,0x187c082108d80001,0x6204102267c100e9,0xc1104c43de1d7140,0x82c04ac10840b8,0x5002c6080500040,0x2c60842360142263,0xc1042209b6c04104,0x1000100b182108d8,0x50897f041088262,0xed6c501500cce000,0x10163042102e014,0x163040281804ac,0x10848b8050896f04,0x108826db008b0008,0x1006816d14005816,0xa025108340b68a02,0x8a500506da039008,0x45a05060b60a0584,0x2082080008058c,0x10846c02844af820,0x8441317429e28001,0x580b1821081700a,0x58c100a0601630,0x421183e0142253c1,0x42209b6c0633f85,0x888519dc0a000657,0xb131be221403029,0x87c501645bf2b792,0x7c4285108e7c068a,0x2b110a12f81763a7,0x7828f8500069808c,0xdf042102e0140020,0x8208116de0821104,0xc5d298a00333801a,0x665f0163042102e0,0x14000058c100a208,0x1125e08211678826,0x2e84fc532b80ee82,0xb4d069993dd760a8,0xc8e5afad923dd15d,0x6980da69a6d331fb,0xaec17175a61e769b,0x4c26e2bad3c5a619,0x7100c5698a000005,0x8c10840b80500082,0x820448782001882,0x6db24637411a000c,0x2082317a0992b384,0x1040341043175a60,0x84be002800001a66,0x2701620187c08210,0x8d104088ef040397,0x104c43be1cf1734d,0x774140208301050,0x4123782082080c1,0x4020c0410710410,0x4114158820985e03,0x6820500082001630,0x42102e0140220811,0x19e0821104041041]:=by decide +kernel
theorem a8:Q 128 [0x1adc003d0b1,0x10a01814000cbe81,0xad62214681405dc7,0x45e7b4a5e2142884,0xd603f5a66b588851,0xac0bee3e9afd35fa,0x2800d7e00f4d6141,0x8002820144100a1,0x149c4108b7e0818f,0x1640116001e84ab1,0xa540a0b14000168,0x210a340a0b14040a,0x5ca51f0850682c0,0x6082842ad0282082,0x6b04502c20033380,0x20800e0b9adc04ac,0x10848b80500058c1,0xa1145e08214441,0x317430e2995d9513,0x2480c938a8991526,0x49287a153203e0ba,0x353b269765d89965,0x941b2c85fc5659c5,0x908b89515914cafe,0xedea7450507745de,0xe85ddd805015000c,0x12a0d4a814000c9e,0x84a8352a050124a,0xda4ff06a141aa80c,0x149510ab40ba5d2e,0x970a9048200191d0,0x402c96357806a4a8,0x42a58bbe10403ee3,0xa7604936d2ed7a35,0x3a185deee8280d33,0x27b3c376998fdd76,0xa1645d7ad93ddd1,0x5d6980da7e9ad63b,0x17442d340b150ad3,0xf53bb177d0dcf4d6,0x2e17175a61ff69b4,0xc2de2f9dcd3e91a5,0xd2c2efcb62b67806,0x85499e1b9a3d95b1,0x4db66d42e5962e7d,0xa4ef58e1500cd603,0xf4d6b62d30dfa6b4,0x2ec71acd61f7c6b3,0x5859f0a68749231b,0xc5314a8d50a94835,0x3d963d2a4a02a575,0x1c831423250e17a,0x14632064c10382a1,0x5515231ba411a82a,0xc24100992c384820,0x18282431742bf001,0x405400304a8352a0,0x50003178212a0d4a,0x8140492b695fc1a8,0x506aa030525442ad,0x2e974ba5c280008,0x2000c5e041000115,0xde08211e9ac04ac1,0x856c02a09582017,0x176b6280a8006095,0x6a540a000627412,0xa0d468140492b693,0x7c1a8506aa3b7f5a,0x69510ab40bb1c6bc,0x6bc2854000187f04,0xa8352a0500065509,0x5d710124aea4d706,0xa141aa8ebd149510,0xa458176391791785]:=by decide +kernel
theorem a9:Q 144 [0x365d8282f2,0x6dc4eb8507138105,0x4e0820ca08a0820,0x820e941718228208,0x20822da0e941b41b,0x410d86d03e0a58b5,0x2a25e40bee3facb2,0x52a9410501e0a056,0x52eb54bad40b9706,0xd1b28281608381c2,0xcbb4b2f1df65d828,0x7243789d70a49ff,0xf12c164104fee082,0xca08a086c194104,0x860e941393822824,0x3078fe08208b6836,0xda70f06d04121f1f,0xc967ef3f39f7c367,0xd7119f3c96433e38,0x6cf7e7b7b650dcb6,0xca7af0dca7773a7f,0x1fc867a7b45387db,0x69e7c03d800f2e11,0xe3cf0e820000813b,0xfa08000b414a102e,0x53bb840b94edea50,0x86c104144eced33,0xafec8104eae0820a,0x6504105c60e4082,0x74f041041b410413,0x83e4082c19b3b8e8,0xe0ba0ba73f743781,0x55d14e6f8104105c,0x61b39782082a8228,0x6c580820820b8c11,0x41341393820da086,0xe036c141143609c1,0xc182832a48b4b1c7,0xf2cb1ad240827170,0x565965ad5a5b4e1e,0xb205827070703813,0x7f8000820001607a,0x2560842b6014010,0x408abf0410a22098,0xbb5b14008200058a,0x80a004557410844,0x11209540d08d4054,0x5144500645809582,0x1091700a0018058c,0x10846f78050b1820,0x1422a7c104220849,0x248a02a01bde01a8,0x3400201a8342a055,0x450125a802835501,0xc480340ba0560a05,0x340542a00c12a0d4,0x5000337a09506aa,0x33400492badac1a8,0x1aa80f86e92a2142,0x671b1d2edde029a0,0x410006ef36f80b18,0x2108d7f00a000b18,0x201422a3c10422f7,0x104c5d0cf8a6ef18,0xef45745053f745ce,0x2efc5d0cb8b89b9c,0x31e2800dbe0058c1,0x846b8050000b182,0x14010408a6f0410,0x9b5c41313679b1c5]:=by decide +kernel
theorem a10:Q 160 [0x456,0x49f8881044481052,0x6e26041d28381ca8,0x208208209bfe4b1c,0x90d90c892f104921,0xb2192d10486c3640,0x524f04065908b559,0x832c16cb4104dfe,0x962d2c91f48be595,0x592408290f0502b2,0x972d290d20eb2372,0x41041b76974b29d,0xbf7a999b488ff060,0x28ef8334f480e041,0x90104106036c0414,0x7b820820c06d8082,0x828e706036822dd,0x9760a3fc9b7724e0,0x5906dc4b04147b83,0x683282082090c1b4,0x1941b74a08208209,0xc1e3f83690d1be0,0xf2090c121821b491,0x696477e59546e490,0x20a39f2caa372cb4,0xa4346facaa372c0e,0x541b74a0e574ba59,0x52449437e45acaa1,0x7249945bb28af4ca,0xb0301a1599da4564,0x7bc2aec546ec5aec,0xfde9147b44e8e88a,0x8a38545e45e25b20,0x8382072d28592008,0xab027e740cc902c6,0x552172db648d7c86,0xf4919fe9ad231d94,0x5fcc2ec8b7041051,0x4e111e03887f4338,0x883f082f16205d00,0xe7df3c78278774ec,0xe73f829c7ce3eea4,0x8af4b229f713d0b9,0x24cf3fd0bf91ad95,0x9659719f5ab71fc3,0x67d759a689f35a25,0xda61b69e69e35a17,0x1af1ad9903447e27,0x89ea1b10ae865a54,0x89d465893e7a3af8,0xc887db635ad36659,0x9da1ff20b213d059,0x69522451893ffe48,0xe6e397b9ffb69b1a,0xf2dcffdcff112050,0x20cb011702083810,0x410082e022820820,0x1160209efc104171,0xc04104143be43782,0xc3050ced342fe42b,0x80f0a84fc0820820,0x86c1141041041050,0x6e08a82714184140,0x79fdcf6e08209dfc,0x10d9d5ce5e08a082,0x8a71704e2e086c0,0x3d842380120fd040,0x1028374100402d,0xb2a05cbc7708216,0x514205ca01718281]:=by decide +kernel
theorem a11:Q 176 [0x365d82,0xa6752f92a57c4e05,0x9065645041527820,0x82082090c1941148,0x62832e941041041b,0x4869070410487859,0x411410d90d46e08a,0xda922d2ca47c6b5,0x9542e55a4810547e,0xa0554282b2c8178,0x5b4546e9436a3740,0xa05821b045065070,0xb2a174ba5dead365,0x1783019143f9a784,0x702088082082082,0xa271010410440418,0xda0814104150bec,0xbb0545e4e8f08c16,0x49c0db8504151383,0x6832820da0820da0,0x8a0e8f4a0820820d,0xa08a090c1b410486,0x8a0da0db6a07d24,0x5a5943f8d6b2a85c,0x9204150b8281550b,0x965902f0b68a8dd2,0x86d03e8140b04360,0x8b81c2cba5d2a489,0x29dfcb2a8dc92653,0xeecacd32aa372456,0xc5aed31eb2a8dc91,0x451551b1ec5a395c,0x8bc8be59041081cb,0x4a165814c38426c8,0x655205e436c941f9,0x3be96ca07c6b9a14,0xffe9727dc10414f7,0x889d71136e9a74bf,0x88224fd25e91f052,0x2e0e3e71fe590b34,0xf7a0905539eb2d2a,0x1894cfe4872f7ef0,0xc32caed2ed8d7b00,0xa800248000271d04,0xa8355e500368c254,0x1a8609516abde74a,0x858d60d7cadfbc22,0x58119580c20e9410,0x41c0820804170184,0x1041052de2080804,0x1053cf93be0c8c14,0xeba73f34d38fa107,0x20820820b061053,0x7e0820829af4cba5,0x9c10790596082082,0xf20da0a43c10416,0x9c5c138bf2962d4,0xab9cf936f9659295,0x4a0829afca5cb2d6,0xa9710d1b2e21a970,0x381d283b4b2f03f2,0xba5d2cbb2ec14d39,0x299fc8b0592747b9,0x7020a65c1218328,0x2090c12183282082,0x4307ade0820f20a4,0x9c12182090c1b486,0x70f0790486083683,0x6dbd6fc5a63d30e9,0x7fb52ee6bc590f9c,0xe434b7a59ed952be,0x4394872da95721a4,0xdc86907eb790c869,0x4f21da947219c3f9]:=by decide +kernel
theorem a12:Q 192 [0xd9760ad,0xdc95b7ee49c090d9,0x407850415a78243,0x65041075045079d,0x2820820824304506,0xd21a57c1e41e4121,0x8228243219ebc114,0x1b51cb675afad5d1,0x4100820ad3c1041,0x50041b41d282082,0x90c104504104104,0x1041052ae0820820,0x827a740ecbb0568e,0x4acff724e0590407,0x8504159b83683282,0x82090c1d41141e7,0x4a082082090c1141,0x2190d29e0da08b68,0x228243219e7c1141,0xb6d58becbb0565e4,0x86f2a080f0a4e059,0x4159383682a8368,0x22820820da0f3a50,0x563e08a08208208b,0x2836da94706d0650,0x4376ac5c11410d86,0xd03e01a6dcc05196,0xb07002a0006834de,0x545738000341a825,0x6b801431576f79c2,0xa2106834406c08f2,0xe24b18125b01ab0f,0x901b249160f24124,0x915bf248acf55bc8,0x481970f1f22bfe4,0x8af737bcf15df032,0xe08e4b1c65c8cbb6,0x5c124904124055,0x8f0406065f2013c3,0xc963922b9e4322b7,0xc412490c84416c90,0xc65c80aafe080aab,0xe422de402e0b65a0,0x13bfa58b4ad75ce5,0x67ab1f2cb252a941,0x557e0aca5cb4a43,0x553a9772a5d2f208,0x381d2832ed2ca777,0xda54b169655be47b,0xcaa8724810555f91,0xb9546e5969486aa7,0x59546e581b74a0db,0xa5072ba5c6e96500,0x404600002000242,0x804044404ac0230,0x8802c8830120001c,0x842d0090800a9f40,0x6c12b02a5c0c240d,0xa92c69496a547c92,0x48049229bc482c91,0x4ce2491962247c58,0x148f22a1e48a7f37,0xa2f14ef24b1c65c8,0xcb801701b2490411,0x97232c152fc10148,0xbc82b2c0292ad291,0x961042a525b15a10,0x56c511b94ae8292d,0xb7bce2057214d18d,0x7258e4914df2d820,0x360b248249232c15,0x27c02c865b2d00b8,0xa43e416d0282a3f]:=by decide +kernel
theorem a13:Q 208 [0x1208e31fe,0x432482092190c820,0x65c90c6582cb637b,0x17e42053640582f0,0xb1962065c00a0dd,0x2c5a598ef9568f79,0x550e49020b1bf4a8,0xdcaa372cb4a434a7,0xa374a43e51b94ba5,0x597a506dd28395d,0x2cbc77c6e96534df,0x279a6aad8cea9ed5,0x34d36565b17d5355,0x3653654a79aa9bc0,0xf9596af03ed565e3,0xbec0ec4dab724ec0,0xda30ace43061be59,0xcb0bb739f6db625,0xadb6e1bac260088e,0xb07d00c180a6dc44,0xb8759d822466585,0xf96942cab27626d5,0x98aeb13b313f311c,0x4db0caecc3f0b6e3,0xf8d0d78161bb0bd1,0x1010082082203682,0x104107904160bc0,0x502282080c104404,0x10414d78201e6036,0x8208280f4050638d,0x2c5a613ae7307f2c,0xb252a9410582f965,0x2e40f2a5d290d29e,0xa5c2db81c0e941da,0x597696519924ae9c,0x95ded4924925764a,0xec91495f792be727,0x524f6492c9203645,0x479d8b2712892bb4,0x452576bb4c793c93,0xc92bb2452576bb3f,0x792292bb24104944,0x104020820da0820a,0xe041041b76941c,0xe40cbb0a0829870,0x410410413f3a0596,0x7e5d3b01cc76bbb,0x95ff936e056cebf7,0x6d1855f7820af7d,0xd5df82030b9f75d5,0xbba1cab3c1563ad7,0xd4ce0a97c5517a69,0xd2ffcbab471500e8,0xff3efa597e657ce4,0xaf7c9c4b24a2f0a4,0xd6d72e4daccb6f24,0xb24b2b6f25926dad,0xaf5ed5e7935b256a,0xe4a95eb64e8c9b49,0xe495e3e1792490dd,0xa7d72490d920f6bb,0xf259c09252e3c964,0x9049b49257389057,0x6e48a49299f24927,0x4609369248a4927f,0xf049141149243629,0x399cbb056cec936a,0xdc939906d1856416,0x512c82c85c3b2994,0x394c8acb29776596,0x456593e3a659d5bd,0x5b44100836820ca0,0x8208208368045041,0x4189820f2082082,0x8175804504104104,0x14b78208208209ef,0xd02bafcba70573f5,0xb5cbee571f815c38,0x203298a0c4c1e410,0x410569e0adfc1141,0xe4155f82082082a4,0xf0450544e9974b38,0x3c83c82b3704504f,0xee8f73db82282b27]:=by decide +kernel
theorem a14:Q 224 [0x1,0x233be486c865b15e,0xe2092436436f32d9,0xbbb594e2090d86c5,0x5c3589ebd78234d9,0xcf2116ab210a9f96,0x8b55ef3cb434d13e,0x69acdf34d55abdd5,0xe73aa69a6dbbb66b,0xaa6aa6aacd623af3,0xcd54d667daaf79c4,0x6a9ad12e000c9f0b,0x30aa816605007215,0x7b0801400c72151,0x100b3028598e56a3,0x902c9d81440c064f,0x81000000005df810,0xb0102e27bc201,0xfe2452492292d92,0x8929176e1d92d88,0xdd20964164468815,0x62fee4e7fa4834b3,0xb8d6b2a8589265d6,0x4bb2b2a858b2c9b7,0x8546e0da7536f06d,0xd173b0535e35e82e,0x9649249249249243,0x2422006c82c8baf0,0xec9054f3c8877920,0x8e43a011c1649232,0xde42193f000e0b24,0x8608f2e9e01600e7,0x32c620b1c17277e7,0x205c86f92492d921,0x663c82d905924924,0x9248c370ec90591c,0x8c39208e492d9216,0x5fc82d9059249209,0x249245cf87648adf,0x814de2a75e4433c8,0xcb7924102b059243,0x21b79105b2490c65,0x7b0bd72f0490cb6d,0x653882d8138ed3e6,0xb0869a17c064f80,0x24000105a000b8f1,0x40041139e024e3c,0x168427802c8c9792,0x4b64925b24305b20,0xb249249249304649,0xb6da411c924b6080,0xd82c92d9089248cb,0x56ff00b2192d105,0xb050537f20b08141,0x6478069be4f00d51,0x90e00540341a6f20,0x28c7f00006835433,0x7615108341a82613,0x800406c0908e2411,0xc9bb80d01480d924,0x643c920924918eec,0x6790307e4819683f]:=by decide +kernel
theorem a15:Q 240 [0x9250c41559f11d,0x1acae17849481559,0xf11d1a1059a901a6,0x840d44b06c864119,0x894ed26750124cea,0x208369914265a5e,0x8248202cf4101a6e,0xe840384060540,0x4205caeb40040a,0x1651442a50082859,0x54a2182821b04149,0x27533aacf88e896c,0xa45b29204106521b,0xad2a0a048681064b,0x2c40b92a365a0db0,0x104180a5c2f49d4c,0xeab3e23a1414ca4a,0x50503290dd685054,0x40830596292a05c1,0x41b6032820832829,0x4ed24da6755980d0,0xacb4bd029294140c,0xa4375a14140a9410,0x4116506540b05022,0x836836820832b3b2,0x4160cc76505a5432,0x25626d497280985d,0xbadf86566976dc7f,0xc05d0d7249248d27,0x92168fc804720b24,0x90492303c3b2457f,0xc0a871541f2235e4,0x8d2791a2f20683c8,0x2c92482492484491,0x80e1d922bde053f8,0xaa07e6488cf68fb4,0x5d26408bff577a9d,0xd40f2343d9c90583,0x2fd9482d2a19626d,0x92e561e845478bb,0x6c6b9a5db017635a,0x9046948d0788d664,0x924824920905917e,0xe1d9232e0658a9ff,0x92467fa904724922,0x52707e23599008e4,0x1649209245f78764,0x96382c62a7de445b,0xa5232dc2092ad481,0xc0b341542c52146b,0x2be74148633bd56c,0xdf102ae0559e50a6,0x86515ea465ba5a40,0xab9248049248645e,0xfc915ef032c3b222,0x9c0341a0d0685000,0x1a0d01465780028,0x41a99ee0d0683504,0xc57001a203605c67]:=by decide +kernel
theorem a16:Q 256 [0x1105b9e956c94410,0x41a5032a04107afe,0x820f29c1041a410,0x4104106504104105,0xb7e0820da0820828,0x82dc71b020834820,0x824304104105b7f3,0x20410d8208301a40,0x208225053ba7693a,0xe80dd74369b6f9d0,0x410647602ebad978,0xec30106475b1e2ba,0xeba0b8e3a1d6b782,0xeb6bc145d01b6dd6,0xd3c36bcd9f74147a,0x8e0b8f030820b8c1,0x8cb0410417182083,0x10410417182d870,0x410416b382920d2c,0xeb8f21624997436c,0xf0d641b8b2cb26de,0x6bfa745873a1b0dd,0xae3bb06e2af3ba76,0xba0bad97761c2ba,0x1bd3020821b71bac,0x1060208208a0c208,0x2e305aee082286c1,0xd821b968208a086,0xc16af83b2ec16c7b,0x61c901e1496bfe27,0x2c820b5dc1b7afe,0xeb045041041041b4,0x11416082f4a08208,0x2086c5141b41141b,0x410d90daae0820da,0x962d2cd6f6b3e596,0x55a48105abe090d0,0x2815965a521b55d6,0x40b0450582082086,0xf695254a8ab08353,0xc2481a220928ab08,0xa120083011a24c81,0xa92a5250369441b2,0x9049455865251560,0x28ab0c811d412494,0xd43294558411ad4d,0x4328000042405249,0x28a6a6dcd1aca09a,0x8e9492521bad1a09,0xd052096512a3502,0xe500b96830400800,0x34df04afaff88e05,0x40001d095e1780c0,0xaa7600590bc2f141,0xaa7611450aaa5443,0x5c4bd8001d012a0,0xa134fc000256009,0x5810a1001440069b,0x801d358095400002,0x1c4026dc010b13a,0x1251d4970bd249d4,0x11aca499d4208d69,0x9d420ca482134052]:=by decide +kernel
theorem a17:Q 272 [0x1352,0x482e7770fa0ecfc0,0x82000882ec700078,0x10010486082082e6,0xf10104105c6e0820,0x805580d2002082d5,0xf041040a08363afd,0x25175bc8082e5f4,0x10410777202a4a0,0x1a41069081041218,0x20820828160a5524,0x419182eafc282082,0x834820824304106,0x9041718208301c08,0xa81941078ce08208,0x20800e065041b703,0x81441753ba7d1fda,0x2450410690410414,0x82eb041078ce082,0xb8c10690410410d,0x820d208208208243,0x4114106d0410410,0x41141065fda2e970,0x69747ba1ff6882e7,0xfee3a2e7701a2283,0x4834b9be90410417,0x33820824372fbac1,0x141717f19dc2e0d2,0xd20b95c17183482,0x82c11410db6fdaa,0xe082e4f04505c8e0,0x8a0b81d105c7e007,0x8104171b82082eb0,0x4104105c5f010410,0x4180da0830134106,0x5041040a0d0f389c,0x16183434de4d86f3,0x87f02082086c1041,0x41dd820820f19f8,0xcee1704105960820,0x821ba4106da69041,0x74820836832e707e,0xcd300820da080082,0xe07c8020832cc003,0x41001c0cb8192532,0x48dff10d90371dd0,0x4821a20900021a23,0x7bc4000324105925,0x320758b2495b8a4b,0x6491bee299a06c40,0x2bb9d4416f7a55b2,0x4504106948104175,0x82082de740ca0820,0xd20820820822820d,0xa08208208a082082,0xc963921b0d96c18,0x4921b0db69900201,0x721b0d91960b79e0,0x92d96c348941a602,0xe10417002e4a0c0d,0x8029000b454c0411,0xa01a0200006a01bb,0xe208024416ef80c5,0xfda04106904105d6,0x828107b5e082082,0x820d20820820da0,0x8208208208324a64,0x91baf25b2a720900,0x823b1c621a2065ba,0x46e7c0546e3c11d]:=by decide +kernel
theorem a18:Q 288 [0x44161f3,0xfc14202082819440,0x6d0410417cf820d2,0x819602082083c671,0x1b4100820154105,0xf2e0112b68be3eb7,0xca7441a791ef87e4,0x7e05efef77c0820d,0x20cbca7a4104105e,0xde0f6bc1078cfc67,0x70b82082f6707b5e,0x82c10d83483482f,0x5f04174820820c90,0x3923d5c200314086,0xc929415628923d3d,0x80d92d900405140,0xb23cbe09228db4ec,0x929924b44364b654,0xe41248f57020b050,0x20658a23d1e02f3f,0x10480c71c7517a7a,0x5e8f85481041a41,0x412182082f37408,0x20822820bc9c1041,0x4104107032820e0,0x5105e7f00d81041a,0x6000824304104105,0xe6e264082f1f0418,0xd20196034c04180,0x9a0e065c05070141,0x40b92c724797c904,0x124924b4400b9232,0xe405e4f0405e3f00,0xb6806990c22001e0,0xe0034278b8000000,0x88000011a203444,0x54922c00f070007,0x878650403212a000,0x1a9900406c09201,0xe0e000ca4a835000,0x494b280090d2541,0xa80212a2996942d0,0x551289650116000e,0x84ac20302a00000b,0x412b2bac0a800814,0x2ca28354a01050aa,0xa544305065041449,0x46901105dfe2baed,0xf00322a28a28ba5c,0x415228b89d145108,0xab11a4017238b170,0xa05c0d45a6d31810,0x5d8eeb747b8fc46b,0x7c0ebbdf520baeef,0x4d86f3b9dcee86c6,0x3418edf05dae0020,0x80ebf757ba9dd0e2,0xb71dace1c1e0d,0xed704d2092e9f4d,0xd20fed90360b0210,0x400520034259c0,0x3f6204006c3a0256,0xb4081563d00500d]:=by decide +kernel
theorem a19:Q 304 [0x12492094a9528,0x184fa05206d08549,0x5281481b40208281,0x40a0414924a12ea5,0x508f843a65032a67,0x542a954b2d20a050,0x3290dd68505ede0d,0x2086d4a0d2a505cc,0xe0820ca08a0da08a,0xca08a0ca0d2cc1f,0xff68938164983be7,0x592cc1bc1ed78348,0x2cb06906904860cb,0x4d20b97c10412182,0xeb07afe082090c12,0x1820824304860824,0x34a0cea5505f82ba,0x65032a650aa552cb,0x4828140a94121a07,0x94e0d2086d4a08b4,0x82e5704106504104,0x50411419510609f0,0x47503f448a0820d2,0x9028104175820830,0x37041a4105ece083,0x4820820820b93c10,0x4114106d04105820,0x820822820da08208,0x2940bd4aa04f01f4,0xca0533aa154aa596,0x90502815283290dd,0x6850602e0d2086d4,0xa0d2a50601e08228,0x36822832822832a5,0x749ffeff74ceab,0x301a15940a4a5050,0x32daeb4282815282,0x822ca0ca819502c,0x1141b41723820832,0x822832c92c72496c,0x7f7c824880910868,0x883f9dc7e1d0fd77,0x638e4b1c92d92586,0x882492082d05c8cb,0x92c3417efc10171b,0xc00b81b0a834c0dd,0x22220bf9eb60a018,0xa0820bf7c140ca08,0x20bac10417938208,0x20820b8bc1041141,0x41041041b410410,0x5105fae034c07810,0x41a4004175820820,0x105804104180da01,0x341041a5032820c3,0x60205064a0820822,0x8208281724b1c90c,0x36c7488017249c4f,0x9218687e7c12411c,0x861a8be3e088b89e,0x3dc842a8d321844,0x6834da41a0d86db,0xd1706a418341a0d0,0xd06886da03f1c00,0x680800150a27c380,0x28704718403f3c00,0x1f8f22005220b500,0x391e226c20dc419a,0x425607df80200005,0x15420b400f771,0x1c3e8056c5481037,0x5c03208e3ede4920,0x8249248cb1002e02,0xcb7d7be9e005c90c,0x5f3f0400d321844]:=by decide +kernel
theorem a20:Q 320 [0x124a549075b,0x4ca4cea10a920824,0xa9499d430dd6532a,0x46b6492495294a92,0xd73fe34e9328340,0x1542354494a9900a,0xa1248046b2cc5fc2,0x653abc44682126dd,0x2a12eba0c67c5dcf,0xf0632e24c231f847,0x518c3a062ff85481,0x41a4104121820a9,0x41069041727a0411,0x5254105f3e082082,0x8208041c0cb81c0,0xa492092a5266d094,0xa945dd94ca05266d,0x85adbaca657ed0b,0x92492952a4140a05,0x2062de10a924104a,0x94a9452291491d42,0x15145148a450b924,0x952a9857d28a4522,0xa12e8c59e2bf1574,0x2aa5445e21e9986f,0xa6533aa1517c7a34,0xa35354a34a833a2e,0x974514605e88a8ae,0xd11519da22a30074,0x942bd56e29e93314,0x740a4cea92959050,0x42a4a14e932eb0fe,0x77a3b2994e8f42b6,0x3d24952a27f4d313,0x7897f29e24ea9662,0x3f53a9aa59a5417d,0x99694a22f1074cc3,0x5d32434ccaa56532,0x99508f660fe9d4ee,0x876f7b304f813b77,0xdb9ed876596597ff,0xc43dd883a448aed3,0x5ba5955b87fc21c9,0xfdbac5add6f94ee8,0x2ed35badc3ddda5d,0x82bfeeb703f149ad,0xb5fff6818778bfb1,0x79fe8162a6c57fba,0x494a95281873a052,0x40610a924904952,0x923a845145229142,0xe49264437d965986,0xba0c92480d32cb34,0xb299867b2492bb5c,0x8f75926a6c824d29,0x986392cba7ff60b2,0x2922b2cb4bc16456,0x4564194565250974,0xa54a0bf5b4ca4cea,0x10a92953281410a9,0x2a526750f7f7594c,0xa73fa15949266334,0xb249299d632cd2c9,0x24c1dd329985fbdd,0xe466329985bb9dd9,0x193fb0496590496,0x41652857a95429eb,0x69940a6406850502,0x815283290dd60bf7,0xc1a4121a941a54a0,0xb9bc10419411416b,0xb822832822832a20,0xb2ca25020834a041,0x415da041041a503,0x4820820820820828,0x140822a40b041041]:=by decide +kernel
theorem a21:Q 336 [0x92a52271,0x60290ba44a4128ca,0x94a0a41e812cc080,0x8403403400683601,0x21700d02800d069b,0x4c0003558ef8141a,0xd5142fc0141b2d9,0x841834180592815,0x1ac1a0d369068361,0xb6f45c1a9060d069,0xa01a0d1009078068,0x3404000a85142dc0,0xecf8238c2021a10,0x6ab1df001a0d804,0x7dc0340a0d06a8a1,0x5e00a21963948783,0x835180593b02a69b,0x8341a6d20d06c36d,0x90383547fc1a0d54,0x1a0d0688047bc034,0x1a0400035551429c,0xec782365c2023e,0xe008f784100c000d,0xb5019000019412a,0x1a2089002a40b49,0x824a9002075092,0x613e0200820a00a,0xa11a0180e4901520,0x58541a15e6ffa7c1,0xacc0c2a95552a0d5,0x690a801479c2542a,0x81aac75c0660fe10,0x41d7e1065a082652,0x51e701138b01473d,0x22504128ca9284a8,0x54a0812ca4950254,0x2ac1a01a150162c,0x206ab73000260ee1,0x2a0d400401aa8355,0x242598b504a932a2,0x52a95563be00341a,0x6d30000d563be050,0xd06834d8ebcedf8,0x11cf00d56e605068,0x354506f00506ce27,0xc8420c1aeb780588,0x302a6a3c9639248e,0x3840062810d92528,0x2ac5120364ddc802,0x2ba219230e848fb,0x78248a36d3b24a64,0xdd886c92729e3b20,0x92471c41200246fe,0x36e004a2ff018e34,0x418dfc806141041a,0x6400104860820820,0x82e4f8819664082f,0xaf04020b80d20196,0x348301060268381,0x97014181bc050502,0xe4b1c92191b79040,0x382c92194db4c82,0x9416eb82c864325,0x80b93e01600e5b6b,0xe9e4201729065a05,0x92dbc7702c0da492,0xa4046a0635e12480,0x8254a4834510922,0x284aa28a2822a846,0xa222345c9202a4db]:=by decide +kernel
theorem a22:Q 352 [0x92532496c,0x764120424421a148,0x83c0638c00e88403,0x40068360001a0500,0x1a0d36980006aaeb,0x28341aa287f8028,0x365b2100b068300b,0x2502a0dc82488502,0x494a0ab160364864,0x93f840500d91467d,0x9394f049146da76,0x493bc92186c82001,0xc16486c36da64105,0xbd8775c161b21923,0x2f0f780580396dbd,0x1790b4ea70d029ad,0x38df702c0ddb6b02,0xc35a4800824a9002,0x75092061ce02008,0x20846806508d00c0,0x7202a405481600a4,0x2598000a4092b801,0x5a80280c80000ca,0x9500d1044801526,0xd8029402cc000520,0x5200400035005000,0x480890400a453,0x1f7a40482ce4df26,0x7028a420c010df08,0x142a1f9e2115354,0xaa448bc0400a2060,0x593b42890f802900,0x92f865040092b80,0x414a0006a64012,0x4047dc20b50047b,0xc04eb00320001941,0x2a0448240b0249f4,0xd20092386552a5a4,0x124246ea3ce006,0x61ae12a1076b8410,0x65b2ca128123f004,0x8dc20b5000a42d40,0xc80000ca09500d1,0x44801526d806800,0xd06c000340a00341,0xa6d30000d55d6050,0x6835450cf00506cb,0x6420160d060164a0,0x541b0245e0090784,0x16a00a4006a01900,0x12270ca08488015,0x6800d06c000340,0xd069b4a0005403,0x41aa2863800d86db,0xd1706a418340a6fe,0xe088302a4a43e129,0xa80929a84136c282,0x865000240d024052]:=by decide +kernel
theorem a23:Q 368 [0xa42001a16a000400,0x504a806882240,0xa902c1a0d000360,0xb300d028341a0d0,0x69b4a558342a0d06,0xaaeb029a280928b7,0x8028362000a68300,0xb2502a540148412c,0xc0080523f0000880,0x8a09500d10448,0x1526d8341a0d069,0xb4c658342cc1a000,0x6c016601a0501251,0x6700506c40014d46,0x1612c0a95001a15,0x149bc2541a81a15,0x6800c57c2541a80,0x583554c2a0d5690,0x4205865a0950d4f4,0x9a69a6ca3e066ac,0xe4ce6aa68a69aabb,0x635f1573553596ab,0x78b9a68b4bbfd960,0xb65ab2d749200209,0x2a4046a675093213,0x328439fee8650683,0x2a846fec417249a7,0xe80a902c03400683,0x60001a05001a0d36,0x40e81a0035575814,0x1a0d51453c014432,0xd968787835a6d302,0xc0d8151ad2400412,0x51ff0023533a8493,0x31470107f7d4d908,0xd0cca11ad382b6dd,0x15202a40b021a10,0x6ab28f068361b2c,0xf95f8354a9c1a0d5,0x41a20124f00d06a8,0xa27e0077bc11b5e1,0x49259f2086ca7e41,0x24100910421a1452,0x26eeef81d8da7773,0xcb1c3b1c60d069b2,0xbf068354a5c1a0d5,0x40341a20124700d0,0x68081a005428a25e,0x95bcabc46d3846,0x9b28734db4d92f9a,0xa9a69b69bd1754d5,0x7d3e686f94f1a789,0x39aa9a1b0ddb6dad,0x50da4a54e9294fca,0x5d046a893203320f,0x90011aca6623e03,0xb9e367c040d069b4,0x810000d5651e01a0,0xd86f13e50e0d4830,0x6834d06880495c03,0x41aa288b801dbf04,0xea38524a60818b24,0x860020b05914887c,0x52713e290c927712,0x46620c080574431d]:=by decide +kernel
theorem a24:Q 384 [0x6cbb,0x674e4e2673f8460,0xb20db850419cb820,0x83683282090c1b41,0x141b702430776082,0xcb8504860db6820,0x90c1b79045b41174,0xbbb11ce3e70f37fb,0x4461b9bb90c476cd,0xbe6cf6ca1b966be4,0x396de650dcd5e68f,0x286c37c9f2181df9,0xb6501e9a7823731c,0x1030209ac10668e0,0x1c8106504104d001,0x4107940605d51d7,0x5476141d987e8e87,0x7428690582c1637f,0xe4cfe7222fc5d09d,0xc9dd317083ac3da1,0x5b05a0b0582c99bc,0x6fbc97fb4c3fe036,0xc04ea08009d997a0,0x820846112c625858,0x51451451664f31f3,0x5cbdcd61f7766ceb,0xac3db4c5e4160b05,0x94c977c01b4c3ce4,0xcc3c6c30a28adef9,0x73f2227149018786,0x446db0a282283483,0x2df0790443e08a48,0xc344044f68e511c,0x8e55659145114504,0x505bce0cc1c1e411,0xb822c96392496c1,0x81b05924b6400834,0x16eb82c9232c1983,0xc02c364b6100d225,0x34105c0282e0a08b,0x36a4b1a521ad6d0,0x4b20b24900905824,0x973892191972002c,0x50fc49569481042a,0x524bbe2358414511,0xbad411ae497f9ae5,0xee1a62d815d0535e,0x35e3258e4924bbe0,0xc0d82c920045b059,0x2465832df80590da,0x392d008b60a0da0,0xb905b4150bdbb2ec,0x1973936e2702c832,0xb22820cb7c104104,0x104860ca08a0e941,0x41041b41141b486,0x82090c116d04376,0xa07c1b6de878341a,0x1a04000340341a6,0xd20d06cb41a1060d,0x69a020003557585,0x145dc01fb82751c2]:=by decide +kernel
theorem a25:Q 400 [0x3517c4c28220,0x20820d15c4c81065,0x410417102003819,0x7020826baee25bb9,0x3bb6944f773b0582,0xc160b288f125e23f,0xc494289e0228a389,0x691c4b091db64722,0x28a08a0d0fc1a414,0x938223704592c724,0x944790412c16492d,0x90406c164901a1fc,0x2c01cb6d8082e41,0x61041b40b25b40a0,0x82f7bb02a86f427a,0xb80be669e070208,0x208208342f041041,0x410410400410138,0x208bb2ec1a1b9381,0x649d1e118203c282,0xd0bc10410486090,0xc19412182283a3c0,0x82090c1a0f8340fc,0x282082c12190c03e,0x86c121822e9515a,0x84f3204180a40834,0x1f808209ad604104,0xd04105e041c2c808,0x2017041d417698c2,0x82060411410681e0,0x1c810650402a8200,0x209ad60410454912,0x67af965916854999,0xf7b29981ac0342a2,0xb2d8b5dce3d61500,0xd1e5228e350bb12f,0x9c8be70a23641062,0x72d285960670e10,0x216590c6a42c9b48,0xa80fa7ae94fffd35,0xada7ee09ae2167de,0x820cf9e49e7893b,0x79d3cdfc3bc82269,0xe68b2083f9919903,0x9f3a8000c4f1d65a,0x5031339fc82e797a,0xb6901b6976106142,0x156ade91204135ac,0x804d885041c0820,0x820804d808a08336,0xf0082019010649ef,0xe9eb82530679ed3d,0x3c7c080f0a0820ce,0xfc104104d0450410,0x410675f3979b3820,0x8a080c1e4104104d,0x45041b6d0440fc8,0x22da962d4a847a76,0xf96592954a0833af,0x565282b06d4bad5,0x2eb500e50183cac0,0x82b6965d2cba5403]:=by decide +kernel
theorem a26:Q 416 [0x259a,0x8b92b2d72d527cb2,0xc89a5bac4e276d76,0xd4514515d2f4aed3,0x1e28abb9c7ec8a28,0xe4888d1472cb2888,0xa282283482030530,0xe08a0ce1d54fc9a8,0xbd4df08d6a77d4bf,0x8c9a93e451a87d3,0xde95fa9cf46794cf,0x145145145747ba1d,0x45e97f145a1bcdfd,0x25aa34efcb248ad5,0x754a74851451451,0x5cff4b2977145666,0xee8929928e11ac8e,0x476c8e47228c4451,0x41141141a414b782,0x28336fa8f9351746,0xa1e53251a83c8c9d,0x4ffd91a6fe451a4f,0xa28a28a3b58f6a63,0x8a28a2b9be9513a5,0x9c51685f3674b546,0x9ef9625acb234dfc,0xb2d497591c8ec4bd,0x84628a28ae67a6d4,0xaf8a290e6be4aa77,0xd39d148a34df4514,0x708d6451da2228a0,0x8a0d35c172b82957,0x45066ae96a8d33f,0x2cb2c8d31f2cb211,0xea47ac8e4708f08f,0x1b84628a28ae4fa4,0x8694f21d2fc51492,0x6484934b72490492,0x49308a28a28a2a2e,0x274690e8e28f24ea,0x57bb0514515c7f47,0xfc7926228d27f61b,0x6d08a282282282e3,0x7068ee0e20f25326,0x96e8d2bf7cd1a53e,0x272349fc888f2349,0x7c8a28e4447b58f6,0x11ed48f145145717,0xb85f4746f145d1f3,0xfbd48706460d1ff8,0x2fbd35ee63e04104,0x1a3b820820826b04,0x1041eb7e8e8de082,0xb2c104104106da4,0x196904d609ac1058,0x26b41519c5145168,0xbe93fc684e4a268c,0xe914514708d6451c,0x23da2228a08a0d15,0xc1a4149b8228341f]:=by decide +kernel
theorem a27:Q 432 [0x55deacf2a7ee8a,0x28a2bbdd41f8d01e,0xaefa54ddd828a28a,0xeefab7e33ffab3e9,0x52f74514515dcea0,0x7c6abe4fcd4a93ba,0x28a28aedf4fbe33e,0xf82a9f0514576ba7,0xbf101cf9e0951f14,0x5145a53cf8cf7c92,0x6490926a2e092413,0x26145170a8d393bf,0xb1d3d7276950f745,0x14515d8e9d7c679f,0x6aa3c805145a539,0xf880e78f20921298,0x760d09700a05028a,0x4271da7880193264,0x753fd1db6da11450,0x4504506906aae0e2,0xcefc948a6917451,0x4515d5e9b71676e4,0xa263451451451c8e,0xc8a322389628a08a,0x8a0d20a6bc11419,0xd793b138553e89e2,0x8a2ba9d34e24f167,0x4f82cea9f80aa3e5,0x847b278a6b6d36cb,0x2b8514515d3f4929,0x9f240628a4ce7c9a,0xa392531b6c8228a2,0x91db2c28a08a0d20,0xa65c112382283397]:=by decide +kernel
theorem a28:Q 448 [0x24af,0x3c93b4e6caefc003,0x82392c71972400b8,0x71972482092035,0xc782031971c6cb00,0xc963924aebc820b6,0xb24b6080d82c920,0x35bf80580396db00,0x2e416d065b037681,0x4105ecbb06b9f5c7,0x27138164101b2282,0xd6fc10410410486,0xda08a0f69e5c082,0x8208a4306d04860,0x824306d218228329,0xf8be08a0da04004,0x10a120030840a050,0x28787889ac4569d2,0x11044b6508124896,0x50281456dc2a7f6,0x23efe9019046a0ca,0xc8979248d494160b,0x595395af8a97d88,0x422120009108140a,0x50f071cac4565c0,0x2b2f0200dd6e605,0x816a01a050125,0xa802836400d3422d,0x68c0ab418cc0a85,0x3401597004ad3840,0xacf8002100a0036,0x212000410c020114,0x422b05a922628a4f,0xbfa90482dd8416e0,0x2c80565c0020401a,0x5020005b2d63c05,0x14a00a2192d00d34,0x5b28305a0be37815,0xa681c2702002085,0x824c05028145239,0x5880181c27030410,0xf682081ef22950,0x8611e58f628a28b2,0xd36f328a5c514000,0xd8100681400205c2,0xf00d029a280a2e17,0x802834d01c88d540,0x14dd80b09668cd22,0xcd4b85e8202d0804,0x680ca082552402e0,0xb80444aa49561d2e,0x17a4634ca05032a1,0x5294140a054a0ca8,0x5041065d50290b28,0x3a304106504506d9,0x78be0cb2832cb57f]:=by decide +kernel
theorem a29:Q 464 [0x1d48375d523b0,0xbb1db33c7712f691,0xd760b0582c01ca62,0xb9c5af8baebb896e,0xeb4b92ea2ea32336,0x5f760b0582c16575,0xe2b7c59f8a5aeb47,0x840256cce832c325,0xe582562f49614517,0xde9f4e56be163e,0x14961861b0ed1f65,0xfb2b8a28b5cf7a3a,0xb3c57e2da1ecfe89,0x7677166f27228a3b,0x6db0a2822822835c,0x70558e08adc1149b,0x338b2f808a28eb27,0x848e451472228a08,0xa0d6fc1a4155f822,0xaf0452712a4b2bbb,0x514515e7eab7c6c,0x8e49326c223ac9e1,0x1d86db6d08a28228,0x2283482aaf07106c,0x7e96a8d95d959659,0x1b27e5912f246c4e,0xb2391d847847897b,0x8c514515e6f4daa,0xa714521d8dd2c5a5,0xac8f9647bd2a1520,0x41b1f82b205826a1,0x72cb4a43b1bac2a0,0x18361f5810d836a1,0x76965d2cb85c2cae,0xa41a4ebaebb62fda,0x585e0b0582c01c79,0x7cb038a9f126c5fb,0x647589f6c28a08a0,0xf69c1793835ff07b,0x9e08a49336c8eb13,0xedb63dec4b145045,0x4505e3e0d7dc1c4,0x1b0f93617db6d897,0xb1ef014504504507,0xede0d20d83c114fc,0x96392581e4820924,0x925a2005c9197203,0x5ff82035f782d05f,0x3c4069a0c0da92c,0x69496aaf7c825905,0x92412416495d7124,0xae78764820b23b20]:=by decide +kernel
theorem a30:Q 480 [0x1326d04,0xc239b6986d0ed851,0x41141141a41b9f83,0xc8230f26e9fb23ac,0x68e1b6028a08a0f2,0x8a0d20dcdc1183f,0x31f22c1d583747f4,0xd7b82f815798e282,0x820dcfc10410413,0x4114104106e6e0da,0x8228269ac060836,0xf071041941141c4,0xd608228229ac10de,0x3249639638203417,0x7382c924e0fc1727,0x80d82c9208d1b7fc,0x2c364b1c220119a,0x8d21e014f688b117,0x24b1c925b2e5f205,0x5c92402400d92dee,0x249032e8ff00740b,0x9381205a8020b42d,0x403188000205c170,0x8d7025c170059037,0x258e4925b0406c16,0x49041682f93f248c,0xb06dcf00b2192da4,0x416d20d1de014160,0x8b037208e5c7e492,0x8249248cb1002e4,0x8cb0597717b87c02,0x82e406e0f00b0406,0x9a0c71a20ee1b888,0x20822036a065008,0x20820dc1e0281140,0x2a82089a020f5bc4,0x6d04140a0450606,0xeb68dbfc1b7b98ed,0x44c781b77caf5c28,0x20db9c104104106d,0xbe0cbd8775822820,0xd7fe904104104874,0x83a3d1d1bc1041b6,0xb822e8c11410d822,0x821bb4b861a000a2,0x8b5efa9ac3f1b67b,0xa906e875d968f8ec,0x594160b058038f57,0x8b0717fe2ebaebb6,0xc775db53baebb2d0,0xeec160b0582caf3c,0x57f8bdf10ebb6c70,0x1dc4b09d75dcec76,0xcfeee760b0582c16,0x5afe2bdc5df8baee,0x25bb9dd1db3bdade,0xb0582c16769e5ab,0xc5cf8da9d4d66fc2,0x8a28b5df577e369f]:=by decide +kernel
theorem a31:Q 496 [0x1c2710010428,0x4126028140a291ca,0xc400dd67869965d7,0x5d75d765dbee9f05,0x82c01c163ede5c7c,0x6ef892e9336d91d4,0x8f4769b4db6b18a2,0x82282282faf06e2e,0x8dbc1e5d27868ba,0x8ba8bb09451c892f,0x224b88a28a28a348,0xf4669aefe28a28a2,0x8b6be9edb87dddf1,0x26edfb6c8ea47ec2,0x8a08a0f20be7c1b8,0x383dd70452515356,0x8a88c28ac231b6d1,0x1c8a346451145045,0x4505f2e0dd9c1e4,0x11b3924a04f09c9a,0x1a10904934b72512,0x8914514545f1e8f2,0x8dbfd11af8a29398,0x6295e28a2bf9f9b7,0xb8d5c500709c0189,0x6025420004901be6,0x10a8542a7c3e4f94,0x34f42939014a7145,0x15effcdbbc68e292,0xc3411c8a28d27d15,0x92228a08a0bf7c1e,0x41b738233f045038,0x4e06082001ef0410,0x3de4504308f2c7b1,0x45145969b799466e,0x28a4e411450c7bc3,0x6a4be59614504505,0xede0f20db7c11978,0x229375f411431ef6,0xda91eb2c28a08a0b,0xd9c1e41b6b823270,0x45240c8a2063de44,0x6476caadb58f6145,0x4505ebe0dd5c1e4,0x118f82292ecca482,0x8a28afd7ba3f2317]:=by decide +kernel
theorem a32:Q 512 [0xc,0xb5c3380ce13c0655,0x6430d925dd7f3395,0xc166596451451608,0xf492032567e48ffc,0x5170c23a195d83f5,0x85fd857db0585145,0x1607f49382724064,0x8fdc5149c278c238,0xc30c8a28a3b531f6,0xd63d90a282283483,0x81f0566e08fbc114,0x90307e88089ed1c9,0x1c8e55659146c688,0xa2822830370706e0,0xf208f9c11765d838,0x2f2704fb92702c82,0x3645041c0f82430,0x6504104121836822,0x83ce941041041218,0x2283690f8be0f208,0x6f9048608bc82282,0x1b21a07c1b6d02fd,0xe48410540cb30b50,0x81290436b8514516,0x5f4aef9d47be28a,0xbf78c0be03c04a,0x84001807480c2f9e,0x8542a15409ef5fca,0x1eba17059e01c066,0xfce832ab37df57ff,0x66feecb382c28a28,0xb01fa49bd3920324,0x79e28a05fbc0bf38,0x410c1040f68a2821,0xaf8f85145165a6f3,0xfcca3c714526fbe8,0x228227b47045146f,0x7eb2c28a08a0c05c,0x1e41beb823bf0454,0xb546f9ecacb2c8df,0x1f2cb211a37bf591,0xc88a28a2c03e921d,0xe5c877b7145d9760,0xdebc9bd3ee49c0b2,0x80d914106f3e090,0xc194104104860ea0,0x8a0f3a5041041048,0x608a090c87797079,0x450486433cf836d,0xab17198790745145,0x7f7f372fc6f1f221,0x384f1090409d100a,0x50fcf1c8b93cc40,0xc0e138000420005,0x28143f1c72b1003,0x75475d51d8507687,0xa3a1dd0a1a4160b0,0x58fbf97879cf05f1]:=by decide +kernel
theorem a33:Q 528 [0x4b0d,0x1b2288da9ff9658,0x5141141a4189838d,0xf048de08a000b1ae,0x1018608542a15520,0xf288ce8548248648,0x2028a08a0d20c4c1,0x758245f045000001,0xec00324104910854,0x2ac67aa4189a22ba,0x140540c10400c5fe,0x820ae4821847965,0x525451451613f4db,0xcdb8c714500004b0,0x3000058bf082210a,0x8542aa41e5113d0a,0x623c9080182d425,0x41290436b9654514,0x51612f4aef9d488e,0x28a00c478d8b7012,0xa0254000208f630a,0x7b842a150aa11eb7,0x7e510fd0b806710e,0x86572c57ec53edb0,0x5851451610f492b6,0xf2406490dc514018,0x8f00001025208224,0x2150ab0fea0ce8f2,0x885e8500623c6258,0x95002080a77842a,0x150aa0beb67e5109,0xd0a005404a840041,0x2a06a73842a150ab,0xeeb5fe5107d0b88,0x719627f12e28b86f,0x82bad5c06417140c,0x47818870823d8c10,0x451410d4dfcb1ec5,0x145165a569fcca40,0xf1454b0fe961df0d,0xe9940ca99d50a94a,0xa0502a506521bad,0xa082086d032d290,0xb2834d7041065045,0x6d0450650659496,0x18c3619f6a67c145,0x1609f82f5a3901c5]:=by decide +kernel
theorem a34:Q 544 [0x2a032104,0xc7ba0820aa2904,0x308f2caa4a8a28a2,0xc39e9b79b72ae28a,0x963be2882d641aa2,0x50416709826a4922,0x8b0dfa4f7c9ecb1e,0x3018a2a58ef4924,0x92212aa7a428a28a,0xcc35d77fcb258764,0x628a02a06082006,0x39f0410572410c23,0xcb2a28a28b0cfa6d,0xe6d2bf8a28000031,0xce00c4b012a10400,0x29842a15653d431d,0x76fca2bba1462580,0x9508008041040908,0x542a1553b944c742,0x800208205308542a,0x15535be512fd0a02,0xa064bc0182080011,0x21040908542a1553,0xb944b74280000104,0x10a8f842a150aa95,0xd7f2895e8518f602,0xca38400448410242,0x150a8554ee5129d0,0xa4e4fc2c9b84311e,0x645c2c778409250,0x409a8b9289bf78a2,0x8a2c2be95d3f256f,0x24f8a280325e1879,0x2701647c2000090b,0x2f8a87842a150aa1,0x4eb9fe5125d0b917,0x186830f21f88761,0xa61b0f20e5361e11,0xca6163fc514516b7,0x4d6d72e0301d6c91,0xe28a000163dc2000,0x4842a150aa9dca2,0x43a152c77a092416,0x39d242a8e53c9214,0x51456695c7f2c959,0xd9018a280311e030,0xc2000410a83842a1,0x50aa95c3f288fe85]:=by decide +kernel
theorem a35:Q 560 [0xf782,0x8000905308542a1,0x545deb7ca2afa140,0x492081210a855,0x4ad0393ca2aba141,0x3c27012a10009082,0x9908542a15524f2,0x8a9e85000cffe7bc,0x59c7080095a1c54,0xfc2150a85513f607,0xf28a8e85cff8618b,0x3bd9fea6f52f1451,0x626ec07cfb94fc50,0x67bc2cdf8400090,0x33ce33be10a8542,0xa897e75e268a6e85,0x334e0608200649d,0x25a0862df30c968,0x2184796ce78a28a2,0xc53e24f6c4ed2978,0xa280338e1879bf08,0x120059bc54bc04,0x2a150aa23ebffe56,0x6dd0a02a03210400,0xc8fa082a82ac361a,0x82b847965525451,0x451628f53b79b735,0xe28a00c9780050f3,0x4e02542002448a93,0x842a150aa22ebefe,0x5145d0b917c48049,0x343599fd987db60b,0xa28a2c43e9257ce,0x480c92878a2e45f3,0x22cfe28a2c41d7be,0x32838a02a060820,0x643f0410572410c,0x23cb2a28a28b0ffa,0x6de6d27f8a2e67d0,0x66cfe030f21f986c,0x3c83e2bd878968a7,0xb32e1627d8793399,0xc4b94d8785f14514,0x5ade63eb70f7adaf,0x5eb64f71454b30ec,0xd9ff26532b30f2ff,0x9659629f12d33977,0x61b396fc23c4bdb0,0xae28a28b967cafda,0xbcfb49de28b99036,0x3fc0cae189fdb657,0xd86145145877d24,0xf9fc95e3924e7145]:=by decide +kernel
theorem a36:Q 576 [0x12,0xe9326d8448ea63a2,0x31ed1d30db6db422,0x8a08a08a0d20b1bc,0x12f783a6f4b1696d,0x3be5b147bd2a1520,0x41d3782b4a81609a,0x85cb4ab4a43a5fac,0x70a807283cad282e,0x306d42e974b2e965,0xc2e1650e93c301d7,0x7d6112ea3918e8a6,0x7bb9d760b0582c16,0x46de319f4cf8ba4f,0xd175175d26128a3,0x897a228a2892d146,0x98e8e25e9b6258a2,0x8a28a2db4dac5fd2,0xfe2962d2da67cb62,0x8f7a542a4083a5f0,0x569502c1950b9695,0x694874bf58e1500e,0x501837775a505c60,0xda85d2e965e3be96,0x5e07e14002000082,0x1016ae0d588531ab,0x1a5742a150aa34fc,0x3789a2f3a152080d,0x17a0b2c356905851,0x45c038cfd398af8b,0xbf851a2774265041,0xd4eba28a2e93e32e,0xc4f2eb8a92412d23,0xa09b6cac82d5a4ea,0x4926de145170ba3f,0xd1be623e2e7e1524,0x687d046ac230304,0xeead246a49614517,0xb18fa779ff30ff1,0x71c0004108084011,0x30084824428542a1,0x553b945bf4280030,0xc200031842a150aa,0x961bf28b6e850ead,0x17e89dd1a1f14516,0x961780cb5e2a5ae8,0x5c2012ba0f418796,0x95dbd2585145c03,0x8c3d3984f8b4f852,0x586356b42f4cf145,0x140717f60f967c52,0x741e0045108a3a98,0xe32382228a08a080,0xc1a4160b82597045]:=by decide +kernel
theorem a37:Q 592 [0x4080010140a051,0x48e56200604d5384,0x5163bc01220048,0x20a28a2c7de964ff,0x2637c406030353e0,0x840050281447bc,0x72b10030353e2008,0x4126028140a291ca,0xc400e486491d8249,0xa182481118e79b09,0xb0a28a28a29b4dbc,0x98bf1264da098473,0x6d36d0ed85141141,0x141a41d4b83c8261,0x790472492d820360,0xb2490da20b417248,0xcb071bf00b2192d1,0x5b0506aaf00a682,0x2c0d882082058d71,0x209b642a150aa907,0x958ad47808088402,0x240a05028a472b1,0x1a870350e0010200,0xd0281001082c5b28,0xa2940144320108b,0x40a0c168150a6806,0x8001b0000d02800d,0x6a86800d540a028,0xb19e00a0d92c0a80,0x29a0c02c940a8160,0x2a0018208d028006,0x9fc1081a8d028092,0x56dc638428341482,0x340bb43a5c2a14d0,0x20102c5f8824d90a,0x8542aa41e562b4fe,0xeb3c30e875d92685,0xd945982c1600e0b2,0x38f190e607c5d678,0x69d923b0bb1d8ee4,0x64d07baec160b007,0x594c63f97ff1275,0x68951d94cf0ec145,0x1458dfb1dcbefa77]:=by decide +kernel
theorem a38:Q 608 [0x2080410a1,0x4980a05028a472b,0x11d9f00001000040,0x5028145239588018,0x353e00020400080,0xa05028a472b10031,0x480410859471209,0xb2150a855483cac5,0x6b5e412491d8354f,0x24048c9fc2491092,0x4514514514da447c,0x99ff1102816a7e05,0x93712084928542a1,0x553b958ad6781040,0x2085408f70085399,0xa8542aa598fca33,0x7aecfc84c3049247,0x60d4fc9012325f09,0x2442491451451453,0x6911f2667c648649,0x34124d211240e8c9,0x3cd89626c28a28a2,0x8a6c81ed89997f11,0x4820842c8f89697,0x826c8542a1547fd9,0x7fcac56b1dd75d82,0x7722ee875db63bb,0x24160b0594c65bc0,0x1995f1921924d049,0x343049022321f361,0x36145145145369b7,0x9327e2ebb348ec77,0x23abf8345eebb058,0x2c01c1653195e647,0xc5d76d8eebaebb9d,0x8ebaee85d25e25bb,0x1d75dcee89f20eee,0x25edb698b8a28a28,0xa2dbab7b594e63fc,0x441208163dc4824d,0x90a8542aa41e562b,0x55e0002081082424,0xa05028a472b1003]:=by decide +kernel
theorem a39:Q 624 [0x20,0x8608225a672ee860,0x92489785145c2b4f,0x62f999fb1db2f936,0x4f24865afe41000e,0xb24866eedd8fc82,0xb7b0eeb82c86432,0x68ff2cf00b0072db,0x7a2f2169ec5e5ad3,0x932702c0ddb6b02b,0x4cd6687861d87c30,0xc30b6c966ec1e186,0x1843709be9fddc30,0xe8df2bf09b086e19,0x8fdb0f45f461b015,0xc10352a05000d,0x57a081a8d0280925,0x6dcab84283414842,0xad02ed0e970a8534,0x1384e1000080040,0x5028145239588018,0x1aff02000410a120,0x91d028140a24be22,0x6b1003006a7c0004,0xd7f8410800a05028,0x92b8e56200600135,0xee10420028140a24,0x9e395880181af700,0x420028140a248e2,0x26b1003000d4fc00,0x92d40112004820,0xa28a2c8fe959f3ae,0x3a80c0d4f8010800,0xa0502891b8e56200,0x600d4f8000404d77,0x8412000a051adf12,0x2f1cac400c0d4f80,0x2100140a05120f1,0xcac400c0d7781000,0x208509048e8140a0,0x512271ae75880181,0xadf0020ad0000685,0xa80c800064254002,0x81549205806800d,0x10000d028001a800,0xd55d60500d51653,0xc0141b2429500537,0xf700b2534660540b]:=by decide +kernel
theorem a40:Q 640 [0x75d77,0x7aeebbb7775d75d7,0x63aee79f75f0582c,0x160b379f372e6d7c,0x778f33bee8a28a2c,0xadf71f8eeff76eec,0xdb7c9baf14514595,0x7ee9e266cf926e7e,0x4db3c81a0f249209,0x2492100d92675c3b,0x24dcbc0a7f1771f1,0x31770e200a05a9f8,0x1671c4b53c12ace4,0xa150a8552a768ff2,0xb15b5f0eb0d6c93a,0x28a2ca7da2fb7fc7,0x6ae208041042166f,0xc4dbbc136df9d42a,0x150aa52fb6789ac5,0x6d3c01b5f006d5f6,0x9e1406840b000504,0x28811b02cdb8969,0xf826d1c500054003,0x40d4a81400358e8,0x206a375758140492,0xbae6bc2141b78fb6,0x7a06ab40bb635e15,0xa6c9242ec84490c,0x90c760d7fc903a33,0x4f1d77dce27cf98e,0x28a28a28a6ca1f83,0xf1335be2904357e0,0x2356032a35683a92,0x48dc28a2e164ff4e,0x67be357ef3f88ec2,0x9d76d8ee875589d7,0x6008667dd7610a3a,0xe84ebb0582c166cd,0xe49de33bcd4f8a08,0x6002356ccb818219,0x12d248dc28a2e15a,0x753cce7d8ed9fc9b,0x3792432d7f208258,0x2c9219bbb756f208,0xdec3bae0b2190c9,0xa4fcc7c02c01cb6d,0x908adbcb60b0b4e4,0xcdc0b25b40ad3059,0xa7c04edb1d04036c,0x241ba82558410598,0x70efb9c27526d8a2,0x8a28a2ec9f61eab6,0x6f9a5f175db63bae,0xbaee763aebb896ee,0x75d773ba47cbfbb8,0x97b6da65e28a28a2,0x8b6ec7ed66b9a3f1]:=by decide +kernel
theorem a41:R 656 8 (p [0x54002000d0a8,0x14003b3e8006aa0d,0xd40a024ad00506c4,0x80340ba0960a8534,0xd360001aac77c,0xd802cc0340a02,0x4b40e00a0d88002a,0xa8c028840a950040,0x353f10824240a050,0x28a472b11d9f000e,0xcfc001aa85750008,0x6a0d0a815514049,0x6a00a0d890068174,0x8b82a14d763aebb,0x1d903a1dcffbaeba,0x4baedb1eaeeed59c,0x982c160b259f1a4f,0x37ce6efc49766525,0xade0a28a2cb1f7df,0xc9b9e49be7924b64,0x876ff20964924124,0x90036499f70ec92d,0x5f032c5ab7c005de,0xfc824864863b06bd,0xe481d19ef8ebbbd7,0x1378fbb714514514,0x53657fb9f899b7f1])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (s a27)) (A (s a28) (A (s a29) (s a30))))) (A (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35)))) (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=l0 B p10u2d2 p10u2d3 664 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d2 i n:=d4 Cp10u2d3.safe ok
theorem a0:Q 0 [0x252a1afa5,0x52646aeca67140b6,0x406854aa55264b63,0x4f65338a1db21342,0x96c76856c8ad4634,0x758ab8b22bd52685,0x158aca675d5915a8,0xc62eb16454031580,0xcb62174ce25b9996,0xc268567164562ba6,0x3b22b15815d91555,0x467eaa4d519b8ec6,0x5e327575c5519eaa,0xaa9355263b1d8c7f,0x5575c5519a4eacfa,0xaa3bb43aa93d7c62,0xb18beb4b54069301,0x883c57ae23b798ad,0x5d7151ded2756751,0x813d46a80f1d6d18,0x78ac60fdbb5762ff,0x96a5feebe80f5145,0x62b17baef5f7c7aa,0x4fdd7c7ebaf517b6,0xa3f7c62b0dffa2b5,0x184df51706117c18,0x3dfdc1f8f06047c1,0x8ba80d26031778b9,0xc5be2d71678b1c57,0xfe315bf8c55f6871,0x538a7c52e28ff1a4,0xc50fe349881c3afe,0x313f861d27e313b8,0x9bc14e03f003a4c0,0x78aaa899d5547625,0xff55d715767a80d5,0x12baaafa3b127eaa,0xeb8aa33d526a80c7,0x6afa2bd527e3123f,0xa2bd711dbcfd0bfa,0xa03f71f6f7e827fd,0x1d39c111f96ea0e,0x5b11bd91fd04b7ad,0x39c45f647c413596,0xfda738b8b65b2d88,0x9cb65b2dea5b1dfa,0x21f2de25b9996fd2,0xd8a5b2d96cb62172,0xdea5b54b620fed88,0x1cb7896c52d80fd0,0x196c39fe96f1d332,0xdfa5b14b78fb896f,0xd2dfa5b17d14b78e,0xb896fdf43fe5bf7d,0xa596c5f454a54907,0xdd2ac87bc3ceca67,0x140b640685492a95,0x64b61df65338a1db,0x21342a550ad94ca6,0x456a30ebac591500,0xc560367151e2876a,0x8cd915ea93428ac5,0x2d873fd2de25b999,0x6c265b159c59158a,0xe98ec8ac5602f645,0x2f0e005402c0c10,0x71c4280605002a07,0x600ed043b10a340a,0x151da4c2a022da1d,0x8ac37e2142884760,0x3c3bf436e1543bf4,0x35f8b6877aa4d0ec,0xa3b176cf543f543,0xf0a95e3d24ac8e99,0xc502d9f5069d9d50,0x67fd0cba490ad94c,0xe2876cfa876cea87,0x7e863d264b6c8ad4,0x618758b3ea1dfa17,0xf6754afa932d96d9,0xc5478a1da1dfb4c7,0x2de25bf4b7e96fd2,0xdfa5bf50ec76f3ae,0xb9ac2ee130b784c2,0xcfeda15f05fa030a,0xb8a14f142613f426,0x147f427e8efd4984,0xc509f8a1309fa131,0x584dc77e8a130184,0xbc07e84c577b1dbc,0xfdf7da5fa28ec579,0xb2090d9c4849c9c4,0xe3a527dca93ee176,0x24b611f27138b22b,0x27565527dc292c92,0xc92a3c1845d9c49d,0x5915922b203f4065,0xbf59271db32752d8,0x43cb7eb2293efb7b,0x27df403e48a48be8,0xac82436712107256,0x79527dc4f0f4a4fb,0x85d892d83fc9f72a,0x4e27d64564fb8525,0x9247783b43b2a92c,0x8ac951e0c1eec8ac,0x915901fa032d83bf,0x2a5b64564a8f543c,0xb7eb2293efa0e727,0xdf6f64fa48be8a83,0x96bbe2b41ccc1bf3,0xbc6519fa0d797d06,0x78ac57eccc18fee2,0x2b19fa2bf456a315,0xa8de76efbeb8af1f,0x4574c7f4577b99e2,0x2b19fa2ba63fa2bf,0x6f78fb7bf6f6c824,0x367120bf27dc4e3a,0x527dc0b7275caec4,0x96c15e4e27164564,0xfb8564eacaa4b24b,0x22b254783053b389,0x3eb22bf413e4eaca,0xbea4cb6c8ac9c76c,0xcb7eb22b2dfa5b1d,0x938fb893e93efb4b,0x27df6f76ff9412e2,0xbdd823c10fe81fe5,0x3bcbe80c0de28ac,0x57e819c0bfe8afd1,0x5fa93158aa315fa2,0xb02ba8c09e04701f,0x8afd14560301b80f,0xd1580bd4750ff696,0x2717d00ffb7bf45,0xbdb2090d9c4805c9,0xf72a4e271d293ee1,0x7624b600f27dca93,0x89c591593ee14964,0x9f591592c92a3c18,0x1d9c4915901fa03,0x2dfac8acb7eb24e3,0xb665bf59149c7dc4,0x9c49f7dbd93efb4b]:=by decide +kernel
theorem a1:Q 16 [0x64121b,0x3892b393ee94981e,0x949c4fb8d7b125b2,0xaf93eee49f590992,0xc93eb22b25927964,0x56484f076bf64264,0xa8f0655764951b22,0xb2df2c8acb613c13,0x2712a3d79f27df4a,0x9e4fa4fbcf24fbea,0x4ef3f2951c5754f2,0x9f94dfd297ca5270,0x1ca2947e5158afd2,0x8b943fd15fa93158,0xbe8ad462bf456507,0x518a4ff145603519,0x3dc9de4e715fa2b2,0x6f935c99f79f1547,0x50ff45263fa4c7f6,0xf61554001909506a,0x540a0003ef412a0d,0x468142a151e825fa,0xd42a95d7106aafb4,0x6ea0302aa2809257,0x51778350a0d54074,0xe749510aaeb8159c,0x5941b36ff6450a85,0x40ec0fdc1f42a95d,0x7106aa334aea9302,0xaa28555000642575,0xc41a9502aa28542a,0x16607ceb50aa575c,0x41aa8cd1babac0aa,0x8a02495b45ce0d42,0x8355018292a2146b,0x2832832832822aa,0xa92dc95e3c721aba,0xe2a8cf5253aa2aaa,0xacc8ce45f575c485,0xf8abb3d406a8a407,0x1566aeb2ea33f187,0x8b7d5c7515501899,0xc0623f975c6f0fb3,0xbc785dd51487890e,0xbbe4304b90c50a85,0x40ec2bbd0aa57524,0xf8355c52baa4c0aa,0x8a02a15540c12a0d,0x4a81400077e82541,0xa8d02809257519b8,0x350a0d5407507495,0x10a0b781763907b7,0x7850166001d8ec90,0xb110a01814000763,0xd0a8ed2682c4428d,0x280076154ca1d8a,0xc5ae214288476032,0xdb2b110a098156ac,0x8ad63ae22155f68d,0xd406055452712666,0x4823c9142a092e3f,0x71e38542a48f243f,0xa47f0aac75c4420b,0xb5a23bfa46f02aa2,0x8046703b00763b22,0xb858909f110a0181,0x47fe28000edd0588,0x851a05010d5d0cbc,0x60e2cf10a144225f,0x188dc3de1e75888,0x5059c0a127c420e0,0xdf05f821c02e2b2c,0x917d9c4915f2ba93,0x8e3593ee1762706e,0x3af2713ab2afa44f,0x27165064fb852592,0x592756488e48c9fb,0x62c76712456407e8,0xec8feb24eb74721,0xffa437271db3b23f,0xac8a4e24fbe835c9,0xf7d03f922938fb89,0x3efb4d727dd40648,0xbe8a150a8542a076,0x154aeb8835519a57,0x5498155140540032,0xbaa541a95028000e,0x9d04a8351a050124,0xada2bf06a141aa80,0xc14b110ab40ba5d2,0xe970a96ba90bd248,0x84e4a4adb732753d,0x80d0a92439f25138,0xa549d52ba907c9d5,0xa912c93aaec5fe9,0x52754a922a57501d,0x91d927141c727544,0x17642be852712786,0x4fa4fa481dc9150a,0xa8a150a8542a0761,0x5cafa40f0aa575c4,0x5552038000fff04,0xa8355d9a57549800,0xe5d04a8351a0501,0x24aea2af06a141aa,0x895e9ce92a2141a7,0x2ec7033f02df0a1,0x503f703ef03e7000,0xc1b85888500c0a15,0xa96fd0aac75c442,0x3b79a09fa3df02aa,0x281d81d8058ed0dd,0xc0d9d622bc4423b7,0x9a3456eb028ec501,0x16d0ec562a710a14,0x423b0196cb6b110a,0x9814b7896e665b0,0x3396c51eb8f3c78e,0x3b1df8ec76e3af1d,0x38e7f105ecc56031,0xcb8a3b1d8e3c70e2,0xbc476f3158dfc762,0x8ec762b1a78ac63e,0x2f714f8ef1158a3b,0x1893c062270ef8a,0xf11dbcc561471d8a,0x11fc41fe0c705781,0x7c01e2a5aa491289,0xd52a4e29527542a4,0x90ddd95752714a93,0xaa1522592754a93a,0xaec52e952454aea0,0x32db24ea86de4e29,0xb6cfa8527127d27d,0x245271d715efb4d7,0x275d52685f450a85,0x405400304a8352a0,0x50a8547a154aeb88,0x35519a5754981551,0x40006cecabaa541a,0x9502809257514783,0x50a0d54065b4b110,0xa098176385785785]:=by decide +kernel
theorem a2:Q 32 [0x2481c90261390390,0x880070592409cf60,0x4c274b90c84406c1,0x6481381390c09926,0xb78058039cc09880,0x270590fbcc0984df,0x60770560d1d80e0a,0x131492e3ce40a494,0xfe2ae1f1ed3a3c09,0xc55c3dffb4b90cbc,0x9edcf5f2d07a7f69,0x705b4590f3f02720,0x4c270f1f21076780,0x70592439bc86422,0x360b24861c1cdbe,0x6af8058039cc32b8,0x4cc9e2030f8ecc2f,0x52f796fe72052b3,0x94dd56ab3cbaad57,0x33c7accd6b3afbd,0xa288d57ed75ce5fe,0xc4d57cd2f9f557ea,0xae06abf79559e1cd,0xae6a755acd57ef3d,0xb3bfd2ceee627a87,0xaccc1e23f4b5fef3,0x68bcfbe94bc059ac,0xcede0007670b30ae,0x15da806050003938,0x5985532bd01359d2,0xd6a0500721524d3e,0x10ec2ad0a006390a,0x9390ec1d7d2cc0a4,0x96dc72bdd4b5e3de,0x79429251f42fa288,0x1fa75741352a9427,0x4b52c09cb64bed2d,0x432f225f40685945,0x49169490d6a1c2bb,0x44a854a438fc8542,0x10350b148502f5a8,0xa8073940bd04b05,0xd2e970ba58ab96ca,0xebcb6492575e4220,0x1c1604e04e04fd8,0x9c8427c81dc09809,0xfb4b8284c5813813,0x9484e421389c8427,0xc81dc0983476eb82,0x84c592430265b347,0xc02c01ce604c4013,0x8296cb4f390296ca,0x2e74fb4e8e1339f8,0x4ce6fdb397dbc9c9,0xce3e3b01da284c26,0x138984f91d84c767,0x17098a130984f909,0x9bfcd9e687098ec5,0x980c27c84cc8e3b,0x98ecc0e1314bce5,0x9f09f23b14abe50f,0x34da6f9a70f37934,0xd099c1d505aa69a3,0x337934d0984cdfea,0x9aa9a13e4d7d8adf,0x66f73779bcaa2f21,0x334566c735514d7d,0x8ac26abec26a8aca,0xec824365478dce4,0x9b7c936be949c48e,0xf2ac901e15951e51,0x925b36792a3dc92c,0x93eb21351d35c9d5,0x9149c1b2a3279c1f,0x2c8ad466c76426a3,0x245c18ac80d46032,0xdf2c8ac92d923b2d,0x84c95196c52546a3,0x2cb93c93ef3c9213,0x51d35c914951a8c9,0xee48a3b14951fb7b,0xaebda6bf35b9abfb,0x66a7b7934fdb8334,0xbe0c0768b833479a,0x1f0713f79c1a8f06,0xa333fe0dd6a317b7,0xca8cc7f83aebe0cc,0xef832ffd75c5c197,0x7cb1e587c1f383e7,0x666fc18b8327795,0x5c9cf83170666734,0xda6f9a69a65f3790,0x9995cc9ea82d534d,0x34d199bc84c26647,0x5426a9a6f26bec26,0x68acc7e6aa68acc6,0xe6f2abef91d84d57,0xd84df6a8ac9be018,0xbc000189c724e43b,0xab403028000ec0e,0xc72995e8098ee9ae,0xb502803902b2706c,0xa1d809a1400c7207,0x65bf546876052546,0x395ef3c8098ee9ae,0x852546851d8a027e,0xdee465c90472d925,0x43e43a001c164813,0x81390272190880d8,0x2c0984e9702724e6,0x4cb75d780580381,0x3f6972109f2027ed,0x2e0a1316730265bf,0x54602705d50fdce1,0x7543d572d5bc26ab,0x9987cc2f03307ca,0xb3947603558a1309,0x84c266070984c761,0x31da4c262d35c509,0x84c26137da8cbfe1,0x31d8a130184df613,0x7d8ec26a32b784c2,0x62bec762a8cbeec8,0x24367125ef27dd29,0x389f74a4fb85d892,0xd979c9f70ac9649f,0x590993eb2292c93e,0xb22b2547832efb24,0xfac84c91590196fd,0x64564e27d2d84c95,0x1e149f7da5922fa2,0x93e93efa5d7c0bca,0x5cf15d8fcb8e5bf2,0xdbcbe96be5e7d358,0xac57e969cb3fe8af,0xd498af9f456a315a,0x8cb2e58f2c38afde,0x456fb518ad4750ff,0x792bf95dd4656fc0,0xbfa93f498fe931f9]:=by decide +kernel
theorem a3:Q 48 [0x125,0xb154f0d9243153f2,0x80070586c36490c,0xa4274c820098edd7,0x581335f72109d25,0xb09aa5d51f0d028e,0xc580334072190c09,0x84cb6a6780580381,0x309a61e42077292d,0xc098160ac274c702,0xc99a4a8742b4a7f5,0x4a53ba9bd3299551,0xacea8542b42b54aa,0x4574b2994caa8d15,0xbed9d546eb42aa45,0x74a158aef6ca8cb6,0xa67468ad915462a5,0x456032da5fcb74b2,0xa354b2ad34a3456f,0xb2da39cb6caa5b09,0x8adf65b14b6a3645,0x6456c8aa8ac8ac27,0x4c752fa95d49e2ba,0x548ea3f51ba8bd44,0xf2a8d43ea1701ca2,0x8ae915d2a0fa540e,0x9ff518ad462b4fba,0x8dd69ef758ac54db,0xa5dd2bf4a8ea62ba,0x54748ad3ce8df46b,0xa29d469df4eba23c,0x543fa13d462a8cfa,0xea315469cf919724,0x9c4e3cedc813868,0x8007059204e04c26,0x9bf9204e1a137d88,0x3d1dbae0b0270272,0x4e04e1a5b4dbc02,0xc01c0984d29e0770,0x265b467c028ec593,0x30a96d35f26613bd,0x8167b51fb534e13a,0xbbf6eb8f684e9a8f,0xa67d32e1b4c7da13,0x984c2613a4274d7,0x1e91d84c777ff098,0x4c2698709d21319a,0x5fd2ee131d84f01e,0x8c7098eedee13798,0xed27707a426f3a47,0x6139197244b7c364,0x312cf20800705921,0xb0d90ca4274c8200,0x98edd70586c09c86,0x43216d2bf00b0065,0xb4abc340a3b1604c,0x2694f03b9496e04c,0xb05613a638164cc,0x4a380056127e032,0x92a0d5a814002b02,0xb15a4dc0492a0d15,0xbed6a2b758140ac0,0xac0654692a0d4285,0x40ec0ed1a2b7d96c,0x25404c56fb42809b,0x22aa280980984d25,0xf73f0524e5bfd96e,0x948fa45ee7e0a43c,0x1c4fa41c1351fe03,0x452d96cb7496e94,0x7bd25b2d96cb65b5,0x4b6696fd477bacb6,0x296e92dcccb65b2d,0xa39d1be8d72d96d5,0x2d84cb6296c065b4,0x67e03d18e5ba4b73,0x32dd25b5666932d8,0x4e9a4b6131d96c52,0xda8d0ee8472d8a5b,0xf4b628ec52da2fd5,0x7dc8cb9243116f0d,0x86c457c00801c164,0x90ca4274c361b202,0xd8f476eb82c86430,0xd09bee1b204cb68a,0x780580381309a27e,0x1b0d30270270d207,0x65ba40aa8b3d09de,0xcb6131d814762c51,0x96c59e800b005211,0x2e02080605573706,0x8029148ee90105e8,0xadd6054a83452076,0x16d11e10a006950,0x1303b1ddbdc52856,0x29013a692d81d809,0x8ee96851ea1d809c,0x8cb9243110f0d86c,0xedc1040e06e490ca,0x4274c3426fb86c82,0x98eed7f2672190,0xc361b204cb687f80,0x2705702613ae3c09,0xc09c3481dca4b62b,0x8132da1de0098ee9,0x60272668396bbe83,0x41ccd0de867e180e,0x5178685f960728ac,0x56a399a15d46ebb7,0x7bac562a8c561315,0xccc56a3145603518,0xae98ea34278ae662,0xbce66f315d31c273,0x3518aa3bda8d08ea,0x34907e92a520de28,0xab36e68d650417a0,0x5a4a95484e98a04c,0x274d746843d1da09,0xd0ed52827240984e,0x9ae8d6546804d0ee,0x4e520563ba981da,0x369a40ee04cb707b,0x266c8ad57ddcbcd6,0x81f1da05c7680ff4,0x36807019ffc060b1,0x4fee0b1d8efd1d9f,0xbfd99fa933f3bac7,0x62fa3b1d8efd998a,0xc53ef8a3b018acfa,0xe3bf666131526134,0x98ede7e8bedefdf6,0x511b2c46747b6ade,0x23e4862305d5bc46,0x2aad57033cfc0cf2,0xe23e56676f4582c0,0x6ab1596abb79969b,0xe4335fca0b16501b,0x2f9969be62f6582e,0xade2314865cfb790,0x58a432a3a55a9604,0xd2ae2afda5a365e7,0x1f3d4a157ed2d0b6,0x8a92ad4a13922ad1,0xa1001a15290e7f21,0x46840d42c52146e3,0x73a02a01ce51a205,0x5c1758fe7205d54f]:=by decide +kernel
theorem a4:Q 64 [0x1572d5bc26ab0,0x9b09fd60fcab397d,0x1aac50984fd09b0,0x5fd09fa2bf526131,0x42613f426fb51b03,0xc27e8a1301d2c07e,0x84df63ba87fb4b09,0x8bee293f7d1697e9,0x75f1069a00341b00,0xd02800d069b4a0,0x355758141a0d06,0x9b4834d603a55834,0x2a0d06aa03029a28,0x341aa252f8028365,0x47e421060db9fc02,0xc418155cbc1a0d06,0x9b4834da604c1a17,0xfe0d06aabf7029a2,0x834d001a0d802d3c,0x340a0d06834da41,0xa6d29560d0a8341a,0xabac0a68a0d06a89,0x4ae00a0d96c8420c,0x1a0c02c940a8d669,0xa6d26d2ae7a5966a,0xfbcd557cebdf5eb9,0xa29a69b49ab8f5c3,0x9ab575a39aa80cd1,0x4da4d19aaed543a9,0x3cd5453406cb4d3b,0x2e94a3d4cda524ec,0xb058acbaefaa2a0f,0xd03e0d06834da41a,0x68ce76c1a979e0d0,0x6ab73029a2806834,0xd068360001a05001,0xa0d36940006aaeb0,0x28341aa253f80283,0x655de421060dfdc0,0x2c41815205c1a0d3,0x55ce0d06c37b6bc7,0x6a5df8341aa80c0,0x341a01a6bee00b37,0xd029a2800d069a,0xadf40006aaeb0283,0x41aa252380288627,0x1e259c24fc1a91f8,0x5886f02a4079b49,0xabb7a693693466ba,0xf5d3d71d73e6d2b9,0x7a99b4aa03a4d357,0x1e6becd5bf9ab3f5,0x979aa80cd7d9a6aa,0xcd54d5558e6aad53,0xea7751f9aa9a9174,0x5ba25d10e8675506,0xf22e1e490c5bfc34,0xd1000e0b248653db,0xa648ab86f6d6ee20,0xf705eeb82c864324,0x9c5b7a9bd46f00b,0x73b7dbae3c8604,0xe1a676fb6b671539,0x4dcfe22bc0b387db,0x42f8483dd1c7605b,0x9b8b2e0e6bcc0b3d,0x68341a0d069afb0,0x69b4a5af8341aa80,0xc0a68a01a00341b0,0xd34006814006834d,0xa50001aabac0a0d0,0x6a8945e00a2196c8,0x402c1a0c02c940a8,0x3602d5d69eb47005,0x2167eb37597808d5,0x5ad55fe030280291,0x4ab5e90124a83564,0xeb1f5aaafdd60514,0x84180ca89c2541a8,0x50a84cb8a59a9aa5,0x2b4d20d58bac3d21,0xe1241c04d0a206c8,0xac9fdd0aa8a160e1,0x3a638341a0d35f60,0xd069afb069b4c098,0x341aa80c0a68a01a,0x341b0235560d02,0x800d069b4a000355,0x758141a0d514a00a,0xd81b94a941a0820,0x59281502c0542a01,0xaad215012bfc0355,0x19800d0aab480825,0x7555b8352a0d555e,0xe0d0680ca85c2541,0xa950684c783540c2,0xa0d555de8ff08062,0x6ae6e02695082f4,0xab22b34d5739a69b,0x49aadfed9aad7355,0x19a29a684cd159a,0xabad26eb36935f61,0x3098ad41e6aa29a0,0x309a6fc2748ad26e,0x6d28f7098ec509a1,0x5d514267ef495692,0x852ae28ab4684006,0x854942a909d30d09,0x84351dbad0aa150c,0x90268d6540e80a95,0x81390c09c34a369a,0x40ed525b8058a30a,0xa1d81551536cd798,0x167a0d06806800d0,0x6c000340a0d06834,0xd7d834da52b3c1a0,0xd55d605345001a0d,0x3698684c006aaeb0,0x28341aa24ff80288,0x604e420760d2dc02,0xc158154cd5555a55,0x563e0bd555fabaaa,0xdd575eaaaabd5a55,0x498ec76a34f7abaa,0x4d549eaa8eeffe3b,0xa4575356955f74d2,0x8ef1d8add63bb5fe,0xa3bd5263b413eaa3]:=by decide +kernel
theorem a5:Q 80 [0x1255a524,0x4125236de2081a8d,0x358ce28b5a81a9b7,0xd6b406c0d9aed7a,0x5a28a28a28a907a7,0xd2d7fb8fa035ab7a,0x448104d6b0231b01,0x8410702082082013,0x6030820b57c02080,0x641451451451452d,0xd25b2d396f12db25,0xdbaf9b9e094c16e3,0xb4f36ff34db6fa10,0x4105b5e082082683,0x82082082d9f6c3b,0x55c104d05c60b49c,0x104104d04360db68,0xa28a28a2a3de92f3,0x967c23f8b35d91e9,0x62d4a8479b4f9659,0x2954a082d9f05652,0xe5836a5d6a975a81,0x7283bb581c0ed2cb,0xb4b2d51c51451451,0x51cf4a8cb2e28aa3,0x643ecbb05b2e4e25,0xb1f8460b24db9504,0x16c3820836832820,0x90c1b41541b70243,0x7760820ca0b3bc1,0xb6d0412183282431,0x4514546fd3832c7e,0xc22e28b8363feec,0x46d7f6bbb5bed118,0x6dacfa311dad5f6a,0xbdb286e56a790e5b,0x5a3f286da8e43683,0xda1bab7da4369f8a,0x28a2a35e92ef961c,0x51599ec77ade69b8,0x25305a5e0fce9cfb,0xd35e041041693820,0x9ac1041041041041,0xdddad1f04105c608,0x20821b058209acd6,0x821b35dac514514,0x51519e8c7f5a2fee,0x3ef28acd0f99020c,0x52041683c04104d,0x6b020820bc0e9641,0x451451452db3fcb7,0x496cafe5bc4b6cc7,0x774ec175d6de8417,0x59eeee9810413418,0x4104360830104d04,0x160820820b3bc104,0x361bb5820b065061,0x4361b0419410410,0xd8a28a28a284d9ce,0x13a426577087e2c8,0x2436712cdf271389,0xf74a4fb85d892db3,0x5c9c4b24fac8ac9f,0x70a4b24b24a8f06c,0xcf649f5915922b20,0x32dfac9389f4b6cc,0x72db2ff0a4fbe93e,0xfa01f245f45b7fca,0xcb715eed95eca7f6,0x564fcbe80cd628ac,0x57eb25d91fe8afd1,0x5faeb158aa315fa2,0xb51b21d8fec7715a,0x8c51580fde456a3a,0x87b1bdf62b17df69,0x7cfa0e7e7d16969d,0xd3b49d758cf11aeb,0xa6b5b3a0820c7618,0xec7648ec31d623bb,0x1d05c724160b0582,0xc45bc613ce420e0d,0xf490696772362499,0x7589ecac8d7165b4,0x6b26de0da7436b3a,0xc5f35b15e34e5b85,0x1451451515f4fac1,0xff407e835ddd3b05,0xd05d761d0bac4fd3,0x20821b061041808,0x20830b8ea7e0c208,0x2e30587e0821b061,0x410dc041b6d1451,0x4514509d21360b84,0xf907f831f65d82c4,0x7256795243789c0b,0x2082c3f06d055041,0x41041b4161be541,0xd2820820836da083,0x68a28a2a29e9c1b0,0x3f07ce0c1ee28aee,0x9d82e82e830bb0ba,0x1bd302082086c184,0x1843753f04180820,0x830826820b8c161b,0x820821b05c043608,0x6c10dca338a826b0,0x6d04514514514268,0x9f09b0bc27c83bf1]:=by decide +kernel
theorem a6:Q 96 [0x774ec175d7,0x57e05d05d9810410,0x4104360821b80820,0xb8c1041041753820,0xba7c180c05d2e28a,0x28a28a13b3b84d29,0xe13747873f155cb5,0x6f09aac26e8773fc,0xe559ca3b01aac50,0x984c261373b84c26,0x3b098edd61314261,0x30984d46e6f098ec,0x50980c276777d84c,0x7613098b4d75184e,0x9ae13bdd35c762a8,0xd26000e4f8100683,0x551980040b500d06,0x8092d40341b2034d,0x4603612d5198a28a,0x28a2a51ea662fe75,0xc75723801c9e008e,0x6708000200d80410,0xa12001d108140a05,0x2849f8e5621c7f0,0x8a21158a06d2262,0x8a472fa92681bc20,0x37472b8140a05153,0x6270032710e3701,0xc9e0010200d10810,0x28a500d10c968,0x34d0603606eda9f8,0xa28a28a28ad26e3b,0xe45788adc5eaaae4,0x755509b8fdc6f6ea,0xaea035455550984d,0xc5fa84f557549f8d,0xd6a8a1357509ebe3,0x5751550184c27a8e,0xde6931586bef6a30,0x98ee977bab384c5d,0x4549c90d90c90a30,0x4921b08ce4323b01,0x2e436119c3641812,0xe23092ed5f0d4510,0x69a8a228a28a28a6,0xb85cda597cde1f66,0x12c00db10000410,0x80a84208e270009c,0xb80a150a854e0f54,0xee5071d00c025854,0x12c0a184100a8058,0xb4104016082c36,0xe1f0a820a555401d,0xd8281058a28a28ad,0xc0e2ba6bafc8ac37,0xe28b0c36af861861,0xdc2e2786186186a,0x7e1b84d8618416e3,0x5b87e10d86c1709,0xacd628a28a28afba,0x697c86df134d70b9,0xa69a6fa6b83cd540,0x668a69a69afbf4d5,0x4d552668a69be84c,0x56e0735514d01bec,0x7e84c56fbbd9a68,0xafbf7d545f6f6fba,0xb3fa92f7da4892dc,0xfcb2c8b46a4cb79d,0x94cc0d32ab46a2b2,0xd8b5db5fd6351ed1,0x69ba45144d467789,0x68b145145145493d,0x2432e790f121b2dd,0x9041881cb4a16581,0x6bb8408072c86352,0x5c828a28a28a5ba,0x4901925c72712595,0xe9bff9b9e937dfd3,0x5ad9bdf8d7342de7,0x4105bbf2371c46d,0x3b65dade1d697821,0xd687b3de41451451,0x4514548fa45cbde5,0xbf093e2cdf653b32,0x6ddf5008ab6fd65,0xa50312d8fc82a73f,0x2f56d4036d28c6b5,0x95145145145487d2,0x496dc9c490192c9f]:=by decide +kernel
theorem a7:Q 112 [0x3aee9d8,0x2ebae86f407f3a0b,0xa0ba247447617447,0xe3baeb4bc3e1e0b0,0x582c16271e731ebe,0x237c61b2186d5f0d,0x86c8642ec21bb5c3,0x42b2192190c90c76,0x10dc100f92490882,0x481d0fbf8ebae313,0xe6e8a28a28a28a29,0xa99fa77f222fc648,0xbc88480782ec423,0xffe03037104dc760,0x8ed39e03582a9cf0,0x1aec8038140a0509,0x971c87abd91f1003,0x774ec174175d0de0,0x416ec33020820c04,0x104105c6082c1841,0x7d782086c370105a,0x4e0c3417bf8a28a2,0x8a284d37e13e426f,0x4f113e30c36af861,0x8610dc2fff861861,0x86a7e1b86d861841,0x6e305be9e10d86ed,0x84d61b1451451457,0xdd34be443f8ba892,0xdd7fba20ba0ba0bb,0x3020820820b8c105,0xc7010417182e37f7,0xbf9c10410550417e,0xf830180bddc51451,0x407c8a284d30e137,0xa3885f1441d50742,0x3a0820a0082e0208,0x6c10410417efa065,0xaa0820880820ee,0xe02086d0311a082f,0xd71451451452da5f,0xcb7c96de7e5b1078,0xa2d0d17e782fc74d,0x86d1065a1befd378,0x17db820bebc10419,0x410586df4e082082,0xf9f05d4e0b041041,0x6db5a3e0820be5c,0x19410d83282f8f14,0x51454dba5dfb7cf6,0xde6fdb1038a2d65f,0x22c1d582f87a73a0,0xf43e9af539f02082,0xbdfc18418410410,0x41041974756f04d0,0x417bb821b0410d83,0x820ba5c1058209a,0xc376b06504d66b04,0x51451451535f4faf,0x6ff79f43ff4efb5e,0xce13dd84debfed2e,0xd7ab9aec3e03b450,0x984fd09bd3fd09fa,0x13f5277977584c50,0x984fd09bd1de7ef3,0x7098ec50980fd09b,0xa3e91d84c774d7a7,0xd68bfbe8b7f7f45f,0x6b7e036d5a8b809d,0x71bc9d0550001a0d,0x6d8cd3aeff410068,0x6da082777850ba83,0xddad06c02d2ac1a,0xebabc27526d8a28a,0x28a280c0696fa556,0x65f0fbe21dd3b01d,0x743701aeba1b0f2f,0xce82ebaf27808324,0x5d75def1d041773,0xbb3e3aec75d82c16,0xb058e8789678657,0xf7e20baf1f05175,0xe2e1bb5e75e1f0e7,0x83ba0a361705c781,0x7186f020c6582082,0x820830104104105,0xdbe0820820b8c514,0x51451451426e7f09,0x993c3cf8bba760ba,0xebbff420baef7774,0xc0820c20c2086c18,0x83082e304104105,0xdae082ec70610436,0x1b96820821b14514,0x514509b9dc27484c,0xc8e1dfc52c5a777a,0x573b9ddbf9659255,0x2a082ed70502b297,0x4a4375fa574aa505,0xd4e0b041c0e974bb,0x4a28a28aa3737a57,0xe95198fd461d7145,0x4b1696767e591ef2,0xad1a9020bb1c1590,0x2f1a8dcb2d290dd7,0xeb1a8160ba7d6043,0x7950437b4b2e974b,0x28cc5145145152af,0x4a8cc6ea3c546eb7]:=by decide +kernel
theorem a8:Q 128 [0x11f78f7c,0x4bd76aeaaeaac33d,0x671b78d7abac5dd5,0xd557e7e2f525eb0b,0x75db5fd77aaee0ae,0x28a28aa4fa4d7fc8,0xc3c5be28a02cc02c,0x164841005800b168,0x541752f41040160e,0x41052e954a155285,0x416bb8281058a28a,0x28ae90180cd6fc8a,0xc5ae28a1511e78ab,0xc4be3bf1d70dc73c,0x2aa38fac6fc12d4a,0x215e046dc02c171a,0x70a2de14a00893a0,0x8210c77e3bb9ddbe,0x8210a76cbb5bd88e,0xa10f04f145145145,0x523a8fcd5fc8c1c5,0x9e28b998d7931a76,0x55d49c4b24d73e23,0xe4b24eacaa1b8cf9,0x2c92cc2fd361bc4c,0xb5cf8cb86e31e4d0,0xc984f936921b2498,0x3b936920b2652630,0xe28a28aa37a7b66a,0x70180fb62c71450a,0x85402c2a95d62fe1,0x5528540540655d50,0x40088ba0820aa290,0x4308f2ca8a28a28a,0x2a8be9b79b457e28,0xa96bac5dd28b7929,0x2ba92b54a21e4a25,0x13aa5758b392b54d,0xe27544caa2be4a25,0xb1e4936936924ea4,0xca4ea28a28aa27a4,0xd3fcaec5fe03018a,0x28542aac33c02c42,0xbd90d8556a150150,0xb0c85a84aca0441,0xd041055f6e904196,0xb3b2995451451451,0x543f49a5f9d456e2,0x8a151157114f1147,0x2b9e104010d8554,0xa016a500b00b05a8,0x77886ba9402d4a01,0x60828200b57c1408,0x2c5145145145749a,0x3f9158a9c51627f1,0x3789782e24f11f88,0xbc43cf72c41e1ff0,0xf79417282e12efaf,0x76bca0b9416d876a,0xbb0fe5837c0fc514,0x51541f49a1f917b8,0xa7c5152d522513aa,0x54940a4a1de0ab68,0x28156820832a8738,0x28140da0820da0da,0x8160caad14514550,0x3d38389aedd6bb14,0xb8a28542a02a0321,0x4002c2a95d61be1,0x552854086b82ada8,0x20a829040194140a,0xa28a28a28a9ffa7d,0xe751478a2aaac33c,0x170c785fabaab2d4,0xbd50582e12f6ab2a,0xaf9f96505ca0b21b,0x53ed96da978a28a2,0xa7de933ff3e31438,0xa2810b70a8857810,0xa784f84102c05402,0xc170970016820802,0xc10d832a9402c105,0x4a102e505a8e0a04,0x1628a28a2b8478ad,0x3ce677e45627f145,0xd9760c21c983fe54,0x983be549c0b20830,0x6f06d05506d05504,0x1041b41833e9417c,0xbe941041041b486d,0x3f06d043643ab783,0x6836ca28a28a9dfa,0x70705fc199bf0627,0x714555582b82e09f,0x4757556554160b8,0x1fdaacaacaad4be0,0x6f2ca0b941643817,0xda28a28a9d7a604f,0xcf8c4de28a892893,0x3b46764a2a930cee,0xd5f0975d75d769ee,0x4a2abb0c80b928a2,0x8e25a2aa26a2fcfc,0x8cee188a2d37461a,0x8a2c514514515969,0xa765f2cb7b388ff1]:=by decide +kernel
theorem a9:Q 144 [0x1243243643242,0xec12486c861a9fc8,0x6420184486c36400,0x8873c0436082c2b2,0x1041608360208a28,0xa28a29b2af36909c,0x4c6df880a8006082,0x341a00129f04206a,0x341a02495d61be11,0xa0d05208d10ed0e9,0x74a28a28a28aacfa,0x7de75c75953c90c8,0x643248ec12430dae,0x43203086e092190c,0x86190894fc864008,0x86bc041101045145,0x14514514da427c8d,0x9f101b6b3bdf8083,0x4eca5d035006835b,0x633013b28f410068,0x6da85daa7a0d805a,0x55835041485c3aff,0x709d49b628a28a03,0x18a2aa9e9559c3c,0x6bf8875125baed53,0xe034075da9b848ba,0xebb29780820c91d8,0xebb287937c4241ee,0x82ec160b0580382c,0x54fc3838d5f17512,0x5bb28f46105d05d7,0x518883083082082e,0x306020c20b8c171c,0x9fe4ce0c20820ca0,0xb0640e082e306020,0x82e31451450180c5,0x1427484cdfe34fc5,0x2c5a5a50f9641a3d,0xe55a35204193f82b,0x4a8178d46e5a55a5,0x21b4fd02f2a43a97,0xa0582fef5a505c79,0x50437a5d2cba5d2c,0xa3314514514554bd,0x2a337ba8c68ea393,0xbb6c977bf05b6d07,0x26f4192d567b0582,0xe571c99e505ca0b9,0x4172dac172b4fc16,0x1b7f382e571cb2d5,0x1c51451451551f4d,0x35cddf25fc42a150,0x245f8208d06aa330,0xa8540642d42341a1,0x66155aac58355452,0x8d10ec5e46e25aa,0x33145145145543d2,0x43e7519f8a28542a,0x1615c1b0aad42a0,0x2a06082340122741,0x415c904308f2ca8,0xa28a28a2a9fe9373,0xf3a8cdc5140122f0,0x15015150792b8095,0x11b042000580104,0x6c00082101483e00,0x4410b69c3a2142a1,0x50a854a7736ff286,0x5e85676022ccc87d,0xcac59064e272265,0x5a49eb541d491f48,0xfe3bb4d9078446ed,0x237145145145537d,0x249b5c9019232714,0x50245e016244e048,0x7c208d1080580582,0x10468841753f00b0,0xb52832071082c10,0x504688416cf828d0,0x4360ba9f8a28a28a,0x28ae9367f22b18f8,0xa2a58b52174ae907,0xe5964954a820c81c,0x159652820b52e948,0x6d3f4a82fdf581c0,0xe974b8dd28a28a28,0xc06a67a5466c751,0x8c5c5142aa818208,0x114f4104151688f,0xfad42ab50aa942b4,0x34821b7796545145,0x145154bf4d75f9d4,0x5de28a01622af836,0x155a8554a150aaa0,0x3216a100b311475a,0x8556a155a8551482,0x1847965451451451,0x54af4dbcda2e7145]:=by decide +kernel
theorem a10:Q 160 [0x92192,0x4760923b0490c864,0x32101b9083643207,0x4453e3ae895b7451,0x4514514514da6baf,0xc8fbf186c23390c3,0x34790c86430c8706,0xe4226ff2186c3219,0x247609b7c86c3712,0xe1a1590c81111479,0xb09b0a28a28a28a2,0x9b4dbc8f9f1004dd,0xc0136f100102001b,0x4200080001b0428,0x4120205028140a29,0x1cac400e430c9242,0xec12476092190c86,0x420372106c8640e8,0x89fc75d11baee8a2,0x8a28a28a29b49d3f,0x91ebe32190e84375,0x3f9089b3c86430c9,0x23b04bfe48643897,0x2112bf90c8111137,0x9b09b0a28a28a28a,0x29b4dbc8f3f18612,0x5cd7e19abc30c30c,0x332f8660f2f78618,0x4964b917c4be19dc,0xedc9f0b73e7628a2,0x8a28aae7a4e8fc8f,0x1f190c8643217437,0x21134f90c90c8619,0x1d8248ec1240e891,0x3c75d10a6e8a28a2,0x8a28a29b49cff91d,0xfe32190c334790c8,0x5d843733f90899bc,0x86432190c90c2ec1,0x2ef923b04903a224,0xf1d75dee2371dd14,0x5145145145355be7,0x37e476f8baeccbdd,0x75d75d86199d75d0,0xdbae86dd84373278,0xebaebaeba0b7663f,0x21f88fbae86dd741,0x6e86c373178eb4dd,0x627c6dbb4d9628a2,0x8a28bdba7b672f01,0x80c75f8c86432190,0xc8642261f2192192,0x4761844934124088,0x88bcd84d85145145,0x14514da6de474f88,0x130797fcbdc0025d,0xf0085b6040803443,0x2e796f80a2887806,0x8864401a216dfc0d,0xb781b14514514556,0xbd2727e473f880c0,0x72190c861a9fc864,0x321c1b90c90c9268,0x216dc9a0920441ee,0x6c26c28a28a28a28,0xa6d271fe417b3771,0x2c174175d0de7437,0xa198104184370104,0x104171820b061061,0xfe082086c10d830c,0x416d7830d065ae2,0x8a28a28a13a42713,0x9cb3c71f8c86432,0x43248ec12432112c,0x790c80c21b124008,0x87bc041101045145,0x14514514da427c8e,0x1f10257e0010200d,0x1081008416028a50,0xd10c80422d10830,0x1b03628a28a28a2b,0xa477c8af115cadc0,0x258003a106c42800,0x82aa0020502c42a,0x1de010502c428020,0xa3432c5145145142,0x7484e2613758ddf1]:=by decide +kernel
theorem a11:Q 176 [0x1b61b60d00,0xb09d4100683404ec,0xc7d041421b683601,0x6a85e0d412a1493c,0x3b53709d49b628a2,0x8a03018a2adbe955,0x9e1c88f8baed09dd,0x75d6dbb0ba1b75e2,0xeebb33aeba6bb086,0xe64ee86ddaa786e6,0x2eebb1d74d75b6ea,0xdd6dbaec91e32ee,0xba1b0ddadd05b4e8,0x3eec2e86c36e86e3,0x97dd0db4dd62f8a2,0x8a28a2f6e82fdb5b,0x3f6cefe43fc5b6db,0xa07b6db68378b86d,0xb6abadb86db61baa,0x7d01c36dbb5b6836,0xd9adb723f8c7b6c3,0x76b0dcffc366b35b,0x15c5145145167ef3,0xefa59ddc86f880a8,0x6081a95068004c,0x3d040d468340492b,0xac5fc2341a0a4214,0xa8876874ba514514,0x51455afd3ef3ae3a,0xcf9c00260f000150,0xa85989e7c818541a,0xa8092d40341b1200,0xd10b302ae12c5145,0x145156af4acf9d71,0xd406001377800542,0xa150b3136f5a8546,0xa1506ea150125a80,0x2240090414514514,0x55a7d2b3e75c7501,0xaaac0e7bf2f781ab,0xaaab357541eb1775,0x755602e83d497ace,0x9e070359c0c51451,0x568f49dbf9217e20,0x30180260e0093d70,0x800279e001040041,0xa12091d028140a0,0x50b3f1cac400c09e,0x3cdde5ee049df841,0xb60012ef4000275e,0x28a2de01a2465a0,0xd0ddf820a28a28a,0x2acdd65e767e484f,0x880c0602aacedc00,0x275f00355000973c,0x92d40341b120,0xd10e81572514514,0x5145593d2b3e75c7,0x5019a68ccd361850,0x66aa69a6c30cb7e5,0x35536135505ab167,0x34360b5619651451,0x4514558fd34be483,0xf8813a7004e7c080,0x12e702084008412,0x72e10480363a0502,0x8144e3c2c5c72b10,0x3921921b2190c76,0x92436430cb7e484,0x4121b0d90d0e88af,0xc7610ddae1a1590b,0xaeb6c1b2b6e8a28a,0x28a29b3873561e75,0xfe482f88341a0290,0xa00d00d34660d50c,0x8520c1a028803554,0xa8240890a28a2,0x8a28a29b4a2f9576,0x6003428800680a20,0x2908001a8000020,0x448514514514514d,0xa457caa0386c3742,0x1bb5c342b2190c86,0x491d826ef2432190,0xc8412e420d90c811,0x11579b09b0a28a28,0xa28a29b4dbc8fdf1]:=by decide +kernel
theorem a12:Q 192 [0x436432432486,0x3b0486c861a9fc36,0x1ae86e1a1590c921,0x90882481d11ff8eb,0xb61712b6e8a28a28,0xa28a29ac07aebf24,0xbfc4054002000d0a,0x8340026fe8006aa0,0xd06aa330125a8068,0x362401a21d04b251,0x451451455ffd3ef3,0xae3ad2fd290c28a0,0x9292190a3594206a,0x290a34211f748a10,0x2a8f60d46a288a28,0xa28a29b49b4b765f,0x24b7c61b0d26125d,0xabe1a1590c864321,0x84925c8452be4324,0x8ec13df9202447be,0x1248849228a28a28,0xa28a6d223e495f88,0x52be006aa00100,0xd41a15d676e0d012,0x5a8068362401a21d,0x22e12c514514515,0x7df490f9d71d694e,0x2a15006081a9506,0x8004d3d0411a0d54,0x66024b506a575a97,0x836a0e92a11a21db,0xbd8d7a5145145145,0x5e7d27cfe7524feb,0x74f91d86092190bb,0xd27e90f21145f90,0xc8648617609e3c90,0x3a23cf1d75e3e237,0xfdd1451451451453,0x576e7c7e492f8bae,0xbb49f75d8ec3457c,0xebaebaec76474411,0xd843a1d8efbaebaf,0xf75d75e2edf775b,0xdf49782c160b058b,0xaf87bf948f247e32,0x190c348790c84513,0xe432432192185d82,0x77f249211211240e,0x88ebc75da3f89477,0xa378a28a28a28a29,0xaba7a33c4c90f8c3,0xd0de186184370cf,0x5e186186199f86e1,0xb59b0c309aea6f25,0x78e7c21b0ddadccf,0x9acd628a28a28ab,0xc75cfd2e2647fc40,0x145f00515e89e203,0x400140a73f041042,0x1471c4783c11bdee,0xa150a8542a5cb9ed,0xf958aa2380a80060,0x81a95068004cdd04,0xd46835519809257,0x58df84683603ef2f,0x40d4a8876c6bd28a,0x28a28a2aefea67af,0xe75c75a1fc36430c,0xd1e490c85d824361,0xaec34f7a1bc342b2,0x190c90c2ec13cf92,0x7446de3aed85c46,0xf3ba28a28a28a28a,0x6ae3cf3fc919f149,0x97665eca8920d33c,0x3751aac81a653299,0x5536d98d7a769ee9,0x955da13a0e81f1d6,0x5941c55b28b14514,0x51455c3d3033cb80,0xc0645fc53aeccbd2,0x75d0dad9d7417608,0xe88ec21d8d3ba087,0x5d78bbb24160b058,0x2c5bfc3c7c01915f,0x134d199a6c3086cd,0x54d34d861993ca6a,0xa6c26aa0b5633e68,0x6c16ac32ca28a28a,0x28ab77a697c913f1]:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=l0 B p10u2d1 p10u2d2 208 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d1 i n:=d4 Cp10u2d2.safe ok
theorem a0:Q 0 [0x1,0x8ce1587855fe157,0x78618618ef855be1,0x846708ce66eff08c,0xc269385e70bce179,0xc2f379b6d41e14ef,0x35f70bce18477331,0xda23c3339984e12f,0x7998a28a28a28a2b,0x8bd22afc84fe2ace,0xabeaaef354f79aa3,0xa9fa9ba97a93bcde,0x6a3ea2ea1ef379bc,0xda1d35d27d0fde67,0xce72e6aef32ef297,0x14514514521fa453,0xf9097c5555b5d555,0xb6dbf55d5b5d519e,0xaaaaafadb507158c,0xef7aaaa357515ea9,0x35467aa1babe8af5,0x49b6d3ff56dfbeeb,0x4bf5a5c514514514,0x85e981f89badd611,0xf89a33346669a333,0x4d861419aa9a68cc,0xd19c2f33466aa7b9,0xa3334d8614ef158c,0xef6a9b0c2a8ed542,0xf36663b09c22b158,0xa28a28a28a2907d2,0xe7fc843e2db05b83,0xb6d39c16331db6d0,0x69be8305aac163b1,0x98ec663b1d8ae669,0xae2b1d84c7733798,0xeda1c56d0e99e98e,0x3b198ac762b49a4c,0x5692e3b999eb8ec2,0x733158ada1c51451,0x406031451ffa5cfc,0x51c1ff15554bf552,0x6aa5b8ed2bd29d5d,0x55d526a8cd549aa9,0x31d8ed27f5575575,0x49aa3349b938ee11,0xd549eb4b15a4baa3,0x3499e78af51dea93,0x1dbcd465cea3d526,0xa3bda4dc9c514514,0x5147de913fe5ebc1,0xdc51523d21d1fd1d,0xd1bd19d17d15dbbf,0xc689f08e88e87e86,0xe85fe349f8d2684e,0x78e71fe3337f1a0f,0x96f96b947f8d05d0,0x3c5145147be9137e,0x41bc19c515adc368,0xf3370f999fffaef,0xe1bf526d6e7ee7de,0x6b25ccfd999f3fb3,0x3f5273379bbf9eff,0xb3399ccfd999ebfa,0x93998ccf3cf1e673,0x337f7984e67e967f,0xbea4fd3bf1451451,0x451e71df8cfe633c,0xedc15f16d82dc1db,0x6db6d9d782c66833,0xa739f4182d560b1d,0x8ec76331d8cc5733,0x397158ec263b1d8c,0xc76d0e831d8ac762,0xb38f1d8ace1c7633,0x999bfbcc2733158a,0xda1c514514515cfc,0xddc75e973f12f04f,0xc5554dbd554266ce,0x6bf6eaaea935466a,0xaa13099abea13d55,0xd526a8cd26e4e135,0x7509ebe357549aa3,0x30984c76f349a8c2,0x7aa4c277b49b938a,0x28a28a28e7d4c49f,0x97afc5ebcd3e184d,0x1e186119c36b8616,0xcf84cfe186184670,0xbce185e6db84d861,0x19bcdc9e119c308e,0xe663b3378666f377,0xf32f846733998ede,0x6936cf6cf1451451,0x45717327717a447f,0x9047d9c5fca63e2b,0xdd98b987fb2983cb,0xe97fca33158afd2f,0x72eff457e8afda58,0xac66a315fa2b5197,0x396f96b8afd498ad,0xa1fd2cf15a8db3fd,0x4996395ffb4ba58a,0x28a28a28e3d221e2,0xe05f895b957a0e5,0x79f15a0e6654f3b7,0x4f9467e94fcb0394,0x562bf66652febcc5,0x633f457e8ad462b5,0x1bce2be65c5633f4,0x56d0ea328f15ccca,0x1c5633f456d0e136,0xcff6974b14514514,0x51bfa607c9fe07f9,0x2701f27726f2677,0x1725f717a495c93c,0x91c8fc8dc8bc89c0,0x6fb15c5dc5dc5e97,0x17a487e921720f75,0xf71775f75903badc,0x5c5717a5c5dfddcf,0xc7fc7dc7bdc5dd7c,0x5717018f38ef8ebd,0x239f53717a471c6f,0xc6dc51af1a775f14,0x67c65e77e9631ee7,0xe30e2fe2ef19e2df,0x4be459c57defc074,0xb15cfdcfe07c55c5,0x3e07e26e7fcbdfb9,0xfbdfbadcfc581f73,0xf81fe5cfc51c4fc4,0xddcfdefc573f01c6,0x7f2e7e25e24e23ef,0x7e22f4ae2887883c,0xff2f7e287f87b87,0x787386fbaf86b867,0x86385f85b857e293,0xd9bd780c29c575f7,0x5f7bf09f09708f08,0x77afc5d7dfddebdd,0x6ebe2bdfbafbd783,0xfbd783b837833baf,0xe2f5e2baf80c17c0,0x60ae09ef5f8823ec,0xc0fc0ddd7c502fc4,0x9c07c05c03c01c5]:=by decide +kernel
theorem a1:R 16 10 (p [0x68cc6669b0c283,0x35534d361855fd53,0x4d34d199a3385e70,0xb3faadae68ccda59,0xafb84d55b6aa479a,0xd6edb5618bf418a2,0x8a28a28a293bd33b,0xfc877e268ccd19c2,0xf38561e5bd9a3355,0x9dcd199a33199a6c,0x30a0cd5575cd3466,0x68ce174f855dd56d,0x734666dccd19c26a,0xa0b5521cd0d82d58,0x6594514514514514,0x9be9a5f21cf88cc6,0x6cdecceaaef3e336,0x5f198cc66e9ec3ec,0x2e335df5cf59774f,0x19b6bb83a5fa3f8c,0xd01dc1cdbcd1cc7d,0xe7c51451451499e9,0x18fe437f1346668c,0xe1799a3341bbf9a3,0x35595cd199a68ccd,0x198ce185066aa69a,0x6c30aa7aa69a6c26,0xaadb552dcd70f6da,0xb0eed0628a28a28a,0x28a4bf48c3f21af8,0xc30ba7c30c2f379f,0xe159c30c30c2f38,0x5e708cde6e4edb84,0xd86186179c2331da,0xc768ef0ccd06138,0x4769341b439a9385,0xf662f33145145145,0x717a4060317fe433,0xf184670b27ac3aab,0xc2338466c8ec7eef,0xec6f08cd8bd89e1b,0x5c30b0fc2f386179,0xbcd83e15c75bf861,0x8618551db709b0c3,0xb6d37d2bd1be13f,0xf3a739f36784c3ca,0x9c51451451451495,0xc93c5df90c7c5068,0x361741a0f86c1e83,0x19ba7c0cd64b41fb,0x1dea7fea0fd6d741,0x8cddfd81fd41f0d0,0x7ea0fd49a0d7fd29,0xd19d07ebbfa0fd49,0xc63afbbbfaf79afb,0x67fbe94ffa5ffeb4,0xb8a28a28a2923d31,0x9e2de030185fe268,0xccd199a3334670bc,0xcd19aabce68ccd34,0x6669b0c28319ba7a,0xa69a6c30a9baa69a,0x6c30aa0b5517cd0d,0x82ed865945145145,0x145148fe9a5f216f,0x8aaaaefaebae7aaa,0xacd71d6fe06aaab1,0xedaeaaab356f52fd,0x55d55d696a8cd6dd,0x6bd66aeaabd515d5,0xd526a8ccfbd57a99,0xfea935a759f30781,0xaccbfe077b145145,0x145237a459f90afc,0x40603346668ccd69,0xf19b939a3385e70d,0xae5bd9a3334d5973,0x4d861359aaac7b6b,0x9a6c30a93aa69a6c,0x26aa0b55bbcd3582,0xd586594514514514,0x5148be915fe527b3])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp10u2d1
namespace Cp10u2d0
def R:=l0 B p10u2d0 p10u2d1 26 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u2d0 i n:=d4 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x678c717e91c5b8af,0x14e27c4b88f10e91,0xd23bff0fe1dc3786,0x770e91dffa4793e1,0x7c2b84f48e11c1f8,0x3705e09c0f8a28a2,0x8a2817a407f201f1])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬c2 full b4 (b7.s1 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[1,5]⟩,⟨.or,[2,6]⟩,⟨.or,[2,4]⟩,⟨.not,[0]⟩,⟨.and,[0,3]⟩,⟨.not,[7]⟩,⟨.and,[1,9]⟩,⟨.or,[8,10]⟩,⟨.or,[11,12]⟩,⟨.and,[5,10]⟩,⟨.or,[5,13]⟩,⟨.and,[14,16]⟩,⟨.or,[15,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(17242012787963546176 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127599__k13
open PEqualNP.Outside.V_meta_127599__k13 in
theorem PEqualNP.Outside.V_meta_127599__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
