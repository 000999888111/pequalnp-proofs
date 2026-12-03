import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128103__k14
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
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cb {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2
   simp [e,b6]
 · intro e
   apply nc.1
   simp [e,b6]
private theorem gl (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem cp {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb
 intro nc h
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
private theorem gk {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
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
    rename_i a
    have nna:=cb useful
    have ma:=r.old nna
    have az:a≠b6 d a:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    let R:=(S.erase (b6 d a)).erase a
    refine ⟨s+1,insert a R,le_rfl,?_,?_,?_⟩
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
    rename_i a b
    have va:=ra.valid all
    have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases cp cmp va vb useful hs with eq | eq
     · have na:c6 d a:=eq▸useful
       exact old (eq.symm▸ra.old na)
     · have nb:c6 d b:=eq▸useful
       exact old (eq.symm▸rb.old nb)
    push Not at clean
    have ma:=ra.old ⟨clean.1,clean.2.1⟩
    have mb:=rb.old ⟨clean.2.2.1,clean.2.2.2.1⟩
    let r:=b5 d cmp a b
    have an:a≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    have bn:b≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp mb)
    let R:=((S.erase r).erase a).erase b
    refine ⟨s+1,insert a (insert b R),le_rfl,?_,?_,?_⟩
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
      rw [restoreB,gk active an,Finset.insert_erase active]
      exact run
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
  apply ih
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have h:=agree a (Finset.mem_insert_self _ _)
    simp only [b6,Nat.testBit_xor,Nat.testBit_and,pd,h]
  · apply agree
    cases keep
    · exact Finset.mem_insert_of_mem hz
    · exact hz
 | binary a b conj ka kb ab an bn fresh good c9 ih =>
  apply ih
  intro z hz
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
private theorem h5 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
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
def l4 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d3 d l g]) w
theorem w8 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l4 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply
  let out:=d3 d w g
  have step:f5 d raw (p+1) (out :: bank) := .step prev (cn d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept
  refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
private theorem p4 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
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
theorem bw (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l4 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l4 d gs (w++[d3 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dt _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem y8 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q4:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q4 i) (b4:∀ i,C.eval (q4 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w8 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l4 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i < k
  · have step:=bw d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l4 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p4]
    rw [bits] at output
    exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l4 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies
       dsimp [root]
       rw [List.getD_eq_getElem _ _ rvalid]
       exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l4 d C.gates raw).length
  · apply supplies
    dsimp [root]
    rw [List.getD_eq_getElem _ _ rvalid]
    exact List.getElem_mem _
  · have zero:root=0:=List.getD_eq_default _ _ (by omega)
    exact (nontrivial.1 (target_eq.symm.trans zero)).elim
 have active:∀ x∈({out}:Finset Nat),x∈bank:=by
  intro x hx
  rw [Finset.mem_singleton.mp hx,← target_eq]
  exact root_member
 have nc:∀ x∈({out}:Finset Nat),c6 d x:=by
  intro x hx
  exact (Finset.mem_singleton.mp hx).symm▸nontrivial
 obtain ⟨p,S,cost,atRoot,run⟩:=arrived.reduce rawValid active nc Run.done
 exact ⟨p,S,by simpa [Circuit.size] using cost,atRoot,run⟩
end b0
namespace g7.f6
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j4 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def l8 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
private theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:l8 R S k) (a:Nat):l8 R (insert a S) (k+1):=by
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
private theorem l9 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:l8 Q B k):l8 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ
 apply sep
 apply run.agree r q (dr.trans dq.symm)
 intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
private def bop (c a b:Bool):=if c then a&&b else a||b
private theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem d8 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem j3 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
private def t3 (a:Nat) (tail:Finset Nat):=insert a tail
private def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
private def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
private def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
private theorem h7 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j3,or_assoc]
private theorem j6 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j3]
private theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j4 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j4 d out S i j):j4 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge
 obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def l2 (d a i:Nat):=if i=a then b6 d a else i
private theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l2 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h
 refine ⟨dr,q,dq,sep,?_⟩
 intro z hz ne
 rcases j6.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l2,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [d8 dr,d8 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e
   subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l2,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _)
   intro h
   have v:=gone h.symm
   simp [kept] at v
private theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:l8 (j4 d out (x3 d a keep tail)) (x3 d a keep tail) k):l8 (j4 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq
  subst i
  rcases j3.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j3.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply l9 (l2 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l2,hit,x3]
   · have it:i∈tail:=(j3.mp hi).resolve_right (fun h=>hit h.2)
     exact j6.mpr (by simp [l2,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l2 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l2,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l2,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l2,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l2,d8 sp.1,d8 sq.1] using diff
     · simpa [l2,hit] using diff
private def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
private def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
private theorem k7 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j3,or_assoc]
private theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h
 have others:∀ z∈q2 d a b c ka kb tail,z≠h6 d a b c i →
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
    intro eq
    subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h6,inside])
  · subst z
    apply same b (by simp [g9])
    intro bi
    have drop:=goneB bi.symm
    simp [keep] at drop
  · subst z
    apply same a (by simp [g9])
    intro ai
    have drop:=goneA ai.symm
    simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
 have change:=jx c9 dr dq different others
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
private theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:l8 (j4 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):l8 (j4 d out (g9 a b tail)) (r6 a b ka kb tail) k:=by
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
 apply l9 (h6 d a b c) _ _ pal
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
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
       have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h6,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1
     have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1
     simpa [ep,eq] using neq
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
  obtain ⟨s,run⟩:=ih
  exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih
  exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
private theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j4 d out S i i :=
 fun _ h=>h.1 rfl
theorem l1.color {d out b S} (h:l1 d out b S):∃ k,l8 (j4 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e
  have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
  exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih
  have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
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
  obtain ⟨k,pal,lb⟩:=ih
  obtain ⟨s,run⟩:=c9.oldRun
  have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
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
 ext x
 simp only [List.mem_toFinset]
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
private theorem d4 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h
  have hab:a < b:=y2 h.1
  intro x hx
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
   have hlt:=d4 h
   simp only [b2,Bool.and_eq_true] at h
   exact List.nodup_cons.mpr ⟨fun mem=>Nat.lt_irrefl a (hlt a mem),ih h.2⟩
theorem f2 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
 cases l with
 | nil=>rfl
 | cons b rest=>simp only [b2,Bool.and_eq_true] at h; exact h.2
theorem d7 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
 cases l with
 | nil=>rfl
 | cons b rest =>
  have hab:a < b:=hlt b (List.mem_cons_self ..)
  have hblt:Nat.blt a b=true:=Nat.ble_eq_true_of_le hab
  simp [b2,hblt,hl]
def c8:List Nat->Nat->List Nat
 | [],_=>[]
 | w :: ws,m=>match Nat.beq m 0 with | true=>[] | false=>match Nat.beq (Nat.land m 1) 1 with | true=>w :: c8 ws (Nat.shiftRight m 1) | false=>c8 ws (Nat.shiftRight m 1)
theorem g8 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
 induction ws generalizing m with
 | nil=>intro x hx; cases hx
 | cons w ws ih =>
  intro x hx
  simp only [c8] at hx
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
def b4:Nat:=1535797226422026080
def h4:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q4 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
private theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one]
 simp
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
def f3 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f3 w t
private theorem cm {w x:Nat} (l:List Nat):x∈f3 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f3]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f3,le]
  · simp [f3,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f3 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w7 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cm,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
private theorem hy {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x
 rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
private theorem hn {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x
 rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
private theorem hg (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
private theorem fl (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d5 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
private theorem fw {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d5 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d5,h,nc.1,nc.2]
def g0:=[false,true]
def m0 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m0 w t
theorem cc (w:Nat) (l:List Nat):m0 w l=f3 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m0,f3]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb
   simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m2 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m2 a b ka kb vs
  | false=>m2 a b ka kb vs
theorem cj (a b:Nat) (ka kb:Bool) (l:List Nat):m2 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m2,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gh (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m0 w (m2 a b ka kb l)
theorem dc (l:List Nat) (w a b:Nat) (ka kb:Bool):gh l w a b ka kb=c9 l w a b ka kb:=by
 simp [gh,c9,cc,cj]
def n9 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>n9 z vs
theorem ch (z:Nat) (l:List Nat):n9 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl
  simp only [n9,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l0 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !n9 z l
theorem m3 (d:Nat) (l:List Nat) (z:Nat):l0 d l z=d5 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl
 have hd:(z != d) = !Nat.beq z d:=rfl
 simp only [l0,d5,h0,hd,ch]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem bt {z x:Nat} {l:List Nat} (h:x∈f3 z l):x=z\/x∈l:=by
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
theorem r4 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f3 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f3]
  split
  · rename_i hle
    have hne:z≠a:=fun e=>hni (e▸List.mem_cons_self ..)
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne
    apply d7 _ hl
    intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d4 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply d7 _ (ih (f2 hl) ht_ni)
    intro x hx
    cases bt hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem x9 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply d7 _ (ih (f2 hl))
    intro x hx
    exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f2 hl)
theorem z8 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r4 (x9 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m5 {d z:Nat} {l:List Nat} (h:d5 d l z=true):z∉l:=by
 simp only [d5,Bool.and_eq_true,Bool.not_eq_true'] at h
 intro hm
 have hc:l.contains z=true:=List.contains_iff_mem.mpr hm
 rw [hc] at h
 cases h.2
private theorem bd (b:Bool):b∈g0:=by cases b <;> decide
def p1 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d5 d l z then g0.map (fun k=>c9 l z a a k k) else []
def k9 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d5 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
private theorem jy {d l a} (ha:a∈l) (k:Bool) (pass:d5 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p1 d l:=by
 apply List.mem_flatMap.mpr
 refine ⟨a,ha,?_⟩
 simp only [pass,if_true]
 exact List.mem_map.mpr ⟨k,bd k,rfl⟩
private theorem fv {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d5 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈k9 d l:=by
 apply List.mem_flatMap.mpr
 refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
 simp only [lt,if_true]
 apply List.mem_flatMap.mpr
 refine ⟨op,bd op,?_⟩
 simp only [pass,if_true]
 exact List.mem_flatMap.mpr ⟨ka,bd ka,List.mem_map.mpr ⟨kb,bd kb,rfl⟩⟩
private theorem kg {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d5 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈k9 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fv (d:=d) hb ha lt op kb ka (by simpa only [fl d a b] using pass)
   rwa [fl d a b,hg] at h
 · exact fv ha hb lt op ka kb pass
theorem jc {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:h9 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p1 d l,h9 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈k9 d l,h9 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh)
  exact Or.inr (Or.inl ⟨_,rfl,_,jy ha k pass,(hy repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh)
  exact Or.inr (Or.inr ⟨_,rfl,_,kg ha hb ne op ka kb pass,(hn repr ne na nb).symm▸run⟩)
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
    rw [← List.mem_toFinset,term.2.2] at hx
    exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
   exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
 · right
   have nz:s.inv≠0:=by omega
   let z:State:=⟨t,s.bin,s.inv-1⟩
   refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change u'<=s.inv-1
     omega
 · right
   have nz:s.bin≠0:=by omega
   let z:State:=⟨t,s.bin-1,s.inv⟩
   refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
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
private theorem gf {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fj {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w1 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w1 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev
 refine ⟨h,rng,?_⟩
 intro r q dr dq sub
 apply prior r q dr dq
 intro w hw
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
   have hr:=rng r
   simp only [f,pow_succ]; split <;> omega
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
     obtain ⟨le,stable⟩:=prior r q dr dq c9
     simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r
     simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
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
  obtain ⟨dr,sub,tail⟩:=chain
  have sum:=ih tail
  obtain ⟨le,eq⟩:=stable r q dr (w5 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d2,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
    omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d2,zero,Bool.false_eq_true,if_false,zero_add]
    omega
end b7
namespace b7
def y9 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x2 (w r:Nat):y9 w r=w.testBit r:=by
 simp [y9,Nat.testBit]; rfl
def j0 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match y9 out r && !y9 out q with | true=>1 | false=>0) (j0 out q rest)
theorem s5 (out r:Nat) (xs:List Nat):j0 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j0,d2,x2,ih]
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
private theorem fz {ws:List Nat} {r q:Nat} (ok:t9 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [t9,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  intro w hw hr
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
 intro w hw hr
 exact fz ok w (List.mem_toFinset.mp hw) hr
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
  simp only [v4,Bool.and_eq_true_iff] at ok
  exact ⟨ok.1.1,dk ok.1.2,ih ok.2⟩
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
private theorem ck {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no
 apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r0 {scope w:Nat} (ok:p0 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨r,hr⟩:=ck (bne_iff_ne.mp yes)
 rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no
  apply (bne_iff_ne.mp ne)
  apply Nat.eq_of_testBit_eq
  intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k0 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p0 shared a.1||p0 shared b.1
end b7
namespace b7
def m1 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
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
  simp only [tile,Nat.add_mul,Nat.mul_assoc]
  rw [ih]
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
private theorem s1 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
private theorem dz (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fn (w:Nat):cg w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq
 intro j
 let q:=j/66
 let p:=j % 66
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
 rw [cols,fn,dg]
 congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def b9:Nat:=rows b4&&&cols (full^^^b4)
theorem z4:b9=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m1 mono (rows w) (cols w)|||bad mono ws
def kc (mono:Bool) (ws:List Nat):Bool:=(b9&&&bad mono ws) != b9
private theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dj,n7 66 (fun _=>clip w) (by intro;exact lt_trans (s1 _) (by decide)) 64 q p hp]
 simp [hq]
private theorem km (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gm,n7 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),dz _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kc mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(b9&&&bad mono ws).testBit j≠b9.testBit j:=by
  by_contra! no
  exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:b9.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:b9.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66
 let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1
 rw [←eq,z4,Nat.testBit_and,Bool.and_eq_true_iff] at hit
 have raw:=hit.1
 rw [dj,n7 66 _ (by intro; exact lt_trans (s1 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s1 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2
 rw [km _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [dz _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw
 have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m1 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dl:=clear h.2 hw
 rw [←eq] at dl
 cases mono <;> simp only [m1,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,km _ _ _ hq hp,dz _ _ hp] at dl ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem gx {s:State} (ok:kc (s.inv==0) s.words=true):¬ c2 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u
   obtain ⟨rank,bound,stable⟩:=t5 run
   have le:fx s.words.toFinset p q:=by
    intro w hw wp
    have f:=agree w (List.mem_toFinset.mp hw)
    simpa [h,wp] using f
   have eq:rank p=rank q:=by have bp:=bound p; have bq:=bound q; simp at bp bq; omega
   have cq:=(stable p q dp dq le).2 eq op
   simp_all
 · obtain ⟨_,path⟩:=run.binRun.oldRun
   have eo:=path.agree p q (dp.trans dq.symm) (by
    intro w hw
    have f:=agree w (List.mem_toFinset.mp hw)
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
def d6 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d6 i ps else p.2|||d6 i ps
def d9 (ds:List (Nat×Nat)) (i:Nat) :=
 p8 66 6 (c5^^^(c5&&&d6 i ds))&&&full
private theorem jf {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d6 i ds).testBit p=true:=by
 induction ds with
 | nil=>cases mem
 | cons cur tail ih =>
  cases List.mem_cons.mp mem with
  | inl eq =>
   subst eq
   have hne:(w==i)=false:=beq_false_of_ne ne
   simp [d6,hne,Nat.testBit_or,h]
  | inr later =>
   simp only [d6]
   split
   · exact ih later
   · simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem q3 {w r:Nat} {ws:List Nat} (hit:(d9 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [d9,Nat.testBit_and,Bool.and_eq_true_iff] at hit
 obtain ⟨q,hq,yes⟩:=y1 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2
 change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dj,n7 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gm,n7 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d6 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d6 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1
 simp only [br,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair
 refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y7]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jf inside ne d
   rw [good.2] at falseBit
   contradiction
theorem p5 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k0 (i,d9 (c7 ws) i) (j,d9 (c7 ws) j)=true):j4 full b4 ws.toFinset i j:=by
 let shared:=d9 (c7 ws) i&&&d9 (c7 ws) j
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
 | w :: ws=>(w,d9 ds w) :: h3 ds ws
def q7 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k0 a b&&q7 a bs
def q1:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q7 a rest&&q1 rest
private theorem t8 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:q7 a bs=true):∀ b∈bs,k0 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [q7,Bool.and_eq_true] at h
  intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
private theorem w6 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,d9 ds w)∈h3 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
private theorem cy {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q1 (h3 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k0 (i,d9 ds i) (j,d9 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h3,q1,Bool.and_eq_true] at hp
  have hlt:=d4 hord
  intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact t8 hp.1 _ (w6 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f2 hord) hp.2 i mi j mj hij
def l5 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q1 (h3 (c7 ws) vs)
theorem s7 {s:State} {mask:Nat} (pass:l5 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l5,Bool.and_eq_true] at pass
 obtain ⟨⟨ndb,highb⟩,hp⟩:=pass
 let vs:=c8 s.words mask
 have nd:=d0 ndb
 have nvb:b2 vs=true:=g3 ndb
 have nv:=d0 nvb
 have high:s.bin+2 < s.words.length+vs.length:=y2 highb
 have included:∀ i∈vs,i∈s.words:=g8
 have covered:=cy nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (covered i hi j hj lt)
  exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal
  apply Subtype.ext
  have eq:=congrArg Fin.val equal
  change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have n8:=Fintype.card_le_of_injective _ injection
 simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8
 rw [List.toFinset_card_of_nodup nd] at fit
 omega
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
def q8 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
private theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q8 R P S k) (a:Nat):q8 R P (insert a S) (k+1):=by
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
private theorem l9 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q8 Q V B k):q8 R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ
 apply sep
 apply run.agree r q (dr.trans dq.symm)
 intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
private def bop (c a b:Bool):=if c then a&&b else a||b
private theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem d8 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem j3 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
private def t3 (a:Nat) (tail:Finset Nat):=insert a tail
private def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
private def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
private def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
private theorem h7 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j3,or_assoc]
private theorem j6 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j3]
private theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j4 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j4 d out S i j):j4 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge
 obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def l2 (d a i:Nat):=if i=a then b6 d a else i
private theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l2 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h
 refine ⟨dr,q,dq,sep,?_⟩
 intro z hz ne
 rcases j6.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l2,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [d8 dr,d8 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e
   subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l2,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _)
   intro h
   have v:=gone h.symm
   simp [kept] at v
private theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:q8 (j4 d out (x3 d a keep tail)) (y4 d out (x3 d a keep tail)) (x3 d a keep tail) k):q8 (j4 d out (t3 a tail)) (y4 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq
  subst i
  rcases j3.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j3.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply l9 (l2 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l2,hit,x3]
   · have it:i∈tail:=(j3.mp hi).resolve_right (fun h=>hit h.2)
     exact j6.mpr (by simp [l2,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l2 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l2,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l2,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l2,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l2,d8 sp.1,d8 sq.1] using diff
     · simpa [l2,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark
   refine ⟨r,q,n3 an (gone i hi) sp,n3 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l2,d8 sp.1,d8 sq.1] using diff
   · simpa [l2,hit] using diff
private def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
private def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
private theorem k7 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j3,or_assoc]
private theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h
 have others:∀ z∈q2 d a b c ka kb tail,z≠h6 d a b c i →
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
    intro eq
    subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h6,inside])
  · subst z
    apply same b (by simp [g9])
    intro bi
    have drop:=goneB bi.symm
    simp [keep] at drop
  · subst z
    apply same a (by simp [g9])
    intro ai
    have drop:=goneA ai.symm
    simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
 have change:=jx c9 dr dq different others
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
private theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:q8 (j4 d out (q2 d a b c ka kb tail)) (y4 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):q8 (j4 d out (g9 a b tail)) (y4 d out (g9 a b tail)) (r6 a b ka kb tail) k:=by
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
 apply l9 (h6 d a b c) _ _ _ pal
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
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
       have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h6,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1
     have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1
     simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark
   have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp
   have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j4 d out S i i :=
 fun _ h=>h.1 rfl
theorem dl {d out b S} (h:l1 d out b S):∃ k,q8 (j4 d out S) (y4 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi
    obtain ⟨r,q,_,_,same,different⟩:=mark
    exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih
  have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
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
  obtain ⟨k,pal,lb⟩:=ih
  obtain ⟨s,run⟩:=c9.oldRun
  have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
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
theorem l1.markedColor {d out b S} (run:l1 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j4 d out S i j->c i≠c j)/\(∀ i∈S,y4 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z3.dl run
 exact ⟨m,c,fit,apart,pos,cost⟩
end g7.f6
namespace b7.c4
open c3 g7.f6
def j1 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
private theorem y5 {m i:Nat} {pos:Bool} (high:(j1 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j1,Nat.testBit_and,Nat.testBit_xor]
def p9 (w m:Nat) :=
 p0 (j1 m true) w||p0 (j1 m false) w
theorem z9 {ws:List Nat} {w:Nat} (hit:p9 w (d9 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p0 (j1 (d9 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r0 pass
  have a:=y5 hr
  have b:=y5 hq
  exact ⟨r,q,q3 a.1,q3 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>p9 a.1 a.2&&q7 a rest&&g4 rest
private theorem t2 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h3 ds vs)=true):(∀ i∈vs,p9 i (d9 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k0 (i,d9 ds i) (j,d9 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h3,g4,Bool.and_eq_true] at hp
  have hlt:=d4 hord
  have hsub:=ih (f2 hord) hp.2
  refine ⟨?_,?_⟩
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
theorem t0 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j4 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass
 obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass
 let vs:=c8 s.words mask
 have notEmpty:=v0 neB
 have nd:=d0 ndb
 have nvb:b2 vs=true:=g3 ndb
 have nv:=d0 nvb
 have high:s.bin+1 < s.words.length+vs.length:=y2 highb
 have included:∀ i∈vs,i∈s.words:=g8
 obtain ⟨hboth,hcov⟩:=t2 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (z9 (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (hcov i hi j hj lt)
  exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property
  have p:=used _ h
  have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal
  apply Subtype.ext
  have eq:=congrArg Fin.val equal
  change c v.val - 1=c w.val - 1 at eq
  have hv:=List.mem_toFinset.mp v.property
  have hw:=List.mem_toFinset.mp w.property
  have pv:=used _ hv
  have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have n8:=Fintype.card_le_of_injective _ injection
 simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8
 rw [List.toFinset_card_of_nodup nd] at fit
 obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty
 have positive:=small w (List.mem_toFinset.mpr (included _ hw))
 omega
theorem n0 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬c2 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor
 exact t0 fit small apart pos total pass
def jv (w:Nat):Nat:=Nat.mul w3 (Nat.land w full)
def jw (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q6 (Nat.land w full)) w3) full
theorem kh (w:Nat):jv w=rows w:=rfl
theorem kl (w:Nat):jw w=cols w:=rfl
def r9 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
private theorem bf (scope w:Nat):r9 scope w=p0 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl
 have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl
 simp only [r9,p0]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r1 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 r9 shared a.1||r9 shared b.1
private theorem bh (a b:Nat×Nat):r1 a b=k0 a b:=by
 simp only [r1,k0,bf]; rfl
def p3 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
private theorem x5 (m:Nat) (pos:Bool):p3 m pos=j1 m pos:=by
 cases pos <;> rfl
def v5 (w m:Nat):Bool :=
 r9 (p3 m true) w||r9 (p3 m false) w
private theorem cw (w m:Nat):v5 w m=p9 w m:=by
 simp only [v5,p9,bf,x5]
def r8 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r1 a b&&r8 a bs
private theorem z2 (a:Nat×Nat) (bs:List (Nat×Nat)):r8 a bs=q7 a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [r8,q7,bh,ih]
def s3:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r8 a rest&&s3 rest
private theorem ff (xs:List (Nat×Nat)):s3 xs=q1 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s3,q1,z2,ih]
def j9:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v5 a.1 a.2&&r8 a rest&&j9 rest
private theorem w0 (xs:List (Nat×Nat)):j9 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [j9,g4,cw,z2,ih]
def v2 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66)
 let b:=Nat.lor a (Nat.shiftRight a 132)
 let c:=Nat.lor b (Nat.shiftRight b 264)
 let d:=Nat.lor c (Nat.shiftRight c 528)
 let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
private theorem cv (x:Nat):v2 x=p8 66 6 x:=rfl
private theorem bz (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
private theorem p6 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
private theorem t6 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p6,bz a b,p6]
def m6:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m6 ps
private theorem m4 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d6 i ds=m6 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..))
  simp only [d6,m6,hne,Bool.false_eq_true,ite_false]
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
private theorem dh (w:Nat) {ps:List (Nat×Nat)} (h:g6 ps):g6 (bg w ps):=by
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
    let d:=Nat.xor (rows w) (cols w)
    let r:=b8 ((pw,pd) :: ps) ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
  | [] =>
   let d:=Nat.xor (rows w) (cols w)
   let r:=b8 [] ws (Nat.shiftRight m 1)
   match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
private theorem s6 {pds:List (Nat×Nat)} (hp:g6 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g6 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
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
private theorem bv (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
private theorem m7 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m6 r.2=m6 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d6 i r.2=d6 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m6,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m
  obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd
  obtain ⟨pds',hp',hstep⟩:=s6 hp w ws m
  obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1)
  let r':=b8 pds' ws (Nat.shiftRight m 1)
  let d:=rows w^^^cols w
  rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m6 r.2=m6 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d6 i r.2=d6 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m6,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t6,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i
      simp only [d6,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y7] at hp'
       obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp'
       exact hw_ni (hpw▸hu)
      rw [m4 hni_r,m4 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne
      simp only [d6,hbf,Bool.false_eq_true,ite_false]
      rw [t6,ih_ex i mi]
  | false =>
   simp only [c7,m6]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0
     subst h0
     exact (bv ws).symm
    | false=>simp only [hbit]
   rw [hmw]
   refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m6 r'.2=d|||m6 (c7 ws)
     rw [bz r'.1 d,p6,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne
     simp only [d6,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d6 i r'.2=d|||d6 i (c7 ws)
     rw [bz r'.1 d,p6,ih_ex i mi]
def k5 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k5 pt (Nat.lor out d) rest
  let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v2 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem t4 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d6 p.1 ins=d6 p.1 ds),(k5 c5 out ins).1=m6 ins/\(k5 c5 out ins).2=h3 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h
  obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d6 q.1 rest=d6 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne
   have h1:=h q (List.mem_cons_of_mem _ hq)
   simp only [d6,hbf,Bool.false_eq_true,ite_false] at h1
   rw [p6,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m6 rest=d6 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..)
   simp only [d6,beq_self_eq_true,ite_true] at h0
   rw [← m4 hni_r,h0]
  simp only [k5,m6,h3,List.map_cons]
  change (d|||(k5 c5 (out|||d) rest).1=d|||m6 rest) /\
   ((w,v2 (c5^^^(c5&&&(out|||(k5 c5 (out|||d) rest).1)))&&&full) :: (k5 c5 (out|||d) rest).2=(w,d9 ds w) :: h3 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cv]
  exact ⟨rfl,rfl⟩
def l6 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s3 (k5 pt out ins).2
def l7 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&j9 (k5 pt out ins).2
private theorem x7 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l6 c5 pds ws mask budget=l5 ws mask budget:=by
 have nd:=d0 hnd
 obtain ⟨hmap,_,hex⟩:=m7 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp'
  exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l6,l5,hnd,Bool.true_and,ff,hlen,hsens,hmap]
 rfl
private theorem y3 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd
 obtain ⟨hmap,_,hex⟩:=m7 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp'
  exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,g2,hnd,Bool.and_true,w0]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens
  simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and]
  rw [hsens,hlen']
  rfl
theorem s8 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l6 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s7 (x7 hp hnd mask s.bin▸pass)
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n0 (y3 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gc {b u:Nat} (run:h9 full b4 b u h4.toFinset):10<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s0 9 u).words 31 (s0 9 u).bin=true:=by
    change c4.g2 h4 31 9=true
    decide +kernel
   exact c4.n0 cert ⟨b,u,by change b<=9; omega,by rfl,run⟩
 · have bound:=m9 (r:=5) (xs:=[7,23,55]) run (by decide +kernel)
   have two:d2 b4 5 [7,23,55]=2:=by decide +kernel
   rw [two] at bound
   by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kd {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\10<=b/\2<=u/\h9 full b4 b u h4.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q4 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jr fan rep
 obtain ⟨binMin,notMin⟩:=gc run
 exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.dd
open c3
open b0
def mask (mode:Bool) (w:Nat):=m1 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k8 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w4 (pred:Bool) (x:Nat):=if pred then x else 0
def n8 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dm {s:State} (pos:c2 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos
 obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw
   omega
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
 rw [lengthEq]
 have seteq:(c9 ws z a b ka kb).toFinset =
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
private theorem gv {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(k8 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [k8,Nat.testBit_or,high]
  · simp only [k8,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k2 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w4 ka amask|||w4 kb bmask
private theorem gw {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k2 (k8 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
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
private theorem jn {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.b9&&&maskAll) != c4.b9):c4.kc mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr
 intro bad
 apply bne_iff_ne.mp cut
 apply Nat.eq_of_testBit_eq
 intro j
 rw [Nat.testBit_and]
 by_cases yes:c4.b9.testBit j=true
 · have eq:=congrArg (fun n:Nat=>n.testBit j) bad
   simp only [Nat.testBit_and,yes,Bool.true_and] at eq
   have locate {xs:List Nat} (ok:(c4.bad mode xs).testBit j=true) :
    ∃ v∈xs,(mask mode v).testBit j=true:=by
    induction xs with
    | nil=>simp [c4.bad] at ok
    | cons v vs ih =>
     rw [c4.bad,Nat.testBit_or,Bool.or_eq_true] at ok
     rcases ok with first|t
     · exact ⟨v,by simp,first⟩
     · obtain ⟨u,hu,ok⟩:=ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
   obtain ⟨v,hv,on⟩:=locate eq
   simp [yes,cover v j hv on]
 · cases bx:c4.b9.testBit j <;> simp_all
def s2:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r2:List (Bool×Bool):=g0.map (fun k=>(k,k))
def q9 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1
 let base:=k8 tail
 let zm:=mask (inv==0) z
 let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (n8 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.b9&&&k2 base zm a.2 b.2 k.1 k.2) != c4.b9 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem kk {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:c2 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈q9 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr
 refine ⟨(ka,kb),mem,?_⟩
 simp only [q9]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied
  have card:=dm pos
  change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card
  rw [hh (d0 nd) ha hb fresh ka kb (inv==0)] at card
  have greater:=y2 large
  omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.gx (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jn (fun _ _ m h=>gw m h) cut) pos
  next=>rfl
def n5 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1
  let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d5 full s.words z then q9 s.words s.bin u ds a a z r2 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d5 full s.words z then q9 s.words (s.bin-1) s.inv ds a b z s2 else []) else [])
private theorem t7 {ws:List Nat} {z:Nat} (h:d5 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
private theorem cl {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem jz {s t:State} (member:t∈c3.n5 full s) (pos:c2 full b4 t):t∈n5 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un
   obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl
   apply List.mem_flatMap.mpr
   refine ⟨(a,mask ((s.inv-1)==0) a),cl _ ha,?_⟩
   by_cases al:d5 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h
     exact kk (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (t7 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi
   obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl
   obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h
   apply List.mem_flatMap.mpr
   refine ⟨(a,mask (s.inv==0) a),cl _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cl _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h
     apply List.mem_flatMap.mpr
     refine ⟨op,hop,?_⟩
     by_cases al:d5 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h
       obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h
       exact kk (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t7 al) pos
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
theorem z6 (mono:Bool) (pos neg:Nat):w9 mono pos neg=m1 mono pos neg:=by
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
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl
  have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl
  simp only [rest] at ih
  simp only [k1,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,k8,List.foldr_cons]
    rw [ih]
    rfl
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
    simp only [h2,hne,Bool.not_false,ite_true]
    exact ih
   | true =>
    simp only [h2,hne,Bool.not_true]
    exact congrArg _ ih
def x8 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k1 a.1 b.1 ds
 let zm:=jd (Nat.beq inv 0) z
 k3 st ws bin inv tlen base zm a b z nd pairs
theorem db (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):x8 c4.b9 ws bin inv ds a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 simp only [x8,bk,fk]
 exact dw ws bin inv ds a b z pairs
private theorem j5 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k3 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht
  simp only [k3] at ht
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
theorem df (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n1 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then q9 ws bin u ds a a z r2 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l0 full ws (p7 full a.1) with
   | true=>x8 c4.b9 ws bin u ds a a (p7 full a.1) (b2 ws) x6
   | false=>[])++n1 c4.b9 ws bin u (b2 ws) ds rest =
   (if d5 full ws (b6 full a.1) then q9 ws bin u ds a a (b6 full a.1) r2 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then q9 ws bin u ds a a z r2 else [])
  rw [dv,m3,dn,db,ih]
  cases d5 full ws (b6 full a.1) <;> rfl
private theorem s4 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n1 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht
  simp only [n1,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l0 full ws (p7 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1
    rw [m3] at hal
    exact j5 hord (m5 hal) t h1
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
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n6 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then q9 ws b1 inv ds a b z s2 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n6,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y2 hlt
   dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fm,m3,cx,db]
   cases d5 full ws (b5 full false a.1 b.1) <;> cases d5 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
private theorem v9 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n6 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht
  simp only [n6] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l0 full ws (r5 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0
      rw [m3] at hal
      exact j5 hord (m5 hal) t h0
   · cases hal:l0 full ws (r5 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1
      rw [m3] at hal
      exact j5 hord (m5 hal) t h1
   · exact ih t h2
def q0 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n6 st ws b1 inv nd ds a ds++q0 st ws b1 inv nd ds rest
theorem fq (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q0 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then q9 ws b1 inv ds a b z s2 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q0,List.flatMap_cons,fr,ih]
private theorem v8 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q0 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht
  simp only [q0,List.mem_append] at ht
  cases ht with
  | inl h1=>exact v9 hord t h1
  | inr h2=>exact ih t h2
def k4 (s:State):List State :=
 let st:=c4.b9
 let nd:=b2 s.words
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
 simp only [k4,n5]
 congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs]
    exact df s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs]
    exact fq s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hf {s:State} (pos:c2 full b4 s):y0 b4 s=true\/∃ t∈k4 s,c2 full b4 t:=by
 rw [fc]
 exact jl pos
theorem s9 {s:State} (hord:b2 s.words=true):∀ t∈k4 s,b2 t.words=true:=by
 intro t ht
 simp only [k4,List.mem_append] at ht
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
def l3 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l6 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv
   let rs:=y6 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x1 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j0 b4 (rs.headD 0) rs.tail)
theorem j2 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l3 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l3 at pass
 dsimp only at pass
 split at pass
 · exact c4.s8 hv hnd pass
 · split at pass
   · exact c4.t1 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv
      simp [Nat.shiftLeft_eq]
     rw [gj,hp2] at chain
     rw [s5,hp2] at high
     have lo:=kf high
     have hi:=m9 run chain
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
   simp only [n2,Bool.and_eq_true] at h
   rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q5 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n2 s.words t.words
theorem ct {o:Option State} {t:State} (h:q5 o t=true):o=some t:=by
 cases o with
 | none=>simp [q5] at h
 | some s =>
  simp only [q5,Bool.and_eq_true] at h
  have hb:=Nat.eq_of_beq_eq_true h.1.1
  have hu:=Nat.eq_of_beq_eq_true h.1.2
  have hw:=dx h.2
  cases s; cases t; simp_all
def j7 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l3 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j7 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l3 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j7 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l3 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>j7 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3
     let code:=Nat.land r emask
     let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q5 (next code) t with
      | true=>j7 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l3 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j7 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cd {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j7 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [j7] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j2 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j2 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j2 hv ht_ord hcut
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
            | inl h=>subst h; exact j2 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fg {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y0 b4 s=false) (ok:j7 c4.c5 pds syms next split ebits emask (dd.k4 s) code=some rest):¬c2 full b4 s:=by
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
 | w :: ws,acc=>m0 w (cz ws acc)
def fp (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7
 let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jh dict 6 (Nat.shiftRight code 9)
 ⟨cz xs [],Nat.sub total u,u⟩
def j8 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:j8 bank start a) (y:j8 bank (start+a) b):j8 bank start (a+b):=by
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
def f0 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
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
     match j7 pt (c4.c7 s.words) syms next split ebits emask (dd.k4 s) code with
     | none=>false
     | some rest=>x0 pt syms bank next split ebits emask (start+1) len rest
def m8 (book:fy) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x0 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fb {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x0 c4.c5 syms bank next split ebits emask start len code=true):j8 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x0] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass
   dsimp only at pass
   cases hnd:y0 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass
    dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass
     dsimp only at pass
     cases he:j7 c4.c5 (c4.c7 t.words) syms next split ebits emask (dd.k4 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass
      dsimp only at pass
      intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get
        exact Option.some.inj get▸fg (c4.cf t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem f4 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:m8 book bank next split ebits start len code=true):j8 bank start len :=
 fb later pass
theorem f1 {dict total n width pages} (safe:j8 (f0 dict total n width pages) 0 n):∀ i t,f0 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y2 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [f0,h] at get
end g1
end jm
open jm jm.c3 jm.g1
namespace w2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
def B:fy:=⟨[],(N (N (f8 0x7 0xab 0x1e5c714 0x423 0xf6de60 0x2797114 0x3d74f34 0x3754714) (f8 0x27 0x11b 0x145060 0x375ce30 0x3b6cf2c 0x3d34f24 0x1f3 0x3d34f2c) (N (L 0x93) (L 0x77) (L 0x720044) (L 0x3edb75c) (L 0x3146090) (L 0x145058) (L 0x290414) Z) (N (L 0x107) (L 0x714044) (L 0xe7) (L 0x375ce28) (L 0x383) (L 0x728344) (L 0x719044) Z) (N (L 0x6b) (L 0x714120) (L 0xe30490) (L 0x355c718) (L 0x714090) (L 0xf75e60) (L 0xe7cf34) Z) (N (L 0x714020) (L 0xf2c344) (L 0x39a2090) (L 0x279aea0) (L 0x1e5c72c) (L 0x2754718) (L 0x1e4c714) Z) (N (L 0x2797144) (L 0x2e9a794) (L 0x75de58) (L 0x1044124) (L 0x27ab144) (L 0x3144418) (L 0x3044020) Z) (N (L 0x8f) (L 0x5f) (L 0x20a3964) (L 0x3f7de20) (L 0x3b6de60) (L 0x35a2e98) (L 0x334c724) Z)) (N (f8 0xb 0x334c714 0xcf 0x714444 0x2197144 0x27a3964 0x3ef3144 0x375c760) (f8 0x33 0x3554718 0x1457594 0xfb 0x3f7cf34 0x3eeb34c 0x21b 0x3f7c718) (N (L 0x83) (L 0x1a3) (L 0x163) (L 0x16b) (L 0x355c714) (L 0x328714) (L 0x324114) Z) (N (L 0x63) (L 0x6f) (L 0x403) (L 0x18490) (L 0x44114) (L 0x72834c) (L 0x724160) Z) (N (L 0x73) (L 0x114418) (L 0x2fb7144) (L 0x13b) (L 0x7144a0) (L 0xf7de70) (L 0xf2c320) Z) (N (L 0xc3) (L 0x133) (L 0x3f7cf24) (L 0x31e3090) (L 0x1e71490) (L 0x27975d0) (L 0x1e4c724) Z) (N (L 0x9b) (L 0x30b) (L 0xd7) (L 0x1e5924c) (L 0x27ab34c) (L 0x3144720) (L 0x3128218) Z) (N (L 0x143) (L 0x718020) (L 0x334c720) (L 0x3f7de68) (L 0x3d74e20) (L 0x35d3044) (L 0x334d218) Z)) (N (f8 0x13 0x3f7de60 0x3555458 0x1e59044 0x275c714 0x2e9b75c 0x3f7c720 0x375cf24) (f8 0x47 0x375ce18 0x3124114 0x603 0x1e3 0x3f5c718 0x233 0x3f7cf14) (N (L 0x375c714) (L 0x1e61044) (L 0x718244) (L 0x1d3) (L 0x3592020) (L 0x328e18) (L 0x324144) Z) (N (L 0x3b) (L 0x187) (L 0x1e5c724) (L 0x418020) (L 0x44124) (L 0x74de60) (L 0x72c328) Z) (N (L 0x20b) (L 0x375c720) (L 0xb7) (L 0x1cb) (L 0x718044) (L 0x1461044) (L 0xf2c324) Z) (N (L 0x57) (L 0x2797554) (L 0x14b) (L 0x35b2e98) (L 0x1e714d0) (L 0x2798e20) (L 0x1e58714) Z) (N (L 0xd3) (L 0x1c3) (L 0x718e20) (L 0x21a3964) (L 0x2e98714) (L 0x3145058) (L 0x3144014) Z) (N (L 0x183) (L 0xf7de58) (L 0x375c728) (L 0x227) (L 0x3f7de70) (L 0x375cf34) (L 0x334de60) Z)) (N (f8 0xf 0x3554714 0x279b144 0x1e7cf2c 0x2faf34c 0x2eab144 0xef 0x3924114) (f8 0x4b 0x334c718 0x718228 0x414728 0x343 0xdf 0x253 0x3f7cf28) (N (L 0x375c718) (L 0xf7de60) (L 0x3145060) (L 0xf5de60) (L 0x3596718) (L 0x34c218) (L 0x328218) Z) (N (L 0x103) (L 0x193) (L 0x34d258) (L 0x720144) (L 0x114420) (L 0xe18014) (L 0xe14490) Z) (N (L 0x714144) (L 0x418228) (L 0x21a7964) (L 0x20f) (L 0x72c34c) (L 0x1e30490) (L 0xf6de58) Z) (N (L 0x207) (L 0x223) (L 0x334d258) (L 0x39e30d0) (L 0x1e7cf34) (L 0x27e3144) (L 0x2090430) Z) (N (L 0xe18490) (L 0xf2c34c) (L 0x1e59490) (L 0x275c718) (L 0x2fa7120) (L 0x3190418) (L 0x3144130) Z) (N (L 0x203) (L 0xbb) (L 0x3f5c714) (L 0x328e30) (L 0x283) (L 0x375de58) (L 0x3554e18) Z)) (N (f8 0x17 0x3514418 0x2ea3144 0x2090414 0x3144018 0x2eab34c 0xf7 0x3964f24) (N (L 0x53) (L 0x3596798) (L 0x27a3144) (L 0xe20414) (L 0x414120) (L 0x1ab) (L 0x503) Z) (N (L 0x10b) (L 0x3f7ce20) (L 0x145924c) (L 0x3144718) (L 0x3d75e60) (L 0x418244) (L 0x34c718) Z) (N (L 0x37) (L 0x2fa7144) (L 0x714124) (L 0x797144) (L 0x144020) (L 0xe184a0) (L 0xe1824c) Z) (N (L 0x67) (L 0x413) (L 0x9f) (L 0x18414) (L 0xe18244) (L 0x1e5b75c) (L 0xf74e20) Z) (N (L 0xcb) (L 0x114430) (L 0x375c724) (L 0x7f) (L 0x20a3144) (L 0x3090418) (L 0x20a3554) Z) (N (L 0xb3) (L 0x2090418) (L 0x2fb7554) (L 0x3144124) (L 0x3120114) (L 0x334c258) (L 0x314c218) Z) (N (L 0x7b) (L 0x12b) (L 0x3f7ce18) (L 0x418e28) (L 0x28b) (L 0x377ce20) (L 0x3555420) Z)) (N (f8 0x23 0x10f 0x31a2090 0x3144218 0x3554720 0x2eb3144 0x15b 0x3b6cf24) (N (L 0x43) (L 0x375ce20) (L 0x153) (L 0xf24144) (L 0xf7ce18) (L 0x22b) (L 0x114718) Z) (N (L 0x2f) (L 0xa7) (L 0x75de60) (L 0x334ce18) (L 0x1b3) (L 0x420144) (L 0x420044) Z) (N (L 0x5b) (L 0x3144120) (L 0x3ee3144) (L 0x27961a0) (L 0x228e30) (L 0xe7cf24) (L 0xe18424) Z) (N (L 0xe18414) (L 0xeb) (L 0x243) (L 0xe28344) (L 0xe18420) (L 0x1e6924c) (L 0xf75e58) Z) (N (L 0x3144020) (L 0x714420) (L 0x375de60) (L 0x18430) (L 0x21a7144) (L 0x30e3964) (L 0x21a7960) Z) (N (L 0xe3) (L 0xf3) (L 0x375c790) (L 0x3145020) (L 0x334ce20) (L 0x334c32c) (L 0x3190020) Z) (N (L 0x334c218) (L 0x3f7ce28) (L 0xaf) (L 0xe20044) (L 0xe1a794) (L 0x3b6ce20) (L 0x3592044) Z)) (N (f8 0x1b 0x4920a0 0x218430 0x334c320 0x375cf2c 0x2faf120 0x18f 0x3beb34c) (N (L 0x8b) (L 0x3f7cf2c) (L 0x217) (L 0x3196798) (L 0xfa7144) (L 0x263) (L 0x218454) Z) (N (L 0xa3) (L 0x718490) (L 0x307) (L 0x3590418) (L 0x287) (L 0x715060) (L 0x715020) Z) (N (L 0x714490) (L 0x414124) (L 0x3f7ce30) (L 0x2faf144) (L 0x34c714) (L 0xf14144) (L 0xe20490) Z) (N (L 0x3144114) (L 0x414144) (L 0x313) (L 0x1044114) (L 0xe2834c) (L 0x2090420) (L 0x1459044) Z) (N (L 0x123) (L 0x218414) (L 0x147) (L 0x430e28) (L 0x2793144) (L 0x3114418) (L 0x2754714) Z) (N (L 0x3f) (L 0x714430) (L 0x3f7c714) (L 0x3554418) (L 0x335c714) (L 0x334d220) (L 0x31a3090) Z) (N (L 0xe30414) (L 0xdb) (L 0x127) (L 0xf24114) (L 0xe20144) (L 0x3b6cf34) (L 0x35e3144) Z)) (N (f8 0x2b 0x97 0x724144 0x334c328 0x39e3144 0x2fb7120 0x1db 0x3d30414) (N (L 0x87) (L 0x117) (L 0x40b) (L 0x3db2e98) (L 0x1e59244) (L 0x120e30) (L 0x228714) Z) (N (L 0x1f) (L 0x303) (L 0x1e7cf24) (L 0x35d1458) (L 0x323) (L 0x71824c) (L 0x718430) Z) (N (L 0x113) (L 0x114490) (L 0xe18714) (L 0x3144714) (L 0x457594) (L 0xf2c718) (L 0xe2824c) Z) (N (L 0x4f) (L 0x3f7de58) (L 0x41824c) (L 0x2792020) (L 0xf2f144) (L 0x22ab964) (L 0x1e30414) Z) (N (L 0xc7) (L 0x1e594d0) (L 0x718220) (L 0x718420) (L 0x27a7144) (L 0x3144024) (L 0x2797590) Z) (N (L 0x213) (L 0x218490) (L 0x19b) (L 0x3f7cf20) (L 0x335c718) (L 0x3530418) (L 0x324c218) Z) (N (L 0x18b) (L 0x2197554) (L 0x173) (L 0xf2c714) (L 0x1e59460) (L 0x3d74f2c) (L 0x374c714) Z)))⟩
def E:T8:=(N (N (N (L 0xaaaa0000aaaa0000) (L 0xffffffff5555ffff) (L 0xf0c0f0c0f0c0f0c0) (L 0x77007700770077) (L 0xffffffffc8c8c0c0) Z Z Z) (N (L 0xfff0fff0fff0fff0) (L 0xfcfcfcfcfcfcfcfc) (L 0xff000000ff0000) (L 0x5000f0005000f000) (L 0x3f3f3f3f7f7f7f7f) Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xaaaa000000000000) (L 0xaaaa8888aaaa8888) (L 0x8f8f8f8f8f8f8f8f) (L 0x555555557f7f7f7f) Z Z Z) (N (L 0xc8c8c0c0c8c8c0c0) (L 0xf000f000f000f) (L 0xfafaf0f0c8c8c0c0) (L 0xc0c0c0c000000000) (L 0xa0a0a0a00000a0a0) Z Z Z) (N (L 0xf0f0f0f0c0c0c0c0) (L 0xfaaafaaafaaafaaa) (L 0xffffaaaaffffaaaa) (L 0xeca0eca0eca0eca0) (L 0xc0c08080c0c08080) Z Z Z) (N (L 0xffffffff4040c0c0) (L 0xbbbb3333bbbb3333) (L 0x555555555555ffff) (L 0xfafaf0f04040c0c0) (L 0xeaeac0c04040c0c0) Z Z Z) (N (L 0x8080808080808080) (L 0x5f5fffff5f5fffff) (L 0xaaff00ffaaff00ff) (L 0xffa00000ffa00000) (L 0xf8f8f8f8f8f8f8f8) Z Z Z) (N (L 0xffffccccffffcccc) (L 0xffff0f0fffff0f0f) (L 0xefefcfcfefefcfcf) (L 0xffff3333ffff3333) (L 0xffeeffccffeeffcc) Z Z Z)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0x5f5f5f5f5f5f5f5f) (L 0xfaf0f0f0faf0f0f0) (L 0xfff0fff0fff0fff) (L 0xaaaaa0a0) Z Z Z) (N (L 0xeaeac0c0eaeac0c0) (L 0xffffff00ffffff00) (L 0x1f1f3f3f1f1f3f3f) (L 0x5000f0a05000f0a0) (L 0x4040c0c0c0c0c0c0) Z Z Z) (N (L 0xffffffffcccccccc) (L 0xcc00cc00cc00cc00) (L 0xaaaaaaaaaaaa0000) (L 0xaa80aa80aa80aa80) (L 0x555fffff555fffff) Z Z Z) (N (L 0x8888888888888888) (L 0xaa00aa00aa00aa) (L 0xff00ffffff00ffff) (L 0xc0c0c0c04040c0c0) (L 0xa0a0a8a8a0a0a8a8) Z Z Z) (N (L 0x5500ffa05500ffa0) (L 0xffff5555ffff5555) (L 0xfffffff0fffffff0) (L 0xecececececececec) (L 0xc0c0c0c080808080) Z Z Z) (N (L 0xffff0000) (L 0xcccccccc00000000) (L 0x55557f7f55557f7f) (L 0xfafaf0f0eaeac0c0) (L 0xeaeac0c0aaaa0000) Z Z Z) (N (L 0xafaf0f0fafaf0f0f) (L 0xaaaaaaa0aaaaaaa0) (L 0xbaba3030baba3030) (L 0xffa0a0a0ffa0a0a0) (L 0xfefefcfcfefefcfc) Z Z Z) (N (L 0xaaaa0000aaaa) (L 0x1111333311113333) (L 0xffffa0a0ffffa0a0) (L 0xffffc0c0c0c0c0c0) (L 0xfff0ff00fff0ff00) Z Z Z)) (N (N (L 0x5555ffff5555ffff) (L 0xffaa0000ffaa0000) (L 0xfafaf0f0f0f0f0f0) (L 0x22222222aaaaaaaa) (L 0xc8c8c0c0) Z Z Z) (N (L 0xffa0ffa0ffa0ffa0) (L 0x55555f5f55555f5f) (L 0x4040404040404040) (L 0x5544ffcc5544ffcc) (L 0x444ccccc444ccccc) Z Z Z) (N (L 0xeeeecccceeeecccc) (L 0xcccc0000cccc0000) (L 0xc000c000c000c000) (L 0xaa88aa88aa88aa88) (L 0x77777f7f77777f7f) Z Z Z) (N (L 0xf0a0f0a0f0a0f0a0) (L 0xf000f000f000f0) (L 0xff33ff33ff33ff33) (L 0xcccc8888cccc8888) (L 0xaa00aaa0aa00aaa0) Z Z Z) (N (L 0xaaa0aaa0aaa0aaa0) (L 0xffffffffeaeac0c0) (L 0xffffffff44444444) (L 0xeeeecccccccccccc) (L 0xc888c888c888c888) Z Z Z) (N (L 0xffffffffffff) (L 0xff00ff0000000000) (L 0x7777777777777777) (L 0xfafafafafafafafa) (L 0xf080f080f080f080) Z Z Z) (N (L 0xffccffccffccffcc) (L 0xccc0ccc0ccc0ccc0) (L 0xbbbbbbbbbbbbbbbb) (L 0xffa0ffa05500ffa0) (L 0xff20ffa0ff20ffa0) Z Z Z) (N (L 0x15153f3f15153f3f) (L 0x3f7f3f7f3f7f3f7f) (L 0xffffffff5500ffa0) (L 0xfffff0f0aaaaa0a0) (L 0xffff8888ffff8888) Z Z Z)) (N (N (L 0xffaaffaaffaaffaa) (L 0xaaaaaaaaaaaa) (L 0xffffffffffc0ffc0) (L 0x30303030f0f0f0f0) (L 0xa0a0a0a0a0a0) Z Z Z) (N (L 0xffaaff00ffaaff00) (L 0xc080c080c080c080) (L 0x4545cfcf4545cfcf) (L 0x5555f0f05555f0f0) (L 0x4f4f4f4f4f4f4f4f) Z Z Z) (N (L 0x5555555555555555) (L 0xeaeaeaeaeaeaeaea) (L 0xcc80cc80cc80cc80) (L 0xaaa0aaa0a0a0a0a0) (L 0x7f707f707f707f70) Z Z Z) (N (L 0xffffffff4444cccc) (L 0xf000f000f000f00) (L 0xffeaffc0ffeaffc0) (L 0xcccccc00cccccc00) (L 0xaaa00000aaa00000) Z Z Z) (N (L 0xffc0ffc0ffc0ffc0) (L 0x33333333ffffffff) (L 0xffffffff4444eeee) (L 0xf0f0c0c0f0f0c0c0) (L 0xc8c0c0c0c8c0c0c0) Z Z Z) (N (L 0xffff000000000000) (L 0xff80ff80ff80ff80) (L 0xaa000000aa000000) (L 0xfca8fca8fca8fca8) (L 0xf0c0f000f0c0f000) Z Z Z) (N (L 0x55005500550055) (L 0xf0fff0fff0fff0ff) (L 0xbfbfbfbfbfbfbfbf) (L 0xffa0ffa0a0a0a0a0) (L 0xffa0ffa0ff00ffa0) Z Z Z) (N (L 0xff88ff88ff88ff88) (L 0x4444444444444444) (L 0xffa0ffa0) (L 0xfffff0f0f0f0f0f0) (L 0xffffc0c0ffff0000) Z Z Z)) (N (N (L 0xffffffff) (L 0xfffff0f000000000) (L 0xf0f00000f0f0) (L 0x3232303032323030) (L 0x44004400440044) Z Z Z) (N (L 0x4444cccc4444cccc) (L 0xfffafff0fffafff0) (L 0x5555ffff4444cccc) (L 0x5555f5f55555f5f5) (L 0x4f4fcfcf4f4fcfcf) Z Z Z) (N (L 0xffaaffa0ffaaffa0) (L 0xf0f0f0f0f000f000) (L 0xeeaaeeaaeeaaeeaa) (L 0xaaaa0a0aaaaa0a0a) (L 0x7f7fffff7f7fffff) Z Z Z) (N (L 0xfffff0f0fffff0f0) (L 0x7070f0f07070f0f0) (L 0xfff0f0f0fff0f0f0) (L 0xcccccccc88888888) (L 0xaaaa8080aaaa0000) Z Z Z) (N (L 0xffffffffff00ff00) (L 0xa0a00000a0a00000) (L 0xffffffffffa0ffa0) (L 0xf0f0f0f0f0a0f0a0) (L 0xc8c8c0c0c0c0c0c0) Z Z Z) (N (L 0xaaaaaaaa) (L 0xffffffff5500ffaa) (L 0xaaa0a0a0aaa0a0a0) (L 0xff00ffccff00ffcc) (L 0xf0f0a0a0f0f0a0a0) Z Z Z) (N (L 0xcfcfcfcfcfcfcfcf) (L 0xff0fff0fff0fff0f) (L 0xc0c00000c0c00000) (L 0xffa8ffa8ffa8ffa8) (L 0xffaacc88ffaacc88) Z Z Z) (N (L 0xffffffffaaaa0000) (L 0x4444eeee4444eeee) (L 0xffaaffaa) (L 0xffffffff0000a0a0) (L 0xfffff000fffff000) Z Z Z)) (N (N (L 0xfafaf0f0fafaf0f0) (L 0xffffc0c0ffffc0c0) (L 0x55005f0055005f) (L 0x3377337733773377) (L 0x1010303010103030) Z Z Z) (N (L 0xaaaaa0a0aaaaa0a0) (L 0x5050f0f05050f0f) (L 0x7070707070707070) (L 0x5555ffff4040c0c0) (L 0x5454fcfc5454fcfc) Z Z Z) (N (L 0xf000f000f000f000) (L 0xff000000ff000000) (L 0xf0a0f000f0a0f000) (L 0xaaaaaaaa88888888) (L 0x8080000080800000) Z Z Z) (N (L 0xffff0000ffff) (L 0xccccc0c0ccccc0c0) (L 0xfff0fff0aaa0aaa0) (L 0xcdcdcfcfcdcdcfcf) (L 0xaaaaa8a8aaaaa8a8) Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xa8a8a8a8a8a8a8a8) (L 0xffffffffffaaffaa) (L 0xfa00f000fa00f000) (L 0xdcdcfcfcdcdcfcfc) Z Z Z) (N (L 0xa0a00000a0a0) (L 0xc0c0c0c0) (L 0xaaaa8080aaaa8080) (L 0xff00fff0ff00fff0) (L 0xf0f0f000f0f0f000) Z Z Z) (N (L 0x7f7f7f7f7f7f7f7f) (L 0xff50fff0ff50fff0) (L 0xcccccccc4444cccc) (L 0xffaaf0a0ffaaf0a0) (L 0xffaaff88ffaaff88) Z Z Z) (N (L 0xfafaf0f000000000) (L 0x4c4ccccc4c4ccccc) (L 0xf0f00000f0f) (L 0xffffffff40404040) (L 0xffffffff5544ffcc) Z Z Z)) (N (N (L 0xa0a0a0a0a0a0a0a0) (L 0x3030303030303030) (L 0x5500ff005500ff) (L 0x3f3f3f3fffffffff) (L 0x2020a0a02020a0a0) Z Z Z) (N (L 0x4040c0c04040c0c0) (L 0x5550fff05550fff0) (L 0x7777ffff7777ffff) (L 0x555f555f555f555f) (L 0x5500ffa0ffa0ffa0) Z Z Z) (N (L 0x3f3f3f3f3f3f3f3f) (L 0xffffffffffff0000) (L 0xf5a0ffa0f5a0ffa0) (L 0xb0b0b0b0b0b0b0b0) (L 0x8888808088888080) Z Z Z) (N (L 0x5500ff005500ff00) (L 0xf0f0f0f05050f0f0) (L 0xfff0fff0f0f0f0f0) (L 0xe0a0e0a0e0a0e0a0) (L 0xaaaaaaaa80808080) Z Z Z) (N (L 0xcc88cc88cc88cc88) (L 0xaa00aa00aa00aa00) (L 0xeaeac0c0) (L 0xfaaaf000faaaf000) (L 0xe0e0c0c0c0c0c0c0) Z Z Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0xf5f0f5f0f5f0f5f) (L 0xaaaaa0a0a0a0a0a0) (L 0xff44ff44ff44ff44) (L 0xf4f4fcfcf4f4fcfc) Z Z Z) (N (L 0xcccccccc) (L 0xff55ff55ff55ff55) (L 0xeaeac0c0c0c0c0c0) (L 0xffbbffbbffbbffbb) (L 0xffaaffaacc88cc88) Z Z Z) (N (L 0xaaaa0000) (L 0xbfbf3f3fbfbf3f3f) (L 0xcccc0000cccc) (L 0xffffffff4040eaea) (L 0xffffffff5544ffee) Z Z Z)) (N (N (L 0x5050f0f05050f0f0) (L 0xf0f00000f0f00000) (L 0xcc00cc00cc00cc) (L 0x4040eaea4040eaea) (L 0x2a2a2a2aaaaaaaaa) Z Z Z) (N (L 0x3333333333333333) (L 0x5555ffffffffffff) (L 0x8888000088880000) (L 0x7f007f007f007f00) (L 0x5544ffee5544ffee) Z Z Z) (N (L 0xff00ff00ff00ff) (L 0x5555ffff) (L 0xfaf0faf0faf0faf0) (L 0xc0c0c000c0c0c000) (L 0x8888a8a88888a8a8) Z Z Z) (N (L 0xffffffffc0c0c0c0) (L 0xf0f0f0f0a0a0a0a0) (L 0xfff0fff0ffa0ffa0) (L 0xeaaaeaaaeaaaeaaa) (L 0xb0b03030b0b03030) Z Z Z) (N (L 0xe0e0c0c0e0e0c0c0) (L 0xaaff005faaff005f) (L 0x37373f3f37373f3f) (L 0xfaaaf0a0faaaf0a0) (L 0xeac0c0c0eac0c0c0) Z Z Z) (N (L 0xff00ffa0ff00ffa0) (L 0x5050f0f0f0f0f0f0) (L 0xaaaaaa00aaaaaa00) (L 0xff44ffccff44ffcc) (L 0xf888f888f888f888) Z Z Z) (N (L 0x5500ffaa5500ffaa) (L 0xffeeffeeffeeffee) (L 0xececccccececcccc) (L 0xffccff00ffccff00) (L 0xffc0ff00ffc0ff00) Z Z Z) (N (L 0x5f005f005f005f) (L 0xe0e0e0e0e0e0e0e0) (L 0xf0f0f0f0f0f0) (L 0xffffffffaaaaa0a0) Z Z Z Z)))
def p10u3d0:=f0 E 13 1 9 (L 0x1fb)
def p10u3d1:=f0 E 12 21 14 (N (q [0x27ec5fb1,0x7acffbd7ecafaf7e,0xbd7ac7eb1ba8fea3,0xda87ea1eaa7ea9f2]) (q [0x3b,0xfb0fec37bb7ed3fb]) Z Z Z Z Z Z)
def p10u3d2:=f0 E 11 158 26 (N (N (q [0x40a7c80,0xeffa020a7e80829,0xea070a7c86829f20,0x3e7e8503df91d0a,0x7c9882972160a7c8,0x2429f2770a7c8082,0x9f2020a78850f9f2]) (q [0x11fec0,0xb3fa0400dcc0037,0xfb0013fec2409bb0,0x1a7e80803fb0200,0xdec002ffa0200fac,0x8036b090172c100,0x5eb0218fac082fea]) Z Z Z Z Z Z) (N (q [0x1087a80,0x4216af9087a85821,0xea09087a81021ea9,0xb087a81c21ea0023,0xfaacc21ea1d0a7e8,0x429f2010a5c800c,0x57a160a7e82429fa]) (q [0x77ec001d,0xf3005f7e874037b0,0x1fe830033b0600,0xdec18035b1300dac,0x4077a0001de8580,0x37b00617e824037b]) Z Z Z Z Z Z) (q [0x408f684,0x4b9da7508f686823,0xda3508f280421fa0,0x1085e801f3fa0408,0x7e80137fa02087a8,0x1c21fa1a087a8016,0x7fa1002be47421ea]) (q [0x108fe80,0x4237a003cfe85823,0xda0908f681023fa0,0x2e7e800ebfa0208,0xf680823ca0708f68,0x6823fa001afa8042,0x3da0108d69e423da]) (q [0x1a0c7e80,0x111fa002d7e87431,0xba010c6e804313a1,0x844ee80831ba020c,0x6a81c31ba182dee9,0xd031ba1a0c6e8611,0x1ba182d6e87423da]) (q [0x20f5e80,0x83d6a070f5e8790b,0x7a1a0f5e8797f7a0,0x1d5e804317a0044,0xfe85831ba090c6e8,0x1031ba020c7a81c3,0x1fa002dfe800e9fa]) (q [0x202ba81,0xc0afa1a02be8743d,0x7a010f5e8583dfa0,0x4d7e8083dfa020f,0x7a81c3dfa0042fe8,0x17ffa160f5e8243,0xd7a040f5ea683d7a]) (q [0xbfa80,0x40ff30103dcc0017,0xfb0005eec0085fa0,0x1e7ec0835eb0055,0xfe8740afa0102be8,0x40a7a1602be8240,0xafa0402be8080afa]))
def p10u3d3:=f0 E 10 337 35 (N (N (q [0x3bff4000,0x23e7a858281efc81,0x503df9020a07bd2,0x1442fe4000003f,0xcb10582972620105,0x2e4c4020a5882404,0x14e13b80829e2020,0xa22fc400a30a3c80,0x1de14f901050f9e2]) (q [0x1300846d4003,0x200de8040611bc80,0x1abfa003c806f4,0x2c0108d68240211a,0xd0008c23da040084,0x6e4001b08f682408,0x11cd00004b97a000,0x217374007500de80,0x80211ed01004235a]) (q [0x12d3d4000,0x10bfa8000217b500,0x242fca000205fd4,0xb40bfa8000e03f,0x9060040f33130081,0xec6000e00dcc040e,0x3b90001c0772000,0x5806e60000207e80,0x1601998002c81ba]) Z Z Z Z Z) (N (q [0xa05ff2040,0x10a788080214b100,0x188056a090105394,0x8020a78800ee02f,0x5010c429e2000122,0xfd404140bfa40028,0x17f48002c29f2000,0x585364003c0a7c80,0x83414f10000146fa]) (q [0x21886354020,0x70c6c8040e189900,0x860b73a020c16f14,0xe8010c4e8083418d,0x500861113a010c16,0xa6404182d6a8001c,0x11ed0003823d21d0,0x846b4000308fe43,0x2119d03004235a]) (q [0x100fd4180,0x200cac180401a585,0x8036b0005006d6,0x40101da8000403b,0x504808034b000116,0x794080200d8c2408,0x2c58000869ea000,0x10dbd404010bfa80,0x80217b5000c42fea]) Z Z Z Z Z) (N (q [0x1d00852e4180,0x10a4c8180214b903,0x429521300852c4,0x2c010a5c800c416b,0xd048042972001185,0x3e4001b0a7c8004e,0x14f90481029b2003,0xb806e404010a7c80,0x80214b900188057a]) (q [0x1e06374000,0x1445e800025ab900,0x8b5ea000706374,0xe0c6c87402189,0xd03004313a060086,0x23426010c4a80162,0x19d0100431ba020,0x8627404010c6a80,0x80218950106113aa]) (q [0x966f4000,0x401dc8003601b980,0xdffa000031bf4,0x120400ccc000859d,0xd00004697200048d,0x374000082fe80004,0x3fd00028037b020,0x80ef4000201de80,0x217fd000042f7a]) Z Z Z Z Z) (N (q [0x11843d4080,0x108588003610f504,0x81021aa9b00842d4,0x20708788040e10b,0x10002c21ea000584,0x3540042087a40002,0x47f5000048f6a000,0x211fd400f7087a80,0x1ae10f50003829f2]) (q [0x160086274120,0x10c4e8004618dd02,0x43132000d86374,0x270c6e8080218b,0x50000913ea090106,0x31408020c6a8040e,0x18b90002c31ba000,0x96ef400022df280,0xe801bd00010e9ba]) (q [0x300ef4000,0x601d68000208bd00,0x4115a000980ed4,0x106da800061f9,0xd0000c117a000182,0x2b4000306da80002,0x3bc80058077a000,0xb0af4000901de80,0x223b9800019ffa]) Z Z Z Z Z) (N (q [0x108015f2021,0x29e41020057c81,0x400ae90708015f2,0xe087a8001c10f,0x10e804216a000184,0x3d21801084a81802,0x10b503004214a003,0x4806d40203085a45,0x80210b504804216a]) (q [0xd87af4002,0x70f5e824081e9d04,0x8083d4a040107ad5,0x34020f5a808621eb,0x50002c3d7a000587,0xa7400ee0f5e80078,0x1ebd010683d6a007,0x687af400161d5e80,0x43abd00008756a]) (q [0x12ff4001,0x5076cc001c4bf900,0x97f20000afaf4,0x1d01de80002879,0xd000049d7a060c80,0x6960c0e00d4c1802,0x4ead000049d5a001,0x4006d600013d5a80,0x18039d000043f3a]) Z Z Z Z Z) (N (q [0x41a84794000,0x3087e43002109d03,0x4215a0101842f2,0x801085c8004e10f,0x50026c037a020084,0x3d40401085a8040e,0x10b90010821f9001,0xe043d400007bfe80,0x4b3f500001affa]) (q [0x103814e4000,0xb02be80016055d00,0xf00afa020d015d4,0xe0f5e8001c1eb,0x9010043d7a020087,0xad4009a017a8040e,0x1eb9001083df9000,0xa16f40000777e80,0xedfd0008c3d7a]) (L 0x2bbb) Z Z Z Z Z) (N (q [0xc0084634260,0x108d28c80211ad00,0xc8035a0101846b2,0xd508f69e40211a,0xd020042352001384,0x7b402112e5681022,0x5ccd3a804235a001,0xe047b400d108f68d,0x40211e51a804234a]) (q [0x11815f4080,0x1029c80036057d00,0x9c0afa090201574,0x3402be40802057,0xd010040a7a000b81,0x5f2040102ba80802,0x535048080aca040,0x1015d4043102ba80,0x82e05748081c0af2]) Z Z Z Z Z Z) (N (q [0x20084794040,0x108d28100411e500,0x1d405ca021884794,0x20708f48040e11a,0x90002c23da000584,0x734041a08f280000,0xd1fd002ac23f9001,0xa807d4003500da80,0x835f50000c23d9]) (q [0x10374000,0x1217c8000242b900,0x183fa000d05fd4,0x255fa800008ef,0xd000380afa000701,0x5e43a01029e83002,0x51d030040a7a060,0x814b42601029a85,0x802053d048040a7a]) Z Z Z Z Z Z))
def p10u3d4:=f0 E 9 284 42 (N (N (q [0x62140b,0xf8400022c2fe9000,0x21b7a40008502f,0xe10002140bd84004,0x8502fc90008140bf,0x8405a0502fe10034,0x140bf8400028c04e,0xa00007c0bfa40000,0x19bf900000201fe,0x400000807e901fc0,0x20a38805180828e2]) (q [0x181c010c,0x448014004312a001,0x4010c4e860100431,0xa2804010c4a8005,0x4312a0004b100c,0xa930081c3122001c,0x10c4c80588040f3,0x20802182dc282008,0x60b52200001508e6,0x800a838239200500,0x108d28000018655a]) (q [0xc1901,0xd280030380752000,0x20807d280008205d,0x5200000604568000,0xa0076a00060807d,0x280018205d520064,0x30456400008c077,0x200000167dc80000,0x6c077200000137dc,0x8004810073200080,0x12ccc80048046932]) Z Z Z Z Z) (N (q [0x150a,0x6c860c8042942005,0x10a58800500429,0x720002140bfc4000,0x8502f713004010a4,0x8860100429422804,0x10a588005004296,0x22404010a5089020,0x8298200ee0200d8,0x80003f804ea08021,0x40bf842008502f61]) (q [0x160102,0x8c80059000ab9000,0xc102be40000543d,0x3a002a0e0f4c8902,0x83d0a0004360f5,0xa400088c31320036,0x10c4c8901004310,0xa1004010c4880058,0x431320004012dd2,0x80021d0033200040,0x12d58860c804310a]) (q [0x436e8000,0x390db200001525e,0xc8003005514a002a,0x600c4c003004975,0x2003201275280070,0x49d52000cde00d2,0x806f0049d4a00003,0x227568000005156a]) Z Z Z Z Z) (N (q [0x30020708,0x488007004216200d,0x20103d8810380c21,0x6100160108588005,0x8042122000242087,0x8400090821610000,0x597a800000c8fe,0x900180123ca80030,0x48f4a0000b200da,0x800080c8f6900080,0x123d8800043021e9]) (q [0x21702,0x9e4c010040a2a180,0x40102928a010040a,0x6a001401029a8901,0x40a4a100401029,0x889020080a8a0004,0x3402ba420085c0ae,0x9080217029a4c008,0x1c0a324c02070298,0x80070040a7200160,0x1029c80001000af9]) Z Z Z Z Z Z) (N (q [0x2a0e08,0x68800712c21e1003,0xa03085a460700421,0x42000c0162d28000,0x480036a00000106d,0xa400300c2169000c,0x308524000820216,0x9000208085240001,0xa407690002230858,0x800d804216200001,0x37fa49020042122]) (q [0x260121,0x5880000540aba002,0xa0e02ac860c8040a,0x4a181c0102948014,0x40a6a00027a029,0xa400088c0a720036,0x1029c80001bc0af,0x90000c602be49020,0x40a32000234029c,0x40048d00ab900140,0x1029e800085c0af9]) Z Z Z Z Z Z) (N (q [0x106a0108,0xd0800300c2159000,0x2080856400100c21,0xe9001401085a8200,0x80c2169000242085,0xc4c008400a391802,0x10029644008400a7,0x1004e1002ba42008,0x400ae9080210029a,0x41038400a7100001,0x5086a800012c21e9]) (q [0x20704,0x54800981c0762000,0x20706d8800003807,0x72000e030fcc8003,0x80c1152000e0306d,0x8800081c07710000,0xb01dc8000004817,0x200001500ccc0058,0x4073200000b01cc,0x8005804813200000,0x1204c80060048532]) Z Z Z Z Z Z) (N (q [0x83500,0xd880008202359017,0x23200d2801900411,0x5900000104564009,0x80c234900640308d,0x640000c807590000,0xcd08f6403c80c235,0x91002112e4480002,0x3823d9006a0308f2,0x4c1a804230a006a3,0x200d2b50080c2349]) (q [0x4030b,0xda400000c2fe9001,0x8010bca80030042f,0x4a00007f00da8000,0x80c2f690000030bd,0xa40048042f4a0008,0x10bd880048102f8,0xa0000171a7a40008,0x1d0f320002073d58,0x8000004977200180,0x701cc800081c3f32]) Z Z Z Z Z Z) (N (q [0x43200,0xd2820080c2349100,0x40108d0803a80803,0x4a000e0308f44c00,0x81c23124c020708d,0x800700423520064,0x103d4810380c235,0x100160108d480058,0x4231200003501fa,0x40060d4032a000c3,0x500d2801a8040769]) (q [0xa01,0xda80000041f6a000,0x4030fca800100c11,0x4a00000307da8001,0x4076900120201d,0x28001004b34a0008,0x201d88902008030,0x30008022ce280010,0x469620012021a62,0x800100c2fe900140,0x10bda820080c2f69]) Z Z Z Z Z Z) (N (q [0x104,0x5e400980c2369000,0x20d08da40000c807,0x7900007901de4000,0x88c235200360108d,0x4890200423120008,0x12e4c800100c23d,0x900140108d682008,0xc235900040308f2,0x4c01004230a28040,0x108d28005004234a]) (q [0x11d,0xde8000028077a000,0x40101de400000c2f,0xf90002030bde4000,0xc2f7900040143c,0xa80010049d4a0004,0x11dda8005004776,0xa0000011dda80060,0x8072a0004010fca,0x8003008074a00040,0x104528005008076a]) Z Z Z Z Z Z))
def p10u3d5:=f0 E 8 127 49 (N (q [0x28cb480000c03,0x23d24000010411e9,0x2000002c80769003,0x428a8a08000021,0x445584000010a0ee,0xe200200850776100,0x5004283bb0800002,0x141dd84014010a05,0xec200c008502f210,0x30042817a08000f,0xe010a584012010a0,0x5e82009020502f81]) (q [0x1806c5a480041010,0x1750400006040429,0x2000008220d49000,0x4206fb08000024,0xb085840000103836,0xc200103820214100,0x380610b08000d2,0x701d84000150084,0x244000059a403220,0x580406109080300,0x2420848400069009,0xac20000000119e9]) (q [0x58,0x406118880017201,0x4524000010403e9,0x2000008205d51000,0x2e46403a48000008,0xc08f240003500822,0x9200000a30234900,0xd46403a4800014,0x3085a4014010801,0x4d20150300421020,0x30049610a080000,0x186da400000008,0x3ed20060700c2141]) (q [0x50,0x42e053480040e7a,0x29840000120014e,0x20000a8040a32005,0x8048005188000500,0x308d240000a01846,0xb200001004114900,0x50080611a4800014,0x308d24000021900,0xe920000081c11510,0x981c0611a080006,0x40701d4400015008,0x4624000058c80312]) (q [0x58,0x40640988000d001,0x204c800000340066,0x40000080c8131000,0x4847ab080540c0,0x1028480000145014,0xd2000009bc0a7100,0x4804680518800002,0x3b029e4004011d81,0x4d200a008ec0a690,0x4760534c8100,0x40102808004011a0,0x14c2009010d00a89]) (q [0x100617b080240801,0xbc08000010b8d2c,0x20000485c6989000,0x286990000001,0x501cc80000b0088a,0x6400000004453200,0x2c020889000016,0x106c880000b0188,0xa640000000c45320,0x2c06088900001,0x60306c880000b008,0xe62000059a00332]) (q [0x1403b480240802,0x1c0800802009660,0x4009010046902000,0x280617b48000040,0x31dda4000010ba1e,0x520000600c2f2900,0x180617a4800002,0x80bd24000003f80,0xed20000187c2f290,0xc1017a480000,0x6171dda400000018,0xeed20000480c2f49]) (q [0xc01,0x43448000150093a2,0x40000300d5149000,0x540c03890000fe0,0x1045240003000822,0x240000000d156900,0x1fc0608a4800060,0x304448000320183,0xe920001900c5d510,0x1403bc80000,0x31dde40000a018,0xeed2000050080769]))
def p10u3d6:=f0 E 7 19 49 (N (q [0x2c02229880001668,0x1cc400001111026,0x2000000044531000,0x1a00640988000006,0x801cc6404011a014,0x200b340040a3100,0x2c020888800016,0x3201c44000300082,0x2220150300c21010,0x1800410108080001,0x60106c8401601040,0x4202000059a40721]) (q [0x6,0x3201c4401204018,0x5e020090085c6901]) Z Z Z Z Z Z)
def p11u2d0:=f0 E 13 1 9 (L 0x1fa)
def p11u2d1:=f0 E 12 30 17 (N (q [0x1bd,0x50fe85bf413fa52f,0xd19fe99ff409fa02,0xfd017a927f40ffae,0xbfd0d7e8bff40bf9]) (q [0xb3f4affa6bf,0xd12fe9abf425fa26,0xfd2b7e92bf491fa1,0xdfd29fe8e7f403fa]) Z Z Z Z Z Z)
def p11u2d2:=f0 E 11 257 27 (N (N (q [0x12815f21202b,0xe44c057c8740bf90,0x817f20102de4002,0xafc8580bf904817f,0x20402fe40405fc80,0x80be903817f21a02,0xfe40037fc8005bf9]) (q [0x2007f40400f,0xc80801bd01003720,0x206ff4000dfe8082,0x7fd0004ffa3c013f,0x4040b7e81204fd02,0x409ba19813f42c01,0x7e8ae02fd09405fa]) (L 0x1f9fa) Z Z Z Z Z) (N (q [0x3386bf4040d7,0xe8781afd00079fa0,0x106bf4020d7a80e1,0xafd00063fa9886bf,0x44817fe85e01fd0b,0xc037a020bff40040,0x7e85e02f50bc0ffa]) (q [0x19806f40040f,0xe800d3fd004cf7a0,0x263f400537e8086,0xafd04809fa0010ff,0x40421de80043bd12,0x809ba02123f41d02,0x7e80853fd0e409fa]) Z Z Z Z Z Z) (N (q [0x101ff40203f,0xa80e31fd3880ffa0,0xebafb46b0d7e84a1,0xafd15835fa2406bf,0x41d0d7e8021afd00,0x4357a004eff4160d,0x7e8121afd14835fa]) (q [0x5085bf4610b7,0xe80061fd04813fa1,0x3027f400517e8120,0x1fd024037a049cfd,0x40911fe80023fd02,0x42dda0485b745200,0xde80095fd0cc03fa]) Z Z Z Z Z Z) (N (q [0x81fe40103d,0xe80207b901ccbfa5,0xd01ff4005d7e82c0,0x7fd0240ffa2901ff,0x43303fe8ce07fd01,0xffa0581ff40005,0xfe81607dd00017ba]) (q [0xa42f41300d,0xe82601b500407790,0x4b7f4006dfe8581,0x6fd15c2dfa0905bf,0x4260b7e89416fd12,0x2dfa9e85bf41629,0xfe82c01fd058037a]) Z Z Z Z Z Z) (N (q [0x24806f40424f,0xe80066fd0b00ffa2,0xb81ff46b03fe84a0,0x7fd1a80ffa0901ff,0x45603fe89407fd12,0xffa0e81ff45303,0xfe87207fd0040ffa]) (q [0x9807d40009f,0xa80203fc80007f93,0x5806f42500de8d40,0x1bd048037a00946f,0x43d00de802acbd03,0x37a06006740132,0xde80c01bd018035a]) Z Z Z Z Z Z) (N (q [0xe80bd4025af,0xa88c02f500803ea0,0x1006d4a1017a82c0,0x2f502405ea0480b9,0x40249fa84802f500,0x8cfea0200bd40218,0xfa8a802f512403fa]) (q [0x2b006f44a00d,0xe89001bd07403fa0,0xe806f45300de8720,0x1fd0e4037a00033f,0x40c00ee8000cdd01,0x803fa0001bf40600,0xf680006ed04c03fa]) Z Z Z Z Z Z) (N (q [0x1980bd40049f,0xe80024fd01005fa0,0x10c7f4002a7e8580,0x2f515c05ea3580bd,0x425017a804d9f508,0x5ea1300bd45601,0x7a89402f512005ea]) (q [0x4ebf41d22b,0xe800457d0983bfa0,0xe97bd41d077e83a0,0xef90001dfa0003be,0x4007c7e800e4fd00,0x123fa1c95bf42c00,0xde8ae01bd04803fa]) Z Z Z Z Z Z) (N (q [0x3500bd412017,0xa84c02fd12805fa2,0x400bf453017e8a60,0x2f50e405ea012d7f,0x446017e80046fd00,0x803fa01006f4a101,0x7e81202ed14805ea]) (q [0xaff200497,0xe8009ffd000abfa1,0x28b1f400327e4002,0x1fd001adfa090b1f,0x400307e800ddfd09,0x858fa00277f40097,0x7e800dcfd00161fa]) Z Z Z Z Z Z))
def p11u2d3:=f0 E 10 645 36 (N (N (q [0x128680af90b0680b,0xf9000f00bf901068,0xbe9000046ff9000,0x46f79000106ff90,0x86fe90001c6ff,0x9000945af9000485,0xaf9000745bf90005,0x85bf9000245bf900,0x85bf9000085be9]) (q [0x2c037a0002c03,0x720000037fa00001,0x29fa0000047fa000,0x2c2dba0002ca5ba0,0x58040fb2058040f3,0x20002ccbba002941,0x7ba0002de3ba0002,0xc03ba0002c03b200,0x2c033a0002c0332]) (q [0x1004cb6a0300803,0x6a03008034a01006,0x2d6a05008036a000,0x28036a0100407690,0xa43ea0b008036,0xa0018405ea048080,0x36a0000847ea1002,0x405ca1302405ca04,0x80803ca04808034a]) (q [0x2437da0902409,0xba0028809ba04810,0x873a0481003b2048,0x10033a0481003320,0x17ba04810e7a,0xa0481047b2000104,0x7ba04810379a0002,0x437ba19810037200,0x79fa00011a7f2]) (q [0x18cb7a030f802,0x5a09018035a03398,0x35a26818035a060,0x18031a03064035a0,0x3064034a99018035,0xa03038035a030380,0x352000051f790604,0xc033a000a0037a03,0x4c037a0304c035a]) (q [0x15ffa0000,0x181f90000089f900,0x153f900001a9fa]) Z Z) (N (q [0x130080ae9010040b,0xe9010040b6900008,0x55e9048080bc9120,0x80be9020080be90,0x10c40be900008dde,0x91281c0af90901c0,0xaf90081c0bf10081,0xc0b710001c55f900,0x2c0bf90002c0bb9]) (q [0x1dfa000001d,0xf2002e8037a0b004,0xf72048040f72290,0x40f7200001c3fa1,0x98040f720099c0f7,0x2020040ff2020040,0xf72058040f720009,0x417ba0002cadba00,0x2c03fa0002c03f2]) (q [0x1805ca0500803,0xea0002805ea00028,0x3ea0000015ea010,0x407e90000807e93,0x5808036a12808036,0xa01364036a100080,0x36a01004a36a1e80,0x8036a01005596a06,0x8036a06008032a]) (q [0x4837fa0006c03,0xfa0006c03f20006c,0x37a0006c0372001,0xc4f7a0209c03720,0x484fea0009c03f,0xa0009c037a3c0100,0x372001e04fea0205,0x8037204810037200,0x17fa0001047f2]) (q [0x258037a0903003,0x3a06258033a26830,0x33a9c830033a002,0xe0036a00004e3790,0x30f8027a000f8027,0xa09018037a003980,0x37a06018033a0306,0x4036a00064037a00,0x64036a030380372]) Z Z Z) (N (q [0x90100af9020040b,0x710006c0bf90009c,0xbf9000017bf9048,0x100bb9128080af90,0x90080ae9130080af,0x9010040bf9010040,0xb790000855f90480,0x80bd9020080bf912,0x8080ae9100080ae9]) (q [0x1e8040f7200ab00f,0x72060040f7206004,0xf32030040f72030,0x40f520081d21720,0x98040f72098040f6,0x2070040f72000380,0x3720081c07710081,0xccb72002e00fea00,0x1ce3f9000380ff2]) (q [0x81de2004e005,0xea000095dea16008,0x36a2b808036a100,0x803ea2b008036a2,0x5008036a24008036,0xa0e808036a012d40,0x36a23008036a0003,0x5ea0600803aa00,0x3005aa0300803ca]) (q [0x1007f92501003,0x320e81003721c810,0x37202018035a020,0x4c036a0200407790,0x9010037202030033,0x2020180372020180,0x3520204c03720204,0xc036202004077100,0x10c377a0206c0372]) (q [0xc1bf9000001b,0xf90000c1be900000,0x1be90027c037a001,0x54037a00004c9790,0x84037a09004a27,0xa0020c037a0020c0,0x35a0038c036a0000,0x4a17900004b17900,0x208037a00208035a]) Z Z Z) (N (q [0x30040b59098040b,0x69000047f7900094,0x54f90004854f9000,0x9854f90000455790,0x90580af9130580af,0x90b0040b79000585,0x5f9090240af91302,0x40af9048040b7900,0x8c0bf9002980af9]) (q [0x298040f721c8040f,0x72060040fb209804,0xfe20003803f2008,0x1c07f1060040f3a0,0x30040f5a098040f6,0xa00038037a0081c0,0x779358040f721280,0x40f72350040f7209,0x40f72009440f72]) (q [0x857e90000925,0xea0027c05ca128b0,0x4ea004f0056a000,0x98fe90000a3fea1,0xb004ea0018005c,0xa0000a45ea130b00,0x4ea0027405ca0000,0x9b1ea0000961ea00,0x11404ea000081dea]) (q [0x1980407790020403,0xfa00204037a00260,0x37a00001cbfa000,0x10c9f9000026ffa0,0x1043fa00010037,0x200030873a00001e,0xdfa000101df20000,0x26bfa0001123f200,0x100dda0001027ea]) (q [0x1807d90000411,0xf90000411d90004c,0x7f90004c07e9000,0x41bf9000041be90,0x4807f90007407f,0x9000e407f9000040,0x7790000c3fb90000,0xc11f90000011f900,0xc11d90000011d9]) Z Z Z) (N (q [0x1780803ea1780803,0x6a178040f7200154,0xaf9000840af9001,0x800af9130740af90,0x380bf9000380bf,0x1090040af90e8040,0xb79128040a790900,0x40a791e8040a7906,0x40b39030040b79]) (q [0x1c57f9002480f,0xf200001e9fa0001c,0xc9f9000840fda000,0x1e5fa002c00ff20,0x1140efa002440ff,0x2000300fba0004c0,0xfea0001c07f91600,0x40f722b8040f722b,0x40f72240040f72]) (q [0x25405ea1980803,0xea19808036a0024c,0x37a0009003fa000,0x90037a00001a5fa0,0x901005ea02008037,0x20009c05ea000009,0x9fa04810059a0009,0x9ba001b005ba00,0x86df9003e805ea]) (q [0x48040779049cc03,0x6a048044772001cc,0x47ea0009847f2000,0x447f200004477a0,0x4477204858035,0xa04858033a00024c,0x3ba0025403720000,0x1bffa000cc07f919,0x830033a19818035a]) (q [0x306403ca0303803,0xd200018035a00018,0x33ca000181dda000,0x181dd2000a003fa0,0xe84c036a098a003e,0xa000a003ea0004c0,0x36a0000051ea0e80,0x407791c804077900,0x3007b90001807f9]) Z Z Z) (N (q [0x1004356a0480835,0xca000f005ea0081c,0x357200000d9fa000,0xd9ba0000863ea0,0x6df9000bc07f,0x9060bc033a030bc0,0x35a178040779020b,0xc0372000bc4fea00,0x20003fa00200037a]) (q [0x3600863aa001b005,0xaa010c46de900008,0x6de900118a9ea2a0,0x803ea2a008036a0,0x12407f906124033,0xa24818035a248040,0x7790212403720000,0x1d9fa00004cdf200,0x4cd7200001ebfa]) (q [0x9008036a01004a3,0x7a1e808037a06008,0x33a03008035a010,0x5216a09808036a0,0x5008037a00028037,0xa0100407790036c0,0x5ea0902405ca1302,0x405da0480803da04,0x808035a29008036a]) (q [0xb04c036a0b00407,0x7930858037200184,0x3720000247fa000,0x2443da000013dfa0,0xe5fa00000e5f,0x200288037a000240,0x7f909024037a0013,0x4037a04830033a04,0x818035a0484c036a]) (q [0x114027a0e97803,0x6a0e838037200390,0x37a000012dfa0e8,0x30033a1c830033a0,0x30033a000312db,0xa00074037a000640,0x3fa0006403ea0001,0x8037a0e818035a1c,0x818035a0306403da]) Z Z Z) (N (q [0x3835f20003035,0xba0001835da00068,0x7f906004353a030,0x4355a0086807790,0x261fa0200435f,0x2020043572000f00,0x3fa000f0037a0000,0x257fa000004ffa00,0xf0a5ba1280835ea]) (q [0x10c056a2501005,0xaa0200803ea02008,0x3e202008036a020,0x803620006c05ea0,0x899ea0481005c,0xa0481005aa048100,0x58a1201005aa1280,0x863ea01004636a04,0x80863ca001b005ea]) (q [0x2b808037a0900803,0xea29808036a1c808,0x36a23008037a001,0x18037a0600803ba0,0x3005ba0300803d,0xa0980803ea000280,0x3fa0000015fa0100,0x407f90000807f912,0x808037a35008036a]) (q [0x980407690080c1b,0x79000041b790080c,0x1b69000041b69008,0xc75710005857f90,0x90b02cfa130b02cf,0xa000302dba00001c,0xffa0005807f90905,0x8037a06058033a03,0x58035a0039c037a]) (q [0x981df2000002b,0xfa000541dba00000,0x2bba004001df2000,0x541df2000541db20,0x3a2ff20000259f,0xa000026dfa003f00,0x37a0000457790008,0x403fa090b0027a00,0x274037a0e914027a]) Z Z Z) (N (q [0x2c37ba0002417,0xba0002d29ba0002c,0x47ba0001017ba010,0x40f720002c05ba0,0x10040fe2010040f6,0x2048080fca0002c0,0x5ea0002c05aa0081,0xc63720002c63ba00,0x1c6df9710040f72]) (q [0x480847ca0124c03,0x6a0038005ea16090,0x5ea0021005ea130,0x9005ea1200803ea1,0x2008036a0002405c,0xa00009a5ea01004c,0xf6a0026005ca0029,0x805ea1001005ea00,0x10c05ea0210c056a]) (q [0xcc4fea0000857,0xf90000925fa00008,0xc9e900009adea090,0xb004ea0018005da0,0x37405ea130b004f,0xa0037005ea00001b,0x1fa003e005ea0000,0x923ea000095dfa00,0x15dfa16008037a]) (q [0x604c032a098a003,0x6a000a0036a0304c,0x36a0304c034a090,0x407790010403790,0x600407390080c3f3,0x9030040779030040,0x7590080c11790000,0x411790080c115900,0x41159098040779]) (q [0xb0aafa0009456,0xf90000189f900001,0x87f9000b042fa000,0x4856f90000141fa0,0x9856f9000015bf,0xa00001f7fa001141,0xcfa001781dea0007,0x42bba001141cf200,0x1781de20e8541db2]) Z Z Z))
def p11u2d4:=f0 E 9 736 45 (N (N (q [0x80237f480004011b,0xda40001038dee200,0x1545af90000042,0x2d7c800000e16fc4,0x120b0b5f200090,0x245af900000462df,0x88004a0216be4001,0x2010b5d200048085,0xbd900094042d7480,0x400216ba4000901,0xb79200120085be9]) (q [0x2,0x41602c5000160118,0xcc80001038dae200,0x2c6db90000034,0x8ec800021a04564,0x8010d00ee200000,0xf007f9000f00203b,0xc80000021b7a4000,0x1f7f200178041,0x15900000027dbc81,0x5e0101dc4002f13,0x806c4000020007f9]) (q [0x1002,0x40802c5024084301,0x4281204010070409,0x2008030a0481004,0x181024080211e08,0x4804010064400048,0x10058a00000484cd,0x5000d8021b6a4002,0x5010dbd200010046,0xd69000240436e480,0x436686a400021b,0x23b9200000d917e9]) (q [0x4827d5000000222,0x7a40000012a7d200,0x1280856e90000005,0x1db50000002847a4,0x1447d200100,0x856e9000014002e,0x5000000284fa4002,0x6010add200000540,0x5aa00054040ed100,0x2557a400fa01,0x6d400010045769]) (q [0xc,0xc0208ac800660106,0xda400004080ff200,0x4080407790000000,0x38fc800000404764,0x2037d200003,0xd80372000000238b,0xc800080104564000,0x400836d200020840,0x372000103201b100,0xce800d489a0403,0x62404030640342]) (q [0x3,0xe4019900000013f,0x5a400004c806f400,0x3084035a000f832,0x135000181900ca8,0x60c80694001f0,0x380272000540c019,0x9000320e00d88000,0x64c806b400031c80,0x352090183201a501,0x87c190092a02060c,0x806940026864034a]) Z Z) (N (q [0x600,0x40e059884c020702,0xd84000e00816e200,0x81c7f71000040e,0x2ab88004a0b02ae4,0xb00816e200528,0x2c0ab90002c02059,0x8800000b5e6e44a0,0x20d015d200060046,0xf39000180237bc80,0xc011bd64000400,0x8dee2000009c6fe9]) (q [0x2,0xc360199000120b00,0xcc8000b4a0066400,0x580447320001016,0x199000140103dc8,0x4010380ee200058,0x803320600802079,0x1028040103d88000,0xa0081ec400010380,0x362010040e03b082,0x4040103d08000b01,0x6c400058080322]) (q [0x80af5000080201,0xfa49404010064400,0x2028036a0200802,0x3b4880080200d88,0x80c010064404030,0x80342020280401b,0x1000080a00d88080,0x20080ec2000d8080,0x36200000404cf500,0x23dfa4120401,0x68409020080322]) (q [0x2,0x41401ad024040101,0xd64009501006c400,0x1980807e9000cc14,0x1b50cc040101da4,0x1200ff200120,0x40779090100401b,0x1000080a00dc8080,0x20080ee200000489,0x9ea00000007bfc84,0x8120401628120401,0x62400120100332]) (q [0x2,0x44201ad000121900,0xd280009140069400,0x49f790002402,0x8ac800120106da4,0x730088ec400060,0x447320004c0223b,0x1000007200dc8000,0x11180ee200049840,0x33200001be01b900,0x65fe4000019,0x837d200000059779]) (q [0x380d7480000f006,0xfa400000683fd200,0x5a9720000002,0xc4bc80000ea00de8,0x2100944f40041c,0x94034a0020d5e01a,0x9000012700da8001,0x200940f20000004e,0x179000000270ac80,0x1052400d28008200,0xab6a40006084033a]) Z Z) (N (q [0x1200,0x80205b4800480215,0x7a400a601015d220,0x20080ae90200802,0x5b0800044c02fa4,0x12f7d209020,0x80b89120100405d,0x4894043102ba4000,0x2009bbd20001004d,0xd69000840e056c89,0x40207029c4240103,0x814e23d0081c0a71]) (q [0x2,0xc0203d8800001500,0xce8000b030063400,0x580407390029416,0x199000160128cc8,0x3d058066400058,0x639320005416019,0x9000001500cc8000,0xb009966400058180,0x3320002c0c018900,0x1601484c8000b09,0x8064400058040731]) (q [0x482,0x80401a5000120a00,0xd2812020080e9209,0x100447420038004,0x1b1000480215fa4,0x243000b9426160,0x9004ea000900403f,0x4801080200da8002,0x405006d424010040,0x769000240401a500,0x1300200d28000401,0x6c4000610c052a]) (q [0x600,0x802039c80802030f,0xce40c020080eb202,0x80c11590000802,0x8ac84c040101da4,0x40101836d200010,0x41b69000280403b,0xc800140101de4000,0x500ef2000080c1,0xf7900000020fbc80,0x802031d5c4000901,0xfb21204808034a]) (q [0x43e3a9880002081d,0x5c40001040eaa200,0x8347571000041a,0x3ab08000016227e4,0x120b0adf200130,0x5856f9000002c08e,0xc800001606fa4001,0x600822b2000b0041,0xb69000002a72d900,0x27fe4000004,0x823b200000241be9]) (q [0xccfc800001f04,0x6e400000f8233200,0x18201fd90000c10,0xfe4800000864f64,0x3b023b200000,0x201fd900000100fe,0x4800000817764000,0xe00df2000007c1,0xbb900000001c7c80,0x380306ba400000f,0x8375200018341fe9]) Z Z) (N (q [0x1000,0x80205348f4040102,0x9a41802008165206,0x10040b490500802,0x5b4800140102da4,0x2008fed200128,0x854e900080042a7,0x48004c02153a4000,0x2008aad220048080,0xac91302404056482,0x4040102d24008401,0x15d226120080ae9]) (q [0x9,0x4160199000001500,0xdc8000c058066400,0x584c03620002c02,0x3b8800001b00dc8,0x88ee4000a8,0x40f320584c02079,0x1000160e00cc8160,0x10380e62000002ce,0x3b9000000015dd00,0xb01ee4000b78,0x80664000005403b2]) (q [0x500,0x80203b4800140201,0xda4000a0080ed200,0x2807690100406,0xfb4800040107da4,0x10183ed200000,0x41f6901004063ab,0x800c20200d88000,0x20088ec400002780,0x5ca000240403e488,0x120200d28004d01,0x6940906008030a]) (q [0x900,0x802513500000b700,0xde8000200942f200,0x1004b1790903004,0x1950480c0200d28,0x200a3ed206098,0x8034a000481401b,0x5000003d055e8000,0xc050067400030280,0x35a000283201b500,0x260a00da8240200,0x80ed200208080379]) (q [0x3,0x20d9c8000c0106,0xde4000600836b21c,0x80c1a69000043e,0xd94800020806da4,0x1040369201018,0x341f6900070020d3,0x4800180106ca400f,0x836d200030041,0xb6900018020da480,0x20d07da4012f00,0x836d200098041b69]) (q [0xc08ec800002801,0xfe4001d0980ed200,0x98a007e90000050,0x3f4800001c00be4,0x3037b2000e0,0x41ae900074020db,0x4800720106da4000,0x3037d200000181,0xbc9000041a0ff480,0x1306fa4000010,0x80ff200000011bf9]) Z Z) (N (q [0x2,0x80205bc80004011f,0xde40012010a9d200,0x1300854f90000802,0x2abc848120202b24,0x4c0901015b209010,0x40b590901004057,0x4810040102dc4002,0x701017d200001300,0xbf9048100405cc80,0xc00202b24400200,0x815d225010040a69]) (q [0x40e0db88040e0306,0xd84000103836c200,0x700407710000406,0x2eb8801700103d88,0x1039c6e200000,0x1c11d9000000e7ef,0x48000015076c8000,0x7006e400003840,0x372020040e03b882,0xc020701dc4000005,0x80ff200058040779]) (q [0x302,0x80401a5000c60a00,0xda800001e82ad400,0x4e028036a0003014,0x195000142800da8,0x14006d400030,0x28034a100080203b,0x4800820200da4180,0x20080e52020080c3,0xf29030080203a480,0x401045a4040101,0x8229200010041149]) (q [0x4,0xc0403f4800040106,0xfa400000500ff200,0x41ff90004804,0x3f48008c0201de4,0x2300ef200010,0x4077900008061fd,0xc800040304764000,0x1023b2000100c1,0xbe900000040df480,0x307fe4000000,0x3ff20001004c969]) (q [0x1,0x80208ac800500101,0xde400060980ef200,0x304c07590004c02,0x8ac84c500101da4,0x280080ed200030,0x4c0769000182603a,0x48002601045a4001,0x3008229200000041,0xb690007002033c80,0x21f06ce4000104,0x36b200000700279]) (q [0x7,0x42a01990002a0600,0xe4800000a81b3400,0xa8181d920000002,0xccbc800001901fe4,0xc80fd2001c8,0x180759000183203e,0xc8000c1901f24000,0x60700fa2001c8041,0x159000740208ac80,0x20807f64000104,0x3f9200008205dd1]) Z Z) (N (q [0x44605b880000e502,0xbe4000410815f212,0x20040a710004836,0x57c800360102dc4,0x1213815d212048,0x100ab90481002059,0x8800c00202b64240,0x200815d225010040,0xa79090080205348f,0x40401029e4180200,0x8167206010040b59]) (q [0x40e8fb8830260103,0xc8800280081ec406,0x98040f42000541c,0x199000180e00cc8,0x607006a400098,0x380362001040207b,0x8830020701cc4020,0x70187e62060081c0,0x751000040e08b880,0x40e0304544000103,0x822a2130081c0761]) (q [0x20,0x80401a5000012800,0xda8400c01006544d,0x6008030a0000802,0x71b48007c02009a8,0xc3e010049420030,0x8034a0601804018,0x5018040e00d08000,0x200c56d200318080,0x36a000801401b500,0x7a0a015a8180a01,0x6540003008034a]) (q [0x481,0xe60191024081b00,0xc4800090d8066400,0x889f90000004,0xa9fc800000261fa4,0x12010add200130,0x856f90000004aaf,0xc8000000557e4000,0x2008aef212160080,0x26a000001401bd00,0x180201ee4000601,0xfb2000100411d9]) (q [0x3,0x2089c800020807,0xda40001040bae200,0x87c11190080c10,0xfac804060807d24,0x203040baa200090,0x411590003002088,0xc800020864d64007,0x600822b200008201,0xf5900004100fa480,0x24c0104564000104,0xbab200008205d51]) (q [0xaa2b7c800002522,0x3e40000108adf200,0x4888f9000008a,0x155d00000152f6a8,0x450a83964000a9,0x781da2000002a439,0xd0002a43074c8000,0x744fe200000058,0x179000b042013d00,0x2401159e4004507,0x4e4002f0380362]) Z Z) (N (q [0x901,0x802052c818320102,0xd640c19008169206,0x70040b51000a002,0x5b480024011f9e4,0x2a8a9f200000,0x8454f900048022a3,0xc8482c01029e4001,0x20b0a9f200130585,0x4f90002442056c80,0x9e02be4240900,0x814f2001308c0af1]) (q [0x40e08e8800020706,0xf8400000700fe200,0x81c1159000040e,0xdb480000f400dc8,0x103992e200108,0x40f520038c0207b,0x100000af00dc8000,0x103942e2000081cb,0x1710000002adb900,0x2a0c00cc8003e00,0x81ce40c030040f12]) (q [0x8061fd4800040304,0x7240000010239200,0x100c1fe90000004,0xff4800000307fa4,0x3fd2004f8,0x8034a000025402b,0x5000040163da4400,0x200944d400418080,0x34a002dc0401b500,0xb700da8000200,0x942d20001004b169]) (q [0x209,0xc0203b8800002113,0xfa800001380ff200,0x1380407793c01002,0x3b8800f02700d88,0x5806e400048,0x10439a0002408019,0x9001440400cc8240,0x9020066400268100,0x332048100c018902,0x4081300c88120400,0x80e62000002c0332]) (q [0x304,0xc1401a5018260e00,0xd0800210080ef200,0x51b7900000be,0x1bc800005f00d64,0x5b006d200091,0x40279000640203b,0xc800320101da4000,0x822f2060c8040,0x759030640203a481,0x81c0101d44000000,0x822b2000087c1139]) Z Z Z) (N (q [0x20,0x203bc8005e0201,0xfa4002f05006d42f,0x100407690000140,0x57c80000fb02be4,0x2607015e200000,0x540bb9004001c057,0x88002a0e02ec4000,0x740be200108040,0xaf90015402053c80,0x4201029e4240c00,0x8147212030040a79]) (q [0x15,0x403f4800a80a00,0xda8a8020080ed200,0x61d790012402,0x8ac800920106da4,0x76006e400060,0x4cd3200004cc03b,0x880000f500dc8000,0xc0081e6400098040,0xf62000040e03b880,0x706fa4000103,0x8aee200003c80372]) (q [0x100b,0x401350013a0200,0xd28004501004d400,0x6008032a0002804,0x1b5000000a00da8,0xc0100f5200030,0x807c9000080208e,0x4800140201fa4000,0x500fd200010041,0xfe900000020ff480,0x400201fa4004601,0xed200010040769]) (q [0x1,0x5001b100008011c,0x5c40000008e2e200,0x200411710001002,0x8a8800080106dc4,0x400836c2040d8,0x4077100000421be,0xd000001b01fe4001,0xb0080ef2000906c0,0x3720003036019900,0xe800dc8001b09,0x806c4000d8040771]) (q [0x601,0x8320185018141900,0xd2800068f006a400,0xa818031a030f81c,0x1290002a0600d48,0x2a060700624000a8,0x180312060181c018,0x9018320e00d08000,0x976f20000004b,0xb590304c3201a500,0x182800ca80c1314,0x69400030a0034a]) Z Z Z))
def p11u2d5:=f0 E 8 435 54 (N (N (q [0x18040,0x137524000005004d,0xd690008402070294,0x40025058040a3100,0x2941601028c4003d,0x58040a31000002a,0x102cc4000005804,0x7f310000016015e4,0xc400060c8046f490,0x3004011bca4000,0x6010046f49000001,0x4011bda400120480,0x85ac900080120216,0xb240000420085ae9]) (q [0x20,0x8175440000008345,0xd610000002070454,0x400000081cfd6100,0x2071c5c40000,0x81c45710000000,0x1115e4000005804,0x4571000000001115,0xc400000580411510,0x160106d84000,0xb0081c4531000000,0x207114c4000b0081,0xc11110002c020706,0xc8400000002cfda9]) (q [0x24080,0xa00c481204010040,0x71100090080101cc,0x400001280888e900,0x4002223a40020,0x100456690000014,0x204724000000028,0x11c900000520200b,0xa40000148041ee90,0x607f24000,0x281fe9000000,0x2677a400000107,0xc1189000008c0204,0x52400001480806e9]) (q [0xbe0,0x18cd440000208840,0x27900018141901d2,0x400060c8041f4900,0x540c0101c440000,0x1800411310000002,0xf1758400010f820,0x1f19148040608079,0x2400010f8201f090,0x28060807d24000,0x10f8205d11000c00,0x20304444000000c6,0xc115100000520104,0x164000c008201f19]) Z Z Z Z) (N (q [0x80040,0x11f9a40000050087,0xf6900000000a1fda,0x4002001004546900,0x13c0202b244009,0x10040a4900090c0,0x202b24008401004,0xa69000984802153,0xa44004010040a610,0x404c02ba4400,0x9020080a89048100,0x40102c0448040100,0x40b2100000484c02,0xea4000c01004dd29]) (q [0x40e1,0xf04444000c0081c1,0x111000040e0807d0,0x400130081c114100,0x20706d840000,0xe0040e71000040e,0x1f06c84000103820,0x1b41000700207069,0x84000c0081c1b210,0x18020706d04000,0x70041151000002,0x60e01d8400000700,0x41b6100000021f17,0x4c40000180040731]) (q [0x140,0x30fce40000030280,0x7590000014030456,0x4000005064076900,0x260a01da40000,0x500c1b690000000,0xa06da4000000028,0x77900000180107c,0xe40000030041f590,0x40127d64000,0x48280759000006,0x60a01da400000202,0x807710000000123d,0xfa42409020080302]) (q [0x1,0xc0fae400000e07c1,0xaa900000380307ba,0x40000000701ee900,0x4201281e40000,0x9c215490000002,0x708254400000a8f8,0x232000002a1900c,0x880015030f802120,0xf8320e00908001,0x5030640302000000,0x25d07d2400000097,0x60f51000540c1300,0xc0800002fb680349]) Z Z Z Z) (N (q [0x48040,0x1151a42409010040,0xa490901004010298,0x40000091300ae909,0x24080202a241204,0x10040b110000140,0x202b24400c01004,0xa29100180401029,0x240063010040a690,0x801401029a4003,0xd050080a69000000,0x40153da400630500,0x40a69000007a0a02,0x9a40000050054f69]) (q [0x4810040,0x101c040024020280,0x32212010040101c8,0x4000902008030200,0x243dea40000,0xa29c90000004,0xd047624000001005,0x916900000a80a01d,0xa400000099811510,0x26606d84000,0x81ce151000000,0x2072ed4400002f80,0x40f51000016c0103,0xd8400004b8040731]) (q [0x48040,0x1281a4000000028b,0x17900000040146da,0x4001220808026900,0x8021f04464000c,0x100411190001826,0x201d24001c01004,0x669000003802009,0xa4000c010041b290,0x18040106d24000,0x60280739000001,0x4010456400000500,0x41b6900000240a01,0xda40000001041579]) (q [0x8a1,0x5008c800000a9780,0x322000a4020807b2,0x40000050201fc900,0x6001046440000,0x700cd90000038,0x606b2400001c818,0x1b49000000c0e06f,0x400000e0041ee90,0xa4060807b24000,0xf8201f89000005,0x20807b2400002302,0x1f4900000007607,0xf240000000c01199]) Z Z Z Z) (N (q [0x540c0,0x102c440000108047,0xe79000004201151e,0x40009108040a5900,0x104201029c40000,0x1086c0ad90004836,0x1029c400001089c,0xae900024082102a,0x642409020040a310,0x90300401028a4240,0x6010040a49000481,0x401029a400001e82,0x80a790004804011f,0x9a40000000287f79]) (q [0x98480,0x215ba40000120280,0x7690000004011c5a,0x4000002028076900,0x270080a00c880004,0x100471610000004,0x11c584000401004,0x114100010140201d,0x8400000202807610,0x80107d84000,0x80f7e9100240,0x80200c08004d0200,0x8030204810140200,0xc080009020280302]) (q [0x24081,0x900c080009020a00,0x30200000080127cc,0x4000902004713100,0x12011c4c40009,0x200411110002408,0x106c8412040d804,0x711000002402223,0xa400120100456690,0x380200ba4000,0x2811d9000000,0xa06fa400000000,0x91be900000380201,0xba400000007004e9]) (q [0x15,0x488f900000002122,0x3e40000108045679]) Z Z Z Z) (N (q [0x2c040,0x101c840009058080,0x3020000016011b4c,0x4000000290027900,0x8013edc4002f,0x1380407610000004,0x13eda4000017828,0x76900001d401029,0xe4000c108040a390,0x13201029e4000,0x6108040a59000193,0x2010296424060c80,0x40a4980818320102,0x92400060c8060749]) (q [0xa01da40000148041,0xe6900000180107ca,0x40000030041f4900,0x140107da40000,0x281f690000802,0x1f1d484000200820,0x754100000020f1d5,0x840000000089fc90,0x907f24000,0x10049f49000241,0x40201d2400000482,0x8074900000120107,0xd2400001200889e9]) (q [0x6,0xd009e4004d020640,0x30200000da04009c,0x4000036804707100,0x208655440004,0x3b00411110001002,0x807d0400000e010,0x271000700801069,0x8400000d80471710,0x360104544000,0x59571000003,0x60106d8400000200,0x62171001e04e0101,0xd840009020840312]) Z Z Z Z Z) (N (q [0x2c020,0x3044440000058041,0x1110002c260101c8,0x40000058041b3100,0x2c020306c840000,0x58041b210002c36,0x101cc4000b4a004,0x73100010160101c,0xc400000582803320,0x2c040101cc4000,0x20081c1141000000,0x20707d8400000a80,0x803220002c140200,0xc880000058280322]) (q [0x1380,0xa01da400000500c3,0xf2900000142801da,0x4000003028074900,0xa045a40000,0x500c11490000000,0xa04524002901004,0x66900000140201d,0xa400001480802690,0x30040107ca4000,0x6010041f49000a40,0x203079a400000087,0xc1f2900000020807,0xd2400000500c1f69]) (q [0x700c0,0x1069a4001c030041,0xa49000181c0106d0,0x400000e0041e6900,0x30020d07ca40006,0x8341f490000003,0x1a06d8400000e04c,0x269000000c1306d,0xa400000304c1b490,0x4100f1d504001,0xc008347461000002,0x416223e400000088,0xc115100000022306,0xd840000004f80279]) Z Z Z Z Z) (N (q [0x160,0x1894c4000005804e,0x331000002a0600c4,0x80000058051f3100,0x2a1300c880000,0x58a003220002c0c,0x1300c0800002082c,0x33100054160101c,0xc400000a80407310,0x2c0203114c4000,0x58044531000000,0x203114c400000000,0x445310002c0c0101,0xc440000058041131]) (q [0x8021,0xf04424000c010041,0x1090000802081750,0x4000c05008072900,0x280401045240000,0x1002807690000082,0xa015a4000a0100c,0x3f2900018140201d,0x24000a0100c11490,0x140204524000,0x60280729000001,0x4010452400000000,0x41f6900000c60a01,0xda40000001041569]) (q [0x18260,0xa01d240006098380,0x7410000050010452,0x40013008205d4100,0xc13045240000,0xe0043e390000038,0x10416400000e030,0x239000003806009,0xe400000e01802590,0x18320106d24001,0xc0087c1a29000700,0x2080692400010403,0x45d4100070020307,0x9a4001c060041a29]) Z Z Z Z Z) (N (q [0x1,0x500cc80000058040,0x73100000000b116e,0x400000000045b900,0xb046640000,0x2c1ba90000016,0x1116c4000000004,0x45b1000001601046,0x440000058041ba10,0x1601114e4000,0x44539000001,0x6010446400000580,0x41b2900000160128,0x4c4000005804b131]) (q [0x2,0x9013a400001480c1,0xee900000001f07ea,0x40000000a41ee900,0x800401281a40000,0x1004e149000f804,0xe00908001503008,0x3020000004012ed,0x24000005008b1690,0xa2c5a4000,0x10059d6900000b,0xe0200d2400000036,0x8036900080820200,0x9a40000010041149]) (q [0xa4020,0x807924000c008201,0xf0900000ec0107d2,0x4000a008201f4900,0x140807d240000,0xc6011510000060,0x10446400fd00820,0x5c51000300208174,0x4400001800411510,0xc0020817444000,0x180041111000041,0xf1750400000c80,0x4114900018261901,0xd240006098a00749]) Z Z Z Z Z))
def p11u2d6:=f0 E 7 126 60 (N (q [0x580471310,0x2004453100,0xb010044521000,0x100445210000,0xb01004110100000,0x58041f21000000,0x5201002710000005,0x2008026900000000,0x28fb69001204108,0x40a110000000902,0x87e6948120401004,0xa010000001e8294,0xe69000000100287e,0x69000000318287e6,0x9801204010040a01]) (q [0x150580411110,0xa804111100,0xb008201f01000,0xb0980445210000,0x9804452100000,0xb098041101000000,0x58041b210000000,0xe02c023100000b00,0x8881b21000000008,0x881b2100000b0082,0x1b0100001c05804,0x1a21000015058041,0xb210000000a8041b,0x2100000b030041b0,0x10000000d8044531]) (q [0x5804fd210,0x5804bb1100,0x5bcc0331000,0x3cc03310000,0x597c031100000,0x5ad80321000000,0x580445310000000,0x445310000bb05,0x80444310000005d8,0x2c02310000005d80,0x444310000000a804,0x4531000000030044,0x5110000000580411,0x1100000b00888111,0x1000000008881111]) (q [0x4010049f010,0x120401004710100,0x9010047101001,0x2040500807010000,0x902028070100000,0x9020041f01000024,0x202807210000007,0xf808026900000000,0x2991690000004b8,0x411110000004b80,0x41b2100000018004,0x1111000000180041,0xb210000004b80445,0x31000000058061f3,0x1000000058061721]) (q [0x3190414690,0x31828114900,0x29060080229000,0x290300802490000,0x14828066900002,0x9060041e29000029,0x30041e490000001,0x4828026900000006,0x281f29000000000,0xa414690000000302,0x81f4900000036808,0x269000000000287,0x16900006d0200802,0x6100000002028716,0x100009c020280721]) (q [0x6d0481002310,0x40d8049f1100,0x1c060080229000,0x1c0300802490000,0xe028026900000,0x60281b29000000,0x910414690000000,0xe028066900000000,0x701469000000030,0x281b490000040100,0x49f1100000902028,0x7110000151f0080,0x2020000300100411,0x100000010104146,0x90000000002a5369]) (q [0x1482810490,0xfd18004101100,0x15180041111000,0x30008201f010000,0x150304c070100003,0x98041101000000,0x33a4025900001c0,0x3064024900003000,0x8201b01000006748,0x41a490000150300,0x41b0100001c06004,0x1e2900001c030041,0xe490000000e01826,0x490000043b0041f0,0x10000009f8100271]) (q [0x1482810c9000,0x151f06402020000,0x99804bb1100000,0x9a17c0311000029,0x306402490000150,0x3004451100000018,0x41f210052010f8,0x201e090000290500,0xc104900000a0f820,0x1f09000030008881,0x11100520c008201e,0x900002905004104,0x900000c050201f09]))
def p11u2d7:=f0 E 6 8 52 (q [0x290602,0x8100900150304c45,0x100000e03014290,0x148301429da09,0x200802010009020,0x2871010000003fc1,0x4690000002901469])
namespace Cp10u3d6
def R:=m8 B p10u3d6 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d6 i n:=f4 jb ok
theorem a0:Q 0 [0x8000231,0x8c444d80000880,0x202804522054510,0x1000046201188,0x89b0030012006d10,0xc8cc054400000900,0x88110d9246220000,0x48d000462011888,0x1410400004804408,0x86c9231100003088,0x20282212285451]:=by decide +kernel
theorem a1:Q 8 [0x50466040,0x9a0484400422842,0x8009101000000940,0x545014480502c10,0x2492000000411008,0x18000609b08889,0xa82028412120b1,0x1800030883200808,0x102054410010088,0x340486d10a8000,0x6500000004c05]:=by decide +kernel
theorem a2:R 16 3 (p [0x440010140229102a,0x288000090c022268,0x46d10a0800001203,0xc2b98000a059145])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d6 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d6
namespace Cp10u3d5
def R:=m8 B p10u3d5 p10u3d6 19 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d5 i n:=f4 Cp10u3d6.safe ok
theorem a0:Q 0 [0x2482094,0xa820b2494158d424,0x143a8a0000601203,0x180452186184ce8,0x8a2816750124104,0xa54105924a0ac509,0x2482875140000012,0x30192030c26346c,0x9022800600009018,0xc06486133a36481,0x1400004400900080,0x295a0174006022,0x288a200000090186,0x1304c0c30c90d920,0x4500000009003018,0x64060309b11b4428]:=by decide +kernel
theorem a1:Q 8 [0x10a,0xac0019001506001,0x8a0b214b114401,0x80002400186090c0,0x6456c90a08000000,0x480640440496090d,0x9265d21c44229248,0xd5242524948ec452,0x6512292a12c90d0b,0x2c54116904018000,0x2406030192184ce8,0xd920450000000901,0x80c02290186131a1,0x14520450124104a5,0x4100124800b50900,0x9010509208252a01,0x2515002d40090105]:=by decide +kernel
theorem a2:Q 16 [0x24001b3c38c1,0x21861910d8982d92,0x1410000010044000,0x5ac803a45064265,0x119050280000480,0x880d30429a4f0c94,0x572467d97873443c,0x6110004468442,0x4cbbc3a515dd19f7,0x405e10070000c844,0x3211428019199787,0x95f96bc69450c8c,0xc82c32c8078d2b21,0x3b2c2e803cacaa33,0xc8000002400c324,0x618198219204500,0x11002400000281,0x48804000c0598924,0x4600000254803000,0x8430002430991085]:=by decide +kernel
theorem a3:Q 24 [0x3000048003,0xc12180c8ad92141,0x93a060004,0x997407c6c0229174,0x3630828030000480,0x30090d836260b60,0x90a0800000048064,0x4404960900414cb,0xa43000000480d80c,0x2256030c2624005,0x2045140000012000,0xc30c90c30c08980d,0x9204500000009420,0x180659017480d30,0x140b2a00000024,0x2032c807809008,0xe0d8d92656192808]:=by decide +kernel
theorem a4:Q 32 [0x2200002,0xd88a0c86408c8243,0x33196456510945,0x2d54484d20a6c14,0x5682922420175920,0x80005580,0x540001114500,0xc004808a6085349,0x46f2515c919f6409,0xe93c700600009000,0x6186486066036481,0x1400000024000c80,0xa43003405949244,0x12740040640,0x5218000a5098401,0x800024001b0138c1,0x21910dcc16c90a08]:=by decide +kernel
theorem a5:Q 40 [0x1908864,0x228001919914f14b,0xd4b1a514323320b0,0xcb267e34a194ecb0,0xba06f2b2a8cc3200,0x800052033101,0x194522a124800000,0x29080c808800a8b0,0x500208aa8ad66000,0x93a000880952e,0x8178088c22008299,0x7436000001100001,0x6c45011904860331,0x9645651088000011,0x4000c80320880044,0x8244c44020000008,0x52033100110cc,0x6510915010400032,0x65001d01902241,0x2346c902490e3219]:=by decide +kernel
theorem a6:Q 48 [0x8a44,0x949aa52a92240cba,0xc14571415c124924,0x14516122c9051611,0x5d82c265d45159a2,0xc874b0a22caa8aa8,0xa880000044000081,0x6c65000b20205020,0x3319365651000000,0x400019029640fe20,0x190202006510dad9,0x2281000000400033,0x20b1844006598194,0x885b0ac800000088,0xb5903788a019,0x1020067465948ac,0x200440683214,0xd246dc916f0467d9,0x14f2443c00008800,0x2235045045d1b7a4,0x5bdd19f740fe1037]:=by decide +kernel
theorem a7:Q 56 [0x8000558000a80002,0x228a0001100144d6,0x240221110006807,0x440242a008040201,0x88046051a890080,0x1008800040480d1,0xa000221801a0032,0x428a0e4c11b70786,0x13299221e0100804,0x21d00ac61201000,0x2011850002011940,0x80479651550aa49,0x242c8924a915d510,0x294362074aca313a,0x29a80912126a9446,0xc18091212eb0515c,0x15415c1204924859,0x1251522c56206292,0xd5567114cc454041]:=by decide +kernel
theorem a8:Q 64 [0x20004,0x201800208278001,0x80600010121b44,0x2a00000000000000,0x90000b05000,0x400000120,0x160a00000001a0,0x15600950002228,0xa280681480680902,0x40c0d00e2200221b,0x4554a86006800880,0x552145043dc104f0,0x7862b3d93c800820,0x9e00200230290008,0x44001a024368854,0x10413c000c03,0x88000121b442a]:=by decide +kernel
theorem a9:Q 72 [0x160b05828d40a1,0x142922ca0de8022a,0x429316285890a6c5,0x8a965161228a0ee2,0xc245161111120160,0x85100a8252e4e5a,0x77d515e506f9417c,0x510f000184419084,0xca0822ee4e916f7,0x515dd0675415c000,0x2201088050088180,0x2886c0399601940c,0x3220b00e658da846,0xcaa82f82bca8aa21,0xe11000000480030c,0x11480c3033041140,0xb228000886130021,0x485141c98236e0a3,0x784ca649e3800800,0x8008090440008051,0x800880d10a000410,0x4223240100020,0x1460001012034428]:=by decide +kernel
theorem a10:Q 80 [0x800,0x231008c444d9d29,0xe2cb7403d927f769,0x6000024680023100,0x8c440a082e94f165,0xba67ec93fbb83014,0x1198100200804057,0xf1601c514f94cdc,0x507f141dc0000411,0x85840b080d27f3,0x69bdd3374419dd05,0x7000010006112444,0x443a4ff8dafba66e,0xc81fba06e0000246,0x803088222221d27f,0xc4efdd14f6405dd0,0x7924145161868b0,0xc3649451619a125f,0x141fd10679b5860a,0xccd082c575903f98,0x566546121caeb202,0xf114228428009209,0xa200210504715962,0xd2e53cf141fc5077]:=by decide +kernel
theorem a11:Q 88 [0x90c06d101b,0x478042250644c4e,0xac80000121801a68,0x6249927864883921,0xe8847d3c8000002,0x406c10e060085b01,0x86566000281b4514,0x12006c10e00,0x430c0609cc005b0a,0x2800008004000c00,0x300a8a26e4d116f,0x6515d175f2443c00,0x88002604611102,0xa2092992ebe48a79,0xaf0f088780a08cc0,0x8013409088002857,0x8a0de2d2e54af15c,0x3c510f0000104402,0x60001826c694c,0xda5bab5e893fbacb]:=by decide +kernel
theorem a12:Q 96 [0x1,0x80002406030c1218,0xc8ccead92141000,0xa00c80881945,0x828364cc74544900,0x1004405a0016a,0x4506590c84ea0232,0x8ac820000000a43,0x8034c4ad90052,0x9828000000a00c80,0x401944ce58292a2c,0xa6c0a89220890bac,0x112144ac8b2b3252,0x40a06a9000000019,0x4001019182801001,0x45360505d09dcb50,0x48601113620,0x6c11e30496c90a08]:=by decide +kernel
theorem a13:Q 104 [0x12492922,0xc912948ec4526512,0x292a12aacd0bac84,0x115d040000886115,0x4c0a05127b247d,0xc912fa423d5e5248,0x591251132555324c,0x155543dd541fc441,0xc563ee4f20000240,0x301000310acb268,0x279a83f8843a225e,0x4f2128a05aa8909a,0x4169828ac2922805,0xd648228209aa4201,0x59429a06a0564210,0xa00000010180186,0x62a0040a0115b0a,0x80000012030186c9,0xc02226256c90a08]:=by decide +kernel
theorem a14:Q 112 [0x248d490b224,0x92a4576456a42b28,0xa6e3a8caca311400,0x2000c224888887,0x49ff13bf74cdd902,0xf7425c0000012740,0x4064609008a64d4,0xcb299c900000024e,0x800064256ba12e02,0x23088228a6514120,0x804b500205249445,0x50445090baa90a,0x4045041354840201,0x72406a0564240402,0x8114504d54504064,0x169828ad0d60acc0,0x2ea82410096a0040,0xa52d14242eaa4290]:=by decide +kernel
theorem a15:R 120 7 (p [0x800040022,0x1805659372688,0xb7b28ae8b8c93c70,0x1044088046044,0x5349746dd516f646,0x7d9719278e00c000,0x12030186090c0646,0x6756c90a08006004,0x4001302309911514,0x494c97192e3a409e,0x13c7491a92164494,0x548b158ad4a3a8c4,0x5424900001000046,0x20118889b3a53c59,0x6e80fb24feed2c00,0x120300c8c1200,0x8088809299c90a08])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp10u3d5
namespace Cp10u3d4
def R:=m8 B p10u3d4 p10u3d5 127 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d4 i n:=f4 Cp10u3d5.safe ok
theorem a0:Q 0 [0x30c02400030c03,0x280088c301106466,0x408cba1965129177,0x5659000000128a00,0x26401680b5414a,0xe94dd3d80d46ea4d,0xd9f755f324926b28,0xa0c3619f7164926b,0x8c1419a1058b1190,0xb628ec50600c582c,0x16199916177575dd,0x5d660a48acb29249,0x252425649205294c,0xd095814929342564,0x4a15940c2590dac2,0xcb0d0436b0a48292,0x492000085a832832,0x91b0049249042909,0x51d02eaa3a16165,0x51d0b208944a4925,0x2425640a055a8156,0xa862b30309352252,0x93425125ac2b2a12,0xa8cd61758e820b58,0x5241000000945000,0x10440b4042a0a57,0x6d1dd48f01a27bb1,0x1eee3faaf9000000,0x945000010440b404,0x2a0a576d1dd48f01,0xa27bbbbeee3faaf9]:=by decide +kernel
theorem a1:Q 8 [0x30c0240003,0xc03280088c3320b,0x220232e86594cbb,0xab2c892493594506,0x1b0cfb8b24935c60,0xa0cd082c588c85b1,0x4762830062c160b0,0x8af575dd5d660acb,0x29249242c84ac924,0x90b4a84ac900d292,0x12086d68a3b09ae6,0xacbb1d6457591860,0x18601218618600,0x8cc82d1219030c36,0x58192186c0b184c,0xe8d912817417a8db,0x6d8104987600fd80,0x9c105cfc92dec03e,0x8acf04d666364160,0xb27101709da00000,0xc01008050a000302,0x1e3004644368044,0x6088d2a333186440,0x1c03966321da3650,0x1caa844018600001,0x21b26c6030030c80,0xc30c0c8500c0d801,0xc61952809891d849,0x249625368dd65892,0x496a436b6a9d8914,0x806b201c9624eba0,0xb8a3b0eacc3ab299]:=by decide +kernel
theorem a2:Q 16 [0x940008024035140,0x49be913d3bfa0474,0x5e2a63be4000003,0x280020000a868040,0x201008a08d644513,0x537cd44f351607e0,0x6e8a2c277b000000,0x48006020000148ac,0x314d8d4df35166,0xb5396c03d148f379,0x880180130c,0x3098013022a25f64,0x9ec955f2557c0600,0xeaecc00000221800,0x8603008643294d25,0x37c9e49e494580dc,0xfe148f0000009450,0x13200b405aa0a,0x574a6e9ec06a3752,0x6ecfbaaf94824904,0x920b04cc5abaa1a1,0x3a82493a90493a94,0x15a1927750928484,0xcea2a492ca14a486,0xa7522dac8b6916e4,0x1c3500d22d8b8a9,0x884cd6b202f14272,0xdd5d761aa9171171]:=by decide +kernel
theorem a3:Q 24 [0x443000098600,0x980c201412fb26b,0x5c962f2557cda9f8,0x7960004000240020,0xa5a02000629b1,0xa9be6a279a8b2d82,0xfa2e336d60000009,0x8000295a00301,0x3144513537cd4,0x4f3517882ba291f4,0xdec0000000128001,0x40064006a,0x280937d227a77f40,0x9eba62a63be52092,0x412482c13316aea8,0x6846a0924ea41009,0x275248649dd42492,0x8484cca2a492ca14,0xa486a4522daca148,0xb7200e1a8d58ac0a,0x45b171521356588a,0x1396c349d5d761aa,0x9161161000000480,0x404b000c04000c5,0x363537cd44f35165,0xb02745166f200040,0x240020000a5a02,0x629b1a9be6a27,0x9a8b2d80fa2e3379]:=by decide +kernel
theorem a4:Q 32 [0x180000,0xc120060010890000,0x90c34c2027864ab7,0x9305e4e0c0610f0d,0xcf80402000000465,0x6180230446c0105,0x1a19000c01cb3194,0x800a243191394a,0x282a82c020000009,0x6486006494249,0xe19305e4fa0fb7a2,0x87eef200c0001200,0xc064860928493c3,0x260bc97ff07dfd10,0x7701c2ba49235490,0x9492523b11299448,0xa0a84a245955e1ab,0x5eae0d560fe13b9,0xf5419c0000088042,0x201428005a30c8a1,0xf8077a3214020223,0x220ee11641bc654e,0x25ad51a2aaab0679,0x5184c61100000048,0x6110180c9120642b,0xa4f0c93ff2511c9f,0x6db4f37992492514,0x506122c924971828,0x330b119051450612,0x2c16122aae8b0c04,0x5261a2bb05245659]:=by decide +kernel
theorem a5:Q 40 [0x24001810af,0x480d3003240a84f0,0xc9477253fc1b7f44,0x25cb7c8000002400,0x1b05781921861869,0x824a124f0c947725,0x3fc10d7442fc07c8,0x44009000000a5,0x6ba14e0108031214,0x937866a3b9a9ff88,0x679a16f884780000,0x4020004650018606,0xdfc0b6d09f00ef46,0x50223021b00a218e,0x30a080884705fa36,0x1b485baa712c65a8,0xa084f56010061800,0x121801a2186008c8,0x94481a6095a4f0c9,0x5472551c94ffb5a5,0xcde76d9945d27667,0x57aa4b3816a82f3,0xae85392f86e5ef6e,0x4b4ff09f69731a37,0x8c30000002430c30,0xc0119905a2432001,0x8619203618198264,0x6481146db6c0824c,0x3b6c12e082c10592,0x5bd836890c861359,0xe2590593884784ed]:=by decide +kernel
theorem a6:Q 48 [0x1b6,0x59ed9104d576d966,0xa6f1203c20f910e,0xf0596c3ff3a4b05d,0x2031590d10061800,0x220150221102d01,0x1008ca006d0c7186,0x1910ef151c41bc22,0xa9c4b1941b2948a8,0xc26308edb6c0e24d,0xd937b02d94493690,0xf7d4d2890c3bc934,0x878873b28a36b2cb,0x6d16515491188d94,0x594496ea0c9b5f1e,0xdb42dd1a4864b2cc,0x283218ad06430000,0x48003018105a40,0x6184c00c902a13c3,0x251dc94ff05a5d1e,0x9c3c8000002406c0,0x6c0b0324069801a2,0x4ad27864a3b929fe,0x486fa2d2e03e5249,0x24a484ac924b121b,0xea284ac913929212,0x4ac9614950926484,0xac2aa296c0000012,0x1b02c01a60361101,0xa6192b49e192f2e4,0xbdb93eb384e0346f]:=by decide +kernel
theorem a7:Q 56 [0x2,0x430180d82bc20044,0x69821498af25b7c,0x9477253fd9ba7379,0x600000c11008450a,0x440c086b8c0119,0x905a000c33374e01,0xcb3190a191990586,0x59218d2b213b2bb2,0xaa191b02c6000000,0x486186c17e30c8cd,0xa6c6000c3048618,0x64436260b6485040,0x300004800361270,0x325304942497cf25,0x1dc94ff0447d1107,0x1dac01800024001,0x80c90c1250925f3c,0x982f27760fc3a21f,0xe03b580000044000,0x85a9128109028244,0xd3c301c17d32ff48,0x8bd373eabe382082,0xa28a209a698c105,0x145668824334db43,0x3c144121e221e0d2,0xec283418036058c3,0xc00090c30c30186,0x90d82fc61919a14,0xd8c360d8c3221de3,0x4c5b077196c90a08]:=by decide +kernel
theorem a8:Q 64 [0x402002,0x20119400804020,0x230a08088043a02,0x69570d008c2c02b1,0x8cb28a1302b00800,0x8040230b00040201,0x1008ca00402002,0x118501100a363a0,0x11b5d45840200001,0x80400280002010,0xca0040200040a0,0x220118146c240dae,0xa2c200000040a400,0x1034a0000000800,0x80ab000088008,0x900002061451400,0x804020020020119,0x408800100a2f3185,0x11008440978c0a3,0x61a011858011a594,0x52d8040088440440,0x517984402a04422,0x2211008a032110c,0x8453b09001088045,0x81100a82b4c22000,0x90c001b057840,0x184404c10a4c579,0x2dbe4a3b929fecd4,0xf9bcb00000608804,0x2850022060435c6,0x8cca000c300702,0xc6428646c1104695,0x9089253b2bb2aa19]:=by decide +kernel
theorem a9:Q 72 [0x2004448c00,0xd154064ad2609c98,0x7f26f5c1f42695e4,0xf292752052a90b22,0xa8d4964034807295,0xd4234035900d0a0,0x33600d02ad403145,0x701d446cc01a118b,0x8aaa4b23524a286,0xa05646a54a468b21,0xa8156aa56468a134,0x8cc54a55a280c070,0xd40ca45c64122892,0x4820446454a49294,0x998228b151282c2a,0xa2b42582c286420,0x17591d909094502d,0x64484ca4828ad051,0x202eb1284512f156,0xdc5f45f477d3144d,0xe7205160b0582814,0x7690a0388b685912,0x140725c50b2aae0d,0x50460a26f25c6006,0x1d8c651d8b298ad,0x16522ca5249650a5,0x24353a92ca148b70,0xd86c3500d62b2448,0xb0d33140acb11427,0x2d90d86aa45c45c4,0x8040040230b00,0x201088001008c280,0x88043a0141386804,0x616004632ca2e231]:=by decide +kernel
theorem a10:Q 80 [0x46400005a3004665,0x5a00030046160001,0x643630a1944a2a54,0x51159340230c0000,0x80c30c30b46c19,0xb40030c220032206,0x5328a4cba3315964,0x162492514582c905,0x8a8b31162a2c5459,0x48b28ac568ae2b4c,0xf69a33aad55d5e55,0x49c924928a28330b,0x24925c60a0cc2cd2,0xa28a0c2452dc164,0x2282ecc2c3211418,0x8a4c14104321900,0x23202d185a30,0xb46c19055219000c,0x1c6b18580065915,0x719128a95d159546,0x6010000004000344,0x19235434982726,0x31c1f4187fb5bfcd,0xe4000002200042d8,0x8d4c86508c864066,0x982701c63d32ff48,0xa7d30ff089f80000,0x2d0c8b432800004c,0x5a35adfe21dc8d28,0xa00b46b5362db451,0xc654b24b5a8ad522,0xc3489fcb6c30ae2d]:=by decide +kernel
theorem a11:Q 88 [0x110c00030042,0x186c8680124a64f2,0x4a2393c9bee369f2,0x4924a28a0cc29b11,0x90585b945158b0c3,0x452dc018b05988b8,0xba93985c65b88a78,0xb4b24b985a6338a0,0xc534d94db6522a28,0x8000004400085b11,0xa000cd304e038c7a,0x65fe9177a61fe115,0xf49240a452164a53,0x29201a01c4031643,0x68473156d22ef1,0x454ca5149ab55aa9,0x6507296696ad869b,0x6b04104145144135,0x104145159a2090cb,0x603b6d44121e22df,0x6d22ce8aa3371edb,0x6c8826a3b6cb3453,0x78b603d914d82f1c,0x9b75360ba726c564,0x3452496592164a53,0x292751a900c5a640,0x1a11aa56a5369435,0x4a55b489fab55381,0x62db0eb6b32956d2,0x63161b693d5a4936,0xb36b36b2a9223644,0x6231188c96aa0c9b,0x6d15fb6da4876db6,0x98e1a4f218acd643]:=by decide +kernel
theorem a12:Q 96 [0x2400002295ae8c,0x3a08a08c493390a6,0xba1b7545dd58fc53,0xfdd1a77465f14cf0,0x16864016865000,0x5a0db5bfc009da2f,0xe21d4b0c8b05a2db,0x467c016dad3e2d14,0x5a2d16da95ea98ed,0x232ea964962dd5d6,0x45b61198b4018600,0x400034586180234,0x5512068325692a2e,0x4a6792c9e0a7f84d,0x2bc9e76d99449476,0x670c7aa4b3816ae0,0x5bae8c392d45f94c,0xf59a7f8bfa5792d1,0xbd12894924a484ac,0x8140ab5028d48c56,0x606126a4949a1289,0x2d644c22b2a12c82,0xd61658030421d614,0x9040000022000030,0x4140880142044d2,0x99aa1e6f2efa6a2d,0x543f000200022000,0x43200806d0084222,0x4d299aa1e6c2b80d,0xffcd45aa95f24920,0xa28aac2455613248,0x28b88a8c05543f14,0xd67980c542729b05,0xb602aa578b4da29f,0x19751558caa8315,0x56883fc66509a24b]:=by decide +kernel
theorem a13:Q 104 [0x22000050b62,0x350059412a4d2580,0xcd28ae034bfa519e,0x91c7a51708d78a28,0xa2cb2ca2b1559456,0x2ab28a28b2ca1395,0xd14d15b7fcb0d293,0x14d9455751dcb48a,0x37e2b1b797175262,0xaa284edd556c9ae5,0xd4572c22c348d7ca,0x2b87997149248591,0x25112953113155a6,0xb0ada2b5545755df,0xd564f2da3384d55c,0x9e40000022001432,0x816a1900504893,0x515cde4d6580d19c,0xd94f5555c3219000,0x405a19168645a,0x33219b55219000cc,0x82c6110019103291,0xca6511596400000,0x200019918f88064,0x8190194919b52a2,0xf0ac7da9ff6b7fda,0x99e6f20000008000,0x3206641710103203,0x292336a545e158fb,0x53fed19fb533cdbd,0x800000200019918f,0x19880019819491c,0xa1a686e95178563e,0xd4ffb533ed4af379]:=by decide +kernel
theorem a14:Q 112 [0x249,0x242c89129244a889,0x5898a988982c2a94,0xd5e554996fd099ec,0x945f9240224a2a62,0x742c2022a5245240,0xa2c5297582c2a122,0xa908105850c840a4,0x760122424d6288d8,0x3009097582c15415,0xc48d1515c54bf17d,0x17d1dbbf8a39f391,0x4500582c145140ed,0x21407116d4d476a5,0xa50b4c97142d32c1,0x426021a0a39f25c6,0x601d8c45915a2c,0x1c8ac5649051455,0x6122c86c36530562,0x8ac524d155845863,0xb20a2922aae9ae12,0x2c265d4584d19c26,0x42ccaaa22cae8aaa,0xa331554924859124,0x91310310b1540e88,0xd90d8515e14bf2da,0x33c28b15b7f9bcc5,0x224a4d6295448197,0x582a82b89522a2b8,0xa97e2fa2fa3b77f1,0x46fe7324828a2c24,0x5920a2c22c54584c,0xba8b21c2caa8b0d3,0x4962b45715a5fead,0x19d568b158dbab7b]:=by decide +kernel
theorem a15:Q 120 [0x9205229242,0xc8ea4500d00d2880,0x62c561a8154d238e,0xad86da34e9188c05,0x571c5153294443d3,0x3294496818082920,0x5229242c94a6500d,0xd248062baa00d0,0x8d5348ebaca9b467,0xd698c05216936529,0x9a5072da8ca5334a,0xc5555a92cb24949,0x8c35028d46a54a46,0xc90d40a26d69f596,0x468a684d26ad921a,0x9935062d34c35030,0xd1713445c0168640,0xc84408808c08c00,0x8804011c650b6d1a,0xf168b6d16da32e2d,0x54a06d16866d4180,0x8102d16a243969b2,0xda88442200000110,0x40219b43211168c,0xc64d00003445064,0x643299580408159,0x40000010000040c,0x82e2001020040c9,0x22a63545cd58f453,0xfed4af4533cde524,0x9216449624169444,0xc5564a2256d15311,0x315aaa8baacb5533,0xcb69fe2b4af27949,0x24859122702d2250,0xa8984aa942513153,0x944c56aa5356f9d,0x5e4b7e8ad2bc946f]:=by decide +kernel
theorem a16:Q 128 [0x201100108804,0x2300002302452292,0x2ee4d958fb51dd99,0xa765466f20001900,0x24110021904118a2,0x2114917726eac796,0xd1ddde5d51c2cb92,0x4945160b05828a2b,0x161a2cc2b305660b,0x1d163a13c9b4d961,0x344f55b3bc3cc2cb,0x4804432222,0x440890c922ee4d,0x94bf69b2d971f479,0x379000000406000d,0x863c2000c22020c8,0x52545c96df2563c1,0x4ff6557c9e580000,0x20300066463c218,0x88083214d2545c9,0x6df2563c14ff6557,0xc9e5a49242c8928a,0x91553103148aa074,0x4e8a99c515cb697f,0x8a33e28b158ebd37,0xb000200012000012,0xc010816602c86c20,0xc481409a533543c,0xda4f2deecd71aa8b]:=by decide +kernel
theorem a17:Q 136 [0x220000040222,0x46048a45245d,0xc9b2b1f6a3bb3a9e,0xca8cdb5800000200,0x100232100008c491,0x4a1a4e4c14bf0596,0xa27b2cee03bd800,0x2200000a06030,0x1100001404b2612f,0xc7a16dc227851ce4,0x2200000402224200,0x1189229245dc9b2,0x97e5bf5944f65466,0xf200000088005022,0x1604b2612fc7a,0x196113c28e720000,0xa030442202211,0x14560016246286bb,0x93652ff57ab6513d,0x951ab7b000008022,0x4e848881141048d0,0x887726ea5f80d96e,0xf2ea27c2a3000000,0x4002000600200114,0x9148a44dc9a2b1e8,0xa3bb392e8eaf9b7b]:=by decide +kernel
theorem a18:Q 144 [0x92490b2,0x244a8898aac9444c,0x4568a98a2055c9aa,0xcb55965b47715b8f,0x93c8000002411002,0x3118400118922914,0x917627dda372dfac,0xb53b27b379492485,0x912252509462262a,0xb4d618b440ab08ea,0xcdfaac9e5b44709c,0x7793ca49242c84ac,0x89490a8984a28951,0x13095a2361ab4250,0x2a94d565aac9f0aa,0x384d07c9e5249216,0x4495311311a81462,0x91588188a89184a7,0xa8cb7ec3c8acf66,0xca78000004436180,0x30830c10c85a4c2,0x39337e4f24a4c06f,0x2f8c778000002400,0x20000ac4800c0400,0xc4902694d151a29,0x32dfa89ec9458440,0x804448400023,0x1245248bb93652fc,0xb7bb6513d9519b6b]:=by decide +kernel
theorem a19:Q 152 [0x1b6c13c,0x3cea9389781c4b57,0x38c64ba13098efe,0x4e06a2ef3e194d77,0xc968de0100800004,0x11df001185001008,0x4020460158c2402,0x8c2800023280,0x10239651550a8008,0x400461400080,0x40440c0a80100004,0x6140001194008d2c,0xa2aa010000008800,0x22020020080082,0x2013535d160745b,0x7d96df46b5c9e580,0x440010100100,0x301004501009a9a,0xe8b03a2dbe236df4,0x5c64f2c000002200,0x8008800808012808,0x4d4d745b7d13d88,0xdb7d13d93b300000,0x86458008c0000,0x38360140016da834,0xc08b6d500208b6,0x8155168000002011,0x22011000881000,0x8a48a4567726cac7,0xda8eeca8d9cd7379]:=by decide +kernel
theorem a20:Q 160 [0x40000,0x209078008c092c50,0x209038008c8818,0x1500008c28000232,0x8369651551550000,0x10290001581a500,0x40000040558,0x22002900002061,0x4514000804020020,0x20119408800100a,0x2f314044021103fe,0x8d868046160158d2,0xca296c0200006047,0x9e20080018000404,0x80d1248e4d151747,0x87094d14df379000,0x10302634802000,0x6002201589247268,0xa8ba23ef094d14df,0x36f600006c3ce064,0x860011861a000055,0x2885141c982a2e0f,0xc14df1594cde460,0x192186186008c8,0x9448c00d00192145,0x47bc12982a2e0f0,0xda683e4f20100800,0x411ef001185001,0x8040211008c0a3,0x6120100004614000,0x1194008d2ca2aa01]:=by decide +kernel
theorem a21:Q 168 [0x1008,0x400400402328010,0x821100020144501,0x1008440201451b0d,0x8c2c02b1a5945c,0x40206000d100401a,0x552885141c98,0x28ae0f0c14df1594,0xcde40c00180c90c2,0x60000aa510a28393,0x515c17cf0537c56,0x5337900000003000,0x9000148326115c1,0x1781ff09be0a7390,0x15000c40554182a0,0xd0110a8a00164b05,0x54515e4c568ae44e,0x43f2b4df1594d5bd,0x80401a0000d885c0,0xc90002a94428a0a2,0xb8313e0f0c14df15,0x9ecde46004406c42,0xe06032406800c521,0x450483c18470515c,0x1e1b4cf64f200c00,0x1b10b88060308008,0x804851414d705f60,0x90383a3e237d93b3]:=by decide +kernel
theorem a22:Q 176 [0x6c,0x6c4b000c90c00d0,0x6480c90a28393,0x545c124707862b4,0x1f27900000020923,0x8008c28001040000,0x288ca00400080511,0x40001194008d2ca2,0xaa01000000200230,0xa000010002328010,0x4614000805146,0xc008daea2aa011b1,0x2c0c00d00d80110d,0x885c01a0032428a0,0x94c123f04a60f0c2,0x706e4a3782091f82,0xa2098c11998cd34,0x120f05104c689ac1,0x84144131a209a6aa,0xcd66b85d15ba0020,0x1048fc000c001,0x308c00403000412,0x700004030000243,0x6885400000006000,0xc060240000a41,0x9308ae08dc09784d,0xf0539c8000008008,0xac0d280000002,0x100001100,0x1012000040c28a28]:=by decide +kernel
theorem a23:Q 184 [0x90000,0xa05020100680b3,0x12409a9be6eaf9a9,0x9f892f9b4ff8dec6,0x361e7100000c,0x22180100090a2829,0xae0e4c1517062bc4,0x6fb2796301800361,0xe710000443003400,0x2428a0a6b8393054,0x5c18af11bec9e581,0x80030192184c0001,0x54a214507260a2b8,0x2f9e0a6f8aca66da,0xc0000d895c0c90c2,0x60000aa510a28393,0x545c17cf0537c56,0x5336d606000c0648,0x200d00002a94428,0xa0e4c14570493c14,0xdf159ee9bd820a20,0xd8dd04c688309a88,0xfb8289a6345e60c2,0x6a20e2684d86c385,0xd09ba00000206049,0x6900400080440002,0x240689247268a8b,0xa3c38507d14df379]:=by decide +kernel
theorem a24:Q 192 [0x30c,0x110c0080818600,0x8051230c15213209,0x41f252bc941f252b,0xcd697c7918020000,0x24300461802015b0,0x401a020006242a2,0x68f7a2cb4533e154,0x7452bc9e40000880,0x61068012479c92,0xdf2463cd0af84b5e,0x4905145861a2c30d,0x92514586684b5c52,0xcf44b1e6d6182b33,0x420b15d64afe6159,0x95184872bac95bc4,0x4265327f267098bf,0xaac27f6d91061376,0x4412af2a7cc82f3a,0x53f9d2974496bbf6,0xcee3e4b4af31b4b9,0x47a37ac914921642,0x5644a053ab0a8a25,0x12a22612b446c352,0x30914a1d51df5798,0x5cbc9fed9f6d9104,0x94706f02086d5041,0xc0b871a4ee4de33c,0x990d33d66f6e4cee,0x3e8de8de00000090,0x245600800180b2,0x31298d4df374bc,0xd4cf2d84b9a8b579]:=by decide +kernel
theorem a25:Q 200 [0x40001902964afe20,0x190202006510dad9,0x2281a4a70b2e90c7,0xb507ed45bb4b0000,0x88000005921c44,0x6426501190502a9,0x2980f25e919fa6ff,0xeda7f36f60000009,0x42001806592b7480,0xd3000140b2a12532,0x5964b4f8283f6a2f,0x1c18000004400006,0x4b5d22002002018,0xb21b004050a0826,0x94cd519a95e030bf,0x35c6af2000000832,0x110b080058409109,0x2482dd41f752be9,0x697652bd9e5d5180,0x200014b253e3,0x880488888488c91,0x40d283e5b71fa5a5,0xed4afb469e919700,0x49d000659297,0x1824111010b048d4,0x1f35c7cd4afb52bc,0x10cfa42dd249246a,0x260b0d40a4924502,0x6abfc17109947c35,0x9e5028d52d409a1b,0x86da34e8196ab4d5,0xef975988219e8196,0xcaaa2e3971449681]:=by decide +kernel
theorem a26:Q 208 [0x90c220,0x362f70322501a625,0x2b49e1925de4a239,0x28cf697f80f90000,0x480180d8bdc203,0x184d8c4852747c9,0x6df253fc92e74401,0xc07b34924929212b,0x25925892ef514256,0x24169138b9d6ca63,0x16c90a4ab095a0ed,0x6c2c2296c0000010,0x880118004408004,0x5228a4522ee4d958,0xfb51dd9abf674bcd,0xe40000012000c032,0xc8cd2034c000502c,0xa848fb928ee4a7f8,0x37ff692fe37b0000,0x4800000522b004,0x4030164000c536,0x3537cd9a73533cb6,0x1ae8b8cde4000002,0x200003025af01440,0x2232008081410694,0xcdabf35bfc076fe8,0xa2cde40000010642,0x2004600110200114,0x82a12482dd29bb4,0xba7d6507d945bacb]:=by decide +kernel
theorem a27:Q 216 [0x1249029d4859294c,0xa4035900d201c2da,0x86a11aa54c54a713,0x1ab55331808eedc6,0x52ad14d5d5a01008,0x1194186008c,0x111b004146864004,0xc01cb319400800a,0x24318505d44e5a8a,0xc20b00800000240,0x6032430034c4a4a1,0x24f0c934f2519c10,0x2744d1c07c803000,0x480c0603243099d,0x4942497cf27d2519,0xc101f44cfc07c800,0x40110168085a91,0x219650212240a786,0x365d28cf4887d20,0x2ea9978000011008,0x44028501102d1864,0x4d1c03bd190a0101,0x119133f08b266e34,0xa8d2a9c4b43b468a,0xad265f2a3eeac23b,0x6db2209aeec60fb1,0x7f8264f8901e4de4,0x4c7f629b25d29b25,0xd3498b987a200000,0x90c00d36206c5ee,0x64924ad27864a33,0x93e8201e898380f9]:=by decide +kernel
theorem a28:Q 224 [0x4430,0x26040d8ddc0b512,0x152132893d9291e4,0xc7792aae032ffc79,0x221841804292,0x490b926de49b3d25,0xeea9bba49242c891,0x29214934dbd44944,0x48b2ab498292abed,0x56df5723cb69fe2b,0x55f2766000000900,0x826ce052002b020,0x301000310b6da69,0x7a337e8bbf96cbb,0xd148f27900000048,0x289b38401008,0x80802214104d2073,0x4f66e4796cb9d155,0xf276720914492410,0x22322a5241554998,0x228b151282c2a0a2,0xb1ac16143402eb23,0xb212128a05ac8909,0x94905158510bac4a,0x1147fc5658be8be8,0xec0bc535f9c81458,0x2c160a051da4280e,0x22da16448501c971,0x42caab03b411829a,0xfc9718011d8c651d,0x8a2ab15a28be8b29]:=by decide +kernel
theorem a29:Q 232 [0x24925245922,0x5291d88a4ca24525,0x425559a17590822b,0xa0aa535546a8db9c,0x798784d16adec000,0x12740040640052,0x18000a50984d299a,0xa335276a2d13dd38,0x300000040d0884e8,0x8110161124514897,0x4f6eaab96cc9d948,0xf679754692490b22,0x492a4576440a5118,0xc45332b28c45627,0xb2db3be263f8a478,0xac71e91af0000004,0x9d00101918240101,0x1099c91a7b359dcd,0x557b523d110fa4cb,0xe4924145155848aa,0xc264564145c45460,0x2aa1f8a6b3cc0653,0x60b6c055718b48ac,0x71e0328ec5b61c3a,0xa6fe2d28887c2650,0x9a24b00000088022,0x2a0003026ee91002,0x50a08269ecd5573,0x4f6033073523d5e5,0x2492164494449a6d,0xf11a81362915569b,0x11b21b0a2bc346e5,0xb46785162b557379]:=by decide +kernel
theorem a30:Q 240 [0x2282,0x9ac410885340d40,0x880a00148bc5f45f,0x45f47608e29abce4,0x4514135914101524,0x145686a2ea942291,0x38bab17563b03f14,0xe3c0000032800203,0x2002a0c002011417,0x42d632c9a43e6eac,0xd467b40dd130fd5d,0xec0000022001000d,0x1440222a0080a14,0x104d299b58e6b7f8,0xcd1cd45abc80000,0x206844008c08800,0x231244c04174a6ea,0x4cb7eb28b64f6ea8,0xc000800088004003,0x244004405d020285,0x4134a66a8cd9670,0x199f9ae357949248,0x591251522c562062,0x92d5567114cc4540,0x41c4a65b51e266f8,0xa2c567ba52682410,0x96a0040a52d1424,0x2eaa42908538a383,0x7f0d5e1af8eea739]:=by decide +kernel
theorem a31:Q 248 [0x114,0x104d62100422406a,0x44801400291b8be,0x8be8be8ec13c5397,0x9ca0904025a80102,0x924a228028222848,0x5d5485210a714707,0x3e1cbc1371dd4e73,0x2491452490760411,0xa0031220208d0b48,0x947605b44b50b489,0x6cba815950e7d0b4,0xa848ec5320914492,0x41021322a5241554,0x918228b151401416,0x1510d60b0a1a2805,0x964764240a2c160b,0x5028ed21407116d,0xb050224280e4b8a,0x1501da08a16992e2,0x8022a1d8c65d4515,0x58ad145f458ea492,0x53a90b23a914806,0xb275201c2da86a45,0x52b654a98a8e92ad,0x54cc5030d24776e3,0x1d4c8a72e9900000,0x402200464200011,0x8922a228bb93652f,0xcb669eca27b358e6,0xf292490b22352889,0x88d8818858aab598,0x8d8cb30a2bc297e5,0xb46785162b967379]:=by decide +kernel
theorem a32:Q 256 [0x2492,0x52290b252994900,0xd00d2018b4c80342,0x354ab697c74a22a5,0x289d7ab55aa96506,0x2da2b71eb6b32964,0xe9d5a00000110000,0x18105a4400400426,0x4008102820d41f35,0x466a57bad2e8a579,0xbc80000024000002,0x91580200d0100031,0x298d4df3735cd4cf,0x87a66a57abc80000,0x4406c06c0b01120,0x60a9002042041283,0xe4b8f9295e4a5780,0xda5d5e4000001203,0x20000a356008034,0x49001892b4d2473,0x5966a6796c37d14a,0xf279000000886c0b,0x309081b0026046b,0x4ddc2a42441306e4,0xc779380e4a5780f0,0x9e146f4924859122,0x49494251289a4dbd,0x444ac4c54c44c161,0x54a6aa23ab7ce5b7,0x9709c77928de0000,0x9004000c040201,0xa4d9c000c0402003,0x10b6da691f9a88e8,0xf25b7b74701c946f]:=by decide +kernel
theorem a33:Q 264 [0x400,0x440020019220022,0x2e8101428209a53,0x35466cb380cf9cd7,0x1ab6b00020002200,0x3027be91001101,0x643604050a082694,0xcd519ae3018839ae,0x356d6000000a4203,0x2022002a2c140082,0x2aa2b59ba5375476,0xa2d93da293c4f5c0,0x12740011012a,0x5d3cf01118440105,0x32e86dd29b2cbc43,0xdd941f6696ea2c00,0x8000880000c8004,0x510d8020285041,0x694cd659ae30187,0x7a2e336d60000011,0x8005b1101909d,0x402050ac8349ec06,0xcef48ebd278f4a47,0xab7b000000521019,0x80015133960a3a,0x7b759ded48f645bd,0x13afc4efc0000012,0x7400c8012a5d3b71,0x80c227507d971fc5,0xa5d916764e9dd947]:=by decide +kernel
theorem a34:Q 272 [0x180110000c20,0xa6924ae49fb927df,0x4893c27be0004000,0x2400000291580220,0x2c800c5363537cdd,0x4f3533cb623e8b8c,0xdb5a49242c88d4a2,0x262362062162aad6,0x623632cc28af0a5f,0x96d19e1458ae59cd,0xb580000020c80012,0xc9f780cc4000cc0c,0xa451869a1ba545e1,0x58fb53fed4cfb5c6,0x6dac000800088001,0xc80201b40210889,0x34a66a879b6b01ee,0xcd45aae300000041,0x9000240662000652,0x3632cd304f0c63db,0xbbb61fed719b6b00,0x88d00002d880,0x6404190c8663219a,0x4a60350fb77fed71,0xdb49e6dac0000012,0x300c800a4300340,0x4949264d24f35966,0xa33da0ae89e3d37b]:=by decide +kernel
theorem a35:R 280 4 (p [0x1000000a25be1004,0x200800810a09b93,0x3581d158f651dd16,0x2f27960000008004,0x144b7c2008040,0xc004028209b933,0x581d158f651dd155,0xf279600000110c06,0x4c30004c08c222,0x504bec97192abe4,0xaaf9b74f0f2c0180,0x2406030192184c,0xea4a124be793bb25,0x19c105f44f9c076b])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u3d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35)))))))
end Cp10u3d4
namespace Cp10u3d3
def R:=m8 B p10u3d3 p10u3d4 284 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d3 i n:=f4 Cp10u3d4.safe ok
theorem a0:Q 0 [0x640000c11008,0x759400032306460,0x110230881180501b,0x209d0ca74334bcfe,0x93d9cde2f4bc3e99,0x9fd305799f3817b6,0xd81461376d99db06,0xc462301e773ac92d,0xe7e4b3dc4bde2e4b,0x787c15e0aef3e76d,0xb6041249db607138,0x36ae06d249780688,0xcd51e334bb8cd16e,0xb57fd6d98fcf200c,0x30000110c3000013,0xc30c19180c04c0c,0x12a2551e49ec957f,0x92aff252673663c3,0xca492496b2c2522e,0x803d24924754ec25,0x67416900d292c250,0x8e2d59671547e297,0x78da4df16bbe2cc7,0x99f34f2082082c82,0x8822b54105105104,0xd04862311a209aab,0x200705d119a2b31c,0xbcc6977e526fcb5,0xdcc7d385f200c010,0x5830c00000a0,0x10c8c1100a346002,0x2122008c2081aa8f,0x352ee6abfcd57f9c,0xdaee6b73c57ca492,0x496b2c2522e801d2,0x4924754ec2567416,0x900d292c2508e28e,0xacecd59663a99343,0x78aa3f14bbc6d26f,0x8b5df1663ccf9a79]:=by decide +kernel
theorem a1:Q 8 [0x600800002c18600,0x5440646088051,0x2010022100408c20,0x81a5334f66fa6f27,0x3499ac2715f29249,0x25acb0948ba03749,0x2491d6950959d05a,0x4034a0ee12847147,0x567633ab31d4c9a1,0xbd5967129e27b8da,0x8f149e202f99f34f,0xa28a28aa482c0001,0x42228440529a8030,0x228524515288582a,0x510b25954a6a1499,0x2aa8524594570585,0x288582c245408b09,0x16123b1d8bacb2ad,0x66a3bd4000502314,0x5b28b451d84d4eea,0x685b008d0ee9d45d,0x659528877a8a2a51,0xec76a5a50ee983b,0xc50b48ee5098ec5c,0x54aead699ac285a4,0x77284c7728ac7729,0x1da998ee523b801f,0x1426284c5145165d,0x6534586554586509,0x8b08a88a88a23151,0x9446284e536568b1,0x4945672aaca3bc52,0x4264b14515cab0f9,0x4d14995514994262,0xc32d22932e229328,0x4c5c65a47748ef11,0x6994262e3284d525,0xca1335e7284d525c,0xa135402e28a28a28,0xb2cb29a2c32aa2c3,0x28ac554514544546,0x516534b68b149955,0x1490992c58511459,0x6594d14995514994,0x562c23b098b2d229,0x28ace5c59418a4cb,0x4eaeeb88aeca1317,0x19426a92e5159a6b,0x9456a8ce509aa027,0x246648cc924924d3,0x5555519921b24864,0x90c92592e335b66a,0xd535aa1b21aa333,0x19249a6aaa86d519,0xa0e86486c03e0172,0x427f32552590e264,0x86c26ab84c643899,0x20b158cc86300001,0x86022000186006c0,0x20304008c028d190,0x25e7e49ec978b92f,0xf2668e735bf96f9]:=by decide +kernel
theorem a2:Q 16 [0x492492d658,0x4a45d04ba49248eb,0x4a84ace82d201a50,0x77094238a33ab3ab,0x2ce253c4f71b51e2,0x93c40ef33e69f75d,0x477a8ef51ddbaaac,0x774eaab1de3aaac7,0x613d5563bd477a8e,0xedd591d823cb6087,0xd5d1dccf57666c27,0x1d84f58677aa3fe7,0x6239da3fc76039d9,0xce765bd4e73b69ce,0xd1fe3ba47748ef11,0xdd23b99cce163ba6,0xd03f8ee999b0c778,0xccc0ee3ba6d618ec,0x278b0c7733a791dc,0xcf1618ec27881bd9,0x66db6d66d4db283b,0x566ca0e955dacdac,0xda067cd817d905da,0xdb6416db6fbd2c88,0xd902bdb2311813c4,0x79b6584e0347fdad,0xbb5376b6ed4dccdb,0x6c3a5e733023ccde,0x76e0c01861860008,0x8618618002618618,0x2201848c30c1100c,0xc461820812fb24f6,0x4f24abfc9e4d5739,0x6fddb6d91061376d,0x91d082f02f6441c7,0x320bcee75125bec9,0x6a7f58bb71c96a47,0x31ab9de7cb006180,0x886180c001061,0x8608805123018221,0xc304102551e4a5d,0xc957f92aff2536e6,0xb17cb7c800000004,0x61600000011850c8,0x230002328191994,0x32194436998cc65,0x9a551f4a5dce6937,0xa517480fed4584f9,0x4104164144115aa,0x828828826a0c111,0x88d104dc5901b82e,0x88cd1598ca6633df,0x2a3e5266376fc2f9]:=by decide +kernel
theorem a3:Q 24 [0x6ba8ef51dea3bb,0x75558ee9d5563bc7,0x5558ec57a8ac77a8,0xef51ddbab23b06f9,0x6c1afaba3b99eaec,0xcd84e3b15eb0cef5,0x47fcec47acac7603,0x9d9ce765bd4e73b6,0x9ceda63b998eedb4,0x7748ee91de23ba47,0x6aba4774da03f1dd,0x333618ef19980bc7,0x74dac31d84e91d84,0xf1618ed574a0c76a,0xbc5863b09e263008,0x40000008ca00402,0x100844428d9a105,0x800800118105a980,0x23020b1410010c82,0xbd64d8d4e39a8b3,0x526e6a2c11e06745,0x1613e41041051751,0x4d2410415e880d1,0x419e69209f44106,0x3aa4b05105f82df1,0xa610582e069c7e52,0x6f0345821c0be8b4,0xbbd8f9c0bdb6c0a3,0x9bb6cce8416b3d8,0x36231180f3b9d649,0x6fb259ef959392d2,0x6c276fbbcf992490,0x5145061229309924,0x160a09a0af985266,0x54362ab30aacc28e,0xc50665414e292892,0xe614472a3280e222,0xb7d8acf62b49b4d7,0x1e8ff02b8030c000,0x44364d8c0600098,0x618602308cc481b0,0x29c011cc3403b44b,0xec93d93c92b27252,0x67302796fd006180,0x8861800009810,0x4f81860c8d312060,0x261a09292fb24f64,0xfa4f24a4ce6c2787,0x9000000008c2c000,0x230a190046000,0x466416a20998cc65,0x9a551f4a5dce6937,0xa517481fed4584f9]:=by decide +kernel
theorem a4:Q 32 [0x4,0x924828a28330b0d9,0x24160a0cc2932190,0x514506684162a336,0xb0c1599859854654,0x6593609bec267b69,0xae3c27caad5ce13e,0x427e8000030c0440,0x30c04c301b0c36,0x58100c100c01180,0x5123204bec93d92d,0xc727927939ab9cb7,0xe80000002011a514,0x8d28440001,0x8c801180231904,0x6844845d547ba977,0x7526e734dbbac5f7,0x58bf2be400000008,0x80c300009861b02c,0xc26186c00981184,0x60a7104a097d92a7,0xf25bce4ac5c95239,0xcdf0f0f2f6db6441,0x549c9bc8e2706f60,0x412706c4609fc03c,0x33351198cd38e33e,0x467ca2d36f47f613,0x9ad2ee0000000000,0x203a02202286ac8,0x32000032000,0x4067580020332c01,0x271d54d24dd319d7,0x4d037c54c77c8000,0x43a110880900030,0x874220d0006908c,0x248003948088a66,0x2a9088073c853bab,0x2c96d38f1b49b96d,0x8ce5be996c1af534,0xbb80f90c80001822,0x100eb280006460c,0x8dab368088118440,0x8c0280d904e8651a,0x19a568f49ece6cba,0x5274a8be9613ccf9]:=by decide +kernel
theorem a5:Q 40 [0x2090c02000000900,0x4020164860180aa4,0x300800000a580200,0x20180b2000629b1a,0x9c735166a4dcd45c,0x6fa68b8cde410410,0x5145104d24105144,0xd243603067828824,0x354660a2c90e1755,0xd86cc69c731a4dd,0x169b773bb9dd068b,0x31f2000412180402,0x100048020100804,0x14b0069258060,0x2a8cc020101831c0,0x2014602a9ac02003,0x14d8d4e39a937351,0x66a2e37d345c66f2,0x820acc145144134,0x9041451441219a48,0xcc060f705535828b,0x2432d80d50582cc6,0x9c731a4dd169b774,0x3ba1d06e385dac10,0x4105145104d34105,0x1451048669a33a41,0xde0a2090e1318309,0xaa90c86634e398d2,0x6e8b4dbbce47e834,0xc3b0ef6000010080,0x24010400014b004,0xc04044221100a,0x356243600314d8d4,0xe39a9373536e6f31,0xbe9a297737918000,0xc30110000c30130,0x2360101820046014,0x68c812fb24f64ac9,0xc94993c9cdbee5be,0x402010000004802e,0x8cc021100c055198,0x402080002915802,0x305780018080018,0xa6c6a71cd459ab8f,0x35171be9a2977379]:=by decide +kernel
theorem a6:Q 48 [0x1b,0x6db328ba4edb320b,0x4d855f3bb6672a4b,0x39505e75d25b65c9,0x6f5f683a57c969e7,0x6dab9cc7cb659b6d,0xb59b59b486c86e98,0x6d66d66d0a7e6c28,0xecda4364174b2236,0x6d1188c872389b20,0xb01c6edb5369bb50,0x6b309b6eda4964ba,0x71099aed35804020,0x46506180230,0xd91a19000c011810,0x5a830008c082d4a8,0x98480c27e6f0cd67,0xf9ad1737db571e88,0x4dd57cedb6c88269,0xbb03821e0e097926,0x82b3c8e093d2e9aa,0xb08fbaf87eb45dd7,0xee6d71e117657b0f,0x9006180000486c9b,0x180c00d821e10186,0x8aa240c302912021,0x49e192caf251ce4a,0x4bc9f446aff37d49,0x62436894921644b1,0x21b5924853544806,0xb25145142544af0d,0x54efaaa2f55b6f1b,0x4a7b4d8be6fa9249,0x2c899458924965a5,0xa5448a4b2260b144,0x4c7568ca01c75505,0xa363ab1e1e29df8d,0xa57f1a5e210755b7,0x3e9f649241451418,0x48a4c36494c160a0,0x9a43985266841720,0xa28a0cd083fc5266,0xd6182b33421b15d6,0x46730a8ca8caec46,0x6c137d84dc6d3593,0x84f955f4c27c84fd]:=by decide +kernel
theorem a7:Q 56 [0x8804,0x6428000c0867c004,0x640003320119905a,0x140c191a5642953b,0x29b4f0e94ef80d2b,0xf4a79ed573dbd355,0xfbb6db2209a4e0cb,0xe549d830e0e0d924,0xa3966a843f1a692c,0x67c319a8bc66c7ff,0x529e8ef7bbfbc800,0x30c02400030c36,0xcb8400d861b02c0,0x480d300c8d154034,0x89e1929df252be4a,0x79c90c788d5ce73f,0x40000000480c3000,0x6c187080d8160664,0x4c06c22026194a4b,0x65c97af92c7f25c4,0xe4ecd97c39cf96b2,0x3524921644806b40,0x51a2a28d4a226236,0x1a4c2da88070d514,0x48c3c387d85b6f1b,0xf61e98ad3beefa30,0xc00000090c30c300,0x46c890c800603320,0xb480da60002c82d2,0x5427864b3fc94af,0x929e7055cf6853f1,0xe76db6041261db60,0xbf820857d6615724,0xb60e0d84d6781042,0xee4e216fa71b1f0f,0xd4afd8d3ce1675bf,0xa3bc28fef200c30c,0x30002430c30c00d8,0x2be101860c8d1544,0x8c3004654a240982,0x44f0c94ef92a2f25,0x45e4a79c46ae737d]:=by decide +kernel
theorem a8:Q 64 [0x121824304104145,0x14486086cd541058,0x20b0566087bd141a,0x21b05a243599a636,0x4c60828a21b44869,0xbf1821b355b55ce0,0xa2b305c4c10daac2,0x6e0ba3305d2ab159,0xcd7134487b6db22,0x9a6edb06cd3410b,0xfe4710e1097ea5d3,0x611992f864b4affa,0x94f59b9dd06e5ff7,0x9006c0b186180012,0x1861860301921b05,0xdc69a14d8c3021b1,0x860662d849c64942,0x49e19295f27d27d0,0x7a68871ce7ced967,0xb6441355d81cb307,0x10c901e0f3e2d877,0xf52033611998d96e,0x634afeed29edb743,0xa0c37fbbb5a28dac,0xb2db459455244623,0x65175125ba48ced0,0xebdb485bd1a4919b,0x2cb0f866b4afe0d2,0x9ec30e7b0e90e6b0,0xd3a28a28b2cb2834,0x486ca0d121ba2b45,0x1659477b29b44168,0x372fb2b391fa882d,0xd1588c2ce8b28344,0x38e830dfb21b74d8,0x6bd121ccc22e8d2c,0x34dd0c073374c613,0x35b0c34eab41bcf5,0x6ca0c00061800121,0xb0180c90c00d3000,0x8d83601191280692,0x42327864a57c94a7,0x93e83d3453be73e4,0x61800000121810cf,0x8c111a6853630d80,0xd830e06486006986,0x4921193c327d25c4,0xe4fa0f4d14ef9cf9]:=by decide +kernel
theorem a9:Q 72 [0x402,0x1008341b18a4179,0x804102b4523e2105,0x872cac04c0068158,0x84402137981588,0x50a044e0d0880880,0x427db1330aca000c,0x4cc22e98c0213eda,0x558a68958998ec50,0x2b47b6310587284e,0x509ca1302b04105d,0x60bcd10446e88224,0x745e60ad1cdc4110,0xf83a34442e0a2088,0xfd148f82a2769828,0xfac148fa2c30523e,0x6facb7634523e0d6,0xda65b4523e0d6e57,0x2b69a47d148f8041,0xed80400400080402,0x88dc00461400402,0x10445e0107b6014,0x7b63025314272100,0x1008040288046500,0x201000230a02ec02,0x8e71d0085deba8b0,0x85d820820824b049,0x622710f828f6c125,0xb4c1041ed83db07b,0x68828f6c1c59b8a2,0xa3db61ba7bc1c5b,0x4c146160f6c1c5f6,0xcd51396c968f6c12,0x9a3fcb6d348fa3db,0x8844228885c0,0x44021100ca000884,0x4008805179844028,0x5088440288440328,0xc84422cc2c028f6,0xd3a280c22011d8ec,0x228f6c020b0d1b28,0x4e56984400001822,0x100a14008800e0b,0xb8c01c0b19000023,0x466441e850c8d8,0x323321b95909d95d,0x4eca6d3c3a542e03,0x4afd29e7b7a76881,0xd57eedb6c0a2493b,0x60de042ef89db038,0x3fe492ce05aa0bce,0xba4be192d42eeb4a,0xf92d3ce1f757398f,0x91b02c6000000486,0x186c1771a6853630,0x6032430c30d304,0x94249e193e9295f2,0x634e0f4d10f79cf9]:=by decide +kernel
theorem a10:Q 80 [0x9048a249208111,0x94a4a526608a28ec,0x4a28ec145684b002,0xa3a80bac84a4c8a2,0x2715c1e2aa7c5f45,0xf477d3144cf39492,0x40a352164a532900,0xd646c40388070d42,0x398a88072984c681,0x96a762304be81d29,0x56ca55a5b10fc6d5,0x3e5bf4b7e96fa625,0x74ef80f949259429,0x490d4ea4b28522dc,0x86e26386a01ac568,0x8998a0602b116d98,0xc80386aa45c652d3,0x10ba67d53ed3a5cc,0xe1fed3127c92492d,0x90eb28b0c345c63b,0x2492d8ceb896c49f,0x5861a2e31d9208e,0x43aca2c2692e1a2e,0x30e731968a3ba691,0x71a45c6522db3116,0x1099ae3b698f5c6d,0x171948b8c2631718,0x4c600c30000090c3,0x180182030c191a1,0x2890300444481304,0x8965f92a572545e4,0xb1fc94a788d8be6f,0x200c086c0200000b,0x604363000002a20,0x8c600a200080118,0x41034a669ecde4d5,0x19cd266fad3a9800,0x748c23aca00,0x201b43636b680,0x46000408d0ec32c,0x90c6413a68c8dd59,0xa4a749ece6a9fa52,0x74fb4f333e400000,0x20194500001100,0x8d2da00000201428,0x65921843235d193a,0x13a047494e93d9cd,0x974d2e9f69e557f3]:=by decide +kernel
theorem a11:Q 88 [0x6180000406c9b180,0xc00d84fe101868aa,0x2460303154021496,0x87930c72792617e0,0xfa23e49f64321924,0x80c545945861a2ab,0xd8ec7600e1ce034,0xace32e98c509ca6b,0xa2c388aae2c386ba,0x8392031516534586,0x979c345561b04cf0,0x1d6982e2692e1a2a,0xae13adbaaac58456,0x6b8e820bd6167509,0xeaab16184c62ab08,0xcd249028d48591d4,0x8a48146a46c75228,0x6b42da1500e3a81,0x96a745453b1d4cc7,0x63b8891f154fc6fd,0xc5cee1372fa49d48,0x14aa42c8aa352590,0xe201c40386a11a0,0x1ac806a00d032d40,0x315190c01a118aac,0x742623f8daa7e37b,0xb8dba1c262771451,0x4515114572eb284c,0x5865098b0ca2b161,0x14515114572eb2b9,0x6915d09b97e5c407,0xe8aeca2b161144ae,0x2a23b998b280c539,0x84c4ef296dd1378a,0x7396662aa3b118ee,0x672d2ca0c5a426c3,0x97155bcc5a51598e,0xe676bcc772b1dcce,0x515e2c3171a5b728,0x4f161ca2bc586924,0x92451328b0d40a01,0xa46a261a814806b2,0x2623612814035a20,0x1c35688a361a9184,0x46f0a8be1497c6fd,0x95bddd2492596945,0x88149259695d5124,0xb2d1440a01ad1435,0x4652281262461117,0xc2a5785971b4a7c2,0xa2f95b17dde40211,0x8808c02114,0x51a118a844008845,0x504408c2018404,0x68208bab47779759,0x673f5df5da9c3137]:=by decide +kernel
theorem a12:Q 96 [0xc30c0200003,0xc30400c30c04406,0x8300468aa01a04a4,0xfc951f929a70529e,0xa4c469b739f3249,0x24a28b052669058a,0xc22af16430d84582,0xc2d8b211619a1058,0xb211499a1058b006,0x2922c21349f84d34,0xe99f4a784d36eab5,0x1fc3cc2939249251,0x4582c8ac92556115,0x7c160b3482c56582,0xc5458a8b28a4ca2b,0x4ff8ad78e2b53ba6,0x7d3ceab523abb355,0x25eb2c92490b2259,0x680a2706e228d4a2,0x262361b0c5100e1a,0x8d88d8847094e1e6,0x1797c6fd87915a65,0xcde4018600001018,0x6030030406180234,0x5512300088aa020c,0x81293f2547e4a4c9,0x70f8294f11a6dc9e,0x6492494514198592,0x492e305066166905,0x1450612296e0b211,0x419a1058b0c84566,0x22293026fb09ac7d,0x33e9a709a53d568b,0x98a9f1e43219000,0x23202d185a30d,0x95219000c0119905,0x8b000c8cc82d4aea,0x761a682e9687d31d,0x715b6bedf6d6b3da,0x29f579db6dad6696,0x760709fedc29784d,0x75b9374ba63a691,0x47bada1fcb6bf37e,0xe6dace2874cbd8f9]:=by decide +kernel
theorem a13:Q 104 [0x3,0x6db6441351db60dc,0x268391c43870a5e9,0xc0b3611992d27e4b,0x4d3fa94f59a6dd06,0xbe7e79db6d9104d4,0x76072cd1c432d80f,0x6c726e9c9b36919b,0xad27e634d3e6d29f,0x9b4dba0c5af7bbda,0x492cb242c94a6524,0xea362018b2180342,0x398ad4a6e28a994a,0xb69147ab55381729,0x56d263169b4b6538,0xda7dcb694f2d8bdc,0xb68b098b3c07c924,0xdacdacdacaa488d9,0x1188c062325aa48c,0xe9b45df4db4da33b,0x6d319ad27e6b4d3a,0x4d29e2e716fc2d36,0xe6b163a28a28b2cb,0x2834486ca0d121ba,0xca28b2ca3bd94da2,0xb41af9d959c8d26,0x882d562b1188d991,0xa323418b5d9cda6d,0x268c8d5623143d2c,0x34dd0c076b6dd318,0x4cd62cf163aad07c,0xdad9418000000046,0x400005a3006d058c,0xad000180230b0000,0x8cc82c50ca951453,0xb0d34374a7fe958f,0x8ad4ef6a79ed4dbd,0xa2bf579186000000,0x406186185a36000c,0x33100033032932e,0x8cd3299a4a74c79e,0x369f7b529f6a2ed1,0x5bd3cedb6c8824ed,0x95c1bd81c1b5455e,0x483966ae13f9a032,0x58cd27e334db8cdc,0x3fea53d1dea3fe79]:=by decide +kernel
theorem a14:Q 112 [0x1b6d,0xb328928edb320b4d,0x8c9f3bb6672a4b39,0x5c0b75d25a7fc96b,0x1f643a9dd669e76d,0xa91c97cb92492514,0x556122c92497182a,0xb09164828a2ab091,0x600c5d5d645863a0,0x86e3ac8b05545861,0x3584d27e1351fa67,0xd34e134a7aad1613,0x49e3ca492490b212,0xb2496485a5425640,0x3494909593ae9ad4,0x65434989d86a45d0,0x5c01a6717de2caf8,0xda7df149e38309a2,0xf16ffc924b63324a,0x28aac245c63b24b6,0x3324a5b82ab09171,0x8ec8dc8dc828a2ab,0x916370e731c5272,0xd16d968b884c54f0,0x9043628ee9c45c69,0x17194e30b971a458,0xdca45c55258b0e26,0x344a2524929212b2,0x502ad40a3523302,0x9252684ac482d130,0x8a0a84ac482c5961,0x2912416a94d54bfa,0xa9f757955fa1345a,0xa31f041041651441,0x54904145134117f9,0xa08c5ed59accd258,0x348230f75955941d,0x8ca7ca7dec7cb0fd,0xb1a2c60ecaf00618,0x886c9b180c00,0x13022ff030c11008,0x182226246d0404a3,0xdc965793c9292f27,0xd37d2df2090c1218,0x20820a28a2430436,0x6a2082c105832305,0x368a0d10d82d121a,0xccd31b22b7041451,0xda2434df8c10d8a,0xd5b6d45660b89821,0xb15da29f74660ba5,0x9418ac866b89a243]:=by decide +kernel
theorem a15:Q 120 [0x11,0x58ac920a28aac245,0x90d86ca60ac524d1,0x618ec828a48aac25,0x5198b099751558ea,0xa3390b22cae8aac3,0x4d218ad27e2b6cf8,0xad34fea53d568b15,0x8e7d5e4d36975d34,0x56ac26ba0384d1b7,0xc268e5e1346cf8d3,0x88e3c70f4acd370b,0xa638691bfbcd27e9,0x34d3fa94f79a2c6e,0xea3fb1f292251292,0x42c8912492d12912,0x90a49a36f51201a3,0x62a894806292ac55,0x61476b682aa93f55,0x42eaa4d559bc6d3c,0xed34993eedb6c0b2,0x4bbb6c0e246cf81b,0x4364e06d6d938076,0xbad27ee3751fbaf9,0x75b2eb694f71bb8d,0xe4924945155848b2,0x4925c60aac245920,0xa28aac261198b007,0xabb0c759160b0c26,0xb09a4fc26a3f4cfa,0x69c2694f55a2c269,0x3c790c8640000010,0x168645a19168ccaa,0x432000c819905c40,0x32040c80cb20b4ca,0x46228d29ffa573f0,0xa9ded4f3da35fb53,0x6e6f36b36b36b36b,0x34b2eb369a357b55,0x1979ac64f09b6da3,0x4fb6d86d35db68d1,0xe97467f082c170b4,0xffd2d4ef4b4f38cd,0xd32f0b4dbc0f9006,0x1861800101861860,0x6c32f080c306468,0xaac30c011a2a8902,0xc9129ff2563e4f2,0x4acdc14f388f927d]:=by decide +kernel
theorem a16:Q 128 [0x924b2c90b2,0x12b22491e7ac9425,0x624368944923c74a,0x22612a8efd64480c,0x6deb44513100e129,0x1245ff0942354a6a,0xf2aa4be37eb4d32e,0x924b2c90b2249659,0x21493479ea244ac4,0x82d21545564035a3,0x2815b45113108d54,0xffaab1f5596af31b,0x4f3b4f927d492492,0x16449644a48524d1,0xe3a8913816912852,0x5950955284a24550,0x944c1557daabc756,0x1aeab21e37b315a9,0x1c9e5a492490b21a,0x8146a3528893477f,0x11a8d50d511a8136,0x288070d4c9a4386a,0x44d21c361b094e14,0xfbc2938dfb0a2c56,0x7b37949249216448,0x9492429268efd459,0x129244a152c48aa2,0x26122aafb54f6ab2,0x1d59efc6f6613523,0x9294700804000002,0x200821108a346043,0x68d0080402021900,0x402231b384084014,0x10119a5337935966,0xf273f4de554cbc92,0x112515313a16101,0x4a2920514754bac1,0x5551d15484080151,0xd4144991527e2b67,0xc54d38be8be8ed8c,0xe28ede7292a53ab2,0xc90b2246a753ab44,0x38807108e62a998,0xaa64281a567015a0,0x3075e81d15315a5b,0x49fc6d34e5bf4b7e,0x96d8ce3a751f80f9]:=by decide +kernel
theorem a17:Q 136 [0x49029149216,0x4a53280680694403,0x1500e00d08d53490,0x3d686da34f5a2315,0x4a5299a507294cd2,0x831555696ca71b4f,0xb96f565b458ac7ee,0xb4320064220440,0x46046004402808e2,0x345b68dfc5aa9a52,0x348cfc5aa9409a40,0x754866d41a085a2d,0x16a2430194ce69f7,0x1a4c07e80c7fe03,0x45c23e7145151159,0x14596594562ab28a,0xc5565158aa8a2b14,0x5628b2cad395d14d,0x15af9e5869e45365,0x158aa8a2b1d38ddc,0x511eb088c66e2b32,0x80d9418a68ad32f2,0x96d562f714d4487a,0xcee5018a03158fde,0x52dba3ef140728ac,0x5998ac60facad981,0xca2bd5562b85ca2b,0x84d62c2031f3ca2b,0x87994565b35a4924,0x949095924814a5b3,0x426d21ac9252684a,0xc8942828184ac08b,0x2c2522482d529ab7,0x35546aa4d57e84d1,0x6a809c2211000000,0x8802010cda19088b,0x46040010d1121908,0x10ca58905a083349,0x4e97039cd3ef4a4e,0x9f6945aa3df49659,0x2485912511311b21,0x40a75680a2706e02,0x8d409b1440388d88,0xd88470a4fe165c29,0x38da53e14db8ad47,0xe6f2b2c92490b224,0x6e05ad0d047aeb0a,0x8a361b0a511268f1,0xe2361a8d8a201c35,0x1b11b108e129c3cc,0x29f78dfb0a2c5699,0x7379000000440232,0x19047ae00232,0x199008cc82e51,0x40008d28653b2a26,0x54694ffd2b1f01a9,0xded4f3dbcdbc84fd]:=by decide +kernel
theorem a18:Q 144 [0x8a2cb2ca2ca2,0xe9a5b213a2ca2836,0x5184668b36a0ed46,0x1a5d6416eba8361e,0x4d3ee9a754fa57db,0x6c0741f263e52492,0x4a284ac924917484,0xea284ac90a2b5095,0x9216425694d461c9,0xc2a877673e99f65b,0xab2757d379000006,0x8804028000066d1,0xa38c01b416320c80,0x1180233241f9450,0xc8c011a50ca76545,0xd21a265451a53ff4,0xa85e56a77b53cf6f,0x36f213f76db60512,0x76db32347cee05ec,0xe20baa4b395c0b7,0x5d2192d3fe4b50bc,0xd4eeb34f3f29b72,0x5f23320b18000001,0x1860ce058c19b46,0x8e3464d000c03310,0x330329239434d0,0xdd253a79853ef6c6,0x9ed45da9973798ac,0x56480c4641451558,0x48aac261b0d8080c,0x87193532f0072914,0x5629268aac22ab09,0xae1348f7e2b15905,0x1491557607091558,0x4c5476e39f96cb4d,0xa35f888aa8acd709,0x43728ec5c4d25c2,0x45562ad518fcaaa2,0x2ab28ae9358aaaa4,0xb155546692052292,0x42c86a051a8d4922,0x61a814680c72eb43,0x6d1abac2a28d8854,0x386a64d18bc3522,0x690e1b0d84a70a7d,0xe37ec28b15af9d25,0x8d05ac9242c86a05,0x1a8d4a2262361a81,0x46d263591b68d1d6,0x869b10b1586a119a,0x30f86a44d35c361a,0x6901e129c29f7879,0x8dfb0a2c56997379]:=by decide +kernel
theorem a19:Q 152 [0x8c,0x8000004004640015,0xa6060458a2245255,0xd9b933550e8a69d,0x165b293745971be4,0x201000000400201,0x804223029d0080,0x4018180004080044,0x10da48a45226e4cd,0x56fa2a77452becc6,0xbd1659bc820820b2,0x8a20bac824305144,0x870a288244744169,0x828b243f75d21b9a,0x33746663c9a0d4ee,0xa9f4afa8d80e8365,0xf3cc924928a2c149,0x9a425b217c16182c,0x862308b0585b160b,0x8cc2b30525919c74,0x58e8a4c74279309b,0xcbd33edb709b79d5,0x6b5f8798596aab0c,0x22b158ad515ab0aa,0x2b217aa2b5456ab4,0xf109aa4b09aa9b15,0xc22b86179356faa1,0xfd6cb593a4de07cc,0xd96110880000024,0x11c0b1822ca0c60c,0x8442202200462308,0x23124522922ee4,0xd94fbb29a78da57d,0x949bb2b5f3790000,0x8c8000004004,0x6400008c08ad3006,0x4023021b1628891,0x5537266aa1d14d3a,0x2cb6526e8c7be37c,0xc924928a2c1499a1,0x6e0ad382c2d8b05c,0x66160b3198116d82,0x932916522922e2d3,0xc9a67d34ed36dbb4,0xd26f2b5afe3ce2cb]:=by decide +kernel
theorem a20:Q 160 [0x11477a2cb2ca,0x2ca2eb203243a2c9,0x1fd185166d66d419,0x6ed7506ebae98d87,0x934fba69d53e95f6,0xda4ddb6a335daf6d,0xb6651759c477c091,0x1f028a0cb68ed8e7,0x5074bb098dd7934f,0xba69f3695fcda4dd,0xb6a335ded146d659,0x6da2ca309a23227a,0x2ea2e90dd185131d,0x28d36d3498d941b2,0xc3c9a7dd34ea9f4a,0xfb0f961a4dde6a30,0xc0603008,0x8080000185000040,0xc28000040c2c092b,0x564d2b7c269c2a7c,0x32c24dc28e7200c3,0xc30002036008000,0x70b60023004685b1,0x802300411be629d4,0x5b4908c9c9829a70,0x553e0b2c149ba8d6,0xbe73e42211000000,0x232030446088d93a,0x11008008c886c515,0x800023221b162462,0x261a6acddc9baadf,0x6534ecb65b293765,0x46af3b6db328ba68,0x243c0a24678485e8,0x838122f915cb66ba,0x42775d7489e4bc9a,0xcd34ecb65acd26ea,0x35aff3ca49249450,0x9592493aa6052145,0x6a12b242c84ad242,0x5230e4e1fdba9a74,0xcfb2dd49babc9aa3]:=by decide +kernel
theorem a21:Q 168 [0x92cb2490b2240,0xac92429aa2c89593,0xab44513092512a28,0xb450d5094a94d5fd,0xaacb55c3f0b1fda6,0xaff2794924921643,0x52292cb446c4ea47,0x201a85b5100e3a81,0x8a2761a9986c7715,0xa3e2cb8da4f1f71a,0x984cf6efa0820828,0xa28826920828a288,0x24324363301923c1,0x44121aa4b0516486,0xaba69a433194d06a,0x3e527efa833d8cd1,0x69249242c84ac924,0x90a09a48f5095922,0x5214144ac48aa12b,0xbac2532abed53da,0xaa0f55271bf426af,0xf279000006008040,0x280c0008b243f182,0x2c82c64022002360,0x8c886e500118023,0x6a11b29a8d955348,0x6ee4dd56fb2a77b5,0x2becac9d9747b4fd,0xdb6d81049d837b64,0x487f8dd83781c1b5,0x703a1c69ab319e4c,0x66adf21a9dd6695f,0x747be7dd7c845141,0x844000001008e058,0xc116487e34842211,0x10880423000023,0x245248bb93761ee,0xca7ded4afb293765,0x466f211450611088,0x4400004023816304,0x5921f8d210884406,0x4670884592184422,0xcc84220008c09149,0x22ee4d94fbb29f78,0xda57d949bb2a3379]:=by decide +kernel
theorem a22:Q 176 [0x1b6db020924e,0xdb224b7c6e472a1b,0x35a3b124d3566336,0xc38cff63378fa47f,0xd5c7abfdd7ca4b2c,0x9242c89024acd649,0x21493495ea2c8959,0xd6849a2a8aac28,0xee211c245255697a,0xbfb5528eaacde369,0x2f69ac9c9f522994,0x924a486a051a914e,0xa05328d88c255253,0xa35444c350311a2c,0x85b40c86c35222aa,0x892d23094e1a5a67,0xfd8520e2be525964,0x9216425640ac9242,0x926929d425644ac9,0xd5854513092512a2,0x84ad143523091715,0x51eeafed565aab37,0x8545ed357f93ea49,0x2490b21a8146a452,0x88988d40a28d0192,0x7d435446c5100e3a,0x8186a24b48c35230,0x94e165c3cc6fd879,0x159ecde4924924d7,0x5585524924d25524,0xf92a926d2c354924,0x361b2dd38929b54d,0x8194ee67b81a8d23,0xfef3f375b8dc0008,0x400008802080402,0x218124ba00806d5,0x980502690c031500,0x804204200a0808cd,0x299aa3379352673f,0x4d45aa7b00000002,0x21801800260492e0,0x6c30006115030820,0x25f64cebc94a393b,0x32525e7363fe2b27]:=by decide +kernel
theorem a23:Q 184 [0x24b2c9242c89,0x1aa1aa23642814ea,0xd01449a3380a3502,0x8c5100e288a89187,0x270b2e151c6d2bf0,0xa4dc56b5f3790884,0x4000001208e058c1,0x16498e3064231184,0x220325b808801188,0x8440011892291491,0x75b0eea6bd94fbc6,0xdc4ecae3d93d9bc8,0x2011900000,0x8b24c70111900880,0x300469400011b508,0xd95544caa9aee4dd,0x543b2a77b52becae,0x3d965b4fd2492497,0x4d15aaa92492fc97,0x4d5466830192bc92,0xd926b54924bc2e9a,0xe125534866b6979a,0xdd4e92f70fa4bd8f,0xf0b6eb8cf9492596,0x4859124b2c90a49a,0x4bf51225444c5564,0x35a028984ada28a,0xaae4d5543aacb55,0x971b4afb4db8e4fa,0x92491ab2dacb1249,0x2cb6b4a8900d201a,0xd14513b215014ec2,0x568b1c9e2a878da6,0x9f165e2cb99a4ddd,0xe5228d49248590d4,0xa351a892dd3a807,0x19449a4af8ca361a,0xa2361b0927d03148,0xac01a061a8923d23,0xd48c25385271bf6,0x1e4567b492492921,0x2b2cb249435244a5,0x12da284ad1425330,0x942354a6afed551a,0xa938dfa134592bf7]:=by decide +kernel
theorem a24:Q 192 [0x8208,0x2ca2882a92082ca2,0x882a836acc1441a4,0x1659a5955668acec,0x69bf577aa1d1deb1,0xf6dbd7d1dea7f25f,0x2c60080000044011,0x832304468a804020,0x1888008010010,0x8083537e8fed1fda,0x2b1f654ae8a5dc95,0xfb8c010000008802,0x30646088053a3000,0x8440042740040080,0x84041a9bf453be8,0xfed151fb2a57452e,0xe4f2000000010c8b,0x44000020140016,0x8c8a006045a3321b,0x505b42a45a034dfa,0xed50e2351f88d4ae,0x234bb88d3bf8f230,0x40000022008c191,0x8223274020064009,0x900100200210106a,0x6fd1fda3fb4547ec,0xa95d14bb92bf7000,0x80400222402080,0x200100201108844,0x28d008081b3bf45,0xe4e8c37d13daedbe,0xe89ec9e40005a190,0xc84408a90046010c,0x8442202001040405,0xa2d548b432194eaa,0x406b475dbc9c46a3,0xf11a77c46eaf119e,0xe9e4104106d65105,0x5249608233444688,0x26828834836db4d3,0x637d9ede4e8ef757,0xbabdd5e8ef3d92f9]:=by decide +kernel
theorem a25:Q 200 [0x60080044002,0x8c0105660008004,0x190023182201548,0xc02101009a9bf455,0xe8ac7d18a7aed3b,0xe89ec9f400004460,0x8811000223004040,0x8c0118c02003280,0x64029d1a32294dfd,0xaa875da8fed52bda,0x9dfb52eeef200000,0x44010566002002,0x888a800820080800,0x88c9ae0040042020,0x13537e8abbd153fa,0x2bc75dbd7d153f93,0xcbdb6d81055251ca,0xed81049ae48223c0,0x325519a2334df90d,0x42e43fdf6d42e7b4,0xbb8cf91802000001,0x100460231a02aacc,0x6001049ae008c020,0xa34008009404026a,0x6fd13da3fb4542eb,0xb50ba27b27d18020,0x110046168c11,0x1800400202881001,0x14041a9bf47f68fe,0xd150baed4ae8a5dc,0x95fb800000004322,0xc00460000100dab3,0x40040605416d0a91,0x5501a6fd76a8711a,0x8fc46a5711a5dc46,0x4cfc791802010080,0x1100460c8c1100,0xc546008042211088,0x51a010080100108,0x804d4dfa3fb47f6,0x8ac7d94efa27b27d]:=by decide +kernel
theorem a26:Q 208 [0x124920a28aac2455,0x61322b20a2922830,0x1549629b0194d82d,0xb32a1b16980ca3b1,0x6d94aa4b16984ca1,0x344971188a22b4df,0x8ad5be2b6cfa5fd9,0xff2b458acf6af200,0xc30000090d861800,0x10206183232018c0,0x601041024a649ec9,0xe49519345f39a95e,0x145a49249490d40a,0x49246c84e24b86a0,0x51aa2c6c350311a2,0xc98a064aaa21b48a,0x22e2892d230a6fe1,0x56fc2b9f69b3fe1f,0x9b4d166f33198c92,0x4928a2ab091718ec,0x46230471182396ca,0x6cad171115564d70,0x9b49724928a2aa68,0xce122e30e731828a,0x49a2e348b8ca4582,0xc31d17194caad22e,0x3284cd798b8aa4b1,0x7154669249242c8e,0xa4524a22458ac350,0x2a950d40c9950dc5,0x1531d4cca5125a46,0x22896d37f1b6596e,0x3ce5b67f96d162b3,0xdd3c8030c0000243,0xc06000408186088,0xc8d1860021860820,0x494c93d93c929af2,0x573e6a95e1458030,0xc00002430c060004,0x8186088051a3000,0x1080c1040929927b,0x27d2577e4a4cd52b,0x96d1600000008040,0x328a000002880402,0x8acd008803044640,0xc8c84a88465542,0x2ea6fd9543b2b1fb,0x53bec9ed94cb84fd]:=by decide +kernel
theorem a27:Q 216 [0x2082,0xa20949d104a1f03,0x27f9a68303051046,0x708288251f44134d,0x44128bc2e9ae94f2,0x6acf4ff885f86534,0x83ab3d38f03e4618,0x6180006c50f100c3,0xc30118c89448c30,0xc3004644a2460040,0x2428a0a6fc12838,0x28f7053fe0f0d76f,0xb27ddb6d8264bb19,0x3ff2bb6d84795271,0x2f0395c0e25d0984,0xe069bf27be4e069f,0xf79b65fd6fb25f2c,0x6180c00030806186,0x1802322512061800,0x4243002001214505,0x37e093bc1298293f,0x597ebb54793c800,0x1001185000200,0x11940002302280,0x3020118191a92ca8,0x91554537e8e4d149,0xfa2cbf5daa3d17de,0x3c80000300402019,0x4500000804020144,0x9ce8044044644223,0x221b951004630646,0x945951549611951a,0x422ea6fd956fb2a1,0x75da85d971b2e309,0xfbb6db020aa4edb0,0x20937c90706f2383,0x6a86f08f2a4aa4b4,0x4669bf21ab7c86a1,0x7eda85dc7f325f32,0x4914524910104684,0x880990947605b44c,0x85a44b65d40aca94,0xa15d50d1d8a4002b,0xe5c556f8ad9f15c1,0xe2a5fe775314f739]:=by decide +kernel
theorem a28:Q 224 [0x208208,0x2eb07365872bf828,0x9ac125b4c1041ed8,0x3db07b68828f6c1c,0x59b883db07b7db44,0x147b6c3769828b2f,0xc1eda3db61b9aa27,0x2dbad1ed82c347f9,0x6da6f347b630c30c,0x30098d8515854054,0x300465496a0040,0x46564628000232a,0x4b52582aa2aa2b4d,0xf8af262b49f94df8,0x72b4e38aca6af3b1,0x55f607153c1c5772,0x4d060781c56f8703,0x812b3957c901c2e8,0xac5653c9aabd27e5,0x2fe1aabd38e533dd,0x8f9db6d952abe570,0x8f2bb607151c9241,0xc4922b34d69bfeda,0x4ffb6d87edf0df6a,0x8f19f236918c0600,0x1b153c4030c30d1,0x54481b151c0c3029,0x100090a2829bf04,0xa7e0b4bc149f83c3,0x5dbec9f400000080,0x8c28001000008c0,0x92d40050302a4b2a,0x2455514dfa393452,0x7e8b2fd76a8f45f7,0x8f20820820bac125,0x94dca5e0a3030496,0xd304107b60f6c1ed,0xa20a3db07166e288,0x28f6d86e9ef69828,0xb2fc1ed9aa272dba,0xd1ed825347f96da6,0x91f47b6010080402,0x100844606420100,0xd03024b480200,0xc0c000202402a0c8,0xe24914dfa393453f,0xe8f0e129a29c7379]:=by decide +kernel
theorem a29:Q 232 [0xd04b8e,0x234a00000c2300,0x8c2325a1408c0180,0x234a00008c859427,0x2a26556569bf5de4,0xd769ff5df0d76fb5,0xdbec27ee2dfed952,0x762d3ec0e19924e2,0xa7e0740d5c0e8192,0xe8ac566b2cf9ada5,0xe5349f88df86acf3,0xd8cf9000186006c5,0xbf1001b0c3625800,0x2430034030c01191,0x2890121450537e0e,0x4c14ff825b70786b,0xb7d93e8000030c30,0x800030c30090c061,0x80800c8940119128,0xdd750537e0e4c149,0xf8222f04b5ebb547,0xbbc81860000362d3,0x8806c4b030184620,0x1b00221b151c0100,0x90a2829bf05f609,0x65c17d82d975dbec,0x9e582098c1041055,0x66379967c147b608,0xccd7431582082597,0x415de2d86e08233,0x319cd504a7e0aec1,0x44d60e2c560aec14,0x4a60e2ce78aef178,0xb55aac566b159ac0,0xc060301080280,0x180000c0000,0x8194000040ca481f,0x2e326127e044e0b0,0xe138e0a739030c30,0xc30180c90d80200d,0x46008c8940300,0x8c01058f44aa6214,0x507260a4fc110f82,0x57f0538e533d80f9]:=by decide +kernel
theorem a30:Q 240 [0x1b605,0xed9528be576db038,0xbde493a4781d2357,0x38924266c0d37fd,0xbc9f6d3ffdbe1bed,0x51e4be46186c6318,0x6c5171a684c63000,0x180c90c00230c34,0xaa510a282530,0x726094c1e1829c71,0x594cde76db619c26,0xe2bbe04a4f8578d7,0xe070af1af1a6174,0x562b79e4ca693f12,0x3f0de69c78594cc7,0xc8c30c3000603243,0x6b18c3628b8d3426,0x3186c56f180208cc,0x6181908c000aa510,0xa2839304a6094c1e,0x1829c71594cde76d,0x81d03071ac937179,0xf62efe861781c2bc,0x4d61356174562b85,0xe4ca693f11fb2dd3,0xae9c78594cd76bdb,0x60740c578d78bb8b,0xaf8128fe0553596c,0x7b634e348ac570b,0xc994d27e91f2e7a4,0x7d38f0b29b0ef636,0xc064860010068,0x618023619804644,0xa340032510a28393,0x527e094c1e1829c,0x7159ecde46c63180,0x20971c602b1a4230,0xd800362d381921b1,0x55c00401a0000c94,0x428a094c16c38253,0x7860a71c567b379]:=by decide +kernel
theorem a31:Q 248 [0x36d,0xb6441251db644360,0xb307e3760de04154,0x107438d098cf2633,0x54390d4eeb34afa3,0xbdb8fcbe58040200,0x900402010084,0x43a8d59d05800000,0xa056008030301640,0x624cac6a71cd459,0xacb3536f8853cd45,0xe3c820820a2ea209,0xa4820a2ea20981cd,0x21920ba4960a2086,0xd5198cd1a4bff8d2,0x6ba0b81a71f965c0,0xd36e24f0a3a2d32f,0x3e5249248590959,0x2c92429aa12b2593,0xaa0296c895142568,0xa1ab42502a93bd54,0xefaacb55270a8bda,0x6aff279000000008,0xca0000b400464004,0x40008c2c00323322,0xb2ea661a8986bb4b,0x2fe952ba67d974a5,0x3ed01fdb83c79492,0x492164256492485a,0x542564806949095a,0x28ec26b5a6acbb1d,0x65615d6717de29df,0x8dc7bf149e38309a,0x2f1e524924859095,0x924b242d2a12b201,0xa4a484ac9d74d6a3,0x2a2761acad0d5b17,0xde2caf8db2f1153e,0x349f09a2f1e40180,0x15c517182b8c634,0xa000002300461197,0xdd0a046002308c02,0x308e4728008c0119,0xb284e536515caac,0xad37ebbc9aed3feb,0xbe1aedf6bb7d84fd]:=by decide +kernel
theorem a32:Q 256 [0x12000,0x14817486010868,0x90a49a51f3488e68,0xd3f134f9a677c4bf,0xe000001100021813,0x17a0080420403010,0xa11126945cd21f9,0xa3470185dcd34baa,0x667492491a8982c3,0x50292491409a68f8,0x2e213313c359343a,0x51aa5a8134370db,0x4cfe8196ab4d33bc,0xbacc41337a065b2a,0xa8999e5c5125a061,0x29c2a38466f330b3,0xcad160820836b288,0x2a920828b288263f,0x59987cd32f836acc,0x1a4cae0db6d264fb,0x69258363483a41d8,0xf634cbc3fd6fe8e,0xf4cb991f90061800,0x2218010618600805,0x1230c10c8024943c,0x931b924a72465e68,0x57f131fa4b245248,0x59095902b2490a09,0xa6375095912814ea,0xc282895b22545095,0xa286a4612282a941,0xd5fdaacb5798545e,0xd3e49f76d9106137,0x64418718bd905e77,0x2dd44864b27f985,0xcc1e4b19398c2ae6,0x2730fa4b24524859,0x95902b2490a49a6,0x175095912814eac2,0xa28944a8a12b450d,0x48c245c5527baaae,0xf5590f0b41da6b17]:=by decide +kernel
theorem a33:Q 264 [0x1d2308eb2,0x800008806d0d8dad,0xa0011800102343b0,0xcb243413aea77566,0x929d27b39a8e949d,0x3ed3cccf90080400,0x8ca0c300461b,0x2343200206008c08,0x2d41800460416282,0xead5130974166f0c,0xd67f9acb3529f681,0x9d137bfbcedb6c88,0x26bbb1b1c1c6bf07,0x1bbc90182b3c8e37,0x3e29b25d349b49b7,0xdd7c3f596eb4a7e6,0xc0be6d7367fbcedb,0x6c082493b6c09b1f,0x1391ca86de60e35b,0x9349a0319f0c66a1,0x719a53dd7e815d98,0xf5be401860000121,0xb26c603003635f84,0x61a4280606c6b71,0x8154a026250ec9e1,0x92a1724d5e4a4bc9,0x4f388c09e73f5249,0x25894da375962492,0x5a90dadad2a24520,0x1ac8070771275d05,0xc51d875759c7878a,0x85e36cbc529f881d,0xe66047a7d0c86400,0x22008045a0116,0x8645a30319340000,0xcc82e22832132b00,0x810815a929d3f339,0xc6be91afd2ae7b51,0x66f2000000900025,0x89317804200a00c4,0x9026949cd3539a35,0x72d85fcd347aa607]:=by decide +kernel
theorem a34:Q 272 [0x9,0x24924d3555552492,0x4d2553a392a926d2,0xa9272f2536332dba,0xeb6c66a8acd693f3,0x5a85e06f1f48fa53,0xd268b19f20000011,0xc0003639b816a19,0xcb57492a7927272,0x495e48dbc066bfc4,0xe7e0000011003002,0x604e6e06130020a4,0x951c926b9272f24e,0x3e0335baa0a74924,0x9216425648149214,0x134e4ea12b120b48,0x904e3e900c50514b,0x22a84ac28ee00d3,0x22820aa53f54f6aa,0x51d549c6cd5ed3e4,0x9f52492485909592,0x49216950959201a5,0x242410dad1476135,0xcd59763ac8aeb38b,0xef1267c6d978a4f1,0xc184d178f3209144,0x9241022329415549,0x98228a3b128a3b05,0x158d60054745d642,0x5264529b8a97f159,0x62fa3b0478a71749,0x240a752164a53290,0xd64038807100e1a,0x847315100e53898e,0x5aa988c387ca55a2,0xaaad2d94be36cb2d,0xfa5b0439c1cdfe00,0x11940001680,0x8c8008800119905,0x8b0015975331d8eb,0xb4b2fe952ba67d97,0x4a53ed03fdb83c79]:=by decide +kernel
theorem a35:Q 280 [0x8944a4925242,0x5640a055a8156a86,0x2b30309352252934,0x25125ac2b2a12a8c,0xd61758e820b58524,0x154a6a9ed551aa39,0xf38b9bdc268b5790,0x88004003204,0x400a1112695dcd3e,0x79a397019bbcd067,0xaa7a700020002200,0x1010c80201084449,0xa56f348ce69f1c06,0x6e73418ea9e5d048,0x2012d50081090a05,0xd548567845f838f8,0x7bf870f1d82fe1e1,0xd2492922c912948e,0xc44a6512282a1289,0x17554abea915d51c,0x39edcf5e1305baa7,0x7f92490514556122,0xab09915905171151,0x80aa7a714d64f3f0,0x194d82db0154f2e2,0xd22b3c7c0651d8b6,0xc3c3aa77f16944ee,0xf099426892c56531,0x5a8c563773839b5e,0x568b041041b59441,0x5490413a7a223441,0x39f9a76f05159834,0x9d9c1b6da4ebe484,0xd664bb19ecf6b5fb,0x1a8fcdfe6cfb1a5d,0xceafc80000044811,0x20218139ba00a0,0x9126955cd3a39a4b,0x7019b1cd057aa74f]:=by decide +kernel
theorem a36:Q 288 [0x48004000028,0xa01c200804005110,0x1008040671f00404,0x204428209a59735,0x4fe6a4bd1643c6dc,0x4e8ac5c9e5a49249,0x4a2c2502690d2492,0x95d50958d0da4944,0x814500d450d5a295,0x146129c27b85471b,0x49c2a2f95d4cdf52,0x492400010b506506,0x5236009249208521,0x20a3a05d54742c2c,0xaa3a164214e1ee28,0xe0ede099e1f9c775,0x39ca0904025aa010,0x29209200a088a05d,0x5450b1f08df075f0,0xfff04be3b073c3fb,0xc9245149241d8104,0x6800c488082342d2,0x251d816d12d42d22,0x5b2ea056543fba16,0x95091d8a45298aa3,0x1474e2895c53efce,0xea60002d0c864220,0x44008c0219088440,0x11a01800822d0a90,0x2d16aa45a190caa5,0x123bb69019ece6b5,0xf01a8fc069df019f,0x5c069773f7f32091,0x4492410213294155,0x4918228a3b140145,0x1d886b002a3b10b2,0xc84a4c8a587152fe,0x2b2c5f45f4760df1,0x4fcf3949240a7521,0x647522900d64ec40,0x388070d48aa56d31,0x5100e3a4cb553115,0x4c3498ea645555a5,0xb2bfc6d965bf4b7e,0x96c1ae7df3eb80f9]:=by decide +kernel
theorem a37:Q 296 [0x9249242c86a051a,0x6a4a224d407c46a0,0x4d4680ce8ea1aa23,0x5026c5100e1a9935,0x670d489a4386c361,0x29c29af8798dfb0a,0x2c56997379db6d91,0x5527209f220aa1b,0x21ec817041246784,0x673fc0359e356688,0xccf6334bb8cdbae9,0x9751fbdddeef03e4,0x22036036058,0x861821804321692,0x5bf2497e48f3c940,0xf80c32eaa09d2492,0x4859095924921413,0x503ea12b2448290a,0xa126ac8951030926,0x280348c2502a96dd,0x58a7aacb5798d863,0xda7c93ea49249132,0x8b0959249295d509,0x5924898a12b201a8,0xa00d688d86ab0d40,0xc25af853bf0b2e36,0x938545f2b62fbbc8,0x44360581841,0x86c001ad39b84321,0x6925a72501e4a01c,0x91e380c30f0a05d2,0x492485912252490a,0x49a80f5164492928,0x4a251203397a152c,0x48aa22612292abed,0x5577aa92f561af1b,0x63f84dbce4f2c104,0x105145104d241050,0xe8a288243243643,0x19c9c144121aa33,0x5164870ba2b198c,0xcc659f41ba9f94db,0xa8bd45e834bb8cf9]:=by decide +kernel
theorem a38:Q 304 [0x410,0x4145144135104145,0x159a29b04b603b6d,0x34160e284fb5d318,0x2e9423a2633d98d6,0xbe9df4efb6d2ee83,0x16fa0fc58e082082,0x8a288269a6304145,0x159a29b04d36d327,0x82882c1c4ebe0ba8,0x305d2e98cf6635af,0xa65d47edb4bba0c3,0x9ec30d3aaaaaac30,0x8ac562b35aa33159,0xad519aaac308ac57,0x315a0d5219ad24e,0x2b31b6f954867ef3,0xabab2b323aa2b35a,0xae335b8c563ff418,0xb7d519cae662b6de,0x2db35a61c26c3418,0x73d56daae1683a18,0x402001100410,0xc8d00100108060,0x2211088c086d1a01,0x1020504134f66ad,0x7cd51f9a7b39a77c,0xd4bbabca492490b2,0x1a8148d45288988d,0x86ba8d50d511b0d8,0x6288070068186a24,0x348c3523094e151c,0x2938dfb0f22b3d9b,0xc804020000011005,0x921804028a0dc031,0x5008041000c0a05d,0x22002233a7800840,0x3002040a08269ecd,0x4cb9a7b3532e734e,0xf9a9775790000004,0x80010052c482c021,0xd01080312409a5c,0x73498e68f5e10cf9,0xa8375505f24920a2,0x8b0d1499a4905828,0x26a0be0a4cd20a28,0xb3422928cdac3059,0x8576616594d888a4,0x92137d84d32ed365,0x84f955f4c27c84fd]:=by decide +kernel
theorem a39:Q 312 [0x2090c0201008004,0x4010080402001922,0x36acc020144cce,0x180d201119e5c02,0x144360180aa85f0,0x8101428209a5335,0x466b8cd4cb9cc38e,0x6b8d5e4104125826,0x9a882a92082888d1,0x4966a0c111a1fc1,0x450ee0aa85f2188c,0x47090c91592c866b,0x299ad46e372789dc,0x37f0b719aed69205,0x229242c8ea4500d0,0xd288062c561a815,0x4d278f56c36d33fa,0x462301550bf1454c,0xa513bba6652892d0,0x30104b6538db2cb6,0x2f72d86dcb68b159,0xec07c820820a28a2,0x9a8820a28acd104,0x865b01db6a2090f1,0x437db4a19d154668,0x5f3194cc6a313786,0xbdb68b419ec5ce93,0x451b596516515491,0x188d94594496aa0d,0x1b50ae8da6774692,0x192cb30a0c862b41,0x90d865335a8c7ee2,0xd761a61d8698735d,0xec104105145104d3,0x4c60828a2b344121,0x9a6da66f05104878,0x9ddc1a5d85068331,0x94cc6a31f7a4db68,0xb419ed8783451659,0x6516517593180ced,0xe8b265f45d4da30a,0x2cdb4a6d186d7506,0x8374d19b0cf69975,0x1fa77d3bedb4bbb6,0xf961a8d240a45248,0x591d48a01a01a490,0xc57643502a9a4ec,0xead54da65748c041,0x4a22a5289d7d332d,0xa8ca5125a04b67b8,0xdad7cb69972da77c,0xb6977158ffc063e7]:=by decide +kernel
theorem a40:Q 320 [0x8000,0x8800404320080421,0x1126979cd2439a8a,0xf01a31cd07baa87f,0x2000220004302,0x8bf40100842224d2,0xef9a47f3514e030f,0x39a8b7550ee9204d,0x21a45248590d409a,0x6b46a35288988d86,0xa051a03457ab51b6,0xa29d2310b1586a11,0x9a89f86a44d35c34,0xd203c253853ef1bd,0xdc28b15b8c104105,0x145104d45060828a,0x2b344121c26db6a2,0x90e1b512f4b2838,0x46688f31a4fcc69a,0x7dda53db69b741b9,0x3ed76b0000008800,0x4042d82d40848141,0x22692eb80c8ef490,0x3e9443d20ef550ae,0x820828a288269a0,0x828a2b3441219a6d,0xa69f0510487098c1,0xa5d85068331973cc,0x695fd5a53db723f4,0x1a61d877b0410416,0x5144154904165144,0x10daa434188cf4e0,0xa268f0552182cb30,0x90d91590c8663299,0x8df5ebe75f3b97dc,0xbe63459af9451659,0x6516517593180cf3,0xe8b268745945070a,0x2cdacda8386d74d1,0x9aa4321b0ca7ca4f,0xdf5b68b6d9ed86a3]:=by decide +kernel
theorem a41:Q 328 [0x92490514506,0x1a29309925b05828,0x269a5e6149999905,0x145066149448736b,0xc15998115d66615,0x995194d888a49213,0x7d84dc6d374784f9,0x55881c27c84fd000,0x88603002604c5,0xe000061068092f79,0x24df251ae4905cd0,0xffc28cf924905145,0x61a2930d922b058,0x28269a5e61499a10,0x5c828a2833428cf1,0x49449736b0c1599a,0x1058aeb233985665,0x4657622137d84dc6,0xd374784f95587df6,0xdb604124ddb06f03,0x89c0bd8104925e64,0x179d19e75125aa3c,0x97f375be7c969b73,0x1ab9f9e524924859,0xd409a4349288988,0xd86a051aa1a9116d,0x46a0418858ac3532,0x6ace1a9134862db6,0xc253861ef0f31bf6,0x1458adc66f201048,0x6010000008802010,0xb24300805133380,0x6034800019220020,0x20180b21b004050,0xa082694cd719aa33,0x532e730f79ae3579,0x4516596516517590,0x19f3d164d4e8b28a,0xe1459b59b5078da,0xea0dd85068361e4d,0x3ee9a754fa57db69,0x376dbebcc7ca4814,0x8a490b21a8134868,0xd46a511311b0d40a,0x34067c756c36d19a,0x445b5146a0418858,0xac35326ace1a9134,0x872db6129c29f787,0x98dfb0a2c56e3379]:=by decide +kernel
theorem a42:R 336 1 (p [0x44300,0x9813178000980c,0x208092fb924e7251,0xbe4907cd107c20ff])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u3d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31))))) (A (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))) (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42)))))))
end Cp10u3d3
namespace Cp10u3d2
def R:=m8 B p10u3d2 p10u3d3 337 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d2 i n:=f4 Cp10u3d3.safe ok
theorem a0:Q 0 [0xc1b05c4f06f,0x6db604124dc1bc0b,0x44168389e05c20b3,0x5c4f02f6c0b0d838,0x9c0bd81049cc82f3,0xb03cea24b61b92d1,0x64bf9bad5be4b459,0x8d91fcf21b8986c3,0x61b0586c8643358c,0xc361b4d82d060b02,0x382e06438186c07e,0x374d9ad370b41d0,0xe1cf433dcb5e17fc,0xc2de99ed275cbf3b,0x6db605e0d836934e,0xdb605e0d8389c047,0xd230d82232708e47,0x8e781cd88d6648cf,0x12ce623d1b0dd16b,0x1fd1ab7f46b5fd1c,0x51d6eec8fe79db06,0xf06f6d814493706f,0x2f6d81c4e05b20b,0x41c4f02e135e05e9,0x186c11192ebcc82d,0x57e02fc73c736496,0xc3725ac7c968bd1b,0x29c968b5bbb23f9e,0x76c1bc1bdb644154,0x9c1bc1bdb6472a1b,0xc1bc9bc0b4507817,0xb220aa1b21aec04f,0x95c2b4466c37199e,0xc66ca719b29f949b,0xddd91e6be5966d66,0xd66d4db283b486c9,0xe95588d9b59b536,0xc82ed21b20b99b20,0x3f11b2abf11c8d95,0x4b88f3623cd80d77,0x6a6d374db4801ed6,0xdd263b5b75b61bd4,0xd63eb7756fd6de3f,0x5b98bd6dcdfcf20b,0x5a6d369b05acd06,0x4b31c8c169b05acc,0x16f30580de460b01,0x7e6d57eeb013bcd3,0x601f6daf7d86e8b5,0x8fb29d5bebdf45b9,0xbdcdfcf269a69b4b,0xae9aab15c2333486,0x6300b9a6d2eba68c,0xd56ec2e1199a1b31,0xc4ce67374d845708,0xccd007d2007a7139,0xc263a536ab4198de,0x6c3779ac7f956ff2,0xf1f79f4d6ffcb0f9]:=by decide +kernel
theorem a1:Q 8 [0xdb06f06f6d910552,0x706c36bafc1bd837,0xb23950de0de09be0,0xda212f0486a86c67,0xb049d10550de0dae,0xc1af95cd34466fb1,0x99ec67c8cd99fca4,0xdc0ee0759bfbb60d,0xe0dedb220aa4e0de,0xdedb23950d90c23,0xfb26f02d141e05aa,0x1b19ec882a86f06d,0x760cfd0e85119bec,0x667b19fa33e7949b,0x73db9e6be75d477a,0x8ef51de3aaac762b,0xd4563bb75558ee9d,0x5563bd477a8ef1d6,0x11d8af5847611701,0x843f5647733d5999,0x841e77aaa9e765bd,0x6573b69ceda63b11,0xced773b01eabb1de,0x388eed1dda3ba477,0x68eed09823c776cc,0xdb63ba6660771ddb,0x8b6c77684d063bb5,0x56db1dd2ab318eed,0xc5b6aa7677819cf6,0xe3f7c7aa9d26aa7e,0x9aa9c1ff0c38e38c,0x2135584d67098c26,0x4b84c78c38c21384,0x260f7b183be10584,0xde7082de60e72dc2,0xdf69aa9c279b2d8,0x35da6eb8419e1379,0xe29b09bcf14d84c1,0x8f336dccc17f8b6f,0xd6fb02f9ef9667fa,0xd260b7057b2ce38d,0xacdacda436436138,0x576cdacdacda4364,0x161379b2f35daed7,0x6cda435d829de609,0xf69c36bceda4d78a,0x6ed41da83a6dc536,0x9bf5befe67be5edf,0xebe5eeec8ff5f3eb,0xf5145146d6594592,0x1a21b09c28a36b2c,0xa2c90d10584d985a,0xed76ca2c90d104bb,0xb0da08fb5941da9b,0xa576e98f141e2834,0x1b0d86ec358ff2ad,0xf45ad7d87d36da2d,0x6ffc9a69a6d2eba6,0xaac5708ccd2198c1,0xe69b4bae9a3355b,0xdd8466686cc7133,0x99cdd36169c23334,0xff481de9c4e7098,0xe94dc26b55a0d568,0x341bcca6f33df2a3,0xe526f3e9adff961f,0xa2b858ae162b1584,0xc56ab55aacc62b35,0xaacd62b35aae162b,0x358ad062b4184fd6,0x1371aad57e136daa,0xcc6b7f458ac6683f,0x1aacd6db6578ac67,0xba181bc26ab55aa,0xcc62b19aacd62b19,0xaae162b35819c0be,0xd395fcc56eb55c2d,0xa6eb95815c570395,0xb0e66c399bcda6c3,0x95adfc26f355c2cd,0x74355c2cc6b9755c,0x2cd74355c2cd604f]:=by decide +kernel
theorem a2:Q 16 [0xb0,0x5a6d369b05acd064,0xb19c8c169b0586bc,0x34e0b2582e460bcd,0x867dd6eb6da6cd70,0xb5eff0d7fee57f5d,0x7ebdff5a6f51f58b,0xf269a69b4bae82d8,0x6ab73466ab15c269,0xa6d2eba0b61c4cd0,0xdaad86ec2690ce67,0x374166865e169c26,0xd218f343789cf185,0xd2ab31a0de7c379a,0xe1fd583faaf779f4,0xd6ffd361fb1584d7,0x15924905145061a2,0x930d8ac86585566b,0x908b084c30f32a1b,0x161159ae68417248,0x55160a09a17f9852,0x66841720a28a0cc2,0x9336b0c1599a1058,0xaeb3039856654657,0x622137d84f909b8d,0xa6ccf09f2abe9824,0x304860820828a289,0xc10d9aa82430486,0xacc10bfa28344c6,0x698d50d9ae260828,0xa2890c10d90e266a,0xa1b08b83dc144860,0xa6c8713159ac1448,0x6ca0c871355e2a86,0xc36635b798d16635,0x6fa2d6bfd3e9a0d1,0x70be48643598cd06,0x634190cc6330ab85,0x1d06634190c2ee63,0x19847c21e0ef75a0,0xc2de16735d0dd683,0x61857de6c335c4e2,0x6b975b7f2adf45ad,0x7fa7d345ac7d62fc,0x86e261b0d86c161b,0x2190cd6330d86d36,0xb4182cd713f1853,0xc1703219ac361070,0x73a6de69b85a0e86,0xfba19ef9667f2936,0xe7be7d72fcc92492,0x18a8a3b141948a4c,0xa64924315160a09a,0x1579852662d853e1,0x6d5167628330a4cd,0x3b2dc157730a7398,0x569cec262822b21c,0xcabac52456339952,0x58abb9d88e767382,0x35a3bec0de7b5a3b,0x33d68e935a3f2e3f,0xe9c9158ac920b28a,0xc345261b1590c92,0xb0504d0a3cc2933,0x420bd61559ae422c,0x21309fcca86c5845,0x66b9a105c2daa2ce,0xc50668424e2928ba,0xe6d61553837e0abb,0x98539cc2aef56753,0x9c6426fb099ec27c,0xad1da6e13e5c7fd3]:=by decide +kernel
theorem a3:Q 24 [0x90c121820,0x820a28a24304366a,0xa082c10582b30448,0xe886c16698d93182,0xa2886d121821b21,0xc4cd56d0eb82890c,0x14d90e26ab0d7834,0xaacd19c23331c4cc,0x7c331ba9cc6b07f5,0x5eedbe9a0c47fef2,0xb05a6c169b05a0c,0x866331883c40eb30,0x587dd660b11b92c3,0xbf9b0e782d0622f1,0x13bcc34f2379b0cc,0x6c310faf7f87eac1,0xfd57bb5dfa62175c,0x3fbce0d82e27837b,0x6db028924e0de05e,0x4de0db30bc1bdb66,0x4c79505a0f6672a4,0xb39505e74d2192f8,0x64b5ff92d7ffeb11,0xc9745785b23cc7ee,0xdb6d8178360da4d3,0xb6d8178360883f13,0xb48c360e240623c5,0xb91e0487b3648cc0,0x75b2d9cf47c35ffa,0xfff46b07d1abdf47,0xef4d91eb77e76c1b,0xc1bdb605124dc1bc,0xbdb60440f89cc87,0xff06e1059ad56f83,0x7a461b07079c901b,0x3a105e05ba7325f0,0xc96b8725fba37e79,0x2fde9b23d6efced8,0x37837b6c88269383,0x61b5d7e0dec1bd91,0xd82c3ef8dd83df8,0x36a9ac90cbec1e74,0x4364334911e5433f,0x95698cf86335c38c,0xd7ae33713fab8f6e,0xfb81fdf492490d92,0x3324934957154924,0x36482c924d2550ef,0x92a9203ad921b55b,0x64865c0603549546,0x6338d80d57580d53,0x566fc35ffae1d66f,0xeacddebed1ff7a6c,0x8f5e7facb36db6b3,0x6b3690d90dd30dac,0xdacda1d7cd873d9b,0x486c82e96446cda2,0x3b486230e3b6c37e,0x38dda9b4d84db76,0xd38d26bc4c75be1b,0xa9d70feac1eb6b8f,0x55fb23d57e1b7f7d]:=by decide +kernel
theorem a4:Q 32 [0x248d46a4924513,0x28b0d40a34db1a35,0x235248ad29ae8b5d,0x435647346a35d167,0xa24d19c36131a04d,0x14ba47348a265361,0x86a051cd69543569,0x5a68d86cad3844df,0xae1e15ebc2ad758,0x7fad17703820821b,0x4860828828826e2,0x86c105820a20a20,0x9a2c70446abf0436,0x8acc866d8c114b88,0xc468acc1219a088d,0x57e09cc466a2bcf6,0x77ac9e5bebcfe579,0xecb5bbfabcff6c7f,0x5375da5da5da416e,0x8cf155e24b750603,0x76976905ba0b15f8,0xadddc496e82c06ed,0x6c072301bacb673c,0x5d60355fe34e2c33,0x5d0e94de26ba5874,0xa6d378b0e9147ab1,0xc4cefb75c3b47d88,0xeac7f558fef4e62f,0x5be6492496c87594,0x5861a2e31d92496c,0x675c4b62af82c30d,0x1718ec904721d651,0x6186e26317187398,0xcb4774d22e32916d,0x988b0da6b8ee2631,0x71948b8c26394ba8,0x369897da6b876f7b,0x11da74b99bddda62,0xa7659b55b59b59b4,0x86c86e956d66d66d,0x79b3690d905d2cc6,0xd9b5a7690d514f8a,0xd5b6db4d76a6c270,0xbb6941c26384c663,0x85b99e16bffc1ac1,0xf06af75bff4e17d3,0x79f28a28a36b2ca2,0xc90db7e34486ab15,0xa28dacb2890d921b,0x6e26886d56db6576,0xbb651648688a5dd6,0x9da28fb6d143a21b,0xa576e98cc6e98d56,0x836194d867bf588f,0xea4d87eb0f95bff2,0xc5f79ab1fb6ac75e,0xff6d72e27f13bbcd,0xf7eb9779cc1fd6f3,0x62fb17d8bf41762f,0xb79df7e26f7dfb79,0xd8becef92bbcd8be,0x26762fb69c4bec5f,0x7dfb9fd8beda7f5b,0x17fd6e6762fb9fe4,0xaf03f563af7df7ee,0x7f56394e15eac7f5,0xb9fdf7eb97c1b05c,0x4f06f6db6051249c,0x1bc0b6416257127e,0xdaa0b35aadf06f6,0xc0b0d82247c4ed81,0xc492ce05aa0bceba,0x4be192fd25aefdd6,0xb0725fbd364798f9]:=by decide +kernel
theorem a5:Q 40 [0x36c1,0xbc1bdb6441341c1b,0xdaebf06f60dec88,0x6c16347c6ec33fc0,0xb54d7837b221b21a,0xa32f244795c2ff55,0x119ae9c66cc719a4,0xc66fc7f571eddf49,0xfbeaaaaaac308ac5,0x62b5456335436aab,0xaa2b19baa2b5456,0x335437096c56a8cb,0xd5759ad68f88af13,0x58acd78a6cd71315,0xc6c563355a0e16ae,0x785b31d8eeb4f853,0xabdd26b5f81f3034,0x9924921b24364926,0xd2ae2a92486c9059,0x249a4aa32725524d,0x9180c16ab6c90d9a,0x354955d66b8d80d,0x57580dd6a9cd66e5,0x36a3acfd66fcacde,0x1aed1ff79e747c82,0x820820daca24304,0x374b20820836e6d9,0x4486082e96410511,0x1a2430463eb478dd,0xa9b5984ed6dd369a,0x33098c5ec6ae7b1a,0xf9d26b4f54babdd5,0x7eb5f54ba4f9e416,0xb4d82d360b59a0c,0x960b7582d360b187,0x8c1c166b05c8c179,0xb17f9add6db4d9ae,0x16bdf75bcdfe4dfc,0xbd5daefef2f0f5ef,0xf32190c924062a2c,0xa2c30d15586c763b,0x70e701a5671974,0xc729ae8aae2c386b,0xa839203151653458,0x61b098c5561b057f,0x1d7182c32984c62,0xaae13adbaaac5851,0x21c76131ea13d556,0x2ab08ce3aea0c262,0x7f09ac9c26c47f7d,0x99f4c262f775da5d,0xa566e98e974270e2,0xc375067339d29b74,0xc78ba2d7c5d177e2,0x637458e0315bbb23,0x2d8abdd2d9cc5cf8,0xb0c079bc5e74b0f1,0x41d2c3c5874b6f16,0x1d2db56389dfd623,0xfbeab1fa62df5c3e,0xd82e27837b6db02,0x926e0de05e4de0d,0xa20b21c30bc1bdb6,0x44178166a0f6c882,0x6e64179dc6a24325,0xcc1c96faf25dcfd6,0x2392d2663f617527]:=by decide +kernel
theorem a6:Q 48 [0xebb4bb492d,0xd31d20b74178aaf1,0x7406ed24b7467482,0xdd05903c80eee2e8,0xdd6ed8c076301c8,0xcb673c406abfc476,0xf4b0f135d29b61aa,0xdf159d2dba5369bc,0x69563ab9de8ebe76,0x8fad3d58feab1fd4,0x9bc7eb7c8cc664b2,0x598cc66b359ac66e,0xb1998c663ff1fb8c,0xcd633b1d6e063ef3,0x5bac7ce3df61b0d5,0x6eab735c2d72eae7,0x7a3aefd26b4ff55e,0xe9345af7f9659b59,0xb59b59b486c86e96,0x6d66d66d1ebbcc79,0xecda4364174b31b6,0x6d69da438d8f1e16,0x3bf5a3c6edb6d59d,0xa9b09db0ba4d78a0,0xf141a0d6feba76a3,0xb31e96c1fa5ae3d6,0xffcadff9f5fb2492,0xd8cc928a2ab09171,0x8ec92d8cc9296e0a,0xac245c63b2372372,0xa28aac2458dc39c,0xc711dbcb45b65a2e,0x28ace13892c774e2,0x2e329c6162c6e522,0xc2a8cc5c711d7b4d,0xf6d35dfb7bd73ed3,0xc1cad16d31d382c1,0x69b4da6c16b32192,0xcc72305a6c16b305,0x8e7c72e0b9182f36,0x43758e3db6ab755b,0xbcd370b41af7ca6b,0x2772bf2b9f5eff2b,0x17f7945824304860,0x820828a2890c10d9,0xa8820b04160c8c14,0xda21b059a636469e,0x828a21b4486086c,0x871315ab6da890c1,0x4d90e262bb461f4b,0x283346708ccc7133,0x1ab9cc6d4731ad3f,0xd57bb6d6be831c3f,0x3c82c17234da6c16,0x832192c169b4dacc,0x163475982c6fe337,0x193e6e479b918ddd,0xe723183bcd36ab73,0x18dbc6cebdf573a4,0xd69feabddaeeb5f1,0xafaf9f9e706f06f6,0xdb60512760de05e4,0xde05b2357c1bdb66,0x469f950592f6072a,0x4b395c0b75d8192c,0xa64b6a392d98e935,0xcfacd5ee934592f9]:=by decide +kernel
theorem a7:Q 56 [0x4562b240623,0x20a28aac24556130,0xd86c0406438c9a49,0xf803948a49a2ab09,0xae134917e2b15905,0x14915584aa4b1558,0x4c5481e3ff96ca6d,0xa3d7888aaa24384a,0xa4b94762ab295496,0x2ab156a8e7c55651,0x5d26b15554670d35,0x662b298ad64e2b5c,0xffbecad162b24b9a,0x69a0b341603a5d34,0x56ac26334866915c,0xd227bb4c2690fe13,0x491f0909cd20b80e,0xc64071fb9b238606,0xf31e79a0b2da0cd2,0x4396c065b0191fe1,0xb180db7631cbc363,0x750763f1c26b0191,0xdd8ae53e573fefac,0x574591bd67f83783,0x7b6db020926e0de0,0x5e0582c159e05924,0x67c1bdb02f02c1c4,0x917f6c0824e64179,0xdc0b7512594c96fa,0xf25dcf95cf92d266,0x3f7945924924921b,0x24366d2ae2a92492,0x486c90d9a4aa4572,0x5524d01aa4aa6b26,0x466d8c069b54864e,0x6c991bae36035406,0xeb54e6b37573b51d,0x98eb3765acdd26d1,0xf57ba4d6bfa3e492,0x490d921b24934d55,0x55492436482c924d,0x25522792a92e8cd3,0x71324162b223921b,0x54666b3406a9242f,0x546648ce36eaa337,0x466a9ccd65335aef,0xcd7cacdd73ed1ff7,0x94592f9491289490,0x28148590959124ba,0xd129128159214934,0x87ea12b224921bac,0x486d1cd3b095496b,0x121b44a249217a42,0x92ac25520fac8939,0x8fbd615a68115425,0x2248e3e122aaaaa7,0xd55dfabcaaad7587,0xfab47e4924924924,0xd75585519921b249,0x2493495484e4aa33,0x243648cc9199a035,0x4920fd24b2636492,0xb19c6e954974a0c,0x971354661335c0ca,0x7033dacdd73f0349,0xb47fde516ebe76c1,0xbc1bdb606d269c1b,0xc0bdb60712417da4,0x7230736232192ebc,0x1bd23c0b04464e11,0xc8d57e3e7c73c731,0x1e8ca6b2759fe8f9,0xd1b2f47caddfde79]:=by decide +kernel
theorem a8:Q 64 [0x1b0d86c36,0xb4d90d66332586c,0x360b0d945ca1e1b2,0x8386d52e1b81937c,0x364ff91ab1dd64b7,0xb1af1f26c87617b3,0xfd69ecb65b33d5bf,0xcf2082082082ca28,0x90c10dbac820820b,0x24f75993bc144860,0x86dd04154b82886c,0x16b4745105159829,0xb5a382ecacd19ad1,0xec66b89b4ff26c87,0x617b57d83ec47583,0xb57deded5f65fbea,0xaaaaac388ac262b5,0x456335416aab0aa2,0xb273aa2b54563354,0x365b81ab1c9beaad,0x1d55437035a396da,0x6ab4de6aa6c5708a,0xc670d8d8ef93643b,0xbd8ef0d7853bd7d,0xf1ef6f59bf2b3765,0xed837837b6c08249,0x3837837b6c8935f1,0xbb06e46bafc1b450,0x783783791ca86e06,0x8e2d9269b9b19e4c,0x66c2f21ae7c86b4f,0x68fac1d99eadfd1f,0x2082082082ca2890,0xc10dbac820820b39,0xb05121821b741049,0x9e0a28a2b30436b4,0x746d4dacc276bb89,0xa33099aec793b1b0,0xbd73eb4f54bac1d5,0x7eadf54bb2f9e618,0x718718426ab09c21,0x319c20bc61c61099,0x31e109c21319c21b,0x2dab1e15a396da65,0xb09bccb61b09e38a,0x6d6613c42633c587,0xebc9b21d85f0a75a,0x7fadebef8f56fb15,0xf962bb2cd34d35d7,0x5d361761199a1b34,0xd74d7506c325f9b0,0x9b08ccd0dc6c96e6,0xba68acd8466686dd,0xa4274c233a536ab3,0x1a0de79379b0be94,0xec1f623ac1d86ccf,0x35fa63e706c1713c,0x1bdb6d81449d8378,0x178169b89e05b20b,0x257929f06d5058cf,0x6d9924fe5417817b,0x395259cae05baec,0xc965325f24b5dfc,0xd73eb3f794592f9]:=by decide +kernel
theorem a9:Q 72 [0x49118cc924a28,0xaac245861b1180c9,0x24b8c155848b0c36,0x46e23318c8ac8b2b,0x15544870984aff23,0x70582c30916370e7,0xabb08b0c76509c74,0x5855258b0aa33099,0x4c267b6f7a4c2783,0x8e3f213e99a69a6b,0xa6ba6c2138466690,0xcd35d35d3612bb9b,0x8ccd0580c06e82c,0xd05c269a430580eb,0x66c6c070d8c069b8,0x5d8496eaa5d8aece,0xfb99ed8aecb68fa4,0xd8afef3535e7fa49,0x2492492e9a2b5551,0x9921b24924974915,0x90cc656f25519921,0xb24974d1590c9199,0x21b199ccace484c9,0x54964a6c26eaa4b7,0x5066b7d9acf66b5d,0xbfa93f7d85b29c67,0xce0d86e27837b6db,0x2093b06d3713c1b,0x443655f2abe0dab0,0x3c1bc1b0dec8953f,0x1bb06f03836ae074,0x38d34679319ae7c6,0x6c8721ae7d66b076,0x67ab7dd7ca283450,0x68a2cb2ca2c90d10,0xdbaca2a9744a9ecc,0x8d14da21b05bac34,0x50652728ba2c93dd,0x16486886d071315a,0x2cdac90ed4da0e26,0x13b5d41c2e8ce131,0x98fc6c3c9b0d90eb,0x9f5a7b11d60edb56,0xfb6d466be4160b91,0xa6d360b6da0d8663,0x28f943c16b327782,0xdb654729f939c9af,0x9b91e6e46537263c,0x8d864bf61b0d8652,0xf5efe4d73eb4f623,0xac1daeeadf51b41f,0x9e4d34d35d75d361,0x761199a1b34d75d7,0x5866aa1b21c6ca0e,0x6ba68acd8466686d,0xda4274c233a5370c,0x308cdd41bcf26f3f,0xdae7d69ec47583b0,0xd5be6be4c6a3db6c,0x1bc9bc0bc0b06d27,0x6d83783781783652,0x728fe8dec1b0d838,0xb6ac7c0933f48cb6,0xac7d230567a465b7,0x980ec71b01e8f26c,0x87617f6d69fdb623,0xf6d96f8f56faddf9]:=by decide +kernel
theorem a10:Q 80 [0x924924,0x924d35555519921b,0x2436486c924d2553,0x19249269aa92486c,0x36732e3931b25519,0x929b85d5466ea0d5,0x19ba6b3594cd7fb3,0x5a8f949fbec2d163,0x36cf924924921b24,0x166d2ae2a9249248,0x6c90d9a4aa5ff255,0x2406eb26364ab032,0x4366d8c060b54864,0xc0c90d86e36032d9,0x2a9ab37c9b21d85e,0xb3765acdd46d1f58,0x3b33d5bfa3e76c1b,0xc1bdb6041249c1bc,0x1bdb644bef8dd836,0x9b89e0da25efc1b5,0x43703c1bad96ff23,0x950de0da38b649a6,0xe6c66f2f19fec66b,0x5721ae7da3efcf69,0xbb29f47c924921b2,0x416492e9a2b55524,0x9218cfc6486c925d,0x24563331979c9549,0xd925df2436e975c,0xd05aa33319ccb6e4,0xb4c95492c3cadd85,0xd54662b199addae6,0xbfd9ad5dead77e3a,0xb5dc4ec776678cfd,0x2492436492c924da,0x55c5525929b25d64,0x86c924d2552e792a,0x971c90592eb25d61,0xb2df9b6301d6d581,0x925b78d92abae065,0x9725371b0196eb64,0xc8d52b39b9b59b94,0xee67b59ba4da3fef,0x2ca7922319924945,0x155848a1398c4603,0x24929b096be0aac2,0x458dc7646e232370,0x195915a62aa890e1,0x31b2d3c8dc149345,0x8dc398b05863a2c6,0xe53284e5698b8aa4,0xb1636a8cda2ea9f6,0xf79edbdf4b6f7fad,0x17e5bdfc92492492,0x49b4ab8aa3324364,0x92492692a967c954,0x66482c975921b340,0x6a92482c360375d6,0xcb2e4c6c98d80cb7,0x632646a92cdcdacd,0xca7733dacdd96b37,0xe5a3fef3f3d1f3b6,0xd837837b02c92eed,0x837837b03892c7ed,0x230de0de05822327,0x161ed4db6d56f837,0x89af06ed4de39e39,0xdaeb29bacf7a351b,0xaf975a4d6efef28b]:=by decide +kernel
theorem a11:Q 88 [0x1b6d,0xa479379378160da5,0xba76c5e0de4de05e,0x582bb25778361b1,0x1e01e11989f48c07,0x3d2311b6f48c06c,0x30198cb660f11e8e,0x27ec5f617f6d7cfd,0xb5c3f6d77e7b58fd,0xcf90d86c361b91a6,0xc86b38192c361b33,0x382f164332f8ccca,0xea970dc0c3664f91,0xc0dd703303aa5d78,0xeb673db0bd9febbf,0x5dfaefcf6b1fb9f2,0x8a28a223b5945921,0xa24369e28a2cdaca,0x2c90d1323aa5cc7e,0xea22354ba2886c16,0x344462311b6c469,0xb0188da6a976552e,0x381b26b69fad9cf,0x6c2f6afb31d70eb8,0x76af9edabeb3fb9f,0xaaaa03a407480e91,0x5aa5b25d283399cc,0xe749cce62b54b633,0x3998dc07030180c0,0x6a975436430180cb,0x6032db0c069b15c0,0xc065b8180d06c775,0xb3dcd85ec77663fa,0xd7fe7b58fc0df5f0,0x3b9b2cdacdacdacd,0xab36506138576bbb,0x59b59b486c98be96,0x4466276446cdadb1,0x186c06bbb536b3a6,0xd69b6eda5876b6eb,0x6b673db0bd77ebe7,0x55faffd57eb1f55f,0xae1de7cbae80e9a5,0xda5d15ab892dd41b,0xe867339d2ed2ee2,0xae23374c3e038180,0xc06e96d5c586030d,0xd34b0f14dacc56db,0xa7161d283563ad9e,0xe6c2f63baf9eb6bf,0xfadac7e06faf61dc,0xc86435990db68341,0x90cd633a1985c968,0x341a0c866321983c,0xc0f9b54b90e06eb6,0xdb6d86db58bbecf7,0xcf82bca1d70eb87,0x6579ee87c9a8334c,0x669b4bae9a2b5613,0x19a4334bfe697ddd,0x61ba9b85b668ccc6,0x5e785b6698ce65cf,0x3612d79b1b34d709,0x67cd2c7e34e349af,0x12bb9ab384c6832b,0x7ba8384c6ea0de65,0x3e527efaf3e6167b]:=by decide +kernel
theorem a12:Q 96 [0x24964,0x92c924924d755855,0x25920b2436492c97,0x5921b36c6492d535,0xf92b3249199a7354,0x9549649adf125525,0x929bc6954964a6d5,0x259af38194ee6c87,0x81bd1d64ebff02fa,0x2e63319249251455,0x6122e31d88c4608e,0x230472d94d959abe,0x222aa2335c25125c,0x924a28aac271258b,0x8c39cc60a49a2e32,0x9160b0c745c6522e,0x3284cd798b8aa4b1,0x715466d37db7bd90,0xed36a3b4dd4f2bf9,0xb4cd4e4924924926,0x9aac2a8cc90d9249,0x21b2436692a9a7c9,0x24161b24934d5495,0x46649a5e92593892,0xb3c5d54964a6d525,0x9a6b8194e067b7d7,0xb2e06d4779affc0a,0xe8b25f2492492492,0x69aac2a8cc90d92e,0x26492492e82c905c,0x2c32490582c925d3,0x61255199268fa496,0x4e24aa4b25370ba6,0x354961335c0ca703,0x3dbebd970349bcd7,0xfeb7fa992fddb6c1,0xbc1bd810552706c3,0x7b020920e0de471c,0xf605e05824304864,0x8cc125aef1cf2a61,0x7446733721b0bc86,0xcc7219ed8bebff3d,0xac7ee7ce0de0dedb,0x6c082a938369b89e,0xda2687c1b560783,0x78361bd8104cde48,0x38378b333e471cf2,0xef1cf2a4b4466b67,0x21fec87fb21aefd8,0xbeb873dac7c97c82,0x1b0486082082ca28,0x82a92099fc10db26,0x774416a90cd7e304,0x3608266f45144864,0x334c60aeccbe0a20,0x9cc1659759548689,0xcc6b67419ed07fb,0x5dfb31d70eb87419,0xec67e821b0486082,0x82ca2882a920e6c,0x10db2db04368a0c1,0xd820b28a20aa434,0x1aeccae0a20aa0b2,0xcaacaa4344c6b674,0x1fed07fb5dfb51d7,0xebff41ac7c66d9f]:=by decide +kernel
theorem a13:Q 104 [0x62c96eb91d8c96,0x73739792e064bc5e,0x2ce4f8bc5f6ce3fa,0x325faf1703c59c5f,0x17a375faec6535b3,0x94f270975739c3f8,0x6fb61baf7f904104,0x1041959c1d8ae6ff,0x5135824b6982082,0x82bb5da3db04def,0xeb3779cc260fac15,0xde2fb6d35da20a2f,0x30716696e572b34d,0x6d335bed6cea9fc9,0xc11d74e25fe1c11d,0xf70477dfafd04104,0x104195ab1c144d60,0x92c260820820a2bb,0x47b609b9cd84136f,0x828828bcc1c5b4c1,0x5de2fb66e32b959a,0x6b099afd6b6729e4,0xdf6ae7f5b99e15ec,0x37f5bede7ce0d86e,0x27837b6db020aa4e,0xde0de0da6e27836,0x886cdae6cfc1b543,0x703db6041241c1bc,0x8e0daa1bc1b5de54,0x9549688cd6ce33fd,0x90d90e435dfb17d7,0x7ee3f992f9555555,0x861158ac566b5466,0x2b35aa3355586115,0x8ac662b21aa4335d,0xc566354866c735f,0xab2b357aa2b35aa1,0xb35d0c5669f54672,0xb998adb78a6cd6ab,0x709b0d56daae1683,0xa1c28385068385ad,0x9e16c87593b51d64,0xeea75bfa2e167b35,0xf28944a492251294,0x90959640a5dac89c,0x1b4482334bb5a2a8,0x14492945095912a2,0x84ac8d46c5513095,0x466b120b8a12b425,0x2a94d5643aad475,0x637eb0f5ff81bd17,0xb60de0dedb020924,0xe0d86f06f06f6071,0x243d9378368a0f06,0xcd35e0dec0824e5d,0x9adf1cf1a88cca63,0x33d8cf919a8db3ed,0x47b1baffcd68b54a,0xa5249129d46a366b,0x294cac976846b224,0x46eb44e4da3446db,0x44d24b86c756a4ea,0x253a8d46c5294bb4,0x49314a55b3154ca5,0x525ab494dc855329,0x5496ad3487295332,0xd94d61ec872dbd1c,0xb6fb72dac9c0cf53]:=by decide +kernel
theorem a14:Q 112 [0x69a69b4bae9a13,0x861199a1b34da5d7,0x4d09b0dd8466682c,0xe67374d85a708ccd,0x5d27d7a7139e27c,0xf34370aad066384c,0x66b0998d06f37dbc,0xd70fd3658e9d26f3,0xe9adfd16f3e762f4,0x8f48f1743d2311c8,0xcf8e7bfd2356466b,0xa1e91eda460bd953,0xdbe576db03892748,0xf03a46ae0712484c,0xded94e06b67ede4f,0xb653edf0df6c3725,0xf2a98d531ab0354f,0x6f0d6e1618ac6663,0x15c2d535aaac308a,0xc563315f6d5199ae,0x862b54e9e7375656,0x70754566b57166ba,0x18ad595ccc566bc7,0x166ba184d555c22b,0x358acd70b5b3c2f2,0x65357389ff86b7f5,0xb7c2ca66be4f1e78,0x761b0de6633bbbcc,0xc67af7998ce8e72f,0x5e7b15cdfe63859e,0x9cf3ef331ab1eb6a,0xc7ad9e5d58f5b79b,0xe170b29e4ca6ae7,0x13bf0dcfeb6f299e,0xd62fcedb6c5e19ec,0xa9e3f2bb62f17b03,0x892762f0395db17b,0x160f6f2cdc9d1924,0xb07124ad1cd29ccd,0xd8bf9362fab9d8be,0x5362ff0df6c37d1f,0x3867a47b6db2a787,0xcaed8bc5d0f62d76,0x77fd8b54d7b17b17,0x8bd81c75f249d8bc,0x59c9f0395c0e2490,0x99b035b3b17ca6c5,0xf797b17ca6c5fe1b,0xed86e4be70cc66bc,0x7c33d867b6c2b199,0x8ceef95d8edfb178,0xecfb16a9ac919ec7,0x5fd976d5fed9cc9c,0x71fcbbcae5de39ba,0x2b159ad6ce6b3ab9,0xaddaea9f5d389bf8,0x725f7d8cfddb6ceb,0xd23c63c4b3a79d1f,0x16f6d8bd8bd8bd8b,0xd8b07134ec5e2c1c,0x5bc09b7f62c9d180,0xdd60bcf62c9d180c,0xc6aa70194e27ec5f,0xc9b17d5cec5f133b,0x17ce7ecef61bd6f9]:=by decide +kernel
theorem a15:Q 120 [0x2c169b4,0xda6c16b34192cc72,0x305a6c1687743782,0xc960b9182d0cf9b4,0x2fbaeb6db4dbcd56,0xf4379a15d7bfc35f,0xfaeffd65af7d5ee0,0xaf737fbc80402000,0x9004020100844,0x3a8d5810000014b3,0xa0b0084302803121,0x49741669c1cd3579,0xa4f7347af8875cd4,0x27e27f704104145d,0x44134904145d4414,0x239a4a07c9680fa4,0x9609a086cda507f8,0xd269a837819bfcb5,0xe4ef818f3c55e1cf,0x417a09e067ef0061,0x8618002218618600,0x98140f818608806,0x4230c30440309186,0x82049bdc9323928,0x1724b4e48f1cd0e3,0x96c14fb6db220c26,0xedb23a105acd01fb,0x644187320bcee751,0x259bbc9663f4039f,0xfc963bf3186fde60,0x9f75dc71a5da5d09,0xc388cdd0d9cdda5d,0xa5d099fdec67ef77,0x119ba0b399cce6e8,0x4cb71b19aa5e26e8,0x2e979d38e29b59e2,0x6b31e34e263a5061,0x32592fd6fb353acf,0xf965faf915386dfd,0x7cfafd0061800008,0x86180c00101030c1,0x100a346030442240,0xc104093739262f24,0xfce495fc918f9a29,0xf2d825d249248590,0x9592492169509592,0x1a5242568a3ab3b,0x3565d8ea64d0de26,0xdfc4c4f1b267e23b,0x7c4fbe13047e27d7]:=by decide +kernel
theorem a16:Q 128 [0x5a190c8440880118,0x4321108a0234046,0x105521011aa45aa,0x916a74329d492701,0x9d1ce651f01901c0,0x62b701a41c0610f4,0x8fa45dd769769769,0x4dba63c55788cdd2,0x180dda5da536e82d,0x21e90777119ba0b0,0x1bb5b01c8ddb196c,0xe65b7580f374b0e9,0x4da6f1a713192f13,0xefd2c3c4964bc587,0x4a0d58e73f593aef,0xda3ecb563faac7f4,0x1fee6fadf28944a4,0x9252425640a055a8,0x156a866052252934,0x2562416282a12b12,0xb17584a64905aa7,0x3754d7ea945d51ff,0xa25d0ee1307baa8f,0xf041041b59441549,0x41463a22334145b,0x9a0a3dcd25834828,0xefa6da51ce8dfb19,0xcbcb9e50fb18fdd1,0x1e86fb183bd1ae8c,0xfdb6d81049276d81,0xc4a31f2b81b49c8a,0xf01a2333938cccce,0x3345fbacb7f5b433,0x837c05e00c300001,0x10d9363018002605,0x16e061808c2206c8,0xaf0047313041d927,0x1f24cbe4a29c92db,0x923ef39a17cb60d7,0x4924921642564924,0x85a5425648069490,0x959d05c5ab2ee271,0x7c4c9f1b27fe23df,0xc510e13063e289f7,0x5da5da5da536e98f,0x155e24b750603769,0x7694dba0b44ba23d,0xdc496e82c06ed6c0,0x72301d6cb6732dba,0xc06abfc69c586f3a,0x1e2887a5878b0e94,0x3fab1ce1eb275dfb,0x47d96ac7f416ee6f]:=by decide +kernel
theorem a17:Q 136 [0x924905,0x145868a4cd2482c1,0x413531f052669051,0x459a11499a105eb0,0xc16615d985945365,0x442677f099a1da65,0xef09911d561ff098,0x4fc2698724924924,0x935d5615466486c9,0x24924d2554bf92a8,0xcc90592eb1992680,0xd52529e4c8c97492,0xeb68bf26364929b2,0x5c6e954674a0c96a,0xb754961335c0ca70,0x3fdacdd6af03e5a3,0xfef28b25f3b6db22,0xaa4e4b7e441d92a,0xe0824e0d88d16f80,0x78966a24b199ddc6,0x694719979c87e347,0x16b87de069770000,0x618088000618098,0x14b78036186c0b02,0x1821808c029d190,0x24ede499fc92ef92,0x437252ce730f796c,0x26e0000000804694,0x5000000234ac8000,0x402320046008c64,0x10451a1174ecee99,0xddd2eb9cc67ee8b3,0xdd4afcac25e00000,0x4406180004c0a5,0x5c0d81606134206c,0x18468af104049d,0x7c93379294f2527e,0x490bce61e78424e4,0x92492492e9a2b555,0x19921b24921924ba,0x48ac86634a392a8c,0xc90d8ce2649293f7,0x4d1590d064921b21,0x9cd14e4b4c954664,0xa6e56ec293775062,0xb2190cd6757359ec,0xd6aefe526bd75ebb,0x1df919fa92492000,0x85a83283291a024,0x92082652082645d5,0x4242645954242661,0xd3e1b1e149e103e0,0xafe243c76117892f]:=by decide +kernel
theorem a18:Q 144 [0x8,0x2430080402001100,0x4020100808640100,0xdab300805141b804,0x22347780502686c,0x30135088934f4e6,0x951cd5239a487398,0x8bcd0b7aa9ff0410,0x49609a6a20aa4820,0xa223341259a08cc4,0x6a3f05151b820311,0xaae8ccd679f3594f,0xd45ea27173889e16,0x16735a7dd146d659,0x4594552446236517,0x5125aa88ced50fa3,0x4a0fd1a4919b2cb0,0xcf2e6b29b91fc6ee,0xc350bb0c2be6b4ef,0xaaaaaac308ac562b,0x35aa33159ad519aa,0xac308ac570315a0d,0x5219ad41e2b31b6d,0x40ea90d23e8d7565,0x682f54566b553fe6,0xb4fb8ad3de834f3a,0xa3395ccc56dbc5b6,0x6b4ef84d86834eba,0xadb55c2d07438594,0xe16a32378d7c5be2,0x175bfa2c86435990,0xdb6834190cd6334d,0x3a65d06834190d2e,0xe634e790d22e8cfc,0xdaa5d04e434e3a6f,0xc66db6db0d36edb8,0x5f8e86b173d9eda0,0xeb3f5f3ae1d70eb1,0x758fa6bf90000080,0x4002200820219004,0x210210042211468,0xc086d1a01410119a,0x78f34bfe6915cd4c,0xf9cc41e6855d54d3,0x9249249249b4ab8a,0xa332436492492692,0xaa67c95466486c92,0x5d61b3406a92a92c,0x660375931b25575c,0xe36032dd6c905aa,0x6b3486b3729c6fcf,0x6b3751acdd26d1ff,0x798a3e8f90080400,0x2200b24300a04,0xd4c78062a0100820,0x21814aba00804468,0xc708108028202334,0xf0e6a5fcd2fb9a44,0xf39881cd0a3aa997]:=by decide +kernel
theorem a19:R 152 6 (p [0x249241451,0x41868a4c26496c16,0xa4a283798525121,0xcd20a28a4cc29334,0x2a87d6182bb3022b,0xb3421b15d95114d9,0x51099f1c266d7699,0x57c264af55895c26,0x18709a9ff6db6041,0x24ddb06f038941be,0xd81049ca7764179d,0xc0b751259efc966c,0xf75955c964a73189,0x3d4dea6724924924,0x934d5615466486c9,0x71324924363324d2,0x5552f92482c96492,0x69aa92a8cc991d24,0xb2712566486c378b,0xaa8cdd4192d56ea9,0x2c266b25c4e06538,0x1fed66eb9f81f2f3,0xf794592f90082430,0x800000440100805,0x921804028a0dc020,0x86401008408060,0x20142224d3db9aa5,0xf34a9e6927ce6247,0x342feaa95c919923,0x324924934d555546,0x6486c92192432496,0x4a95cd6d9a8354d6,0xa86c86a8ccc64926,0x9aaaa1b546683a19,0x21b497a3fc909a13,0xc954964389921b09,0xaae13190e26482c5,0x633219aca66b3d9a,0xd464971c38bdc47f,0xb459af904104165,0x1441549041651441,0xd88d1ee09a84705,0x50466eb2ab233319,0xebcc6a4f2478dfc5,0xde2373185dcd6a0f])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp10u3d2
namespace Cp10u3d1
def R:=m8 B p10u3d1 p10u3d2 158 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d1 i n:=f4 Cp10u3d2.safe ok
theorem a0:Q 0 [0x33198ce2633a192c,0x6663b19ae066ba18,0xccc2e333178ce264,0xb7598ec66b1638cc,0xd62bf19c4f462b7d,0x18abcc657f31ba0f,0xcd65ff198a9cbbe2,0x9fd18a5f4659f147,0xe8c50e27f3d39afc,0x4ee4b41f9ac4de63,0x3b3a13ca7733df29,0x3f7de4e1f1389985,0xe2651f28ff8fc743,0xa1985c4ce51f28f8,0x97c4af13127c4c48,0xe23f3bb88dceee22,0xf113887ccbe21732,0xf883cafe89fc99bb,0xcd2e6072db9abcad,0xe7372a3f3c92c96e,0xb75bacc2e4b89d8d,0x870379c0e864b89e,0x8c96eb30b92c40f6,0x32587fc3ee4b81d0,0xc961efd1879c961d,0xf31b9e9cb3e1d781,0x873f461c7ad991c3,0x7e1b775997fd61af,0x759f7c34f5b81991,0xeb6717323867e066,0x47f597fd5fe532c7,0x989f9303fbef28b8,0x9c4cc2e61728f947,0xfc7e3a1c4ceef132,0x8f947c32e18f89d0,0xc30e83f41f9d9c2f,0xe1770b7859ccbe5f,0xf32f857cbfe71744,0xf953cf5e72f4996d,0xfd2afa4cb8fcf263,0x31d8cc6c331b0ca3,0xe63a1bce16f3a198,0xfc663731b0cc6c32,0x8f98e861570a798d,0xe74331851cbbe5df,0x3d3a0fcc662f35f8,0x4fde662f31b84deb,0x612fb1997c24f5b7,0x995feb665f79847d,0x8657f7995fd86117,0x473843cb1e5eff4d,0x5fefbd34efc4e266,0x1730b947e27e3f1d,0xe8677789947c20e,0xff07bc4e860ef07,0x3837cece0d731783,0x3c18e65f2ff82fcc,0xbe5ff05ba27f8666,0x72f7fa56ff4abfd3,0x37bfbc9acd70381b,0xccd70b85c2fc66ba,0x1c2e866ba1c0cd6f,0x3057c2e170b05395,0xfc13e6b89c2cbfe6,0xb8997fc12e08f043,0x9b7cdbf0b3b3967c,0xfe6df3179ac0ee0,0x6f03394bfd605f81,0x997e165ff297997c,0xbce0572f39c5cbce,0x4f2f39c5d54efb0,0x239ef939bf293e9f,0x4e271330b985ca3f,0x13f1f8e87433bbc4,0xca3e03ff1f8cbff1,0x301b80bc04e7673b,0x398bc03e01700799,0x7cbfe65f0039c5d1,0x3e69f45961ce1e54,0x745971d3be6f7e79]:=by decide +kernel
theorem a1:Q 8 [0x6d837837b6,0xc882a938361b30be,0xdec1bd91ca86c86,0x46fd88cf8368917c,0x121ec45744154363,0x35d905f16f34d119,0x8e3c6630f19913c6,0x62a70eb85fc27e0d,0x72cf81fd966d66d6,0x6d4db283b486c90e,0x95588d9b59b536c8,0x2ed21b20b22390fd,0x911b252711c8d927,0xf88f3623cd80d776,0xa6d374db48f1ed6d,0xd263b5b75b1c38d1,0xc5fe5df123d6c37f,0x5b097d6c86e06f00,0xb82c169b4da6c16b,0x34192cc72305a6c1,0x6b30590bc84e0b91,0x82c83f9b293bac82,0xef34d903db66471b,0xf8cfc5ee29f11f99,0x1c36e4071ff819c0,0x1eebb8e34bb4ba13,0x87119ba1b39bb4bb,0x4ba131fbd8c7deee,0x233741673399cdd0,0x996f1199cc7cef31,0xefd2f3a714dacf1a,0x7131d283f58ddc66,0xe2ef14b88dfd61af,0x93831fd605ff58f,0x5cd34d36975d3427,0xc233343669b4bae,0x9a1361bb08ccd059,0xcce6e9b0b4e1199a,0x3cfa478f4e27384c,0x74a6d568331bcc6d,0xef316f89fc43e1a7,0xb3bcc23e5e702bb,0xcc77e95fa1991c76,0xe57f2bf8ebc74f43,0x2ffd0c73e39746fa,0x37d09e38f427d0c7,0xe37f4078ddd01e5,0xff3178dbd2ce8e73,0x23aa9cafe532e794,0xf26532a7843f86fb,0x34fa27f919d0c674,0x3198cc96333198cd,0x66b35d0c671319c4,0xc674325991c96367,0x3195fc9651f358d7,0xc67e31ab92cc6633,0x58ccd743198d3c68,0xe33f758cddd70319,0x78ccc2ef361c0c64,0xe4b28f9ae86632ff,0x97fca773377963cf,0x5e58f333811d1713,0x89985e2665f28ff8,0xfc65ffa18c7c62e5,0x1f28ff8c61f43183,0x8bfc5ee7771779dd,0xc5ce62f16f997c5a,0xe65f2ff8b3ce2e89,0xf2e79ecd2e627397,0x97bcbde7b2c3dcf9]:=by decide +kernel
theorem a2:R 16 5 (p [0x18360b89e0ded,0xb6c08249b8378168,0x82d0713c0b84164e,0xf273e0ded8161b07,0x124d7db020939905,0xe7702dd44963b725,0x937c9636775899c9,0x620731841c15e03f,0x246648cc924924d3,0x5555519921b24864,0x90c925924d735b66,0xa0d50d90c924d355,0x5436a8cc90d8ce26,0x44721792131fb92a,0x8cc94d8ce261355a,0xa33750633899ac75,0xe6b1af9ac4be1ff0,0xcb855c1ff0b0539a,0xc99e4321acc86db4,0x1a0c866b19925c90,0xe834198c8646f319,0xc98e43f213e6ec6,0x3ef219ac97e4b761,0xb6d86db25795fc74,0xe2c712b87dc31e14,0xf07b95fc13e4a724,0xfedb6d8178360da4,0xd3b6d8178360e249,0x2fb48c36088c9c23,0x91e39e0736235992,0x33ceb3988f4639f1,0xab8c7f462b7d1879,0xf4648f2ef839c11e,0x2fdb06f06f6d814,0x493706f02f6d81c4,0x921f320b41c4f02e,0x123fe0de9186c111,0x9388aec82ca4e41f,0xc73c736496397258,0xc5c96477d18abc96,0x1df2ef837c10e027])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R:=m8 B p10u3d0 p10u3d1 21 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p10u3d0 i n:=f4 Cp10u3d1.safe ok
theorem a0:R 0 1 (p [0x44e2639e39e1,0xaf13f1f8e874332f,0x8986b853f8fc613e,0x12f1308f08731f31,0xf1e707f07706f217,0x6721705f2cf4570,0x5704f04703f03702,0xf02701f01700f007])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp10u3d0
theorem close10u3:¬c2 full b4 (b7.s0 10 3):=Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R:=m8 B p11u2d7 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d7 i n:=f4 jb ok
theorem a0:Q 0 [0x428002091,0x12400a000280820,0x9095220245248214,0x2928a85142928a85]:=by decide +kernel
theorem safe:∀ i t,p11u2d7 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp11u2d7
namespace Cp11u2d6
def R:=m8 B p11u2d6 p11u2d7 8 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d6 i n:=f4 Cp11u2d7.safe ok
theorem a0:Q 0 [0x2ca00e2ea259004,0x9248d482486490a9,0x252a4a5492402092,0x4921454129524924,0xa5494a92492954a9,0x2480412492485485]:=by decide +kernel
theorem a1:Q 8 [0x50464,0x9a4044090880002,0x902104c200045046,0x6400a404c12136b1,0xd5a8001000083a00,0x300200314d924859,0x9490b158b495154,0x6fe22919b0011002,0x46800808c402329a,0x6892410022cd6496,0x5085d6552a965007]:=by decide +kernel
theorem a2:Q 16 [0xe8a0000562a00000,0x4160a00001a91a06,0x2601115a0511500,0x91a0220441145,0x2288a88491a85890,0xb158ea92bb0d42aa,0x6800080480002c00,0x88515005802,0x32a2050410032004,0x9d00046288815144,0x520422004d04d00]:=by decide +kernel
theorem a3:Q 24 [0x90000580000,0x1108002c011951,0x1360000885150110,0x1160451955546fc,0x5046609401018a2,0x4280000004110080,0x182080820000200,0x8c511111440000,0x48d0004620118881,0x4104008808816001,0x902c542214aca155]:=by decide +kernel
theorem a4:Q 32 [0x2051201456,0x24844120c8000880,0x225432126506400,0xe80118804608a,0xaa04514560424134,0x1040450010000822,0x110000c13600001,0x4620118889b0,0x880002079504,0x8414003019003,0x210101120740b32a]:=by decide +kernel
theorem a5:Q 40 [0x480011880d11090,0x20000200008c4068,0x885300000c800440,0x100000640022000,0x8b04420ca0880001,0x1000446844259044,0x46200088d088,0x4994282028233020,0x4d0242200000008,0x220100030000c136]:=by decide +kernel
theorem a6:Q 48 [0x16500,0xf17512c802490000,0x8000231008c444d,0x8000049d00046200,0x188814d740000400,0x11880462226c000,0x246800231008c44,0xa08202823302004,0xd028221400265048,0x1012242208000009,0x231008c442141]:=by decide +kernel
theorem a7:Q 56 [0x4828a2c,0x2459aea2a3059595,0x4172a30d9b091450,0x7e0826816a35802,0xeb50000127400602,0x629b212414502,0xe1656751aeba88a0,0xaec492922c894292,0x8984aa0b5aeb005c,0x115d04000049d008,0x188525d8a2240a,0xa5d35d40150b9296,0x5085d6552a96500f]:=by decide +kernel
theorem a8:Q 64 [0x404e84a9210,0x880640499019,0x8c89520132a54148,0x1451452c34286c00,0xea10a24812412402,0x403faa5aa6404ca0,0x900beb024a288916,0x5d35d40145159145]:=by decide +kernel
theorem a9:Q 72 [0xc8028000940a,0x40004024a508,0x2027492952099482,0x9500404945425289,0x25512027924b224c,0xa414a82027082099]:=by decide +kernel
theorem a10:Q 80 [0x44032024c,0x80cc644a9009952a,0x4824a0a2cd7502cb,0x2c12832ca0490514,0x5154941d66ba8146,0x16282bb000008a0a,0x693c92d4e6fb0b8d,0x2485909490b158b4,0x951546fe22919b00,0xc8000a00004a0500,0x665025030024]:=by decide +kernel
theorem a11:Q 88 [0x8241,0x32924190b501f4a2,0xd45d44c28800494a,0x10405e9252a41329,0x52a080bc2082640,0x405e84a924821006,0x4000500012814048,0x2950040494542528]:=by decide +kernel
theorem a12:Q 96 [0x123,0x4044088228a45115,0x112492ab24912040,0xc808851500592a2,0x535592551202f92,0x4b224c800100102c,0x50d0c8159028a,0x24e804440032,0x9ae89241003acd64]:=by decide +kernel
theorem a13:Q 104 [0x2490b224a4762,0x76591322aa800004,0x11880462226c0,0x900005800000,0x110a2a0220022c0,0x8a32aaa8dfa49d52,0x440a42c806e0ca6a,0x86a22aa880000800,0x23144444515120a,0x5352081492952099]:=by decide +kernel
theorem a14:Q 112 [0x4,0x40091a0020231008,0xca8a324a0515450d,0x522962352922942a,0x244a1a2212881214,0x44000103ca82,0x420a2cb049201,0xfc8a58a01fa8824c,0x84a01f8954010028]:=by decide +kernel
theorem a15:R 120 6 (p [0x12492512885100,0x22829a4dac96,0xa737770b8c000040,0x11880d110a6000,0x2200088d0884b20,0x8a494a904c81228a,0x2b0212082c037145])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d6 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp11u2d6
namespace Cp11u2d5
def R:=m8 B p11u2d5 p11u2d6 126 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d5 i n:=f4 Cp11u2d6.safe ok
theorem a0:Q 0 [0x2c89492162c4a490,0xa8944a88984ad11b,0xd48c74515a08249,0x209051040a120412,0x4824828820509104,0x1249048288205090,0x2526b225149148a1,0x335920ba8a2a1521,0x45145d45150a90a8,0x5150bacb2a952d65]:=by decide +kernel
theorem a1:Q 8 [0x2,0x824920a21204a4d,0x644a2926b2449249,0x5721b898e244a889,0x166314588b222645,0x5c750a9644a25659,0x1a284d1309252485,0x44c25225444c511b,0x10b08a89596468a1,0x344c255492151309,0x44a25444c511b10a,0x2b16684ca66170a6,0x8b084e4945161908,0xb35860b21160b2c3,0x2c16116144a2512b,0x2751a284e4292509,0x59128544c256151b,0xd488b08b0c82b98,0xc145158b0c861b0c,0x928a2c32115d9a14,0x67d6182c84576684,0x162cb08aeca8c20b]:=by decide +kernel
theorem a2:Q 16 [0x9408,0x240249249003a496,0xa96a924924925a80,0x8048129249003a49,0x2490a89591289590,0x38a2b8aa250a898,0x4ac9425692ab2946,0x8aa8aa8492016b2a,0x4894824824254259,0x500900877aa41208,0x21aea10492094424]:=by decide +kernel
theorem a3:Q 24 [0x24d64526b228,0xa2802ea24924805f,0x50925aa492166aa2,0x48944a4803e48562,0x5225291d88948914,0x9509448bac9ac884,0x5145147548244924,0x8535425244a468b2,0x24a456292c42aa2a,0x104124924801d44,0x9449249532589243,0xb43b402092492514]:=by decide +kernel
theorem a4:Q 32 [0x2,0x40240d4924928928,0x120128924a250482,0x560d60914d628a4,0x926b200ba4320828,0x92d521529ac5aa41,0x281249049040c410,0x28482403582cd628,0xa49359003d244a59,0x44642554894a4762,0x489149510bac01f4,0x2c2a41355007d49a,0xc8945245099ac84c]:=by decide +kernel
theorem a5:Q 40 [0x126b2211450,0x28ec824402082492,0x4809d45020900924,0x92404e92d56a9249,0x2496a02012192492,0x2749242a0921920,0x270b595249049211,0x29485a5425952492,0x14d50949522a891a,0xa2262262885c4509,0x90352492494494]:=by decide +kernel
theorem a6:Q 48 [0x92406e9235294248,0x642a012406e02492,0x3524924809d24a50,0x90090c9249251281,0x20121924924a2504,0x820560d60914d628,0xa4935900bd219041,0x4496a924921529ac,0x5ac9ac8a4d645228,0x5f12492405fa849,0x2d52492492166aa2]:=by decide +kernel
theorem a7:Q 56 [0x22512895904d0a,0xc509c8524a12b225,0x4256165860ad3a2c,0x22c320ee4916aec9,0x24b24922922d5d92,0x4960920912509502,0x406e90c925123424,0x92037091a92510c8,0x24121da48d491a91,0xa91a925221d8491a,0x209249235249248,0x549248d4a449243b]:=by decide +kernel
theorem a8:Q 64 [0x49248,0x643209409284a522,0x5104924a2ad44320,0x8241250249243219,0x4124125095224a2,0x9249255a8ea1904,0x82422510492492ad,0x455a190481a92112,0x50240240d4924928,0x9281201206a49249,0x4494410492414424]:=by decide +kernel
theorem a9:Q 72 [0x24,0x90c165161868b0c3,0x6454763b1619a15b,0x7141bd1067985666,0x84162ba2b05f9856,0x7556f855bf575905,0x78e8c00022830106,0x4292494c9e49e69f,0x5541749248590948,0xa490aa994829d511,0x31d662363ac8b0ac,0x28ba8ac594562ca8,0x8b2d228ee5945945,0x4f94515ea08e2ca,0xe8b2ea2b94d96594,0x562a82827a155320,0x22502a940ec5400a,0xa141000b28b28a2,0x812a2b5740ec7604,0xb6a148965a409515,0x29a24b25d411e51d,0x81ada84035c84035,0xd40fd6a0ea2c0400,0xa5965528ec6a86ba,0xcd41d7503fd45892]:=by decide +kernel
theorem a10:Q 80 [0x9228a4,0x9458283fc8268283,0xb8804c8520080a14,0x88841451751a8b2c,0xa00d2a104a34a019,0x25d4a63b65ebcebe,0xeae4faab7c928a2e,0xb2eb2ca3b94762ea,0x35b476291201ab2b,0x57401591ab2b5744,0x640acebaab7ad5dd,0x63a9249490949246,0xc94c20bf10315a6a,0xb78b2028192aa886,0xd6c2a28100600009,0x42060300cb20ae90,0x18005030a800c008,0x80c041a4a6925325,0x19c957fa7d856de5,0x420a28ba8d759650,0x25d25935298ed97a,0xf3afbafbaab7a48d,0x505881489d7586a3,0x6545230d48c25397,0xf65c37bd5eae156f]:=by decide +kernel
theorem a11:Q 88 [0x6,0x4221908a000642db,0xb2b6e043f0838465,0x1432196579d3ac85,0x78675640b0c20b65,0x1651651751a51643,0xfc3df1a596435e10,0xef6610582e490514,0x5861a2c30d925145,0x86030d6b8a1ce886,0xfc075860acc76156,0xf15d6435e3b28ad9,0xcf4924ca365161a,0x917431d254aa6514,0x572940a753335a63,0xab46654456439514,0x400032110c8450a2,0xb003216dd95b7017,0xf82dc2328a190cb2,0xebe19642bc33ab22,0x5845643655651651,0x74d0a7a516427c25,0xf1a596423e105764,0x564321c914524134,0x1421c402642d2076,0x2815913216913012,0xd429028b25165145,0x928951975740ec77,0x96d429004a8a96,0x9005644a8a969111]:=by decide +kernel
theorem a12:Q 96 [0x249228a494,0x5828a7c928b05860,0xa24e26904d007f88,0x2022809f124828a2,0xc30d16186c928a28,0x93a228fac3058668,0x5c62c2c87bcc2c32,0xa30d6bca2b6425e2,0x200b0582c145628d,0x40a1182adbc008a2,0xc16914087c160b28,0xabcf280bf92cb268,0xc4641451679f8b0,0xc544fc4de043c065,0x7454454661275b71,0xd837c166a45a6616,0x50e79699519b0000,0x44021100a0c84404,0x4028bafa37083806,0x50110ca2bce9dc16,0xe01d40b0adbadb82,0xa28a209a8897d20,0xce0a2088fe20a2c8,0x6fc2c893a33adbc9,0x31828a2c30d16186,0xc928a2db342e3169,0x4447e6d6182c2c88,0xb8b6cacc2adf2d2c,0x847c6524ca452164,0x3522a954a42c8652,0xb275d05f4cc66684,0x1713b1d6415d2336]:=by decide +kernel
theorem a13:Q 104 [0x24905,0x145868b0c4649451,0x6684514f4451f586,0xb3522bac88bcc2c,0xb0caeb230f111492,0x5249216435229242,0xc8652082d3aa4c4c,0x75911789d8eb22fe,0x9114964018011000,0xc20a6925325c7c9,0xb5d3bb85c692490b,0x2129149216432904,0x16b275494c759177,0x5a4a89b1d6433c53,0x590000220000c888,0xd34a66cbfd37b375,0x70d6b80300220301,0x3296529ae94e965,0xbb7b77570aeb8001,0x4400111a110e94,0xe997f76f6eeae156,0xf468b78b3ac8d645,0x7d614d6455d686c2,0x92a9d522b0d46a42,0xc86a36535446c14d]:=by decide +kernel
theorem a14:Q 112 [0x2211000010,0xc84432114e84400,0x11880462226c1108,0x8000091a19088642,0x29d08800231008c4,0x40a08200b20a05b4,0x51a8142305077005,0x451601414059454,0x514913000001100,0x800a0c8440440206,0x4417280886404750,0x8d141dc50410000c,0x84404000c8a40662,0xc8640663213a991,0x4104000321101274,0xc8a406620c8640,0x663213a9d9514641,0x5cc60a28ac586c22,0xc213925145908a31,0xe882e6d6182c8457,0x5905cc2cb0ca6b20,0xb888b0c324828a2c,0x21390d8649451619,0x8b4cdac305908ae,0xcc2cb0caec445861]:=by decide +kernel
theorem a15:Q 120 [0x8,0x8000610680124a64,0xa3392afe6fb0adbc,0x920a28b0c345861b,0x24a28b0cd0adb8a2,0x9e88a3cdac305666,0x84162bac88bcc2b3,0x2a3090e57590cf88,0xc01412d00610514f,0x8040801340820800,0x3000008220600028,0x8a38430040100102,0x98000001000008b2,0x22e10c001101110a,0x600000048d00008b,0x219e10c001101110,0x8506401412d10110,0x1905905244d02004,0xd024220000402000,0x208804021100a34,0x20100030000c136]:=by decide +kernel
theorem a16:Q 128 [0x804000048d008,0x42211088c090d1a,0xb1a0b00800180800,0x18a6c00642200080,0x4311419088642b,0x1d54814c644d800c,0x8440012a40200662,0xc84432114eaa406,0x63205041020b0542,0xd228d40028228910,0xa2cb10a280508292,0xa600000108805064,0x2200c8ca00442219,0xd404422882c52414,0x68a48cb82c00000c,0x8450000645803219,0xc8ac80c8651058a,0x4829d84ba0b00000,0x3211521000645803,0x22b20321995d653b,0x1d0000004800022c,0x8bf8400022022212]:=by decide +kernel
theorem a17:Q 136 [0x93a000880,0x952e8d38088c2200,0x829974360000010a,0x4e800601265d19f0,0x30c0026a05d82800,0x20000c814b222,0xf100c81010032886,0xd6c9140800000240,0x18065917f480d30,0x1481520490b480,0x28220a0fea5450a2,0x402c51014028480a,0x98081242d2289400,0x2820230514f52a28,0x5245120162880a01,0x424054c005201511,0x44a00460a0ee00a0,0xa951028228a00a0a,0x110a80b011300148,0xa096c090134828a2,0x8990a489a0484400]:=by decide +kernel
theorem a18:Q 144 [0x24a1490b1248572,0x530853c516321525,0x15a15c22c0001800,0x90ac00196425d203,0x4c0005036a940180,0x25880060196423,0xd298000ad9400000,0x23200010b21ee01,0x1990d8b00008cc82,0xc544246030105249,0x2922c9252030d6bc,0x452250aca2612c82,0xd0b2c158229a0800,0x10a0ac0019642,0x5c0054180201008a,0x852c24560000008,0xa468440088002204,0x40105228a14d3451,0xe4905145861a2c30,0xd925145466856dc5,0x3511479b5860accd,0x82c57591a798566,0x546121caeb233f11]:=by decide +kernel
theorem a19:Q 152 [0x300064,0xc02101006c0b0c,0xaa91050645636e99,0x488a800032004000,0x21643de201902020,0x6510da04148a040,0x85056002032,0xc877819401164863,0x30d15ab7ac32140,0x10000640a590,0xd78808080196416b,0x648a040000012840,0x300cb219e901a60,0x281654003a03a0,0x88000015a56ba18,0xe1d085280ae2528a,0xc000000149d03013,0x30c0a45d419646,0xbd24800000127400,0x406590af012011c1,0xb1814cb2b0c90a08]:=by decide +kernel
theorem a20:Q 160 [0x52cb2a9476354,0x35d66a0eba8dfea2,0xc4900000020000c8,0x14c4032040400cad,0x9228000001284003,0xca406184c00050,0x28a80000000a0000,0xc819905c40320404,0xca592281000000,0x400019029645de20,0x19020200652c9140,0x800000248800000a,0x56ba2be010868080,0x50062429200003a0,0x2400000295ae8ab8,0x4200a00c4852649,0x5145861a2c30d92,0x5145866856dc5197,0x4451e6d6182c332a,0x1b161646de616d94,0x570af3cb4b235f1d]:=by decide +kernel
theorem a21:Q 168 [0x24905,0x14556122ab098ac1,0x55995718aa8ac7fe,0x61d8ec51f7447bc5,0xb651e75477e5a511,0xd786c51120542cd4,0xa8594a72a1f8ef9,0x95272fb28e7ca2ca,0x2c162a04b6ad6902,0x8ec7629025b54b48,0x12ca39ea5a650000,0x221841804292494c,0x94993cd3eaa7b492,0x4b59624921dd2a24,0xa98a538c529c7549,0x2490b22492169512,0x522b115a4a09b115,0x8549249451248951,0x4491248b202b4162,0x15232592ea38f28e,0xc0d6d4201ae4201a,0xea37eb5075160200]:=by decide +kernel
theorem a22:Q 176 [0x1092ca28,0xec0ec763b12ca3ce,0x4b6c9651cfd40d7,0x4d6d8a6b4c4924a4,0xb1228943b1dc20f0,0x5234d1df92903c85,0x6b6a763b0a6d6b4b,0x2000000952011100,0x8a23ae032952033a,0xbb4a4944b54928a0,0x4000028022f500,0x3a49ae57a29ec600,0x110c008292494c9,0xe49e69f5571a1241,0x4502e145d46bac92,0x94e5498ef997d97d,0x9479d24a48b2250a,0x4a261289d7554a6a,0xdeef77bd5ead51df]:=by decide +kernel
theorem a23:Q 184 [0x2,0x512092242050b2a9,0x8a482947639f024a,0x292020b241489c5,0x88ec0800a0a9510,0x2800505083b03b14,0x87d6a2c044c02912,0x88772c1487e45477,0x51448a0a0c1dc12,0x451133502c16529c,0xb2fe3bbdcb7b9757,0x290389145085e043,0xb907dc7604c85240,0x1320077083d0ec00,0x12a400411ef02,0x903028346ac00301,0x314d924921644,0x94452548b218b52e,0xf35b614dc655b36]:=by decide +kernel
theorem a24:Q 192 [0x2149d03018049903,0x4c002ea05982a44a,0x49491240a56c5644,0xa526558fe22b0b2,0xc056150000002548,0x42180001490b,0x24828a2c245920a2,0xc22b1ff1602aa1b8,0xacc065d4596aab31,0x5184ca8c80828241,0x40a52d0129651e7,0x28485954c520924,0x9491644a24525425,0x559a4a43551df88a,0x165988229a080000,0x2548c000404511d,0x700149284e328880]:=by decide +kernel
theorem a25:Q 200 [0x92494916489,0x4a47622932891495,0x9556685d64208ae,0x8292490b12a62a64,0x2578a42a424f8a12,0x3c246e0000004284,0xae002032a0c00056,0xb0923f0002000085,0x93c004064005400,0x85ac248bc48a2848,0xf04d62847f121015,0x1422f085d5249292,0x23612374b14a4a62,0x488bc5856acc1498,0x8a46808808,0xc44008811004148a,0x2853400000148400,0x1100152903221b18,0x22c00832bac8a88]:=by decide +kernel
theorem a26:Q 208 [0x1048,0x2012d400814a5a28,0x485d548520000190,0x4405a0216a44de9,0xd09133a095a48e46,0xe244a137c1358141,0xa8508fc509412250,0x99e09ac420d42845,0xe2848582c1755059,0xc78b1914160de4b0,0xcd443212f8000002,0x2962300301906520,0x829109a14000001,0x4840640440054582,0x8010455456b31228,0xa12fc1358826a242,0x320a2b416a1d175]:=by decide +kernel
theorem a27:Q 216 [0x904912,0x2caa6292528ec81e,0x494b54400000001,0x415088442211aea0,0xc0a110104f0b11a8,0xa1614120904b5090,0x294b45090baa90a4,0x1244a4a48b244a52,0x3b114292a12aacc5,0xd6117822ba0a4814,0xa5245902894a476,0x256a24526d56f408,0xb24285741524828a,0x2a309164828b08a8,0xba83808b09975145,0x688a8c26515a21b9,0x518082893ba209a4,0xa36a20a6cd26d045,0x648ad5bc19145350,0xa4e3a14a41483742,0xba8284be85756a1d]:=by decide +kernel
theorem a28:Q 224 [0x90482012d4252d,0x14282eaa117a4249,0x2924d42b4295491,0x4065d60a2b111154,0x3751800004402024,0x440205a90b4440,0x8b4030568d95d092,0x4949164894a47612,0x8ab512292a12aacd,0xbac23f045841924,0x145151848b241458,0x454602aacc584cba,0x8a8c265464249000,0x49d0010190014,0x8600029426149216,0x55214a044fea5012,0x509dd44060362581,0x8a1e6840c30009fd,0x2340c024881a6125]:=by decide +kernel
theorem a29:Q 232 [0x92491b10,0xae2492b5d41ca2c0,0x5232515c650aaaa9,0x14654cc920a28a8c,0x164828b08b019751,0x65aaacc5465b2a32,0x2080000110a4200,0x8800a94c252e03a,0x8ab78c0116004195,0x5843682412096a80,0x814a5a28505d542,0x3f5a89240a493502,0x5aa5514065d60a88,0xaa1a1249248942ca,0xa429250228f52809,0x280a480015000840,0xd40000051f280250,0x22940000002212b4,0x9480241302c435]:=by decide +kernel
theorem a30:Q 240 [0x92490b224a,0x2a64562062911562,0x28188a9014928124,0xb5490a94d54a5249,0x246a8ac5894894a4,0x76248914950942eb,0x29429280a2a82333,0x512bbd0425aba0a4,0x285050a000000010,0x22001010b5224320,0x1408481412549258,0xc8110168085a,0x9128109128250921,0x3294a92401416b94,0x52a08228f4924859,0x1251522c56206292,0xd5567114cc454041]:=by decide +kernel
theorem a31:Q 248 [0x88,0x9450000114c802d0,0x16a829648945054a,0x4924b16294155500,0x296200c00c,0x86000c8229215249,0x29454928ea88d4a9,0x9ac514964d64166b,0x2885762176a3489,0x24ea42c8928a9152,0xb103148ac4533115,0x2020008604a7d004,0x2242224d519b4a,0xeefa6e17aae3006c,0x53e00880c0494d24,0xa64a3393cd3ec2e3]:=by decide +kernel
theorem a32:Q 256 [0x249008208052a09,0x1082b5056c9128a2,0x52496286a8a5295a,0x3000600254803000,0x84301804860a5482,0x415a924160b40940,0x9052a082c84a8242,0x20910144020820a6,0x8246a4944ac495a,0x9d511b12290b2028,0x182ab10a91000000,0x4801688300024033,0x115024900820a009,0x2950a4050d0a1a10]:=by decide +kernel
theorem a33:Q 264 [0x1241,0x45145505d66a28c2,0xc82ca5395263be65,0xf65f652a782ca2ca,0x2cb2c944b6cba957,0x883b1d8ec5205b44,0xb6a9691309652a75,0x2d328b05920a00a0,0xa94d028a28a65005,0xb50a400282852449,0x44500b90b14bacb2,0xa946b96a2a526b22,0x8a28a2d469024920,0x12250b52450b6008,0x249002cb02c2cb02,0x420512925244814,0xa355b1598186ab5,0x29345859602b0a0a]:=by decide +kernel
theorem a34:Q 272 [0x12250d8,0x26b040141a88284a,0x91286c135884020,0xd4282b142522926b,0xa957896812ea2c14,0x4111150012092492,0x8884a594a9c200a4,0x85954c5209049040,0xa165531484a024a0,0x2920849651476076,0x3b1d89652a702506,0x4ba81aed549a83a8,0xda80629ad3124a2d,0x52514000800a008b,0xd404e926b95e8a7b]:=by decide +kernel
theorem a35:Q 280 [0x2200095a00440440,0x4a40120981421aa4,0x120804b50924a228,0x291228505d542b7,0x4801205049a85685,0x13b00204914065d6,0xa2b111154d46082,0x410096a0040a4894,0xa5a28485d5485209,0x2012486a12412252,0x968baa908a124048,0xa2858f04d6209a89,0x80c828ad4502924,0x544750e8baa4925,0x2446c257e9629494,0xc4915b8b0a90a875,0x6648522293104820,0x12d4008149251140,0x141114242eaa4290]:=by decide +kernel
theorem a36:Q 288 [0x19004,0x405a0216a45de9d0,0x9173a095a5be57e2,0x44a177c135814820,0x94285af050440450,0x412250b9e09ac42,0x4104a142b7828220,0x228490482412d500,0x102924a5a8028222,0x8505d542d75a8024,0xa0935025aa27600,0x408a032eb05444b4,0x55024245142df826,0xb142d789080a8a15,0xbc50290151117549,0x2492250b2a90a4a0,0x459ea50125014900,0x2a001081a800000,0xb3e5004a000008a5]:=by decide +kernel
theorem a37:Q 296 [0x126b,0x20b35814160ba8d2,0x24940925aa492490,0xa94d54a52028aa08,0xccd44aef41096ae8,0x290a141428002652,0x952492d728a54104,0x59e90092494aa040,0xad944091d44800,0x9001241a8975160a,0x20004b4511100241,0x20004b5080490a14,0x1655056909145350,0xa547a14a41483742,0xba82858e85756a1d]:=by decide +kernel
theorem a38:Q 304 [0x25d6,0x5954a35cb5164d64,0x514526a348924020,0x82014a824420ad41,0x5a1009001603248a,0x16c010412012250c,0x40b0b2c0824120a,0xd4920b05a04a0482,0x95041648202a982c,0x8242209101440208,0x20a60824900820a0,0x92950a4050d0a1a,0x1000000222514000,0x453200b405aa0a5]:=by decide +kernel
theorem a39:Q 312 [0x110c061a0,0xc0214924a64a4c9e,0x69f553d8000110c2,0xc0214924a64a4c9,0xbdd3ab54f72482ca,0x2c34590bdd583b1d,0x8a0ee88a3cd612af,0x1ff82cd0b8c515cc,0x2eb0eacc9b091450,0xbfe407f1209a0a0e,0xe24a4250763ee04c,0x85a4012d40000001,0x2a40200060308a38,0xd23de000603880,0x18a6c92490b2254,0xd222e952858aa529,0x45454ca511d75360,0x4a908d219e0,0x462205208880462,0x388eb896db645149,0x4d052f703b82d23,0xb02642d20096a148]:=by decide +kernel
theorem a40:Q 320 [0x12492162a5,0x425254c90c535865,0x28584909412d9291,0x203f8990a4881211,0x2026501134400492,0x48591254d222e90b,0x158b52949950dc45,0x68a988a9b0000002,0x54800820000a5a90,0x5804000800c53600,0x4a9001040669,0xcf0014800602004,0x6216db45920a60e3,0xb155320207600a0a,0x94903b0056500050,0x50a08005160b0762,0xcb48ec0141529a07,0x600b6a148005050a,0x4800500100003008,0xdd24d72bd5eca7b]:=by decide +kernel
theorem a41:Q 328 [0x22b,0x2494515182932414,0x516122c57522782d,0x3058a8a6ca2caa8c,0x2218010524929,0x936b26d74eed571a,0x5225242c84a56a1,0x518917fc91123b21,0x7511305251a92485,0x8952949950dc8502,0xa942aa652a2361aa,0x1248000002988002,0x28028a94e234e022,0xb01600411550986d,0x24921644a9a469d2,0x529452a50b158a99,0x4b261ea6c000000a,0x62301600c80cb261,0xea62196758714d80,0x102c16800802,0xd014845a16b0a161]:=by decide +kernel
theorem a42:Q 336 [0x246848056a09,0x6a94214a2b090492,0x972505682493a965,0x588134c5d24a0b0,0xc48add4a2b5056a5,0x6659499400000056,0x93a0603009323608,0x8ac3691666125000,0x59080022029480,0x88840b0808a329a8,0x8a28a00000010000,0x640a591178806408,0x80195b245000000,0x25880060196433d2,0x30c260002814540,0x8800220088001005,0x2345a1521235048d]:=by decide +kernel
theorem a43:Q 344 [0x14764914,0x93592515a91d8a5c,0x64160a63f12b6486,0x6f25145564828b08,0xb15164a2b8298fc9,0x65869a62e0004000,0x10a0ac001964cbc0,0x541410a5848ad24,0x9216254c54c864f1,0x4854863f142df84a,0xfc5105327505545d,0x44520a02d54b2485,0xae28a20a63ea0aa8,0xba8a228280b552c8,0x2b90adc000001284,0x300ca406184c00,0x5028a892499528b,0xd492505861a8d4c,0xa9456a2b4d317965]:=by decide +kernel
theorem a44:Q 352 [0x994924125aa,0x4194a515848b9d09,0x694a056a48d3d235,0x4a2c35249416188d,0x468ea515a9658913,0x4c5e0912868f04d6,0x21208250a15bc141,0x101142492490a9d4,0xea49d154c548ac42,0xaaaa65d218a92492,0x1524ea468b2290a8,0x8554568124585000,0x4293a06000499,0x74cfc6c117522e86,0xc6105160b05d5416,0xa3e2c6450583792c,0x33510c858f24928a,0x2ab24145845928ae,0xb1514c9e4b2c34d]:=by decide +kernel
theorem a45:Q 360 [0x492412496a124a5,0xa2eaa15b8b2a82b4,0x1244a4a48b24948e,0xc26bf11489509641,0x62cb05608ae82924,0x90b224a2a458ac40,0xc525aaace229988a,0x808200000093a000,0x880952e9ab8c2200,0x8299741692252524,0x5924a476244dab34,0x292c82d0b2c15828,0x57414006400040c8,0xa406400cc0000cb2,0x43812361a6800100,0x100003200310000,0x32109d10d15a4923,0x54a2c35249416145,0xdea515a88d96588d]:=by decide +kernel
theorem a46:Q 368 [0x110024e8002,0x50ba1ee022308802,0xa65d0d801908800,0x200010c450642219,0xac7552053191364,0x924a28ea45d37749,0x2745893a2baa3a99,0x1492532e82d94594,0x5945d46945936f0f,0x7c6965935784d9d9,0x84160b00018002b4,0x9d03018049974d9c,0x6c1115ab7a45d21c,0x952492164494548b,0x158818a4b5559c45,0x3311501052090002,0x5a84024850a0b2a8,0x2b4824120004b508,0x490a14165505690]:=by decide +kernel
theorem a47:Q 376 [0x49,0x24a28b0598ca29cb,0x8b29160a2b82c149,0x3c5629c78acdfc00,0x2200429cb80c800,0xa1560b500822aa70,0xeb30000004a91800,0x80cb261e0029250,0x9c40a2c160a71e05,0xd45829c3c1609002,0x25d6422f92414516,0xa6c54566ff20a2e,0x22cc453603ab22c2,0x2f06515c94562820,0x80003205310,0xc81010032b648a0,0xc84404000c8a4,0x6620c8640663213,0xa991410524928924,0x9d16454ba6ee93a2,0xbaa3a852494cba0b]:=by decide +kernel
theorem a48:Q 384 [0x9459,0x45d651659c7961db,0x8a2ea05605160dc5,0x14ebc00010190143,0xb741958281144606,0x3a74e83032d40a2c,0x160a75e05d45874f,0x20b04801d40ac4ba,0x80022032024480c8,0x308822884515890,0x5809424883800064,0x221908a000642dbb,0x2b6e0e7f08384651,0x432196579d3ac99f,0x8675640b0c20b000,0x4000190296469,0xe201902020065020,0xa450001000100003,0x20031000032109d1,0xd158145405040ba,0xc140d40a0042492d]:=by decide +kernel
theorem a49:Q 392 [0x93a00,0x295ae9eb80420,0xa00c485252490ef,0x2896a9212a292152,0x482410096a12968a,0x14175508bd210489,0x43cf826b108350a1,0x178a129263051458,0x61a2c30d9251453c,0x74447f5860b0b21e,0xe2c328ae135f9456,0xc997c7524ca45216,0x42502a954a42c865,0x2b275d2974cc6668,0x41713b1d64efd233,0x600600010a4e8180,0xc024cba77e0600ba,0x81760a24884c2082,0x1a840515452d528]:=by decide +kernel
theorem a50:Q 400 [0xc00880,0xc00c341a4a692532,0x519c957fa7d856dc,0x1913e7004505,0x74971f26d6494cdd,0xde2e300043027ce8,0x20011211126a8cd,0xa5777766e17aae30,0x6c7ce00880c0494,0xd24a64b8f936ba77,0x70b8c00000148406,0x4044005458288022,0xaa2b000000480011,0x12a5d3df0111844,0x8029329275491029,0xb25354253cdfcdf,0x8613c56fef09af80,0xc8110168085a9,0x128109128250924b]:=by decide +kernel
theorem a51:Q 408 [0x88,0x204400110c8430a,0x4010010215549248,0x546a49d511311a90,0xaa62a0aac42a9225,0x1415292492c58a50,0x5554092494a2a494,0x75446a54cd628a4b,0x20ee0916aec16496,0xb051d8d20000002,0x9080c80881945828,0x8642aa00000093a0,0x88096741602230,0x890c932000001808,0x8644a7c4c3415d25,0x19c92993cbbee2e3]:=by decide +kernel
theorem a52:Q 416 [0x6000c004a90060,0x108600045298216,0x4894512924b14354,0x5294ad145160a2cb,0x20a28a28a2ca2c09,0xc8280002000880a0,0x4c02000400500504,0x50500ca592494516,0x482c3058a8b15175,0x16522c160b280000,0x28a801900020018,0x58829590000004a9,0x84300022921,0x4000001000008b23,0x4e10c001101110a6]:=by decide +kernel
theorem a53:Q 424 [0x8800061,0x680124a64a33931,0x3e6fb0e578000110,0xc20d002494c94,0x67255fcdf615b714,0x5160a2c828a28b28,0xb0556092990fbe41,0x2287df20808888b2,0xb20a6a96892a884,0xa8602ca110880000,0x8064221908a74220,0x8c402311136008,0x2002058004400,0xa34000282d02da1,0xa89492250b1246a,0x8aa8894a4885a54a,0x54146000c0048900,0x6019000090c26085]:=by decide +kernel
theorem a54:R 432 3 (p [0x172164,0x82c8281de43b145d,0x45965d4514591491,0x6a4c16496283b1a4])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (s a33)))) (A (A (s a34) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40))))) (A (A (A (s a41) (A (s a42) (s a43))) (A (A (s a44) (s a45)) (A (s a46) (s a47)))) (A (A (s a48) (A (s a49) (s a50))) (A (A (s a51) (s a52)) (A (s a53) (s a54)))))))
end Cp11u2d5
namespace Cp11u2d4
def R:=m8 B p11u2d4 p11u2d5 435 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d4 i n:=f4 Cp11u2d5.safe ok
theorem a0:Q 0 [0x924c6630,0x514562832186c324,0x82c160a4c9051459,0x8b313ac30582cc2,0xca2ca28b0aa1b1dc,0x975558a2ea2b1aad,0x6416243b928a2ad6,0x4175175165165965,0x1dcaabd6672eaab9,0x557abb2aaf597597,0x5975a65d5d947728,0x5c763bd477a8ef5,0xd75d75d75d45728e,0xe0b2805e5128b2c8,0x9096495083b16542,0x5445950a48951424,0x85b82ca007141988,0xa4cc64905829b052,0x64988a3b160a4cc4,0x582c1751759651dc,0xa007d6672eaab955,0x7abb2aaf59759759,0x75a65d5d94772803,0xc763bd477a8ef5d7,0x5775d75d5dd55724,0x564988a2803c5062,0xb09564905829b052,0x66155829330a3b16,0x2a29332a1b165149,0x951928ec00e3b9d8,0xec0ef51dc890d477,0x1516542922544763,0xbd4763b407623410]:=by decide +kernel
theorem a1:Q 8 [0x1209,0x128924a25252a131,0x451d89451d8a451d,0x8a133590991d4924,0xaa5216266948069,0x44038805f0d42398,0xa8804f29409b1480,0x1f94ab5d21ca55b2,0x917949259629489d,0xc5249255c86e2638,0x6a01ac5444cc5031,0x622c91570d4ab868,0xb8c92482c14d8293,0x24564545d4582c1d,0x96e0b05828ec262c,0x5458a8a3b14763bd,0x477a8ac77a8ef51d,0x80f51dd3acef515c,0xee76d39dea3b9d8e,0xe763b998ec263b55,0x8ec76ab1d8ee663b,0x98ec76131d8ed56,0x3b1d8ec7733924c6,0x630514562832186c,0x324260b05360a4cd,0x20a28b211499b586,0xb21149999165149,0x95116116154363b9,0xd8ec51d8ac763b43,0xb945487628ec762c,0xa2cb2a1d8b28ac51,0xdcba8ae5954a28a9,0x4b28ac5965158b28,0xa3b1659659402ea5]:=by decide +kernel
theorem a2:Q 16 [0x12eb240be4bac925,0xbac334c61329c205,0x724974d099204f54,0x7e482e925938924,0xb54964a6f174c709,0x8dd4184c08e13707,0xa4b22524858b1292,0x490a49a03f509592,0x4854895142568a1a,0x918e8b8810080580,0x15098a4524524514,0x8a122c8924814ea4,0x2c48ba92491b1d48,0xa017a8ab42a86428,0x18854ec75322aa2c,0x293a920824924904,0xa9492ad28e840a40,0x274a129452108188,0x4892c52054290b11,0xb0a4944138a186a1,0x1a01ba4ab52140c4,0x2c862a8462aa2c29,0x2492451b28a81350,0xd23543502900d28,0x8d84a0500d441386,0xad11b0d942692492,0xc8d945409a92494a,0xea8924a288140351,0x43545122686e4a13]:=by decide +kernel
theorem a3:Q 24 [0x8d46a,0x35029d4ab4ea3643,0x154929095409f0d4,0xa35446c350311a2,0xc8ab40c86c35222a,0xa9146a351a8d4eac,0x53a8d88cc5249236,0x437131c35028d511,0x30d408b2628192ab,0xd488b8a45646a35,0x650a55a751a28ae2,0xa9251126813e2361,0xa8146a86a345351b,0xd40c42c562ad130,0xd488aa8aaa46a352,0x4ab46a360a13409a,0x92491b05c4260478,0x6a04d86ba35446c3,0x502686e2365d61aa,0x9349725561b2aa6f,0x291a8d496291b262,0x8105249236427125,0xc35028d511b0d40c,0x468b21aa992ab0d4,0x8c34545159644e91,0xa2512b2c8d144689,0x849292490a49a067,0x50949242a84a2512,0xa28a2885c4544a25,0x139d689240ce8959,0x6468ad398a25242a,0x2612b225128d46c5,0x513095795894da25,0x444c25688d86a445,0xc45c565912b2c8d1,0x4468984aa92490a4,0x9a05f50949242a84,0xa2512a28a2885c45]:=by decide +kernel
theorem a4:Q 32 [0x201248053b1da,0x49025d048948942a,0x92047a08203b1d8,0x1008058015098a45,0x2450991416490489,0x44925129295098a2,0x8ec4a28ec51d9ac8,0x4c8ea492055290b1,0x334a4034a201c408,0x786a11cc54407f8a,0x403bca55b2917992,0x4935c4b606f82c34,0x5c64926b28b0dc4c,0x62c98c14774d22ca,0x71318b0582c74598,0xeaabd4584546a050,0x2b14ea362315869a,0x92491b212a819e1a,0x8d46a8898a234591,0x486c350a902b1449,0x6c0de814eac45466,0x33135249255c86e2,0x638962a22628b116,0x4c500e455c55a152,0x51a8d40a0563111,0x5586c292491b05c4,0x26057891aa236288,0xd9758a4aac351b2a]:=by decide +kernel
theorem a5:Q 40 [0x43240c7090092,0x16248d8a25006102,0x9249025d20921104,0x244124ea4817e024,0xa2489894242c9249,0x415a821da2748d6,0x44924b5964ec2554,0x9248535425244a42,0xa885510aa2171140,0x4324e848204a492a,0x524816e924815e94,0x75240a74a2487689,0x44ac8944acb205b8,0xad398a2525095922,0x4904fa409788984a,0xd113095a0ef18035,0x48b88b8a01201205,0x7a19226763b49209,0x2047a4894104a00c,0x48a121023b1da491,0x289493a2cc562524,0x9214d50959225215,0x4256154256154253,0x22c22e2895912b22,0x512846814e28ae2a,0x9225242926827d42,0x5644a14950959284,0xac2cb2668d155155]:=by decide +kernel
theorem a6:Q 48 [0x13ab24eaa56a9d,0x8eac92493b01ce92,0x3528a28a3a9d8a3a,0x9d8eeb219a426424,0x92e0b2ba2c334920,0xb2114272454505f8,0xb0582c16422ea2c1,0x611619158ac901ce,0x28a131558ac25591,0x5905149162a29b01,0x94d82c545a602af3,0x28ec594aa4b16998,0x8aaca8a22aa2aaa8,0x6d6591ab2ca99456,0x8d86929249406ba8,0x6a95435251029e28,0xa1a8d9401ea2ba47,0x3454906fcd34245c,0x29a2aa2b924160a6,0xc15582ab05828ec5,0x8a8b0596582aa2aa,0x8d59646ac81ae9d4,0x68a2b8ac350a8d86,0xa0528893413f11b0,0xd40c522b0068986a,0x4455455565952b6a,0x234ec7494924a031,0xd475254a51451451,0x45a801d0ec610695,0x3a10ed033c043b9d,0xc8817fa8ee2a2cba,0xc1d8ef51d8ec763b]:=by decide +kernel
theorem a7:Q 56 [0x2c818e806,0xb201aa4515a09bca,0x49481ae9440b7882,0x8f14c54413f94a8a,0x4097ca553294283f,0xc59a1b00734d026e,0x28ac5345545722b2,0xa2e22c545929b05,0x8a8b251d8b024ea8,0x43c59284e0aa8aaa,0x351a8d5942828e9d,0x468a2b8aa46a4913,0xd40c350a8d86a06,0x2162b010e8986a44,0x554555646a35650a,0x9fa751a28ae2a91,0xa9444c46c35028d5,0xd40c42c5601fd13,0xd488aa8aa89048a,0xa81378219025e28e,0xc55024f129077224,0xa1aa48a552047d42,0x651dc160a07750d1,0xda901ef22b158ac5,0x643022e28ac5098a,0x2b84aa10f9159051,0x71162a2ab0994c56,0x5360aac545561328,0xec5083c26509c345,0x5550778aac8ac564,0x80ff145098aac561,0x2ac8ac828b88b151,0x4d80ab0d794d82c5,0x45a602af328ec580,0xf7541de2d339571f,0xe895912927622612,0xb249244c55244a51,0x425131444c514245]:=by decide +kernel
theorem a8:Q 64 [0x4324e84821924,0x95292416f4924167,0x4a3a920afa510ed2,0x90432416f43246c,0xec7692490482ae92,0x48d4824908940185,0x4c1da868488ec768,0x48219224246cec7,0x692412491a824904,0x913128485928681d,0x8ed009009059d0c9,0x133b1da49049244a,0x904a00c48a12102,0x3b1da0824808d20a,0xf85aca92482ae824,0x920924054a4cc2c8,0x4b2924924d2e84ec,0x6eaa4b2492429e68,0x33d52daa4d34b0f1,0xc5527199e3484de6,0x13815430900d6055,0x476249251282839e,0x451475451d914764,0xd6476235659031d6,0x468a2b46c34948d4,0xa2262361a8d86a88,0xd8a29158a1a85545]:=by decide +kernel
theorem a9:Q 72 [0x9048aa8ec10c8,0x19f14762a8197894,0x83b91250d9229228,0x8d89d9548ea84ca3,0xb82c82807d43476a,0x40c3c924818f9242,0x3b91492483b88411,0xc8a2104728ec5885,0xa44b65d455030e85,0x744e53ab24eaa56a,0x9d8eac92493b02fe,0x923528a28a2d1446,0xc775d428a992a745,0x151ba89059ac23b9,0x64a28b24175160b2,0x8a2ebac9240bfc92,0x11dc884924510914,0x4208e51d8b10b489,0x6cba8aa528574476,0x124cb2c8d59654c,0xa2346c3494924a05,0xdd4354aa24a20afc,0x51452805d4a308a1,0x1418546852eb229,0x6592583b16516596,0x4b2a0121920bb849,0xb12492092482ae9,0x8a2500610310424]:=by decide +kernel
theorem a10:Q 80 [0x225644a2512b,0x2c836e284e428924,0x969128544c256449,0x29284ac890ab827d,0x444c2568a18034e8,0xb08b0a492253a90a,0x35294912894ea52,0x44a94492953498e4,0x8a62898aaa60ee99,0x6a171160550c2403,0x581551d8924944a0,0xa17f91451d514762,0x8ecd647620864a94,0x324e841249249249,0x24a28a28a4894595,0x2806b2ca91456a99,0x492905dd2882df10,0x6be298a8834f1452,0x67e27652850c78a,0x121068a98344e850,0x592483b922928ec5,0x82c9751540cb8b07,0x7224820aa41af421,0x4a14858924920924,0x8442a5005e11310b,0x1484235090241055,0x20d3a19285216249,0x2490492422162802,0x70898a452108d424]:=by decide +kernel
theorem a11:Q 88 [0x81,0x46a35028150a751b,0x218aa49446c84aa4,0xb86a051aa2245354,0x350311a2c90a0643,0x61a9115548a492cb,0x2429aa129225644a,0x514489a496a2262a,0x9646c0513095a288,0x52d8a900d240241d,0xf49075d05923520e,0x3a5294906fc246a8,0x94b10c82414ed646,0xac8d41df5a515a36,0x1a4a0e7a46a86a48,0x36e9446c482dea20,0x9c511b0d46ca1394,0x920eb843246849,0x249073d249235248,0x2cea28921dac8944,0xacb225641cf14571,0x548925224925a511,0x3095912a22612b25,0x113095a25600d1a2,0xaa2aa9246a0e3a95,0x1b0d25249295d50d,0x492514482cea28a2,0x86a36509ca020124,0x1bf0864924906dd2,0x46a52a492415f4a5]:=by decide +kernel
theorem a12:Q 96 [0x4,0x90c0f7cd65558b0c,0x84576432482ca68b,0x211640bfcd7182c8,0x459aea2c84576422,0xc3ae161161090432,0x4e84124924924a24,0x6c512494412491a9,0x4a24928a2494094,0x88950482c9051458,0x2c91235249281e75,0xd49d46eaab5214b,0x24a20dfc49dd2351,0x451446ea2b4b2c92,0x490a6a84a5912895,0x96468a238ac25649,0x292189130837d491,0x4510b08a93a86092,0xf3808249275290a,0x15449241b74905dd,0x2492921c0b921326,0x14516109c920b058,0x2c32414516422cd6,0x182c160b2cb05155]:=by decide +kernel
theorem a13:Q 104 [0x16,0x50a10fac9569562c,0x22b35a8642134928,0x8271431210ba4ab5,0x156a216432150c55,0xa16114241055210b,0xa10a50a42c492492,0x924221628037089,0x8858a4211a848b23,0x51ab285083d3a8d1,0x4571548d4a226236,0x1a8146a86a062162,0xb040e8986a445545,0x55646a35650a55a7,0x51a28ae2a9251126,0x87fe2361a8146a86,0xa062162b1568986a,0x445545552a954035,0x4aca9403548a2b8a,0xa46a51622a562a89,0x86a90d94ab629159,0x4ab652ad15515592,0x181f79acaab16190,0x8aec86490594262c,0x84590c0c7cd55705,0x908b21d7516422bb,0x214924b251549129,0x129451225451246c,0x44c5a28a122a491a,0x964a07bd246a46a5,0x144a946cc5446aa5,0x1b153168a236523b]:=by decide +kernel
theorem a14:Q 112 [0x243,0xa4734d0984cc2e14,0xd16109c91582c14d,0x82c32414516422cd,0x6182c84582cb2c16,0x116144ac8944a256,0x4ea34509c8512912,0x921493409ea12b24,0x9425644a15130958,0x550d488b08b0c926,0x331828a2b14190c3,0x61922b05829b0526,0x6905145908a4cd08,0x2f5860b211499a10,0x58b28a4ca8a4a255,0x8582c925050f7c82,0x28a5322d718a522c,0xac12c00a94a114a,0x60ee4a6246ac8d4a,0x226236246a86a88d,0x90a593b0146c051b,0x95a2880714350aa,0x8a9079d64ea51077,0xe211bc48069d85b2,0xd81bd4422798a403,0xd634ec053b01423f,0x84ad144038807006,0x850fb8ab27508dd6,0x593a2ba2b31a763b,0x8a49246c7520d7a8,0xab42a8628854ec75,0x3b1d42c2284908bd,0xc9089d0c1206a49,0x24924a9492ad28ea,0x4834e94252914494]:=by decide +kernel
theorem a15:Q 120 [0x4b251dea3bd,0x7592cec01d88d001,0x81dca3b9401d88d0,0xee903b8aea3b94dd,0x40b681d88d0ee910,0x11dca00eed43ba40,0xec774ebaa954a000,0x8764c0089ac23b03,0x552a942148d505ab,0xa35d5d02ad5d0929,0x65954a3bd75435d6,0x6ba8a3b29ced463b,0xbd8eef63bd58edfe,0xe3b123cd477a8ef5,0xd66b3b0076234006,0x7707600ec468774,0x81d8ec49e3b940ec,0x7624743ba4763b1d,0xd2b2c92490a6a84a,0x44acb234511a2612,0xb225275444c44a24,0x90a7a8a28a214b62,0xc8748e69a1309985,0xc29a2c22391c5458,0x4573491582c14d82,0xc324145160b35860,0xb09160b2cb058458,0x643a4734d0984cc2,0xe14d16109c90982c,0x14d82c3241451642,0x2cd6182c84582cb2,0xc16115544ac8944a,0x2564ea34509c8512,0x9248524d027a84ac,0x924292a12b2250aa,0x12b0aa1a91161161]:=by decide +kernel
theorem a16:Q 128 [0x49,0x582c166b2582aa0,0x5640a0a95d101165,0x1600282a5740a280,0x282800c4a00a8a06,0x8145252492485909,0x5924921695095920,0x1a5242410dad1476,0x135cd59763ac8aeb,0x29d4ea49250584a0,0x5d21ac9156ac9948,0xa20b9556b42495b2,0x4941612814ea8a3a,0xb406586c21b48c26,0x5440008640000400,0x21900001816c5310,0x8b6d02d9885481d,0x88c472cbacbacbac,0xbaaae515eaaca2b5,0x5899e77aeb2eb289,0x7f50654557497d4d,0x9511d893e5d71975,0xb477957231dd3283,0xae36ebab3ab2ab41,0xeaeaac87ab3a8af1,0x21eaceacb3059459,0x459dcd55165d44af,0x2eaeeb351409515a,0xba27727604a23400,0x625944be04a8a94d,0x204a280002,0x2088b40b4216a08,0xba5375460349bbcb,0xaee712b9ef5d4542,0xa940010b600440c8,0xec0d54a850852351,0x40ab5746a89940ac,0xcab5742c055aba12]:=by decide +kernel
theorem a17:Q 136 [0x600011000013022,0x77106020c8525f64,0x9ec9d993cb01ecd5,0x887a49242c84a452,0x48554a75444c46c7,0x45871beb96d978d2,0xf1c184e5cf889be4,0x924945161a29b019,0x241616c5803c44de,0x29a890e133182c54,0x5c6d258b31165388,0xb8da2c01ca6c745c,0x7149249216425229,0x2490aed226f51d59,0x24859006086d3aa4,0x263acc46c7591616,0x4000000023200002,0xd001190640000230,0xb060456420898480,0xc801100a00005,0xb02d088018b05b68,0x168b68548088b650,0x188d532914582c16,0xb28b296c5005445,0x925850a00a231640,0x5b400a8c0aa14222,0x8460a4a88c892810,0x460044008000a045,0x14a8513214d0b416,0x429a20430081212]:=by decide +kernel
theorem a18:Q 144 [0x20001200101,0x2c48a5d005006248,0x134a66a8cd79396f,0xd35e3eaa2c000000,0x35d451e00c8449,0xbaa48a6996b95ea,0xf53c5c7753000200,0x3280020000a8ec2,0x287008c89185d512,0x292694cd519b7bd5,0xeacd78b84d160004,0x440020218114b,0xa00a04030100a111,0x2694cd519bc80fd3,0x516ab8d246a491a8,0x982c350291a92450,0x26bc7e0b884c4ff0,0xd67940cb502686e1,0xb08a9d032d4f1735,0xe2f28ee6208a7d03,0x2d95545c72e2892d,0x230000012030000,0x296244ee80312409,0xa5337935cce5bf4d,0x6dfaa8b006186004,0x430c041861b09dc0,0x22d448c865aba494,0xc9e496cf93c80fdc,0x5b7fb605e65184dd,0x84ef6db0e14bbb81,0x6e8a3c50e4b29b83,0xd964be7df44fef7f]:=by decide +kernel
theorem a19:Q 152 [0x30,0xc04436020c30430b,0x4029d190b496d792,0xcb26964f203f459e,0xf7f1860000221910,0x58d21186c04186b4,0x4ee10c85a494c970,0x792e0f27901fb0bd,0xfc00000422019450,0x3a5088b40b4642,0xd4114e845d29bacb,0x1d2ddc1bb0cf163,0xbdfd249216425649,0x21512895113095a2,0x361a9116140aafb5,0x596ad2e1d984e5ce,0xac17c61800008861,0x8220103010618219,0x496d792e0f25bc,0xe4d2cdf457f1d700,0xd7515b803,0x1000100189202e,0xa9229a65ae57abd4,0xf171dd4d24924824,0x920108c763b157a0,0x5b0900b298812d0a,0xd9476a6210225a93,0xc5e51da988408804,0x7052001806422110,0x8eb28168b4222d00,0xea2d1b20ca74329d,0xd456f494c06cba60,0x7f4c33e9f455ef7f]:=by decide +kernel
theorem a20:Q 160 [0xc30c30004430c11,0x8c304403342308,0x340092daf25c1e4b,0x83c9a59be8cfdebf,0xb6c88309bb220da2,0x97d0e1b7c288d7c0,0x9e53707b83f9793f,0xbe8cddebe92490b2,0x1a9149216429d531,0x313b1d48ba43c4a6,0x5b65e34bc7d09bdf,0xf11bb80364d8c30c,0x4430c30c04c30cc,0x82c6199058d31335,0x7492992cb2792790,0x1c33f1883ed93781,0x461376b51a70dbd9,0x5ea591a792ca6e0,0xf6592f9f6cfe30f8,0x83a49242c84a4524,0x8590c75674169d52,0x531d59d05ca89b89,0x4cb6cbc607f8e0c2,0x6f7fc46ce0828a28,0x8309b6da88308235,0xf646ae0bae8d3cc6,0x53993b2ef712731e,0xac5def8fc4578c21,0x31584deff0d1bc26,0xe0f8468e2cf8458e,0x2b09bdfc67ef5f19,0xbbd7c65e32718f8c,0x5e17078abc4ff884,0xdeff8c41c61f1070,0x98c1c5fe2f7c5c1e,0x137bfaad062ef7c7,0xaac5ce2df16be283]:=by decide +kernel
theorem a21:Q 168 [0x243219,0x24145161868b0c36,0x632198c84509c845,0x84264b9251458668,0x5fce28f3d11e3cda,0xc30566684162bac8,0xefe615995184872b,0xac8ede2200000046,0x160000046008448c,0x28051a1114226bec,0xde59af2777666c17,0xc27477000200008c,0x2c000448c2820100,0x8008ca90c8b2c26b,0xecdc539bb301da5c,0xd82f84dc628a28b2,0xcb284c5865098b0c,0xa13161145d659426,0x28afe5098a084e8e,0xf28ebd91d38a08ec,0x262ca1317196d141,0x9b8e5a6d1cf8a0c,0xa13d5572dbab2134,0x1eb4da3971599426,0x13258c3044032118,0x6c00105680020c30,0x4320092e0f240be4,0xb83c9a59be8ae81f,0x20ae630514570d86,0x494516422c33420b,0xd6182c8453668416,0x2cb08a4ca8c24309,0x94dc1ecb09d2d57e,0x84defe131c7ab564,0xcad1980a49490d85,0x2164351b29aa2360,0xa6c2387840aee0f6,0x5c34b15fb0d1be49,0x5145868b0c46494,0x59a1d6182cd48aec,0xd082c596115d9518,0x4861329b83d9613a,0x5aafd09bdfc2637f]:=by decide +kernel
theorem a22:Q 176 [0x249242c86a,0x45248554a7548ec7,0x5231d161c5f65b65,0xe3127c71ae13a0fe,0x37b000000230b000,0x1123023ff1410080,0x422460416282014e,0x844596135f66b2cd,0xa580f666f213718a,0x28a2cb2ca1316194,0x262c3284c5845175,0x965098a084de3f29,0x9d920f8a48ec262,0xcb68a084d672e369,0x5c5265b75b42741,0xf9427aaaf5c6d207,0x8b4ca13b5eff284d,0x171cb884c962938b,0x83d249248590d48a,0x490290aed237751d,0xb524859006082d3a,0xa4d1d647bf147592,0x3a4452590000008,0x8600013023ff0001,0x301841012fb25f4e,0x4f2c97939bb385f9,0xf2190c920a28b0c3,0x45861b3180cb6022,0xdb11161098fde604,0x162c26c928a2c330,0xa3ef447cf36b0c15,0x99857591efcc2b32,0xa32bac8f5e222924,0x8030c00110004186,0x182201908c304320,0x925325964c19c9a,0x59bee2f7f1860000,0x22186186088c0003,0x834009253260ce4,0xb83c97939bec2fe7]:=by decide +kernel
theorem a23:Q 184 [0x618618220,0x1908c3000090a000,0x830c10c8024db7c9,0x3393c934b37d85b,0x7e00c30004430006,0x180201448c308340,0x925327925b3e4f2,0x6fb8b8c618000088,0x61b0ffc618220118,0x130c30834009253,0x27964f24d2cdf617,0x8f800100800442d0,0x4008445a1100c84,0x22d0932694cdbd9,0xb4c701c49cdd5e2f,0x8f926321905145c6,0x3a2e31d8ac945171,0x9b1718a4474487f3,0x4c642284c5158a08,0x4d67342f1f14909f,0x336370f1de30511c,0xd8a6c50184c86f30,0xa23951c5f1f280ed,0x217c440000022036,0x360580861821804,0x3216925325964d2c,0x9e407eaadbf00000,0x480010052c482c0,0x210d01080312409a,0x5335966d2e1f4d6d,0xfaa8b49248590959,0x2491285448aa994a,0x4458502abed5e5aa,0xf272decc26f1f579]:=by decide +kernel
theorem a24:Q 192 [0x8ca0000d6,0x919c004228000004,0xd9203a8361590a,0x2761a00000110c06,0x4c08ffc0000c20,0xd012fb25f4e4f2c9,0x7939bb385dfe0000,0x1100021811ffa00,0x804204030100a111,0x2694cd519bc80fd3,0x516ab8c000002200,0xd81600286180c10,0xc021904492992cb2,0x6964f2efaab6fd0a,0x2c160b055aca2ca4,0x5f140141160a2bf9,0x2aa850050602da00,0x5118b2c05b428118,0xa018292a6428a28b,0x582c156b28a8d02,0x822ca45748114596,0x512a205045942725,0x550a48a00a0c05b4,0xa2316580b68502,0x3140305254d22924,0x51284c00c00c0080,0x4171034514a2c14,0x913414d0b4828b05,0x44d05c44d004006,0x400612828a28b0,0x582c166b28b29b05,0x54515502822ca44f,0x10114596516509c1,0x457e25440a0a94d0,0x28228b0014140060,0x5940151400605149]:=by decide +kernel
theorem a25:Q 200 [0x49259429490d4ee2,0x4d749645b4957200,0xf1173c3500d62b44,0x5b98a0602ad55be3,0xc5b6633555aa6d17,0x1948000040200046,0x51560004020bc7c0,0xb6d16f807133c650,0x22010620e014498e,0x30a0808846d71c35,0x56f8f54e23b8cb5d,0xb6d816498497fb6c,0x4b704b642f2078b5,0xc92d83895e1314fe,0x6d24baaef6f8fa7,0x192490514556122a,0xb09924145c426337,0x15180ab00714d679,0x80c564a6c5455602,0xab8c556d253c065d,0x45562ad524f8aab4,0x492f099426892c00,0x880422014284c,0x220145e3e1164,0x91e0142e21324384,0x404402892c22c91f,0xc02110ea26318e23,0xb8065d655426e300,0x48000005205d,0x2180421800624292,0x694cd659b4bc7566,0xb6ff145a49249490,0xd40a49246c803c46,0xef0d44868146a881,0x361b691be2345931,0x48ce8192aa88ce1,0xb68b8a24b0000000,0x8c8000066d23780,0x84510da08800004,0xd91ef8b00008c2,0xb210a0829d8e921b]:=by decide +kernel
theorem a26:Q 208 [0x1,0x496010082517008,0x692878040288a0e,0x24b00800804002b0,0x805484000005476,0x11a3804200a008b2,0xa149492491a8982c,0x350292505c426337,0x86b3ca35455026d4,0x9e1b693dd0315423,0x36a2f2eb156092dd,0x3159554600f284d,0x1e5a040003211003,0x21142d0c80c84591,0x9a7713fc22280c8b,0x597c780a9c4cf088,0xa0321965c70d55e3,0xe9d6491e115284c2,0x6507491a9246a260,0xb0d40a492c8136a4,0xf05c42630f84b233,0x40a35436d237c11a,0xc6bc5e5d616c1257,0xad1195545c72aa89,0x2d0292b532925243,0x5028d46a491b200f,0x1183c35028dc454e,0xad96a04d0dc468b2,0x6208a7d032555125,0xa04117144960002d,0xc802d0ca000b42b,0x6bc7c009da2ff10e,0x27f864582d16daf8,0xf01528931c5a2a20,0x5a2db5c70d5436a9,0x648fe2d4cc36d66d,0x66d66d66965d66d3,0x49ef696c86e41717,0xbc26db6939edb426,0x4efb6db494e83899,0xa1b0dd247f349692,0x49235130586a0524,0x91a8466d45e0b884,0xc5df0d66f68146a9,0x6a24d78bc36d273a,0x65d62ac126fcb65,0x542649f97144c681]:=by decide +kernel
theorem a27:Q 216 [0x2492,0x49490d40a49246c8,0x3c46cf0d4486814,0x6a88d86da51f40c5,0x69a2c98824df92ab,0xdb45c5125a04000,0x12000481a46be0,0x108031214934a66a,0x8cdc4396f566d45c,0xb68b006000090008,0x295ae8d5d0c80,0x31214934a66b2cdb,0xde3ab35b7f8a2c01,0x800024000002932e,0x8d3c611214924a64,0xa8c9bd93ab35e2f8,0xa2c0000008c2c000,0x8448c08dbc5040,0x2a9088b2c26becde,0x59af2701eccde426,0xe3000000880000c0,0x8ffc021020180805,0x88934a66a8cd793,0x80fd3516ac01c000,0x8000880010c08dbd,0x4021088934a66a,0x8cdb580f766a2d57,0x1a4925245924a406,0x11afc44a250a0a26,0x128916554a6aa8d5,0xbdaaf561345aa49f]:=by decide +kernel
theorem a28:Q 224 [0x240,0x2902e90c0210,0xc0031214934a66a8,0xcdc4fe31ff35b7f8,0xa2c0180004400086,0x4168020108100c1,0x9048980134a66a8c,0xde407e9a8b55b7e9,0x1a8d492ad224d828,0x4e1b0a49246c1710,0x98e3e1acf28146a8,0x8d86da52740c46cb,0xacc4159a064aac35,0x5971443681492491,0xaea82a04d49248d8,0x2e2131c3c35028d5,0x11b0d40c46cbacc5,0x32555226cb8a440,0x120004014b12,0xb00843404028031,0x2409a5335966d2cb,0x7e9adbf551600c30,0x44300061822011,0x841a00492993c93c,0xb25e4e6fb8bc7c00,0x14b129b03000,0x2401c1b086401892,0x4d659a5336978fa,0x6b6fd54580010000,0x900025891b780420,0xc4902694cd519b1,0xa72dc69cda93aa8b]:=by decide +kernel
theorem a29:Q 232 [0x3219000000,0x405a19168645a116,0x5521900064001b23,0xbf88064080801964,0x1681052281186000,0x4a11861860084,0x722432001806591d,0xba406d3000164168,0x165444a252492921,0x2b205028940a3543,0x15981849a9252685,0xfcf094496b2250ac,0xa2612c82d61658e8,0x20b5852410001686,0x40088450005a0b60,0x5a11003b473e2c16,0x8b40b45a2d16d0a9,0x9ad088b5941ca6a2,0xa986d24300018320,0x4422a6200c0b605,0xa11003b472ea0d80,0xb45b42a6621116eb,0x4daa994800600088,0xd81630020c00086,0x18219034929928b2,0x5964d2c07ec2dbf4,0x924806aa52435149,0x248d90dc4c70d40a,0x35444c350311a2c9,0x88322b0d488b8a44,0x601909000002b,0x4817486304344ea0,0xec490ac903792cb2,0x6964faab6dfe388f]:=by decide +kernel
theorem a30:Q 240 [0x492491a8982,0xc350292491409af1,0xf82e30d67940a354,0xb502686e535436d2,0x9ba065a9935072eb,0x3104a5e8196caaa2,0xb397144968100000,0x886004180c01086,0x1821900492993c93,0x12f27937dc5b7e00,0x900025891ff8,0x4200a00c4902694,0xcd519af272dfa6bc,0x7d54580000024000,0x2902e90c0210d1,0x214934a66a8cd893,0xe3ab35f1f8a2d249,0x246a260b0d40a492,0x45026bc7e0b884c7,0xef0d67940a354b50,0x2686e1b691bd032d,0x569af8f97598824d,0xf40cb6555171cb8a,0x24b4080000000465,0x210001ad26f80084,0x506400002006c8f5,0xd41b0ac852b29d8e,0xa46a35258a46c98c,0x34d49248d909c497,0xd40a35444c35031,0x1a2c98a064aac352,0x22e2886d22000001,0x101b02c600418001,0xc30432009253251,0x64b2c9a59bec2dbf]:=by decide +kernel
theorem a31:Q 248 [0x6baa954a000,0x8764c0089ac23b03,0x552a96763b1331aa,0xd75d55635d5dd45d,0x75558494b2caa51d,0xebaa1aeb35d451d9,0x4e76a31ddec777b1,0xdeac76ff71d94fe6,0xa3bd477aeb359d80,0x3b11a00303b83b00,0x762343ba40ec7654,0x71dca0763b29fa1d,0xd23b1d8ee9492492,0x1647522925100c58,0xac3502a9a5435480,0xaada794da4340c52,0x32aace3a890d3329,0x4496818082000422,0x20010c80000c,0xb6216da53700844,0x5a0016cb51091501,0x400080400004a90,0x804002d001486b4,0xa5e0108804600030,0x1b42511440000022,0x30180430c00430c,0x10c802494c96593c,0x93c9bec2dbf00000,0x480012c01080301,0x80312409a533546,0x6bc9e1f4d78faa8b]:=by decide +kernel
theorem a32:Q 256 [0x1aca00000ee,0xd005a820b5047bec,0x67b01b2c0693019,0x57e668b492492164,0x252292490b4a8eac,0x900d29200c10dc51,0xd84d73575d8eb22c,0x2ca49242c5090b24,0x85412090c1454241,0x492492765165299,0x48069440388070d0,0x4168198a880729c4,0xc71534c1d84e536c,0xa719554ca492490b,0x212b24924280d425,0x61540196caae948a,0xc25125ad2544d803,0x4453446000000011,0x90000008008c8008,0x934a9e2844004144,0xe162372164924945,0x161868b24925c60b,0xc345920a28a5b34,0xa9f0d1600c5d6184,0x58591598eca2b641,0x62c0000000148400,0x5a0045064044018,0xb000cb29d675759]:=by decide +kernel
theorem a33:Q 264 [0x26,0x500167c00b6,0x6814e8f69bceb96b,0x662bbfc000002218,0x1a6000130256710,0x525f64b79c9e5927,0xb01ecd577f8c3000,0x110c30c30b46184,0xc3010524929936d7,0x25264f203f557f38,0x11858010891,0x850080a916a95535,0xf66b79cde580f666,0xf22b3dedb5a59f54,0x9c277cae2cbdb6d2,0x58f2c3827ca7ca4f,0x9e7df4afe7b00000,0x880180130000829,0x2fb269de4b79c9c7,0x780f66abbfc00000,0x25146005b8ace85a,0x2d02d085aa52bb82,0x5ca6036f380f901a,0x4c07e95bcf600000,0x11003002604ace06,0x130020a4bec93d92,0xde7279603d9aaeff]:=by decide +kernel
theorem a34:Q 272 [0x21259451,0xd81d8ee594b1e04b,0x6c9652bbea06ba6b,0x20eca73be476dff1,0xda4c77e8efd1d96f,0xd249292c48a250ec,0x7691a6961e4a5df8,0x9dd6d4ec253b894e,0xf77bc5bff8def57a,0xbc4b6f24920ba8b8,0xc745c63b1593b9d8,0xa5d744b9f243095f,0xc5d4ade283362f1f,0x14909f330a239b17,0x18a0309971e61446,0x3b2dfe25b71d80ed,0x2d7ca40180004406,0xc06c0b02d4321804,0x3214924a64b2c9e4,0x9e407eaadbf00000,0x6a005ea057a3da51,0xa49a2d3ea8b49249,0x22d38ef584ac9249,0x4ec06a12b2403480,0x6032afc5092dad14,0x196db3f07603803,0x2d8edd408000c301,0x10c20c00045a8919,0x4a6925325264f24b,0x67c07ec27b000186,0x221b02c4186c300,0xa9194a6925325bce,0x4b83c9e407ec31d7]:=by decide +kernel
theorem a35:Q 280 [0x200,0x5825147501d8489,0x1da41251b5f304f2,0xf71bff3573bd5cbd,0xc8a451284c008801,0x482e2068a29dcb,0x501c8acee0b05c4,0x410599893b1d899a,0x480000022180180c,0x106929a494c96f,0xf93c9349f01fb0bc,0x7d489443b9645477,0x58245241d8adaf1,0x6f62b7fc5d5cef56,0x2dec52f3c14582c1,0x60b277a8b297bc51,0x4573b165005054a6,0x81600282a5018167,0x62762979d001c145,0x2400008000350002,0xcf80255ea05bae53,0x7fd24d7ba9ec0000,0x22180006c59702d,0x834d5d24a64f24b7,0xfc9a4f80fdc5e3e0,0x30022180006c59,0x702d434d5d24a64f,0x24b7fc9e407ee2e3]:=by decide +kernel
theorem a36:Q 288 [0x1,0x2490404680200014,0x1249122caa00c2c,0x9242762352901401,0x8500610000804000,0x97a818ea11e926b,0xd48b87b482489081,0x42caa24829476577,0x4104a14e7b211f12,0x73d9da2e17de48a2,0x922b2ea051188234,0x280c40649359d95b,0xc08234280c20208d,0xa030142fba1406a,0x7600600000112044,0x808604ace80282,0x449a5335266b99c0,0x7e9a8b54f6000001,0x1000808605005022,0x5048934a66a8cd,0x4980fd3516a9ec00,0x22180006c5670,0x2d432196ae925327,0x925bfe4a4c07ee27,0xb000000480c02006,0x102204092992a32,0x632e4bd3c07ec28b]:=by decide +kernel
theorem a37:Q 296 [0x1048,0x2081090094b2963d,0xa059548538938e6,0x79ecf758afc30fa4,0x9252459128914150,0x944a521aa961e224,0x595529ab7b55ccfa,0xbd58ad16a985e492,0x4145155848aac265,0x360aac055718aa8a,0xcc4f019051611595,0xfc54602ab77c5359,0xe6032ea288e187d5,0x30b8a0344c1f0994,0x5688cc6000002486,0x10052c489dd0062,0x48134a66f26b99cb,0x7e9adbf551600000,0x110180c05a861821,0x8050924a64a8c949,0x93c80fd54f68249d,0x4917fd24a2892262,0x51d0b249241040c0,0xe00080000650a00d,0x42067a3daf5423d2,0x4d7a3b887809f67b,0x2fffb08f9bffb48f]:=by decide +kernel
theorem a38:Q 304 [0x110084,0x4028509808801100,0xa2f1f08b264f00a1,0x7108805125845932,0x3806544044528bc5,0xc638c7e0194772aa,0x1359800000440603,0x602d430c0043294d,0x24a64a8c9e494980,0xfd84f600c0001200,0x1010052c482d0d01,0xa00c4902694cd6,0x59bc96fd35b7eaa2,0xc600000425000010,0x1006001880489429,0x20df24f64a4c9763,0xfb31f5621e8944a4,0x9252425644a05028,0x14234ac566061268,0xa4a84aa637592932,0xafe784a24b585960,0xc1317ac29208000,0x1000040002cf84bd,0x40d74934e675ea8a,0xfc3d804000011004,0x8604b2e8028444,0x9a5337935cce03f4,0xd45aae3000000880,0x2014088080400302,0x56742224d299a933,0x5cce03f4d45aaddf]:=by decide +kernel
theorem a39:Q 312 [0x2,0x49228a4920ee2876,0x783952455450e7f0,0x53afa947705a651d,0xc15582997d434762,0x949244a71a351d5e,0x6b11d3d230fa0508,0xd1a8bef2765bf874,0x74ad409cfdc63b78,0xba81339b9cbd0ec2,0x63bb604e91d84c76,0x53f813343995d1a3,0xba69924905145561,0x22ab099159051711,0x5584aa72715566f7,0x98ac565360aac25,0x53738aa8ace3f099,0x4762997d138bca13,0x4698e49249269c3d,0x585524e0e4926173,0x4dfea979cb6ea9bd,0xc93779ec937384de,0x2e4aa6df36b9b3c9,0x994fcd0e6573d84,0xf03ef17028b0582c,0x14d8e281476a0add,0xf88b70591415c725,0xc601da08c14d0f00,0x23b18ca3b90d7e92,0x4814ea42c94a6693,0x5ba40340a01c4039,0xd5f0d42398a90d4,0xf2d54c4604ccbe65,0x794ab67213000002,0x201088050a69f011,0x2d0880516ef8471,0xa5c0285008088051,0x718459347805538c,0x7e8762aa68733f82,0x820a2ca209ae99d,0xc104c1e880cb5e88,0x266f340768a7c144,0x1333d34997ef6657]:=by decide +kernel
theorem a40:Q 320 [0x9249,0x7582aa238e0a7a71,0x1920b053da8a1e3,0xe6a046efa1c84047,0x1a15d0143aba15d5,0xa875120acd0289b4,0xf3e8144da797408a,0x484d670955225129,0x23c7c90c25129129,0x48ec448a0a889175,0x88e9e49c1e492414,0x5155848aac264564,0x145c45559e65360a,0xac0558038aa8acee,0xf0194762ab0ecea9,0xc9c5357a266f84ca,0x1347960000064221,0x908a02b0c80c8459,0x71a7693bf84650c8,0x19074764dee8b78,0xd2e119454eb264f5,0x284c55556efc9159,0x20a28aac24556132,0x2b20a2e22a301560,0xe29acf30195582a,0xa2b3c3ca3b155873,0xf54dce29a9d1333c,0x26509a24b49529d4,0x92164a5328068069,0x4403162b0d40c371,0x153aa6630155c714,0x81354dbf2944e2ea,0xd94a24b40c041145,0x14596594562ab28a,0xc556514516594272,0x8ac55456ddf94574,0x9dfc5565155d4772,0xd229cdc566d79716,0x4d1e2ab2b22abaaa,0xd9323eac8a2aaab8,0xd55697697456ae2e,0x80c065b01971c56a,0x9ddcb603857e34e2,0x75f3979c7cd9f89a,0x3e9e713b7d2af2e3]:=by decide +kernel
theorem a41:Q 328 [0x482410096a90a0,0x5d548538a39ccf67,0xa3ba9c39fa490b2a,0x52052a0825357022,0xf1472f7357ad4e1c,0x3c01800422500000,0x42250180491034c2,0x4a49ebc908792a32,0x70df63fb1fc28b48,0x248916549294765d,0xf4104a14e6ae423e,0x5ee6ae768b86ff49,0x24a48b244a523aad,0x448a0a84a245d552,0x9aaa356f7abd584d,0x16a9c9d0482412d5,0x240848502eaa130a,0x71471273573563ba,0x9c37780000044002,0x216c16a04240a09,0x13494c06a3a5274e,0xae945aa7b4912929,0x22c912948ec448a4,0xa17554a6aa8d58fb,0xc67e33e1345aa6e7]:=by decide +kernel
theorem a42:Q 336 [0x200,0x22001000c010844,0x49a5335466f203f4,0xd45ab007000209f3,0xc00044002021813e,0x3a00a1112694cd51,0x9bc80fd3516ab8d2,0x49248590d4ca4034,0xa201c8ac34105a06,0x1aa4565389efe290,0x26aca5138bca5125,0x8aada00000100002,0x5ea09ba51a49af55,0x4e38d2492250b2a8,0x9252052a082523ff,0x25f147270f23ffa,0xd4e1d5c018008001,0x25022951edd049,0xd28d4c3d4a5d4a5f,0x5a9a0904825a8081,0x90a05d548538a38,0xf4f9ecf477538767,0x200022001010c,0x80201084449a5335,0x466f203f4d45aae3]:=by decide +kernel
theorem a43:Q 344 [0x880,0x4043200a04400a0,0x912694cd519a9301,0xfa6a2d53d8000004,0x4002021920402014,0x880141224d299aa,0x3352603f4d45aa7b,0x40400008000,0x97a828e9469e9ebd,0x5538ddf008000022,0x8000c0965d0889,0x34a66f26b99c07e9,0xa8b55bbe9249242c,0x94a65201a5100c58,0xac34105a061aa405,0x594e27878a409ab0,0x394a271756ca5125,0x8a6da00008086401,0x10008902686c40,0xa09126a8cd299a9,0x3a7d3516a9ec0040,0x10c8020144f9e00,0x2242224d519bc9a,0x5377d3516ab8c000,0x101000100012f50,0x4fd28d72bd5538e3]:=by decide +kernel
theorem a44:Q 352 [0x6480c0009,0x320698000a654849,0x4c9519330f24f603,0x94be28b49249d352,0x164a414806944038,0x9586a061aa256538,0x98e291594a329488,0xaadab356c9ac9ac8,0x229141614e2a8c54,0x98be8eea629ec53e,0xf800100011000808,0x640100880141224d,0x299aa337901fa6a2,0xd53da4120804b540,0x204214442eb1429c,0x51c49cf67a3ba9c3,0xda4894949164894a,0x4762253289141511,0x22eb112a94d551ab,0x3878ffc7fc268b54,0xf722b15921f7c514,0x262c25515515c8ac,0x828b88b1514d6798,0xca6c162a2d22b3e,0xbc0651d8b1516945,0x37099426886c5555,0x924905158a2aa2b9,0x9564564145c458a,0x8a6c065360b15169,0x80ca3b161edd53d7,0x8b4c26509c445555]:=by decide +kernel
theorem a45:Q 360 [0x4422000,0x440282a1108864,0x221900a211653a11,0x8846ba817008a11,0x116f1fbc022c46a,0x285862b159241451,0x55848b22b1594c15,0x8a2b14d745571171,0x8ac828b08aaba817,0x848b099751614487,0x915184cb0a32a30,0x924924d355555249,0x24d3501ea9e1cd54,0x90d9a035666a921b,0x8557090c905c24c8,0x24514403a8a04088,0xc8a94921aa4304d6,0x22da894161435434,0x2ea92492c8d92c2,0x522e9ffd249648ba,0xb94a84acea40359,0xe0ee1284714675,0x55c2756402010000,0x23287f70080402,0x108844100a28d0c,0x80080c8071fbc650,0x2002890c64ee5ae,0xdb6c0a249a7e7db6,0x4e2e892882f6317,0x83332406ce755600,0x11000a0440080,0x8640141224d299a9,0x3354603f4d45aa7b]:=by decide +kernel
theorem a46:Q 368 [0x8ac564905,0x14556122c8ac5653,0x5629ae8b8c56414,0x58455612a8cc584c,0xba8aac427aa84715,0x184ca8c84920b492,0x4904924894a148d4,0xa18128924b540061,0x244a5109e05d5474,0x5d54413840a08944,0xa49252425644a251,0x28946a862b112612,0xaa44a523b0946f6b,0x22512292a12aa11d,0x6175882704162ba0,0xc82451441fa8a040,0x88ca521aa4304d62,0x8ec4a28031ac00a8,0x8271754990080400,0x8ca20dc02010,0x804220a34320020,0x320118105a830008,0xc0a0bd6b0941382d,0x2242b5248595440f,0x85923da494412200,0x1401241074050d0,0xa1a1044ab5249292,0x2c8140ab502284e0,0x321a52552934450a,0xca8e8ad01e85d618,0xeb20b42924c92482,0x8a2ab0915584c8ac,0x828b88a8c0556ef8,0xa6b3cc065360b6c0,0x55718b48acf0f019,0x4762db0d7ea99fc5,0xa5138bc26509a24b]:=by decide +kernel
theorem a47:Q 376 [0x94a808204104,0xa429e215e28e24e7,0xbad4e1ec00000220,0x1408801010c8028,0x2449a5335266a8c0,0x7e9a8b54f6000001,0x1000808640140880,0x141224d299aa3352,0x603f4d45aa7b0000,0x88004003204400,0xa1112694cd519af4,0xf01fa6a2d56efa09,0x4025aa010212140,0xbaa90a71471273d9,0xe8eea70d7e924949,0x164894a476225328,0x9141509448baaa53,0x5546adef57ab09a2,0xd533fa2512924949,0x959128144a051aa,0x18acc0c24d4894a4,0xd094496292a12a8c,0xd61758e820b58524,0x144a25244a4a484a,0xc8140a25028d50c5,0x6606126a44a52684,0xa24b585254255198,0xbac018282f585241]:=by decide +kernel
theorem a48:Q 384 [0x1800300212800008,0x8019800210c8121,0x4f24f64a4c9b27fb,0x31fc794924923459,0x959249294a84ac9,0xd29212b451d846,0x735763ac8aea0643,0x3484c84925c16574,0x584272482c142705,0x842722a297fc582c,0x160b05d7582c2280,0xc0088600013022,0x970060261069292f,0xb25f4e4f2c979380,0xf670bf3c00060044,0x3018013022970060,0x20d2525f64be9c9e,0x592f2701ece177fc,0x90c920b28b0d1499,0xa496c16d8284e614,0x99999159dcec5985,0x25125cc2b3057456,0x6b985d5987575998,0x5249412000028892,0x8295429cf628e24,0xe7bad4e1ee4562b2,0x442b8a284c584aa2,0xaa2b915905149162,0xa29b0194d82c545a,0x60328ec58a8b4c26,0x509a21b888aaab11]:=by decide +kernel
theorem a49:Q 392 [0x2c0000,0x5440001080b4208,0x1afb34f66b2c0693,0x3637e1345c90c886,0x798c16542f8a0c84,0x5261b0c920b05042,0x61b8292139a45453,0x38b05266160aecc,0x2ea2bbab28949249,0x486c2564924a18ac,0xd095894894a4d095,0x856542561758eac2,0x920a591292762261,0x24a4925155095522,0x528a12a28a288543,0x3a000000d1016808,0x642d40842d412269,0x2980d474cc3e994b,0xd28b54f724920b2e,0x228305261b2482c1,0x6982936ace691514,0x762cc29330acc15d,0x985675149d599249,0x8c165161a2933492,0xb05a60a4cd22a28,0xec5985266160aecc,0x2eaceaecc2924a59,0x27552b54ec749492,0x4a215d477148d4a2,0x8a28ea8a3ab542fa]:=by decide +kernel
theorem a50:Q 400 [0x4006a000887004,0xabd416f5ca6ffa49,0xaf753da1259451d8,0x1d8ee5950fe04a0c,0x975035daa935d46d,0x40326a3b29cef91d,0xb7fc76931dfa3bf4,0x768979a8a28ef51d,0xeb2cee773b167600,0x7aea8779a8a2ea86,0xf00762343b018900,0x1d88d0ec0600a230,0x3b11a1d80c411815,0x11d8ed12e876031d,0xc340006a005ea0b3,0xa3da51a49a447ea8,0xb4924924478ef584,0xac92494ec06a12b2,0x40348071424b6b20,0x1a8a00cb7100e00c,0xb63b750200000980,0x280110e005b3415,0xf47b4de75cb5b315,0xdfe000304438128a,0x2d02d1a5168c2d16,0x8548b54a87f0ab94,0xc069301f203f407e,0xa1dcf60000002c18,0x180210045a00205,0xa10b5004d299ade7,0x37901a4cdf50de7b]:=by decide +kernel
theorem a51:Q 408 [0x241,0x249048252ca87f48,0x28595450a71271c,0xcf3d9eeb15f88a79,0x228a48a082382a2b,0xc4935d50ee0411a0,0x312ea0511882342,0x80c404288a74280d,0x6a1d000000880c06,0x2d430c10c021492,0x4a64a8c94993c80f,0xd54f692482023401,0xa00924859540,0x1859208520286850,0xd082412410285954,0x484a8209429cf641,0xde24e7baa2e227e4,0x8a2924ba81446232,0x8501880c9a810468,0xc20208d0ae80a2,0x27d0aead43a92482,0x8a0080001004924,0x89428aa1a1649014,0x150d082182848424,0x8a2924564b281591,0x1142ba2032416543,0x7811142ba220208d,0x18022285344a0d]:=by decide +kernel
theorem a52:Q 416 [0x104920804921d8,0x108d24a08d0b50b,0x476121d8ed409a1d,0x8ed409a4249228a4,0x920ee28927839524,0x5648a288f782a47d,0x48ac8acbac169947,0x70555446fc1522ea,0x1a3b14a49225228d,0x490f9ac49074914e,0x8148a35227e4ed12,0xf11fe95a8147b8cd,0x1afd12131dbc5d40,0x9a3bdb4e9239ed59,0xa46fb2831d84c76c,0xc09d23b098ec48f0,0x268d7467a34774d2,0x5160b0582c22814,0x76a0addf88b70582,0x811415c725c601da,0x8a16992e28023b1,0x8cbac88c749240a7,0x5216475234a0d201,0xa053b100e445fc35,0x22a940db315222de,0x5aa988aa63a999c8,0x4c00000076000000,0x300b60760002903,0x1000440a40c40065,0x1d808814818800cb,0xac1dda9248200202,0x34010a0092492803,0x921288d0a40b2a8,0x30b280308000010,0x8000887097a82ee,0x9269ccebd515f87b]:=by decide +kernel
theorem a53:Q 424 [0x9248,0xa292483b80072282,0x8e0a957128ee0aa,0x882382a4dc411cba,0xc1555124f0545fa8,0x48ec00c000000000,0x3492be0000320,0x38fd22d808ca0001,0x9011fe916c046515,0x2d8ee411c9248a2,0x92483b0208d00189,0x2482d328ee0aaa89,0x4f82a4bd4065d60a,0x8a88f782a2dd4247,0x62914500582c1451,0x40ec582b77c5495f,0x9351da96942d325c,0x50b4cb05010460a8,0xef92e30032c1551d,0x8c4482349529d40a,0x5216448069d4034,0x388062c4abc4239,0x8aa662a998a06996,0xab62304691f6d3cc,0x55b4a0e62a08c472,0x491452490770411c,0x1c89220a253d0b4a,0x947705a65d40aca8,0x8df42d2a1a3b1481,0x4582c160a947140a,0x3b5056efc45b82c8,0xa0ae392e305828d5,0x460a8d792e30022,0xca8c1551d8c651dc,0x96a492051a90b252,0x99a527e900d028d8,0x807224de1a847315,0x224be5281a65a9d8,0x8c09a45d19f29c4e,0x2ead74872956cb6d]:=by decide +kernel
theorem a54:Q 432 [0x12492250b2a8,0x9290295041291ff8,0x19f8a3938791ffd6,0xa7121e00c0040008,0x1280000229525dd,0x65d28d4c3d4a5d4,0xa5f5a9a0904825a8,0x814904900504450,0x2eaa28538a38f4f9,0xecf4775389274824,0x10096a9249005224,0x502eaa28538a396b,0x9bb9bb1dd4e23dd0,0x482012d500814912,0x12140baa90a71471,0x273d9e8eea711ce9,0x2012486a92412242,0x42ea288538a397b9,0xab9ab1dd4e237e49,0x25d60aa88cc152de,0x20305829ed4512cf,0x3502377d0e420238,0xd0ae80a243d0aead,0x43a85a10b4216a00,0xa16a00a1ddaa2492,0x4b3a48dd524925aa,0x4821758859604907]:=by decide +kernel
theorem a55:Q 440 [0x49,0xac9ac8249058538a,0xa315262fa3ba98a7,0xb152fe90482012d5,0x81490480282228,0x885d628538a38939,0xecf4775387b92489,0x7f92423b520b2490,0x771001891442d225,0x1d8b10b4896cba8b,0x10b4a848ec692490,0x582a924907710914,0x4251d8b10b4896cb,0xa8aa25dd0ae8868e,0xc480000080800400,0x4bd41af4a34f4f5,0xeaa9c6ef80000202,0x100012f5069d28,0xd72bd5538e349249,0x21643532900d2880,0x722b0d04168186a9,0x1594e27bf40c5204,0xd594a271740ca512,0x58b4da90480012d5,0x2010a0595450a714,0x7399ecf47753894f]:=by decide +kernel
theorem a56:Q 448 [0x440440,0x64044000200048b6,0x916c004500245,0xb0011621ac920114,0x915313a1022022a5,0x249241ac45b4a5d6,0xb0a848aa0105850,0xc2a84c01249128d5,0x9692c492251ab2c2,0x305ca5459128d46a,0xd077123214ec8562,0x603ab3214c921b8a,0x41228a263d450204,0x46454a490d519826,0xb116d44a0b0a8a09,0x60b0a1a0a0a84c02,0xea92492c8992c252,0x2ea61d249648ba0b,0x94a84ad9201ac898,0x3b84a4628eacec67,0x515c76105a64d0dc,0x2756641228a1aa28,0x1021322a52486a86,0xc13588b6a280282c,0x286b05850d00b2a4,0x924b2364b0940ba4,0x349259232950959d,0x4806b2360ee12814,0xeada28ca7613ab29,0x2491a6a42c948291,0xa9440389586a061a,0xa25653098d03148a,0xca5140ca5222aaad]:=by decide +kernel
theorem a57:Q 456 [0x249248201244a0ca,0xca46c0124924100,0x1849051d02eaa3a2,0xcaa3a10284824514,0x4d7a8a04088ca521,0xaa3304d628ec4a28,0x38a09600544cfc1,0x4150917549949249,0x49248948d48d4a1,0x8128924b54006124,0x4a49289a70912912,0x2caa3a2eaa267c20,0x509048a286a8a040,0x84ca521aa1b04d62,0x8ec500514018d600,0x5474595265224265,0x24859544cb85923d,0xa510488000500490,0x41d0143428684104,0x92000085a8323b09,0x24920120a08c5d54,0x750baa8ea4112914,0x924a48b20502ad40,0xa35921a44509c061,0xaea4949a22942856,0x5474105a165861ac,0x82d0a4a324914524,0x90760411a0031220,0x208d0b48947605b4,0x4b50b4896cba8159,0x5118e85a54247629]:=by decide +kernel
theorem a58:Q 464 [0x1ac945165404,0x16c14330761012ce,0xe59d8a10a44816ae,0x8146acad5d130a35,0x656a689929219241,0x45161a2933491982,0xb30509cc29332324,0xa28b30a4a2439b58,0x60acc15d66616546,0x194d666149264922,0x6de4908ed48a4922,0x8848a2128ec5885a,0x44b65d4588575434,0x763090252a820410,0x4a429e26de28e24e,0x7bad4e1ed0482012,0xd500814904900504,0x4502eaa28538a389,0x39ecf4775388c749,0x2490410489404691,0xa91b004924904294,0x928e817551d0b0b2,0xa8e8590492492002,0x91294292291b004,0x924904290924a3a2,0xeaa00c2c2caa00c2,0xc84920114915313a,0x102202949241ac51,0xd52eb05554745500,0x8015134e2a848499]:=by decide +kernel
theorem a59:Q 472 [0x221b02c418,0x6c001ad2b3843216,0x925325bce4b83c9e,0x407ec31d7000c001,0x10c0610602d16843,0x21692daf25bce4b8,0x3c9e407ea71e3ae0,0x180022184186190,0xc02190b49a0392e6,0x727927901c33d5bd,0x3eba8ee4baa6fc51,0x75158d54bac82c03,0xbc87625928a2a122,0x2ea85746ac8b2a1,0x4d12b2924a541249,0x1b02092490412080,0xbaa8e8585954342c,0x8492482cb88a0c14,0x986c920b05a60a4c,0xd22a28ec5829330b,0x5766175149d594b,0x24eaa56a9d8e9292,0x4944dba8ee291a94,0x514514516a9bf5a8,0x5153254e8a2a3751,0xdc82c1dea3b964a2,0x8b20baeb05965175]:=by decide +kernel
theorem a60:Q 480 [0x886c0b03083,0xd80035a56708642,0xd24a64b79c970793,0xc80fd863ae300000,0x221b0ffc0c000061,0x680124a64b83c97,0x7938af37d85ebe0,0x281c400094004,0x887017a836e,0x9bce9c1eb95ecb1d,0x7180000110d87fe0,0x6036000d6965c41a,0xb492992e0f25c1e,0x4f203f617af8000c,0x886c0b030c3098,0x61b0006b53fe24a6,0x925325bce4b83c9e,0x407ec2e300000088,0x5a090c0b44168b6d,0xb6d4fb848d84a,0x6036f380e64e03bd,0x80f570d6fe492416,0x5161868b0c36422b,0xf1fbcd6182c3342f,0x5f16109a7be689c7,0x564ee762a79d14ef,0xeb0a1dcaff0511cd,0xb8c5018ad3af30a,0x23d4470d6ff501b2,0x9cf823db644184dd,0x91061c3ff64179dc,0xb7512192ca6e0f6,0x592e9663f47eef7f]:=by decide +kernel
theorem a61:Q 488 [0x945164a2ca2cec59,0x541f2ea039d8a2c0,0x25456ae89dcee012,0x88d0018025454a68,0x2a225454a688880,0xec00002020020e,0x3a3da65a49af53b9,0xc768b96515216500,0x20cc08ea04a85,0x502d5d13b9da0860,0x25454a68144454a6,0x8592964975975965,0x82ca06aca1dd2277,0x3b9a81a88d0018d7,0x512b81ab2b5744ba,0x8aa81591ab2b5744,0x675d5d828b0593b8,0x2caa179d8b2a83c5,0x94d9d80282a5344e,0xc01446800c002828,0x524000800002c168,0x2d010045a10b500,0x4d299bc9adff01a4,0xcd773a83cf600c30,0x4430020c30c010,0xa24618219004929,0x93c92d9f26966fb8,0xb6fc002800281c00,0x401400320dfa3da6,0xf3ae5ad9ad9caeff]:=by decide +kernel
theorem a62:Q 496 [0x1d80,0x100100100100048,0x3ae8f6996a96926b,0xd1df322914400085,0xb002041550345229,0x21820b888044280c,0x4ec502b2264280c2,0xc0200309414582c1,0x60a2c145098b0014,0x1529a05160a00a0a,0x940627728b29b055,0x40b681415280c404,0x59d80288d0018145,0x240001004000a000,0x80000bd41cf4cb5,0x4b5caf456df80000,0x4406c06c3ff0061,0x6020d05a494c951,0x92f2727901faabc7,0xc00000220361ff81,0xb0086186006130d2,0x53492992a3279279,0x1fb0b8c00000220,0x1b4006d218105a2,0xd09020246aa5301a,0x8c0712701dec07ab,0x55f1f24920a28aac,0x245561322aac988b,0x3c7ee28a28332af1,0xf14915f334aac144,0x732a1b14062b517c,0xd3b9d8a239a1718a,0x34544f30a239446,0xabe3e501a2a1f823]:=by decide +kernel
theorem a63:Q 504 [0x110b40006b53ee0,0x5b05a965abb894c0,0x77b01b7fc069301e,0xaf13dc062b24828a,0x2ab0915584aaa6f8,0xa3780ca0314d913c,0xe28a28332a1b1491,0x58ce69d975e0a239,0x95718a0398546545,0x5913ca6ca8820820,0xa28a209a6a99c105,0x3be8a28821b21bc7,0xcd319a1b01973c14,0x412196d44e0a2c90,0xe17550d86d249028,0x148590d40a0180d4,0x5e814a00d1513ac8,0x6806034eba42cc6,0x12b00ee1e806032e,0x3a01c466c5c7100e,0xed2d7a466c0820,0x828b288268203019,0x6d4be0a2ca20accb,0x60352ba36accb6a4,0xf01e24b71a492491,0x44ca2c35026a91d0,0xd235130d40a4034,0x8a260a1384a0500d,0x5b076138035a232a,0x213913ca8a208208,0x2882882692a3f01a,0x87c1549b594e7a20,0xaccd251b5665b2d7,0xda1325c89e49228a,0x49dcee0aa379138f,0x2415f81321491009,0x90a0313b140a2313,0x21406260208d0018]:=by decide +kernel
theorem a64:Q 512 [0xa,0x28a2cb2ca88aaca2,0xb15595515515a9fc,0x5151965951645565,0x44504564394d55a0,0xc506765ef16522f8,0xa0ca2314115b8e50,0x18a0ca5bd5d959d5,0x915b8ff577566515,0xc243141543628208,0x422000110080800,0x186616c220045901,0x188060b60060230b,0x6116c02282080422,0x11008091a0060,0x190a3406422c808a,0x40b6010118030954,0x6ca8a20000760020,0x140e00040000c1,0x83beb94de74935,0xeaf4767b00000088,0x60001b27fc0b50c3,0xc865aba494c9e49,0x6ff929301fb89ec0,0x180004406c06c36f,0x10c30020a492532,0x5464dac9b580f76a,0xb8c6000c00886c36,0xf0301b0006b54ee2,0x4a692532618e4c31,0xc9b580f770b8c000,0x6004430000d94ee0,0x5a869aba494c9b59,0x2dff26d603dde2e3]:=by decide +kernel
theorem a65:Q 520 [0x80400,0x1016864220198,0x86402080c800c400,0xc8427441188d02,0x8d492485911aa940,0xcb51b118aa511322,0xb0d6542da9158ea8,0xa228a49200008328,0x204012492085212,0xa3a12250a2a8e85,0x94742124514920ec,0x82340062440411a,0x169122b25940ac88,0x2342d220204b50b4,0x81d8a51a8d492485,0x90958d0da0502082,0xd08d0299488a08ac,0x8681849ab0290294,0x6684c2435900d0a,0xa00d68a1a9184cd8,0x180200001080c08,0x6c02002000515984,0x118614b63000144,0x590803b998430030,0x40000214c460436,0x100100028acc200,0x8018c2ab1501100a,0x2a003b9984282000,0x1101b0ffc60001,0x80430c20d002494c,0x9e495193c9bee2e3]:=by decide +kernel
theorem a66:Q 528 [0x48001005204d2180,0x421a022249134a66,0xa8cd893c3ab35f1f,0xa2c000002200043,0x23ff40100840880,0x142044d299aa3379,0x77d3516ab8d24924,0x6a260b0d40a49445,0x26bc7e0b884c7ef,0xd67940a35411a04,0xd0dca6a86daa9740,0xc11a64d7c7cbac2d,0x82a8f40c56555171,0xca13449681000000,0x886030830c001821,0x90b49a0392e67260,0xbe4f203867c2f370,0x880c06c0b01,0xc3043008642d24a,0x64b2c9a593c80fd5,0x5b7e9249250584a0,0x4d21a48a49231d50,0x959149675414184b,0x24340a01a9547569,0x2c3550da46122829,0x2c8949292225648a,0x494354593ab4662a,0x9490945450d50549,0x24921647522eaa1d,0x240d2a236446141c,0x36d41a4500d42da1,0x6432940c5233090e,0x3b090d331d48c451]:=by decide +kernel
theorem a67:Q 536 [0x8005800140e,0x4041e74934e67,0x5eaf5457e1ec0000,0x220080502200404,0x3029ff40141224d2,0x99a9335cce03f4d4,0x5aa7b00000089022,0x4043029f780141,0x224d299a9335cce0,0x3d59a8b54f724920,0xa28b0915588c5559,0x20a2e2134f78b015,0x5bbe29aca0e03154,0x57989e4a6c1602ab,0x8c5a4564380ca3b1,0x62a2ba8a0e33284d,0x125c06020a052292,0x490b22403b506998,0x6daa97488a8c5528,0x806034eb8b1586b2,0xa288070068983d44,0x5404100804000001,0x2018d6aa3c021100,0xc0614180402080cb,0x29cf001486000301,0x2d983c2504623000,0x480010052c482,0xc0210d0108031240,0x9a5335966f30fa6b,0x6fd5458000002400,0x96247fe01080301,0x80312409a533546,0x6bc9e1f4d78faa8b]:=by decide +kernel
theorem a68:Q 544 [0x924b2c94912,0x4b2d8369401a8b25,0x2458946ad019810d,0xc556243714054400,0xc300900c00061,0x80210c3601202600,0x100a251287692050,0x29242c89288062c5,0x6204068068188a01,0xa24388cca86e16d0,0x3490e28807115115,0x104000020100048,0x601040b40052180,0xc0404432890c22,0x146a35282311800,0x44300009811ff,0x80001841012fb25f,0x4e4f2c97939bb385,0xf9e9129249490959,0x20520528ac84ac0a,0x2494949a17f3c251,0x21ac890198dd0aa1,0x2a86d61543410dac,0x292b24b2c925244b,0x24524a00d4591383,0x6b0acac948ac2515,0x14018262f510030c,0x240318600000,0x84306469950d8c36,0x1148098b662f0a5]:=by decide +kernel
theorem a69:Q 552 [0x228b2cb28b28a,0xdd34c65b327a2ca,0x2836518491e8b36a,0xd9b61a512190dd4,0x1a0dd0998c018220,0x1100a988442200,0x884402a00c23899,0x1c2230051258a8e2,0x47f088088c718fc0,0x22c00832d368a8aa,0x4b08edb6c0a249a6,0x3db605b28926acf6,0x584d55e8e34a243,0x25ba4331e247f640,0x608801108b2635,0x310060880c84422a,0xc62300c8c4022e,0x2060cb2631719886,0x59d5d645545c76db,0x605155392698f6d8,0x160a249ab3d81613,0x31fec48ef992198d,0xd21a0f109c9248aa,0xa7c44a4805c85122,0x1101451621491320,0x12491a924a28924a,0x2892a7e04a444a82,0xc82c164828a2c164]:=by decide +kernel
theorem a70:Q 560 [0x69b4bae9a2b54,0x60384d51fc2aac1,0xe137125f9b8abfd5,0xef8ab9e985d8558e,0x6b04104145144860,0x9aaac1c105145666,0xab692dc144121ab7,0xccde0d2ab846752f,0x40a35249216446aa,0x5032d46c462a9444,0xc8ac35985b522b00,0x6a288a2000412180,0x4020100021457f80,0x4020100816800a80,0x1b492e01141c4e2e,0x11ad2578040288a,0xab5ccce0143b84a,0xafc104159828a289,0xc135557b820a28a,0xcd104866ab6abbc1,0x56b999c1a55708cd,0x56f24924a28a8c77,0x15738a6c37131c85,0xb1616c5155be2a30,0x629b0d142705155,0xaf01b45a6522d31d,0x169a4548b84d19e0,0x40200002548040,0x20016800a435aacf,0x844023000180da,0x9427192480c54594,0x5861a2ab0d8558f2,0x4062a2ca1316188c,0x352f15588ca603aa,0xae0b6c55fc2ab716,0x984eb6eaeea13d59]:=by decide +kernel
theorem a71:Q 568 [0x249203,0x151651618280e1b0,0xad1e480c54594262,0xab11893780eaab82,0xc84545fc075b7555,0x8a8c661a97ea13d5,0x98cb2a5324122516,0x7ea4820ee2115220,0x33555a9291019125,0xe202b52dc82c1516,0xe2020761455f8a12,0x9263203151651618,0x280e1b0acde480c5,0x4594262c8453608e,0x2cbe03aaae0a8b78,0xeb6eaab1518ec2a,0xb7d427a88e3ae8a2,0x8a2eb2ca2b155945,0x62aa28b2ca1395d1,0x5515cdbe58695938,0xaaca2eaab165a458,0xef8ae3bf2e2eac7c,0x55655878baaad955,0x3eba8b0c3437db6d,0x8145064bab27c4cf,0xdb26d9cd334be259,0x41934a24321d2837,0x1fbb48030c000110,0xa988442205a0221,0x100a801b498e30c0,0x145c62a213347845,0x5388ee01500208b4,0xda2a389c5c23b6db,0x3893563fb26f605,0xb28926d2b17d4d28,0x90dc6690dc7e1334,0x7b328b28a059561e,0x85945728ee0b2b77,0xc58d3140a85160b2,0xb8c5d4262803b013,0x43b5a8a2d228a8d7]:=by decide +kernel
theorem a72:Q 576 [0x1,0x24924b24d3555552,0x43649269aaaa4b55,0x64adfcdce484d6e,0xe4aab5f2184d570a,0xadc862b3590d240a,0x4524859294ca01a0,0x1a5100c58ac01a11,0xaa695b7ab61b6939,0xd231184aab5f4a52,0x89c5d232944c6918,0x4920820828a28826,0xa20828a2b3441219,0x6c076db89a3eda56,0xce8aa335af820820,0xa28a209a698c1051,0x45668824334db49b,0xe0a2090f138b834b,0xb0a0d07249219aca,0x2c30d16186c920b2,0x84c5661b0cdbc576,0xd5abc36251e6aab8,0x2db23bf0c77c5a51,0x5a7c375d45663b0d,0xdc57456638eeaab,0x64c692c9d4928a98,0xea6695aba2daca94,0x9522a85b48aca959,0x534b8fc575532431,0xd568b0c2ada45855,0xa92c8d4928a1a813,0x569eb2352a523459,0xd40ab552b2b4d71,0xf8a1348cc54a55a2,0xc2ab40da2e2ad451,0xb5165068b28c2688,0xc46ca2ea2a4774d5,0xa3da93fb6926ba34,0xacfd66eeb2ebaac7]:=by decide +kernel
theorem a73:Q 584 [0x2480aa4388c828a,0x2ab0915584c562b2,0xa2e22a30156a6e2,0x9b018ad2b9796caa,0xda4a788ca3b1558a,0xb556be2a2dd1333c,0x26509a24b80c9245,0x149241dc10470722,0x488282342d2a4564,0x565d40b6a88c742d,0x2a0328ec0b6896a1,0x6912d1d8a5274248,0x2410480487612463,0x800a56a08ad55612,0x48461029253d2256,0xb928ab4285051da8,0xabf4824a948946a3,0x51b2589149028468,0xd46c94272d491ee8,0x14b8f44eaab51560,0xea13d4471d87509e,0xaab8ec2ab746eb4b,0x2000402010080020,0x1008040205a0031,0xb45b31168b45a01,0x46622d5488eaae49,0x228a4920ee082382,0xf6244145c3a16952,0x8ee0b4cba816d511,0xbe85a54247629924,0x90514556122ab099,0x1590517115582355,0xbbe2aacdee08e536,0xb6c255718b48ad6,0xdf0994762db0ddea,0x99fc5a5138bc2650,0x9a34c7491248cd5a,0x8944a52459128468,0x944a52531148946f,0x99fd222921324fa4,0x6134a2570ee3448a,0x484de2e8984aab5f,0x448a3b8abf045a41]:=by decide +kernel
theorem a74:Q 592 [0x820828a2890c1351,0x41451598ad5b6d4,0x4121b01d7ef6d2bb,0xf45519d4de492494,0x5160a6c04b643905,0x85b94515c01b22c1,0x616c5660a5b808ac,0xc14d8896c8629a68,0xaaaa1b40a4524921,0x6448076a0d330db5,0x82e911518aa5100c,0x6a57162b006cc51,0xe00d15f7a88a80,0x8324464324a28b05,0x36038b03e2321161,0x6e51580e2c018a5b,0x80316d988accc65a,0x88a1382d32d1516e,0xab1523eab6d3a28b,0x2cb28b28bb0affd9,0x2da93d9457eeca2b,0xef74b74ae7d1a714,0x4ccee35f39c7d7be,0x6cf0002110000100,0x8640000605b10b6,0xd5eb804222d000b6,0x5a8a4542494924ca,0x7528a1a91a506926,0x516d2a4590d403a5,0x79ea954a548b4a94,0xab6228ca130992d5,0xb4a0d14597594594,0x5d7578ecbaca2bbf,0x65174b6bb75d7ae9,0xd9a56ce135cfa38d,0x2892c974929dc713]:=by decide +kernel
theorem a75:Q 600 [0x490188c828a2ab0,0x55613158ac828b88,0xaac062a9573bbcb6,0x536d27bc4454602a,0xd4de51d8b151517e,0x899be33284d1e5c0,0x6020801108800044,0x2a6211088168088,0x4402a006d2778443,0x20145c6a9cc4f00a,0x80104554266df002,0x211000088054c422,0x1100044220150078,0xb15c2389dbc22190,0xa24b01118e62780,0x4580106557125edb,0x6c0b0720c9db6c9b,0x77311d86f8965064,0xb09f224321ba8371,0xaae912ca2ca2a12a,0x2251dca2caddf963,0x11c5165007703325,0xc45d42702200ec04,0xc2028ae314547780,0x6422190880a561,0xf81686422cb77c32,0xb0dc22022a554e5,0x57ac10ec228b8e51,0x5b0bcdae00019088,0x64220254801908b2,0xf1f0cdac27088090,0x4e960f86452cbe3c,0x63962e1118441144,0x96ada5c601008643,0x21100cc422000410,0x8808841900064006,0x2000064213a21a2b]:=by decide +kernel
theorem a76:Q 608 [0x9248a292483b0,0x208d001892491540,0x411a169128ec0b6a,0x96a16950997502b2,0xa231d0b4a8c8ec53,0x24920a28aac24556,0x1322b20a2e22a301,0x55bbe29acf3018ac,0x565360b6c055718b,0x48ad72f0194762db,0x11cea99fc5a5138b,0xc26509a24b490291,0x4921647522806806,0x94403162b0d40aa6,0x93c3ab61b691bd23,0x1180aae38a2a6528,0x9c5d332944968180,0x83249228a4920ec0,0x823400624905a651,0xdc1555171f05597a,0x84cbac155511ef05,0x45ba848ec5324564,0x828a2ab0915584c8,0xac828b88a8c05580,0x38a6b36b80caac15,0x515ae5e51d8aac63,0x7aa6e7158ce8999e,0x13284d125c915920,0xa28aac2455613248,0x28b884d8be2a3015,0x600e29acdae03158,0x2ab6929e5d45562a,0xd55bb8aab455df09,0x9426892c10410514,0x5104d44105145668,0x82432d80edb51048,0x789a3eda48fe8aa3,0x371acb249246c42b,0x8ea453a95f3bfac9,0xdc4ff59648bae395,0x569d49276550b609,0xa5d232509c759247,0xa44555548a32c299]:=by decide +kernel
theorem a77:Q 616 [0x24920924b5492175,0x1658538a391f7919,0xf919f1dd4e2dfd24,0x4a4a48b24948ec2c,0x8f88944a16554a6a,0xa8d58fbaae33e134,0x5aab77924160a7b5,0x1463bc9076046efa,0x1c8916aab0238d0b,0x4891592ca05b4471,0xa169101025a85a40,0xec53249018284e51,0x4270d15588c28392,0x4165098b118692e2,0x9b11896f9aaae0b1,0xc70d3fc5a603aea2,0xc661418ae8ac8719,0xd4572a3114401684,0x402110008808c08c,0x20101011a448b6d,0x3cf8b5034945c22a,0x9448b6d3cb805034,0x92c029d40a085a8a,0x36a2ca2ca2a92231,0x1b28ba892dd24676,0xb21eda58fe8d248c,0xdd65db4668a36a2c,0xa2836515491188d9,0x45d4496e9233b4f2,0xf6d250f4692466eb,0x2eba83489a83491a,0x98eea514570d46a3,0x52352359529aab05,0xc36149282c311a92,0xcea515a88d96588d]:=by decide +kernel
theorem a78:Q 624 [0x100011000018,0x11b780421112694c,0xd519b6b01eecd45a,0xb00700020b2bc000,0x4400202181653a00,0xa1112694cd519b6b,0x1eecd45aae34902,0xb2490b21a9140340,0x34a201c8ac3502a9,0xa4f7ead86da51f5a,0x23158a2a65289c5d,0x3294496818ec076,0xdb6441376c0e5982,0x90cb60307020a6f,0x164fdb4b25f1aa8c,0xd20900025aa40214,0xb2a8a14e28e5ae6,0xee6ec77538b8f000,0x88004002d4088,0x814222552980d460,0x37a780f560345aad,0xdf482400096a9008,0x502caa28538a397b,0x9ab9ab1dd4e2e1c0,0x80008800404320,0x80421112694cd51,0x9b7b01eacd45aae3]:=by decide +kernel
theorem a79:Q 632 [0x20,0x22001000c01084,0x449a5335466dac07,0xbb3516ac01d20904,0x25aa4281755214e,0x28e5ae6ee6ec7753,0x8c6f000200022000,0x4320080400421112,0x694cd519b6b01eec,0xd45aae3000200008,0xc2c000008c010011,0x9522d16584d7d9b4,0xa73634e038d39b8b,0xf09b8c00004302cb,0x740100b2caf00011,0x211126a8cdb59a53,0x77766a2d5718030c,0x30022180030c0116,0xa24618415d24a64d,0xac9b73936b01eef1,0x7180010000461600,0x42a45a2cb09af,0xb3694e6c69c071a7,0x36d61371ed996fa1,0x561376b6db594fa1,0x15b23c3fe53863c3,0x1ed76bddeed8bee3]:=by decide +kernel
theorem a80:Q 640 [0xd998e30c3011,0xc30c30035acbf18,0x6b4f8e34c4cd5d24,0xa64b83c9e49e4070,0xcfc5c60004000440,0x20218165fa00804,0x28100c040284449,0xa5335466f203f4d4,0x5aae300004002000,0x158008004042,0x421f4a356b5bb5bb,0x5538e30002000220,0x430236f4010080,0x842224d299aa336,0xd603dd9a8b55c600,0x808000800096e,0xd085d28d5ad6ed54,0xe38c0040010c8020,0x14595e0002242224,0xd519b6b34a6eeecd,0x45aae30000040400,0x40004b76841e946,0xad6b76aa71c60100,0x440100218153b,0xa00a1112694cdb59,0xae6701eecd45aae3]:=by decide +kernel
theorem a81:Q 648 [0x4400006,0x47fe01081100284,0x89a5335466bc9dd,0xf4d45aaddf041041,0x45144134d0414515,0x9a2090cd36d23382,0x88243c4e2e0d2e9b,0x4a0c004000400000,0x40040100016090,0x8bd28d7a926bd553,0x87b0000200000001,0x5800840209089d28,0xd72bd5eaa9c71800,0x202190040040022,0x80502686c400a0,0x9126a8cd299a93a7,0xd3516a9ec0000022,0x1000c0100a0440,0xa1112694cd519af,0x4f01fa6a2d56ef80,0x100011000808640,0x100842224d299aa3,0x36d603dd9a8b55c6,0x2181663a0080,0x800440164f9e102,0x180805088935466,0x94cde69f4d45aae3]:=by decide +kernel
theorem a82:Q 656 [0x8000880,0x10c082d0040220c,0x8244c009a5335466,0xd2bc074b73516ab6,0xfc0000022001010b,0x60b50212050489a4,0xa60351d293a63ff4,0xa2d53dc90c66fcd6,0x5558b2116109c920,0xb284c5908b6c897f,0x9aaae0b211519aea,0x2c84574560b9aaad,0x9058b0c292c91492,0x1647502806806944,0x3152b0d40aa693e,0xbad0db4a4eb4462b,0x1454ca514da66528,0x86d031d80edb6c88,0x24a3b039668e2196,0xc060e4726f166bea,0x599f8d5466000001,0x1000808640140880,0x141224d299aa3352,0x603f4d45aa7b0000,0x480010052c482c,0x210c80312409a53,0x35966d2cb7e9adbf,0x5516000040000021,0x580010840108dd28,0xd3d3d7abd5538ddf]:=by decide +kernel
theorem a83:Q 664 [0x12492,0x4ba68ad524934d54,0xc66aa486c0603571,0x54984070b39dd545,0x692c894929222564,0x8a494354593ab466,0x2a9490946286a82c,0x92482ca2830d859c,0xe2930984672482e3,0x50622e8a4c46105,0xc85b14762830d149,0x848b266457757457,0x7515800000240008,0x296241601086808,0x40189204d299acb3,0x6965bf4d6dfaa8b4,0x96493a90b23a8149,0x2880712b0d40aa69,0x31a86a8958a2a63a,0x8a06529194a11800,0x8004000000040040,0x5804847e946bd,0x4935eaa9c71c83b9,0x241ab32492c920ac,0xb15262c29c5f6775,0x314f62b37c000800,0x880040432008044,0xa0912694cd519b,0x4af01d2dcd45aa7b]:=by decide +kernel
theorem a84:Q 672 [0x410414514413,0x5568f820a268f451,0x4866a2d17466688,0x2d0f34b6e82eaad2,0x4924a284ace82d24,0x923491fd44ea45d0,0xda490b212806eb41,0xd215d50958504146,0xa352491aa5161a81,0x48a355a8569946c8,0x4505186ba9250586,0x1acb3fd02931ea56,0x5474105a065961aa,0x8cd2329a8a492c8d,0x4a2761a91759fe92,0xcb3ae3f54a88986a,0x5d45b5921542da0,0x564e8a6a764a2b86,0xa6455532082082c8,0x2890c115aa082882,0x8826a0c11188d104,0xdc594c382e88cd15,0xc562b24928a2ab09,0x86c565305628ac53,0x4d155845862b20a2,0xc22aaeb3de122c95,0xd82c268ce122b3be,0x4b0a32cbb6db0209,0xc9359efb64de070,0x6c9ce3fd91cd33f7,0xe2512192e9ae8a28,0xb04159dea0aac160,0xb2c828a05440aca1,0x4d02b22ea2c69c11,0x482ca2b800a16aa5]:=by decide +kernel
theorem a85:Q 680 [0x2492,0x494909592590294a,0x6684ac0a4949a12b,0x2250aca0612c86d6,0x16586821b5852415,0x923565924a2561a8,0x159644169275446c,0x35028a34b6817596,0x58515a3521542d82,0x7ef40c16186a0455,0x523b02f6d81c4327,0x6d93781c0b2702f6,0x3734da4f8944864e,0x15ba28a051620282,0x28a2222332c828a2,0x8a85340a08175163,0x4e4140d459457002,0xa0201108800044,0x20215a5e1108864,0x22884590c8453a19,0x190882d2700800a,0x153b960b59249051,0x45829332a1b92414,0xb705848a4cca86e4,0x14584a22c15182ab,0x30b052450550da4b,0x2c925244b24524a0,0xd45913836b0acac,0x9490c2518a00c168,0x7a8a492031516516,0xa4cd082e480c445,0xc60b211499a105c0,0x62a28ec580315598,0x566433022c149d59]:=by decide +kernel
theorem a86:Q 688 [0x2090c020000,0x4282b008040369,0x25c02283090c0200,0xc800a8300402011,0x410a5848ac020100,0x2328a804322d,0x8b402001080466,0x4362c0c8008ccb51,0xc564295188a23000,0x6c1b186180480600,0xd83630d86008430c,0x30c30090cc82c69a,0x1058c33234c5b417,0x8cb5c1bdb605e041,0x2496a7ed81781218,0x24a2d47d81049259,0x69fe2da0bf3a2b14,0x516082b4dd415582,0xc16402a205650a68,0x159175160b088a41,0x60a5b016aa591d91,0x33e8d46a492c8982,0xc2502690d1a9156a,0x15ace82d22886e42,0x2828c25d40a292c8,0x982830940a756959,0x51d5a566515ca4ca,0x8a47b4925104c801,0x15a16a023020092,0x482148484aca8e84,0x89428aa3a1651d08,0x2351a924b2908b09,0x409a434914856923,0x211612b229250506,0x1281499752a8ead2,0xcb0d543691949141]:=by decide +kernel
theorem a87:Q 696 [0x44a2525890dac94,0x9095902815890da4,0x410da35431598184,0x9ab028944a52684a,0xc897466b0a4b20b4,0x8bac018282f5852,0x41592492410090b5,0x2350b50660092492,0x800c24828e84894,0x8916551d0b0baa8e,0x840a0892466ad492,0x4a48b22522897466,0x9114909927d2309a,0x524a406229128565,0x1309641685960ac1,0x14d0524924100922,0x50650b5236009249,0x20800c2414740baa,0x8e8b2a8e859044a2,0x524929212b22508d,0x5a8956a862b11661,0x34a44a5208e128de,0xd61595095466b0ba,0xc74105ac2ba0a351,0xa9248d528b0d40a4,0x51aad42b4ca34505,0x149282c30d409a43,0x49af52baa1a8466b,0x55e5961a9134868d,0x492352c8982c2502,0x6b55d24ea59226b5,0x1e42a12b1a92c898,0x2c2502806b4a0350,0x6b466515c265662,0xb1592494515584c3,0x62b2982b14d34586,0x2b20a2c22ab09546,0x62c96182ab006ab5,0x3c569bc965869a43]:=by decide +kernel
theorem a88:Q 704 [0x12492,0x48008244a50a46a4,0x6c012492410a4249,0x4745d54018585954,0x1859044a25244a4,0xa484ac8140a25028,0xd50c56606126a44a,0x52684a24b5852542,0x55198bac018282f5,0x8524144a25244a4a,0x484ac8140a25028d,0x50c56606126a4949,0xa1b83c25125ac895,0x964162cb0060b4f,0xd614904020100000,0x400201168066219,0x6400620190080,0x63213a21b0805921,0x8440000008c80043,0x2190486190cda4a7,0x80042011990d8b,0x8cc82c544246,0x301045140a2c405,0x451444446641454,0x29a05040ba8b0586,0xa06a28460b08010,0x90072269c2211000,0x8804042b5bc2211,0x8a21908a7432032,0x1100a24300142ac1,0x6a010505e2aad674,0x238442200000093a,0x11088643a1908a45,0x10004404806eb57c,0x4461100414cba0b]:=by decide +kernel
theorem a89:Q 712 [0xd9afe3000,0x110c30c8b5dc600,0x1841a0049299390,0x725c1e4c91cd867c,0x3657186006004430,0xc30c2d1800061053,0x4929938cf2618e4d,0xac07bb86e0e00030,0x22180c009811b78,0x980c2610525f6,0x4d73c9a53931a701,0xc69e1c238000c008,0x86030026046de000,0x610525f64d73c9a,0x53931a701c69e1c1,0xfa492490b23a9149,0x288062c561a8154a,0x86a46405571ca6d2,0x1a0628a98ea2434c,0xca5125a06020a492,0x48000216a4ca0ca4,0x6c012492410a4249,0x244851d02eaa3a16,0x16551d0b208944a4,0x9252425640a055a8,0x156a862b30309352,0x25293425125ac894,0x48aca84aa33585d6,0x3a082d61490512ad,0x493a92922c8140ac,0x502284e030d8524a,0x4d114a142c2a4208,0xb2c30d65a8e85251]:=by decide +kernel
theorem a90:Q 720 [0x22000980004c,0x8ffc0c208097d93,0xcb25f4e4bc9cdd9c,0x2fcf000000880006,0x4c08ffc0c20d01,0x2fb27964be9c9793,0x9bb385dfe9249242,0xc84ac92a524280d4,0x25649292184821b5,0x93aa201c75905ad2,0x544d8eb229aca4b2,0x4921647502925112,0x2a561a8154a86ad2,0x2b1454c753329443,0x6918ec4528204824,0x84b9242a51b0f197,0x127214f3d1dd4e1e,0xe486361e6b2aac59,0x8b084e490594d16,0x422c89b79ae30590,0x8b35d45908aecd55,0x6c82e0b0c3000000,0x220004302d7f4010,0x840806020142224,0xd299aa337901fa6a,0x2d57180000044000,0x8605aee802010810,0xc040284449a5335,0x466f203f4d45aae3]:=by decide +kernel
theorem a91:Q 728 [0x92496,0x4a2aa12aa44a44a5,0x1448951455246c44,0xc254510ad975246c,0xbc145158a0c54526,0x2b2482c1411586e0,0xa48ae4828a2c1499,0xaa19e0b0582ca2ca,0x9246a5928d875292,0xda46a46a5144a946,0xcc54852a51b15309,0x51443b6c7a145145,0x15ead8f165158a2b,0x94d145628b28b28b,0x2a2ab058b29aab15,0x53f2ca2ca2ca2ea9,0xbf16516516596536,0x5000000886030026,0x5afe00026030820,0x25f64be9c9e59324,0x737670bf3c000002,0x2180004c0b5dc000,0x4c061068097d92fa,0x727964bc9cdd9c2f,0xcf00000088603002,0x605afe0000610680,0x97d92fa727964c91,0xcdd9c2eff0000008,0x8603002605aee000,0x61068097d92fa72,0x7964bc9cdd9c2eff]:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45))))))) (A (A (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (A (s a52) (s a53))) (A (s a54) (A (s a55) (s a56))))) (A (A (A (s a57) (A (s a58) (s a59))) (A (s a60) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (s a66) (A (s a67) (s a68)))))) (A (A (A (A (s a69) (s a70)) (A (s a71) (A (s a72) (s a73)))) (A (A (s a74) (A (s a75) (s a76))) (A (s a77) (A (s a78) (s a79))))) (A (A (A (s a80) (A (s a81) (s a82))) (A (s a83) (A (s a84) (s a85)))) (A (A (s a86) (A (s a87) (s a88))) (A (s a89) (A (s a90) (s a91))))))))
end Cp11u2d4
namespace Cp11u2d3
def R:=m8 B p11u2d3 p11u2d4 736 11
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d3 i n:=f4 Cp11u2d4.safe ok
theorem a0:Q 0 [0x124924b663aca2c3,0xd8ee324926b896c,0x6f82c30d1718ec9,0x26b28b0c371318b8,0xc39cc60ee9a45c65,0x22c1618e8b8eaab1,0x7184662e3098d554,0xb6033aa2b15c2c56,0x4356062b19ab0355,0x5871158ac5663545,0x63354b65b158ac56,0xa8ac66ac0c037007,0xcb6d35456aaad562,0xb558ac56d315c2e6,0x602f8ad570b15c2d,0x566315c2c262b558,0xad562b55b0c56ab3,0x18ac04f011e562b5,0x5b4d56d399805e13,0x5584d561355aad56,0x6355c2e2b09ae2b2,0x498cc60a28ac5064,0x30d862b21961559a,0xe422c213015e2a2c,0x22b35cca86e490aa,0x2c14d829334828a2,0xc1499b5860b21149,0x9a1058b28a4ca8c9,0x216e46e4862a5b81,0x8a3b013c50616e52,0x5b92490c545829b0,0x526685b5459d8b05,0x2669d96e0b052661,0x5a73b098a2b8a8a4,0x8ac6734363167629,0x33b11c91584d7159,0xb73182ca0238a0c,0x861b0c56432482c1,0x4d829336b0aacd72,0x116109807f151491,0x58ce654370b6a8b3,0xb16422933420bd61,0x9c00f82c149985,0xd45275675d477a80,0x6e3b5c7f51de3aaa,0xe660178ec57a8ae6,0x70b1ddbaccf555cc,0xc77a8ef51de3ac23,0xb15eb08ec07a8ee9,0xd599dea013cecb7a,0xcae76d39db4c773b,0x1dd33b5d8ef1c476,0x3b1dd23bb476131d,0xccc77484c963bb66,0x6db1d84c76ab1dd2,0x2b198eed55b6e187,0x1c401fc573f8426a,0xb005c26b385e7098,0xde78c38c21384276,0x384264b84165b840,0xf69800e132d84c9,0x65b7adc27884c978,0xa6c27330992e66db]:=by decide +kernel
theorem a1:Q 8 [0x203018,0x5b80c06432aec555,0x8aaa3db84c233161,0x36492497182ab091,0x61924828a2ab0916,0x190c02be0b058612,0x2cd5d84592aae515,0x5155804820064844,0x9458015099245149,0x1452284c520a2c15,0x550982c2a3aa4428,0xb213212895913b16,0x892466b22512b2c8,0xd157bf85b44a2522,0x5248535425644a25,0x3a8d90a2612a8cd6,0x24369129d5155095,0x912a284ad1435614,0xb6296e630180c02b,0xe16e030198cb2b14,0x262aa8f6e13892e4,0x92494b70556122e3,0x1d905720a28aac24,0x58dc84582e309c45,0xc65228ee9c45c653,0x8cc5c653284e509,0x8b8aa4b171549721,0x90c92406422ca2c3,0xd86c31d8ec01c55,0xca63b29ae8aae2c3,0x86c2339241653458,0x61b098c5561b007f,0x9ae3058653098c58,0x613aea2c31d84c62,0xabaaac5561198b0c,0x26375da5da566eb0,0xe974270ba83619cc,0xe74bb8ba047e2e81,0x4f898dd68fc0603b,0xba5b01bdd2d813e0,0x4be2c301e6f1a71a,0x5878b0e96de2c309,0xf292351a9249146c,0xa2a04d469b6346a4,0x6a494a6ba047a86a,0xc8e68d46ba043a36,0x1b08cd02690d25c7,0xd294d861a814b8fa,0x95469ad2a95595a6,0xebb4bb4bb482dd61,0xe2ab7506c301bb4b,0xb4ba03f80eeee24b,0x74160376b6030196,0xd71fc496eae6f8d3,0x8b0e94d92f1a7161,0xd2db31c4f125d2db]:=by decide +kernel
theorem a2:Q 16 [0x3aed2ed2ed29b758,0x78aadd41b0c06ed2,0xed2e825e093bb892,0xdd0580ddad80c065,0xb5c7f12580d737c6,0x9c69c4974b6e04e0,0x30b70470198cabb1,0x5a62aa8f6e12d319,0x8ad339c924929b08,0x22f0556122aae492,0x4a28aac25a606b8a,0xd38d38d3829268b0,0x582c31d164ad3945,0x54556030180cc662,0x5b047e03aaee622c,0x28bce1b898c5c4d9,0x24935c4b6087c161,0x868b8c924d651618,0x6e263164c60ee9a4,0x582c1618e8b8cc75,0x55ea2c22c28d34a6,0x8d059ff46a351a8d,0x40ac53a8d88cc51a,0x8d46a353ab190c24,0xd86c206fa04de524,0x9236427125c35028,0xd51126c350311a2c,0x98a064aae24b86a4,0x45c522694cd045cd,0x5ebcd81ba53c410f,0x74a66820f0b1deac,0xcd35dc5d340ff85,0x5033e0605fc3c9ad,0x1f96e066c268ce18,0x19aeb84b607bb4cb,0x6d301bcde61840ef,0x840e777915c0dd81,0xcc60322ae16e498c,0xa284c5561388ce3a,0xc924929b2b037e0,0xaac2649251455613,0x892c509c86630524,0xd171948b05863a2e,0x3299427284c5c551,0x98b8aa4b44ac8924,0x66892466895dbad1,0x2481ae89596468ab,0xdfc2da25128944a4,0x90a49a067a84ac89,0x44a751a284d13095,0x466b121b44a253a8,0xd15544c255f56253,0x6895142568a1a911,0x4b6296c925924b25,0xd64818e4bac925ba,0xc334c613f5c2f324,0x92497490992ec605,0xf92a92c905924ba6,0x84c9540b72417492,0xc9c4954964a6f176,0x131ba8309bcc26f3]:=by decide +kernel
theorem a3:Q 24 [0x85e64b615e125e38,0xbc416fc5e6eb085e,0x19184df6ab6184de,0x7ebc61c6109c213b,0x1c21306de12dc20c,0xfb4c1870996da708,0x4f109e21399ccf10,0x9bcc26f38aaa538a,0xaacffc562b158ac8,0x6041e28ac5098aa8,0xae070954970d86c0,0x1c3600e04c524d15,0x515835f095799159,0x514915584aa4b15,0x584ca6c15584aa4b,0x15584ca3b15594aa,0x4b1412f84ca13868,0xaaaa4b1555496694,0xcd081cd611cdb180,0xca7483feeb36e6d8,0xc5653541f734d065,0xdd05fe13415f84d0,0x7be1e4d68fe1819a,0x5b341e786c66e6cb,0x6032d83be0eb96c1,0x2701f30d8dd5c3c5,0x60e78af92496492c,0x9241c725d649ae83,0x7eac20db920b2592,0x49249a492d506bc9,0x249199a0bbaa4aa4,0xb2417892a92c94d9,0x2f9c6954964a6d52,0x584de648cc919923,0x326464e2c9759b8b,0x341a754d6a833e49,0x2492692a832e4aa3,0x324362b25519921b,0x3406a920a3aaeb24,0x362b761ad920b158,0x1e690d14d644ec5,0xa74060c7ac8068e6,0xb2c8072363b061d1,0x2894924a02fea02e,0xe976a94032467026,0x9d803c6b6846482d,0xd00d52038813f8,0x34238a00d08e280,0x34239d800e846895,0x912492d12482de97,0x68944ac976816715,0x7bf85b4492eb44a4,0x4a490a49a0afa84a,0xc8944a055d3b0954,0x14f58905a44920a3,0xa409f8a4ab095855,0x95859dc5c7d7a29,0x6c52dcc60301809b,0xc2dc060331965628,0x4c5551edc27125c9,0x249296e0aac245c6,0x3b20ae414515584e,0x24b163721160b8ca,0x4774e22e32994272,0x84c5c55258b8aa4b]:=by decide +kernel
theorem a4:Q 32 [0x3599ec5eb877,0xb5a477880c2b7d70,0xef1cfbd5574b0c76,0x13cc3d457498c773,0x35c7c77a8ef51de3,0xac23b15eb08ec07a,0x8ec267d677a849f3,0xb2deb2b9db4e76d3,0x1dcec77a8ef1c476,0x3b1d8ec76131dccc,0x77331de23b098ed5,0x63b558ec563b998e,0xe67214e076bc4820,0x5640abe08648451d,0xc14b6a52925100e2,0xa62a648528284bea,0x73249145298a4514,0xa62947705554a60a,0x3fa84cbac155529,0x82c2a1a3b5253252,0xb20a9d1cd6403c53,0x5480c29f54eada74,0x6c347340314a702,0x974824746aa53a9d,0x882378828f8734d1,0xfa34d85b51050f00,0x68470b68070b6807,0x65b01dd08c07cc,0xc55331813fc01e2c,0x3423a5b700684628,0x4ee2f2a9592a500d,0x2253b484de8d46d2,0x639a84ce99c92489,0x44a3513492e04be9,0x275129d46a36294a,0x65124c52956929b9,0x8aa652a92d5a4a6e,0x42a994aa33569ab3,0x948ee669d593ab2c,0x80689d8b46ba12ba,0xc9d98ca127a49225,0x1294091d475229d4,0x493aa8ea45128068,0xd51043f0069182b4,0xec761ada64905c51,0xd4cea013a6504a94,0xa909041769047e82,0xed269b25f3b48069,0x2492411ba0924117,0xa4ea4113a46a9484,0xca410fa492354412,0x4054a2e3e17a2caa,0x34c256773b249649,0x2c9d193233716e83,0x1eaaf5e482deabaf,0x46492492692a840e,0x4aa0e392492eb340,0x6a92abac975b4c95,0x4904dc07892d3007,0xcd7496ec8c078b74,0x18fa6b6ec8e66fb7,0x5878b0f460376976,0x97420f07fddc41bf,0x7406e834e030196c,0x167c5dc69c5874e3,0x4e2c3a58733005e9]:=by decide +kernel
theorem a5:Q 40 [0x59646e29,0xa34d31ac8d4177ad,0x29abb19a361a7346,0x9b6346a46a494a6b,0xa173a86a416fa351,0xae859e8d86c26346,0xa4163a529b0c4823,0xf52a8a550d46cad3,0x949199233246648c,0xc9259233758ef342,0xe715b1deac0c90b5,0xc974d5466486c924,0x2bf34d54919aa332,0x43611b82be48ac98,0x1aa3324370bb0384,0x8f76c62b818ae06,0x89592ed12895913b,0x16892466b20b7c55,0xefe16d2491289485,0x24d0b5d425648925,0x1289249690aa12b2,0x25444c2564113a36,0x628984aa3358905c,0x50e6bd14b6296d3a,0xb2c9d54acb235d0b,0x3d1bb16897467abc,0x7f2cad249246a275,0xa5475229246a3513,0x147522822f482274,0x4c51d48c4ec76102,0x1d33214ec75519a6,0x4d21eb2bd6564924,0x9233258cf25d34c6,0x2b5606486c664924,0x92e922b3192a8cc9,0xd924ba68ac95466,0x486e9053c96992a8,0xcc90daadd5466ea0,0xc566b15c0d12b225,0x644a2512b25da0b1,0xc509c85225129248,0x524d0afd42564492,0x4b48942921350959,0x124a4a12b22421f0,0x51d0aa12b0aa2e3e,0x9d16116159640359,0x13b169da5868dd8b,0x46d2638bb54ca494,0x9244a251a898153a,0x94a4806894ea351b,0x14a552892628a015,0xea998a2642807214,0x68ec0374e92dd918,0xf16eb0e9adbb239,0x9bedd61e2c3d180d,0xda5da5d0abc29f77,0x109bdd01ba12b80c,0x65b08ff1771a71a,0x71a71a4c73300be9]:=by decide +kernel
theorem a6:Q 48 [0x10b7b1,0x734d0984cd21d8b8,0xa9233170ec06296d,0x7bf92490c545829b,0x50c9e42daa2cec5,0x82c9d96e0b0582b4,0xe761314571514572,0x116773b8296c52da,0xc8d46ac8dd63469a,0x6359066e9d468a2b,0x8aa34d4a2262361a,0x8146a86a88d86a05,0x3a9d90a24d19c851,0xb0d84c6813567144,0xac39a261a9115515,0x544ac91289489449,0x2334832f903275b2,0x4922512945522494,0xa284ac8951425646,0xa362a8984aa33589,0x5c5095a12296d65,0x91ae98d1ba46b201,0xa7690c7d6d5769d8,0xe928d46a4925030f,0x51d49d74c68dd556,0x8d90a3500cd4a20b,0x1e24eba12ba8a28a,0x3a9dd4047521d8b9,0xa424862f15d239a1,0x309985d2ba2c2138,0xac864905829b0586,0x6b0aacd721161098,0x60f1514571585b54,0x59d8b21166b0849e,0xcfc160b05d7582c,0x22c28d34c68dc635,0x91a8d5964187a751,0xa28ae2a8da4c68d8,0x6c217fa34515a361,0xb098d02690d1a6a5,0x1126857f11b0d40a,0x34247065d435446c,0x3503144ac39a261a,0x911551551426284c,0x55d8ad315a6288e5,0x5dcaab96562c2130,0xc1e556566b149098,0xcc51451651653610,0xbfc595514994262c,0x228b2cb28a484e55,0x4524264b95a62c23,0xb098b28a4cb88a4c,0xa13171975961d5dd,0x5562e3284c2601fc,0xa139426a8ce509aa,0x33246633a1923324,0x2f72646eb0cd31aa,0x3335924924ba48ac,0xc64aa3324925d345,0x64aa4d20b792d325,0x52556ec2e8ae062b]:=by decide +kernel
theorem a7:Q 56 [0x69acd359,0xb0336170bce10dfd,0xd859b0b15c2d5359,0xa6bb0c26c0e134d7,0x9acd1986ee1b79a,0xe86ce6c30b34672b,0x998af13584c09754,0x970c2dd318acd62b,0x35ba6b74d60381d3,0xba6b6eb0e9adbac,0x315c2d535aaad2ee,0x2ec0c56e9af135ba,0x330186bee96c0f77,0x4b6a9acb70b018ce,0x9a7161d2dbc5874b,0x6c566b159ad554d6,0xac0d58610d5c562b,0x858acd6a9ad5199a,0xd556184562b818ad,0x5358acc6a90cd6d1,0xf84ee0e7ab2b039d,0x515aa6b15b0d5e4d,0x712fcae662bc4d62,0xb61e2db35f8c9199,0x2332434f24d34c6a,0x9233546648cc9249,0x24d255359249269a,0xa92a8cc919d20e39,0x2ab2552617552551,0x98acd319a3334d31,0xd21a39aab34c7098,0xcd199a6ba6ba6c21,0x9f9a197bae9b09b0,0x9b484de6e34c26c2,0xec26374c7098d56a,0x9ad519aaa8cf175a,0xa131598c566b5466,0xaab0c22b84570b54,0x32784562b15aa2b5,0x426706df109aa2bc,0x426ab15e22b358ac,0xd6aaa6b5606ac308,0x67e2b15c2c566b54,0xd6a8ccd6aab0c22b,0x158cc56a9ac56635,0x48612f835eacac0d,0xf5456a9ac56c3579,0x95ccc5789ac56c3c,0x5b62b35aad068315,0x9ac566b35c4d6596,0x4034735900f62d1a,0x331ced768070064,0xa492751a940cdd40,0xcbd2019a9451201a,0x8a240346c8534e42,0x9d8a00d00e76027a]:=by decide +kernel
theorem a8:Q 64 [0x492c9,0x25938b25d64bac99,0x19b6334c6ac0e10e,0xfc92491992692a81,0xde4aa4b241649269,0xaa921dbaaeb24174,0x92c9c4925aa4b253,0x78bb098c94d84c3a,0xf35672154d71d858,0x71590c0e9e2baaae,0x5558b08acd70d84c,0x62c2138ec7600e2a,0xe531d94d74584261,0x9fc86490594d1618,0x6c2631640abe6b8c,0x16194c263166ba8b,0xc761318b0c87555,0xc16184c62c28d34c,0x68dc63591a8d5942,0x9569d468a2b8aa35,0x1a8da4c68d46ba07,0x7a361b098d02690d,0x24a2262361a8146a,0x86a345351b0d40c4,0x2c562ad130d488aa,0x8aa9a1cf9a63a6b6,0xeb0dd619a6315c2c,0xd31c263799a6baec,0x268ce134c7098cd3,0x1854e1039b0822e6,0x8acd35c26e34e349,0xaf1a6131ba2b358a,0xdd31bac301872ee9,0x8e9adbac309c2dd6,0x1e2c35cfc3370c3e,0x9771742e7c5d0e3f,0x1740614fba5b043d,0xd2d870e1bfe2ee34,0xe34b0f161d2c3c58,0x7484c35709aa6354,0xc6ac0d531c35b858,0x62b858acc62b35c2,0xd556184562b818ad,0x5358ad50a5c1f756,0x56083aa2b54d62b5,0x6573315e26b09aaa,0xb85c22b358acd669,0x8cd319b0336174bc,0xdd0e3dd619a6315c,0x2d5359a6d2eba68c,0xe1319a430a3c1ef3,0x6103fcd159a6b861,0x668cf1a45749af10,0x29e925c26375062b,0x358acd6b2351a698,0xd1b8c68d36068dd0,0xb50a0e1d3a8d1457,0x1546a351a8d4a226,0x2361a814680ec68d,0x46ba077a361b098d,0x2690d1a14383ce8,0xd86c233468a6c30d,0x861681349710b158,0x4fa261a91155155]:=by decide +kernel
theorem a9:Q 72 [0x3,0x5d54aa500043b260,0x44d610255284356,0x75490d5942a1ab23,0xb298eee6c97a8c76,0x931df23bf476caf8,0xec3f700000864000,0x77a8023008640404,0x6808c5a015484046,0xa97421d87de03299,0xcd46034980f901fa,0x3657c3e73da4920,0x53a96b2c492053a9,0x4403891a506a940a,0xa5454c54c7715108,0xcb6538db2cb74b2d,0xf25bf6667b2db2be,0x4924924e2c9199a4,0xaa1cf92a869e4924,0x92c9c59233369549,0x54901e8c92d92a9a,0xc9371603b1abdb25,0x7af57464e2cb6032,0xd92bdf80ce69ce90,0x1d2630192e99180e,0x90e9c397a4b61a3d,0x273a431f39e2ce6c,0x239ce98d85de5ba4,0x75b01d8cb608f80,0xcb6f30180eb78b61,0x5c07632dbcc075b2,0xde8c078b2d80cb60,0x3b1ae3e02f80c924,0x924925924b01d2d3,0x611e955d64924938,0xb243df5efe969c6d,0x52406eb0adc21724,0xb65b75aa6b2406c3,0x1d8cb7eb2dc0d53,0x5938b2d80cb60369,0xae7ed390c21ebc57,0x48e43a4734d0984c,0xc2e14d16109c5643,0x2c2ab35c84584261,0xe7c54584566b8ac9,0x21545829b0586482,0x8a2c166b0c16422c,0x165960b08b08a131,0x4262aec5698ad314,0x472cae555ca6caec,0x62c2130f3e556566,0xb155099ac5145018,0xb28b2aae81de2932,0xaae98c5265098b08,0xa2cb2caa8a4caa8a,0x484c3c795a62c23b,0x98b2e22926cb88a,0x484c67284c5c65c7,0x5765875775558b8c,0xa130980af284cd59,0xca13159ae509aa33]:=by decide +kernel
theorem a10:Q 80 [0x4aab95572c,0xbacba9328af59759,0x7576515caccacea2,0x39577a933325caab,0x243d6d9616507acc,0xe5459d5574b25fae,0xa4ca2bd65d654757,0x6d61ca88ec407949,0x1d87ef2eb6ca3ba6,0xd4dcb6eaab55885f,0xaaac27aaad570bd5,0x9d5d740000211000,0xd650002110004408,0xc02046100c6a0469,0xd7750cd253a54673,0x623e9e69f69657e6,0x6ba3801900102b00,0xd65000204602023,0x4046046010230046,0x100c07aeaab9994c,0xe6a339dace76b39e,0xece6cafccdc7aea3,0xbd476aeaab1dea3b,0xd47733d5563b99ea,0xab64bc763b575558,0xef51dea20b8eedd5,0x999ae8e3ba447cea,0xccec3ffd559d87cf,0xa8ee67a8ec473b5d,0xccdc73b0188c427d,0x5763b99ccc41f1dc,0xce563bb4776ccdb6,0x3ba666c31dda3b99,0xccd8600000c01025,0x1408c0cc82c02116,0x440f0008c6640202,0x88118c0461011a0,0x8ba537797576739a,0x4dde5df44173d800,0x204a28000640,0xca8b2207800004,0x4008c0118411a1d,0x5c5dd3dbac179cda,0x8f77d7584f95f3ae,0xa2a154a00085b002,0x20640950a10d59d4,0x542a1ab3aa265428,0x32a848d5942a1ab2,0x3b298eee6c97a8c7,0x7c8ef91dfa3b657c,0x7620380110010880,0xef500460108808,0x8d0118b422a908a,0x2316dab30caa4d2,0x586552046a9a4216,0x80ca6736580f901f,0x203f406caf87fe7b]:=by decide +kernel
theorem a11:Q 88 [0x9,0x24924eca2ca53291,0xa9440388070d40cc,0x5440394a04d8a976,0xec272956ba4394a,0xb4b6fb8db2cb6932,0xde0cb68b959ecb7d,0x3492492164256492,0x48535425615401ac,0x34a45612b00c372,0x54600d222b7dc6cf,0x71b49c6d7cf8de0c,0x568b8df4c0186000,0x22186030004040c,0x3602308a018c06c1,0xb0046890821d9253,0x24f64ae0e4b52e4a,0x4ce7832da2e49249,0x45161a29b0192416,0x16c586e26314d84c,0xc60b0b62e301b459,0x88b1dc4580314d94,0x8b88aac24b69bed7,0xbf65b4d9a769e0e5,0x6e27b4d16d3e9803,0xc30c00110c30c30,0x4040c3044028d1,0x86182201448c3041,0x24a649ec95c1c95,0xc1c9499b832da2f6,0xdb604184ddb64742,0xb3db2209b9905e77,0x1a892df64b3df2d9,0x64b4998f06f345a4,0x92490b212b249242,0xd2a12b24034a484a,0xce82e2d597717de2,0x7b8db2f149e38309,0xa2f110dcd34d35d3,0x5d34270c23334366,0x9b49ae9a13619b08,0xccd059cce6e9b0b4,0xe119ace26682e910,0xde9c4e78b83eb386,0x931c2633584d8683]:=by decide +kernel
theorem a12:Q 96 [0x1491289288d4929,0xd0b216490490052,0x4c294c55e7c5e455,0xd9c549cb831594f1,0x7a691a92490b2128,0x1403491a900d288d,0x84ac806a201c3568,0x8d86a46129c3cc2b,0xa7c6d270e0c44f3d,0xc3d391250208c008,0x801000022950a265,0x913416042689098,0x2130a531579f1570,0x715a9715272e0c54,0x58a2238040200000,0x18580100864228d1,0x810da74020021108,0xd190040211210050,0x45044d299ab839ad,0x4b9a9377066a2c43,0xf3d8000030c04400,0x30c040401b0c360,0x58080c1002300a34,0x640929927b25964a,0x4c9655ce7832da2c,0x1008d28a00,0x469590000080,0x464008c0118c8208,0xa3422e94dd3dbacb,0x39a4ddc1bac27cad,0x1600000000b00000,0x30a88000c800064,0x1044874a6ec1eeec,0x2de7383bddc1bad4,0xbb4e1774924858a1,0x216490a824120820,0x905a2e0f00af87b8,0xe7bc49cc18a8b9d3]:=by decide +kernel
theorem a13:Q 104 [0x4924921642,0x564952921406a12b,0x249490c2564ea880,0x70d59992a26c7458,0x5d05e2fbc7f71b65,0xe3ce38309a2f1e9a,0x492490b212b201a4,0x9215d90959248590,0x9593a8550d5a544d,0xc5f78b5ff1b51e2c,0x5be38309a2f1725d,0x2491a92164256490,0xd24280d42564929,0x212b201a1406a1ab,0x4acbb0bee1719e15,0x1c6ed70bfae1345c,0x2e538a13142628a2,0x8b2cb28b0caa8a4c,0xa1314d1591591446,0x2aee5b45665958ac,0xb32ab6b6c585941c,0xa13a451759651594,0xf955144479616791,0x5d1d84c596d16509,0x8a4cb8da22f8a6ea,0xab09eb0da6b17197,0x1a6584264b171241,0x69249246ca2c7522,0x92491b1d40a01a85,0xb52a01c01a053aec,0xa9d9554ce2fbc547,0x1b62df1c1e28b95a,0xe8f8b92e92752494,0x328b1544a4944038,0x8070d40a01a40350,0x68140301cba84e5,0x56509cadf71b51c6,0xed71b7f5e368b95b,0x8e36e53cb2cb2eba,0xeb284f595ca13d45,0x72abacae509cb28e,0xf5d65113f5b65665,0x6ba3ea2b9443fd71,0xb7995d9dcae5d657,0x2ea2395772b71eb2,0xb955d4b623115e53,0x98ee672bd6d1ddb2,0xb6d8ef111bce5a75,0x95cad707d4576b6f,0x595dadbd7195b0e5,0xa556d8000c300044,0xc30004040c3018,0x406182201468c30,0x410a494c93d92cb2,0x595725266e0cb68b]:=by decide +kernel
theorem a14:Q 112 [0x4104360a,0x2ea209a4820892e8,0x80d1044bf349123c,0x962439a086cd12dc,0x4afc6934d129e065,0x3e59703e7df449f5,0xc9e068b492a92485,0x9095924921413449,0x750958586a42c561,0x2b00c47f92a30069,0x115bee367b8dfb1b,0x6f7e37e8ada778df,0x200c30c30c008861,0x861800260448f030,0xd8360462d908c30d,0x847f023023848c86,0x43b2571724f64f24,0xae0e4fa73f4b7ced,0xb605e65184ddb667,0x420b59890fb611fc,0x4623873b816eaac9,0x6fb25b13fcb6592f,0x67b3d9bcfe724924,0xa28b0d14d80c920b,0xb62c01e223b8a6c,0x27125cc60b151663,0x29c4580314d9426d,0x37daf7ecb69d2da7,0x8395b89ed345b4c4,0x6f49249216425229,0x2490aed223ba8eac,0x9242c4ea90988dc5,0xf78b13f1b65e34bc,0x601f09fcf1119e49,0x24925145861a2e31,0xd924925c4b6237c1,0x61868b8c76492514,0x5861cf1119c58da2,0xb87c76630539aa2e,0x36b83e2cc4586538,0x98c5c6d94276b0c5,0xc7131a492053a96b,0x2c492053a9440389,0x1a506a940aa5454c,0x455315329c621196,0xca71b6596d9a72df,0x25bf666b9396d95f]:=by decide +kernel
theorem a15:Q 120 [0x61808800,0x618098113fc0d80,0x80608602300a7464,0x97d92c4f92cb269,0x64b54e73d996fe60,0xc30000110c30000,0x130227b8191058d2,0x1186c041861188fe,0x104097d92c4f93cb,0x27964ecce7b387e6,0x8440328a0,0x446951644ef0,0x74a008c0118c8,0x208a7422ebedd627,0xdd659ce96ec03eeb,0x64f2bf9c924828a2,0xc34586232482c161,0x344e782c334928b3,0x43ac305985766165,0x15d95109bec26c4f,0xb4d9613a5aaf6613,0xf984d9c700618000,0x886c63180c00130,0x226f8186088040c0,0x4d08c208097d92c4,0xf93cb2574f26966e,0xccb6c9b803000874,0x221d0120006010e8,0x4400c001a423a44c,0x700d286468a662a9,0x468135e62a948465,0xb29c6d965b669cb7,0xe96fd133d7272dd4,0xc00060190884423a,0xca00019183236acd,0xa263800460461102,0x300ea06c8329d0ca,0x77515d2cb3d2c4f9,0xcd974b34f4b64f4e,0xce67f30080400080,0x48020100804221,0xd46ac08008000296,0x74168605064105c4,0x8525d059a5336e66,0xa8cde71f4df9e28b]:=by decide +kernel
theorem a16:Q 128 [0x249249a5d09c2a,0x92c90592480dd099,0x22e3d24b27124978,0xd22dfe223bd283c4,0x52f345b781bef96c,0xb81d2f67b316bdc4,0xf81f29249242c86a,0x45248148576914bd,0x2490b13aa4d14752,0x2e90f17de2c4fc6d,0x978d2f1d984fe788,0xb4e30c30c1100c84,0x6180d80026280000,0x981157c000403041,0x27964818e4b13e4,0xf2c9a59bb3c5a770,0x30030c00110d80c0,0x4d88b1e000201860,0x88064230c104097d,0x92c4f92cb259cf26,0x966ecf169de43219,0x24145161868b0c36,0x630196c045b62330,0x20b9251458661619,0xa1167f5860aecc2b,0xb3420b15d95115d9,0x518486137d84d9cf,0xe5b2c274b55ecc26,0xce384c597c0bc0bd,0xb644184dc2c7e05e,0x4de05a283c0bd910,0x61c2c3b20bcee05b,0xa890c965325b39eb,0xbbb2c974b31fa2bf,0xfcc1041059451598,0x20b09c2082ca2689,0xce089be1304577b5,0x6609a4b05374822b,0x7ba6365074b283b1,0xbef96cbb1d2d87b3,0xb1b38e2b3b13e9b1,0x57d360b4190c5571,0x53c4ff13dc4ef218,0xa8e29f8a6e263890,0xe9b14bc527147c51,0x7418a1e05f94d777,0x65f34bf7d141d8e7]:=by decide +kernel
theorem a17:Q 136 [0x4020,0x1008000046160040,0x21908a24d173c604,0x362aa01008042211,0x449a4b181137d1a0,0x1008448c8028d08a,0x89ab8b9bc9ab839,0xb4b77d379181cf7b,0x64de17ff6441c5dc,0x2ebe441c70bef937,0x84f70566090c925e,0x17bc46247e01e4d8,0xd1179c0cf29f3cf,0x2b83f34bf7d177d7,0x2700000618088000,0x6180981175c01b0c,0x36058100c10c0460,0x14e8c812b8b927b2,0x5964d2c9e4e7e96f,0x9000000040234a28,0x11a56400003,0x8023220b4008c011,0x8c8208a3422e94dd,0x3dbacb39a4ddc1ba,0xc27cad1724920a28,0xb0d1499a49058282,0x68b9f05266905145,0x9a11499a105eb0c1,0x6615d98594536544,0x26fb099eda6cb09d,0x2d57e84fe613e400,0x18602200018602,0x6053600c04030400,0x8c02891902571725,0x89f25964d2c9655c,0xe7e96d9c70000000,0x8804580000044615,0x1456600030a008c0,0x118c8208908bab8b,0xbac4fbacb39d2ddf,0x5d613da6ce3a753a,0x92490b21a9140344,0xaa512a94ec77114b,0xd624169242c853aa,0x4c4c4ec75231d161,0x74178bef1673e36c,0xbc6978ecc27f3c79]:=by decide +kernel
theorem a18:Q 144 [0x22,0x150000045425525,0x844200a34020a08a,0x34522c088454351a,0x29aa8b9ee94dd65b,0xb4b5effd75727779,0x15a2d41224202902,0xa22524a40185904a,0x4904d02904930ab8,0xb8abcf8bc8abb38b,0x4b97d1594f17940a,0x25249216425644a0,0x500d3a9129444c25,0x6244df44a8898807,0xd48c01a0555c5d5,0xe555d3d5a5c6fd18,0x7cf6af28144a2512,0x9242c84ac8940a01,0xa74545128944a353,0xb1544c25525a2544,0x4c40380348c01a05,0x55c5d5e555c1d5a5,0xc6fd185dd7757918,0x61b06c6186088064,0x230c06c000262800,0x98117fc0004030,0x41026047240d724f,0x64f24d2cdf7169dc,0x6180022030004,0xc0a6c0004030c110,0xc2461820812fb25,0x89f25964dcc9a59b,0xb3c59c7914922894,0x260060060040000d,0x14a2c1411348489a,0x4145829226829226,0x8821320840455c5c,0x55e7c5e455c1c5a5,0xcbe8bc8a3078c300,0x30c00110c361b26c,0x6c0b186088c30020,0xc30c1100c2461821,0x900492992bcf93c9,0x2b83934b37dc5a77]:=by decide +kernel
theorem a19:Q 152 [0x24924145141868,0xa4c26496c160a4a2,0x317cc292890e6905,0x1452661499a1167f,0x5860aecc08aecd08,0x6c57654453654426,0xfb09feda6c1784fd,0x55fa13e427cedb6c,0x8249bb60de07123,0x17ed81049c31bb20,0xbcee05ba892ca64b,0xfdbad464be4c7ef2,0x8b00804000002200,0x80402010c8040288,0xc5e0100043200804,0x204030100a11126b,0xecde4d60bcdf4e7e,0x9b0dbaae30000080,0x4001200820000a58,0x94d8042182229468,0x51ab122eba00c49,0x2694cd659b4b379,0x8dfa6ae4eaf20100,0x8000002401a49601,0x880402080002962,0x44f70080c4970802,0x80312409a5337935,0x7cf3798dfa6ae4ea,0xa2c0000088040480,0x16920229026acc02,0x220143208c48d00,0xa350248c4e922e94,0xdd65bb4b8dfaef2e,0xae4f0f200000c301,0x10000c3011104627,0xc3220b0018008,0xc602309044229d08,0xa0eae2ee9edd659c,0xe96ef2efa5be4021,0xd000000485201088,0x762a9d005a480034,0x8174861d08641d89,0x211e253c7d8db3bf,0x8d2f1f556b93e28b]:=by decide +kernel
theorem a20:Q 160 [0x2082,0xa2ea209ae820a2e,0xa208dee680c5e716,0xfc50fa46ef04d046,0xe7c69342636381ee,0x53bda8ef6d47eaf5,0x6343b1ef7b45a492,0x49144ca2c3502925,0x11449a2e3c46c350,0x268b6e8d48134372,0xa28d98aa65d42700,0x68472aa88ce17dc2,0xcb86971bf61e656e,0x3879041041345688,0x2a92082888cd045f,0x71b7c5373411b5c4,0x625382692c11b3d5,0x198236780c46aaac,0x6c703bca7ca8f9e7,0xdf79458ccee334d3,0x4d7556eae4e6bbaf,0x84e1e4d1afcd35d,0x55bab939ac438d6e,0xc43c230b8bbe2d78,0xa0f0f2357f26b42e,0x267893e6c2b939ad,0x378d4ed37c234f8d,0x2e3479bcc2b93ccd,0x8f71a1d8f795cce6,0x633f8cee3379bcc2,0xb93cac66771b8e56,0xb838cbeb839bca49,0x249490d40a49246c,0x803c452f86a04d25,0xa35204d88d164355,0x268caf2aa88ce129,0xc2cb8696d3f615c9,0xda68b8464f492492,0x164250292490a0d2,0x32ba84a052485909,0x40ba434ea9818a1a,0x91c5f789ee36cbc6,0x978eac27f3c6f724,0x924928a2ab0d1718,0xec922324a696c64f,0x82ab1d44662e2239,0x24945155873c45a7,0x16368ae1f1d98c14,0x9345c6d191c582c3,0x1d171b463f94ca13,0xb4962e3892d24924,0x8590959254a48504,0xd25a84a233592485,0x90c25674169d5313,0x1435238bef1fdc6d,0x978d2f1f427f3c79]:=by decide +kernel
theorem a21:Q 168 [0x8040201088,0x751b0900000028a8,0x2a3b08a9e01,0x8028022ca8524d1,0xc9cd041cd519b4b5,0x5fa6bbae13458000,0x4402a00000515,0x954961108028d00,0xa24b411468a51258,0xb14351a29aa8e3ee,0x94dd65bb4b5effd7,0x572777915a2c0201,0x80400004802010,0x88751ab122fb8040,0x21100300a28d5891,0x7bc0210050062481,0x34a66ae0e6ae0e6d,0x2e37e9ac43aa8b04,0x1041445688269208,0x2880cd24717171c5,0x3701897e09a08e0e,0x680c6f72d80cd346,0xd703fca7cb51f2c4,0x7fbe8d6ec43f28b0,0x208e1e01186000,0x48020118020000a5,0x89149c03492c0201,0xc1b19026a00c4814,0x9a5335966f26f31,0xbf4d69bd545ed837,0xb6441249db60411c,0x1c925364b147f06f,0x1b86e756934d1b3c,0x665319a8c67cfaff,0x38d4ed37c0d16924,0x92524350292491b2,0xf1145e1a813496,0x8d511b0d409a1b56,0x9a2c92ab0d155349,0x7094e165c2cd3b4f,0x70ae4ed345c237f,0x8000043a110e8090,0x10e8443a000d24,0x69418a4022900a1a,0x62a9569b3154ad55,0x65b29c6d965ba596,0xfd2dfb3363dcb753]:=by decide +kernel
theorem a22:Q 176 [0x924,0x92453b28b294ca49,0x44500e540394a469,0x41aa520741426a95,0x4ca5332994265b7d,0xc6d82f2db51e5bd5,0x96ef72b5e9cb77b0,0x220108806514,0x11a0146805115d,0xd0442211a01451a0,0x144672a211403023,0x4e8665d426ebedd6,0xbddf4e7ebbcbbcc,0xadc72cb2cbaebabb,0x284f595ca13d4572,0x8af595ca13965d75,0xd5d9461fd5995195,0xae8fa8ae5181e562,0xb3eb0dbeca6cee57,0x2ca6bba88e54656e,0x3d4b6231d9e53759,0x58ee67a88c762395,0xaf4facac77331d96,0xc463afca03d6572b,0x5c1f51588cd7acad,0x971ea5b95ae0f29a,0xa8cc020800009000,0xa5894d8040211,0xe844028d5891d5c,0x210c80312409a53,0x35966f26d2e37e9a,0xb93aa8b00804221d,0x88051a890082000,0x1109000000a58917,0xfc0210c80312409a,0xb839a08b9adcf9b4,0xb55fa6ae4eaa2c00,0x8cd01200008804,0x452469418040440,0x286411891a0146a2,0x5235d29bacb759a7,0x2de0dd1d3dd5c9cb,0x68b008746a474700,0x8443b314e8000119,0xa156120000056902,0xe90c3a10c83b1242,0xbc7dc410fe5978d2,0xf1f556b93e353011,0x88015601450a130,0x1108805125a17,0x1098aae1108228d0,0xa21b411468a511c,0xfe5d54aaa36554d1,0xcddd29baa3769733,0xf5d5c9dd1cbe568b]:=by decide +kernel
theorem a23:Q 184 [0x110080900004402,0x229234a0c020220,0x1411411891a0146a,0x649529ae94dd65ba,0xcd396f06eaf3eeae,0x4e5b458040200000,0x9004122900cc502,0xd2ce82c3a1,0xc83b13a8587129e,0x3ec6d978d2f1f427,0x93e353008040000,0x85002010080422,0x68d98100053422,0xc380421814011654,0x293082cd299ace79,0xaa33588f55fa6b29,0xe134580402000000,0x90040201008443a8,0xd4082000002902e9,0xc0210c0c48525d0,0x59a5335d0735466b,0x51f8eacd737f145a,0x2512924949095902,0x8144a051aa198149,0x293422c3c2562416,0x8942828984ac482c,0x59612912416a94d5,0xb9aaa357955fa134,0x5aa3b7a351a92492,0x35130586a051a8d4,0x6a353a8272116136,0x1b0c0d2491a89359,0x4f82e21315fe1acf,0x28146a96a24d59c3,0x6d1dfd032d569ae6,0xfcbacc411ddd032d,0x955098edf2e2892d,0x292492451328b0d,0x40a49245130d409a,0x2bba352074a8d85b,0x4039500e00d332aa,0x9185f70b05f0b11f,0x1bd9c3ccad747879,0x491a92591328b0d4,0xa494051311b0d40,0x9a2b7a352356d0b6,0xa997509c01a11ca6,0xa29185f70b05f0fb,0x1b7ffe1e656e3879]:=by decide +kernel
theorem a24:Q 192 [0x12492485910,0x2924a94283492d45,0x9248591674169d52,0x666276245d82c2e8,0x2f17de2bd3c6d978,0xd2f1f427f3c51724,0x920a28a0c14984c8,0x6482c141347af829,0x334828a283052668,0x459fd6193022ca29,0xb2a2137d84daff69,0xb05e13623d57b309,0xf213e52492485909,0x40a492a50a0d23d3,0xa84a05248590940b,0xa434ea98115d50d4,0x8e2fbc57a78db05f,0x8b51f8eac26e6fe3,0x7b1426284c514516,0x5965345865545565,0x98b08a88a88a231,0x5194462db29b2b1e,0x7c565159caa88cd6,0x2c28b8e509ba28b2,0xcb29a2b29f2aa28c,0x1e13165e569b3e8b,0x8ec2628a49b2e36,0x8c8e2e32dbadb284,0xf555eb8da3cb8b4c,0xb8d32e213258b892,0x1b00100801d00149,0xd008040201088742,0x20146ac4800000a5,0x9d05804219006242,0x92694cd1e3cd519b,0x4bc7d35727c51601,0x804021100a3502,0x9000000a59,0xd05804200a00c485,0x24db99acff9aa336,0x978fa6fcf1458001,0x800009000000a5,0x894d80402110e844,0x28d5891e1c0210c,0x80312409a5335966,0xf26d2e37e9ab93aa,0x8b00000804001200,0x201000052d4a6c0,0x210c0844528d1810,0x5a35605006242934,0x86cd299acb36966a,0xf3e5bf4d5c9cb68b]:=by decide +kernel
theorem a25:Q 200 [0x12620c8ab85b,0x926328a1315584e2,0x3317136492494d95,0x8f1f0556122e2d39,0x2494515584e24b15,0xa72198c149345c65,0x22c1618e8b8ca650,0x9ca1317184c62e2a,0x8cc0200000012c00,0x512584b00000,0x9674160108605089,0xa4ba1b34a66b8cd,0x519b4bc7d37e78a2,0xc018601d00088618,0x823047570301,0x1e05864608806428,0x90008808c24842fb,0x399ece7c9cd9673a,0x59cfd87e72492490,0xab28a2ab0d171464,0x92494d2d8e9f0556,0x122e31d924945155,0x86e26316371d98c1,0x49345c6522c1618e,0x8b8db284e522e309,0x8e52690d3a92493a,0xa5558b10292494ae,0xd23a3a8814929458,0x8174869d53565989,0x974871448e208fe2,0x7be5978d2f1f557f,0x3c52600c30000110,0xc301800260478703,0xd81630c1100c846,0x8060864097d92,0x7b27925964d2cdf6,0x1e40000000480200,0x2892c25800000,0x52ce82c0210c0a11,0x21497416694cdfd9,0xaa336978fa6fcf14,0x5a492490b212b249,0x24282692d4256492,0x16425674169d5303,0x1435238bef13dc6d,0x978d2f1f427f3c79]:=by decide +kernel
theorem a26:Q 208 [0x8040000880,0x20100003204d1f1c,0x315008041408801,0x42044d299aa33793,0x7977d3516aae8e00,0x402010001100402,0x8640100824300,0xa04d0d80602a8040,0x36800842224d299a,0xa336d66dace7bb35,0x16ab8e48ac564905,0x14556122ab098ac5,0x6490514b62a30155,0x74714d67980ca6ca,0xc7bf8a8a23159ae0,0x2ae6c5018ac7e780,0xaa438ab4e5360a23,0x80aae31406231f7e,0x32ea288e32aae1e,0x280d11f5e332b4d1,0x758000c300044361,0xf3c6180030c06010,0xc80630d90c802494,0xc9e495d3c9e49e4d,0xf4b67b0001860008,0x801860009811f3c0,0xc301808061822014,0xe8c304102571724f,0x64b2c9e49f4df4b7,0xc804020000009004,0x201008441a8d581,0x14b00421818,0x84110624292e82c,0xd299b7335466f38f,0xa6fcf145820820a2,0x6a209a4820a26a20,0x8f8e6923dbd24b04,0xd0436a92c135d31c,0x2e9a6ace0653e597,0x3e5e7e8f7eb93c0,0xd1600c30000110c3,0x180026047b7030c,0x1100c84603044424,0xc104095c5c93d93,0xc92d4b93e9be96f9]:=by decide +kernel
theorem a27:Q 216 [0x492492164,0x252292490b4a8eac,0x900d2922d5d7717d,0xe27b8db2f149e383,0x9a2f120df6db605,0x184ddb66742b3db0,0x6c462301e773aab2,0x5bec967be5b2c969,0x3d9e0de68b924924,0x9451718e8b8c7649,0x2494b705c63a2e31,0xd923720a28b8c39e,0x241b8b1b4798e8b0,0x5c426e0f8ef1c45c,0x6de6509dac375d39,0x905f4bb4ba138712,0x5ba0b39bb4bb4ba1,0x3209ddc496e82ce6,0x73207ce6738dae3f,0x1b75902ec13ba0bc,0x4e78b83e407b83f8,0xccdb6c3c79201c26,0xc361800220000240,0x64045905888c200,0xc808b2242000408,0x8222221d29bbab75,0xf6739a8ddbdbb7b8,0x595fd7552a940010,0xec9801135840954b,0x3bd46aceab5d46ac,0xea2ea356476531dd,0xcd92f518ed263be4,0x77e8ed95f1d8ffe0,0x10c8000ef5004,0x6010c80808d0118b,0x402a90808d534a1d,0x8fee03299cd46034,0x980f901fa03657c7,0xef3da25129225129,0x252425640a051223,0x19a24159a11a0508,0xd2315981849a8944,0xa4949a128bad616d,0x9fcd13095496b12,0x1b44e22daa136a6d,0x616594829b585241]:=by decide +kernel
theorem a28:Q 224 [0x186186022,0x6c0b1861809812,0x23c0c34c008c5a04,0x60473130764ae2e4,0x9ec94993c92b839c,0xfd2df200000c3011,0x186030c04c0910e,0x6c0b134206c3011,0x51a4a4bec9627c95,0xd3c9e593b339ece1,0x64df6db65487f549,0xdb10ef8479521bc8,0x67217f611ff2a42b,0xe1188d599828efb8,0xfcf7b35d3f97cbd,0x9ecf9619c0000000,0x1dea0602300013b1,0x188c84f004781600,0x11e211c762384011,0x802311907e076076,0x3b04fdf6733d9cd7,0x4f39f2ce69339ecd,0x71f619d249216284,0x859242a090482c14,0x5c1e026f0f71cf78,0x939831517082f492,0x4927651652994806,0x9440388070d40d2b,0x398a8806a9a60ec2,0x72994265b7dc6d96,0x5b4996f065b45cac,0xf65b209d24924859,0x95924921406a12b,0xa9291584ac030dc,0xa89a2b7dc6cf71b4,0x9c6d7cf8de0c568b,0x8d903e00c30c3000,0x4430c30c00101030,0xd8360462d4031861,0xb06c08c08d123208,0x76494c93d92b8392,0xb83929339e0cb68b]:=by decide +kernel
theorem a29:Q 232 [0xdb,0x6d81649376241f60,0x582232567b60582c,0x93a1c03b5d653b99,0xedd6a375a4eb7ebc,0xd160000000443605,0x80301a6840d80004,0xc091de000209292b,0x8b92bb392d7f93c9,0x2c5b9cfd85867914,0x8a25098011002008,0x68a772c8acee0b0,0x4d041349dc9dc23f,0xc55c5c55e7c5e455,0xd9c549b25fe8bc8a,0x47b8c30000004430,0xd861b11de30c0463,0xc0003621bc011cc,0x341a6ae92532579f,0x27925767252673f7,0x1653c02010000002,0x30b002010230c800,0x824338023449a802,0x891900500c08d4ec,0x8e73571737935767,0x352673f4de48df3d,0xedb6c23235f17711,0x4f84623d888f221c,0x85f04464279388cf,0x1e231c0645f916e,0xaf94f9e795d9f94,0x9fbe915e7b000180,0xc30110000c301302,0x4538036186c0b004,0x7021808c329d190e,0xc95c5c93d92cb27d,0x27939fa5be400000,0x89f008c3bd40000,0x8d3b1180046008,0xc4641f80461182d0,0x410ec469d1dd20ab,0x94ce67b39b2ce693,0x39e0ce644bae3e8b]:=by decide +kernel
theorem a30:Q 240 [0x1b6db020,0x924edb0389247f2b,0x81b49c42380d1199,0x4c667b19a4dd6be7,0xd6fde5169249242c,0x84ac92490a6a84ac,0x900d293430958060,0xb1547560182e6acc,0x7532137dc6cf71b6,0x5c6d271bc184d171,0xb66bd249248590d4,0xa46a4893623622a,0x2361a81349178a45,0x61a8470d48c25385,0x470a4e37ec28b159,0xee1e76db605124dd,0xb6071248bed8360d,0xa4e4dc3806c92ca6,0x4b3dbad464b49d6f,0xde51636058c36058,0xc19088c0000084a0,0x20200c0410404,0xf2482de49ec95d9c,0x949bbee3c80008c0,0x440004c00088000e,0xc0640008d7000227,0xc0043f8097a81674,0x7b5ca5d9d24d7a3b,0xe461861800004861,0xb0c30046448c30d8,0x1630d8360108a246,0x300840812532579,0xf26e64a8c9499cfd,0x851630c00000110c,0x30118640c0602604,0x90f006c43b802398,0x9826a4ae2e4f249e,0xc95d9c9499cfdc79]:=by decide +kernel
theorem a31:Q 248 [0x922b2414,0x5161229334920b05,0x4d259e0a4cd300c,0x51d8b32a42b8a4cc,0xa88fe2ca88a03951,0x15bec567b15fad36,0xf7d71ff456d3b8af,0x9000002201022011,0x1688d005011a4420,0x8a091a8d00824afa,0x3512e94dd51ba933,0x9faef2ef309ed249,0x25969ac4ca492c48,0x6d693b84824afa4a,0x959683b99c25211a,0xd2943b118ed91d96,0xc765b5c5ee67b2db,0x5e5b4996f95c7fd,0x2df20001100128e0,0x20300880000b5006,0x40000229a3da255d,0x7a99f74935ef28b1,0x860c8d2c21108800,0x13a28000089370,0x32020820efae831,0xee9ee967ddd49bbe,0xf28bd45a10118a11,0x3504a780094742e,0xa9212ea8982ebacb,0xaea3be4760c3dccf,0x63bf476cfb8ed263,0xbf477ca4920808d0,0x40002012448b2a8,0x4856a4909d88d042,0x3082b50423853973,0x9ec67de24e7ac97a,0x2e127e01049b8000,0x442d0230491f46,0x86500c08c08c08c5,0xa23404623213d011,0xa018404682449782,0xfe5339fa7367dce6,0x9339fa7345924e7b]:=by decide +kernel
theorem a32:Q 256 [0x201,0x8802080234320,0xa042008445a8d18,0x126dd1a0141224d2,0x99aa335266f273f4,0xde553d8000c30004,0x400d81630004c093,0x6e06180d8011cc06,0x1808c333083b2571,0x724f64b05e4f24a4,0xce7e96f900804000,0x8040022409a4d780,0x62a0100820218122,0x1d005026892e0140,0x300a0912694cde4d,0x5f3cde4e7e9a8b54,0xf72492182ca2c345,0x266924160a09a4d7,0xc1499a45451d8b34,0x22933420b166018a,0xecd082c5d5915dd5,0x909bec267b69b2c2,0x7eae3fe84fe613e4,0x6180230c19155008,0x40040001051b000,0x44cb81400810fe,0x81be9a0d39a7b352,0x74af9e6fbcb58e89,0xc9b591389a75965a,0x8e0289492524249,0x4928a02a12a6b113,0x55795419f54f6aa,0x4f16f7fdf55e5128,0x94924a484ac8940a,0x502846959811415,0x95890da5265486f,0x84ac486c59612912,0x436a94d55e7d549a,0xabe7fbe8ad16a933,0xe08208223265d105,0x524d259c1541263d,0x1119a0911e43390b,0xe6824c380c460325,0xfc977065ca7ca4f9,0x5f3fdf794592de7b]:=by decide +kernel
theorem a33:Q 264 [0x2492490b25299480,0x694403162b0d40d2,0xb386a80ab1481356,0x72956d252796ca7,0x1b5196d265bf4b68,0xb159ecb656f80010,0x4ad7008040200110,0x402010080864010,0xa225380502686c0,0x30155088934a66a8,0xcde4de4e7e9a8b55,0xc60820959e09a563,0xa20aa4820931e888,0xcd048c73412afd12,0xadc10188d529fca4,0x7079ca7ca8f9e7df,0x7945943ee3492492,0x1643532900d28807,0x22b0d40d2b386a91,0x58a04d52d94e36a3,0x2da4cb7832da2c56,0x7b2d955e92489455,0x3a35153f3588a974,0x897f40a11a35125f,0x27645fc4547ab502,0x53f950e3b12dd409,0xa29fc76131dda3b0,0x98ec7f7813541df2,0x9f2a3e527efbefbc,0xd4c9ff27dc924924,0xd29dd585524a6f24,0x925dcd299d5239c8,0xb7549297ca57293c,0x9291c2625792ac0c,0x9291c263fb83ae53,0xbda8ef77bd5eaef6,0x8b27bc9e75555558,0x4a3f1584c567b55c,0x62be5528dd55496f,0x849271591be4578a,0xcf6aae8e517ae8e2,0xbe4a27e55685e562,0x4faa2b3daae3287d,0xc62b285ca0f281d5,0xe6563f78acf64ff9,0x3ee4f793ce4ef93a,0xe4e7938eaf32b5c1,0xc9bf5c1c00000002,0x30b00000c01185b4,0x88001190410653,0xa19a5f749ece6cba,0x5274e0e95e7c268b]:=by decide +kernel
theorem a34:Q 272 [0x2011,0x6824dc22018a8040,0x2080004445500080,0x8640140840141224,0xd5c1cd081cd6e7cd,0x49fbe9a8b54f6000,0x1944088011801100,0xa02340d48840d412,0x35520146a0492cfc,0x65339a8c069301e,0xc0659b80d1709ec,0x20937168045a198,0xa82a9c01680ca22d,0x10b2f40132e02046,0xba0577a7420563a0,0x9153f4fb483ffca8,0xe949d3ed35328fcf,0x722b1592165e28a1,0x384ab22b20a2e22c,0x5453602aace5460b,0x1516980aa593ca3b,0x162a29b0b1f54b17,0x1594c56a315a4fdf,0x6568b159ec56587a,0x502ad40ab5154f1,0x580a492515909552,0x25291d8891415112,0x2eb1152e494dea96,0xea83eeaa8d549fb,0xe84d16ab8d249248,0x590d40a46a511301,0x36228546c3502695,0xff148ac3508cd2bd,0xe129c2a385271bf6,0x1458acf70f201008,0x402000044010082,0x4c78118118446049,0xf008041261c08c0,0x8d1a302467c04d40,0x880142224d299ab8,0x39ab839a9339fa6a,0x2d55d1c104104d2b,0xbd105524104ae711,0x88d1048cf344bf05,0x504abf0188d52a3c,0xa5f07bca7cb51f2c,0x5bfbef28b28bd747]:=by decide +kernel
theorem a35:Q 280 [0x6db64de05124d,0xdb06f03892a1f6c1,0xb06d27420bc03649,0x65325fedd6a325f3,0x5bf7945a49248249,0x244a50a46a508492,0x4b54132922420991,0x751755098539738a,0x38939ecf4775385d,0xb80c8000c1100845,0x4a00b40d686c600d,0xa1145ef8011185a0,0x102353b0c8cc82f5,0x646b086752433494,0xe9fd9cd474a4e9f6,0x9f79a9a251292494,0x90959128944a251a,0xa18892912948ec25,0x6241689448a0a84a,0xc482c5d5529aae83,0xaaa356f7abd584d1,0x6a975fb02f6d8144,0x9376c9bc0acd124b,0xd74760d8223248ff,0x6417817082f42c92,0xca64b7d9ef6a325d,0xef57abbda2e2b159,0x2490514556122ab0,0x98ac562b1590c098,0xb0aa2aa2bb1c8ac8,0x28b88aac2552f3c5,0x559e61329b055612,0xa978e2aa2b2efe13,0x28ec556176ea975e,0x2974e8973f099426,0x892c93d92e324924,0x934b975615496482,0xc93d92ba3927b25c,0x669ee12e3d52e1e1,0x5acd579d8c92499,0xf3493f548f7653d5,0x7596ffc920b09fcc,0x954965bb96de4a6c,0x263ff96ce5af96ae,0x5a7929b0992c9601,0x400008800404320,0x804020968e11023,0x468c082d1a894084,0x141224d299aa337,0x9352673f4d45aa7b]:=by decide +kernel
theorem a36:Q 288 [0x5a1,0x9000880118040202,0x1a2250212c48b45a,0xa918154ac482d04a,0xd253603299cd4603,0x4980d79f01fa0345,0xaa7b00825f780400,0x800088020100a22,0x53804004043200a0,0x4030100a1112694c,0xde4d519bc9cfd351,0x6ab8c00000886408,0x8011801100a02348,0xd48848d412b4d548,0xb4154a0490d80ca6,0x735180d2603c180d,0x79f01a2e13da255a,0x9249491640a055a8,0x11427014954a4d14,0x22baa3aa11758612,0xa10994c27ef2a309,0xa4fdf4275309971e,0xc30c300024364d,0x8c361800102061b0,0x6c022d448c30d836,0x1023448d020494c,0x960dc95c1c95c1c9,0x499cfd2da2d12894,0x924a484ac8940a25,0x28d50cc0a44a526,0x141509589058bac2,0x532482d529aace7a,0xaa3558b7f7d09a2d,0x52f3f6db605124dc,0x483ed81c497cfb60,0xd822327439d64965,0x325b5ffcb5192d8b,0x7f7de5168944a489,0x49490959028144a0,0x51aa19814894a4d0,0x9589058a4a17584a,0x64905aa5356e6aa8,0xd5e7df4268b54bc7]:=by decide +kernel
theorem a37:Q 296 [0x6,0xdb605e05124ddb06,0xf0389129f6c1b06d,0x27183eee05bac92c,0xa64bfdbad464be6b,0x7ef28b0061800004,0x86186000081030d8,0x360116a246186008,0x43208125324f64ae,0xe4ae0e4a4ce7832,0xda2e486490594586,0x8a4cd24b60b6c142,0x730a484d67348ace,0xe762cc2933420b15,0xd82bb3420b175661,0x15dd598416137d84,0xff7ca8c2693f7d09,0xa2c2660ba44a2524,0x5ffc90c58940a055,0xa8148a303e2b3031,0x558905a44a526889,0x14151122eb112a94,0xd5301d551aa93f7d,0x9a2d53da0502ad4,0xab55b1580a49252,0x425244a526889141,0x51122eb132482d5b,0x9aacffaaa35527ef,0xa1345aae34890ad4,0x9216550909148bff,0x4928a3a000020104,0x1221048a0919ec08,0x3e5ce28e24e7bad4,0xe172e00040200004,0x400202192c080402,0x97ee11023468c08,0x2d1ab129b4088014,0x1224d299aa337935,0x2673f4d45aa7b008,0x40000022008045a,0x1088c0800808604,0x8ef8080502200508,0x8934a66ae0e6b81e,0x6a4ce7e9a8b55747]:=by decide +kernel
theorem a38:Q 304 [0x1817b6d99461259,0xbb6cca30acd1d8c3,0xf0494f26965941ba,0xebaab25842e4b3df,0xac1792d27eb90ef3,0x69dc0000011008c2,0xc000000232b40023,0x232882d594ec7,0x697dd27b39b2e949,0xd383a4c3709a2d1a,0xb2591b816a0a8a49,0x452149250584a489,0x84a3c5149617dc27,0xb84c2ff582f85ce7,0xf7d85df7db6d8104,0x9276d81c497efb60,0xdab81b49c0344665,0x3199ec669375a8eb,0x7ef28b000000008c,0xa0000180232b4000,0x8088046410411219,0x34a669ecd519a93a,0x7066af3f3345a492,0x4949095902924a23,0x3425159ac912949a,0x184ac482c5054256,0x24162eb094caa535,0x7f6aa8d549ae3fe8,0x4d16ab35fb6db028,0x926edb03892fbf6c,0x1b06d273b9d64965,0x3259edd6a325a4eb,0x7ef28b92490c1651,0x41868a4c36496c16,0xa4a2253cc2928ac,0xe6915147629330a4,0xcd0984e2bb3422bb,0x3420b15dd5915dd5,0x909bec27fb69b05e,0x13f571ff427c84f9]:=by decide +kernel
theorem a39:Q 312 [0x924964b249319c,0x975926ba623ab098,0x5ea92e0649249269,0x2a980e4aa4b81924,0x8ccd255d52557592,0xbc4954964a6f1a7,0x161929b0998ee6ac,0xd129249290d84ac9,0x24943159a12aacd6,0x4894a4d095850542,0x5617584a65529aae,0x35546aa4fdf4268b,0x54c6fdb6d8104927,0x6d81c4968fb60dab,0x81b49c0344665319,0x9ec669375a8eb7ef,0x28b030c00450c000,0x2240c00011280c0,0x20820494c93d9263,0x392dcf929377de51,0x7b6db028926edb03,0x89317f6c1b06d273,0xb9d649653259eeb6,0xa325b8eec36ffdc7,0x7459249249249ae9,0x8dd6ac2a92fb6492,0x492692a966e4aa4b,0xcdb04e482c924666,0x80d55c7d575920bc,0x4954966ba1e34e2c,0x35984cc573567249,0x3182ca2c34526692,0x4160b6c1499a4545,0x1d8b30a4cc2c15d9,0x85d5915dd5909bec,0x267be5461349ccfd,0x9a2c26627818044,0x322508800008bff0,0x64004274500101,0x41075a0f74f6e98,0x8fca8dd49bbef353]:=by decide +kernel
theorem a40:Q 320 [0x8c197e11,0x8ef50230046046,0x4601004623323c6,0x230080446643a02,0x31b2023403023468,0xeccb708dca673e4e,0x6ba79cd2673f4e7e,0x995e7b0000061800,0x477a8000c3013b11,0x8030c300088cc7f4,0x8c6c801184590d,0xa7408d0ec4611794,0xce67b39b2ce69339,0xb09e73c1ae3e8b00,0x329c0230ef50,0x234ec460011,0x8023008c2305a004,0x61040468d1d9a113,0x94ce67b39b2ce693,0x39e0ce664fae3e8b,0x6064b8128a0,0x1181860251188cc,0x8f0046008c694460,0x602302312aa0472c,0xa10fc2ae733d9cd7,0x4f39f2ce7b339ecd,0x71f619c000000016,0x180200005051321,0xc00702c018020506,0x10046002898fe008,0xc0a0506becd3d9ab,0xa79bcb39a4cdd9b4,0xd867000006088040,0x3aca00019182236b,0x6801102308811805,0x1b209d0ca37515d,0x2cb3d27b39b2e949,0xd2d93d3b399d4d24,0x9254a753a8d1deb2,0x94ca492a53a9d468,0xec06a529948e68e6,0x9d47346c9dc01832,0x34caa698a538b83f,0x3154ca71e6423bb6,0x66db94e2631dd368,0xc11011000202210a,0x30c30443234b0844,0x221181e00045a,0x1041045d29bbeba7,0xb39a8dd49bbef353]:=by decide +kernel
theorem a41:Q 328 [0x61,0x808800061186c602,0x8c133bc01861801,0x1c1180231a20230c,0x8ec765b5c5ce67b3,0x9b05e73499cf939f,0xa5be524904046802,0x1009216550909,0x148209108245048c,0x29cb9cf633bf1273,0xdd5170ce70086400,0x2216804146865,0xc32008c5a1011a,0x234e8404682466f,0xd253a7d39b3bf4a4,0xe9f694599ae7b000,0x220102201102d4,0x140461109108228,0x202346804105a351,0x2e94dd51ba9339fa,0xef2ef309ed249041,0x1401000000492250,0xa2a84840a480a0a0,0x8141040a08185397,0x39ec67de24e7b2a2,0xe199e01088000004,0x42d008459218451a,0x114e84432022c840,0x144c874110230806,0x1011a0822e94ddf5,0xd67dce69377d7516,0x6639ed2492485909,0x59249214d5095924,0xa4d0c25634168068,0x550d5a4b0d48c2fb,0x84f70b2e36938706,0x1345c2cd780008c0,0x440004c0008803b0,0x1900032fc000ca70,0x192e025ea08fd1e,0xd7297674935e8ef9]:=by decide +kernel
theorem a42:Q 336 [0x4924,0x4a451a8dbf9ac46d,0xba467fa05228d466,0xfc9d996f11b5ead4,0x9b4e3345efa2426,0x3b135d415a369d1b,0x3f6acd1b2eca0c76,0x131db23b098ec3ef,0x813551b2e13f94f9,0x51f293f7df7de6a6,0x69b9a5f2491586c7,0xc864228ec53dc718,0xbcc361e433de2b0c,0xd790c331c564bcca,0xf15771766bfae8e2,0x9ccd77e62ee2ad39,0xd899f0511c5d9ade,0xe314066b39abf177,0x3b95cec3e714462b,0x3dc119aaebd38a03,0x353cd478235799dc,0xae773314462b6dc3,0x4fcd3734bc5019a4,0xe68fce5525ced707,0x345d707000006180,0x880006180d2d0061,0x860100c8d900c845,0x90da74328334bee9,0x3d9cd974a4e9e9d3,0x83c51630c011860c,0x8aa804020000046c,0x11a0e0500206,0x4ba06fa684ae69ec,0xd49d2be79bef2d63,0x8a2d081a00404700,0x200aa0a9202a42ad,0x60b059799424f94f,0x72a4c76be7cbecbe,0xcbca4920800808d0,0x4201241048a484a,0x2341222caa121228,0x24614e5ce24e2f9f,0x3d9eead63c343c00,0x20d070008808c0,0x20a0188046010230,0x88404623323d011a,0x3408d00c08d048cf,0xf091ca673499cd7c,0xf39fa73f4e6d6399,0xee7b000008040022,0x101111a1901184,0x4020acd021004221,0x1b4868d18133bd1a,0x4682469a5335466,0xa4cde4e7e9bcaa7b]:=by decide +kernel
theorem a43:Q 344 [0x10c8b4022,0xd0cc54320001102d,0x10dff401a0e02065,0xfa06efa74206eba0,0x91b7f4fb4853fca8,0xe949d3ed353363cf,0x72490dff92423b52,0x4920ee212d904420,0x8e51d8b10a6896cb,0xa8b10a6a86fb8a53,0x15462a4c5f45f677,0x5314f629bde00085,0xa832832823024945,0x12496a92085d6216,0x5811b6f0de7814bc,0x51c49cf67a3ba9c7,0x18000241bbe0d068,0x1100230230230230,0x8802300828062011,0xa01811c5408d00c3,0x31546d7851e5339a,0x8ce6c5b9cfd39fa7,0x3a99afeba3801900,0x906eb81183408801,0x180408c22046808d,0x118118041023080,0x60471546e3a01811,0xc351b4e14394ce6a,0x339f273f4e7e9cea,0x66b7b8d249248590,0xd4ca4034a201c8ac,0x35034ace1aa45652,0x81a567148135652a,0xda5665b29c6d465b,0x4996f065b458acf6,0x5b373c0005a19168,0x6408801180432046,0x114047008c5a0105,0x5212371c5a2d5486,0x53a8d970194ce6a3,0x1a4c07e80fd01d4,0xcd575e9d04920804,0x921da0108d209216,0xa168ec0ec76a04d0,0xec76a0ae14e32e24,0xe7b3d9eceea70d3f]:=by decide +kernel
theorem a44:Q 352 [0x249249001,0x4894a149148d012,0x49041329242eaa12,0x1322caa121330a72,0xe7147399ecf47753,0x8747a49248201244,0xa0ca0ca468092482,0x9949041322ea2ca,0xa121330a72e71471,0x273d9e8eea70e7f4,0x9249049248948d48,0xd4a1092496a82652,0x44a4820994894891,0x6517550909985397,0x38a38939ecf47753,0x873780c8000c0100,0x8454a00b40d686c6,0xda11474f801118,0x20108a9d8646643,0x619199d590196416,0x194437ac219d490c,0xd253a7f67351d293,0xa7da7de6a7249245,0x149248ac81392192,0x1d64140724907714,0x3a5e0e548a28747c,0x14e87528ee0aaa87,0x3fc14e7750997582,0xaaa1cdf05399d424,0x762947b4e349244a,0x397d1a8d9aca5329,0x7697684697689119,0xed436af4e8d11b6d,0x4272b9c9f0e47d59,0xb64cc0691a1e8946,0x73a35199f192f5dc,0x19c7f5b4ca2711d,0xdaa5271b9c5ead1d,0x84c761fbca4e2738,0x7d5a4a6c76131daa,0xe5270b9c1ead2416,0x3ba69000b40640b4,0x440800000100000,0x820824970741,0x53a73dd24d7abd48,0xb87b000011040880,0x4020101011a048b,0x4020a042048b4336,0x90d520146a25048d,0x194ce6a301a4c06,0x70380f060345aa7b]:=by decide +kernel
theorem a45:Q 360 [0x216a0ca0ca0,0x8c09249249049042,0xeb10b2c0999738ed,0x7c51c49cf67a3ba9,0xc71a4484ca490b2a,0x84848a4753a51474,0x402082442091,0x41233d8157cb9c51,0xc49cf75a9c397c00,0x21900088011804,0x20202348916806d,0x40848916866d21aa,0x45a0aa5624368256,0x9a03299cd4603498,0xdc2f01e0c068b54,0xf6190c8000004401,0x8b4022d0080080,0x8680469d09428229,0x43494e9f4e6a3a52,0x74fb4d4c26bd3a09,0x2400010b50647612,0x490490485d54250b,0xaa84a8539ec65c49,0xcf67a3ba9c395d12,0x914924a48b20502a,0xd40a35921a44509c,0x524a4d11aa142ba,0xa1a8d16586128d84,0xa70fb0a8c269387d,0x9d4e1393d249241,0x41225011a46a468,0x924824104c8baa8,0x484c8b2a8484cc29,0xc673e28e316f3d9e,0x8eea70e970000060,0x880402a5023000c3,0x46423002230440,0x201406da84e8651a,0x19a4a74b5fe7351d,0x2c5bd3ed3eae3f53]:=by decide +kernel
theorem a46:Q 368 [0x2501065,0xa119002945aa164,0x42a1644a4b05d596,0x7d4f7a9d8ed07b2f,0x5739f5f75f7577dc,0x186012000186,0x32b401861800500,0x8d900080590da24,0x328125324f64a8c9,0x4992c27d38399a2c,0x232800006,0x8cad0002022011,0x9000841044864d29,0x9a7b35466a4e9c19,0xabcfccd1600c3000,0x90c30c00010206,0x1b0042289180c021,0x9040929927b25707,0x260172526ee0cb68,0xb924905945868a4c,0xd2482c16d98526d5,0x9cd22a3b1d8b30a4,0xcc2bb05766845d59,0x8457756610584df6,0x135e9d71f5184d27,0x33f4268b09f4f592,0x8a2ca8082d828660,0xec21dda259dcb3b1,0x421ab3224356451a,0xb285746ac8a35650,0xa68d591db2ce3bfd,0xb25ecb1da4c77e8e,0xfd1dd4c7675fc90c,0x920a28b0d1499a48,0xcc1598284e614909,0x90e6925145985266,0x8417ac305760a6cd,0x86c595184536546,0x10d84df613fdf2a3,0x9a4d57e84d16133,0xadd2491d4e923750,0x8001005065045236,0x10265249049042e,0xb10b2c50a70eaf8a,0x38939ecf4775387b]:=by decide +kernel
theorem a47:Q 376 [0x200000b0000,0x5440118401004,0x60108011841034a6,0x69ecdc19acef9cd2,0x66b09ed345a54e4a,0x94034894ed2767a3,0x51b498e6a763ca49,0x49244a251a898757,0xa9496d275129d46a,0x36294a65124c5295,0x6cc55329c586ad25,0x372154ca6131ab4d,0x218ecee756a49295,0x49246c0a5a12490,0x412080baa8484c8b,0x2a8484cc29c71c51,0xc49cf67a3ba9c3b7,0xc924924924d7466e,0xb5615497db249249,0x34954e0725525920,0xb249199a035571f5,0x5d6482f1255259ae,0x864a6f1a7161acc9,0x4d84ced735672492,0xb28b0d1499a4905,0x82db052669151476,0x2cc29330b0576617,0x56457756426fb099,0xed71f5184d2733f4,0x268b09f4c0c02219,0x1284400004753800,0x13a28008082083,0xad07ba7b74ecfe54,0x6ea4ddf79a986400,0x64600194a00018,0x2204b40186088090,0x646c032c90d24e8c,0xb56690ade93df2cb,0xa5274fb4d2f1f980,0x30c00310000c3,0xad0008c6180483,0x23640321164369d4,0xead59a5f749ece6c,0xba5274f4e9c1e28b]:=by decide +kernel
theorem a48:Q 384 [0x4406180004c09dfe,0x6c0b134206c0018,0x46423882025f64b1,0x3e4ae9e4f2c9d99c,0xf670b26e00000004,0x400c00026030180c,0x184642b882025f,0x64b93e4ae9e4b93e,0x4ecce714bc2c9bc9,0x24828a2c16486482,0xc14d82cd24a2eb0c,0x16616616516509be,0xc27097b4d74f09c1,0xfeab84dc26ce384d,0x74f000030004400c,0x2604ef7030184,0xc0011811882025f6,0x4b13e4ae9e4f2c96,0xa9ce7b32db26e000,0x600088000002604,0xeef030806190c021,0x9025f4725e5f25d8,0xf27664b54e736c9d,0x57ddc6008000000b,0x6008118c8d00811,0x8008004601450040,0x8c202340134a66fa,0x6f26b52e73499be8,0x4cf600c30000110c,0x3018002020618220,0x1468c06088448182,0x8125324f64ae0e4,0xb52e4a4cdc196d16,0x443000002,0x6000180026030820,0x24a64b93e4b93e4a,0xe9e4a4cdc196d91f]:=by decide +kernel
theorem a49:Q 392 [0x1800220000,0x9810d818418618,0x11c1808c20812b8,0xb927b26964b7be4f,0x273f4b7c8000001e,0x8e04c000250003cb,0xc004014000192eb6,0x682c74c4fa5d3d72,0xd354eb672b26e300,0x886c2cf8184,0xd08180004c09e6e0,0x610404bec9e59,0x2c8793cb25baf376,0x70b26e0000000443,0x6318030c26840d80,0x130279f818464,0x3b882025f64ae9e4,0xf2c9627c9d99cf67,0xb26e30c00000110,0xc363cdc61861808c,0x61b02c0c26186c00,0x1846437883402324,0xa64b39e4ae9e4aee,0xe4f273f61653c000,0x230b0020acc0,0x4224d1850080410,0x4464338448c80,0x2806046808cd7d9a,0xba79bcb376673d99,0xace384d89fdb6d84,0x6797c26e13dc4df3,0xc1f08ceffd0e3c9f,0x1dee777e1188c464,0x43991e42fe01e3c7,0xc06233c5c2bf29ae,0xeeba7aeeebbbf3cf,0xbe9e1ed9fedb6c88,0x309bb6c8e8416b33,0xc1f6c8830e64179d,0xcea24b7d92d89fe5,0xb2c974b31ecde7f3]:=by decide +kernel
theorem a50:Q 400 [0x259454859,0x40000083302200aa,0x42546773b490951,0x12a284a88a222a12,0x2547529eb73d546c,0x97a4f5c1eac27ea8,0xbd4f6f0000110c84,0x4047594001108805,0x4506408c0118050,0xc20234196440f41,0x94e864105a743349,0x4e9659cd274e0e96,0x13e9459ece7b1802,0x2c0231808c,0x513d5c01180802,0x461011a009a5337,0x93793576739a4cdf,0x4f5f3d8000200000,0xb0020000014144f5,0x7004600118080118,0x4103571734f66fa6,0xb3be736a3cd613da,0x7c8000030c044300,0x6c0218608600805,0x123202324a64f24a,0xece4a4c9e4e7e96c,0xf630c00c30004436,0x3d3c61910d8d1518,0x6c1b000d80204689,0x18611911e10c808c,0x92993c93c92b8393,0xc9cfdc4f600c30c3,0x4430c30c00130,0x27a7818608806423,0xc30440309186082,0x4ae2e49ec9e495c,0x1c9a59be96f9000c,0x443605800002,0x6006000c04c30c20,0x8095c5c9727c9727,0xc95d3c9a59be96f9]:=by decide +kernel
theorem a51:Q 408 [0xfbf0008c0060000,0x3b0003e9c000020,0x6538417a82df47,0xb4cb54b5caf477cc,0x8a451000216c0080,0x691490c104d1088,0x4d3b150a08994244,0xc8210462ae2e2dcc,0x560bc5a58bcb25fe,0x8bc8a7db8c300000,0x4430c30c30d808c,0x6036036058106182,0x18043202324a64dc,0xc951934b27939faa,0xfcc0000201000230,0xb000410080415980,0x8919004021123028,0x204611449a4b181,0xdaa402806046808,0xcd5c5cd659b4b379,0x39fa6f27d79ef6db,0x6119f4ea93b06cee,0xfd8f4f13fcf07044,0x64e3e7c46453e01e,0xd88c4603c7cb80c,0x467c785ae53e597c,0xd2f9e7df4f875c9c,0x1008d28a02,0x2000080469590000,0x80469401180231a,0x508228061174a6e9,0xedd659cd26ee0dd6,0x13e568b011000001,0x880651408c00513,0xd5c0118008046411,0x230046320234114,0x6845d29bbcbaba79,0xcd26ee0dd613cf7f,0x3d800020f7702804,0x200000208142700,0x151000080329c,0x2081be9a1679a7b3,0x547ca4cd613c268b]:=by decide +kernel
theorem a52:Q 416 [0x1b6d,0xb220aa4e3e7f220e,0xc793a2088c8cfcae,0x25aa892c665319f2,0x335d9f9781fdf606,0xc438000d83630c30,0x110d8f97186c1b18,0x186c7938c363c7c,0x430c23407c61846,0x4638d31307749253,0x2792576727927939,0xfa5b71edb6b1e561,0x549c80be1188f640,0x3c1119389623401f,0x2a1325c0ca76bb5c,0xd767b5daf77bb81,0xb8c0000088042201,0x9450230110084402,0x8c600844032844,0x8c602300a1d84e5,0x44d74a6ef2eaece7,0x349bbebbecadb8f0,0x4104134944154911,0x9f1e0a2088c4678b,0xa20aa092c467ff82,0x3a4970329deef70,0x35d9ef77bd5eae06,0xdc7aaaaaac2a8ac2,0x62b81aa4b15c0d52,0x59f8e7c3aa7bf9eb,0xe2b3fdd067f796f1,0x3c3c56131590d50d,0xc0d887158ce17caa,0x1b32bc8af2d8ae06,0x5b71c0dc6d33f9d7,0xf3f7d5758ae072b,0x6e3e06dc7cacfd75,0xc3cfcf86c600000c,0x30110180c30c04c0,0x8bae00d861b18c09,0x80c20c04601908d0,0x12b8b927b25964d2,0xc9e4e7e96f918600,0x1860221b0118118,0x1b1dee30d84df010,0xc304301180500c64,0x464ae2e4f24ae9e,0x4d2c9e4e7e9f8e7b]:=by decide +kernel
theorem a53:Q 424 [0x4,0x562b098ac920a28a,0xac24556130954671,0x50487018a82438bb,0x808acc4455457039,0x810d8aa9b0fb784c,0xa7b78a2b15515a0b,0xf24228a2aa2b1551,0x5c0e664bc8f782b2,0x9f30ab8fa282bcc2,0xb29f2a32b4d1413e,0x222924edb6c882a9,0x3837b63cdd1db220,0x88c8efcae19aa88c,0xc665319aece33e79,0x781fdf4d6c438d83,0x630000004436411c,0x6186c79b8c886c61,0x80006010c3083400,0x9253279279257672,0x7937dc5c630c0000,0x110c30c30c30c00,0x301061821a00492,0x993e93c92bb39293,0x37d09b71e0100800,0x1000046160040204,0x60460020224d4010,0x8008c8060462caa,0x9ab8b9b6b3576737,0x7673dd9b6b15b8c2,0x2110000022011601,0x1844321100460235,0xd1422046100c02a2,0xa1108bab8bbb7b75,0x76739eaddd5bb7b1,0x5af4e2aa28ac5145,0x165965158aaca2b1,0x5594562aa29f5e2a,0xba9ecf2aae515aad,0x3f14509cb2ca2b5,0x5ca88a08ac8729aa,0xb318a0b25e46f8b2,0x8c3e2ab2aec50456,0xe394e6ca06e28328,0x89fa882f2b3ab22b,0x5e9f575940bc5665,0x158ac6601008c010,0x8138c2aa01008000,0x82284e03e9c004,0x797808020cbf08,0x428026fa685ce6f2,0x6aecfca4cdf4267b]:=by decide +kernel
theorem a54:Q 432 [0x1b6db22,0xaa4e175f220ec79,0xf8209383623243f0,0xf12cd449633298c,0xf919aecfca4fdf60,0x67bdb6d810492760,0x41276c082490f08c,0x907d0e01a233298c,0xd46336bff962dfdf,0x4d68b00618000088,0x6c1b180c30026050,0x47030d859f186088,0x66841630180980c,0x20d012b8b92c1b93,0xc92c1793e9be96f9,0x6180000886c9b1,0x80c3002604360618,0x2201030130c30834,0x4ae2e4b06e4f24a,0xece4fa6fa5be4018,0x60000221b06c6030,0x1111030c30c110,0xc84600080610200,0x9253257a72584f25,0x464a4cdf5a68b000,0xc00004430c060002,0x2644360600020602,0x60308200492992bd,0x393c92bb3929337d,0x69b4fe00c3003002,0x21b06c6030c00981,0x258186088440c04c,0x48c2610525717261,0x7f26d64aece4eece,0x7bb56d600c300001,0x10c086c020020044,0x4051258023182201,0x460404d0231140,0x41ab8b9abd39b7b3,0x576739eacdd5ab7b]:=by decide +kernel
theorem a55:Q 440 [0x456432,0x4920b28b0c345861,0xb10678aeb2b95562,0xb22b35c461418ae8,0x4d08788aa4392438,0x8b284c566230ae8e,0x2bb6f311866bcd55,0x705b62ee1718b4a2,0x83fc5deba8acc661,0x418ae8ad0778ceaa,0xb64c6924800020ca,0x80024904132904,0x1329128515424265,0x4cc29cb9c51c49c,0xf67a3b45c41bc000,0x211000880118042,0x2110808d0118b422,0xa90808c5b6acc228,0xd08a7408d042d019,0x4ce6cb01a4c07e80,0xfd01a2d0673d8001,0x80001100402010,0x218140100b24300,0xa04d173c03150080,0x44648b8409a10050,0x4046694cd659bc9b,0xc9cfd3516a9ec600,0x18618084a000186,0x20200c30c020332,0xb0860c8053a3204,0x85ee49ec965934b2,0x79a7d2df292251a9,0x2491248b21abb449,0xa3344a46a490a6bb,0x350d591cd129d46,0xc36131ac486d2852,0x14d861ab25c7d0aa,0x2e3eb0aa1a88aaa5,0xd8030c00004430c0,0x4440c30118c11,0xc5402001001184,0x1034a669ecd613cd,0x519cd266faaa2c00,0xc80009d816800001,0x2700fbf0008c004,0x3ddc007a3800108,0x140c204177a3dae,0x52e9e926bd5ecef9]:=by decide +kernel
theorem a56:Q 448 [0x44010811002021,0x90042210c8028202,0x334a66b8be6af9e6,0xf2737d7cd717d53d,0x8000000110042044,0x80420420080860,0x50a7401410119aeb,0x79abe79bc9abe79c,0xda373614f5589f00,0x22006000130,0x28538180c2603000,0x61309292fa392f2f,0x92ec792d5393b339,0xb64f0bb1fb6db328,0xaa4edb06c1449c0b,0xc84fe1199df80786,0x6cb2eb2332594c96,0xa3e5264be7df4d67,0xb000006180880006,0x1808230509f0008c,0x618460b020023096,0x2308a751a816d71,0x7399ece6cb39d2ce,0x7c9cfd2df28d46a2,0x51a92494161a8144,0xa23346a2b348a455,0xa9769948c8450518,0x6ba906f44ca13145,0x70d8509740921b49,0x1aec14186b36340a,0x339d4aca8e820b40,0xcb2c355423d2329a,0x8804220000011044,0x12184408c028d08c,0x4550880116400081,0x184031008d081174,0xa6efaeb3be7349bb,0xeba8b85747008340,0x880008808c028d0,0x238a811802d11a02,0x34046046008c2111,0xb094ce7bb39b3be7,0x3b59cf767345c2e3]:=by decide +kernel
theorem a57:Q 456 [0x1158a,0xc924828a2ab09155,0x84c56670b8aca6ca,0xd0af8a8aa8acd701,0x55c62aa2b439e02a,0x90e2aac828b884cf,0xf15180aaba38a6b,0x3cc062a67b92df25,0x360abb80aae314e6,0x2b437e0328ec55dc,0x5daabd38a73450d7,0x8bb9426892c02010,0x89026a19e01,0x8a804020808604ef,0xf4010088c91f0810,0x8028202334a66f26,0xaf9e6f273f4d45aa,0x7b00804000001200,0xba8678051a010082,0x200a58913dc0203,0x259c200c04200c49,0x2694cde4d5f3cde,0x637e9ab93aa8b924,0x905145868a4cd248,0x2c141350cf829334,0x828a2cd08a4cd082,0xf5860b30aecc2ca8,0x8a6ca884df6133db,0x4d9613f557e84fe6,0x13e51b81692c9691,0x1a924a484a4928a2,0x4a488d94d5141618,0xbe10c1e180bf187,0x9e1887c57ec3c804,0x200000194008040,0x201088351b302000,0x86054d082c0210c0,0x8a08401165429308,0x2cd299b7335466d2,0xd57e9bf309a2d249,0x248a265161a81492,0x86a24d88d86a04d5,0x9a354550311b0d40,0xc853b13b1d4ccaaa,0x4617dc2cb86978fb,0xf32b3dc3c820820,0xa26a209a4820a269,0xa0a18e6927a789ce,0x78380c9af04d0436,0xa92c135d42fe174d,0x350b70bfca7cb2f9,0xa5fbea15eb93f28b]:=by decide +kernel
theorem a58:Q 464 [0x36db6041,0x24ddb6071285bed8,0x1049c88fb20bcee7,0x512594c97fb75a8c,0x97c98fde51601048,0x6010000008802c90,0xc0201450b7008002,0x1813cdd004021022,0x5081134a66f26c,0x22e6f2efa6a2d571,0xa25128944a492524,0x2564492334482e34,0xa052ed029769771,0x5981849a89559ad1,0x229213f9a2612aa2,0x2eb121b4492949a1,0x653e128bad6449a1,0xe4cfa1576a12aa21,0xeb0bac3982883ac2,0x92080880080021fe,0x800004011011a2,0x3cbc00683801,0x7a830f5ca5f3d72b,0xd55387b008243008,0x44016486010,0xa285b8040208010,0xc09e4e8020111931,0xe102200508046694,0xcde4d5f3cde4e7e9,0xa8b55c6010080000,0x440104860100b24,0x300a04d431c03015,0x4020104000604f3f,0x88c98708110028,0x402334a66f26af9e,0x6f273f4d45aaba38,0x402000400044010,0x486010088cd60140,0x9a1b00c04d008041,0x21813c7d004022,0x343dc00421112694,0xcde4d5f3cde4e7e9,0xa8b55c6110880000,0x44046c9ac228175,0xbf08c5408c08c46,0x2023119e2f008c0,0x8c46877840848901,0x5299cef6735f3ce7,0x7b39eace68b557a7]:=by decide +kernel
theorem a59:Q 472 [0x5a190008808c46,0x202380460461021,0x22408c22a9023446,0x6a94480a94ce6a33,0x9dece77b39eace77,0xb557a79248ac5641,0x45155848aac262aa,0xc828a5b15180aaba,0x38a68af980c564a6,0xc15770155c629cc5,0x6897c06432114562,0xe22b358a88ad0701,0x5596f14d15f30154,0x672b25e2aee2ed55,0xe9c539a2893c5dca,0xb83a2b838000030c,0x44061b008618003,0x430040289190119,0x25325464f24a4c9e,0x4e7ee27bdb6d9105,0x52760dec85382093,0x83785d7c8822326d,0xf00f0ccd44663329,0x8cd4633e7949fbe9,0xacf6000000080469,0x45000000234ac800,0x402320046008c6,0x414a8a36535d29ba,0x7b75967349bb8377,0xa72b458040008000,0x423450010000121,0xfe02201945606002,0x7a384510d841074,0x31f74f6ea4c06be7,0xbbebbef2d638c061,0x8000084a18600002,0x20618618220190a,0x240012346349a709,0x204862e49ec9e496,0x5934b15fb0fce492,0x4145141868a4c264,0x90582928a16f30a4,0xa2439a41451499a1,0x1499a1167f5860ae,0xcc2bb30aeca88a6c,0xa884df613fdb4d82,0xf09faabf427c84f9]:=by decide +kernel
theorem a60:Q 480 [0x4004860944924a4,0x8a3ee1ee228f182f,0x8e73cf7df6720000,0xc30090c00186010,0x200d804061000402,0x8919024a64fec951,0x92c5b92cab9cfd2d,0xa2c0006180012180,0xd83630c00408186c,0x1b036010186c1b00,0x8051230c26081253,0x27f64a8c9655c949,0x9cfd2da2d1289492,0x44a2529212b20502,0x976814482b344823,0x34bb4bb8acc0c24d,0x4492949a12abad64,0x4a1576a12aa27eb2,0x351b1599519c2557,0x5ac486c564be1cc1,0x44dd614904000004,0x440800004000000,0x800500bd419ba51,0xa49ae57ab987b000,0x80400220010400,0x3004204400811845,0x1a3021b868050804,0x6694cd519ac5b9ac,0xab9cfd3516aae8e0,0x40040200110008,0x2021900402002022,0x468d18119a34028,0x4449a5335466dacd,0xb59cf766dad57180,0x100800011004020,0x90c0041010d01008,0x40208cc08c22111,0x810d804204404028,0x4449a5335466b2ae,0x6a4ce7e9a8b5596f]:=by decide +kernel
theorem a61:Q 488 [0xaaaaab0c22b158ac,0xd6a8cc566b5466aa,0xb0c22b15c0c566b5,0x4666b6d5c566b6dd,0xed519a4ae927ab2b,0x1a1d5159ad5491cd,0x691f8ad23741a45e,0xa8ce573309a30e83,0x489d570b41bc5e28,0xa28a2a228ae5d650,0x98b0ca1316194562,0xc213487c51454451,0x5cbacae5a458426b,0xa3cb880d21716194,0x562c229a9e2a23b9,0x98b280c57184dc72,0x96dd483c5865349c,0x55476231dcce5a59,0x418b884d7a717145,0x663b99da8b38ee56,0x3b998b8e2db75d01,0xd34acdd31d2e84e1,0xc586ea0d869039cc,0xe74acdd41df174fd,0x7c6147ff131bad0b,0x80cd47018fae5b19,0xfdd2da3ee8f796cd,0x1f01e6f179d2c3c5,0x78b6d1875e9f161,0xd2dbc5b6db451451,0x6596506890d941a2,0x4374568f3a28b2ca,0xe1eca0d121a0d747,0x650723477d121ba2,0xb118cee8b28345c6,0x8371b28eba6d1cf4,0x4868e3939e8d2c34,0xda2be039984cd6bd,0x3af4e4321acd0683,0x41a0c866331a37e8,0x93a1ae8340bcfcf4,0x190d1b731a35e3af,0x8cdeb87a0d1a7467,0xd197271d18f79b0d,0x187bdaf4e8a28a2c,0xb2ca0d121b283448,0x6e8ae168a2cb2ca0,0xd121a0d8876506db,0x45fd121ba2b819a2,0xe4dfa2ca0d175a0d,0xa6f651774da2de89,0xe5632fa2ca0ed61,0xa0d8f7b51674da2b,0xe8ace5733559ae17,0xe3489c9128948944,0x92334914f9114784,0x929248944a515509,0x55124a51425644a8,0xa12b2351b1544c25,0x519ac482e2803585,0x455d020000020040,0x4000104d07a3da4,0x53d28d24d72bde79]:=by decide +kernel
theorem a62:Q 496 [0xcb36db6b36b,0x6d941dadb65074db,0xb35dca2766d1abd,0x9b5b6cb8db6e3a53,0x791a5ceca0d56cd,0xa23b5b6235e9db6b,0xd380d21791a3beca,0xe1eab11d2c36da2f,0xf4aae162b359ad74,0x7922aa9ae2b158ac,0x828a2ab0915584c5,0x62b158ac828a5b15,0x180aacb78a6b3cc0,0x62a99fa66f159559,0x58ccf1515515a65f,0x1535bca1f8aca6ca,0xc6a78a8aa8acd62a,0xa2b49fe02a92e59d,0x8aac49bd5491c547,0xdd1469e132b4d175,0xaaaab0356184562b,0x159ad5198acd6a8c,0xd556184562b818ac,0xd6a8ccd6cb78acd6,0xdbb5aa334c9d31f5,0x65698baa2b49fd06,0x987cae662b35e293,0x39ad23f09a3de834,0x67d525aae1683813,0xc514544564516596,0x5158aaca2b155945,0x62aa28ac5158a2cb,0x2b4e5158aa8ad747,0x94574a60e2ab28ac,0x5545159ace5078a2,0x3d61118d2e2b3280,0xd9418aa8adc62aa8,0x90f59dca0314062b,0x5e9e52db28eb8a03,0x94d27649cf155d65,0x6ca2efacad9197c5,0x54555571aaa80c87,0x4a0c07480e915aa5,0xb61d28339a25e734,0x37ce74c6ce67f38a,0xd54bfe37c9cda170,0x1942e6af940e031f,0x7cb634f8ece34780,0xd70f2da0d571a4fe,0xe32d80cb60348dcb,0x668fa5ee4e380db6,0x5b5c1d2ef5c1c064,0x357971a28a28b2cb,0x2834486ca0d121ba,0xca28b2cae1eca0d1,0x21a0d7476507234b,0x9d121aac562311b2,0x83457a741af4eea4,0x1e9b473d121a5be9,0x6b88e961a6d16f01,0xa59ec8acd6e37190,0xc86b34b1d0683419,0xcc68359a0fe8340,0xdcfdf4190d2bf4ad,0xd2af115c42741a4b,0xe917a54e94fa52e9,0x47a50eb87a4ff6b7,0x1c924564321908ba,0x8b8c745c63b24564,0x321908bacac5c633,0x8b6ae2e223e63312,0x778ac355e2a3b99c,0x1447126fc5267140,0x68a4bf1d1dcac773,0x317109b0c772b1dc,0xcc5c456db17109a3,0xf2d85b63b99dac3]:=by decide +kernel
theorem a63:Q 504 [0x1144925,0x9459455244623651,0x6512588d39744063,0x7ba2a92336593594,0xcd6a3bddef57ab85,0xa2cd6dab8000b432,0x2d0c81100230230c,0x811845011c023168,0x2a909271e2d16aa4,0x32a946cb80ca6735,0x180d2603d580f560,0x3a9a4aebd3924dac,0xdacdacaa488c4687,0x788c4603119ffea8,0x8d397a46efb69253,0x87a6da4a572f5c35,0xf29ded477b49eaf5,0x77b45a49e7b49124,0x8cd5a8944a524591,0x28468944a5253112,0x89365cbd7488a484,0xc6c748a2538f4e1d,0x12282131b9d13095,0x451daa535546aded,0x5bdeaf56d345aa92,0x3924924b24d35555,0x5243649269aaaa4b,0x54919a6fe5239213,0x4ddc909aacd65335,0xa8db5f6d7db076c1,0xe168b35a47f1590c,0x4dbe2baaae5558b0,0x8acd71185062c213,0x4d9e22a90e492438,0x8a1394584267b868,0xb0c3614d1e490594,0x262b3118574715db,0x7988c363e6aab82d,0xb1c70b8c5a514b1e,0x1baea2b31985062b,0xa2b31c67555b2632,0x46643f1924324669,0xafa6ae490dd19b6d,0x34f24862b19c2fc6,0xa8ccd64923324964,0x9a6a68eaaa6b5466,0x48cc924d3555496a,0x9233361ca3724263,0x5f92a923309aad57,0x466aaaaab0c22b15,0x8acd6a8cc566b546,0x6aab0c22b15c0c56,0x6b6df26bf945eaca,0xc6b754566b5596f3,0x5b2de2b4bfd0695f,0xaa3395ccc566bc5b,0x5735b6ae1347fd06,0x8dbaa4b55c2d07cb]:=by decide +kernel
theorem a64:Q 512 [0x823300804,0x4401008002190,0x4028a7de010088c,0x21088934a66a8cd,0xb59b6b39eecd45aa,0xe300220008804220,0x1945000468051a01,0x453e741108800a28,0x60468060472ea13,0x75f6eb05eeeece7b,0xb76d6edae56e3041,0x53df04d15a20aa4,0x820a2233414f5d3c,0xf4f1cd053bf11a76,0xe080c46aaad3770d,0x9ca76b51daed7bbd,0xddad1698bb8dd740,0x74d2ed2e8ad5c4c6,0xea0ce673a5dc5d81,0xe2a9af131e6d72f7,0x48603373c065b1bf,0xdd2daa6b2da75f9b,0x4e9dd21e34e38b6d,0x878b0d06913e2c34,0x1d0c56c36d800064,0x2219088110019088,0x6422022046010230,0x8a01889d0c8653a1,0x98cbb494e9519cd8,0xb7a7da7da6a78b6a,0xe00019088b432044,0x8c02110230ca02,0x380462d16a2a9090,0x8c5b6acc5aca0d52,0x1954a3a7d522d548,0xb4065339b2c06930,0x1fa03f4075349dcf,0x693a124120824024,0x3b491d3e00295a82,0x2b5558484610291b,0x8e91235c94140a3b,0x5214e28e73399ecf,0x677538937a4a9489,0x46a351b258914902,0x8468d46c942713a8,0xda740a4e7d13aaad,0x6a13d447a84f555c,0x755c4a78a8ed76bc,0x7778eee6753c5267]:=by decide +kernel
theorem a65:Q 520 [0x4,0x110000006401,0x800a2330010014,0x421112694cd659ae,0x336d673f4d71aae3,0x41041451341b19a,0x92d9505c1453df0,0x4d75105525d655a4,0x970351daed70329e,0xef77eb45c0dc6010,0x6850bc020560570d,0x54660d003a05a888,0x4485000210a06850,0x7c0158422361ddc2,0x1bfc2a3b5dae1dda,0xaea70b8c00080080,0x4002200820219004,0x20020220468d181,0x19a340284449a533,0x5466dacdb59cf766,0xdad5718041198040,0x80008802233580,0x4028a84e01008202,0x181403d004022350,0x1c00421112694cdb,0x59abe79b6b39eecd,0x45aae3041049609a,0x6a20aa482088c468,0x824b11a7fe0a29df,0x820311aae8ccd653,0x35a8ed76bddeee16,0x8b35b2de00640242,0x83e0d06811002300,0x81184408d011a023,0x88c08c201811c5,0x5273e8060471546d,0x386ee5339a8ce76b,0x39eece7bb39d4d32,0x77182082a0b826a8,0x1e882a92082a03a2,0x23341401cd053ff4,0x53b7040623553f72,0x91c36f29dad476bb,0x5eef776b45a63ee3]:=by decide +kernel
theorem a66:Q 528 [0x2,0x820a289a086cd04,0x66082b3651441549,0xb4ad704d1c3c1541,0x25bacd2e8ccc6a33,0x194f949fbe98d166,0xb3d80028de002028,0xce00200808011000,0x200000032001580,0xdd70160125ea0e1,0xd28d72b95eaa9c71,0x8001008000110008,0x2021900402010486,0x1108a34604368d00,0x804204400a091269,0x4cd519bc9a9339fa,0x6f2a9ec000823300,0x8040200110040201,0x80060088d45700,0x80511b5c02011195,0x7e01409a38380602,0x6a1112694cd519bc,0x9bc9cfd3516ab2de,0x41517c0201008,0x44010080402021,0x9004028a86e01008,0x8ca8700a04d0d806,0x26a1112694cd519,0xbc9bc9cfd3516ab8,0xc0005a190c844088,0x1180408c2211404,0x6808c5a01b45a01b,0x486a90808d522d54,0xab53a194ea3a7c06,0x5339b2c069301fa0,0x3f407534cfcf6082,0x836b2882a920828,0x7ba223341407cd05,0x457b5660accd2583,0x482a27d36d26cf97,0xaf6329f2a3b1a4fd,0xf6c68b4cdcf60004,0x1511c02010080044,0x100804020218150,0xfd004022350dc020,0x111956e01409a1b8,0x9a84449a5335466,0xf26f273f4d45aae3]:=by decide +kernel
theorem a67:Q 536 [0x80400220,0x10402010486021a,0x402102100408c2,0x28d1810daa402820,0x2334a66a8cd499ac,0xab9cfd3516a9ec22,0x110a43804321188a,0xa430884400114432,0x24280000041bbe10,0xac406a1022efae87,0x1eea8f962dddf5da,0x9c2ba38000040200,0x110041000c010811,0x204611468c086e,0x2a01420119a53354,0x66b16e6b54e73f4d,0x45aaba3804121804,0x2200b243008,0x5151fc020104003,0x279380446573840,0x8801420119a53379,0x357cf37939fa6a2d,0x55d1c02110000008,0x808c021108801164,0x408c2018804684,0x8ba5377d759df39,0xb16eefaea2e15d1d,0x1459659459455244,0x62365175125aa88c,0xed293d1a46574692,0x466eb34b2836194c,0xd6a3bda4d87ab61a,0x2cd67b55501d203a,0x40748ad52db0e941,0x9cce673a63673818,0xad535c6cc6db5cbe,0x92180cadf0196c64,0xf0196d5719acb699,0x7a0d30f2d80cb603,0x3596d868351dc06d,0xb2dc2d0743159acd,0x6010080010080864,0x100daa2f804028a,0x88e0100804002200,0xb256780502686c03,0x135088935466f26,0x94cde69f4d45aae3]:=by decide +kernel
theorem a68:Q 544 [0x124314cf9acaa,0xb16432482ca13164,0x22c861bff3555c16,0x422c875d45908a6c,0x8426d0784d47ca4c,0x27eccea6133d84d4,0xaf0002090c020104,0x200110040201008,0x8640100dab30080,0x511cdc0315008044,0x659380502686c031,0xd00a0912694cd519,0xbc9bc9cfd3516a9e,0xc10415982ca2882a,0x920828a26821b341,0x1988d4c705152fc1,0x54119bacbae8ccc6,0x5331a8de17785de1,0xf787cc68b359ed14,0x5965945945524462,0x365175125aa88ced,0x52dd1a473f469246,0x6cb2ab2836194cd6,0xa373bdcef61b6cec,0x3459acf6aaa6b560,0x6ac30a95e2b15c2c,0x56a8ccd62b35c2d5,0x56184562b818ad53,0x58acc6dbe55219bd,0xe587ab2b1cbd515a,0xa6b15a94e83527d5,0x21cae662bc4d6136,0x1a0d72f55b6ab85a,0xe262b359ad55555,0x6184570b158acd70,0xb555199ad5561845,0x62b818ad5358acc6,0xa90cde72c1d5958e,0x4ea8ad5358ad86a8,0xce573315e26b09b0,0xd56daae170a0c566,0xb358001008040200,0x1100402010080864,0x100dab300a04d1c,0x7c0315008044657f,0x80502692c030d00a,0x912694cd659bc9b,0xc9cfd3516a9ec104,0x1059451055241051,0x44d04366824311a9,0x2e09aa4782a82337,0x5975d1998ca66351,0xf293f7d31a2cd67b]:=by decide +kernel
theorem a69:Q 552 [0x2,0x432192480c545945,0x861a2ab0d8552f8e,0xc8600e2ae034ace3,0x30af4e284e575d16,0x1c4557131c36141c,0x9018a8b284c58695,0x49e1a2ab0d8713c0,0x75a60b89a4b868a7,0xbc275b7555c7410,0x5eb8b3a84f5559a6,0x9a6baeba0b346708,0xae1199a4331aa3e6,0x9aebae82cd19a0e2,0x70b0dd8466682d06,0x7339ba0b3508f85a,0x708ccd21d270fd29,0xbc4e789c1f4a6e13,0x5aae17092d568304,0x86090c1041051451,0x21821b355545c121,0x824305660b8d141a,0x24321a243419a636,0x57a704145159a243,0x4daa1e086cd56df9,0x828acc17130436a8,0x396ae0ba6305d2ab,0xd86c361b0582c86,0x43198cd4ff0d86c1,0x60b21a44e43198ce,0x2689ba20e43413c6,0x6a7b8f2eb353bcb4,0xf4d9ae1601008001,0x1100402016486,0x1409aa738062a01,0x8010c802011196,0x8e1021005040934a,0x66f26b2cde4e7e9a,0x8b54f60000804020,0x444550008040202,0x190040210210045a,0x11468055201410b4,0xd0e7cd519a933595,0x701fa6a2d53dbaed,0x2ed2e98cc74ba2b5,0x7161ae7e7339d2ee,0x2ec0f174d7898dd2,0x180ce0774b63a7ba,0x5b54d65b537dd21e,0x34e34b0f161a0f16,0x1d283159ae96d800,0x2201088b401188a6,0x7a010ff008440410,0x2741487168455348,0xe8e10519c5b6acc2,0x2a908aa429ae8216,0x80c397e596034980,0xfd01fa03a9a6de7b]:=by decide +kernel
theorem a70:Q 560 [0x449,0x23344a2512924949,0x959128944aacd68,0x9149098ede8984aa,0xabfa050289251aa1,0x8acc0c24d4929342,0x5125ac8942b28984,0xb233585963a082d6,0x14905128d46a3524,0x9292128144a35628,0x914271586c30b46a,0x455aa146bb219918,0x6ba9252686a3caca,0x142b2a3a082d6165,0x861ac8cd222928aa,0xaaaac308ac562b35,0xaa33159ad519aaac,0x308ac570315a0d52,0x19ad7471598db7ca,0xa43391cb8756563c,0xfaa2b35aae335b8c,0x56997a0d30f54672,0xb998adb78b6cd6bd,0x384d8683489d56da,0xae1683a1a2834506,0x8a2cb2ca2ca0d121,0xbac9ad15c3d171b2,0xdb457a765b6890d0,0x6ca0db6eb0d1419c,0x7e5bfa2cfcd17557,0x74daade890c568b3,0x6d2a93a6d50f4566,0x2bb5d31a0dd159ae,0x2b15920311905145,0x56122ab098ac5602,0x321c65571c01ca4,0x5158aed22aa5b155,0x2d98e12ab8e2b159,0x517115575577848,0xaac262a71b96ef2d,0x969b7e71184821b9,0x4762e28ace1229c2,0xe896af0997146509,0xa24b84924924921b,0x24366baac2a8cc90,0xd924921b24664b89,0x9aeaa997baa8cc90,0x592c944fc9443cd7,0x555c7d575920ba49,0x671796de4a6f1191,0xc959e34e2707accb,0x4f2537892c94d824,0x304860820828a289,0xc10d9a882430486,0xacc15e9d141a243,0x21a243419a6365c6,0x828a2b344869b55,0xbc10d8ad5b6d3496,0xb89821b559d55fb,0x5d3182e9f9a21b0d,0x86c360b0590c8633,0xd86c360b0590d30,0xf218cc67130582c8,0x682baaaeaa788be9,0xb551d53f4daa6eb3]:=by decide +kernel
theorem a71:Q 568 [0x123,0x32466492492c934d,0x5555466486c91992,0x3324964b8cd319ab,0x23aa6b5416335466,0x6b24934d55525aa3,0x341dac90dac7eb1b,0x921358bc9555ff21,0xc4c26ab855cf21ab,0x4e482c564b21c562,0xb24062320a28aac2,0x455613158ac04064,0x38caab0fc01ca457,0x691552d98e12af31,0x58ac828b88aac255,0x258aac262a743977,0xf2d94db477f888aa,0xa24384aaaffca3b1,0x5594aa4b14e6744b,0x9f84ca1344970984,0x929b0486090c1041,0x5145121821b3510,0x486090c15982b13a,0x243219a636561f04,0x145159a243043643,0x898ad5b6d44860a6,0xc8713585d60fb695,0x81d15466affc4d3a,0x9d49244a351a8d92,0xc75229d4ca11a55a,0x26925a35941a3696,0xda35941cc654598e,0xd292251a8d46c951,0x8edbca452bee8947,0x3fa275b54a414da4,0x7509eaab8ec263d4,0x27aaae3b0ab2e993,0x487abac923324664,0x9249269aaaaa8cc9,0xd92332466492c95,0x7bcd319a8354d6a9,0xd06a8cd8649269a,0xaaa4b546683bd921,0xb579d5df2426e6f9,0x2a92c87132436135,0x5c2acb90e262b319,0xe432192480c5459,0x45861a2ab0d855d7,0x8ec8600e2ae034ac,0xe330ab6f2bae8aae,0x26386c2839203151,0x65098b0c361318aa,0xc361cef01d7182c3,0xe70ab9e29ccf09d,0x6dd5562c2890e3b0,0xab2fa84f555c75d4,0x1824304860820828,0xa2890c10d9aaab8e,0x90c12182b3055bf,0x44864334c6cab6e0,0x828a2b34486086c8,0x713355b477705121,0x82ad790d5a7567cb,0x9f06955c233565e2,0x68d2466913506894,0x6a563d1328ac515c,0x361561d02486d1a6,0x9ed1a9248d76422c,0x3502690d229156a1,0x5a652321141461ae,0xa49414186b26340a,0x397d4aca8e820b40,0xcb2c35519a465351]:=by decide +kernel
theorem a72:Q 576 [0x124924100922506,0x50b523404924104c,0xa4104c8ba8b2a848,0x4cc29c741e28e24e,0x6ae6ac77538af3a2,0x5129249490959128,0x46ad44ab54311652,0x252904709589058a,0xa84ac482c5d6129,0x92416a94d5741d55,0x1aa93d5eac268b55,0x5df451b596516515,0x491188d945d4496a,0xa233b4a4f4691e9d,0x1a4919b2cb0ca66b,0x51deef6c3d5b0d16,0x6b5e9f6db605124d,0xdb605124a4f4760d,0x8369223773ac92ca,0x64b3dd6d464b49b0,0xf577b45c55535c56,0x4924145155848aac,0x262b158ae26b8aca,0xacac6678a8aa8ad6,0x5f924145c454602a,0xb2de29acf3018ac9,0x4d8a8aac055718aa,0xdab0fc065d45562a,0xd557bc555a2adfc2,0x6509a24b8ac56492,0x4145161868b0c362,0xb218d38acb2b1551,0x6109b0e490514262,0xc31185b571616798,0x8c09c942705b6630,0xac8e2d28ac4f0d97,0x5098b0c661418b0d,0xaadbc66509b24b24,0x6648cc924924d355,0x55519921b2466490,0xc92592cb79a6335b,0x5754d6a86c86a8cc,0xc649269aaaa1b546,0x683a19d2e5e79213,0x653c954964389921,0xb09aae13190e2648,0x2c563321a2512922,0x4919a2512894a484,0xac8140a24919a241,0x71a24925a24171a3,0x56315981849a8944,0xa2512949a128bad6,0x44acaeb27a245242,0x63b7a2612a92d127,0x47978e8914909acd,0x1309555ff589058a,0x3b873055af585241]:=by decide +kernel
theorem a73:Q 584 [0x8944a489,0x49490959028144a0,0x51aa19814894a4d0,0x9589058a4a17584a,0x64905aa5355e2755,0x46adaf77bb09a2d5,0x58dd128949129292,0x12b205028940a354,0x3302925268567784,0xac482d1285961299,0x2416a94d5789d551,0xab6b55eec268b556,0x2f041049609a6a20,0xaa4820a223341259,0xa08cc46a278288d9,0xe080c46aba333594,0xcd6a3b5daf77bb85,0xa2cd6e3db6c9bc0a,0x249bb60de0712a27,0xed8360da4e841780,0x6c92ca64b719dd6a,0x325daeb7bbb5a2e4,0x926305145061a293,0x9922b05829288d9,0xf30a4a2339a41451,0x499852668566fd61,0x9302280e56453656,0x426fb09b8ced360b,0xc27bb55eec276b09,0xdaf6db26f028926e,0xd83781c48d9fb605,0x1272ccec82f00d92,0x594c96e33bad464b,0xb5d6f776b45a4924,0x8201216a46a16a0c,0x8092482099490413,0x29129122caa12132,0x2eaa121330a72e71,0x471273d9e8eea715,0xf744923356a49252,0x459129144ba33488,0xa484c6c748a49480,0xc44a250a0a261289,0x16554a6aded551ab,0x7b55eac268b555ef]:=by decide +kernel
theorem a74:Q 592 [0x618,0x486000c30081036,0x1018400100a2464,0x92992d7f92a3258,0xb725aa739fa5b458,0x412180400000220,0x80402c90c020144,0x62f0080021900402,0x1020180805088934,0xa66f26a8cde4e7e9,0xa8b55c6924920000,0x85a93283291a0249,0x2082652492242099,0x1755090991655090,0x998539738a38939e,0xcf477538b2ba2512,0x9249490959028156,0xa055aa19814894a4,0xd0958905a2512282,0xa12b120b17584a64,0x905aa5356e6aa8d5,0x49fbe84d16aac9e0,0x41218040201000,0x8802010080404320,0x806d598040288c5,0xe010088ca8700a04,0xd0d806026a111269,0x4cd519bc9bc9cfd3,0x516ab8c0208cc020,0x40004401008044,0x6330080511b3c020,0x86401008008050,0x88934a66dacd519b,0x6b39eecd45aae344,0xab524ea4a48b2050,0x2b1408a1380a4949,0xa2354285850b2c30,0x946c25387770a8c2,0x76b877613a9c2b23,0xa4924900104894a1,0x48d48d0124904132,0x9217550909916550,0x90998538f13c51cb,0x5cddcdd8eea7163f]:=by decide +kernel
theorem a75:Q 600 [0x82082,0xca2882a920828a26,0x821b3411988cbef0,0x4d2582a823375901,0xba333194cc6a3e52,0x7efa63459acf6010,0x4660100000088020,0x100a2b438040010c,0x8020108100c04028,0x4449a5337935466f,0x273f4d45aae30082,0xb478040000022008,0x402235a1c020008,0x60567f4010084080,0x6020142224d299bc,0x9aa337939fa6a2d5,0x7180006422001100,0x2300804043402316,0x8455212118b6d598,0x45520154ac50b50b,0x4065339b2c069301,0xfa03f40753699ec0,0x1860120001860,0x10200d861b06c040,0x608004028919024a,0x649ec95192932595,0x739fa5b458041198,0x400000220080402,0x23198040288dae01,0x300420403010,0xa1112694cde4d51,0x9add79cfd3516ab2,0xde11088000004411,0x81180432010000,0x30118403111a8231,0x108ba5377d754673,0x62dddf5da9c2dab8,0x20820b28a20aa482,0xb28a2086c465f38,0x268f5e0aa08cdd65,0x56466632998d47cb,0x16fefa63459ad747]:=by decide +kernel
theorem a76:Q 608 [0x61804800,0x6180408030c3008,0xc10008051232049,0x4c93d92a325264b2,0xaf4e0cb68b006180,0x886c1b180c001,0x1030c1100c84603,0x444240c20409299,0x2bd392b8392d4b92,0x9337d2da2c02090c,0x200041000110040,0x20164860100a239b,0x8062a01000432008,0x42040300282449a,0x5337935466f273f4,0xd45aa7b55535ab03,0x56185697158ae162,0xb54666b159ae16aa,0xb0c22b158cc56a9a,0xc56635486757980e,0xacac78f5456a9ac5,0x6b53aa4395ccc578,0x9ac26c355b6ab85a,0xe270a0c566b35c2,0x834969f492514a40,0x1015a16a0230004,0x9041329095d41329,0x12851542426504cc,0xe9e5ce28e24e7b3,0xd1dd4e2b1e91a969,0xf528a2b88d49248a,0x908a0c8502925050,0x62351d4ea575446c,0xb2c46c2d07c2b4bc,0x2a3e5270faaba9c2,0x7b00804000002200,0x80402c90c0281347,0x1f00c54020100219,0x402232fdc20403,0x282449a5337935,0x966f273f4d45aa7b,0x80402231980402,0x8ad1e01000000880,0x10c8020108100c0,0x40284449bc9a5335,0x466f203f4d45aae3]:=by decide +kernel
theorem a77:Q 616 [0x46e05acb2c,0xb2d1180a35249490,0x92524b28a0292922,0x36535446c161e610,0xf3e1fde2c17c3e8a,0xfd87900618618002,0x21b06c6186000981,0x17dc0c3044033420,0xb186182201989186,0x10404ae2e4b06e4f,0x24ae0e4fa6fa5be6,0x4924145161868b0c,0x364322b0582c288d,0xbf30b0a22bbcd24a,0x28b0cdac30586674,0x58668566f1619511,0x6195109bec26c87b,0x4f9613623d57b309,0xb38e13e76db64418,0x4dcb5fed91d08b0e,0x2bb8a6fb64418511,0xfc23309f43a1443c,0x77db39ec87f2f97b,0x3623f67b3671d937,0x46e05acb2cb2d118,0xa35249490d25244,0xa8a0292922365354,0x46c161e610efe1fd,0xe2c17c3e8afd8790,0x61861800221b26c,0x618618013022fb81,0x8608804618220198,0x91841a0257172583,0x72792570727d37d2,0xdf3b6db220c26e5a,0xdf605e47422c38db,0xe29bed91044660fe,0x872ccf0a21dbbed9,0xcf643f97cbd9b11f,0xb3d9f2c33a492490,0xb212b24a9490a035,0x95924a48612b3a0,0xb4ea88070d59d05c,0xa89b8bef1fdc6d97,0x8f38e0c268bc56af]:=by decide +kernel
theorem a78:Q 624 [0x24924145161a293,0x34920b0504d1c7e0,0xa4cd20a28b30a4cd,0x82f5860b3022bb3,0x421b16514d95109b,0xec267b69b2c274b5,0x5fa13f984f958d0d,0xa251a924a4869291,0xb836b2cb2cb44603,0xd8416894912a280,0xa4a48a53545a0b08,0x7af0f30fef160be1,0xf457ec3cc924828a,0x2930d14986c91582,0xc1494568f9852512,0x1cd20a28a4cc2933,0x42b6feb0c15d9811,0x5d9a10d8aeca88a6,0xca884df613fdb4d8,0x2f09faabf427c84f,0x9924905145061a29,0x309925b0582928ad,0xf30a4a2439a4145,0x149985266856d7d6,0x182bb3422bb3421b,0x15d95114d95109be,0xc27fb69b05e13f55,0x7e84f909f2365b7c,0x6000000886186456,0xd71a684637186036,0x260567f00013018,0x41a025f64ecc9643,0xc9e592dd79ad93c2,0xc9bedb6c08249bb6,0xde0712b47ed8104,0x9cb67b20bcee05ba,0x892ca64bfdbad464,0xbe4c7ef28bdb6d81,0x49376c1bc0e2568,0x7db0209396c76417,0x9dc0b7512594c97f,0xb75a8c97c98fde51,0x6365b3c600000088,0x6186456c71860360,0x260567f000030834,0x4bec9d992c8793c,0xb25baf35b2785867]:=by decide +kernel
theorem a79:Q 632 [0x180448000c06,0x11280c060101820,0x2864093d92b7f9,0x2a32526494e9f794,0x59248cc95bfc934d,0x31aa48cd5199ac92,0x4924d2553592a8cc,0xd649269aa92a8cc9,0xa4c6725564aa4c2e,0xc248ad6f73492492,0x490d9269a3356154,0x66486c924924d255,0x537c95466482c924,0xd3555c7d519920ba,0x4964ba1938938bb0,0x98d664a6e1319ab3,0x555555861158ae06,0x2b21aa2b19aa3355,0x586115c22b61aa2b,0x19aa1b5c7e1158ac,0x56a8ac66a86e6676,0xbe21354266355361,0x341aac263355a0c0,0x10300969f00000,0x80080a9940040040,0x4032014e80c80506,0x50a4f74addfcb2e9,0x49d2d07d3ef35334,0xd199a698e95bbcd5,0x59a6384c6f334d74,0xd74d8569736131bc,0xd14f75d361361369,0x3b3cdc6984d85d84,0xc6eaad6e7746030c,0x3000084a18600002,0x206182201908c30,0x88430d8c3f08204,0x87be49ec9e497edc,0x9a59be96f954d6a8,0xcd554678bad5098a,0xcc62b35c2d556184,0x5708ae16a8acd70b,0x451e1158ac56a8ad,0x53b1cc2fc426a84d,0x509aad5708acd62b]:=by decide +kernel
theorem a80:R 640 5 (p [0x24,0x926305145868a4cd,0x2482c14944737829,0x334828a2cc293342,0xbd6182cc08aecd0,0x86c59453654426fb,0x99eda6c1784fd55,0xfa13f984f9249249,0x243649a6ab0aa332,0x436492486c934955,0x6a725519920b2493,0x4d5495466482e925,0x93892b3c5d84c64a,0x6e1319ab355535aa,0xaadef0bcd5158ad6,0xe71590d5358ac66a,0x8ccd6aab0c22b845,0x64385c4d5158ce16,0xa86d15784562b15a,0xa2b19aa1b3b9cc77,0xc426a84cc6aa6c26,0xab0998d568324664,0x9249249a6aaa8cd5,0x19921b24924934d5,0x4d6a86d519921b19,0x9249a6aaa86d5199,0x21b3b7cc6f2427f3,0x25525921b09aae13,0x1920b158cc872492,0xa28b0d1499a4905,0x82826a9cf0526690,0x51459852668417ac,0x30598576616514d9,0x5109bec267b69b2c,0x274b55fa13f984f9])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (s a36)) (A (s a37) (A (s a38) (s a39))))))) (A (A (A (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44)))) (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49))))) (A (A (A (s a50) (s a51)) (A (s a52) (A (s a53) (s a54)))) (A (A (s a55) (s a56)) (A (s a57) (A (s a58) (s a59)))))) (A (A (A (A (s a60) (s a61)) (A (s a62) (A (s a63) (s a64)))) (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69))))) (A (A (A (s a70) (s a71)) (A (s a72) (A (s a73) (s a74)))) (A (A (s a75) (A (s a76) (s a77))) (A (s a78) (A (s a79) (s a80))))))))
end Cp11u2d3
namespace Cp11u2d2
def R:=m8 B p11u2d2 p11u2d3 645 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d2 i n:=f4 Cp11u2d3.safe ok
theorem a0:Q 0 [0x24964,0x92c91992e8648cf1,0x7432714e4e8c9759,0x38b3714ee869d581,0xc219f2466492c924,0x924d2550cb92a92c,0x905d24b61d0c9258,0x4c31e48cd5259ae8,0x6482c67132746333,0x4e6a921575746482,0xe925847c1be484c9,0x54964a6c274e3517,0x25361300b9ab3246,0x648cc9198ce8648c,0xc66187246648cc9e,0xf3934d77687e685f,0xc57bff569ae48cc6,0x7567246649233249,0x749158ccc6177255,0x19921b242de48cdd,0xb39a6354666b0af,0x921b19c4c9242aee,0x9a2b199ad519921b,0x8b833c9a7392ad3,0x5c9d1daddd8409ee,0xfa2ba6b8ae9af494,0xe9d6b80f14f4853c,0x7517a7160375e29,0xca74b0eb61470198,0xf14f4b7a4c75ba5b,0x96ed7f3309f9ce90,0x1d20375d24b0198e,0x92584dc25f496c24,0xf4f273a423e73d1d,0x36df39d5bce756f8,0xd845cb7517a6ece0,0x375bacb6032dd6c0,0x745f2d819c075b2d,0xd6e8ce04701d17dd,0x7c96de603ad96eb6,0xf3a5b80e8be63f1d,0x11c01e03a2f92ca6,0x4bb93baca6eb087b,0xaee8e4babfd8ca6c,0x3083c0f46ef307fe,0x8c96eb25d8c960f7,0x7792e060e725f3a,0x325837eade0d7a6b,0x833e9afc92eecfeb,0x75c0eafeebacb831,0xeb746705fbaf9f58,0x1ec7717c5f78dc9,0xda6fb6982dcb7a47,0xc7d65b7de20af95e,0x79c27eb699af3cf5,0x37c467eba1b4f12d,0xe25bc6560a7afb82,0x7f1699af125b4c12,0xf8fb4e709dadf195,0xd39da66ba73823fd,0x6087b5bfa13def96,0xfd65b69baec6d3f5,0x96e8ced32db4de65,0xb61b4c07e5bf657e,0xb95fada7eb35d0da,0x7eb35d0e179c2f38,0x5f7081fcb7a4fc6a,0x3f8d19e179caf49e,0x13a8f84cd7eba9bc,0x23379d0e184b78e3,0xcae8cf884cd7092,0xc26f384c607709e3,0x84ed6e1335c206f,0x9f30dd9cb60672d,0xb4da6137996dd6d3,0xa8f96fd73361bcc2,0x6f3c5872ba8fcaea,0x3e13799ae8613799,0xae866331d8cc6c33,0x1b0e8ae63a5bbce1,0x663f1d2deade6361,0x98d866302f815cc6,0xf3a198e27517a8bd,0xb7cc75f7027bce86,0x63bb3d6c08f6301f,0xd6de74b7b1d65de6,0xc379d0d8764f359a,0xe070301bbcf03e6b,0x85c2c05f0bf19aea,0x6e6ba1d4de066b79,0x809e170b85d2dcd7,0xba19ae2601f00bd,0x85ec2f0ba6bc2e87,0x4d7def803c00f467,0xf5c0e174381d65ea,0x3f51f85d0ea3f64f]:=by decide +kernel
theorem a1:Q 8 [0x19d0c6743,0xd1899c674331e27c,0xc74b735de1c66187,0x35d59ef0e331992d,0xd663319ac44e3335,0x879c67a3d198cc66,0xb199aeace33ab385,0x3c21fa305be8cd63,0x303fb0de64bb0b80,0xdcc663a198e8756f,0xc4b98e96f5b12f98,0xe8751f7d98e96ef3,0xa5be07eade636198,0xd866311b887cc6f3,0xef98c38e1a7b6f9,0x8ebee17f7998eb61,0x47b182beb6f3b1bc,0xd86f3a5bb0e96f51,0xf017b0cd7537a1df,0x5cd74381e25e0618,0x7a33895cd743a8fb,0xee174b785d4df3bf,0x335bcc49f0b85c2,0xe96e6b85875cd61b,0xf0cfd85ec2f0ba6b,0xd85cd613f07fd19f,0xd70385c0ea3f51fa,0x8fbce1753785d4dc,0x91992e8648ce4743,0x2496492c9c592eb2,0x5d64c8cdb19a6356,0x70893c919924b74,0x96c3a1924b0992c4,0x8e23f2466a92cd74,0x324163389924924b,0x199a4aa22f255259,0x20b24934d54955d6,0x482e925938924b54,0x964a6f176131929b,0x9809cd59aa6b359,0x4d5359aee4ea9ad5,0x35ab0356170bce11,0x1b8ae162b858acd7,0xba9baa3335d0d53,0x1aa635606a88be1a,0xdc2c3158ccc62b35,0xc2c39ea8ccd7caaa,0xc308ac5633159ad5,0x199ae862b35aa330,0x9b83dd595829d515,0x9ad5759ae862b85a,0xa3395ccc566bc586,0x6ba184c0bea92d57,0xb84c62b359ae862,0xb359ae86632998c4,0x4f63df798e96f5b2,0x9b0c43ec3c4f98e9,0x6f0b299ac42e1b70,0xcbb0d86f33185dde,0x663107bcf931dd9c,0x25e0efab7d7dc13e,0x6385881c3fef3a5b,0x98ed3f467add19eb,0x61f7a33815eb7cbc,0xe96ec3b27c2c3df0,0xbe4674319d0c6633,0xf392eafe333198c,0x3be6b35875c6713a,0x18cc664b2598c966,0xb0e78cc35e4b3198,0xcd63335d0c671309,0x3839dd6097759ae8,0x6ebe5e6c335d0dd7,0x64f35d0e1753724a,0x64dc9c9c5393a327,0xbae4e2c925e29eaf,0xe48cf475673714e0,0x30e3abddf2d86fc9,0x2492492592333495,0x436e4aa1af279274,0x63334e6a92ae8c9c,0x59cf464d39c95746,0x4e2cdab79cec6a9a,0xc9a6baba335d59c9,0xc592e8ae07739c6e,0xa2e4f34e700f9bdb]:=by decide +kernel
theorem a2:Q 16 [0x4,0x9254a75248590959,0x254a7527521406a1,0x2b2351cd1cd25242,0x5654ba6354cc51cd,0x534bcd4c54a61198,0xeeda4b6fb2d9ee95,0xecb2df25be4b7836,0x9a2cb7d300000321,0x118320294008a230,0x8d36300cea230006,0x42230640405a30b4,0x2035a0b1910d8b45,0xa8acd3a2dd6da406,0x53019eec0ea301a4,0xc07b5f01f203f667,0x68795572aae59759,0x7526515eb2eb2eae,0xca2b959959d4472a,0xef526664b9556487,0xadb2c2ca0e5459b2,0xbeba9328af597595,0x1d5d95155a0c7628,0xf9491d89fe5d6997,0x574776aae8bfaaac,0x27aaaf5655683999,0x4e6773e547ca4e67,0xcccfd99da1e662bf,0x659b59b566ca0ed6,0x6d6666ab5daeed59,0xb283b59a5914fd2c,0x8adc462876486231,0x3bb203137b2035d8,0xabe961b0e9b5b75b,0x29f2a3e5275be6b7,0xed6ed0e2a73d8011,0x88000440204a284,0x51a1b844044008b2,0x3318006545914f80,0xbb088459b1805121,0x845914b84405d845,0x9a1b8040951742ec,0x60bb128b2a26bb43,0xf74f6ef2ed23ec0e,0x9377d77db5bf2cb3,0x6b36acd9b416c90e,0xd6695588d9b59b41,0x6c82ed650628f143,0xb223668be239188f,0x36236406bbb5b76a,0xce9b5b76b6db7457,0xb5074bced6dd2c3b,0x6b653b99eea2ecba,0xdf35be6b7ef36876,0x59b59b59b536ca0e,0xd6695588d9b59b53,0x79baa7b20bb59218,0x9fc4eec88d9a2f88,0xe46cd0dc462301ae,0xed6dda9ba6da4c76,0xd6ca7733dd45d475,0xb49d6f9adfbcda1d,0x249254a752d658ea,0x45249520381a7527,0x75a40626f51d48a4,0x8e69d4b5963a91a5,0x6a954aa50eedb75,0xb7194e2634c96ed1,0xe5b3dd2bd965ba59,0x6fd2dfb33d0396f9]:=by decide +kernel
theorem a3:Q 24 [0x4,0x924924a28b0c3455,0x61324924b8c16186,0x8aac3649050984c5,0x561b092e46e4b058,0x61cc58613ab308b0,0xc761258aac233161,0x85e6137d84cf6136,0x5de3d2613c1cad16,0x13e427d392430572,0x4828a2b4e0a4c261,0xcc270b8ec90c82c1,0x467ee8cde0aacd0e,0x70e72ba28ae48651,0x450984c55669dd11,0xe0b0569cd2a26dad,0xdf74c73ddadf9b5b,0xd1defbe93b5be0fe,0xd6fcdadfa692351a,0x92490b2128146a35,0x2352485754356473,0x4734ea36431a691c,0xd3aa4321b092d1cd,0x450d5a544d85f709,0xee1a17c37bfa57a4,0xe1c1dadd170f4f6c,0x1bc1bdb60412dd38,0x37817b02f6470cbc,0x64fb0c7f02d118b8,0x24335e7837b02d11,0x8782692f2ec5df8e,0x78d440de53a639ee,0x85f42fe6f7fca4fd,0xc1f28b49249529d4,0xea3477aca532924a,0x94ea751a3b01a94a,0x65239a39a39a39a3,0x64ee52976a9a6294,0xab696d8eeda6423b,0xb556db94c26356ba,0x832dda3cb67ba57b,0x2cb6932dfa5bf688,0xf532df4dd74e6307,0xa5da5d09c3892dd0,0x59cdda5da5d098bf,0xddc496e82ce67317,0xb9cce71ba23e24b3,0x98bbf139e22cfa53,0x6f3c666db61e22cf,0xa5b66389819df773,0x3df2cbe527ee0f94,0x5f4fa724924928a2,0xe31d1718ec92492e,0x25b173c1718e8b8c,0x764925145861cf18,0x58b8c39cc60a73a4,0x5c6538b0f5b71161,0x94e2c317184c62e3,0x8bcda6fb699eef1e,0xcb69db3da783f95f,0xcda7cb4fa669a69a,0xe9ae9a13861199a1,0xb34da4d74d09b0cd,0x8466682ce67374d8,0x5a708ccd16f98c5a,0xf48b3e9c4e70d263,0x79bede67be597ca4,0xde783a8fa2de62c7]:=by decide +kernel
theorem a4:Q 32 [0x24924,0xa946a42c84ac9276,0x948501a84ac92751,0xcd29212b2a545295,0x93aa998a39c26119,0xad4a6f5b692dbecb,0x67ba57b2cb6932dd,0x31cb78369a2cb7d3,0x46ba634ea492490b,0x212b2353a9d74c69,0xd15d098dfd1b1d84,0xc6b3a0b493b4a429,0xcd42564929212b27,0x5447386ace82e544,0xdc5f78f38fee95ec,0xbc79c7061345e3d3,0x1426284c51451659,0x65161942629b2aa2,0x922ba2ba280c539c,0xb48ae8aebb2ab8b0,0xc585d418a2eb2ca2,0x8cfe58453984c6ef,0x2aa28cbc7613165c,0x4597114e6131b7ca,0x13149d55613961d5,0x561325caac233942,0x61385cadf72bb9f2,0xa395a4e678395a2e,0x5636795f4dd76976,0x976974c72b09e2c3,0x75067339d2ee2e8c,0xdf1746bf898dd193,0x80c5fee96c5cee96,0xce6357c58603cdd2,0xc361e34b0f161d2d,0xba33bef965f293a3,0x3e0e8ce8b1a79ee8,0xcfd3c1bc1bdb6d81,0x613706f02f26f02,0xd141e05c30bc1bdb,0x64487a141ed9104d,0xcc82f3b8d44864b7,0xd92fa64ba67f2a32,0x5a4cc7ec2d169249,0x2751a90b212b2492,0x751a90a73509591c,0xce694909591cd450,0xe6b1ce468e68d90c,0x69c26119ac68d1e7,0x6230181dca74af3d,0xd2bd974af49d2bf9,0xa57e0efbe8ba57f4,0xd250a75249216425,0x64734ea492429cd4,0x25647374c68e6284,0xd1ce1ce131ac7305,0xa399cd292184ac73,0x5a399cc5eea2873,0x5b565d09bee95e7b,0xa57f34afa7bd2bf9,0xa57e0c268ba57f4d,0x249248d4ea375961,0xa81492493a8dd695,0xd48a48d764b0d48,0xba30f47348e6a98a,0x3a81d597643ab32b,0x19c36119a65d18be,0x253c4f78b2e95e93,0xc7078f3b6745e3d3]:=by decide +kernel
theorem a5:Q 40 [0x2492a52a53aa94e8,0xef594a65249529d5,0x4a7477480c7aea52,0x9948e68e69d47347,0x31dcee5297748f3d,0x5348eeda662a994e,0x22cf56d2db988eed,0x99b6e53898d5b4b6,0xcb768f2d9ee95ecb,0x2ddb3cb7e96fda23,0xfccb7cbaee38d2f3,0x76974270e24b7416,0x7376976974263c7b,0x18efddc496e82ce6,0x731db9cce6132de2,0x4b398ebde63a7c53,0x6f3c666dbc459f4b,0x6fd6fbb99efd65fa,0xfdf7df5fcfd7cc92,0x4924a28b0c345c63,0xb24924b896c73f05,0x861a2e31d9249451,0x61873c472e2e30e7,0x8bce630539aa2cc6,0x53898da6fb699eef,0x1ecb69d2da783f95,0xfcda7cb4c71e9249,0x2a53a96b2c752292,0x4a94ea4eeb480c70,0xea3a91491cd3a96b,0x2c75234a0d52a954,0xa1ddb4cc55331529,0xc4c65bb4796cf74a,0xf6596ed9e5bf4b7e,0xccfe65be702f6db6,0x4de05124ddb02d37,0x13cc82f420b59edb,0x2c3781c4bcf6c0a,0x24e64178e6c92ca6,0x4bb592f31eeb5192,0xed7b6fddd7dd1692,0x34d492164256491a,0x8d49215d5095924a,0x484ac9d4734ea364,0x32184c233409b034,0x735143569513617d,0xc27b85970f34af49,0xc38369a2e1e9a351,0xaa94ea751a284e0a,0xe1308cd634368d48,0xd35248555c84ac92,0x490aea84ac925242,0x5643075143569513,0x61a17c207f84f70e,0x87f949c38355a2e1,0xe9a492351a9242c8,0x4ac8d35248575425,0x64929212b2751cd3,0xa8d90c861308cd63,0x6068e6a286ad2a26,0xc2fb84f70b2e1e69,0x5e938706d345c3d3]:=by decide +kernel
theorem a6:Q 48 [0x49249254a7651,0x61a9149249529d95,0x1749aea1a91491cc,0x994586a44e644f47,0x348e6a914111c51d,0x4ccc452dc37119a6,0x4e64cfb5bd0fe95e,0x7ba57b2e95f4ba57,0xfb4aff6d6fcd2bf9,0x493a9d4924a5161a,0x814ea75249295da4,0x98ea1a8154a76509,0xa761b898d02e90d2,0x473265161a817486,0x9d5ab2238a1a91c5,0xf789ef1f695f707c,0x6978faabf9e3c8a2,0x8a28a2cb2ca2c328,0x4c57655453451451,0x6516546125f8b284,0xc576554534516594,0x52d84e55452d84c9,0x63b098a2828cb88b,0x884c972eb2e3ad32,0xc3abb2ab88ce5098,0x4c8bf2b7dcacf76b,0x765cae9733f657f3,0x95fb2be6490cc649,0x51452dc14d84c87,0x179c764864160a4b,0x73495f0556687390,0xca7315d92114514b,0x61315598b63df9d9,0x6e4c08b28ad3951a,0x73bee98e7ba73f34,0xe7a3bd39e977dff6,0x9cfcd39f94942b15,0x8ac5248590d54a39,0xa751cd3a92429ccd,0x253a873591cd1cd1,0xcd3a284e16d1cd1c,0xd1cd3a284e16e1cf,0x125a39a9898a1cd2,0x34e77dd2bcf74afe,0x695f42fa57d2e95f,0xed39ef3f4afe76c1,0xbc1bc9bc49fd9104,0xb74e0de05e24be05,0xec8e247921c8fe47,0x7d88df8168919c12,0x196c8bf83788af87,0xee8913c12196c978,0x7bebb1d7e39e39a2,0x8fa1fd31cf7cf3e,0xd0bfda5fbef3cbae,0xe38d2ed2e84e1c4c,0x6e98ce6ed2ed2e84,0xc88f6321fbb890dd,0xd059cce67374265b,0xa5e74e24b25e34e2,0x397a507eb7ddbdeb,0x8fcb65fae97b3d9f,0xafe7ebe4160b4d90,0xbd360b4190de6632,0x1382d360b4182c83,0xe417207901c163ff,0x1fb8fbc863e71ef8,0xf3c74e9b79b0e168,0x3043beedef5c7e5b,0x2f674bd9eceddff3]:=by decide +kernel
theorem a7:Q 56 [0x261f04c2e082082,0x8ba8826ba0983c12,0x5826070496897fdd,0x2fb9a51f74164b04,0x145d4412f79a7324,0x3911c82f48f1c134,0x14d92cda4bcf8d26,0x84cbbe50727b829c,0xa773b9f2a3e697ef,0xa5d7f9f28b34d34d,0x1d2ed8cd25cac27,0x98cd219a6bb4c24,0xbf3495f09a5cf84c,0x6691fec640f01d8c,0xd35d60b2d9a5c72d,0x8b9c0626f2d80cb7,0xe5b6180db65b35ba,0x5b7afbbefd65d7de,0x97efb5f7e4b5e7ba,0xfbf25a72cfbac965,0x972c7961caff0325,0x939c9be4d726395d,0xcade56781929c8ee,0x43f2038f5c77eeb2,0x8f957caae54f2a39,0x4fc73e38728f94dc,0xa5e09f29f2cbe697,0xefa527a27f28b924,0x924945155868b8c7,0x6491192534b651f9,0x1d446724928a2ab0,0xe7890dc5c61cf179,0xcc60a49a2c1618e8,0xb8ca7128bb4df6d3,0x3dde3d96d3a5b4fd,0x95fcda7cb4ca1e9d,0x4ea492490b212814,0x734eaa53aa94e8ae,0x84ca0e9d49529215,0xd3496a3a88cd2485,0x90d59d05a754c4c5,0xd48e2fbc79c7f74,0xaf65e34bc7d09fcf,0x1e706f06f6db6041,0x84dc1bc0bc9bc0b4,0x507817082c9fe4f7,0xc1bdb26f23a10593,0xbf6c8826e64179dc,0xb75125bec97c92f,0xf7ed55c97e98fde7,0x949249529d485909,0x59249529d48504d2,0x73a84ac8e6734859,0x958e64574735312,0x8e6a998cc5b75c27,0x119ac73237c50e68,0x474e7a1fd2bcf74a,0xf65d2be974aff695,0xfed39f9a57f29285,0x4292490b212b239a,0x752492141349bea1,0x2b239d2f34e8a139,0xa399cd216430958,0xe63f7473398edd4c,0x4c50e69909bee95e,0x7ba57fb4afc83d2b,0xfda57fa13f9d2bf9]:=by decide +kernel
theorem a8:Q 64 [0x4ea751cd3a9da,0x4cbe9d94269d86e2,0x6340ba434ea4924e,0x9b2aac586a052492,0x95da4b1ea1a81492,0x94586a05d21a756a,0xcb31435238fb882b,0xf13df2cbc6978faa,0xbf9e3ca492c54292,0x42c84ac9d39a490a,0x9a60f5095924859,0x958e649754a39aa,0x53a284e4309c466b,0x1cccae8e6a606286,0xa45a6fba579ee95e,0xcba57fb4afa5d2bf,0xd69f34afe53a9d49,0x249216425654a755,0x29d14109993d3b09,0xc466b3a0b4e9cd24,0x8504d25a84ac9242,0xc8612b3a0b4ea981,0x8a1a91c687f8d0bf,0x1fdd2bf26f8d2f1f,0x427f3c7949249529,0xd4859095924ed290,0xa080cc0ea12b529b,0x49528e690b212b52,0x9b54a98154aa6633,0x629b84e2335a94dc,0x5295696df65b3dd2,0xbd965ba596e98e5b,0xf5a7f32df29d74c8,0xe9d4924921642564,0x734ea76979a74574,0x265074ea49da5214,0x13496a1288cd6492,0x16425674169d5313,0x1435238bef1f71fd,0xd2bd978fd5f1f427,0xf3c7949249254a76,0x5161a914924ed32a,0x2032ffa86a452495,0x29d94586a46941aa,0x52a5522828c51d4c,0xcc5530dc46699a50,0x65b7d96cf74af659,0x6ed9e5bc1f96e98f,0x2bf996f94ea75249,0x248590940a39a755,0x29d15d0998fd3b0d,0xc4c6b3a0b4924ed2,0x2bb497dd43564921,0x6435674169d53331,0x3b0d48ba43c6d1f8,0xfb8d33e95ecbc697,0x8fa13f9e3c8a1314,0x2628a28b2cb2a22c,0x3284c58655455453,0x45345018a6ca0316,0x915d34972aa5b358,0xb09a4ef145965951,0x1496f284c52d84cc,0x6f2aa2923c2641f1,0xd84c5141465c45c4,0x264b971d69971d69,0x998be509eaab955,0xc467284c264ff95b,0xee5773f6aaf2ba5c,0xcfd95f32b313caf9]:=by decide +kernel
theorem a9:Q 72 [0x2082,0x430486082ca2882a,0x92090c159820a289,0xa09a9cd04d7e6bae,0xc668f04860335839,0xb11e6f366bac1018,0x26b775901b3437ab,0x794f965d5bf9ab7f,0x36dff6ade8b3579e,0xc01860061800221b,0x48c6030c30004c09,0xa9c0d8d3e360d8c3,0x440230c06026261,0x6c61b4101343f24f,0x64f24d1dc9f49f4d,0xf637cbaee38d2ed2,0xe84e1c466e86ce6e,0xd2ed2e84cd2f6334,0x7bb88cdd059cce67,0x33984cb788cce668,0x7a5e74e38a6f179d,0x29bc5560bc4c74a0,0xfd6fbb99efd65faf,0xda8ffbebf9faf94e,0xba90ad529274590c,0x256743692490a084,0xcc3ea12b2c562a94,0xeaa53a284e4309c4,0x668174869242c84a,0xce82d3aa606286a4,0x717de27bc4cffed5,0x5f1a5e3e84fe78f2,0x8e69d54a75529d14,0x10999dd3b09c466b,0x3a1b4eba92490b21,0x2b249242821330ba,0x84ac9242c84ace82,0xd3aa606286a471b9,0xe3727c5c71baabe3,0x4bc7d09fcf1e5258,0x96d248590959258a,0x75248504d2d3a84a,0xc9242c84ad8a6d52,0xa154a74509c86138,0x8cd3b099bd62a606,0x286a45a6fb699ee9,0xcecb69fad3a5cafd,0x69fcda7ca853aa95,0xaa53a284e6309c4,0x66b621b42b4b12da,0x490ad39095924921,0x4134b3ea12b2490b,0x212b6249f58a9818,0xa1a9169d0bda60b7,0x559eda78c769d2d5,0x7eb4ef3ed3e52492,0x4e9b28b0d48a4924,0xa94eca880cb2ea1a,0x8149254a39ca2c35,0x234a0d52952a9141,0x4628ea66622e30dc,0x46699a5065b7d96c,0xf74af6596ed9e5bc,0x1f96cccf2bf996f9]:=by decide +kernel
theorem a10:Q 80 [0x1b0d86c3,0x60b4d90d03e3340b,0x86c37230d90c3680,0xf40386cffe1bcdd1,0x7dd673f3979c3e8b,0xe0df29d31cf7ca4f,0x9a7bfbef28b04104,0x104146d4566082cd,0xc410410515da2b30,0x41669fdd760839b1,0x1b6e8be6aece609c,0xc46692cb67efab79,0x4ee67bab7a8eade9,0x3a8bfb56fe79e4fc,0xe231182ed3ef88ed,0x11da23b4067d75d8,0x2ed0588d76bbb576,0xbb3e79f1d76236d8,0x8e8be0b3df9ccf6e,0x23a1b88e8be23a2f,0x88db745f01aece4e,0x73119cc460d729dc,0xcf7517f6a2f71fa8,0xba4ea2fef28b2492,0x4924936956154964,0x82c924924d39aa7a,0xf39aaeb2416492eb,0x34065bb1bac264aa,0x4b2536eb3d3c6e88,0xea92c0745fa6b94e,0xe67ba6ba8e9ae93b,0x5ffbca2e9afced81,0x78f3fb6d4473cb96,0xe9c78f3c39dff02f,0x63bbecbbc76f3b39,0xd7ceafb1d3f02d76,0x7475dd0df639f9cd,0xce5ebb5d9c9cb763,0x7596f511e88e0cfa,0x1fd31cf7cf3ed23f,0xd49fbef3cbae9cce,0x3f4bb4ba1387125b,0xa0b39bb4bb4ba133,0x8bbb892dd059cce6,0x70f399ce37447c49,0x6733839bfcdef89c,0xe66db61831df7733,0xdf2cbe527ee0f945,0x9bbcdcecb36db6b3,0x6a6d941dacd2ab5d,0xb36b36a6f3754f64,0x176b26df36b9b3d9,0x11b345f11c8d9a1b,0x88c47447a23dadbb,0x537336ddb336db0e,0xb653b99eea2ea3ad,0xa4eb7cd6fde6d0e8,0x944a48944a494909,0x5902814488c66890,0x5668468142348cc0,0xa25129252684ac4a,0x6c5042669744c255,0x19ac4a6d1388a0a8,0x4ac4a6c596129125,0x36a94d5b9aaa3579,0x57995fad345aa6c7]:=by decide +kernel
theorem a11:Q 88 [0x60582d31f817b6d,0x817814493748f02e,0x105a61d2ff817b60,0x586c1c4a4df6c1b0,0x6d273b816eb24b29,0x92f925fedd6a325f,0x3b6ff79458208208,0x20a2ca2b304166c2,0x82082c82d666a4b,0xd904121a2bb45660,0xa5dcd5dd20d369a4,0xbb5876329d8cf7ca,0x8ec693f70763a63f,0x28bc0bc0bd817b6c,0xa249ba478179378,0x170a5bf02f6c9bcc,0x82d670a49f6c1b5d,0xaece79dceb26df25,0x94c97e92ff7ca8c9,0x693f7de6a64a59c9,0x4af9249249a95756,0x15496482c94a7929,0x472527e4a4dcd497,0xc29278416b324940,0x79a7cf54ede76755,0xd64a47d22e90f098,0xf1c954964a6d20e8,0xff099b5d525a3dd1,0xde8e746f83dca773,0xb9f2a3e527efbca2,0xd1ae8cf463a2ff36,0xb345ba2be86eb345,0x3a27d07e82f4039f,0xdcf8e7af3af9d5d1,0x2e88f443d8c77f9b,0x43fa1dd0de717367,0xa19d0be85707794f,0x951f293f7de51684,0xf3de05e05edb6c0a,0x309ba47817937816,0xca11f02f6d99d082,0xd67b06d76bb39e77,0x3ac92df64be4967b,0xf6aae4b49fbebcf9,0xdb6db26f26c1b49a,0x76db26f02c1c4a0f,0xf69186c111d17c9c,0x73c0e6c46db24979,0x6e7311e8ca7733d,0xe8d47a349e8f9a8b,0xfbcf3b605e05ed81,0x78360a249b817817,0xb605e0d8389417e8,0x504f817a461b0446,0x4e39b9cc76f81673,0x649653259ec97ce8,0xe9ee4be6a2fef28b]:=by decide +kernel
theorem a12:Q 96 [0xdb26e47b,0x2c92eed937817b0,0x389463ed816088c9,0xd9378160b4f782b3,0x668be492ddb1e38e,0x76baca6eb3de8d46,0xebe5d693a8bfbca2,0xf02f02f48f02c16d,0xa27df25d78f3f93c,0xfb26e47b02892eb7,0x76d81c4a2ff6c9b0,0x6d27638e3f6bae85,0xeeb087d31cf6ebc6,0x3bad27efbca2c104,0x104105941e6cd841,0x4105105159820b5,0x9a77cd45b8208243,0x44468acc1919b447,0xa41a6d34978b0ec6,0x53b19eea2ea3b1a4,0xeb783b1a75f945a2,0xb44176c8d13efb2,0xdb4416ab4e7a2834,0x538e8b28b2db4594,0x1e6dd618aed45945,0x9452ae8af46d4503,0xf6db49e5dd65d658,0x7eb0c20f733df2a3,0x61a4d87ef35334c6,0xba2b9a0b7646e9e,0x7dd31a6d37e682e1,0x4db8ad066a6bcd75,0xd74d8457098c96e9,0xae9b09b0accda4d4,0xbe27d786985d855,0x6f3e5e60ffb99efd,0xaabbcd27efaf3e76,0xdb26f02f606d25dc,0xb4dec0e2529fb69,0x182232764de9182d,0x34e0acc4745f25d7,0xac673c735de8ca74,0xc73de8d47a3e7469,0x3a8bfbca2f02f02f,0x6db605124dc9bc0b,0x533f8164a65f02f,0x2d37b03894a3ed8,0x360aec9c777773ac,0x92ca64ba1792ff7c,0xe4dc9693f7de517b,0x6db64de0582c92ee,0xd8161b0726c949fe,0xd8179378160aec9d,0x4e0567936492f26e,0x9b5d653759ef951b,0xad26eba63fbef28b]:=by decide +kernel
theorem a13:Q 104 [0x2,0x28a20b4506ca2ca2,0xca2e84d105a20b11,0xa2ca2ca2a77537a2,0xcb6d10d82ce6f346,0x86e2311d17c46db1,0x180d76eb2eb36df2,0x9dccf76dff6a2f70,0x7b6fa4edbfef28b0,0x4104104146d44860,0x86cdc41041051b51,0x21821b354cebb041,0xcda2236d9abb11e6,0xc1398273119a332d,0xd8eade53b99eeade,0xa3ab7a4ea2fed5bf,0x9e790410436090c1,0x5105104dc410d82,0xb0415d82882a5f5,0x2b82236d88c168e6,0xd071304866a93c12,0x188e86e234737437,0x4d0543e23a2f88c,0xe623351ab794ee67,0xbab7fb56fb8fd45d,0x2756ff794580190c,0x8000a23852385463,0x3b1d85daee8be190,0x176005d8c1763595,0xd76bb51f80bb0c85,0xdaed46e176cd0dc2,0xed76a2f00b243017,0x6bb51385d85d85d8,0x576a1f9daec0636,0x9d89dd11c2ee76d3,0x9db4c22e53b039ee,0xc0fcd81e8ef60749,0xd81fdb03fb7dfe52,0x49254a753a8d1deb,0x294ca492a53a9d46,0x8ec06a529948e68e,0x69d47346c9dca52e,0xe950baa698a62a91,0xddb336d96ed1e5b3,0xdd2bd965b4996fd2,0xdfb447a996d41ecb,0x36db6b3682d921da,0xcd22b5db36b3682f,0x371364376b28355b,0x6d911b22305b2431,0x1b32b69dadbb5376,0xb6ed99b6edb5b683,0x89da8355b6d876d6,0xca7733dd45d475b4,0x9d6f9adfb51fb43e,0x582f64f3e4de051,0x4e3926a6bf6d81c4,0xa59f64de4de4de05,0x82b34540e492cd31,0xec1b04fce4e773ac,0x92ca64b3d92d3ffc,0xa8c9693f7de517a4,0x78179378160acf02,0xc94fbe05e0582f6d,0x81449376d81c0b25,0x2bfb60d8223273b9,0xd64977325dc9c96e,0x3e5464b49fbef28b]:=by decide +kernel
theorem a14:Q 112 [0x86422111,0x68656a000010c866,0xd59a118019008642,0x2111685da001b505,0x48b53a2d548b4065,0x3019eec0ecb01a4c,0x7e80fd01d31e88f,0x530c864064000608,0x80402a50230c8b43,0x219b5b63320bd572,0xe19005a0336a6c60,0xcdab34b5f0022176,0x110bb00a036413a1,0x946866929d3ed3fb,0xb03b2e949d3ed3ef,0x353c1bc1bd817b6c,0x8249b8378179378,0x16882d0713c0b857,0x1f837b64de4416b3,0xd0ad5f6c8826e641,0x79dc6a2432594c97,0xe92ff7ca8c969331,0xfbcd4d2e1d2dfd24,0x91296ee8d46cd652,0x994bb4bb4234bb44,0x88d6dea1b56ce8d1,0x1b6d42b5f5abeacd,0xa92a5d1294ee8d4a,0x5f96575dc01a5dad,0x3d68e89c4774a94a,0xb567f45f1d84c762,0x7f94aa4b56acddb6,0x3b098ed57295466a,0xd597ac9c26e53b9d,0xcf951f293f7df7de,0x6a6b1f58baed61e2,0x3b446b07b55fe236,0xdda8311daaf7577a,0xed76a8f5daa1ed53,0x7aed4cebb52b9cd7,0x6a3f39aed5ce23cd,0xe6c063d71180d76a,0xdf018bfc4627701a,0xb5c46acf01b0c46d,0xb01b0d58eabf0979,0x4f965f293f7df7de,0x6a6ab73d86432000,0xc110080759408c,0x322d0c866d5578cc,0x82c336a0c6643600,0x19183236acda022,0x176110bb00a03641,0x3a19468669b47d3c,0xd27bb03b2e949d3e,0xd3eccf945145166d,0x64168aa9d945d54f,0xa2888d16416886d9,0x4552ea8f459a2fa2,0x1b05d11d111c8c47,0x45f11e6c46035da8,0x9ce62f7668be7364,0x23e53b99eea2e93a,0x8bd3dea2fed45fde,0x6fdfb6db64de0583,0x6934edb64de0582b,0xb2550ebbda46088f,0x3745f25760e6f26e,0x4745739e073623cd,0xb6e26492d76a7f39,0x88f4653b99ef46a3,0xd1a4f47cd45fde79]:=by decide +kernel
theorem a15:Q 120 [0x36db605921c8c,0x9776db26f02c1c4a,0xc1f6c0bc9bd23044,0x64d11c159e4da6e9,0xc0aced59b6e26492,0xe961d36baca6eb3d,0xd45d46eb49bad7cf,0x5bc1f28b4416882e,0xd91a28365b6882d5,0x6bdf45068af5d165,0x165164868bac315d,0xa8b28b28addd5fe8,0xda8aa9edb69523ba,0xcbacb0fd61851ee6,0x7be546c349b0fde6,0xa72aad96dcacea23,0x959d5db579f2b3ab,0xb6af1e515b283d61,0xb5072aac90e55dfc,0xbacbacbabb28af55,0x6557555d3acbacba,0xbb29baab29badb28,0xee554f8ee994263b,0xc4778ea3bd5d775d,0x7587555eb0ea2b99,0xf33309fdccf7cb2e,0x669399fb33f667c8,0x643200000c110080,0x54a2d0c8d6aedc66,0x41601b575e3320b5,0x4470c866d0061802,0x325d801118220100,0xa0bb1b209d0ca343,0x3494e9a17d3fbb03,0xe4de949d3ed3ef7b,0xd1600000b4323064,0x2115a8019446180,0x235a9b42300322d0,0xc8c190085da035a8,0x6d598d6a6c0369,0xc6b536a916aa45a,0xa91680ca6033dd81,0xd96034980f6be03f,0x407ed11ea600000c,0x191686422115a800,0x64108846d59a118,0x1918322d0c84422,0x80d85a2dc9b41522,0xd08da430cda83548,0xb53a2d0194c067bb,0x3b2c069301fa03c,0xab80fda23d4f6db6,0xc9bc0b05925ddb60,0x5905a6c95b7b3b02,0xf26f2e9c15d92bb0,0x5679369ba702b3b5,0x66db89924bb5874d,0xaeb29bacf7ca8dd6,0x9375e55fdc1f28bc,0xbc0bdb6d8144937,0x48f02f26f02e15cf,0xe05edb320bd0ad9f,0x6c1bb6da73b9d650,0x64b2992fd25d33f6,0xdea325a4d87ef353]:=by decide +kernel
theorem a16:Q 128 [0xc01008040000160c,0x86c60082b300800,0x8000a0a2caf01763,0x5d804028b29c05d,0x80282685d8140a0d,0xa1f9a7b37d379369,0x1f607499bed39f90,0x6180006180886d2,0x3180c00c301302c9,0xf030c17604636026,0x2d8c200bb00c5468,0x9a1f927b2792691,0xe4a4c9f6c0fec6f9,0x61861861800221,0x861b26c618600098,0x164b81b323c6c1b1,0x910d8d316d90e30d,0x98fe305d8118d82e,0xc2ee62465d9cfc41,0x1343f24f64fa4f2,0x4d0bc9f6c0fec6f9,0xdb6db6858ef09bb3,0x1bf319f6cbbd0b17,0xd8aec4fd87ee3df6,0x23e5db0ff42c3761,0x7ecc2760fe5daed7,0x67375139cbf43a15,0xd855df76f7ae3f2e,0x8efcbe5ecf67b3d9,0xdbbecbe00c010080,0x40000160c3004159,0x804004000505160b,0x800e60780412185d,0x8c2825b6038042ec,0x201457fe0101760,0x144504d0bb028141,0xa5334f66fa6f26de,0xfec0e9337da73f21,0x9640645a0608b2bd,0x700805921a9577e0,0x30c01192e1c0b4,0x322d0c8d6a6c22ca,0xc03690c02c90d53,0x2aac044608804028,0xd904e8651a19a4a,0x749ee95fbf2a3a52,0x74fb4fbcd4c08c32,0x2d0c8d6a6c664160,0x1b4863321b4bef0c,0x865900018220100a,0x94000618023320b4,0xb7f0022304402014,0x6c8274328d0cd37,0x3a75af4b8ce6a3a5,0x274fb4fbcd4c3219,0x168646b5b6116506,0x1b5b60164868061,0x90c80cda00c11008,0x500e5000186008c,0x961e00b460880402,0x80d9043070ca345b,0x4d0be90a7d27b01e,0x87e949d3ed3ef28b]:=by decide +kernel
theorem a17:Q 136 [0x22b158,0x4c56490514556122,0xab0984aa338a8243,0x80c54121c5dc0456,0x6233021b8cf784ca,0xcbf145724228a2aa,0x2b1559950dd95ced,0xf0525bcc2ab32ad8,0xf1467f2a22ab2a2a,0xb61c5743f15d31c5,0x7c8ae91fea4fdf45,0x7c8adaff837837b6,0xdb220aa4e0de0d86,0xf06f06c36d77d63c,0xd6f46079acf99df9,0x107662fa20aa1bc1,0xb5d9d9f2b896aa24,0xb1994c674c719f23,0x3a47f293f7d81d9d,0xc121824304104165,0x14486086c56a82ce,0x70486cb2dd141820,0xb15d144d1998cd04,0x86bb3af82692bc10,0xd9cc16afba337645,0x3eeb2d5731d0fcc7,0xc98e91fea4fdf4c7,0xcb53cf61b0d86c36,0xb0dc0da8f0325b4,0x1d9be1b667b2bd93,0xec9762790d82e330,0xdb4fd47e757353c0,0xda6ed2f81b49da3e,0x17729f3cf348fe52,0x7efad173d8030c00,0x30c044366878c06,0x618098168381b0,0x6c2ec2ec0d984e30,0xd87be04c48c20c17,0x60185b1a02687e49,0xec9e49a3b934b279,0xb03fb1be76db6c0b,0xc1b5db3fcb74edb6,0x5e05aef33dd9dec,0xe766fed98fec1fd2,0x3cc8f1ffb11d76bb,0x2de5d9d3f1cf48d7,0x6a2f5dacce6f3ceb,0x39aec2df43fb99ef,0xd65fb4be79f7de79,0x22110000010880,0x6514228b35c22022,0x111a545966780,0xbb08805165380bb0,0x1088d2a2e85d80b,0xb1a512846569845d,0xa1fba7b779768ef6,0x749bb83f76aef6b,0x7e51451459459459,0x8ec90d10dcac268a,0x2bb45945921a20b6,0x5fb2dd15daed9457,0xfec90d1607ba8aed,0x46e8aed45ebb4d9c,0xd76eb229774c6cd8,0xc2ce53b99ef965f2,0x93f707577abbf28b]:=by decide +kernel
theorem a18:Q 144 [0x306f06f06f06f6d,0x810492706f06c378,0x17936090f2cc919e,0xde0de0d86e27817,0x816090c1219233c1,0xbd81049cbb3c7e87,0x1cd11994c674c719,0xdcc66a3e527efa6b,0x45e0de0dedb6c882,0xa939a1f8368b35c1,0x59ec1bd910550d90,0xdb7fb6633a20aa1b,0x19aecf0fb1c13446,0x743f19f2333d8ce9,0x1fea4fdf607c86c3,0x61b0d82c3643598c,0xc661b0db6dc169b2,0x1acc67e30dc8d364,0x3598cc3745f3bfc8,0xde72385d0deace53,0xb99eeacea3e527ef,0xb53745edb6db220a,0xa4e0d86e27b6637a,0x3950d9af60d86f6c,0x8e5436436bbed910,0x576777d0e85119d0,0xfc6748f19e09c67c,0xfb5dff7d35d63c01,0x860001860221b02c,0x6030d80997763030,0xc36058d836176190,0x30c360d813123080,0x2ec68a8d01343f24,0xf64f24d23c949934,0xc7b03fb0f2360d8c,0xc30000110d9b5e,0x360d8c366378c886,0xc698b6da7186c9b1,0x80c3602605ade061,0x8220103013123083,0x404d0fc9f49aaf93,0xc9348f27d37d2df2,0x4220000044022,0xc00a243088088030,0x22a2cc0c05d80432,0x1108a2431910d80b,0xb00223221b151742,0xec05d8c28140aa84,0x5da1fba7b7797691,0xf60749bb83f7698e,0x2be4618018600002,0x21b367c6c1b18618,0x699a6d97186cb318,0xc00c0cc8b59c0c3,0x440206026246104,0x925327d2699e4f,0x24d23c9499beb4f9]:=by decide +kernel
theorem a19:Q 152 [0x1121a283451651,0x65165184db5bde8a,0xcddb1a28374d68a0,0xd76bb6686eb37516,0xbba8b83ed537a34,0x931d1a576e077597,0x5941b0ca6c3f79b8,0x3f29361fac345b7f,0xcf6cb36b36b3682d,0x921dacd2ab11b36b,0x3682d905dacb7ddb,0xdec88c4745f11c8c,0x479b11e6d901aeed,0x6ddab3a6db5b6dba,0x2bdab3a4c76b6e9b,0x6b653b99eea2ecba,0xda4eb7ed6fde5166,0x9a69b880dd34270c,0x233343669a7339ba,0x684ec6738466682c,0xe67374d84b6c0784,0x666b03ce6f33984c,0xe7098ce69b855683,0x84c6ea0fd6fbb99e,0xf965fad2751fc1fa,0xd17ebb6b9a69a6d2,0xeba68ad584c6690c,0xd35d74d1998e134c,0x6733d79b092fcd8d,0x9a6b84c66b79f1a7,0x1a4d7098e96dc263,0x7506f329bcd47ca4,0xfdf5e68b859ede7c,0xedb60de0dec0b24b,0xbb60de05ec0b0712,0xde7d837817a47816,0x49d23b537437aa7e,0x4de245fc9bb53745,0xf3d3ec4978e76bac,0xa6eb3de8d96ebe5d,0x7cd45fde5178361b,0x89e0de6efe0da283,0x487837b6d910551,0x993b6c8e5487b644,0x1573279fd8e15a23,0x3e466187199ec674,0x8ff52663f607c800,0x1088000041160051,0x218040440002230a,0x8b3030176010c844,0x22890c6443604200,0x44615174511c0546,0x140a1130d7687ee9,0xedde5da47df7d26e,0xe0fdd6eb8aeb1e01,0x18020b73c02090c0,0x2010dc71850550d8,0x402002090c02000,0x104569c0082b300,0x8008000a0a2d4701,0x9fe0100a2cc70080,0xc7700504d0a47028,0x141be9a17f34f66f,0x26d23f9499beb4f9]:=by decide +kernel
theorem a20:Q 160 [0x36c1bc1,0xbdb605124dc1bc0b,0xdb60712e77d0b99f,0x6f48c36088c9cc3,0xf641745f3dfe39e3,0x9b24b2992cf64be7,0x474f725f3517f794,0x5c92190c920b28b0,0xd1499a4321924160,0xa09ae6f829336b0a,0xadccf219a10dc2da,0xa2cec59a161b8a4c,0xd08fdf58688e7ff8,0x2cc29ce617514e7a,0xb2137d84cf613f69,0xcf90709fb7dff427,0xf309f30c38e38c21,0x31584e172f84c670,0x86f18718427084dc,0xaee4f723c21319c2,0xb2dc2d31584cb6c,0x8761784c665b6478,0xf9d88f447413e213,0xc5361379e29b09aa,0xc266355a0c31efbb,0x99efd65fb4bf7de7,0xe7cf3b6db6c0da4d,0x3b6db038971fe11c,0x8f16f022327039b1,0x1938e623d194f30e,0x7bd1e61f474f7d1f,0x3517e43e61f30fb6,0xdb6c082493b6db03,0x8971be443795c886,0xf1cf02232738bce6,0x88cf52e33dc38ce9,0xee33e7474f7a8bdd,0x7f56fc9f451451b5,0x96506890d9461351,0x459a1bacdd4486eb,0x2635daa1d1654ce8,0xe6dd26ba27344c74,0xdb4da6374c68acd6,0x6e2774c7692d8653,0x61a8f949fbeb0f96,0x1f2f33da28a28ba6,0xb20b4436ca309a8a,0x2bb4590592e26886,0xd946119acdc4e8ae,0xd76c82d10db28c23,0x34576e1f4436bb53,0xfa25b35918bb2839,0x58cd9afbd0fee67b,0xafbd55fd49d7df9f,0x7dafbf28d46a251a,0x92494161a8144a23,0x346a2b348a455a97,0x699488a0a29bee89,0x942628ae1aa8cd02,0x690d246bb05061a8,0x1348694eea575435,0x32690e5961a91348,0x7094e1b9c3ec3707,0xe5270faab45c2e17]:=by decide +kernel
theorem a21:Q 168 [0x6180000,0x1860221861861b02,0xc6c1b0bb18000618,0x9811b0080c100bb,0xa346409a1f93c9,0x27b26aae4a4c9f6c,0xfe96f9000186006,0x1808801b26c60061,0x8098177781861b01,0x301860bb023184c0,0x2ec2ee62d8ce4ec9,0xa1f927b26aae4f24,0xa4c9f6c0fec6f9db,0x6c1bc1bd95c55276,0xc1b19c4f06f65de5,0x46643773ec1bc1bd,0x9c5ebb5daa33d88d,0xf936bb76faed66bb,0x41be2dbaf34da74d,0x7a1fdccf74d7aabd,0x35f9f527efb4d7e4,0x61802890c0383630,0xb422cbb5c6961088,0x440040200011053a,0x2804020000275380,0x8a24300ca2b008b4,0x101063b845155384,0x1077d7434ee9edde,0x4074f777977de6a6,0x8dd23591b9d9e89c,0x1b5965968bb15146,0xa44a2524a0b0d251,0x28d4928a02a53456,0x3346c36172fa2552,0x4c1dc46ca6aa7d02,0xea292c3cc219f84f,0x70fa5bc83c3efbec,0x3ce0d82e27837b6d,0xb020926a20b41c4f,0x2e105bb1dd7f837,0xb6c0e25d6fb60412,0x731bd905e773a892,0xca64be497fb75d3d,0xc97c98fde5168944,0xa251292494909591,0x248cd120badd0281,0x4bb40a5da5dcc0a2,0x5566b448a084dcae,0x8984aa3358905a24,0x94a4d0b17e12b120,0xb44aa5d01e850542,0x5624162eb094c920,0xb54a6adcd5e55a7b,0xabcfbe84d16ababc,0x12182430410415db,0xa9d10552576e776d,0xf8c1599ae6f727b9,0x1c121aa6b05d3e0b,0x8fdc6e8aecd0592e,0xc576279a0ba5d768,0x2f547a01c1349be0,0x9cc17479cd76735d,0xba1c32e53e79e69e,0xfcf3efbca2dcfe7b]:=by decide +kernel
theorem a22:Q 176 [0x30c30b40,0x8c616e91806d218e,0xe88e2d0f47000011,0x8b41403d400022,0x1013c7c0b410101,0x68405a01468c5001,0xfa030e3dccf60351,0x80d2603e407ef3ca,0xa748d659659646e0,0x5a2706e2ef5b53cf,0xd249235133594929,0x248d44c5014a9260,0xee21dd2a2988ee18,0xaa260ecb7c96c37f,0x733d96eaae5b4996,0xfdf7d2df230c0000,0xc30090c30046448,0xc360061804081b00,0x8618200100a24640,0x9299342f27f64e4d,0xc94993cd81fd2df2,0xc30c3009003,0x6186c0b012ec0d86,0x1b06c0406080d816,0x364d8046448c0108,0xa24640929927b254,0x64a4c9a6393cd81f,0xdbefa2c618000018,0x6012186186008c89,0x1860301b02c04081,0xb0080c1000805123,0x20494c9b3f93fb25,0x464a4c9e6c0fe96f,0x9000000201000232,0x800001008d92ec00,0x41000232030008c8,0x44220144863021b,0x4685da0890bb34a6,0x69ecd519a93379b0,0x3e0cda63df7d1689,0x44a4922512949095,0x902814bb40a24159,0xa24119a5da5dcc0a,0x2494a4d0958979ba,0x250a0a84ac4c8d1a,0x8d8acca8ce12a8cd,0x625e5e2d95e12846,0x4d17d529ab735546,0xaa4d5e7df7945aaf,0x270410410566090d,0x76f1f44154905c7e,0xe374576682c9f341,0x78baed07e09a4e70,0x4e60bc3d1533aee8,0x6e698c177790ddce,0x698c17839cd76735,0xdbbfc36e53e547ca,0x4f9e7df79e5dee7b]:=by decide +kernel
theorem a23:Q 184 [0x3ae80e9,0xa5da5d15ab898dd4,0x19cce74bb8bb03c5,0x535e2637486c3f18,0xd5ae032d953dd2d,0xaa6bc58603cdb0fc,0x78d38b6d8746729c,0x2d47ca4e8cf83a33,0xa2e167ba33c09d96,0x4476dadb65076b6d,0x941dace2eaed776a,0xcd941da6365074b2,0xd27c5980f88e02ec,0xe6c46acf6686e032,0xa3b203807c01ed6d,0xdadba5876b6f16db,0xeb653e547ca4eb7,0xed6fdadd4df0f4cf,0x198cc966b6da0db6,0x83358cddfee8731a,0xcd6d5768f9ac66f,0xff7fbbfbe86e5bf2,0x9fd0dcd6fe77efb6,0xdb61f729ded477bb,0xdeaf577b45bdfe99,0xe6b35c0e16f37ebc,0x2e170b3d9adc70be,0x4d6fcf77bb9fde6d,0xff85b53da2f0b3d9,0xae8defc7a37c2f97,0xdff26bb9faadd09e,0x6af2d7949ec2f0b3,0xdbeddc6faf71be9d,0xf3ef977c79af91a7,0x8a9e167b7c3d33de,0xff4cf7bbbdbdecef,0x5f81f351fa17bd5e,0x85fb6db605e0d82c,0xe2eedb02f02f02ed,0xd8a6f37b6c0bc0b5,0xdb273d6a6f539376,0xa0f26e979e4dd36b,0xadf6eb3dfacb75d2,0xdd7cfbed19f94514,0x516516516486886c,0x270a28da8b2882d9,0x21a20b09b6d15db2,0xca2c90d121ba8daa,0xaf45941a29ba6d75,0x941ba636506c37db,0xcf7cb2f949b0f06,0xc3e9d47d1636030c,0x61b06c07a3a4f3f,0x1860112061861,0x86c0b1b06c022d44,0xaa46c02030400201,0x448c8125324f64bd,0x3c9519293279f7de,0x51630c30c36058d8,0x3601191230d80006,0x1804800061804481,0xb0080c1000805123,0x204dcc9b9392e325,0x464a4c9e4e7ef28b]:=by decide +kernel
theorem a24:Q 192 [0x2aa9,0xad581ab0c313f158,0xae16a8ccd6aab0c2,0x2b15c0c56a9ac566,0x354866bf1abdd14e,0xacacb0ea8ad5358a,0xd86ac4dcd712f95c,0xcc5789ac5663c5b6,0x6b893c2ca70b51f2,0x93f7da8fa2e167b8,0x5c47c92192432496,0x490cd6d9a8354d6a,0x90c924924d35535a,0xaa8ccd649269aaaa,0x4b54919abbd13e48,0x4cafe4aa48cc26ab,0x55d199ae22e6b10b,0x9ad47ca4fdf6168b,0x35b8cd34d36975d3,0x456ac263348669ae,0xbb09a3354866339a,0x25cd84aee68acd35,0xc2633621e63883e3,0x4e389ae131d2db31,0xf8de65379a8f949f,0xbebcd170b3dbcf90,0x486090c121824304,0x1651441549061fe0,0xba7d931a28345060,0x86c86dbf05e2e0ba,0x5d931a2e0f34c608,0x6c86d3f5486635da,0x23c134ade0aa08cd,0xd6556466632998e8,0x5e63a17f293f7d31,0xa2cd746f2190c966,0xb31c3dd0643358ce,0x1df0e731c37d0643,0x69fab9d10e6bf2e7,0x959c866b853c15c6,0xbe2b735c07dffe20,0xf29f2d47cd77fdf7,0x945bf1e8deaaa03a,0x407480e915aa5b61,0xd283399cce74c6ce,0x70315aa6b2d98ce6,0x4335f8c0687f0196,0xca3e03560fe6b2d8,0xcb6033596d86036,0xd9ae1af0b29c2d47,0xca4fdf6a3e8b859e,0xe170cf04104870c7,0x85f8243049609acd,0x85ba20aa4830af05,0xd3e0bc3c1747a2bb,0x34169b9a0c29d770,0x9f84bc23c1cda308,0x72db94bc121aed0e,0xeadf437826b734ab,0xe5c72ab8303560fe,0x6b39aed5807bf9c4,0xe53e547cf3cf3ef,0xbca2df6ee3198cc9,0x70773598e0de6b35,0x9ac6706782f98dc0,0xe6b6afb4bcd63382,0xbc13e08f03f81bc0,0xbe063571579ae00e,0xfdf0ff94ed6a3b5d,0xaf77bbb5a2df5ee3]:=by decide +kernel
theorem a25:Q 200 [0x1,0x233246649249269a,0xaaaa8cc90d923324,0x66492c99239a6335,0x6a90d0649269aaa,0xa4b5466486c67139,0x1fc8dc909979c954,0x664a6c671309aacd,0x65335e8bcd6a3bdd,0xef57ab85a2cd71df,0xd86c361b0586c86,0x43198cc361b0582c,0x87457218ce45e43a,0x2f82c864319b61db,0x72274d98bd370b41,0xd0ca743a67ded477,0xbbdd2df577b45aa6,0xb54d6aaaaab0c22b,0x158acd6a8cc566b5,0x466a9ad535ab0356,0x43f0bce190b8acd6,0x6b159ae174b75558,0x61158ae062b35aa3,0x335c83c566b6df2a,0x8cd63e8d756565d7,0x54566b5640e6b8ff,0x8ae3ee838f7aa339,0x5ccc566bc63ce6b8,0xef84e3ae838e7aa4,0xb55c2d0743199ec6,0x6e3198cc966b31c7,0x1cd66b35d0c67131,0x99ec6746f259ee37,0xee3319ee36f4cf35,0xc6bcd713f19aea6f,0x4b7793babcc6e173,0x5b5fecee6bab3c69,0xf919c4d62e8cf363,0x989fe7038cfc65e3,0x1f18719d53c6ce2b,0xf8bfc5de2df16725,0xd15e1743a1824321,0x820b28a20aa4820a,0x289a086cd04860ac,0xc18afa2834506698,0xc10d90e26698c919,0xaed18e09a5a70550,0x466eb2eb2333194c,0xc6a331f3ca4fdf4c,0x68b359ec18ab8243,0x65b68a0d14182435,0x4d6090c12190c105,0x94514182a9ac9041,0x4513410d9a090d61,0xe8bf04d2cf82a823,0x37597591998e85e6,0x311398f18fca4fdf,0x4c68b359ed966d65,0x941a0ed6613576bb,0xb59b506c90e96607,0x4b26311ac1d9b5b6,0x23cd80cb2ec80cd3,0x1d36d36b6e961dab,0x3a4c6692eb65379a,0x8f949d6f075b8a7d,0x6d16f33da2434507,0x6c51d121b2db4507,0x9ad141a28b28b28,0x341b2db46189f9af,0x1f753b28ba8b51dd,0x461ef6abfd1a4b1e,0x8d30b7837bacbaca,0xd87eb0c43fca8f9,0x49b0fd61d4dfae7b]:=by decide +kernel
theorem a26:Q 208 [0x1b60de,0xde0de0dec082493,0x8361baa7e0de0d86,0xf06f6071243da5bf,0x816090c1219233c1,0xbcf37c0b0486090c,0x919e0daed23f8b78,0xe688cca633aaf8ce,0x85e33a17f293f7da,0x6ba2c91992332492,0x4934d5555466486c,0x919924324964cb5c,0xd319b2cf54364324,0x934d5550dad3d22e,0x484cbde4aa332536,0x338984d56a8cdd41,0x8ce266b299aedee6,0xb51f35dff7d85a2c,0xd720f0d86c361b05,0x86c8643198cc36db,0x70d82c1643058ce5,0x8e1b95f82c864319,0x86d68e90f4d98dd3,0x637741d0ca743c13,0xf2d47cd77fdf7945,0xa25129224919a251,0x2894a484ac8140a2,0x4919a24195ba2492,0x5a24194ba3563302,0x8944a2512949a12b,0x129b44cabe54e891,0x4909977d128959fa,0x41d122821325a261,0x2a8cc51dc255a4a6,0xd529ab735546af2a,0xf3efad345ab207db,0x6c1b91d53f06f02f,0x2c1649776c1b05c,0x4f02f02c378160e2,0x653fb48f02f48f02,0xc1649d6a6db7457c,0x9bc5364ff27be4dd,0xa9ba2fa3ff26f14d,0x92f26ce76baca6eb,0xfde8d46ebe5d7cd4,0x5fde51648cc91992,0x4924b24d35555519,0x921b246648cc9259,0x329734c66ca3d505,0x8cc924d3555496a8,0xcc90d8ce2728793f,0x921393b921355aa3,0x3750633899aca66b,0xda79ad476bb5eef7,0x70b459ae3fe1b0d8,0x6c360ba2b82c8643,0x198cc361b05d15c1,0x643058ce4de0b918,0x2c864319b63e8bf2,0x674dc97e4ae9b1b7,0xd17e8653a1e63ed6,0xa3b5daf77bbb5a2d,0x3a9d49244a351a8d,0x92c75229d4ca11a5,0x5a26925a35941a36,0x96da35941ca8b292,0x251a8d46c9518ea4,0x5d41a927a252cdd1,0x3ad2a3aad7507a84,0xf555ea13d5571d54,0x67894f1b9e2a3e52,0x78fb8fb33a9e31e7]:=by decide +kernel
theorem a27:Q 216 [0x10412,0x1824304165144154,0x90414513410d9a48,0x6c860acc1987a283,0x4506698c10d90e26,0x698c90d8cea9ebb4,0xa7826983c154119b,0xacbae8ccc65331a8,0xcc7cf293f7d31a2c,0xd67b0486090c1041,0x59451055241cd82,0xeb765b60acd14182,0x1b21820b289a086c,0x86d775486090d769,0x4704d2582a823375,0x95591998ca663a17,0x98f26fca4fdf4c68,0xb35d1bc92447688d,0xb76a0c47688ed549,0x5daec46b35d90d77,0x69cd77635492588d,0x27e2301981c46032,0x4364b11b6c474370,0x19ac47232180cd64,0x82c67130188c0623,0x25c0ca70351f2938,0x1d31fdf7d68b819e,0xd1248cd128944a49,0x252425644a2512ab,0x35a24524265df44a,0x50289251aa19814,0x9293425624168942,0x828984ac482c5961,0x2912416a94d5e55b,0x9aaa357955fa1345,0xab1bf048730797f8,0x2430410413456882,0xa92090c175baee5e,0xedbf182b3465de5b,0x7297824304145766,0x82d6f34196baed26,0xe09a4b05e6a8cc19,0x4b9cd76aaae48e22,0xf29f3cf2a3e79f7d,0xe51721f71b2c88ed,0xb59b506ca0ed6613,0x576bbb59b506c90e,0x9660749a6311adbc,0x476b6c479b0197fd,0x9019a63a6da694db,0x6e961dadb59d2c33,0x5664b89d6ca6f351,0xf293ade0eb74c7ad,0xa2de67b44a351a8d,0x4924a484a05128d5,0x8a24509c551a9156,0xa851aecc8a4949a1,0xab1a0b50a15d50d5,0x8d058b2c30d489a4,0x384a70fb0dce1518,0x4d270fa13a9c31b7,0x45068a0d146d6594,0x5946135121a2b3b6,0x5ce8acd96da2435d,0xaed945d45acf0a32,0xcfb56ce8d25f7469,0xc651eeb2838506ca,0xd865361fbca8f94,0x9b0fd61d4e42f4cf]:=by decide +kernel
theorem a28:Q 224 [0xb05a6d369b,0x5acc864b9afc8c1,0x69ba2b82d660b2ef,0x94bc172305e6c86e,0xb9abcd3e8be97f4d,0x941d372579a3a0c4,0x7e53b9fef951f3cf,0xbef28bdb06f06f6d,0x810492706f06f06f,0x6c082490f699fe05,0x8243048648cf06f6,0x416093836cae9f3,0xb8d446653199ec67,0x42f19f4ff94998f0,0x74d745edb6d81783,0x60b24bbb6c0bc0bc,0xbb537b1973ed817,0xa47816236407ad4d,0xe0dd3ad4db6e8af9,0x37498f26e9b5b6eb,0x29bacf751765bad2,0x6ebf6b7ef353861c,0x4578c2131584e135,0x84c67086f1871842,0x6db8426db8416131,0x9b6fc7082e88f0ca,0xc561369b65c26336,0x9ccde66b9fc42663,0xfc42663c5361355a,0xe161331aad070b8,0x9d47df773a67f2a3,0xe52751ff6a3e8ba8,0xff4c6180c00c3000,0x2430c30d31186c00,0xc0a340002030c110,0xa3461820802494c,0x9f49a6792a327925,0x266fa13a99248cc9,0x259269b31755535a,0xa486c66490c92192,0xdb2665e6a0cd41aa,0x6b54364354d6486c,0x671324934d5550da,0xa48cd70e96724266,0x1f25524661355aae,0x8ccd65335cc9cd6a,0x3e527efb0b459acf,0x6490c921924b2486,0x6b6cd41aa6b54864,0x9249269aaaaa8cc9,0x24934d5550daa48c,0xd6fe95f242661725,0x524661355aae8ccd,0x77335dc9cd6a3e52,0x7efb0b459adc68d2,0x4669135068946a98,0xfa265158a2b86aa3,0x3409a43469b31746,0xa49235d908b0d84c,0x68148a455a856994,0x88a0a292505061a8,0x1348696eea575435,0x32690e5961a91348,0x70fb088de1b9c2a3,0xe5270faaba9c31c7]:=by decide +kernel
theorem a29:Q 232 [0x6d837837b6c082,0x493837837837b607,0x1243d937816090f0,0x2c919e0de0de0412,0x706d905e39e39a23,0x3298ccf633a178cf,0xede4b49fbed35d17,0x837816882d0713c0,0xb84173af9cbe0ded,0xb6c08249bb60586c,0x1c4cc1f6c0824e64,0x179dc0b75125f24b,0x2992ff6eb5192f93,0x1fbca2c361b0d86c,0x160b2190c66330d8,0x6c160b2182c672ff,0xdc8c1643218cc37,0x45f4c7a6cc8e9b31,0xa0e8653a19eeacea,0x3e527efbca2d1a6c,0xedd138368dc0b596,0x5965a2301449a334,0x4a35249490d25128,0xd14d158cd1b0d866,0xfe89491a4c501494,0x914a6a88d82c3cc2,0x24f87d87f78d55e1,0xf457ec3ce0d82e27,0x837b6db020926e0d,0xe05c20b9d3ce3f06,0xf6c0b0d838997bed,0x81049cc82f3b816e,0xa24b2992f925fedd,0x6a325f263f7945c8,0x619d7c8649241451,0x41868a4c3616e432,0xc2ab9d3c86684172,0x4855160a4a32ef98,0x525195bcd20a28a4,0xcc29334339fd6182,0xbb3420b15d9a1058,0xaeca88aeca884df6,0x13f427fb69d55c27,0xeaafd09f213e702c,0x17397c0bdb6d8104,0x93748f02d105a0e7,0x1f817b60586c1c4c,0xbbf6c0824e9c3b20,0xbcee05ba892ca64b,0xe497fb75a8c97c98,0xfde5170c38e38c21,0x31584d670cdfc263,0x384678c38bce109c,0x2132ef96dca5f082,0xc26332dbf8e10596,0xe1698ac26eb2db69,0xc26332dcdde6df36,0x7a23a61f109941f1,0x4dacc26f3c53725f,0x8984c6feab4184cc,0x6ab41891df773fdf,0xb557f7df7de79e79]:=by decide +kernel
theorem a30:Q 240 [0x2086c10486ccf7c1,0x1582430414414413,0x662e0820a20a2430,0x4d31aaf4745104d0,0x595eb82eb26a263b,0x9b98cf6639ebf2a3,0xe52663f79a9e4ded,0xb60de05e0ddace2e,0xb776db02f02ed671,0xcdb3b605e9e796d9,0xc4076a6d79e9bfd4,0xd29bb5076ace979d,0x24ba6d75895dd67b,0xf596eba5baf9f7da,0x33fcd145146d4594,0x486c90d10d84e145,0x16516516486882dd,0x6da2bb5db28b2434,0x486eb4ed5e3a2ca0,0xd14dd2bb75568374,0xc7898d86fb619ef9,0x65f29361e0d87d3a,0x8fa2c919921b2490,0xdba9b26154864926,0x9aa9aa9ac924934d,0x55554664bcfcd555,0x5495dfa6bdd84984,0x566b7d9acf66b9e3,0xfb557f741fefa6bd,0x8fed837837b6c0a2,0x49b837817b605e07,0x1330fd837816c82d,0x713c0b8677f837a,0x4781449cc82e8be9,0xa7c73c0b39b24b29,0x92cf64be746cb25f,0x3517f7945edb6d81,0x78360b24bbb6c0bc,0xbc1b07139bdb02f,0x48f06c1649d6a6f5,0x3815d7e4d9233c9b,0xa6d7594dd67be546,0xeb49baecffefb467,0x45820820820a28a2,0x4304366aa0820828,0xa20b4486086cd6da,0x20828a2434486086,0xcd46d5db828aebc1,0x4dd20bac9a336506,0x632998cf66351f29,0x361e0cc7577a8fa2,0xc924924924d35555,0x519921b248649249,0xa6aa835436a8cd07,0xe3243649269aaaa1,0xb35aa3324363389d,0x11d32e484cc9e4aa,0x3325361355aa3375,0x66b299aff66b51f,0x293f7d85a2cd76d7]:=by decide +kernel
theorem a31:Q 248 [0x1,0x98ce8743198ce7ee,0x4babf8ccc6639eb9,0xacd73c735d0ea6e3,0x31992c9663259ae6,0x4e3335d0ea6ef4f2,0x598cc66b199aeace,0x3389afdd3feeb33f,0xbae0741f19d53de6,0xc379d2dc9745785d,0x5cc7e3246649249,0x249a6aaa8cd51992,0x1b24924934d54d6a,0x86d5199afc6486c9,0x24d3555436a8cc90,0xdafbd3ee484ccee4,0xaa3325361355aa33,0x75066b299adc66b5,0x1f293f7d85a2cd74,0xfdb06f06f6c0bc0,0xa249b837817b6c0e,0x262bfb06f02d905a,0xe278170d01f06f4,0x8f028939905d17d3,0xdfa1c73649653259,0xec97ce8d964be6a2,0xfef28bd3ffdb6c1b,0xc0bc1b05927474ed,0xb605e0d83898abed,0x817a478360b24eb6,0x47a9c0b6ed599233,0xceba6dd1899ee67b,0xd1a8f4693d1d9feb,0x7ef28bd837a7ff81,0x4864e0dedb03891,0x9ec1bdb020923327,0x604127329e7c2bc6,0xa233298ccf6339fb,0x8cf18fca4cc7ef28,0xb198cc66332592cc,0x663a1d59cd66b35d,0xea6e331992c9663,0x259ae29e3335d0c6,0x713a8b92cc66335b,0x75cd756719c4eb6b,0xe775999dd7039f78,0xcea9ef361bce96fe,0x385cf9cc7e3667be,0xcdacdac90ed05b24,0x3b566cd35b5588d9,0xb5921da0b64176b3,0x31f8a3b22365dae2,0x39188f36236406dc,0x7b5b76ace932fdb6,0xb6db7457b567498e,0xd6dd36d6c4bf733d,0xf2cbada4eb7ed6fd,0xe6a6aaaaab8aa131,0x58ad5198ac66a86d,0x5561845708adb6a8,0xac66a86e88f08ac5,0x62b54362b19aa1b9,0x9af7f109aa1331aa,0x9b09aad061331aad,0x70b7dc2cf7ca8f9,0x49d47fd85a2e17d3]:=by decide +kernel
theorem a32:R 256 1 (p [0x60d82,0xe27837b6d8169bc0,0x8249b83781783781,0x6882d0713c0b8684,0xf837b605e071332f,0xdb020939905e7702,0xdd44965325f24b3d,0xbad464be4c7ef28b])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32)))))))
end Cp11u2d2
namespace Cp11u2d1
def R:=m8 B p11u2d1 p11u2d2 257 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d1 i n:=f4 Cp11u2d2.safe ok
theorem a0:Q 0 [0x105c8,0x1ea1f203a0fdb683,0xf1ffb6c7ee83ff1b,0x6fc75b1f7a87c7ce,0x3df70f8f5c79edb1,0xe38effc63b71d78e,0x9c73e39750fa87c7,0x1ea1f1c3ab7c6fea,0x1f1bba87c6de8f71,0xb3a0fd2ee9770bfa,0xfc1be0d741f823c,0x6be0c741f8d5c05e,0x53b99ef965f293f7,0xdf7de6a634f1a38c,0xfc66e97741b8cbc6,0x4e95f18f8c5c61e3,0x717f8bdc5de2e71,0x6f8b5c59e2c715f8,0xadc55e2a714f85dd,0x2ee297147809ca77,0x33df2a3e527efbca,0x2d369b91c8e4692f,0x4dc4e469bcdacdd6,0xc3c5a6e4692f4da0,0xde469bcda6c50e27,0xf4de2d51e9b5abe2,0xd37db59e8c4ee847,0x137c8d25e83f4bba,0x5dd08f23f5a05d64,0xe53b99ef965ac9f9,0x593f2fcff7945899,0xc4be257127a11de6,0x24711ffade7eba1b,0xce26237117889c43,0xe217107881c3fe1f,0x70f7bcc3cf430ef8,0x75c39e1c70df86dc,0x35e1a7f5d0c33e19,0x70c7861c2fe17742,0x3a11d2eeaf706782,0x1c2de0c70b3a8bc0,0x3efbb99efd65fb4b,0xf7de7e7cf29b4dc8,0xe4723497c67df8e9,0xb89c8d379b6dbac9,0x78b4dc8d25eb5766,0x7a6e27234d857f36,0x9b81a9fd378b547a,0x6e278b4df6d5bfa3,0xd1a0fd2eea2f667c,0x8d25e83f4bbc8d08,0xe97757bfad07eb27,0x29dccf7ca8d64fca,0xc9d27efae174598c,0xc61570a7a3fe16c3,0x31a3fe16f3a198e2,0x61473184fc26ec33,0x184bc24f0b79d0cc,0x611f08b843c20e9f,0x707f83dde7430778,0x39c1be0d7f5833fd,0x6f306382fd2ee8ff,0x517a25c02efbb99e,0xf965f293f707ca2f,0xa7d341a0d02e836d,0xa0db683741f8db68,0x361c2d6be8305ba0,0xdb683757bb33d071,0x36da0fc60af053a0,0xd43ea1f56fad5d06,0xa7f56fa0d57e09f4,0x1f825d02e92f41f8,0x23d02e08741fa3fd,0x45e89763f94ee67b,0xe547ca4d8ffcb1ff,0xde54cf4329d0d60e,0x94729a51c0fe95f8,0xd3d0d76e89729a25,0xc0ee9178d7a45c0d,0xec77a1a57c0ce897,0x44b817c0af4348b8,0x13e87c811c07ebf7,0x5fbad9c06eb67e68,0x6b47017809d64e01,0xf593a45d76e9477e,0x3805d8febff007a5,0x7f96df801d12f18f]:=by decide +kernel
theorem a1:Q 8 [0x32,0xf995d5efe3327991,0xd45fe331f98dcb0e,0x54728b93fc9ce46f,0x23398bcc4e61f1cf,0x8b7c4fe1f70f7a9f,0xcc2e60f303849c14,0xe5ff2fb97bc0ae53,0xe547ca4fdf794597,0x9cf61b8986e261b0,0xd86c360b0d90c866,0xb1986d51e1b89a6c,0xbbe1b89a0cbae1b8,0x986c369b05a0c166,0xb89f8cafe0b8190c,0xd61b1cb8b5d36f34,0xdc2d07437dd0f9a1,0x9efd49bfa93f7d48,0xbf25cf2e3e2e478b,0x91e2d06f23497a87,0xcb7fa32dbe2cb5e5,0xa791e2d06e59f899,0x65dc3e58f2c395ff,0x1652728ff6d43fa3,0x21ba87c59f8b0e7e,0x2fb637750fabdf47,0x432bb95bc22ea1f0,0x2394ee67be547ca4,0xf9e7df79e4160b05,0xc4c17134dc8d360b,0x59959c9655f05c4c,0x16557c582d360b59,0x82ca9e54705a87ca,0x7ea2f66782d6ae53,0x729782e278b29394,0x7fb6a1fd190bc84e,0xa1f1638e3c57e9b0,0xe3a6c21ea1f01f94,0xee67be79e51afcf3,0xefbca2c86432190d,0x679b41a05d07e321,0xc4cc7032190d679b,0x41a05d07e321c4cc,0x651781f6fb6b5f57,0xbad5cc68b750f8e1,0xfb6b5f1bbf6d2ee1,0xbfed841d5be63a1a,0x75ca1ebf729dccf6,0xbf751f293f7d5fbf,0x3cf2432190e2643f,0x1acc868321a0c866,0x38190e264341bf6c,0x868321a0c8650727,0xf90d5be4f721ad5d,0x3ee4ef21a9fd43ea,0x1f5afabdd6ae94f2,0xfab7c6feb30dbab,0x7d3ee835fb94ee67,0xb5fbfbcab9f949af,0xdfde51633198cc66,0x4b7598ec66b359ae,0x8633898cc664b759,0x8ec66b2739acd694,0x719c4f47a331a53d,0x16e9474a3a3dc54f,0xa30d7e8cd743d193,0x7c1feabf35d0d57e,0xa2f5b394ee67b5b3,0xa8f949fbef28b5b3,0xf21b0d86e261b26b,0x86c3694f75933c98,0xe8b77586c97e4b72,0x5786e261b0d929c9,0x3e497247921c8fe4,0x77237919c3645f22,0xb86e2644f22390fd,0x4fe437217909d16e,0x41f45ba51d28e367,0x14f89dc34fa307b8,0x27c06e81f4539ef9,0xe7d437fa93f7de79]:=by decide +kernel
theorem a2:Q 16 [0x674389b33c6,0x71325aa3c964d761,0x9edc6713859ebcd7,0xe3199e9c664b2598,0xc666b359ae874325,0x8ccc6767359acd7e,0x31996dcabf03819a,0xdd63ef18fb0de64b,0x85c2d22fca45c0df,0x733dfa937f527efa,0x917e4361b0d86c36,0x92f0dc4c161b21e6,0xc664b0dc4d25e0b9,0x190ce3e3337f86f1,0x78b21f6c661b05a0,0xdf1679f21f8fb6a7,0xf19a51c3694750f8,0xc5f16237c5851d6b,0xec7729a29cf6c775,0x1b1df9e527efbca2,0xc37130dc4c361b0d,0x86c161b2190c6633,0x4d9e5c16557219e3,0xc16837199e1c3713,0xdc4d25e0b0590c1,0x63337b86cb5e0b21,0x90c661b2538f9c61,0xe9b117a6cc683a19,0x4e8680fa1fef968b,0xf293f7de5160b058,0x2c169b4da6d06e0b,0x89acd064b3182c16,0x9b41ba0dd669b259,0xbbd365a74da6d06e,0xb3bfacd064b24f8,0xf7c60f23113c8d67,0xe391abdc974391a5,0x7c27e0b74af94d2b,0xe7be547ca4d2be8a,0x7f7de5160b899ddc,0xede0b8982c169b4d,0xa6c16b32192cecf2,0x354782caae833afa,0x8bd99e0b41b9d5ce,0x9e74739f82e27230,0x5a6d06e8375982cd,0xce6df05c8c179b21,0xbac92ee1f17fa6c4,0x3e9b0af84dd06067,0x29f3cdcff7ca8f9e,0x7df794590c864321,0xacc868341a0fc643,0x8998cd64321acd66,0x83f1a0dcc66d7419,0x65d668341a0fc643,0x39b98c91e3d71e7e,0x6d07e3cda5dc42f9,0xb61b6cc7436da25d,0x12e5344b9ef951f2,0x93f706897453f28b,0x5c4c17130582d36,0x434d82d6643259af,0x36a8f05a0dd3672f,0x5a0de1672705c4c,0xe3e0b4d82d07e341,0xb9b3cd8e0b70f82d,0x2e43b1921db63c7,0x4d883d366341f8d1,0x2e5344bfb73457f2,0xa3e526897f79a98c,0xce2e333878cc664b,0x3598ce0e6b359ae8,0x633898ccdfe3337b,0x92cdde6e736f98cd,0xae6cf3639ae27e32,0xc7953cc65073591f,0xc8ee6b4a38ccd7e6,0xb73578e9c5ce2871,0x387fe066ba19a9c,0xd3e69734784bc15e,0x6ba19a1d45e67f33,0xb817ca773b9f2a3e,0x527efbca2ccde667]:=by decide +kernel
theorem a3:R 24 6 (p [0x1b89c4c361b3e,0xf82d06e1b2190cf7,0xe33199e9c361b058,0x2c860b199c5c361b,0x49786d25e0b41b82,0xd00e43f190fc633a,0x18ce865cf0590c86,0x330d905c69e9b133,0xa6cc683a194e867b,0xa19fff951f293f7d,0xe5161b54786e260b,0x41b86e2643f186e2,0x6333fb86e261b89c,0x4c361b0586c86431,0x98cc361b0582c860,0xb199c3c365c70590,0xc86330d903c68e9b,0x12fa6cc683a1dce8,0x6b07a1b8f951f293,0xf7de5161b0d86d25,0xea8f0586c86b3199,0x2c361b0da4bc3713,0x5a6c869b19997c3,0x78b4d90d66330d82,0xd06e9b3f790fc6b3,0x53f8ce864b4a3a87,0xc67f2312bc8c2ae8,0x174a394d28e7b63b,0xa8d28fcf293f7de5,0x161b8986e27233f3,0x86e264351790fc63,0x34a386c9ae1b3ef8,0x6c3692f54782c364,0x3218cd28e4b0d86c,0x169b2190c666570d,0xc8e4643218cc3640,0x719bc8c49f230a7a,0xd28e80f4a381fd1,0x4e7b4a3b29f949fb,0xef28b2190c864359,0xacd07e353f98cd64,0x321acd668359a0fc,0x6438998cc9e4350f,0xacd068341f8c86a8,0xf31933d07e3ffcda,0xfc79b4bb891f36c,0x36d98e86f344ba25,0xca68973df2a3e526,0xc7fc1a25cfafca2c,0x871321c4f36a8f21,0xf8db67cf21c4e167,0xc721f8c867bf21ac,0xc868321a0fc6a7f3,0x1a25cd79b21a0c86,0x83219c1cc8e432df,0x959d02e43b1931db,0x63f75988fdb66341,0xa25fd44b81dee67b,0xe547ca4d12fef353])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R:=m8 B p11u2d0 p11u2d1 30 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j8 p11u2d0 i n:=f4 Cp11u2d1.safe ok
theorem a0:R 0 1 (p [0xef0e70d,0xf0d7a6f5b70cf0c7,0x49f0bf0b70af0a70,0x9f09708f08707f07,0x706f06705f05704f,0x4703f03702f0270,0x1f01700f00729dcc,0xf7ca8f949fbef28b])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp11u2d0
theorem close11u2:¬c2 full b4 (b7.s0 11 2):=Cp11u2d0.safe 0 _ (by decide +kernel)
end w2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14:Circuit:=⟨[⟨.and,[0,4]⟩,⟨.and,[1,2]⟩,⟨.or,[0,3]⟩,⟨.not,[6]⟩,⟨.or,[5,9]⟩,⟨.or,[6,7]⟩,⟨.or,[0,5]⟩,⟨.and,[2,12]⟩,⟨.and,[8,10]⟩,⟨.and,[11,14]⟩,⟨.or,[11,13]⟩,⟨.or,[3,16]⟩,⟨.not,[15]⟩,⟨.and,[17,18]⟩],19⟩
theorem upper14:HasCircuitSize 6 (fun x:Fin 6->Bool=>(1535797226422026080 : ℕ).testBit (tableIndex x)) 14 :=
 ⟨witness14,by simp [witness14,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_128103__k14
open PEqualNP.Outside.V_meta_128103__k14 in
theorem PEqualNP.Outside.V_meta_128103__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1535797226422026080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1535797226422026080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
