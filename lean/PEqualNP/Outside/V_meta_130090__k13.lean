import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130090__k13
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
def b4:Nat:=14757450822959696394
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
   have cert:c4.g2 (p6 7 u).words 49 (p6 7 u).bin=true:=by
    change c4.g2 h5 49 7=true;decide +kernel
   exact c4.n2 cert ⟨b,u,by change b<=7; omega,by rfl,run⟩
 · have bound:=n1 (r:=1) (xs:=[33,41,57]) run (by decide +kernel)
   have two:d5 b4 1 [33,41,57]=2:=by decide +kernel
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
 let u:=Nat.land code 7;let xs:=c8 h5 (Nat.land (Nat.shiftRight code 3) 63)++jk dict 5 (Nat.shiftRight code 9)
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
def B:gb:=⟨[],(N (N (f8 0x43 0x223 0 0 0 0 0 0) (f8 0x103 0x10f 0 0 0 0 0 0) (f8 0x23cb040 0x8f 0 0 0 0 0 0) (f8 0x4b 0x31ce388 0 0 0 0 0 0) (f8 0x1b 0x1ca1840 0 0 0 0 0 0) (f8 0xc7 0x9b 0 0 0 0 0 0) (f8 0xa69840 0x215d544 0 0 0 0 0 0) (f8 0x3145924 0x5b 0 0 0 0 0 0)) (N (f8 0x83 0x3db6590 0 0 0 0 0 0) (f8 0x143 0xd3 0 0 0 0 0 0) (f8 0x33 0xab 0 0 0 0 0 0) (f8 0x10b 0xd 0 0 0 0 0 0) (f8 0xdb6590 0x235d544 0 0 0 0 0 0) (f8 0x1545924 0x11b 0 0 0 0 0 0) (f8 0x163 0x21a0c78 0 0 0 0 0 0) (f8 0xf 0x6b 0 0 0 0 0 0)) (N (f8 0x7 0x39a6104 0 0 0 0 0 0) (f8 0xd25840 0x2183040 0 0 0 0 0 0) (f8 0x87 0x133 0 0 0 0 0 0) (f8 0x303 0x4f 0 0 0 0 0 0) (f8 0xa3 0x23cf144 0 0 0 0 0 0) (f8 0x403 0x141 0 0 0 0 0 0) (f8 0x70c248 0x21cf144 0 0 0 0 0 0) (f8 0x155c70c 0x85 0 0 0 0 0 0)) (N (f8 0xb 0xd24840 0 0 0 0 0 0) (f8 0x39a6180 0x61 0 0 0 0 0 0) (f8 0x20b 0x14b 0 0 0 0 0 0) (f8 0xe3 0x3b 0 0 0 0 0 0) (f8 0x187 0x1f 0 0 0 0 0 0) (f8 0x213 0x153 0 0 0 0 0 0) (f8 0x17 0x31a4504 0 0 0 0 0 0) (f8 0xa7 0x127 0 0 0 0 0 0)) (N (f8 0x183 0x825944 0 0 0 0 0 0) (f8 0x23 0xc1 0 0 0 0 0 0) (f8 0x47 0x759440 0 0 0 0 0 0) (f8 0x27 0xa1 0 0 0 0 0 0) (f8 0x123 0x2d 0 0 0 0 0 0) (f8 0x2b 0x30b 0 0 0 0 0 0) (f8 0x207 0x31a6104 0 0 0 0 0 0) (L 0x147)) (N (f8 0x3db4d24 0x1a3 0 0 0 0 0 0) (f8 0x63 0x117 0 0 0 0 0 0) (f8 0x203 0x1841480 0 0 0 0 0 0) (f8 0x659440 0xe69840 0 0 0 0 0 0) (f8 0x25b4d24 0x35 0 0 0 0 0 0) (f8 0x18b 0x313 0 0 0 0 0 0) (f8 0x53 0x3459440 0 0 0 0 0 0) (L 0x1841458)) (N (f8 0x13 0x2590504 0 0 0 0 0 0) (f8 0x107 0x121 0 0 0 0 0 0) (f8 0x8b 0x23a8e78 0 0 0 0 0 0) (f8 0x1840004 0x1924ca0 0 0 0 0 0 0) (f8 0x243 0x77 0 0 0 0 0 0) (f8 0xb3 0x1546104 0 0 0 0 0 0) (f8 0x67 0x3490404 0 0 0 0 0 0) (L 0x193)) (N (f8 0xc3 0x1443080 0 0 0 0 0 0) (f8 0x283 0xe59440 0 0 0 0 0 0) (f8 0x1c3 0x30821a4 0 0 0 0 0 0) (f8 0x2591440 0x1924cb0 0 0 0 0 0 0) (f8 0x93 0x91 0 0 0 0 0 0) (f8 0x113 0x1944504 0 0 0 0 0 0) (f8 0xd248a0 0x3490504 0 0 0 0 0 0) (L 0xcb)))⟩
def E:T8:=(N (N (f8 0xfffffffff0f0f0f0 0xffffff55ffff0000 0xffaaaaaaffaaaaaa 0xeeeeeeee00000000 0xffff0000aaaa0000 0xfffffffff0f0fafa 0 0) (f8 0xffffffff 0xf0f0a0a0f0f0a0a0 0x555555555f5f5f5f 0xffffffff0000f0f0 0xffffffffccccffff 0 0 0) (f8 0x3333000033330000 0xf0f00000f0f00000 0xaa0000ffff 0x55550000ffff 0xaaaa0000a0a0 0 0 0) (f8 0xffffff00ffffff00 0xaa00aaaaaaaaaa 0xffffff00000000 0xffaa0000aaaa 0xffff0505ffff 0 0 0) (f8 0xff00ff00ff000000 0xcc00cc00cc00cc00 0xff88ffaaff88ffaa 0x505ffff0505ffff 0xf000f000f0f0f0f 0 0 0) (f8 0xffff 0xff00ff00ffffffff 0xffffffffc0c0c0c0 0x8888ffff8888ffff 0xcccceeeeccccecec 0 0 0) (f8 0xfffffffffff0f0f0 0xff00ffffffffff 0xffff00005555 0xcccceecccccceecc 0xf0fffffff0f0f0f0 0 0 0) (f8 0xffffff00ff00ff00 0xaaaaaaaa0000aaaa 0xaaaaaaaaaaaa0000 0xfafa0000fafa0000 0xfffff0f0ffff0000 0 0 0)) (N (f8 0xffff0000ffff 0xffffffffaaaa0000 0xffaaffaaaaaaaaaa 0xfafafafa00000000 0xffff5555ffffffff 0xfffffffffcfcffff 0 0) (f8 0xffffffffff00ff00 0xffccffccffccffcc 0xf0f0f0f0ffffffff 0xffffffff0000ff00 0xffffffffff00aa00 0 0 0) (f8 0xaaaaaaaa00000000 0xf0f0f0f000000000 0xff0000ffff 0x777700007777 0xaaaa000aaaaa 0 0 0) (f8 0xffffffffcccc0000 0xffaaaa00ffaaaa 0xaa00aaaaaa00aaaa 0xffaa0000ffaa 0xffff0f0f0000 0 0 0) (f8 0x333300003333 0xcccccc00cccccc00 0xffcc0000ffcc0000 0x1111ffff1111ffff 0x11111111ffffffff 0 0 0) (f8 0xffffff00ffffff 0xfff0f0f0fff0f0f0 0xffffffffcc00cc00 0xa8a8aaaaa8a8aaaa 0xccccffffc0c0f0f0 0 0 0) (f8 0xccccffffcccc0000 0xffffff00fff0ff00 0xffff0000ff00 0xcccceeeecccccccc 0xffccffffff00ff00 0 0 0) (f8 0xffffff00ffff0000 0xaaaaffff00000000 0xcc00ff00cc00ff00 0xfcfcffff00000000 0xffffff0000000000 0 0 0)) (N (f8 0xccccffffccccffff 0xffff00aaffff00aa 0xffaaffaaff00ff00 0xffaaffaa00000000 0xffff8888ffff8888 0xffffffffffaaaaaa 0 0) (f8 0x5555555555555555 0xfff0fff0fff0fff0 0xf0fff0fff0f0f0f0 0xaa0000aaaa 0xccccffff 0 0 0) (f8 0x8888aaaa8888aaaa 0xfcfcf0f0fcfcf0f0 0xff00ff00ff00 0x888800008888 0xf0f0f0f0f0f0 0 0 0) (f8 0xffffffffff000000 0xf0f0f0f00000000 0xbbbbaaaabbbbaaaa 0xffcc0000ffcc 0xffff3333ffff 0 0 0) (f8 0xff00aa00ff00aa00 0xeeeeeeeeeeeeeeee 0xfff0fff0f0f0f0f0 0x3333111133331111 0x33330000ffffffff 0 0 0) (f8 0x55555555ffffffff 0xfff0ff00fff0ff00 0xfffffffff000f000 0xaa88aaaaaa88aaaa 0xccccffffc0c0ffff 0 0 0) (f8 0xff00ffaaff00ffaa 0xfffffffffffff0f0 0xffff00ffffff 0xccccffff0000ffff 0xffff0000cccc0000 0 0 0) (f8 0xfffffffff0f00000 0xccccc0c0ccccc0c0 0xcccc0000ccccffff 0xfcfcfffff0f0f0f0 0xffffff00fffff000 0 0 0)) (N (f8 0xaaaa0000aaaa 0xffffffff0000ffff 0xffffaaaaffff0000 0xffaaffaafaaafaaa 0xffffc0c0ffffc0c0 0 0 0) (f8 0xff00ff00ff00ff 0xffff0000f0f00000 0xff00ff00f000f000 0xaaa00000aaa 0xaa00000aaa 0 0 0) (f8 0xaaaa0000aaaa0000 0xffffaaaaff00aa00 0xffff000fffff 0xa0a00000a0a0 0xff000f00ff00 0 0 0) (f8 0xff000000ff00 0x5555ffff00000000 0xcccc4444cccc4444 0xffff5555ffff 0xffffffff0000 0 0 0) (f8 0xaa00aa00aa00aa00 0xf000f000f000f000 0xffff0000fff00000 0x3333bbbb3333bbbb 0x3333ffff33330000 0 0 0) (f8 0xfffffffffcfcf0f0 0xffffaaaaaaaaaaaa 0xfffffffff0f0ffff 0xaaaaaaaa8888aaaa 0xccccffffccc0fff0 0 0 0) (f8 0xff55ff5500000000 0xaaaaaaaa 0xaa00aa0aaa0aaa 0xccccffffcccceeee 0xffff0000fafa0000 0 0 0) (f8 0xf0f0f0f0 0xf0f0ffff00000000 0xccccccccccc0ccc0 0xfcfcfffffcfcffff 0xffffffff0000a0a0 0 0 0)) (N (f8 0xffffaaaaffffaaaa 0xffffffffcccccccc 0xffffffff55555555 0xffaaffaaffa0ffa0 0xffffcc00ffffcc00 0 0 0) (f8 0xf0f0f0f 0xff550000ff55 0xff00ff00ff00f000 0xfff00000fff 0xff00000fff 0 0 0) (f8 0xcccceeeecccceeee 0xfffffafaf0f0f0f0 0xffff0f0fffff 0xaaaa0a0aaaaa 0xffaa0000faaa 0 0 0) (f8 0xff000000ff000000 0x8888888888888888 0xccccccccc0c0c0c0 0x22aaaa0022aaaa 0x550055ffffffff 0 0 0) (f8 0xff55ff55ff55ff55 0xf0f0fffff0f0f0f0 0xffff0000ffffaaaa 0x4444555544445555 0x50505050f0f0f0f0 0 0 0) (f8 0xccccffffcccccccc 0xfffff0f0f0f0f0f0 0xfffffffffafafafa 0xc0c0f0f0c0c0f0f0 0xccccffffccc0ffff 0 0 0) (f8 0xfffffffffff0fff0 0xcccc0000cccc 0xff00fff0f0f0f0 0xeeee0000eeee0000 0xffff00aaffff0aaa 0 0 0) (f8 0xeeeeaaaaeeeeaaaa 0xfaaafaaafaaafaaa 0xccccccccccccc0c0 0xff00ffffff00ff00 0xffffffff0000aa00 0 0 0)) (N (f8 0xcccc0000cccc0000 0x3333ffff3333ffff 0xff00ff 0xffff0000ff000000 0xffffccccffff0000 0 0 0) (f8 0xf0f0f0f0f0f0f0f 0xff00ff00000000 0xffffffff0f0f0f0f 0x33330000ffff 0xffffffffff 0 0 0) (f8 0xccccffff00000000 0xfffffffff0f0a0a0 0x33ffff0033ffff 0xeeee0000eeee 0xffff0000cccc 0 0 0) (f8 0xffff000000000000 0xa0a0a0a0a0a0a0a0 0xccccfcfcccccfcfc 0x55ffff0055ffff 0xff00aa0fff0aaa 0 0 0) (f8 0xffccff00ffccff00 0xf0f0fffff0f0ffff 0xffff00aaffffaaaa 0x7777555577775555 0x555555555555ffff 0 0 0) (f8 0xffffaaaa00000000 0xffffffaaff00ff00 0xfffffffffcfcfcfc 0xc0c0ffffc0c0ffff 0xccccffffccccfefe 0 0 0) (f8 0xcccc8888cccc8888 0xf0f00000f0f0 0xaaaaaa00aaaaaa00 0xeeeeffff00000000 0xffffcccc00000000 0 0 0) (f8 0xfafafafafafafafa 0xfafaaaaafafaaaaa 0xccccff00ccccff00 0xffaa0000ffaa0000 0xffffffff0aaa0aaa 0 0 0)) (N (f8 0xffffffffffff0000 0xaaaaaaaaa0a0a0a0 0x5555ffffffff 0xffffaa00ffffaa00 0xfffff000fffff000 0 0 0) (f8 0x3333333333333333 0xccccaaaaccccaaaa 0xffffffffaa00aa00 0x33ff000033ff 0x333300003f3f 0 0 0) (f8 0xffffccccffffcccc 0x55550f0f5f5f 0xaaaaaa00aaaaaa 0xfaaa0000faaa 0xffff0000fafa 0 0 0) (f8 0x555500005555 0xaaaaffffaaaaffff 0xccccffffccccfcfc 0xaa00aaffffffff 0xff00ff00ff0fff 0 0 0) (f8 0xff00ff0000000000 0xfafafafaf0f0f0f0 0xffffffff33330000 0x8800aaaa8800aaaa 0xaaaaaaaaa8a8aaaa 0 0 0) (f8 0xaa00aa00aa00aa 0xffff0000f0f0 0xaa000000aa00 0xcc00ffffcc00ffff 0xccccffffccccfffc 0 0 0) (f8 0xcccccccccccc0000 0xffff0000aaaa 0xaaaaaaaaa0a0aaaa 0xeeeeffffeeeeffff 0xffffccccffffc0c0 0 0 0) (f8 0xffff0000ffffffff 0xff00ffff00000000 0xccccffffccccffcc 0xffccffff00000000 0xffffffffc0c0f0f0 0 0 0)) (N (f8 0xffff00000000 0xccccffccccccffcc 0xaaaaaaaaaaaa 0xffffaaaafafaaaaa 0xffffffff0000aaaa 0 0 0) (f8 0xffff5555ffff5555 0xcccccccc00000000 0xffff0000 0x3f3f00003f3f 0x3333ffffffff 0 0 0) (f8 0xffffffffaaaaaaaa 0xaaaa00000000 0xff00aaffffaaaa 0xfafa0000fafa 0xffff0000fff0 0 0 0) (f8 0x5555ffff5555ffff 0xc0c0c0c0c0c0c0c0 0xfcfcfcfcf0f0f0f0 0xff00ff0fff0fff 0xffffff00f0f0f0 0 0 0) (f8 0xffffffffffff 0xfcfcfcfcfcfcfcfc 0xffffffffa0a0a0a0 0x8888aaaa00000000 0xcccc5555ccccffff 0 0 0) (f8 0xffffaaaaf0f0a0a0 0xff00ff00ffffff 0xaaaa00aaaaaa 0xccccececccccecec 0xf0f0fafaf0f0f0f0 0 0 0) (f8 0xffaaffaaffaaffaa 0xa0a0aaaaa0a0aaaa 0xaaaaaaaaaa00aa00 0xf0f0fafaf0f0fafa 0xfffff0f000000000 0 0 0) (f8 0xfffff0f0fffff0f0 0xff00ffffff00ffff 0xccccffffcccfffff 0xffccffffffccffff 0xffffffffcc00ff00 0 0 0)))
def p8u4d0:=d2 E 12 1 9 (L 0x1fc)
def p8u4d1:=d2 E 11 9 13 (q [0x3dc9fdcbecbf6,0x57bcddf76ffd77f3])
def p8u4d2:=d2 E 10 42 22 (N (q [0xf04fabc1,0x2eaf017abc056af0,0x66abc1dca105f4c0,0x21f3b04fcac12f2b,0x17cac0572b066ca,0xc1dd2b07f88001fa]) (q [0x2025cc81,0x37a2049e8005fa10,0x666f013bac04aeb0,0x5bac014eb813dae,0x4b6b805dae0156b,0x8199a107f2c023eb]) (q [0x6f6c4,0x12db004fe8405db0,0x1fac009f3204fe8,0x812fa10156cc056b]) Z Z Z Z Z)
def p8u4d3:=d2 E 9 82 31 (N (q [0x182fc56020,0x4fc6c040978882c0,0x55230580ac400b01,0x7c44160cc9004019,0xb200803ba560e017,0x444160fe100401fe,0x2005847c560f0178,0x400001ed000005f9]) (q [0x7813c5e020,0x4fa441e02a578080,0x96200780bd220f06,0x6280220cd500441d,0xca005837a4001087,0x4c00004f9082c12d,0x2008027e401004bc,0x841602e900400572]) (q [0x183b9400e0,0x274b80409ec98380,0x54ae01012a400e01,0x76781809ccf03005,0x990078379400108f,0x2c00003f5083c12c,0xa008827d401104ba,0x841e02e50044056a]) (q [0x202026e46020,0x49a8808093900040,0x5da001027f200c06,0xe68418094d083005,0x9a0018335400c026,0xcb00409dc8830051,0xa30600a55802024c,0x80000ded00241ada]) (q [0x80f960030,0x15a800011f500040,0x9d3001012e400008,0x7c8404096d000c13,0xea002027e400304b,0xa8008097900081b5,0xa10180a962020254,0xc404092d1808136a]) (L 0x2096d00081bda) Z Z)
def p8u4d4:=d2 E 8 62 37 (N (q [0xc1,0x60970c060b015080,0x10580ba200840199,0x20001c04e88060b0,0x7704010803f84000,0x3c09e10041611e10,0x305f860b0780b,0x820803c056102c22,0x2b0800010176400,0xfd20000009f1]) (q [0x42,0x202a50020f027080,0xf02027c307808094,0x20041e02e4802110,0x6628000183b92000,0x401bd20000204e90,0x21004b480002027,0xe2058081bd100420,0x2a90020305f0a0b,0x1025a20182c13e1]) (q [0x41,0x804c94180204a640,0x306027520601013b,0x180c180285418020,0x2448030702792070,0x1013d1000040dec8,0xc06e640307033,0x1207030099100022,0xde50000101f2801,0x8825940000c13e9]) (q [0x1837940080c054,0xa0000211e5000040,0x6f480101012a4000,0x421d20040609650,0x20404b480301036,0x94010101b5280c04,0x92540404049480c,0x1037320080c198a]) Z Z Z Z)
def p8u4d5:=d2 E 7 14 37 (q [0x30603712060101b9,0x180c180944c18040,0x4a44000183792000,0x101bd100c160de0c,0x60b04b040107813,0x820080c17c18401e,0x2a0c16110150400,0x80f920000409d1])
def p9u3d0:=d2 E 12 1 9 (L 0x1fb)
def p9u3d1:=d2 E 11 22 14 (N (q [0x37aeffba,0x7ecbf34fe92fa17e,0x857a67e99ba77e9d,0xda7fe9fea5fe97f2]) (q [0xf7ecf,0xfb57ec3fb0f6e5fb]) Z Z Z Z Z Z)
def p9u3d2:=d2 E 10 150 26 (N (N (q [0x87e80,0x4bfa0b04fe42c05,0xf91e05fc81c17f20,0xa05fc80417f20105,0xf4a1417f20605f88,0x5c17f21005fc8002,0x1f22505fc82c05f1]) (q [0x6f680,0x57fa07037ac040d,0xcb00237a8042fdb0,0x117e80429db0010,0x7e8280bf30102f4c,0x140de3000ffc8781,0x2fa0704be82812fa]) Z Z Z Z Z Z) (N (q [0x1e07fa81,0xc1fea0a07fa8041f,0xea0107f28481fea1,0x407fa8141fe20f08,0xfa80023ea0f017a4,0x2817fa0105f68481,0x7f20042fe85017f2]) (q [0x147e8,0x53fa00437e8001,0xbfa0700b6c041bda]) Z Z Z Z Z Z) (q [0x1e077681,0xc1dda0a07768481d,0xda0e2df68011dda0,0x6077285c1dda1407,0x768141dd20e01764,0x3819d90107f685c1,0xfea0008fe83c05f9]) (q [0xc04fe43,0x5f91e066e81c19,0xba01066e804199a1,0x2066e8309dba0606,0x6a85c19ba14066e8,0x1419b20c17ee8041,0xdda002dfe83805f9]) (q [0xa015e80,0x4057a01015684805,0x7a02045e910057a0,0x3015e80c056a0202,0x5e808097200017e4,0x2819ba0106768009,0xdfa05067c8005ffa]) (q [0x2047e80,0x11fa00227e81805,0xea06015a85c057a1,0x4015e81405f20501,0x5c80007fa03017a8,0x7ea00027e8080,0x9f200027c80813f9]) (q [0x1704be85,0x12fa0504bc82520,0xfa3f04be9a412fa0,0x91e36a2812fa093a,0x3e878057a07017e8,0x1c057a0a017e8040,0x5fa01017684805fa]) (q [0x104f680,0x412fa0104b684812,0xfa0604fa85c13fa1,0x404fe81413f20048,0x7e8007ffa0034fe8,0x2479da001e768011,0x5fa003a7e81812ea]))
def p9u3d3:=d2 E 9 290 35 (N (N (q [0x1a02fe4142,0x505ec8044a0be903,0x82c05f10a0580be2,0x20b017c4041602e,0x8c282c05f10b0102,0x3e20c0b017840020,0x2f89282c05f1000,0x182fe2060b017840,0x60bf0800083ff1]) (q [0x106025b20a0,0xc04fc4005e09fc80,0x83005d9002700bf2,0x3067a4005e02f,0xc8003009f100060a,0x772000c06ee41c02,0xc4d008301b99000,0x603732008b066681,0xc0c0cd500818198a]) (q [0x703025d4020,0x604b28042e096d00,0x8813f9010a025b4,0x2004fe4280a097,0x90081412d2050302,0x7c4001f04fc40002,0x3f6d000147ff2000,0x29a7e4000104b680,0xa3ce9000014bfa]) Z Z Z Z Z) (N (q [0x70082da4000,0xb3a7c41c0c0bf100,0x81817c2010b82fa4,0xb117c404200be,0x90002c09f1000384,0x3e4000a087c80002,0x10f90000421d2000,0x8273c40010037880,0x2004f88000009f1]) (q [0x80bb2001,0x2017e4000408fc80,0x11f9000300bd2,0x5017c4000602f,0x48000809f1000603,0x7b2000045f68280a,0xcd90081419d2000,0x293be4000a17ee80,0x22fed0000087fa]) (q [0x30a7d40e0,0x10332c000c0de500,0x1c8dea000091b94,0x1706f68000222e,0xd000501bda000088,0x3b40005437c8000a,0xde9008140dc3000,0x291bc4000a0ffc80,0x21fe9000183fe2]) Z Z Z Z Z) (N (q [0xd3f4000,0xa12ee8000225ed05,0x2c12f90105825b2,0x1004fe4004a09f,0xc8000057f90a0580,0xbf2020b017644816,0x2f88021405f9001,0x280bf2000305fa40,0x20fc8002c53f1]) (q [0x10180ad4020,0x3015280c2c02b501,0x848056a0301022d4,0x61301588040404a,0xd050080972010101,0x2e40202025480810,0x4b9018080962150,0x1012c40007017e40,0x1402fc8000405f9]) (L 0x2296d0001c1ada) Z Z Z Z Z) (N (q [0xa0780bd2020,0xf017a4041e02e489,0x3c05e90f01023d2,0xa0f01784002202f,0x48003c09e90f0101,0x3c2000f02784008c,0x2f48002c1bd9010,0xa02fa40000087c80,0x210ed0000009f9]) (q [0x2048f3b2000,0x21e764011402fc80,0xc13f90301027d2,0x304fa4000809f,0xc8101013f1000202,0x7e200023a7e40004,0x29fc8000051f9010,0x1020b40002485e40,0x40602ad0500c056a]) Z Z Z Z Z Z) (N (q [0x1003fd2140,0x507f88040a0fe100,0x83c23ca000183fd2,0x708fa8001411f,0x50000423ea000084,0x794001208fa8014e,0x11f50001423e2004,0xd847c4000308fa40,0x3f48383c05e9]) (q [0x1813c4000,0x7027c8001404f900,0x409f20000813a4,0x602788002a04f,0x10380812f9070102,0x4f2020204f640810,0x97c8002012f9060,0x1027d20a0204fc40,0x7e02fc801a405f9]) Z Z Z Z Z Z) (N (q [0x7013b21c0,0x202744001c04e885,0x381999000713bb2,0xa0e06744001c2fe,0xc8085c1fca000004,0x7d4000108f680000,0x3fc8083c05d9000,0x7813e20000117e41,0xc020f65008501fca]) (q [0x10180b94000,0x3047a8140602b100,0x1c07ea000500fd4,0x101fa8000203e,0x50000c2dea000184,0xbd4000501f880006,0x13f10000409da070,0x1012e40202027480,0x1004f9030080962]) Z Z Z Z Z Z) (N (q [0x1003bb2140,0x507748011c05e902,0x8181dc2070700bb2,0x140e01764481c02e,0xc8716c05d9004700,0xbb21c0204764001c,0x8ec8303805c9050,0x700ba20003077640,0xc1c02e48000c1dc9]) (q [0x10300b94000,0x1fa8040c02a500,0xc056a010b80ab4,0x21401568040a02e,0x90001411f2000001,0x3e40a0601588280a,0x2b9008140552050,0x1022e40002025c80,0x203ed0380c056a]) Z Z Z Z Z Z) (N (q [0x10b83334021,0x406668040a0cc902,0x8309db2050303344,0x20c17e6800860cd,0xd0000003da010700,0xbb2005b017e40006,0xef48003809f1000,0x70a3b2002b077641,0xc0c0ee50003845d9]) (q [0x503025c4001,0xf04bc4147e097902,0x9a412f205048f1a4,0xa504be8000486f,0xc800081bf9070080,0x9b40e01011680404,0xdec800081bd9001,0x580bf20202043680,0x2086d03818056a]) Z Z Z Z Z Z))
def p9u3d4:=d2 E 8 286 40 (N (N (q [0x2c9bf100080c,0x17d110182c05c100,0x182c11e100380c17,0xe100500c17e10008,0xc17e100080c17c1,0x185817e104280c,0x17e100004007e101,0x280c17e100000dcb,0xe10008083fd10000,0x203ff100000c3fe1]) (q [0x90c199a000030,0x9bb900000405d900,0x80c1dc900000cb7,0xe900083809d10001,0x6c09f100000c1dc9,0x283811d1000038,0x9d1503038054100,0x183811c900380c1d,0xc900500c1dc90018,0x581dc90018481dc9]) (q [0x307c13e1000814,0x7ed20000fc3ff100,0x307c12e101f87c12,0xf103487c12f100f8,0x2478d10002c412f9,0x38081ad9003808,0x1a590010201ad900,0x201ad970081804,0x4a0030081bc90000,0x407ca0030081b49]) Z Z Z Z Z) (N (q [0x1809e1000054,0x9e100010417f200,0x8d016d270082c04,0xd100002d63f11058,0x810d170302c0561,0x10302c05c100000c,0x17e1003840057100,0x84005d100801805,0x6101a02c05f1a128,0x2c05b111282c05d1]) (q [0xc9de90008bc,0x5d900000c5fe900,0x83009d100013809,0xf100083052990038,0x301a990004841999,0x303053a9700818,0x188a0030301b8900,0xb8301b9900a0301b,0x990028301b911028,0x1819820060bc1b99]) (q [0x177ea00,0x81852ca0038181a,0xca00000249ea0038,0x48cca0000881bd9,0x801bd9002818,0x1bc20008148dc200,0x7c1bd10008183f,0xc210281812c20050,0x7c12f100087c12d1]) Z Z Z Z Z) (N (q [0x29417f100302c,0x53e170081816c200,0x82c45d100082c09,0xd100004053f10038,0x420d200084139c2,0x8400dc2000840,0x9d100027009e100,0x402be100001c09,0xf100002809f10000,0x409f100000409d1]) (q [0x81405d1000014,0x11f100080c05c900,0xc11e900080809,0xd100002009f10000,0xc09e10028301bd1,0xbc1bd9000028,0x87ba00000487da10,0x283012d10008bc12,0xd900010c13f90002,0x2c05d900080c19c9]) Z Z Z Z Z Z) (N (q [0x84012d90000d0,0x12f900089412d900,0x163f90000d005,0xf900509405b90008,0x9405d90000009bf9,0x500c17e900080c,0x17c900184817e100,0x21407e900009407,0xe900000441d90000,0x9f100082c52d1]) (q [0x1079d1000228,0x9f100a81013e100,0xce9e900000c53,0xe900001053f11018,0x58044a101808104a,0x10184c0542101020,0x852101808094210,0xa808094200380404,0xd900080810d90000,0x410d900081805c9]) Z Z Z Z Z Z) (N (q [0x782009e100383c,0x9e100503c09e100,0x83c09e100083c09,0xc100004409e10003,0x9009e100091805c9,0x11809e1000004,0x21d20000401bd900,0x409d900000083,0xfa000001bff90000,0x468da0000941bd9]) (q [0x280c13e10000fc,0x7e90001a407e900,0x182479c900000c79,0xc900022807e90018,0x4c13e100000e17e9,0x7010101271004010,0x12f100181013e100,0x81013d100301013,0xe10000fc09f10001,0xa409f100202479d1]) Z Z Z Z Z Z) (N (q [0x2807e9000004,0x7e900000407c900,0xc2de900000c25,0xe900001407e10000,0xc27e170083c04c9,0x10780810c910283c,0x5c100003c09e100,0x3844056900084405,0xc900284405610008,0x3c09c910780809c1]) (q [0x101bf1003804,0x8d20008101bd100,0x101bd100081809,0xc200085409c20003,0x8c09e17030081269,0xc13e9002820,0x12f100001013f170,0x1808126900182012,0xe900380c12e90008,0xc13c900185812e9]) Z Z Z Z Z Z) (N (q [0x423ca000004,0x7d900083c09d100,0x445d900000007,0xe90008801fc90008,0xc1fc900380422ca,0xa9c22ca000814,0x23c2000a6c23c200,0x80c23c900029c07,0xe900004c23e10000,0xd37e100001c07e9]) (q [0x80c1bc900000c,0x1bc900080c2cca00,0xe47e900000c57,0xe900081407c20008,0xc27c200000dcde1,0x101bd9700808,0x8520010101bd100,0x82008d210300809,0x4200380c09620008,0xc09c20000110df1]) Z Z Z Z Z Z) (N (q [0x1838b7c9000238,0x7c900280c1dc100,0x184c1dc100702009,0xd100183809c10038,0x3809d100503809d1,0x716c09d1000238,0x9d100303809c100,0xa83809c1a0283819,0x910028389dd10050,0x385f9900010c1dd9]) (q [0x80c054a002808,0x1bd100081410d200,0x409d210281805,0x420028081b511028,0x810520008080952,0xc1bd970080c,0x44a0018081bc900,0x80c10ca10280c05,0x4200000d0de90000,0xc1be900380406ca]) Z Z Z Z Z Z))
def p9u3d5:=d2 E 7 100 48 (N (q [0x10801805410002,0x82c05710011a02c,0x4d10000502c9bb1,0x82c9bd10010,0x182c10c10070080c,0x16c10010185816c1,0x384007610000,0x84007c10001a00c,0x17e100a1280c17a1,0x11280c17c10000,0x80dcbc100000820,0x3ed10000080c3fc1]) (q [0x509407a90000,0x89407c900000004,0x9d1000002ec17e1,0x10302c52c10000,0x84052d100000a70,0x9c1000008402bc1,0x380408d10000,0x81809c100000854,0x9c10000002d23f1,0x90416d2e010,0x302c04410000080c,0x17c1007008400451]) (q [0x10284405410010,0x782008c10070083c,0x8c1000038440961,0x84409c10000,0xb9009c100000918,0x9c10000000123f9,0x482da0000,0x5bed9000000d0,0x1ad9000001040579,0x8d004d90000,0x289bb900000004,0x9bd9000000d007e9]) (q [0x10303052890070,0x30301a8900503030,0x1b81000218301b99,0x8309b990000,0x510c1d9900000004,0x7c900000a9c06c9,0x84c23c10000,0x80d37c100003804,0x6c90000080c2cc9,0x81407c10000,0x80c27c10000083c,0x9c1007008440449]) (q [0x70080c08420000,0x18101bc100003010,0x1bc10000a8101bc1,0xb8c09c10070,0x1810126100000814,0x10d10000080c10c9,0x82008d10000,0x80c09c10000010c,0x1bd90000090c12d9,0x22c07c90000,0x80c5fc90000022c,0x9d1000002ec19a9]) (q [0xc1bc90000,0x28201ad100000010,0x1bd1005030081b41,0x5010201a510070,0x18081a4900001820,0x1ac9005018081b41,0x380c1ac90000,0x18581ac90000280c,0x1bc10000184c1bc1,0x80dcdc10070,0x10101a5100004010,0x1ad1006010101b41]) (q [0x307c1bc10010,0x307c12c1000008fc,0x3ed1007030081a49]) Z)
def p9u3d6:=d2 E 6 12 39 (q [0xe0302,0x34820184d06e638,0x422042080000522,0xd900120808b20004,0x101da40046803648,0x82d22d12410580,0x8a3c021001904104,0x60bb091a00c16c1])
def p9u3d7:=d2 E 5 2 37 (q [0x1,0x2080c932080c1641])
def p10u2d0:=d2 E 12 1 9 (L 0x1fa)
def p10u2d1:=d2 E 11 34 16 (N (q [0x29fa0bfa0bf2c9fa,0x97fac3fa95fa49fa,0x71fac1fad1fabdfa,0x7dfabbfac7fa05f9]) (q [0x4ffa15faa5fa03fa,0x3daa1fa8bfa25fa,0x31fa3bfa33faa3fa,0x81fa0dfa0dea2ffa]) (L 0x3dfa0ffa) Z Z Z Z Z)
def p10u2d2:=d2 E 10 241 26 (N (N (q [0x5e017e4f,0x805f9023b7e59805,0xf95d017e58c05f90,0x23afe40c05f90001,0xfe40c05e90001fa4,0x809f900027e4080,0x9f100027c57c05f9]) (q [0x6097a86,0xdea1d037a8640d,0xea40037a8980daa5,0x303728f40de2009b,0x7e81c2ffa0a0bfe8,0x42ffa010bf685c2,0x5fa17117e40045f9]) Z Z Z Z Z Z) (N (q [0x6017a45,0xc05f914017e41405,0xf905017c59005f94,0xb017e58405f94a01,0x7e49005f938017e4,0x839f9000e7e6000,0x5f960017e5a005f9]) (q [0x3dfa81,0xc0dfa0103769140d,0xea000d7e80034fa0,0x136e800a7da001e,0xfc8780dea07037a8,0x280dea01037a8040,0xdca1a037a8680cea]) Z Z Z Z Z Z) (N (q [0xa017e54,0x805f901017e40405,0xd950017e51405f91,0x2017e46005f90204,0x7e40011f944017e4,0x7405f919017e5440,0x5f940017e41805f9]) (q [0x40fc80,0x55f9009d7e81c33,0xfa0a0cee80433da0,0x317a8016dfa190e,0xee804a3da001dfe8,0x76fa0035ee800f,0xdf2009c7e80481da]) Z Z Z Z Z Z) (N (q [0x1347680,0x4bdda00547e8287d,0xfa00617e8047dda3,0xe097c801f3fa012e,0xf680207fa0131f68,0x183fa007afe8780,0x5f907017e49c05f9]) (q [0x427e80,0x107fa670976800cf,0xda1215fe40057f90,0x80fe8604ffa0a0c,0x7e80431da18097c8,0x37fa000dbe8043,0xbda180efe800d5da]) Z Z Z Z Z Z) (N (q [0x1257680,0x145fa05257c82849,0xba0112768011ffa0,0x6127a81449f20063,0xfe80187fa0a1c7e8,0x471da007f7e804c,0x1da0054fe80209fa]) (q [0xae00f680,0x48fdaad00f68043d,0xda0700f681c02da0,0x113f682803da0128,0x768020dfa0050768,0x267fa0722be8048,0xbda0a097e80425da]) Z Z Z Z Z Z) (N (q [0x50efc86,0x40bf20528fc8140d,0xf205037885c0bf20,0x1327680157fa0083,0xfe800fbf2001afe8,0x497da0525fc804c,0x3da00557e8020bfa]) (q [0x51f680,0x105f20038fe4298d,0xfa00637e82971fa0,0x7053e80273fa0026,0x7e81c02fa0129768,0x499da7300f68051,0x9da3500f68053bda]) Z Z Z Z Z Z) (N (q [0x1b7a81,0x43bfa05037a8145d,0xf2050f7c81c0bf20,0x513fc8280bf20529,0x7c8040bf20102f48,0x14a1f20511fc8144,0x7b20524f48146de2]) (q [0x1cee9b,0x43dda0036f69b03d,0xf200367c87851f90,0x147e41c43ba0010,0xee81c6fea001bfa8,0x173fa070f7e81c3,0xd7a070f3e80075fa]) Z Z Z Z Z Z) (N (q [0x70a7e82,0x829fa010a7e80429,0xda420a7e80085fa0,0x60a7a85041f90010,0x7e4005dfa0513fe8,0x280bfa0102f68142,0x5f20011ee80093da]) (L 0xe43dba) Z Z Z Z Z Z))
def p10u2d3:=d2 E 9 604 36 (N (N (q [0x18409f10012809,0xf1000115ff1000cc,0x9f10018009f1001,0xa009f100011a9f10,0x3e009f100011a7f,0x10005409f1000540,0x9e10097c05d9001e,0x805f90017c11f900,0xcbfe90017c09f1]) (q [0x2df90000ca1,0xe90011407e90000c,0x25f90005c07e9000,0x1407f10000cc3e90,0x12807e90000cc1e,0x9001a007e90000c2,0x7f10000027f10000,0xcbbe90018c07e903,0x80c05e90500c05e9]) (q [0x20405f10386405,0x790506405b900864,0x5d90018805e9009,0x4405d9000ec05f90,0xec04f9001ac05b,0x9001f805f1009000,0x5d90010011f9001e,0xc05e90081805d900,0x6805f90006804f9]) (q [0x8640bd2000ec0a,0xf2008140dd200068,0xaf2028b80de2038,0x140de2050140de20,0x8140de2008140dc,0x20d0140de20d0140,0xce20288c0da20292,0x40dc2028740d6202,0x8980da20294c0dc2]) (q [0x6055f90000133,0xf90000132f900001,0x2ff1000021df9038,0x2832ba0380432da0,0x1cc5ea00004c5c,0xa000296dba000056,0xdda0006c33ba0006,0xc32ba008643b9a00,0x64d59a0000476da]) Z Z Z) (N (q [0x409f10000409,0xd10014009f100114,0x9f100010b1f1004,0x2009f10007409f10,0x6409f10014409f,0x10010009f1000180,0x9f10001809e10005,0xc09f10001409f100,0x19009f10012c09f1]) (q [0x97405d900001d3,0xf90098c05d900304,0x5f900001adf9008,0x8ebd90080c05d90,0x5805f90000c11f,0x90004c05f10000ce,0xbe90001c07f90002,0x807f90000407f900,0x407d90000c2df9]) (q [0x410f90000410,0xd90011410f90001c,0x11f90019411d9000,0xb411e9000005be90,0x1e405f10091005d,0x90011011f9001101,0xf90006c05f90006,0xc04f90087405d900,0x7411f9001a805d9]) (q [0x4280bf20081447,0xd28501447b200814,0x47920501493d2001,0x580bd2050146de20,0x8146dc2000140de,0x2028b83bf20006c0,0xbf20006c0af20081,0x43bd200014d5d200,0x1455f1050640bb2]) (q [0x457d90000205,0xf9000ae4bd9000ac,0xe9f100001b9f9000,0x6075fa00060e3f90,0x603da008604ed,0xa000c436da0050c3,0x6fa0006c02da0006,0xc30fa0000063da00,0x503d20000455d9]) Z Z Z) (N (q [0x1405f10007009,0xf10020009f119808,0x9f1001d809f1001,0x9809f1001d409f10,0xc09f10180809e,0x10000c09e10a8080,0x9e10007809f10001,0xc09f10009c09f100,0x2809f10014809f1]) (q [0x2a405f900001dd,0xf9009a005d900978,0x5d9002a005f9050,0xf805f90030805f90,0x8f805d900001b1f,0x900808edd9003240,0x5f90027805e9001f,0x5f90099805d900,0x19811f9001e005f1]) (q [0xc09c05f90506005,0xf90086005d905008,0x10f90080811d9008,0x810f90080810d90,0x1c05f9003f405f,0x93280811d9001940,0x5d91680811e9000b,0x405e90007810f900,0x2810f90000411d9]) (q [0x150ff10001451,0xf10001443b200014,0x6fe200014e3f1000,0x14a9f2038280af20,0x1461d20081499d,0x20081519d21a8040,0xbd2008143dd20380,0x40ad2008144fd205,0x40bd20501447b2]) (q [0x4439a000046f,0xca03804429a03804,0x6eca0380498da000,0x475da0000505d20,0x4e3d9000058dd,0xa000060dda000019,0xdf90000237f90000,0x1a3f90000507da00,0x19c57d90002857f9]) Z Z Z) (N (q [0xe009f10017809,0xf1000f809f100174,0x9f10018c09f1000,0x5409e9000002be90,0x380809f10500809f,0x10080809f1008080,0x9d10102009f10002,0x9f10011009f101,0x10b1f10300809e1]) (q [0x500839b90080839,0xd90002039f900328,0x5f90012005e9000,0x2839b90000439d90,0x6039f90001839e,0x90001439f9000143,0x9f10000091e9001f,0xc05f900a0005d900,0x26805f10098005d9]) (q [0x380405d90380404,0xd90089c05d905004,0x5d90094005d9002,0x8005d900001e7f90,0x22df90091405d,0x90504805f9008480,0x5d90021005f90020,0xc05f93384805d900,0x19c05d900000eff9]) (q [0x10ff900014e3,0xf900000a9fa00000,0x61da0001457f1000,0x4479a00000adda0,0x46dca0006c0af,0xa008143bda000145,0x5f9050140dea0081,0x40dca0281825e200,0x1b80bf2001540bd2]) (q [0x51b9a000057b,0xca001cc99da00006,0x77da0000589d2000,0x5c1d90000549da0,0x579ca000066fd,0xa000d48fda000058,0xbda0000513d90000,0x669da00004739a00,0x4d9d20000451d9]) Z Z Z) (N (q [0x900809f10002009,0xf900008b1f9000cc,0x5f90000c09e9000,0x5405e90001c09f90,0x2809f90000409f,0x90000409d9000480,0x9f10006009f10000,0xb1f90001809e900,0x5009f10009009f1]) (q [0xd405f90092c05,0xd90098405d9002a8,0x5f900001dff9009,0x2805d900001b7f90,0x509005b90089005d,0x90023c05f9000901,0x1f90030c05f9050e,0x5f9008e005d900,0xe011f900001b5f9]) (q [0x382804f900000df,0xf90380404f900948,0x5d90093005d9398,0x405d900a3005d91,0xa80405d900a7405d,0x95700405d90091c0,0x5d95680405d90080,0x8dfd900004dfd956,0x405d90087805d9]) (q [0x90828da0000484,0xda0081829ca00850,0x41d90010841f9000,0x50b9f90001c41f90,0x2841f90000441f,0x90000441d900080b,0x9f900000b9f90001,0x841e90008009f100,0xddfa00000abda]) (q [0x1ce1b900000e1,0xb9000024df90001c,0x73ba0001c51f9000,0x1c72ba0001cdada0,0x125f900000b3f,0x900000b3f1000296,0x7f90000167f90000,0x12bf900004e59a00,0x591d2000052bd9]) Z Z Z) (N (q [0x1407e10019007,0xe90012c07e90000d,0x75e90040007e9000,0xc49e9000e007e90,0xddbe9003f007e,0x90000cbde9000f80,0x7e90000c27e90000,0xc27e1003dc07e905,0x809f90080809d9]) (q [0x28b805f10381405,0xf10501405f100814,0x5f10081405d1028,0x811f10001411f10,0x288c05b10292405d,0x1028d805e1000080,0x9f10000009f10281,0x805e10099005d900,0x2ac05f9001f405f1]) (q [0xe405b9001b405,0xd9001b005f103884,0x5b90008405b9038,0xdc05e9000dc05e90,0x2e405f90000811f,0x90000011f9000e80,0x5790028c05d90020,0x805f1052e005f900,0x2965f90000165f9]) (q [0x8980d8a0394c0d,0xca000b00dca038f4,0xde2008f40dc2000,0x221f9038042eda0,0x5c57f90085c45d,0x90001c45f9000284,0x5f90000445f90000,0x445d90004845f900,0xc45e90380428da]) (q [0xe451b9001,0xb451d9001b051f10,0x7927b90007911f,0x1000a010f9000a12,0x179000a127b90000,0x127b9000a227d900,0xa111f10000111f1]) Z Z Z) (N (q [0x9c07e90002807,0xe90014807e900004,0x7e90000407c9000,0xc2de90042407e90,0xc25e90006007e,0x90007407e9000640,0x7e90014407e90010,0x7e90000c0de900,0xc29e90001407e9]) (q [0xc05e90000007,0xe90085c05d90005c,0x11f90085005d9001,0x805f90005011f90,0xb805f90501405f,0x90081405d9028480,0x5f10001411f90008,0xc05b90012405d900,0xd805e90000009f9]) (q [0x81449d2000298f,0xba000058fda00002,0x3bf900005fdda000,0x1bdf90000609da0,0x1a1f90000003d,0xa00005f3da00001c,0x3f90000607da0000,0x1a5f90000245f900,0x5ebda00001c5f9]) (q [0x38040cca0001c0d,0xea008680cca03868,0xcea160680cca002,0x100dea0001857e90,0x6c0dea0006c0ce,0xa008740dca001a80,0xdca0001855e90506,0x40daa008640dca00,0x9000dca038980daa]) Z Z Z Z) (N (q [0x80c05e90080c05,0xc90185805e901848,0x5e90180811e9000,0xc11e90011007e90,0x1805e90280c05e,0x10000c39e9002000,0x7e90000cede90019,0x807e90184c05e100,0x7807e90001c07e9]) (q [0x9805b90014c05,0xd9000f405f100000,0x7f90381805e9050,0x1805e90081805e90,0x81805c90d01805e,0x90d01804e9030480,0x5e90300811e90001,0x811e91301805a929,0x81805c91e81805e1]) (q [0x85c0bd20001445,0xf1000060fda00001,0x9bf900004fbd2000,0xd40bf20081497d20,0x60bda000019ff,0x90000545da000012,0xdf90081495d20001,0x545720501849aa00,0x81849ca0501449b2]) (q [0x4d79a00004fd,0xd200004f7ca03804,0xcda0000434da000,0xb034da0001c4dba0,0x44d9a0000059d,0xa000047bd2000185,0x1e9038840daa0382,0x80cea038040cea39,0x8040dca038040dca]) Z Z Z Z))
def p10u2d4:=d2 E 8 655 42 (N (N (q [0xf002,0x784000be009d1000,0x20469f4400085409,0xd1000e1502784005,0x5409e1000215027,0x8400085409c10000,0x6027840000142be,0x100027a013640009,0x7c10d90002032ff2,0x400000cf5e900025,0xf027440001e809f1]) (q [0x20802,0x74400082008f1000,0x2080234400001c09,0xf100ca0802744000,0x19409d1005a08027,0x840000b409e10002,0x440274410300809c,0x1000c08027840008,0x1405d1000005047c,0x400000009f100141,0xc026c400087009d1]) (q [0x8401,0xfa400020c07e900c,0xe030972400019c07,0xc900302701fa4005,0x6007e900021801f,0x2400006c07e90000,0x1b01ba400087407c,0x900006a01f240002,0x407e1000e1901da,0x400506407a900021,0x901f240000017de9]) (q [0x16d,0x76400502038b9000,0x2080e36400092005,0xc9000048047a4005,0x1839a90002060e7,0x2400501439b90002,0x50e7640028b839f,0x10014050e6c40008,0x1439d10000012472,0x400001491e100027,0xf01364000a6805d1]) (q [0x2bc01,0x72400000631d9000,0x195f6401a91c05,0xd90002c501764000,0x62fd900029f017,0x240000053fc90002,0xb7017440008e4059,0x900026c017440008,0x8405990002370172,0x470088404991c023,0x7013247009300459]) (q [0x239f9000,0x7447c400000197,0xf1000000537e4000,0x298b3f1000000537,0xc400002961f10000,0x587c4000006299,0x90000016af440000,0x63f9900000186f6,0x400000569d900000,0x15a74400000529d9]) Z Z) (N (q [0x3502,0x7c400092c09d1000,0x261027440002a809,0xf100024a02744005,0x115fb100020457f,0x440004f409f10000,0xf1027840038cc09f,0x1000233027440009,0x8009d10000a9027c,0x40009a009d100020,0x46a7440004f009f1]) (q [0x8f02,0x7c40008e009d1000,0x25e027440002a009,0xf100023e02744000,0x97409d1000263027,0x4400085409c90000,0x70afa40000042bc,0x9000008027c40009,0xbc09d10158010274,0x470080808d104040,0x80234400502008f1]) (q [0xe0101,0xf2400380406c9000,0x22701f2400500407,0xc90014030b3a4000,0x80c2dc90002030b3,0xa400080c2cc90000,0x701fa40004c807e,0x901f6030b7240003,0xec07c90000037678,0x4000c2407c900140,0x3097a400080c25c9]) (q [0x20202,0x74400002809f1000,0x1027c400000409,0xd11c0a0601584102,0x81805c1000a06047,0x840009f405d10000,0x6bfc4000005dfd,0x900000073fc40000,0x5b7d9001424042e,0x400089010d900008,0xf043e40008e010d9]) (q [0x6e,0xfc40008154552000,0x54b5c4000005bd,0xd900000168764000,0x5c3d9000001697,0x64000005c5d90000,0x6cfc40000297fe,0x90000005ffa40009,0xc805990002c80174,0x4000a3405990002b,0xd01724000b1005d1]) Z Z Z) (N (q [0x340602,0x78400d01808e1004,0xc060268402981809,0xc100004f03784000,0x13c09e1000217027,0x440000b809f10014,0x5027c400081409d,0x10000052c7c40000,0x8c09b10000490274,0x40000d809e100026,0x4027440002ac09f1]) (q [0x21501,0x72400005411e9000,0x1fa400005409,0xe1000e0a023e4000,0x91c09d1015a01027,0x4400380408d90002,0x120274400019c09d,0x1000218027440008,0x1809c90002140274,0x400010809f100142,0x4026c400089009d1]) (q [0x3a01,0xda400028c07c9000,0x8201f8400500d71,0xe9000e0a01ba4003,0x80406e900025201f,0x2400093007c900e6,0x101f24000a3007c,0x9006a0101f240008,0xe55c902840101f2,0x400080c8fc9015a0,0x101f2400087807c9]) (q [0x20537,0xf4470081404d1040,0xa02043440028b810,0xf1001405043c4000,0x81411d1000205043,0xc400081410d1000a,0x65047440028b411e,0x1040a23016440028,0x8c11b100ac050174,0x400292411d1040a3,0x6017040028d811e1]) (q [0xa3003,0x7087008140cc2043,0x4050330ac0d0140c,0xc2040a230360802b,0x140dc2145c1d035,0x881028740d42000a,0x6155841028980d8,0x2005805037080008,0x1445d100000166f6,0x400000199f100000,0x167f640000052dd9]) Z Z Z) (N (q [0x6202,0x78400094409d1000,0x3b027c40000ec08,0xf100006b026c4000,0x90009d100007b027,0x8400081809d10000,0x1a027c400006808f,0x1000026026c40001,0x4c09d1000e060278,0x400501809e100020,0x60278400081809c1]) (q [0x20309,0xf8400080c27c1000,0x61609f8400184dd1,0xe100000609f84050,0x80c27e10002f701f,0x240003d807e90014,0x8023e400082008d,0x9000233017640050,0xc09e90002030272,0x400184809e100000,0x32c7a40000cc07e9]) (q [0x2033b,0x72400032407e9000,0x7c01fa400099807,0xc90000033c784101,0x84c05c1000613047,0x840000e407a90000,0x6d01f240001b007e,0x1000e2101ea40000,0x8407a9000007197a,0x400000c65e900000,0x197a400000d73e9]) (q [0x21704,0x36400090804d9000,0x214043640001b805,0xf900005501764000,0x15005f9000030017,0x6400081410d90002,0x230166400015805d,0x9000236017240000,0x409d900dc05017c,0x402a81405d1000a5,0x4017c40028c005d1]) (q [0x20552,0x54800081451d1000,0x20538f440008140d,0xc2000a1d43fc4018,0x86c0ad2000a300ef,0x4800d8040ad20000,0x3102f480028b855f,0x1000205157440000,0x14b5f100dc050378,0x802a8140dc2000a0,0x643f840029500de2]) Z Z Z) (N (q [0x22702,0x74400500409d1000,0x2500274400028009,0xd100024502744000,0x810b1d1000084027,0xc40004c009d10000,0xf202784000c2009d,0x100001b027c40000,0x6c08f100021d0274,0x40001a809d100141,0x9026c400086409d1]) (q [0x13f01,0xfa40003e807e9000,0x2fc01f2400000dd5,0xe10002032f724000,0x2a007e900143e01f,0xa400030807e90002,0x3e01f2400500c27e,0x900020309f240018,0x4827e1000003747a,0x400028407e9000e0,0x309f8400500c27e1]) (q [0x20304,0x3a400080c10c9000,0xfd01fa403280c11,0xc900006501f24000,0xcf3e100024401f,0x2400081805c9040a,0x30170400280c11e,0x10014030e6a40008,0xc39c90000ca01fa,0x40001fc07e900028,0x1f2400000d35e1]) (q [0x23d01,0x74400000407d91c0,0x2060132410d01804,0xc9b0340601324042,0x180569040c02043,0x2400081810c9044c,0x60162401601805c,0x9047a06017040008,0xc05c900000a01fa,0x400000407e900000,0x101f2400000c25e9]) (q [0x12e,0x36400081841c9000,0x2200274400017009,0xf10000004c7e4000,0x14b3f10000002bf,0x6400081455d9000a,0x615f8400001605f,0x1000005386c40000,0x1531f10000004c7c,0x4000014afd100020,0x54af44000815c1d1]) Z Z Z) (N (q [0x3702,0x78400028c09d1000,0xe0a023c400380408,0xf100025202744000,0x93009d100e601027,0x44000a3009d1006a,0x102744000a7409d,0x1015c01027440008,0x1223d10282010274,0x400087809d1000e0,0x10274400380408d1]) (q [0x7d01,0xf840000d407e9000,0x24b01f2400500d75,0xa90002035d724000,0x50007e90000ff01f,0xa4000c0007c90000,0x375f8400500c49a,0x9000203127240002,0x3c07e90000c301fa,0x40050e007e900023,0x801f2400080ddbc9]) (q [0x26801,0xf2400080c27d1000,0x1609fc400000427,0xd10002032ef24000,0x98c07c90000c101f,0xa40000c805e90002,0x337f2405600407c,0x91c0203013241018,0x5804c9000003047a,0x410180810c900140,0x3043a400080c11c9]) (q [0x21d04,0x3640000c405d9000,0x6a04764000a0405,0xd11c1419010e4700,0x8640459000262017,0x240008ec04d90002,0x6b016640009f805d,0x1000240043640009,0xec05c900021a0136,0x401606804d900022,0x6016640000b005d9]) (q [0xe0103,0x328000019a3e9006,0x21b0332800d8040c,0xca00003103728000,0x81855c90000064bf,0x847008980c8a000e,0x2c033287008f40cc,0x2000e01113640008,0xc45c90002421036,0x4000850b8d9000e0,0x110364000880b8d9]) Z Z Z) (N (q [0xe0302,0x78400500c09e1000,0x2030278400080c09,0xc100061602784001,0x810b1e100000501f,0x8401980c09e1042a,0x20270400a82009e,0x1000003027840000,0xe409b100006d0274,0x400388409b100002,0x1026c40038dc09e1]) (q [0x20501,0xf2400280c25e1000,0x2301ea400012407,0xc9000a2e01f84003,0x81407e100140501f,0x8400081407e10002,0x501f0400280c2de,0x1000a2301e840029,0x2407c100000527f8,0x400000c9fe100026,0x401f240002ac07e9]) (q [0x2033a,0xf2400080d3bc9015,0xc0101f2400380406,0xd90002030b364000,0x42cd9000203287,0x2400028007c90002,0x4501f2400085c07c,0x900020501f440008,0xcc3c90000aa01fa,0x400092807c900020,0x3307240002a407e9]) (q [0x22d01,0x7240000e410b9000,0x6d0436403980410,0xd9000021046e4003,0x80410d9000001043,0x640008b410c90000,0x716fa40000045bc,0x9000279017440001,0xe411f10002440436,0x401886c04d900360,0x10136400006c10f9]) (q [0xa515,0xfc400006125f9000,0x182cfc4000005b9,0xd90002181d368000,0x860e2d9000000907,0x6400000532d90001,0x314cb640000052fd,0x1000e01313280188,0x6c329a0000310ce6,0x80038044c9a000e0,0x6386a47008840c8a]) Z Z Z) (N (q [0xca02,0x7c400012009e1000,0x7f027c4000a0009,0xd104660202744019,0x82009f1000276027,0x4400032409f10000,0x9e027840001f009f,0x1000266027440009,0xd409d10002030274,0x400005809f104060,0x20270400182009e1]) (q [0x25101,0xf240000ec07e9000,0x3b01ba40001ac07,0xa900007e01f84000,0x90007c9000203037,0x2400006807e90000,0x1a01ba400009807a,0x900005301f240000,0xf407e10002030a72,0x400010807e900002,0xe01fa400501407e9]) (q [0x177,0x764000005b1d9000,0x101764000a7805,0xc900027c01364000,0x99810d9000278017,0x440001e011f10000,0x174f64000005add,0x9000216013640000,0xc2de90002030436,0x400084c05d100001,0x3047c400000c27e1]) (q [0xe0137,0xb640008e80559000,0x2820174400000565,0xd900000179f64000,0xa0c05d90000007a7,0xa400009ceff90030,0x3a015e4000028eff,0x90000013bf6410c0,0x9c04d90158010436,0x400380404d900020,0x20436411680810c9]) (q [0x187,0xf640002908fda000,0x3544f6400000633,0xd900000149e64000,0x511d1000001386,0x64003804e099000e,0x1392680038052ad,0x9000001497640000,0x16bd90000012cf6,0x4000004b3d100000,0x159f640000059dd9]) Z Z Z))
def p10u2d5:=d2 E 7 225 48 (N (N (q [0x93c09c10000,0x15409d100000150,0x9f1000000c009d1,0x88c09910000,0x15809d1000008d8,0x9c100000bc409c1,0x7008cc08d10000,0x409d100000bc0,0x9c10070085408c1,0x81809c10000,0x8142bc10000080c,0xf4c9000009e808d1]) (q [0x80cf1c10010,0x184c10c100000084,0x65a9000009c80789,0xb2007c10000,0xa34078900000b10,0x7c10000000659c9,0x80e4fc10001,0xa80c8fc900000b14,0x7c9000008e40789,0x9b007c10000,0x884078900700884,0x6890000380464c9]) Z Z Z Z Z Z) (N (q [0xd80408d10000,0xc409d100000988,0x9c1000008ec08d1,0x9ac09910000,0x9ec09c100000868,0x8d10001606808d1,0x89809910000,0xb009d100700818,0x8c10010d01808c1,0x2c0d01808c10011,0x3018098100016018,0x9c10000093c0dc1]) (q [0x3701439b10000,0x295039b1000028c0,0x39d10000081491c1,0x9e010d10000,0x84c10d10000080c,0x27c10000085826d1,0x80d6fc10000,0x8c804c90000080c,0x10c90000080cf3c1,0x10280c10c10000,0x9fc06c90000080d,0x35c1000009f006c9]) Z Z Z Z Z Z) (N (q [0x81407c10011,0x980c09c10010a820,0x8c10000080c09c1,0x9c809910000,0xa34099100000af4,0x9c100000af009c1,0xca409c10000,0x8e4099100000884,0x991000008dc09c1,0x70088408910070,0x8dc08c100000bc8,0x9c10001886c08d1]) (q [0xa3410990000,0x884109900003804,0x5ac9000009e410d1,0xc410d90002,0xa81410d1000028c0,0x10d1001028b410c1,0x10288c10910002,0xb01410d1001028d8,0x10c1e01028180441,0x10281810c10000,0x5afd100000005,0xcfd10000092010c9]) Z Z Z Z Z Z) (N (q [0x380408d10000,0x82008d100116820,0x8c1000008b409c1,0x10302008c10000,0x81410d100000920,0x9c1000009fc08d1,0x11982008d10000,0xa7809c1000009f0,0x8d10000085808d1,0x10182008c10000,0xc809e10070080c,0x8c10010185808c1]) (q [0x599d10000,0x5bbd100000815,0x2d51000000062bd1,0x65bc90000,0x65fc900000006,0x5dc9007009c80419,0x38053ec90000,0x5b3d100000005,0x7fc9000000e8ef79,0x5e9c90000,0x89ceed90010c0e8,0x45900000adc10d1]) Z Z Z Z Z Z) (N (q [0xbe806c90000,0x80dd5c100000a84,0x7c9000000c827e1,0x70080c26c10010,0x185826c100000818,0x27c10015080c27c1,0xbd806c90000,0x8cc07c900000854,0x10c90000000407c9,0x85409c10000,0x90808d100003804,0x2ac900000a7c09c1]) (q [0x8192fc10000,0x97008d100000006,0x3dd1000008152951,0x156bd10000,0x531d100002874,0xafd1000028c055d1,0xb8b5f10000,0x814b5d100002818,0xafc10050e8190f61,0x5180740d420051,0x7018556100102818,0x554100002818b561]) Z Z Z Z Z Z) (N (q [0x88c07890000,0x15807c900037014,0x7e10002a81407c1,0x295007e10000,0x28c007c100700814,0x6c10010280c2cc1,0x10288c07810002,0xb01407c100005014,0x9fe1000008149fc1,0x80c9fc10000,0x9f407c100000bfc,0x6c90000080dd7c1]) (q [0xcf968d10000,0x66bd100000005,0x81c90000000625d1,0x11d29d90000,0x29113d900000006,0x34d900003805aad1,0x597d10000,0x54dd100000005,0x61d10000086124d9,0x616ad90000,0x860b2d100700818,0xe0890000000251e9]) Z Z Z Z Z Z) (N (q [0x70086406490000,0x297da900000005,0x7dc9000008ec06c9,0x9ac07890000,0x9f807c100000868,0x6c90001606806c9,0x89807890000,0xb007c9000008f4,0x7c10000090806c9,0x1b807e90000,0x15407c900000150,0x7e9000000c007c9]) (L 0x619d1) Z Z Z Z Z Z) (q [0x80c64c90000,0x464c900700930,0x649000008e80749,0xa0807c10000,0x380406c90000080c,0x2cc90000080dd9c1,0xa0c07c90000,0xc0e807690010c09c,0x6c90001886c06c9,0xd80406c90000,0xc407c900000a04,0x7c1007050640629]))
def p10u2d6:=d2 E 6 13 39 (q [0x3008fc900044,0xa53b000a2a2bf400,0x605ae8d0e818af,0x41a30030aa8205c0,0x62d5848140c5aa08,0x8846489e013900,0xc124303a01924004,0x6413608008c808c1])
def p10u2d7:=d2 E 5 3 39 (q [0xc044f20000,0xb457e85030a8af40])
namespace Cp8u4d5
def R:=h7 B p8u4d5 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d5 i n:=d1 gh ok
theorem a0:R 0 14 (p [0xd84006c0,0x2c009b0400830,0x1001b0000180800c,0x80026d2692493412,0x48482649249a49a4])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d5
namespace Cp8u4d4
def R:=h7 B p8u4d4 p8u4d5 14 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d4 i n:=d1 Cp8u4d5.safe ok
theorem a0:Q 0 [0x91046f28728292,0x29b249211a403492,0x40681c6096492c05,0xc3384f2092621812,0xc93021e0212c0130,0x9c41449023c2af22,0xc12c0a0591000094,0x401b0044d342492,0x340db60820807,0xb034d089a36c1127,0x98000db0298299,0x22f01f0281644001,0x78002000e42229a1,0x249000006edb1253,0x24a6485c51451709,0xe490413841482014,0xd089a248110001c8,0x90690921812e9008,0x1f2405e0020a0904,0x8b120007c0014101,0xa00a68492400001a,0x492805d041044a45,0x125125249248d46a,0x429b20926c409649,0x833808c802607880,0x71248203c20a4100,0xa6844d124c88000e,0x4488000700040006,0xc44534209200000d]:=by decide +kernel
theorem a1:Q 16 [0x904c9052c1,0xae14580b8649164d,0x20a5835c6422c01c,0x914089006b410000,0x89006800002414b0,0xcc2d8660bf07e41a,0x4248604ba4023248,0x79c00417824122c9,0x264be55e45c1622c,0x5176d8208201ec0d,0x342268db12893804,0xc00000000530474e,0x308f05302c9a4047,0x6b8c84581792280,0x5306b44b0ab05,0x302811200d682000,0x11200d0000000230,0x8d086c108c241c68,0x24001f8128004909,0xe304bcc82580f81,0x64934c3fc37c4bc8,0xbc2c20f0000b6084,0x61204b5810d2000d,0xc0940128026580dd,0x4024268004c0000]:=by decide +kernel
theorem a2:Q 32 [0x92480ce0af,0x3108b007c2ec8120,0x9c63242c63186c4b,0x5892fac574912846,0xa69b17f4921882d3,0x12139b4d09266811,0x5e2ca2416891a924,0x92589d09af924bc8,0xbc4b259c8b92643e,0x25c2dc6622f12c08,0x4a082c08602189c0,0x278022410003,0x400022400008e000,0x8c23421b042309,0x61a090009e011c0,0x808d04101280d08,0xf20c341049249249,0x29228a201c2a1a6c,0x86c88933992224c8,0x8c46488212a08236,0x208634d49248d492,0x4892440487452e14,0xb829827922c92698,0x9f8d799c8bc2c227,0x4062490e835c2ab0,0x5306b245026581ad,0x4024268004c0000]:=by decide +kernel
theorem a3:R 48 14 (p [0x180800c0d61c64,0x9bc3a07f81e0681c,0x6192710f304bc0fd,0xb625d25d25e628a2,0x8b81f8000006b0e3,0x46714b0530071207,0x18666219807c4bdb,0x29829920704b028,0x150004d81ac32497,0xc3a06f81e0002006,0xb0ca2b835829803a,0x40008d70d7d52d38,0xc13c3280011af21d,0x52c11c38c3210002,0x35c24b46b44b06b0,0xc840046bc4b4c835,0x825867624c681cc2,0x84e319216318c32c,0x49bd633a49292493,0x1bf17f630588bc0f])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d4
namespace Cp8u4d3
def R:=h7 B p8u4d3 p8u4d4 62 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d3 i n:=d1 Cp8u4d4.safe ok
theorem a0:Q 0 [0x9,0x241097082904069a,0x1134490220003904,0x38fea92c568b5457,0x545540f4b9482709,0x8111f14491042376,0xc9609ac112d12084,0x327139249549221,0xd248d49246a46c25,0xc31ca57339a706b9,0x94aa7925ed504e49,0x2494ca7132490180,0xe0993240673c8ffa,0x407951ca7444180c,0x8208248208047041,0x340001dc30c08dc6,0x232592c9603c180d,0x91bc5d901dd04105,0xb648939249246a46,0xa2592c964b05c608,0x3e0b2a86e15003d9,0x1bd0411a05d4ea5,0x2154a82a30aa040,0x2a92d65902c90702,0x9248140a4814aaa1,0xba055150220820c2,0x10c4106043820ce3,0x2383c46ab45,0x92c5145145162400,0x19c0004068000068,0x8000055aad54582,0x4b064608a08a4a40,0x94220d00000d,0x1000005329aa2f8,0x2e30646094c1142a,0x6492820804d1a2,0x52692694a82a30aa,0x402ab8d021544a0,0x5c22104905249029,0x554574902a8ed028,0x1408c302461b5181,0x230c0913c90ff000,0x1294e52985f8314,0x5145145252000027,0x8011048340002350,0x5329aa238213,0x8228253045db6183,0xf086d86089a30449,0xc000004ca653541f,0x14554a628aa86e15,0x3249402f410468,0x149a49a502154080,0x5509d2a083e1544a,0x5c2210490524902,0x814902a8a814aa05,0x51441040489a8820,0x2441ac0498c00007,0x5d75d05d91451451,0x450a8c7640174104,0x68175399408552a0,0xb215408055656589,0x4838149240a0524,0xa55503d02a80e81]:=by decide +kernel
theorem a1:Q 16 [0x91000f700,0x4001c844d342492,0xd3bcd6ab20a,0x2c1a58203aa2a4ca,0x41390c08d7104802,0x11bb640265079a40,0x1099449849490552,0x477a49246a491a91,0xb2082092082011c9,0x24d000738008623a,0x5b2c90cb603c1b2c,0x9be2c881ce820829,0x49b2492491a91ac,0xb3496c1a582caa23,0xaa1385400c925037,0xd0411a0526925940,0x85502015594a82f3,0xaa2611088412414,0x9240a05240aa23a0,0x52a8154510410122,0x6a2080911f70d780,0x900002585e555a2c,0xb628a28a28b2486b,0xc5242a490d449924,0xc4c9ca3114556ab1,0x5a2e9918a2d28b14,0x52492490812108c9,0x2422682514512512,0x40398003aeab4b41,0xc8d529aa67aa2a12,0xa00002595012e00c,0x700209200000d299,0x4ee34dc1e694cd76,0x5176c0c705b925f8,0x27c0ce04f91000bf,0x40006c44d3420,0x9200000d2bcd6ab2,0xa2c117c111d5150,0x400001a6a025c016,0xe06a104900000694,0xc8f25a6d56694cd7,0x651408900016e000,0x4848000d0002bc12,0xd2ac14c14d000720,0x4001ca088412400,0x9803935d24ba557,0x494e92994c590493,0x10c09649810f0109,0xf004c4b89a805382,0x3c94580bc02f1200,0x13e000a080d00d34,0x209200000d2592d5,0x6412582e30427045]:=by decide +kernel
theorem a2:Q 32 [0x1b6c10,0x4100f6069a11346d,0x89449c02600014f3,0x5ab8b6d2f55d5457,0x540f910000940401,0xb0044d3424920003,0x4051cd6ae20a4e0d,0x2c101d529a5ca413,0x90c510080680211b,0xb2c1340211848021,0xd12612524a7a49,0x28e924924fd246a4,0x6924a08212a04928,0x844224a352492352,0x4e335e38834b05c6,0xb2a99f22084a820,0xa4126c9246a46a49,0x38cd74e20d2c1655,0x17d5718546249282,0x804d1a1d2692694,0xa82a30aa0402ae28,0x10aa261108841241,0x49240a55533d240a,0xa2fa050281c2b413,0xd4ae752b90aa11f3,0x1385573827821184,0x1009a018c3044038,0x1d91c483810004ce,0x69b8041cc03857b1,0xdb6182611013dce1,0x5d33bd8857034e21,0x5d48561a46184201,0xd48ad2fd81789069,0x49f020004020100a,0x12a0000259500350,0x8f801249200000d7,0x6974b39c2e694cd7,0x5d176d8947c943c9,0x3fc935e10ff22f24,0x8222e1052080d342,0x2689264400072107,0x35aac8ad16a99ea8,0xaa86e8200000d350,0x350878035492480,0x35d35b273559a,0x5335d74502128908,0x7a082189c01cc000,0x4f385569d453483,0xc8821ca0a4126252,0x4908d2403492e4d6,0x4355baef253e4d6e,0x8b20d21243025d20,0x11f6483fe0021ee0,0x904ea2960d70a2c0,0x5e01724940ff4104,0x1128844944949249,0x2351a91a6bccd683,0x45834b041f059545]:=by decide +kernel
theorem a3:Q 48 [0x9a04cbc5945a,0x246a492492c4bce3,0xcca2bd12e4922931,0x32492609933988c9,0xccd1184325d26ba4,0xd7492f935b2cc924,0x926d2492609e9399,0x39d099a12c9749ad,0x967935f24b659904,0x9310c09649810f01,0x1f600991710bf013,0xf06b25160df037a4,0xca41384c08d71449,0x1042376c96656099,0x44821324e272492a,0x92483a4915e9248d,0x48d4046820809406,0x8479061a08249249,0x2491ce4763e0709c,0x2e1383d36e88c541,0x4104684d08f20c3,0x41021a492492491c,0xe475dc96135584d5,0x69b74462c82499f6,0x911cd1f7a092b90,0x4cc388bf800963c9,0x5df22f22c905e491,0x878a225490de6434,0x9d249b4e613918b7,0xc6c578d297d22d28,0xb1581f220bfa0820,0x8236218d35249249,0x235259e374e20a4e,0xa2c101d517421e2,0x4c70925779241090,0x835027b138c64827,0x18c62418f6259389,0x83c4e256f271396,0x7c4e451861249099,0x2484e4924d24924c,0x639249b2bf2655e6,0x86381c964b2196c9,0x64bc59458bb2bf96,0x50a256db12493b04,0xf224a389e722892c,0x978e22b458ac978b,0x22b45c8abc51444a,0x924936924e74e742,0x612c974e3496e966,0x9458ac9684a80000,0x965404b80d400924,0x8000035d4fdc69b4,0xdcd74d29ba29291a,0x1095095044a21125,0x1252492492359ad0,0x72382e825335d35d]:=by decide +kernel
theorem a4:Q 64 [0x492699efcdf,0xe79f30f9df8497d9,0x79d04105b624139,0x249246a46a659c71,0x7105e6092d503f6,0xd8677c21b6182268,0xc4a24e0000026eba,0xabcc515574515503,0xe4d2075c36f1cf0b,0xf83dc971e441cf41,0x414524d9249248d,0x48d659a710710595,0x40754964a40001c7,0x22090680000680,0xa65354070496,0x8a094c1140002d8,0x21184830d6043480,0xdf80db802508d70,0xaee8d688f00b8132,0xc1bf4100909a0013,0x1324ade94f4e,0xa21c08900dba0800,0x44803400004ce59,0xd28e8ef05391046f,0x2872829241b24921,0x1a4034925cb2fb8d,0xf26be5de47f41c0f,0x8905c812f2828a49,0xb249209a4b9492e5,0x9a63749ae935f253,0x2bc07d90416a04a0,0x35b027139249af49,0x34e924b535b0e070,0x9d2c26e34fdd11b2,0x681af0cf92af83f,0xc0ef91712069c32f,0x157073c2ff13fb20,0x8208dd56c09c4e49,0x267d24cba4908d6a,0x6b2592d964264b35,0xbacb3098133e4a89,0x144e48d492492509,0x2d171a2f34496907]:=by decide +kernel
theorem a5:R 80 2 (p [0x41000,0x69a809701a81a8,0x492400001ae9ad94,0xdaacd74d29ba2800,0x4611a10d82118483,0xd04800f780eb801,0x1ae163d52d14e017])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp8u4d3
namespace Cp8u4d2
def R:=h7 B p8u4d2 p8u4d3 82 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d2 i n:=d1 Cp8u4d3.safe ok
theorem a0:Q 0 [0x2,0xa0d26949b40894d4,0x9d020d4083494821,0x2a47c2344a894422,0x1104909a49204d1d,0xa35240a0502813dd,0x941aac17412982ed,0x3c826d26c4f945cd,0x4d069a55a5515b6,0xc1041041ad820820,0x820826b6636ab75d,0x3d94dd75d142a006,0x492821e8208d1293,0x4934a042a8100ab3,0xb4a8283855130884,0x420920a492050292,0x553fd029540aa3b,0x3dcd76345db4bb41,0x7b407a5f6080cefa,0x4d04d099a0d34ab4,0xaa2ba41041041041,0x4139c104151b2c9,0x6cb67ba59ef06cb2,0x6f8b480c1019ae09,0xa09a733415415677,0x499ea82a82082082,0x820820820aad568,0xb2d9ee4628a28a28,0xa73941858268269a,0x6f7e0aa0aad354c7,0x5415410410410410,0x4104105d76974bc5,0xc8c365375d745104,0x101226a20809106b,0x125b80001297f29,0x4e478ce2313e50be,0x503c94800016e004,0x4120d00000d00000,0x13e4baa578243822,0x3821f82138541ba9,0x41340894d29d020d,0x408372411a1027d1,0xa2559648920ee524,0x90268ed1a9205028,0x1408ee4b6daac129,0x825305da7904d054,0x60307925c1341a41,0xa41a4562b0410410,0x6b608208208208de,0x4bcdaaca6532994c,0xf6e94c50a801ec81,0x1e8208d12ea75281,0xaa5415185502015,0x48759640b241c0a4,0x92050292052aa8fe,0x815476811dc6f5da,0x2ed0ded05ed01e99,0x5820319c1341e426,0x68348348348ae904,0x104104104104117c,0x1ad824b2592c967b,0x719ef064b6457169,0x1820313c1341353,0x6682a82a3a415447,0x550410410410410,0x4104155aad164b3d,0xc8c5145145142728,0x22304d04d34d8982,0xa823b1582a87e0aa,0x820820820820820,0x82532986ee3a9c8c,0x36530dba1b142728,0x2230650bc1341341,0x5415415427541f54,0x1041041041041041,0x4a65305f0628a1b,0x298a28a2d3282030,0x6503c13413415415,0x411dd20aad304104,0x104104104104175d,0x1d914575d145145]:=by decide +kernel
theorem a1:Q 16 [0x48842e820828a,0x49b2492491a91aff,0xbdf4b2e0abe09cea,0x95ea90f8c78c7a94,0x2309c1fa95ce15ae,0x49d573b6d9138915,0xe95edb1389075ade,0xe7624981c907024b,0xff8909e04909e049,0x64b15b8d964564b7,0x7dda4c7498c87cea,0x63d4c74d34d34d3a,0xd9e2ba69a697df5a,0x697be931d3ad24b2,0x59acd6cb24b259ad,0xd6590a801ec83ce8,0x208d12ea752810aa,0x5415185502015676,0xb2c48241c0a49205,0x292052aaa5e8154,0xaf40bbe6b5da2ed5,0x5ed37ed15c410418,0x4218820c087047d8,0xc000008dd711b9ee,0x3b4e0335c062788c,0xfc2b413d4a1184d,0xcfd4ae752b94506b,0x9cb04f6423451213,0x403db624924139d6,0xf73b124920e051c4,0x83814536882d792c,0x56a78ad562b55b6d,0xda79a7c6fba79b1e,0x9e4c613a69a69a69,0x15fac574d34d22ba,0x69a4574a0e98d92f,0x4777aad56ab55c6d,0xd558b8579f7b38fb,0x6d092484f73a9d4e,0x15d3e3c2bd4e069f,0x1c34934edb124920,0xe076249241d48adb,0xf05e241a5b7c0c20,0xc20b5f1bf547f517,0xea2d7603d2fb69e9,0xe69e487c98c274d3,0x4d34d22ba69a69a4,0x562b67e9a456cbd2,0x2ba4964bc712d96c,0x964bc59458a15069,0x34a4da041a8106a0,0x44a6c4c948d084a8,0x2344a89442211049,0x9a4920502920502,0x8d358f40adee341a,0x9e0ba094c1769e41,0x5180e9362609a09a,0xd34ab4aa2b6d820,0x82082082082082c3,0x826b35f9f77bae9e,0xca6ebaeba1500324,0x941040268d129349,0x34a5415185502015,0x676810aa26110884,0x124149240a5555fd,0x240aabba0502815b,0xcd76351eda5da1bd,0xa03d2fb04da4de4d,0x8984cd069a55a551,0x5d2082082082b382,0x82af82082e335e3,0x89ee967b71e2caae,0xed20304d04de4d89,0x9ccd0547482acec1,0x5415410410410410,0x41041054fbbd47c4,0xf7233dc8cf62d4dd,0x186048c36a302461,0x812632537c00004a,0x9fca93a1e77c2cd7,0x942f940fdb619370,0x86d86089a3128938,0x9a3e8baa83b,0x6ccf54c7541f552f]:=by decide +kernel
theorem a2:R 32 10 (p [0x425400004b,0x2a025c06a0049240,0x1ac3d0f13a6dd,0x7353f34bf940f410,0x69a809701a81,0xa8492400001ac3c9,0xf07a6dcf352734a7,0x940f0a8375282681,0x129b47a041a8106e,0x48234212a344ab2c,0x48241dca49204d1d,0xa35240a05028177d,0x96daac174174129c,0x824988604b24c087,0x808fb004d3f89338,0x143893c971c21e08,0xf924127f08290406,0x9a11344932200039,0x123c6eacee2b6fd5,0x5fd59bd51fe44009,0x9c0010001b1134d0,0x82480000363f8bd5,0x97c16dc15dc13fd5,0x95d2e5209c260527,0xc51244108ddb2582,0x6b04234482100c9c,0x4e4925524a474928,0xfd2491a91b0b5e8a,0xde89ee88ef0c70c7,0x295cce69f1ae652a,0x9e6c7daa09c92452,0x994e264920301c13,0x26480ce798df494f,0x317c0744418090e3,0x749ae935d237bbe0,0x3c82082482080470,0x493400087c42e047,0x1388e0f7db4e033b,0xc0633bce07ec843e,0x82082db1209c9249,0x23523540efbb6d9f,0x5670507045f552f])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (s a2)))
end Cp8u4d2
namespace Cp8u4d1
def R:=h7 B p8u4d1 p8u4d2 42 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d1 i n:=d1 Cp8u4d2.safe ok
theorem a0:R 0 9 (p [0x41040489a8820,0x2441ac0498c00009,0x54f95474dd0f119b,0xf291f289e1506ea5,0x4d0225354740835,0x20dc90468425468,0x9565890483b94924,0x9a3b46a48140a05,0x28f9eedb35c12dc,0x11fc10fe9e413415,0x180e9362609a0d20,0xd34aa2b158208208,0x35b0410410410517,0x3bf96679ecaf3d8e,0xe7b0dd3f01c2a007,0xb209ba082344ba9d,0x4a042a9505461540,0x80559dacb1209070,0x29248140a4814aaa,0x97a05549d028fa2e,0xbb31ed29ed1bed0b,0xe995820343c13693,0x4266834834d2a8ae,0x9041041041041041,0x41c13fc13dcefe59,0x7e7b27cf6339ec27,0x39c07a406080cdf0,0x4d04d4d9a0aa0a8e,0x90559d82a8208208,0x208208208209ae67,0x98e5f9ec973d8be7,0xb07d960384e50446,0x9a09a69b1305504,0x762b0556982a8208,0x2082082082082096,0xe5794e4fd4c970d8,0xae1b05c360384e50,0x4460ca4782682682,0xa82a82ab4d521d50,0x4104104104104104,0x11fc771bc67a98be,0x1b15c360786c07a6,0x504060ca27826826,0x82a82a823ba41544,0x7041041041041041,0x410fc370bc27658,0x3e1b05c360786c07])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R:=h7 B p8u4d0 p8u4d1 9 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p8u4d0 i n:=d1 Cp8u4d1.safe ok
theorem a0:R 0 1 (p [0x299410183291c134,0x13415415411dd20a,0xad30410410410410,0x410411f8dc5e2765,0x87c36170d83c3607])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d0
theorem close8u4:¬b9 full b4 (b7.p6 8 4):=Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d7
def R:=h7 B p9u3d7 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d7 i n:=d1 gh ok
theorem a0:R 0 2 0=true:=by decide +kernel
theorem safe:∀ i t,p9u3d7 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R:=h7 B p9u3d6 p9u3d7 2 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d6 i n:=d1 Cp9u3d7.safe ok
theorem a0:R 0 12 (p [0x1b098907,0x83c1e07d89d00e07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R:=h7 B p9u3d5 p9u3d6 12 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d5 i n:=d1 Cp9u3d6.safe ok
theorem a0:Q 0 [0x48249890f8,0x1e1f9200071209,0x5900136924d6493,0x121780411124810e,0x242e859b05c682ec,0x707a4901c9924c4,0x891000084c926249]:=by decide +kernel
theorem a1:Q 16 [0x42f9348840c3,0x5809362666180,0x1200124c4c9369a,0x4824d24931331263,0x9312270531387c51,0x45990cb1334924d2,0x1249209245849217]:=by decide +kernel
theorem a2:Q 32 [0x24924124,0xc14992092490484f,0xd241242785a1909f,0x3138914498982093,0x1308e01bc8e3f145,0x16184202184006f4,0x82092487e00dc7f2,0x4005e2082c178dd2]:=by decide +kernel
theorem a3:Q 48 [0x5809369b5d80,0x5b4000d8000000ae,0x242beee1924d2092,0x4934db13a1924d21,0x3249ac926d00826d,0x86d0c789924d2690,0x924904e26184f149]:=by decide +kernel
theorem a4:Q 64 [0x124cce,0x2fcc613c90bec5f0,0x20021c000001a8c0,0x24c4c802014000,0x240190004da48249,0x26324c4800010890,0x249000141a8400]:=by decide +kernel
theorem a5:Q 80 [0x1,0x80800c0040003000,0x840000010,0x108c218005f0,0x2c000000211ac22,0x11b0966c00d80c80,0x10009da9200c040,0x492682801000be0,0xc000000800001a8]:=by decide +kernel
theorem a6:R 96 4 (p [0xd84c368498759,0xe850c34d0930eb0,0x264009802000000])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp9u3d5
namespace Cp9u3d4
def R:=h7 B p9u3d4 p9u3d5 100 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d4 i n:=d1 Cp9u3d5.safe ok
theorem a0:Q 0 [0x670be,0x90462339461a2228,0x8491151000479088,0xa8492012c9008358,0x9201469b69b680,0xe300af36c0860424,0xbd343003c036015c,0x4a0d000730049ca,0xa0942924813e480,0x420fe44204144248,0x20809e4520414804,0x800924d0c9249212,0x6409f2408f212648,0x2eb8906f2603f081,0x7824011e00845200,0xe6008a208225001,0x244a401fa0803741,0x2289445e45410429,0xa924902f409c0fa8,0x8a28944446228808,0xa324820170843208,0x534226892044e60,0x73924864988003,0xe490330424b82192,0x78020007800041,0x200014000d004920,0x801c210c82014d44,0xd25892044e600073]:=by decide +kernel
theorem a1:Q 16 [0x4880,0x2dc034050444534,0x208d480340069b13,0x9100057800200036,0x2269a124900009f0,0x14c5387714a628b,0xc227c084008a61b,0xc968a68542a176d8,0x4ba6936025f01088,0x7134c13c41600000,0x88940490005001a0,0xa00189c108c2409,0x7810c94000ae0001,0xe043420805b012e0,0x26c24d84be0,0x25930103fe109984,0x78b051248208f082,0x904029a113449022,0x3908a08d00006,0x801104810e000000,0xfc418120438453c,0x58288007f240000,0x37890003f80680a0,0x80534208d4803400,0x69a1bc077920c144,0xbd22045240ce09c,0x40deb49205f000f8]:=by decide +kernel
theorem a2:Q 32 [0x100,0x4840034002804844,0x9128036037c20800,0x201400001ce04826,0x9b0dfc53c25f0b85,0x1451308009009847,0x800902c209028009,0x140000000d408a20,0x86ba090a4a090085,0x46ed86d80d705,0x3245f810e0502edb,0x298299233c12c0a,0x5db6053053245b8,0xfe0502924938924,0x9270849033e1380a,0x500918f22000cf0,0x40006c44534208,0xd480340069a4a400,0x63801104814d00,0x28000022340101,0xa0292482fe232092,0x20120000810,0x8008000000048,0x20809905f8820244,0x2de122b200000af]:=by decide +kernel
theorem a3:Q 48 [0x480800e80,0x91a9200000cd,0xa28a88c352239422,0x2228a22a288a914,0x5b048008241d48,0x2480000400490005,0x1a0023e093c906,0x51107488114908b8,0xff108fad24843c01,0xee08b90f4823118c,0xc44445189222a200,0x8f2b008283fe126,0x1261109309204271,0x309c3de190c85208,0x228c4401c8002514,0x41048129009220e8,0x7f8f751145128888,0xc19144228a226025,0x8000000001df2200,0xef00040006c4453,0x4209200000dd2840,0x1a16037f0846b,0xed650820a5000940]:=by decide +kernel
theorem a4:Q 64 [0x90177404002400,0x340068022340101a,0x292485bc2301671,0x2400200402480010,0x2000100120000000,0x9041013216f10404,0x890afc2456400002,0xaf21679042be2052,0x888a73124c88000,0x14e62c880055c001,0x721114d091a92,0x6802120684925b0,0x4ba12032c921e78,0x6c214fd220014f01,0x3002820e4d445342,0x46a481a00db02982,0x9923bc12c0a05021,0x4a0800e80000091,0xa800000902c20902,0x8048645000000035,0x27e066ca392716e6,0x28a1044de0592002,0x492411a0048d10c2,0x4fc08442112f23ec,0xa26e8542a1524497,0x8002c12010412092]:=by decide +kernel
theorem a5:Q 80 [0x221,0x20a2124104d2290,0x20a4024004926864,0x924909321af921a7,0x909324159c499f93,0x130997824069e008,0x452000e600850091,0x8e4400390012904,0x1033e8234946928a,0x6f989a08214d4924,0xa490432e1052080d,0x3422689264400092,0x49244a4c2742408f,0xb241872468616f04,0x8a48a00261c10640,0x7982410e14017700,0x941220c207d8533,0xc0130c788017f000,0x591000c7800200,0xe42229a12490000,0x6824d0820112483,0xe80c002ce012493,0x8924930e49226789,0x24084bf93898615f,0xc2922c29000bf800,0x235106a20e668492,0x4000053412058412,0x504866114000000,0x16492485b80bbc9,0x2079c0cb20610a7c]:=by decide +kernel
theorem a6:Q 96 [0x1b6c,0x4ba4ba4bcc514517,0x1cf124804b240206,0x600248351a082410,0x4124000000004c20,0x2402639e0492087,0x3c20a4100a6844d1,0x24c88000e40c4812,0xe00024000c780369,0x80976800d301a61a,0x8c4e9b6c4ec4ba4b,0xa4987145145c6bf0,0xdb625d25d25e628a,0x28b8e3edb60e8745,0x1417f02833f0edb1,0x2e92e92f3145145c,0x6df6d36133da638f,0x80a36d3426ff6871,0xb7924e5050052487,0x1e2804db618df843,0x6c30445189449c00,0xe62c92086dc20a,0x4100a6844d124dca,0x2000981c9ce4e505,0x4a1492435f24004]:=by decide +kernel
theorem a7:Q 112 [0x9,0x10c300004100c2,0x8061452044a49d9,0x529524900d129041,0x42546928a6c26d7,0xd14d8411a6a49249,0x6db0410403d81a68,0x44d1b62512700001,0x2804002400e4000,0xd024c64082018520,0x34d111371924c880,0x446880d00052482,0x2320920010020120,0x1000800020,0x2500094282000908,0x4a93b2800012c880,0x681280a0089a684,0x6a49006834d6be04,0x880004a0200d8022,0x69a9249000421000,0x1200861002000,0x948200000006a2,0x400861004275c0,0x75d2450441b9220,0xd01108a35228a451]:=by decide +kernel
theorem a8:Q 128 [0x92484f3aacefe,0x228a29df49046731,0x1504451491511e62,0xc92464124d8812c9,0x30670119004c73c4,0x1de32d820b0c34dc,0x8034d3690c0b2090,0x824c73c000408000,0x1041c8100000000,0x400800400ef0001b,0x6c104100f6069a11,0x346d89449c026000,0x200000009000000,0xd001b22000128080,0x360089a684924000,0x6810a40034094046,0xa20e601a6846a48d,0x401a0d3400090b00,0xb0270000013d826b,0x9420b6d84d801b2,0x82256434c30c4e1,0xb0500196c0000728,0x2011089288000039]:=by decide +kernel
theorem a9:Q 144 [0x1a6db2c84da6,0x321fd8222652418,0x842e0645a1748c45,0x2288451464462202,0x2881048208201000,0x12009081240,0x20120f0121b90820,0x823463ffb061c231,0xc46924908d24921,0x1a1184108c2003c7,0xdf60c3842c134924,0x92492400682084a8,0x201c408682092492,0x492526c7ff42a213,0x29b4c81d4cb1b209,0x24c7ff1f7c5b82c1,0x70ab1f7404682025,0x1ac7be10484a54a,0x5480692490194410,0x4001904230904924,0x96c030c0004a030c,0x30186030f23de020,0x8000092490e07bc2,0xaf0a1160502a0104,0x2309048f3a492492]:=by decide +kernel
theorem a10:Q 160 [0x910610,0x62124fc013077880,0x324800033e100024,0xf000090000005001,0xbb69b6c46091e6d8,0x32032ce9a188de01,0xb048e02506800398,0x2492498c08fe490,0x33032c802446f009,0x23f004002400340,0x1c8024c64111b841,0x482034d44d644932,0x2000000001800104,0x100000020104e849,0x8bd24920105bb8,0x458d917c4eb8a2c9,0xa145e89c87e228a2,0x8000086002082400,0x20b24022709,0x249008244dd08da2,0x7800091451006382,0x3448804c84832900,0x43e020f1b69b6d,0xa6c30d36266d10bc]:=by decide +kernel
theorem a11:Q 176 [0x1b,0x200000779a803722,0x69a3049046806800,0x1a00000002400000,0x89006b4100808900,0x6800084040244228,0x8800000d81ac2182,0x4a0101cc00001b03,0x5808000401034000,0x34000271938a79a,0x6512c1a70138e1c5,0x3cd12c2470c81038,0xc324e21e60978cb8,0x138e629908fc320,0x96040e30ccc43ce2,0x3784962071866621,0xe7057e25edb0974d,0x26c0b7809889a635,0xf0c17e00189c1321,0x20ce189280091c00,0x8fc2c80006025c02,0x4fc2e212490004a0,0x4d849b16f012c980,0x659c21331cf105bc]:=by decide +kernel
theorem a12:Q 192 [0x219144,0x235849422584941,0x249235252492435a,0x920e640e84405244,0xa48245141cc91146,0x4806250430358086,0x270000036d8210e3,0x9e13d81a6844d1b6,0x2511826026000026,0x11081290000013,0x2c0d682012134002,0x600006c0d6020121,0x40730000a72a251,0x94b44b44924ae924,0x90412264892e5249,0xd24924004af32c,0xd682012011b3400,0x2600000376400000,0x1a000000089006b4,0x1040409000d004a0,0x12492435a484068,0x80d8118a48920004,0x8240d41249240648,0x2001ac0032400000]:=by decide +kernel
theorem a13:Q 208 [0x20000001,0x248000000012412,0x6931af32f98c45c2,0xde48b820001a0e40,0x2000003665e8000,0x9406804dfa17586,0x3049240267000926,0x26624c6137835c64,0x22c14f2459312133,0x835c6422c25f2463,0xc880097c00100072,0x1114d092480000a6,0xa9ca8a244acb2492,0x492404cb035a0804,0x84d0009800000000,0x2490025000128,0x89006b4100008,0x900680000a72a244,0xb312456d924924ae,0x9200248c99240349,0x249210061008d402,0xc12404000c027b6c,0x308401a69b486141,0xa489201a492492]:=by decide +kernel
theorem a14:Q 224 [0x6db0c,0x21c26e401a69b486,0x1d95fec15be10e01,0x90f60eca2155e36c,0x4c24e0a9c0000104,0xadc339162660d60,0x238d81af00824268,0x4c000085008244,0x23910004c0000db0,0xda18f12157835920,0x1c3211605924d953,0xe35e6722f1bf854f,0xc9208a7c20a4100a,0x6844d124c88000e4,0x5000000108618092,0x4000250009241244,0xff03214bcc416e0b,0xf84438014b84a3f2,0x1b04a1c20c341200,0x2770049049028f0c,0xc4582ef0d7094e41,0x2498c614386616c3,0x305be0ff201244fe,0x9064257988c41678,0x41fc89fe4989c9df,0x1ae331170af920df,0x2402082512412082]:=by decide +kernel
theorem a15:Q 240 [0xd038c324e21e,0x60978e7a098602f7,0x125085df0a082e7,0x1209255e11200c8,0x5ee007a6422c4cd,0x3b26902ef06b8c84,0x5831e48a49248249,0x84c2492173865964,0x22c3205d90002df0,0x2501a61e0c30186e,0x30c3c124900b1c00,0x30100016f8656219,0x493d32240e30ccc4,0x33077e25808d0320,0x12e490c04a0000,0xdb021e1a68627f0,0xc85ae4e20c3880f8,0xd78016ba0967e409,0x24211a4163a04e00,0x277000026c167864,0x94589980af8d6492,0x124e319302c70cb,0x2c8c417f067f65b2,0x9965a62661308000,0xb240609083680000,0x924d6493698d,0x795fec722f0b084f]:=by decide +kernel
theorem a16:Q 256 [0x132c18ba086004,0x34000098025000c,0x274961e927a6,0x52ad3a9202061e02,0x4a001401120049,0x5c4072034145006a,0xf64806900d08d2,0x180e2693ed28823,0x4046840220208000,0x4b65964684123b2,0x23224ec908c0099a,0x820b2c6924ac6a46,0xa492491a6c4d4014,0x12248d4923524920,0x234624260e120c3,0x416002bf01978030,0x8c2118411baa0035,0xb0249272492d7492,0x9749246c24a27540,0x25be108c2849492c,0xf4928f49244a4684,0x17b874d411288449,0x449492352492469b,0x321962668190c1c9,0x2d82d812f8500307,0x11b90c4a4173a01,0x6002ff0026f00492,0x6997fe35e6722f0b,0x88fd9011a0b5025,0x1ac23c09249c908,0xd4ae34806943a492]:=by decide +kernel
theorem a17:R 272 14 (p [0x840c3000,0xe8652070e8140e7,0x5809362666187432,0x49ff0e81bf85c02c,0x4c0e860e49f70e82,0x9e150c0860201d05,0xb428740a1ddb1243,0x4ec4c84ba4ba496,0xc5145170a0040040,0x402ff000011a000,0x490002ef000001,0x2004ec2c7d2e747b,0xd3a05c30da18e1c4,0xc0e874514320502a,0x12a0000359700c7f,0x4253946082952025,0x961324d213893,0x1e63f98bc660b051,0x45240400013b0b17,0x4ca55a740b024924,0xb0c104924b040002,0x5129b8062fa129ca,0x30f082952025000])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17))))))
end Cp9u3d4
namespace Cp9u3d3
def R:=h7 B p9u3d3 p9u3d4 286 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d3 i n:=d1 Cp9u3d4.safe ok
theorem a0:Q 0 [0x1041ce020ef,0x48248d091a1048d4,0x9225309725a25314,0x544a628a28a88468,0xa186110842a2,0x984792d0a8a68542,0x890c2020e790c321,0x2100008a68a610e,0x4b42a150a8519508,0x4a840234057601b,0xe0002cc80418e120,0x15ea000005f0051b,0xae0356590c95185,0x934af2c890989a38,0xe4d257a284b08f44,0x88d24a6057505402,0xa01bb20804680280,0x61046890201e04,0x308061204b192000,0x25005000278028c,0x43c43d86108970b8,0x878861bf2bfb0c21,0x1286794f0b8979c6,0x2fc0783c4b00384,0x29c964b180439223,0xc2800500ee0de08e,0x50171414c0540e7,0x4100835c0140842,0x24402e4244728a4,0xdc01425ca24,0x20cf4100c9d92c13,0x5822584032713924,0x92a92067492a9007,0xa482a031f6402fd0,0x5504681753856810,0xaa0402a84facb2a8,0x1648385495490285,0x4954aaa16e855454,0xc28a20a0af45041,0x4e1029a151058840,0x280aa8a8829500a5,0x402084fa54221144,0x1441000201008041,0x2f9025c047843a2,0x8a00b54172905ca6,0x480b9482e02e5282,0xb0583f8a010582,0xc244505820b44514,0x160b02714160a204,0x8803ba340a951ca1,0x22081052a0e0c528,0x2a406029594a05a,0x502954aa4950454,0xa552a1513cfb200,0xde820819c7385785,0x6810aa54151a0402,0xa92d6d902c915ea5,0x2492a954aa4aaa00,0xe95a417e90575413,0xc11c0ff9540de9a5,0x5a551706aa0c0bd5,0xa69a550275555555,0x407d50a8c644005d,0x401e05425319408,0x552a0b21500aa4b5,0x1494c0502d5491a8,0x149542a555007495]:=by decide +kernel
theorem a1:Q 16 [0x9ac1ac1a,0xc04c36082024482d,0xf01229e00004a30f,0x294c37e57c514514,0x514045212a081040,0x141452081082a810,0x2fe9148a44140a20,0xa492050292050281,0x6235040252416f8,0x24c05dc14c063e14,0x14c0a05104135048,0x82de209a8244c489,0xf81a8006b294e529,0x85fe0c5145145164,0x9208241b14f14f0b,0x3e25e170a28a06c8,0xb3a082040bb2081,0x4200815559640b4,0xe052490281492aa,0x85ba05024924e249,0x249c21246b090042,0x29829815f84960,0x502814045202be82,0x541a8102a2904084,0x821502829148a05,0x105105105240a050,0x28140a0502810476,0x81049401a0000d04,0x843014f0012855d1,0x4e111f415e854534,0x2a21000000124824,0x1414c08ba258141,0x4c0a4a4000000301,0x8000029829810f44,0xb028298176181236,0xc30a78246048147c,0x9027f802994ca65,0x31371070a7258a28,0xa292900001470022,0x900006a00034034,0xa653544bc1258228,0x253045252000027e,0x1a11048000001a0,0x1a5329aa1fe084f8,0x22825304508306c3,0xa0009b801502a04,0x2a010a854112f0aa,0x5618450450824,0xa14000814020154,0x49e911f0445c110f,0x10707904e60aa0aa,0x87fd28315904104,0x10410410410410f7]:=by decide +kernel
theorem a2:Q 32 [0x41107a0887d209,0x234246848049223e,0xe3beca242e28a8dc,0xc514515108d00001,0x430c2210021546c7,0x5d942ab9a150a243,0x80883e430c84084,0x881d0f78e7b,0x28542a150b144644,0x60291a8c052351c9,0x1c894b2213449451,0x8da28e449451d89c,0x8a28a20229046895,0x1a1d40828a468453,0x12a340ffa12a4510,0x9839a3511ef45146,0xa351a8d491a8d46a,0x34034034089003fe,0x805c8043c9008d01,0x4280a8108944292,0x4000a80000150058,0x8a20b1f710d8918d,0xc488f7c914e42451,0x42a41044a28d1510,0x5145045104545144,0x1145451441140452,0x12a081a0a0414520,0x81084a850aa45228,0x844144149205020b,0xa8149028140820b4,0x82094464924c3ae8,0x6fd2480108840000,0xc422108d1204030,0x112e104308070825,0xe840e7a4000001b7,0x57c01401401974,0x8608491294a50108,0x702a702d11524aa,0x492490d78090290a,0x90a80540c7041008,0x21e7005021000910,0xb909118a2900001,0xa700d120ef81d71c,0xf4514016a82e320b,0x94c90171905c05c6,0x5041120b058e38a0,0x10582d044505820b,0x44514160b19f4416,0x8a002c6fd01b741,0xd7839a540d382c1,0x6820414a841a5420,0xd02c160b05d21069,0x5058cfa4954aa552,0xa954aa552a06480c,0xba082340b9208108,0x20a041596241208,0x524902814902814,0x8231e0d54641342,0x53461d0350029bb2,0x85dc202ae253565,0x92281c09a2a49205,0x292050268ed0281]:=by decide +kernel
theorem a3:Q 48 [0x4925b,0x80d44a108252a091,0x6424b64a25429b10,0x98cc91464985e721,0x50c2d24a137a2512,0x280a806924a08046,0x8028000610468902,0x649043483213cc02,0x5200001d0050099c,0x5259248649221,0x489491496492196,0x396c92442091295f,0xccc91492d92c8661,0x2b7659053ef37992,0xcc30c24c30b24500,0x14794392f8144cc0,0xa48e2a4024248a04,0xca80840348bcd420,0xb445492552481492,0x40a42a4814995084,0x57e0201c3b201328,0x3cd0403849849492,0x4aa44fe92491a925,0x614510510d14115b,0x8426685441840308,0x5041aa55e882950,0xa5402094ba20845,0x1451051040008040,0x2010450a82a72494,0xa7d0414cc0a4b6c,0x96da042a8100aa52,0xe8984424c2db2454,0x924aa152552aa92b,0xa150aa8a0229028f,0x40839a08102a2904,0x84182ca54014148,0xa208051088288281,0x40a48140a0502814,0x82285416e440a1d,0x44fe39425319408,0x552a0bcc2a015595,0x2080c0702d240a05,0x24aa05523f495a49,0xdc126f0499c97d53,0x413982a82aaa4aea,0xa0c5641041041041,0x410410493c2a0b6,0x4928123a082611a0,0x5269259408550201,0x5594a82f344c2211,0x58841245492a9028,0x54aa40aa47e8500d,0x45208d12a343a0d3,0x5148d08a62546822,0xf4122884c1cd1a89,0x3a28a351a8d46a4,0x8d46a351a24106a0,0x491b8298298,0x25a140a0a6052520,0x46e0044120d00,0xd0000014ca6a8,0xc7824b04504a608a,0x4924e249249c2124,0x6b00246063180045,0xe07fc113c24b0281,0x40a0229022741020,0xe68102a290408408,0x4182c814148a4510,0x4028828829205028,0x140a05028140823b]:=by decide +kernel
theorem a4:Q 64 [0x9481aba0,0x8d02a04a41004140,0x8295089442208051,0x920502920412af4,0x9028184200000024,0x48028740a99028,0x740b8c786048db0c,0x63048c0c7818f024,0x19b801d75d74514a,0xdd9145145270c493,0x862751a138027004,0xea1d0e8798a28140,0xa0d3c0d9034f4681,0x504a8e7641020a00,0xa5452aad81c09209,0x158a50281492a954,0xa823b40a5554aa57,0x609a082db6c68e30,0x183a1d054e28a1d0,0x28307c86089590db,0x27614525d25e628,0xa4ba28b8bff2d820,0xb61b61b13093b074,0x3a1e628a1d0282f7,0xdb6849276c68fb42,0x4938cff624933724,0x927130997baebae9,0x4fbcc514514c9cbb,0xe14110892880004c,0x9d4f31454ea154,0xcd16fedb04d0416d,0xb19fe030743a1e62,0x8a1d02831f252082,0x66e823494692820,0x92493ae8a28252e0,0x8a0ba096bedb0c65,0xe10db0c113462426,0x89381cc00ebaabcc,0x515574515530f036,0x40c9d4cc0a825418,0xfec82141150056c2,0xbc2920915ea52a85,0x492a954aaa62e854,0xaa55530fa4c1e92f,0xf54bdcbbcb9f92df,0x39d34ab4aa2b2aa0,0xcb5d5a69a4568355,0x555554b3d504aa10,0x4025404680a92482,0xc740016128240861,0x1538580009dc0005]:=by decide +kernel
theorem a5:Q 80 [0x229040839a0,0x6a043a8a40840841,0x838a015052288201,0x44220a20a0502920,0x50208ed028140a04,0x2a3191043947be39,0x4253294a83b30aa0,0x42a0157152080c07,0x2d240a5553d7495,0x40a052a4f3c13c70,0x793bf34edc13982a,0x8275f482aa0ddc41,0x4104104104104e9,0xc10496d835020d40,0x8351cc1aa1673421,0x6820830d42c2aa16,0x4a073e820c349249,0x2471e922526c9a54,0x2c948a4508c94da2,0x5364a28e5d148828,0x464929b45144e64a,0x7616892892882482,0x89288288289a8829,0xb74041020e7d040d,0x472e0d408a50212a,0x12a154410aa20a41,0x28828140a050292,0x5028140a291471e,0x8a451a8a351053a8,0x829104168a551488,0x20b3874510510510,0x5105144105145145,0x1051051051441441,0xdb6c30d8937fd812,0xe92e933325e628a2,0x8b85db618dfc21b6,0x182268c4a24e0000,0x26ebaabcc515574,0x515535fd84db09b5,0xc08786c013a6036a,0x1d0e8798a28140a0,0xddc0910377468152,0xa3942441020a5416,0x452802a406029594,0xe08140a552a92541,0x1da052a950012300,0x1824608d1204c,0x921e69064279e0c8,0x249c90000a01a780,0x1b7800d9c014089,0x36f408e52a0d422,0x4102294a854020a8,0x8180c04039140a05,0x28149028140a040,0xd903674104081764,0x1020840102aab2c4,0x840e052490281492,0xaa9afa0503b5c35c,0x91aec6e181230c4,0x926324d1f00000eb,0xaeba58e5b1451451,0x45189186a0120001,0xd0e8650a0506ae05]:=by decide +kernel
theorem a6:Q 96 [0x948208,0xd06a069290210041,0x4082822510882014,0x4248140a481050dd,0x240a061080000009,0x21240743a2e6b10,0x73e1d02a942742e0,0x128036181200950,0x950425401aebaeeb,0x7337136466ba4a41,0x40d42546928a6c2,0x342491a9246baea0,0xee60a17832305d04,0x504aa02542080468,0xa9216003b090b66,0x1218a0b00107c03c,0xf00124b6e0351284,0x2094a824d909c495,0x9429b1098e3263ec,0x98a63242a185a589,0x41750f1d24904109,0x14a540b15010b18a,0x105a28a492407490,0x2924aa40a46a492c,0x424011229ca01621,0x20084aa251252491,0xffa491dfa4920523,0x704d4b8268201340,0x269dc13d8ec10844,0xa9dd8ee404cd89ec,0x41a89b8e23128926,0xe340068e4267ee0d,0xe4edc3a972a14004,0x3872c13402c420b,0x184984949213a495,0x48f7d24924950a85,0x4949b40d41022525,0x2342087e8075544a,0x2110882482924814,0x9a3b49028140a04,0xd742a36649282a82,0x13468749a496da0,0x402aa17a042a8956,0x110884125d495495,0x4aaa88e920553af4,0xaa55030a2882b145,0x411a10fd1a88308,0x5041a083550dd10,0x52a01050bd2a0144,0x108a28a20a208001,0x827de010081b23,0x41a95013410e7640,0x8295047605680286,0x70295c2b241212a,0x8ed028140a552a9,0x54aa41518924a082,0x13484e0264e24b6,0xd2a0a8d020157140,0x854926110885b648,0xad2a92492aa9eba5,0x52a9515a0f8ad05d,0x3c2680e733ff099,0xfb8ac56aba3b5506,0x7dea8ac562b6da0d,0xb62b54f9d5555555]:=by decide +kernel
theorem a7:Q 112 [0x49241048,0x264a7cabc8bd8c16,0xb85120808600000,0x493e957b142a1522,0xd0b1f7041013208f,0xb10121f7217dc091,0xf00018692eab558a,0x2a2f114514500000,0x88040004300255a,0x151c548d0a8542c4,0x82091e81a823623c,0x841235235248d55a,0xac51414583230450,0x4586110430880862,0x1011fc00024874ab,0x45e28542a150a023,0xfa48228d89106a28,0xd08a35221228a295,0x6ab05a3b82f105c8,0xc514514514410404,0x89a88202441ac049,0x8c000075d75d46f6,0x4514514514054034,0x925040208d00d006,0x2301584689020184,0x862100f0c49c9000,0x467000457004a03,0xa92c704882248946,0x54099501095589c0,0x237a4924917d2491,0x3d240a4681b25423,0x3a08245f1cec9502,0xb40828029514a570,0xaf624122b14a552a,0x954aa552552a954a,0x81120422ba0913c1,0xa844810aa042042a,0x1050301520201c8,0xa05028140a050290,0x281408069a4a4104,0x2546824a46840141,0x1a0a251088441a54,0x60149240a052409a,0x3b40a04d1da04045,0x2081a0a04140d452,0x4212a342a824510,0x8828828849028149,0x20a0520411da072,0x3504025b0831303a,0x1d1b326461d05302,0x80492820804d021d,0x2494082100500aaa,0x8984421024829249,0x55511d240a050281]:=by decide +kernel
theorem a8:Q 128 [0x25129b50b,0x2522914da7510456,0x4a6d2ac94d928a52,0x745d4234508c9099,0x29b44e6884d13992,0x9b44944d24268928,0xa8f926a28a2ea29b,0x4a25290a37025278,0x9231b09d41241044,0x2291412492052142,0x481412490a903118,0x918dc48a8fc914e5,0x194844d4514945c5,0x48a3b0c8a208a8a4,0x8a208a90a8a28822,0x8a81451217909249,0xc8484e24924e50a6,0xc1331263ec985b26,0x298931f7a6389872,0x8616891465895074,0xf70a273a448a8911,0xc84e38924985b689,0x98c9098c93118ca8,0xe98924e249c48a9,0x12a1e4e485c4a7f8,0x2d23137f0a4824a5,0x76c2bc8bd941f605,0xa24a7fee70af0af6,0xc08ac9058248af53,0xa9c2bc2bc2b25b60,0xba7624164aba9058,0xaf122bd482d3bf2b,0x222d3dd10584502e,0x532405c67180b8ca,0x8082f1c4160bd864,0x4505820b49115214,0x160b4ef441608a28,0x2c105a56480a45c4,0x9cf144df46a2a029,0x58a032029505820c,0x6030180e0510648,0xc07230180e80a20,0xc0704c56b21184d3,0x5f209e48a0d21427,0x964bfd908e158061,0x3db6249241c0ec49,0x24838109a8d1c483,0x8124144109a8f209,0xe09d28479648a46f,0x3826847827b211a2,0x8905538278278278,0x2649cc94de1427b1,0x24920e051c483814,0x4544184380870404,0x390d8208344b7923,0xec9c000008d35c46,0x99e8bc4514514515,0x4c08d04c08d04c0,0x8d1cc42d011a0820,0x862391a11e41868,0x21410d2490a80692,0x11a150a9561311a6,0x784c4613119ce162,0x389c9384d2bd29d2,0x7c4692e73859cc46,0x13099cd367309a43,0x84d3613399cd001a,0x434104104038810,0xd049249249209aad,0x178f298e28a28a28,0xa92509e425225bc2,0x449325fe55e2dc91,0xc160b85104218830,0x896e210c418448f2,0x701a81a80234af11,0xaad165b145145145]:=by decide +kernel
theorem a9:Q 144 [0x66763b0c2,0x112e1733b159fc76,0x18422559758fc2ec,0x732161d967621985,0x5fd9646261244785,0xa0ddd5bcbbc11,0x3aaf883815201212,0x44a32a04ca808589,0x20b4454925524924,0x5be9029205215265,0x1212cba08064ec96,0x65221321624e2724,0x925524ace9255255,0x7490542b904d094d,0x58f40d432411a105,0x7702aab2c48241c0,0xa492050268a92050,0x268ed02810a82dec,0x82c3a0aa08d02ea7,0x32810aa0402ab2b2,0xca9209070a92a920,0x50a92a9554d7d02a,0x87fa16145105628a,0x95fc20aee854418,0x4030805041aa31e8,0x829500a54020b295,0x884510510400080,0x4020104b5c2a31d9,0x56f4104ace39d8e,0x6502154a82ca0402,0xab2b6c482457a949,0x24aa552a92aaaa7a,0x542a3191055f412a,0xb8e5094c6502154a,0x82c85402ab2a2901,0x80e05a48140a4814,0xaaaa9e92a4a4d929,0xb50b2522914da751,0xbc929b50b25364a2,0x951d17508d14484c,0x94da273442689cc9,0x4da24a2692134494,0x54fc93514517514d,0xa12a006a00080025,0x806a80490000069a,0xd43d914535d14514,0x5842000000240021,0xa2360558839f0,0x2816104824024122,0x8702400000151c2,0x9381562050800002,0x520800001a80a368,0x545942a39742a151,0x43080215370,0x8551b45b28e3d0a8,0x542c3088218441a8,0x10852f00000253f4,0xa3e9eeca150a8542,0x80a6ea5e91400441,0xb1220d44228d48a2,0x8a4545e360b1c705,0xe228a0b387145145]:=by decide +kernel
theorem a10:Q 160 [0xd904100921800000,0x138d324e2b14f344,0xb05efb0c211b60b9,0xf842171f6c4c24e0,0xb7e02d7871b8d967,0x1c5e6f32592d5bcb,0xbf04b9e12d9246a4,0x9244b24e24e24bcc,0x965125a2e701128a,0x491a924922ce38a3,0x8a2f344968b28b7c,0x90971d044e491a92,0x48b30e28e28bcd12,0x5a5674cec82dfa08,0x20b6c4a24e492491,0xa99671c41c417982,0x4b54b3c6106424da,0x430138d33b1,0x4ca25822704b5124,0x924a49a4c4bcccc6,0x6319822f89722082,0x121000000138d33,0x3158a64087825c82,0x8348205b7830926,0xc02d780b4ee371b2,0xce38b2caaf88392c,0x97025b741291246a,0x491a92cccc663194,0xaae9944b9105af41,0x950524932292493,0x2cd3883882f35553,0xd525c882d3a0820a,0x4926c9249246b2cd,0x3883882f3543dd52,0x58ca8402542011a0,0x2bb059f000166402,0x2d84862a00003070,0x47c6c2b80d59643,0x2546164d8e591213,0x134664d19d146494,0x488d24a62ff5045d,0xa806ec82011a00,0xa00c4208d1204ce0,0x4309909064648000,0x74014005ee00878]:=by decide +kernel
theorem a11:Q 176 [0x24ca5ae87,0x2c9004234235924a,0x259402650d426424,0x4984949266749260,0x749248d48d483231,0x24941046874237aa,0x4e24b2950590aa04,0x2ab2810aa261108,0x24828955240a5556,0x5f4902aaffa35255,0x295497292089044,0x8a0212b128ca8133,0x86892491a9029249,0x95d25f7494d0235a,0xc0846a9c84038904,0x19010d96d1249255,0x246a48d481492552,0x55249949a9e13023,0x592a248b4f840324,0x9252259442652208,0x4c9389c924aa4924,0xc5e924977d25400c,0x34be95e35ae43479,0xacd69a1c00d46c00,0xf6411aca0cfe950c,0xeeb6c48245799bd2,0x492accecbe995d32,0x7a4c8e954bce954a,0x230235c4a52100d4,0x42352099090c094,0x5145249205249235,0x248149548148d499,0x498fe6811ae2598d,0xc201c5b64b328265,0x12084ceda2492a92,0x4c5e924975d25520,0x319bd4a35aa4313,0x9acd6a900354801e,0x48261f01d652a185,0xd658944907307a49,0x20581d7fd2fba4bd,0xe814aa052a904900,0xb6c9665609944821,0x3211456492492f3a,0x4902920525526512,0x11ad208d0b139225,0x94884c84c93964aa,0x4924977d24aa4bae,0x9200d37242541046,0x839208d080285056,0x58904834a8c02924,0x8135d40a48140a04,0xd1da076410416c21,0xc4e4925c7484696d,0xd25ab8f1c5964264,0xb59758f659db211e,0x5923cea9620edb64,0x4924e399db627120,0xe076449049070288,0x38907020b2882088,0x3040383290600860,0x271a649c53cd3,0x28960ddd6490492d,0x89c493a124b25927,0x127125e64b25e2ff]:=by decide +kernel
theorem a12:Q 192 [0x2471790470f08,0x2904069a89a73124,0xc88003179ad56694,0x5aa7aea92ba0c0be,0x2340101a029248de,0xf119048175c66c63,0x1160f3c13bc22c00,0x402400009c1d1,0xae329168f1d13781,0x6040002002000000,0x1bfc1ac3291611,0x5c133816410404c8,0xdee208091036fc24,0xc6fb00001b5dbbdb,0x9d89cd6abeca73a2,0xcdbc97c4dc591001,0xb7c034050444d342,0x8d480340069b136,0x1f35aac828b04ebc,0x123f54591001b5c0,0x10001b1134d0924,0x80017bcd6ab20a2c,0x13a705b3d5127539,0x5129ca89220ad89c,0x912d8e9108468905,0x13b249249a5d259b,0x4923704c964b4ce6,0x573826cb2b9cca65,0x1059241d76db2249,0x274af6d89c4ebb9d,0x9125a9c9c0a2c7f8,0x9c4a208200012a03,0x2008c92504023407,0x7609909064211e0c,0xa44e003478003138,0x7409612494512,0x594422594884f0d4,0x9849909449911e41,0x28928b4fc88f311c,0xc6e4c88c44190924,0x94482914d6e8d051,0x9d28924926150d2,0x4bb0922b24945144,0x124104d688248289,0x28824820a8d12414,0x4144145144105265,0x26c784c08d714491,0x427713960994882,0x13289c4e4924aa49,0x35fa4930fa492752,0x340019004711481a,0xd009adc074001357,0x88514804c8081443,0x28a451000040019f,0xc001d001000546c0,0xd6040eec12a02542,0x11ba2013212219c,0x800033b80c2e24d2,0xbdb6d8915a501d19,0xd09724d19d118ce4,0xa8401631213801db,0x4c2e9a666f46307c]:=by decide +kernel
theorem a13:Q 208 [0x1,0xb69b67b7183d3cdb,0x21810bcfe9a18e1,0xf03d7835928b053e,0x1bc0d83d380941a,0xe6004d3e99251,0x6909d4cd03386778,0x52003cf800235106,0xa20e66c4c1ccd092,0x480019655641c41c,0x4129704b5e4e5050,0x4a14924787920020,0x5df0d2e31c8b083e,0x500bf1081051092,0x82699e5f1af3391,0x7905f0a37e0af148,0x1052012002493430,0x3c783586722c2338,0x14027c924909323c,0x3c91dbe424c935d7,0x12eaf2626174f8ef,0xeeeed1e6b56f6541,0xd1664e28db823890,0x3b7c0108a4001cc0,0x9a1d33916903d4c,0xd3b3a03f85009108,0xe4400390028da641,0x68b480e85435e9d7,0xc9482083aba08d25,0x1a4a29be6268208d,0x35249267f35a0c01,0xc164145827de08b2,0x4823a7841482034d,0x89a2499100064f3,0x5aac8ad16a9f3aa6,0x2eaba38241308241,0x20121f6480000001,0xa873f06b0ca45828,0xf02be0510d080468,0x909039b80000e2e,0x13298fe62b145b02,0x3e02be49248e6f03,0x93c92071f8217d80,0x2470f81cbc1ae22c,0x143c214e0481c9c0,0x10009000d0072004,0xc6e9988b47be89fc,0x30b829c8838fa06a,0x828a1b26c91a924,0x8d351a6c4d96692d,0x83b3059543fd509f]:=by decide +kernel
theorem a14:Q 224 [0x136,0x126d03f80964c042,0xfbf8426680f11b7e,0x81706b2516091c0,0x5fc920901e105208,0xd34226892644000,0x721afcd6ab22b45a,0xa88ea8aa85bc8210,0xc41a410862011e10,0x8726c010c6affe1c,0x7c08e01d964b65b6,0x5901e0d61c5d907f,0xf410416d8904e492,0x491a91a99671c41c,0x4179824b54d7e490,0x48200340e304b0c9,0x38879825e1441010,0xd08000004e34ccc5,0x3289699029220c20,0x7d84fdf80263f388,0x3ef920001d5d3fb,0xa35c202e9168adc2,0x7ef0000900000,0x35001a1adc007865,0x22c21f8998764400,0x7e700040006c44d3,0x4209200000d6af35,0xaac828b050dc12af,0x545852003ef80680,0x8d441a8834d08235,0x1a80340069acb2ab,0x20a2c142f0590458,0x220008028f,0x74ce6562b14ca163,0xee08209208207cf8,0x1f703ee42fb7c700,0x1e7d86faecb2cb,0x38e2cb2afe28403e,0x7800001049003900,0x353299d8ac53215,0xdc33220f8e820828,0xa49b2492491a91ac,0xb34e20e20b2a8c7a,0xa4b124804b24020d,0x600248351a07bf06,0xb0ce458141a78077,0x18d080403402d83d,0xb802001c5d329a9c,0x9c5628a9d4f38307]:=by decide +kernel
theorem a15:Q 240 [0x9cc1cc1272,0x8208882739103901,0x30004c070cf4b34a,0xadd75d75d1657c82,0x6f30ce030194c960,0xc2f834834834a8cc,0x70ae082082a30613,0xc104151820820800,0x80128025088000,0x217c35b8652ac3a,0x1d0ea09201144212,0xa09209230ae0b651,0x8da2ab45d45d42a9,0x4094002512e00268,0x18248294000d84f,0x11b22b559aebaeba,0xec411a0234202540,0x20900a11d331569d,0x4eacd877624c64c2,0x4985b6b4c4e31ec4,0xe319391d1ee4922b,0x4ab0930a6f6249c,0xb0b89797591ce0f9,0x242824922b4904d4,0x910405b2c130846,0xb04d608468904255,0x124e27249246a46a,0x49278f4926ff4924,0xa46edb0974d26c2,0x7f011f62699e1e1,0x8dee01ac41f928b0,0x58e037e10e421c04,0x38200988e4104013,0x8249b0003db87371,0x8b223837c710196c,0x72beb3e28023004,0x649282011a03a001,0x18468c057b042309,0x618423c08691380,0xefe000dde0001d0,0x2502302383f83724,0x941046c17c138740,0x4c06498c931a8170,0x9c03871a7187f711,0xbebad408d1308853,0x64bb09292353dfbd,0x7bbba49cfdcbdb9d,0x1a92351a90096424,0x8946540995010992,0x4168a29255249249,0xd7d2481491a90200,0xc4e0846120f9f810,0xc94007a700393850,0x5f0a2d15fa0cf06b,0x590000c04b807efd,0xa84c249200094036,0x9d65d94da2cd999,0xa5395d10d082016c,0x207c000000265363,0x925b5b345b418e05]:=by decide +kernel
theorem a16:Q 256 [0x434208048010,0x27536392ab4ea,0x7514c0ab2004a003,0x4d584312e06a14a9,0x2404a04a01ae9ad9,0x4daacd74d29ba281,0x8200000081d06b04,0xb25561d053c2a509,0x811ae28940423500,0x120b13924954935f,0xa492490291a00400,0xc10000953a994556,0x9d45346b02a50981,0x1ae289220846a096,0x40904e4920524924,0xd5e9246a40810000,0x400090013aa23d1,0x6546d3a9d0293a92,0x800003651a923500,0x94144b80a1dc0000,0x75d9621cd6ca93aa,0xdd75d16191440289,0x709284949249246a,0x4843f8651558743a,0x60dd2b511e8112,0x9b10e8106a041b92,0xa1fc0299a8510de,0xb2c9134915e15248,0xd469b7342a46a150,0x281468e791041012,0x20d602641acc4c3b,0x80000ebb2ac79ad9,0x11aadd7652992000,0x8287704929201034,0x206841d10de15dd1,0x642ac3a1d0000012,0x41200d00009d42,0xa2ca150a9d42a080,0x34d404b80d40d,0x4249200000d74d6c,0xa6d566ba694dd149,0x240000063341a483,0x4034935046808000,0xd01d765b982c82ab,0x5d35d40121000d0,0x1a0120d441203a0,0x79c329561d0e817f]:=by decide +kernel
theorem a17:Q 272 [0xd847384100040,0x73000023bc04ea64,0x94bf4ea750bb8164,0x134da39f46fe81fc,0x96fa33e116f5a37d,0x25004b2ac218b7,0x29524809409403,0x5d8178074da579ae,0x9a53745c8d410584,0x6ba5b68cf03084c0,0xe87416c5143a0502,0x8c30244b868cf181,0x225c30262bc937f2,0x180350350ebaeba4,0x8ec8a28a28a28194,0x40000001d118e1c6,0x4a5387414f0a2610,0x1201340780231c1,0xac324a2c4cc0b3e1,0x4002500001000275,0x38d149f4ea29a8bf,0x289809600000000,0x1f9c45f83586522c,0x1ab8298140000000,0x2420800004ea1518,0xf742a750a0524903,0x500012ea35246a06,0xa4a0a2dc0400003a,0xecb14efeefaea8e9,0x2eebae8bb6da1c22,0xdc44b9313e1f7c24,0x788af252082115eb,0x908d251a4a29be62,0x68d08234d491a91a,0x9d74514164114174,0x1160000000124000,0x85511f1942ab9a1,0x40b2082027513510,0x404c9227e1246fa8,0x6a06b2c53cb10e,0x2ec8a28a28a2c92,0x913e272219cc111,0x379104e422730390,0xe60267389c3fc33,0xaac8a2ab73145145]:=by decide +kernel
theorem a18:R 288 2 (p [0x1a,0x5080000342c239f0,0x1aed650920a50009,0x4035d35b29b4d735,0xd3461dd154a04a00,0x255846fe0351a50,0x9248000035d83f83,0x74da679ae9a53745])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18))))))
end Cp9u3d3
namespace Cp9u3d2
def R:=h7 B p9u3d2 p9u3d3 290 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d2 i n:=d1 Cp9u3d3.safe ok
theorem a0:Q 0 [0x128,0x3618500063c00a84,0xda042a010a85411d,0x854020a00056100c,0x2db05a6104814a80,0x10a804022af9bb4,0x61d264b145b6e628,0xa28a8a445fd1a8a1,0x77450b7a2914682e,0x94aa20a4522082d1,0x4aa20a20a20a20a2,0x828a20a28828828,0x828a28a20a288a7c,0x6c47d914514519dc,0xc5145155a8105c0d,0x116746946822be8d,0x2814411994d1a0a8,0xd10693da34174168,0xa29105225346a20a,0x15744146a20b4416,0xb15a551041629e0,0xb1982c5451441441,0x4414414410436882,0x8828828828828828,0x82882087ba20822a,0x20822a208228ead5,0xcacc4fd1426e8a44,0x4bd2a8da849d1050,0xab325acdc68d2ad4,0x6da4f6ad46d1992d,0x24eda1a36d27b493,0xb4968acd159acfd4,0x9346d5988facc66b,0x3151451b51b51b51,0xb51051051b51b51b,0x51b51051b6d11746,0xdb431d106d15106d,0x151b6d10f92d3104,0x308288414c10820,0x140aa3b00aa55698,0x52a0140aa3b1040,0x880000a94fd25aa5,0x314554a628a28aa5,0x4760d008344a08e,0xc1a0106c96940060,0x6b287f81280a0003,0xbe0842fc20820000,0xd10734a60cf30e2,0x8a694c514516520d,0x40801a041a8106a0,0x34682810d041021,0xa0807100b7492481,0xdd24921450994c17,0xc9628a13298a28a2,0xaa41a81003008340,0x20d425404a080020,0x251a8960015e2540,0x3082128944a2500d,0x299a53057258a29a,0x5314514501ea0321,0xcbacba80f50ff019,0xe5d65d406439439,0xc37e50cf0a794072,0x837cb294ca653298,0x2792c51451451552,0xd40834020d00835,0x400d4006828000d,0x4403984104680000,0x87b9a5304725822,0x8253045045a43bc1,0x18328738328ecd3,0x41a41a555425c104,0x104760820823b041,0x411d94ca606f831,0x450d94c5145164b0,0xd9241037c408c062,0xa018a8062b208150,0x442a882005800005,0x329fa1afe92c517d,0x298a28a28941b0c2,0x80019e0041839a04,0x2a010a85411d8550,0x2b0804108200a5,0x400085402012994e,0xd0c74992c516d298,0xa28a2b6ce6085f82,0x16e0857853826828,0x30506084faa0aa0a,0xa084baa082082082,0x532984784381792c,0x514a65314545220f,0xe8d4503ba281bd14,0x8a34174a55105229,0x104168a551051051,0x510514414510510,0x4145145105144a65,0x3027258a28a28cca,0x628a28be92c19e61,0xfd05fb415c13ed56,0xd04703f29aa2fa4b,0xf5c769efd25da06e,0x7bc1fa4bb4f69302,0xf2592edf6df6d027,0x5d94fd16db6db6d0,0xdda2db6da2da03e0,0x2e01f68a00e2da53]:=by decide +kernel
theorem a1:Q 16 [0x1a509e4,0x108c20b2182040ad,0x502a8ec02846ab,0x4c02815476014a8c,0x4a24e0000157526c,0xab3314555d145145,0x52823b068041a010,0x689411d8374a1340,0x4606b2947800d0b0,0x6a095f04924000,0x1ae9ae90396c514,0xd745145170ac1a81,0x2340835020d4046,0x8d05061a0820c341,0x2772493c24a1692,0x49248515d747fd91,0x4575d14514541306,0xa0408c020d008350,0x950128200080946a,0x6a091c09508d248,0x4a2512894035d35d,0x1f764514d7451451,0x447a88d872eb2ea2,0x3d4a3c46c3975975,0x11b0ca1f526f2672,0x3fd6170b8588e595,0xd75d747bd9145145,0x145011484a0d0504,0x52084a8112a23709,0x144220a20a212050,0x2810476924814082,0xe8f3b228a0ba08a0,0xccc1140252050e82,0x44a812900082950,0x8944204905109205,0x29248140baedac8,0xa2bae8a2da4fe28b,0xaea0ea093b83a937,0x82682d3d4169ea0b,0x4d50550550489c10,0x4104104175d1451d,0x764515d745140249,0x4099d04a809a044a,0x4928200815aa8984,0x42db02b841241492,0xa9540a052a9540a0,0x551dbaedaf314575,0xd145145b497c564a,0xe2b24f5491c8fc8d,0xce6a9178ac56a8ad,0x541913aa2b6da0db,0x62b55555555521f7,0x5d1cf798a2bae8a2,0x90b907a4d92072da,0xec7fed1f71ef1e75,0x6d5477e66a8abb2d,0xaed9b594996ed652,0x63aecb368e7bcde6,0x9366d5dd8d276349,0xd8e66bb16db6db6d,0x76d16db6d1c71bf1,0xb7b45b66768a35e2,0x82c249240806a408,0x6a4820804820900,0xd2485dd249248515,0x116713f258a2a373,0x145410004a35128d,0x50950004a35128d5,0x12c2067c6a25031,0xe1201a858950b789,0x44a25129a34e68af,0x89b92c5145140452,0x12a08106a2904084,0x895055229144144,0x148a48140823b481,0x40a052069a094c4b,0xc9628a094c114129,0x822aa41a81068041,0xa010683414100350,0x1a0d40006a206a1,0x491a000002e9ae8,0x93e208a0ba08a08a,0x4480cfa08112a11,0x208108100a8a2060,0x2914902814902814,0x802a8cb94ca7692c,0x516d298a2da53145]:=by decide +kernel
theorem a2:Q 32 [0xd284f20,0x820b9c804f040840,0x140aa3b00a540281,0x54760154aad31894,0x49c00002aea4dc6a,0x9cfaee46abaa94d5,0x154a08ec1a250476,0xd00834020dd284d,0x11812800d1aac0e,0x3f01a80124900000,0x6ba6ba6bf8a6e466,0xba694cd170ac1a81,0x6a041a9360d4046,0x8d05041021a0c342,0x3c81bba09285a492,0x49275d75d357c536,0x5ceebb7329ba2808,0xa401a0a06a290210,0x9502254122884414,0x4144248140a48148,0x140823b05d34fc46,0x72305d04a609cb82,0x28069290401a6929,0x1a10950408951288,0x44204909a4920502,0x9205020ba68f8a0e,0x460ba094c1141779,0x94d89ca6ca6c4e5e,0x7534866ca6ea6f26,0xc4f937536f34d34d,0x34d75d75d33fc6b7,0x2375d1d94c2671e0,0x88c194760ca69b13,0x4560a0cd9d55410,0x4760820820823b04,0x11d820bae993ecea,0x72375d0d94dd174b,0x8ddb6182237381ca,0x8072a01caec15044,0x2a8c313093800007,0x5d499c3a4f15dc8d,0xd752653745009482,0x8112a0692902002,0xa08944204905109,0x205029248140baed,0xb88ce46ebb694ed3,0x7f745d7507504ddc,0x136534dbc169ea0b,0x4d555a6a82a826ce,0xa820820820820bae,0xbaee663f896bc8dd,0x75d1526e335fc576,0x6af6aa69ea9a3aa6,0x7e66e65eababbc57,0x6e3b4c9cf7b349e3,0x6e29331fc71b4f69,0x3c6d5dd8d276349d,0x8ea6bb76db6db6d7,0x6d31730f307b6db4,0xbfcbdcbbed76d0dd,0xaeaed363391a6cb9,0xc6608cc141835b41,0x96f82e8cea76c8c6,0x7535d8ced2d719da,0x3376dfd8ccf633a9,0x8cf16333d8cf1633,0x3d8cc6633198cdd1,0x9b2c6633199678cd,0xd19d4c66ea080946,0xa00946a84a80946a,0x946a809716381a,0x82b71a89508d2423,0x403128944a2535d3,0x5d2a7645145174b8,0xddb618b1c2236072,0xa01ca8072a056a95,0xfec3085502bc08c4,0xc24e00001d752733,0x49bcc515d7451451,0x40d902b74a809a08,0x112ec8254151815a,0xac95c2b24120e0,0x52a954902814aa54,0x522b40a0551dbaed,0xaf314575d145145b,0x4abd32b924925153,0x936a55148da95441,0x42925b2592595693,0x6b2ca49daf345943,0x365946d19bcd7acb,0x24924da4aee150ae,0xd7b08cc9149b49b5,0x1451b49b51049051,0xb49b5106d149b6d2,0x5f46d26d46db4a7c,0x9051b6d297441b45]:=by decide +kernel
theorem a3:Q 48 [0x4aec96d92,0xab5daac94db6e364,0xaec94db6d1fc95d9,0x3482e068d30b6e37,0x1b25da5d25b64a6c,0x92496d930a28ef0b,0xa484e114909922b2,0x5b648ac96dc28305,0x8ae119a0ea648aab,0x14926105c20922b8,0x46683a9922c24c20,0x922b84527d05a379,0x2082c660b16115d1,0x6119b6d96492c9c4,0x95d928b249467249,0x5982e145f24570b6,0xc914945e3892bb5d,0xf2c9c492592bb2d9,0x6c9c61c56633c718,0x57643e593ee3893e,0x928b27d25770d8d6,0x7ec233b1d4c91516,0x2924c2b386d27d84,0x6648b0930da4fb08,0xa4fabb45759a2793,0x6acc670344724584,0x55d8b08cd76cb94d,0x3100e2889524a644,0x93a02a95677014a,0xc0502a8ef0281547,0x7249b49b23056abf,0x497ea2e9918a28a2,0x8a2a041a8060a8c1,0xa8106a0182a306ca,0x6940860342f42941,0x26c21103e4043242,0x4924924904d0fc26,0xab45e3cc8c514514,0x515520d40835020d,0x49b06a0034030504,0x104030434038810d,0x403403403403423,0x423492482686e135,0x5a2f1e64628a28a2,0x8a032180c860321c,0x2d860321a1780c86,0x321c2d86034073f,0xf3f7219f7c2d8603,0x188c467ae034274,0x1f55aad1788a28a2,0x8a2c5100e246828a,0x8a032201c0500d15,0x2480c06020a8f232,0x406039146220a208,0xad568bc69918a28a,0x2d2ab1452526c950,0xb252291bc92894d9,0x28a3e74536910508,0xc925145124268824,0xf29b41744944909a,0x20920a24a20a20a0,0xd568bc5072314514,0x5145145a503c101a,0x382035183ca6cd0,0x690693df6daa082a,0x304104104151820a,0x8c10556ab4596cf7,0x2314514514594c36,0x490ffe4909d018ac,0x62a48315922a0c8,0xa93a493693605c55,0xaafd45fb8aee4628,0xa28a28b2447ef145,0x140345450190105,0x152490180e26480c,0x7128cc0920aad57,0xee233918a28a28cd,0x1628a43e41218243,0x3ef04d3e73419dd2,0xced55676a82a827,0xbea820820820820a,0xad5628a8bc647231,0x4514545228f5d148,0xa35146a20a01a291,0x4168a5510522082,0xcf3d145144145105,0x1051051451441441,0x4414410556ab45e2,0x33918a28a28a28a2,0xa098350204601068,0x41a253509500001,0x28d5569a025c06a2,0x51a849211a018025,0x128944a6ba6ba77f,0x8a6e466ba694cd14,0x372408950432411,0xa109502255962420,0x7729242594f1d240,0xa05028105d3b7645,0x141741141141155a,0xb124926d477e4a45,0x2276e95441469389,0x2bb26da71493b686,0x4db49ed5a8e28676,0xe28db49ed7b6e24d,0xa4aec926150aed7b,0x8cc9749b49b51b5,0x1b5106d74906d0da,0x24a36936a20936da,0x75e8da4da8db69d3,0x920a20da1b441b5d]:=by decide +kernel
theorem a4:Q 64 [0x203257019cc061a,0x483399cd324ae493,0x18e49247dcc63924,0x9a49b2c3e54784b2,0x5b2ce38e38b2c92c,0x96a1e2ca64ad020d,0x40835020d9100c14,0x104130807256a41a,0x201a01a01a01a11a,0x1a492bfa53f4137,0x1b2ce38e38b2cf24,0xb50716572b0190c0,0x6431190e572b0190,0xc064311acf90c072,0xb7d90cc72b0180c4,0x6b1eaeea9ea6e037,0x1b8d9671c5964964,0xb4ff164880712e69,0xca492294ca74924a,0x60301a547a490180,0xe4559f0ae609c059,0x671c69c5966925b2,0xca7b8bb18f21184d,0x67f2e724af3b6d94,0x38915ea76d892490,0x7021351ec492abe4,0x838109a8d152fc48,0x4f02cb38e38e2cb2,0x2b25a77a73b2cca5,0x728106a041a8d054,0x60d91021a0825795,0x1483649249248d46,0xa0565d9671c41c41,0x64125aa2ed92c7ee,0x51b8146a2895b6a7,0x5381c2b2513b0381,0xc0e049449c8820a8,0xf024838124105107,0x32ce38e388cde6cb,0x23325da55e2b5870,0x55fd5dd5bcd56735,0x57cd04562b15b6d5,0x6d8ac10410410415,0x57041527059671c7,0x1c5e6f32592d33c8,0x3f6c953f2c2b46a2,0x8909a376db529527,0x122bd4ed81c09389,0x70381c092882483,0x8105468820b2ce38,0xe38b2cfa4bb461ed,0x25d2a8e0a9fa9b82,0x6a979adb341a41a6,0x9a4562b041041041,0x4152704151f659c,0x71c716594c708725,0x92fd6545f1f543ed,0x5074ffb554f7553b,0xd39d517dc7d66d67,0xd25da9becb3ee36b,0x2934d7659b7db7d5,0xda4d76cbf45b6db6,0xdb5db45b6db45b4a,0xbd33c83ed1874c70,0x87b45c2b06a0408d,0x20d4083508d3680,0x8d061a0821185504,0x23c8257a04349249,0x24924ba1454dc6d1,0x78a6cb9c51451451,0x504230c341042304,0x3404684618682084,0x6086846186847904,0xa742304340342350,0xb403494a806923d4,0xa9b4bf4da3fa33e2,0x28a28b904f528479,0x8f245609acb04f1,0x2927c90500f609ec,0x1325140311ec4a24,0x838d09a5b9389070,0x2882882db8da2fb2,0x28adb2df14514514,0x50104084af4129d0,0x493e0d408a502102,0x12a154410aa08829,0x28828140a050292,0x5028140a3bc6c51,0x4678da5ae28a8a45,0x24ba2923d148a351,0x54a8829148820b4,0x52a8820b48745105,0x1441441441441051,0x4514414414414514,0x4144146f8da27b22,0x8a332cf145145145]:=by decide +kernel
theorem a5:Q 80 [0x972,0x8909e5d04032764b,0x4d22138f8403271,0x392492a926f7492a,0x9347a49162f85168,0x99ba23be881fa60f,0xa857209a129af1e,0x81a864823420e8e2,0x5556589048381492,0x40a04d1da481409a,0x3b40a0416274ef65,0xb68b04cbc1998253,0x35d92d281068041a,0x10689411d8364a2,0x5400d40014007300,0x34209200000514d7,0x5564514d74514514,0x2a1e1f641dfd0550,0x468e753856810aa0,0x402ab9bacb2a4824,0x1d4a4aa4814aa4aa,0x55577740aacae956,0x1f35aed176993da3,0x5f681bd32b0406ed,0xe080d4749a13341a,0x41a5474aa2b15820,0xa8c104104105460e,0xadd9c168705964b6,0x5b3decd964f7834d,0xf142a0dd9075f410,0x4352154085502154,0x82b2c4827249249,0x2052a9544b25dace,0x38db8daf3b497e8b,0x244eaf1450140345,0x492450194e924901,0x80e9240603890702,0x4824820b2ce38e38,0xb2c8cc96cb368b0a,0x28828868a09d3c20,0xe8e8d44184030805,0x41aae7e8829500a,0x54020b9ba5422114,0x4144100020100804,0x16b761735a4c01c6,0x68b1998f8cc75c87,0xc82e5e090dc9c135,0xc7cd06774833ba41,0x9daaacedc5c10410,0x4104104104105bbd,0x9659671c71c59653,0x5c502441c3d1a0d4,0xa8e5091040829507,0x56294015203014ac,0xa7040a052a95492a,0x8ed02954aaf39ae,0xd67d45da62f68b69,0x2fda03e150e0fb20,0xdfe8209bdc738578,0x56810aa54151a040,0x2ab77adb120915ea,0x52492a954aa4aaac,0xfe955df35aed1769,0x87da39f680bd2dcf,0x4b6faadaed9ed8fc,0xb5f9ce9a55a551de,0xad541b5bab4d348a,0xd06aaaaaaab57aab,0xae6b4cf6515d1675,0xe60e42e288b80780,0x8a41a9d040839a04,0x4a8a41021021060c,0xec2a0a4522882014,0x4144149028140a05,0x28140a0411dae79,0xaed64668bb4bfed1,0xc7b431ed142a1a7e,0x441a5d04d1e39425,0x329408552a0b4385,0x402aced4520301c0,0xb490281490295559,0xfd25571cd70345da,0x5ef68dfa4c0be967,0x7059bc166765f079,0x4e60aa0aa0b2bd2,0x8369cec104104104,0x10410410593d6fcd,0x698eca23a2ce9cbb,0xca7c6dc23c54cf2c,0xa09b23b1f92fb24d,0x64d298dcd66b2695,0xca31b5ca20b17b13,0xa3797492592c92ca,0x992c3ecb28968b2,0x985d9651b755974c,0x1ecb24924930a85b,0x64bb0aec96072494,0x5144124146d5ff5f,0x7257bd12510495e7,0x5df5d746d26d4573,0xd71d6fc90515b746,0xd456bc1751b415a7]:=by decide +kernel
theorem a6:Q 96 [0x94835,0x20d40835020d910,0x4682872828a41b24,0x9211a4924b935f24,0xb7daadd75d77929b,0xa2c914a52369ca49,0x2280ca7132490180,0xe0993240603a6981,0x441a5921aadd75d7,0x6929d26b745a6272,0x9b1394d89ca6cb4f,0x26cb4bfff26bf79b,0x49b48adf9cd34d7d,0xf34d3546fee6b663,0x6ab75d75d745db2c,0x13591a95076db224,0x92457a9db6241249,0x703b138907028e2,0x41c082a3159ad86a,0xb75d75d1594c1141,0x7752b94682a306a3,0x4151835020dc9046,0x841fbd2a0acb1209,0xdca492351a9246a4,0xb139ad96daac174,0x1741299aeee77385,0x7b6c2bc4a2fce4ee,0x70ac151e57039505,0xd20b57615ec2b241,0x64822bd890592dbc,0x4e2702c166b65771,0xb5daadd75d773653,0x7451584c1ad88c26,0x6bef826822304562,0xb5756d822bad8208,0x20820820820d6cd6,0xcc6d56ebacb29bae,0xbaeed8146e58144a,0x34946ea52bb6c4a2,0x76070288381d8944,0x904127139144d6ca,0xed56ebaebaeba332,0x9822ed9605646a28,0x9053ebedb64a920b,0x241d4edb120a2483,0x81d8944907028820,0x9ad9f556ebaebbee,0x6c17417644086820,0xb912a06034a8d020,0x56aced0215408055,0x51894d5148098924,0x92492a954cb2cb24,0xb25dae3659b497e8,0xa32a100950804680,0xaec1efc002599009,0xe1c24086a00006e7,0x19dc25af4c8e4a2,0xd1afa20740cf0074,0xa8c1a8106a0182a3,0x6aa41a9509c92b4,0x86037b7415412a1,0x551483649249249c,0x1d34fac5909b1fe3,0x8e38f25be661d45c,0x5d85701ab2c864a8,0xc6c9a57964484c4d,0x2572692bd1472f25,0x122349299b7d466f,0x44be7926b251649a,0xb923fe27e0be02a0,0x1bb2080468068000,0x61046890201e0430,0x8061204319200002,0x50250036b80cce13,0xe3a35928b477e87d,0xd02be21e21ec3084,0x4bb5c43c437bf7b7,0xd8610895e5de3f6b,0xa57a561dfc06edf9,0xd7c3abc2e9e43727,0x18984911e0180250,0xe1edfed9e1a9da5d,0x97c4af5ef4ec6e6b,0x467459538f789b82,0x7a402424894a5408,0x6a02100c905a28a,0x492a924926bf4814,0x90291a8c6d668b44,0xd3d11e7444bd179f]:=by decide +kernel
theorem a7:Q 112 [0x82000025347,0x6826254130230689,0x41a25404b80d44a3,0x5092423403004a25,0x12894d758dd94daa,0xcd74d298541ba941,0x340835020d408392,0x344a8d084a84a8dc,0x1358904e46a351a8,0xd409a3b46a49240b,0xa6b65b6ab05d05d0,0x4a668a1394262336,0x536534775b0988cd,0x87786f85f9611cd9,0x60bcd09a6ce69b09,0x9a69a69a6bae9ad9,0x47f55bae8af94dd1,0x648a02a236028d45,0x492452994e05c920,0x3018082a3c0a3240,0x60391c0a20a20831,0xb6606ab75d75d199,0x4c671b0450a887fd,0x4a09a044a6c3ba04,0x1a8106ec82107e95,0x12acb1a48241dca4,0x6a48134768d48d40,0xa35028d61f65b6ab,0x5d05d04a601a01a,0x4cb086f410c1040,0x2360542426800ac0,0x286744b25569d4,0xea29a5098142fc51,0x280846a090589c92,0x40a4924920523516,0x6155a2ea2ea25346,0x15c4a25548955221,0x3c1a359611c1a255,0x28128128128d5100,0x83f401104e10481,0x503e0006580f1280,0x4026c1bb0bb28eea,0xb35d35d068372425,0x410129bb20950802,0xb2c48241c0a49205,0x292050281409a3b,0x5db565c51417411,0x4114515534aa64a8,0xc0d6582f025010,0x21512823b0a89411,0xd854021580412c02,0x9c209200000d74d,0x4e760f6426ab35d3,0x5d34a71730106028,0x7100e2454552b39,0x514e66503f390477,0x3980c051051064e6,0x4e7232647475d607,0x64514515d7451451,0x42a0d24569368106,0xa041a253605c948d,0x84a8d12a0894422,0x9213449a9205029,0x2051a91abfeca0d5,0x60ba094cd7427282,0x2304d06594f1c760,0xaa08ec560cb01e08,0xac10410410476082,0x820823b75d5f766,0xa6ab75d0d94dd740,0x36240828112a0844,0x8d0aa08d084b011c,0xa8a608140a050292,0x4902eaf7b228a08a,0xba08a08a0229095,0x408041a0a290408,0x42540880748a4510,0xa05105249028149,0x28105d5b76466ab,0x5d05d043dc11699,0x58203a406ffe1334,0x1a41a5474aa2b158,0x20a8c1041ad82082,0xa3041d58209ad98d,0xaadd75d74f653745]:=by decide +kernel
theorem a8:Q 128 [0x9cb20e13119b29,0xb2cb138984c466c7,0x7c6bc63cb15e6ca6,0x84d36734d84cd34d,0x34d35d75e9dc697e,0x83eeba34e5374501,0x1484a82068281051,0x48204212a342a914,0x8a21105105248140,0x823b40a48140a041,0x636f3ec8cd5609c,0xb833304a608b11a8,0x20929247bc12611f,0xe21fc3c3e40f071e,0x239c07788209a824,0x48f7104d41220262,0x9c0d40035963be58,0x7777f76f11a03cb1,0xbf287384e39c1118,0x32c6f8329aa33411,0x5822b050713ea95f,0xa8c1041041518208,0x208ec104760bae8d,0x7b228aeba28a28b2,0x4904120da35f437e,0x8cfcebf8fff163c2,0x1be06c8467a08204,0x4bb2081042008555,0x5962420702924814,0xa49555ddd028186,0x735dacaed1769c3d,0xb33b435fd144c20d,0x400000231c42f875,0x747ee0a1c0cf88bf,0x32422fd0411a0dc,0x9040840105020acb,0x120904029248140a,0x48140a04173f8573,0x5dac8cd1769bfda4,0xff694ed161080000,0x90012045b884f1,0x12e9cbc257837704,0xef8c786048db0c63,0x48c0c7818f02445,0x3e0358afd611f588,0xf74f7274a73efd49,0xbc948208453a06a3,0x4946928d082491a9,0x1b07effe8388705c,0xdc13df04d9c189fa,0x65a625cd9623cd34,0x196954d555887a50,0x632e3b0410410411,0xd8208208ec104770,0x6efee00ec8a286ee,0x628a28b220950852,0x8114a0603ca8d020,0x266c4d020d40804d,0x518a4d5148364924,0xaa4924b966d35aed,0x56ebaebb694d5171,0xb4a8c1a8106a3415,0x1835020d4683b20a,0x1fc212a341ab2c48,0x27729248d46a491a,0x902eb23b1fb6d560,0xba0ba094cd174ad1,0xb81413c0ae51051a,0x4822bc8479609e25,0x42792807b6c4a6d1,0x241c13d894494de2,0x7139145d74d6cb6e,0x36ebaeba2ce53745]:=by decide +kernel
theorem a9:R 144 6 (p [0xd372425410,0x46839208d08028d0,0x5658904834a8c029,0x2481347681490281,0x409a3b40826bb595,0xda2c139f0666094d,0x5141aa8c82684a6c,0x87a06a0253764147,0xf8425129ab2c4840,0xe04d1da492050292,0x50268ed028105d5,0xaf65b687e0ba0ba0,0x8839a2e413c082b2,0x11e48a46f3908f2c,0x13c4a8b7241c83db,0x625368ee427b1289,0x20ee49c483812414,0x4175d7cf258a2bae,0x8a28a28a2806e48d,0x44a8200d3724689,0x51a1095022546e09,0xac48241dca351a8d,0x46a34d49028140a0,0x4175f1dc6db43705,0xd05d04a668b35835,0x83580986c1040489,0x23de624c600004b2,0x1f2c83bdfbdb88d0,0xbe528f943fd04c4a,0x8260460d128344a8,0x4a80000d6569a025,0xc06a251a849211a0,0x18025128944a6baf,0x5ee34da139ae9a53])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp9u3d2
namespace Cp9u3d1
def R:=h7 B p9u3d1 p9u3d2 150 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d1 i n:=d1 Cp9u3d2.safe ok
theorem a0:Q 0 [0x531bc10183,0x2c670651d8328348,0x34828384e0820823,0xb0410411d8208208,0xedefb875ceb7d966,0xfc3653c3717c360b,0xe4b0d924122b8811,0x80c54031500c5641,0x2a08855104d0800,0xf5dbffb13fd5af,0xe9b7f4a3fa45d260,0x9c0c9088e8208112,0xe482040041596242,0x7029248140a4814,0xbcf6ef6acf199af,0xb49fda33ed10f6c3,0xfd75075061b83ac2,0xf04d05a7a82d3d41,0x69aa0aa0aa0c2754,0x104104105e3b6f75,0xc1f58eafd079a775,0x937758c7560b9b03,0xc57a309c0704f66b,0xff7eefbc13d9aa30,0x5f39aa31584c1341,0x7bef5de79af1c177,0xe6bb7045608adb6a,0xb6d962b75e082082,0x86dd3b9f05cb820,0x821b04360b8f0436,0xa1d93feab75d75d0,0xde53d1f8cf6a33db,0x876feddd46dbdb3b,0x5f3de8cf7a3e5d0e,0xafb573d9ecf67b65,0xb4f68e7b3db2cf6c,0xfcf66b6636ab75d7,0x5dcd94dd17d66ecb,0xd93fac7ed62ec3ed,0x5583aabfd7baabbf,0xdd1fba3b4f7ed0ed,0x5ce7b5bfead7b567,0xa4d63d0d5fdbedbe,0xaed26bb65fa7bb6d,0xb6db437686edb6d0,0xddaadd57aa7b54fa,0x9751f686d439acfb,0xa2cc392f20e2bc33,0x807d1a7f3da774de,0x7b51a6751a5f4ae7,0xbd19ef47cba1d5fd,0x19ecf67b3db2cf67,0xb3db2d27a4747e8d,0xcf6cb38e38e2cb24,0xb25a2f17d09facb0,0x9a27f42687fd0466,0xb6d0b82a3f5976f,0xefdb7d65fa33b507,0x8cd976d0fd3dfacb,0xf4f7eb2c6753199e,0xfdf466331986fd3d,0x8cfd1986fd3d8cd0,0x3fa1b3ff1b3ef8d7,0xf24e28a28a7bcf39,0xecef9d73da8ce7a8,0xce3d6cf7433d9bf3,0x6e6be8669ea7fb3d,0x9ecf67b65b2cf67b,0x65b2ccf9ed56ab45,0xe323918a28a28a2a,0xa6fa130436699704,0x104104c7823bf6d0,0x4366bac10dfb69ae,0xb04366bac10dfacb,0x7d19aa3365aa7b0,0x436086c10d821b04,0x10436086c10d821b,0x75d30f8d7f91baed,0xcca65fcbbb2cb786,0xc7659c7657c7655d,0x97fb0d94f28e4fdd,0x64dc36eb0db2ea78,0xba9b2c361b0d86c3,0x61b75d25f892791b,0xaedcca6e8aa9be84,0xc1348f821b047608,0x2086c11dfb682682,0x1bf48bda6baed21e,0x6bac1f410dfacb19,0xaa3365aa7b043608,0x6c10410d821b0436,0x86c10d821b75d20,0xec8a2bae8a28ff1e,0xecb1de1b1ce37c6b,0x8ec363b65fec36eb,0x19eeb18e2fc5bbac,0x36cba9e2ea6cb0d8,0x6c361b0d86dd7457,0xb228aeba28a28aa9,0xa3314e09a27c1041,0x12e08ec10d8223c6,0x76826821b49da21c,0xd75821bb43f82330,0x466333dab8b04363,0x30ee082086c10d82,0x1b0436086c10d821,0xb04361bf3619c962,0x8b73b98a285f0ae7,0xb09e1b08e0fc363b,0xd8373dd0c36eb0d,0x82f04e1b03e05c36,0x7b0d9ec3603c361b,0xd86c361b2994c03,0x92c514a653145145]:=by decide +kernel
theorem a1:R 16 6 (p [0x92d31040308,0x288414c08100a055,0x1d80552ab4c02950,0xa0551d882644000,0x560bfacdd595fe9,0xef54bfaa3fd50bea,0x504760d008344a08,0xec1a0106c9694006,0x6b2c8f025014004,0x6f806a1049000006,0xca73607b2f64e133,0xce6977347b9a15e5,0x20d40801a041a810,0x6a0034682810d041,0x21a08071086e924,0x8469249209c9f09c,0x763e9fc2689c265,0xbc263bc5384f5483,0x50200601068041a8,0x4a80941000404a35,0x12c03512a0184909,0x44a2512806c9735f,0xbb174ee133be6997,0x34739a11c07a80c8,0x72eb2ea03d64780c,0x872eb2ea0321cb19,0xe2bc47d617ca0311,0xc2e59643c7f7fefb,0xd87a6f43e75c8f8d,0xf13e0fc045212a00,0xd05148204212a044,0xa9148a2110510524,0x8140a0411da48140,0x82f9d83a67199cf0,0x4b38235c112e0c77])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=h7 B p9u3d0 p9u3d1 22 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p9u3d0 i n:=d1 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0xaf539,0xed3e1b4ba3c363b4,0x38ecf7430dbac367,0xf3b9bdd6670d9ec3,0x67b65e2c361b0d86,0xc361b2f95c9e471f,0x8dc5e270f85c1e07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬b9 full b4 (b7.p6 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R:=h7 B p10u2d7 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d7 i n:=d1 gh ok
theorem a0:R 0 3 0x5e2f=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R:=h7 B p10u2d6 p10u2d7 3 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d6 i n:=d1 Cp10u2d7.safe ok
theorem a0:R 0 13 (p [0x2e170781,0xf760f03eec0e3772,0x49b41243249a4934])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d6
namespace Cp10u2d5
def R:=h7 B p10u2d5 p10u2d6 13 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d5 i n:=d1 Cp10u2d6.safe ok
theorem a0:Q 0 [0x9849321389d0c9,0x34800909d313a132,0x4d059009a4926989,0x31c989926924d249,0x498992626624c7b,0x6da18f12041a0800]:=by decide +kernel
theorem a1:Q 16 [0x12489416292492,0xb34934848126900,0x934924d099249269,0x24926924d2492692,0x41313312fb924989,0x98931cc4cc498e49,0x89c4bee4c4cc498f,0x4c63da631e274cfb]:=by decide +kernel
theorem a2:Q 32 [0x6,0xd86d0c789c648199,0x26324c4c124d2493,0x4164934264d249a4,0x93492426682c9249,0xa13212249a0b2412,0x4d09934924920b34]:=by decide +kernel
theorem a3:Q 48 [0x124126924824,0x924c449263269249,0x2066480726131920,0xc849899000209a4,0x800124124824c433,0x24900f3482091492,0x1e4924c4c126219]:=by decide +kernel
theorem a4:Q 64 [0x40049249a492407,0xcd008a4901f249b4,0x1049313312638009,0x318049b492692626,0x49a49209a498c9a4]:=by decide +kernel
theorem a5:Q 80 [0x1,0x249b48a29348761b,0x6d0c7894b8db13b1,0x2f7d89db031edb47,0xd9389240263ec0db,0x61a18f13b0c06d0c,0x7894b89367bcda6d,0xc7b1324923ee6db,0x6989db4820924934]:=by decide +kernel
theorem a6:Q 96 [0x1249249a4524821,0x92490c0949268129,0x24d16276d2492493,0x5926d24924d649b4,0x90b7249a49249349,0x899b62618e492692,0x493442130ec29389]:=by decide +kernel
theorem a7:Q 112 [0x209240,0x40209083c08209a,0x8264131263000022,0x80481f9b49248179,0x24326276d2493592,0x4da0104924d02e17,0x92492490cd249225,0x2485292492490cd3,0x13b6d244248a2934]:=by decide +kernel
theorem a8:Q 128 [0x1249a6,0x2692413c8042640,0x240f89213361a6d2,0x4936989db4926924,0xd24121330d369242,0x649b49209c99249b,0x69248279092a48b6]:=by decide +kernel
theorem a9:Q 144 [0x659676d,0xb6c4e126c24da493,0x4824924d26c26c30,0x119d048601c0026d,0x249a120138c60626,0x4104926324d20024]:=by decide +kernel
theorem a10:Q 160 [0x6c2427,0x6d84848c248354a2,0xdb0936db09092712,0x19024924139124,0x8246448190240032,0x90320492482494,0x4930984924924018,0x90018e4d249a0126]:=by decide +kernel
theorem a11:Q 176 [0x9099,0xa493492082492686,0x4d24926924d24d24,0xd90084bb4c1f9241,0xaa516d269249b861,0x4934e18e1c0be126]:=by decide +kernel
theorem a12:Q 192 [0x4,0x93133080090490c8,0x4cd2082493430827,0x108009824864266,0x848e495c927923f2,0xba806e4f26417924,0x9209261239248a1d,0x148e28fc51b8847f,0xc22184422f90b30,0xc23742f494a90492]:=by decide +kernel
theorem a13:Q 208 [0x1098618,0x61849871389261c4,0x930c24c90cf24924,0x3349349219cbe042,0xbe8003094412482,0x4c2490c84c921389,0x87124c3093268401,0x810884c30c30930,0xc909109924240400]:=by decide +kernel
theorem a14:R 224 1 0x24921909924=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp10u2d5
namespace Cp10u2d4
def R:=h7 B p10u2d4 p10u2d5 225 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d4 i n:=d1 Cp10u2d5.safe ok
theorem a0:Q 0 [0x12200,0x178002000362269,0xa1049000006800d2,0x40840240240a0000,0x130800831000104,0x820820800000111a,0x80d01492402788,0xc821800000804800,0x204000200200000,0x90410132013882,0x244003f09017640,0x2440001f00d0141,0x1114d08235200d00,0x1a6c4c94820800ba,0x8d251a4a29b3626,0x10410a6849248003,0x40990b0c520ce400,0xf0250000380004,0x80090024904001f2,0xc00d34824001e00,0x422d000730000240,0x1e000000001000,0xe00100480068000]:=by decide +kernel
theorem a1:Q 16 [0x4001a0082480,0x11b02502804,0x8000000009040200,0x2040000082000,0x104100900000006,0x6c001032061361,0x20640000008f1,0x2000004020000122,0x2380020003622,0x69a1249000006a09,0x807e840281f8805,0x4c2050000041008,0x8101001b800,0x4100000001b00100,0x8200000060061001,0x10c000002f89010,0x1b8004420000000]:=by decide +kernel
theorem a2:Q 32 [0x24404011e048808,0x29c0000000d6440,0x9f01411114d082,0x35200d001a6c4e44,0x9700d01411114,0xd09200d001a6c4e4,0x40008f00d0141111,0x4d082352001a6c4f,0x6400087001a35362,0x6b0c88a68490351a,0x6c4c006834d89a30,0xa0003f800d1aa442,0x20d44d4536684923,0x51a00341b2492622,0x906264849154889,0xa802403b88054458,0x4582106f08844400,0x400124833924c271,0x24c84e24e2402f92,0x4804f821219240a0,0x1202e01200088a00,0xa0036440005f0,0x50d001b1114d08,0x248500000d910001,0x5c001010d06c4453,0x4209200014036440,0x4f00050406c351,0x14d08248000034d8,0x9882080000002881,0x1001b8004420000]:=by decide +kernel
theorem a3:Q 48 [0x244000,0xef00040006c44534,0x208d480000340820,0xe70000037c00051,0x2202003700051010,0x738004000122000,0x73800202720d888a,0x6841240034006c88,0x1be000801c8362,0x229a1049000d001b,0x273248949209006b,0xc04cd2488001ae00,0x8000d888a684124,0x1a000688200b782,0x8033e00000005f8,0x6b220200b700d0,0x48808033c000000,0x9100031c1a00504,0x6c35114d0824800,0x3644000bf00040,0x6c44534206a480,0x3644000b70004,0x6c44534209206,0x8000362350414924,0xaf888864d090e20,0x201040000010e,0x2400020004000000,0x6b208204782640,0xaf1040a7048848ac,0x8012e0008707f787]:=by decide +kernel
theorem a4:Q 64 [0x4,0x9000200000000289,0x241049209059a400,0x831000004880006,0xe0008000d888a684,0x12400001b2490412,0x13484c248048246,0x20000087c321848a,0x9146801106c02a22,0xa00220d82c08c880,0x6e0008000d888a,0x6a412400001b2200,0x878002000362269,0xa1249000006c2498,0x4882120904e82932,0x4681007b8002811,0xa1401fe821000048,0x8d08083a0829ca08,0xd888a6a492352492,0x4681007bc0200ff8,0x512201ee8,0xd0820821ca362229,0xa9249248d491b21b,0x2449292082c92492,0x4803be026082c90c]:=by decide +kernel
theorem a5:Q 80 [0x4880024e01a02820,0x361a88a68412401a,0x6c8801ba08208,0x208d848a6a492492,0x491b01b049249241,0x3480d90492488c92,0x9249a1904000000,0x2486476f92073c0,0x481057c4048b2015,0x7900a7c04c921326,0x9209040200000000,0x2892014782480492,0xb34824100800000,0x1208248049a48402,0x44248809048c4000,0x13f848821248249,0x2741499208041371,0x122c92012f90093,0xc04c924921264d24,0xe79047e41179093,0x1dbe492424c902be,0x6248b8c980ff4027]:=by decide +kernel
theorem a6:Q 96 [0x1272828065c2,0x939920c7c4641201,0xc42041498a12410,0x333452041498c024,0x33249a19249212,0x64c463f1920c3c84,0x99200fb248bfb326,0x177024030f000841,0x8a12000e60086101,0x221118e440039252,0x8202fe823494692,0x8a6f989a08214d49,0x24b145222eea228a,0x2514441111919249,0x26300b7c92066065,0x900482ce04805bc0,0x10209000d0072049,0x8c820b3841482034,0xd44d644932200122,0x68026e001208204,0x4206a429a00001b2,0x1bc9c8810520820,0x2441cc245640000e,0x4080d021924823f2,0x190482c91034012f,0x50006c4453423,0x4248500000d88d41,0x5249045e2320921]:=by decide +kernel
theorem a7:Q 112 [0x8,0x1000002080012200,0xe78002800362269,0xa12490000068410e,0x38022092091a1048,0x41021c7800120000,0x188dfcdb4000bbc1,0xbf41248a30010082,0xdb8020404,0x6e001040000009,0x10006dc0010101b1,0x134d082480000342,0x6bc010009000d0,0x6c1001af80,0x4000000904020000,0x492498c034f240,0x2066064093402403,0x4f00100012001a00,0xe40124924c44033f,0x248190cb32012019,0xf002831424001cc0]:=by decide +kernel
theorem a8:Q 128 [0x493,0x190410c90400483c,0xf042200208001000,0x4920821900ef,0xc83ff8c23aec8926,0x1bf007bc016f0223,0x40101a0292483ff1,0x1904804807dc0100,0x9000e600910000d,0xc0010001b1114d48,0x2480000340900f78,0x20c409000730049,0x8c820f3841482035,0x226b224991000039,0x9248209249a49249,0x242dc8077e481966,0x920b393098c0900,0xef810408048000d0,0x65c061804883083,0x10875f004c037100,0x64900002fe10000e,0xb800048000002800,0xd910000dc0010001,0xb1114d0824800003,0x6002408400002092,0x800800000039e00]:=by decide +kernel
theorem a9:Q 144 [0x2240000080,0x4000004c48981230,0x8008201010c00,0x162404006e0,0x110800000000349,0x1080480481400000,0x241008310000001a,0x890410000000904c,0x2090480486490000,0x46800034001080,0x83c402410404c841,0xe20809100b01202e,0x35004807dc010,0x9000d007200924,0x864c601f79240c80,0x2420782190412412,0x6924900fbc924901,0x6e0871924831f001,0x2409910628332000,0x67c0924924104d24]:=by decide +kernel
theorem a10:Q 160 [0xd34d3638117c93,0x6700cb206131138,0x843f00d811780804,0x8006800720492084,0x4e10520805342268,0x9264400072244002,0x1f00040006c44d34,0x2492000424021005,0x108828048c450000,0x2c24410924927,0x414910c309308aa1,0x2611618613311642,0x40b26109078b08a0,0x246228000000164,0x40003700040006c4,0x4535209200000d84,0x9309104241209d05,0x240240b080481412,0x19140000000d4482,0x217000000005910,0x108085c00008,0x90081900010490,0x40040c8000000005]:=by decide +kernel
theorem a11:Q 176 [0x229020a4024004,0x9268649248499097,0xe484af21264849ec,0xe245fe4c48e2404a,0xf0008452000e6043,0x809108e44003991,0x93c0340504088,0xa68411a90068001a,0x6c4d148923a88a28,0x9444111191924047,0xf040cc0249089011,0xf80204a4001cc000,0x2909c21108108661,0x48494000011780,0x62a49260011b808,0x2c599a1261261871,0x1093092042596496,0x61388de182184041,0x118a222200e40000,0xe44282451191000e,0x4628a448dd445144,0xa220888e51446451]:=by decide +kernel
theorem a12:Q 192 [0x45209089c20a,0x82002482404fe04,0x94800398000501c,0xe402404ff040cc02,0x49093bc9248213b8,0x41482014d089a249,0x910001c8d92c3400,0x69a4d22904844e10,0x5208040049204240,0x4094800e400041c,0x9308860244309009,0x90986421053424c2,0x4c22126124084e26,0x1389be430c20208a,0x311007200000e614,0x12211c8800721148,0x937a88a289444111,0x1ca288c8a3272828,0x99c292484bf1190,0x110810510920826]:=by decide +kernel
theorem a13:Q 208 [0x124924,0x8409297089242268,0x240a6a2882512401,0xc802283941452482,0x934d149cc922324,0x9249041269349149,0x141209a492492412,0x4124d0c520810504,0x824851e244148,0x244d881192492147,0xc9242dc90484a1e4,0x9a4920850e105208,0x534226892644000,0x72364b6c86126da6,0xdb4c30d313269148,0x2041402000026224,0xa111409888267220,0x25139a28a2914499,0x892643a1209d0c26,0x13228208048249a1]:=by decide +kernel
theorem a14:Q 224 [0x12498392493,0x89249849c4c2ff24,0x98751590c8c4844a,0x28a28834508948a4,0x89a8a92410bfc20a,0x4100a6844d124c89,0xcc00072249042f70,0x82904029a1134493,0x22000731c82413a1,0x24924985e3d128bb,0xd605ce8815925046,0x8402d49086059e00,0x2610e100b7c20820,0x2850055f0870800,0x9411a10400480c4c,0xd460000316be0ce1,0x8db0c59e21058f8,0x15fe24a9ca7de1c4,0x20564086208b1c24,0xa10434520824924d,0x92904102bf411a4a,0x29be626920853524,0x92252082056e8234,0x94537cc4d0490a6a,0x49244bc7a9492512,0xaf4492a745229b36,0x2649cd14d9b13248,0x68a289288a6a28a2,0x8a28c920853e086a,0x50a4101a68351344,0xc6c37220d0681248,0x2400498984a5e452,0x9089c20a4100024]:=by decide +kernel
theorem a15:Q 240 [0x202,0x490d9c002486bf26,0x2613579248242270,0x82924121b3881180,0x9a492086ce10520,0x9c814d089a249911,0xc8013039124821af,0x8414827205342268,0x9264472004c0e412,0x4924840935708924,0x2268240a6a288251,0x241cc0e401273248,0xa4924923b8993490,0x49219bc90b604b24,0x869f200cb22490cf,0xe024f98984cbe466,0x4824337025414924,0x121a780823000246,0x64821a3895052322,0x14d06a268926440,0x72242dc8219f84,0x14e6080534226890,0xd9910001c892410c,0xdc20a406c029a113,0x4493220d000e46db,0xc65e105b0c0d44d,0x29a31289380001b,0xcc4c69b6234c64e0,0x6749a4910410524,0x864e800242482544,0x618f82618b840944,0xd00986130f488900]:=by decide +kernel
theorem a16:Q 256 [0x10c44948ce511110,0x6825135114025145,0x1889dfa88a289444,0x10228e4518500910,0x8e44002490422710,0x432080534226c926,0x44000720ebcedd28,0x94849309921849d7,0xc24c2293b13249cc,0x121cb84149273248,0x73f2228c8209a493,0x9921d3c48a939e64,0x82f3913649ccc134,0x64c8a3cc92439792,0x4873f24104d26849,0x38f924872f399122,0xa493982f39136493,0x233998268a3cc249,0x250841271e1024d0,0x88240a6839920947,0x9242211024e64924,0x90e1e437f9269248,0x6c912521c3c921bb,0xe92192492437f924,0x36fc4c924324881b,0xba06de8208d88216,0x244d48d48d492492]:=by decide +kernel
theorem a17:Q 272 [0x12,0x4882f24d61264924,0x909324da43679103,0xe44073ff3f784987,0xdf2492126437f829,0x6f624967c9898497,0xe49243af9243e710,0x4934249efc924921,0x92492490cd249148,0xa09a492490420482,0x490c220102884000,0x9241043209591,0xf5c4258f249a104,0xae00939414128524,0x90f5e48009249145,0x108209341203cf80,0x21148009241089c4,0xa4080a684537249,0x91000073124821e3,0x841482014d089a24,0x9910001c89248cc9,0x213c792493450984,0x130804e271dfc30c]:=by decide +kernel
theorem a18:Q 288 [0x249007cc8,0x7cf12276f3992435,0x9c89b27327391932,0x28f3249089e48915,0x2490567126c92626,0x4c4a3cc249250841,0x27be1024d088240a,0x6824128f24844220,0x2d2730480392490e,0x1e4c26927320904b,0x24924800924d0c82,0x400492686492190f,0xbe486cf0404b3044,0x679302517e488af2,0x4d61264924934924,0x924904124d09289f,0x249111e4324910de,0x492486692490480f,0x3e01209248619199,0x24287f2490c92690,0xa1bc24c308261801,0x389c85f0c3213243,0x9849849149d8992,0x820884f2604a0fc]:=by decide +kernel
theorem a19:Q 304 [0x6cb0c20026d36862,0x904844e105041001,0x241204870204a400,0x1cc0004501ce0120,0x487820804924851f,0xe4924111fc20a410,0xa6844d124c88000,0xe46da6db11823bcd,0xb0640659d2182cf0,0xd823b8012834001,0xcc09102d9a8213a0,0x98424522c12429a9,0x1a9248d52113c9cc,0x9186a15249162648,0x2b38909c98947984,0xa4104107d0449a89,0x44a3c8410429a924,0x9050237886492207,0xc9001099249c8882,0xe10864e44029a113,0x44e64c89cc000722,0x446f0201249101e4,0x80080480ffc40231,0x730208d89452000,0x39804ce005cc400,0x606b29fb81281208,0x5806a1249012800,0x428409108e440000]:=by decide +kernel
theorem a20:Q 320 [0xc060940300000,0x6db0c21d84ac885,0x27f1ebe3b1309382,0x3b80249245144208,0x24d00d825780941a,0x24904227102902,0x29a114dc9264400,0x1cc4920894e1052,0x805342268926440,0x72249249248529,0xe49249b49b09362d,0xe0259300cb384266,0x2271007e12091812,0x314124fe04e31930,0x59c3203204302092,0x7d250861a2820024,0x924decb6cb0c26db,0x69b6d36184db6862,0x9040828208008249,0x125c091052091362,0x464924c64497924,0x92482490a47c9a49,0x8c82247841482014,0xd089a249910001c8]:=by decide +kernel
theorem a21:Q 336 [0x283,0x9800904103300120,0x8ecd249248131e48,0x40cc0049a090263,0xc000012001a00e40,0x1208202642188202,0x44049f012280001a,0xe986800d34c24920,0x819800904d641008,0x129001c80000191b,0x4b702011ec80468,0x4833a00001c8032e,0x36db6c46095f000c,0xb3369a186492490a,0x5fc9243249a6d825,0xbe095fb69b605b02,0x1c74d0c18f8009b0,0x4cac314833a0012b,0xc0030e00d8257809,0x41a000e600006249,0x9948338624e000c,0xf89a6594d891b6db,0x63b0c21004da6861]:=by decide +kernel
theorem a22:Q 352 [0xd30d00136,0x9b49049009009268,0x64664926b2192486,0x4934920964924920,0x80b7000248086341,0x40200cc51080263,0x8000510000804144,0xb00d520920250008,0x12092686490422,0x7082904029a11344,0x9322000391249199,0x249ac864924d2492,0x4924174934240c30,0xb5c30266a300033,0x80004904804804d0,0xc520810504000924,0x9249216e41009acd,0x4d2090090493431,0x4824227082820004]:=by decide +kernel
theorem a23:Q 368 [0x209009,0x640c800012113c1a,0x8005840028243228,0x35000dc48249,0xb10259260ce02320,0x9889c4037120926,0xc4012c9306701190,0x4c44e20db800091,0x61884c8483290128,0x2438035e00c000,0xca0320004df034d3,0x4d8e09bf24c19c04,0x6401323f8806e00d,0x826f800009000500,0x720413012cc19000,0x309889c4d409840,0x660000035000dc,0x268b0c42642419,0xc80128001e78034e,0x480f3e008452000,0xe600186000672832,0x1804d70001a69a6c,0x704d79260ce01964,0xc264cf100de01b0,0x4d7000012001a001,0xc812482267841482,0x34d089a24991000]:=by decide +kernel
theorem a24:Q 384 [0x4890,0x9220048645000006,0xa001b8d09c4a1842,0x4924948958984a18,0x42492402541c9086,0x9a69b1c141e4d833,0x80659104c44e20e7,0xc0360a0e02014001,0xa00e40c06c020198,0xddc6026c0400,0x66000036f037600,0x386001412054ff0,0x56494f740084200,0xc8b02778846108,0xc00c200c8b000139,0xe410404c84310404,0x88058094e7000009,0x48208273a08d251a,0x4a34208214d09249,0x4880db1d30670519,0x4259929925d41c75,0x20936c4011c93067,0x119004c91e201b8]:=by decide +kernel
theorem a25:Q 400 [0x2492498c03ef2481,0x9819640120b3c800,0x8048000204000,0x2002000000012082,0x2641ff104048800,0x7e122b2000010fa2,0x823400042090a4e0,0x21000009048181,0x2149c04a3f813007,0xc3200005fe18104a,0x3e92452002492485,0x4b5906909c409748,0x46490c92008a2e0,0x12494bc8800a2e00,0x8000d888a684124,0x1b0493102592,0x64010012113c0a1,0xe2440050f0004000,0x6c088a1049000006,0x89840000cc000035,0x224801124102500,0x441201201000000,0x2030404082092]:=by decide +kernel
theorem a26:Q 416 [0x4a80,0x418843af8027004e,0x80000c6000875c91,0x600983fe210149c,0x9000059f0a082508,0x1f741064018a0924,0x9f4000024090aae0,0x502c22c004000010,0x492488310000,0x9c3400006310000,0x900200000000954f,0x2500000a7e4852f0,0x94128f802e20000,0x2a3840003ae00012,0x6a10002a380,0x4800001a9220c2,0xc4253fc0980be00,0xc920000afc20005,0x3f00048000002800,0xd2441908314129be,0x980ae200c92000,0xadc200053700048,0x2800d244184,0x1884a5f813013c40,0x19000005fc200052,0xf000480000028035]:=by decide +kernel
theorem a27:Q 432 [0x6c001801,0x36da69a6c7096498,0x33808c8026327108,0x5c0c00c0200002c5,0x80124dd98f8d26c4,0x9648249833808c8,0x26317101dc45804,0x4937661e0dfa487,0x124094590902e321,0xcc2098cf0c08613,0x7861067004a0121,0x4a0094010802c000,0x48249b10259260,0xce0232480262ff10,0x17c48249b1c00964,0x9833808c80262f71,0x15c48249b102592,0x60ce023201226227,0x1013c0240b08240a,0x1219140000000d6,0x51102329fe5de04,0x1884aaf891060098,0xee200c920000b9e,0x6f51222329ee5b,0xe48909c498553f12,0x49308339309d8c25,0x96494ef1452492d7]:=by decide +kernel
theorem a28:Q 448 [0x483484e2,0x4ba402324864900,0x9100dc024932f124,0x804b240206600248,0x351a6d84bb6d3602,0x1527da1331ebc302,0xbe6d36c24d8b604b,0x2601967084cc69e2,0x53c9849b16c0964,0xc032ce10998d1c40,0x9f80421010d08244,0x1a10400000340031,0x24a419c0b609c004,0xaf012dc01df0b04d,0x2503610a8fe142,0x614a92404a2594fd,0xc09b09362de02593,0xcb2213319f8812,0xf26126c5bc04b260,0x1967084cc66e2047,0xc8492342492d9204,0xba12032c9230803f,0x8924cbf6d36d88c1,0x2be6d832032ce9a1,0x82cf221020a21241,0x4d229020a402400,0x4926864924909321,0xebc90f3e424c9056,0x7122ff262614cf90,0xa012211c88007200]:=by decide +kernel
theorem a29:Q 464 [0xc3655fdb210,0x9246014b30bb4db4,0xd363b12abf2697bd,0xb7a098920961813,0x1cb881ee24d957f6,0x9b2112c292893529,0xb94a41a4271025c0,0x46442432492201b8,0x1249c7edce5b6d,0x8ddb6c48d31c3c9a,0x6db69b605b84c1b0,0xd31bfc9049b16c09,0x649833808ce004c4,0x4e20778914a00964,0x9b10259260ce0232,0x98d9c40e712294,0x12c936204b24c19,0xc04640131af881be,0x2403484e204ba402,0x3248649004037009,0x24d5c49729a6184b,0x80c3612893498493,0x10c09649833808c8,0x262271035c6d261,0x24d8e0259360ce02,0x322098d3c40cf126,0x124d8e0259360ce0,0x2322098d1c40c712,0x9362d812c930670,0x119c0098cfc40bf1,0x26124d8812c93067,0x119004c66e205b8]:=by decide +kernel
theorem a30:Q 480 [0x9849b62,0x9669833808ce02,0x6227860f38810410,0x41446c839429a924,0x91a9246a4a000000,0x4b00960003c284c2,0x492000940d95fc61,0x2e036db00989301b,0x577182030480028,0x39006d95dc612e0,0x349b009e02622699,0x5be10b2000180970,0x3af85c424920009,0x40590000c04b8054,0x7cadf8a492400127,0x20282540492456f9,0x200041040488ade2,0x96026402cc498c0,0xd34d36382b3c9,0x30670119004c94e2,0x1b80160ace00000,0x4800280390064960,0x360ace306449b4db,0x4d363b12abf26d7b,0xd0b7a098920961c1,0x31d38820e36d363b,0x9669b49b73a16f4,0x13124127382639f1,0x3fc4996cabf36c8,0x425126a4b0aa6e52]:=by decide +kernel
theorem a31:Q 496 [0x612e,0xd84b36e66d36013c,0x4c64134cb7f0893,0x9363b2c782447a6,0x3306641191b0d31f,0x3c906909c4097011,0x91090c9222db8001,0x249ef8936380964c,0x24004cb5e0412402,0x5820103200024227,0x835114924001df89,0x241167c20a4100a8,0x2268926440007216,0x5d69d24514a28169,0xd63c0476e0088082,0x102c871597840128,0xb0931916120090ac,0xf8840dc45978b1f2,0x75e32c06c161c6,0xc306449b6d84ba69,0x3605bc04c44d31eb,0xc307fc0031382642,0x419c31250012bc00,0x3ee00189c132120c,0xe189280095e00f78]:=by decide +kernel
theorem a32:Q 512 [0x120926c409,0x649833808c80265d,0xf1051c4126c40964,0xc233200265d70209,0x2012c8040c802090,0x89e0d43cc4524810,0xdc08a4920010bc48,0x40b21c6102516126,0x322c2401215cf108,0x1b89849b62009669,0x833808ce02622786,0x1038104101222df8,0x825809900b312630,0x34d34d8e0b0f2,0x4c19c046401325f8,0x806e041060430a59,0xa68032000c80109c,0x137020c20c42970,0x8192601be1006490,0x83fa6d34d8e87,0x577936043c04c49,0x104c82e209789309,0x26c7012c9b067011,0x9104c44e20938da1,0xc15df4da4d816f01,0x31244d3207c3047c,0x6d84ba6d26c0b780,0x9889a63d78608b89,0x36c061cc032e38c0,0x4c64094c7dea3b78]:=by decide +kernel
theorem a33:Q 528 [0x488,0xbee0008000d811,0x14d0824800003492,0x49249249d0e0e874,0x5142f78140b12342,0xbde82e423623623,0x4226f29235235248,0xd491a26025800000,0xdc44261301,0x2002622700098096,0xdc4130,0x980120104c44e201,0x3012c00000000000,0xdc48800b6e000a0,0xd888a684124000,0x1b1081051092013,0x49208b5e10520805,0x4113449322000008,0x8682960c171c296,0x683401900064008c,0xe00af82441841885,0x2e10324c037c200c,0x92000117f4da69b1,0xc15fe49810f01312,0x401322b882ae24c2,0x49b10259260ce023,0x2009889c414f120d,0x2138812e02322121,0x92445e700024944f]:=by decide +kernel
theorem a34:Q 544 [0x1b6db3,0xfe25d145258bc96,0x45145176c3687074,0x3a28a149c0a05db6,0xdb4383a1d1450c81,0x40bb6870743a28a1,0x9028176da1c1d0e8,0xa28640a05d861b43,0x83a1d1450c8140a2,0x17456271585dd158,0x7e18618618618610,0xe8745140a183c0ac,0x2e91a1060f40d5c8,0x46a28d451607e524,0x8d469a91a8d491bb,0x6da10e8745143205,0x2edb4383a1d1450,0xc8140a48180c00c0,0x2fe00984184,0x8602ff89100,0x17fc0010001b1134,0xd08d342480000344,0x9b1106024c009889,0xc0014b300a598000,0x2f78800000002fb8]:=by decide +kernel
theorem a35:Q 560 [0x9249249249d,0x8743a28a199c0a0,0x52404d8000eb8048,0x2180007d80212406,0x5f8412000210caf8,0x6db6870743,0xa28a19028143138a,0x4492492492493a,0x10e8745146205029,0x24b0fba2b27e22b2,0x38b89c4921124a84,0x3a1d145188140a49,0x2492492493a10e87,0x4514620502863f40,0x6172591c00b5140,0xb51406378432600,0xc1e000031f8458dc,0x2467211468457311,0x8a2c0e12445089a,0x20e8a2b22ba2edb,0x6d0e0e8b58a28640,0xa0586424c2288618,0x5d0c4e89850b0a84,0xd4a101d145645745]:=by decide +kernel
theorem a36:Q 576 [0x10400010,0x12e0351850924800,0x26004b00c0000,0x7c48033bc000,0x2019dc00200,0x9000d00000208228,0xa00249241208d090,0x91a10a0284208d0,0x11a0234044220000,0x84a80006a03b07,0xe04b081a80124900,0x9470c000004844,0xa22845145109128a,0x151489a922850312,0x4924924814906824,0xa0991001f600e40,0x360340e79898011a,0x12001a000142105c,0x80b9017211452200,0x280680104254195,0xd04272109ccc0d4b,0x94b941309209a489,0x27504ea2104825d1,0xa9235243b2b27c30,0xb179209000009802,0x80d0875f004c2180,0x48003ec010920004,0x8c04219bf0000000]:=by decide +kernel
theorem a37:Q 592 [0x24134d9dcee2de1,0x70a28a2108289100,0x140a00000687004,0x9249219b0743b8b6,0x50281649228a18b,0x743b8b605028164,0x92490cd83a1dc5b0,0x28140a0052cc0052,0xcc0060fd00000003,0x3f8910019fc03405,0x4088a68411a9006,0x8001b209b6773b8b,0x785c28a2c834d9dc,0xee2de170a28bb0db,0x12e92e925b145145,0x145db69b4d801301,0x31eb81a61a0026d3,0x6804c04a00000000,0x217000182000146d,0x808d69b080098430,0x7fc0000592000677]:=by decide +kernel
theorem a38:Q 608 [0x1,0x200001288240c835,0x381020821088434b,0x8404200126025984,0x10403704ba2b5,0x3ac78a28a210134f,0x801010c2000034ba,0x23400001a05404b,0x80d4009240000041,0x404b80d40142,0x490000032411a109,0x5017258904a49249,0x24a410404c843104,0x48819fe02450000,0x24824d33b9dc5bc2,0xe1451649269b3b9d,0xc2ebde1451649269,0xb3b9dc2ebde14516,0x4824d33b9dc5bc2e,0x14515252122a5234,0x7c244d24848934db,0x3b9dc5bcd1f85145]:=by decide +kernel
theorem a39:Q 624 [0x984c,0x26024004c44e0010,0x885d79b6f8a28ada,0xedae000808642218,0x40004024d2812cc2,0x8201b8104106,0x10862083021c11f6,0x30000020820244d4,0x4101220d60245000,0x2410410bd210c41,0x86047810e08fb27,0x218843808704,0x2181617007041042,0xf468f923ec9c0000,0x8624904124848743,0xb850b8e050281b60,0xd9e80184581b8046,0x80230e690c6c7130,0x936cd4e099a6c24c,0x60310c46bf0808d,0x61a0834fa02a118,0x423c832fa0908d24,0x1869249422102884,0x421a5c0a00108840,0x823ec41088,0x4311f62085a5c10e,0x21c10b5b8043000,0xc0936018132cd301,0x890481046af1045b,0x1260048009889c0]:=by decide +kernel
theorem a40:R 640 15 (p [0x89612a08040488,0x468481a100a1a80,0x88d0040680129,0x6a04814884a835f,0xa08234208d889a6a,0x46a46a46a4924680,0xa110840034002808,0xd440a8a212200000,0x2844211a023404,0x6845108000002184,0x2501adc006a20d,0x441a11a0046800d0,0xd02000002012002,0x44006af00040006c,0x88a104900000208,0x20c230c410604382,0x3ec6000004104048,0x8d8e20809106b012,0x2800012082085e90,0x862083021c11f630,0x2181809b08061,0x860383884,0x840a21108243a00,0x84420000000411f6,0x431042210c47d882,0x16ff0438087042de,0xe010c0026cdbe099,0x34af02659a61199c,0x6241204cdde23738])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=h7 B p10u2d3 p10u2d4 655 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d3 i n:=d1 Cp10u2d4.safe ok
theorem a0:Q 0 [0x22401de8204039,0xd0890408408a4020,0xa901072292050292,0x40a050324051b015,0x1037e2454052b12b,0x140602c1060301c0,0xc064808381464c8e,0x80ed9035f2067e48,0xa24140c7c0acb038,0x16083a9059d81d81,0x441076251241c093,0x81241c0820bf0582,0xdd1051a8829140af,0x4522854414aa2954,0x522082c162828828,0x828828828a28a288,0x20a28a28828a2081,0x1200a74102013e84,0x4820420452010545,0x10301c8a04149205,0x28102240835004b,0xa0844810aa0aa040,0x4140c0545322814,0xa04140a48103240,0x11e820810087c902,0x10200208a4151ac0,0xac4a281c0a40a041,0x48140a04103f808a,0x40835003ba08108a,0x408550550200a0a2,0xa20a45228a20a05,0x292041481032400,0xde82081073c90408,0x82290715962514,0xe05249028140820,0x448019d0239408e5,0x890408a50229008,0x2a406028180e4502,0x8140a05240834817,0xc102b8204f02383c,0x82730550550407f4,0xa0c06ec820820820,0x8208208030000c42,0x17e0804e3409901,0x3290649d9000000f,0x8000f499582017a4,0x8217489465280858,0x921324ed124aa492,0x4802e9246a42a400,0x74960804e904b601,0x123449240a492052,0x244003e8200b8e5,0x910428295050201,0x524c2b14e092552a,0x92552a9540448003,0xd0400706a1120810,0x8104020a8a404039,0x1490281490281481]:=by decide +kernel
theorem a1:Q 16 [0x12906a04,0x3fc020d00836417,0x3a005be08002003e,0xe03ae031f2115901,0xf40f709200a7009,0x7008f00770009e2d,0x71678b1c57e2b715,0x78a9c53e2971478a,0x1c4fe277137897c4,0xae23710f881c38e1,0x870a784dc5641de0,0xdf06782bc0de0670,0x238112026f068284,0x48204204520e2010,0x54510301c8a48140,0x8226749205028194,0x835020d008340239,0x92940012f8341010,0x73111590824800,0xe4045202574064,0xc14520810025e081,0x27838a45228a2882,0x8829240a05020891,0xd20502810447e8d2,0x8e681068041a011c,0xa30a0d00046e00c9,0x828000e68a22b210,0x490a00001ce480a8,0xa117822278843f1,0x22a2a0c50180b041,0x924c0a3018082217,0x80c051041164c8e8,0x8a41b22020f4040,0xe820810aa5410ff8,0x5502158a8284a602,0xc555255255255249,0x25408900fba0407b,0xc10f3a0844150502,0x20a88180821df5,0x3229205205028104,0x54811483644000eb,0x8002042a150439e1,0x50085500a8229908,0xaa84a84900a80a80,0xa811201c7408e502,0x37e086dd09100a8,0x20105440c0503010,0x435f9140a0502810,0x434e920502810477,0x4867c10cb8218f0c,0x38217f0bb8273069,0x69418ac82082085,0xbc1041042ce08208,0x57c2af50f94c364c,0x641029e204603150,0xc5403299040a830,0x8b8882605800014c,0x214744e70b30e20b,0x9f88426e11012f4,0x4505a0c1093c2a84,0x18211f8550830422,0xf0d20b0416a80615,0x420c1661c402c02c,0x16082c5000205008,0x5060370224021e8,0x1010741089040855,0x20020c041532292,0x48140a050208a903,0x240503fe02a207bc,0x48a80a5625625603,0x160830180e06030,0x1064c0a326051d01]:=by decide +kernel
theorem a2:Q 32 [0x428a20,0xac5141109c2041f4,0x2a20c2018402820d,0x520ba20a54029500,0x82ca542211441441,0x2010080411a7c,0x91103e2203c50143,0xff45406031406454,0x105820c80c80e441,0x920301c8c060208f,0xdf40702883241f7a,0x3652a21f3c48a808,0x3014ac52980b0418,0xc060301924c0a32,0x6474059c44058f7c,0x7ae8a335232b8179,0x9d81799c416cb2a2,0x88a05180a20b0511,0x914416882c163470,0x5811203cf4102078,0xe8448100a0405410,0x82a02a206039148,0x148140a0411dfa40,0xa0502044876e0d40,0x75e8211204140855,0x2a0020c0602a2991,0x40a05240a4810224,0x74e820472848820,0x4022904020a8a206,0x391490281492050,0x2810319101cfa1cb,0x8352a3942441020a,0x54164520155480c0,0x52b29c0b40a052a9,0x5492a950a8c64407,0x1e821c38e5094c65,0x2154a82c8055654,0x925329c0b492a954,0xa91bfe348ddd51b7,0x8d9c6bfc8d5ce74d,0x2ad2a80fd9418d3d,0x9569a69158d1d555,0x5542a3191019fa08,0x66e3942531940855,0x2a0b21500aaca924,0x603816920502920,0x52aa8cbe16e99041,0x4b881190414c8416,0x403015464e0194aa,0x31f00ca610506288,0x2605800014c18b82,0x30f868061a060e08,0xbfe1a0184e70b74c,0x82ef1051e2e71438,0x9488507208033f31,0x845c441302dc0000,0x2fc88d06213fc48,0xa80a80ca6280c058,0x20c80c80e44180c0,0x4117bc0603814410,0x459323a032906a04,0x3fd020d40836417,0x7a341404ee820808,0x3d04197813f15949,0x240d749249015c08,0x80b7c1410890408a,0x5020020a88180a99,0x149240a050281481]:=by decide +kernel
theorem a3:Q 48 [0x10c288,0x28d45044f7082151,0x52a8a08030c2282,0x144100a20844228,0x8288000200204481,0x3bd0408273a11204,0x204204520a8c020a,0x80a88180e4520520,0x4140a05205028104,0x501148106a04df41,0x2114810aa081005,0x5104029148a2882,0x8140a48149020448,0x135d040839a11208,0x1081148388041514,0x40c0722920502924,0x828140823b02240,0x99e8106a08448204,0x5281001054808054,0xc8a0502924814080,0x8a4098e82041cd02,0x2545208108108305,0x908305228a288201,0x44144149028140a0,0x50281a497e080c19,0x496e09a09a0aa0aa,0x8b4828301b82082,0x820820820823b04,0x4542012a02257a00,0x2b2024b810522440,0x22d8431900000dfc,0x494c06a8a44a886a,0x924c6292121e4919,0x9246626595081eb2,0x4a41bbc01500d910,0x9500d4001884111,0xde48133012c26420,0xc8890000f3c01d78,0x1b788ccc64101,0x29e127c431998925,0xf1904047f24791be,0x10fc43318c821bb2,0xccc61213b2c89080,0xf07cf87be074e073,0xe38f1b38033f4995,0x2247a0846a48946,0x505884cc92249255,0x24387492a9202318,0xc8487408fe477237,0xa0234047220885e0,0x119f1041f6545203,0x1c3d749028122f9,0x15d240a5489e4474,0x866e814ac66980a3,0x4028d00a36332990,0x421f8414820e6628,0x8ac8826440000e52,0x8044924a44b2826,0x42c514702d249255,0x24357492542a0b72,0x20437415442f1ca1,0x298ca042a0155951,0x4560329c0b49540a,0x5524aaa32f4aabeb]:=by decide +kernel
theorem a4:Q 64 [0x241,0xb6c96652c08588,0x4cc05a28a4954924,0x922cba481495492a,0x916fc22dba410403,0x4826420a04512514,0x9240a4924954915d,0xd205205205255201,0xdb2599582642c51,0x44905a4924aa48b1,0xe92552054c460596,0xbd1445d2911580b8,0xcc80b8ce30171959,0x605a542281170209,0x441608a0b4451416,0xb2c3a20b0450310,0x5969d02cfa08b2e0,0xe68b1e0e60b05a08,0x1052a106ab2106aa,0x582c160ba420c16,0x2b05961d24aa552a,0x954aa542a31d902b,0xfa0822bb8e753994,0x8552a0b21540805,0x5656d89048381492,0x40a052a9029554ad,0xe8154ace95088210,0x810103083984080,0x28055f84151c0840,0x280211881214280,0x25f82c24924,0x806a40842957d20,0x8201209fa64248a1,0xe9211a4924924030,0x1148040806840802,0x80800000210c8012,0x4900013bc026f80e,0x802800096108000a,0xae0a9e2502c30951,0xd00014fc14bc4a05,0x40149e1051f8426e,0xcb308ac848a0e89e,0xe8468504d704cf02,0x89498e4b70114814,0xfd04050514820420,0x4093c1c40a0a4522,0x8828828a29205020,0x94dd205028148140,0xa041151a51cd020d,0x834020d4614002,0x97800d08000e68a2,0x2b210490a00001cc,0x45212a081a8a410,0x210097814148a451,0x8828829240a0502,0x8a92050208ec045,0x2052740140839a04,0xa882d04084182c8,0x14148a44144100a2,0xa20a40a05028140,0xa050281047604481,0x47d040828ba11208,0x1001054510301c8a,0x48140a48140a40a0,0x4116488a1f1141e2,0x80a27fa2a02a280c,0x80ca416416083203,0x20391041920301c8,0xc0603a0381441045]:=by decide +kernel
theorem a5:Q 80 [0xebe9b04ea,0xe09d3c13a39cfce6,0xe68272f6d827276d,0xa0ce3e717a8782a8,0x2a822b2082082082,0x4881c3d2a0e0e82,0x12209514a0414019,0x4ab260924954aa55,0x2aa9bfd2aa494c37,0xbca6486ef90168ca,0x653253253016702c,0x18aca72b2994ab29,0x98560b94cc2b0582,0xe992486e790dbf24,0xa61b5c168ca64901,0x662b29c0b064a653,0x4e05c9158ae0582e,0x998560b56486cf9c,0xca6486c790168ca6,0x92dc94c9056702c1,0x8aca4174aa6bf94c,0x929a70ac17260582,0xe99b6c6b7d8d5fb0,0x2d124578d4f857b6,0xc0b2482c1255d4ec,0x2bd8560b569d8905,0x92ae54174e245795,0x86184d3e8f20b34b,0x884d1e1108a6e1a6,0x14182c162100aa21,0x6d8561a42b0d2016,0xb0582d5a4001061,0x600910343a09506,0x7f4244a840829514,0xa00a94c89594e095,0x5524aa4aa5409119,0xdc72819bd04244a8,0x2ca14a14140194ca,0x549304aaa6674aa5,0x554aa4aa03640cbe,0x820950657d92a102,0xa00a5452b0af624,0x2575292a95552a92,0xa95001664f464707,0x340c7e82c980582d,0x2a1068204141060b,0xa4528160b0582c20,0xd2a95492aaa55000,0xb31ba062f41189c1,0xcd187c1cc160b410,0x20a5420d2a106816,0xb0582e9083058ac,0x16617492a954aa55,0x2aad260fa4c0ea97,0xfcbee5efe4bce73a,0x6956954bbecaa831,0xa7ab4d348acbaeaa,0xaaaa0488173d171c,0x7282122095059428,0x2802a4a453260954,0xaa49255505a4125b,0x12dfed1991125a7c,0x8010802100622108,0xb6f0887609901330,0x86610cc85224b5e0,0xb3e002bf8000f]:=by decide +kernel
theorem a6:Q 96 [0x24,0x9cd3223be405a17e,0x5322b29a52ff2405,0x9c0b064a64a702e2,0xb29a52ef2994e158,0x2d541a5be4c0b05d,0x32530e71586f78ac,0xe52ceace644afce6,0x9911cf11bf111e85,0x79102f24159c7873,0xa7c90dcf31adcd2f,0x2632798dcc0f0090,0x253d54109104a8a5,0x20a00a89594c982,0x492552a954aa554a,0x61ce530dee159c85,0x6139c895790253d5,0x8cf821901ffe1f5,0xc0ac884e8e0e1f0d,0xdf26841a1c19bc19,0x7c18fc17fc251d27,0xe937497a49d23e91,0x7487a41d1fe8f747,0x7a39d1ae8c744ba2,0x1d09e8374079f3c5,0x64f3e77f39f9b7cd,0x8e6af34798bcbee5,0xcf02312237d046ba,0x33d18e2b0e234244,0x11aca5422fd039ba,0x924a622df0492a95,0x457a29d245ef48c3,0xe958cd2cca572155,0xc8e5544fae64a641,0x112e2b0e230a4100,0xa6844d124c88000e,0x4000b447a0887406,0x4c060b05a0816503,0xbba5421fd02c160b,0x58058ac16877492,0xc9a552a86f433a31,0x3a461f4aa34a39a3,0x4ae42a8e6155ca30,0xa17d0ae214278432,0x60345108814d08a6,0xc228a28a29b00007,0x3124a6456211e941,0xfc883790168ca699,0x2034e058324a6615,0x82e2b29a505f1594,0xe5416aa0d04f2605,0x82e99298739103f2,0x205e4407c80b462b,0x2994d2807c2b05a0,0xe534c9056702d592,0x9929c0b9302c174c,0x2440ffe9507f754,0xfde82120a5540828,0x2a25652a9f9e4c1,0x2a92a92a954aa555,0x3efa554a61ce4904,0x3eb881194ca43aab,0xa15850720a5502aa,0x21544a64d0814802,0x901505b9103e7a34,0xa9507c754f7e84a,0x632810aa0402ab2a,0x4060a9594aa7b7c1,0x2854aa5553d7a49,0x504bbe854aa5553d,0x3818ec81e7d0412a,0xf2fb20810402aad,0xb1212ba94924aa55,0x2a92a9584f1e89ce,0x18416787109dfc22,0xeee8a6c1683a4ed,0xf0a0c20d53b3c283,0x8354760b058840a,0xa805500b0582c160,0xc2db000210610601]:=by decide +kernel
theorem a7:Q 112 [0xa806ec820,0x12b07200c424129f,0xe6c133812c26520c,0x8da000009ff013ce,0x1b78ccec761842,0x157f956f99d8aabf,0x1d82a9f0842a1d52,0xea77ca4fd8e64291,0xd964330a8fd96762,0x612544f941e13ae0,0x167c71e367001f49,0x9582553848211ed9,0x2ccac085892133b6,0x8925524924a9f495,0x486be9201218b28a,0x48b2884ca4410b12,0x4160b05a492a9249,0x22cba48b1e92a932,0x890952e820192492,0x912ca21321624e27,0x2492552438749001,0x8c76547a0a8753fa,0x9dd001a1b208d650,0x51b845fe2b6c4824,0x5794de924954aa99,0xd4be939e9163d2b1,0x9a652b90aae42ab9,0x1caaa575cc665320,0x8a4f0234148c8805,0x341a89a249910001,0xc80a82dec8291d05,0x5046817539940855,0x201559596549048,0x3854954902854954,0xaaa56f40aa03f42c,0x28a20ac514128fc2,0xa3746a20c201842,0xd5f5841aa32f441,0x4a8052a0105908a2,0x8a20a20800100edb,0x28bf6513ec0b4491,0x5e50fe15e676c0b2,0x482c1d4b3b0af615,0x920bd890592ae541,0x62bc48ac16ac98c5,0xbce65324507c80b,0x46534ca65324159c,0xb062b298aca4174,0xaaa0794c92998560,0xb9302c174c036413,0xfe8209509f7d92a1,0x540828022955615e,0xc484aea525524aa4,0xaa5409127bc72827,0x9d04244a828114a1,0x4140194ca549304a,0xa552aaa77d2a9549,0x549541518ec8275d,0x41273c73b1cca04,0x2a95059408055656,0xd8905922bd4a4925,0x52a955465e9585ba,0x641120e047023208,0x554420856034a71,0xc2b29a537e159c85,0x6105069b7124d080,0xa444d7d29a7873,0xac3984cfa65d31e,0x130f09ce16e9912b,0xe223fd2ae8f71291,0xc881f100a5b18c2,0x757124d080003078]:=by decide +kernel
theorem a8:Q 128 [0x15117284,0xa6ad5d094d422410,0x2054684255203015,0x3040a04d15249028,0xd04768140a404882,0xd3d0150910408295,0x14a00a9225653824,0x954aaab47492a92a,0x958cd2cae652b90a,0xae41aa8ed72155cc,0x94c822cfc4a23414,0x82014d089a249910,0x1c808201208320,0x2088a81781692492,0x4aa40a4814814925,0x525653399241166e,0x204653290aca40aa,0x8a1594c82015510a,0xa249a10001488514,0x522825978950a014,0x6a20c2018420d51d,0x8052a8a080208041,0x652a1144144100a2,0x80402010081220b,0x27412a163e848820,0x414a8a50054901c1,0x24aa5524aa4aa564,0x94ce6532458bc80b,0x4653496e53253240,0x59c0b062b2980aa3,0xb94e565324069985,0x60b9302c174c0244,0x161e82542c1d0910,0x40829514a00a9225,0x6538240a4954954a,0x8122547282bfd042,0x44a82c8a50a5020a,0xa5652a49820557,0x52a954aa05549549,0x5404882bdd2bbc1a,0x951ca122081052a0,0xb2294015203014ac,0xa702d02814aa5524,0xaa56901820306557,0x382682682a82a825,0xdfa41418a0820820,0x820820820823b036,0x415be82095073d90,0x40828029514adb12,0x12ba94924aa552a8,0x1024415ae959e394,0x109104a82c8a5020,0xa00a92914c982552,0xa924815476954a82,0x86542012b1d00953,0xe02bb055781053b2,0x116d218e800006f,0xe3615e06acb2192b,0x373b6c72db12a8f9,0xb6676d992532ce27,0x12a2f9a62d3c1bbc]:=by decide +kernel
theorem a9:Q 144 [0xc0,0x31182344813212,0xc84ce188c900005,0x6f804d7000a02efc,0xd905dfa082340bb,0x209505908100a041,0x59624120e0524902,0x8149540a5552b7a0,0x551da04018000623,0x468902670642642,0x419d920176e00a00,0x15ae0133c241242,0x4894042c54654099,0xdb4492a9249240a4,0x2a4959e90280c905,0xdba082040bb20810,0xa0082c814159624,0x120e05249028140a,0x40a0411da04120ba,0x40186006211b86c,0x484c84833862b0c0,0x2dfc01d380001861,0x1884bafc304b9f,0x9b04c84ce18a419d,0x86d005cb80005bf8,0x39f0932b04baf09,0x49bd225010b1519,0x4484ceda24954924,0xaa491a92a925d3a4,0x3974960973e8201a,0x806820c8016cb68,0x924925525c7a4925,0x525520a8c764172e,0x820971e39d4e6502,0x154a82c855020155,0x9596241648381492,0x40a0525502955570,0xe815482e95036416,0xfe820951cec82041,0x40114aab6c484aea,0x52492a954aa4aa54,0x4542011a12b07280,0x1205b38005105302,0x8b7124840000006,0x81489510589593,0x9424514e44914919,0x89401a9325244035,0xa01204080284ac1c,0xa00208d0208104cc,0x4224200e80280b0f,0x15fe00128024904,0xb050b778b6f10c8b,0x67904ab5f5abc142,0xd3e2cfc432015907,0xcf6598b3710acbe0,0xe0a164f162fa10a,0xf7955ce050adf0ad,0x75025af85ca08468,0x2083204922892495,0x492577a495495492]:=by decide +kernel
theorem a10:Q 160 [0xa806ec,0xb05f7a0804680280,0x3159046891009909,0x6520000160e0027,0xc01220bff411a054,0x244084a82c840828,0x2a290180e092a81,0x40a4814aaa56f492,0xa08ed02003425704,0x823400310b046890,0x2670c42642419192,0x7401400aff001,0x2e00541200005006,0x2304689026424190,0x99c0863240000cbe,0x13bc00e80280a80,0x6ecb05f7a0804680,0x28031cb208d1204c,0x8099090672400005,0x195c0273805a41,0x2511924992464f49,0x410914042c62519,0x502676d124aa4924,0xa42a492323a40a0,0x256108000621420,0x2344813308642642,0x8433b4290002fdc0,0x140063f009be0045,0x20bf741021020545,0x200a042083059028,0x29148a2014414414,0x9029028149028104,0x76810482e8101504,0x8001a00c423405b6,0x9909067021a4300,0x13fe005f3803cf00,0xa806ecb05f7a08,0x468028031582344,0x813202642419c900,0xa004fb803c7015,0x18ec82f9d0411a1d,0xd4e6502154a82c85,0x5020155959624120,0xe052490295490295,0x54ade815477e8140,0xd5825ef8400b2280,0x858c4a32a04ceda2,0x49549248d4854924,0x9ef4876e800684ae,0x412a001884bdfc12,0xf5c48132132120ce,0xc90002f3c0013ce0,0xebc2590403097ae,0x924123405b68924b,0xc749240a495482a3,0x1d905e7a0825e381,0x75399408552a0b21,0x5408055656589059,0x20e0524902814902,0x95553be815482e81]:=by decide +kernel
theorem a11:Q 176 [0x9249789249,0x49a4e271249858e,0xe09db1399272659c,0x4b292c4a8bc95081,0xf89271248271389c,0x4926163782713b12,0x49cc93932ce25927,0x1223589513804b19,0xd4203e246c492c77,0x249637e241213261,0x28aca12493890993,0x8905227122b48962,0xfa20b25124828954,0x540376410402540,0x14018ac104c4c804,0xc84832a000050f80,0x3ff01518ec8319d0,0x41317c73a9cca042,0xa950590aa0402ab2,0xb6c48241d4a49205,0x292052aa95bd02a,0x8fdd2b8561011a06,0xa1808d061a082341,0x8262be4c47617e1,0x594924924846846b,0x418682084605c04,0x6830d04108c0a847,0x994c4fc987ec27c2,0xb2908d2490aa511b,0x7d08d0b96596489,0x421405904922124,0x80011a82176c98af,0x9313f2051448285c,0xe0762416082ce14,0x1d81d81251d81251,0x241c092883810500,0xe4828834bf4c4761,0xf82d14017810582f,0x281781c0b24100b,0x14170168828a2202,0xc16882d105808a20,0x2d060b44100b158,0x6e8a2914c2f45309,0xd148828544105a20,0x82d10522082c5441,0x4aa2910416521554,0x5105144145144144,0x14414410582f480c,0x101832b07c134134,0x1a415411690506c1,0x7041041041041041,0x4100d1b06078100,0xa902063a20132122,0x19d9608341008d80,0x5d0000285c01f789,0x36c84db1d981fb22,0x42736c768cecce8a,0x32360c07c4e2447a,0x6507a83e741518ec,0x8301d04104c0ba9c,0xca042a950590aa04,0x2ab2b2c482c9070,0x29248140a4814aaa,0xa0740aa417408000,0x62304689026404,0xce04b48323240058,0x78000a02ffc00538]:=by decide +kernel
theorem a12:Q 192 [0x6c2b8,0xdc95c864a8c2c9b,0x1d9121313466684b,0xd19d1467128911a2,0x512ea531bdd407fa,0x9363b0af6c0b4484,0xc49b1db64484c698,0xe8ccd19d19d14646,0x19011ac2928911a5,0x31bbd407ba000c00,0x311823448132026,0x7071a419c12002c9,0xc00050196e003bc0,0xa806ec820804680,0x2803159046891009,0x90906520000b1f00,0x1ce00c644196e823,0x40a84a6209505908,0x105005452980c070,0x49028149029554ad,0xe92541657a064db2,0x126c76c89098d0b7,0xa333467467451919,0x653ac2e04a24469,0x4cb17501be80c906,0x53a082040bb02820,0x4028020b205056d8,0x904838149240a052,0x40a0411da0502492,0x4b849389048b2138,0x924a8593e2426324,0xc5199a3292c49add,0x4287a4488d484939,0x909c492728592e0,0x998c26324c519119,0xd192464891405893,0x57a850748911a028,0xa806ec820804a80,0x280314b20991e244,0x264241909000035,0x3804ff1222593e89,0x64bc2412c8f24949,0x2849231389052271,0x20a42e2414452490,0x45408021440402a0,0x6322013214219c0b,0x50815a0a10a8408a,0x544500000d3e002,0x160160050232491,0x2469752438942487,0x187128321c698c31,0x99210cc2098c8c83,0x1fd6146494309a3d,0x424f740008a0c870,0x8009041008114023,0x2228000200040008,0x8a418fe82073408,0x1510582820420830,0x5902829148a20844,0x1441492050281490,0x2810476810482e81]:=by decide +kernel
theorem a13:Q 208 [0x2,0x152438920359c586,0x186184051e220c87,0x145b3e094d970800,0x978a85c609086616,0x1b80058613afc28a,0x44141200a4083f0a,0x4414135dd2085494,0x208ce8008337c240,0x248eaed8f4910426,0x4209041842a0b140,0x45abe12413f8cf7,0x4032824c84985e00,0x491d3e145220858a,0x282410610a82c500,0x1a9e12254219de82,0xc80fb4190920904,0xe842a48e8e4b61c9,0x4c8c504135fc0a49,0x29918b5df14104d5,0x76b7b51c0a9a5e4a,0x68788426ecff673a,0xc43299aecb231493,0x9d0a854b2f51f9c,0xfc00c84506b78439,0x44af08a290099,0x8628a4510000830,0x28dc00086b3854a,0xc506af80d576a7b5,0x1c0e5349c068b80d,0x70025e054404199,0xe90b88412050a000,0x40ad3f14020169bb,0x4e145105628a09a5,0xe10693a140308050,0x41aa12744144100a,0x54020b2950884510,0x5104000804020104,0xe5f0a2882b14504d,0x1f08345d0a883080,0x5041aa11f4414a80,0x5104020b29508845,0x1051040008040201,0x4e4f0a2882b1450,0x4d0f08341d0a8830,0x80610835422e8829,0x500a54020b288211,0x8a20a2080010080,0x40208d3c2a319106,0x7fa0895e39425319,0x408552a0b21500aa,0xca8a406038169205,0x292052aa8cbd256,0x923382cf7059dece,0x707904e60aa0aa08,0xfe9418ac8208208,0x20820820820959e1,0x45105337d141335c,0x204333d0a8830806,0x10835407e8829500,0xa542211051051040,0x40201008234f030,0xc4608d1204ce1,0xdb0990906520000c,0xc701d005001c3c00,0x87801500dd960bef,0x41008d0050063960,0x8d1220132120ce48,0x1c1c008380a8c,0x618500198e00340b,0xd30b20100aac804,0x2a150590a8021108,0x610420902ab2fd0,0x2100402010aaa6ff]:=by decide +kernel
theorem a14:Q 224 [0x1518ec8389d,0x412a7c73b1cca04,0x2a95059408055656,0xd89048af52924954,0xaa552555197a5694,0x5fd2e1f55c2ee0f5,0xd3f2e0739d34ab4a,0xa2b2aa0c69ead34d,0x22b41aaaaaaaab87,0x576db4db6d8e0dff,0x9b0d80bb6043021c,0x74d32cde1814f801,0xa00d837fc6082010,0x300a12834000a00a,0x40006000188c1bee,0x137bf48132106464,0x80001e7c028f8005,0x15031c1041008d0,0x50151b06fb84001,0x6440264241948000,0x1e5c028b848909bd,0xe904104b13924902,0x9249549214018c30,0x808d002a0639bcea,0x10ddf41420108100,0x5c62013214219a5f,0xa00000f1e0051c37,0x5c02c04045b65194,0x988e78709f88616e,0x7c2cc84984586192,0x1c612406e38b0e6d,0xfc3086d7e84369f1,0x90866141944b0fc2,0x42c309dfe18426e1,0xa00840000081c62,0x1320206118a20b0,0x5a0002000003bb80,0x12f00100d00201b8,0xe0018d011a023404,0x802808049200002,0x8000540097802854,0x63b20dbf41046817,0x5399408552a0b215,0x4080556565890a92,0xe05249028149029,0x554ede815424e810,0xa8c7641b6e8208d0,0x2ea732810aa54164,0x2a8100aacacb1209,0x702924aa0502920,0x52aa9d9d02a847d0,0x21518ec836bd0411,0xa05d4e6502154a82,0xc855020155959624,0x120e052490281495,0x40a5552b7a05508b,0xa0404520da741020,0xe68102a290408408,0x4182c814148a4510,0x4028828829205028,0x140a05028140823b]:=by decide +kernel
theorem a15:Q 240 [0x2a0b7b20e8f41,0x468175399408552,0xa0b2154080556564,0xae24120e05249028,0x149029554f6e8154,0x35e810a801ec83a1,0xd0411a05d4e65021,0x54a82c8550201559,0x59624120e052a924,0xa05240a5553d7a0,0x550d3a042a312494,0x1cfe8208d0293492,0xca042a8100aaca54,0x1642a89842261049,0x524902814aa40aa,0x41740a052aa9e9c0,0x91073ba340a951ca,0x122081052a0b2294,0x15203014aca7040,0xa052a95492a08ed0,0x2954a8ca841008d0,0x15d839bc0805d904,0x8337c68000022fc0,0xcf8d85781ab2c86,0x4acc2cd8b796c890,0x9c9b33344cb38944,0xb15e650999c3ea06,0x5e00a806ec82011b,0xa002d8402364c1,0x33816d20c8c14000,0x1d00500385c00c7,0x8cce2dec338dc422,0x5c2e6716dcde5bd8,0x67338844ae4f723e,0x1716f3219859aecb,0x2338fc9849627e14,0x71783e7b89dc1e0,0xa4e4370c38140540,0x2decb071ba011b00,0xa02a016f658399c2,0x4023601664120c85,0x3e38017f015,0x5bd9072fa08d02e,0xa732810aa0402ab2,0xb2ca9209070a92a9,0x2050a92a9554f7e8,0x1542ee854820908c,0xc50265404272ba24,0x1688a92495492493,0x81d205240a42a4ca,0x242727a080649392,0x2132116d1389c924,0x92a9254fa4ac7488,0x5e920a857209a129,0xae4740d43640d419,0x9e0555658d24120e,0x5235240a04d1523,0x51a6a63d02810a82,0xdec838fd05504681,0x7539940855020155,0x9589048385495490,0x2854954aaa7b740a,0xa16f4285416f641c,0x6e82a82340ba9cca,0x42a8100aacacb2a,0x48241c2a48142a4a,0xa5553d7a0550b3a1,0x42a0b6492838bd04,0x15468149a4965021,0x540805565130844a,0xb08248a924aa050a,0x815407e854aaa7a7]:=by decide +kernel
theorem a16:Q 256 [0x2,0xa31851400773800d,0x2a0610596502150,0x8542a0b2154ac22,0x10002a905c020008,0x1408001008042aaa,0x9f615886ec2b926,0xccc936d8563676fe,0xced7db21916c1216,0xd969903f3607615c,0xdb4c2ed3676fe048,0x8e62712239366741,0x19034c8171041e36,0x9309b4d9daf81223,0x983b3f130e2447b5,0xef6674119d86174c,0x80f1040e02a0b7b2,0xecf410468175399,0x408552a0b2154080,0x5565659524120e05,0x249028149029554a,0xde81543fe81001a8,0x2340031183b1c234,0x48132120c8c1d7e9,0x75b802800ffe,0x7dc00a818ecb05,0xf7a0804680280a81,0x8ecb0763a0804680,0x2c8b02184c848329,0x1d0003fb801ef0,0x1518ec83b1d0411a,0x5d4e6502056a96d,0x2a0b215408055656,0x589048381492a902,0xaba8549029554fde,0x81543ce850a8c764,0x1d7e8208d02ea732,0x8102b5676950590a,0xa0402ab2b2c48241,0xc0a49548155d40a4,0x814aaa7e740aa1df,0x40854630c2800eb7,0x1a058698590080,0x556402150a82c854,0x108840308215412,0x5520ba042008040,0x21554fbfb0af6c2b,0x9b6985db6988783a,0xbe6d83a9f0870764,0xc0b7808fb034c7d7,0x103ae003401b0757,0x8c02342010200a10,0x46a0324000280290,0x2a007b20ea74104,0x68175399408552a0,0xb215408055656589,0x483814954902814,0x9029554ade815439,0xe81006183a1c4001,0x6c6183a7c2364d81,0xd20c8c30747a800,0x2807cf0039fc073,0xb801c7002a063b2c,0x1d0e12a1008d0050,0x15031d960e9f0820,0x11a00b320132120c,0xa80000f8e006fc05,0x463b20e974a8411a,0x5d4e6502154a82c,0x8550201559596241,0x20e1524902854902,0x9554f7e815436e85]:=by decide +kernel
theorem a17:Q 272 [0x151904d03,0x50c91a1d5e8d0835,0x3c0aaa3704d62413,0x91a8d46a35026a35,0x248d4826f670988c,0xd94d95dfe2335c8e,0xdff6f7b71da8ef57,0x1713426c97643a6c,0x2669a69af4734d0a,0x8882681a84482342,0x1c81555148364924,0x8d49028d4867af84,0x2342002bb07ab89,0x90095090c54000a0,0x79f80150ae41342,0x535e9e81a8648234,0x20d3f02abb2c4824,0x1c0a492481409a3b,0x40a042a15c82684a,0x6bd1d0350c904684,0x1a6e1e7eaadb1209,0x70292481409a3b4,0x90281a5e7e080c19,0x5e6e69a09b4d20d2,0x68bcaaab4c104104,0x1041041041042a31,0xd90797a082793817,0x5399408552a0b215,0x4080556565890592,0xe05249028149029,0x5554ae815482e85d,0xb4d366761b0797ed,0x36383c7e6c19c046,0x44d3293e1843f006,0x482013c9c00a818c,0x4b078fa084c804a8,0x4832028001401c80,0x1556209a00340068,0x6224100c21c8171,0x5148364924826924,0x34b615c18ecae5b,0x3bdd6432346176a6,0x6c7615edb3c3f605,0x82f12f071859b5ee,0x4d0b7a298928911c,0x494c8475045eb0af,0x63857b678bec0b44,0x9783e17538562bbd,0xea753857496f624d,0x20b071c76d896d82,0xc905b75bc2ec482c,0x907024e241d48ad0,0x7e0b069113e174c3,0x677be1a6c70d9e1f,0x8977f8daf7a16f45,0x8e24a24470602177,0x3cc2a9906ea087e4,0x9b2d9e0fb3bfe619,0x1509c48316ceef59,0x206cc2e981d35288,0xb857b1d9def857b6,0x5a24bbbf0ba9d4e,0xa70ae9bde15d25bd,0x893482c1a71db624,0x1648381d896d82c9,0x5b75bc093890752,0x2b41782c1a442f81]:=by decide +kernel
theorem a18:Q 288 [0x68fc74fa789f7f,0x2245142a17d00880,0x699f6e2292042b8,0xd0c908159ccc859d,0x86843ebc5c2c90e2,0xfa7840128b242198,0x4131924010c284f1,0x94bc130978984a8,0x13249cce249cc92c,0xa399c4e30930b1df,0x2c4e249c4aa3c92d,0xfc243e0060190312,0x49410c1e3e4e0990,0x90670c4944e002a1,0xc00f7f008fe00499,0x44a4100c9cb32112,0xd665221321628927,0x249246a4bd749249,0x4fe9223ba0c8c492,0x50411a1f3e4e24b2,0x9c9ecb2314c86b7b,0x2c87cbe38a26110b,0x1bc909c24a48d4b9,0xf54ba9dd27c3a2db,0x923c8de804e90ca8,0x402542011a02bb07,0xcb8000b320116c24,0x315000022fc02338,0x986db4da910dda33,0x268ce88c656590c9,0x59812712139a6994,0xde8c0624ca2427c7,0xa08264ec96652213,0x21624e272492533a,0x495488be920c8c76,0x417de8208d02ea73,0x28106a541642a810,0x83559d9624120e05,0x2491a81490295554,0xbe81548ae8149944,0x84f874100c9d92cc,0xa442642c49c4e492,0x4aa4953e9113d241,0x518ec83dfd0411a3,0x9d8e6502154a82c8,0x3502015595b62412,0x2bd4a492052a9235,0x2aa95bd2aa911d03,0x2209508520555404,0x26f7740266bdbd03,0x50040a68aa2906c9,0x2492a924aa5a56b2,0x9e413456423db04,0xf129abf85c76d896,0x4fa248263db12893,0x8264e2704d145640,0x104f62f57c504c,0x8c1a2506897012e,0x1aaf85c424908d0,0xa00144b2bcdc4a05]:=by decide +kernel
theorem a19:Q 304 [0x6db,0x409f6101fc21c25d,0x34d887b0c21c1eaf,0x30b3605bc04c44d3,0x23fe1828f19d8fb4,0x5f0807e1087abbe,0x3de9fa00fb1d8610,0x87ffe17639dae1cd,0xe5b2dec4630b5df1,0xc46261244785000a,0x16ceaaf47b82a392,0x5c50e05932126c76,0x7d3a242634c608ce,0xcff7d19d14672585,0x18910bfbd1223985,0x5323bd413fadb625,0xccc8c360fe798593,0x926c760488e4d19,0xd19d0464904b0c09,0x91ce209dc0000031,0x402344813202670c,0x520c8c900169e000,0x280fdf004de02a31,0xd905f7a082340ba9,0xcca042a950590aa0,0x402ab2b2c48241c0,0xa492050292052aaa,0xd1d02a899d021512,0x20fdf468150e5091,0x941020a541642040,0x2a40602a608140a4,0x92052aa95bd2a08e,0xd02900ae484a8208,0xd02ec81a8d06a008,0x14d59624120e0524,0x9028149028134768,0x140ed26126666c76,0x180966164d8a004b,0x24c19c04640132cf,0xc412f825a4a23249,0x95911e920210001,0x8c20234481321421,0x909984624bf5d200,0x88700a7e009401,0x400214401950804a,0x850804207105a013,0x95c284620b140000,0x43f8024f120c0b7e,0xba28ad2911580b8c,0xc80b8ce301719596,0x411408b812510582,0x282d11450582d0ee,0x882c11520121244a,0x32a04ca80858920b,0x445492492437a40a,0x4814850c8c76417d,0xe8208d02ea732810,0xaa541642a8100aac,0xecb1209070292481,0x40a4814aaa86740a,0xa53740818bf1df6e,0x83ebd059308d0282,0xc168254208355902,0x9a8168160b083058,0x20b0524902814902,0x9555f9e815482e81]:=by decide +kernel
theorem a20:Q 320 [0x3615e,0x5b1213d85736c30b,0x3676fc9b16f12a62,0x4a244712d3257cab,0xf05de80572425410,0x468172468351a104,0x1814d5826b120907,0x291a92050268a92,0x50268ed02810150,0x16011a02a30000b3,0x58e04308b612188,0xca00000e8028012a,0xe00b9c000003108d,0x1204ce0430990906,0x4648000074014009,0x4f005be36a638402,0x726d007db3b1d009,0xcd306704cb216853,0x8c14309f985c94c9,0x47860b5e6d097d84,0x23f0870976a63eda,0x6174d8e0f6792605,0xbc04c40d324fc416,0x78936424d8ed9121,0x31a6304674ede8ce,0x8a3392c28c488610,0xe8911ac2a9926ea0,0xb1d6cf3999c20ff8,0x6c20ef30b26c7683,0x38244724d8e0488e,0x4d19d19d0464904b,0xc09925e20afc018,0xc70c11a24099,0x13386290640c900,0x16ee00028106f005,0x6e26666c76180966,0x164d8e0009649b10,0x259260ce02320099,0x6de20abc00c88338,0x840005006308c11a,0x240990a10c84cc23,0x1260be9000048b80,0x557004a00ace6642,0xcec34220ae2e1648,0x4016487184094592,0x10cc2098c9200861,0x487884a9e0064123,0x11803108dc13e3f,0x1382642419c31251,0x3800abf00413c025,0x380104f62808c094,0x5b17ffe28000094,0xd7a7817012e10b5f,0xf0b8849211a14002,0x89658238940bb33b,0xd840ff69b11808f,0x4d8e0f9f9260ce02,0x32069956e2127c4c,0xa6c43402734c19c1,0x4642d0371828605f,0x30b929920f0c14ba]:=by decide +kernel
theorem a21:Q 336 [0x6d8145b0,0x4b7940df245126d2,0xf7742e15e676d894,0x48af0b81c0e04167,0x24828820b3b1289,0x20e049c483810538,0xe88208c9f03b2fbf,0x338862b2dec30444,0xa037b7e1733a9186,0x108770ba9cc815aa,0xce15856155964626,0x1255c28005148ad3,0x7e15a463e0585144,0x158a282817840d42,0xa20c2c82ca308842,0x835482e854414a8,0x52a010594a84422,0x8828820004020100,0x829b7402542013d7,0xc001ec202e0002cc,0x8045b090c7050000,0x26bc018b802b18ec,0x2b4204e8209ebe05,0xd4e15a042a9504b6,0x15408055c5615ac4,0x8549070a9248140a,0x4814aaa9a740aa30,0xf428ca841008d015,0xd8403c000599008b,0x61218a8000022fc0,0x18380a8c764203e8,0x2a82340ba9cca042,0xa950590aa0402ab2,0xb2c48241c2a4aa48,0x142a4814aaa56f40,0xaa2ff42a40208491,0x28ca8132a0216248,0x4454924924930e90,0x292052052651213e,0x3d04032764b32910,0x990b1271392492a9,0x254fa4954895e920,0xa857209a129af4f4,0xd432411a1020f81,0x5559624120e05249,0x281345490281347,0x68140e6763b04c47,0xb3fdf605befc909e,0xc2ba71cce072b856,0xb3952590582ab24,0x82cec2bd856482c9,0x70af624164e2713,0xa915a5fc174eccec,0x765f7ec304404f0b,0x99d4ea732056ab3b,0x10ac20b2cec30840,0x3811898490702000,0x4522b4bb806917b8,0x42a318514007f78,0xd02a0610596502,0x15008542a0b21550,0x884000ab0bf00800,0x20502000402010aa,0xa96f25a094464921,0x292ce92d01ab2c84,0xd8e5912131a33908,0x4a2446925342dd20,0x31d907f3a082340b,0xb3282542083029ab,0x2c48241c0a492050,0x292052aac2bd0281]:=by decide +kernel
theorem a22:Q 352 [0x4248c091800000,0xe8740a9902814,0xb21b244a4804000,0xa1d02e643a0502c9,0x24920d641ac00931,0xc100983a1d02e640,0xa0502808a0509504,0xd05020a29040842,0x542855229144220a,0x20a49028105d40a4,0x8140a0414089041a,0x800000003509d4ee,0xc5439d0a85428192,0x10e7410468176050,0x40840105020acb12,0x8241c0a49205029,0x20502810482e8190,0x2920906b01306cee,0x77437f12f0b85145,0x36421be8208102e,0xc810950420081555,0x96242070292a9205,0x292052aa95bd028,0x1104101226a20809,0x106b0126300001d7,0x5d757dec8a28a28a,0x2882083500000003,0x50e874328510d702,0x8140c9086ba08234,0xb9200a042008281,0x565890482014902,0x9028149028140824,0x1740c8248241ac00,0x931c000cee77433f,0x6385c28a281b210c,0xf410408176412a08,0x408040aaacb12103,0x8149240a05255029,0x554ade8155020648,0x4a80280281072410,0x210950a155962412,0xe05249020ba8149,0x28140a044820d40,0x35000d40743a,0x194288638140a064,0x8431d0411a05d904,0x80500414082b2c4,0x824100a492050281,0x4814082810482e81]:=by decide +kernel
theorem a23:Q 368 [0x36d,0xb6c30db6243a1d11,0x27145188140b0a28,0xa450512708028544,0x1840308050050a8a,0x8020a4410422110,0xa2080010080411a,0x7c82490483580126,0x3130743a223fbb60,0x5028140c9088fa08,0x2043b81481095080,0x2150560415890483,0x8149240a05240a04,0x151a04188ba04618,0x1230da8c09186049,0x8c6b8000075d75d6,0x63b228a28a28b080,0x8d001a0024004920,0x143a054c8143a05,0x8400692000090300,0x312000e8740a9902,0x8140b249210c4835,0x80910699dcee887e,0x71e170a28a063b21,0x10f4104081703904,0xa8210040aaacb2a4,0x8241c0a492050292,0x52aa95bd0281101,0xc41010c400010f7,0x6a06a001a809d4,0xee2da883a150a85d,0xb02b2883e48a24da,0x54685d95076c0e04,0x905820c3bc9069db,0x3890512410703b1,0x2892082ee049c483,0x8105104187fe0610,0x480090300043df12,0xe8740a9902814,0xb0a00d068021ee0,0x35106a20d091a11,0xa8d4103500eba28a,0xc3bc11417411700,0x36004002153a4b29,0xd42a150b809b0100,0x1000004ea749650a,0x8542a16140024000,0x143a054c8740a05]:=by decide +kernel
theorem a24:Q 384 [0x271389d0e189,0x63c4924e8490e87,0x40a28a1902814948,0x18c006920d241,0xa1000268d000003a,0xe8a282c82282e822,0x9230c0c6061818c0,0xc3120000c69d4e8a,0x2a650a8542929000,0x31834034906920d,0x8008d000003ae8a,0x282c82282e822920,0x9c49249289519f58,0x465d1314f24975d1,0x458631f0b228aeba,0x28a4a08d081200c2,0x2ee00002753a28a9,0x9be854ea1630e023,0x420800a100084042,0xa7451532854ea149,0x482080080180c000,0x13a9d1454ca153a8,0x5d17fc30846897ec,0x345dc42345bc457f,0x8a3c2044ddd75d7,0x45159aec8a28a292,0x90416112f252082c,0x22de100004ea7451,0x532854ea14948208,0x459d1a4a34946841,0x248d48d75d145059,0x4505d0452520821,0x15f40d46928d4824,0x91a91aeba28a0b20,0x8a0ba08a4a410422,0xae81a8d251a12492,0x35235d7451416411,0x417411629e91a103,0x508a3a06a35146a2,0x9246a46a46a46bae,0x8a28228313f05d04,0x5252082113740d46,0x928d251a1049235d,0x7451416411417411,0x494820844bd0351a,0x4a34946841248d75,0xd14505904505d045]:=by decide +kernel
theorem a25:Q 400 [0x214800,0x6800040004800120,0xa1d02a640a1d02c,0x2090480482700090,0x743a054c814,0xa05852000108001,0x2000050e81532050,0xe81718f0c091b618,0xc6091818f0022bf8,0x75d75d145697b22,0x8a28b08400000048,0x48028740a990287,0x40b8c786048d8dc3,0x18c1a48c0c7818f0,0x24455f00ebaeba28,0xad1f645145161080,0x90090050e81,0x532050e81718f0c0,0x91b618c6091818f0,0x24479c00ebaeba28,0xad0f645145149482,0x8479d0351a4a349,0x46841248d48d75d1,0x4505904505d04585,0x84453e17458efe2,0x2c6ddd1614800680,0x488df810a0003402,0x4471c0001203a1d0,0x2ac40a1d02c29006,0x8023ae0035106a20,0xd081cc046800001d,0x745141c411417411,0x639e002446fc0048,0x8e3804e0228e0275,0x3a28ab142a8d7a16,0x148011bf068001a8,0x835106841039a340,0xeba28a0e20da,0xc11411636e8a2910,0x522a35e8a465a626,0x8544105a2082d105,0x2e34f4a8d14aaa8,0xa4410627e9104145,0x1451441051451041,0x75105105104924d2,0x4904a4a1c0924984,0xa1d028a28643a05]:=by decide +kernel
theorem a26:Q 416 [0x12ca84a801a80,0x5354a04a251280e,0x9b1df0008c7c2011,0x23708240a14000ca,0xe814020101221828,0x11f700107e94080,0x800808355468808,0x2802084120419da,0x400082e80402012,0x4940034031800d24,0xd06920d08008d001,0xa000eba28a0e20c8,0xbc17411494800018,0xc0341a4834906928,0x8d000001aeba28,0xa0b208a0ba08a020,0x81a0a11ef410b4a0,0x42042042913d321f,0x2a2084110522080,0x5205205020a48105,0xd40a050309221449,0x8498618513083610,0x2630e1d02815b1,0xec8143a0500d0042,0x10000840740a0558,0x8143a05d8c7b18f6,0x31c2493a131e24c7,0xb684927473c9262f,0xf8985d74517590bb,0x61d9145145d86068,0xc0c6001802586327,0x53a28a99520f42a1,0x6124024603031800,0x90000e8740a99028,0x9038149c488ffe24,0x18c924924124924e,0x840a1d0e8a28640a,0x5c0000025863074,0x3a054c88fb8140b8,0xc7b6063c0c7b18f0,0x370246063c0c7842,0x22ef8075d75d1456,0xbbe228a28b093082,0x401818c010800074,0x3a054c81447bc0b8,0x9270c09249249049,0x3a1028743a28a190,0x2816108000004800,0x143a054c8143a05]:=by decide +kernel
theorem a27:Q 432 [0x6a290,0x95042535020f4d20,0x8d084a850aa45228,0x844144549235026b,0xa85490281409a814,0x800828b0296052c0,0xa48c97c214160b58,0x49249209d090094,0x95c204002186008d,0x2106c2210027,0x50add7650a9d42a1,0x4927504ea2104824,0xc609108241263e1c,0x23526124c600003a,0xecb24f6e7b228a28,0xa28a01a82006a001,0x4d528128544a03a6,0x82c00247f080448d,0xc209028500032ba0,0x10080441040489a8,0x8202441ac0498c00,0x3501d75d75b7ec8a,0x28a28a2882080913,0x506c101a48835809,0x3180000ebaebadb7,0x6451451451441040,0x489a88202441ac04,0x98c0000d5d75d75b,0x5ec8a28a28a28021,0x8234046808d08a2,0x100680004ea14178,0xa153a8542f0e1840,0x675d1711648e28,0xb4bf40b92382d110,0xd00bc082c178140b,0xc0e0582c10016882,0x8a2b220b04160b05,0xa20b00b752288058,0x5a0c220848a2000,0x2ba2b22ba28a493a,0x9249389249249c48,0xd4900123025d75d7,0x4516164514514515,0x128a28a29128a451,0x49135221d0286451,0x43a05123f24430a2,0x4c24a24000430c24,0xc67c3a0502b67d90,0x28740bb18f618c60,0x91b18f0c091818f0,0x31e0488cbe01d775,0xb58a2b65d9145145]:=by decide +kernel
theorem a28:Q 448 [0x130000003a1d0,0xca140a05129f9ac9,0x4101326a2080910,0x6b0126300001d75d,0x75beec8a28a28a28,0x130106a0000001d0,0xe8650a0502893b80,0x4a7c294b8000,0x428490000051f030,0x4104023420253e10,0x50004900000517,0x4485297514042090,0x589c924814924001,0x4604201021008260,0x6c251e0000009400,0x8cf8249209020,0xb92089098082512,0x4234924933dc0c90,0x402040140411a000,0x412400003a00a0,0xcefc1000012817,0x6947a000025943c9,0xfc0a8093be10eac8,0x144612484685000a,0x250da7937b39d121,0x4a1d40b941288120,0x9c924814924a4ce8,0x546413425364fe8,0x1a8119208d084a81,0x2acb12090702924,0x81409a2a48140a04,0xa064849dd005046,0x81764100414282b2,0xc092090402902920,0x5029028140a04101,0xf8112126f41499c1,0xa844820420410082,0xa290100e45240a05,0x240a052040021860,0x2110809d42b7,0x9d942a750a859351,0x3510404882080910,0x6b0126300001d765,0xb5b77d9145145145]:=by decide +kernel
theorem a29:Q 464 [0x8209a824,0x49638826a0910131,0x37000d5d75d75c7e,0xc8a28a28a2c46a08,0x24a492bf8260e874,0x16f0a1d028144101,0x224afc4135048809,0x89781a8006aebaeb,0xae37645145145172,0x3504125b695be1b0,0x743a0b628a1d0281,0x46181236a34adc60,0x48da8c098f38006a,0xebaebae2f6451451,0x4514037242540d41,0x20e48234200a140,0xab2c4824100a4920,0x4d75029205028140,0xc924920824936cee,0x774abf6385c28a28,0x10a20244208040c0,0xa8508870a0074000,0x6da6db4d86004c2e,0x932cdf4195080468,0x402040140d84abc0,0x5c1250040008bf,0x305964325461765,0x90ca210949299c3e,0x901b208040802808,0x182400c100000e8,0x280e17036d86108,0x970bb4abf6184225,0xc2ec256708624f85,0x64626112e1400e77,0x953b83c4a0501208,0x402241685492552,0x492703a490290206,0xc84a9d0412a39d90,0x408280229556d890,0x95d4a492552a9549,0x54a8d969b082601d,0xe8c45140a05128f]:=by decide +kernel
theorem a30:Q 480 [0x4d64983c84986c9,0x2495fc24c9898bbc,0x92c7c4e8656eebae,0xbae6f2d8a28a28a2,0xc46a0824a492ff82,0x4c1d0e82de143a05,0x2cd66a208359a82,0x4497f8809101316f,0x35000d5d75d75cc,0xec8a28a28a2c46a0,0x824a492bf1260e87,0x416f0a1d02814410,0x1224afc40488098b,0x381a8006aebaebae,0x5f64514514514444,0xa29146a220251350,0x251451443a25ee1c,0xae28a1d028140452,0x12a00a0682850510,0x5a0848fd0a1548a4,0x4144220a20a40a40,0xa04175029028140a,0x41902340825be00,0xa0468504b9d0420,0x4ea7716d0a9d4,0x2a164468425de81a,0x829ca89135248d46,0xa48d49235d74565b,0x4505d0450450209,0x6f880412e7100114,0x7000006a13a9dc5b,0x42a96ba150b2212d,0xf46840d414539489,0xa9246a491a8d491a,0xeba2b2d836b04504,0x5045db02b296be40,0xa28936951a176541,0xd8905820c4fc9169,0xdb60490512410760,0x4944904177024a20,0x920e051041967e06,0x4364912920866c2e,0x770b99cee1451649,0x24920260866cee77,0xb99c2e145164d60,0x924904820274d9dc,0xeeb5e2de170a28b1,0x1a82092924b1e098,0x3a1d05bc28740a05]:=by decide +kernel
theorem a31:Q 496 [0x9288,0x2034913510404883,0x58093180000ebaeb,0xaebf645145145146,0x181a48c36a302461,0x812631ae00001d75,0xd75d6ec8a28a28a2,0x88209a8244d44101,0x220d6024c600003a,0xebaeba9d91451451,0x4512452493590482,0x498be9891a8743a0,0xb785028140b359a8,0x820d60244d441ac0,0x488358093180000e,0xbaebae9f64514514,0x5144106b01226a20,0xd602441ac0498c00,0x75d75d74bb228a,0x28a28b11a0080d00,0x252498bc9040e874,0x16f0a1d028144104,0x489317104048835,0x809318d40003aeba,0xeba3d91451451451,0x41ac0489a882024,0x41ac0498c000075d,0x75d743b228a28a28,0xa30c09186d46048c,0x3024c635c000350e,0xbaebae7f64514514,0x514034dc90950350,0x4683b206a00a1415,0x9634904834a8c029,0x1a9204d750291a81,0x46a04d1da04210a5,0x24983c121330743a,0xb7a61e1d0281603,0x604a48269b3b85c5,0xbc2e770a28b01b20,0x8949209249a1c1d0,0xe82de143a0502c1a,0xc04c924934d9dcee,0x7716f0b85145920d,0x60264924921274d9,0xdcee7716f0b85145]:=by decide +kernel
theorem a32:Q 512 [0x192c0acb2089a1,0xa82c21a0048a892,0x413a820a5015013d,0x4a09a044a6cd1d02,0xd408372411a1095,0x20559624120a152,0x4902853454902814,0xa0690983c82a301,0xd26c4c109834834d,0x2a8ac26082082083,0x33f041041041a406,0x80c19666e09a0ca,0xaa0aa0cb3e90506,0x2820820820820820,0x820ec13c82613c84,0x7922890457856b2c,0x13c4a049152bb04f,0x609928920a6f03b1,0x28920a6ddc093890,0x7028834a8f032731,0x490d9249a4873b85,0xc2e76fe770a28b24,0x924524997cc4c124,0x333b9dc2e76be170,0xa28b11a0080d0025,0x24997c9040e87416,0xf0a1d02814410404,0x8932f10404883580,0x93181a8003aebaeb,0xb3d9145145145c00,0xd80110a9d2594ea1,0x50a85c26c2000400,0x13a9d25942a150,0xa85925924c7d49ca,0x10489b102304243a,0x1d02ebd8740a059c,0xa904993841083980,0xd4441cc089cc0000,0x75d14515ded57451,0x45164931f9244dc1,0x9848743a05d7b15,0x770281672a41263e,0x10420e6035110730,0x227300001d745145,0x77b56d628a28a24a,0x2080d244d4410122,0xd6024c600003aeb,0xaebb1d9145145145]:=by decide +kernel
theorem a33:Q 528 [0x2080006a2534,0x7684a80006b2814d,0x404b081a8146a124,0x9d42800512876502,0x9aa1400d40035408,0x142a0ba050a82285,0x42a0a0005610246e,0x10490002a0008a41,0x341468284a8a408,0x42546855048a2110,0x5105220a48140a48,0x105204045212a081,0x41a0a2904084154,0x26fe9148a2882914,0x9029205248037642,0x6ce8208d02ec8254,0x200aa81056589048,0x20149240a05240a5,0x502a905d02049af8,0x85766eefbf15d14,0x5cb2cb2488210535,0x744a45200249209d,0x2536f024824d60,0x8208013ae773b99d,0x367c2e1451442001,0x35f108002750afa7,0x650aa6ae8542c808,0x7010e086421821c1,0x4224c9c4bbe0863,0xae0061801d75d75e,0x2f88a28a28a2c011,0xa1040421208042a7,0x51c50a9d42a166b0,0x8726a0870410c808,0x70410889b12e7821,0x8e3800e60075d75d,0x787e228a28a28a01,0xa04202011a104110,0x8809d4282f142a75,0xa859010e021c10c,0x84304382084498f8,0x96fc10c6fc00c300,0x3aebaebbdf114514,0x5145186048c36a30,0x24618c6091ae1a80,0x75d75d773b228a,0x28a28b8211841052,0xa6e69e05c0468461,0x414a9b9a38156ab,0xb88d4b5f2923c6bc,0x914c69285a42385a,0x4854035280e66e85]:=by decide +kernel
theorem a34:Q 544 [0x48210c40,0x4c9a88431013a883,0x5809318006a03aeb,0xaec09f111cf3c514,0x5144104d41226a20,0x9a82441ac0498c00,0x75d75d80fb228a,0x28a28b35835809d6,0x6b04218809124c1e,0x624c6001a80ebaeb,0xb017c4473c714514,0x59ac1ac04c360826,0xa09124bfe624c600,0x3aebaec03f1145,0x1451450240210a23,0x6208d024efe4c093,0x1e773ba00fa76f85,0xc28a2c8249351249,0xafc1ac8358012638,0x24866773ba75f9fe,0xf85c28a28c302461,0xb5181230c63048d7,0xebaebafef64,0x5145145150418682,0x8469b9d3a023418,0x6234109aba153684,0x6108f211ef245043,0x484692761692154a,0xa73e039cba144843,0x8009087248049a88,0x13aecee7712f4e3,0xf0b8514590493512,0x906b013201b3b9d,0xd387d8e170a28a15,0x1b21387415410205,0xd99412a08408040a,0xaacb121038149240,0xa05240a5552b7a05,0x201a6e484a8d082,0x34102ec81a8d06a0,0xa04159624120d2a,0x300a49204d750292,0x5026a04d1da041a,0x11484a8212a040a0,0xb05a0a5ee132250a,0x9a9148a210288268,0xa9246a0502920502,0x68ed026a04410810,0x4209844200013a9d,0x7ebb28542a150a02,0x29095040d050a0a2,0x9040842542855145,0x2288441441492050,0x20ba9205028107a6,0x1249048829220248,0x84104921524ea492]:=by decide +kernel
theorem a35:Q 560 [0x90,0x4218809935104048,0x835809318006a03a,0xebaec25f111d09c5,0x145144104d41226a,0x20809106b0126300,0x1d75d7611ec8a2,0x8a28a2c908124b00,0x9ac19dceea63eaab,0xe170a28b20924920,0xd641ac00931c1098,0x1d0e8a0feed8140a,0x5186048c36a3024,0x618c6091ae00001d,0x75d7610ec8a28a28,0xa2a0830c46820854,0xda0234186820850e,0xa118423c8481d0a0,0x86908d24ec2d242a,0x95505c0740f42c82,0x421c9fbc8431210e,0x490431ff126b06b0,0x275d9dcee79ea03,0xe170a28a20820244,0xd44101220d6024c6,0x3aebaec1fd91,0x4514514590492090,0x6b01306cee774fff,0x6385c28a2cfdc000,0x432110c20042a760,0xceca150a8553ef10,0x4204108261108000,0x4ea760beca150a85,0x42a398427de04a06,0xb2814d4254000350,0x2875012c206a051a,0x8492750a00144a1d,0x96090c9a89358091,0x4009d73b9dcce9f,0x3e170a28b2082026,0x41351013209891a8,0x18603aebae8a2c0,0xdd9145145d86048d,0xb0da824618c630c0,0x91ae01d75d745160,0x5ec8a28a2ac80000,0x94d1dad2ca800009,0x4d7a7e025c047dc0,0xa0309242301cf7d0,0xa00144a25967ae05]:=by decide +kernel
theorem a36:Q 576 [0x2041a8060a8,0xc1a8100342a6c59c,0xf2810c073c740068,0x24d8424c3e404324,0x249211a49240342b,0x182039e78268203,0x4dc6cd0550547483,0x4c8bdb6a82082083,0x5b04104104151820,0x2290950425408151,0x48204212a042a914,0x8a21028829240a05,0x292050281044940,0x1a00900106a020,0x8009d4ee1516d3a8,0x5428c2b080468402,0xa3b81b2c254100a6,0x4023424086128238,0x3a00028de24a000,0x6800410400206a48,0xd00000d7451412d8,0x2e822822c8358354,0x10820809106b3121,0x300001d765b58acb,0x628a28a28b99db04,0xc47b4ebf605cddc9,0x70b8574edb0af62,0x482c1cab3b0af615,0x920b241c08af6241,0x64838127120e0456,0xa305834d19f028a4,0x51a8a9cfa291054d,0xbd1050a882914882,0xb4415257441545f,0x4510514414414414,0x4144145144144144,0x1441441441441441,0xa406080e26080e72,0xe09a0cdbc151aa0a,0xa0a8e9068af44f04,0x151820a8c1041041,0x41074c6edb54bf6,0x2559827964484c69,0x2bc9625122348975,0x28a511d6c1309e15,0xeda71fb54bd124d7,0xde17615d3b615e24,0x1609208af6d896d8,0x2c905b781d890592,0xb6ddc0938907520,0xb069a1fe04034dc9,0x950411a08172405,0x66a34200a0415962,0x4120d2a300a48d48,0x1350292050281347,0x681904d441293209,0x3bf101320d66246a,0x6180ebaeba28b0,0xa76451451718f0c0,0x91b618c609186318,0xc30246b8075d75d1,0x4584fb228a28ab0a,0xeaae8000d0253561,0x5cedc768000094d7,0xa7817012e10c83c0,0xa0309242301d0dd0,0xa00144a259685e05]:=by decide +kernel
theorem a37:R 592 12 (p [0x12341425,0x4104682f77c10410,0x423a546b20712012,0x4105249020ba8149,0x28140823b40812a,0xc13950000129af6f,0x5800000e9aee025c,0x2a05542492b4ced,0xa00144a1595a605,0x123414009400682,0x88050000129a3b44,0x401401042090208,0xed02000417402010,0xca6988071444a92,0x532204950154ab3b,0x80a5602815476811,0x18b249b49b132534,0xc4100c20a2105302,0x4028154760154aa,0xd300a950328a2099,0x10000248a02a2a70,0x4e9468324916a52b,0x89924c0c07120c9a,0x3a038188c92201c,0x514e69468324914d,0x51324920336924da,0x30980c94d3100e2,0x8a734a2a494c881c,0x2bd6152498109d6e,0x389930301c4e069,0x51c0519488c101cf,0x7c13413411182a82,0xa3a415676088c104,0x1041041041041040,0x34d2520823414252,0x5234200a34141128,0x844109d6c0289490,0x281490268ed02900,0x69b1212a08d05089,0x4684a82802a2901,0xa54601c12409a3b4,0xa48146a54d1bc10,0x1832cf5c19419415,0x415411dd20a0c504,0x1041041041041041])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27))))) (A (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=h7 B p10u2d2 p10u2d3 604 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d2 i n:=d1 Cp10u2d3.safe ok
theorem a0:Q 0 [0x265,0x624924a2b3929148,0xda8abe8828527125,0x926d65956936b2ca,0xb51650cd9651b596,0x57b6d0c925764930,0xa46d27d846648a49,0x36a36da88248368a,0x8928da4da8824db6,0x8add1b6d0fb920a2,0xdaea20da2a6562b,0x32aba254f4aa28a8,0xe8a472691050ab3c,0x566ca36b2ca49b2c,0xa2cab51b59655a8b,0x2926cb2b3f57a8ac,0xd159acd24d663359,0x8a8da8da8db694fd,0x106d151451b6d441,0x44145144146db455,0xe8db687bd10532b1,0x2492514dc948a441,0x46a36a29793892c9,0x36b2cab49b59655a,0x8b2866cb2bdb4964,0x92bb24985423325d,0x46d27d249b51449b,0x6d0da24a20936da3,0xa746d26db4a4e8db,0x6857c9051b51b532,0xb1db147d2b9145f2,0x451250f42ec733ad,0x659ccaf6d25eb596,0x55a4b2866cb3bdde,0xedb1289f70badd6a,0x36da507d6ec4da89,0x36da1b27122eb6d1,0xcfa36da157c0a656,0x24924a27f929148d,0xa954414293892c92,0xcab49b59655a8b28,0x66cb28dacb2bdb71,0x2492498523693ec2,0x3324524945146d26,0xd44124146db51049,0xb6d20fa36da1e724,0x1441b4546db49ee9,0x958ed913bf139d2b,0x92289050bb1cce65,0x5bad6595eb2ceb59,0x655a4b2866cb3b6f,0x57bb1289f70badd6,0xec4a24838126db49,0xbf81b4546db49075,0xb6905d1b6d0efe05,0x32b124925135c948,0xa44142a36a549c49,0x649655a4dacb2ad4,0x594336595edb8924,0x924c2a119922a369,0x3e924a28a20922a3,0x6936a24936da4af4,0x6db429e48a8da4da,0x9958ed9133f131d2,0xbad4aa28925fa576,0x399ccab75acb3ad6,0x595edb892ca19b2c,0xedbddeeb77a4a27d,0xd03d6eb75bad2512,0x6dd6a36da4b7d693,0x6eb49b6d257a36da,0x147d6a4c94f0324f,0xda497247921c8fea,0x8b691dd5237919d5,0x81c0ed49da2b368c,0x5d9652645fb52645,0x7b607033dc0c5b48,0x9f03223fa93b5db4,0x5b487f690dedb6d2,0x1786c84f68b6907e,0xd20bfac903f1f480,0xf68ffc7ee3ef547c,0xea8f7c7aea8f3fdc,0x7d66d67d25da3c76,0x59b59498efd966df,0x7df576935d8edfd1,0xd7db6db6da3a7b47,0x3f68e5edb44be13f,0x9bda00f1c78e1c6,0xfe3771b78d9c6be3,0x571a78d1c67e3371,0x978c9c63e3171591,0x878c1c5fe2f71778,0xb9c5be2d71678b1c,0x57e2b71578a9c53e,0x2974cac56628f450,0xa1d14889fd2a889d,0xd2a889bd2ab3c566,0xca2cab51b59655a8,0xdacb2926cb2926cb,0x28acd159ace06926,0xb319acc66b35dacc,0x4ce8a28da8da8da8,0xda8da8da8da8da8d,0xa8db6897d1b51b6d,0x12ba36da00749893,0xc66247b447e237b5,0x51988bd51138cc43,0xea8a33b6db6d10ba,0x4ed107a4c12ecb29,0x3159b46768cc6620,0x71987fc66cb198b6,0xdb687ded0f7daeda,0x2da1e7b43bf68b68,0x6c3ae1cf49b21c7c,0x6061bfb436e1afb5,0x50d3867d50cb863d,0x581e30366d65264b,0xb430ecb293c52617,0xf659b6076c0e0617,0x78185bfd0b3db6da,0x15fb42af6db6853e,0xd0a384fc26f6da12,0xf093847c22e10f08,0x383fc1ee0ef07383,0x7c1ae0cf06382fc1,0x6e0af053827c12e2,0xb208f04381fc0ee0,0x6f033817c0ae04f0,0x2380fc06e02f4cac,0x76c804f9600fa551,0x44805d0bb1cce655,0xbad65956936b2c92,0xca19b2cedb12bb5e,0x9289f70bb136eb49,0x44907024dbad2712,0x2eb6d007a36da007]:=by decide +kernel
theorem a1:Q 16 [0x1eb27df2,0xdfa7d7b4f9e7c7b4,0xf7e7b73d7aa7a73c,0xfaa2fa5bf59b59f4,0xb76b29334fb2cdbe,0xdbe9e5d76935d96f,0xfd16db4f1f6db6bb,0x68b6da787b462e77,0xf3bbda2170c3829e,0xd147a151e8c7640e,0xde8208ece05de8f5,0x5a3d568f50b68bb1,0xdeab47abdb686ad1,0x6e38acb1209f70a9,0x249d42a485493f48,0xbe9269304fa1532b,0x1249251d7c948a46,0xd475744e9e852712,0x5925956936b2cab5,0xcd964924926148d,0xa4fb08cc91492514,0x51b49b5174915125,0x1b49b51149b6d187,0xa36da20f245245b4,0x507470a86462b339,0xfa0737411cbc20d1,0xc9c0ab349fa71f09,0x3493b4e2e1269276,0x9c3c7a92769c1d67,0x8acd94c801a49b2c,0x8c50cd9652cd2cd6,0x6331635996dd662a,0x48669268d42a19a1,0x9a1524d263074934,0x9825d0a3314dfe83,0x19b26f7c4666ef19,0x9b9cdbe3304dae6c,0xf045199b1ec63335,0xfd8c666b7b526097,0x3579a9c678dac8cd,0x9b65ce3334fb2cdb,0x88cc6633198ccb5e,0x3314663319ba3314,0x6628cc8ae3bf17fa,0x6563b64697d6a347,0xe48a24142ec73399,0x56eb59657b6f6f5a,0xcb2ad259433659de,0xdbb1289f70bb1289,0x20e175bad26d46db,0x4d0e4836bb85b452,0x7120eb6d17ba36da,0x8fc0e6763bdc67f,0xdeed8cefb2cc1648,0xaf0bbdc71deb2cec,0x77acb399defa4bde,0xb2cec49656633659,0xd6ef49b77a4fb6b2,0xf0be8bbdb762576b,0x327d5db2f0bb12bb,0x5992eaeddc293891,0x740fd177acc67030,0x43e1532b1db2337e,0x5ad466745120a176,0x399ccab75acb2add,0x6b2caf6d7192ca19,0xb2cedbdb4944fb85,0xdb5bad251241c293,0x89075b6913c9b51b,0x4906d175b6997d1b,0x6d03fe0733b1dee1,0x5ef76c657d9660b2,0x45785defa5bdeb2c,0xec77acb399deef59,0x67624b2b319b2ceb,0x77a4dbbd27db4c9f,0x85f45db7b692bb59,0x93eaed9785d89599,0x2ee149c48ba07e91,0x1d66338181df0a4b,0x24e249264724931f,0x924acc170aec931b,0xc262f24525778e24,0xb24b2492c95db2c9,0x38c2cacc66cb30da,0xcb24facb2492bb24,0x95dacedf6119922a,0xec524985670da4db,0xba48b0930da4db0,0x8a4fabb16bacc670,0x3103922c2335db2e,0x116d14323106270a,0xaccc3e8185d04106,0x8c1e051ee38849b2,0xcacf159b29900349,0x365918a6458d9655,0xa3d568f50ced3038,0x17d152cd2cd676fa,0xb319acc549249a55,0xa921524d262cf43,0x34987fd0a4b24e24,0x925ff2492fb924ac,0xc17097bc909c2bb2,0x4bce4aef1c496496,0x49f495db2c938c2c,0xacc66cb24facb249,0x2bb2495dc2b327d5,0xdb2c926159c23327,0xd86d26d84984664f,0xabb1dbc36936aecb,0xbeb319c0c2ee4fb0,0xaed676fa13f4265d,0x7f4265cff4119971,0xc66cb098beb2fd67,0xdb7d2dffa332db96,0xbfd159f7d65fbeb2,0xc6633f7d198cc66e,0xfa28cfd198be86d9,0x65a719b2c662e676,0x38b3f857bddb165f,0x65982c915e177b8e,0x3b1deb2ce677bbd6,0x59d892cacc66cb3a,0xddeeb77ab3f6d2c7,0xef76d895dacc9f57,0x6cbd895992ee149c,0x48ba07e8ebd66338,0x185bf0a9958ed916,0x1f2d6a2bfa289050,0xbb1cce655bad6595,0x6eb59657b692c965,0xcd9676db5bbd251,0x3ee175b6928920e0,0x49c483adb487e4da,0x8da48368badb4aee,0x8db6817f029958ed,0xad4ae456fc914482,0x85d8e675acb2bdb7,0x1ccaf6d25eb59655,0xa4b2866cb3addeed,0xb1289f70a4dbad24,0x1b5dc0da2eb6d26d,0x44906d77024e241d,0x6da43746db40af81]:=by decide +kernel
theorem a2:Q 32 [0x312fd25e65567,0x5b8cffadc2b54bdb,0x952551f6aa1f0a2b,0x1733b153fe3857ee,0xc9e7d936e9772426,0x967487e176390dec,0xb399c4bc7d7659d8,0x92c9cfcddecb3b6c,0x4991cc3e484cbfe5,0xd7c2ec4955c9770a,0x4e245c49f2038ddc,0x51e2470df843f0a9,0x958ec94cf6e48a24,0x142ec7339956eb59,0x657b696f5acb2ad2,0x59433659db5bbdd8,0x944fb85d89449070,0x3add6936a36920da,0xee06d149c483adb4,0x6de8db6841f0219f,0x5918ab8ef719fd5a,0x15568551b6a9dc0a,0xa8a1918a9bf1d929,0x9ed41046a55d1fe0,0x5d8e65215d96420b,0xc064b47cf65918a6,0x41b9d9651a5f19dd,0x6241213c2a2c3a2b,0x7a2b3a2a3a34a6ee,0xa14a2e2a48544971,0xff8d9d08fc36e0ff,0x42a97d952be2a4f5,0x23a8fd46ea2f513a,0x87d42ea0f1540eca,0x7ff14fbe29ef4f3a,0x77d37e9af4b7a57d,0x20e94f47ba2fc544,0xbe28676502e7c765,0x93b7e275f64e6e6d,0xf659337995cc7e61,0x72fb973cb2e293fc,0x9de4d71499e48f1f,0xb8d7c50e2370d783,0xdc04e2a6563b649d,0xf4ada8a24142ec73,0x39956eb59655bad6,0x595edb892ca19b2c,0xedb6b77a4a27dc2e,0xdadd6da9d7251241,0xc09389075b691dc9,0xb51b4906d175b6a7,0x3d1b6d077e042beb,0x20d571dee15ab42a,0xad0aa36d4e381551,0x42a31f71d904dfa5,0x6d411bca3bc0ba9c,0xca042a950590aa04,0x2ab2b2c48241c2a,0x492050a92152aa91,0xbd2aa839d029958a,0xcd36e8a4d7a2964c,0x268828559e2b3651,0x657289ebd965628b,0x28e5ecb28dacb293,0x4f8e28acd159acd2,0xcd76b34cfacc66b3,0x15145147268da8da,0x9974c7a20a20a28a,0x36a36a20a24671f3,0x8d1d11989fc45e88,0x288226f10fa20da2,0x857d641aab20bf42,0xaad0aab42a95b530,0xe055450a8c52fe97,0x7412de82c984d1a0,0x505e20b6502154a8,0x2c85502106ab2816,0x8160b08305971c16,0xa492350292152aa,0x8cfd2aa889d0299e,0x5958924a59c9495f,0x4aba53c95ca2922d,0xf945793892c92ca2,0x5927a765958a2ca3,0x6bb2ca4a3e389249,0x24c2a12f7922b857,0x64a4fc9251451049,0x287a36936a4dd25e,0x892882492fc7be3d,0x746d26d493a47d11,0x3b869c33e4805d11,0x37a36aa917473e22,0xb09a43c13520e8ff,0x47b826a3bc13511e,0x130504e09e7cece7,0x4f3939b3d1ce2e20,0x8ac11598bcc1edb6,0x58ac504104105d04,0x546f8a08208a086d,0x1ae8cf0443e08a15,0xf59dee15ab42aad0,0xaa56d4638542a31f,0x71d9045fa08245bf,0x28afd8e6502154a8,0x2c85502015595962,0x41213c2a492350a9,0x2152aa8f3d2aa865,0xd0bbdd8ef76b7229,0xfd44fec897d9660b,0x2511f85defb7bd8e,0xf77be96f624e2b31,0x9e38edb12bb5993e,0xaed9785d6ef7d443,0xeb77a4dab3b52687,0xfc2fa2ec4acc9770,0xa4e245d03f466eb3,0x19c0c19f85dee573,0x390efb21bf6433ec,0xb3059213c2eb77bb,0xdb50bfbd2576b349,0x93eaed97bdf6f799,0xdeef59677a4b2b3b,0x59676f76f495993e,0xe17d17625664bb85,0x27122e81fa32f59d,0xb03063e1532b1db2,0x42beb5213ed423e4,0x8a24142ec732bdb6,0x87ad6595692ca19b,0x2cedaddeda83fd89,0x44fb85d89b51241b,0x5dc2eb75a4da8db6,0xa0df0b68a4e241d6,0xda32746db417f811,0xe8547a007b2082f4,0x10482702ef47abdb,0x503e3d56849a76d7,0x77bbd5edb435eda5,0xb1eab45a03973ade,0xac4826dc2a5ea49d,0x42fa2a485493f463,0xead4982dd0a9945b,0xdb240beb52bad480,0xfb500e8a24142ef7,0x339956af6da192ca,0x19b2cedaddeeb77b,0x69ffc944fb85d6eb,0x75badb4fee4a2483,0x8526dd6920da2eb6,0xd18b936a36da7efd,0x6da7e746db415f85]:=by decide +kernel
theorem a3:Q 48 [0x206a02504763512,0x8200210950128235,0x404a3512c0351,0x2a018490944a01ae,0x9ae95bd914535d14,0x51454130808c0340,0x350950000128d501,0x2e035128d42484a8,0x600944a6ba6ba56,0x764514514514d755,0x20d408018046b2ac,0xfc020d0083509502,0x23500021012812,0xc035080612404a04,0xa01ae9ae957d9145,0x35d1451450584810,0xd49248109240208,0x20900d2492428a8b,0xa557645145151745,0x1451408909414100,0x6240895040842580,0xc05453040a0411da,0x5028140a49240ba,0x54f645141b582e82,0x2822a0809411d8d4,0x128210950128235,0x4a100b371a8961,0x354034030928589,0x44a01ae9ae951d91,0x4514514514501148,0x1a84a82290550408,0x42544245228a20a4,0x920502902ee4d914,0x504505d045067ee0,0x448112a0b3741089,0x5021004140c054,0x53040a05028140a0,0x411da481493aedac,0x8a2dab2f75d14514,0x5410000128d50950,0x128d5012e0351,0x2e59384909500c4b,0x29ae9ae93fd91451,0x4514514592c36490,0x4593881180c54031,0x514823b948061055,0x69c820a418018411,0x4d0800000baefab,0x1ff7114575d14514,0x5410128d40010950,0x128d400100b0f1a8,0x9601aa01a0184909,0x6535d35d277b228a,0x28a28a28a04484a8,0x28031208112a042,0x12a90180a9820502,0x8ed249028140a05,0x205d273b228a0ba0,0xac5c114114089058,0x7a044a8212208100,0xa0082a20602a6081,0x40a4920411da0502,0x810476814ebb6b22,0x8aebb6ac1c514514,0x16fd2dec8281d041,0x2bca45c0bbdcca64,0x7abd6591ea640cd9,0x655bbdf55fead1ef,0xaaf7568f55a06693,0x577815515658904f,0xb854924aa15242a4,0x9fa38f49349849d0,0xb95cfeab7c2aad0a,0xa56bdaacf0aa5638,0x55239d57eab705bf,0x4b7b29fd04ffa9bd,0x3ee87a82473817d1,0x76390eeb100347df,0x2d96c62b106f7c71,0x596241213c2a4923,0x50a9215129c81e38,0x7424f0e3847d0b99,0xd8e15fbb27bf659a,0x5fc915e177b8e399,0xd6b2cef7d557e677,0xbbd659d892cacc66,0xcb3b7bb7a4acc9f7,0xbe8baddefaaa7d6,0xef495daced49aa7c,0x9f576cbc2fa2ec4a,0xcc9770a4e245d03f,0x46feb319c0c22f85]:=by decide +kernel
theorem a4:Q 64 [0x2080608680,0x61041001a01821a0,0x184104bb71aa0434,0x3882e9d4a806807,0x2a11a49d75d74cae,0xc8a28a28a28a2c90,0x1403054701512ede,0x24548a8324060381,0x6082b9f80c0411dc,0x6020a8e0208ee03,0x8144104772406605,0x19323a3aefa5bf57,0x5e28aeba28a28a02,0x8106a0420ba7410,0x2154084084084410,0x573e15442a8220a4,0xa052408293ae8a2,0x8cd914514575d145,0xc2b0808d03503501,0x1a0c3410468412e5,0xf20b87416ee92492,0x490a2bae991d975d,0x14514514541061a0,0x82118d5011a0c341,0x4231aa1184b8fc8,0x2dfd4a16de908d4a,0x3494aa575d75d31,0xfb228a28a28a28b2,0x906a0400c0225008,0x34020d425408008d,0x4000840012c03508,0x24a500000514d74c,0x6ec8a29ae8a28a2e,0xd92e5f25c7e40a28,0x9054b81db120b049,0x753b03b028820ec,0x928920e04944124,0x1c0baeaed914575d,0x1451451450104170,0xe82dfd0408d50201,0x40840844108220a4,0x4100a40a40a48140,0xa0502eba28a33645,0x15d74514514520d5,0x105bba0b6f4104a8,0x23b0aa042a950476,0x1540805569c54110,0x4a66040292a92a92,0xa92493ae8a2fac8a,0x2bae8a28a2a29140,0x850b08234144152a,0x28200c2142d10510,0x4028820a8c028820,0x144104761108a288,0x202ae989d9556,0xce28aaba28a28a0b,0x49104234209220a4,0x9104244040209241,0x214545d30fb228a2,0x8a8ba28a28a82858,0xd5041061a10b50b1,0xaa0820c34b5f1aa0,0xa164a0c352a01a4a,0x501a4ebaeba61764,0x514514514516480a,0x962096be10520210,0x6084106030100c0,0x4030100a20823b10,0x4c0a200003aefb8f,0xab5714575d145145,0x41000d010950004a,0x3501012c12c5a781,0xa842540348012894,0xd74d74b0ec8a28a2,0x8a28a2aa41a81003,0x8d6559f8041a01,0x6a12a0011a80400,0x80025806a1049012,0x8001ae9ae95fd914,0x535d14514592c364,0x9045a7881180c540,0x31514823b9480615,0x6400c1483042a882,0x6840a4001d77d5a3,0xfa4b14575d145145]:=by decide +kernel
theorem a5:Q 80 [0x196e8a29105220a6,0x5782ca745327d148,0x820b44105a20a4aa,0xa8a4410582e91451,0x45105104164ba20a,0x20a28bae8a28cf11,0x4519b23dd745142a,0x3585100064380c7f,0x1030ea010a85416,0x98542b085610a84a,0xaa825400a80a80eb,0xa28a28b6b228aeba,0x28a02210035008d4,0x163b808100100108,0xa4aaa0141005020b,0x4c200020135d1451,0x9b228a6ba6ba28b0,0xa28a4504c6f00a34,0x2b5058ce8830806,0x100a551050495542,0x20144100a2082d30,0x804020105a6eba2,0x8a3364515d745145,0x158be9b058ae0b13,0xc1623b0fc161bb0b,0xc1613b6c160fb6c1,0x60baa0aa082082c0,0xf041603bae8a29a7,0xd914575d1450a834,0x92504105ffa0810a,0xa042a810aa5494a9,0x2950820955524927,0x5db57ee28b6e228a,0xeba28a8200300042,0x5404a35000404a17,0xde25806a12425128,0x944b2af7c035d35d,0x34bb228a6ba28a28,0xaa906a0400c02359,0x567e01068041a84a,0x810011a800200096,0x1a840309200000d,0x74d74d1ec8a29ae8,0xa28a28941b22002f,0xbc0010215008542a,0x8ec2a0100aad380,0x800814c015095542,0x48000075db57cfef,0x6c515d74514514e7,0x2830b04d0655ef82,0x682a82ab4c15411d,0xa0c1041041041041,0x4105d74d0ec8a28,0xa2bae8a2ca41a806,0x8ec1a8106a00346,0x84086820810d021a,0x1c417ae80692423,0x49211a48515d74cf,0xec8a2bae8a28a2a0,0x6a0182a304340304,0x20810800d00c1043,0x4030820806354086,0x807105e7a9500d4a,0x8069211a49d75d74,0xceec8a28a28a28a2,0x8082042f5d02105e,0x7a0810aa04204204,0x22085510aa0aa20a,0x40a05020a493ae8a,0x28cd914514575d14,0x5410128128d40400,0x6800251a80809609,0x62f1c0d500e54801,0x2894d74d74cdec8a,0x28a28a28a2aa41a8,0x100300894020d008,0x350950200d402004,0x12c03508248000,0x35d35d333b228a6,0xba28a28b2586c803,0x9045e3881180c540,0x31514823b9480615,0x603041483042a882,0x53a100001d77d5df,0xfae314575d145145]:=by decide +kernel
theorem a6:Q 96 [0x14ca080c195b8e09,0xa09a0aa0aa08ee90,0x5569820820820820,0x8208208edd74e1ec,0x8a2bae8a28a2cdfd,0x2c005b6fdb6e0b4,0x417010582e028170,0x18002d1051451058,0x20b00b4a805a2010,0x5a55105a28bae8a2,0xacf114559b6bdd74,0x514516195139c308,0x2db4e216cf885061,0xb2e8a6c168304770,0xa0c20c11dc283058,0x20b10804100b00b4,0x182c185b6020c021,0x60108375d14549b,0x228aeba28a28a4eb,0x2827510824c6091a,0x92352751a9201275,0xc2d8f009263d5b,0xe0125565bc20985,0x8be480000eba28b2,0xb5fcdfec8a2bae8a,0x280b505041a4e820,0x4204204221148829,0x2015756810aab38,0x740855249275d145,0x19b2336bb8a2bae8,0xa293a93a8d416b78,0xd402351a82d67069,0x3a92b50406a78063,0xd5a3e02a35246a48,0xd4200262b800001d,0x75d74514def88a2b,0xae8a2808034141a2,0xe82042046a0b4d02,0x10211042052a8220,0xa48148140a041f5a,0x50293ae8a28cd91,0x4519b57dd7451616,0xab83502350085eb8,0x41b0c20353c1a08,0xd0f00341e10cdf8,0x4333c20c8701313c,0x28aeba28a6e,0xf64515d745140410,0x1a8202040040046a,0x108800021500a08,0x28108000804d745,0x1466c8a29ae9ae8a,0x293a93aa046a010b,0xd7008349240d401a,0x8200d491a92631a8,0x406a0c6988e06a17,0x9e00d46aebaeba28,0xa6e764515d74514c,0x6d4731b4fcc6d376,0x97ea633198da4e63,0x68fb45da1fa98d9e,0xece731eacc731b27,0xd8fec6f61fafff55,0xd3baebae8a29b7d9,0x145145010400d41a,0xa040040040046a8,0x800028029508200a,0x40008041699ae8a,0x28cd914535d14514,0x5010408683a0433f,0xd067ba0150502102,0x11042a8820141105,0x205028140a050281,0x40a4eba28a336451,0x4515d745175d41d4,0x167783ab39c13416,0x9ea0b4d504105505,0x84ea820820820bae,0x8a29b1d914575d14,0x5d75075059be0eac,0xd704d05a7a82d354,0x154104160faa0820,0x82082eba28a6bf64,0x515d745175d41d41,0x66783ab31c1d4169,0xea0b4f5055055059,0x7e0820820820bae8,0xa29add914575d145]:=by decide +kernel
theorem a7:Q 112 [0x60420102100,0x360e870000008000,0x9d4eac45153a8542,0xa727e09248240806,0xe482080610492403,0x49214525d2591452,0x5d14514525c8e064,0x82010201a02004a0,0x2080000940940,0x4ea753228a9d42a1,0x538ff0400004a35d,0x9d0e80000946ae7f,0x73ba01cdfa1d4861,0x2425403004a2575d,0x75d3afb228a28a28,0xae6771b818208201,0xe7f08204001000,0x2753a991454ea150,0xa9cbf2912a041a01,0x68041a0106c0420,0x303595cee01a010,0x80025806a1049000,0x6ba6ba75764514,0xd745145140c90737,0xa00a08112ec80041,0x596049081c0a40a4,0x8140a40a0502ebb6,0xb228aeba28a28b6b,0x87d224925399c948,0xa46d4e5f45cae812,0x4925136a46b288a3,0x314924926148da4f,0xb08cd0a4928a28da,0x4da8ba48a8928da4,0xda88a4da8db6883f,0xd727fae47b5c7ee3,0x7b5519aae2f71382,0x2fb6db6dae1ff6d4,0x9bad9b4565dbedbe,0x8cc663365fa2db6d,0xb6daeda2db6da2da,0x1bb4e0ee17353a12,0xa006a001a9aa912a,0x4383c023595c0e0,0x10a8046aa8ee6fe0,0x12c206a10490004,0xa01ae9adff3a3b22,0x8a6ba28a28a90010,0x5014a0212aa02940,0x502c02c16a249049,0x5092052552491745,0x1566c8a2a2df745d,0x14514501bde01a0b,0x2a01a000211,0x84030100c040310,0xb69c20170e00010a,0x9d429cfd942a750a,0x85275d5bce4ea492,0x21048d493193a93a,0x8275108246a498c6,0xa036eb93a8d656e3,0x93ab6de185b3e4c3,0xa90c00b7f0c31a8d,0x5d75d74514e6ec8a,0x28a28a2806a0801a,0x80a50250a89402c0,0x1b2f08046a10481,0x4a800100cad30080,0x4d74514e5ec8a29a,0xe8a29addfa650406,0xcadd704d04d0550,0x550477482ab4c104,0x1041047608208208,0x2eba71f64515d745,0x14516994101832b7,0x3c13413415415411,0xdd20aad304104104,0x10410411d820bae9,0xc5d914575d145145]:=by decide +kernel
theorem a8:Q 128 [0x2290950041a0a20b,0x4106cba043d5d229,0x1051088288290290,0x28140823b48140a0,0x4174f5ec8a282e82,0x282282f4f4694734,0x894022500895428,0x1a8128341488442,0x29b0829524d81280,0x4a28a6baab228a6,0xba28a28b24054053,0xd1c179fc4f378814,0x545419302c10582f,0x2480e05180c04179,0x7c06038144104772,0x391c882ebbe96c5,0x17d793bae8a28a2c,0xa61ce491e3f23c5e,0x4a4168c06538105a,0xe2a0c9816ac94c9,0x4e05c94e05e058ad,0xd74517d64515d745,0x145164b0e7299208,0xf0f12908c0652018,0x5072054110aa2522,0x53a102900015baef,0xb6bf4b628aeba28a,0x28b4bc1c101832bb,0xfc194760ca0d20d2,0xa0d81e082082082,0x3b0410411dbae9e5,0xd914575d145145a5,0xdee080c195dde0ca,0x3b0650690690506c,0x70410411d820820,0x8208edd74f1ec8a2,0xbae8a28a284ddce0,0x88c195dbe0ca0ca3,0xb045608ac141b2fc,0x1041041047608208,0x23b75d3c3b228aeb,0xa28a28aa4a801a80,0x680a9948042a0114,0xaad3008540215804,0x12c0150824800003,0x5d35dafeb228a6ba,0x28a28b25221b2530,0x482581192512491d,0x9f1000090001d0e8,0x75b8c70a1d028164,0xa443641041009044,0x10420436173b9d5f,0xb1c2e770a28a24a2,0x1b24820440902104,0xb06a04800924d087,0x43a1d4e31c28740a,0x59acd649248499a,0xcd64767c92424c01,0xcd74b35926b2e257,0xff2627475d75d75f,0xba7cedf88a28a28a,0x2810a21108201030,0x2a14221c0b000a40,0x4ea74bac45153a85,0x42a7638f42a06c83,0xafd0417a05de8f55,0xa3d568f76411b6a1,0x6817d1565890bdc2,0xa492750a9249fa45,0xf5ea17d75bfaeafb,0x5d4ee9fb5574bab6,0x86d517df6df6d0db,0x3eda935fbfa2b36f,0xb6fabb49da1bf45b,0x6db6db5db45b6db4,0xfcee8f3bbda1bb45]:=by decide +kernel
theorem a9:Q 144 [0x2994101832b,0xfbc1941341541541,0x1dd20aad30410410,0x410411d820820bae,0xa07d914575d14514,0x510108040c06a004,0x81fce20a4012c084,0x103f3c0004a00025,0x4ea7516f0a9d42a1,0x50aa20251a8946b2,0xbefc051fce80946a,0x251acafdf0149aca,0x2163789500c4a807,0x2bf1d2128944a259,0x5f6e6ba6ba817645,0x14514514515528d4,0x8e40225008954a5,0x35068940504089,0xa1052a404a00129a,0xe9aeaac8a29ae8a2,0x8a2aa44a81003008,0xd657df89411d8340,0x20d4089502006011,0xacafdf1282250089,0x54004b00d4209200,0xd74d7501ec8a2,0x9ae8a28a2d328203,0x657eb823b941941,0xa419411dd20cac67,0x410410410410410,0x4175d403b228aeba,0x28a28b4bf3c10183,0x2bf1c19413415415,0x411dd20aad304104,0x760820820820820b,0xae9ffd914575d145,0x145a6504060cafbf,0x6504d0550550477,0x482ab4c104104104,0x11d82082082eba7f,0x764515d745145142,0x7282230657db8268,0x2682a82a82ab4c11,0xd8ac104104104104,0x10411d82eba7ef64,0x515d74514516534c,0x4100c2a42904a442,0x80502a8ec02a955,0xa6019480502a8ec4,0x129c881480004d57,0x7d6557d78a2aae8a,0x28a2c7d3823b8730,0xc39806139ca6991,0xf3e23e1df2ef7f11,0xece2190410b15c41,0x1e0fa101dee000ee,0x775d75d3ef96c515,0xd74514516530e681,0x340801a044aa3e,0x7d1a0a0434006828,0xf1f51369d89e9240,0x34b974900d248462,0x8aeba7d764515d74,0x514515530e681003,0x894022551f2e80,0x94102501412c7878,0x8588e254030a5484,0xa2512894094d74d7,0x4f9ec8a29ae8a28a,0x280df1e0321cbabb,0xbe5d406f877bf80c,0x872eaf6f97579bbc,0x5dcded9f61fca037,0x7fae3e172caedf75,0xd75d3e3b228a28a2,0x8aa98f7740801804,0x6b2bbbc022554c7b,0x3a0400c023595ede,0x2504022550410b0d,0xc20a548094002535,0xd35d3dfb228a6ba2,0x8a28b4bd9c101832,0xbd7c1941a41a4141,0xb0bc104104760820,0x823b0410411dbae9,0xedd914575d145145]:=by decide +kernel
theorem a10:Q 160 [0x7394134194196,0x11e09a0aad305505,0x5047683047608208,0x20820820820baea1,0xfd914514575d145f,0x427eb2c27e84e10f,0xe823383fb6e0efcb,0x837822fbecf9d97e,0xdbebc9fd19b6bd91,0xebb1797efbefa33a,0x98cc66cba9fbe8cc,0x663376a6efa28cfd,0x198be9ec661b3dc1,0x9fd154a50e694086,0x820a994a0452a8ed,0x2295676810aa040,0x2a8ee521054c4154,0xa94a949249275df6,0xbfeb228aeba28a2,0x8b25201b25210929,0x8494892482bc904,0xf804104718452093,0x3b9dc2e43be173b8,0x5145843a477210e9,0x8210c4e449cd3048,0x2b88fb10422021c1,0x378448f1f821643,0x8000028aeba28a86,0xf65d7451451610e6,0xa208fb1043087351,0x209e23ec410821cb,0x3f9a8817c3ac80b,0x80e3c5e0858fe010,0xc001d75d745150ce,0xc8a28a28a2d30470,0x4060cb03f06504d0,0x550550477482ab4c,0x1041047608208208,0x2082eba85f64515d,0x745145176ca06f94,0xbf245120a3702b2,0xc0e250248295d81d,0x812510490703b128,0x920e049c4838175d,0x5db228aeba28a28a,0x28a2912210275603,0xe8405d04104a8408,0x412b10552555807a,0x4aa4aa4924eba28b,0xedeed9f3bae8a28a,0x2a06a00004212a02,0x51acb007000404b0,0xd44a8072bffc248,0x4a251289657fb806,0xba6ba85764514d74,0x5145155225408018,0x46b2acfc020d008,0x350225408018046b,0x2c01c02150089500,0x3512c03508248012,0x800d74d7509ec8a2,0x9ae8a28a2d328203,0x6580382683282a8,0x32b4c11dd20cac77,0x410410410410476,0x820baea11d91457,0x5d145145a6504060,0xcafff04d04d05505,0x569823ba4155a608,0x208208208208ec10,0x4175d41fb228aeba,0x28a28a7394185826,0x832bfdc134154155,0xa60aa08ed0608208,0x208208ec10410417,0x5d41bb228a28aeba,0x28a84a801aca000a,0x9128042a0114aad3,0x854021540012c0,0x1508248000035d36,0xd7eb228a6ba28a28,0xb35a5a7359ad3042,0x189a8266b4cd64d4,0x41012007351acafe,0xf9a8949d448f0f80,0x93180000ebaebb2d,0xad05e4b145145145]:=by decide +kernel
theorem a11:Q 176 [0x128961042006a,0x1aa9411d854021,0x512823b0a8046aab,0x4c160b003d5e1008,0xd4209200094035d3,0x623e9a7c4514d745,0x1451514882806882,0x91511745228d4414,0xaa2954522082d14a,0xa20a20a20a20a20a,0x20a28a28a20a28a2,0x8a20a28baea67d91,0x4514575d14514501,0x1484a80341452081,0x84a8112a28a4510,0x8828829240a48140,0x82ea65d914506d60,0x8a08a0c43f994101,0x832acfc194194154,0x15411dd20aad3041,0x410410410410417,0x5d4c7b228a1bb58a,0x28a2a40b45146a29,0x20a208cc505a28a,0x44148a351051a882,0x8d4416882c168163,0x3058cc16e82c5451,0x451051051041887a,0x2082ea20a28a20a2,0xa20a20a2082eaa6,0x8ce20e09b0ff04d0,0x4d9ffa8c1159633b,0x413417a7bb1c666b,0x77c114d87b823304,0x66335466e8cc5041,0x419fb82ec3bdd04,0x504104504360bb0e,0x792594c9641218e2,0x46410530420aa01,0x8a8062a019480610,0x551d882684000075,0xdf59f61be28aeba2,0x8a28b1451441050b,0xf59086ba092091a1,0x248d14545d4bfb22,0x8a8c33d174514514,0x940351000001a20,0x806104004a10a11,0x808542a752eeca1,0x53a854293a93a824,0x42091a924c31c9d4,0xc9d44a4ea09d44,0x2fe1048d65108d49,0x498c0018603ae8a,0x2baea5bd91451451,0x45441a8006808200,0x6a02000351035082,0x48d00034004535dc,0x9b208a0ba08a0cff,0xe522540304760068,0x104301c25d020d40,0x836020068060a8c0,0xd0208603853a042,0xa81109f5204e827a,0x3c4195e924846924,0x9275d75d453e228a,0xeba28a28b480c151,0x80c101c2dc134185,0x7834c07c154179fd,0x20b6fd94e0820820,0xd6c104104104175d,0x44fe228aeba28a28,0xb020185282180e12,0xe821000d00c29410,0xc070a7410901701a,0x79bc4db764fa4846,0x94a806a552c2e11e,0x93aebaea25f11450,0x9c21c51451625014,0x20211b14480509f0,0xa009148246841234,0x5151741788a2a307,0xf45d145145a40608,0xe12e0a8c0609a09,0xa0aa0ab00f05e5f4,0x82ab25c104104104,0x1041ad82082eba88,0x7c5976b145145145]:=by decide +kernel
theorem a12:Q 192 [0x73500384312c,0xd44d441aca25244d,0x44101220d6024c60,0x3aebaebaea8dd,0x9145145145473084,0x6dc0946b2a12a000,0x1a8946a809610351,0x28d424908d46bc01,0x2894d74d7545ec8a,0x28a28a29b1a72633,0xe4ea0064ea252750,0x488412359413a884,0x1235244235241263,0x618028aebaeba,0xa276451451451544,0x1042520341042040,0x398349d4a2521c65,0xd4a355289758c7a4,0x924ebaebaa076427,0x1871451451459acd,0x46a038bfcd46b2c5,0xde6a2527594c1040,0x4ca406007086259a,0x8949d448f8798931,0x80000ebaebaeba9f,0xfc45145145175803,0xea038b7eb2c59f59,0x758afa8f50190e5d,0x65d40704f7f3bdfd,0xd9ee87d5a3e03018,0x8e172caebaeba9f7,0xc451451451504086,0x820800c10c068210,0xbf4030a591574038,0x8345d201a4a54034,0x2352c2e29e93aeba,0xea7bd914509c51c5,0x145166b087227f35,0x12c218966a2021c1,0x42210c10c062084,0x47d821c10b43c00c,0x3000a2baebaea79d,0x9145145145410000,0x425404b280809609,0x644dc0d4212a01a4,0x944a6ba6ba9df6,0x45145145145164b2,0x580c90489b894846,0x31500c545208ee5,0x20185592910520c0,0xc2a882684000075,0xdf625fee228aeba2,0x8a28b4ca080c1956,0x7e0ca09a0aa0aa08,0xee90556982082082,0x820820820baea75,0xd914575d14514592,0x5a652a5a47710403,0x14a0a411514ca442,0x80502a8ec02a955,0xa62904769500a055,0x1d882644000055df,0x595624e28aaba28a,0x28a25947614a0012,0x820092d210a40940,0x50014c0150824800,0x35d35df7114535,0xd1451459acd44106,0xb012007350038431,0x2cd44d4412ca0910,0x6b0126300001d75d,0x75d7537ec8a28a28,0xa2f4c24920922020,0x820923524900d214,0x545d4dbb228a8ba2,0x8a28a8c41d040003,0x54254001aca80961,0x35128d424908d44,0x5c012894d74d7535,0xec8a28a28a29b0ff]:=by decide +kernel
theorem a13:Q 208 [0xa406080d67e080,0xc134134154154151,0xd20abeb041041041,0x4104104175d553b,0x2cbb58a28a28a29c,0xe504d0650658a782,0x682ab4c15415411d,0xa0c1041041041041,0x4105d7553ec8a28,0xa2bae8a2fa13f427,0x5b65fa138a3fa08c,0xe19edb1637eb2fdf,0x6df597e8cdbeed5f,0x5d8b6d0fdf597efa,0xcb198cc66ed4fdf4,0x663319bb5377d146,0x7e8cc5f4363391f9,0xee46fe8a21b249d3,0x82728401c12021c4,0xa021a8086a2425d8,0x5cee25e917e173b8,0x5145939a6530074a,0x8e532489fc9d3464,0xa559253302c180ca,0x551dc0652acee032,0x9c082c1547724985,0x60b9302f475df497,0xec89c515d7451451,0x7a61248235240201,0x412484692490a2a,0x2eaa5d914545d145,0x14514500301a8c2a,0x4108201842734840,0x6852829057423e7,0xe60d4f4924234924,0x93ae8a2a9ff11457,0x5d14514512896021,0x35940010215008,0x544a08ec2a010aa8,0x1029802a1049000,0x6ba6dafd2d8a29,0xae8a28a2c92d3295,0x2d23b88201841442,0x52a8a6084100a055,0x1d80552ab4c02950,0xa0551d882644001,0x3002aefacab21f14,0x555d14514512ca3b,0xa5025046a250049,0x690800c0940504a3,0x50f97806a2540309,0x2128944a2500d74d,0x754df88a29ae8a28,0xa2a08000212a0000,0x80946a25806a2540,0x3092128944a2500d,0x74d754cec8a29ae8,0xa28a2ca63de8208e,0x614a62bea34031a8,0xe00e82084080731,0x2d3f528948721752,0x8d54a25d641e9249,0x3aebaea97d909c81,0xc5145145146a038f,0xfcd46b2c7de6a252,0x7594c7bc42189a82,0x64d441012247c7c0,0x498c000075d75d75,0xd52be228a28a28a8,0x2180d041001a043,0x4031aa0820185288,0xf3a01c41a6e900d2,0x52a01a11a96171df,0x49d75d7549ec8a28,0x4e3ae28a28b239f3,0x50439638f086259a,0x88430430188236f0,0x88430438208447d8,0x21c10b4bc00c3000,0xa2baebaea91d9145,0x1451454101aca021,0x2a006a251a808096,0x9646fc0d44a84a8,0x690025129ae9aea,0x8fd9145145145145]:=by decide +kernel
theorem a14:Q 224 [0x5243064cf25736,0x58cb8269a6d349b4,0x834aaa820823b041,0x756082082082eba,0x28aaff65d7451451,0x4001ca6941041441,0x42054cc154a8069,0xd5a5452950aead34,0x9249d77db5facfb2,0xd7145145145a7559,0xfd3ac93d521abacb,0xad34ab4ab4abaab4,0xaad3a55d670eaaaa,0xaaaaaebaebb5abdd,0x9145145145011a0a,0x84a812014104110,0x920520402ab4d021,0x555a6810aa49240b,0xa28a336419678228,0x2e822eba83a83283,0x2c63c1341d5a60ea,0xea0aa0aa0aa08ed,0x504104104175d145,0x577b228aeba28a15,0x576402682095b522,0xfb2095080cd0b68a,0x81c0fb2df408f4d9,0x6ba041a81009b2cf,0x5962413ed32c702a,0x492555750a92152a,0x955657e85564be5b,0x9dbfa1304d8c3826,0x82682ab795bfbe83,0xe82faff6d49b5ded,0x1655e0fa0fabb49a,0xed972a794faa2820,0x82082eca5dd04504,0x10450436086e51f2,0x87045008344a08ec,0x1a0112c969400606,0xb2c5bc09405000fa,0x7806a100c24a5000,0xd74d755cf884e4,0xfe6ba28a28b4ca08,0xd460cb17f04d065,0x6905504774832b5,0xbc105460820823b0,0x4104104175d56fe2,0xcb93bbae8a28a2a9,0x411d834020d00836,0x4b4a003035962ce0,0x4a028007bbc03508,0x248094000d74d755,0xaf88a29ae8a28a2d,0x3282030658bb8328,0xec1941a419411dd2,0xcad670410410410,0x411d820820baeab3,0xd914575d14514501,0x1484a8212a044a8a,0x41021095022548a4,0x5108820149205028,0x149028105d563b22,0x8a0ba08a08a0c9be,0x4a50905302904403,0x102500829810d429,0x267106a204350e87,0x416c497f0a1d0281,0x54a0012801002900,0x10d029100342092,0xd64d7552d8a,0x29ae8a28a2ca5042,0x9414810a6040840d,0x32570a99649e14a1,0x22099100001577d,0x2dab3b714555d145,0x14594c960324e699,0x22af202e1af29047,0x71580c565208ee2b,0x810582ab4e520c92,0x5329c0b564a64a70,0x2e4c0bd1d77d923f,0xaaaf14575d145145]:=by decide +kernel
theorem a15:R 240 1 (p [0x11a0a12a,0x840820828819802,0x810083ab40805020,0x105a6924902e8a2f,0xac832df05d045045])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=h7 B p10u2d1 p10u2d2 241 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d1 i n:=d1 Cp10u2d2.safe ok
theorem a0:Q 0 [0x3d3ff,0xf4fded3ef3e7b551,0x9ab686cf7cf5fdb6,0xdb6d3cff526eba1d,0xbedbe8cc67686fd3,0xddb6db6da1bb4376,0xdb686ed0dbae877b,0x228aeba28a28a78e,0x77f29dbaa3bb1ca7,0x5e74e6ca73e6aa69,0xcbaad3b5d67b38f9,0x5d66bac3670f2bac,0xd7586cdfe5759bba,0x4cd95266df6349ba,0xe866da6db6923db0,0x8e69a6bacd759aeb,0x35d6eba28a1cec8a,0x2bae8a28a29b3b4c,0xd7cd5cd3cd1ccfcc,0xdccbcc9da663e62f,0xf375987fcdd660ff,0x32ff2f72eff99739,0x6f96bbaca7dd64de,0xeb75bae8a286fb22,0x8aeba28aa9b4f209,0xa59e086cd2c70410,0x41a6d06d0437695f,0x821b49da6bae93d8,0x6c1a7d5410410410,0xd821b0436086c365,0x6e082eba1aec8a2b,0xaebae8a28a2d3cd2,0x7be4abe93df34f25,0x4f482330693ddaeb,0xa6da1d36d0e93dc0,0xfdb4a7e90dd27bf4,0x3749ee93d86e9a7d,0x658ce9a7d658cfda,0x5d7433d914514575,0xd145145579a7904d,0x2970410436694782,0xd36836821b49821,0xb49943da6bac1a69,0x3d86fd5410410d82,0x1b0410410436086d,0xd7431d914575d145,0x145145a79a4f60a8,0xe93df34f24ff4823,0x304664ef6bae9b68,0x74db49ee07eda4df,0x486e93dfa1ba4f74,0xd349ec37eb2c674d,0x3e8cfda5d742fd91,0x4514575d145145f4,0x27e84c99fd0992ff,0xa08cc119b2c264af,0xeb2edf6df493fd19,0xda48e330dda47fef,0xacbf7d658cc367bf,0x7d198cc661bf4363,0x3f4661bf436eba16,0xec8a2bae8a28a28a,0x2d8ce63323704763,0x322f54e644ea82a8,0x3ab1990fdaeb19da,0xadaae2ec633b611d,0x50d8ccf6a86c667b,0x5466a8cc661b3daa,0xaaaae2d555d742bd,0x914514575d145145,0x54da7904d2170410,0x4366907820d36826,0x821b49821b49903d,0xa6bac1a41a410dd2,0x7bf5504361b04104,0x10436086dd7423d9,0x14575d1451451455,0x4da79043608ec134,0x7fc1041069b410d9,0xaeb04d75821b49da,0x6bac10dd27b06906,0x9f550436086c10d8,0x6c10d82082eba10e,0xc8a2baebae8a28a2,0xaa6fa1304d1f7041,0x41043668f7fb682,0x1b3410dfb69aeb04,0x366bac1f5960fa33,0x5410dfa7b0410d82,0x1b0d820821b0436e,0xba0fec8a2bae8a28,0xa2baeaa68cc79c11,0xdf047609a3ae0820,0x8e78233b6d1c735d,0x609a086d2769aeb1,0x99ed53d823304663,0x35716086c10d8208,0x21b0d820bae83bb2,0x28a28aeba28a28aa,0x9be84c1346fc1041,0x410d823bf6d04d0,0x437eda6bac10dfa3,0x6e0fa0fa335410df,0xa7b0410410436086,0xc10d86dd7417d914,0x575d14514514554d,0xa7904d1af0469c11,0xd820820d36826da3,0x3e6bac10da4ed35d,0x60d349ed53d834fa,0xa821b04360820820,0x86c36eba0aec8a2b,0xae8a28a28a28cbb2,0x31f88c38bf8bb8b7,0x8b38af8ab8a78a38,0x9f89b8978a24f888,0xfb222ec88792c41c,0x3fd9643df10ef643,0x9c37d96435c33c31,0xc2fc2dc2bc29c27c,0x25c508f08707f077,0x6f7419c505f0570,0x4f1411c0fc0dc0bc,0x9c07c05c03c01c5]:=by decide +kernel
theorem a1:Q 16 [0xa79e546,0x7ba7964fa4119ae3,0xd27be690dc0dc1e9,0xb693dc0fd3af34fa,0x693dd349efd19d21,0xba4f67b6ffa43749,0xefd658cc378b6f7a,0x69f467ed2eba30ec,0x8a2c27b77bae8a28,0xa2b73b6f80c77c86,0xc0655fc86c06a36d,0x70d80c77c80db3f9,0x519ef901b23f2036,0xf5bfe406abfc80f,0x94a742f3f73a7347,0xe79e7909933917f3,0xc84c79c27c8a2bae,0x8bfb228aeba28a28,0xaa9b4f26b5786c10,0x41369b413410d9ad,0x8e086d2769a67e0d,0x2086e93d834faa82,0x820821b0436086c,0x10d820bae8bbb228,0xaebaeba28a28bcb5,0xfca3be4f6032af34,0x3728ecd0dca3be65,0x6b7e4066b5786cd9,0x4d979019aa6f2a83,0x9a93e84e7df299b9,0xa59fc9539bc84ce6,0x690b9a3fe68fb9a3,0xae69aebaeba2dec8,0xa2bae8a28a2b53b4,0xfb4bb47b43b3fb3b,0xb37b33b2fb2bb27b,0x23b1fb0bb03adbac,0xbaaba77a4ba0f9f3,0x9cf99794b93f92f9,0x138df8d7baebae8b,0x3b228a28a28aa9b4,0xf209ac7e68ec3609,0xb4f209a086d26086,0xd26c6f69a64e0d20,0xd2086e93dfaa8208,0x21b04361b62f0410,0x410436086dd7457d,0x914575d145145145,0xa589cd1d827b3546,0x86cd1d821b34774,0xcac3e080c19585cd,0x1d86cd341a4194d4,0xe7a5555a60820820,0x82082082082ebaeb,0xa2aec8a2bae8a28a,0x2aa68cd83c13581c,0x134d5af518ced04d,0x51fd05c6669cb82,0x1b357fc119823319,0xaa33658cd7dc1041,0x473c10d821b5ef5,0xe70410436086dd74,0x53d914575d145145,0x5df5d741ae79a3b0,0x4f668ec10d9a3b04,0x3668ece72ae3adf9,0xb2adb9a69ab5ea35,0x8f54d54d47741aaa,0xb4c1041041075608,0x208208228aeba28e,0xc8a2bae8a28a2c0f,0x9a4f7cd21be569cf,0x6b3f4f2b2f482335,0x8f81a9f9ee9b4668,0xdf03f4ddcbfe9a69,0xa7d658ce90dd27b3,0xdac3d21ba4f7e86c,0x661bc5abfd34fa33,0xf6975d127c451613,0xd5ddd7451451406a,0xdea8ef9567e406ab,0xf680d55f9a6d56d0,0xd80dd76d0c36a9e0,0x375daa8e9375c0d4,0xfcf76a4e068cf03b,0x5265ef6db43b6da1,0xdb6db6db6db6bae8,0xa288fb228aeba28a,0x28aa9b4f209aa6e0,0x86cd52f0da938208,0x26d36a4dd61b0436,0x93b4d2ef06904374,0x9ec36a3e0d3eaa08,0x2086c10436086c10,0xd821b0da8b820bae,0x88bb228aebaeba28,0xa28b2a87aa3b81cb,0x680cd9541cd94d56,0xd3dcaeb35d61b4ff,0x95d6686e575da934,0x9bac369345f81db2,0xfcedb6876db6da69,0xaeb34d34d75db5da,0xc43c9628aeba28a2,0x8aaa7bd3c826a778,0x21b3539c10d9a9be,0x1b4d704d19c0c149,0xa4dd61bb5265ce0d,0x2086e93d821ba4f6,0x1b4cff550436086c,0x10d821b0da638208,0x21b0436086c10d86,0xd2fdd7441d914575,0xd1451451454b74af,0x3da5386d27d25c36,0x91e90e8fe8ee8de8,0xce1b45f3cf36f2df,0xd9ec367b45724fc,0x586c3689e1b0d86c,0x3688eeba1fec8a2b,0xae8a28a2c0d0fe91,0xdc0d0de0685e9342,0x741f49d282e83819,0xee06eb4986e06ebf,0x4370375c0e069381,0xa4dd61bf6c65ae93,0x81a4e07ed8d2693f,0x527ea4dd7503d01c,0x3df114575d145145]:=by decide +kernel
theorem a2:R 32 2 (p [0xe3ee2ee1f4f2,0xaf2ccead2a9ce07c,0xab03552de07ed8cd,0x7d50df2f0f4377f5,0x437cbbbbaddbd50d,0xf2eb54367376775b,0xafab4ab4fb635555,0x5555575d19765d5d,0xd3c515d745145179,0x7473db9fca3b3437,0x28ecd7370db97ca3,0xb35c9e51db8fb8bb,0x87f2036cf36565f6,0xb765736561f365e5,0x59cd953dd2bd0dcf,0xfe5357379e79099c,0xcd34d34d35d75d74,0x63f114575d145145])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R:=h7 B p10u2d0 p10u2d1 34 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g3 p10u2d0 i n:=d1 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x10f41c,0xff3dcef39cdf35cc,0xf31cbf2dcaf29c9f,0x25c8f21c7f1dc6f1,0x9c5f15c4f11c3f0d,0xc2f09c1f05c0f75d,0x1d914575d145145])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬b9 full b4 (b7.p6 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[3,4]⟩,⟨.or,[0,4]⟩,⟨.or,[2,5]⟩,⟨.or,[5,7]⟩,⟨.and,[7,8]⟩,⟨.not,[6]⟩,⟨.and,[1,4]⟩,⟨.and,[9,11]⟩,⟨.and,[3,5]⟩,⟨.not,[10]⟩,⟨.or,[14,15]⟩,⟨.and,[13,16]⟩,⟨.or,[12,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(14757450822959696394 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_130090__k13
open PEqualNP.Outside.V_meta_130090__k13 in
theorem PEqualNP.Outside.V_meta_130090__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757450822959696394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757450822959696394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
