import PEqualNP.Defs
-- Engine adapted from 77ig's proof of L-meta-127556 (open-goat/pequalnp-proofs PR #147136).
namespace PEqualNP.Outside.V_meta_128118__k14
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
def j8 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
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
theorem k0 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j6]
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
def b4:Nat:=18070748515690755882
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
 simp only [l8,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d3 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d3 nvb;have high:s.bin+2 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;have covered:=db nvb hp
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
theorem k0 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j6]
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
theorem l4.markedColor {d out b S} (run:l4 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j8 d out S i j->c i≠c j)/\(∀ i∈S,y6 d out S i->0<c i)/\m+S.card<=b+2:=by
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
theorem t3 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j8 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v3 neB;have nd:=d3 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d3 nvb;have high:s.bin+1 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;obtain ⟨hboth,hcov⟩:=t5 nvb hp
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
  rw [hmap]; exact d3 (g3 hnd)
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
  rw [hmap]; exact d3 (g3 hnd)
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
theorem gf {b u:Nat} (run:j2 full b4 b u h5.toFinset):10<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (p6 9 u).words 47 (p6 9 u).bin=true:=by
    change c4.g2 h5 47 9=true;decide +kernel
   exact c4.n2 cert ⟨b,u,by change b<=9; omega,by rfl,run⟩
 · have bound:=n1 (r:=1) (xs:=[33,35,39]) run (by decide +kernel)
   have two:d5 b4 1 [33,35,39]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0 \/ u=1:=by omega
   rcases cases with h0|h1 <;> simp_all
theorem kg {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\10<=b/\2<=u/\j2 full b4 b u h5.toFinset:=by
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
   x3 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j3 b4 (rs.headD 0) rs.tail)
theorem j5 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g7 pds) (hnd:b2 s.words=true) (pass:l6 c4.c5 pds s code=true):¬b9 full b4 s:=by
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
def g6 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬b9 full b4 t
theorem A {bank start a b} (x:g6 bank start a) (y:g6 bank (start+a) b):g6 bank start (a+b):=by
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
def j7 (book:gb) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x2 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fd {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:x2 c4.c5 syms bank next split ebits emask start len code=true):g6 bank start len:=by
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
theorem d1 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:j7 book bank next split ebits start len code=true):g6 bank start len :=
 fd later pass
theorem d0 {dict total n width pages} (safe:g6 (d2 dict total n width pages) 0 n):∀ i t,d2 dict total n width pages i=some t->¬b9 full b4 t:=by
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
abbrev q (w:List Nat):T8:=L (p w)
def B:gb:=⟨[],(N (N (N (L 0x23) (L 0x143) (L 0x95) (L 0x285) (L 0x210470c) (L 0x26d9668) (L 0xb26514) Z) (N (L 0x8b) (L 0x127) (L 0x45) (L 0x55) (L 0x251574c) (L 0x2afaeb0) Z Z) (N (L 0xb) (L 0x12b) (L 0x24b2820) (L 0x26b) (L 0x313) (L 0x261) Z Z) (N (L 0x7) (L 0x714420) (L 0x291) (L 0x383) (L 0x28a6104) (L 0x2bb2820) Z Z) (N (L 0xe20004) (L 0x2c3) (L 0x189) (L 0x355470c) (L 0xe28204) (L 0x229) Z Z) (N (L 0xf) (L 0xb3) (L 0x125) (L 0x1bde78c) (L 0x26a6820) (L 0x2c9) Z Z) (N (L 0x107) (L 0x8d) (L 0x249) (L 0x628b24) (L 0x1a7) (L 0x135) Z Z) (N (L 0xab) (L 0x15b) (L 0x20cb24) (L 0x2ba6a28) (L 0x210440c) (L 0x218e228) Z Z)) (N (N (L 0x43) (L 0x233) (L 0x253) (L 0xe7) (L 0x481) (L 0x228630) (L 0x26a6514) Z) (N (L 0x10b) (L 0xe30404) (L 0xe28b04) (L 0xc1) (L 0x251) (L 0xe1) Z Z) (N (L 0x6b) (L 0x263) (L 0x89) (L 0xdb) (L 0xf1) (L 0x17da6b0) Z Z) (N (L 0x403) (L 0x77) (L 0x20c714) (L 0x217) (L 0x1b4d714) (L 0x27a6514) Z Z) (N (L 0x147) (L 0x289) (L 0x227) (L 0x2b8c714) (L 0x1b4c714) (L 0x14da68c) Z Z) (N (L 0x183) (L 0x228e104) (L 0xd) (L 0x630404) (L 0xdf) (L 0x7de78c) Z Z) (N (L 0xe3) (L 0x430e28) (L 0xb28630) (L 0x7061a4) (L 0x25b) (L 0x225) Z Z) (N (L 0x2ba6820) (L 0x181) (L 0xe28b24) (L 0x2e3) (L 0xd5) (L 0x26db060) Z Z)) (N (N (L 0x83) (L 0x149) (L 0xbb) (L 0x38f34d8) (L 0x35) (L 0x2bedb68) (L 0x2eb2104) Z) (N (L 0xc3) (L 0x2ba6104) (L 0x27dd74c) (L 0x1efaeb0) (L 0x29b) (L 0x16f) Z Z) (N (L 0x278e104) (L 0x26b2820) (L 0x228e30) (L 0xb9) (L 0x191) (L 0x9d) Z Z) (N (L 0x73) (L 0x2f) (L 0xe30414) (L 0x27dd744) (L 0x62820c) (L 0x2228e30) Z Z) (N (L 0xb0c714) (L 0x153) (L 0x13b) (L 0x245) (L 0x25dc70c) (L 0x68e1a4) Z Z) (N (L 0x67) (L 0x503) (L 0x16da6b0) (L 0x4d) (L 0x197) (L 0x3d) Z Z) (N (L 0x3f) (L 0x12f) (L 0xb1) (L 0xc9) (L 0x21a6820) (L 0x79) Z Z) (N (L 0x11b) (L 0x24b) (L 0x241470c) (L 0xef) (L 0x99) (L 0x7d) Z Z)) (N (N (L 0x13) (L 0x443) (L 0x241) (L 0x70cb28) (L 0x1cb) (L 0x3aeeb8c) (L 0x26d9644) Z) (N (L 0x4b) (L 0x105) (L 0x8f) (L 0x169) (L 0x2ea6104) (L 0x175) Z Z) (N (L 0x47) (L 0x293) (L 0x20f) (L 0x11f) (L 0x2820004) (L 0x614420) Z Z) (N (L 0x1b) (L 0x483) (L 0x35de78c) (L 0x2ba6504) (L 0xb0c704) (L 0x273) Z Z) (N (L 0xcb) (L 0x14f) (L 0x620004) (L 0xaf) (L 0x25a6820) (L 0x34da68c) Z Z) (N (L 0xd3) (L 0x2ba6514) (L 0xc5) (L 0x15) (L 0x14d) (L 0xe28220) Z Z) (N (L 0x163) (L 0xf3) (L 0xb26104) (L 0x171) (L 0x2d1) (L 0x311) Z Z) (N (L 0x133) (L 0x1f) (L 0x75) (L 0x1ab) (L 0x78e104) (L 0xb26820) Z Z)) (N (N (L 0x63) (L 0x10f) (L 0x173) (L 0x16da68c) (L 0x1d3) (L 0x28b24d8) (L 0x26b2220) Z) (N (L 0x213) (L 0x85) (L 0x423) (L 0xb228b0) (L 0x714404) (L 0x2fa6104) Z Z) (N (L 0x37) (L 0x18b) (L 0x157) (L 0x60cb24) (L 0xb0c614) (L 0x278cb24) Z Z) (N (L 0x243) (L 0xa7) (L 0x21b) (L 0x131) (L 0x3afaeb0) (L 0xfb) Z Z) (N (L 0x283) (L 0x268e104) (L 0x301) (L 0x1c7) (L 0x2514404) (L 0x27dd714) Z Z) (N (L 0x20b) (L 0xeb) (L 0x247) (L 0x17b) (L 0xd1) (L 0x509) Z Z) (N (L 0x9b) (L 0x2fb6514) (L 0x1a3) (L 0x2ab) (L 0x220004) (L 0xb0e104) Z Z) (N (L 0x281) (L 0x161) (L 0x129) (L 0x165) (L 0x2b3) (L 0x251440c) Z Z)) (N (N (L 0x33) (L 0x57) (L 0x35dc70c) (L 0x2514420) (L 0x7f) (L 0x355570c) (L 0x29) Z) (N (L 0x113) (L 0xb28e30) (L 0x2104020) (L 0x1beeba4) (L 0x628220) (L 0x511) Z Z) (N (L 0x123) (L 0x97) (L 0x287) (L 0x25de78c) (L 0xb0c220) (L 0x221) Z Z) (N (L 0x251470c) (L 0x303) (L 0xa1) (L 0x51) (L 0xe5) (L 0x1b3) Z Z) (N (L 0x17de78c) (L 0x2a3) (L 0x187) (L 0xe228a4) (L 0x2c1) (L 0x177) Z Z) (N (L 0x117) (L 0x2a28e30) (L 0x501) (L 0xf7) (L 0x27de514) (L 0x441) Z Z) (N (L 0x5b) (L 0x41470c) (L 0x209) (L 0x30b) (L 0x70e104) (L 0x26db144) Z Z) (N (L 0x14b) (L 0x2fb6504) (L 0x91) (L 0x323) (L 0x19b) (L 0x26d9660) Z Z)) (N (N (L 0x103) (L 0x207) (L 0xe2820c) (L 0x49) (L 0x9f) (L 0x3a69e30) (L 0x68e104) Z) (N (L 0x223) (L 0xc7) (L 0x115) (L 0x121) (L 0x630420) (L 0x139) Z Z) (N (L 0x3b) (L 0x145) (L 0x5f) (L 0x109) (L 0x278e228) (L 0x1bda6b0) Z Z) (N (L 0x27) (L 0x1beeb8c) (L 0x27dd754) (L 0x21cf2d8) (L 0xa9) (L 0x20c704) Z Z) (N (L 0x2b) (L 0x16b) (L 0x205) (L 0x1c1) (L 0x420004) (L 0x15f) Z Z) (N (L 0xa3) (L 0x193) (L 0x31cf2d8) (L 0x1e3) (L 0x13f) (L 0x155) Z Z) (N (L 0x2b8e104) (L 0x70cb20) (L 0x17da68c) (L 0x251460c) (L 0x2bb6514) (L 0x2ba6414) Z Z) (N (L 0x141) (L 0x70c228) (L 0xbf) (L 0xb5) (L 0x630414) (L 0x268e004) Z Z)) (N (N (L 0x203) (L 0x28b) (L 0x70cb24) (L 0xe28b0c) (L 0x228b24) (L 0x218e2d8) Z Z) (N (L 0x93) (L 0x2eb2820) (L 0x714430) (L 0x65) (L 0xd7) (L 0xbd) Z Z) (N (L 0x87) (L 0x22b) (L 0x10d) (L 0x137) (L 0x61) (L 0x3aecb0c) Z Z) (N (L 0x704020) (L 0x40b) (L 0x6f) (L 0x111) (L 0x2cb) (L 0x228e20) Z Z) (N (L 0x53) (L 0x167) (L 0xa5) (L 0x69) (L 0x60c220) (L 0x1eb) Z Z) (N (L 0x4f) (L 0x70c220) (L 0x413) (L 0x2d3) (L 0x179) (L 0x1c5) Z Z) (N (L 0x17) (L 0xb7) (L 0x185) (L 0x27b6514) (L 0xe9) (L 0x404020) Z Z) (N (L 0x7b) (L 0x1c3) (L 0x151) (L 0x604020) (L 0x430628) (L 0x26db260) Z Z)))⟩
def E:T8:=(N (N (N (L 0x33333333) (L 0x22222222aaaaaaaa) (L 0xc8c8c8c8ffffffff) (L 0xfaf2faf200000000) (L 0xfff0fff0f0f0f0f0) (L 0xffffffffff00ff00) Z Z) (N (L 0x50fffffffff) (L 0x33003300ff00ff00) (L 0xcccc0000cccc0000) (L 0xfafababababababa) (L 0xffff0000ffffffff) Z Z Z) (N (L 0xfaf00000faf0) (L 0x3333333377ff77ff) (L 0xcccccccc88008800) (L 0xfbf0fbf0fbf0fbf0) (L 0xffff113311331133) Z Z Z) (N (L 0x33003300330033) (L 0x3737373777777777) (L 0xee00ee00aa00aa00) (L 0xfcfcfcfcf0f0f0f0) (L 0xffff3333cccc0000) Z Z Z) (N (L 0x55005500550055) (L 0x8888888888888888) (L 0xf000f000f000f000) (L 0xff00aa00aa00aa00) (L 0xffff373700000000) Z Z Z) (N (L 0x133013305ff05ff) (L 0xaaaa2222aaaa2222) (L 0xf3f3f3f3f0f0f0f0) (L 0xffa0ffa0ffa0ffa0) (L 0xffffbbbbbbbbbbbb) Z Z Z) (N (L 0x50f050fffffffff) (L 0xbb00bb00bb00bb00) (L 0xfaaafaaafaaafaaa) (L 0xffc8ffc8c8c8c8c8) (L 0xfffffaf000000000) Z Z Z) (N (L 0xf0f0f0f00000000) (L 0xc888c888c888c888) (L 0xfaf00000faf00000) (L 0xffccffccf0c0f0c0) (L 0xffffffff55555555) Z Z Z)) (N (N (L 0x373f373f) (L 0x222a222a222a222a) (L 0xcc00cc00cc00cc00) (L 0xfaf2faf2faf2faf2) (L 0xfff0fff0faf0faf0) Z Z Z) (N (L 0x333300003333) (L 0x3322332233223322) (L 0xcccc0000ffff0000) (L 0xfafafa00fa00fa00) (L 0xffff000f000f000f) Z Z Z) (N (L 0xfaf0ffffffff) (L 0x33333333ffffffff) (L 0xcccccccc88888888) (L 0xfbf3333300000000) (L 0xffff1133ffff1133) Z Z Z) (N (L 0x3300330f3f0f3f) (L 0x37373737ffffffff) (L 0xeecceecc00000000) (L 0xfcfcfcfcfcfcfcfc) (L 0xffff3333ff003300) Z Z Z) (N (L 0x55005533773377) (L 0x88888888aaaaaaaa) (L 0xf0c0f0c0f0c0f0c0) (L 0xff00bb00aa00aa00) (L 0xffff373737373737) Z Z Z) (N (L 0x3030303ffffffff) (L 0xaaaaaa00aa00aa00) (L 0xf3f3f3f3f3f3f3f3) (L 0xffaaffaa00000000) (L 0xffffcccc00000000) Z Z Z) (N (L 0x537053705370537) (L 0xbb88bb88bb88bb88) (L 0xfac80000fac80000) (L 0xffc8ffc8ff00ff00) (L 0xfffffaf0fffffaf0) Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xc8c00000c8c00000) (L 0xfaf00000ffffffff) (L 0xffccffccff00ff00) (L 0xffffffff88888888) Z Z Z)) (N (N (L 0x55555555) (L 0x30303030f0f0f0f0) (L 0xcc80cc80cc80cc80) (L 0xfaf8faf8faf8faf8) (L 0xfff0fff0fff0fff0) Z Z Z) (N (L 0x333333333333) (L 0x33223322ffaaffaa) (L 0xcccc0000ffffffff) (L 0xfafafaf2faf0faf0) (L 0xffff050f00000000) Z Z Z) (N (L 0xfff0fff0fff0) (L 0x333f333f333f333f) (L 0xccccccccffffffff) (L 0xfbf3333333333333) (L 0xffff323232323232) Z Z Z) (N (L 0x33003333333333) (L 0x373f373f00000000) (L 0xeecceeccaa00aa00) (L 0xfeccfeccfa00fa00) (L 0xffff3333ffff0000) Z Z Z) (N (L 0x550055ffffffff) (L 0xa0a0a0a0a0a0a0a0) (L 0xf0f0303030303030) (L 0xff00ff0000000000) (L 0xffff3737ffff3737) Z Z Z) (N (L 0x505050505050505) (L 0xaaaaaa22aa00aa00) (L 0xf888f888f888f888) (L 0xffaaffaacc88cc88) (L 0xffffcccccccccccc) Z Z Z) (N (L 0x537053705ff05ff) (L 0xbbaabbaaffaaffaa) (L 0xfac8fac8aa88aa88) (L 0xffc8ffc8ffc8ffc8) (L 0xffffff00ff00ff00) Z Z Z) (N (L 0x1111111133333333) (L 0xc8c00000ffffffff) (L 0xfaf0323000000000) (L 0xffccffccff88ff88) (L 0xffffffffaa00aa00) Z Z Z)) (N (N (L 0x55ff55ff) (L 0x3232323200000000) (L 0xcc88cc88cc88cc88) (L 0xfafa000000000000) (L 0xfff3333333333333) Z Z Z) (N (L 0x3333ffffffff) (L 0x3333333300000000) (L 0xcccc000ccccc000c) (L 0xfafafafa00000000) (L 0xffff050fffff050f) Z Z Z) (N (L 0xffff0000ffff) (L 0x3377337733773377) (L 0xcdcdcdcdffffffff) (L 0xfbf33333fbf33333) (L 0xffff332233223322) Z Z Z) (N (L 0x33003355775577) (L 0x373f373f373f373f) (L 0xeecceecceecceecc) (L 0xfeccfeccfeccfecc) (L 0xffff3333ffff3333) Z Z Z) (N (L 0xaa00aa00aa00aa) (L 0xaa00aa00aa00aa00) (L 0xf0f0f0f000000000) (L 0xff00ff00aa00aa00) (L 0xffff373f00000000) Z Z Z) (N (L 0x505050505ff05ff) (L 0xaaaaaaaa00000000) (L 0xf8f8f8f888888888) (L 0xffaaffaaffaaffaa) (L 0xffffccccffffcccc) Z Z Z) (N (L 0x537053737373737) (L 0xbbbbbbbbaaaaaaaa) (L 0xfac8fac8c8c8c8c8) (L 0xffcc0000ffcc0000) (L 0xffffff33ff00ff00) Z Z Z) (N (L 0x1133113311331133) (L 0xc8c0c8c0c8c0c8c0) (L 0xfaf03230faf03230) (L 0xffccffccffccffcc) (L 0xffffffffaaaaaaaa) Z Z Z)) (N (N (L 0x77777777) (L 0x3232323232323232) (L 0xcc88cc88ffaaffaa) (L 0xfafa0000fafa0000) (L 0xfff3fff3fff3fff3) Z Z Z) (N (L 0xc8c0ffffffff) (L 0x3333333322222222) (L 0xcccc040ccccc040c) (L 0xfafafafaaaaaaaaa) (L 0xffff050fffffffff) Z Z Z) (N (L 0xffffffffffff) (L 0x337f337f337f337f) (L 0xeac0eac0eac0eac0) (L 0xfbf3fbf3fbf3fbf3) (L 0xffff333300000000) Z Z Z) (N (L 0x330033ffffffff) (L 0x3777377737773777) (L 0xeee0eee0eee0eee0) (L 0xfefcfefc00000000) (L 0xffff3333ffffffff) Z Z Z) (N (L 0xcc00cc00cc00cc) (L 0xaa00aa00ffffffff) (L 0xf0f0f0f0fafafafa) (L 0xff00ff00f000f000) (L 0xffff373f373f373f) Z Z Z) (N (L 0x505050537373737) (L 0xaaaaaaaa88888888) (L 0xf8f8f8f8f8f8f8f8) (L 0xffc03300ffc03300) (L 0xfffff0f000000000) Z Z Z) (N (L 0x537053755775577) (L 0xbbbbbbbbbbbbbbbb) (L 0xfac8fac8fa00fa00) (L 0xffccff88ff88ff88) (L 0xffffff33ff33ff33) Z Z Z) (N (L 0x1133113355ff55ff) (L 0xc8c0c8c0ffffffff) (L 0xfaf0faf000000000) (L 0xfff0000000000000) (L 0xffffffffc8c0c8c0) Z Z Z)) (N (N (L 0xaaaaaaaa) (L 0x32323232aaaaaaaa) (L 0xccc00000ccc00000) (L 0xfafa323232323232) (L 0xffff000000000000) Z Z Z) (N (L 0xcccc0000cccc) (L 0x3333333333003300) (L 0xcccc040ccccccccc) (L 0xfafafafac8c8c8c8) (L 0xffff053700000000) Z Z Z) (N (L 0xa000aaaaaaaaa) (L 0x3700370037003700) (L 0xeaeaeaeac0c0c0c0) (L 0xfbfb333333333333) (L 0xffff333300003333) Z Z Z) (N (L 0x37003737373737) (L 0x5500550055005500) (L 0xeeeeeeeeaaaaaaaa) (L 0xfefcfefcfefcfefc) (L 0xffff333f00000000) Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xaa22aa22aa22aa22) (L 0xf0f0f0f0ffffffff) (L 0xff33ff33ff33ff33) (L 0xffff373fffff373f) Z Z Z) (N (L 0x5050505ffffffff) (L 0xaaaaaaaaaa00aa00) (L 0xf8f8f8f8fafafafa) (L 0xffc0ffc0c0c0c0c0) (L 0xfffff0f0f0f0f0f0) Z Z Z) (N (L 0x707070777777777) (L 0xc0c0c0c0c0c0c0c0) (L 0xfac8fac8fac8fac8) (L 0xffccffcc00000000) (L 0xffffff37ff00ff00) Z Z Z) (N (L 0x11331133ffffffff) (L 0xc8c8c8c800000000) (L 0xfaf0faf0aa00aa00) (L 0xfff00000fff00000) (L 0xffffffffcccccccc) Z Z Z)) (N (N (L 0xffaaffaa) (L 0x32323232fafafafa) (L 0xccc0ccc0ccc0ccc0) (L 0xfafa3232fafa3232) (L 0xffff000033330000) Z Z Z) (N (L 0xcccccccccccc) (L 0x3333333333333333) (L 0xcccc888888888888) (L 0xfafafafafa00fa00) (L 0xffff0537ffff0537) Z Z Z) (N (L 0xf000f000f000f) (L 0x3737373700000000) (L 0xeaeaeaeaeaeaeaea) (L 0xfcf0fcf0fcf0fcf0) (L 0xffff333333333333) Z Z Z) (N (L 0x370037ffffffff) (L 0x5555555555555555) (L 0xeeeeeeeecccccccc) (L 0xfefefefefafafafa) (L 0xffff333f333f333f) Z Z Z) (N (L 0x1030103ffffffff) (L 0xaa88aa88aa88aa88) (L 0xf2f2f2f2fafafafa) (L 0xff55ff55ff55ff55) (L 0xffffaaaaaaaaaaaa) Z Z Z) (N (L 0x50f050f050f050f) (L 0xaaffaaffaaffaaff) (L 0xfa00fa00aa00aa00) (L 0xffc0ffc0ffc0ffc0) (L 0xfffff0f0fffff0f0) Z Z Z) (N (L 0x777077707770777) (L 0xc0c0c0c0f0f0f0f0) (L 0xfaeafaeafaeafaea) (L 0xffccffccaa88aa88) (L 0xfffffff0fff0fff0) Z Z Z) (N (L 0x151515153f3f3f3f) (L 0xc8c8c8c888888888) (L 0xfaf0faf0faf0faf0) (L 0xfff0fff000000000) (L 0xfffffffff0f0f0f0) Z Z Z)) (N (N (L 0xffffffff) (L 0x3300330033003300) (L 0xcccc000000000000) (L 0xfafa3232fafafafa) (L 0xffff0000aaaa0000) Z Z Z) (N (L 0xccccffffffff) (L 0x3333333377777777) (L 0xcccccccc00000000) (L 0xfafafafafafafafa) (L 0xffff113300000000) Z Z Z) (N (L 0xf000fffffffff) (L 0x3737373737373737) (L 0xeca0eca0eca0eca0) (L 0xfcfcfcfc00000000) (L 0xffff3333aa002200) Z Z Z) (N (L 0x3f003f3f3f3f3f) (L 0x55ff55ff55ff55ff) (L 0xeeeeeeeeeeeeeeee) (L 0xff003300ff003300) (L 0xffff333fffff333f) Z Z Z) (N (L 0x133013301330133) (L 0xaaa0aaa0aaa0aaa0) (L 0xf3c0f3c0f3c0f3c0) (L 0xff88ff88ff88ff88) (L 0xffffbbbbaaaaaaaa) Z Z Z) (N (L 0x50f050f55ff55ff) (L 0xbabababafafafafa) (L 0xfa00fa00fa00fa00) (L 0xffc8ffc800000000) (L 0xfffff3f3f3f3f3f3) Z Z Z) (N (L 0xc0c0c0c0c0c0c0c) (L 0xc0c0c0c0ffffffff) (L 0xfaf0000000000000) (L 0xffccffcccccccccc) (L 0xffffffff33333333) Z Z Z) (N (L 0x153f153f153f153f) (L 0xc8c8c8c8c8c8c8c8) (L 0xfaf0faf0ffffffff) (L 0xfff0fff0aaa0aaa0) (L 0xfffffffffaf0faf0) Z Z Z)))
def p10u3d0:=d2 E 13 1 9 (L 0x1fb)
def p10u3d1:=d2 E 12 19 18 (N (q [0x81fedf9fb327edd9fb687ec11fa043e8297a137e84dba1d7e875da27fe89fea2ffe8bff2]) (L 0x20d7b487ee79fb) Z Z Z Z Z Z)
def p10u3d2:=d2 E 11 133 27 (N (N (q [0x4e7f4fc2ffe8c85ff93b0bff20017bf40073fe9a05ff917c11f92f93ff3062fdc9205ff94e4bff28197fe4fc2ffc8be5ef939cbff2]) (q [0x2b7a0014bf40001fea0d03bdc0d21fb]) Z Z Z Z Z Z) (q [0x278ebb30627daa784ff513c99ea8e13ed50327fa8c84ff53b09fea7313fd4d027fa9544ff513c75e90013ff3062fde9205ffd4f0bff2]) (q [0x1d0e3b50627de9204ff54f09ffa00133f4008e5ea064ffd3f09fea3213ff4ec27fe800e6fd3409ffa002abf44f047e49e26fc93c75f9]) (q [0x830eaf4901d7e80039fd40c75da7e0ebf4641d7e9a03aed00071fa1d023f3061d569203aed4f075da1d0e7b4fc1d768c83aed3b075da]) (q [0x8189b74fc136e8c826dd3b04dba6809bf40012fe80024fd000dffa13023f306134e92026dd4f04dba6809b742612ee84c24dd1bc4dba]) (q [0x49821f408033e80008fca40297a9e052f5030a5e9f814bd190297a76052f4d00a5e8000ebd05011790a020f306135e92026fd4f04dfa]) (q [0x83020f490043ea78087d40c11fa32023f4ec047e9a008fd0014dfa0024ff400037ea06087d3f010fa32021f4ec043e9a0087d29810fa]) (q [0x21ff6000bfea06fcdd80033fa83192f690327ec00bffd8017fdb00183f506765edd890fd80043fa83342f6d0487edf8d0fd80057fa]))
def p10u3d3:=d2 E 10 276 36 (N (N (q [0x8317c9f79004e49ff90017c99f900470bf797e17c9fe9001789ff90039c9ff96817c9ff18340cbf7281a40bff20021cbff281bf0bfb28317cbd724817cbdf28339cbf7273a40bff2]) (q [0x83340755a6824075da7e34075da00418717a830e81079480e810f9320e811f9000e011f90024c75f983190755a4819075da833b0755a7624075da830e8715a000e471da000022f7a]) (q [0x4182f7a002402ffa003f02fba0040c33ba001902b7a00190a5fa000005ffa002fd7bdb002fd21db002fcf9db002fc5fda000005fda00418c17a00240c1fa003b02b7a003b0a5fa]) Z Z Z Z Z) (N (q [0x2fcbfd2833b0bf7276240bff200418bd7a00240bdfa00419cf7a0039d21fa83340bf7268240bff2004e5a1f27e340bff28317c10794817c10f90017811f90039c11f90024cbff9]) (q [0x830984b3a9e0984bba680984bba83098493a4809849ba831bc4d3a481bc4dba0014875f98340c755a81a4075da0021c75da81bf0759a83190757a4819075fa002fc75da0018075f9]) (q [0x1f7a0040c2b7a0040ca5fa00000a7fa]) Z Z Z Z Z) (N (q [0x3213c75e97313c75e96813c75c9004189f79004f09ff90000099f90000239790040c9ff9003f09fe9001909ff9003b09ff9003409ff90017ca5f983190bf7248190bff2002fcbff2]) (q [0x4184b7a004f04bfa003404bfa00418497a0024049fa00418df7a00240dffa8309810794809810f96809811f9002984df90009411f90009011f9001bc11f9833404d3a682404dba]) Z Z Z Z Z Z) (N (q [0x13c2fe9831909f6a8e1909f6a002fc9fea002fc9fca833b09f6a833989f6a9e3989fea0013c4be9833409f6a6813c99ea733409fea832a89f6a0013c71e98313c75692793075e9]) (q [0x4985010790a0200c79000541079001484df98340c4d3a81a404dba0021c4dba831904d3a481904dba002fc4dba002fc4d9a833b04d3a762404dba833404d7a682404dfa7e3404dba]) Z Z Z Z Z Z) (N (q [0x13c73f98193c75d97e13c75e93213c75f96813c75d98313c75594813c75c99e13c75d9278e873d97e13c75c93213c75d97613c75d90045c9f6a0024c9fe9004549f6a8340c9f6a]) (q [0x7e340297a001901d7a4805010799e05010798185011793205011797605011796805011790003811798185010797e0501079320501079760501079680501079530501079000381079]) Z Z Z Z Z Z) (N (q [0x7613c11f90039811f96813c11f9002a811f9002989ff90013c0df900000a5f98313c4d799e13c4df9004704d796813c4df90013c49f9001bc9ff98313c75794813c75e90013075f9]) (q [0x680200cf20041810790024010f90040c11f90019011f9003b011f90034011f900148297981a40297a0021c297a81bf0293a48190297a002fc297a002fc295a76240297a68240297a]) Z Z Z Z Z Z) (N (q [0x762409fea0013c43f900419cd7a004f1cdfa833409f7a682409fea0034099fa7e3409fea00399a1fa0013c57f900419557a8313c10794813c10e90047011798193c11f93213c11f9]) (q [0x2fc11da0018011f9833b0107a7624010fa0008411f983340107a6824010fa000ac11f90034127fa003400df20021c10fa81bf010ba002fc10fa002fc10da7e34010fa6824c10fa]) Z Z Z Z Z Z) (N (q [0x13c2b790013c07f90000127f9000022b7a8340c9f7a81a409fea0021c9fea0013c2ff981bf09faa831909f7a481909fea00470c97a002fc9ffa002fc9fda001809ff9833b09f7a]) (q [0x418437a0024043fa003402b7a00340a5fa000016dfb0034033fa00418577a0024057fa003f057fa8340c107a81a4010fa0021c11fa0005c11f983190107a4819010fa002fc11fa]) Z Z Z Z Z Z))
def p10u3d4:=d2 E 9 238 45 (N (N (q [0xbc52fc80000e7297e400005b17fe40083178107900240bc087c8020ce7041e400e748021f2000045cbf79000022a5fbc80001398e5e401062f13ef2008339c9f790000238e7bcc19a05f27dc401396813fe2fc6817c9fe1]) (q [0x41848083c8012024043e4010637820f200481bc10f900000a63aec800c8521d7e40106300eaf2004818075f9000016c3aed418c83a041e520641d021f2005f8e811d90041870083c8000000085e400008bc0ef4008193c2b79]) Z Z Z Z Z Z) (N (q [0x117bc80000008ade401068193ef2000021c9fe90040df84fd48020c6427de400008e192f200002fc9ff9000017e4fec8020cec27de401066813ef2000034099f9003f1a04ff48017ebd2ff4800bf4817fa4005f9f0bfd2]) (q [0x40c2a083c800c815041e400ec0a820f200680541079000001e083c8017ebd1366800bf4809b34005f9f04d9a00340a426fc80000b6136e8000029093f200001bca5f9833404c083cb412026043e4010612820f2006809411f9]) Z Z Z Z Z Z) (N (q [0x4717e4fa50017e4f17f2401177613ed4000045dcd6a004189e25b4802784f12fa401176813ed4006824c9fe9003409e25f48020c4f1c5a40117278ead3063213c7569002fc9e3ae4c19a04f1d525a04f260eb92e66813c75c9]) (q [0x4819028083c8017e14045e400bf0a022b2ec4805010796824028083c800c80e045e400870a020f3037e0501039002fc28083c8017e1404165f8d00a020f2003203810790000020083cb412614041e5a01404018e200070200c79]) Z Z Z Z Z Z) (N (q [0x682409e3ae4bf1a04f1d72400008b8eab3063213c7559481909e3ae4c19d84f1d565d890278eb92000013c1f69000009e10b48022f0327da801062785ed2000014c9fe90045cc84fb50022a6427da80000278bfd2005faf49fca]) (q [0x419d8083c801d890043e4010668020f2006824010f90040ca414bc800c8520a5e400bf5e852b4005fa40295a002fcf814ad00000bf08d6800ec29052f200681482979000016c14bd00000bf0756a06900a020f200438501179]) Z Z Z Z Z Z) (N (q [0x1a052fc8000117135e400008a89af3066813c4d79004189e24bc800011c125e401063793ef2000045c75798340c9e3aacc0d204f1d7240087278eb93037e13c7589831909e3abca40c84f1d7a400bf278ebb3066813c7559]) (q [0x240c0087c8020c21041e4009010821f200830ac10790024056087c800009315fe4000029821f2005f9f010da000016c087d0020d03041e4010348021f2000021c11f900418c8083c8012064043e400005f823f200002fc11d9]) Z Z Z Z Z Z) (N (q [0x481909e08748023864045e400bf27823f2005f93c11d9833b09e083cbb1204f043a4010673020f3066813c1079682409e0874801ccd0047e4010655020f200004700d79003409e06f88000103297e400003214bf200003b0a5f9]) (q [0xc052fc80000ec07de8000029087f200003401f7a000000032fd000005215fe4000015867f2000014c11f9004182e083c8012017043e4000017823f2005faf410da002fd20086d0017e7c0476800bf17823b200831801079]) Z Z Z Z Z Z) (N (q [0x22eecbd001d84f0ade4010627886f2000045da17a003409e15bc80000d049fe400005b13fd4008313c577900000982bfc801f84f15fa400008b820f2000045410798340c9e083cc0d204f043a4008727823d3063213c1079]) (q [0x4ef4000040c1f7a00000010abd00000520bfe400003203ef400002fc63da000017e52ed00000bd3e76c00005f973b400002f45fda0000218bfad000007c17f680000480bfb400004305f5a]) Z Z Z Z Z Z) (q [0x4189e17bc801204f0bfa400000014ff2007e13c2fa9000022e64bd000c84f0ade400008a992f4000013c5ff9002fd7a4fed0017e9027f2800008e2feb4005f9f09fca002fc9e2fec800004f17f6401063013ef20000470c179]))
def p10u3d5:=d2 E 8 103 45 (N (q [0x8b9909e3ab4c5da04f1d52400008bc0ef2000045cc979000022a64bc8017ebd27f6400008e2feb2005f9f09fc9000022eecbc8000117685e400005b13fd2005e9f0bfd2000022e5ebc800011773de400008ab9ef2008bb40bf71]) (q [0x45da03aac8016c4f1d7240117320eab2008bbb075590040c9e0fb48022e4f0bda400008513ed2003213c1f69001909e10b48017e4f18f2401155f93e94005e93c5fc9002fcb84fe4801d84f07da400008b896d2006813c1f69]) (q [0x454c8083c8009e2f047e17ebd27821b2bf4813c10c9004717e08acafcf84f047257e4f17823b0008bbb010790045da0083c80000bf2976401176809af2000045c4979000022a24bc800011737de40117818eab2008b9907579]) (q [0x2144fbc8000064085e400bf278c7b200004557f5a002f4f84fe50017a4f17f64007c278bf9200002fcb9d9002409e2fe4800005c17f6400008b982f20000454c179000022e21bc800011715de4011781820f2008b9901079]) (q [0x5f9f02808ac8017e110456400bf07022b2bf3e0501059002fc22082c8016c14041e400bf07020b2003204010790000026083c802060f041e4006407820f2007603c1079003401e083c8017a7c1366800002784ef2000045c2f79]) (q [0x2f4f8086d0017e5c0476400bd17821b200862fc1159001f05e08ec80000bf18f6400bf2e021b2005faf410d9002fd20086c8017e7c0476400bf18852b2005f9482959002f4f814ad0017e5c0a5657ebd0a020b2bf480501059]) (q [0x7c18f6800005e973b4000042d7f5a00000a42fec800010b17d680000000cbf200004281079]) Z)
def p10u3d6:=d2 E 7 21 44 (N (q [0x3e0c42959005e9702959bd3e0501059005f8481059005f840105900002fc2159003e13c63c900002f4b9d9008aafc1059bd3e13c10c9bd278bc10d8005f97011d8005f93c2149005e9709fc900004557f59005e9f09fc9]) (q [0x17063d9005e97010d90085afc105900001f063d9005e9f010d9]) Z Z Z Z Z Z)
def p10u3d7:=d2 E 6 1 35 (L 0x5e97010d8)
namespace Cp10u3d7
def R:=j7 B p10u3d7 (fun _=>none) 0 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d7 i n:=d1 gh ok
theorem a0:R 0 1 (p [0x0])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d7 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u3d7
namespace Cp10u3d6
def R:=j7 B p10u3d6 p10u3d7 1 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d6 i n:=d1 Cp10u3d7.safe ok
theorem a0:Q 0 [0x4423402492432480402184007c90020004600fc3007e180004311220b11a4]:=by decide +kernel
theorem a1:R 16 5 (p [0x411a480800023007])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp10u3d6
namespace Cp10u3d5
def R:=j7 B p10u3d5 p10u3d6 21 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d5 i n:=d1 Cp10u3d6.safe ok
theorem a0:Q 0 [0x2553a984900944d84046023f8485492496030c2e500002423453c02005096c02a9839f080a02080152c02c4007848478803e23123600f9a6304136251c2d1461861ad270240a98038c492090de270c4da0924120916924e000a000120808c0090414f405161804854924900a5a16d96490a9242a49250c6631573191f8abf292092190492428180c340b01808f0c30a341060b01861920829e80a2c30c90a92492]:=by decide +kernel
theorem a1:Q 16 [0x120828e841011800245349249240296844ec8909215249049011a02329c4846231846846a3c725180146000120808c6090092013b7a4960000100b06ff496006012185db08c4630db0118c337f88f0c01c0471b02301240a49043aea15d24b3e924924902944962807d24963013b1c46c6d036230d692044908f6096e007c0cbe29fe06dc007e2b08f151938e249209c494708f08c05ea602e31248c4da4920121bc492362413682520525124925925b6d8e180b8779dd8e230070c3651a8c54c60225204154e204440c4a44a4]:=by decide +kernel
theorem a2:Q 32 [0x900924b203fc924920777bb3f798e037c808d002f8a3a124114d20920124b76001f8030410c10c2d030240038606e808d12090054f7605fbb0274925124902b24942514a05020944085224a4100490c2d010baa630006200118012a98010096c000108c20104002960000846124824860904921560046046a311a80460461611a49a4234aa682]:=by decide +kernel
theorem a3:Q 48 [0x21860967f0c0d1c60e840e11e00460009449205249640ae924b1c013f0000882c46007e015c16f0bb825831c806e4be3fe09e02e47fc88f1c232491b104702fa988c464924928924924924a20904924a389c48240a9823d4c6249189b49240245db1209271209b401388d61188d46488c46492230d8249c23c23a9d4ea631248c4da4920121bc49236241368240481012d804908d478039f4000824084b009202e08049042a4864b2492492410082410a2301649249242a4802004124924b07404904125c3490e92052481]:=by decide +kernel
theorem a4:Q 64 [0x6fdda42344929243ae90112497a9203249249273a4144925ea48259249240ae046908c18908c462342311a118f446bd496ec24920524846904105ec51249206749131120104c052245a4a152c4c84924849240a4908d20bd08212249240be924102f8522492485092752492490052410041f144924818a24083d04a056a492406ee1b3c92d90482d59441216a08249251131944c674c4c84c2612042d96cb63fe4ee2afca0824114d014609649276f4924967c04004b03474b0518030082]:=by decide +kernel
theorem a5:Q 80 [0x8c1bcb68de06e13e63e78613fc34012892400024c2000482c2360001202f0025c01b20804861681b12001c3e1a023448270011fa0c301b5a0608f0001adc2311a0232988c46234846080046b08c46308d08c549013e59360641043ac82c728f69140424114d70d04924b8610fc3411209240004e1041200fe90482028410a128928081d7412492490a203796c1fc97c1dcc7c83b8eba04924a448200256249189448a912850a03784125846c2f5000253d5bb4a45108bd124]:=by decide +kernel
theorem a6:R 96 7 (p [0x23783f96c13c29cc7cc09f0772770a7017157e54400c025c27382de17704b06311c04e118c23b446008c3648c2300048211ec213c0b3829f11c2382d7c9ce82110429289256492492492016431e10401c10450400585192492])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (s a6)))))))
end Cp10u3d5
namespace Cp10u3d4
def R:=j7 B p10u3d4 p10u3d5 103 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d4 i n:=d1 Cp10u3d5.safe ok
theorem a0:Q 0 [0x4924a449252c49208249249242a4084b0092430960482081c85082170180012014b44db219215242a4024a18e18cd73f926f0e724de729009949205028504249328549241028541040c754428a9205024a2595144b24a2914422064f644a4008140590210168bad02a04028505020141042815001649ac924925140422544a02102a448251a48249249028289029028540a14089020a050a8142a090a933d36ba01f002f0206003c7426d028140a045aa205329028504668105ea8502240a40a15028541246349349b001e02063a1d0ea050281408145018174a054e8150205428205082082140a820810505800124836924924a7a924900fa1121020a2490290292490290290c320128f0c005e008a790a1040e0a318218478011800600fd85c2ec6e186c2e176370b4518d774a25c2896518612e97606ca0451288128a5090da5140070808d0896f10303aa440c0ec9ec4a48ec50188189249042a4084904229e84106f12112924914d24836924025ea51d09493708553d502154db497249242a492]:=by decide +kernel
theorem a1:Q 16 [0x280c5f45f4504062822fb1bf4a608cc6608be83794c547706703ff7d040dc105dc58ae8a3305d628228cdd51baa304662822baa3298a0be93f5d05d0414861900404a3c3006f0ae790a9040e0a34860e84ee11e00460002e60034940815040b00208157502a0802cd742058941603410a2535d12a34168d5502d0225950a93aa68a208292a92a08209dd2ca03430773b1d75081d9449440104902829e841040ce824808c2a1a47f59248a69029240a469e017c0182082040a060a5050408150400b280b2072b2827a4a540d0e23450c937106a29034d719b8d35501034d58d34db99a1d50d409a6aa69ae3344a8dca534d54d37608fe0005708962d4102c0ec056308176337f12a0851282c13d040b12a02a144a68238951a8166aa8168168542a40a410492f42080fe248108548108519219249249451288128a5090da5140370808d2896f10303b10303b27b12923b140620648b24094513147420a1b102220607625247525247524804bd4a3a12805e10aa7aa042a9b692e49215249630623149ec308c09c6c23c8e31e31e3e7cacf8c699e88fb9102410b8616ea98c0231a31a3e7a1ab3a4474635cd4c09ea631248245c492313693b1248245a63319a6334f9cd56f3533cd3e7379]:=by decide +kernel
theorem a2:Q 32 [0x3057cd047041b6243786186b460482407474582e37c1684eabc782d11c1609f8dcc9349c429c944d24dc72b8c6cd34d51aa9ee6aa69b8d5702cd955ac735466a8cd34178dc0b36535466aa6b8cd571b8166b8f02cd09f000a000820008c2747412e8961add3c7a6d7407e231188d46a31188c462311ec446a31188c11188c47b1c23c23c23c23ce1e3b7471decc7611e3b42767f78f25a238182082040a284c059040762847a0428d0410208028aa86b20428d243b40a1450050060804280280900824012b040240251d01618387a42a4928e8f021c9684f09701de223c037914c9404a2a121b50206a510303b10224f62524f648a878131034506c40013234d428354b04a91b1026a361be9a6c51d41040142cd104126c02947137b14301528c474020c8eba2406023d753aa289b4284254136859a26d0a104da49c4deabf07f4333f81524c0301dc0313624063a0109bc446162ee204788c41fd08c462341011e20460e38dcf62846286b24c471d423c6e649a4e2e9289a49b8e5490d9a69aeab0b34534dc6ab8166ca6a8cd94d365c6e059b29aa335d341355c0b971b8166b8f02cd71c51d4a38927145318ea30b4a38927103bc453c54685c50ee25be4538e82138ec05d80c80c064f604940486d48a3a6a50d510322064754524752924f52dd2c49296365c69a6b8f214d3555b214dd94c6894d06800d]:=by decide +kernel
theorem a3:Q 48 [0x12249426d50945411a86a527b23b07b14923a948928924024ea5250940f7085810aa28ea37648d090a924925184d46ea8dd36f51fa534da8dd51bbaebe94d369351a8d1dc3bc39c7693f5d4dbaeba23118423f446046235188c08d08c461de2311a0846231188c46a3823f708d24011188ee7888ea4230847ec02311a8cd084669a2371a069a0d061be811e3408f111d4bd4820928e841073a9e842a1e84285b20046924924925ea41251d094742150f504b2090092141b4104104660823306d0df0c7097045d9820b210e0dad3b41659b41198cc5018368233041598208cc11984ed1d85fba08a0828a20da2da0a36da08233c06185c80592423c1d1c06f80d7084faafc223806f0364104081405904035d021463b0cfceba104280a351ac526b651a8d243b40a0534b8697006c82040aa5002082040b284d0974a10408a05428951a0b40e956554a8152a080142c065530c5e8049f4e8e831d21383fbc7a44744b40ce00400a160021180af413a3a0bf484f8bc7a44744b40bf8dcc9349355251349371cee229a69aa335534dc6ab8134554266a8cd519a682f1b9d36535466aba535536551e374a6bb8135a5c47008c08ca78463011811921b1b1577c4978a13e214f885b88d11c15f9]:=by decide +kernel
theorem a4:Q 64 [0x12251424128a2628e8416510222b9c0ec4a45248ec03b014614788493082040a1461278e2910504088da7428fa740ed468ee923c35be21097a7446d24931423d02849d08b851cb030a3c2d4e842d40816d1985181dec810820428d3a0769d0a345b11b0164e851a492681423e936b112f4962234173d0410c72543894c820928e841093a08248258259629243b4814920521408f8030410408140c14a0a08102a082944a25940581681ca3494a81492494f52492117414890810512052052481481493aa28ea51c75451d42cc63a9271d4628ea29c77110fc524c41d649a29c763b3d81ff247603019ea5b6cb7bb651e023c21fb34be4288d61eec3b83689b00511c823c30180c92cb7ab651eda3b90a23587ba0db4a2406ec36cd2fb6cee141225c36d9d961785186946d2e965099b8039502e35479dd2ca05ce894d374a250936a688208296a96a082942d28a1346e12e944a0b900a08963a248e8131107c446286863314286a213134d3450c4494a1c54324dc6886da8d35534636540dc69a81a81a6b4b9b1d361a25c6ca8d34d372a8d05808d425344b144a284daa128a4140ff42358a412dd49ec8ec1ec9ea91406476040848409b]:=by decide +kernel
theorem a5:Q 80 [0x10945052453d4221bb82cf2080c8ca420920b52485fd241449242a40a4920a5490590afac9249240a40eef211add88c479638d6870b2988591b89ba862ee92fba485bd282ce114e253d0858a3a1042be8205a0904055c2c8d49249a40b492485484dc53d251d4921474b252d48142d48142d48208409449249249475259296a42a16a42d48208249249200814058a740ed016a8d5a0548828100a49821300a09100a0862170d6292492365509355904244fe1292c621c326324a14916e42cc49289320c4da4c251c4896824128d95126ab092524488d132d252248b54c4932124924a3262612070e4c408c1a10d10069bb6163ba12ac123b6e170b9dc2082136a201c28070a4dbad1ad1ad18120205051248140a1410a2408292050a080d049240894051d40c75240a0648a250984a2a28ec06a86892491d924754501501812c0240148612857349040e42a402970d800104920548920a5494042a1a137412492481481490282492482962481493a10a90092492]:=by decide +kernel
theorem a6:Q 96 [0x5000090404600428eb9433e1add073a25a6d74ad4924864a5a90285a902120821025124825d249215249240a8ea490cfa4820805025144920520524920520520829e80a2c30090a924a09fce44bd23e0cbc0ff84b800f9132130935258c42864c64942922dc85263289251264189b49261289248439225a0924916c8a124a40905a84da890864a206076204492c8948ec4900a5a16d96490a9242a492511713bcd48f84b81ef24de73128a25094520a0cba50111e2904b74247648244d8924754054044f448802a0302511214952809a81a849049289124a0204964401501490412752410aa3aa040b51474214d8e335219249249252a29345d775d6d06d0757463dd042630e28f6828a3689fda8b2edaeeacbb68eed75dd411410467ada3b74117f4d8ba828db6da2da7b66db75759757695a947420863c25127c206242d085094415a80a304b249249256a51d09296840c485a825104530b24804924927d25b296a408487a94b524102d2081410816c6a40240a40a49257384a2824a0c3a912096286ee2fba1248ec96c89200c883f20b54]:=by decide +kernel
theorem a7:Q 112 [0x4104947420881d043fea20a3680a12c12c12490ed2052492052b9a41251d09240a8829424b2092012052052495cc5cc00692ae610408140412a1040814160335d084a0b41032814d12a34168136540b485950a8111b006c8208094208212a12e965082945528951a0b5b4b2a49252ca02005096c02a9862f080a861d72923c41c3bd12d267a1af8828cc5098904b1416fe3e7a1248ec96c818f1240192e704881010400a960162079c242fe87dd16c1cd12d18d0d3d0cd268649ba234d34d54d18d95234134d34d40d48d35534d54d341a0bc6ca0d34d372a8d04051004d36e62ee84788efe231230b7a77a478eb8f7a678590453c061681801b216744b484f431bf44b488eb9c3cf34c60826c4a385a28c30c35a4e04802be8b9799523e5acf0592e54cfa98ef8c492090de270c4da0924120916924e157459a9de6a479a39e684f9a99e6f3431d7268649b8d069ae334d35534636540d059a69a6a06a069a39e69aa9a69a6b8f1b29a69b954682c046a129a68e38a788cd3c9349118df92a334935c6238d9a2334d3546e34f735534d34166cae3acf34d719aa335c669a0b34166b8cd34d519aa336535c6682cd059a69a0b346dd052d4829e8410435e824a2023131742c924d2e90292490290a069c0182082040a060a50504081504101655282c0583a0b09895240b40a965]:=by decide +kernel
theorem a8:Q 128 [0x240265248142a14109240a050a0a49209b4081da082043aa248140e5995144a7b2289498c8a2110305b2489009948140a4850424902ea750a9248142a084645a8288140a44a2595144a124a4a291492d82d4249334bedb34be048070a36da5c30070b284c6da594dc05170a25c6a8f014512e129a09ba50280604286808a240042a000432c020120820103846e870201001a5d0072350823912a1a48052d1312312121524854824a1ce1ccd507880f03de1ce72944100920928a25010975e259049205245242a504710dda25084e0175c0000a803bb080453005005490184a02406687082410383a10350002140940034b10408745b68b42882040a86b45a834c5b6a16a0b205029205036c0c1b41d5d3d82282b317509da3b7411f74d8a0a36db68b6b36dbabacbb80c30b940000908d14f018f1c82070a3f888782584cf490410524bc206242d0854083d2882b501460964920df492485]:=by decide +kernel
theorem a9:Q 144 [0x1143d029940a04123f40a050201152952492490052410046e144924a44083145145014bbeccc3c51451926d248bd42649233018cc64119815032540a05028104668109240829249216a4820089c289240100800a250b5040d05aadd60140b65d6014c81558c205b2ac6104253487c23502d205ab48dedb46645e44ed3b4176cb282c87c17282e555da0bb576abb557682c16bbc165936010ba0b1c8a1816c16c29782da47a1383e7dca0a45011bb4124922a16e16d73d4be213c2dc3e75ceec85f768124a24100138128948a250a496cb6696cd5173523cd50734f9cde5649206a410591b04623101228249c2e250a113914094824b12d9a5b3535cd5073523cd73f379412094414a92480212482c524924814814924a449252a9124820924902d2052010050586c1005004200ac5209b40405040e42a082081d377804d80045244239228a62744a696a14200a1523ec51d4ec481742c86ec02876348200603200426edd777908c988d482354364]:=by decide +kernel
theorem a10:Q 160 [0x242437044173c92872713044202492ab267a81201248b4900015004029a00ae78402298482433cba40215040e16a482010384a01a00024bd0281051e81850e815ea0503eacd0212490292050a4fe9044ee9022541137840cb1a48140a05020c93e934b16b5404482d8940948a2117a249244238692ab86eb4404d16c271a8124926ac8d129a81631a69a9244c894052654f52492089bd0524492481690a921f7c2cd3d175b010dbac98209a03a58281186c4189f700de18364fb8160360aef5a01d68c4e0143d036bad4f455109505a515442541640df421a412c10490094020101b00a11a16a0808d43c0abd00b4530576014c8157a3d5e829af406d3a0a6822984234924977c360fbefa08cfd05d0499fdf4a7e92f82c94fd0dfa49e1b6437efaefaeb330e49a4ae80248058485a4a05844a48df4d0899ea245aa626484924a522f418a28a280a29fa49f14514f49b492649203018ec064247145b6d24769822821316594160b04504581aaed05aeed0584ed55daabb4f72444c3490d8809a4aae1a2d84e46fa0d2493502c1a8160934234d000051282087a682c20584016ac6104122102c2351a1b4816902d29228a28eaf6288171451d40b889263a4db2405d9157019ebabb]:=by decide +kernel
theorem a11:Q 176 [0x1028101240a495a2cb5029140a14109a05041020a0028ea89249251405225288a51d48551d4828824924b6c2ca1380e89b00b823b1db70b01d8510474426d64678500eb434f0b4118644122d08d751a0d05c2524046898ca263b90b092469202413912492520904a497a890042050b528901420124924854828ccd1044b282dfc2a74a45224a0323a028810b208a7f20b1c8e568c0a3c16c2c782af4ef25831ee4248269a467412492b5428785b5bf58f84b854f0c6b929f467409c4a048a8024904a25224ab513f9339a5b3563cd4ef34a5cd319bc81a2082b4208202a04859256a489dc97c165b05ac7d8c960b31ca7ee95a924164a5a90b52042412482492490b94109c4a49084c651324bf214916a2641a0c4826d00916c4a00221203220429018811128492b9a5b253bc939929de498e72060820ad082080a8121656e49226f24f0596c1777f638df0598e504f9943e2d6a809320b609344a7a848a2110a24926d3287c5ad5011200dc082501892531aa491542215440c4ec92459f]:=by decide +kernel
theorem a12:Q 192 [0x12896545129ea9325b1b548a2125b05b2492331201329240a050a08492041485052490b5022d41040c7544082920502084f2cca8a250289484c91d51088181d924923a0000ab1c41368100b4c662d0d80935104da040a8264245d00545042d4092eb4c268948a29a690285351b631112e938a11c88940925124c84bab2245b1030941fc492493349b25102416894a026849010192412096200a80c4a03225140da080281f750bdd6a88a7ec40115021642811fa05c28d1d801144f403019002051188d08c1023c2340462a0046230234234a348464ce232d88dc1c468b1196788cc656fc824544c0044240644085202a44a124ae232d928b24e64a2c931ce402284c0a02c81080b45483e01408050201c2da82282002c28c924924ea8a0212883e9474206289448251ac924924907d242311a883e947520628a029040b41208140008d35248169240a40a490099492050a8504249020a492081093e0b3ba082063aa24814082132512ca8a253d5129bb857f2288440c8cc92477649fdb4d6ac0ed1b185dde186152031b9501058d5270a6409b1d016c85372b8dd80a2b3b8140a05c58e05457e0540814049b081082144a2c0d0410150a252b70b2172a921502d0a85]:=by decide +kernel
theorem a13:Q 208 [0x2094b52912414a928a02262e84124924920520520525124964922275ca44f873412e939d01fa49049031252a48241241449240a49242a40c5140825102220644a24490ff25b27924e6484393ab806e8211042928925649249249288b89de6a6bc40784b926f398829a224292a50111a0909208241128089289101540628a2252808525362a68350364904124b1280c9208e808190c3d249f496ca24fa0901520624814102d0482402431a924902d249205205201329240a14130742820115243b490a0a49200814141040c75440a05240a072cca8a3b26894f54422924754422060b649240175c00014c029eec2010a80202480230940490c8200040bc25081a80010203a2ef964d819045feb20b1ca3d814782d82ef0e0e2deaee0c7b99140424114d70d04924a143c2deee5fe0b3c45c31ae7865ffc341120924004fe5b2df1572f73180bae0000bbc029eec20114c01404984802e7184a024062df080493c25081a80010a016b8a7a40265248142a1410924810502ca492085742685410893e2d51020a481046681]:=by decide +kernel
theorem a14:R 224 14 (p [0x1b20820460828d0400585012505e92048fc135f179641e4b04c62cad201248282f4960e8088dd503a35fdcb41be8c601bf0bb61188c61b60230bef8611e1bd1b6188ec014c1c5e4535f1df2c7fc33c5667412094414a92054480a1240049248149248148149205049233aae749029422f85ba0739c0c78639ca067d06180dad0319b8000d6e0e0e0abc16c2038f785b831ee44012430b4042ea98c0009168a9d16e8663e8968c6b990bfca7c85ccdc77ccbc09ea665f5318924626d249009176c48249c4826d05ee59e694b9aa0e68db9a13e69f39bce5b68de1b6030c723b605de163c29784071d70a70acfb9c64f34c60826c4da8869e186186b49c0900b9dc1e5e655179501c1758f2ab7d4ea63124824378924626d18024139124924b7dc1cd58f3545cd1cf346dcd56f37911c02302329e11824461b023186c65ff158fc54bc4637e2331f11ab3d0f9c62f3411c106d890de181235a30c0902b7dc1c16b1e0b52f71d6b82d59e53f7])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (s a14)))))))))))))))
end Cp10u3d4
namespace Cp10u3d3
def R:=j7 B p10u3d3 p10u3d4 238 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d3 i n:=d1 Cp10u3d4.safe ok
theorem a0:Q 0 [0x48951940c75032d40c65029493d55f4d031d40cb5030140b20478a7a8189074b0f802f402780ad9921b41b889201726d4d38c936c67d59c77dd633eace3beeb01b46701646701b46701646681075408a5031140a0597da14109a06d40dbaa14109a050512050a8140a050a124816566854902850406e8205a152408967a255001e818ea05028140a65244a8d340c75032d40a51455a8ea065a8180a0597dc51421aa610d53015492a224eac9b5530126d8cc76331d408301b42701646701b427016466080fc1b41b41641a5660c8e9d4101bd20da0b2fb7dd2fb05974ea0b2eda69069483d3e3a4fcf4807e9b697ddb4ba6976d2e97ddafba5f76bed029028102240a15028549020bed021248142a050a903010dbed0281f56685042681f5f685042681750a552215488502014ec003c8442a205028140a017a4895096bd8a5a8184342a514f5066b54c52d40c0552433f3c53d54c85530154921b54c265aa994936cf67b19f5f71d21eaa9a6030180da1384365f6004e00201031089625415207601008082a4878310a08510d201fc5114aa487a31082135490d0b6ea21a70682a442a914a14438a8c428574aa7161aa5528542c00bc26128c04984a1fe7a4c00793ab8e9309a4f7fe38093090d9efd3ff3d26136c75074b15d301245748af27000e48ae926115eac941b2fb24374b2c966d25076ea4a34c2c90da0cd6486c9649649b4945074b24364b21b7d936b2fb26dc2e1761188c61b0aa309e51ec04605c303c3e14039462375d1bd1b6c3bc00a6314c62aa7c562b8ed34e90743f8bc84b04014821704787410390a8240612834460231a31a54fa62be29a7487f4635c83c3800d251e1c2040a8008271840b8c660540df421282d0a250584d0344a6ca253550902d02816633190cc64362bb0d34e4348390d03e43e57aa68a208292a92a0802d05a5942684a0b43495d42491d80229efa53df4aa5e96d3a2ec7a5b4f4fcc289249028501240a4902854100a3140010a1d49028104c6098c154bb4d33e90743f83c8281f4925140524804820924902902e18e18e2a5c94cfc43fc31ce6207f0b85d847861b0b947b0118170c237728c0b851860a3176d94600a6314c62aa7c56878ed33e90743f8bc84b049042e812081c85184a10c004634634a9f4d0fc533e90fe8c6b9]:=by decide +kernel
theorem a1:Q 16 [0x3b5b3db2da0974411f68b6cb282e4728a817945941728b28b2a4bc10f2cb28a0b3198e76639da07d34e99f483a1fe77c815461302e082080140ab2085082740a8102a518ab0c947946924a34855ff8a91f1523e2a43d3673587ac3c5e5240a092490a22481490214a92c924924bff491f491f490f8734b0f491f5c8512492050a02481492050a820814a301442875240a0528d460819c1e41487b4ce602f2582630794925140524844820924902902d2805f9cc487927384b807f8639ce170bb08f0c361728f602302e1846ee518170a14628c3051e51ec318d802815c5e45e454ab8ece6027258a63096092085d02410390a10c25086002027ae57292af89cd12d01dd18e28ea1628a229cc63a8c2d0b124e5aa229e23b42cc47794c6371d04271d80bb13720301901b7576eacfeeb77b75769cc02e87fb7991288121b44c26d410868881110303aa4912524f49d593ab3fbaddc9d59273250fe4eac9e406c120540b0502101414c20816104105e8413a090894490836924d3b2b7756eead55bbbbab74e600f43fa490093a94944500de10aa3aa042eda4b0dc94a924929ab9ab9db15adde6ae1ce001e720820b69b28cf659d4119b233046608cdd60b0596593182bff640ce0815d906c60b65d60bd5d8d02e0a05d905b2eb05aed97582d76caad975b3ab2eb6467213093dfc2593dfa33e7a4a31d26d8e931564c2613ecf4931c5ff9205f804f261b09f602c954dd59b2cb192692ab25125564a24b24da4a3eea4aac16bb26df4664aac16bb26d0d92ab25125564da81040ce8140a0402d0300be815ea0503e8cd0208cd209329240a05028506761249942a050a9208142a045a82063a81843428a8140a04119a04109814502b81402284c02284c0a05ca302a0278150205008040410210428845c1eb40a8100a141428213108213410428150a2101649a1728d242aa50a854ca489519b65a819ea063a814a280aadf6818ab53d40c75031405031421aa610d524d2ad254649d5928aa63208ce7b6eb1904673db758ccf6333d]:=by decide +kernel
theorem a2:Q 32 [0x62127371371619aa3c4dc69c5d15e3986694f1c7151e2c3c71c69c5dd8b0f3b8d38a8f151e2ed38579dc69c5478b0f1a547ae2c361847f438b0f639dc7278515a65f3b0f8f1c9db83c43c7279a3fb26f3bb68746c1a3025e1de773bb6874230d081743a1b597a187062b61e740a2cef42eb2f43a115e168a05d08a45610714e840ac574e6181442e845dd45d4616e9e9d1764610f76d751751659ddd30ee84d176d76976bac3c1ba1361bbe38420f0bacb41d2df6f347076eb0bb5f68dbaa3ada89ad105105dd4109da0dba82134526ebaeea7b4e78213b41b426080f507fba0ef74f4e084c1ae0b7b42693d9a2db4617682bedd51edb2b3775b466c8cd020ea8114a06228140b2fb42821340dbaa14109a050512050a81b5028509240b2b342a4814283234114d0a92046ce7a3d52c6818ea0502814083a82882882ec2c109da0d20ba0ba7b06d06d0982cbd511eed2e8243a6d09d2cb469b414f684d1c1b2e821309da1364660307b80f1603c180d6603d646cb65e0d96fb437a1bf565e0f06cb65833fc67e765bee96fb7d80778008040c4d44b12a0a90a300d3a8040415243c18850428869c1aa4860e710821344300aa6dd4434e0f175d54886906fa0a9b66621c5462142ba5538b0d52a942aa45098a284c509bb2ba3b045045142613798a1374504504504509ba13c1bcc50982b31426084c26ec20dfa610427084e904f82e820a06ba4856a12d02e296a0610d0a9453d419ad5314b503015490c19f14f552818602a915e4d530572d15831c860bf948ae19ecf610fdd1c7487ac060301b4270864365ba05ba40a0428912d4a92a50ed02810925490f06a9490aa9a7c71140aa517daa4109aa6dd552084d054885030a14433d1ea94aa63aa954a150b015f0984a30126124b9e932c64829e3a4c2693dff8e024c24367bf4ffcf4984db1d41d2c574c04915d22bc9c04f8ae524c22bd9928365f6486e9659283b75251a616486d066b24364b2c936928a0e96486c96436fb26d65f64da994912a20418ea065a818ca2945156a3a8196a06028165f71450c6923f00fe80ef014092a224eac9b534e52858cc76331d80bb01646701746701646701b42606082040a284d00164084081da0820810a30103ae62ad9c042a0520a351826304c60a07d34e99f483a1fc13183ca09240c5010920817020a86811e9240a40a40431c31c40fa69d33f10ff0c70c739c6e649a4e2e9229aa928d0c9c49a69aeab0b34534166cba5371a6ca6ca682cd971b8d94d3c39aee74d974a6cba534178d3198e131c281f8534f0a69d20e87f879]:=by decide +kernel
theorem a3:Q 48 [0x1d86be51dcb08edd5691d8a131d84e9a5da5da45a666284e909f8de70b2d974bb48b3ba6965b2dd61f8c586165b2e9218be375f6284e90d38023082040a5301a00211a08111b4033e801454108d02233c394d98e84692055cdd4d7ba4b750be127523fa87ff4960d7e4065c006841020540034208102a00515046a04d7182c2fe8d4902816b7f4590da2e4342fb0d78e4343f90c964306788cf0e49a488dd24535c6486cd24d119a69aeb8e1668a682cd94d34d35c66ca6ca682cd94d36534d34166fa6826b8cd059ae334166b8cd3535e8b6192d8685f61863d8611fc9a1fc18fcc6d98f6cb6861c360b0d82e372ca0b3dbca0b9417285fc17282e58182e505b8c16e30582d35e8bf192fc685f0bba91f4687f05ff2055184c0b8208200502ac820805bd3a05408156028a324534927535ee92dd258ed5deea91fd58782df9c28ec2785db1c30d85ca3d86230ca31d859c3b9460a785186028211de310054d78a4b142be2a17da3ea4725a1fd27b3da5db4a30bb1b86c0600658048904b08b04b0157085f3548e154e3662857c5145845042ae08a08cc5098a2c22822822cec1098a1386921d208cc6628a1301d213f061a751706090e9f190df60b2d9714750b144538a08e3a1b85a16229c4538829e238da1608e362345388ef9e82139ec04193d80c4535e892c9685f44968845c3687f057f3224a02455229e841436204440c1ea5249ea927a4a2c9258ad0be492c90879287f2414e4851d1de963894b1b2e371b2e42cc6ca69ae35b6ca1a25c01a135e8b1592c5613f15a17c564b15841c5687f15ece28ea163aa28a08e3a94714513b1d11a8e3a2311a98c067b27b01064b535f692c9685fb426f6ab9c3687f47b6e84dddb5db4fceea2ed2eda1374276bb6bb4bb4bb4bb426e84ed65c2c376986909c2cba51a5d23319db6c2d976a36eb6bee965b2ed76d85ba1345d69ba2c2dd09da3bb616e84d17454d84bc509ba7a7b6163b573849dd15a3e284dd3d3a3aa211714676ab9ed46dd6d6dda3347161a6001480540e8a9a601005201410a50a1da61681008a4522b08214428114a649087af45285f4662da616894292892c8b502a9408a3354d2cb]:=by decide +kernel
theorem a4:Q 64 [0x96cd34b3dd6c74416c774d35b2c0e3a20163b6c2c5b01db0ee26c5700bb662d8eeb6d85eb41205d6da8bf80fa4a3ad168a13cedba8b49a45a4a0c5a2ea2d175c23fdbdd2ed846fa5068870ec6dec2cbdeeda18707a1180ba1866636861117e87d0988f27bd10d2cbd0c2cb16d3a1d0da22711e02d33bcc316eb446a3d08a7422911d38e84520549b49369d9a428508209b43b4ec30b4ec53d42841420142c86d85a15d09c453a2d14422c2d0ae84e43a1b444e2bc2dd081699da840303ee019089298e8044221f159a21734415815a1188f115b0f111015d3108c4788ae042b8b115b0f111b0c462b023a4562b107a1190c0ae9c7115e2c3c2bb4579873121a505680a2b159f7e0ac862bc8c548ad53040f0984db3d243ff1d2658c939c4d930984da7bf65cf4944f7e7778e9309a642833f393057939e8ad8703ee2b949348af662b9492830d9ac946d659283a5964da1b6592ca24a24b28bec941db4b25126965f64d24b24b24d24a0e93f3dbedb8bf4261bf4378bf426d3f6d8ddb0b3bfa61fd0186fd0d8cfd3d3e2c3de8a6e368aff4061e70eb86c071be5a4d361b6ddb8b69ab9ed8586d661b59a36a30b698cfdc5fb6fa1bf436b3f426d3f6df6d859dfd30fe84c37e86fdc5a3edacb8db2c3be1cf0dc6d269b0dea1bc1fa1309a213b6161b0da36a2d35efacb529b9352cf4366b48ca139ed2cb42fa0388352af5453d4a39edb3d42c51474367b40b8a0285f502f11aa3453354f4de59aa3b1d92c7603018ec80c0434c001a6015134c02254400282d02e01410201698cd0548f40a01158408e5a091109368b534e957381552084c5a2b2d324b2485492834ca698233548233548233140628a031427eca094c114114509b2de6284fd141141159608bee0c50982cb6582cb19bcc509e4e105970b2e9f18a0fac384104461e73446688c3be6a8c46688e911fa23c988ca62b34462311a8f278311b0c462311d223f447e88e9c9b67f11188d4623c988fda447e88f27888c46a311a8c479351e0c476e4d962b8446c311fa23f711588fda46623c9e4dc5f8b0c574db0bc4862b21a0eba5ea97281cf52c4214284bd5ec51d8706a908028586761486d3f3aa7d09886965a17d098a57ba1d088fda4539861451c74531d14c0610e00402284c574574504504262ba3b752608ae86dc33e16f04761670429e0ba082335bf8cc38e4b42f84bd78e4b43fea0ff07505105105dd61768368213d6905d05dd4f68370427683683abb4bb83042643a6da51c1d30bb428f6a2cacddd6d0984ed65d858ae8a130451982284dd51baa304504509baa30cb94c11d83e82e8208cd6fe330df92d0bf0b5e392d0ffa83df0b85d84623186c2a8c27947b0118c306dc14f0a01ca311bae8c137808e3604600ed35e3b258ec35e3b42f8ed5ce5343f83bf9]:=by decide +kernel
theorem a5:Q 80 [0x1216fa4ad4ad4b2505ae93b121ea42a4a3a9249b49539296a40a16a40a16a40a08208409451249d4a94924854850e1269316785180527a80546130530a3c5461269d0a35e845804020209d0824988526cb56815220a0402926084c420b2d04880505488710856e9278a2fd249354aa514c92458e49a4e36544fa69249a2bf84a26c243649a8b84da8d95126ab0426d26128349631015b93098c9285245b90a4c649c8924a24c831369249309449c8924851c4b41248a7c9245a49227f96da2af96e565b85942701b427ad9525f2d255968965ba61603a12ac105b1db69785c2e770820b67a4da88070a2d04279115964dbad1ad16e46d45f8c2d24362d16c46130945125180928c774c8c74984bb0126128aa92f8ee9ad8ea2db25d80938e2a38e8ae687145f928bba928d30b259251d6dba928d2cb25145b64a389d6928a28bf24364a3ad26d4ca48951940cf5331940a0594a28eaacf6818a02816454f2d40b3ac51d40c50154c65524a2a9848a7e324db2d25071d8ec66dd63aceb0180cb4109c6597d83a82882882e821309da0dbac2d105d05d3d83683684c165ea88f7452ee8228f143a6c260b2d146d13fdb0b4596cbb684c26c8cdd19af57b944da14209b428b502bd49b9a3b6c2d0a100524d3627716a49cb5255e3b6c2d0be80e231d2bbc021b19a49a6d27f87685026702eed8b524e3b1d09b042bf1d77500c04097e093c5a9bd426c109a50a488694b928430854210854214814920820924a3a1052a5128e845389404249f9a0d5904920aba40a49240a428ec4df2d27a7059e9e195d058b28baca03a7c74b2e1a5df1eb4d22eb4b2dd65d33376974f8e9463d2cba69a6116174b2e9761f1bb83a44af49f9c4ce23372259a68af130462342b85622b61e230ae12621590d08fd11a1590f115b0c56234638ad08c8604748ac5693f15c21e285158872145621255388ad878c830ae12610c578cc4862b1584fc9c7262420570864922b958ac4284be92ca12d4b10850a2d40a514761a5aa4200aa6112b8b503147553215080552a98742a902b21817422dcc38ec74422f8e3aeea01808b410988419da127a4895096bd8ea06284342a514f5066b54c7503140552433f3c53d54c21b0e30d530154921b54cb5530994936c6486fb8efbacf67b0876eb0164670180e9ad9eeb63a20b63a2d80edad89bd6cb0389b100b1db448e2d8eeb708ff0ee26c43f00b94ae1371dd6db0bd6db8b01b2440e050d8cf5b6a1dc9475a2db426f9db751692d3259c88b6dd45a2c2e5b34d6cf4400c745b01d35b3dd6cb038e8825a2d80eb708df5ba110bc1826e3badb597adb616036487fc06f5a292518eba2d14279db70609259c88b45b2d9a6b67b858e882d80e9ad9ee9608058edb0b16c075ba1d05700b986218eeb75a2924e605a467adb6164e8eba2dce8149a4967222d175168b0b]:=by decide +kernel
theorem a6:Q 96 [0x490290492f42892042952052c92492010b5d12d12d2bbe073d12d2c3d7286de92ca12d3b10850a2d40a514761a5a74200aa613f38b50314755321a500552a98742a90490c0bad16e463b1d168bac761d40301843845a084c5b0bef0b1b01e17611e186c2e51ec0460a7946307728c7a28170a30f70a308f04778093167a4f6693e52693f52bf2d264bd998f6976d28c2ec6e1b01800164004091b308b09271c849f9bcb04b0d978a25102514a121b4a283670808d288ef88181d88181d93d89491d8a03103091639235f133a31c91a3922072402f224102515090da81086a8818258811225249ea48915f924b25a17c925921ff24964a1fc9e6459204a2898a3a1050d881110303b12923a92923a4a2c95d38acb648cfc939924b275648d5d24804bd4a3a12834f08553d502154db4972490a924a22e249e12c568c7833781f780079ca3bd211e252c6cb8dc6cb90b31b2cc6e556da2c68971a0015ba2c5692715f22b49f8af662bd98ac962bd5c1a3c26130925c7499632467f1364db0126130944f7e7778e9309a642833f3936c0507a922bc98ad87066e2b84326915ecc9218ae925141d2c94490d86c926926d419f9c9a4364a2486d1a592cdba92ea0f52690d9f9c9a4944364db484c96506fb8a3a858ea8a28238ea51c5036a29e88d473d11e59407d80c76031d91d92d157dbdbed96ed89da8774497698e54ddb6db0b423ad7ed1982d9058cedd57632fb755dda31fb61768cc60e2df058cd362cf05db2c0e540b82c58e0b5dca2af05caab3ddabb058ced5d82d76ab75aaed058cc16bb96db6db6168475afda3305da0bb5760bb57768c5ed85a6c062ff16b82d360bb6d5dcb03058afc17282e505eaab3dda1309db0b5d82d56abb416331982c1d7519383adb03075b6060eae9ec1d455d838b441b41775d6d045d4165ea88fb476e822f74d8ba82cb46db6d175b5b6cdb6eaeacd9153bab34863e92b52b52d9418b8453090f421da56a51d0821da0a95061e1031216842a16840a882b501421825b629243b4a94924a94852f20c1e482390917fa8e930120b5198486d406128a09282f78a10e24128b1405df05ce8415c923b25b23b210d2910064633c8cc16c40c828f]:=by decide +kernel
theorem a7:Q 112 [0x96d96db577684c16c82d77684c16bbf1da407b61768cc7ae377058cd37b369db2c0e540b82c6be0b5dcbdb05caab3ddabb05aedd61c7b6160b5daadd6abb416bb05aec675b4ca48951940cf6551940a07d4a28eaacf6818a028164fcf2d40b3ac51d40c5015b38caa4945230941ca49b65a4a0e3b1d8cdbac759d603018efb2d04271965f60acc10d821b07d59f4fde98213741a41f41f467d343782cbf7a60ba0fb4facb0597e8243a436cba5961ba511abb233f7567d77162ba28cc1758a08a337546ea8c1198a08aea8ca628f3d27eba0ba083a8c9f520b89bcb70b39ea4b01f98d21864010128f0c081e15cf2152081c14690c1d09dc23c008c0010c7d101d0ffd255f08fd241c24b200a09478040e42a410212184a81a00d90c5d12d0fdd217f08dd12d21fd722e60034940815040b00208157502a0802cd742058941603410a2535d12a34168d5502d0225950a861e8b8524f0a4fe1117c21a721a41c87ca1ffa4b683f752842143b16a0528a3b0d2d521005530ccc5a81875d6daa42a9847cf101699daa53b0e85520564302e87530c76422117c71d87500ca4431916821310c23ef4ea9a28820a4aa4a82082774b280d0c1dcec75d420765125100b5176bb5e91f3daecfb444f4b69e9f9a09205053d082087be824808c2a1a45bac924534814920523c3c183c1ebc463887c3cf120f071e9240a0a7a1248205a482a1a1dba490290202505ff09710be2170efc25c43fc25ce40f3c0182082040a060a5050408150400b280b2072b28ebd252a045ee8ba79a518f4b67c864ba520f48e1e8711a28649b88351481a6b8cdc69aa8081a6ac69a6dccd0ea86a04d35534d719a2546e529a6aa69bb0bbd162b4938ad18e2b1e38ac41e2b483845b80077e10edc5a820581d80ac6102ec67b712a0851282c75e82058950150a253474e2546a059aaa05a05a150a2e74590d24e434638e7c72e43483a1c7a4856a12d02e296a0610d0a9453d419ad5314b503015490c70f14f5531030c21c301548af26a982b15dac385aa6522b867b3d84321b1be3beeb21860301843b758090e76902904124bd0821bfc490210a90210a3243249249242df4377436f4aef81d74b0f]:=by decide +kernel
theorem a8:Q 128 [0x228ea162092614d1db616850d34124c249e8da142087610ee26fd01c7402088084dc00805a673699ce5694f699cc40e117699cede6448284a28904b4d08d035293d923b24aa282474448939927395a53c939921ff24e649cc9e524804a54a3a22843f085010a84a8d366c6849c69249287387392b15cae1ce07de1ce7314754410050b345114100528e3b82080a9471d8e889b8eba2004036907ed89cacb769ced09bb4cc76f6c5145098a3394fcf682d304662c2c58580c5098ab374dda437141198b0b04595772c0c17582ce608cc540bd8e505907c53d832d8dd72c8ec7282330502fb6975ba1da584fcf85185b9d1a5d2e59beda5d1b217e16e446d2e974b2aef0b280c02cd398174a6e12e44038760134162d046791160787729aabca9b85a254886e924bd49d217a89404269a9ea40a51049054a412484512808442751d0a959042b4924814914a94854814a916da41f168945a2d94efe2dd28b57a03681f46601b426001a50820402ad0edb4b168510408155a1dd68b50698b6d568b6d6d7a0adc8a0502a954ab4109ab4109c461309463a4a23b24771dd3230126128c749a55f1c74956699d80928e2c3c698ee305733b2926947526d46164a24a3ad24e64d24db9116164fb6ea4939127d2592436008c20810294c06800bd11a08111b4108c0a2a0822988dd41249342821374e6e9cdd4b3879d48fea67fd41fc4f91185108fd11a11fa224688dc6b08e211030df50c7477139e273c52ce230ef88ce6234cf88d07f13e40a284c0b8208200502ac8108209d02a040a0460514049242a04e609cc1398bcb0eba91c139a6f9493a824a280851d4a0210b1235649250e70e70e7b97039f0e70e7390a2490290285025a9249028549251b48543b423a0a40a0502c9cd939f2d2ced3573b299fb6276a1dd028289248504296a49249249029241474148149204109b2daf65b5e437e7b4d5cecbf1ed6d7da8bf14062fa2fa2820314117d8dfa53046633045f481e531515e3df1bffbe82367041d465faf2277463891c3dfa92c08e907]:=by decide +kernel
theorem a9:Q 144 [0xca20820ea1536139a5a8508200a1720a7f08028772475d1003016996da65b7eba59da685f487aa5d37ca6d27e94ab2882425085482110250492890f85b85b352cf10bf121eb9493f53fe449b91b2a3463658d046897214d92080e98d801b296cb62b2d8ad21e2b4a78ad0be2b5bb8af915a4fc28924902850132924902854904da48103b40040875020825b04b60a59d18e85f65a1e0f20a55e251659951252632202096206076405b05b0967085f05b25a1f3989570a240a1524805ea40a15249240a1504a7a1d4204082e96dd2dfa967463a17fd487faa9707989444a27d512514924b04a8412125b24b6234b39285f24b64a43c954bce65b34d6cf74745105a28b603a6b67ba5820163b6c2c5b01d6ee5e84578058e84dc775bad01b24e605298cf5b6b2c9c05145b9d269d492ce445a2c2c5a2eb85c2ec23c30d851d84f0ef6053118c308ee785053c287450237460ee7461801d8ab3717962f2c54a788fd5ce534d38ef911a58211ba84604653c2311dcd080e4288d4d01a2356418611e59bee5ee5e4a7e11bee588d34f8f223b99269223b9922304917138934d35534d055d4d171b8d34d5476682cd955099a6e94d34166e94d34166cb8535d34d5796b3787970a53e1117c245fc9a69d87ca7542628a28a22a22a22a288d95509a3551da34dcecb24763b24927b6acded52fc2edfb54bf6889f26ec747e600413600086580410410081c159e204820281ea21ba89a4a7887c24e934e889f11a84a18892842f4e3a53c42e4574d3911f2b3f6d9dc2d0f0c25c8ed9d96178500bc30174ba5d28346940ba536e79d00bd281416309702c0a252139f1e94e3d294fa507e20f08fd29a7879044f000a402c88e10428955205005229443082143a81148a4528568422aa614081510c52bd14a14863310d2cb405699716aa442851502a954d2877408a13]:=by decide +kernel
theorem a10:Q 160 [0x62104102054984c058a740ed040851a09461468015478854340851a48540a6c91e9be5365b4cbf2d3615fe4c693d9800b001a10081600a0241200004ac12e522d728b66f2d055d207c6ce87882620682c1b1000d34234d40b06a05c0e9a94409ab435d243a2c57c8acb62be457b31584fc57ab15ecc0c10410205016408410214682085028518a02c9340e51a485408247f07904b62f2c4be4b0553e2f2824a280849040b49241211a49240a40c23bce616f72e12e12be2a7d7214492050a90092052050a9208214140a5180850ea88140a4091bc1e412db4ce624f2583c8281f492514052482912082490293a94233ce616c939c25c253ce6207c1098233145b5769b0410466084c1098cc50982797b5769b85b25b058be08cc109a6d360927c140b821304566d69923c5858368247f648decda08cc119cb65ba6966b655dc14416c744b74b0f2fa596eb6585cf6dc5925b8c5f02cb74d6c14125c4b1d189c2dc88075a0124362d0daef222c2f5b6823b92467270b45a0127c0053012600a8020125c2c236102e0b404014841842802802100562904d854e11b101410390a10384282081c34243e02b01360084016816e1ded0e51e845c2e171c30b73ba1d0e7753b049e185b9dcec30bc2c213d0e84538a8c53a10eea403a1168213c88b0b093c30b728c6c8bfca3108b526d3648f5eaf57ba369372d5e80da458b436bb40a6c269452d4100502136a94df8e28ea76240ba086a9c8121c0287621c8bf9026e3a0180c21c7442084c26edd502091fd0281408150308ee815ea050208cd02084d209329240a05028506761248140a14140a15241368103b40885040875030868140a04109a04109a041237a05028100b40c233a0502cea810466bd40a412652050292050a0cec24902ea750a8142a48142a08116c645a820610d0208cd0208cd0281ca3c2ec23c328c6c2c6c2785da360a6231946308e37e80f0a01c2829e1e8201c37aa7fc1361265b4996ca690f29a53d18e85f29addf9e446235808d08dd42302329e11cf508e3b90b108c6924023ca3374c4b7896c4690f11a53c4685f1196c46b77e79]:=by decide +kernel
theorem a11:Q 176 [0x4a1b95776aee5b5c61ba6da6d85976b2e1b6928bd36d30b8fa72b2e9423bed11f2b2dc72d28479699dbee9955969a508eebaaa28ba8baab46d3dba3341ba8ba50f45d5590edd5dd1a24344a0e4355ab69ed5423a28aad767bb5568cfb7545f67b437cec9febb5d93dc9deeb19bec667e73f3bec9cefb19bee768cf423a9dc9bf3b7da11d19ebb467aed26d2f57b9442821084516a057abd8a5a8200aa537e316a065a8f2f2d5ec2da443805a63354fb83c812fc0a8516a49c8010426e3b01808257c25384dc3e3168213028176410400a284c0ab20420824c78150205428202c2a170a925ea409e5c13cb827971529e95742f82c57179490493aa28085131e9474216251649249240b879787978797c94f885f87978c575ca4c7a349898f51d42c51451550157552c511a853416a586d8e1b2c0649628e032580c51bb216cb7096e14a7c293f8527e8362b90f90a2490285040690099492050a9248204251c1663a482063b020502810592db25b4a7a59d18e85f6503ec96c1e62514f4944b2a24a281e133e4422064f6412c92125b24b694f4b39285f24b64a07c92dce7251f651e174b85503e186c2ca13d2e974a0178618d4c7e9403a500e1402f4a01d28074a31b84a0b65ba4b74a53e94a7a31d0bf4a07e1e456638a4d71499e2822822cabb94175ca08a08a4c794194114196c728281704b65b7d96d29e967463a17df681f9df205142605c10410028156408410ca302af40a85040594682492150a0b17c1443828871796aef5778290f179493a824a280811a53d4a3a10aa20924928c5f88878887dcb8aef8887890f5ced86316c30a30c66230a30b861408c0ca3c85190b03a12885c550e64938093e391c895899c960fee82481a92082361a892fcf32b2592fcfee2311e118271b2e0682c1a69a4b7185374b80c0b34d3502c206a482362c509f8a13f142788d21e239588d18e235bb8af9]:=by decide +kernel
theorem a12:Q 192 [0x922521259f5019ad814060b6000905938440b1102224a1252f2524e2b42793c92732524e4eae729051248540a05a092408a92482144a0b2cba08205c75242a14aae5272196c867341b45c866321f34833e52c7cb6cacbb71657f2b3d36d36c36cacbb5974957e9b6984f7f2d28479697dcb03a5f67bfd1d28477da23e59dcb03423d329efe5a6942382b304660b6582eb55a7fc119faeb7da1bc119b2fb3d82c1f59f41f41741f417e82ceffe82e82d905fa7b705b2abf7d65f7ebedd65d681046681046681408140b0b1e8540a0502080d030b0e814ca050208cd028104668504260115295249028549005242885042842c21a48140a05020f2bd4caf57a495fd33036bd8086df68165d7190df4d32948810628ca0628a028aeec95be28caa628c936c2aba8c928392331980c0632cbee3208ce331967940823340823340a040a81856740af5028104068102a064a8140a050208cd0a084c249020a48142a485a92045a8269840c21a48140a05020f22900b02d33b0082dd62900b34abe016bd1682cefe817ee8c02c020100144a16a0a9169a0b55bac0281608cc02816cbac4a2c0d58c205b282a44a84a816102cd5d3a4a905cad52a940b05f22cec55d8acb15776a11ed5d82fb64f6e0aedf688f157628b6da5576982282bb1759650582c11415d8b0355da0b5dda7b06d55caed3d82bb0576bb20b86ca9e08cfde982eb0406fb437823305f608cc565b2fdf4a8fe82082083efa094d6608208be86c1018a086c1f5df41049ff2aed9686fb4661be9da3305aedf686fb4660b7ddabbb7d2a3dacb40b86fd05da8db2ca0b29782e505ca1bb416bbb417682ed46d4416bbf7d0d86fd75bac37ea2c86fd0dfa1b7dfa53fe994dc37ea3e86fd0df4dc68470d949fd55b8c361b44361b7d86df689ed56fb45564f715960bac36cb04660bec11982fb0466283efbebadd6082083efa082f1608208be82fd3db8ac86fdf5df41049de535982dd7494d67e94bfd05e2fd05ba0bc9e8d3feadfa467ee8df686fa46643467d33bf4d74fba3e9fb4bb4fb4b2fdd1d24328bfbeba50ff5d21939c59d8a33145f65f4504504585962b2fde98b3b05f628ce13f3d20d208a08cf5f690676283083e90fd0419db2c078b5d949cf6efb5da9dd76cb65e8f46fb65eb3b35b2d4ee8477da11ca0e7e7d5f651f]:=by decide +kernel
theorem a13:Q 208 [0x34d2cd002e096896e9b0a208328c9b70d6869e185b81209f41650f49bf9c16af7059cd5eefdfb6576eac261385c2f541bea331984de6f38598df5d4c3e5ff1984e47237597bc670375aec667b75eaeba8ba89dddd4753bba0dddd6d76d74f6898bd1751d5d3d3985cbef6baaba89edd81ca5e7b5555a368cd1e9da3355aed1e99ed568814531b81402284c02284c0a05ca3c3b462f0a34081402284c020208108214422e0d189c028100a14109884109e16d411410a210161443946921daa50a85408261f40a05020a681861740af50281f4668104669049949205028142833b09240828142a48204183c1303a044282063a8184340a050208cd02084d0a297fd0a8114268114260542cb50a8bee8540a15028109240a490aa917072d40a4502850426a9042682081050a21014750b1d490aa942a165b697be5ba596eb6581c06d19e965a4979e5a0171db5b7a616509c07400b820b63b6d2f0b01d85104745b1d26d646785168233c8db4b0d3c2d045b91191169235716db2b16cb6cb6db684c660b6416bb40b82d776da5dfb6d2eb96bda633b7505db2ca0b2d382e77284c172aaed058cc660b5ddaab7ddba82ed05aec16bb19d6d209289d74a3a103128ea5120816b249252a858f89c78797dcb84b85df8635ca469313aea3a818a2a8d95440b1dc050aa8ce288d429a8a961b638a0322b2032d8a8bac0642c3953e12dc3cb8524f0bb9d066321f20004c41048802ba3308163b08244128da10488242241682491494a54787e72a55e552fcaed721a7be9f9a51466252c6a2513ef0b8f244220646620589092bf925b4e39cc925925d724c64f339db5b81d2e153ef8612ec2e174b85068ce8c6a75f5a01d68945d70a017a500e9402f4a30970057729fd25ba538f4a71d24e4ba4c70f228a5cf14b8e2822828171651410582284c114b7f283282cb6e283282cb2f282095bca6efb2da71d38e92725becc73be527524894a22947521624144124929542b3ce6221f1ce12e16be247d724a82129206a2632898ee42931d448d24241391245b8d2aff25b37934e6692cd2d39bab279]:=by decide +kernel
theorem a14:Q 224 [0x51555e05028171a9c0a8d3e0540814049b081082144a2c0d0410150a2534b8590b95490a81685428256f04b668f6db8b9d35e098d0209a1d028140829a0619fd02bd40a05919a04119a41265248140a050a0cec249204140b28142a48215d09a1502214238dc5a8184340828140a04119a04109a050202481492b4596a05228142821340a08204140051d512492049de099dc162f8a7316fa6bc15ff8bca51405225288a51d48551d4828824924a159e19be317f1ce0b5e22e2ffd728104cee8140a040a81866f40af5028104668104269049949205028142833b092408290a0a050a9216a045a8116a0818ea0610d020a0502810426810427b616509c0744d805c11d8edb8580ec28823a2136b233c28075a1a785a08c3220916805939c93e5b05999c1673163a6bc17abb7946ba8d0682e129202344c65131dc85849234901209c8924926957c92e5b34cbe69ccd15f9a8b37564f21a6d333380d8058698058299265f0d35e84d86f1685f502e01698cc00158c208100b4c269a621699f9c049a8826d02055484da64245d00545522d42d4092eb4c269a64995d228aa5a6eef54aa4119a698b0b91424948120b509b51210c9440c0ec40892591291d8894592ba71596c932b92732414e4851c9d5a75451d5144836ec511514b544e9aa1b2e50d963b226e406480daaf7b657096ed777da7314fbfbddd5a51451a80a8f540c517a23f544a3f60285f467144234288d14a3823f708e0324f6032d80c7640d953c365b8dacdc368b0d993c3663313f2146028c20bd08208815d1984a3f4208128da1040908929e25249294a8fea89e5513cab379517ea7bd1f9ed858d84f03bdc53053c30d1bc2e177b8502319d1846857d68075a01d6829e2980746c03a363011805329f94cb65359f94cf8e8b4594cc660fe4517dc594c15994c11411407e8a094c1142608a64729831b06360fa0fa082b329baccb6b3f59fa2d16b331981f992d809451321263f5019ad81404400125327088a6148928494bc94588d09e4a2c939928b27573946ba81a0b86929211133dc852632a12090de264245ba6049a5171196cd459a7335166a2cdd592357]:=by decide +kernel
theorem a15:Q 240 [0xa249240a14509809205248142a0820414146280a3a818ea48140a14504cee0f20a21c5398dbc960a47c5e5249206280a4905024128920524814bd4a19be73110f8e70970ddf123eb9d35b01d09823a2d05e1603b0a208e884dac8cf0a2d0467850d3c2d0434f0c8926e7c2d00b273f25b05f20b398d7c960bd5dbcc89450904a2898a3a105944088ae703b12914923b0945925a725f96c936b927324964eac9e52014b44db219215242a490a92863f859f3496f0dbf087f069f00df2251025144c51d004059b81b2205888191d89491d52440c25164a49c5684f24d9e4cac92593db9cc5144124c3a859a21434d049300a1536139a36104a302e518060f4191df447403014d84c7beb4ccced3e79487b4ce634725b4f576f31051120969a4a022306a42092091280891d40150f0f21265f279e521e49cc925926d727564f29208252a882154950081684a10a6c71cc68c924924854a22e730d9e2b487c39c19bcd5ce402284c0a02c81080b45485700a04028100e16d41141001614649248127f826bf04f2e2acdc63e9af04c62f293aa28084a215d28e840c5128904a359249250b1f0d6f0f2f966f062f1170c6b9490ae921188d442ba51d4818a280a4102d048205000234d49205a4902902942c3c2dee5c187c363c31a04135fa050281028161add0a8140a04119a04109a41265248140821340a1419d8045490ed242828142a480205050a2141031d42c21a05028140a04109a04109a40265248142a14109240829248204235c1557a082063aa2481408213649eec96c86e73183a6bd931b26870792512ca8a253d5129bb869f914422064664923a495fc92d90bce648bfc945926324cff39d91afb69ad581da3630bbbc30c2a406372a020b1a95f0a6409b1d016c85372b8dd815dc16c1abc109c5de9af063]:=by decide +kernel
theorem a16:Q 256 [0xd90410205016408410214629d7f0ae8414680518a02c2e518a9215028540826bf065609e5c5e58ffc35e0aa7c5e5049450109205448205a4b209240a49029029435bc4e3c3cbee5c1fbc3abc54fae428c00692820800584128c20802cd05ca1040b029a11a0b36505a481681690ed44f0fce149fc2edf847ce4354bd3f34ea02249248229248a4927502c76904287605016858ea4bd752b544f6a55e149fdaa5fb5d9e436d3d3f348289240a04119a05d09240829248204359c16afa482063b0e9e1240a05927bb25b899cc7ae4b64c6cf20f2824902a449052a4a02150d1cfd04924920520622e175e16c8ae7384b86386ff9ce567edb4bada1e183b85db4ba500bc30070b280f4ba5068c0b02e9402f4a017a5d2ca3094d040a25357acfe94e3d294fa507e3c70c7d29a7879c60c46293d8607371808c90de353e2e7e26be393e3a38efc30f812e20482170c2d153180469f45c744cfa19c3d0edd1cfd023ea6737a98c49209171248c4da36270245a6973239a5bf3498e69c5cd1d39a72f3410f959fb6c727d6d0f0c25c3bdb4b29dff4a0178602e96538fe974a0d181605d29a717d2805e946129a0b02894d1eb3fa538f4a53c73e177a534f1b663db286ce1e1b05da0b8dcb282cf6f282e505ca70705b8c172c0c17282e505b8c160b6dbacffc69c7f1a59c72ea47d1a67d05fc81820820410981405902104081da082028a85040583a530981da4ae681428a09a1c1e412d913d07e38f2582630794128ea8a02124102d251082374249240a40a50cff3985b223a0fe12e1bfe18e72811426810a249242832d40a45028140a08204148051d01246f749024ef0790510e29cc6ee4b0523e2f29205049249052c49029274215201249249168b5e8dde910f0e6896923eb9]:=by decide +kernel
theorem a17:R 272 4 (p [0x44144177506d06dd4174ecee82133a79bdd360a28da6e7b5165d65d5d937f92db8fce6bb0e3f263d41fe010081b208214149d700a04028504ede01c2da82282002c280923b3a48127f832b04f2e2f2c80e4b04c62f212c0240148612857349040e42a402970d800122d177d1d5d1e5f72d12d18d722e600349573082040a02095082040a0b019ae842505a081940a68951a0b409b2a05a42ca85409b1cc9f0bb9e149fc245f8434e4340f90f9])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (A (s a14) (A (s a15) (A (s a16) (s a17))))))))))))))))))
end Cp10u3d3
namespace Cp10u3d2
def R:=j7 B p10u3d2 p10u3d3 276 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d2 i n:=d1 Cp10u3d3.safe ok
theorem a0:Q 0 [0x50984de6284e5998a137706284c17d8a1304261314262ba2ba282282131426e8a08a08cc50457651451654dba0ba0b704119cac66c5719f33b51fc4ce6077258ccc68148140811248142a050a810466810924ca40a15028580da3340a04119a14109a04119a14109a14aa486a910aa44302a602be3a2140a0502816516cf2cf6ef6a3f899cd902f8a1171451611421e28233142608a28b0d20bee90466284c1161141a417d8b83a6904670841e760ffa45067643598308b83c198cc7eb31fad29ead7567a8dd35feb31faf95183de55184e509c32baa3077ca2cb484e909bb4bb48acba45a5dc1d213a5f7484c5c1cedd845845c1c38385d85d658b4a93da5f6b527dad49f6b51fa83ce6c3f61fdaf9141ce28a2da2837c50450426284c516da417dd208a084c509da283482fb17074da0da084c5a5836823321bec5c1e0c12e8b497f3eb51fa4bce605725a4bcc692fe5460d795461394270caa351833e51477084e109c30d308acb84585478387062cee1098b839dd308b08b8387070c22b0d962d208f45daf9b5f36b543ab9ce604f25dacc6e831dd45d45b6e84d17417eedae82dd175165a29d56ee84d176d4bbbb6bac399ba134587338415f6b0d9683a5bed42e8b2edd6176a45d1b75475b517deaf57fbd5a49d94ffbd5fece60474d7fef905d6eb05382eb05f60bac17a305d6ab04f82eb675e9a59c119bad16c8ccd699f0466eb62b82082d9653fecb3a82136466084d975823375a89c160b2cb2630549ec825c1047b2eb04676305b2eb05eaec69470528ecbac169ef65d60b5db2eb05aed975aac10ecbadd7db65d7aa33d975baf965d633adb207f66c6ca55d95592d959aacf6cbb1d56bb640eeab037b233b1b2ab6557d3663b49d9f5aacf6ceaab5db3aaadd6cfad20e06746fded1beb67640be8df51ba37d87e8df02bdec09eabf5def66957557d8d25eab483a55c08e957fdd8d25eab497a55ff6ab483f4d27eab3df4d27eab483f4d27eab3df4d27eab75aed26eab75a41d44eab75aed26eab75a41d44f0b09b6c26b30984c270b4efea8d719a33c061309a35c07e0301807c01f8bc5c2e1633d6b663ad98d79ebc756bab3d46e9afe790566086c10d82084c66e821b07d07de983e8cfa68cf0596e83e80dfd07d1994d9601700386c37eb2c378345a6cfae84d9d4f6633d98d79ebc756bab3cf69af3d98f9e450984de6284e5998a137706284c17d8a1314262ba2ba2822821309ba2822823314115d9451459536ecaea35c10467db1998c66639daf1d5aeacf51ba6bc67ca8c07f2a8c27284d472a8d4603794596109e0de7084e186984565c22c3480be1098a338706a3c1e0e98404e2c30c30b2e1a693198ed663b5af3ed6d87573ab5d46e9afb5f2280c51406284fd97d298228228a1365bcc509fa282282b314117d65e0de6284c1198a13a61013d2cb46bd30fbebb0820ea63d4c7aa8dd17ebc756bab3f551bf3c8a01f14516d1402e28228213142628b6d20bee90450426284ed141a45c1cee9b69141098b4b0610466437d98cc692f31fad78e92f567a8dd35e92fe525e94f51803e55184e509c32a8d4600794596109c213861a61159708b0a8f070e0c59dc213a6116117073b861861658b498cc76b31dad79f6b71fab9d59ea374d7daf9]:=by decide +kernel
theorem a1:Q 16 [0x62c4aecb457b2d15e24f65bcd1ce2474739cf16f311fe2ff78bfda71deaef4fc5ac5d25f8b497a4ff16997553bb3d25f8b667b27f16237117889d1cecbf667f2d17ea0f557a47ff6aa7497b05ff69c7497a4fd55e93fcdfed25e9c7497a89e16136d84c66031984e169dfd51ae330184c2621f46b881c3ee1d709873d661b719867c66b3adab7eb64b25a63c31eb7725a6bc2cfc8a0309bcc509c6d96284fdc18a030466280c5018be8be8a0b2c6608be8a08a08a08a8e7f6365305821c707d47383e820ea4bd517a92c9698fa5addd66bd70aff208cc1141b41041042613141b4104104119821304263350bdb490e904504262cce90d78368213b7060b2084d97dbad16eb25fad31e1875bb92d35ebb0abaec42e1310784e1613c184c668e71984e1613c184c6613c1e0c3dfa319ccdf66b19d2c66fb657a2d38ee4725a63d38ecf725a6bd26e14f51881e55184e509a8e551a8e98dd2a38426cb79c213861a61a61a61c1d3a3859748ce165a8d9783a61a6670d39365d2c3a6956fa2d17e4b45f87fd17e98f573b05d61e9af0a3f2530fb82e905e4ca7e94fd1994c064329d34fb4fb4fa33a426ed21eff69a596cb769f727e8cf261e7d1877c879377d74264362fab7d169d725a75d31e17f5bbad9d35eb672584df951875e55184e509c32faa3a417494e909d213f69a69a69769d1fb83a59748ce965d30d2cb65d30d3eb2ddf69a55be8b45f92d17e4b45fb07d5ceb775b3b0fc25fc8ec39f28ec27284e195863b1438e28ee109c213861a6116116199d38385974e8e165d30d308a1309d21a715862d2adf45dac976b0dfdad31e1775bb92d35e8bfd9fa1b7f437e86db7e80c37e86fd47386bfd0dfa1b65acbd56fe84c37e86fd47d35e4d97eb2c379365e4fd65b0c34e83358cde61b6586df6fb44366b45f61b56fa2f364b25a63f364bcd85bd55e9af093f2e867dd45d4616e84d1a5bb6fb6ba8ba8b2dd09a2edaedaed2d165b0d968d2d8793f6d61dafb0db2ed0d9aedd467686d5be8bfd92c9698ffd865ff6c17557a6bf37db85863e170385c0d38f0b79c8e9618785a51c970b79c0e17034e3c2d62e92f85dae169c7b5d6e1699781a71d5cec170bfab9ed6177b5ac5e16997497a4df3616fb5a4fff6c17497e6ff693781a47d25ea27497aa9f50b3eb23d737a9ec97abcd7615f5d855f579a4bf53dea7b49fb87dbafaa65d77aaeeb7aa65d26e14fcd851d3ae997d427e137097aed62e8bfd9e6d23e92f4e3fec24ebb4e3e6fb690749f9ed27ebb49ba41d44e283682c8208cc1098213042628b6a6c1758208cc1098213042768a0820845c507b820e7141aed3b4119da0c769c2c5858233b7504676eaeb053baf9e547f133981fc969949129020cf5031d40a51455a80aadd6819ea063a818a280aa6043d03be037d033c952956c64905f928a69c667b199ecf4119c66dd63a084e336eaab04faaf9e547f1339aac96ab08f8a1309bcc5098ee66284ddc18a1305f6284c10984c5098ae8ae8a08a084c509ba2822823314115d1d8a28a3b95d95d46b8208ccc633458cd29e94f51fa45ce6ec75eb8cf9]:=by decide +kernel
theorem a2:Q 32 [0x482e0da0da0b20b240f069098213b41b52ee0d20d20d21304270c24306965d3484e965b36db0b65b36bed9d6d7d9cce692f39f2d52e92f60ba41d59e92f89a4bd34e882882eea084ed06dd4109a29375d7753dabfc109da0da130407a901dd1efba8d704263b71c3da13498dbd16da30bb46bf6ea88cbd959bbada336466bb193aec7fe2c74fb8a5c4ae07f51b83a8288288368368cc109a20ba0bba9ed5fe084ed06d075747aeeea93998ebc6ff6a4ddd51c1da357b51b466cbec10984ed657631f5d92c9698f147893d764b25a6bcf7ca041d5022940c45028165f685042681b7542821340a0a240a15036a050a1248165668549028506468229a1524081b3cf47aa58d031d40a050281647eeca2d952b8afd3ee83123b2ec707505105105d858213b41a4174174f60da0da130597aa6fdda5d04874da13a5968d368d3ed09a38365d042613b426c8cd768b5db35d41e5b1439cd764b03798cf63ef018f9c078b01e0c06b301eb2365b2f06cb7da67d33fab2f078365b2c74fe348bb2df74b7dbec62e8b4e3f22b74fba71dd9e93725819d46e07be00201031350f5c4a82a428c034ea010105490f0621410a21a706a9218f3c42084d10c02a9b7510d383c5d755221a477e82a6d998871518850ae954e2c354aa50aa9187a2ef6a57bd8f1ef6a875bf89def6a37142628a131426ecae8ec11411450984de6284dd1411411411426e84f06f314260acc509821309bb08efe984109c213a468e0ba08233458cd4ae3325dad3ee26f11b817d46faf2876e9215a83af40b8a5a8184342a514f5066b54c52d40c0552431d3c53d54a06180aa4579354c15cb45639f218e5e522b867b3d843f7471d21eb0180c06d09c2190dbce30745a37d4ae8df4fb899c45e8df51ba37c71e870e902810a2437f52a4a943b40a042495243c1aa5242aa69f1c4502a945f6a90426a9b7554821341522140c28510cf47aa52a98eaa55285428bfd168df52ba37c6ef7b60fa37c44e8df61fc6c6df2c6c07284e197271b29cb48d9e109c213861a61a7470d30d38387074b2d974cee109d30d2cb85974c39386919fd348bdd168bf52ba2ff945fa9bf67cb45f92f6663835f84c2518093091abcf499632469f1d26134a3bfc70126121b477acbe7a4c26d8ea0e962ba60248ae915e4e0d1c5729261158cfc941b2fb24374b2c941dba928d30b24368335921b259649b4945074b24364b21b7d936b2fb26d177a2d2aea57157a7dd2ae3374ab897d2ae0477465ee86dd4616e84d135ba1b76d7436ea2cb74268ba1b597bb6ba1b65b0f061bd1b0e1f617436fb65da3346161b7da2cbb51a5da88b9d17fb66bf6cb7fb89fed34f9b25fecc76aed76327b5772a45ed5dcacbb5776aed2ee31fb426bbad82d74eca2c16bb473a2ed09aeeb72db6db6c2d2eec8fb4660bb41633b755d8c5c16bbb755da4ded187db0bb46630717f82c669b17b82d776eb2c0e54a382c5de0b5dca2e705aee516faacf76aec16bb19d6ed3daec42e0b5daadd6ab16bda7b05aec675b05aed762cf4d8b1e14de2e1c5adfd37692e109b4c57ed3507a6c26d35d90f54de2d378bb5376c2ff69c74ddada69b698cd368bf5078adda6bb4deb6feef6a87b617fb4e3a6ed78b4fba37d3ef7b60fb4c6692f513a6d17ea0f537adfd5ce9bb5a37c55ed3b5adffb68dffda6d17e8df4ebdaa0f69a83fd61bfb4f70b4cbb4fd68dff5a37c54e8df14fb4d76a0f95b4d41e3358bda297b65b65fddb8b9451f6c2c1683058a1ed8582c4ff6eb2db2feedc5cb03743bfbed8582ed05daed85fed38e0b5ddbacbfb5bf89dd6feae7b44de26746f82ed6b7fd9a99d41f6a75e581fed38f2feff6aa705a4bd2ae25f05dad25ea2797f7fb4d3a55f372fec17fb497865e53dc0d26e0b497a55d25e957483cb9b05aed25e93705feed69c7]:=by decide +kernel
theorem a3:Q 48 [0xb5db616e84d17454d8b0b742768eed85ba134646e8a9b1426ea35ed858ec97e937493e9b1426ea35d1d6d6d8a33b48fed3b6d233dab3698cd1c5a51c8be94789cad4fe2970c7c4d5af1184c2518ec751d3230126128c74956128ab238ee99d80928e24b7c6134e2c324bccecf49449449a51d49b5185eb4923b924e449f70a4db9d14264fb6e0c96490dca457955ef2b53fca28f9498f1356bbb0b76d76d81ba1345d165b5db5d4646e8ae8a1375976c34bb4c2284dd65a3ada2dae84c274da284ed7d8a13a522e94762ba51d9af2b2da51ce627f25c4cc7034f78ec97f28ec27284e11d92dc762ca2cb084d96f384270c34f8e11611616192be109d3a384262b2c274b0c94f4c22b2e165d30d30d34b2f96c67b5f2ed7cbb5a9fc4eec17587ab5d5cfca752753b0d8ea51c5147514d3aec2d3b147528e22a280a163b6c2d28dd09ca53b1d16168574271dc5868929f144762bc7530f8d431d8ec8611be48ec06533db51ef6abded95adfe57689be26ad7049f000a402c92e104284daa40a00a45288610428750229148a50ac422a040a886295e8a50be8cc434923d0548ad15488502a940d33b54d2cb227a3def6af7bda9fc4ce17fbdab5ef64874d91fe5b5376c2e50191dd374cb23a65b61b59697755bc213a574f0d30d30c2cb8427491be987c74c3e341a45cd69bfb59748cf5a6d7dd2917b6919d233399cd25e7395a9fd25e7312f85bd25e73fdf2e919dd85db696ea2edb2da1374270bb6ba8a29ddb5db426e84e1c1c34bb4c3484ddc1a383b7076da917b59783a6da46748cc88e8f7497b35e565b4979cff619749798ff7db1528e94722f8a0316762a51c54a3b2d37e284d28f5b948ae2a51c17db4d1ce0a51df6c57142603ad8a28a1314672a45c504504662ea0a51c585a51d38e284c5e5a6ed2278a08cc5858294716172aee58182eb059cc1b58ceb62c0d28e73b1ca0b2238a7b0528f290fec6eb96476395ca92f0528e33ad836b4a3a71e16136d84c66031984e169dfd55fe8d71980c261346ba35c86e4270984d678b20bc2f5d6b673ad9cf96a9712baddce6acf89f2eb6dd45d7427adbedaea2ea2a5f751d54beaff74276bb6baa3751d54783217907c76e86d1b51b4661b65da1346168a30339c0ce7cb54ba2bc49e8af399cd59f13e450184de6284e5658a13f4d6284c17d8a1314062ca2fa282cb19822ca282eb141141141653058a0b1419419410983a9cf539ea73e5aa5c48eb777d9cd22fc823304506d0410410984c506d5d82082082084c10990d364304104109821366d6481e282131616cda084d97dbace6eb39f2d52e23f5bb9cd59e94789a51ce6a346ba8d468d75184dd51baa3f4a69b51a8c278379a8c26ea8ddc1a8fd51baa3f566a309c38319bcd461351e0f079361c33349faec2eb0dd859ce167385f2d5cea97c588dce6acf89f25321b82e92990bca7e82fd1994c064305d34fa6ba7da7d19d213769f7274b2d96ed3ed3ee8f278321d2e90ddf190e77abcce6734eb9cd3aea97117addd6ceacf5b3a5be27c8a427145098a1384520f8a08a08a284c509c2282fb14114114874b142608cc509d2c3a596cb145a61061059609cce76b39dace76be5889d6efeb39a83f9]:=by decide +kernel
theorem a4:Q 64 [0x2977c51426284e194bae0b04504514273b798a1386905f7482282290cb9e284c17d8acb061613a690619d830b86160c30c383041463a31ed68c7b5a31ed6a7f543a63fd6d87b5f2a346b82d468d70584d46a37417e94dd05d213f1bce909bb4bb4ba7da5da547e365bce909fafba4270f8d22ea3a612c3c34b2fd761f1bbac24385a5fe1697f85a5fe56a97c5a7dd47ebc745ff20971c1a412df82c82c8cc101b20d34b29ffa5905919821364121d2cd2c8ce92dbbecb5ec82cd2cbed074b41d2cbed97db2fb7d96cb69072da9fd52e9f74c7a41d29e9072dfaf914b4e28a13142708a59f141141145098a1386905f74822822c2cb159643c18a130596fba69061c1822830c3082cb05969b76c7dad36f6b4dbdaf96c1f60ffad47f6be7165f68746f0ef0bb163f0ca8b73ba1d0e16109e17614e185b9dc2c33bc2c2cbd0e1619d8a45658714ea61c18ae121cef0a21067791169629c21045a0cef30c6218acadf9862187c62d29ba2d4cfca99f9533cac55e4b533a49d2657f05d20b61a4dd0590caef0ea9309d34bb4bb4ba61a6109d21376977074f8c874d2cbf1b0e984adf08ce96590dd86764319949d16a0fe541e5bd9f2d41e1bfe4c68bfd98a56714516114abe28228213142628b0d20bee90450426284e1141a419d8acb1706cba69061f1823387060c20cee159947d176be6d65bb5f2c54e4bf5af3ed7c8a55714516d14a9e28233142608a28b6d20bee90466284c116d141a419dbec17d8b83a6d06162d2c1b486fbb7506d28ba2d25fcfacb692f398a7c9692fe525e94f0466332a38233042633ad821319d6c5018233b4a7e08cc175828b0466eb4cf821319d6c1098213145b57628208233042608cc1098cd62e284c1463dabb4dc2d92d829b7046633ad821309bcd369b04a6e0a51c109823314a5ecdad32938b0b04676a75c128fb251767d76ea08cc675b046633ada77c26db098cc061309c2d3bfaabfd1ae330184c268d746b80ca1e1309acf164ff85939c9af5b2dd6cb6a7f54ba7dd31ea3f5e3f3cbadb7546eba13d6df6d75175152fba8eaa5f57fbacbb5db5d51ba8e0dd6586ca0e3b74368da8da330db2ed85a30b26f933e065b8196d4fea97457a63d15e5b51faf1f9e450184de6284e5658a03f4d6284c1198a0314062ca2fa282cb19822cb282b394114114172832a97c1141949ef2820eaa3fd4b7a96f46a974fba63d66a3fe798d943e58da77e501c32941e374caa5f49cb084d96f384270c34e8e1a61a61c9b2cd69bf84274bee165d3a386965bee97dc34c383277c34a45e92d96d17e5b587a8fd61ea7f4fba63d61eca7e794d93fe585376cad327bd29ba6169b09db0da97786986986909c213861a49df4c3484e1f1a0edb616cba5074bed06fb2d96d25e5b53faa5d25e98f51faf1d41fca83d4de0939c114126f82c82082084c1098a2c2917a4104104109821386906948b82082131666cd34d20bee9a5b2fb7d96cb7eb2dfad52e9f74c7a41dc7f6be6d6a87049ae0d20933c1f750407e82c834d3e9ae9f750427e82e83ed3eb2c165fb4ba0a0cd74b2d9a5074b2fb7d96cb69072dad9d52e9f74c7a41d47e9075e3faf9]:=by decide +kernel
theorem a5:Q 80 [0xeba8ba8ea8a74b3bbaa28a776d76d74f68fa8eaeea8ba1bf6d75468d77606a3765383daa86dd68c2c368db0b19a28a5dcbfe8af2da3dce697745a5dd168b319ec7de0828ba8a7fdd741641d6d098213d5e60b05175d05906dd4109d8dd74166ff6417684c168af751651b7544f6c8cf53d97dcf65b47b9cd168b3db4bdd72bd58ae13add6cdee137984d42e13adc0dc6e13ad9ecdde13ad8cd33e334584c270bd754b3ea33098ceb61379d6d7ef0b373eba9b7cdae33ad84de72391bacd9e33adc0d3deeb5d8ceb67b1f7bae57aa33dd75575d09eb6b369edd44d7e8ba8eaef8cd4e68fb5d55d44f6ec0e5343daeaad1b4f68da3355aeed3daed2ce8c2ed452ee66fe4b6af739a5dc96977363f2633df22cec109db030466ca7fc109823319d6c1098a0da0b20823319823306d141041141041768369ec16283682d776820baf975999f92dae9ce6a5725bad29e33e45098a1314586535f82c11419d8a4335b8a1305f628cc19d8ceb6284e185c2e9a4d5e08a08b4d20c33b14506116670820997cc6f6b57bdad18f6be5a95c97eb31daf90750427482d175d06d06dd4147581d6c109b2fb04276ea33ad8213769357bbe38590e9b41469b4cff6d2cbb6eaedaeaecc5ebb52ba83d2feaf739aed4afc98f5e4106904d4e0b20b2330466cbec1a41648608cc66c8243a59a5919d269f7d9a5c860b34b2fb419ec86677a5965919b23332b989d20e5b57b9cd4ae4b48398d20fcfaf91426284c516d14d1e2822833b16d818a3321a7fc5098233142768a0d208cc6608b4da0db4b14506da522f6820993cc3f6be6d69b7b59cd4ae4b497a93ed7ccb6cb03b4672da687b69b4f74a5ded867768ce58677499fe9b6974da8ef4bba7fd33f284e94bb8ceb7284e95d3cb4aedf74cb4ca9ffa52ef2d34991cc2fc96dbdfcb7bce6a5725b7bf57fbe607ac0f53deabb5daed2cfac0e674bd4cee9175dea8a7f1a5dd2eebb81a7fcf6bb3d98fcc0fc96e1de73713b91f931a71c29e335138cd33f3b65f8cd33e9773378cd33efb6bbbacccefb4cfa4fdade334cfceccbebb5d995cc9efb19bed33e33ada45d22efb323bec66fb4cfced9ae9ff4bbbecc7f3b7da67d2eecd77daed3ff2b5da59df699f7da67d33fca6fcc6ee7f317989cc3e93f4cfb5dd33eaa7553a4fcc2e93f49fa4dcc1ed277aba4fcc0e9bf6bb97fd27eaa72fbb89d26ed772f78a1314263b15d141141098a131426284dd1d83aa4c1141098a9df76162977c1d5268d704b8e2969d269304b2e0c2c54ef82ea6cafeeacc12b38255719951c67ccaf962c725f2bcf4ea4ea7714850628ea053a9d8a22a028eaa98a3a8188a2ebc453b0147554bbe385bf459fc5475430b1f11453923b3d80c863b0eb3d77070abf0a9f694fede657cbb4976979f95e78145098140a2cec0a284f420544302a141098145098140140b8208505020502815040841020552815020a6810280b2a8503b4915dd02854283c828b079a7962bf258294f]:=by decide +kernel
theorem a6:Q 96 [0x1309c2e17aa59f5198cc26f379c2cf6faea7973b78cc272391baceae3381bad76333dbaf54cf97bca8e5b22f9cc64eadf05398eb7cbaea2ea28a7751d514e967775b5db5d3da27af45d475751ae78f3b3daeaaea27b760729d3ed55568da3347a768cd56bb47a67b55a297733794fcb645739a5dc63e97745827cc67be411984de6084c5018213b60608cd9e982130467a8a0da082eb041041046768a08208a0821bb41b5b60da0da0b208cc119bad16eb333a2cb68e739a2d16eb458cf9028a7b7028045098045098140b9478768f5e14681028045098040410210428845c1a3d38050201428213108213c2da82282144202c288728d243b54a150a0997c13cf828c7179630f56f8263408279740a05020a681878f40af50281f4668104669049949205028142833b09240828142a482041e1c13bfa044282063a8184340a050208cd02084d932bb25b2279cc60eadf64c6c9ddd0a29dbd0a8114268114260542cb50a8ece8540a15028109240a490aa917072d40a4502850426a9042682081050a21014750b1d490aa942a1413278275f0536e29cc5feadf0549f2db4eaf2dd2cb75b2c0e0368cf4b2d24e9f2d00b8edadbd30b284e03a005c105b1db6978580ec28823a2d8e936b233c28b4119e46da5869e16822dc88c88b4939f8b6d39b8b41664729b96c16747059cc5deadf05eadd6dba8ba8e0cf689edd0986ddb5d45d47575968bb6a2bddb5d47c6e84d151c3ec2edafb459768cd1a5db8b46d46d46068b81b35ca5e5b81c4e067316f92d3de630566086c10d83eacfa7ef4c109ba0d20fa0fa33e9a67c165fbd305d07da7d6582cbf4121d21b65d2cb0dd289cfd919fbab3e9ed167b66ba75cb643f399ec2ae7b10b821cc608cc1141b41641046608cc1098cc506d0417582082084c1098cde768a08208a08cc565b4ed06d39b8213b6960da08cd959bad16eb95facb72b398b5d5beebed8cf9142603798a13145f5460acd4608a08a03f4e5e284c1598a330466284d470b85faa3393822822a8d460c6c0628ec1f45f41040663701b1bc068c701b19d168b5998cdcfc8213d5e6084d105d05d3d83683683aa3ac0de6084fd758213b4660eaea8ce4eea35e17ea8dd05146d387da8faedaebaeaecc5ebb45e2d2fe8f739aed168b31ebc82086fdf7a7efa0fa330426c82b30d83efa08cc66e83efbe94fd1994ce3eb338bba53f437eacc367b6436efaeeac8cfa6627e996d1ee7345a2fa663e9a2cdbfc8a13142628b6fa0acfd04504501db031467ef4c5098233142768a0a8c1198cc115476836a35c1b41b41f41040661f01a2c06d8f019cd168b59b4bcdafccb6ca1365bced09cb682f47682ed05da8af8d80ed19cb1b0194ce1e53b51ae0bb5c68afe9a33e50982dd72c0c168e79416bb7582e505cbd3059c1c166ff05e8cc2e8b2de8d17a339a2d17a3d59b3f996d96176eb2da0bf1da2da2db039617684e51d94d129da2da0b3dcb0305bae58182e4728b28a130982e51550582e7660f4596e76c579d9cd168b4598e069ef]:=by decide +kernel
theorem a7:Q 112 [0x22dc00692916e102054004138c205c63302a06fa109416851282c2681a2536512a341685485409e9ce5e4335b90cb9ec325790c79e4344390c05e2a1fc514586543b82c1141098a1314586905f74822821314273b79c2cb658b4d286f0451706cba690619dc2cb65830833b21bec19d82333cfb1bed6af7b5a31ed7cb1e387ffd6bcfb5f2bd534510414954950401682d2ca1342505a1a4aea124125011393d26afa50df4a19d1253d23bfa404e0ea0d20b45d741b41b750427482e82e9ec1b41b426084f579bb4a19ddc1c2c121d34b2f5469b4faf684d1c1eaf365d7707ada136466bb45aed4aea0f4bfcaf96bb25f6d46faf206082081028a130164084102076820051405903ae62b25d242a0413cb8285f04b8e49f21b8edc3ee0845c140fa09240c5010920816920a86907e9249029030f1f0d4f0b7e497217c1d7c42bc087c40be37324d27174914d54946864e24d34d755859a29a0b365d29b8d36536534166cb8dc6ca6a2dcd770a6bba5365c29aae34f0e71f84d3f096de1427c248f1cf879e10838ed92f6cb6a11d141fda2a32ca0b91ca2a51e516505ca2ca2cb0341bca2aa282cefe7179d9a5e765af417a09c72e1df9d83fc540f8a28b08a817141141098a1314586905f748228213142708a0d208a1309833b7dd34830d30bd1bcc59983090d8bf0ea0cee7677745faf9f596c90e96f1c792fd663f5f2055184c0b8208200502ac8214209d02a040ab0c0515248a690a76f1501e29ffc52d3a6c84e3870eb8a0f749028249242889205240852ac924924767468f47f7459f841f437f480740ef14ffe28a2da29fdc50450426284c516da417dd208a084c509da28348233198a2e0e774da0db4b04276e0c1b411990df60cee7675f45daf9b5a6ded6731bb92d25ea4fb5f314750b145114e631d46168589272d5114f11da16623bcb229c74109c7626e4041901b4eaf69fbcb2e50fb4f9f691fc6be1b7b418f2251024368984da8210d510222060764892927a49d3c9343963ca0e49f1c923b9235724fce482fd248049d4a4a2287df08551d502176d2586e4a549250e1f0cff0fae2b2c3c3dfc237c1a3c057a6cf9f2da9bb653e3a6e996474c2d3613b61b61a574f0d30d213842691779db0b2e93dfd30e0e99dc383a5f76d2cb7ddb6c2d974db4ba466837da45de74b2d9674745a4bf9e547e92f398cdc9692fd5fef9]:=by decide +kernel
theorem a8:R 128 5 (p [0x26138184cf613198cc675badc2d12faea85f4078cc272391bacfde94709bad76bb44fc2dd7aa67cbdfc96e26731ff92f931d6f907505105105d042613b41b7585a20ba0ba7b06d06d0982cbd537eea23dd050ae8074d84c165a28da7e7b6168b2d976d0984d919ba335da2d766c72f396c98e735d92c23e633df208cc1141b41641046633041098cc506d0417582082084c1098cde768a08208a08cc565d36836d2c109db4b06d0466cbec1198cdd68b75f3ca8fd25e731fb92dd66319f385c2ec23118c36154613ca3d808c0b8608b7c28170a2375d1bd1b6188ec014f6e2a25c543f8a5df1d92fc7be2071407e12c10052085c122dd040e42a490184a0d0023d7a35fa43ba2ebe24b743d7488f4037])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (s a8)))))))))
end Cp10u3d2
namespace Cp10u3d1
def R:=j7 B p10u3d1 p10u3d2 133 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d1 i n:=d1 Cp10u3d2.safe ok
theorem a0:Q 0 [0x51a07caa309ca1351caa351a03ca28ee109e0de7084e186984565c22c349ffc2131677084d4783c1d309f78b0c308ac3998b49b3997dacb5ed67ef6b27f66f1e714f0d7b580f8a03145018a13f65f4a608a08a284d96f31427e8a08a0acc5045f59783798a130466284e984fbe965a2fd30fbeba71e083a993ea59fa9f3a2393b8ef8cbea28e0ee02e29ef8a28b08a7ae28228213142628b0d20bee90450426284e1141a450984e9a4184109c279f3b3c7061067643599af98ffacb1fd64de3ae31e27e19feb06ff59dfa8cede55184e509c32baa33af94505d213a426ed2ed22b2e91697707484e97dd21376116114261385d15d658ae9ab98bdacafed674f6b2675971871370c7b5833ba73eea2ea2db74268ba72eedaea37a2ea2cb42f63f74268bb6a7fbb6bac399ba1345873384e3e1759683a5bed67d165da93e8dba8ced45f669e61ffb2b725f21ffd9c3fec73c49c2dff609e13add6cdfc26f309acf84eb7039bf09d6cf66ee13ad8cd49c666de1309c2f5d53bf51984c675b09bceb6eff0b367d7535f35719d6c26f391c8dd669e33adc0cd1dd6bb19d6cf667eeb337d515d49ca9c8fcb637e7311766704731bcde6c7ec7e9df2bec7ea4ef352779cdbb1f997b4399398f98ba93d6e29e29d51cc3d49cc1de5e81d49cbfcbdd3be3dca7d165b47f39a2d168b31977f2b3f5bb77ad973d6d49cb7d49f1beb6a9e5ae97e59e58e57ea4f5b9679678ff2b79af69f8ff9af9af2af54f5274bf2a729fe4b6cfe735df25f2638efe42652e1309bcc26f366f0994784c6650e33ad84de6137984de70b447d52fd11c661319d6c26f385aa7dac9ff54bf447277f5937dac99d11d11ed64bf6b54f09c13fad65d65c95e16a3f6b24ff592391fa2f19f995f2c43c97cbabbcc8dde704ef322f79a2b913d6de6a9ea3e98f2bea3e98ef3adbcd47d47d31c87da7da7d31d8bc85d53c83c81cb65b8ef2db03b0fabfa8bae3ba7f3cc2c7fe170385c0d53e16f31f785a67a4fa678f7c2de70385c0d53e16a3e96f2cf0bb5c2ed75b85a8fc0d53d9bc79d11c77c75d65ed6d3f0b51f4b74bffda53dad31ff639e96ffb4b71c781a63a5bad7a5bb178dfa3fdb7b3fcad81c41c29e26cbef31b779b1fbcc6bde68ae34e33ef354f79a63cafa8fa63bceb6a3ea3e32e31e30ed3ed3e98ec5e2fea9e97e97e7339c779cf96c3e1fedfe7365789f3a8bbeb23d737a9ec5bf579aec59d762bfabcd2df53dea7b4c79a795fd547d77aaeeb7aa8fa5f8abe6c53d57d47f514713f1375db4fa23897e6d29d2dd53ff624ebb54fcd88fa47a639ed31d7697e91eb5e22e8b9075df10f57f1070ff03f5bf7987bbcd8fde694ef34570ef0e779aa7bcd31d47d31de75b51f0df51f0d70cf0c769f0bf4c70b754f0af4bf4c766745c7792c96a2e14edfe4b53709fe46612e33b58cff63308f19bad15c6610eebad8cc1fed6335dfadd71ffeb75a638cde6ebad8cde7fbb5fac1dfd60df6b0674b705fb582ba5ba5bbad6bff609e96ea9f6b54f75ad7aed31dd6b5ebb4c704745cabf3cae3c4ce607e4b7981bbcd8fde694ef302f79d6c09d53de698ea3e98f1eea3f5b79a8f80fc2380b807803b17b17aa7aa7ad7a6398cc71de6375774f65f6575bf537e79]:=by decide +kernel
theorem a1:R 16 3 (p [0x42c26db09acc261309c2d59f545f19a2b80c261345f40f0180cf7cedf178b199cf8cf5ad9bfd6d09ca5c8dc7fc6dc5dc3dc25c0dc159821b04360821319ba086c1f41f7a60fa33e9a2b82cb741f501fd07d1994d967ae75e1b0dfacb0de0d139767d7426cea7b3773d9739479178fb8d79ec5bcf683e11e05e284c26f314263b998a137706284c17d8a1314262ba2ba2822821309ba2822823314115d1d8a28a0b95d05d46f04119a0b8ccdbc665be50e44e93e34e2ce1de33087])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp10u3d1
namespace Cp10u3d0
def R:=j7 B p10u3d0 p10u3d1 19 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u3d0 i n:=d1 Cp10u3d1.safe ok
theorem a0:R 0 1 (p [0xf309779957bcc45de611ef3ad8438dfbcc4dc63c4dd59c63eb6f318f07f4b707706f06729f29f1bf05f21f13705704f55f04703f03702f02701f01700f007])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u3d0
theorem close10u3:¬b9 full b4 (b7.p6 10 3):=Cp10u3d0.safe 0 _ (by decide +kernel)
def p11u2d0:=d2 E 13 1 9 (L 0x1fa)
def p11u2d1:=d2 E 12 27 18 (N (q [0x44dea59fa50fea07fa417e9f9fa327e9d9fa3b7e9b5fa31fe9a1fa30fe941fa047e49ff9]) (q [0x20dfa835e9c7faa0fe949fa9ffe921fa9f7e8d9fa9e7ea5ffa]) Z Z Z Z Z Z)
def p11u2d2:=d2 E 11 232 27 (N (N (q [0x8193ff28227fe5f84ffcbf09fe93213ff2ec27fe49e48fcb989ff93b13ff27627fa4c64ffcb409ff95513ff26127fe4c24ff49d49ff9]) (q [0x44992f52c327e9f864fd2fcc9fa002fff4bf3276800bfed270c9fa00273f506767ea0cecbd3b1d5faa0bb3f53f767e9d890fd4f9d9fa]) Z Z Z Z Z Z) (N (q [0x7193ff34127fe5484ffccfc9ff94813ff33e27fe4d84ffccf09ff927933f200267e6704ffca249f7900473f31c27de4011cbca849ff9]) (q [0x7e19ff40033fea06fcfd40df9ba7e20b7506327ea0c64bd504c9fa52193f53f327e92064fd4f8c9fa9e193f53b327e8013bfd4bcc9fa]) Z Z Z Z Z Z) (N (q [0x41023f2fc047e4c808fcbb011f93b023f2da047e4c608fcb4011f953023f261047e54008fca4c11f90024ff208037e60c4ffcc189f79]) (q [0x1a3f506415e94882fd24105fa411b3f53c417e800d7fd419f97a003dbf4fc527ea7efcfd4f1f9fa7e3d2f4fc44de9f8a2fd3f145da]) Z Z Z Z Z Z) (N (q [0x81a83f4d0507ca0c08bcc1810f983020f2a4047e52008fca4010f99e023f32f047e51208bccb011f984822f20084de54208fcc0c11f9]) (q [0x50a43f40058fe800b1f941a07fa8340ef5037ffea06e3fd50607fa9fc0ff503487ea7d03fd4f207fa81bfaf50344dea0687fd0010ffa]) Z Z Z Z Z Z) (N (q [0x203d4d03b76a0c61bd38cc3fa52187f49030fe8013afd224c37a50987f48230fe9f861fd001d1fa3b187f47630fa800adfd419417a]) (q [0x9e393f400727ea7892fd00125fa9e41af53c487e8012dfd4be0d7a52226f49044de80088bd4f1137a004abf52c835e8000afcc19437a]) Z Z Z Z Z Z) (N (q [0x9f343f4d0367ea78d0f93418b7a68226f4d0587e800b0fd40da1fa81b43b4d0417e9f8d0fd340c9fa76343e4d0407e9a080f500101fa]) (q [0x337f40066fc800e5fd419217a52243f490445e9f490fd001f5fa6ca43f49e487e92052fc800a5f9001b7f40000fe4009ffd4f2117a]) Z Z Z Z Z Z) (N (q [0x9fb6bf5036d7e9b464fd418c77a4818ff48231fe9f863fd001d3fa83343f506685e9c6d0fd505a1fa68333f400667ea7ed0fd34121fa]) (q [0x99c1af52e835ea5706bd49e0d7a00407f4007c7e8006efd419497a]) Z Z Z Z Z Z) (q [0x76226f4ec427e80084fd3f1d9fa831daf4e33b7e92076fd1d8d9fa449daf4823b7e9f876fd001dffa003bf7476327ea0cdabd001b1fa]))
def p11u2d3:=d2 E 10 766 36 (N (N (q [0x3b1849fe9002b49ff9831849f69719849fe9521849fe93093c99e98e1849f69509849fe9003a09fe93093c91e9731849fe9831d49f79001d499f900470eb797e1d49fe9001c49ff9]) (q [0x9e3f09fe97e3d09f698e3f09f697e2889fe97e2889fc97e19c9fe90019c9fe981bf09fe981bf09fa9831909ff9831909f79521909ff99f9909ff9481909ff99e1909ff99d9909ff9]) (q [0x8318410794818410f94498411795098411f94118411f9003a011f93b18411f93b18411e9002b411f983280107981a8011f96828011f18324c10790024010f900425277981a4c11f9]) (q [0x95c18107993c1810798329010790033411f90033411f18324010795224010f9003e811f90000127f94822010797d24010f96ca4010f94f24010f90039011f90024811f99e4181079]) (q [0x405a1da003e1a1fa000019ffa003405df9000005df983341217a68241117a7d34121fa003e9a1fa0037d21fa6827921f268240a5f900340a5f9000019dfa0034003f99e419a172]) (q [0x95c18c97a83290c97a00334c9f2000017dfa83240c97a52240c9fa48220c97a7d240c9ba003e8c9ba0026cc9fa0000137fa48190a5f900190a5f90019003f900244c9fa9dc18c87a]) Z Z) (N (q [0x2a899f9004715579004149ff97e2a89fe9551909ff9002a891f9682a89fd9831849f79481849fe9004e89ff90018499f9449849f6900470c379411849fe97e1849fe9003a09ff9]) (q [0x81a1c9fe90021c9ff90021c9fe9001a09ff9832089f799e2089ff90047105790035c9ff97e2249f6900471f9790019c9ff981bf09fb97e2089fa9833f09f697e2909fe99fbf09fe9]) (q [0x2c011f981b4011f981b4011d96820811f97e34011f96819011f97634011f16820011f96820011e90020011f90020011e9681d811d98329810795324010f9004254d795319011f9]) (q [0x3a121fa003a1137a003a105ba449d8c36a7e1d8c3ea831d8c36a719d8c3ea004195b7a002b5137a003f15bfa8340d417a000013bfa83341417281b4141d299c181079974181079]) (q [0x12bfa0000055f98340db57a83368c97a00360c9fa003697fda0018ca5f90000131fa00419d37a003a521fa0000107fa003f1d3ba99c19a17a97419a15a95c19a17a93c19a172]) (q [0x288cfda003f187fa00224cf7a8340df97a0040dedfa003f10fea8340df93a9e40df9ba81bf9f93a81bf1e93a81bf1133a81bf10faa003f10fba81bf1459a003f1afba97418c97a]) Z Z) (N (q [0x2c09ff981b409ff981b409fd9682089ff97e3409ff97e3409fe9681909ff9763409ff16813c91f9733409ff9682009fe9002009fe9003408bf9681d89fd9681d89fc9832a89f79]) (q [0x832849f79002c49ff9002c49ff18340c9ff98340c9f7981bfc9ff981b8c9ff99fc0c9ff981a409ff99e40c9ff90040c99f99c40c9ff981bf89f7981a249f798e40c9f79004720779]) (q [0x4818c10f94118c11f9003a411f98334011798334010f98334010796833010f90033010f96824011f96824010f99e34011f168314117968224117984b40117900425a179682c011f9]) (q [0x330edda68240edda68224ed5a002c0edda68208edda7e340edda00334c3f20000159fa00184a5f9004ea0c7a000000bf900220c37a002c4c3f20000157fa004e905fa00419d17a]) (q [0x12dfa001d8cffa00419df7a003bd21fa003bd137a000010ffa003bd05ba00419df3a003bd21ba003bd133a003bd0fba003f1dfba831d8c97a481d8c9fa449d8c97a002fcedda]) (q [0x21ca7f900000a7f900240d1fa00208a5f9000003bf9003f19bfa003f19bf200001f3fa00001effa003f16ffa003f16ff27e3bd459a7e2dd45da7e2dd45d2003d0cf7a00288cffa]) Z Z) (N (q [0xa0b409ff9683309ff9003309ff99fb409ff9682409ff99f3409ff9681b09ff99e3409ff16813c99f90034099f99c3409ff9683149f79682249f798e3409f7900471a179682c09ff9]) (q [0x4720d79004549f799e4709f79004709979004e23979004722b79000022b7900471c779005063979004fe3979004712179004fa397900470d979004f2397900471c17900470d379]) (q [0x7621011f90021011f9003b00ff97e3b011f9831d81079481d810f9411d811f9003bc11f9003bc11b93b19011f900000f1f98336810790036010f981b6811f96d19011f98318c1079]) (q [0x68200b1e900419017a0038d01fa0024101ea0040d01fa003f101ea00001e7fa00000b1f900419016a0038d01ea00200fdea0040d01ea003cd01ea00200b1e983340ed5a71b40edda]) (q [0x76240a5f9003b0a5f900001d7fa003b003f976241137a003b1117a833b1097a7624109ea003b0a9f900419097a0024109ea00000a9f9833f1d97a003d9d9fa00001ddfa001d8a5f9]) (q [0x40dfb7a81bf9217a81a41137a0040d117a8340d0f7a003fd0ffa81a410fea003f90f7a0040ca7f9004190f7a0038d0ffa004fd0ffa002410fea004f10ffa002250f7a0021d0d7a]) Z Z) (N (q [0x3b1b09fe93b13c99e98e1d89f69003bc9fe9003bc9fa93b1909fe93b13c91e9731d89fe98318c9f790018c99f900470c7797e18c9fe9003a49ff9833409ff9833409f7971b409ff9]) (q [0x4f09bf99e4189f790041899790029099f90024098f9004f099f90046c9979000023779002a499f9001d099f90041c9f79002209f799e2249f79002249979000023979000022bf9]) (q [0x7e19011f95f99011f9002fc11f95f99011d9002fc11d94e19011f900194c9f9833b01179833b010f9833b01079763a810f97624011f97624010f976224117984bb0117900425d979]) (q [0x7634121f283341017a0033101fa6824101ea00340fdfa002c101fa81b4101da7e34101ea003cda1fa00340b1f983341016a0033101ea68200fdea002c101ea81b4101ca79b4101ea]) (q [0x4b17fda003f17fda002fcf9da003797fda83270c97a00268c9fa002fd39fa002fd39da0019079f90000079f995c19d97a833b1d47a003b047f9833b1217a763a920fa76241117a]) (q [0x4196372002c521f2002c4f3f2004de0d7a95c1a077a0040c31f90040dcbba8340d217a81a41117a81be921ba0040df5ba81a40a5f90040ca5f90040c03f90000201fa0040d25fa]) Z Z) (N (q [0x9e3989ff900471cd79001989ff97e3989fa9831d89f79481d89fe9001d899f9449d89f6900470ed79411d89fe97e1d89fe9003bc9ff9003bc9fb93b1909ff9831d89f69719d89fe9]) (q [0x22f79004049ff9003e09fe9001b89ff9000009df9832909f79003349ff9003349ff1003949ff9001b49ff90000099f99e4209f799e3909ff9003909ff99e2489fe9002489fe9]) (q [0x833f01079003d810f900425f97981bf011f981bf011b98319011798319010f98319010795219011f94819011f94819010f99799011f94499011799619011f984990117900424c979]) (q [0x7e3d1a17a7e3418b7a7e341137a003f16dfa003416dfa000016dfa7e34145da81bf1a1ba81bf1a19a7e34105ba83340c97a00330c9fa68240c9fa003417fda0034139fa833b1a172]) (q [0xf9fa832fcc95a5faf4c9da5fa40c9da004ed7fda5f9f0c9da004197f5a005057fda002fd7bda005017fda002fd21da004f97fda004f17fda002fd735a004c97fda002fd135a]) (q [0x205fa0039125fa004f1f7fa004f0a1f900000a1f900419c97a00419257a0039121fa004f1f5fa004f0a5f900224a5790000019f900418157900284a5f900419637a002c521fa]) Z Z) (N (q [0x763a89ff99fbb09ff9762409ff9003b099f99c3b09ff9762249f798e3b09f7900471d979762109fe9002109fe9003b095f97e3b09fe90047091798193c91b9003f09fe9833989f79]) (q [0x34127f90024cc5f90024cc3f9830200c79480200cf9004240d79680200df1002980df90029411f90024c0df9000022ff999c189f79974189f7993c189f790045e0d790045c9f79]) (q [0x8340c11798340c10f98340c107981bfc10f981a4011f981a4010f981bf8117981a24117984c0c117900426077981a1c11f90021c11f9001a011f98320810794820810f90035c11f9]) (q [0x3410ffa00340d1f20040d61ba8340da15a81b4199da81b4121da9e40da1d2000017fda003410fda81b41619a83341057a0033105fa0035da1da833f1a17a003d9a1fa9e3f1a1f2]) (q [0x2f4c9fa5fa40c9fa004ed7ffa001f0c9fa004197f7a005057ffa002fd7bfa002fd49da004fd7fda002fd21fa004f97ffa002fd737a004bd7fda002fd137a003f17ffa002fcf9fa]) (q [0x26521fa003e93dfa00220a579004752179003e8a5f900364a5f900278a5f900418a57900290a5f900474a579000023b790014893f90014887f90014883f90000077f900421c97a]) Z Z) (N (q [0x4ec9ff90019099f99c1909ff9449909f7900470c9f98e1909f7900470c9797e1909fe95f9909ff9002fc9ff95f9909fd9002fc9fd94e1909fe9002709fe9833b09ff9833b09f79]) (q [0x4999011f97624c11f96824c11f90029927f90041927790029127f90024d20f9004f127f90024d15790024d13790040d27f90024cc9f9003b127f90024ceff90024cedf90024cc7f9]) (q [0x9e24010f9004b410f997c181079482241079002201079000011779004a810f996418107900418107984a401079004252179004f2137983284107950a4010f9002c411f9002c411f1]) (q [0x9e34121f200341897a68315217a68241137a00341117a83341617a0033161fa682c121fa00315617a00371a1fa00419617a0050561ba002c121fa8340da17a81b4121fa000017ffa]) (q [0x9da40c8fa0019009f90000123fa004ed20fa0000009f9004b4c9fa97c18c97a52224c97a48224c97a00220c97a004a8c9fa96418c97a0019015f9833f0c97a003d8c9fa832fcc97a]) (q [0x418d57a00418177900419c37a004191f7a0000037f9004199b7a004199b72003355ff200334fff20033521fa0033521f2003e9117a00419f57a00365117a]) Z Z))
def p11u2d4:=d2 E 9 1029 45 (N (N (N (q [0x1d8c24cf480000ad267e400fc5693fd2008b9849f6900334c24ff08022a6127da400b13093fc200002ac9fe900419d04fb480238e827da400e87313f52000045ceb79000022a75bc800007227fa400008e1c6f200003449ff9]) (q [0x419eb7a004199aafb900000cd2cfc400cd57a43e40000264a5f9]) Z Z Z Z Z Z) (q [0x1d8cc4ff4801dee627ea400008b98ef20000454c77900419d24fbc800011c74de400004193fd2007e3a49fa9000022ed0fccce0cd027de65d066813eb327833409f710045e0cd0bc8022ed027de400008bb42f20080b409fd9]) (q [0x8340df84fb4c1a06fc27ca679037e13f53037f3f09f2981bf1e84f94c7206fc27ca606fc5113f12000045cc9f997418c84fbc8022f06325e401173213ef2000045cc97983290c84fbc8019a6427fc400005f13ff33b831909e79]) (q [0x19a93f880000e449fe4013c8324cf2008340d2779000012687f48020c93325e400005fa4ff200002fd27d900419d893bc800000042fe4000077a4f72008334127790034126907c80278d049fc400d062a4ef2006824d1579]) (q [0x3bd0e08dcc18ec64041e5207632021f2005f9d811d9000012a08fc80001063c1e400003c193f30681b68107983368c8083c801b064043e400da5f823b2000026011f900419d2083c801d290043e4000041823f333833401079]) (q [0x2c520087c8020cb1041c400b148021e200589e411f1004de0c083ccae0d03041e60d0348020f20081be811b981a4110083cc0df490042e401037e820f3037f240107981a4112083c8020688041e4000081a2ef2008340c1079]) (q [0x40da052fc80000d029fe4010681ac2740081b405dd90040da052ec80000bf5ef6800005fa43b400002fcf9da00419a087ad001a0cc43f6800d04821f94009e3410fd200001a053ec8000082177e4000068077f200003d16d7a]) (q [0x4ed7ebd6d00276bf4836800005f813b3065f9f0c95a002f4f864ed2fd207c32728013b5f9f3b4005f990b9d9004197ebdad0017ebd5c56800cd5faf7a400003357fd2002fd7a31ec80000bf18f6401065fa42b4005faf521da])) (N (q [0x1504ff48020afc27ea60caa3213ef2005faa89fd983341544fac801a0aa26765f8d05513f92000045cc37900220c24fb4800011530de400009d472f200833a09f79003a1204ff4801d08927da400008e3a2f200742089fa9]) (q [0x449d8c84fb48017e7627f6400004a93ff2008b9d89f6900001dc4ff48022a7627da401067793ed2008e3bc9f6900419de4f94801de4f266a4011c7793e520082bbc9fa9831d8c84fb48017e7627f2400004a93fd2007793c91a9]) (q [0x3f1ae4fd480001177e5a400fc6693fd2007e3349fe100001f24ff480000f727fa400fc5b93fd2007e2dc9fe17e3bd444fc4bf16ea227f25f8b75113f82007a19c9f6900288ce4ff4801446727f2400fc6193fd2008e19c9f69]) (q [0x81b414008e8c1a0693041e4010348021f20049a1c11e98324cc8083c8012064043e400bf49823f2005fa4c11d9833b126083c801d890043e60cd049820f2006824010f900425a093bc8020ca6499e400a649993f2000033527f9]) (q [0x84bb120083c80212ec485e60cec42020f2ec4821010e90041908083c8012084043a401067601cf200762400ef9833f1d8083c801ecec043e4010677820f20077a4010f9000010e08fc801de82046e4010677820720077a4010b9]) (q [0x4199a083c8020ccd041c400cd57823e200669fc11f10033520087c8019a90043c401067d020f2007d22010790036510083c8013290043e4000081023f2008339010790041924083c801c890043e400004822cf200832c41079]) (q [0x1a047fc800005223fe400000011ff2006814883f100000002dfc80278d0297c400d06294af20068224a57900001602efc801a0b0297e40000622c2f40062ac1217a00001a028fc80000fa586e800000036ff400002c0a5f9]) (q [0x1f4bfdd00000bf297e400005f807f200004b57fda002fd4889ad00000bf445e801067e2fef400003d97ffa000017a7cfd00000bf2e7e400007e1f3d40000000b9f9002fcc831ec80000bf4df6800bf3214bb200002fd23da])) (N (q [0x83340ec4facb41207627f2400d03b133b2d0449d89f4968208ec4fe4bf1a07627f260cd03b13e92e3681d89fc900330ec4fe4b40ec4f2672400b03b13f92d03b13c91c973340ec4fe48000117555e400008aaaaf2000021c9fe9]) (q [0x22a76bc800ec6727fa401067793ef20077a409fe9003bd124fb4800011c77de400ef4113f5200833bc9f39003bd204fd480000ef266e400ef4493e520000471df39003bd0e4fd4801f8ef27ea60c763213ef2903b1909fe9]) (q [0x23887bc8020c8727da400e34393fd2009fa1c9fe9004f10e4ff48000087267a400874313ed2008e21c9f69000023868bc8000117415e400008aa0af2004499c9f69000023867bcc0df88927ca4011c81bf272007e21c9fa9]) (q [0x53240c8087c8017ea604764008830820f2000022cc379002c4c208f880000ab047e4010674020f2007424010f9003a11208bc801d082046e60c7630820d200832b41079002b51208bcc1a06a0041e400004e823f306682801071]) (q [0x3017e08ecc193864041e4009a32021f2005fa7011f9002fd3808ec8020c65321e4009032991f200002fccbf9000017e65eccae0cec041e60cec48020f2ec4822010797624112083c801d888041e400007622ef200833b01079]) (q [0x1e658f480000ee6876800003b0bbb200681d8a5d9004196076ad00000b63b7680000000dbf200004180a79000000037fc800008202fe400007414bf200003a1117a8340da0a0a90020c6a041e4010670820f2008323c1079]) (q [0xb4fd00000d00dfe40000000b3f2000034129f9003e9a088bd0020cfa685e80000002d7f40068220a57900475a090bc801f4d0297e400006f94bf200002408ff9003413c52f88020cd0295e4011d6814af2006814893f9]) (q [0x51fc8000090023e400005f226f40044990a57900000c80cfc8020c64055e4000032077f2000019063f9002fcc852fc80000bf027e401063e192f400481f0c9ea00000c85cfc80000bf18fe401065fa92b4005fa9121da])) (N (q [0x83341004fb4801988027fa400d040133d200582009fe981b41004fe4801e6d027fa401064013ed20071a009fe900001004cf4800011c405a401034013fd200003cc9fe900419a045bc80000d0227e400fc68117d200002008be9]) (q [0x4e238ecbc8000115765e4011c76242f306762109f6900419084fb48020cec255e60cfc7613ed2004393c91a90040df84fd48000117735e400008ab9af2009e471cd79000023866bc80000c227fe400006113fb2000045ced79]) (q [0x45e064fbc800011781de400008013ff20081a489fe90041a064cbc8020f0327de401037e93ef20081a209f7900456064fbc802711c81de400008ac0ef2008e40d21798340d0e4fb4801fe8727fa400fe4393ed20044a1c9f69]) (q [0x41900083c8012080043a4010340023f2007e20011e900001e608fc8020c80041a400803f021d20081a0011e9003cd0008f48000081407a60cd03b020b200661d810d968240ec086c801607604765a0823b023b306531901079]) (q [0x5f9f0c808ec8020cbf0456401065f820b2005faf411d9002fd7a086c8017e900476400bf48021b2005fae41159004c97e08ec8017e8904564012c5f823b20084afc11590000212bfac801f8bf0476400bf3e023b2006f2fc11d9]) (q [0x20c58bc80000e32c7e4000081963f200003f0b1e900001e280f500000f2407a800004016bd2008340d016a00419e680b500000f0407a8010379a03540083200b1690038d0058f480000802bfa4000091a02d20081a00b1e9]) (q [0x1de52dc80000ef29ee400763214bf200832fced5a002fd1276ad00001064ade800004aa43f40000255137a000000040fc8000064157e401066d2feb400003617fda00001d252fc80000002afe400008332af400833401779]) (q [0x20cbebd0000000187e400005f243f400001907bf900000003dfc8011064295e4011d48192f2007d190a5b900418c852bc8014864297e4011d3214af20000474c97900190a449dc800006428fe4010632010f2004819008f9])) (N (q [0x8e3f1a04fb4801f8b627fa400d05b13fd200002d89fe97e341444fe4c0df8d027ea606fc6813f1306681909f7900330c84ffc801a0bf27f6400d04e13fd306763409f71003f1a04ff480238e6685e400d03313fe2fc733409fa9]) (q [0x3f17e4fe48017e7c27f6400bf3e13f92006aafc9fd983270c84fb48017e9c27fa400bf4e13f92000045dd9f90045e0cecbc8022eec27de400008bbb2f306763a89e7900419d84cbc8020eec27de400ec4413ef2008abb09f79]) (q [0x238f8b480000008d5e400008e1baf20000471cb79000000119bc800011c36de400008e392f200004f22b790000279153c800011750de401065893ef200832c49f71002c4f24ff0800011781fe401378313ef2008bc1a0779]) (q [0x76341200878c19a080041e400cc40021f2d04820010e900340fc087c8016080047e606d040023b20079b4011f900001a081fcc19a080041a400cc40021d2d0401f810e9002c10008f4c0da08004725e6d040023d2006820501e9]) (q [0x4197e083c8017ebd043e400bf52023b2005fa4011f9002fd20087c8017eb9045e4012f5f823b2005fa241179004257e08bc80001095fde400fc5f823f2005f9f011f900000f808fcc197e64041657ebd32021b2bf4819010d9]) (q [0x3cd9880f500000b6407a800f358203550379b41018a833410058b480198802c7a400d04015fd20058200b1e981b410058e4801e6d02c7a400007d203d40000200a5e900419f880b500000f6407a801037e203540000419e77a]) (q [0x475d890bc8020cec295e400ec75149f2008ebb0a57900000004bfc8000000117e400ec4494af20076210a5e900419d854bc8000084297a4000083152f200003b03bf9000000020fc80000001ffe400007794bf20000000a7f9]) (q [0x1afc80000000e7e400fc5ba03c4005bad945d2003f1deb7c93f16ea24070800b75119fa4000040c3bf900419f887b500000f643fa800007e14fd30681bf10f2a0040df853d480000fc29ee401037e2df2400831901779])) (N (q [0x17e4ffc801a08727fa60d036813eb303683309fd99e40da04fe880239036856400005f93fb2006821c9fc97e341124fb480238fc685e400005b13ff2fc682089fa9833f1a04fb4cf1f8d027f85f8f46813ed2fc683149f69]) (q [0x5faf4c84fec80276bf27f64011c5f992b2bf3e1909fc9004197e4fac8017ebd27f6401405f93fb2005fa409fd9004f17e4fec80000bf2676401385f93fb2005fae49f59002fd124fac800011c5ff64011c5f93eb200004717f59]) (q [0x421c84fbc800010227fe400e44913fd2009e3ec9fe900419c84fbc8020c9227da400009e45ef2000033499f9000019a4cf880000e4267e4013c83130f200000022b79000000117bc80001348ade4000094456f20000455c679]) (q [0x81b4120086c80000bf0476400d043823b3066820810790033104087c801aed0047660cfc68020f2007b34010f900425f8d0bc80000b6047e606fc68023330668190107900330c8087cb412064043e400d05f823b306763401071]) (q [0x97c18c8083ca411264041e4008832020f2000022cc979004a8c8087ccb20c64041e4010632020f309481901079004252064bcc19f864041e400f632021f3065f9901079002f4c8087cafd2064043e4007c32023f200832fc1179]) (q [0xb6fd0020cd02c5e4000066163f20000340aff9000016058fc80206d02c76400fc68163d200002005de900341005af48020cb0405a800b0401fbd50681b41014a0040d9880e540da0803f72800d0401f3950679b41016a]) (q [0xc83efc8020cbf4e5e800005fa6bf40000270f9ea004197e9cad0017ebd4e76800005fa6bb4005fa70f9ca00418c83cbc8000112325e400005f8f3f200002fc79d900419d80bbc8020cec119e400ec4808df20076220a579]) (q [0x1fc53bc80000fa43ea800004394bd20000218a779000024087bc800010629de400007194ff200004fca7f9000012053f4800013c29fe400004494ef20000480a77900000a648dc8000068297e40000002cff4000033567f2])) (N (q [0x341124cbc8022ad027de4011c68132f2009c471a179000022ad0bc802831c685e4011c68242f2009f471a1790000000c7bcc19a0b027de400cc5813ff20062ac09f7900371a04ff48020cb027de400008e2c2f30681b409f79]) (q [0x2f4c84ffc80276bf27fe4007c3213fd200832fc9f79002fd7a4ffc8017ea427f64013f5f93fb200002fc99f9002fd724fbc8017e8927de4011c5f93ef200004717f79003f17e4ff48017e7c27fa400003e13fd3065f9909f59]) (q [0x14a93fc8020c6a27de401067093ef2008323c9f69000026717bc800012e8bde4000093c5ef200004d62f79000022ea3bc80001308bde4000094c5ef2000045d4979004199a4fbc8020ccd27dc400cd5793fe200669fc9fe1]) (q [0x1a08bbc8020cd0041e612d048020f20084b4121798334160083c80198b0043e5a0b048021f20062ac011790041960083c8016090043e60d0368020f3036824010f9000017e08fc801a087047e60d0368020b3036833010d9]) (q [0x40dec087c801f887047a60d037e020720084c0df93981bf10e08d4cba0c64041e6570632020f30652190107900334c808f880000be047e60c9032020f2a44819010f9003e8c808dca411064041e5f4903202172009699010f9]) (q [0x198bfed00000d01e7e400ec6814be200002005df9003410052f480000d02d7e4010658202f4005824101ea00001607efd41a06d040568010366203b5036824101ca003410e80e500000d03e76a06fc682031400833cda17a]) (q [0x3f17ebded0020cbf3e56800bf5e9f3b400002f4f9da002fd207ce50027abf3e76800bf5c9f2b4005fa24f95a002fcf87aad001f8bf3e72800ef5f9f334005fa5cf9d2002fcf85cec80000bf2e76401066f2feb400003757fda]) (q [0x40df4889d0020d037d4e801034414af2008ec0d21790040df452dc8020d03295e4011d8194af2008194893b9000020650fc80206fe295e401034494af2000021c31f90040d0e52f48020d0329de400007f94ff20081a40a7e9])) (N (q [0x3e1a04ff480000cf27fe400006813bf200003389ff900001a04cfccf20cd027dc4010668132f2006824098f9004f1a04cf880236d0265e400d054933b200681d099f10041da04fbc801a0c427de400d062932f200682209f79]) (q [0x418c84cbc800011b325e401073213ef200441909f79000023864bc8000115327e4011c83192f2008a9909f79004e23864bc8023915325e400008a992f2008e240c979004ee3864bc800013b8e5e60cfc3213ed3065f9909f79]) (q [0x3412689bc801a093407a4000049a03d2006824cefd9003412676ec801a093317c400005724ff200499d8c3e9000015a93fcc19a008031c5a09004019e20084b400d71004194c063c8014c90033e4010652820f2006824c0df1]) (q [0x97419a0082ccae0cd0041e64f0668020e306682401079003e9a008fc80000d049fe5a09044020f2fa6824010f90037d20087cb413c90043c6790668020e33c6824010f10034188083cb418a90041e5a09044820f200682201079]) (q [0x84c0d20083c8021303485e60d0343820f2007fa1c10f981a410e0874801fc87045e4010643822f2008321c1079002410e08f48012087043a4008943822f20043a181179004250e08bc800010943de4009034021f30681bf01079]) (q [0x1f832fc80000c55b5e80000680cbf200004196d7a0000278b6f900000b6595e800005b226f400002dd6df2000016c32fc8000000197e400005b28bb4000040d6dba8340df8d08d00206d05b6680000320bbf20068190a5f9]) (q [0x2fd2088ad001f4bf4866800007d2ff34005fa40a5d9000017e52ec80000bf00f6400bf5eae6b4005fae5215a0000262bfed0017ebd44d6800bf48226b400002fd115a0000254bfed00000bf0576401067e2feb400003d97fda]) (q [0x19a52fc80000cd297c400003994bf200001c0a5f9000008641fc80000a7297e4000072143f2000041a057a000020c50bc8000102487e800007214bf200000022d79000016252fc80000b1297c4000058977e2008340c1779])))
def p11u2d5:=d2 E 8 598 54 (N (N (q [0x80227a400008bb40ed59000016c7627f240117681d89f4900001dcd027f240106581d89f49000022eaa325e400008bb415559000016caa27f240000004ea2a79000000117745e40000742209f69000000115745e400008bba09f69000022ae827da4000000454e379]) (q [0x2f4f86427f24013b5f9f09fc90000001175fd6401065faf49f59002fd7ab827d6400cd5faf49fd1000019abf27f440000832fc9959000017ebd2676400000046d7f59002fd7ab927d6400005fae499590000000d45fd6400bf5ea249f590000001155ff6400008aafc9f59]) (q [0x17e7c0476401066821c10590034198870436400d04821c10c9000020cb6041e40000004256d798340df8d0040640000662fc10d9004196080041e400b04820010e900001607e043e60d036820010590040d98800436606d04820010c9003410e80047240000681f011d9]) (q [0xb62c7a4000079ac0b1a90040de6d02c6240000002003be9000000000915e40000833f0b1690000206fc2c6a40000002003de90000000800ffa400000048901690000000f12c7a4000083200ae69000000121405a400000048500690000206802bfa40000833ccb169]) (q [0x20cbd3e56800005eae0f95a000019abd3e74800005e9f063d900000007c18f6400005ea40f9ca000017e7c2972400009eaf4f8da000017e7c0176400005eae4f95a000017a893e56800005e9f0f55a00419f8bf3e52800007b2fcf9ca00001f8bd3e728000077af4f99a]) Z Z Z) (N (q [0x198bf27f6400008bbb1a171000022ae6685e400008bb41016900419608027da60d03682009f490040d988027f240000681f09fc900419e6d027da40000002d89fe9000000117405a40000004550169000020cf327da400000044da1790000000b622fa40000832008b69]) (q [0x22efc325a400008bafcc97900418f86427da400000045d7f79004197ea427d640000832fc9979000022abf27de40000004557f7900419f8bf27da400005e9f09fe900000007c267a400008bafcc959004ed7ebd27b6400008aafcc95900002771c5fd660cbf3e1909f49]) (q [0x17e9032b6400005f9f0cbd9004197e76041640000832541079000012a90043e40000831e0c8790000000bf3c76401066d2fc105900001b0bf04364000083328107900419f4d0041e400fa68220107900001a090459e40000622c01079003156090041e400005faf410d9]) (q [0x80197a4010679ac1012a8340de6d040428010379b31018a00001e6d03e628000091341016900419a0802b9a4000066200aee90041960802c5a4000058200afe98340da0802c524010366200b1c90040da0802bf240000681f0b1c900419e6d02c5a4000079b30b1e9]) (q [0x23abf4856400007d2fca599000020cbf2956400005faf4a5d9000023abf295640000004757f59000017e5224e6400005fae46359000017eb9295640000002fc13d9000017e8918d6400005fa24a5590000000bf067640000002fc3bd900001f8bf18f6400005f9f063d9]) Z Z Z) (N (q [0x419a08727d2400d06621c9fc9004f1a08727f0400005b2249f6900000011c5b5e400008bbf1a16900001e8b627da4000062ad89f69000020cb627da400009e2d89fe1000016cb227da400008e2d89f69000016eb627f8400005b2889fc98340df8d027c2400008bb40c979]) (q [0x3f1deb727e0400b75119c9fc1000022f037e5a400008bc0df9290040df8b727e0400009745cc979000022ea3325e400009845cc979000022ea4325e40000832f89f79000027717321e4000000454c979000000117325e4000000460c979000027715321e40000004ee2a79]) (q [0x1babf043640106602fc1059003017e90043640000601f011d9004197e9c041e400005fa6810f900001387c047a401065fa701059002fd7a9c0436400005fa6810d9002fd387c047240000832fcca79000017e9032be40000001f0cbf9000020cbf3296400005faf4cad9]) (q [0x122685e4000083340ae79000020cb02c5e40000002c0aff90041a06d02c564000081b30b1d900001a0872c72401037e340b189000000094407a40000002008fe90000160802d7a4000081a005dc90040da0802d724000066200f9ca00001a0802e724000079a005de9]) (q [0xf86418f6400bf3e190a5c9000017e7c0276401065f990b959000017a642e76400bf48190b9c90000276bf2e76400005fae06359000021abf5ed64000066afc63d1000020cbf18d64000086afc635900000010d5fd6400005f8c42dd1000017e9018f6400005fa20a559]) Z Z Z) (N (q [0xd6685e400000045da17900000011a685e40000004719f7900000011c675e40000005058f79000022ed0585e40000622c09f79000000117585e40000004556179000022f03685e400008bc0da159000022b036856400005faf49fd900000011c5fd6400005f9f09fc9]) (q [0x115715e4000000455c979000000115721e400009e4d22a7900000011758de400000045d63710000001378bde4000000412077900000011781de40000004550f79000020c87265a400008aa1c9f69000000115345e40000002cc9fe9000019ab327f8400b75b2889fc1]) (q [0x17a7c0436400bf481f011c9002fd207c0432400bf5c9f01159002fd127c0456400bf3e1e81159004257e7c04564000084afcf959003f17e7c0472400ef5f9f01199002fd2e7c0474400005f9f4f9d90000000bf3ef6400bf3e17011d8000017e5c0476001066f2fc1059]) (q [0xb2195e400000043d6d790000000b7197c40000004186579000000089195e400000043c65790000000a2197640000002fc5dd9000016080297a40000002c0b5f900002068017764010368200a5c900001a08029f24000000330f9da0000000d02e76400000000065f9]) (q [0xbe297e40000002246179000000116325e400003e190a5e9000020c642e5e4000048190b9e9000017ea4297640000002fc3bf900000007c18fe40000002f4b9f90000000f63e7a80000003f0b9e90000000bf1ef640000002fca3d9000017ebd0236400005fa4008d9]) Z Z Z) (N (q [0x1deed27ca401173b1909f69004197e7627d240000832549f6900001847627f2400000045dd37900000011574de40000833289f79000026717685e400009745da159000024f17685c40000003418d79000000000635e400009845da1590000000b427fa400009e45da171]) (q [0x17eb949d6400005fa4cf9c9000020cf527da400000045cd57900000011770de400000045d937900000011747da400000045d9b7900000011766dc4010666abc9f71000020d0227de400000045dc979000000117495a400000040899f9000020ce4261e4000000454d779]) (q [0x2fd7a890416400bf482241059000017e88041640000002fd17590000254bf0436401095faf41059004257e9004164000084afd7b590000212bf4856401067e2fc105900001ecbf0436400fc5faf410d9004197e7c0456401065f9f01059000017a7c0476400bf5e9f010d9]) (q [0xc523de4000062ac0a57900000000014fe4000081b408fd90000000bf18f640000002fca5d90000000bd3e7680000002fcb9d900001a0871776400006821ca5c9000020cd029d64000068330a7d900001a09029f2400009e340a7d10000000f4195e40000003146579]) (q [0xfa29ea4000000478a77900000008c29da40000000006bf90000000cd1afc400007e2dcb1e1000016ea219744000077add6d92003f1deb74060800fc5ba88b1c10000000870efa40000833f0a7690000000f629fa4010681bf0a729000000106185e400000024061f9]) Z Z Z) (N (q [0x184c127f64000000471855900001847c27f2400000045ddf7900000011577de400000045ddf3900000011577ce400008b9d8c979002fd127627d240000832549f79000012a9027fa400004aa249f69000022eef27da400008abbc9f69000022eef27ca400008abbc9f29]) (q [0x4192687041a401065fa4c1079004197e930416400bf5ea4c10d9000017e900436400bf499f011c90000180bf49f6401065324cc879000017ea649f6400000040927f9000020ce4499e400008324d0f69000020cbf49de400000024cf9e9000020cbf49d6400005faf527d9]) (q [0x2f4f864043657e903e19010c9002fcc85c0476001065faf41059000019abf0474400bf5eae01059003357ebd0434401065fa401059002fd7a900436400007d2fc1199002fd20880416400fa5fa401099002fd7ab90416400bf5ca4010590000000bf5d564000098afc10d9]) (q [0x110325e40000832fc7979000020cbf1e56400005faf479d90000001125fd64000000254a5f9000000106205e400000024081f9000000089205e40000002fc55d90000000001a7e400000000067f90000000c8485e40000002208f790000000c8295e40000004188f79]) (q [0x19aaf297c40000003348df1000000102297e400000047e077900000011e43de40000000023f79]) Z Z Z) (N (q [0x17e7c2672400bf5c9f09f49002fcf87a27d24011c5f9f09f49003bd7e7c27e2400bf4b9f09fc100001aabd27f6400008ba70c969004197e9c27da401065fa709f49002fd7a9c27f2400008bbb1d479000000117765e4000000451d979000022efc765a4000000454cd79]) (q [0x40da0814072401067e200106900001ec80043a40000833cc10790041a0680041a4010679a00106900001e080043a4010379a0011a9000020c81401a4000081a0501e90041960760416401065fa981059002fd4c900436400007422010790000000ad45de60d03682801051]) (q [0x418f864041e400903e19010e900000c85c047e001065fa901059002fd48900436400007d2fc11b9000025abf0436400005fa2010790000000bf45de401067e2fc107900001ecbf043e400005e9f010f9000017e5c047e000007e1f011e900000005c047e20cbf3e1901059]) (q [0x24cbf2e5640000004997f5900001f8bf2e72400005f970ad99000017e5c217440000002fc4fd90000000bf1f7e4000000268f9ea00000009c2e7a400005fa7063d90000000bf1f76401065fa70f94a000017a9c3e72800005fa68f9ca000017e9c2e724000000444c979]) Z Z Z Z) (N (q [0x4717ebd27d6400009c4717f59000017ebc27d6400008e4557f590000001155fd6400008e2fd7b590000238bf4856401067e2fc9f49003f17ebd27f2400005e9f09fd9002fd127c27d2400008e2fcf959004197e7c27d2400bf5e9f09fc9000017a7c27f24013d5f9f09fc9]) (q [0x419e6d0041e400008334102790000000b040fe40106582001069002c1007e043a60d036820010490040d98800432606d0401f810c900341007c047260cf3682001069003cd9880043a400f35820011a981bcda080046240106682050069000019881403a400005820501e9]) (q [0x206f32c6a400000034041d9000000076197640000833d41079004199aaf041c400cd57a4010f1000020d02041e400008124010f90041a06fa040e401037d220103900001f487046a401067e21c106900001ec87043a60d037e21c1029000020cbe041e400005f24010f9]) (q [0x17a973e74800005e9f0b9d9000027abf2e76400005f9f0b7d9000017e7a2e5640000932fcf95900001debf2e66400005fa5cb9d1000020cbf2e56400005faf4b9d90000000bd2e76400005fa40b9c9000017e5c2df640000002fcb7d9000017eb92e56400005fa24b959]) Z Z Z Z))
def p11u2d6:=d2 E 7 229 63 (N (N (q [0x1174a93ed200000000117655e40000000018cb0bc80000000035961790000001036831ab2000000001155fd640000002f4f84fe480000000045d6d69000022f037e34212000000000c6325e40000000018c80b480000008bac10169000022f0368202920000001987c27f2400000045de6d0b480000000045de769]) (q [0x12279b42d20000419e6b02c4a4010681bcda05884800010379b30b189000000000913f2d200000026d21401a400000000244f3b480001063217010780000120642e021d000000017a5c043e00000003d8f8087480000007e17011e8004197e642e020b000002f4c85c0436000bf48190b8086400001065e9f01059]) Z Z Z Z Z Z) (N (q [0x19abd3e13f8200004f57a7c27b240000832fcf84ca480000005e9f099c9000017ab93e13e9200002f4f87a27d2400008aafcf84fa4800011c5e9f09f490000000bc3e13e9200003bd7a7c27e2400005ea5cf84fe080000008bafd39690000001175fa72920000000011561564000000304f84fe480000000045d2b79]) (q [0x3e0bbb2000000000cc2e76400000041960573c80000009140da1590000000803e0bb92000000198802e724000081bcd002ec4800000079b30f98a0000000f36817312000000244b0405a40000832c1005734800012281b4101490041a06d04015c92000040d98802bb24000000330f858e48000000681f0afc9]) Z Z Z Z Z Z) (N (q [0x1deb75b13f02000000001175f5e400000045d7ea4ac80000008bbf17f690000000008c2feb2000000277155f96400000045d7ebdac800000069afd7b59000000000692feb200000017ebb27d6400000045df8bfa480000bd449f09f490000001155f9f2b2000000238bd3e5640000832f4f84fa480000bd5c1f09f49]) (q [0xbd2e15b3200000017a5c217440000002fcac42c88000000001f07de90000000004d173d20000001387c18f240000002fcf83ee480001065fa70b9490000000bd4e1739200000017e9a2e72400000000220bfac8000000001f063d90000000005e973b20000000011f685640000000021cb63c8000000004386479]) Z Z Z Z Z Z) (N (q [0x206cc40a01920000001a0813e72401065fa4cf8082480000bd499f010c9000017e932e02390000041980bf49964000000301267ce480001065fa9926590000001068124cf200004197e933e5240000002f5267ce480000000045deb6900000011766abee200000000117815e400000041a044c3c8000000004559759]) (q [0xbd5c172b200000019abd2e7440000002f5205ce480000005e970b6d90000000bd5c972b200000017a892e5640000004917e5cac8000000922fcb8590000001265e972b2000000000bc2e5640000002fd1a5ca48000000004917f59000000000922fcb20000419f8bf2e5240000003d97e5ce480000007e2f4b9c9]) Z Z Z Z Z Z) (N (q [0xbd3e195b200002fd207c32b240000002fcca5cec00000005e9f010d90000000bf2e023b00000001987c04364000000340b808ec0000000832c102790000198803e021920000341005c04720010679ac1000814c1a06f36820010090040de6cc400211200003cda07c046240000832c10280348020d03682050049]) (q [0x7c3d0c6b200000017e7c0ef240000003f0f831e48000000779f063990000000973e0c7a200000027abd2e3640000002f4f85b6c80000005e9e8b9590000001245f9f2b2000000248bf3e1640000004997a7cac80000009ec997f590000000ef5e9733200000017a972e7440000000024abfac8000000832f4b959]) Z Z Z Z Z Z) (N (q [0x17e5c2b0233000002fcb842047400000002fcb802ec0000106601f010590000180903e021920000001805c04760000000268f8087480000004e17011e8004197e9c3e0209200002f5387c0432400005fa68f8086480000bf4e17011c80000001063e194f20000001207c32ba4000000000ca5cfc00001065f9f0ca59]) (q [0x3e077d2000000000f62e7a40000004957e64ac80000005f97009d80000000bf470c6b20000001707c18d640000004357a7cac8000000669f063d10000001063e0c6b200000021a7c18d640000001f06216e88000000481f063c90000000bd3e14b9200000017a7c013640000002e4f831ac8000000449f06359]) Z Z Z Z Z Z) (N (q [0x17e7a2e022b000003bd7e5c0466000005fa5cb808e800000005f9f4b9d8000020cbf2e022b000004197e5c041600000002f4b808ec00000bf5e97010d80000000bd2e021b000002fd205c0472000005fa40b8086400000bf5c9701158000017e892e022b000004997e5c04560000084afcb808ac00000fc5f97011c8]) (q [0x77adc659100001f8ef5b963020000000011f7e5a400000047e06fc94800000000494c979]) Z Z Z Z Z Z) (q [0x17ab83e020b200003357a7c0434400005ea40f8086480000bd5c9f01059000017a893e020b200002f4f87a041640000002fcf87bac80001095e9f010590000001095e9f2b200833f17e7c0412400007b2fcf8086480000fc5e9f010c900001debd3e0213200002f52e7c043440000002f4fa7c6c80000bd3e17010d8]))
def p11u2d7:=d2 E 6 65 54 (N (q [0x20c652e1e0000048194b8e8004197e652e16000005e994b8d8002fd20652e32000005e97010d800001985c0436000cc4017010c8003cd987c0422400f368170118800001a0812e7220cbf499701048002f5265c0432001066024cf8490000180932e72000005d9f09f49]) (q [0x2fd1a5c0452001095e9701058833f17e5c0412000f65f97010c8003f17a5c0432000bd2e1581098002f4b8420434000bf2b1081190000017a5c013600000932fc055800419805c0416000c04817010c800001345c043a20cbf4e1701048002f5385c0432000bf4d17010c8]) (q [0x2f4f45c0416000005f9ecb958003bd7a5c0426000bd4b97010d0000017a7d2e360000092afc1158000024abf0416001065e9701058002f5705c0416000cd5e97010d0002f5205c0432000bd5c9701058002f5125c0416001245f9701058004997a5c0416000005e1701158]) (q [0x248bb3e16400009ec917e590000001255ed640000922ecb859004917e5c069600000002ecb959000017a8d2e524000092bf17f49000017a5621644000092afd394900001e67c17624000079b30b9890048a06f368424000092990107800001ec5c043a001255f9901058]) (L 0x471f06349) Z Z Z)
def p11u2d8:=d2 E 5 12 45 (q [0x2ecb80d2c0024abd0416000bb2e020b0bd46970104892bf17e08242f4ac420424001245f808b1255fa701048000024a653c0024abf32961e6cc2e02111066024cb848])
namespace Cp11u2d8
def R:=j7 B p11u2d8 (fun _=>none) 0 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d8 i n:=d1 gh ok
theorem a0:R 0 12 (p [0x4bf])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d8 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp11u2d8
namespace Cp11u2d7
def R:=j7 B p11u2d7 p11u2d8 12 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d7 i n:=d1 Cp11u2d8.safe ok
theorem a0:Q 0 [0x3e02e01e95e2300f20700f4af4af007c71007007]:=by decide +kernel
theorem a1:Q 16 [0x8fc303f03703720751f03751f02f007027]:=by decide +kernel
theorem a2:Q 32 [0x4af4af3af05720720720720720720703f207057207e182bf0c81c81c13f8640e05e09e08e09fc3]:=by decide +kernel
theorem a3:Q 48 [0x49202f3f705740be0bfc320702f04f408e07e06e04e803f120730f01f027017]:=by decide +kernel
theorem a4:R 64 1 (p [0x0])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d7 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (s a4)))))
end Cp11u2d7
namespace Cp11u2d6
def R:=j7 B p11u2d6 p11u2d7 65 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d6 i n:=d1 Cp11u2d7.safe ok
theorem a0:Q 0 [0x300b2096dd25925b758c416234806030c711880324021b10004b6e9243111840249218ec063b1904631c7258e38e]:=by decide +kernel
theorem a1:Q 16 [0x115e08c6904020c00e360079001e4124924120122dca18ed10588db4900180]:=by decide +kernel
theorem a2:Q 32 [0x4324103049000e8002c115c0c70104882c46c515f1016dc0006231000f88d8e2963ce3888f1126e46dcc9915c22b8]:=by decide +kernel
theorem a3:Q 48 [0x32bb2bb2bc02f017c04e047807c09c07f8601e800be202f8e201e75e01d7ec64c7258e38e08ae20875f105881b1]:=by decide +kernel
theorem a4:Q 64 [0x6705f06f06705f023057e182bf0c4609fc304fe180801fa11b2b823f0c11f8606e05e02075e80fc4675e07e239201b8090657]:=by decide +kernel
theorem a5:Q 80 [0x4b70d74b70c7e1867f0c31f8617fc30b7c02e15f846029c2bc15c29c03c4613ed8e13e12e2308f1184384b847843800007f07707f07700006f]:=by decide +kernel
theorem a6:Q 96 [0x5ff77bb177e18b7f0f862cfc355715f557147e18abeef7675fc314f0ef4b7e1857813f0f8628e25f04e24fbb13f11f10f0f70df0d713701f0cf0bfe1897b2beef77c3e1f0d2df8614fc3e1893eef7623fbbdd88b887f0cebc41c3fc2df861efc30ef0e70df]:=by decide +kernel
theorem a7:Q 112 [0x2e1a13fe1e226e75e0ebc097a11a12702311f02359f17f59f3f700017700461ee240ef1187388c37c08d0b7a11816715f17f16f16715f]:=by decide +kernel
theorem a8:Q 128 [0x23188cfe3b0cf8c26c92c12000412c7258e38f0f0cbf0db1c1ff860efbb118c7b638c78c384b83784783382f83af147]:=by decide +kernel
theorem a9:Q 144 [0x2404f800d301af1069e6208e06bd01ffccf5c6bc69d21d15c69d4924124806f063b01005a63867e03af3af3af121d79d7c]:=by decide +kernel
theorem a10:Q 160 [0x41bf0d71bf4570cf3f71bf3f792492063c09f1b71825e047c087882c4680afb14b6f86c5628af9200092211205200a090280400422904482480412]:=by decide +kernel
theorem a11:Q 176 [0x4571ef13f4571373f745712f15f824f047e40875d6dd15c61171e75b7104f20101924124823a077e0eb8e7c10f1d75b7824924820e39eb6f04904903fe28820b11a2c504108208ec820038e03be073c0df]:=by decide +kernel
theorem a12:Q 192 [0x1300310bf82ff201f7e56dc6c3feb6e07de4123a249041ece76726907dc2de0b7c167d04ee8f7a2ba2ba2badba2badba2b8e3e45715714f1ef457147]:=by decide +kernel
theorem a13:Q 208 [0x2418f08ae36e30fc3e1f0c81c0006cc4931840e31fbcd115d05f8]:=by decide +kernel
theorem a14:R 224 5 (p [0x4324840ec820000036527b00824124c71c7158e38e38a58e38e38e23868afc3197])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (s a14)))))))))))))))
end Cp11u2d6
namespace Cp11u2d5
def R:=j7 B p11u2d5 p11u2d6 229 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d5 i n:=d1 Cp11u2d6.safe ok
theorem a0:Q 0 [0x2020085c1641242a48248a49053d400c46428490092116cadc921500924124128e81b2142bfd014249000249c082c28428c012005b6c3600471bc50a047b642a7534920a3a141b0090a924004845b6090a90a00032210040200056400200180012080c06036080c40ec0c31023c040820100101b0c28d04030400030180c06400188c31c9c7d861469201b2000186002000a00180031000]:=by decide +kernel
theorem a1:Q 16 [0x8f11891802f88000580085006d8e202904786c724120a00bc051009c007c01e1248611809f00125b6223c446003e2a78e1847888f100be389d8e35300bc249249d8914924901b04924e256007a086d92014442db2c12150485010400a10400a050164002080285bb1800e0249002a44200802800ac800400b1180492005006146c7001f2140080c164820a7a02830c0202a4004805110b6cadc1242a090a020104114c2014740010b860b242a41242848a69042a]:=by decide +kernel
theorem a2:Q 32 [0x304b6030170d53006c004802e48909920c30124f449248220040a4064408520290512492002888506d90c90a901504854001b010229ec02023e1b1c71403fc40480511016da6090a8242808212244ed309119244609191208104288a3a000808fb658242a090a020808000021000008a227081488c1202a4914490014440db2c12150485010410020808589c4a4901501520924028885b656e412150412024800403fc05c9249009201b8a9a]:=by decide +kernel
theorem a3:Q 48 [0x2451019d64a4f6450409b900090414f40506180405480092014f40830c1015200208053d0a61824104854120828e8506180485480a8242a014f5451449201203781804f534808c0ce041308f1c10c2e5a01b1c00a9a87c628a63142e382185826580d8018815c218a17211d4c54f2ddedb1d9017e0daa6a1f18018a01fe201fdb418cf76c463b102b8c0058e3908f1027e23123602bcd318209b128e088a30c30c893812054c09e31248243789c3121b0492090480d924e]:=by decide +kernel
theorem a4:Q 64 [0x923aa208288e446191882085103620010a98007fa9a18471b11811d4f0c238d84008c46f08f08c0118a046088c0ff86118a321188e3623004605023d5343123138626d0112050480d924ec02c328160001888d8d86142c8c106416000006c008c0ee020308f140771a011e980180c10a10200453086c000000280850000b058e0229101bd017d29005f208a28a28ea8a7aa282382311a2980dd49ec041924f64920036085081002298436012012888085db6090a82428082000a02140000040402c16380]:=by decide +kernel
theorem a5:Q 80 [0x2647e208fc46246c0979a6304136251c11698c30c3224a3812054c11e3138904b4f0c4a38626d00924901b241203649386010c30b96832170c40ec0030c446c2c761850b2220830b96190b80000c00580a10400a005ee40020808a7808d80914c2140a13a10040200053b900080114f0002410a0042a680043c11a19024a60990250944a0d82490846087030a9803108460918004a02308120a10924360944a052250289849380430c2e5b2170031c060863938f84786142c88920c2e5b642e006030436028410000a13b900124f003223c214229814244200800800a77200002a29e006085080]:=by decide +kernel
theorem a6:Q 96 [0x1de0e7c4924e241248249249c4837d0ae8124a0486d124924a24364924a28941b249c0d7410ae4928125325124924a2506c9249249449067831c62492417e090dec3121b0492090480d924ea982dc08c92490494f12482490482490d92493530578c492482437892402490d92492492492c8fc409f8900002803600029c027c08c14e234047864114f6009f180023c000021188c62400100310000050000100310000050000100310063b11de326c71c76388c71c76202000050c06c462012e00]:=by decide +kernel
theorem a7:Q 112 [0x9b88c18f88c48db287e69539809b3ba2b5d0c704dd0af0956b924ac492482fc92492512506c924908924ed94416d8ec06db12441b647639d0d3c33bb63ce205c30c30c3b08fe18818c18e38f3a618045c60232436034e042b8410b06168a98c06db68dec31c12fc238de190d8e5b08c08c47b1212708be04ec424e857409c8125344938904a24368925128364924847c22f53189279249048b892462511b1381203610f1aa71b077a15c215ca6affa9e1aa71b0affa98c454c46f111e11837d0ae2311e20927111843f03dc1ce10706b831f02dc6cc46486c1fe4a87c620afc44789249a983dc011e]:=by decide +kernel
theorem a8:Q 128 [0x2a6092447b3249189a9d4c0db015f6c14fc09786daa7cabfc26c51861825e30eea7854c04230a7843f11aa63041f142342be0230a3a15c462307f88c4649223a9d4e12232492490d92492486c124924924924924a87c9249243602c12c3002b8181de31d8003b58839f1c48d8e02bcd318209b128e02c186186449c09001bf8a4493808f1500409c4a402202491d304fe6304136270c3224a2481451894490480127d9a089031da6826c3bd91db12441b61861b00134f0183a13708a7860a1f180c0cfc31000]:=by decide +kernel
theorem a9:Q 144 [0x6c361dc9863b638059f04bea7c80538a9a02a6008ea78a016fd534857f7775357fcdb0c1671534154f0a988c2df53c46a98000c557e3118e2013208ea6abf43111e189284071d1d262c5dc71c76c30467a0b61888d059c4604796090af11248249c508f14abf24124e24924904924938018287f9006c000013e8478d4f11804060157c06000d82bf34260826c15758818a1854d0004753]:=by decide +kernel
theorem a10:Q 160 [0x61dcc3b8e8820d9145b79108e02e191017fc88445249089288442004016c852724050120b638ac7623bc6258e3b638a5b1c4058a0820bdc7d5efa8218c6c6c514c24900fc24c2882082442442b4208928a2db049291251490a2a450102bfd5fe14a98a9a106ed5fe105bea602ee801185dc040611e2000360054c287c00280800050300310057000000a00d801530a1f000a02000c0024057c00100300310157032210040200056400200180012080]:=by decide +kernel
theorem a11:Q 176 [0xc10c2c132c00c40030cb2230a4c184cb0031000d81d993e4c18418619104a22dc30bb0240d993e36070480012109482010400c00c120904801420000050b0000041c40c3b007612405406d80b90f40110c67bb0186172820f4000628a736030c2e50000018a29e1020d840801040e180c05cb0000c500b0030c7602040800040e000c051961881b0110000206036206200ae024028885b6090485090400820216272010490020808589c4a0bfa405412]:=by decide +kernel
theorem a12:Q 192 [0x25204062494850924506dc35f53d89249249246c493912401851b1c1a7c85002030580000a00d80c2a6143e06430b96831015fe3103b0120829e80a098009202a4000820050280b2001001030c1a7002080482014740500c054c2480a904801420000050b004003b008219f03003b09287d015211867ea62342a6231188c31e046197a9818ec88c861760b418801971881d80050820050280b2001000c328c00820031e012abf0480b6088c031e860acfd80080005486030c4061c0]:=by decide +kernel
theorem a13:Q 208 [0x12009048211841200245e001c7d0404401001001ef0eba02a414003ce0011e9040420114c70c0082483de1e7e182439f8077c3aeb21860e7e3040e3e81c7c3233c60037e06c119e028b2c037eb20008c2402586180006c919fb628cf26a7812492493b124e240096082172c30d836e00ec2d835e36271]:=by decide +kernel
theorem a14:Q 224 [0x2070ffe183ee49200202000828000800001080102000000000202d00808081000002430384dc30001a275f6d8af9c00405a010500009d7090000210020400000013ae23252afc90124c8053205422f9d04109249124815f381b0467921400002202e00e0e8c36404ca018e80e48be000c1c7c046922e0001288a4a04928a2506848022044008500510096506212586388]:=by decide +kernel
theorem a15:Q 240 [0x82090000121b08944a424700440c5244a28247c00086276030c66d845f8a4989b0a20c63a318e818883f011a42498ed86336c2f0f0d044f8ec440fb61b08fc0c21fc46c728f6c43ff805c311e3c311ff0c464885d121f72446f041108bc44f0411410f88c45e81210022710f88c94042e4920969844a2521078103a52492404b4c9243fe920a48a48a083f6002589]:=by decide +kernel
theorem a16:Q 256 [0x386267e1800904920012fc9000904102387c30904a4c2574239224114d05c341248224122844a4a0022120322040901127b128920144445b643242a4054121500004924000404049001851864315b2031ca3184aeb2c0240092018891f08d20241880908a6382e1f0e0c711b095e011ecb8623d8f0f2119281209e1895f8623241249224f]:=by decide +kernel
theorem a17:Q 272 [0x1208084109dc040214389fc4ee002490009bc21a0000140000c926005e3ac8e130430284d851b70d0c502314088108d0e184120000305e384120405e3e402030c31200000a32800430a00000005190016080000086185184980026c28031808c622041000012124924900ca882100809d86080d862b6d85048c72231c88023081289cb26c0c821338c00c728f6]:=by decide +kernel
theorem a18:Q 288 [0xa32002c10000010593636132c9b0b1406173e01d7d0411a005be05ce26716f827073c0b5d6c13af82c234059e8275c462cf2492458f144d8802400580afc2084d856e808e289b11208a61202af482480afc56e2af2492454e30b9610041614f810400619014b814f8a5c0009240028f0126f0040003a80000a280287030c10406593612c27f180c46]:=by decide +kernel
theorem a19:Q 304 [0x1ff8f7c7ae3c7c3a71cfa0308c51fb88d60e04603ce397038f1c38cff863ef15355fad9c12066fbbddeef87847c35eff0d01c316fa118a308f8614efbb1978f9f77bb09120925243271efeef768024904a0063e3d7dda1bb0492801e78dff863c7e180012480061f5383bfa98c49209171248c4a2362702406c76e3af118e9c92492460fc31cff0c604924e380ddf86397e1a089c492401b7a9dc71ea77048049206ce02f1f2010005c30c48006ec70fbbdd8dfc6ee36f1b38d7f863571a78d1c67e337dd8cbf8632718f8c5c61e30717f893c5ae1df17b8bbc0146500080000]:=by decide +kernel
theorem a20:Q 320 [0x83df08241021611b00253d5bb4a29103209044d809200a00a1bb481082102882041480c126c0141010000005240140c05490400a004100204304405855936020878e30031ca3da08088080114c70c00824b1c60188ec6293d8603bf1808c90d8102085085c30b454c60001404b4030a000005821db802848000a78200218283af032d801d388c80fc3001216ce1b7000d7f77bb1bb0519f047876e070c54070c5ce03de38692614ee178fbb1ab901c7de077e1a8e486bc0d3c7cfbb1800308f1c347]:=by decide +kernel
theorem a21:Q 336 [0x462315be13f905c46046277207907c82e40f15389bf65936063904407188031cbdfc7638af7f1c71c71c71e1e38e3b12710d8249c496a3e24e24e507fe311863901f8e18e39278e38e280fc762b1c47efb1d8e38c8040404025838e1801049409d71f780070c05838013ae10402430b4655f824001289e78b76945209244da9144f385c3412492ca0f9c0d1378618e518c1649853d5bb1a080a82092018a4c249ba82048410405489249289428412005006c00102182209]:=by decide +kernel
theorem a22:Q 352 [0x203869d743014f911c47c302314b90fc88e43f12f8b1c51fb20264070c6200c72f7f1c047c3000e1f0e08c12abf409005006c001021822090000b76820420824820801061b0010048c01020000db0c30013af808e0c085fbb1046230308c0ca421beec86fbb5c3a75c85e2311924924909d4efc3447a9dd4efbb447f0d70ea7753b909e16e24f53ba9dd4ee80afd0c050e41f]:=by decide +kernel
theorem a23:Q 368 [0x2cfc924924924364924928124924a883a204b008208215051124a0d9212492490001016804040408000012c7158e3a620258e2bdfc208d03b08f86a2181c260386000163b06ff21c30046005a0001097be8080040a880f4a24124805ef8031c504021806c01812480000b40000000100800530020005000005a0010030a3098013614018c046300c5011a010]:=by decide +kernel
theorem a24:Q 384 [0x120146422712890906d0483612488ee212492300da24926d04ac01246f233c2492492490d924da4924924a241389240082400140080000145d420801401b2001040206ec022f8092400000144c08be114c000241291120364a412480010000a06080a00000082400140080000145d42080140a06c800410285bb1889e02490028000028005d820d8000400493205410141d6275d0410924912040a2a49102a4402010280402b2001002c4601248015122ba2e822820a28db6da8b28b288208cd3ae012abf04e000c28d8e227e4530020b3f0b6]:=by decide +kernel
theorem a25:Q 400 [0x2084010a4a2495920924825b08bf947ba31ce64774d38c977113fcfe690fe48debd704c7821ff9fcd21e4cf233a69d2ee4c752492085d3be4fcc947b93c924bf257ae9228241401785112dc129c8fe124812d30894944495e093ea092489404b4c98497494880b229125008c95e2325b91dc60125847888f1257920909624911927c464a7153c48dfb08f111925c478923f1233e249c23c493e49724121c9c4d4c91f090e4924924921b249249243649249389588fe820477237e4b208119c9]:=by decide +kernel
theorem a26:Q 416 [0x49141053d0a2c09ce0202a49204a2112928893bc01103208944a027788f00024308c9df81200c0464e7153cb08f08c46b135311c04924924921b249c49209249c482521244480d92894904924a002022124809249049041080217041209201042a048c1204edb63b0c3137c6267e3b12762454f62498e208ff92d937c91e4d731d4c9af5384924924924bf24904936924e2712888dd2c8204cf]:=by decide +kernel
theorem a27:Q 432 [0x8a226124cd2242c824824122450f40288c5b643242a40541215008012008524944ac9209048541051d1040004288d08c463241240209450130924090090290280a8122838422251248c90490082482100429283649232492402096c31d86036471189fe30036048c12448c00006d89fe89c48a9ec4d4f0849249389b4924122d04e18946095f92d93fc02e4f731d4c9ef538492492492482702492712094449e82100429289246482480412]:=by decide +kernel
theorem a28:Q 448 [0x114423514122324824106240900080028010400023c2a636d06180d9103149c0006470802486088085d53180024133f25b293813ca3e63a9947ea631248c4a24920122ed8904938904a204be02c4ff000c12400cb54ea6300325b028b8c32153000000ec2c09c46090185b9000012132408e180920924882100085261248c9049008251444c2499a0485904904824]:=by decide +kernel
theorem a29:Q 464 [0x80005030031052f0062b3f188c464b0c143e001989e310000b1627e248d8a5f34c60826c4a380b86186191270240089180a980b0008031c9c7c30036036380c1004e000002010000409250581000000c860881801800120840021492491920920104904200852512024100128a084888188192452041010408008a11484819440c8118a4924002000140410080]:=by decide +kernel
theorem a30:Q 480 [0xb9f0b8e5bfa984bb924925b72492d7924920136ed8904938904a2062f8b4ee967e698c104c8e2514422d308e1861912702402cb963e161c9249271289249249448a4e249183eecaffbb00924026d240256c48c492495bc122ffa995dea6312491894492492492b7e1b0c4ed85ee0003218220600600004959c2020b3f92dc4cace55f31acfc92af9249249209d89249c482458f862ab800009218220058a9e30000aff92d9f9d89e54731c15bf25b2abb13ca7e6382afe4b67e72a794dcc654729f94dc9249249048245d8904938904a22a7000140c00c4287c0]:=by decide +kernel
theorem a31:Q 496 [0x483973d7b21ccbe7d7057985ccae64f32398bcc3fc924ec6177a78e1c924915332bd4f189c622efe1993f860123618c8e85742b804924a048200249249249249251048a06fe63f8637317d4c189c9249e49276649229249231288d89c0901ba9987ea63124924625124904922ec4824924904a386ef5330bd4c624924624364824128924e249249249449246de607a98e1ac1f215d0ae15ff5330788cb2e06ec5db54c6223d88a98ec0d7c6af8bbe857c76c48d88d1cc0e5ef2f3e2ff975cb7e4961c15ff62fb92a1f2708f625771a78cfea65efe1e42ba15ea62326a6d7f1bbdaa631249d5319b8cbf865e7e1804824903670160f92030440c2080177d0ae85740925226d031249249289251271289450c9cbae85742b8049281208009249449249201288245031f]:=by decide +kernel
theorem a32:Q 512 [0x64bb901f92d9afc21e6073184bb8ffcb66d7e420e5ff31a5de0fdcf5e5b319b1c1fe5f746d7367ec6c7c2566bf353e7339389a1ccfe6b7337999c600932f824d5e4ee1c4bbc1f7f25b3539a7cbde63a99a7f54c9c50ae857a9ea98dd935304d4c1381a5dcce5b73383dccaf0bfe19a5f8601389240177883e72d9a3f906f977cc620f7cb6687093f25d731883d72d99fc1ae647e4c63b7e6568073f3965cc7075fc99dcb67e72c798e0e9f995a01ccde587318900e7fe68f733382dcc3e9a7]:=by decide +kernel
theorem a33:Q 528 [0x69c010ae10a10a30b454c600401048616842d4c60008024b0c11010baa630002c71a7c6a98c034e008215c214056ea98c00180aeee98c104c8e251c111461861912702404029200ad5bb0120145b60b0347a01139144ac8e412814b4215f0480452480002030440c30000002401a1c04905910050024a01010857400400450000080c11030c0000008248608e01633b8240036db0337ec68f04edb1009]:=by decide +kernel
theorem a34:Q 544 [0x1532abe26a64f0f87c3009049200373d4c1bbc151c0c41fa992494fd105ea649240f249244a9d4ea7b0c6e78b0581b5d018e39158ac93d8e28c18e23bc7149ecf1181b3c602324378cc4ec71d893886c124e391363e3b1260c36036440c6bf0001877b6b60c3614dbf80c6b7c00191d96ceee98c104d894510d3c11c30c3224e0481a0c301b2386c71abf000059f9a9f00000a2020210ae80080450]:=by decide +kernel
theorem a35:Q 560 [0x4e002000080410482c080000050300310a1f02a75326a60e0e2a6b3f01111ea64d4c921f93aa6354c0049bfc204a04ac3640442ba249c481886f085fc9bfcb71337b98d67e6f78492493894492492892492484e04486088016246000104486088085c48c001964d8c870c6031da4101410e18412]:=by decide +kernel
theorem a36:Q 576 [0x335fe684c106c8e186191251c3046026d04802048818021307c609c718043018000004c4c1f08204a2104504884112d344a480a92084010a4923209001240090042924ac824120000036104020d80894e5f4000801200852494727256482490a82086482062924000f42557a3d7928f747af4727417fd949ec000902abc1ebc373c96e783d7838f80000d8410089071f2400000824000b0240db6c71c5f6080d80db2036d91c00c36db638e1fb2180d020301b2200006006401380]:=by decide +kernel
theorem a37:R 592 6 (p [0x1124d4d2480120085412412409a981b6db6176030c0638e1f8408361038049e7081c30180b96000c2ed8462309c7c36f708c46138e9e718478638bfa308f0a9945c0])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (A (s a14) (A (s a15) (A (s a16) (A (s a17) (A (s a18) (A (s a19) (A (s a20) (A (s a21) (A (s a22) (A (s a23) (A (s a24) (A (s a25) (A (s a26) (A (s a27) (A (s a28) (A (s a29) (A (s a30) (A (s a31) (A (s a32) (A (s a33) (A (s a34) (A (s a35) (A (s a36) (s a37))))))))))))))))))))))))))))))))))))))
end Cp11u2d5
namespace Cp11u2d4
def R:=j7 B p11u2d4 p11u2d5 598 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d4 i n:=d1 Cp11u2d5.safe ok
theorem a0:Q 0 [0x240a292850d06c92206451032092483204a2098a2a0086c4085220605645245525224904ac69454252c610aa38d44a6da4a9048209000802041020506d4e8100448108102a0829fb800ba15f751032e68188140a0415ea8a28a028a7145036a280a162f4d50d35c66cb0d92032033d8acf63be8058801401408141c93a00811208102a00a082b2b8007a0a2067a8188140a04153f75145100514c28a28802850a5c81a28972a348019019e8564a15955cd451542c410514550b10414ba5ca83659421a2b3d00c565018064b20064a01185c2ed8e186c2e1768d8c461802f8bb8500e298070a346c14f0d730231881801fb0b85d8dc30d85c2ec6e18d570a01ca8070a32a01786541a0d035cf6db1b861b6d86186572aa80f1b860a8386542a0bc0d06800100408108102a00448105020540841015555c0a840bd09b51020a0502251002990010283a8008112040040a020000038140007a1d11020a05020100408102a080082040a8200a00b40b0aa08029512a8a205028140a050003802dc10008140030528201028084a0160054000e546128152128068601b5bf24dc41a8834d719b8d355011a6e34d36e668150350269aa9a6894dc8534d376]:=by decide +kernel
theorem a1:Q 16 [0x2754262a858aa8a28a2a858a28958a9aaaa038a9aa9a6c3558aaa038ac064b018ac8e380c913aa23a28820a22a2282082572aa80c68aa100aa892880425813c46a86286047250e8710a1926e26a069a4b34d34d542069a31a6c04d34d0ac350269a6b8d034dda44a22542702e945008e008d0942f901903b10324f528a0310324c9124c515004364060881922492922a92412b1a89401fa51c702154da4b92485000001004081082040a0e01c08902ca042040a8202a0ae6005f2e61440c963a0414895146502cace28a26629ea013c65426131926a2f112646633194083198cc65900b10029900020102820370224c8000205410005d3c007e7a0400c750208145018172a054a8140205008140a280dc20800400420800410060004820001860004027c30017c010380a8040e0280ae790c258f8e188000006002013e10040e0aa010032006036008040342013841035100a4402990aa55500a0aa0ac612a15411a8d482aaa5803fb0b85d8dc30d85c2ec6e0a82c6355c28070a01ca8ca8970971b81a00b9800d0820800820820a9a1040841546a54d40b425552]:=by decide +kernel
theorem a2:Q 32 [0x2451444c2436920a01df50d0808942f923b03b2280a923b1022489226121b534344044924b03b2493d494922902449214971a20201b240ac89252456092930946121b84c26324c36584c24d0586d666cf493490d928921b14f64924924b319f496490d92ab55928a24d0f188934d88dc0df4234d995342b11a0b354f4d351a69b924904bd512806f502154d94b924050924228ea8bd88a71411c0da88a7114e203388c0aea08e37e80c468a7285f3d04272033d8efb1d0644a045444cda7ba4554480bf1205c503a249027544544ec40b0628a22a28a2762aa62e88d4c6476407d01c0649ec75d8ec91284c8a7a0404486c00c00c52493d8a49ee02bed8a795c6e186db6370c34a0d9651959460682dc72bf195940601c69ae3355944a2452226453d0202c2900300314924718524f685e9624a469b8d954c6ca69b9d75b1b2e50d0a834d34d09d514f50b3d53d51411cf514e7aa7a1b8a7a23aabcf44623453027a9efb0189b9ecf64023c91551d42a3ac7523036a246631d4538ea81b514f7151cf71cb280fb018ec063b23b20b9800d250205412a004102aea0541054d542542aa80d042894d542a8d05a35540b40855542a]:=by decide +kernel
theorem a3:Q 48 [0x208a7aa204b4c28486d28a039c1be01ae2305fa942f9010f03b27b24923b24f6491d9108a7a9440969884a2a28ec00cf11e2a6ce488193d5258e403fc0ec8ec9247648ec923b2409025a6098a2a6835436403fc0ac9248ac9248a837d404bc49b88069ae3d8d35534d069b29a8178d869a0b08166c05ba3658f494d129a6ca69b8d355069ae334dc6ab81ae0cf02324dc4d341a0bd8d35534d059a6831f1a69a69aa9b0dc6ca6e929a6894d069ae334dc6ab817e9638946fab1aae34d80b7c85367aa652c88d365d8d94dd0d342b80340102040a080d04081404902cea054102050415f2b7e8a6013e8214555e3b3d9226e3a814082030efa810426810004100122820a8c34410284a8042a02c92001d90074004010202a002099082040a0c8e1a8208512c924962a9021df502811414e2aa2aa2822822aa2aa28203198a084c555596595595595504197bd6fc03408cdc41a0806abb1a6aa69b73c05341a8134d54d86e355d2534d34d94dc25341a6aa69bb2bb027f6170bb1b861b0aa80f0bb0c30ca9aaaa03c28072a15070a6e5402f0572a0d0681044a284a2142436945012e0011a13672021e0764f6252476280c91032409425104c51500086c807f112922aa4922a924025ea515094047842a9ea810aa2db49724020810ea28a3a8a7134e01fd0b14515559ed0b14050b6391c36534166aa6a564a6cb15b184e7b2505c92c56c61380cb1fb238afb01942725]:=by decide +kernel
theorem a4:Q 64 [0x4920025ea8a80a049c2154f54085536d25c9202a0104920120a7a51509408ba810aa02f6d25c9242a090a80a821228942428ea121b50d34d34d963f344808f927b249e89249104fd4263a858a209bc5145425e7b42c514412736535586cb63f34d9602cd811754073d80c08ffa0380b064b0172401fc062490097a945425022e10b02154db2972480a8242451224984a28286af4dc6c9258fd48a2902b009440821ea68a209261495495005a082974b280d1b2e12e12e964b63f422a01544b04a2211841d0404743c2311cd287108f206a8808c1ff84726ce860ff1432493710682c1a69ae3371a6aa8034d371a6a059a253502cd0a9a6831cd351a69aa9a69ae3c6aba411204a22121b50006a1220605620449ec4a45019220400000805e80003dc4042000a10200c30c904014d000a6924025ea51509405b842a9ea810aa6da4b9240540200ef484789252869ae3c69a31b2e42cc6ab31b955b68b1a25c68028743251b89a69bbf734d34d54034d069a6a059a69a1534dceb9a8d34d355351a0e409a9009454246fa820a6da4a6a02a010]:=by decide +kernel
theorem a5:Q 80 [0xa1c068a1926e20d442069ae3371a6aa02069a31a69b73342aa1a8134d54d35c668951b94a69aa9a6ed43c49349889341aa8421a1b469a0d069a6fa01a69b73815352a6c37d344a9234d54d53d34dc951b0c0208a7b0c034e2873f7082ff82180ec218043f049bc0d7c31005f1c01d80847883fc2ef8c80cfc46346036d8dd32384b30d8ec70c0364e2706c9c02de4e2706c62524f0149249c4e0cfedb6c491860de576571aae0a8a15c6aaa863f005e0acb8d555c34a32a6ab80944fdc0019708962d4102c0ec056308176397b8950428541618f4102c4a80a85129a18712a3502cd5502d02d0a85017f0005dc94100b7a0580158c2b18410059b284250580d09558c4a6831c2059a81681615950a0b524114242ce203090dc24406120024162488111021289249240049553d0a0502be10aa2aa042eda4b0dc84a9002411288128884859d4502be0086a10d901910302aa4062060564037c524edc5018819b0270c28d8610200212a191a924804bd44a8e80020aba813f08553d502154db4087e490150080000b821400000800d840209b80836022524c00124805029e10aa7aa042a8a2a02db132e4901500849145090a3a8ac24372121b84880c24dc090589245644a2]:=by decide +kernel
theorem a6:Q 96 [0x9421312481a4c65131144c47214990124aae492474904ca4c10190955a5198a23094428486d28a07dc00234203be2060762060764f6252476280c40c9064a128884a00086c408881815894915494915483eea253d085894101492282414f42830c0202a40088a8ea151d62462ad44534567318ea2db42c49396a88a7886dd0b310cfe5914e3a0829e3b1372020c80a41ef4a079c21628a042a4900a075c2830c638c101520048ab8145090d884c26d48010d110222060564892927a93a6a503be10aa2aa042a4140a7a1418601015200221d745b68a2886fd45155545597d9554510d9ec068a28cabb45146546071c461cf08037f0c686239250c47888f101c711e20084bc68c41fe23826cc478a0e39209649b8a069a6858d049a6b8cdc69aa9269a0b3502cd25146920bd91344a69ae335634d54d3769144a121b509454356da4b9480b791593d924954815804000008c3000229e1806fc0180192a1cfdc229e0eac01081c258e23c057c311db000c1b7db631f2b85370c36d95c29b82a28c0d5551865550a9aaaa18f12e944b95540795d8d0201186be86286a87311256ff0c44780c40]:=by decide +kernel
theorem a7:Q 112 [0x924024bd4a2a0204d4a083c2154f54085530d9202a0108a08944094442436a281e7001a84364881815520310302b27b1491d92490251025104c51500210d881110302b27a94915892922b208944094442436a281df001a8436406440c0aa90188181593d8a48ec501881920c9025104c51500086c4088818158949154949150a02120054810944114d4b18814f420840f84616cd249229a4914c98203094a58c128844a514740026ce204440c0ec4a48ea4a48eacaa06e492019510420d242645720a02104ac6a4122083796cd249241b02419284a20900086c40888181589491549491593244931454010d901822064492524564c9124c515004360881881912922a129044a204a2142436a281f70008d0942f88181d88181d93d89491d8a031030904c84c0e384238b50c94d3249449c89211249243649389243fe4921b264c49289309674471209d21a12c6929a64939124224e24944993124a324d8944944c84c4908e12850c98c929126228988e4292486c92640493db2612c93207dc98c8]:=by decide +kernel
theorem a8:Q 128 [0x2866a112111a1034168d361a6e75e1a6897d646a05c409a6b8f1a0d115375cf6d9dc89a48c36576570a30c32b95540795355c30541c6aaae5402f2a0d941a0004011204208102811204141020581049a081025782020a4814084444ca440008040a0ea04481000040b0000004093c080821005020018600229e18095e00ae780a8040e03b43049a09dd8e0062001849fb0b85cae349186c2e172b8dc15146355ca805e144b95355c34a15db0365540173001a4a040a82540082040a820a9a12a15540682144a6aa154682d1a816810aaa904980930b20000150800000ae5550184aaa00202aaaca8c15ca842ca10092482093a92b0d53d085812aa080a894f421625195161804054800247004684c408c47e09c30c23c4048040280a9e8090493514f404108dc4602d5fa49208540549208050109002a4085029e84108bf08c2d5fa49245349229a48213153d0858124d41015047ea7a10b0211ba8ca8108bf0c0202a4009044a284a2142436801434250be20607620604dc80678949008f1406206275453d42c5096a2103ca17cf444e21f42c42178cdb0141cf0dfa1606bc34f434157083a07bc073820af9ec03bc8083202904020a29e8412a14054f40482551a0235249042a02a]:=by decide +kernel
theorem a9:Q 144 [0xd11c5a088df6606e34d15fa926241b0d9ee8c9a68a9e1a6e36872864a06e34d3457e6a031b2e34d40d05834d34d8ac342a69a6a3502cd355340adcd4055e49b8a351069a2a7371a6aa1034134d40d361a682cd344a6e529a69b7335028d409a8134d54d34dc9d514754050ae84e28ea98c7540524e28ee301c453ee8a3c4eea63557900cf019ec0626c109cf5d8ec09300502ac514a841002a4c060541041049a74d75501a49aa03053408950215409a69a8d480be9251151d48c050ae84e266246631d5014538a2763b8c07114bba28711a98c9ec0603019e821380bb1d985c2e7714f1c461b0b1b01e8de7746c6230c29fc636e80f46c14f14c03a378baee8d829ef426f5cc08e3631030a5f6170b9dc89a48c3615509e172b85370c6aaa84f2a0179500e54d555ca805e544b9506ca0d01d29ba5304504575b71b04a608a08a28f765cf1b2994d375f707d01bae820804004440014112840000100814191c9420250150a88088158a8401408a28715d45529822822aa27f15514115591aa0b565541f65eeaaa083abefb0aeeb91d8d2461b0aa80f0b95c30c32a01795355c3015506ca0d0046808ca7108fd42382313b8404653584704623137a48468a71022311899d08c4a188c4de49a488dd24d0588e36692688cd34d719a682cd94d34d35c66ca69a0b36571cafcd34534d34df4d04d34166b8c172bf355719b29a23133926926b8c911822314d24d119a69a69a0b8f534534d34d719b29a682cd55c60334d55534d35535c6e395f9a6b8cd54d34166b8c1019a09ae33653426c0110025015028942000128040b2c8e4a15400aa880b1150ac5402802bd]:=by decide +kernel
theorem a10:Q 160 [0x206d4f53303680285f40613334f540da00a29853dc23401c2dff459e1405d11373d8018e8213910512114084051a6c924f545103103103208a89000061800400114f0c05ce20202b9e02a010380ec2015cf049a013b84b1f1c008c0000000c0020008a780808081c15402010081c154027403401b0040211089a4a2984103554750aa551d402bd0aa542a6a2885522155e8554a15411a0b46a415552c2dfd85c2e5706cd2461b0aa80f0b95c29b82a28c6aaa80f2a0178512e54d555ca8974a25caec0d540173001a4a042282015082040a820a9aa841020d042a8df51a8169512aa90112040a82040a1109205159815040814116bc742b9849a09d15578e8754053b3d40a05028100802241020508841028acc0a8200c742042a82742062aa02a2050205152008008892205402210488410205064715095082544b0280a567a9014540a0514517515982c82c8289ed544f6afaacaaa28b21b59a28b28823391b2c8a2cf15d0daa53045045579155141198cc115591aa0b96556594156460822e6003494084504a80a84102a9ec0a820a9aa8410a253550aa34168d71a05a544aaa55049809302ac80000155018152a00000552aac8c0a010a85654ae5460ae542942014118b1d0a18a1c4856fa50d4119a850d2912157c]:=by decide +kernel
theorem a11:Q 176 [0xc7c002802e08000008802800001003100015260302e542088058011028176400a004e8140205186028ed208a60000b0010000104288020404080a8c1040001d000000020400a30592000000102040a82040092040a820402822988da08555e3a1d513b10281028a902002000005e80062f02005c10c80400030185c314c0db1c30fda3600b914c6028816c05db09b01400900050000a500002802a4a816301502442aa95940601412754d14410511511410412b955406860ae562aaa102aa89288068dec2c6c0785d847846f28c6c2e8def708c4623653187baaae2365313f7c28c2379462cfbc611d55f28c50bc57dc46f0b1b01e174b84783601794635b85d1bd84623053ca3183b9463d298183e1461ee14611e00ef036976d28c2ec6e1b4b40c700160320020481838030400008140c14b6300020541000512854d032a01caca2f712a12a068701a28649b88351081a692cd34d35501034d18d34db99a1550d409a6aa69a25f344a8d354a69aa9a6ec27ee0017f8581716a081607602b1840bb1e05c4a8205854162f74102c4a80aa5129a2ef12a3502cd5502d02d0aa55ea8a7aa7aa0285f4071411cf546437014538a7a2311a29c04462e7f45ae2c753d76403bcb9c80c4d8213]:=by decide +kernel
theorem a12:Q 192 [0xc3c7d897837b5a3bfc30da59657fa5d802f0c34a6cae395fe9402f4a2554694656512e941a25340a18ede864a06d4cd34d1d79a8db1834d3474f8d35034168d34dd29a6894d34d46a059a6aa69b42f1cf926923971c793439fb8e1e3669268dfea669a68ddcd341636f97b9b29a69a68d9cd94d34166ca35f95f9a682cd376669a0c734166aa682cd1ab82e57e6aae3365368600d3e8649b8834160d34d259a69a6aa0234d58d34d0c3a069a2534d529a6ec8208153d08043474020230867e866e90402050cfe03412c906a21034d719a68081a68371a6b8cd0aa86a04d34d719a2546a34d371b80cdc0032f089603682002b1840bb1cbdc4a8200b4102c4a80aaa141ae312a3502cd40b40b42aa85400000a0003b015005005d90000005005400003600400c40000028000a00bb2000000a00ab00006c0080188000008000002f60081005081005182192010000498028c9c0605c1004b000140bb20036280bd028040a30c30f02a4d2081ee00002f400064f004e802840803b00018219201000000801000200049c010202040142180400000040000017a00031f8020401420401460864804000922904094a221031288840a094020422400c7d00010004a80004400bd00018fc010200a10200a30432402000]:=by decide +kernel
theorem a13:Q 208 [0x24fc11e23fe40d468023197ed9800b001a0225e01b40205e08813f7049f089790c0768229e18123c60311df0c4000125c018200094123c0d28528200942a8000554d03042540b24391fd0348ee69a8df41a69a103416b1a6ac8d40b3502cd35c78d069a6ecc0233844b11b41111c0ec05747a17a29dd1c962dee82145bde7ee46f4114c0f1d0150a367431cf825aa1ae687b345345342a148ce012c4643fc485e88bf74702320b92c47b11ff8f5d0118efd6d98e5c76e38f11f388d3f662353f711895115cd227e42e22c1e2311ec002c00102e00da0102e0440030c8229e182230189c09000410a826c4509614ba38410f3d04102c2143082a1a49003b48005800d0102e00d840b811030432083786088c0627120902360008822380087e126c5a800884e158c20850a82c86e82080a85129a37f08d429aaa42db50a8505c0c09fb802860225a00616842a08a78603f7180d53c310004885ea5d1d425a29c5084e9266a8a7a8171032540b346ee6b8e1a6f26ab3db1cbdd02e292a541641f9ecf64b254882ea12d14e5d1d452c6858a7a8171440c0502cd1d7a05cb1a86cb19bb39639ec88160b0c7cb1c07103f23adef91db1c30d95ca9aae542a28172b95ca8572a1505aef2a25ca8c30ca9b81a002038007fe112c5a820581fb8068fbc205d8e5ee8208162540552894d1b38951a8166aa816816a5528f9c7be8ab68f5d11e7db2a2aaaaf2a82d77357955555965955818e9d5955955]:=by decide +kernel
theorem a14:Q 224 [0x4423c90351a008c32f84726ccd341a0d24d26872878811e364743111e1893bcd40db239a8df41a69a103416b1a69a682cd34d3430eb23502cd40b34d71e341a69b2c7809be2862326be22a6e8d0bd50bc4753725d0bf50be864e70101192fc6a17d0e8773118754a1a071a1cb1c474313788c12d50f2e71a1f6c4623d8026a6e23c496f26269a2334dd888c47b126f825926e26a069a4b371a6aa81a68c69a6dccd34d3553502cd12a34d227e429a81669bb000b0003410102e00da0102e0440030c8229e182230189c0900026bc068c48351081b8d35501018d34d257853204d35534237214d355249d8d54915373554dc9371341a8d35634d36a2e6928a24dc89a6ab0d34d719b8d35534d719a6b8e1b8d94d35534dd8946aa9b93537372511a6a069a6d45cd489b11509362269b5cf34d15f9a81714344b19a6f6cd34d35534133e03450c936a70d441a0d35c602069a31a69b73342aa1a8134d54d35c668951b94a69aa9a6ed8931c9349c5d245355251a1938934d35554f668a6aa6aa6ab2e34d54d54d54d571b8d94d9639aae94d574a6aba5355c692fc9649281b8d35c66a355031a69ae3068a69ae3c6ca69b0dd8d546365c6c342340a68341b4325b9269223119a69b51734d34d35c669a69a69a69a6b8d1a69a69a6aa69ae334d719a69a69aa9a69ae334dd42fb9926926dcc9a18364714d24d257d4cd34d34d06a2fa9a29a69a6dccd94d34166ab73019a69a6d55cd54d71dce57e69a0c734166aa682cdb078203355719b29a820a7ee8453d0800894e8040121c2c924534866e0042a53f7]:=by decide +kernel
theorem a15:Q 240 [0x2502410302002293840226ba2238c90002142052b4782938030400008140c10200008150000aa8030072b290dc212a05208205053d08008a3e804008c2a1a9fb8c92453481002052963c5146608a28908d4a9bcba3aedc927b22322451f89406496382938030400008140c14a0800102a00015500600e5650c784254080004000280281281b000000e18270104000010050062081e00000140c00000040140590000070540188b7b809296309040a0ad53d08208a3e804008c2267a2038c925657481002052b478051f006010000200a05a00005000c00a981fb80050004000281804000080281b200000e1827006207ce0094616ab1802d00814a1e5070364080002304e800051d803007131c92e3df085d3d02958c04102a280840040b08054343cf48240148100a2e00c1000028784000401801882478005140605ca8152a05008140205028a507195080040042c8004100600048200000014029803604ff0232984021800097e078e050d08c9ee4ef0b08c2184633fd43]:=by decide +kernel
theorem a16:Q 256 [0xdb4c30bb68de9b1c56fda3780a3602ed8c6f0c800320eed345104144723114104114dd2b3e8da4c06860ee763aea103a3b1021e20092ab68a2092122c05492402493db233426082655501c182391c8c184115251460c11541328240db4c8c26082655501cc8c182391251460c115441845413282404ea9a288208a71151545b7105955646860ae562aaa102aa8928802754d14410511511410412b955646860ae54400aa24b2957c4000000005005025036000001c1501009a610081005c00a178b7b80054230a85e308caaf42f11a5457000005036000001c290e022ab84d308040e1827c00a178b7b8005482081414f50402404ee150d4fdd013d24a7ee9029240a52c705270014fc2258410205297e01c02a7951d34c14102290e8204ff02a4c58e1041d024f7273929c8de92b9a0468e0382329f88c9bf90a1a29b8023928743a19291b89a69ae3350c69aa834dc69a69a69a6b8cd469a44fc69aa9a6b8d1a0e409a6cfdca6f0025926e20d441a692cdc69aa8069a31b0d34166a059a1546c07204d0a9a6b8cdc69aa9a6ec820a7a100114bd008011854353f719248a69020040a52c7]:=by decide +kernel
theorem a17:Q 272 [0x126005900000a84a8400015ca84a8002aa8c32a14a12a00ec763b9f78eca6a329c6c51d8edb6db29a8db6538d8a3b29cfbc7628eca656f2b393fc61e930aba490012f528a8012859708553d4a7a10aa6d0dc92410482028028156000000a280c0a80040000a8b1e05028203028141370d28170a10400a07600a05592a00000a3b01815000000769dcaa1daa03028044a0102835d183b92080028028156400200028a0302a000000ba5caa540a01028040a30c05c10402490012f528a801280b708553d4a7a10aa6da4a6e49215202a012080a00a05580000028a0302a00100002a08f8140a080c0a0504dc32b2957c0b8502a02a0050930126115900000aab230aa5400000a8058542b28c15ca842ca57f0804920025ea5150025022e10aa15dc2154db294dc9202a01040500502ac0000014501815000800015161c0a0504dc32a295fc0b8502a00500802040540815001040540815005040540b0aa0428819635102902819040a20108a2110809a69b148a593d5149ec40c80b7524801004080a8102a002082040a802802d05502c2a810a15dd4b022ea20520502924025634a2a1280b708553d502154db497241202a08004010202a040a80102042040a8202a05855051033d510290281]:=by decide +kernel
theorem a18:Q 288 [0x5b7001a4a963840815000b06840b71a05c60302a06aa109416a50a82e4681a153650aa3416a54a540818e28102a08b5e0058a06a2fa8afba085cf17422988ddcc068214555f1745cd50c2feb1963a29a040ee3685400180012280183a0634d081c154160e3981a06c090a834235500544929527124218824104a04925304a249249049380540069215cc0142540002010200180a32c480b79206c016bc006e287605400412a10415355082a82129a11a0b46aa9095542a48d2622819517514551a8a8aa5553dc4ac52540b3514ac50db1c35c73d8aa05ab2205ab46f8ac05a7001a4a040a82540541a102aea0540d542542aac8d042894d542a8d05a35540b4085554aa059f006c80001028182941000205c000151285401959403959431e1095020a60011845308102a00a60462341b0502236820236539f7a02308112c7543495cd02251806d7a003eacc0a05a06c8100111b0101e94c0118008518c90ba7a05225465440c65031451440cf52b1551426324aae132231988a0418cc88c6402008100050081408102c8040040a82000a250ac020062a10201408001312210402aa9ec244209108928a21048aa82241689484aaa4bd53451048852552595b71094361656591a1282d0d25550920928007600d800001d85420150000ae540015140546058ce3484aa800b]:=by decide +kernel
theorem a19:Q 304 [0x30c002004530ae780a8040e15570860e84eec70023000ca3d85c2ec2311825e1b0bc80f555f7b8462301b14612c7c289fbe1447efa315bfd2b38c23c035e1a7000032180040453c30540868573c05402070540c31b8d00d000000d800404ae015cf0150081010c150a5068006c00040c560002161828c22d784020701d8406031d80000c3000808a78605bf0ae780a8040e03b0860e84eec70188000030c15cf0150081c076114f0c0b8e10c11091d8e031000490414a8b840a88a894442963a882450888c420234802dfa000201212b80c110010114f0c0b7e1169f0150081c14610c1d09dd8e031000d8b7f86146156571a4e036c881b0c2850000018a29ec2aa03c2e57638a201786470aa301e51ed8e205c302dbe14167f0b8fae8de8db0c433e0000b030001002085c14b1c040e02a010184a0d00003002e60229e082c07610c236b6386206c00830150488173010200069a10382a82c2aae06028cb0c40d80b9800d250205412a004102aea15410555a379aa84a855501a085129aa8551a0b46aa816810aaa85491a4ca8ba88a0628aa351512b154aaa7b8a0a81711a8a561b6386b8e22aeb119102d59ec5502d58ac]:=by decide +kernel
theorem a20:Q 320 [0x5018a3b441441141155019ed514114115554a73ef545565565541045018be80c5f45045045965f6504062822fb282c505cbeca087bc104020081000500814081020800102a0000a8942a008018a840140af5195fa9858aa1620828a2a85882a2840d542182a9500a140295924005018ae8ae8a080c504574574504062822bb282c505cbeba0ba08201004080028040a0408104020020541001512856010031508100a0717dd12f7ed85cae14dc30db6570a6e0a8a30c30ca804d544b8512e17606818bee054e8140205488152201008140a0ac800400300024114c044bde0a20ea0bac144bce8ba08a0828a368b6a2ca20a2b30410e802040817d01af4200448102a67d4047efa814d09e891023df65ce8100977cbae900104100106d04102ef8002006902060742060764f628207409fb80080080e8092001028040a0248004101814020504baf80028140a0103b504fdc7a019ea041018f40281070dea7eea28a200a298954514401428554b90341625ca8cac8058ac067a1592c555db6036c3bd95185d95595c69b80c30a30bb0d806f0c0000628a7801860ae780a8040e03b08a78605cf1822123b1c062001b01861761dadeec71c06185d8b9fb011e01bc3000018a29e]:=by decide +kernel
theorem a21:Q 336 [0x643000229e182a30191a102f0150081c2537034000c5e01a4b11985f106820d35c66e34d54034db99a0540d409a6aa8d371a69a6e34d37600019600229e03094046840bc05416128c00d86cae185185da5c6e1b0180c28d90a30142030589000008c23682307e000453c303138c06462f08a780a8040e155711e188000102040a080d04c81404902cea0541014130fa08a607682042047aa2062050205152040a280c0b8c4e055e8140a0987c0a05175080a80140a0505640020803003b0120840e048324812882508a2a01a21b22110302b14922b12510322a01002482640a02642099081028203342082044aa40819ea0420502080c0a28060f002c02182a0612a30ba08040e182706ec0030788014c80124c8150405075410410ad7c0a58d4480a2a053adb15d17505662822eaec6dd29820314115d5194c5293a4fd741741045018be8be8a080c5045f637e94c10180c117d2df94c59f7947c63fefa087dc1070b1b01e17231b01ec746c06f0c5e7c5dca3053c28303e17231bc71053c30c306c6d86200140a0ea9108020100500e2ff8153a05008156400200a08c000904530118d80d174068a21bf51455565965551565cf2ace559a2ac8c36aa2882d5]:=by decide +kernel
theorem a22:Q 352 [0x120109252109951280ca20605620429226e452208205053d01001199d00800230a86a7ee324914d20400810a58e000461800114f0c0cbe301950bc229e02a01038521c478620000408102820341001240b3a8153210141327a08a60cde82042047aa2062050205152070b85d1bd837847846f0d876280f46c47ee2e78f4a78bc28333e1706c77846231e8a30c328c36db1847808fc00281414c208a6114c200a6280c14d7a232e7a07d59815020542345374207d4108c462365570924237480a05028410028028028a0302e32f8140205028264f02ac800410282060076024108bc0c2c6c0785d1bdb08f08de1847eeaab88d94f1627ef85c1b8d88c462365318619461b6d8c23c285e02754514f50b3d5140d88d14fd8c86e22a08e02238d88d14ca9ea7b2480cf6030caf20140a0a61045308a6105e88eaae8a7eacd0205423453f514fd4108c462365470924217480a0502841002803521c0abd028141327ac8004102823003b0120804ea890a0cf545047114e7a858c86e28238088e362345329fa9ec92033d80c04c8e63f9208928812885090da4a286470046a86250be488181d88181d93d8a491d93d50188191d0124102054081404ca40540b2b302a040a098fcc6e1045302a045bdd493f71ea067a8104063d40a041c3798dc255e724d119a81a6b8cd34d35c601a69a69a69a6a34d2279a6b8cd129a8134db079a6b8cd34d35c6a7eea28a280a29c4538a2ad450155acd0b158cd50d35c66cb1536492cf6033d8acb1cf7d]:=by decide +kernel
theorem a23:Q 368 [0x1289da1312422263390a4c65131940955924c84932bd248264812d310945126834d4a206456496492456400802040b280a80082059d40a99084352a2541092c564910281481926c9120905a24d080922b2492b912524d9224120b449a11a202248ac924ae44a490925226132b448190902b0492b91252084928121b10955a24019440c0ac4085249645229200a121b53250d9249048a20641092502436212ab4480328818158810a489b922916da59a26c02e446d8edadbd3614416c19264db864510d3c32219c0904b269a0d05c24943125124e24944918980984924935c74ea3147545120dab1445452d46a86ab943658ac89b9019203b680e89b00b82446dd6cd84106518c3228869e19108e18121b341a0b2608c208925124224927124ed9180e89b00b8244437ad80ec28820819c88075a01c8869e00e00e18120490925284c26d44c19092489b912]:=by decide +kernel
theorem a24:Q 384 [0x4009208165320501321040b3a815320d082540a829256258102084c4a81001abc0012c0042e410b8235b842e02a086c00357880140b29900249900a640a82080a821040a58d0292001004612c0004042e5828de02846a7080430d8000d4e003446a58e9b4e81500104e309c610355084a802d0342a684682d0a9249481208110110200040234fa347a02a40548148d3f01a2878e248343610c6ca69a0218d18d94d0a9a69a5c298d94d0a9a11a6e54d068f001a1c2e5d4e8b500119fc216c73570aab184104289504053650a9a67708d40b160695480040012000085084010200a10206092000040102640040a00082640040a02000142a01100942a22a814084014080400444816532054006c20816466054c8427a14a2540b084944b0280a0502913040642494a58c121b0a136a25200642206076204489b91291d891aead8d4928b46545b484c2505010949584ac6a290451113121249229120924d364342d1128164928929a64e265249c4ca49321391261289da1312422263390a4c65131940905924c84932bc4c]:=by decide +kernel
theorem a25:Q 400 [0x1c1c0002c5603b40248612e21219603638e3801d80124508088021126102a1bfd44a22940120108c241248a82021293974222103144a20114c641049246ff49638a939781031488205a09008d11840149225904a89449488437bc3779b1e204440c88c91492224a2591144a7aa213770dbf2288440c8cc92444dee4a11adde40d0293ea008d7fb246ef491b9d286df810b1410111040b002001b5d1b3d015202a4908088022508c840a88a51140288050241250404225288a111085511402802082491aaa80d05c36484a484449319c852632a12486c12d3c4c84922dd0904928d551a0d05c2524046898ca262390b0924692024139124926482124a40969884daa128c00642206056204492c8948ac4488c980933d25c71125c73d2613ec2446239e88e1b1e121b65664921b6492490d921b0d92486c924926d24924d8e2001406bfda482124a48121b109951280191a24881815424964524754062]:=by decide +kernel
theorem a26:Q 416 [0x11223484241c7c124ec727db6181da3671fc36406372aa01b1d01d49fc013401b1aff626128c262ac984b30e2e4c355849a49a4b26d33c93494512492495592c92ab26d0d92492c92ab94f6912a2ad466d8a22818a7aa28a02816486d4509809270f8cc8cb3240632055bc00060800ca0ea0020a80020248ea820002a00204e5c00022003820000820a8000522020040060754100000040200ab238b800222e440291008040a0100a02a9cb8008031030c1040251438b844a5114222114e28928044020924910814b151287175104a229281204205291046a49205a404e5c000408210012a03018200000004c4100ca21104e28a08208228328a08a2514512d36466890da4934f6c2ca1380e89b2699f048886f0b01d85104109b5919e4403ad00e44965a780386191048069249aa824134934924da67926921226131944a05404a049243694249849309249387924a48a5076004a505c206208251058247070904a82e92d94442062094440412a1008409635209005204249251591031540c952051c5447078818a225147544a28aca228a8ca923324]:=by decide +kernel
theorem a27:Q 432 [0x4a48caad768180aaf540c481649aafc4da3bbc051d9e288969922928936924c26331166031980c659d603194567225146556bb40c55a8a2649aafc654c1e28a28c921b24924984c6632c80e03116632cc8cc06332557d211d57f2cb03693e293e10801b8dd800777001dbc0040810400042004a20a000010258000800000767000200206210400042184a20202040000380a024303400051594d82eb041041d40769d7c13ab822822b4ed69da0dacb3a82c9cfc10528a2ad40556eb40c51324d57e280a983c51124c6490d924c26466031980c659d632cc9b1d7f0c08c0edb46f557f0c30206372b49f006009a05d0e8f8ddb1b95c71cdf600eae003a78008023082000210c2510500000e129d1c243034000004139f802040b29902a0020816466054c8421cdd0a2541092c5649102814810002c2b1c4136826c321b072f1bb880ad319a02a04b4c228224a21944a045a934d34d001509508208221118c41141320908a08a0c86c0605449442250b520da0da04d351b6304edda11a25944e2460d924c591249203789849248072f0000404460800860a800000e880b80230740370006ef1dda02334034d480340086c0049883208040e08a181c9c2049b1c0011]:=by decide +kernel
theorem a28:Q 448 [0x914b420482a248205464208451209248db1a98d9603417242507e904fa03ffcc48b0904b4f025a78924139104827220924fee4a36c6b1b2c06ab0925207f418c84924c671229311c4db0924368904b4f0251c4c04e04827220924364c46d8d636586928374817c2384c67122c2462492492490d827238924124a355468341709417a4046898c930924692004e44924941fc2520df20bc08f034288012280637107ef3504e81f40be584781a901e80780dc71b8e069ffe4c408e0360904400069b21fde121b04a84a0486c1309951fbc0c8440c881915924b129158a4566d85966af01d1360170476221bc7e780ec7d707b711d1003ad0d3c2d698c322093cb8b46985966af01d002e0825bad80ec7cf07af11d16cc1bc1b259d6807221b6de44361a7834f0c88c8824f1e2d0ca36c68d0682e127df47c7023909246249241209c892493b1f9f6593735a303b1f7f0c728c018dcaec7a7c524f094d9b0a20c63b8038c740c6e38f0fb2bb63ebedb6d8f9f8f8f863947b0c6e57614f7f863743cfe38dc6e571c77fd95c7b790f5e04701b04511e9cf3e0d3643cbc24f1e2124a40969884ca893c383bfe4a2064564964924564]:=by decide +kernel
theorem a29:Q 464 [0x14820212dd9b7d443380a2880453081759041229a480a2d7bc0a0502e4438151b7c0a0102809360020002854581a000028144a87f030172a101502c0a05490ee9243788d4433a8a055c792208168208108203d00f2b3424902c249205a001010db000139689b010380a86ec614170a0991000008420009c008820701541ea188d060000282e000364060a3180c1500618615003658d0000a892d86825108949484a17c4066b6010110004a13c9c223bb85224a496c04a20998470944407426051d500014476f114ae44949256924804954a4a22510ae10aa2aa042eda4b0dc84a9002442fc24470944404984c254ae3824504c510ae00881aa4064408120300327b148a492570042780002620904d8090425001010084824900004a00040586c00180808410430a0be048005a00210800c00102c23610385a8218211e02400023108e41bbc09276a0bedb64238c2edbbc31ca3185186372a80c71b90a3014dcaa01f0c6e38dd95c03a0245203b56801b763a8ea13a884014eb3a8c47693080ed0423a24428492]:=by decide +kernel
theorem a30:Q 480 [0x34c1b80e84a27e0b41623b8580ec288208e928b3ae145a08cf0a1a648c19045a4939116edb0b284e03a26c02e08ec44378580ec28823a2136b233c2807221a783208c3220916846d8d03650682e129202344c651311c85849234901209c892493240a204b4c425184daa0021a2204440c0ac912524f76c8971b61893b2076b714931907e7e7036da82e0918e4463911863b644b8d06190bb6292705b80bb5bb20bc0c728d6db211c1231c88c72204d111e1411a41ba0bc6ec124938e5937b225f6ca8c2ec88fc32182c2534618dcaed85048c72380b8e440c6e37600502817600800222ac2cb5c00076280424726e82f5ef00844020762ea0103b15b60e5e061820804a08084900a60e1493766df884042983c0818106f0010494d6e185cb0c49db505c4077730a0bc13696b8d891aabe75f030080a32c4a1bb5bb137684755f58658ed417db4c88c0ed1b185dde186142031b9501018da4f813004d8a8036029b95c6edbbc4462311eec411a06ca4fd27c527cd00d34d521a050280937802001d8445c2d05ebde121dc014100616d00213c01d808273eb818238384051b2c9b036c847c10de86db02711903e7cf19018e51ecb0]:=by decide +kernel
theorem a31:Q 496 [0x9858edbaa0d340105053456d41a68249a753790410ec289b823a202204d8d012d31019ad80404404a2140940021102148929314ec751d5405151032d5318aa2a249cb5205dc54c4779451d922b13724911aaa86c0682e484a4822bd131944c472161248d2404827224924a2be427102380d80440400d3641092520486c4265448032110302b102249644a45629224539b0d25570d251101349461269a8d349249469a6894d34d34d44f9a4a453929244a404692aa08084900a32a2c00412469a6e36584a58464c04988928124484e261389249c5031d47550145440c76d98c45449396a40bb8a988ef288171d91d8ac4dc924b1c50965450924984daa08235249249249912f85db64d8246446365b1cd5f2a01caed28059a32b959402f0941630ca8344a111ea011c3658cd362b8d961a6834178d346249241a0dca9a69b244238692ab869288809a4a30934d4692492b1a81669a68971a483513e68040200289401685a81b2aad760140b47500a642aac66a00b40b650344a8d42540b05a05a]:=by decide +kernel
theorem a32:Q 512 [0x94e5d258e2a4e5d08884ec4a08084102d0480011a6a4902c241d4014a20804104084024123bd2dd92804da40808e749235d248c11c1bbdda889911bf09011de000111bb017a00a80400c25000140c00c3d00d1924c014046781b239f6db46f2c88c0a37f0cb2206372a10c0a18d9b0a36374ffe93e86281c01c50231bb06ca6cfacf4c1641d5104371bf41f4146ba6c361b0d86d1b5965965964046b880008000000618233c2082001481011000a16000ec0042140000028080002c0004400000040204045000608c7080088008800000020402040b4003045fc0900110118e000117e00b82000028c860a808618500002e0a800d0004a72e92d9444206209008255008409635209005205248020501600800222e440aa72e01008140201c8801d008005006498a304100941010894a4e5d088842c51440229c432410492539749638a939742221031401040b08040a00234d4902c24014014b645b880e1851008e89b0c28c31986140346c85030416]:=by decide +kernel
theorem a33:Q 528 [0x48404404129445088842a88a01401041240000800008508510040808101518208009296801128205465001400248201252d44a8102a328281242a4804a488ab0350140c48146288180a16288945128a46130991191180c6603119128a22ac0d451448c5103145144512a13099114759198ca324060320040202401000445888053205400008200023a2041009410144a5195021428104920050005b00050011050002008020404930020800280100010050204008200810124c0416000045d40a0502ac01000445c2a3a8154e5c0201028040385440aa72e1d00814020500614648201245250404244a2949cba11108a7144a25108084538a218a0924929cba4b1c549cba1110818a08084102d040205000234d09205848028029013970001004080ea0100009420000304100a800802c0c545d0646082083a80d1858b397741141151441b4662a2ca22a20829551455405591a0628912515272ea228a71444a88928c259c4c9058cc663319464]:=by decide +kernel
theorem a34:Q 544 [0xd92efb6d910f86152df86593630c6e5564d85b14064b3e02e367ec096982544a049402257e251d051440c91104b4c13140a7aa0112af126f221103232248a488a57c94234957cb1b8253d4c11b8d4928e9249fa5126e10b145144d888205a002430497a34240548161248001329040540814048020a08208204249c1487a0a2062291289662514891f88ff5244a440cd924fa6446091f180c28406340416c6a45c0980a6c5401b014dcae376028a90f0051920e123fc00401410126c00400050aa000028a0512a3dc0c05ca840540b02814004004080000000081008118201280404044a511422210aa2280500410491b212ac84a22024c9918949928a412489b3642559094440499323129928a440c82411361500cb5581805220140b3a80404900502ca092085a840a20810520080408126c01410206c029d67500804028000004100011d02a482008040480200088b1100a44020507500a00004100011d102080]:=by decide +kernel
theorem a35:Q 560 [0x583abfd5ee808eeae8d06a4bcd43006a3dd5de0502e5738152b1c0a0102809378020003b160680000a0503b50f8180badde10151a3c0a051454de77ecae0a9bed1e08a2c2c069b14151b82284c11542e9870682e0a5dc14d826ef041d95cfb618555fe1b2c9b0363948e82d8a83f0171006395bf8e571a1f6db2a7f64dab5f3bf8a614ff86194afb6f70a144e33a3281d3ff8600e1d8ab7e298072b3e375c7c3b8d8c0dce024ac7492afd042c5208084128fc04ab70827dc056ef40541240b4928a97514eea02aaf537a29c51293e28a028a6aa7d63c40c5bb4f7a956f51b9bb896f92031d80cf63bec8936bdca9f49b89bb73be937152e936036937944104089502d3cf8609bca80504137154daa3c409b867f12894054380281657006c8000200002e0a84060a81b1a0000100853f80629dc0281654de014c8040490401408153be90210408b77c081963410281054ce814080a5f00502d1e00c10000c00005c15400c15030340000a2d7bc0a05ca5702a52781402050126c0040080000a0512a73c0c05ca840540b02814776a785ab6a91d151fda2a2aaaaf2a8bcaa2aaaaa2ca2ab034e3aa2aa2aa028dc00a2f0050014d44e10400142430946140000b84a02c0205e4df83400143fc350b88c4623507a81d3fe234fbeed3de231bbab78458a2311a79d3be13ae08a19a9cf4e3e4df809b7151a680807e4d4b3dbbc50cd36b99dc26bd24e86054d384cf9a6a65d31e0261c00025fc0170400005190c15010c0002e0a800d000]:=by decide +kernel
theorem a36:Q 576 [0x6d85a4384f595f26f595c2d1f8636463785c2e4de142cdc6746ddce5f2201d68072211df918e01d41700e3938c0dee06cacda90fb61b6db68b27c30191da37b46c618e518c30c1649ecb67db61815afe1b2031b954063693f80388031cadfc72b8ddb764a5afac850d6af49f014014fff1aaa8eaa8aa8e2a8eb47dbb4a2023ddcc1d6ef773974223906e1309dda13dca373770e3e311b111edb2a30bb521f6d1b5937547c36192c6db1f0d80a6e46618dca8c36129b95c6ec02d3c0140b2b803640000604000002e0a84060a81b1a000000a80081307001aa380968e10000435b1d04084020700da482010384ffc1a0059f81b505f6991181da3630bbbc30c28400080c6d27c098026c5401b014dcae376c6e689a4e2e9229aa928d0c9c49a69aaaa7b345355355dc9b8d355355355355c6e3653658e6ab85355d29aae14d571ab37597e11c023181b8618d00d58b840dddac9c462311eec6b638370a19a0634d371d963f49fe1ce5c462311d27c4739711d27f77397118dda2293e088c476c716c70450cda4fcb1f2c5c0a4f8269a00d49f1500e69b49f9ff8a19b49f34b8a7fa068601e1804d36e1eb0f0034c2652081028141012008282c1c2082081894751240a041487801a610c00815fe820b08d840e11b0024fc0090724944b222894f5457ba12288440c975792488ff]:=by decide +kernel
theorem a37:Q 592 [0x410081001402000006165708000c8486e693551c953b924c04c6492568c924aac138944b4c92722949132816629228a32968eca9be22546494613146534e32cc9198cb3a800469840b2820402024800414904102167e0a99d032040c6504086400400044804080080800250060a5f090001000402040050400000c2d1e100010004ca410205028202401050410408a0b835ef41040c45449028107544b289644494f54426ee293e451088191992488a4020811011010800816100a86947e904802902102140804802104928144b374a37492408408882097a044824084084140965e945e92492040040086c000205bf841041008140257c009270010840040000505846c20708da086088750120046211addd042011a47d6fe235bba023a4fa34043f9a94f350c01a9175b7ed322303b2d9c6177786185cb0c72a02036349f02600e31d006c05c74fff1a7f6]:=by decide +kernel
theorem a38:Q 608 [0x400284000400425cf84100014f64004020140000ba7002e7c000a78e282010c25000c25000017381a68000542a150a2543a80f5102ba330972e3b08204a2884102422509f89492497becd144105a55255100da0b2b284d094168692aa849049400172e00053031c504004309400b9c06069a0000208040e165740043408018595c0800740010481001412402012e1ab47a481492040086c00810c16ceb20b0a0b840e0b8fc01200476a0bedb6db7790656770431b9518dc6858e56fe372c6e8ae40ecb8fdb4c88c0e1855c3e186140c6e54018d9b0a00c6038038c54602e38dd894896444a252caea21377158f2288440c8cc9244508c2d7c21bb8b8704929595d24235144a3294082058416ae956e8d4924920642682e4cd26aa392aaf2498492b464925564938924969924e461309a0ba5245bb8aa79249233249110010000820102046c00800250060b4fc10001]:=by decide +kernel
theorem a39:Q 624 [0x248a1076202149cba1110818a251008a6320824800300010146c217052c7010380a80406128340094e5d410101042c512812e5c0428010410094e5d4101092c718114c44421dc41208040800224241b08200a4a72ea450216289408a6b2485090094e5d258e2a4e5d088840c5008084102d040205000234d09205848028029258e2a4e5d088840c50404040b4100814000b1118491a9c240140149298ca67a80d33f557678906fdc51512e9c770142ce5c671458a171450ee6ed0efb180c90dff018cc062322539749638c0818a4414b1d04baf4805888d204240b401492514a67a94cf5145397c515114e72f3078a72f145311de2a6ed0cfb1911f7580c89bf6480c064931c6134cf909a67c44a2203a452210189210d36491c6a03248e3422062664931c6134cf88944406134cf9a441080c89210d36491c68440c4cc91c72253974b1c549cba1110818a080841008140008d34248161200a00a4258e1b00d254b1c2040a800684e30817180c0a81aa842505a142a0b09a06854d942a8d05a15215024a2591144a7aa2437726ee1b7e4510881819924001000a005b00050010974e10406140000412080]:=by decide +kernel
theorem a40:Q 640 [0x4a080841248040925465088842c58084a4120ca48a490a2a2ea20823304101ea3b7414984c104105146ade28a8b2331414410400204c840b23300a008090282040a842555bc2642284644640aa2050281040ab78000240556f013283a122004254800801244da82002501500153970080402010080b004001d170015000006146082000bb38008180000008020410402c1d0124540202025272e844420628944025df8c820920177e0004018e2820004309400425d7a180a20181a680042699f1128a88c25184cd213128bb78b18a412489b4945176e1248a9397511112252c524924a72e01008040201016008003a2e1550150000061460820149cba1110818a2820212880453190412509a67c44a2a230946133484c4a7b163148819048226e533d228147500a640299008051495401410490401420510408290045018040d926c01410138c0205040601008070be801b00000018500b4904011750280b0040011154e5c0201008040385440440000185182080]:=by decide +kernel
theorem a41:Q 656 [0xdb0b284e03a26c02e0663b110de1603b08282f1d1323ad259c2807221a783391185b91048b4328a4d13dba88213657608203d57beea2934d82c828a356f46d45919a2ca2cb38e2bdfc7118a4f1c5628ac5dc715ebe38a1b137171806a54dc4d58e2adfc0d8a88d038d371364ab7c26130984a8ea25951d24944b222963c708a49244da9248ec91d88146aa8d0682e444a4047bb449311311c8584923424980981927224924c4a2ad45156a32ab5da062657aea28a328a714249519251254654652324663319640293d402024d629d03b4006ca78a2014880502054080505dfa742b2b8411c42457ac52492c5548c4523156818ca4625dbc4544eca0ba895c54c6229e632492475d91029198c512b145114ac9503194a9aaa34dc6c355924f649eab2444825a6a053d5376148203233249191049365e7e181181db68de5e3e186040c6e540a4f803004d02ad8ec6e571adf600502815600800222a000028040ed23979e0100804020103b040186082357814252455a0602abd503120598a02a029271444b4d4455b0984c8cc0633018cc06328c8941010804535045e3c4202103140800824906d361b6437e86d969a6ca7e86fd0dfaaa27c36b30daac361b5986d155aac36001403a0040143a11140a05585000a1d0323ad4c81402050d3019c88c2ade81080a05]:=by decide +kernel
theorem a42:Q 672 [0x1980fb12f0bb1b861b0b280f0bb0c30d29b2fb2bfc28074a2554d357fe01784ba534d34d0a800229c092c2842a18120245ae52fdf16d7280beb560101110200a028281440488410401c5200a0811010a2a8029028140c8845092490a4ba8620202920b9c884504913602db01b0430ef142ec41cbc720b639c057113063484989cadc9242a01445ce4d2dc5f7c037c89c31a4da8a28820ea1628a2ad040142a6c0731a8202e56020c10031511500c0402a89451594d82eb041041d40768b39704114115a7683683682c82c8208b98020400008140812ac000102ad2ca800050ac965020062a12a8140805502a53975008140004284000b0482001405400180402182b00408402170140486180000802040080082471752b53c7c4e6804eb9463c76031023c00c508c460e0e266e26de355f8cd7c4cdc5f1c001329015020502820248028102a082081141706bde8208108a89205020ea00a0502ac010004454000050123acae0100804020103b15b600c3041009491568180aaf540c9520598a02a0297cf1444b4d4055b0984c8cc9018cc06328ace4]:=by decide +kernel
theorem a43:Q 688 [0x408102a08167502809205959815040814162fcadfa29862ba08515579ecf6480c75028105020a0414080020800836820a8434410284a8040a02c8200000056fc036b7e48c41a0834d719a31aa9a6dccd029a0d40e355361a6c627e365c69a69a0dc69a6e341b8315c0258156400000b280c0a8000012a97d95f814022512aa8d6278c25c92415000000a00d82440080458e4311c16d1cc30bc18f0086140080c0120613071c8958f99a7304b06300802040505040b202099082040a0c8e56fd0410a0592492855205020a04109a040c71188b8ea98c315bbc7111e3afee74af4b5f44eb7e4bc63030c28c31c87600dda0303ab8e44ac4f1eb7e730c070630000050164000003a78e430fc16d1cc12c18f764924924928924d53c92512492747ab39bf337e66d25cdbe79abff36a5e040810282034102cb09c0a024816566054102050586f2b7e8a6180e8214555e7b3d9226e3a814082034082134080020800836820a8c344102830bd00854059240038c074004161380204c81500104c84102050647181e8208512c924962a902051502811583fab05c554554504504554554504663306462aaacb2caacaacaa820cbdeb7e01b5bf11b03f106820d35c66e34d54d36e66814d06a04d355361a69abffc6ca69a69ae3371b29a69a6b8f1aae]:=by decide +kernel
theorem a44:Q 704 [0x2590419ce49ebf995cf1da0e7364398d201444427128129228241b49445ce4d2dc67fc39c63fc31b3dc424924601b249b50048049e9d166effcda3f9b44f34e66b1dcda97b3bd9cf09249249251249b49259be4924a2493cfd59cdf99bf33692e6f26b1bcdbafc114f542599e812d30a121b4a28cd765f865788d91eb50be4043c9ec9248ec93d91d9108a7a942598e812d31090da8a3b0329c46c875b672440c9ea92c7201fd0164f64923b24f647648ccf84b31c129025a6098a2acb70c9f50d900fe80b24922b12922acbf5012c464b2df100d35c66e34d54d34d34d63b9a8178d94d869a0b3502cd8c7f46cb1e929a2534d719a6e34d54d34d71e355ccaf65392c464b27f134d34d719b8d35534d059a6b25cd34d34d355361a69ac6f371b29a69b29a69ae3c6ab991e9321f128df56365c69b18ff90a6cf543502e1a69ac77c69ac6f34d869a6aa69a69b80430a004060090309838e44ac7ccd3982583180401020282820590104c841020506472b7e8208502c924942a90281042a8104268100002883043b002401ddc72256271e8e618ae0c600000a02c80000076f1c863382da39825831a52424224a49295679f337e7292f2f9f189f2a5e00c28c31c85180a00c8007671c89589e3e273009f063]:=by decide +kernel
theorem a45:Q 720 [0x12014444db219215202a090a8088b9c9a5b8d8787380b78638225096bba04b4c28486d28a35fdade1abe234b50be2064f64064f649240649ec92032211250945025a62121b5147606ab88d2c2392206495496390140593d9249249249235de128825204a2098a2ad6700436206480a02c4a48aa8949156b7a8096492d67c01a6b8cdd8d54d34d34d40b068a6c34d059a8166c951b2c62026894d35c669a0d34d34dc6837357daae4b249189a69a6b8cd18d54d341669ad4f34d34dc6aa6c34d8d47371b2e34d341a69a6b8f1a0d572490097a94942518fe10aa7aa040b50dc6c6a39b121524926d4b5440c49b0927e89518a20d3410050a9b09ccd270d0709262543b00c00c00c54474031a7e014d89640a284825a6098a2ad2f0d1f5948d37924924915810c45c4478ad8e11e38b3dc46236b1c4761011a29ec23c7e7dce2dee71cd97e4bc63189002449f7f92df27325b4bcc78e223c71c708f1c47753c76299de2311e3ebee74dbf4b5f72caf25ed5e3b6223d8e3b168be259ce232446486c478f9fb9d36fd2d7cd2765392f18f0a99249f1f99b7cb5f925b47f575368bd4e124924924b37c92512713893dfa2cde4d2d9bc9ac9735a1e6ead641067bb3bcf6fccae78fc9cd91fab]:=by decide +kernel
theorem a46:Q 736 [0x62008c6c477b1c308f12460232436d97c847dce2de6e3e9bf83fc978c72051025104c515001a21b10222060562524562922060000092004a20210010200c024800042545144da90984da8128a4202dafc862a010182032202440191a7e247500640549205142412d304c5156df86d3aca469bc0ac9249249159204a120944131455b6e00ca20649738948a49158363b00104b611a0ff92df27306fb5bcc6312400962506fc96f939b6fc96631b00102505fc96f93992db6e63c7102a753584623413f336f96bf20d76afeaf1c716cbac4e281fe66df2d76d7833daae63c454c924940bf336f96bf2da725eaea78884924924928e26d24924918904a03d166f2696cde4d6cf9ad4f3757536cbd4e12492493891492762412807459bc9a5b3793418e6b63cdd5a42490908924a49295679f337e7292f398d47975f590486d8fffccae78fc9cc17fab]:=by decide +kernel
theorem a47:Q 752 [0x490412707a8021546e7a8114d494d8e3371a3241240214252244ed0691192446408c1233002516696c9e4970392732428e498e44a284b81d131454d34d963f34d86c8cff9203249203249203104288a3a04036c86485480a8242a02217e73c96e379e1ce04fe18c400001282000231aae3ae03925b5acf47341378a227088488c81182406489128b34b64b7fc9e49399212f24c70440088480c88110021480c49128b34b64b77c9399216727924c680104044c4e25649202a483694b1bc99b9b80f93378def98b7811f9128a12dff44c51bee69a6c34d34d91b9f2467fc9237be49202e490172031379d42628a2d67c750b1451bbea280a15bae0386b8ec7e6b8d1a6b8cd14d962fbe471c80c55c727b0180b8e02ac952014444db2b49c8228242a08445ce4d2dc6e7c89c08bc31a0248492924921310f310e6e21e58fe5f3e58fe651c49000301760924904278f98f98a4bce4043c5d7d01248492484924a621e621cdc43ce658fe58fe5d7c018041361208002e00218371c01020000081ec5824287a4]:=by decide +kernel
theorem a48:Q 768 [0x406d0c50e8710d5bfadfe181b43c49349a19310355081b11aa9a0d069a21a8d36e60d4ac35534d094469a6ac6e4ac1b600058812d712d712d712d7d13163f1947db6d8e970d80d95d9b8ee3f036d263b66d7b49f0000cae1860824305450dcae138dc218218297369dccf80002a3183118a4f618393c60232437910fb9c5bd37fce5f0cb92f18c409042e185a2a63008dbeb945ba1cdfd12d395d18ea6e4fa98c49209171248c4a2362702406d0fe8b37934b66cdbcd0c39ae4734c6324b618602ea9d4c00121dd728b743e505fd38bd6ac258b65c1286fe4b7cb8fc2eee27d58192430b4615300048675ca2dd0f94e374e1f5ab909924c3002493d906ac571c4cdc16c99af80b7870b8717801c4e4a70f841c2e800ac6158c20802cd05842505a12ab1814d6cf840b3502d02d0aaa1417034000b00904001660311804840015010049094442542412882628a800451319c452b9158948a49158900a2220db419215202a090a8088b9c9a5b8e0f873814f863]:=by decide +kernel
theorem a49:Q 784 [0x1204a284b9fc1314540733a8a469b8924924922b100a2110573410282014512752042490743802042d4102050205517082040b7301aadfa082140b2e6244ac55240ba1540a164526449314560c8440c8159229124da8a289b4124c3a858a20d3410050a9b01cce335049302e540300300315f447403014d805512a0a021052c692812922083789092492448266849ae7709684a6992492e7f24224e2494499313313894712a0249849a9242131944c45132a2f90a4c8098098245492556365161763b0886d95db1493005366cdc7106301001350a00d80da39dcd0866df836872434458bb8ec7098e384731c4762011cf70c897c5bdcee71cc38e4bc6304e02044796f9e4e64b73b98e40a284a2098a2a0080b34436405888191589491552440cc1600004da01204c1c703c16c6adcd39825831a414440d92410484c1c720b61cdf0e60960c600001c02010c15000085c950dcae82c01085c25c0d000]:=by decide +kernel
theorem a50:Q 800 [0x4820a2220db0c90a9015048540445ce4d2dc757c39c107c31c822881288254515001a21b102c440c8ac4a48aa9220624dad6a8a209261d42cd1069a0802854d80e67184124c0b8500c00c00c54400c0402a89641325090d884a289001a8480c8d3f124b22522b140000114f2bf9f27325f3ab5901b6457f32bf9f27325ead2014444db2c9041215093079c9a5b8ea787384b86325410935244a1098ca2622898e97c8524990130124c8a924f6c48ab81450974f884a309b60021a2204440c0ac912524f60360180806340080402210415002081015ce08000804228e970820504240a24084805529129092492629e806a881881902a949148ac9028a12094422528a2a0019440889d0f03b12914923b2455c0a284c25d1e2121b8001944088ae702b12914922b168964820b2]:=by decide +kernel
theorem a51:Q 816 [0x4011202828205908841221040814191c742b98417205814062a2549020a05022e6003495730820414c2a104a841020556466aa10555412b29a154682d2a6aa81692b2a154aa04a8628693b5c0110d87780c70d87612c3111b08ef1c82d89b7d0c4de2260c60000002800024019229168b6a6de68afd72a268c788188a31071d86c45196388ef6353004605d91cfb9c5bd13cecf15b899f18c2c091aa60046ff25b89bb1c55eed731e430430284d850312b00502502484582d889875f9a2a71c831e767edb4b9d8f8600e176d83aff0c01c2ca03d2e34d195540aae141b28d28055ca9aae36534102aa010000010a0000940000c1d6e004100002003b6c3bd88d86c47786d8231c720b6338fa6fe0960c780d877b11b0c70c36c117e3905b0eb7d37f04b063000c02010c15802b98402170150412b80d80005cc00692ae610408140412a1040814d082aaa081940a684682d026aa9215542a050c458b1776396d82c711d8404685c322df738b7b9c7312392f18e08a204a2140940fb801098c40888181d89491d52440c]:=by decide +kernel
theorem a52:Q 832 [0x1600200002142144010202040546082000008002010002b0040809d0050800100000808027420010100800000150010004004288020404e8028400080003a00810000205010488000205740680001600a15804040a15090205008140a00810a0800020501000800020541000021500400c54200a0402054914024a12944544a22102a00800800aa0007400100040801420000007400000bd020400a103821900800000401020282820510104104080504104058144a849020548102040841020501240a2b3082040a8202a08103b8e851031d481408281408001002080400560081010200a10400080013aa6462aa20802858a208a08028574071dc6a18022a144117ee018abb24560201028040101080028040a02411000040a080e640002814410031540a00a040208040006010008010c15101015cc2010b80a10082012b84a36000173001a4ab984102050104a841020554066aa1055541032814d0aa34168135540b485550a81]:=by decide +kernel
theorem a53:Q 848 [0x8208152200294210109e9e9e5e02410010290231c56ef1c95fe4b73b789bbdc67e63189213d1c64abf25b9dbc4de9e4b31eec97a39249248249d892702529e8b37934b66c4cdbeb9af3f34c63209279618018e793801251d728b736f9bfa777a19ba31ac7178f8c4a4ff92dcdfde6eee719798c04124f2185a00cf1700049375ca2dcdbe6fe9e5e8968c6f2778fbc5c92492490482762702525e8b37934b66cdbcdbeb9af0f34c682050810013c1d040277ba7778c9229a4804a58e1dfe00c1000020503040800020540002aa00c01cacaedf084a8177bc06837106a210371a6aa02068371a69b7d70a6409a6aa6846e529a6aa69a6ec1dde00773841040b03b0158c2b18410a1505bb7d040b080aaa144a6df5c2354a6aa81692a0b42a14004000000018fc08040802e086010000040a0240100008c440a91008141d500002080008e80104025040494a22a040a8885020904922805094a22a25110814a0080080550]:=by decide +kernel
theorem a54:Q 864 [0x6231c7680792a27e65738f9bfc23c77e6383fd4c6a98ee7bf3df13df16d0f8c07c6a98ec6d53c2a6236a1f50bd0f9e4b7439b7d0c73f437dfd0cc78c0de7bfb1d812488d40fc96e6df0871cbbedcc707f82be823c1de05f0272601f0071b624a306f26b4f9ffea0f4fff3cf25b833c17c76e38f7fbbebf931d4e0afaa73df9efcf7f126a754fa98daa6094754d3ee9efa1f3c96e8736fa1c13e86fa7a198c9249a9c11ea6063a07e8be4b736f1c3bfbcc70379efcf7d0249409450c4924a2452722506d3ce8b34b66cdbcde4d1bb9af8f34c702f9efcf7c024900915004924920915025229df459a5b366de68ebcde4d7c39a63813cf7c09ef9248048a4a009241291253ae8b34b66cdbcd1b79afdf37934c701f80bc807924924ec492892492494dfa2cde4d959b38f366de6bdbcd31d4e00f53189249209171248d892412486d36f56737e66d1fcdd6f9a35f35f9e6d4bea6fffa98c49248251c482412486c9c4929afb1b9b3373701e6cdbcd9af9a35735f8f437fbd0e86fef7f3d4cd34d35fbe69a69afd734d34d35f9e8d37934034d36534d36534d35f8e69bad73532f42f7df92692fb77d793437d392692f9f7cbd4c7669a6be3cd35f0e69a69a29aabdfdeee6b8cd34d7b79a682cd15ecf35735534d96534d6c79a0b54d719a6caa9a2bd7e0668a98fdb61dec46c06d8261c720b626dfa6fe0960c780d877b11b0c70c36c12fe3905b0f57d37f04b063]:=by decide +kernel
theorem a55:Q 880 [0x554f427be024a2abe16ea6f37f84b91079cc31880241553f54c6012a9d7cd16e87ae744b50f7463d4179a6ee0826b7069e0d3c31386189aa7e0480ab7d6382fe60b2deb7f5ce0b2582cc680513722910708287fa0a1ee14e450d04121524843bc010e7085a2a0816e80a17e1429c20850ac37e1ae82080a85867cd5c4b4382785435c855242a4d0a8502803042820003b14049b001000142a2c0d0400140a15340c05ca8b030902c5028140c412140df14932512846486f654fe2de9bfe863ee485e4bc6341209a627be89490a128a9785ba9bcdfe73097217f0c7a4d877b6c49186030543885b8e416f4dfc12c18c0c82817e030140c72214fe0b626fe215e417258e418c04804d313df01202a4a29de16ea6f37f84b90a79cc31818200200002802cf7c0170c9040a9bc12dcdbe6ff7472583c8263d26c3bdb0c30c060a5f109f1c82de9bf82583189fb80304001281d80a50a50400159431e80000a050a9a0602e5424aca0502edb61dec063b11de1b218e80f851b8e44ac4e3e6df37f03c7063d921b0ef01b6b71c30d8e80b85178e4425c16e6df37f04b063]:=by decide +kernel
theorem a56:Q 896 [0x188188c52780a98023d18fd5afc5bd37fd5af24f92f56bc048214015301461d56bd16e87c1744b55af55af028b5ef0051a31e1461c00404450126c00400050a8b03400005028962de0602e54202a058140a2a603c9c0c560fc96e6de4878b398f9a9824978fe2affe4b717f23fc57cc7cd4c904abdf92dcdbe2ef15731f249248d53a9d4c0da2df757e4b736f23bc53cc71678afc55cd8a78069a69a01b29a6ac0d04006a34d34d35e1e0d068a01a28365577c18e23149ec3083f8c0478d53f2b9f738b7a6ffa25e46725e318588507758a11e356fc23cad7c5bd37fd147dc917c978c6239846231188eade4e209260df8938ab3f199be25bc4c78cdff189b915ebce23aa7c2608e08e54e124921b2490d924a24924a24924924924924d69c956fd71d599baa5b54c6acdfc89f5e7d9602eda28f86c744ff65b1833e028c31d137d8ed2bda25fb6dad1621f8612a4f6d0c7c215f8602e5624f11fd8423c6498172b08782fe180a93184fdf2a0588bc0c4b02582170c282e2a6300958eb945ba1cdfd12d43bd18d6ddc15f61aa6abfe4b737f88792e1ce63]:=by decide +kernel
theorem a57:Q 912 [0xa9a261248189249c49354f030256af30737e6696cdbe79b7cf3496698e870473c138dc454dd10854df1b43540406aa3ca6d0e87730a649b342b430a8794a6a5763b6830c31c30a1018dca8080c69a04c01372a00d80a6e54ddb69361dedb1246180c169e2263905bd37f04b06319004e00004e444c1c16c4dfc44cd258e418e0c00430e18c01c20030c168e0b6276e227537258e418f1588c72dbb59bf32b9c7cede264bf31e289409d1af597f31c72dcede264b31ae1c44938124e58a593f25b8dfc4c96f1b731d0e36e49a4d0f6269b51734d34dc69aa9a69a69ab1b29a69a6ca69a69a09a69b29a6e36534d54dc6e355cb1fddc6be124924ec4928924924958ba2cde4d959b38f36266c69cd31d0bee649a49b7326877324d26bfe0d4c534d34d36a2e69a69a09a2dcc066b8cd34d8d39a69a2d21cd14d36594d35b1e682a9aa9ae334d95534554d0561e001856bc2086004a80117f083cdc2005000a04a06412390c2d006240015d5d728b66cdfd467d12d18d0082ad7a92200294210111770120800854b6620c9042e185a0918057575ca2d9b37f44b5197463]:=by decide +kernel
theorem a58:Q 928 [0x1004080a82040a02099082040a080d0410428167a144a855240828140a51455a80aadd6a28998a280a8a225450984c923301919664806004d85030040260204c1c16c47dc1ccd258e418d29228cc25444b2a54de429d291491252c4a0323200000212000128000c213e0041000020020004040011ef000184fdc6090000040b9a4844102a440042842051c75097192080081481000c1361208012a00218397c2020400a000409686b08f38082c6ed417db5a30dd8270c28406372a020b1b49f026009b95006c05372b8dd854c0153dd818adff92dc4c9df1df31f35326a6095bbf25b89c79e3ae63e63be6c75cdb238069a6806ca69ab0341001a69a6b91c1a0d34d35e7e0d068a01a083655b7e9b03b61709915b0c6e576d963637f04c01186c05372b8dd95c06388d861531808f1aa7e5b3ee716f4dff44c9be4bc63c4d4d61aa6b5fe4b737f8992e39e63]:=by decide +kernel
theorem a59:Q 944 [0x10c459962eec76c16388ec202342ecb8fdce2de907e3994dc978c7a41fb6dad903e183b85db611f7c30070b280f6068ca8170a017860082f2a30970205544a06240432e1f92dc81ce64b8ff98d2084400528420211aa33e02410090201004082081028082642081028203410410a058144a855240a0502814a28cc262889654a9bc883a52292252c4a03232958c04102940540500102c20150d43fd20900520500928a04102d280d0d43dd04924920404102a40800a5084042a1a877809040040a40cc239e050d47fc0912b180820544a02804202c2a1a86f809240040a408293da060800010289460a5040008150000aa8030072b2c35c212a06242424948405caa3c867a1244a4522b23a8208440052842020d46a8cb8092042002052040013290408140a080900414104102282e0d7bd04103195124083a92896628a29377230f24510324911]:=by decide +kernel
theorem a60:Q 960 [0x1d004542082040a02491082040ae80d1aea29841020582440c55d49028140a1402008104c840814041321040814101a08a610408960510b1549028140a0400006c248041b04acf3a0158dd4cdd4acdca7a99bac5ba92ba0041011313895247252483694b1bc99b9b80f9337924f9138587c3b98771d10413228b6f2211c05c05c248f91249c8da247e05b1b8b337172af2e55e66f35f14afe00003612409123f242b1ba99ba959b94f53375135237400900d90b89c920121117385e6e03e732270aef384e00002080042182a148bc2010b80a1001618d000db618ec065b60ba71c89589c7e3cb1227063d92186c1bd80db05cf8e448bc16f1e5890f831e913ed21fdb2269230d95db0c30ca9aae5402f0555355ca8ca8165c0d941a06db0c76d82e5c7cc7cc525f1acf890b8a97e90bed91d8d2461b2bb2b86186572b86542b29aae182aa836506802e6003494114100a8412a10415355082565019a154682d1b2a4aa5654824c2882082442442b42b4128a2db049391b424b3ce9376379666f2f07e5b1fccde6bf2957d208101240228f808054353f719240a400408573]:=by decide +kernel
theorem a61:Q 976 [0x2e600349573082040a020950aa0810aaa03355082aaa081940a68551a0b409aaa05a42aa8540eaa7cd0982098378601bc3121bc306c627026d0175f3075786ea96d5e5ab27f0598c5cc018e280a2a09574041545c2085cf174217341521c4b8854371be0aa4810aa15246932a2ea545d4511409a8a89556256280ca81352b1436c71134596391596440b540701808947800d254b1c20406d000b06840b71ecd02dc60340d5421282d4a1505c8d0342a6ca154682d4a94a81031c55cc20810280b1551708204555ee7287c5d08489ee682047605c40ed50dc5e81c4768a690a3b42a040006010415180091a6ac1540207005e030000242a0d049aa844a408245c4918a04804a289246189189db017300638a081028082a8b8410b9e2e8415b9c9fd043b0b15550dc3eb152a4a8152015001a48573012a00a00402000a3008624385c6000091a4ca8ba951751445026a2a25558958a032a04d4ac50db1c44d1658e456592028154070180893b800d255cc2081154f0a8342555937a06aa1055541032814d0aa34168135540b495552a8143b5b41da0820a292a082942972141b631851a2b0022a5651044020a4400528404058a1a5434e5701208008108148051113619208242a11173934b724cf0e70b2f0c680104044c4ec82494ae3c99b9a5b863925f873858f]:=by decide +kernel
theorem a62:Q 992 [0x42ab78084012edd7cd4b5f1e5a25af9a318db0c76170aa78c960bbf1f31f312d7c7960960c6900a295174a22a21010815121126100100aa0002c0c000400146c21429638081c05402030941a00030080086128008573430144012a0dc000060100085860a857308040e0284021de1b00000a8180400200087615cc2010380a10095c360004804128025529487802550090000030c00210c150ae610081c150800a5c68d80000030082b98402070150c150804ae1b00024024a295174a22a21010815121150800800aa0962900818a410108205a08040a000469a10b9a0900520520060101730820b05420b0c30000c05cc2184a5d603b402042c242e13bb0188000020082070173080028069ab0550081c0518043018000000602e610582a80408582a8d006]:=by decide +kernel
theorem a63:Q 1008 [0x9028942412882508a2a050c6522110302b149229247620402004904050502c8099082642040a080e55e10412a0552092a712a0420502810500a22148800a551d0a0102012040413a10210a10080522002950000910890210495cc2052942412084410202540004114a8008252800a573900521201314540194408522b9c0ac514b24900032180430540085c8d580a8040e129a30000031c71c31171db54c0031cbcfdce9dbe2de8998bc978c604080a0a081640a0249902a0810283234114c208511b9e8513a1d481408281408d530095e3f33b72dc4c9729f31800000e082010c15010b94a7d040207014600014062ba2ba2822822bb1b74a6080c5045754653163de93f5d05d0410020104020020a80000a4081014b02b14100000540040200490005040208082001001028203c0014002815413f701512a040050201054fdd4514427ee8028371451094172bf40142e40d0584a8572b208aaa01567aacbde4067a155400300080302dfa08040e03b0b0746031000]:=by decide +kernel
theorem a64:R 1024 5 (p [0xc28c31c85180a00c800be71c89589e3e273066f063c008ca6231181188f1d808c4754fc5638af7f199be25bc4c78ccdf13998debcea7eea28a288a7014538a2ad45156a0285b180cd50d35c68d54d96493df602acf6c72f79019ec555589353097af3372d98e66e73af3cabd20810944220950a4a150d0492481005492])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (A (s a14) (A (s a15) (A (s a16) (A (s a17) (A (s a18) (A (s a19) (A (s a20) (A (s a21) (A (s a22) (A (s a23) (A (s a24) (A (s a25) (A (s a26) (A (s a27) (A (s a28) (A (s a29) (A (s a30) (A (s a31) (A (s a32) (A (s a33) (A (s a34) (A (s a35) (A (s a36) (A (s a37) (A (s a38) (A (s a39) (A (s a40) (A (s a41) (A (s a42) (A (s a43) (A (s a44) (A (s a45) (A (s a46) (A (s a47) (A (s a48) (A (s a49) (A (s a50) (A (s a51) (A (s a52) (A (s a53) (A (s a54) (A (s a55) (A (s a56) (A (s a57) (A (s a58) (A (s a59) (A (s a60) (A (s a61) (A (s a62) (A (s a63) (s a64)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Cp11u2d4
namespace Cp11u2d3
def R:=j7 B p11u2d3 p11u2d4 1029 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d3 i n:=d1 Cp11u2d4.safe ok
theorem a0:Q 0 [0x9127c26128384b30126130cf4901fe7a4c2612cc04984c31d25190a0cd64d22b25915d2837d8ae0ae24f15b0c9e457187924a0c984941a0cd64a2cd2c984964941b26b26164d64a0d97d93086c9a61a5921b24361b904bc26128c04984c12f3d261203bc74984a303bc8e024c250703b92e7a4c25071d41d2c574c04915d22bc9c01bc5709845724f928365f6486d13592c92832506cea4a34ccc941a0cd6486c964925064a283a5921b2590d9ac9859a593094c10d82c82c80c101ace1b76412994d9f59059018203641019e24f29fa53f636729807eccbaec86d95986c96cf21b4756466c8cd660a6002092104284da000a4028208510a14a082a44282667a9900a15901884101a64028941b2726a9250a8542d3037099016498486e7a4c26130966024c2618e9303648ac9645748ae0ae18f15b0c915924930921b25124364b2486c3602f930b20324361b86dc9649a494490d921b0da65244a8a028140a29451405031331940b26b8a284350c6546553098c924b8c93192437018cc4633196632cacc1015c1a410d82c82c9ac19a7d906904360b3a82c9ac10990e921d243949e900dd9a590db26b0d9ad93586d119b26b64d66b5127a48951940c5215ec4912a32818a429d88862ba48714f553112493092838892438caa69013e42c80d534808f1954c864321f63601fab1b01aa0385561b8e98dc31b8407080e186986186184037619ae101d2b3874708ce101d30b2e9d1c30c2017c39385870d2994912a280a0632a32814a28a02818ca66328164d7110e28ea8552cc26524b0e324c6490dc0633118cc6598cb200b8975c0040200ac208510dba00100808208510a14a218a553ee8c02a9f746210406820a910d2017aa5942b508ae30f548ad0aa954d2912a328188a0628ca0529232abe9a0622818a0281640278a7a819187a06280a927c90da0dc4534e131926d8cb2b38cc459d632cea994912a2ad031140c4945106a22818a028165f7145086818a02a92544534e13012618cb31988a0418cc041007c184184164165660c8d906106105975bad9358203675061869069003c19dd30d30d26b8696cc2cbecd6c9ad935804004020408102a08004135804041020541006021b3580502c802e9900a059429548850408053a215144082a30f4926c56a12d02e22818a10d0a9453d419ad531140c5015090c00f88873d419ad53143015490e762bc9aa6222b001e0ae522b8610fdd1a06909c21cf610e330167584321cadf08701]:=by decide +kernel
theorem a1:Q 16 [0x2230984a30125184ab15d0984a3012612acd3231d44d64a38d24a38e30573238e4c9451cc92d3251251c481af916752512498eab912617410f5437ea2db540689ad50dfa8aa1b75135ba0344d6e86cd715ba2e86d96c3c186cd6c387d84861b359ad1a5a34b0d9ad135a28d2e10d88c3c0051d4020626a8c3c2a82a4459e01a75008082a4864b10a0a910d3835490c10744300e28854885103dd050c33310e2c310a15d2a9c586a954a15429d49d4ac363a958ea8a24ebb4b4ec52142c5144ec75103fe3a8d2d3b0369d8ec321c61440f78ee288af18ee2ec86432019f2106403bd21592cdd05792158ac962bd0578570a50562b980ac562bc9c5a322b15c12e2b15aa4578562b039c5729158ac562bc9922b440191158ae38f88cdb2305c8c2608118ee98580e84ab0408c75135e17428ccf239114c746251444385251c88d08459d7224e9eba1110c037e1309461309963e7a4cb19206bc74984c0ef0984a0e077963e7a4c25071d41d2c574c245748af2700cf15ca498457db25068ea49283243689ac941b3a9289283419ac96592490d92c86cd64c2cd2c98522546503146502cc7cf1940a524655605fa0628ca063281640c78a449e818a449e80a78ca8c3c9893d06e1319260978c936c459d602ceb198cb2334ca4895146502cace32814a28caac0bf40c51940c4cc51954c5224f404fc6546506e1319260978c93198cb2b38cb2038cb2fb4083198cc6590083a80452018880502cbec0a080d320140b3a81410980418f9c0102059598153210205042602081656605410205040af41436e0541023673d1ea8818ea05028140a65244a8ab40c51940a51441a8a32818ca0597dc5086a284354c6552480fea1319240778c930c4594083018cc6591990d981dd955817eca0d941aed959a0d94190d06ca0c86833590c09741d2c868321a0e07741c06f03b92d070c3c0ee83419ed066b419ed97d9ad06bb419ad066b358205b83483682c82c82cea0815f083082cbee18765660b3a820386121834c34c7cf0811e8335c2cc2cd2e1a5b3aeaa24f490ad465031485436f086928a32818a42a98ea21c514f55243021e32a98caa60ae422bc9c218ae7b086c9ae7bee8e10d9a5aa6990cf67be8040040204082040a800417d80404104081500602837d805320140b285282a4428100a8a18037a06205028104014e002010310809f0aa0a903b008040415243025c4282a4434811f8a20154a34b1082134c8a552cea210426852a921810e214430a910d3b3c5862142b54e2c354aa50aa9]:=by decide +kernel
theorem a2:Q 32 [0x62e0098fc220115844b12a0a903b0022011585490f4621410a21a430f42ba6954885086942885222b2185fe167aa487a310a33344310d33b42b3a8869d98af270825e21158ad422b61d3db54aa542850c1e4c4d159a4b34d15e30568380574840562bc98af622b618ac5617f8808ac5617b8ae7a2b15cd5f0564a0f115b0c562ba40ac9158ac9095c6261158ac560d78ac422b54e22b618ac5793158852a7287115b0c568574e54e017780000b9cd44b12a016faa472290022185490f4621410a21a42d715d211b859e152430b1c42a9218548869998ae9218548869093d0854243e4422b077c42a915b0d52a9a653f42d33350c5ef8a8bdcd261a2ba1a15ba8562bc98ac9830ae1490af054e80a4562b84315aa4570864a44571dc85158ac15f15922b54c82bc2b84570564315c24862b15ecc57086249044a291070128884857ea2815bc242af10184a0e122030984004d22bc153882b9b38a98218818219015789493b7140620620a7d225af61b1d52c51052f12f428f35af6290850f3342c514413fc09dc26f099d0be80e04be1b35af606d0be80e20d862b84570c15c212b849e2b15c31062b081e031e084e4301a64033e03024708fd12cd34982bc8564342b15e4c564c18570a48562b15e20562b84315aa45708790a2b15e4c562b848ac5611b8c2b84562b15e4c562bc9922b08bc0ae100984562bd98089c0008112089625548298002218415243358853a21a7472141cec2a590a910820354b2fb108ae1a4210aa442a910c21885533d54d3a310a75534e8c9c8990984c46c289358704261261283491243c430e215930930864a1490ce42921925524920939321389849249419309664087c98c824925072cbc988965cd34570d3c805748158ac962b158ac5610b815d22024815d22b15e4c562b083e000562b81038159308ad522b108ad522b108ac5608f8ad2158ac57db15a15d22b548ae03ff098483ef0126124b9e932c6483df1d26134c0ef197c0498486e0778ade7a4c2618ea0e962b079e0248ac1df15e4c560eb8ae10c98457b3250683061c946999921b419ac90d928341930928a0e96486c94186cd64a21b26141d2c9841073c1071c14182cea080d905906fc109d20b20b3ac30f077821364164660cedf60dba0c1af21e8e9069c87490e774ecd066b419ad068341c13e83a5b26b65f66b79d33335b2fb7dc33ec8ce033f0984a30164c24973d2658c9065e3a4c25181de02f8093090dc0ef15bcf4984c31d41d2c574c74915d22bc9c063c572926115ecc941a0c187243689ac90da0cd6486c964864c24a283a5921b2590d9ac944364c2cd2c98602ff0984a30905de7a4c2658c905be26c984c0ef090dc0ee0b3cf4984c25072141c13e2b860ac15f80ab922ba506fb15ca49e457b32506486d135928316664c24a0c964366b25925064a0d074b2506c8cc9a7d053fd051fd0d827fe86fd0dfb037826fe86fd0dc56fe86fd0dfa8fa6bc9825fe86f26cb35c28f93f746093823e83358ce19f0d86cd61b35a0e966b419af50d930946024a309463ba6463a4e24a31d26128aa4b8ee9919ea208b928e3187928e38c12f1d03be6471927c94516de64969928928a30bc481bf9167524364a39126d]:=by decide +kernel
theorem a3:Q 48 [0x91072121fb880932128353d24406121f7a8ac9208944094442436a281ab8531f8069a31b10302b12b03b27b12923b14f627612a2651322419309355849a1cbc24d71cd094432f84c0b9c4726d992483ee4928939124944924924964921b24925064920cb924a24921b2613892512612ce88e88c25584c449463ba10d9c8c74984a2ac8e024c251561e78ee9918ea2db25180938e24b8e847f3238ecc9449449451d4945199e6496506fbc8b3a928a38b2514413f251c4e449451ed921b251c8936c88384c84a22030941a9ea25990941a8ac8911044a204a2142436a28a8069a84362060762760564f6292456280c40c2495306e1203c788d5512692e126870f0984869e928bde122b44cb2e4c64948931125524c4494d324905dc9249909249ed930964924941c8e931926441c15c8487ce2030941c24406121efc8260da8a3a094442436a281a3800d421b10302b10303b27b12923b14062061391326262365449ae384c10985242b90980564c649429219c852490d9321248c4c24c2592490d92486c464026104daac68d40cb1a0df6a02ca96341b04072c6cbed06d07aea284341a8a46be8a703bf4538a2ad453d55f4d02e2a8176381bcd50d0b7cd71a0a5e2a6ece58e7b2c73d9ed8e06f9ec567b6381bc9c8904b92136a365449a4b84c2436f261283490ae2245648ac98c928524324a6992192520c924137264249240d724925064c25993d26324924928381e7c26128c04984878f3d26077e4c2510e3e470126121bfc26130c743b7a58ae980922ba4570572926115ecc907bd906fc9449065d9d4945a74b2416f2496592612510ebe96492cc77d2612610e9e972073f0990944404990925a2599208a7aa13682511090da8a06ce00a1a121a788181d88181d93d89491d8a031030d24d549559a1cb92692692c90d9a4aacd0e3c944561939289a49a2b218af264850e2b24866c22bd99b03b90e32f35c6ac05e6c0ef0c05e6ab4cccd34d71c0ef15b9ae334d36135581de02f35c703bc56e6b8cd41a0cd84d5607780bcd719aab71c56e6c2ab80bcd84d24d54964d24d25921b3438724d2556686fe4da2b219289a2b218af264857e6922b24866d22bd99b03ba0e18735c6ac8cd81dd13d9aa9b03bc27b36121cecd71c0ee0b39b03b9a69a83419a0b3607781dfb66c0ee6a0dc70c39a6a0c941a0e966c0ee83861cda606ef0984a30126124b934f932c6486df036726128c0ef017c04984a0e0778adc9660ae980922ba45793813f8ae524c22b085c941b2fb243689ac941b3a928d34b24368335921b25964984945074b24364b21b35930b34b2617435f5510d5d16dab234550d3c34785581bd86ea26b80bc33f74068ba83a5c1ff0d2dd61861eeced16185af0856f0bba341d2df60dba26b8609f461a5bee144d619ba0cbc1309669a2bc4562b0c9c130562bc98af622b618ad022b1590c562b15aa70ac562b079c562115aa7115b0c9158ac237158af262b2431f158ac941e261158af662b15e4c562b15ec456c3158ac5793c2b61e]:=by decide +kernel
theorem a4:Q 64 [0x103734c1b99980cf51134d3330110431d1037837b33a90dacc570433d18121b10e44374b00e4432486d959884101e45986df221b149221c8cb669a199980891d874d3330110484231d84d785d99d0c225b8ae08704730c1209b80722110467910c934b233c8c391861b71092212436e89aeaa2aa26b751d5d0986fd85d45d44d6ea3aba130dba89ad868eac3131cd6257e4fd8587086cd688cd135c26b0d9acd70cfa26b35c26b0dc6c4cf56360354071b6dab02fb0d474b8e151c20365bce101c26b84074c30c30c2263b0d966b79c2cba7470e8e119c2cb61d2cd70b2e9d1c26b84487844778726cb85870d20312fc06db817cd702facc0625bc0be6b981c066b9d9ac07acec4af35c94ecbd1e8c487129cd66b851e674b7d9ac4624f9a2b3457933456431194c5668ae111fa2b118ac562b158afd15d22b158ae115bb88af262ba4562bf4574e4f462b21c22b158ac579315c22bc9e4c497c4862b8457e8af27ee8c570fa0315e4f262478ae1c98ae9158ae115c12f2d9b6866660a20860463ba69998088242118ec26bc2e8743a18448715ecec209049c0391088233c88a49a5d09e461c8c207f884910921bc630f37174d571371619b8d388ef1bb1c5dc5dc71c71c69c61d8ec5878c289af161e34a3ae30b0d962b11ff1771871c69c616188ee2bc73b0e15823f85c727a115c34ccf1c9b0f30c5696919408419408650294919960374084194080502c88df94893d26e20ca117c5aa30fc1b41b259640b918cc6432cace22cea018c8059d6228cfde9949690540841940a5148504194080502cd2f28a20caa442a9c8965902e4640cc45020806320167588a26b04467051551751059059d4101a20a20a27b91b20b3a8203461a5da61675844574518696fb651669689ac26c04d804088000814000c26b00808000102810c86135805322110b26b02c20310d30428004430888e2110c06910200a7408be00201088c4d44b0aa0a903b008040415243d18850428869115f14452a921889e2104068862954b3a886999e28854885d111d421430f221c5862142ba6950e2c354aa50aa192089444c04a22024c8486d4f49909b5474915825110125421c2436a10c950870985410fc00234251ef10303b10303b27b12923b1406206130946024c24973d2607ae4879f1d244372510e5e470126085e486c38725c86dc98213936c107c417103c3370c5e024860e177c5ee4b814f848f0227279965f66483fec839e486d16d920cfb3a928b4e16486c17f053c90d92cb24da4a206ff6c90d92c86e53f26d67b64da4c84a54132130980d54126b8e684a20015c185609444049904072490dc81ff93210f130c84325038e48449489211249051c94b124b0c944b4f269e]:=by decide +kernel
theorem a5:Q 80 [0xa401480081880a9c150a9c25000c10c0044bc30169d008a680c05081371a0d0008d8b5f2c6c07280e197271b29cb0f3d22d3c20384070e2e1c9c34b2f474c349ae1c1d26bd1d22cfc33ba61a4d7080e987270d210bd34a9add242b5096817146503086854a28434192d53146503086a1218b3f1421aa620610d53086a91588fea982b083e322b165c862c7c218ae1843f747087087ee8e2243d60308643a3fe02ceb0864395bc5098a28aeaae8ec1141145098b08a08a08a08a1384273379ba13141141098cdd840f7a618420705d04126128c2518e928c051d74c8cf49c4984a2ac3cf1d2518ee9919ea22c3928e38c12f1d251c456f44547143e6471927c94516de2417fc88ba921b2624f251cc92d36466486d1ede44969c46130946128c051d74d2cf4984c251561e78e928c074d11251c4947161928e22b3a229f8a0f3238928928a2dbc482ef8524364a28ea4a28eba124373d77324b4d919921b47224c4613094612ac5494603a130984ab094603a6464289ac9471c58709471a5114dc573238e4c9451c482df911752436480fe4cf55cc934b23324368f6f224d2aa2ac05e8ab0f3a2a9ed1d650dc28ab3361aa8aa6b618abf0178a5e27f86e161aaacce17182ceac0d5e9aa6b54f70aa89acd70c06ee381bcd702babd380be180bdc7e8aff286fd84d7e86fda4d7e80d196186135c21b35c0df49ae101a30c26b8727ed26b84557358a4f4c21b359ad18609f419ae146970d2e970cfe304b9b89b8b0cdc51355c5dc5278dcc3c71c71c71471771771a763b161e30e38bb8d2c3153c578e871c9e28e2c387078560afe17161e2ea3ae24361820e2b893f10de39361e84574fa03c586c3cc315a752752b0d8ea80a1dc51275d35a7628a02858a2763a89ad3b05774ec76190e28c77185d145c578c771764055e033d90c86999cf5d8ec02b78008042215c4d42b38550548518069d4021100a0a9218abe21410a21a4557c6947514aa486083884109a218a552cea21a6678a288a55243153c42e8a2e8862954c3c8869d9e2c310a15d2a1c726a954aa54208a8e0a2aa2ea229f8302fb20b229b8302fa3017828828ace02f14bc19db20b23306774b149d1a5d243147dd145c874c3cd3f344d68d2d941bee199a26b65f689ad9a5b2fb143c562839b1682b02b1589fe2b8b4405748158ae21590e6158ac562915e158ac4f74a9158ac562b15c49e48ad182b843d19158ac4ef158ae115a15e44562b8e3d17516dba8eae80db6f30dfb6ba8a8d1751d5d817c37ea2e89ce8b6d468eaa3133db625f893fedb18786c360a7a23345661b5986f16b379a2b325dbdb0dc4662aa24a309463ba684c2518e93094643a688928e24a38c6d16d8af1d8928a26b8e928a3ac75d137f433dc8c77120a3e1490de0d93694e16724368e449]:=by decide +kernel
theorem a6:Q 96 [0xc4e0022044b00003b0000bd00049c013a00a10200ec0402a408500a102118219201000014801d001002a405500a90150000000005e8002b0040803b09d005182192010002491410a80ec24a12c283078410bde4a51108151109d5110814105108104a249003b480c3e0020102043b0aa001008082218410a21a7c71100aa51a580542cea2104268208121a14430294a163a9095542a140185c000800810044b400008002a10a005e8000bff00408028408028c10c900800122914895096958307a8a10d0a4aa918435602f54a3ac452308709ed0a89ae29eaa628cc30154921b54c50921c2192838439ec8a9a7c708701030380080408112c2a82a40bfe01008102a4866b42220154a34b10821354b3a88419da0a910a061508867a2152950c21aa552a150a4c5f755260354070caeaa2f7cb0ab080e101c30bb0d3e39dc30ba6b867749ae101bb0c30c33b99c30c2ee8e1740bce03a01020548550548008040415221410a29888054221042682a44281850867a2152950c54aa4430a42822ef828828828ea080d9059a5828828828ea084d905919834b46921e8e96590e9869d9a26b44d70a0e199a2c9ad935821301b2c8cc0bae0021502044b082840ec02010105490cd610428869f1c44528862104068210a061428867a14a50b1d4a910c28542e173f625e570b95db1c30da18747a1c2e1761861a1d0c2cbc2c203c61f747a110d203d08861c5dd0884109e846844348874205708c40075051551751059045d4101a20a20a3aeac828c3337696084e9851461845d5135b288203098bab2fb56a4b496a94210a74250a8a430ccd421015430ccc2864228b8ea18842a18667a1508248621c8887421c852308b7e219488284c51426280e155d1d8228228a0309bcc501c2282282282284dd099ade6280c1598a0304263376116fe984109c2138421f05d04100a4f500818849303b4124c46c0212602c524dd2581da09262369316dd22230f4937605f535b805049303b04268249b3ae318781da965d24f1927d4bae926926a49f]:=by decide +kernel
theorem a7:Q 112 [0x20ea0114806220140b24b0282034c80502cea05042601063e7029102059258153210205042602081656605410205047974114c0a82046ce7a3d51031d40a05028143ffa4856a34d02e28ca0528a20d451940c0542431fde289024380aa456a0ae322b1d1c8635bc04570c9087114282e030121cee02ceb08643d9a43f7a48569425c4a321029040b4102a02a7a10010f7e804808c2a1a1abc649229a40801029407f20ae124b9e923f3c26130c64941c0498486e10c99198496610c5627fc219309159308ac737418d3e4a0c57db2506486c94186cd64a2833d924930928c2190c7df25064b24b30ea4a0d0748381f5c0a07cf128182000040a0502e840aa10402050083a81610188442a110a8487197884522100d3a816101a00016100600e61c234b842140a1f1d242b509681714650308687bf4856a10d066b8a32818a10d52818652a915e4d5305719158e5e431a3e522b8610e10e10c87293c4487aca6532967584321cade3db8f5f2c20b8651e9c174cb4ea3cf8f2f0c30c2438cbdf74c34eb080e1869a619dcce9869869d611c9c6ef1a1e98698f9c86b303c7804b00b00162b082040a80a69d18a40410408150a4574e4f46295e8a552ea148869548a50ad022b1c7e919fd0ad240aa47871dfd0ad12cd158eee2bc85643510ac5793158ac5630ae14a2158ae602b158ac76f15aa60ac5708785708ac579315aa60ac5708625385708ac562b15e4c562b195c002b84562bd9cb2e3b39a2b3475f44d04563ab9a3a7c5ee4b361b7159a2b1d1e87c8ac562b4473f918ac11590c5748af2639b92c5793158ac5708ad863978e4e2ba45748ac862ba45793158e3e2b15d22b8457b3158e2f04b8e1e2bc9a26b1590c568315f2cea2b61c12fb315e4c4f7125c5793a4962b218ac23715c243e456c3039fb62bc98af262b84570a1c1d2437fa84b40b8a10d0def086854a20d4f5066b54c5086a980a8486377c53d54a06180aa456373aa60ae10c570cf67b087ee8e10c86327c06030121cee10c87b3a03c6df05d20b1b5c6cf1b1c960b86dc8635f90c6b71abf9a69218d4f490f4634f92e9923c87490e7748d2e3478d0e43a487a3a467f21d33b21cee9d98cee337d24b21846e43e4667d990f4643d190e76439da197d242b509681714650312514f5066b54c51940c4438a7aa940c30142bc9aa60ae322b195c86327c15cf67b017603202ceb0860ea0a20a20a3a82036416414414414753dc1de084d90590754697746084c874b3ad289ad135b2117b28b2b3475675d59d590000400000080080805e80534021404980080080905e810a010a00c8f00408028408028c10c900800002313ea0102044b053410c3e07601008092f460f25886dd042818fc63718be220142f3a22ef829820342ebb3a81d82134114c0b9e814da146ce7a3d5022743b8ea29af50a85]:=by decide +kernel
theorem a8:Q 128 [0x5142605028a46b814501e872a9d128040a0500502ac80141000a280c0a8000002a17d018140a080c0a0504621bc602e1420a5c2005098a0314262c2aba3b04504574266b798a13048a71406084c6708a08a08a08a13761217e984109c2138428f05d041142628a1314270aae8ec11411616714261379c22ba2822ba1335c33e284c1221c509821319bb090af4c2084e109c213f82e820a752752b0d8ea1dc750ee2893ae9ad3b14850b0142c513a857407089f4ec7618ee30a2427c77185d145c578c7717643025f80c764301233c8c780c764142628a1314070aae8ec11411450184de6280e114114114114260912e280c1098cdd848bfa610427084e122dc8af05d04100800804081015020540020914e0101041020540180913e44b8040a080d02ca14a10aa4428100a8a18447a8814814082b306904360b2080d9018203641a416416416406080d90488721d3ed203f7474b2d9a590db26b0d9ad90da3ab28eac9af10ffb0b95c4bcae472b89a30d85842785d0c2cbd0e474230c343a18597a1140629d0884109e8718586cbd08a7422187145114e84430f8f4205708c407487755155155176921be1751219e14485f85186186184857859628bc28f0d30c3cc207ba24279ae1a5187c73384257093e1461a5241040a0944a7a1491f128c840880843e7a5056a7a153128c85488084423a0100230a59754078c92453481002052901d2207d425a29c51940900f1f3c1ffd0a9420fe7a3f392d436f1465498f01441b905e413c53d43c7a0537015b3143c49f44b8123c647871d9c7071b7e72077f6e7b3d9127fb1b3c4465fd6030180b3acd9c12f2b7903e912cdd057a2158ac962bd0615c310ac5730158ac579315e158ac7571857db15c218ad530562b205f464562b203c4072a4562b158ae18f24568803222b15c71e910d24a10c205c4a32102a10c21524820829e840052a01006846a1d3c649229a408010296ce200c51989a6a124b5091f9d45141e9e28a10d4885075148bde0d8f3b7249127c88c923323290b2488c9173a443490ad28430816a10c21520820829e840052a010068351a86bf19229a48a690202142052d9a443490ad284b081712843085488074a12c4519410aa7a10010f3e804008c21ddd0dee324914d20400814a407]:=by decide +kernel
theorem a9:Q 144 [0x133e0132e150313528c2a82a40a69263c52020a921e8c428214a218a54221a6678baeaa4434b2d0508871618850ae958b0d52a910c2854a09749626c825d2b1140c5086a03f4a284341930ea988a0cf6818a10d524325ff145421aa476483c755243a5c50862f2a9c586a9c5154c1590e10f1c9c21c21c21c65534cce10e10e30f25dd525bd56192cf04beaa80c864afc24abdce9a487490f5253e0efa4270d30d24a3b0e67490f474b2c51f851c874c22e3d3b3619ae9c1c217b858f0b0fb643d190cd74ccd970cec86a6b7490acd84b40b8a328184342a514f5066b54c51940c05424324fc56a10d53153086a994aa4579354c15cd5e438c8ac2ff21859f2915c33d843843f7471121eb0194c059d65243d9a58a8ea49c4503147514d298c7516da49c4524e280a29ba49bc4926e84e2808baa29e304ba49c45412f22f78ee31c7c893e3b224f8ca29a4f671d80a4ea4b14a10c255421840a8e842a41051053d0800a508500106840d592480d9a05324be584171b97d05d26b0580dd961d1c30c3ee8cd749ae101bb0c30d26bd1d30e4e1a4d70e0e984870d31f3c34b104b8002201c4d504b855054880fc008d32300e215243c18850508869c18a4538a215221748ff41430ccc42a921820e2144d68861154b3a886999e2c387062142ba5538b0e9edaa552a15083a83aa2aa2ea3a82c82c828eb017c1de0eac924e0eaceb33469245d104874b3ad3aa28c215fb28b28820309b2c8a03145018a03865f4a608b0b38228a0301bce117d14101acc117d019ae14714060923e280e98490fa4d7a3a61f61742b70414ca48951940c40c65031940a5146506493a0628ca0632816491f8a10d03103086a98caa4915dd53098c92838c930c6622ceb1964d71167580b3ac6602ceb1964661100004c488550488f42a02a1048aa48b8850488851243c52ed2c2a4764838850488851f9928a21048c33325108a26948921b54a4522a9142628a28ec760aa08a08a284c5745045045045098ec26282283a8cdda48ff142a704764321d2cb098208a131406e8edd1d8228228a0309bcc501ba3b818293045045859c2647bba136dbcc50182b31406084c66e90fe43b8f1e2e782131d84d3614f82e820a752752b0d4abb1449d74d69d8a280a16289d8ea26b4ec75135a15d01c0da76230cc5180e30a33315e311c5d92476030123bc8e780c86403b14260503b1d91be051406a1ca8044a010a81d803b02ac95740000a3b0181500000076876ec0be050081d874506ba30770ed2080]:=by decide +kernel
theorem a10:Q 160 [0x48951140a3ac453b14453a9132228188a2db4ec5115ea251be28a31d4ec51145325145b691c4c4490da3db88a3aa45185c6502517944f1167541b4717224f88c465a0a2f00044024844b12a6458d521d002201242a487a310a64028510d34b148a50ae954885522142884944941aa597d885135aa59d4234ccc90dc26b1092c928350928d34b54d2027a06935a8419da169998251382282cd8d90412582030676080c505905904101bee14704060ea080e770a3c30834cec101833304262ccd941d250f8a6b067709ad935bee14714d60eac9ae772f38000c30008008080453c1468042e0a30010290162114f0850085c0a170a30fc054020701d8430742776380c40000201031c512c28d044ef8518049cfd4141e02c514c9c725886dd0428281c9ff27dd133f04b92ee236080d4d6e015cb3a81dc61fb3c514528c10fe890ee821ddbc8d9e2a304b418385de8778f6d14d12d0ab9000220c1d41238004004e7808a7860a308997c054020701d818e2128f08500a1c36610c11091d8e031000000030c0220008a7860c30896fc214024701d8246088091d8e2130f08500a1c3278e0310003452162e800cc5106e2c3242a8d355249aae2a3a0d18e38e20d051a6a8cdc69aa9a692ce6814d06a04d35548d363ba3a69a69b8d34dd92410a80ec248a509614271c2089a752097081511081894442927d4412282a544462162908d248051a40520027bc0040c4d089e7c150a9c15000c10c0020229e182a112bf80a8040e0a843021bc2971b8d016f83400013be0028ea01031c50ec2a80069d40202088610428869c1aa4864ab80510c02a167510d333c5145045050887108574a87161a425550aa1009d700020020223134225a000182a1520020251e18136e15cf0150081c22cf0860e84eec70188000040209cf00626a25855054851aa4864c7884101a2180552cea21a666020a921e8c428214434e0f1755548855219d050c33310e2c310a15d2a1c586a954a15429148a589b0969584e3a8a10d46e10d064c3aa51d610d13da4620d2308709ed5243d9e28a3086a9549178958a530f8d538b0d53141590e10f1c9c21c21c8a9a7070872904df8008040c4d44b0aa0a904db8069d402111885490f4682a4864a3884109a2180552cea21a7078a28aa442890ae82861998871618850ae950e2c354aa542a151935eaa8c06a80d872b0d5269e585584078379c20387070b0e1a7073b861a497f84070927f0ced866b35c30921f0c30c30b0c2d7869]:=by decide +kernel
theorem a11:Q 176 [0xa031406e8ae8a08a08bee2c501badb1406080c060ea280dd35c6d9609aca7a30566280c1d459dbaa3298a3e7a4fd7417410519182883aa3a9ee0ef0426c82eb6750407ac0ae8a4d1751d4f714382136416750407a953e8937ee92c1098f8e303b3aa4c5af444d74616c86eecea8821ec80ae8eaceac803e01075008a4031100a0597d814109a059d40a0c8c020bac0102040a8145020502040b2b34104e302a08102d3cf47aa58d031540a0502810750510510513d82136414414414753db20a34ba090e9675a5968a2c86decea89ad94410184d9d597d8a0301953e280fdc58a03f4d6280c101acc1d45918a0301c0ae2fa2fa28203140608be8be8a080c0608be936e53161671efc5fff7d043670411407abadb15d14060acc5045d7dc58a0375b6280c101acc1d4501badb8db2dd3594f460acc50183a8b3b754653147b749fae82e820b6ca8701b6c0702bace39701ea523947edb2a5db702face05701ea547b6c9af24bc063d78bee2bfe2c4670d7c0b759badb6d950eac6c06034550dfa8ab0c28b6e101a30d2db01a30d2c386186144d6ec0bf09ae15980ca7f47586761b851469a450180ca771407e9ac501826b1406094de280c5018b1b0180fd14114116597d9410180c117d9417282e5f6554357041140603851c501aa5338a0304d6280c17d8b23140603815c55457407a822822aaaaaa820301822aaaca53955f557550410566b38e5c10d821b0410180d10436086c16567d36567d3815c101a20fa4d3fa0b26b29b2c7a717bc361b64d61b35a21a7b2ca3ab34b140603297e5658a03f4066b851c5018252b8a0314062fa2fa2820301822ca2fa2820301822fb282c5859c172fb2821a382083a828828828820c8f5441441475d59045d4101a30ba0d308bac2cb45166117544d6ca22ea8acc59180e1471406a949e280d5358b2305f6280c5291f528fc55455450450647aaa2aa2823319822aaaca2caacaa82ac0de083ee2d586585b7280c36a86e545584066b0de0e1a71603461a61c1c3a386186935c3a384d7080d1d619dc30a2c3869075051051051059059d4101a20a307f828ea7b0407aa30ba0d30b3ac2cb451661a5b3aa26b65668b3aa26b]:=by decide +kernel
theorem a12:Q 192 [0x20ea011480622014c814101804010202a05140814041321040814191a08a610408d9cf4296340c552040a2a05020adf00c44028164ad702820340b3a814109800c08102820340b28164aaf0280920595981504081412b3d045302a0811b39e8f540f5d031d40a05028146460a20ea89ec101b20955e8a4d17513d82136416750407a954e893bee823ff8c3ecea93d9a28b21e7b3aa2db65104060367564671184a3202892ac57426130946024ab34c8c75135938928e34e30573238e4c9449c4e44945135928928a333cc92c958e55fe459d494516d924c755c8930aa8a28a32345180bd19511513da23b45145d698ec57555515450f1c555568a203d6555a2b3d5e62aac020ea01055b80622014c804020955e0081320540b202099082040a0c8d0410408d9c0a077e818aa4051502810750510510513d821364144144144f60b20a34ba090e9675a5968a2c876ecea89ad94410184d9d597d80caa701b6c066b01acc07ac8db6033580cd702b80f5019af07a3018fefe3359ae974b7d9ae230984a30125184ab15d0984a3012612acd3231d44d64a38d24a38e30573238e4c946039925a64928e243afc8b3a924c755c8930a65244a8ab40c4503194945106a22818a028165f7145086818435015492a229a7090e9e024c31940c88a0418cb3a83a828828828ea080d9059d4101a29345d4753dc50e084d9059d4101ea54fa24ebbb02f82131fbc61767549ecd16da30b6439f67547b6cacd1d59d5919aa8aa8a27b47595994f6880d1271d16da3aa2e9ec7e7183e5d5dd9ab0f3ab234559438794f6af6d5605fa27b95568acf52a7e53daadd6886912554cc65070c3a051d63289ed231984f6816466912a32818ca8cab1940c53d40c514056cc90da55c50955c64955c66332204191c6602aa2aa28c8d1d513da32b2890d14514506438757746aaa8ab086ff0eaac56e8345101eb2a28acf5297e13da0dd6032a9c06db019ac06b301eb23c580cd60335c0af02bea0335e0f46031f7fc66b35d2e96fb358a0314060375b62ba280c1598a08b23140603798a0301c28eeb6e36cb74d653d1820314060ea284dd6d8a030566280c1598a030751406ea8ca628fae93f5d05d041]:=by decide +kernel
theorem a13:Q 208 [0x1954e03c580cb2701acc9603d4acfc5968e59f966eb3815e057d4b2f28dc9f724dc0647b904e3178b0f8b11bc40f031d669d48140cc63aa3a8a7147514d02eea818a28ea2db4538a428a6ec0bf11c698ea34b45304071940c759d514ddd1c471c5469262b521c7671d8ec8203c763b3d8ec8642284c51426280e155d1d82282131450184de6280e114114114114061329fe1998a1374266b798a030566280c1d75761a6104270c21ff82e820a65244a8ca0620632818ca0528a3283e9a0628ca06028164a6f8a7a818a984354c0552486d53098c92838c930c66331964d71167580c0602ceb1965f60ea0a20a20a2080d9059d4101a20a20a27b059059d4101eb0a3a34ba084c874b3ad2cb45b68b21f7b3aa26b65668820301b3ab2332640512518ee9918e938931d25180928ab0f3c774c8cf512c9c9c4947149e2a38e903f3238c93e4a28b6c947139125147b64a28ea4a28c2f324b258f962f916752514716486c947224db0b1f84c25180930925cf496658c92b1e3a4c25181de470126121b81de2b79e92cc049863a83a58ae980922b15e4e11de2b205e524c22bd992892832506cbec90da26b2506cea4a34ccc90da0cd6486c964941930928a0e964a0c3602f92c86cd64dacbec985074b04b1705a60b3636416635f0406c957e080e9059861c164164d70c3c72e080d9d4101bee1472c3e966921e8c1239d9f1d3b36506832c1e935b2fb419ad935bee147a4d6ceac9adf72f38440008440248488750488f4008805048aba310a08510a2533ac5154885042885231d48a3a884109a64528567510820325108e2522486d529142a15329225465031031940c65029451941f4d031465030140b252bc5086818a984354c6552486d53098c92838c930c6622ceb1964d71167580b3ac6602ceb1964660ea0a20a20a27b0406c8288288289ec16416750407ac28e8d2e8243a59d6965a28b21efb3aa26b65104060367564660aff00c44028165f60504068167502821300802040815028a040a02081656605410205064682298150408d9cf47aa58d031540a05028100aff00022b0115df84a15382a000304300114f0c15180c8d08a780a8040e1b3371a0d000056f80010880456112c46d0455b81d801100a0a921e8c428214434949e82a4428528510a445657baa487a310821344300a159d4434d21e2bc98850ad422b61aa552854280417d80415de0188300a640a084c020081020540a280a020816566054100504530573a0810811ea96340c40a040a2a408256b82d305060b3a820364164109d20b20b3ac30f07782136416417da0c9e721e8e99990e966774b26b419ad941b2fb41b26b64d6084c06cb233]:=by decide +kernel
theorem a14:Q 224 [0x4309e13090dc04984f260f9260fc749860b9309a4c0f81be024c261301e0ff8e925ffc260ae980922ba4570c958ae0ae524cad995928d26b24bf764bef2692612f9e09f25124bdf24965924bd786564a2492ca65244a8cdb2d40c65445029451941cad03106a288a06294a0628435086a92656a125424bd788925e7c659d646633194ca489519b65a818a22814a28ca0e18740c41a8a22818a528184351421aa4941a8492f1d426224977f018cc65904105b4d9861d96410467a823375c0ae0b0596590597582cbac109d8c16c82cbb764165cfb23305971ec82d955b2eb559ed93d9ee4261303bc25981de1878c93098ab26588aacf64c26128c74984aae12ab8e9b0955c05926975e49a5cb9329b12392492c93692ab25125124164da892ab55a2c95586d7608cc66283682c82080c1198213198a0b2082eb041061141041141198b3369c20c25d383ac34b0590466cace5b6976f2dd2cb706e580de5ba596925d7cb63b6b6f4d2cd002e0b63b6974e25ba6c2882d8e8c9326dc2dc886db61a785b910ce16925c3825996da5cfcd35b2e96024972f006e5b15b74ccc07400b820463b6b6f5b01d84104394619d0807236b6c34f0c884722308490dcb6d2e3e06f4b2dc8cb0380da03d2c06d1993123cb402e5ba64603a005c105b1db697ad80ec28820863a19c88075a2d04679145b61a780385a08cf2230b492dfc42214ca489519b65a818ca6502ca5140506eb40c41a8a22816567140503145195492d35092a125c3c4492dfe03199233191406280c5018a03f45f45040628228a0301bcc50180e147f6671b99fa6b29e8c10180c1d4509fb8b14060acc501820359c0ae280c1d4501fa50b94c5859c847191fdf4110fc10402010a8c424981da09260778a20a0f4537605f03b04068b7700a159d40ed270b3845158a29bb02f81da08511b4996be822981dab03410b284c46f15181da10dd0ef1eda29a29a150a8140c51d51d4538a3a8a711c4a0f8ea2db45304271940c759d514dd817e6311463a8b6d24e28ea29ba5abcc7151a49907ea3b8d22f1d8ec8217c763b3d8ec7626c020102040815021020505b7805220140b25b3814101a059d40a084c04902cacc0a8165020504b4f4114c0a82046ce7a3d5042740c75028140a045018a03f45f4504062822fb8b8dc2cfeb6ca702f82030183a8a13f7171b2d7c15994cb570406b3815c50183a8a5a7fa50394c5859c83718ffdf41107c1041d414414414750426c82cea080d149a2ea3a9ee287641449ff7496084c82f18dd9d5262dba2273a30b64417675441176406747567564027]:=by decide +kernel
theorem a15:Q 240 [0x90cdf9208e424cd72440499099546512c82628a10d252242199f0cc78647c40888191192206491991148cbf49229229129432de042c490808882a494232102a229444204051001281202a44926579269249aaa25934924d329cd84da6c2633f46aa81a0b869309327d2422261319c852632898c92486c12d3c4c849248b74245a4925c3930361b325e13090d86c90dc0490db8c971c74984c25980930985c701bc74971c2613ec0491188e19e88e191f090db2b3251a4d6486d95993492c921b24361bc5928921b249249b494492437037821b0566cacfa6cf4c101a2098de1b29b3eb203e9c0ae080d9e98203441f4c67f406080fd04c5730fc378b0db6c361b44c276466ceacb3037090dc8086c90db8c971c74984c2612cc04985c701bc74971c26122b25915d22b867a2b82b84c21b35928921b24924985935928d26b259251a7164a24b264398fe4da4a2492eb21b643701bb21b80dd90dc56eca2ca2e86d90db21b76d75c6eb8dd0dfaa983f6a36a28aac020acc020c7700c0d80502ccad32010082637802040b29902a05901040b23302a642082140a821250ac0a182e8140a5eb2e36437d380dc3701bb2030df4d94590d90c366b65661b6436ca0c86e3d1fba371fa1bf55301d072b0d9ac366b0da0c36886fd65c6c86fa701b86e03764061be9b28b21b2186cd6cacc36c86d94190dc7037fba371fa1bf552ffd072b0d9ad061b44360c670010dacc0200ac46b9753a2540034acc020208521cec42886105090d96210406a92198be01443008ae9f54221429405708845610ae942aa52462ba4856a736cb50b1445029450141bed43106a288a06280aa6240ba2ba5422b50571115989e43311e10c19dc8610c19dc6486b39210e320c3f001008102e5d4e8950008040410a439d88510c210360150b261b884101aa5935805042885040bb2110c0a52854ea5037098486e121b7192e39e92cc04984c26134b8f472125c70966024c24362b15d33d15c25915d22b8486d135924a24925f3932b26124364b24924a24b3037098486e121b7192e39e92cc04984c26134b8f472125c70966024c24362b15d33d15e4e12c8ae90d985e2b84d2486d135921b44924bdf26564c24978e4928934b23348a489911562a818a22814a280ab2340c5545114092a529d8a288aa4945224a2596603118882338ca26b922319]:=by decide +kernel
theorem a16:Q 256 [0x10416d3559adecb20b233046608cd670ff830ffb2c82cc6ce09a9ec830ff9a5e0b6416cbac16693b20b559ecf6caad965975b2eb19d6e4261303bc255703b9adf1926132c4498ab26130ffc24373d26130ffc351c986c3ff090dc059269329b123926928aac9649b496495586d764cac80c95586fa64da1b24925564aae53dc0dc0d9b938ab2607781b255703b9adf0364b8e2ac995c701bc0556eb26128c261309661a7e4a0e326ab09849a4b269a3e4aacd85dc945125564a0c925125925125564a0d566b3928325564a0d97592ab94f6043fe000000d800921008542d009082108010402230d1240d5f08140d5708181980400084046487fe482390987fe224362024c44faa22e128a08450868250d378a48782082b12484352329032231031332484389d028a6a7814022ea01175028170ec0a8d47028040a0100808234fc0005108b33c88052201008140a0ea21040680a8d3700100510e20602e618405548140a4930ff9269249ae3249361ff04a30d0d8241349c6ca0969926aa2040984a0c490f22259921f126004a24969924930bb92492912492f1d131948126324a0498c924929064e442289a5e1108b088455879c224aa114a8457a11000242082444289ac2209c5141048895a08a0ca29110a30bba2514512d364669124369141b48a69cb6d349e06f46e5b919607010d80f4b2d2624796805c0de985942701d09347e082d8edb4bc2c07614410432564dac8cf2201d68b4119e4516d92cb4f0070b7223222d24bbf1088557514513dc05f20ba3aa3017a32b28ea7b44d1746168ea8a2d3b4168ab035426aab2ca683caaca3344f6ab3d9ee544168a468ba4914994b6507610ee209245283b01054a8687840c4120c840a88243048cffd8a03b4a9412492289a0e9156348c56231548c55028eb156914a2aa28aa92a88a05135e2a233fe206288a049451d5128a2b22837114546544633116758cc4632aba8a28eb017c1de8ea8c05e8eb2b28accf6899ee8ea8ea8a266f997f29ed15646ac8d556532be554c9755bad13daad194f63355a3d35514514602f451d602f83bd1d6546544f6899de8a28eaec0be66b996f2a2aaa89ed581ca653caaaad194668b6e501aad768b6cf6ab44159acc36086c16566db65b6080d1069059059019ae0570406c80cd702b82c83ed3e80c101fa090e90d9ae93586e944c9f6466ceacb2919ee92452452c7150cef810ee24914202220a91126102a19cea25110815004800b1118480ed2]:=by decide +kernel
theorem a17:Q 272 [0x28a79f8140a051607f028a03008a33d1b02a3cdc0a0102800500e00100014422ccd61604f0001d8a05067607691c9b3c7cef700844020762ea0504660762b6c1b2e0602e618405548140bb1e5fa6b66b76d877b46f68ded1b3c9f0c728e6b60c28406c730f63c7c404f17984bdf30b718eed0278d891b1c6f79b8e3095e39860202e10e3986b0af661e028a7878140a05028171e0fa368eff0530081d8b19f814009360020002884599e14e8f3bdc23bbc014100510e16d001d5e00ec0a21393ce170257986119fe395481459981403b9c0001dbe0020457e23081705ab08d8008420c21001390da26c040e02840e109b1e303b5c21a45ee2b132204205a04ac48767c90ec792d24470944429930984a919fc96c04a2098a1d7f093adc4066b6010182d52560024eaf27015a88de7114ae4f6252292495c00ea7000074f8008074b85846c205c168008420c21006030808081c21410c0e8f1b0240ac084010816875d3a1c3a1d00bba849876229d488751cfe1d000488415a13a2177471d47509d44200a759d44388ed26101da09d10c744767a8509d5ea755249273b9269249a737a25934924d399e1369269cbf09b4d8486d1b6358d96034170984a0ce574727e80e4784cc48a4c64925060969e04b4f1249248272248b4924bf704e449169249c7e4932b265b69c6f037a596eb6538be021b19e965a49c4f2d00b8e86db7a6165833e03a005c105b1db6978e1f80ec70b8383c474431d168233c8db4b0d3c2d69887223222d24e0710db2b10a65937fd329169925c6998caacdf740b23388aacf6816467156994a28caad768180aaf540c51940b2fb24def89b46f3c051bbf14654ac969922928936924c64985de3311663208ce32c97df018cb3ac64119c65159c663208cc666eb8203151608ced80dc119b26e7823305d608cc5059041758208208cc1098ce19fb4dc704dbf04504662cada76b4ed04676c2eecb3a823364db7046608cc34da66d780d845869844166d380d926cf869af434d58c26c378b0002c2b184104d310b4e09f06cb8363e202b4c6680a9a62564b4c229a6214609f2510ca69925efa045aa94d34d369cad52a8ed53da3aaa8c2d5f1a22da8b6e06ac0d1d551da4d1361ed1516daa7b56460b75ab035646a8b28b031982d5155325c165cfaa6926a24a26926b0c935561f8c947138954d44944dc7124d57181fcd7f27121b35544f66aa6aa89ecd555919aab35535534d54d55581e372b29a6e14d71e14d94d71aa6972e6badb6da2ea26b3da27b54061b751551751d5d01a3aba1b80ddd85d45b6e80d161c3ec2e86cd689ae119a2db0de2d145185100d8700005300026bf8402160b40420c21012620190402070450c0d77081048323c0021011]:=by decide +kernel
theorem a18:Q 288 [0x1269a19998609f8c882588892e9a6967a4c12c405c4d34ba53556ab189c25c88072a1924162504079194f795949c2512a50ffa492d1494204243d081882082a5041040242091040101027401491492052740a2a03e05008ba8045d40a2c0c0b8778769017028040a01008080040005108b33c8815201e01008140a0ea21040791003a01005108adb006498a21cc3080aa9028174b2dc8cb0380da33d2cb493f9e5a0171db4fafdb0b284e03a26c02e08ec76da5e1603b0a208e8b63a4dac8cf0a2d04679145b61a783208b7223222d24c2716db2b16e965b85942701b75d2cb402e5a0172d00b88da7bd2e8de16509c043603d2c4d86f160170360171d0db6e221bc2c07614411d109b5919e1403910d3c19046191048b44a803ca133e7e19fb4672da7ff82cf873fdc1769fdf69ee0373d7cf3fb46729e5e7879dce7679d4f69d0e0bb4e7738dcdff375e50982dd72c0c166d7ca0b5dbac17282e5341c1665782cbb705ed95866791d2c27cfe0dec29c30d2e3d5f23a5d6ec7838246444b8d94e6f38bf2a017955647a5d29a72fe9402f2b2c3cf959402f0941632a32a0d12895545509cce19f47555157c688a88a8c0d501da33547676fa274fda2f28ab035606a9ed5918a3394f701bc50eac8e06a9b4eacb28aac3ce0b565541701baabb2493f9c934924d5512c9a4c24366c24fa746aa8d0682e13093d9d240fdf44c26328988e4293192490d9234849309169209c89249fae4932b24d24d54f97a59289a49a7c792682cfcf3e1c90d9a49a49ede7a79e6e4a269e4e77fc57e49a0b3f1e07f3a5c939fcd24d399d566fb9aa9a72fa27b3653efc066aacd54d367cd34166ca6aad5669a69aab34166983e682cd3ede5879cd307d166975e6a7562818ea3aa80a2a2063b6cad3ae9f5e9d88a763a8d2d3b114ec3e9d3b1445452d51d40b7606fc54c477945514e3b23b3d774713722b3d8ec305f43a5cac333c2cb01be9613e7f4ba1d29a7cbe945391961e7c7a3e176d9360919110e44d96c7067e544a0c19f955602fd802f0c25cacb017805e1282c4395195129a6078865958845201615a7c60105acc5201669f1e016816433e1c02d10c5a0b80dc020100144a085aa9169b2aad760140b47500a05b2eb10ab01bab19a8205b281625344a816697fe84a8168160b3dfd02c172b54cb6d3ddf4b2dc8cb038086c07a596927b7cb402e3a1b6de985960cf80e801705b30b01d8510474431d26d646785168233c8a2db0d3c19044391191169264f886d2e9c42ef27b45d45b6a84d154f677615606f45d4697017c82ee80d176de5d8696eb0e66e84d161cce13afe1774683a5bee19f44d70c13e8c3a8ce144d7b1ebfb2c9bd8f57185da59add8f4fc31ca3d8f471a0d8e61e40ed6e29278438e395ce1f180b8e61ed8e8f048c7238438e4461b1c70af661e]:=by decide +kernel
theorem a19:Q 304 [0x490ef492293291294439d09e842c492968082a494102a32152005100025124a9090150a5248a286fa452a9925548c455435d231154f68147592a6528a22ac0d4050314450289ae288180a1628caa4945128a4613112437223118ca26b80c66220eb194567198c8145433c014022ea00b0361218e00142a2804020200100014422cce22014c81500002081442008e8163a10155205028085f8010b700500100a606210400140086108028008828001000b84300408092780a020860056000aa4d5455a5a2aea8c2e569a2bb91ab2349c48e8abaa4d0af91a11e83ba4e54553dc8e5059b5f2ab2387fcd2f5655657582e0cf5dd6e519ab0379ed057b1aa6926926b0c935561d2c944d44947138954d571c624724d571519a8e2853aa843a0de4e24d55535535556478d367f1aa9b0ff9ba535c66a2a9ecd4553de94d059ae3574a6d8d56ebd29ae347a669b8e3123e38e38e2a3c71c6247c562a8c5158a2b17708f1410c4578e4f6212c5097c457b2c724cd8fc4578c2ef243e22bc72690331427e48718a4456837100718e88d7a2b15814542bc0a01175008ba814581814585e1de1da429c0ec0205008ba8040a0140020002884599e151d40a909f008040a05075108203c2a205484b874020502830b108adb0061443946901daa40a05046633423c1018b0316168c0dd85a2843830b05d608cc581828820c8c10410466084c670cfa30b1507f741141858b02fa288368cc599a2db65116168985e08cc119a483ba492f520de94f4206252509a7104105484102120024120ce8285dd490e4a15a0136902020be9029209e924834910566b3415c10dfa1b81facf4c164d6034410d82c82cf4c16406080d104371bf41f406080d04f4d86c361b3586db68dac9ad959b2cb2336755526a84fc70cfa3aaa8ab4b465b513dc8d26134755504775140fed95105bad509ca335646a9ee472cb2aa0b5655416aaa8aa1399c33e8eaaa2ad2d115115191aa03b466a8edd45037b4545581ab0354f6ac8c501cb01baa0391ab23565945561e705ab2aab305aa0208e00440440007600bb200008800508610803b00108500008e108028080c0002e10ac3620000207e0001037001020402940b4004400010800008040808840810803040bc6082000840441045159827d9041046608cc11980c5061ffb59041198280f820cb282d76eb04566505d729ec1959641198233]:=by decide +kernel
theorem a20:Q 320 [0x9256e924abc20525e88d45128c84084088820a940108240854a50250861245e919742b4924920520404a9c000253e002014c005297080453c207f00100218610800403251e10081c21410081081c2108b3815800420228f9287863d27fd1bd1bd03fe4527781e063633c937c6e07fc2c6d16933a4bf9160a7a37b61525709e0726f249e1247c30893f30d23f48df0b85c9bc2848bc67443a56913a43f9100eb47208cf30d16d8419f205e01c7478841e730cd7785dc61c999e6278844201052170080402120f00c481c029900a059598141933c00d3099082040a8102833b01200828102a3fe1040885040c457d030868140a0419da04144fc547de36747bc5018a03164cf479d1df15168eba39e2a2c1598a8b1454da38e8df828dba35e08a0ca4e2ccd1a7467d362828cb82284c19d8b2b463d18704e8f07945fe46705360f2663988e0cec1e6445de482390945bc404984c84caa32096982628a10c24a4404459e22bf0568440c84351032492332220105157001004453c244205940b3a814001321040815020101200828102a08204428108a38289fa08184340c450281008ba8045d40a0596815225e05008140201012008000ec599c440291008141d40ec101a0000410281d8023a058e8405461f8140a01175008ba8140aad03b0084d8040a01088b23008ba8045018140abd43b008f40205088b1100a44020507500a00004100011d102080175146628b68ec1445d137045164603b60628cd0ef437c5d41433c675b175b45050bf04663304549da0da7438368368265f820804020502808004000502c440a9100804020ea0502af40a3d028040a0115000020801b004740b0202a0054912f4922922912821624a08084121ee4a511422210aa221020288009440541254a49148a514447d405127445d7b14487f92aa4621ceaa1ae919ea27b42a2038863ca7b48c5140514e336c44a9eab61273fc26480c76033d8efb20041d4020ea0100805806223e0140b288b80532010a8065aac0c029100a059d40a080c049040b28102a48216a045b020610d040a041443d0281028a8838045d4022ea0502c0d81521fe05008140201010008022201488040a0ea21040680001040a21004740b1d080aa90281477cc8c760354070caeaa87bca2ab080e101c30bb08bcc22c2e9ae109d26b8406ec22c2284c270c22bba315d]:=by decide +kernel
theorem a21:Q 336 [0xebad6c1d5149f8d17513d82136410407aa3ac0eb60eacbac1d591983aa29c3a6deec8e1695ba17e9b05146d3b3ed459459459441d75ad83aa20a20a27b059059075440693817d181bbaa27b075640608cc101ea8a6fee82957a16e9b04068a369d8f6a2ca2ca2b3665688a03018a0314070cbe94c11411450180de6280e117d141598a08be80cd6f3140608cc501d30a6cf49af474c3ec2e9d7e0820270e0004029809bf80280a8053c71410001000a004308401400424ddc20124f0146140000b842104805ce108c456000114536f0885414c2a1125588a5422a5140b854054209508244428a6ce057466126be3b082e4424a28841222124224eafc8921b4922a954a0d80402134700c4cbc029900a0591980411980026520810281419d809004140815041021287051f740885dd040c45030c5740a050208cd020ea010086984bfd3212d74c80502c8cc020ea990283067804020360a6995ea64028164060504060504048020a08208110c7831b3a0820622a24814083a820b4d357652ef4d3d9059198348f83067acda60b295b823319b20a0ee81fb2753b2334a9d27f485d1ef64d8765a6cc6ce8bb9ed9337d965975b28ab8ceb60268e000014c9c2010b05a02106108100c860937840e416099f840e099be108240ac002d0119132f92264f0404990995464944b2228a257e944c7d48908933c475e42ef2440c42206466421c9233223213094bde12ca62e977cf4984cb1126258e4c2612ccf530f81fe33693106f84fb0a649d2e4ca94ba4be903a39e49afe4924c3fe4a24b24da4b2486c99590192ab81fe07f26d0d92492ab2514f94f60260e002025fe0002040214004041008100108102101000084000609278c1040000800a6532a07f4c9297ba6632ab4bbd33156998c86d768165d6949120598ca0648a28ca491d946de32a17725464946324a0e28ca463319652e78cc6632cbae32cea025be002025ae0002240214004001008100108102108000420003046bc609200004004020a59e0100829806258e014c80502c80c0208cc001321040804048020a040a82081091f828d3a04428206228184340a050208cd020ea2f30678a2c22a57e282283a8a13145861079841141198a03845069142613a61061075852379da33e0c20cec86b3]:=by decide +kernel
theorem a22:Q 352 [0x8ba8045d40a05c3bc3b4a2781d8040a011750280b004000762ccd279e01008040a0ea076080f0a8808800503b006140ef28c203b46338140a01175008ba8140a8760760103b008140211160601175028a03028157b8760105300814222a843c020100804038544044000018518208017550beb62a8be28a3b1d82a0ba8ae08a2c0c069f7a78e2ea0ccee28cc1198ba8ee070349a70e9b7822822a4d04704f2f3c3c51d8268b8a67b8208045d402051542f028080040000a93e70080402010e83a8140b8778761260a601028745c2aa02a0001b00614644208360509289e92452452c7108771248a82021049fba89dfa111081894442054402511d01962234076824a94922a139ed22945141f50150fd41743b8a24ffe27bf123a76e9189344f68547589c7a464a91c514625614d14d43781fe28b153dc4770f273bff6324163b0191b8efb20045d4022ea051542f028140b877876942703b0081527ae01008040a0ea2104060200100014422ccf0aa80a8005108030a21cc3080ed5205028041d4020ea0100849849c507c7a816541700a640313af48a051d4029900a059d40a080c028a4aa00a08102a48200a4988dc09270868205020a81e81408145501c022ea01175028170ef0ed27fe07601028045d4020601260049cf80402010283a884101e151011000a210061443986101daa40a051df3031d80d5018ee561aa9fbca2ab080e66f384070c2c3869e61161a539784062cee109b0cd66b8614d9c586184561ccc5a524fbd249f3a5ea58e2a27be8449843b8924f5d4101082a421625390a95024d7c042a000588ac24a90901da14a493cf843d3c75ea45af7151e28b89dfc48e9dbaf6231239ed03eeb03691694513af5014e9f540c5209754a73e9cbe28a893771dc050a83f8ce29caa7142e28a1dc3c5ceefcc3c617780c904bc2199ce62fc06332097075843456708739008333b804020105305389c7805320140b2030082330004c84102014081419d809202a040a8102a084bde0a041e3e09deea910a08108a0610d02814082334083a820a29344f6ea3a82136410407aa29376470b641641891dd47549d03f0ff9dceca4e1ff46d4598d9da6bb64668eaca32130956128aa7b8e928c474d112647512518ea2db26698c48f09463a4a32247d15fec4987fc9d6921b25147525144f7bd2436486d1261ff2557a524368e2c9240ec7740f81d81d81d8447723008ef5c3bc3b51238298f446c0028ec2601c024c00076211de0c0a05c8801d004221484f844020503b07510a26bc526063b5c0ef30c2104baa44221]:=by decide +kernel
theorem a23:Q 368 [0x13289ed2294974892aa662ad231955a51455a80aadd6818a26628a02a07f8a204951956c24fa784c9018cc063319663319075d6b60ea880c76034606eb6d13d83a8a030406080f544144f60a3a8228228203d61474476e829838ec5051445b4545b6ca22a2ca2884c1d513d83a8aeb07514660ea88ed13dba8ea08a083aea88edd052ff1d8a0a288b68a8b288a8b28aaa0faa8aa6b45b6aa297ba23f0a2c345535a38355184f8f858703bab0aed580dd580bcf7077ab017c301bc0efa35603780be15615606f80bd48f81dd591a82e7b3d9ef583bd2ef445d77ad2e967bf1c13e7c3aefc66b7c05ebb80bd771979ee39783be1873d80c0701b80fa6a4780d6702bc72fa8ccd6a079ad666b01a5ce887c0dfa359e8e467bf9ae057359ace6b759ac1d75ad83aa20307544f60ea89ec1d450182030407aa20a20a3a8228228203d61474476e8296fa6c5051459b454594594566ca23b0983aa30307565d60ea28cc1d511da2ea3a822820ebaa23b7414b5d362828a2cda2a2ca2ca2ca213099ee17ac1dfa8cc67abcde703501f5d52cf441c67ac8e46eb3ddc6703759ec667b75eaaa28a28eb017c1de8a3ac05f077a3aaad1453ff4514757605f4b1d0ff95155544f6ac0e53dbe555568ca3345b7280d56bb45b67b55a20acd661b04360820301a2086c16416407d3815c16407d3815c101b20fa9fbfa0b20329b2d2bf43dc361b64d61b35a27b3b2ca3ab3a8a1309c33eaccc501aa6b14260bec5018a13d5515514114109eaa8a08a08cc504555514515595505581bc10557554513da3aa323445b513db6c770381a28b4ed1515646a8b28aaa3aab2314672eaa43a8ee28cd16d9ee28787fd115105ab21b0946224ab0945591c474d11c5144984a31d26686ab0d562b8dc6928c549451d62aac3cfa58ca8fea37e9490da3d3249c2928e149949451249028aa438140a05028a13008a03d281528fe050282bb0e8adb000a01c00200a01028845998140ab0a00143a0503bc8eb53205028233088adb0d3019c8817220d5f408155205165605175075d547707514260ea89edd6da27b0750546f0751414414410466083a8203d61471dba0a4c260820ea0c2ce8a2a338a2cad135b233141d515983a833b]:=by decide +kernel
theorem a24:Q 384 [0x4984c1d518183ab2eb07564660ea8a4d1751d756410407aa2a2bba084d34f44dd90514593fdd94594594756511550f0466cc0c119b2a8383a82eb07514565360bac104663307519da2820822820b4ed06d3fbc1b416416410466a8ed54616a9ed1d55f1a22da89ee06a8ed53d8ec269345347b4545591aa2ca28cd5879d53dab23146729ed4ff53dd5879e060b5455416acb6d53fe06f4b2dc8cb038086c67a59692a6fcb4320b5dc7436dbd30b284e03a005c0cc045b1db6978580ec204cfe3a218ee475a4b385168233c8a2db0d3c19c8887222dc88b49321c5b6cac42cea0ebaa9ee0ea8c8c1d513dbadb44f60eaca9ae0ea88289ec144165760b3a8203d614753bdd45269b059d4101a28a9ce8db2b44d6c8cd16754566ceac98feaba8a28c05e8ea8eb017c1de8eb2b28accf68a89e8a28eaea99e997a25f2a2aaa89ed581ca7f3caaaad194668f4e519aad768f4cf6ab44d24d24d44944d61926aac3f1928e2712a9b89a8e2ee249aae2a34c9c9c49aa9a6aa6aaac0f1ba535c66a26aaac8cd5513d9aaab23d29aab537d4d735c6a9a6e14d71e14d94d71aa69a12693533c14c0293d40253d4229391829e2a30934e829af440fe0149ea01001413a1049310a4d978a201488050205493075108203414474e8498f849310a38bc423f7d24f185dd249354aa514c159821b04360b2b36db2db0406883482c82c80cd702b820364d60a20fb4fa030407e8243a4366ba4d61ba513f5d919b3ab2caaa1faa8aa7b454c755180bd317449e145868ab4b454bf558709f9f0b0e0775615dab15bc307fc0ef197ab15bc05f0c0eeac56f017a91f03baa9174f6914918a22a3a8a98e8a7144ee2aa4622918ab48c95231286f1151d44f7130f512b8a8ea49c3f1e63244dc767b207f8ebb2249576969134988a8aa2a5fa4628954aa4663145524e28a229592a3efe4a9535546aa8eb8d86ab24967b0592cf5592426128c0ef017c44981de120b81de32f8c93098ab2612a5bc4498486e40fe4c2612ac3efcd8482e4a49a7db92692ab25125564a24aac924164aac96556032556ab249640a2a94e0502804501814501804519e8d815292e05008140028050008000a21166680000a05046607691ca5780402010081411981d820300602e618405463b8140a996549f4cab1a64971a662ad02c80e22ab3da05919c55a6528a2ad40557aa0628ca0597dc5015014938a328125a6a22ad84c64985de4663208ce33018cc64119c65159c66322a94e0eb6c0c119b2a4f83a8233758a2b29b05d6082083a8ced1410411410426d3b41b4faf06d05905931bc1198233]:=by decide +kernel
theorem a25:Q 400 [0xc00412a4fa0081010384a8008643008d475ca95a84ff139a027d2a5e8c601008068412a4e1034360140b67500a04029902a00b40b7184158c1a1046a491a7e8b21cac8709fb0ce643025c87c90cc6203f006080000082718000c1005806aa00546480a8d3745d3cd30fbd27321810f4c74f498c98486e121b84c26130994d2612c9a1b361a69248a4921b2496436492c924ca4921b2490db24936b3aaa8be4b6ac4d5e5589aa6381dfb692497a94f504a046a49042588b9cc958ae1079139138639db8a7aa2f420bd9a28820a7ba08fd08613d101f447411136084d134bd1e792da3134626898da7db8948a492541041412081508b1c82d8e444c9898318edc51d42c5145318ea2db42c49391a3a8b11da16623bcb28e82138ec063b014dc80c901b4d27b79e4b76c25f69ce09725da6326121b80930984c68f09868b0124d059b0986c2556cea486c955820324364b24ca4b2ab249249649249649259347d17c96e07784be07739c0ee4b81df981dcc692412b1a525114b1842a8aa8b6d2586a12a0920222e732562b841e425f0e7006f8630060010124f20ae780a82010c31c02a3e02345d72a56a04fdcb5ca25a9a3c5cc006928102a080082055d40aa5081aa84a855005a06aa15c11a0b5502d028540a151a1e8b87984b70f2e184bc864b84c60248202a00265202a640a91023082a3e80a84f410189e821020840844d07460af82be587460d74662f460af6653fca8fedb6048c88da5db005e00bc15c6b8f09417802f1a0e1951a535c78d71e33fe3afa60afa60e7a682761c1af4c15f4ca7e3b818aa2f83a8ba82a8b8a3304662ea284c26e8ec1d52608a2e2c26e8a0a4fc608a08a1349a4c1401c11d82e82e820a2131da8be8c8ddd4575a6c6628cddd511da33381a3237454dbb02fc2d11da4dd4d5c762ba8a22da7ff8a8c2da688a8b4d1]:=by decide +kernel
theorem a26:Q 416 [0xbd5036a20bd08160c5036806d04145508d0de8522a27a203284e7b04751369d1e792da2ab7a209fa3136998e442224904b4d63430688089248ac424915509367c9e792d93c920bb92ab393132756000d8242698410642a0d88202aac6680a4da114ab08921b0ca48328116d8d17c96ec7cc0ee0b3d8f9b1c4ec7abcaafed85caec70c36db0570c31a68caaa32a29a6aa32b2c0c655509e970ca9b2e8b87984b70f30825f4c4e131d0c474308934d08d370365069a6c355c8234166a8aa34d8f458af91596c57c8ac15f15f22b898af56924129548a2aaea0429a6eca5c9201445ce64ac57083ce602af2273569d5145145014538a22a28ab501429aa1a6aca9b2c922b1db1c8e4067b6a2eda4df92dda63b4e683017ed979d3aa28ea1628a28a2a89ed0b1455a88d550b0d3565158ac063b019eaa0380a6e492036a2ede792ddaaa7da7341c36f698d32922544083146502c8ce328a51455a8a32818ca0597dc5224f514893d2a5f086812624f5098c9304bc41a1622cc05180b2338cc05919c651018ec574504504574760a4c1198a08ae8ee03f1451da6dd05d04119aa8e339cde7372dd25e738f9e1b719ce6e08cc66aa382283682cbac1056608213018a0b2082eb041041d41018cde768aa9b8208a08cc599b4ed06d075b6960b208cd95983a820348951451140b2338a7aa266280a549c90da84c26024c68f19664660319559adfc96e92739aac0bf55f2ab31aafb6a16f5145104014538a28802d0050b90345082b95904562aac8e4067a6afa2e1e612dc3cc273a404f865e7501fa8a2a858820a28aa16200b416572a0d5550828ac54032500c55501c055920009aae8b87984b70aa7f09ce9011e131802800d010a001401500203f080480c06012a6e916b945b885ce6a1b75ca31e170bb63861b0b85d876310a93e1b1770a01c28070ec61d880ff01708f0c4014d4f17916562c27e3b39814e01f8a63]:=by decide +kernel
theorem a27:Q 432 [0x8b2fc2612b2bc0498492e7a4cb192b27c74984d303bc65f0126121b81de2b79e9309863a83a58ad64780922b58fc579315ac6e2b84315c22bd9928341830e486d066b24364a0d064c24a283a5921b25061b35930a0e964c20408102a040a084d001240b3a81502c80c0a848afd24c2c3e850b03a11371d9ec76440a04140a04101b26ffb3cf25b825ce6c839ecabfec98c001040048a085410d1040a12840a12a124800003a916b945b5c927340e3a57dd18c02008101414004102cea054c842457e810b17a082062b2488140821340a04148164df7679e4b704b9cd9589d925b2638afc0362bf24620d041a6aa68345c69b01f9a0534d80ff014d06c34d8b07ec6cb8d371a6aa6e34d069aa9bde8b15f22b958ae04f15c4c560d78ad5ef1598c2c3e02c2e0559000002ca1302a000058014aac8c0a010aa3560f12e19248094de745d3cd32ba6107899ce9579e931e581f6170bb1b861b0b280f0bb0c01786365540785128213c28072a6e944a0bc0178dc0d00ddf45d3cd32ba613f619ce9069e93182aff82afb82830592582036416750427482c82c9ae1878e5c19db20b3a82037dc28e8357bc87a3a55e721d2439dd3b3419ad066b41a0d07aa0e66c9ad9359ad919eaceb4b6406e8ae8a08a1304574760a4c1198a08aeab8e2ab7e28ed36ea6dd041018ccdd719f3c96e2673569c963331a7561558820a28aa14202a0a1a30d154a8052bbe014ac9200e315162f2296c5e6139ab3e4b14c6010040050500104c840b23302a122bf410215d742440c56448140a04101b26e7b3cf25b825ce6c92d9573d931e2ae39388a48a6926aa4c57f8e24d155099a29a69a6e94dc69b01f9a2e94d14d555c6ab5f8dc6ab8d571ae3371d170f30cae1813e189ab0e4b84c795bfd95b7c2ec6e186c2ca13c2ec3005e18d95591e14039534d56bc4a0b00bc69a69a04a6dfa2e9e6995d309fc4ce74aaff498c1569c1567c14182c92c101b20b2acb8213a4164164d70c3c72e0ced905919833b7dab1e83561c87a3a557f21d2439dd3b3419ad066b41a0d0704fa0e96c9ad97d9ae14765f6fb867d919c53d51049b092734b5069a0926124f2abea86861da6c2610ee26e3b3d808063ad336bda7cf25b69f20bf829ed389b4f57128036a2c368ae91541049577092b24020458e416c7239241471131ab]:=by decide +kernel
theorem a28:Q 448 [0x904e8101080000a06190402473fae5415ea13f9ca39a25a5dbe08a28ea04b4c284a2a136a4ba785cdf159707523b226e489b92493d927a49cee4f3c96c9e4939920ff92b7b93ab88451475204b4c42515090da8172fc5611a922064762064754963913724f6492491d24e6f279e4b64aece49cc907dc95bbc931c81440969884a2895d1c2e4f0d510322b249248ac93d849cce4f3c96c9e493992baf924b27572048121b04c26d4b9f810d110324892927a49cbe4f3c96c9e4939924b257572756ba7a817472573fc48069aa9b8d971a69a6834d94d40b869a0bc85364a10a6c5bfd1b2c78d94dc6aa69b8d341a6b8ce57458af91596c57c8ace62b079c56b6f8acc6b9bae5eb93923124d34d355341a2e34d059a6ae3e69a6ae2f8d34d869b170fd8d94d34dc69ae3069ae3393d162be4570738ae04f15f22b077c56b6b8af56924024aa52511459dc215455408166e362e1f0d49288b9cc958ae1079cc39c5b3e6ad70748478946aab1b2e34d8b7fe429b1546c554ca534d976365869b8d12e3400723a2c57c8ae562b84fc57c8ace62b075c57ab8b7bc2612b77c0498492e7a4cb192b73c74984d303bc65f0126121b81de2b79e9309863a83a58ad6df80922b5b5c57938b678ae10c5708af664a0d97d921b419ac941a0f524368335921b25068326125141ea486c94186cd64c28930a0e964c314750b144ec45398c75185a16249cb54453c56b742cc56a7cb43e45389b91d4dc9eda71bdbcf25bb79b4e6b2f92edd5a7544544ec4ec4530628ea30b42c52d514550b315a7f2cff914e2b1580c76033d5606f89b913724f6d38bede792ddab63da73595c97698e40a204b4c1309b52d5e169786a9249249e9271393cf25b27924e6492c95afc9d5e2b5b9269293355c453495abf1c486cd34d54d14d374a6e34d355571ab37e35c6ac06e6aa6aaac0f0a6acef8535c6ac0dfa5374a6e35c670fa2e1e612dc3cc273591c97098f15a9c9c49349c569f25697c7121b35534d34d54dd29b8d355560669ab479b9594d35554dc6accf8d71e35c670ba2e1e61839e1813e1e563f25c3ab5a1d259ff128d556365c69b1677c85362aa1a81669ab37e34d599e1a69a69a69a707a2c57c8ae562b84fc57c8ace62b58dc57ab]:=by decide +kernel
theorem a29:Q 464 [0x492014601c2154554085525106d8994937212a40088b92b9c8ae1079cc39c0a3e6ae48a284afeea2b0946425198404dc0905926882592248945932b15c20e4f24f249cc90a1c9d5c9045095f3c4066b61220200241649a2205888111248945932b15c20e4f249cc90afc9e49d5a49009300e94944517af502176d2534dc90a9095048540445ce64ac57083c5ffe1ce04ef0c722894257f7509451269a69a6c5e5c1b22cef245648ac927b2484a2c9e4565b279257ef24e6484de4ead2fcea133d42c5144befc5155f5cf6858a2f9ea235536586cabd39a0b469b2c5ebd501c562cee084e4b018be3aa038aabc80b920275ba2f9e792daf7ebdbc4ce615784cfc98d24804954a4a228bd7842c085db294d37212a41088b9cc958ae1079cc89c097e6ae451224984ca8224d4a9b8d34d917a7522922c1f2402504c5be4fcc57f32620f2792654724257264d74bcfa9a28820927255254016802d059594268d970941684ba4abcba1158b87c0253abe2dfa7e74fce9883f9e69093e9935f1c4126834160d341a1043212a496841f420fa107dce98df054e2b841f49af8631674614618cc4018ec8503098eb9e3a03a9c720b639073091c9635639c862a2ce8c2811018ed9018e560066744c72effa03a7c720b6178f07308fc960c639881a90a19b21d2fc96f93992d787d5f38dcc9349c577f251c49a193890d9a69aaab03355355374a6e34d54d54d355c6e35c66aa0b819aa9ab8b9b95171ae33a3d170f3096e1e61839c23725c3ab90448121b109451200356110302b102245644a280c44a2c9e4565b27924e64aeee4845e4eac14c0b820000014d61e802361d08a7e80c029820014471b8d819463229a03b4e9d0eef2ec15e9384fdde5d39844e4b]:=by decide +kernel
theorem a30:Q 480 [0x2862324d26871120d05840d86ca8d06834dc69aa834d80fc1a6c07f02a69a21b29a154b2ca7a78ba2c57c8acb62be457131585ee2b61dc57abc6e649a4e249a4d0c9c486cd34d54d34dd29b8d34d14d355c6e365355371b81355c6832f7cbdf0cbdf0d28f0cbdf0c4e6af9abe1d5e61bf6c2ec69230d95db1b84b86186142a6aa34a32bb03550204f813e1813e1813e1813e189d31dbc335fedb6388c328f0ef0ef6093c40b8651e23bb9c83f8307f80ec5d8baee1979f1946b9bad4f80547c53c3c5e45839c5813f9e42ef258babc71d8e11e971c46293db1c577fc7306e3630dd0478ae5eb4f8c0466b8c63c1f73a0e7d027ee730ce17392f6ac6182410b850d84f0982f182080c25cb938340025477fae541cea04fe7944b4c2fad5921b8486d584c44971cd11c5473184e223966c490d924938364e44924364e609c924527129324364abab1dc67eac15ead27eac09eac1ae16fc6be3b907d156d615d1613ed1515555646a8b067aa2aaaaa2ca2ab03611d51551553bdd173be6765b839e0f70b3c973b31860fc00c1b92982f0820c1380ac6158c2b1840d5421282d05416134253571f06ae2e10a8168540b3bbd1643e4865be7921858e43607c87ab0e8022410405088888414a1035508204454212a5ea40db027c3027c3027c3cc302790e3b7875784588c28c26388026231493180b03b43988b9a0b29e83b9c720b6390738bdc96391abc8446a1850220263b2100303a16544731d01dbe3905b0c0b839e24b1c831eb9edb6c491860ded95c6ab84b86d95355c34a32a6aaac0f005e0a8b8d555c04a76ba2e1e612dc339fc3cd24b8756920127512a7a040145f9c2154754085db45e7e6390587d20043b3e73257cc20f39873814fcd5a4a7a14093a94f4486a9e842c514081786c82c2e90021d8f398c07f25b9cc39c25cd58000b821400000800d84825f7c041b04a49a2405ab519fa82bd4acd841d41ae8e68297]:=by decide +kernel
theorem a31:Q 496 [0x105010824a05228e8c894924a6ae1f4f20af82bcb720d787391afc635c984a31d261334f7162be3a4e24e293d34f4945a70b251249475a4e2437ad2722ce25994f9fe4b72f32f329cc39725cbab241334629c2c6a2534c92506c925127136924e264989243669f2fc96cde4de4d399a4b358cf37564a809d1240d44c651319c8526328904c909169249391869f1fc96cde4d399a4b358c73793757a60dc0742608ee1603b0a20d688e928b3ae145a080f0a1a648d6864127223220b3e1f92d82f9059cc3872582f905eac63a2c5d11e38e2c57e98e384788171c5d1188de2ba7ad6fa638dcf4c239eec708f1ebfb9c5bdcee71cc33725ed5e28458ba846b1c58afd16c681de3888c46e6561ae9a6ae7f808cd71cc715dff4c239eed8f57dce2de62ff738e619792f18e314f82342e8eb9fea1c90d3d3f92df3c9cc96c5beacd25278b15e49a8e2e9a4b14e4e24d35534d555c6e36554d44d44d374a6e34d44d55581e14d0de14d71a2bbd29b85371a7a3a2e12dc3cc3cc2730c9c97098e451284a2a121b449ab6d255a45bfe456456492592590004a2c9e4565b2589f27924e64863e4eaf61de770a3b09e3861b61de770ef1c40b8618bac378c346c761dc52773907c0bbd02e51ba03caafed88029e7e2f2296c5e626730c5c96298c0ec20280022076322100005900280012931808da142000a5b1607f169571682f4d9ce63fa53c531800007001042e0060c4b80950d84f402070623d600e3b008f375ca2dae6267344b4c43a31a58e38e22358bb8ec47788c708f1c6e790b4358eb9ac7161bf6326c62bf571f6c00ec63cbf73a57a04fdce89860e4bdab8350c50e2a18362bf068341a793f32b813f98992d87fd5e37324d27174914d54946864e24d34d5553d9a29aa9aae94dc69aa9aa9aa9aae371b29b01f9aae14d574a6ab85355c69e3e8b87984b70c25f0c4c2ff25c263]:=by decide +kernel
theorem a32:Q 512 [0x49801628a6e84100d85420950a50823554aaa03093610a083551860e34aa4854da2e1e6139c25b879101c970ead2482092a9494406a5197f085515502170d3212a40088b9cc65dc565b9cc39c0ffe6ad3ab1454750b145114e1b1544f6858a5aa235542c365cb2962b1580c56033d540713720324b607fb79e4b76b2df69cc3f725da6396cd2cc8c4d86c67a5a4c11d0db6c42ae99196071dd002e082d8edb4bcc5fc776619c411d10c749b57675b1f222d698cc34f065a621c88c88b49659c436cac42ec2dd46063b45d19a2e8a9bf1e2c585c8d175175191ba2ba2eae80e16f34476c0bbabc7a6c509ba034556f46db45d5135b4d1b754566d319e2d135c0a20486c225426d48011957110222060764892927a49fce4f3c96c9e4939924b2591727564a8224832be4a2632898ce42931944824992124e44934fcfe4b66f269ccd259aca39bc9bab8195f800100c69f8fccafe7c9cc96c9bead9574a08f128d552c6cb8d36329f90b14532171ac4bec6ca69b8d0b17e34007efc0fe2be4572b15fcc57c8ace62b258af56004000d8410a8018204490047dfae516d7249cd12d325eb572250924984a28086c40c40c00c4a48893edc982be0af2d9306b92732756492c9647c9254109343c746aa8d24d651e130964fd244b26eb984c65131125325e4c649c941b2492642498493692492c8f924f6c98c8bc26128c04984cf6d2631ae487be8b26128b19f23809309631e1309b63ac87d2d8b7621e024b0fec2fc5ef17878bb7b20f0c2192bafb2b1392892c7fb1eec77928a26b25567249659261251249649b51261639e964c29d514750b147544538a2a89ed0b14b5446aa8586ca6aca58eaa038ac74109c76033d54071372032406d45dbcf25bb58dfb4e61f3c36f698e5b34c8c07426d05c11d8edba616509c07400b820863b6d2f0b01da915c11d10e61936b233c28b41d7236d2c34f064110e46da58c8927ebda216751088c0a8a7e80c2141080a814d02fd0820534235e842369d0230846a3c4229a4934eeadd3ebdd82be0af2dbb06bba730f5e35f]:=by decide +kernel
theorem a33:Q 528 [0x62ceb926926aa4e20e22b39e4e24d34d34d055d4d17338e6e34d54d355355542669b8d55535535556078d571aa9b01f9a0e14d7182033653505f45c3cc25b86270b37e277891f098c1d4145d45dd5107514117509a20a20a27b045045d4101eb0a3a23b74166dd36284c101a3aa36da2ea89ad9459d51d5919a2034b659ddb0ef0dae790b80ed05b0ef210618e08238e44ac409e212fdcb04b0630020e8028430080000b03a00c4335e0040fc720b6212f07344b0631c80020e8028410086080000303a06219a700206e3905b0cdb839a258318e7335fb6ccd3e471c30db655581e54d57005e1b2b9518619535556079502e54d555c0d0102f45c3cc25b8673f860f7a497098d3292d220410832810ca29452541065020140b34bca28832999f10a072259640a8590331100a301888059d62289ac5cc006928102a080082040aa5081a12a15401681aa854d08d05aa8168142a052409d170f3096e1e5c309790c97098f0b85ceec71186c2e1dec3102e1b1770ec407f8502e1de2ee18a605db0c6363b005407c5e45958b3538ef9622f92c5318006002085d00501f8081c15410184a81a00090175ca95a9a9f1e5a25a667d18c407e00349501f84081500104e308102a06842505a142a0b09a0683650aa3416921502807a2c87c90cb6c3e590c44f21b32e433182980530b200002508003d00695509852aa00216944a0b032410b280ea2dde5d9a9e9f9bbcb74447a4c69138e11e38b31f90b3623bcb645393623bd8e11ec477b13b103bd8019007dcee773b9c7310dc97b560208a6104236b11da29ba03093610a0858a45d0936108de230c2369269215367ffa6ce69be792da6f910bc969bd5a48218a513610aa3aa042a9e80a0c30080a90021fef19879cf25b9cc39c86de6ac029a08361040460a68a7e80c2141080a84691f4211b4e811842351e2114d249a74fef7756ef3c96dde5d39884e4b]:=by decide +kernel
theorem a34:Q 544 [0x4010108102a080a0248147502a64210d408550422b1592440a05028104068148a2d1e792da324ba2d0ba30dbb26391051128050d020281b24124a2412c11020031024a2c9e4565b262648aee4c4c93193dbc2e173b8778e230d851d80f0ef3b8763102e1b11dba03c3b101fe140b8778faee1d880ff14c0b9dd8623b00542bc5e45958bf31df2c56f133c5318000c000400821708080a03f010384a80402010384a80340090a75ca95af9e3cb42b3a683d18c0201028176400a00c286c06054e3008141018040205c286c0a9c63d00814020500018548205160cac1f9a4f9643157c1e4131880fc00692a03f08102a00209c6102e3018150355084a0b42854161340d0a9b28551a0b42a42a0509f4590f92196d87cb21820e43681c8663101f803640020360094201c600205034a1005806800854695202a550978b7e9f9d30fbd318b90c54fa7e74c54ee8edd29822822badb1d825304662822bb02f8ee03f298a3bf7d05d098208cd08f19fcfe70fbc2e317151c4bf19c54e0100440505001b0826420591981509e8501f840895081033d5014902814508747e7f387dd18c5d114fd167fd98a9c51437eb20823304104378b15c7e823314114361b04360da3365905991c5bff387de4718bc05e297c8fe6eb8a9c407e00349501f84080da0016104e3081718cc0a81a0b02505a06894d942a8d05a05a42a5507f8b7c87f321c3eec38c5c8628f90d9f721c54e0a6014c0ab2000005942605528007a0052ab23028042aa5d28941632414a03b16fbbf377e74fcdd8c5dd145e98a9c00050826d0c30000a800060cf38a1c1924c0076675d20eeb945b513143c49f5134635ca88d428743084499cf41bf92dc4c50767be2663e524104820424924133be69a4a482025481019c788b85b9131589ff399138639ce679f6dbdd43c25c3b1b6d2e0cefe02e546cae34d02e565818c29a6aa34a6cb80b9556037419d174f3496e9839c4f7125e989d263]:=by decide +kernel
theorem a35:Q 560 [0x924500a0ed28a350e104d3f92944528884ea88840a0a20824121524834ee002d37ea0102041515054ba01008082693c208510b4cfe388805348e8b46e0150dad2f884101a08205368510c0a2edea110a485750a8503b00502a080945000140a80005006542a95028040a010a8c30090400a8b17915a5714b6e9cdd86dc531814004020408504000762804020200100014422cce2201488040a0ea21166682001040a211666008e8163a2ccc2548a05028b3349940244a5194a3210b100a00901525111f9cc84fc939c25c693e7321d7008a030081020040d8053acea010081500001402080208ea410288b83c8309fa4ce630792c1e41875c0f4000009d020005c304920004877ae572a13f87342f3a68fd43ae00f400004ec0801704000a84873ae572a13f8734d23a25a875c347e03a0102044b082a42a01008082a4866b08214431100a4443480d530ea8210a061428867a14a5431d4a942c285428102042040a80092059d42040a82080a8503b427a27a1d512050281450df479e4b689cd1177d168bd9318040102028280082059d42082080a820811028902080d2052450d7479e4b689cd168dd125b26305a2f0510510512582c82cea080d105105135c05f1cb82c82cea080d1a4874cec874c3ad33344d68c28387544d6cb3ab233d59d5919e030b861d81b0c761d802e43b180a16c051a0c3042fc7225639109fe27302e78875f0c2e100c3b000185c15d90180430146186085b8e4344e39109fe27304b10eb829802815628a2984100294c06054105e8412a6faa84d14d5018557a05408550269a31a924abba4ea2dde5d687c765b7626e89bfc98e230984a3098aa24a301475d3232930984ab094603a6464289ac9471c609784a38b41e8b3fecf7ccc39e928a389559f222ea486c9893c9c8a39925a6c8cf22cea486d1359283269]:=by decide +kernel
theorem a36:Q 576 [0x66e7f23a46fdb63861b2b95355ca8172bb057054518618654dc0d011af45c2dcbc3cc25b860f7a648f84c79b8fd9b87c8ed6b6ff861b2b2c0f2bb005e00bc31b2ab03ca8172a34a25058caca6b66f81a0232e8ba79a6574c20f073c1ef48cff498e1a76ddc93496dbdb672686daf934385bdb571d9a49a69ada79a6b68e69a2b67f0679aa9a69aa9a69ad9b9a29aab65f0334d059aaaa69ab8b9b29a68a6b64eac06e8c7a2f9e792dc1cf0738cee337b63ed8bf263cd87edb360f91c70c36d95560795355c01786cae546186540b95355541a0230e8b87984b70c1cf0c1ef492e131a0820544d88104005826bdd35be1040588bbce616e26738d5fc197e18e72820815136220820584826bbd359e9048029029445be730b71339c6bfe12e18e72d7bc0686bbc90686c2069aa9a68081a6e069a6aa6854d35ae70a1a6aa6854d08dc6e459d162be4565b15c25e2b898adaaf158cae2b3186b7c00d6b84d678450400563095b1c8c2aac610412a25428405059aa854d6b1c2350a9542a457d1643e4865b839e0f721b54e43193c86634d5fa4856a28a328184342a51441a8a328180a8486d5bc53d4818602a915a82b8c8adaaf21b54f2915c33d9087ee8e2321f6030184321cade0ea0a20a20a20b20b3a820344144144f60b20b3a8203d61474697746090e9675a5968a2caeeecea89ad959a28ebab3ab233000140005005c1000001003100044dc353e391c884fd1cc436e21d70281d803b580028013a0763d02e000000c3014548229802f22f22b52e2c27e3b398c4e4b161d7028ad4b8008145d401606c26a3c0028141008040400200028862205488040a0ea80001040a21004740a21080aa9028140040002010a20081010200ec608200244bd72b9509fc39a25a69dd43ae02085802f420010004504005cae5351ea13f87344b4d37a875d265004a5194a3210b10094012511279cc84fc939c25c6a1e7321d7]:=by decide +kernel
theorem a37:Q 592 [0x21cf80fc93493603f268701f9343061cf14d24d34d34d8d1cd3418d1c0668a69a6aa69a6b95e68a6ab01f84cd34d35554d94d5603f819a6ae2e6ca69a29b1c38203487d1704bf3c96e09789c12e387c12ee53f2630304000281d8b20f80937802000281da000145719c0c101535be0a42e0f2096e0e783dc707258263079c06c738ff964d81b1416717c018e570171cae6b5c241e3905b107b8727c6ff258318e5008271de41010800816138ae0241202a4e4bc481e730b7073c1ef0971c8f8639ce1dab03c8e575b8ab910e43e440b91c3b1dc83fb2bb171ff071df0176c12780b861861876e27e18802b8de2c99e2f2296e0e783dc6f7258a63719dc5f715c035c4f34d06820d371a01a2a340341a69ad638352a6814dcaa3fe8b15f22b2d8ae0e7158dce2b711c566315f23b1db87e3b703c7628ec763b49ce8f1b78add3c8de28ed263b15b8f14770b3b6eed878b7315268fba3df293f3c96e0e783dc6df25ca4e63d6ab038892ac4402e220588e1dcc88b8e106d824f0170c12786b46449c09005958b2678bc8b107c1cf07b82c96298f170ff1c71c511db80f8ec71c716f3f1c526e1bce8f8ab9bb7c7638e38ab8ab9b7fd894db6f6d9f1d8e85bf1970b8b85eab84fb1479d1dfe79e4b7073c1eee0fb82e36b92f931e45581c472b110882e071102c470ee6d8a23b184d82248170c091860d93b1200b0738a8b17914b72c1ce36792c5318703c00e038168a8009bc709baf0856ffdba70aa08208512b7eedf7a02d0db5f0a16f0aaa1a4854aa3ae8e7f3cf25b839e0f71b1c96df3b7bfc98f5aac0e239588936ab03888162387734c70b451b6093c05c30c30c89381200adeb8a8b17914b7073c1ee0b86dc531e45581c472b1125588805c470ee6d8c18222ec11c05c30c30c8938121b03b02f22a2c5e452dcb07b8d7e4b160d75526de7a2ece8e8b78e9395155555594172aa036d3d5955960cf565565551c745c13e5b839e0f7827f91a9c9704f98f377f91d1b7edb12461b2b9500bca8172bb1a8aa25c30c30ca9b81a0237e8b860e787984b70c1cf492e1318a2b76e2b75e282dd38a08b28a082c11411426da382c1833e5065b1ca0ca8dba2df65b839e0f71a7c96fbe5f663]:=by decide +kernel
theorem a38:Q 608 [0x602639d185022016db0a00c72b0038e544c730afa04a7c720b61d470731dfc960c639a1a06ba4e000b1a94bf25b84be264b74fcc7ce26aa49a4e26aa09171355c4a269389c71b9cc717463a87962ee1b6c30873d05b0c73a6fa07fdce2de84bf44c77725e31ba5e6ba4e01b0e79a0d041a6e340345468031a29a69a6b08e0d34d6b9c1a95340a6e5528f458af91596c5713158ede2b747c566315f38e38bb88b8ba1f88ee878ec71c717628f6de31b7e293c636fce6bc34fb1c47788ef149e23bce67ec4a74380ff1770b8bb99e7c59afc2e373d8a50e93fc49fcf25b893e12f893e263b392e24f31926aa4926aa0914935584a269389c4958827225dc36c48ef058904a0b604e95e81ff73a20fd097e899a4bc63c7100e3881dcc5158e31479b8e3b1c4d371c5397f34c4d571355c6e119ae3d8ec724efb9c5bd097e745f44c75f25e31e2e87938938e22ba0e4e24d34d54d355355ce6f9b8d34d355355c6e3653603f371ba5365c29ae355c27c6a4df03fc3cc25b860f786263ab92e131e45581c472b1125154071100b888162387736c511dc184d82248170c091860d93b1200b0738a8b17914b72c1ce3a792c531d0e0741c138455e1b08455fa2af735cd010c6d0dcff143a1c07e3204d0aa943194a685550f1a933a4bf17bf3c96e2f784be2f789c5ee4b8bddcf78bdcc649aa9269249aa824524d56128e271409c4e44ba06db0c09416c09ce77e45ee716f425fa266c36f8c66938a24a38c51e49aa928c55e4e24d54d54d34d54d571b8df4d8d1cd470a6a26aa6aba5371ba5355d29aae3525745c25b8612f879862639f92e131e739f23a36fdb6248c36572a68aa80f2a0179502e576341570970c30c32a6e0680927a2e189c3cc25b8612fa497098f6c1bc0e737f0b157e0e6be1b0b85d2e141a30ca9b1a39a1b128203d28074a19df341601d28074a6e1924745d25ba612fa62639b92e9e6931b99ee63924a06e34d54d46ca0634d355068a69aae355c6ec6ca31b2c371a69ae57a08dc0d48bd162be4572b15c20e2b84bc5713158e3e2b31d0dcbf24d2687b134d8d1cd34d371b29a69a69a6e34d551a6aa69a69a6ab8d94d35534dd8d35c6913a2c57c8acb62b84bc5713158e2e2b72dc5663]:=by decide +kernel
theorem a39:Q 624 [0x42080a0104a869c7748200a8ec3c8c9e16e32739c25c8c9e464f390082ec78008023b0e132102c80c020504001321040815020506760240105020541040874dc171bd022141031940c21a0502810750080204054081500104c840b20302a08208512a1250810aa8920502cc0fecf3c96d06736496cbafec98c02008100500104c840b2330820820421020a24814cbaeecc64f4b396e09739b24b6632766327046633a57c114060da0b2ebb8208cc104260314564105d6082083a820319bced141041141198a0369da0da0eb6c2ee0b208cd95983a8203000005005006c00000382a80000c439ce004c1c44c720b60e68960c639000028000000200a80c00c446de004bfc44c720b6269744b0631c8004020430737d241612840e0eb78246503fa2da39a898ac96b94635c81045194a58d44a455f1baf922064110323321297b925b899cc92592eb393c926327900081040804119809200804149041021cd705ba78103194102136ca5dec96e26731f9c96cf2c98d9e400001401400820000080280001886e7c0096f8757c720b60e68960c639000028180000a00a060062246f0025ae1d571c82d839a923c18c721d5700011208500aa40a001296420850088691f7c048022a040a8208510d2dcba044282a62321a50281408baaa698f9c00001401405861850000b00e6786e3c0495bae54ad420f1339a1e3d18d720008002802840000178200000802e01cc70dc38092af5ca753d16e267344b4635ce186c75cc6172c362020b3a5e06006c05cd7b84a9c720b6212f1131e1c960c639]:=by decide +kernel
theorem a40:Q 640 [0x28180000a00a00d8010d3891bc002a4d3d3c0eb945b899cd436e8c6b90a2cee404c50584c73a1e00c75ce0071ceffe813471c82d839889903e4b0631ce37324d27124d26864e071299a69aa9a69ba5370268a69a29a6e34d34d374a6e04d71aae13e54d0533f8cfe182be12dc26384e640bc6bf0c15f8bbfe4e24e2ee229b8a2ef7938934d35554f668a69b9d6f371a6aa6aa69b8dc6ca6aa6aaac0f4a6ab8535c6a80f4a6e371a99bc0ff0f3096e177de139901e4b84c6020818040420028dbc20150d381e904802903132f9cc2dc4ce70971dbf8639cc068741c01434ef7c8993f25b39c4c96edb98f90a28ca52e7144a455f1bff9208819199094c5c92dc4ce6492c9775c9e493193ca012514b98090a1a6fdd24902a261f3e70b71339c25c771e18e7cc46de003420820400584158c2080a6841014d08d46b9fe0b6fbd240b498fc0fe43f990cb7133990c96433190fe69041494441040b09046a725d2092903fce616c56738ef3c25c31ce4020081020541001040b3a8153210412a2541040856051028140a0526607f679e4b71339b2eefb24b64c7128a3309699309775d4514773e28ee3a909e54522f78df3c52480c9233233248cc8ca76fd24edba88160c51940c64f193c21a29451d6751465030150bb5eed3c512053701767df6a967bd45e1e32e9fb9eee47b7bf2942c9224f88c05d80c0602c8ce6cd135804000405908204020504001329040805020506760440105020541040873bc16f5d022106768206230860a05028107540833b41042080840040b08008d4e43a4810901520640ff3985b159ce12e3b2f0c7390304000160080002076800051401803ae62c83e1015020bb1e0c64e096e32739900e4b06327079]:=by decide +kernel
theorem a41:Q 656 [0x80204101502050104c8410205401681610950a25814793d0b17af48140a05945b3c90cb713e5b244bb26367b6924025634a4a228b7f842a8aa810bb692c37212a09011173992b15c20f212f8738447c31a44a8a32a20622818a7aa288180a0592a284c04955c8cc6633233018caad16832dc4ce683249d07ca0cc683ed8db4c30bb61de9863b0ef017078fc0db11de180406c13871c8958958f9e3cb043f831e032406146c3bc3017017078dc01b694d3461809b04dfc722561e471027e3cb04b063cf1fecf1bed83669230da5db0c01786365ca8171aae944ba51a53703650137745d3cd32ba610761f2e978be931cd1441050378370368201b4530b0eca61341e2751a1a7aea1241179f0114dbd1f9fcfe68c41e8c62e890eff38a9d2956d14412424180b82492498e4502e3e63e6220f918b821bc41afb60dcd09820995942704a0b836960c03704265460c4e04ca02b16fd3f357e6ac41eac62ea90cf4c54fb6983709820995942734b04a0b83132a3061006f0c4e04ca02b16fd3f35620f57e6ac62ea90bf4c54e0004c4106c2005f466102dc6106c20486c361024208905a492b16f90fe6ac41eac62ea922eafcc87153e789f6c1bd8d2461b4bb4b8600bc36970d29b2e18dc0d9404d7e2dfa7e74fce9883d8718bd2f0fd3153851800d2500da0800584138c271840d058430970951a0b481690ee5f71dcbee3b97dc7731b8ec90721bc2e439cbd7aa68a208292a92a0806d0595964684a0b43092092caf07808c5be8fce9f9a31dba318ba2427d31538298016400004a14a101e8034a14a0000b0325405280ecbeeecbeeecbef4ca8eecc6ee91ff4ce5e064324c0000401c746df10588d963a36fc826ae2263905b11320fc960c639]:=by decide +kernel
theorem a42:Q 672 [0xa09749626c825d4825d2b1421a80fd28a20d421a0dee754c5086a921bdbf8a2a2a487086a921b3ef1421c3caa7154e2c354c1590e10f1c9c21c8438667087087087087187bdaeabd9eab0dec7825debf5486f5bc3adcc074d243a486f57d30d30eb480dea7851d874ba4874bc5ef0b90e98757a7e909b0e999c2c3bb03f0eac39990f464386673386764319a0108202100102c20350d2a1a613d209005206271f3985b8bdf970971e978639db4ea4b15124dd88a05dd628ea29451151140c50150bba38924dd8a036eaa9c6097511504bc8bde3aa19127c8ea6e449f1980b3aaa4101ca6020ea0a293817d175107565760b3aaed10510513d82c82cea080f579a2f23ba0ba9ed13a6f504068a36b01f684d16db28b3aa3ab2334406924004954a4a200a3d1e10aa2a9454217690d37241209088b9cc958ae1079cc39c23be415e0500502ac00000145018150008000213d0e05028203029b86944a0b09202a0633f060af06574c20f05798c1398247382980281564530000052980c0a8003d002574a8a6a80c0a01028042a0df47a0649201d45bbcbaf3fa4cb6ec92ee91bfc98c0a00a05590000200a280c0a80001006574a95028040a01028c136064820014583c82f3bf25b899cc1235c131a4900125529288028b7f842a8aa515085db4961a6e485484a9009088b9cc958ae1079cc39c233e415e0500502ac00000145018150008000212f8e05028203029b86565783c4a0b02a4f37a02a063af060af06574cd8f057c1ae0cc5e0918e0a6014c06d6400002b2c8c2aa5000f400016151282c6482165797c0762df77e6efce9f9bb18bba45fd3153a4900125529288028bd7842a8f27842ed94a69a6e4254804222e732562b841e7322708b790578140140ab00000051406054002000084f33814dc32a2bcbe2505a795d015031d783057832ba66c782be0d706260915e0100408202a040a02099080a8102a081610150a2581440cb1a40a0502ca2d9e4865b899cd9229d931b3db9040a201026242210134dc6c0a442c8ac0245600645bfe484a2c9e4565b26264c4c9227c93193db]:=by decide +kernel
theorem a43:Q 688 [0x30b85db1c4618407f8502e176188170d88ed1183636c311d802a85e2cac5e45813c77cb273c96298c0180501f8081c0541042e080c2506801284ea56b95027e3cb44b4f9ba31a4024a468e846420546544a20102d035202a4a283f257204fc7970971f2f9cc318040206c800a347008141018140201c2fa006c01400061854820541706560c09e93e5938e4b07904c60018080fc2085d80ed00b0789c603bdb00024fbd72a56a04fc796899f4f8ba318100180a8080fc2081001a6ac25081c15406030172c00093e75ca7c9d16f1e5a265d3e1e8c600c0080fc24b05500b0941a005424f7d72a56a04fc7969f1f4f83a31880fc00692a03f08102a00209c61540b8c061540df421282d0a150584d0342a6ca154682d0a90a814f5d1643e4865b61f2c864c790deff2198c3e2e03e1e15031353e0e10548518a697bfc5202088610428869c1a21886999a218a5530eb8baea10d2f0fa0a1866621c4428574a87161aa5216142a8401188d407e1020540042351a3840c68e031167a023f420f1fa8d0a07701f84d01181d88fd17354360fd0a90a814f3d3c7825f9e4b704bf2e09725de0977b5f9318000c02085430182a0d35612840e12a1a600048b5ca2dae71e5a25bd3d9e8c64805834126b8c237d0054488c902340904821124824929e4493b03612fc5166f2696cd899a4b39af639a63101f800462340515001051a3851a384047e842580fdef74203f4108d511854360bd204160342a493bf4ede097e792dc12fcb825deef825debfe4c6002c006921407e0280fc0140002410206030172c48609c00b948b5ca2d9bcb44afa7add41ae91a4c8d1d48d1d4650311aaa8816e389c70142b8c6711a81711a1b52c36c72c7202e301c66480c653af45a0cb6c3e5a0c98741f2837abd066348d26468ea328191a3a88d0da8816e380a15c63389c711a816686d4b1436c72c720319913a745a0cb6c3e5a0c94f41bdce83e50663]:=by decide +kernel
theorem a44:Q 704 [0x1d8a094c114117d1d8253045075154653063702f8a283ec2dfe8213f7551df5e4265be60d7d4e651392c0200490028202080040041d40b8002800112a8216f0019ea042044a0a8de0f2096f9835d939824b05f9750b7a8a28842de8028a714510941701ba00a1720682c2542b95922aac55c7239019ea8ce8ba79a4b74f28339d250fd2fc7e170bb6388c3080ff0a05c2ec3102e1b1c306c6d8623b005517c5958bc8b0278ef9650792c531ec06da2cf185db1c30c2e800000c514f0515c3f0e3912b1027e3cb10db8318140040a2ea00bb0ed01d8040141008ba804040020002884599a7c9c0201008141d70a88088005108030a21cc3086cd520502af54c2c510414554410950410d15824a20822a023027a3027c3027a3027a313463b7866bf0300010b042e0a03f010380a804060fbb8c400944f5ca95a813f1e5a25a7d5d18d20148d1d08c840a8ca8944027dfd011a4a287f257204fc7970971f6f9cc3181800104fbfe0010a03f081c8400d00250dd7cd7cd409f8f2d12d3ebe8c79f77d85db1a48c36970ba5c3005e1b2b280f09416f7be00bc6caae1a518dc0d940511e07fa7e74fce9813d87cba497498d240283b4915147dbc209f67520974a221031288840a8904fafa9c858ac4243b4920fab8008040c7141515054ba017cdf50080827cbc208510be9f834f8fc12ef778053d2e0143b675108203c5145045050be8f3310e2130fec2fe8442921d8ed0aa103b0014750081b2a4100051d201a75008080218000a21a6668860100804420ea21a667914504401088401a910e61d3330953481443877b0b85d8d24602ec2aa03c2ec30170d95ca9aa9aa880ff0a05c29aae186d81ae354015162f22c25e296e1e593de4b14c600c30008410b8280fc0501fe02a0100309703400122d72a56a04f15f2d13ce9f3f463]:=by decide +kernel
theorem a45:Q 720 [0x317f1c9c4524537135525fb7c71268aa80cd14d34d374a6e34d54d54d80fcd170a68a6aa6e371b8dc6ab8d52bd170f30c25f096e18995ee4b84c600186402085c0612846ac05085c05430c0048b5ca2dae456734577a7f3d18f6970c28c2ed2e370d80c06140c85180a3014640123908b1c895884fcd3982b9c41ae0105f6010fe780620c029902820340b3a804010202a05140814041321040814191a08a610428d9cf4296352855205020a05020bf7e0b4c14182c82036416750427482c82cc30e0b20b3a82037dc28e837cfc87a30487490e774b2d066b41b28341ccd073365935b233d59d5901ec28ef3b851d84f1c30ec0bb61de770ec6205c30c30c3b00e2fe38170a05c2ec31005529c5e452d8bcc4ce656f92c531810202828102821340049320540b20302a0821421446d089b0810ea89028140b2a4fb3cf25b825ce6c95aecbf7ec98c0000070402085c309427edd0081c0540601292eb945b5cc4ce68969faf463da5c30a30bb4b8dc36016030a00400c051802472207f1c8958f99a7304b106b8041d4021faf00c44029900a0597d804000c080a0a05940b202099082040a0c8d0410428160518d752855240828140aa8aa8a28ebaa27b44f72b329ee068be5e8a28a2eb3b49f6ea89ad5551565631e591aba355a32ea7b95197544d7ac28eab861d13583a83aa20a20a20ea2822ea13441441475045045d4101eb0a3a23b741757d362ea080d1459b45d5135b28b3aa3ab23344068828828822822ea080d11da2ea3a82282080f57e9d11dba0baae9b1751dc2ce8a2cda2ea8b6d9451d751756466914912a228147589546288a2912a228188a8a229d44d78a28c514857a4a2b131124371148c6502fcfbf2f11b42683689ae488a32190c51d42c4100514e68ea16202a00a29e1da1d8c5d080ed14e3b1d00c7626e4067a216f008aa438bc8a5b179b4e651792c5e40080402085400006024081010302b2450000103d4a3fae516d7249cd12d3f3eb9]:=by decide +kernel
theorem a46:Q 736 [0x48204242289b0820585434124814814928a5bce616e26739cc25c801e18c000600020040bca0081c1540204008179218d00281fd72a56be62b39ae512d41aeaa2aa28a3aeb2b329ee0ff45f6f45145d3dbbaed43dbaa2b3555455959479646ac0deab465d4f72aad159eb0a3aafb68acc159ace3970d821b0410180d104a6086c16567d3815d959f4e057641f5f67f4164d65365bb9ed3f86c36c9ac366b4593f659475669612600201088c420a8a82a5d00a4f500800a09d0824988526cbc5100a4402990ea49a6c2683ebe9d09dc709262144d7884c9ba49885249315528a61100044024a2105514123280115646012625420910ea26b0880562820a11ea4422990c97a46d999288c4a449451d52488aa150a65244a88a06205980a8caad28a22ab3da062ad451940b34b8a400e9d8a290a0622992f2542591f90a4633118cb2338cc8ca3198c83aa20a20a2080f56416755da29345d44f6084d9059d4101eb0a3a2fabba0bb7ed3ba6c26080d1459645ed85a2db651675d5919a20388c264051262a8e99194984c2518092acd3231d44d64e24a38a4f18edbcc3b9e9289389c8db332512512514697992597ffdff7c8b3a928a26b249c8a24da4c20ebac1de88288288213d59059d57693051051d4f75b64145f4f74176bda674dccc101a28b2c87db3344d6ca2cea3365f689ac06553c0aedb019ac06b301eb236580cd60335c0af02bbec066bc1e8c06ed3f8cd66ba5d2df66b49b4bd5944282104db4c32814bd8a5a8200a8537330ca0537ac4fa3cb54767d249fb33c8320e05508b523204d821940ca603198ff7ab525ad510a284211432814b492a080aa1b6661940dbacd144054e8b524f0a813910d9ae402821948c7f7e22198ff3a65244a8810632a336c6502945156a28ca0597dc6502ceb14514a50319493254258e78fefa16324bfaf199016633118cb203075051051051d41641675040688288289ec16416750407abcd1a5d04874b3ad33345166d67544d6c8cd1475d59d5919e1ded85cae14dc30176c2e570a30170c30c32a0135502e140b85d81a00a8b17914b62f309ccaff258a63]:=by decide +kernel
theorem a47:R 752 14 (p [0xc10000205142602c01003a0103b4000050281d8030075cc5907c202a041545c1e412dc4ce65bb92c13183ca20a20a3a82c82cea080d149a2ea3aea0b208203d4a9f45f8774109bc0ed4fb3aa4e1674516598767545b6ca28ebab3ab233db3b851d84f1c30db3b9dc3b188170c30c30ec038c6de05c28170bb0c401550f17914b62f3133996de4b14c604082040a084d00124c81502c80c0a9108214214404e844d840875448140a059541d9e792dc12e7364b6767b6c98c1d4145545d475059059d4101a20a20a27b0426c82cea080f579a34bba304874b3ad2cb4518597767544d7ac28eca28ebab3ab2338a3a858a280a29cc63a8b6d0b124e5aa028a788ed0b31cb5cd14e3b1d80c7626e4067b1d80daa7fdbcf25bb79b4e658f92ed82bfd14129822822fb1b056653045859c1d45807ca60c6d26283ec2dfe8213f7553df582be0af2dc15e63d4e658bc6be23807c93498d88c93411194cd2600f24d34d719a68268a69a6aa69b2ca69a69a69a69a6826b8dc6e139aa9b29aa9aa77c67ec382bd865b6198d87057b0ce6587c6bea16f51451445380a29c5156a28ab50155ea8535434d71a355365927bec56c7239019ea9cf19fa0e0af82bcb68331a0ce6832c1d0700bc81448121b04c26d48010da1891088181592291280c9e92a6f93cf25b27924e6492c97ffc982bc020049002820264209908167502c01e1041022552040cf50210225654d7660af82bcb705798d939b31afb2ffb804020360461040461b00a64029902a0fbfaf420535730230846995f492754c77656efce26737496ef3c98f0b85d2e11e186c2c6c0785da360460a7946308ddc28070a01c3b19f77053c236fc23c19570126a67a4f949cad27f3899cd264be4c6000d80490d840368014028468201b41320369102921b0492492924aa97ee96d584bd5925d525abcf263])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (A (s a14) (A (s a15) (A (s a16) (A (s a17) (A (s a18) (A (s a19) (A (s a20) (A (s a21) (A (s a22) (A (s a23) (A (s a24) (A (s a25) (A (s a26) (A (s a27) (A (s a28) (A (s a29) (A (s a30) (A (s a31) (A (s a32) (A (s a33) (A (s a34) (A (s a35) (A (s a36) (A (s a37) (A (s a38) (A (s a39) (A (s a40) (A (s a41) (A (s a42) (A (s a43) (A (s a44) (A (s a45) (A (s a46) (s a47))))))))))))))))))))))))))))))))))))))))))))))))
end Cp11u2d3
namespace Cp11u2d2
def R:=j7 B p11u2d2 p11u2d3 766 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d2 i n:=d1 Cp11u2d3.safe ok
theorem a0:Q 0 [0x159c55fa4557d69d454fa584f151c53f25d2cbfdec537bd8a5e293f2c27ea28fb10ec27eac27b09f7b613ef6cf78a2e4b613d9efbdb09f7bb5b09ecf78a1e283dec4ff13dc4ef613d9efd5e77b139d84ff5def95db10ec27b3de077ecd84fcde6ef6cf7b09e223894e21fded84fbdb46e18bf2c27ecd84f67bd84f25dec17705bef6d1bb09fdbbdb4bf7b25deed77be5d137dd75d613dd4496ef8d13dbbada26bdac93bbcbaea2ea2dbcdb0deeb01e89eddd6d76dd5d697d927133d1bdbac07c2c49f60bef76ebfb621dd697d84f0addd603d13ddec4c760bc167b5927613fb6c17812e8b24ec17bddec27b0aeeb4bec07eced649d82ff583a820ea0ea8d28ba8ea084d9059d410183aeac4383aa20a20a3a9ec4bf0426c82cea080f512dd1d736c4383ab225783ab3aaeda674584f129dd603e1624fded84f67549b83faecd10abd185da0afb3aa3db6408f47567567909892e130992c26f385ccc48f121c6623f8cc26137988eeda384de70b09ea131984c661311bc467117d86f6d1c26f3115c44f09bcc66c8bb4cec07888e21f878e1938cd91768dc2e7089c1571981ce33003c43710bc877b21884e20f882e4b21b2fec17881ec17aec4070ffd82f0fdc3efe6f77b60bef6c17b56e1f392ef6e2bb05f7b60bd777bd582ff5dec3df0f5c3cf60bef6c17b56f7b0f1ef7eb657d82ff5def6614b84af7b25b05e0a7b05ebb0efc3b70ebc3a760bf9037fb6c17b56ec17b56ec17bdded5bbf5ec179ec39f0e5d82ff5b05feb60bfd6bbadb05fb3825f661c7870f486ffad3ab36f4b09e1bb86de4ba597fbd90ef61b386bfcdef5bdeac27deef77bbdb3de1ab92ef6d2fdeef77bb5ded80f0d3c347613f377bf5dec33fcd866f7b67bf579dec32f5db10f7b603fd6c73ded84fbdb4bec27864f7bf5b2bf7bb5b09fb3613d9ef613dab7bdb05e0a3ded95f613d927bdb4bf7b697ef76bbddad95db32c32db2aed91982d905aed9d416bb6759599599577fb645d91982d9058cd9d57618f82d76ceabb621e5bd862f6c2ff6c8bb23360bef69b603d76d33ca127cb6b05827e0b5dca06b82d772e6d5601bcabb67519861e0b5daafd60b5daad85749860f4a4f5a7549d2c27a4dd25d3334d85fe9b603d27b349ea93d526937526eb01ec9392d26d1ba6d269b603d26e0fb01e17bbb9b613c0ef7580f649d8e7bd85dec27fadd613dd603d26d1bea173ded84f4db01ebb699d84f091d26d1bdec1374db01ec27f6ef6017bac07a6d80fbdecd10b7d155157368aa16ba2db54f68eb2a0e50b3d1c5aa8aa8ab9b73fc2c74592754f68eb2a32c8d1657f3615fab9b613d84f0add10abd53db09e153e6c29f0a5d84f979613f66ae6e06c37cac53822f2c8ed6c43aacffb14e03fab9b95857629d87f615d977559ffcdf6e5cdb14ec3fb6c28f35850edbcdb0dedbcdb0dedb7984fe6b09ddb79b6de6db79b61bdb6c73affec93c0d92709bf36c37b3df9b61bd9ef099d86f097c25767bc24f091d7ff67fc10f81b2ef9b623d7ff623d9ff67dd88f6d1f36c4792ff7db67fd908fd996196d9496cacc16c82d76cea0b08dd919caccaccabffb82ee3bb3eb05b20b5db3a82dd6cfad85708be5bdb05e4bb422760bef60b5ddec21f05f37bd9cabffcbfb629d857615c176b9736abe9cac2b82d857e9b11f29ed857621c16eb55b0ae0b75aeeb72e6f36fdb842e107a0c20707fc1f707bd06fb629c1e7077c960ebb2fe0e7a0c1c706fc1b706bf9629d82f629e460d3ba5ec17eac53b05ec53b3fe0cf92d82f6add8a760bd8a7fdb05ec93832e0c7830e0bfb05feb629c17705bc1672582be0ab829ec17828e09ff209becd8a704bd857049d8a767fe46c37b14e08faed887629f36c3fb22ec53b3fe08b821ec53b3fec53b0aec2bb14ffb629f36067f6d8a767fd8a7615d9ff741d8a7fdb0afdb629ff68820e8aa8ab2347557368aa4b4597f9507281fe8f6d545591a3aaa8ab9b73fc968b24f2a32e6d1649f3607baac07b09e077ab9b613d84f25a207381bec27ca06bb09fdb57379b61be5615d8a761fd5cdab9b91b22f2b14e067cb9b5db10ec53b3feae6e5cdb14ffb640c766c6cb14ecaac0bf6566ab6556bb640b755815ec8cec6caad955b0aee0b814ecfad56caad76ceaab615d9f5b0ae04fb05f7b60bc0976408f60bef6c17bddf7b021d57cdef66c5380ff6367fd56c53aad857629c07755b0aec53fed567b615d88755bad76c43aad85755b0aec2bb2eeb301bcd6033acc05f59f4d67d3607d66cbf80aeb3697d67d3f5f4d67d3607d66f3615fd6027808ed2fb56ed2fb56efd7b4be01f806e017f4d9ffe9b11ecff92d857e59ff3db10ec2bb11ec2bb11ec47b2013b363658a765564b6597f559ed97daad955803ecf3636556caafa6e0bb8eecfad567b67555b2ab75b3eb615c01760bef6c17b56ec801ec17800ecfad82fbdaafd77bd9b14ecffd8d9ff60bf376361fd56c53aad857629ff6ab615d857623d56c2baacf7d3621d56c2baed887]:=by decide +kernel
theorem a1:Q 16 [0x8c8d149ebaaa8ab2346172b4e591a38b55156468eaaa2ac8e96e37a2db95194268b6e462e3aa2a7bac13a30bbdb36f284d27b354f688deeac8cf6c37a30bd46ef9576d3f5ca135dd6d1c5eae07aa143ab03942079646af6ec6033ab23964763b583aeac4383aa39b0754753db10e080f579b237383ab3aaec6df0407abcc1d4149ebaa20a3a820364167504068d28ba8ea7b693c109b20b3a8203d45bf46977c74ccc874c213a5968b6d199c20ffc30b47b6cacd959b233646688dae8aa8a3a9ed525a2db950728cce8b6d54554553da3aab9b73fc968b6e546581a2dbcdb0deab09ea9ed84f603d84f25a2247884ec27cbcb09fb357379b61bd5cdcac53cb03559ffcdf6d5cd9ed86f573723645e55db14ec2b8d9e363cb035dd6d567fe46cfbb14e02fab9b9736c53fec1d75621c1d511afc1d51d4f6c438203d5e6cb0ae0bed9d576c438203d5e60ea0a20a3a9ed1d4101b20b3a820345d45d4753db49e084d9059d4101ea2dba22a3bac13ba243883e1bbda1349ecd16da24bb41e7b6168f6d959a3ab3ab3ca27b455455451d4f6d27cacca7b625c65f4566aa28a289ed7f725a3aa27b5fdc62747595194f68accf62d7a229fa24b47544f6eb01e20b86df29eddd9aa16bab2344f6ae6e5077e53dabdb55817e89ee55daad8574567abce53daaf9075d5887075a580f075475cdb10e0eac8d6e0eaceabb1abc1d414414414753db49ec82cea080f579a20a20a3a9eda4f0426c82cea080f5169d1a5df1821321d2ceb4b2d16da333641d767547b6cacd1d59d59e595db32b32b32aed919b2fb5d82d76ceb2b32b32aed8c7773d91982d905aed9d416336755d8b3f2deed25b23360bef60b5da6d80f05aed37b39427f9589705839e0b5dcb9b05aee5edaafa72aec16bb59b03f29ed76cbf82d76ab7582c66bbadca7b3db11e08d4fab10e0ea34f8d2e0ea83cd82fb6468f615c6870407abcd919fd76c4382137db2ce08cee0b4c14182c92c101b2fb5db232b82136982c82c9ac61f2583a364164660f8c5ef165d0629b89ae4b0447f103c86cf217fecd066b419ad941838ecb0ce83a5b2b364d6c8cd919b2bb6656656655db12e4b64660b659d5775b9599599577fb25b23305b20b5db3aaec5e705aed9d576c43cb7bb595f6466c17dec16bb4db01e0b5da6d80f9427796d60b06fc16bb940ff05aee5cdaac0579576cea337982d76ab007c16bb55b0afa8cdfac8f5199f53d8cbfabcd7632bc8f53dea7b185f55deabbadeac738c9e323b24e297b24fa87ee1b3aeeb6c07ecc2cf91846e0dbaeeb631fb0de0579ef579bcd775b18dd977075d462f07546460ea8e6c1d51d4f64b65760bec1d414414414750407abcd9059d5775b4414414753db49e084d9059d4101ea2efa2293ba4b04261f786becea93d9a2db4616c835ecea8f6d959a3ab3ab3cd2cf6e7f9ed7f7259eda4f5fdc6273db18e30ffec6173db03f9b145f36c379ec4bfcd9ec3e70d5ff6c43b24fb373fc2c7a5ba5f9ba5b82e0cffedd6f73ffb6e0b814f9b71dff79b3db11ec438c1ffb75bdc17731c0630380de60317fc06c87b6c06db01acc07af8f16df780de6db61bc06f359b21ec0feacbb80de78b67dc06c73acd86f01b1ceb3643d88f72fc06c73eac4380d8e76db3ded2f80c3df603d95fc5fad927f5acf517df591eb9bd4f64bd5e675d8bdebb179f5177e47ae6f53db10eeb7ba4ebbd736287b24e4bd446f0f5c34f5d863ec0785ef9b09be46c8bb0ae0cbaed887cd81eec2b809e7b621d76c43b0ae00b8bae2e7b21e2e38b7ec378b6e2d78b4e2cf8b2e2c7b1cec37b1cec47b97ee5f8b0ec73b0de283899e25b879e1a3857ecfb845e0c7813ec47a22bfa2aa2aa289ed1d5125a2db95072b24e8b6d54554513da3aa2dbcdb0de8b6e546581a2dbcdb0dec27e6f368b6d1603d82fbdcb0b75a5f57379b61bd5cdcac53cb03559ffcdf6d16d9ed86f573723645e55ddefd62bb8adf2c0d775b559ff91b3eec17808e8e6e5cdb05ffb]:=by decide +kernel
theorem a2:Q 32 [0x3aea58b83a83a83aa4d84707544b0f75b68ea7b62dc1d75adb2dd3828b04145d44f6ea3a83ab20b3a8203d5c0f4526ec8e16c82cea080c9cf751d52658392ee473b3aa4d93f217d1b7945ab765ddf69aed9d4675b4567ab03eccad1e41d752bfc1d41d752bdc1d7579a32349b04e8b08eea2d13d83ab2bb05160ebad6c1d510510513d82c82cea080f52bbd1d6075b07565d60eacea33ad8203d656895ce56fbb238594fe4f3a6f904068a3691bf6f28b27eca2cea8acd995a2b304ad72b3cac705660acc1611cabf611c145956e557828b67a60a2d919f4d81f0466c23b08e082d32a9d92a7ca9764164660eacf20daca8f2a1da60b253f823319b3eb06564db931ec91aec8cca7729bca67297d9e488764fd969b2eef94ae7b6791ffc7a767d6cf2cfadd6cbbb25278ceb62948e51f946e280c5d4a2fad8ba80de6280c5611ed5ffc545944e50f8a8b05662e2c5d45d4516d1d8250ba6c1141e45603ca0f281ed818a3327fc9f7175049ef19d6c5603f579da2824f3823319836b165693b41b48cf0595fb593f06d0791fdc79f06d60b2be8c8e464efa32355168c8d591e8dc6f4646a93ae8c8d53d9adc6f47591d6e56e9da6c1baa8aa8ab4b455d51d6546591a38b91b3eeac8d264e7a2aea93271e464df936e9396468cad53dc8e505914f2c8d55ffe46c9f909e423ab2c8d51e3e57582d8975dd6e5918ceb6ab06e7b26bec72b5587f464723269d191abe3458275647e3267d1d646f357068a2d5a5a32395867b57ff5515427e3659d1d55455a5a32a32c8d1c5c8d9f74984d1d55265dd4498fb65e51c582dd6a84e5918ceb6ae6e46c37aa7b91cb2cb9b5593f05ab2c8d560dc172b5583705d6eb261c101833b0589714062b12f292fe0bad9e982eb04666b607c1d5d75b041145658676410411983a82eb0466eb65dc504977b5904119824b782c4b830b96505aedd60dac581b3282eb94f60bae51e1d975b2eb05d633ad82eb19d6ed259c95f255ed5ffe545dac23cb03253c947b466bffb03f2b2ed45927e49bda8b05b74f6925ebffb60f2db284c927659edd65b41648fda0bb417cdac93922e487920e47fda33948f723bc8e7237c8d7b48cf05f36cac8c722fc8b722be50982e56eb95cb9b81f20b229e505aedd60bfdcac9f82e5209c17c8fde3bf82e563a7cac17fb460703227d181ab334606ac0e66ec3ab3347581d6d5225d1818b3bb516aa2a9ed1d55455f1a22a22c0d16dc0c88f56068eaa8ed268910f68b0345b6a9ed59182dd6ac0d591aa2ca2c0c675b05aa2c0d51f9c163a3aabff82eb7590fe0acc14582eb05b08e0bad5643b82eb67a60bad9199ad81f0466eb4582082d95590decb20b23307565d608cdd6cbb90ce090becb20b2eef8242bb2eb0656427908e0b6416cbac1641fb2eb05b27eab3d9ed975aac76f65d6cbad975bad97765d633ada27b3d906e89ed5a5b2db559689ed13dafeedefa3a9ede68afee89ee5631d95daa8a28a27b5fddbdf475457f74654653da3a9ed8874482f46168ea8a2d3b416bb4566ac0d509aaacb2904f29ed564fe53d8ceb689ecf6c37aacf67b94f68f4c16bb457689ecf640fa27b569689ed5611d13da27b5fdc817457f74753dd6e5631d945aa8a28a3aafeec5ba3aa2bfba32a329ed1599ec80f448074754754511ffc7f794f68acd591ab23555947ef94f6a8fceab75a27b55a329ec675b558e6e8f4d663efacd837598faeb3e9f23e7f4c7cf59bccf63e3b06eb3e9acfa6c0f8f7ee5facd8e7e98f6eb33dacdab71ebdab7703d672b6add663d38f3e3cbb3eec1bb0de3c7b06e3c38efe3bbcafa6c378edfd305d6eb1d9c1d417d82eb05b08e0bad563af82eb65667b6d7c175823375a2c10416cb2ca7b2c82cbac119bac75764660eaebad82c165964165d608cd9758213b182d9058e9ecbac163a3b233058e7ec82d975aac73765d6ab3db2eb59b03e0ebaa20a20a3a820364167504068c8c1d513d83aa3a9eda4f0427ab8aecaec1d59d5775b0407a8bfe8c8d26c07a27b759274753db49e084f5699d95d83eb6755dd6c101ea397a22b3bac13821310dc38f67549ecd16da30b6421767547b6cacd1d59d5919c8f51b5f53d92f579aec6775d8cdfabce463939ec71f3db49e31392f565fd7638baeeb7a8e1e3838dfe2bf8abe26f92f5125c42f0e1d77c860fb30b7c28f9192c23f083d77c820fdb031c06f3d92d77db009f9]:=by decide +kernel
theorem a3:Q 48 [0x195e002010313528c2a82001a75008082a487e310a8420a921994e21040688601508071451548850a50c58621c1634d264baa4520bd177be6f72bbdb02ec27f2ef7cdec977b795c1327c169facfac82c8203641a4165a7f059059653c1457f707274b34992e4304064304366b35bce9419acd74b26b35d28d2e9209db77cdb0eec3bba9f9b627f36efbe6d877615dd0709b2cfad6e06637eb5b3d98afad6c66c778ccc070984cf70bd58b7d46633d5e75b6d1e065bfeba95ae5238ceb7abce47237592ce33adc0d93f759ec675b3d8fbeeb95eac0f84d967d6b67b6f7f52fbf562df52f1c66c77eb5b19b1dfabceb6ebf84de613799eda0785b40fab16fab49e33607c66c0feaf379c0cb77d752b3ca3f19eb2391bac95f19c0dd67b199edd7ab2ce647b7be643b16e5ef98fec7798ef5b75fdd7f2e7cb6f2c5caff2b1ca3763beb64ef934e4c392aec77913e43f906ec77903e3b3b16e8c0e06637a30356668c0d1d6075b54c4f46062ceed5ffd54554553da3aabe344544581a2db81b0dea8ed53d8ec269344abfb4581a2db5646a8b28b0319d6d566bd53dab23146729ecc67317d566be06c9f82d51606a8fae0b95aabffa27b3d98ae89ed5a5a27b54c4f44f68ea7badcac63b25ffaa8a28a2bfba28eabfbb16e8eb2a329ed1599ecbaf44b5f45147574c472adca2794f68acd55513dab039493f94f6ab27eab4653d8ceb68f4e519aad768f4cf661faae568f4e967b5fdcf6bfb97ce7b5fdd8b730dcbdf3db49ec639ed8c73d976e5cb96ae5879ed7f762dcc2f611caaf287d8c73d93af4b5fddc6f309dd8725fc937631c89721dd7f7631d8ef5fdc7cf631d81f307ddcf5fdc7cf458ebebfb8233d6b60ea2982e0eb6c0c119b260783a823375cac1198ccc0704662b12e08ced5ffc119b25ff82330466eb607c5059041758208208cc1098ccba7b450410450466084da76836925e08ced64fc164119b23e38233046633699c1d752fdc1d757983aea5f783aa32376168c0dd85a27b07515760e2d10983aa27b07515d60ea2ea33ad8203d58e74414753da27b045045d4101eac73a23b7412a9c762c2c101a288b68b0b45b6ca22ea8acd995a2b3d5887d58b7f1b08fab16ebfb97cfab16e7b62ddd6f2f7f562dd76ebbbad17232d1cf67b3dea54f942ebb62df5607e974b3dd2d867247d76c5bf8d93f21bd7f75db16ebfb8f6ebb5fdd76c5b9edb5f62dcbd7653e567b6d7c1d752f3c1d757983aea5e383aa32307546060ea89ec1d455d838b1d84c1d518183ab2eb07517519d6c101eac73a20a20a3aeac822ea080f5639d11dba0952e9b17504068a2cda2ea8b6d9459d5159b32b4567ad6eb65df84d967d6b703761f5ad9ecbb7d6b63363bc6704f84f53debab16fabaf581967faea547941e33adeaf391c8dd648b8ceb703223dd67b19d6cf6407bac757d581f79f2ebfb40ef361bde65d7bceb65d3b40ef361bd8e7607f9639d97779b0de59bb81e577950e503b3eecfbb2ee487b2eec43a30381973e8b6d5c5a30356668c0d13dccda0747581d6d12e5d16d8b3bb57ff55155144f68ea8c8d115116068b6e06c378ee070345169da2c0d1609d591aa2ca2c0d566bd1d55918a339752e3cb87160633ada2db3db49e433a22c0d16adc172b557ff14b7f2ddcb6f14062ea5b3d6c5d406f315162b08e3b64bc768b2d7cb571da2c1598a8b1752d3eb62ea28a3b1d825a38ec1141e4567bcb3f2cdcb2f2c9c5d412c7c51983c8ceb62b3dfabcc770381a4cae72b7c1141e4595a4c997048f723bc568dc76c9f824178bc900e3d7836b079]:=by decide +kernel
theorem a4:Q 64 [0x4cdbf099b6e13a584cdaf098cc273309eb3b19b1df3b1984e966d3cecd9f9dccd867a5b0cf4b7deac87915e8b65df9e4b713399b2e4b65dcc69b363e5361d3769aff29aee9ba536d396470c30b18f0a0cd6f869869861359e1357cd57a6199b0cecb3d30ccd06c33c26b419ae1a5d2338696453a2d87fe792db0ffc822e087b0ff1361ff56283682c820820ea084c6669b8a2b29b64d27041041d4109b0be2b0be082282dd78a683b0be66bda0da08ced331d9d757590feebe792dc4ce606380deeb31bafb6050010704000281d800500a0886000288504000288533210c80402010283a884109926678180b986a91414583c825b079899cec6033826307b72d9a40452608118ee9a666024b07f0408c776cce1457040c2fe51921b419af0c11c892cea40391b4d4f0883ae46d351c945105b08e0be792d82ce60b89b14e02f82cc60beda65244a4083144502c8cd28a2ad46556693a06288a0628c2fa8caa628c2fa33fc9617d46543098892dabc65980c659d6220eb1965f6ab21dd57cf25b7efce6ab02fd5669faacc6abed8a1301bcc5018ee66280dd358a1305f6280c1198a1314261334dc51d8ae8a08cc507515d141141198a08ae8ecd0f1451da6dd05d041199a5e33458cf9e4b71339816ecbf8ccc6436583f6556caacd276506ca0cf6c8cd0643419ad941b28321a0df64333dd83f339c868321a0d83f41c8d83f32fd066b35a0d066b41ea833590de8be4b71339b82e053b82fcb82e63705fb6985f49651940c410453a9651940c41a08229dc2c31042154930c26b4304720e32a900aa61347c220eaa984d1788a2433a2d82fe582f2db14e7360bf960bc04760bcc6c17f6d30be9215a8c2fa8ca0628ea343d28a7a8335a80a06280a8625490e280aa4866778ad85f51950c15c218ae190fb0184367580833b84364d642fa2d82fe582f2dbf7e7360bc09760bf960bcc6c17f6c020020102041040814020bec0202099082040b0141bec028100a14aa48682a4430cdf0a276196e8105945b3cb32bbdb19f1339b2047b26367b63b341d51d80e501c32a8d533fe51477080e101c30d30d267bc22c2c335c213a4d7080c519c333a6199d2677c22cee1c9c22b0c5a485745daf9b5caed6c83b46e73021c03fb598e30bf0984a0e12c2fcf4966024c25189b2613090db07e673c84966024c251909308ac56c2fc337c964574a0df62b82b617c579326184925064a24a0d06c33921b0d920928366964a208cc941b2fb213d16c53f3c96d8a789b14e03fb14f13629cc6c53f6fd335e5333fd0d9ae50dfb4fb4fb0c30c21b86985186135c21bc99ae986986984d68c34b35a21b359ad141b0cefb659c84745e6f9e4b79b89e6e279b31b0ffdb74cc75586ea2db54268aadabbb0aa8375135afeed03ba0345d41997eec2eb0e66e84d06c399c265bc2ea0e96fb659d135c233469683a5b0ce8c23346144d641fa2ff7cf25bfdb1effb3980ee4bfd98c360a20a3a820364144144a68ba8ea7b693c101b2bb05105132bdd609c101fa0a6dd45b68b6c368a28993eceba9ec8373df3c96e26733df27b25aede57]:=by decide +kernel
theorem a5:Q 80 [0x9d7696953586958ea280ba15501c751a5a56428554069d514750b1476d88a7147516da16296a88d950b0d94d594b1d04271d89b90106406d403ed45dbcf25bb79b4e60ebb2ff6eae5b34c8c074264561d30b084e03a005c10431dc2c07614411d10c74985919e1434f064110e44644439105b74e0be59b72d82f9059cc1cf2582f560bed82d8370db8c3603f583735b21e1bf4066b0dd8c360329a00e1bf4a7ee8f161bf4367ff94fd05fbd305fa0b54f60b7182fd719e9ea9e0f6360dfd5647ed2f56497b60f4b61dd8772dd2d89fa59cc1c76c9d545566bd13daa7fba2aa27f7a30a3d3619f7e89ad545561f8e13bde144d6c1fafeed7bb7beaafeeaab0b18eac2ac2c63ab09ed770aad3f924e8be4b6eebf2eebf2eeb9cc1a725bbafab86d957ff94672da7f3da0b3f7ed05ca7b867709ae1867749ddf4c34c34b60fd7f7653d8b784074b18e6b607e19d82cd6f60fe98695dbad83f857f7a615fdc91f45f25b74ff974fce60cf92dd3fe5d3fd5e27eb9b89a93c4fcf355c51c5dc4d3f1cdc6b8f1c7161b0cfbfc61c51c5dc71d0e3b1c587484f1c586c33cdf0af6393a5962b619cae70be30e28e2c3619d2fa1159f6fa1c72689af438e61c3b1c9920e8b6b3f96b3cb6d67f2d67f2d679cc18725b59fab1d9f5eac23b3e9e16d8ec26c354f9f94556186135c20361c22cee1161a587333dbc5845859733a4d6c3f19f0e7a38b3b87162cee1c1ccd90f84d6786161c3491fe8bb5f36b2ddaf9899cc17f25dacc789f2e6e2e9aae26e2a3355c5866aa7c79b8d71e2eb0e978bb8e38c2c399e30e34e30e871d8e2c3619f0f8c2e84c567bfe2ee61c27bbe2ee2c3619edf8c38b0d1c2b3b1f6308ad866ef9b4f8c3a1c61d48b33d8d247ba2dacfe5acf95b59ec0bb59fcb59f1305dc96d67eac767b3aa3b547729ebea9eaf28aa9e9f0cce1861a7c708b3b8458587333a5cf478693cfe116673b8587333cde18613afc587067279c1f08b4992e477a2ed7cdad8afb5b02fcf20b792ed7abc797edb1e4f85d9abf34439d195db0b080f0bb0a70873a36170bb422b419d6e3522b6190fc78510833bc88a6b159abf84398709e3e21a45788621c4344d6473a2d9b7e59b72db36fcb36e73059c96cdbf2cdbead1e2e91e1e9586cf54b14511e0e9d3bfe969d8a4277be2d0b143bbd450ee73b7ced742ba038767a34b4ec850ae80c5708ae182b84ec73afc56833adc562b861c8f49baf2186abc80d320246fa2f9e6572be58cfe79899cc15f055f9d5e3abf6d8ea7c2ec74fe19510e776c2c33bc2ec29c30873b85c2ec2815e61c22b84873bc28a7084110e61c274b8cc3108ace8f235d16cdbf2cdb96d9b7e59b739829e4b66df56cdbf2533a1e529ca038dcbe82e9299cff2c30c30d26b86985da5c3ee8cd6c87c34e8cd70d3080f26cb65c34c383a6121e8e176670919e8b603f9603d877603d907649f9603ce60a392e1cef09849cdf012612733c749397e3a4cb19309a583f6bde024c25160fd7f78e930b07ec63c74982b395e0248ace4f15b0e1c8e2b845671f8ae10c945073326141b0ce4a24c283619c944941a0c984941a26b261250689ac8c745b14fcf25b629f9629ce6c53825ec539c6ec53eadd38bd545d44e2754268aa70fbb0aac1ba2ea3335fddbdf74268bb0b18eec2eb0ce1774268b0ce0f84e0785dd1c2c33a30d2d86785135917e8bfdf3c96ff7cfece66ff92ff7ab04df704def05060b26f382136566084d9069059059d594f62dc19db203653d81f0406c8283377c87e3a4dd721cee9373c874a0d86741ccd066b41d2d068365f6c9af56466cbef579916e8b615f9e4b71339b0ae093b0ae6e3b0ae63]:=by decide +kernel
theorem a6:Q 96 [0x4ac26b4ac852b1544d6855406150d9ad2a114aa75451d4426858ea2105145516da16201b416550a0d08200c5603ec8022c7ba28b47984b68b1ee8b8be892e131e43bf6772bb651e5713461b4309af43b686199e871c29c36861c1e86101886999e8443a1d0c333d0e30d23423017422ba58631840265d16c27f2c27cad84f605d84f63dd84fe5b09e4b66dcc610e7000437c0b82000443a001619d887044300044420502a00086100814420cec2309ac570c2304730e1435c210aa498f45def9bd96ef6c7bb36e73bd92ef663bdf228a8ba8820820ea080c515174191820820ea084d11585f741141d4542fd146dd4660a208cd159bac98775f3c96d897e5847e4b7598dd71348a48988106288a0528a2aa02ac8d031445024a8a22a98a2290b725444944965992231980c66220eb1944d7292ff2f3c96e5e5ca4b950cf5598e5898617c000449102a09d028002218408050408840548ed04088710911088698210c428110a041d4430a18e4bba2ef7cdecb77be5b05e4bbdf37b31dee261d01d008112082040a017466010104884102058ea33300a040a9d0466051407022a91da08110ba853c101a524ea06d45dbcdb2bbdb19f6f2ed089ef663b6263b42fd51d80d5018edb72b0d542de51558407080e18698459dc22c2c335c333a50af84062cee199b0cd70c30a14e284e18611586cb998b492de8bb5f36b95dade6f68df9610f92ed6634ea314750b145114e229d8ea2db42ba0388a765a9d96a76238b0e3a8b6d0ae84e22926ef8e5a88721453774788ed0b311de5914e3a084e3b1372020c80da4afdbcdbcf25bb79b4e610b92edd5a2ea2db74268ba82bbb6ba803a284fa2db3fdda0774268ba84bda7efa11f6ba8439fae7d7ba1344f973d9cf2f3c5ceaf74e8739dce2f37dcdbf45b769b1e8dba8ced44c9f259c957e79e4b7cf31339841e4be7571198aa8928aacd7c54984cd3d26128c74945581c8499a19a630c749c477a6c6364a28b6e3ae84c9463aea0ffa1883be867aee8c944def36dc9471b0e4e445c4b4e545cbcb59e5b97997994e610392e5d5a75da5a563a8a0de855407114ac41a56428554069d58aa8c750b145114e1b1d45b6858a5aa23476933e9d0b0d971b94b1d04271d89b901164f6d95dac23dbcf2f73dbcda7307fc976eae2309564751d49889334f51c5930945566be3a4a2a9fef1d266966989f9f1d2518e9389ebfa69e9289cde7139289289289272f928e8490da26bd69391b712cca4a7cbcf25b9799506794e60fb92e5d5badb75166bdd45d6d86dd45dd1ea8ba8b6d9af681dd01a2e86d7ff7517516dba134546793fa753ba89ad13586d668e2d1d5159d2d90f0d9afe8a28da8c0c94781f3c96e0682fc0ce60f792f931a55da5a5630d2b1544d68554271069580c34b4aa75451d45b6858aa31441b8a2a8b6d0b12b2d511aaa161aae5914e2a084e2b1372032c80c2c7bda8b87984b70f30b8be0f392e1d5c415e13090dc04991db4987ff93090d9fdec1bc049849fcf09b504f3f7e3a4c3f1cf9f80927c79eaed5fc261411d03f3a7e1cfe49ccec9bce486c9397d959928a06f3324d7724984944965924964984940bd135927e49bf3cf25be79899cc1df25a04e80ff3ab]:=by decide +kernel
theorem a7:Q 112 [0x280c5018a2da2a3be2828eb8a08b0affe29ac874b653d8b7140609ac501c228348228233d4a74830830d2c870830942e8b603f9603d907603ce61ab92d80fe7d6ccf8473c0f40204091c70a112a00100808274874b08510a10360110d203410850a2140bb2112110a94a4ea153a4ffa2ef7cdef9bdb20ec279cef619fded1bfbdb33e0a36e0d2086c1651af059358203441a41641675653d8b70590182034410dd243a6764301d33321d21b35d21b35d26b4506cb3ab23367527dd179be792de6ce79b0cdf368d3b0ae63c8cfec8cbe570ba5d857861b430ccf4385c2ec30a70da186678584062b85d99e8442284f422bf74221a677851a110d221a45780ae1009e745b09fcb09f2b613f9613d907613ce6c27864ecdbb33e1bf4378bf437e86d67e80f16f345361b8d86fd0db06fe86c07eb04e8a6c378b8db6afe86c071b45bf168a3a23e9b0dacdb68da6c7b0be66b86d119db0bd5e723277e47cf25b91c4c2df0a3e4713e4c703734bee0dc2600dcf44d306e43a029c02c844c1bc2b805c3b0db6c6c8c26b9e80dcf40b480e7bea31e1190921b446361c9333f0175a9364bd545abca4cb6af2ac4d50a1d589f26381b84c243727a1b2598086d664c26130971c2436e360de424b30126121b1188db578486c479325911a2ce1b44fd1178486d126924361b359249aee4b0be492cd26b2590d9ac944984944969b233549d7579e4b6ac4d50b5d5461d589f26308800220909100821a20009508100a0911084463102054466824426c945141a69101b44d64d23220368116b3aa441d406d145fe56e9e5e792dcb139427f96276331cbdb2986c16c1b86dc61bf58370dfa6b0d80d55582d83729e4c37e86fd3594d15f60dd137443ca6e3e9afefe82d7f754166b7b07e67382fd35fa6b5416ac8c16c4baeeb74b45f25ba5c4dcff0b1e97cd2e27c98c46dab9a2b3457933446dab9a2b0d9be8ae91194f134562b158ac5793158ac362b845608ae1c4562b618ac57938d8ac115d393453c562b15b0d862ba4579361b2f1159abe2b617c562b069018ac8793455c56c2f8ae1c4862ba6109939e8b613f9613cb6c27c4d84f0add84fe584f89f2635ea5eaf61b3d5140514e250fa6b50c5140da80a1629ec26b5ec45dd433d1586c57938dca4570fa8938ac573d764355e19bf23b21a6668a2d1e5195b09ec67a313442af4627c98c768b7aa3b01ca031db6e5609d86a3459e515584073379c20384d7084e9845457e116161cccd6f386674a2af080c59dc333619acd70cce9453e1449c59dc333861158733a69271d176be6d72bb5fcda37e5854e133dacc613451c26db609cd6c13a27ec138cc266b6f7c27acecd689bcec661335b8df3344bd1279dcccd66b19d2d9677d9ac9bf6a9d977f9fcd9bf645dadf0a7c25f65dda6f088f8005211170a902a09109b0004887840885048884420562b4081699d886915c30a14a44434a20e2ba40ad85f1586d022187c69107510c287f936e8bbdf37b2ddee2614b84af7b89decc77be436ea2db74068ba1b75174371b45b6bffb40ee80d17436c1bfa8bb1b64bdd0186d0ef29fa873bb68cd16d86d66db451b5191934f23e792dc8d8f7899ce464be4c6eb6dd45d45d0986dd01a2ea2ea2db5ffda0774068ba1b60ddd45d44d6e84c36a329fa86fba89ad13586d6689ad1d51a586db68a28da8c8c99f91f3c96e4687bc0ce72325f263]:=by decide +kernel
theorem a8:Q 128 [0x829e3829df82ca76e0b20b3a8233a416486c8208cf5443c86cd2cd2ceb4a62efb4a1d074b2fb419ad9a59d6935953e8b615cb7133987ce4b615f9615cc6c2bf213af0284e9c0182000040a0502e8442010288419d816101808284100020540002c200c01cc38527f0842812a5d177b4e7ef7cdecb6cdb9cef6e2bdecc77be4272e0271e0500162b0820810281699d81404110c2081028ae9867605408150a5524310d22b08568115a61f4a4ee92a50253fa2ef7cdee577b633e2673bd878f7b31def9c9c3edb26ff85d0e15377c308726dfb61619de8743a114e184398785c2e870a0579d84569b3e8403a114e8403a110833b18422b493ca7745b36fcb36e5b66dd8f766de261df92d9b731b36fcb5ae9afaac34d5d34f6daa1361a68eaa67e99ba65f0aac361b0cd6993b40ec301b0fc6c34c7e14c5d870b0d873361ccd87e361cce14c3e161e8d3074bfd866b8676c3a5c2883b0d0d78676c33a5e16194de8be79e4b6c7bb1ef1389876e4be4c62a5ee28a2a5de2a5ce2822833b152df145858678417dc208a0cec599c228348a1309a5af0830830833b21a48e533a2fd7cfacb6c57b17e1d792fd663f5f2fe3a59f0399a58e95fa56e957a54f3b4a7e6733f1a52e947ced28749fe7733f1cce7693bcee66ec3a4de933cece979df8ca5f45f3cf25b62bd8bf0e9c97c98d24be9215a892ba1628a22814a290a0d86750c41a8a22818a42a980a40ba2b85422b50571115a49e43491e032180c843067652ba2d82fe582f2dc4ce6c17a47ec17873ec1798d82fe4159834821b059598203641441a4164167535b16e080d93582883ed3ee8c101fa030487486cd749ac374a2747b2336756466c9ed167be59272dc4ce67b48dcf61cbf26303b440a3b018170400000a3b0181476034e81d87424c0a1260503b02c20302c21350e843a1260510814429d028040a30c0515208a600a51f8bc8bc8bc8ac838ece61c792c5667c7603489de63b018ec76e8ed2171d8a3b1d80c76137476ea4c5475d22f1476eb6c7613473d1b71d80dd1d8a8cf8a1309a6dd15d3a1c574a4728df9e79e79641e26730e1c97cb33e0763b489c01d83ae1ea440483c0008140a2110a00014009d03b1e81742210e81d8844205108c3014548229802945e2f22f22a43e2b20e3b3986fe4b1599f12c3330a896199815501a742a290a8945998540ec01dfa0302e545400000a05580028013a05008946180a2a414a00b2b1584717917915ee71d9ce9258accf8561998542a3b609c0aa80f4215148540a1503b007605c12ae8000140a80005002540a010a8346028a9245300563dc5458bc8bc8ac83c2e2f86ee4b1599f090b800a41eb300810094540020101048ef842a40e8eb885081b00a471d946bc02a164d621f6668208510a05d81421d50e7f490a9d289ca1fe79e79e5907899cc36f25a3fe8fbf2ccf8961998544b0a3de055407a586661552bb330a8945998540ec0140b82025140028150000a004e8140205186028a9052802a3ce2a2c5e45e45641d8673a597f1599f]:=by decide +kernel
theorem a9:Q 144 [0x2002010204101502050082a8780404132104081602a83a9fe010282034295490d08552218144ec53dd20502816516cf2ccaef6c67c4ce6c88aec98d9ed823304506d05904104260ea084c505905953bc1041075040708a4304114260cec599a2ef0830823386960b2b30466cacdd68b75f3eb2dc4ce6257889eeb31bafb794e7d85d2e537f2b837a5159a30d85840785d0c333d0e874230a70da18667a1140621a54d7c28a7422b858733d0817422b86910d229d08af015c2015ce8b613f9613e56c27cad84ff9b09fcb613c44766dcc7ea99f286e50dca1bf4372a2a63c2a5fc30a96f0d30d2a57c28c30ccd127659e1a54a7527e1a610da92e6b86984370a27639d7f4d256fb54ff3f9fcfe7f3675dd0f6b7c4a710ffe6d3794d8270594c16a329ba0bf416ea4e9d1d2ed2e9ae9f6976951e8e921d31ba7da548f1d9d6e4374864385b19f0b633e16c67bbfeeffc2c49f649d8cf82bdef7028a06080001028a130281526c279e0109d38040a01075028a030281543a1008a402050083a81d8b33400028a00c01cd6b8afe38405408256783c83c825b899cc43725826307914551dc5517c50450751426a03bf9e28a9b521c14edd47f045075160a74d8a0a72e284c2688fa1ce09d5e0ea9c3a6be97ba59e0a6c16ebd25f5995ae563f3cf25b899cc42f25f263e79028b3b02e840a88605008140a00a0e08000502808004000112a4d800160514018039357152c7080a8106560b08e0f20b3af133990c96098c1e728efb6c28aa2be18239ddb6d0e84278f8608e776d0e140af3b08a70c11cc38534714ea4039870a8de11075cc3854671830be2b0d957ec23b36fcb36e5b66dce6cdbc4c42725b36e6366df9028b3b028140a88605008140a0ea05142605006145400028140580200008556000a28030072a2a67e1015020b1ee0a2c1e412dd2e2f883e4b04c60f2945f4928ae90a0c51140a7fe9f3a5144efd40544f4edd431445031450154a88ea1fa05d445d4a5430e9f88a6ee99ba5ce957c9185f8cc0643110758ca86ea17956e557f3cf25b899cc41725a84ea0ff263e79028b3b028140b85867605008140a0cec0a280c0a00c10a0800102808004000102a08014500600e4cbc54a9c202a041505c14583c825b899cc86cbf8263079028b3b028140ba102a218140a00c1002820102808004000102a0001450065403951529f02a02a041e414583c825ba4e620792c1627c1e40a2cec0a0502e840a940f028040a05154070051824ffc0040141d404002000081da00014500600e4dbc54b7c202a0414fdc1611c1e412dc4ce620392c13183c8a1301bcc5018ee66280dd358a13053ef140608cc5098a1309bf9e28ee662ba2829f38a08cc5747608a08cc5045747628a28ed36e82e8208cd3df19b08e33e792dc4ce61ff92c666309eb814279e00d900002050281410c4201028041d40b080c0d0c229000040a8000584018039870a63e108502553a2ef713bdf37b2db36ef2fdec977b31def9]:=by decide +kernel
theorem a10:Q 160 [0x573bc514586555bc5045075142628b0c20bee1045075140708b4d208b3306762cce984184f779d823384f879d9e8e0c20cee135963e8bf5f3eb2dc4f9627392fd663f5f6c516362fa530406280c114517d8d82b32982031592f045f63653c5b04e08adab94c101c6deaf617cf2f617fd05baf4deba962faf3a96e2673137c97af3c98f46f6d851446680de746db6d0e8414f00de746db43a91586d4630af2784394630a4574884101e51d2cb0ee761f18af0617f2293611d27ca4cb69339a4e26c2792d27cf2635ea4846914fd8ca07d01c4945036a021b59a8632818a24537602a9f747108db5752950c6536af1abf8c2fc8c82038cfa6b8ec8630bf1944b0f47944b705b9cd125a2ab3a3cf26300800089020102820009108100a0810280a975040817108110a09d10c09d9ea0432810751eb3ab2dd3b3cb25b899ced25b3cb26367b6051406050281742054290e760502833b028a030280304002050282020010010280804da4c0340042a32a9015020f20a2c1e412dd273135c960f20b13ea37abd561caa36daa0351aadabcb0ab0c309af06d03c20361c30b2e186186670ccd866b8618548f861a515784d70cee135e4d970c2c33c7e1a4b0745b46fcb46e5b68dd8f768df9626392f9318a031407ec6fd298228228a0301bcc501fb1b5ffc12982b31592f045f406db798a030466280fd539d4cf29e2d8274e5d19ff7d74f17041d4affd79d657cb19f1339ea24bf26314062fb1bc5fa530450183a8a280c06f31407e8a08a0acc5045f5b71b65fa6b2980c1598a030751427ea9be531538f465fdf5d3c3c10752bdf5e75557f92dc4ce7a92f931af52f53b0d453f62893be9ad3b1450142c0da8a7a89ad3b3d44d68574072d4ec1586e022b84378b1586d462b15cf6490190c0602aabaa9f222c23a3ca32b613d8cf44e68c4d1123f9318298a030282994d547028a0350e9452050089414c0298156453f40000a53018150007a0045375827028042a0df47a53192480758f77516ef2ecad26c67bae2fba243f263028a0302814554fc0a280f43a55e8940205028028156400028205142605400008010aa84c0a05042605194c709b498c904783800f20a2c1e4195f2c67c4ce6088fe0b13e280c5018a0316197d29822822fa0335bcc50182a878a0384504505662822d30a96f4afffa3a61f6174eff041d517acaf5e580f633e2673d4477e4c60acc101d20b0dfac82cacc14410dacd7ff607c135b2a778203f6952bfdd19ad90487486e966944eef6594593da2cf72b649d8cf899ccf625f9ef9e4c6bd4bd4ec367a8a73d4538a24efa6b4ec52142c050b036a242fa038a83a76522b8436a4bca4570fa8938af26a3158ae7b218ec3b3e7b218ec0553754be445168f28cad84f633d189a31344467e4c6280c51406280e197d298228228a0301bcc501c2282282b314114153fc501d30aa4f4b2f474c3ec2eaa3ea8b820ea8bd79d656c07b19f13e5ea22ff263]:=by decide +kernel
theorem a11:Q 176 [0x5ea48951940fab34ebb1244a8ca0606d4f4378b4ec423f7d8a428a71121b44c28364931941b90b20341b0d9ae22815a1d67792231144b9747944b6a9cd1e5125a2b4bf2637568f5617516daa134555a1dd1755583746144d7080d18459dc22eb080e199c33345873316116670e8d135a34ba5f689ae1619d187544d709a3e89acb8f45daf9b596ed7cfece62bb92ed7c80d67f01b25e0359b06e6b01acee033580cd6033580f562dc0783d180d96e3784e666b35acde6bd596735970e8b621f9699cb7cb13ec439cc56f25e1da385c2ed8e230d851d80f0a3b01e1de1d849e5181728c0b877851d80f0ee199e874229c58605d0817421c67c28170b8bae8de8db0c47600a5bb8bc8bc8b2b158171df2c567258a631d80c76031d8ed46a3591d4628ec760357fde63b599c763b49a8c5579d65f1476aefab6e3b018ae778ec26a36db6e36a73a99e28ee368778a7cb9ece2995e5bf96dfcf32b95f2c0bc4f962af92f931e1dec3b775dbdc71746f40bb0a3b01e170ec76affe876180b860aebe140b85c3bd0e2c3c586237a102e1de23b0d8c1b1b6188ec014b6717916562acae2b02e3be58aae4b14c7877b3b95ca8b89a30d9d1db6f43b6874230170c15afd08173b8a21b183630ef161e2c310e840b877b0c47600a8b17916562b02e2f23be58a9e4b14c7a5866795d2c333c2aa0336561ccf2a29ca8172b877b0efd01e172a29b88c3616501e976180b8600bc28170a6bae8d28db0365005958ac238bc8b2b159d71df2e9258a6335586664aa6aac3609c9155019aab0d64f25537264ab85255c5464e253761648a6e38aa3b11e38934554066aa69a69ba366e34d569cd174a68a6aaae37dc6e371aae36163dc768b87986570b02f0c4c54725c2630b2380080401188c4a2a00157dd66010104af7842ac7eaf388504ae7b6aeacf80546d959884101a55bc0223f7d4036a110ac6eb17a0230a111b0d1f1e7aba4854c32d7cb57e7995caf9605e27cb14fc96b13ac3fc98f4b0ccf2ba58707855407a1ca9b2b0f079502e5728f617d01e176371128a3616501e1761802f0c0178502e14d75d1a51b606ca052b0b8ed174f34cae9605c77cba597fa4c795866795ca8ed60fc2aa03c3bca9ac32550b03e570ef6170bb1a48c15170aa84f0bb0c05c30565f0a05c29aaaa3298e36c0d71aa7a7802f22a2c5e45958ac0bc3cb14dc962b13e3b01aa031dabfea8ee561aaafbca2ab4ab8f080c59dc213861a61167708b0b0e67a386152fc586184561ccc5a4b4f45dae576be6d6c0bb46fcb147c976b318a03140628b1b8dabde0b055e71411486ac7d26b06766b607c50182fb14d709acd74d2a57822cec114a74830830cec870830968e8b603e56c07b02ec07f2c51725b01fcfacc615df015d700b00566a573c28d895014d2ae38a404110c214873b10a021a6668862915d3ea10d2a53a84434ccd0158845708850ae942a42aa4b2f45def9bdcaef6c0bb09fcbbd89ff7b56fef663719d5b705ab5e0bc9ab4edabab3e0b6d5d660b0190d597a6921d243563e92180d587607e90190e9c99ae921d2a6ba93e4301d33344bd96721d393a6679335d383219efe79f90e764321cec87a964e8be79e4b713e589ee277aafeabbf263]:=by decide +kernel
theorem a12:Q 192 [0x65476b83e570aa84cd61e542def95c3bdb0b95c29b860a8bb6570a30170c30c32a0135502e140b85d81ae3005e45458bc8a5b17984e634f92c5627c76b6bab08ec270b6c761361aab638ec556186135c20349c22cee1161a4762c22c333a7561adfe2cee1018b3b84270c22b0c5a4c1745daf9b596ed7cc4ce634b92ed6630082fb0085bdc0310601028213008020405408150288082642059198150410a10a16ef424a1021552c69028140b3cb28b679e4b68339b2347b2b73b2c4f82b6782d305060b2084d9598213641a416416594f05901b29ec0f820364141ac0e439d82439dd2cb21d283619d06c9ad074b6506cb3ab233675303d16c2bf3c96e2673615c687615d6df615cc63b5b5c501badb14260ad9e280dd1426e8a08a1304263374760a4c1198a08ae8ec51451da6dd05d401c10467c8ccc0719f3c96e267319dc9633627c020acc0216c700c0d8053201008001800a0a0590104c840b23302a0820810b5fa102042aa1ffe920502cf2c97fecf3c96e26736496cad6ecb13e280c501ba5374a603045045140603798a0374d71b99ba6b29e8c1598a030751426e8aeea2820314115d5194c54f5d27eba0ba083a97efac4f5e792dc2ce7a92f9318a031406e94dd29822822badb14060acc50182331406ec6ddd4a6080c5045754653153cf49fae82e820ea5f7eb13d79e4b70b797f525f26394361b01aedc61b05affe1b56d963729ae36032986c161b4f1ed05b06ee305caaca0b35b8f460b35cba357594f6c63b16ec1fcaacbe3611f92df8ce7e389b9fe4bf1f3c98fd65c6cb2035986fa6ce2d16436af786d90d9afdd186d94efd1df71fa1b35fad3f86fd54fe75586c37d359b03e1b35a27b55aed10dafee5f3f25b899cd7f725afeeb57afefcf2630180d7ff01f4c07a8cf16af3acd66b301b03e9dba3aec1bb06eb35ffe467ef9a4ebbd576c5b97bfc96e2673189c96c5bf3c98c59d8203957ff0466cb29e080c1199ad81f0406283682c8208cc104667b94504104104555aac194194f6cb20b2ebe5d68be4b6d7b9cc61f25baf975b13e280c501ba2ba282280c11450180de6280dd358a0304d6280c1598a030751426e8a08a080c5045754653153af49fae82e820ea5e7eab53ebcf25b859cf525f2631406280dd15d1411411636c978a0375b6280c1198a037636094c1018a08aea8ca62a74e93f5d05d041d4bc7d569fd79e4b70b39eae2bf263d569fd647ac0f53deabb619d76c43eaf391ea7bd4f6c37b16faaef5d58e7621c60f81b46ec07ea9cfb2bebbadb01edf7e6e46c2bfed775b81b0dec2b9ecf6c37b0debbadb0aecbb86dd45d4757406db79faea2ea25345d4757407ee2fd45d51b6db7efa9b74378b0da28fa030de2d1d5101ad1eb3fb0be8c0cb9f81f30b2dc0ce703e457f25f263]:=by decide +kernel
theorem a13:Q 208 [0x1d5f1d545d45b6a84d1557a776dd5560dd175135afeed03ba0345d858c7761d5d01b0e66e84d161c2aabc2a37bba344d68d2d06fb44d70b0ce8c3aa26bb4d4f44d6633a2ff7cf25bfdf3fb398d9e4bfdb0ee035efc078b01acd8373580d79f019ac066b6d7c066b01eac5b80d7b7d19ad97e3553cd66b5ebcd7ab2ce6b317db07621d87761dcb6c3b98d887398d8ed93fac97ab08ec070b6fd0186d50dfa2ab0c309ae10186e1140708b0d2c3593c584586935fac138a0384062eb0ccc370a2c316909a2c27c84cb613e626731afc976b3186c10d82080c068821b29b3eb3d30406c80fa6c0f8203441f5647f416406535e3d45f485c361b65661b6da282bb2ca3ab3a9ecc573df3c96e26733d92cf6ba3f26381b84c8086e3a1b26130984b30125c7090db8d7ff8e93091192c88ca6238486c4793515e121b24984944366b2492592510d9ac98593592886db64a24b2bd3af3e4924a24a2a989eaf3c96d539ab135496aae7fc98fd65c6cb20359a2c86d63f0db21b59fabcb86fde9a89e903b8fd0df4fd5e1c36e35504f5586d13daad768aad7f730df92dc4ce6bfb92d7f75dbd7f7e793182980080406c08c09454002535980400505e8453f579710a0230d80532014c8f5058dd7a114d935a511c08c2a446d208e92a52eeee985eef2ecaddf9c4ce6e92dd5d7f931c6d78f96360394071bc5cb938d94e5a56bf8406cb79c20386101d30d3a386987266b840749ae101d2338666538562fa7470d2a1fc39386940fe9a4c47611d80fe580f95b01ff3899cd80f25f26301b0000d80490d80e86d00006ca6c1b80498bd0837eaf0e1d4006c02846828446d04c80da44206e486c121b6406492924522a984eaf2e96d563dd5717d525aababf2634ca48951940a05980a4a28caafa6818ab51955aed03145177f5ec5194bbbc519481b92a329184a05f198cc664059d55660faaf9e4b71339aaf95592d56ba7aad89f44f68aa8aa8a3aeb2b329ed8c7197d54514515fdd144f6bfbaede8eb2a329ed1599ed7674562745144f6eaebea13a3ff6f28acd55513daababca813cbcaac1baad194f6bbadcabb55ae9eabeda3d3d5747d647aae7fa9ef579d6d76b5baec6af45c8f53dea7b5abf55deabbadeac73ae6eb97ad2eb0faacfaa83e8fbae4ed33eae07a30f23433d01f5c7d91791b0de69f9ed775badae2ecbb9ed81f046608a0da0b2082084c1d41098a0b2082eb041041d4101c2290c104599833b1666d384184119c34b059d4119b2b375a2dd7cfacb713398d6ecbfbacc6ebedeb5bd427ac0f53dd6d8b7d57633d5e75b09ea7bd7562df519ea33adeaf3adb68f03585d927d5417479c675b09b7df2391bad00f19d6e06c37d6db47759ecf661fd6c675b75b2ee0acc10d828828ea080d959828828828828ea6b62dc101b26b051051a7dd18203f4121ba89ad13586d145164668eacea89ed167be59272dc4ce67b5c3cf6cbff263557071406a9ac50982fb1406284c55455450450427aaa282282331411555451455655415583704119f233458cf9e4b6c339cc6a7258cd89f]:=by decide +kernel
theorem a14:R 224 8 (p [0x1d80c76031dc0c76a31d94c7628ed46db1dacce280c7603157ef1d84c76db6d94d46280e3628eca63b1636bff8a3b8dc6c5427c52984cc8f09f213e427cc4ce639392f93194c065301ba537582729fa537526eb6d46b33fb8b2980dd19a4c26ea8dd6db6fdc594dd49baa38d94d48749faebaea12e9b7616643c2e270be792dc2e2638f92f9318a031407e8be8a080c50458db25e280fd6d8a030466280fd8d8253040603045f565f298ac97a8fe917fbe82847820ea63feabf3ebcf25b899cf565ff9318a031426e8ae8a08a084c51dafbe284c1d450982beb8a0374760a4c1198a0ebaba3b14514769b741750870411998ee33e467cf25b899cc717258cf929b04ea94c06a80dd51bac13abe94dd54a603609de65301ba5374a70e2ca7094fd99b0e67e9aca60384669309fbab0e129c293f5d85d41fe176168b85f30b63df92dc2e2637b92f9318a03145018a03865f4a6080c5045140603798a038450450566280c1161998a03f4066b798a030466280e9869358b4c3ec2ea0ee083aa2f5e755f3d80f2dc4ce7a8ddfc98c11982283682c8208213075042628ac820bac1041075040708a08208b3306762ccda7083083ac34b0590466cacdd6c23baf9f596e26731b9c96eb31bafb68bae80f50dba8ba8a8d17582747574061b5fffd45d45468eaa364be37ea8eee86f168a2886d668e2d1d5159af8ebdfda8c0cc6f81f3c96e067381c4c6d725f263])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (A (s a2) (A (s a3) (A (s a4) (A (s a5) (A (s a6) (A (s a7) (A (s a8) (A (s a9) (A (s a10) (A (s a11) (A (s a12) (A (s a13) (s a14)))))))))))))))
end Cp11u2d2
namespace Cp11u2d1
def R:=j7 B p11u2d1 p11u2d2 232 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d1 i n:=d1 Cp11u2d2.safe ok
theorem a0:Q 0 [0x85f3b798fcede6373b7aabcc5e76f403989d28e5973ef945cfbeb5f23f8ffc77ee273efb89d8fe2df123af1d00ebc70d7a2f92dc4ce60a725bf7f9e4c60330f80de60330b80db6036d80d6603d7c693f59f80de6db3df80d06feb46380de78b01acc06b33b79dbf501b6d27e9af0191dcebe8afc5fad0efeb59869d16b27307ac9f9e4b6e2f39ac9d74fc98db6607359d7db79b6db6cf7edb7997fdb703a5e6db79b6db6cf7edb79e2d28edb81b6d27e7bf3dfe2d35e8af3af9d3d28e94f81e6f1676f4a7a51e075bcd9f7cbee5ef11fe6c31e8b67bf2e2f2db3dce6cf7e410e4be4c65e72efcccbaef399bccb9e5c749f96fcb6e5afb5969d27ef32cfaa5d27ef349fa4fcebe93fb5965d27f6b49f963cb0e93f79dacafe93f41ba4fcf7e7bf5b793bc9cf6b49fadbc6ef6b1638afed61ff0c3a2f9e6572be4ecf13e581fc97c98c065770180c0656f01959f46b33b780de655f2ab80c078b4d7accfbe9af599dbc06f3d4078b5b7a6bd28e4dff5dac76e9af599dbd6de54f1ab8adc46e8aff5b87d15e7d70bfa2d64fcac9cb7133981dc96b27e793180ca8e030194fc06f3c5b2ca6e52f5980f529380de651f54b80de78b01acc06b328b80f501943ca0e7bf54b80de64ff27b80de69af277939d35e94726f91bc7ce3afc58d3c55e22f5985dd17cf32b95f281f899cc0de067e4c64d7267ceed64c725f92dc95e4a7f5927fd75b24b923ed76b457921fd647f23bfaed7ebaddade68afb5fac8df6b4dba6dc72e36ff58a9fd75b233917c8ae44ff5a2bfd6e1f22390fc2de8be79e4b71339817c97c98f9e486e42f99909de73379a61c83e87720b903c80f6bf19d7de675f79a4fcebe75f3afdac7fe75fb59d7d0ee7bf3afa0dc7ee3ef3afbccebe93fb58f9ed69b74dba2bd0ef6b43b8a7ed675f0b3a2f9e79e7942bc4ce605725f28efc58f7cd63d7c59d3d28f8b1e7e2cf0e7dfc5bcc78e7b73a7e2ce9f8b3c38efd15e7873b7e2d06f234579d3d28eb6f1db8ebcf0e76f5b78e9d28e39f1cba2bd29e7df3dfc8ff627710f885ff723463fed0ce7d754b857d16c47e792db11e2603f01bb11e27c98f1638f359d3d9674f1c39ade694f1bf9e1f1723a59d3f179b3dfb7ddbdf8b41be6f16787713e2e478b5b7acff16f34a78ddd35f8b1b7a1dff68c7cd9efd29e7df3dfe6f37fbcd855d16c47e792db11d08f1339b11c97c98c6636719c0e1703858d7c66eb19baeb63379c0c670385c8d8ffeb758cdd75b19bce076b1ab8d3fd76b75d6ed634791e6ff67d7463baf36eb463e6cfbe14f45b1bf9e4b6e87e580bc96c6f31b1be2633f19bd2c65e32718f8c5e968b7cd8c3c60e2ff17bd2c5df9b43be6cf7e2e76f7a1dde79b43bfec5be877fda1dc5ae2cf43ba0df362c715f8adc55e2a743b8a7c52e28f14389ff367bffd89df37fb3eba31ff79b0fb851d17cf3c96f9e6267301392f9d58cc4de331338cc4be3312b8cdd63375d6c6624fb58cd77eb3d3891fd6eb19baeb6337988fed6237117faed7eb70fdac44e21f10bfedd7fb75a31ff620f3d39f5cfae13745b1bf9e4b71339805c01ec6f31b1bfb7a881f53afeb9b599ed33fabcfa6b33deb23d4f6b33d9efd78ec77d5e6bb5e3accf7ae6c3fe87741beaf3457acd15e75fcd9efe467bffde6f379b0fb9e9cfae7d7097a2d83fcf25b899cd83fcb67c96c1f6d3d6c3de1e70efd6d99e8b745d6cf2e1d73cbd6d161cf0e3d6d1683f57b86fd168b7adacbc36e8070d7869d07f5b41ff35b70b867c32e18f0c385fc2ee16f0b3a0ff9adcac2be1570a7851d07fc84fd11e137097a0ff9093847c22f2b403f210f0839f5c1fe0f7077839c1be4b06ba33c19e0c705f82dc15fcb11d64ed9f593b67ddee0a725ac9d74ec1f593b07d80eb2704f825c11e08703f81dc9606f033817c0ae04fe408fb301f80dd88e4b017809d83fc807fb6017007b67c96c1fed801f9]:=by decide +kernel
theorem a1:R 16 11 (p [0x1bcde6db01b6c06b301ea136da55c06f3d533e0332380cede0330beb5b01bcdb67bf43facff53df9ddd06e033b780d6bfad6c269b76d979c060326b90df178b198cfc67ad6c3cf5be6b7cf25b899cc21e4be4c6957799c1de66e779d6ccbe95739fa67ce6e76f3179cbeb6727303977caee54726790bc7be38f1b38cdc4de2070f7877f9e792dc4ce610725f2636da55db687f79a55d1fedb3c3e2c270b81b6e067bf6dbce46db01a17db6136d9d7cb9e03c5dad30f233dfb6ce3e033b7e2ce2e13adc2d36e3d73a7c0c65e2673afa2dd168b7e792da2df9899cc1fe4be4c60379bcd52e0379b6cf7e0379accfbe03798cce1e037980de60343fbcd2aedb01acc063309b6d97ab2c0676f01ea136d971c06cb263907f16cb858c9c67ad6e575b3cbd6f9e5c6f133983dc97c98db670735a3fdb6db799efcdbedb81d2f36dbcdb6f367bf6da0dce9e63f6dc0db79b49fe6cf7e93f59f95bca6e4bf43b9d3d28e94f81e6ce9e7df4a7a51e075bcd9f7cdfe6f712fe6c3ae79767bf3c96d9ee7367bc4c1de4be4c60379bcd52e0379a1fcdde0379accfbe03798cd18e1345b80de6036d80db6f33dfacc063309b6ceefa9ddc0676f01ea136d96fc0652f25b905f1637f858c3c66b3ada11eb68badf3c96e26baf07392f931accdceb33c3accdbeb359bccede7b32b9e1d67d359f4cc6eb3e99dbcdae62f59a0dcf6b32ff96dcaceb3e99dbcd9e6c7257903c79e787e99f7cd7e7bf1af8c1c4afd33dd6cd6e7d70e7871f9e792dc4ce60df259abcd4fc98c06f379aa5c06f365acfc06f36dbccf7ea9701bcc6669f01bcc06f301e2c06db01acde676fd426db01ea03019dbc07a80db65afd180c94e407c5e2c662ff19aceb6697ada2eb7cf25b899cc1ae8cfe4c7ad6f5098ce06333dea3345bd6c27a9ef5d500fa8cf519d6f579c0ed655fd7d76b19d6c26b3f1e3c8dd62f719d6e067bf759ec675b3d9a3d07eaf741ff3c96e267306792f931a0ffb613343bcd52e137999fccee1379d2cf7e1345b99bccce137984ccbe138584e961332b84c668b7adc2c27af8c66627f18cc274b2d3955ca4e49ff19ede9633a58bbc67af3c86fd17cf3c96e267306392f93f780cc9e037980cc8e036db2db67775980f5f1b6cf7e0379accfbe0341bc2d18e0379b6c06db3df9efd667df01c2c06db49fa6bc064873afe2f170b43bfad661b745ac9e26b27e792db8bdb5eb2725f263])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp11u2d1
namespace Cp11u2d0
def R:=j7 B p11u2d0 p11u2d1 27 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p11u2d0 i n:=d1 Cp11u2d1.safe ok
theorem a0:R 0 1 (p [0x35c33d0bc31c2fc2dc2bc29c27c25c23e5bdebe23c21e59c1fc1dd67debc1bc19c17c15c13c11c0fc0dc0bc09c07c05c03d17cf3c96e267300725f263])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp11u2d0
theorem close11u2:¬b9 full b4 (b7.p6 11 2):=Cp11u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witnessV:Circuit:=⟨[⟨.or,[2,0]⟩,⟨.and,[3,6]⟩,⟨.or,[7,2]⟩,⟨.not,[5]⟩,⟨.or,[0,3]⟩,⟨.or,[9,7]⟩,⟨.and,[5,4]⟩,⟨.and,[1,8]⟩,⟨.not,[13]⟩,⟨.and,[1,6]⟩,⟨.or,[14,12]⟩,⟨.and,[10,11]⟩,⟨.or,[17,15]⟩,⟨.and,[18,16]⟩],19⟩
theorem upperV:HasCircuitSize 6 (fun x:Fin 6->Bool=>(18070748515690755882 : ℕ).testBit (tableIndex x)) 14 :=
 ⟨witnessV,by simp [witnessV,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_128118__k14
open PEqualNP.Outside.V_meta_128118__k14 in
theorem PEqualNP.Outside.V_meta_128118__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070748515690755882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070748515690755882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upperV, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := jr.b7.kg ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply r2.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply r2.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
