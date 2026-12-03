import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133832__k13
open PEqualNP.CircuitLowerBounds
private theorem qM0 {α}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
private theorem qM1 {α}{a:α}(b:α){l:List α}(h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
private theorem qM2:(false=true)=False:=Bool.false_eq_true
private theorem qM3 {a b:Nat}(h:Nat.beq a b=true):a=b:=Nat.eq_of_beq_eq_true h
private theorem qM4 {α}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
private theorem qM5 {α}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b∨a∈s:=Finset.mem_insert
private theorem qM8 (a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
private theorem qM9 {α}{a b:α}{l:List α}:a∈b::l↔a=b∨a∈l:=List.mem_cons
private theorem qMc (a b i:Nat):(a^^^b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor a b i
private theorem qMf (a b:Bool):((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
private theorem qMg (a:Bool):((!a)=true)=(a=false):=Bool.not_eq_true' a
private theorem qMi {α}[DecidableEq α]{a:α}{l:List α}:a∈l.toFinset↔a∈l:=List.mem_toFinset
abbrev qn:=BitVec 64
abbrev qN:=Fin 64
def zero:qn:=0
def ze:qn:=BitVec.allOnes 64
def qa (a:qn) : qn:= ~~~a
def bin (d:Nat) (a b:qn) : qn:=
 if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&&~~~b else ~~~a&&&b
def q7 (a:qn) : Prop:=a≠zero∧a≠ze
def qS (u:Bool) (d:Nat) : Prop:=d<2∨(u=true∧d<4)
def zT (d:Nat) : Nat:=if d=2 then 3 else if d=3 then 2 else d
theorem qO {u d} (h:qS u d) : d=0∨d=1∨(u=true∧d=2)∨(u=true∧d=3):=by
 rcases h with h | ⟨h,j⟩
 · omega
 · have:d=0∨d=1∨d=2∨d=3:=by omega
   rcases this with h1 | h1 | h1 | h1
   · exact Or.inl h1
   · exact Or.inr (Or.inl h1)
   · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
   · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem xw {u d} (h:qS u d) (a b:qn) : bin d a b=bin (zT d) b a:=by
 rcases qO h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,zT,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem q0q {u d} (h:qS u d) : qS u (zT d)∧zT (zT d)=d:=by
 rcases qO h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
 · exact ⟨Or.inl (by decide),rfl⟩
 · exact ⟨Or.inl (by decide),rfl⟩
 · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
 · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (f:qn) : Nat → Finset qn → Prop
 | 0,S=>S={f}∧q7 f
 | k+1,S=>∃ (U:Finset qn) (a b:qn) (d:Nat),qS u d∧S=insert a (insert b U) ∧
  q7 a∧q7 b∧a≠b ∧
  bin d a b∉insert a (insert b U)∧Live u f k (insert (bin d a b) U)
theorem Live.stop {u} {f:qn} (hp:q7 f) : Live u f 0 {f}:=⟨rfl,hp⟩
theorem Live.binary {u} {f:qn} {k:Nat} {U:Finset qn} {a b:qn} {d:Nat} (hd:qS u d)
  (ha:q7 a) (hb:q7 b) (hab:a≠b)
  (h5:bin d a b∉insert a (insert b U)) (tail:Live u f k (insert (bin d a b) U)) :
  Live u f (k+1) (insert a (insert b U)):=
 ⟨U,a,b,d,hd,rfl,ha,hb,hab,h5,tail⟩
theorem Live.ind {u} {f:qn} {motive:∀ (k:Nat) (S:Finset qn),Live u f k S → Prop}
  (stop:∀ (hp:q7 f),motive 0 {f} (Live.stop hp))
  (binary:∀ {k:Nat} {U:Finset qn} {a b:qn} {d:Nat} (hd:qS u d)
   (ha:q7 a) (hb:q7 b) (hab:a≠b)
   (h5:bin d a b∉insert a (insert b U)) (tail:Live u f k (insert (bin d a b) U)),
   motive k (insert (bin d a b) U) tail →
   motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab h5 tail))
  {k:Nat} {S:Finset qn} (h:Live u f k S) : motive k S h:=by
 induction k generalizing S with
 | zero =>
  obtain ⟨rfl,hp⟩:=h;exact stop hp
 | succ k ih =>
  obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h;exact binary hd ha hb hab hf tail (ih tail)
private lemma k5 {u f k S} (h:Live u f k S) : ∀ a∈S,q7 a:=by
 induction h using Live.ind with
 | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm▸hp
 | binary hd ha hb hab hf _ ih =>
  simp only [Finset.forall_mem_insert];exact ⟨ha,hb,fun a h=>ih a (qM0 h)⟩
private lemma vx {u f k S} (h:Live u f k S) : S.card≤k+1:=by
 induction h using Live.ind with
 | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
 | @binary k U a b d hd ha hb hab hf _ ih =>
  have hu:bin d a b∉U:=fun hm=>hf (qM0 (qM0 hm));rw [Finset.card_insert_of_notMem hu] at ih;have h1:=Finset.card_insert_le (a:=a) (s:=insert b U);have h2:=Finset.card_insert_le (a:=b) (s:=U);omega
def bit (i:qN) (a:qn) : Bool:=a.getLsbD i.val
private lemma qp (i) : bit i zero=false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma qB (i) : bit i ze=true:=by simp only [bit,ze,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma qo (i) (a:qn) : bit i (qa a)=!(bit i a):=by simp only [bit,qa,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma qE (i d) (a b:qn) : bit i (bin d a b) =
  (if d=0 then bit i a&&bit i b else if d=1 then bit i a||bit i b else
   if d=2 then bit i a&&!(bit i b) else !(bit i a)&&bit i b):=by
 unfold bin
 split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem qh {a b:qn} (h:∀ i,bit i a=bit i b) : a=b:=
 BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def vP (u:Bool) (a:qn) : qn:=if u&&bit 0 a then qa a else a
theorem q0r (a:qn) : vP false a=a:=rfl
theorem q1m (a:qn) : bit 0 (vP true a)=false:=by
 cases h:bit 0 a <;> simp only [vP,h,Bool.and_false,Bool.and_true,qM2,ite_false,ite_true,qo,Bool.not_true]
theorem xS {u} {a:qn} (h:bit 0 a=false) : vP u a=a:=by simp only [vP,h,Bool.and_false,qM2,ite_false]
theorem neg_neg' (a:qn) : qa (qa a)=a:=by simp only [qa,BitVec.not_not]
theorem q0c (a:qn) : vP true (qa a)=vP true a:=by
 cases h:bit 0 a <;> simp only [vP,qo,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,qM2,ite_true,ite_false,neg_neg']
theorem xT {a:qn} (h:q7 (qa a)) : q7 a:=by
 refine ⟨?_,?_⟩
 · rintro rfl;exact h.2 (by decide)
 · rintro rfl;exact h.1 (by decide)
theorem xU {u} {a:qn} (h:q7 (vP u a)) : q7 a:=by
 unfold vP at h
 split at h
 · exact xT h
 · exact h
def v5 (d:Bool) (a b:qn):=if d then a|||b else a&&&b
theorem qu (i) (d:Bool) (a b:qn) : bit i (v5 d a b) =
 (if d then bit i a||bit i b else bit i a&&bit i b):=by cases d <;> [simp only [v5,bit,qM2,ite_false,BitVec.getLsbD_and];simp only [v5,bit,ite_true,BitVec.getLsbD_or]]
theorem q0s (d:Bool) (a b:qn) :
   ∃ e,e<4∧vP true (v5 d a b)=bin e (vP true a) (vP true b):=by
 refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
   else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
 · split_ifs <;> omega
 · apply qh
   intro i
   cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
    simp only [vP,qu,ha,hb,qE,qo,Bool.and_true,Bool.and_false,
     Bool.or_false,Bool.or_true,qM2,ite_true,ite_false] <;>
    cases bit i a <;> cases bit i b <;> rfl
def gv (w:List qn) (g:Gate) : qn:=
 let xs:=g.inputs.map (fun i=>w.getD i zero)
 match g.op with
 | .and=>xs.foldr (v5 false) ze
 | .or=>xs.foldr (v5 true) zero
 | .not=>qa (xs.headD zero)
 | _=>zero
def jJ:List Gate → List qn → List qn
 | [],w=>w
 | g :: gs,w=>jJ gs (w++[gv w g])
def j1 (w:List qn) (v:qn) : Prop:=v∈w∨¬q7 v
def zf (u:Bool) (w:List qn) (v:qn) : Prop:=j1 w (vP u v)
private lemma xx (a:qn) :
  bin 0 a ze=a∧bin 1 a zero=a ∧
  bin 0 a zero=zero∧bin 1 a ze=ze ∧
  bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a ∧
  bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a ∧
  bin 0 ze a=a∧bin 1 ze a=ze:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply qh <;> intro i <;>
  simp only [qE,qp,qB,Nat.reduceEqDiff,ite_false,ite_true,
   Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
   Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma q16:qa zero=ze∧qa ze=zero:=by decide
private lemma zl {w:List qn} {a:qn} (h:j1 w a) :
   a=zero∨a=ze∨a∈w∧q7 a:=by
 by_cases hz:a=zero
 · exact Or.inl hz
 by_cases ho:a=ze
 · exact Or.inr (Or.inl ho)
 exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def z6 (u:Bool) (w:List qn) (z:qn) : Prop:=
 ∃ d a b,qS u d∧a∈w∧b∈w∧q7 a∧q7 b∧a≠b∧z=bin d a b
private lemma q0d {u w a b} (d:Nat) (hd:qS u d) (ha:j1 w a) (hb:j1 w b)
   (no:u=true → a≠ze∧b≠ze) :
   j1 w (bin d a b)∨z6 u w (bin d a b):=by
 have rz:j1 w zero:=Or.inr (fun h=>h.1 rfl);have ro:j1 w ze:=Or.inr (fun h=>h.2 rfl);obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=xx a;obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=xx b
 by_cases he:a=b
 · subst b
   left;rcases qO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
   · exact a5.symm▸ha
   · exact a6.symm▸ha
   · exact a7.symm▸rz
   · exact a8.symm▸rz
 rcases zl ha with rfl | rfl | ⟨ham,h5⟩
 · left
   rcases qO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
   · exact b13.symm▸rz
   · exact b14.symm▸hb
   · exact b11.symm▸rz
   · exact b10.symm▸hb
 · left
   rcases qO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
   · exact b15.symm▸hb
   · exact b16.symm▸ro
   · exact absurd rfl (no hu).1
   · exact absurd rfl (no hu).1
 rcases zl hb with rfl | rfl | ⟨hbm,f⟩
 · left
   rcases qO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
   · exact a3.symm▸rz
   · exact a2.symm▸ha
   · exact a9.symm▸ha
   · exact a12.symm▸rz
 · left
   rcases qO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
   · exact a1.symm▸ha
   · exact a4.symm▸ro
   · exact absurd rfl (no hu).2
   · exact absurd rfl (no hu).2
 exact Or.inr ⟨d,a,b,hd,ham,hbm,h5,f,he,rfl⟩
theorem k6 (a:qn) : vP true a≠ze:=by
 intro h
 have:=q1m a
 rw [h,qB] at this;exact Bool.noConfusion this
theorem kS {u w a b} (d:Bool) (ha:zf u w a) (hb:zf u w b) :
   zf u w (v5 d a b)∨z6 u w (vP u (v5 d a b)):=by
 cases u
 · have e:v5 d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
   have h:=q0d (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
   unfold zf;simp only [q0r] at h ⊢;rwa [e]
 · obtain ⟨e,he,eq⟩:=q0s d a b
   unfold zf;rw [eq];exact q0d e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨k6 a,k6 b⟩)
theorem vf {u w} {v:qn} (h:v=zero∨v=ze) : zf u w v:=by
 refine Or.inr fun hp=>?_
 have:=xU hp
 rcases h with rfl | rfl
 · exact this.1 rfl
 · exact this.2 rfl
private lemma zB {u} (w:List qn) (i:Nat) : zf u (w.map (vP u)) (w.getD i zero):=by
 simp only [List.getD_eq_getElem?_getD];cases h:w[i]? with
 | none=>exact vf (Or.inl rfl)
 | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem q17 {w a} (h:zf true w a) : zf true w (qa a):=by
 unfold zf;rwa [q0c]
def isNot (g:Gate) : Bool:=match g.op with
 | .not=>true
 | _=>false
private lemma q18 (u:Bool) (w:List qn) (g:Gate)
   (h:g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
   (mono:u=false → isNot g=false) :
   zf u (w.map (vP u)) (gv w g)∨(isNot g=false∧z6 u (w.map (vP u)) (vP u (gv w g))):=by
 obtain ⟨o,l⟩:=g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h;obtain ⟨ho,hl⟩:=h
 have h5 (d:Bool) : zf u (w.map (vP u)) ((l.map (fun i=>w.getD i zero)).foldr (v5 d) (if d then zero else ze)) ∨
     z6 u (w.map (vP u)) (vP u ((l.map (fun i=>w.getD i zero)).foldr (v5 d) (if d then zero else ze))):=by
   have f (v:qn) : v5 d v (if d then zero else ze)=v:=by
     apply qh;intro i;cases d <;> [simp only [ite_false,qM2,qu,qB,Bool.and_true];simp only [ite_true,qu,qp,Bool.or_false]]
   cases l with
   | nil=>exact Or.inl (vf (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
   | cons i l =>
     cases l with
     | nil =>
      simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,f];exact Or.inl (zB w i)
     | cons j l =>
      cases l with
      | cons a l=>simp only [List.length_cons] at hl;omega
      | nil =>
       simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,f];exact kS d (zB w i) (zB w j)
 rcases ho with rfl | rfl | rfl
 · exact (h5 false).imp id (fun h=>⟨rfl,h⟩)
 · exact (h5 true).imp id (fun h=>⟨rfl,h⟩)
 · cases u
   · exact Bool.noConfusion (mono rfl)
   left;cases l with
   | nil=>exact vf (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,q16]))
   | cons i l=>exact q17 (zB w i)
private lemma kU {u f} {w:List qn} {z:qn} {k S c} (h:Live u f k S)
   (hz:j1 w z∨(c=1∧z6 u w z)) (sub:∀ a∈S,a∈w++[z]) :
   ∃ k' S', k'≤k+c∧Live u f k' S'∧∀ a∈S', a∈w:=by
 by_cases hm:z∈S
 · by_cases hw:z∈w
   · refine ⟨k,S,by omega,h,?_⟩
     intro a ha;have hu:a∈w∨a=z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp;rcases hu with hu | rfl
     · exact hu
     · exact hw
   · have hp:=k5 h z hm
     rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
     · exact False.elim ((hr.resolve_left hw) hp)
     · subst z
       let U:=S.erase (bin d a b)
       have ht:Live u f k (insert (bin d a b) U):=(Finset.insert_erase hm).symm▸h
       have hu:∀ v∈U,v∈w:=by
        intro v hv;obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv;exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
       have hf:bin d a b∉insert a (insert b U):=by
        intro hh;rcases Finset.mem_insert.mp hh with eq | u
        · exact hw (eq.symm▸ha)
        rcases Finset.mem_insert.mp u with eq | u
        · exact hw (eq.symm▸hb)
        · exact hw (hu _ u)
       exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
 · refine ⟨k,S,by omega,h,?_⟩
   intro a ha;have hn:a≠z:=fun hh=>hm (hh▸ha);exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma q1n {u f} (gs:List Gate) (w:List qn)
  (legal:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
  (mono:u=false → ∀ g∈gs,isNot g=false)
  (hp:q7 f) (hout:f∈(jJ gs w).map (vP u)) :
  ∃ k S,k≤gs.countP (fun g=>!isNot g)∧Live u f k S∧∀ a∈S,a∈w.map (vP u):=by
 induction gs generalizing w with
 | nil=>exact ⟨0,{f},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
 | cons g gs ih =>
  obtain ⟨k,S,hk,ht,hs⟩:=ih (w++[gv w g]) (fun a ha=>legal a (qM1 _ ha))
   (fun hu a ha=>mono hu a (qM1 _ ha)) hout
  have rep:=q18 u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..));rw [List.map_append] at hs
  have rep':j1 (w.map (vP u)) (vP u (gv w g)) ∨
    ((if isNot g then 0 else 1)=1∧z6 u (w.map (vP u)) (vP u (gv w g))):=
   rep.imp id (fun h=>⟨by simp only [h.1,qM2,ite_false],h.2⟩)
  obtain ⟨l,T,hl,hu,hT⟩:=kU ht rep' hs;refine ⟨l,T,?_,hu,hT⟩;rw [List.countP_cons];cases hn:isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,qM2,ite_true,ite_false] at hl ⊢ <;> omega
private lemma q19 (i) (w:List qn) (j:Nat) :
  (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases w[j]? with
 | none=>exact (qp _).symm
 | some a=>rfl
private lemma q1o (i) (g:Gate) (w:List qn)
   (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
   bit i (gv w g)=g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
 obtain ⟨o,l⟩:=g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;simp only [gv,q19];rcases hg with rfl | rfl | rfl
 · induction l with
   | nil=>exact qB _
   | cons a l ih =>
    change bit i (v5 false _ _)=(_&&_);rw [qu];exact congrArg (fun x=>bit i (w.getD a zero)&&x) ih
 · induction l with
   | nil=>exact qp _
   | cons a l ih =>
    change bit i (v5 true _ _)=(_||_);rw [qu];exact congrArg (fun x=>bit i (w.getD a zero)||x) ih
 · cases l with
   | nil =>
    change bit i (qa zero)=!false;rw [qo,qp]
   | cons a l=>exact qo _ _
private lemma x8 (gs:List Gate) (i) (w:List qn)
  (hg:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
  (jJ gs w).map (bit i) =
  gs.foldl (fun (l:List Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  change (jJ gs (w++[gv w g])).map _=_;rw [ih _ (fun a ha=>hg a (qM1 _ ha))];simp only [List.foldl_cons,List.map_append,List.map_singleton,q1o i g w (hg g (List.mem_cons_self ..))]
abbrev qG (R:Type):=R → Bool
def zC {R} (a:qG R) : qG R:=fun r=>!(a r)
def qL {R} (isOr:Bool) (a b:qG R) : qG R:=
 if isOr then fun r=>a r||b r else fun r=>a r&&b r
def zg {R} (d:Nat) (a b:qG R) : qG R:=
 if d=0 then qL false a b else if d=1 then qL true a b else
  if d=2 then qL false a (zC b) else qL false (zC a) b
def qq {R} (a:qG R) : Prop:= ∃ b:Bool,a=fun _=>b
noncomputable def cost {R} (a:qG R) : Nat:=by
 classical exact if qq a then 1 else 0
noncomputable def mass {R} (xs:List (qG R)) : Nat:=(xs.map cost).sum
def q6 {R} (u:Bool) (pool:List (qG R)) (v:qG R) : Prop:=
 v∈pool∨qq v∨(u=true∧zC v∈pool)
def ki {R} (u:Bool) (pool xs:List (qG R)):= ∀ a∈xs,q6 u pool a
def Reach {R} (u:Bool) (roots:List (qG R)) : Nat → List (qG R) → Prop
 | 0,b=>b=roots
 | p+1,c=>∃ (op:Bool) (bank:List (qG R)) (a b:qG R),Reach u roots p bank∧q6 u bank a ∧
  q6 u bank b∧c=qL op a b :: bank
theorem Reach.start {R u} {roots:List (qG R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (qG R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
  (ha:q6 u bank a) (hb:q6 u bank b) : Reach u roots (p+1) (qL op a b :: bank):=
 ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (qG R)} {motive:∀ p bank,Reach u roots p bank → Prop}
  (start:motive 0 roots Reach.start)
  (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:q6 u bank a)
   (hb:q6 u bank b),motive p bank h →
   motive (p+1) (qL op a b :: bank) (Reach.two op h ha hb))
  {p bank} (h:Reach u roots p bank) : motive p bank h:=by
 induction p generalizing bank with
 | zero=>obtain rfl:=h;exact start
 | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def qb {α : Type} (f:Bool) (x : α) (xs:List α):=if f then x :: xs else xs
def Run {R} (u:Bool) (goal:qG R) : Nat → List (qG R) → Prop
 | 0,zs=>List.Perm [goal] zs
 | s+1,zs=>∃ (op:Nat) (ka kb:Bool) (a b:qG R) (rest:List (qG R)),qS u op∧(a :: b :: rest).Perm zs ∧
  Run u goal s (zg op a b :: qb ka a (qb kb b rest))
theorem Run.stop {R u} {goal:qG R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:qG R} {s:Nat} {xs zs:List (qG R)} (p:xs.Perm zs)
  (h:Run u goal s xs) : Run u goal s zs:=by
 cases s with
 | zero=>exact List.Perm.trans h p
 | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:qG R} {s:Nat} {a b:qG R} {rest:List (qG R)} (op:Nat) (hd:qS u op) (ka kb:Bool)
  (h:Run u goal s (zg op a b :: qb ka a (qb kb b rest))) : Run u goal (s+1) (a :: b :: rest):=
 ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:qG R} {motive:∀ s ws,Run u goal s ws → Prop}
  (stop:motive 0 [goal] Run.stop)
  (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
  (two:∀ {s a b rest} (op:Nat) (hd:qS u op) (ka kb:Bool) (h:Run u goal s (zg op a b :: qb ka a (qb kb b rest))),
   motive s _ h → motive (s+1) (a :: b :: rest) (Run.two op hd ka kb h))
  {s ws} (h:Run u goal s ws) : motive s ws h:=by
 induction s generalizing ws with
 | zero=>exact perm h Run.stop stop
 | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem jU {R} (a:qG R) (xs) : mass (a :: xs)=cost a+mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem kV {R} (a:qG R) (xs) (k:Bool) : mass xs≤mass (qb k a xs):=by
 cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem jq {R} {a:qG R} (h:qq a) : qq (zC a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:qG R) : zC (zC a)=a:=by funext r;simp only [zC,Bool.not_not]
theorem kj {R} (a:qG R) : cost (zC a)=cost a:=by
 have:qq (zC a)↔qq a:=⟨fun h=>inv_inv' a▸jq h,jq⟩
 by_cases h:qq a
 · simp only [cost,h,this.mpr h,ite_true]
 · simp only [cost,h,show ¬qq (zC a) from fun x=>h (this.mp x),ite_false]
theorem j6 {R u} {bank:List (qG R)} {a} (hu:u=true) (h:q6 u bank a) : q6 u bank (zC a):=by
 rcases h with h | h | ⟨_,h⟩
 · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm▸h⟩)
 · exact Or.inr (Or.inl (jq h))
 · exact Or.inl h
theorem kK {R} {a b:qG R} (op) (h:qq a) (g:qq b) : qq (qL op a b):=by
 obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem kL {R u} (op) {a b:qG R} {bank}
   (h:qq a∨qq b) (ha:q6 u bank a) (hb:q6 u bank b) : q6 u bank (qL op a b):=by
 rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
 · cases op <;> cases v
   · exact Or.inr (Or.inl ⟨false,by funext x;simp only [qL,qM2,ite_false,Bool.false_and]⟩)
   · simpa only [qL,qM2,ite_false,Bool.true_and] using hb
   · simpa only [qL,ite_true,Bool.false_or] using hb
   · exact Or.inr (Or.inl ⟨true,by funext x;simp only [qL,ite_true,Bool.true_or]⟩)
 · cases op <;> cases v
   · exact Or.inr (Or.inl ⟨false,by funext x;simp only [qL,qM2,ite_false,Bool.and_false]⟩)
   · simpa only [qL,qM2,ite_false,Bool.and_true] using ha
   · simpa only [qL,ite_true,Bool.or_false] using ha
   · exact Or.inr (Or.inl ⟨true,by funext x;simp only [qL,ite_true,Bool.or_true]⟩)
theorem jK {R u} {bank v} (w:qG R) (h:q6 u bank v) : q6 u (w :: bank) v:=
 h.imp (qM1 _) (Or.imp id (And.imp id (qM1 _)))
theorem xV {R u} (roots:List (qG R)) {p bank a b} (op) (hp:Reach u roots p bank)
   (ha:q6 u bank a) (hb:q6 u bank b) :
   ∃ q next,Reach u roots q next∧q6 u next (qL op a b) ∧
     (∀ v,q6 u bank v → q6 u next v)∧q+cost a+cost b≤p+1+cost (qL op a b):=by
 classical
 by_cases c:qq a∨qq b
 · refine ⟨p,bank,hp,kL op c ha hb,fun _ h=>h,?_⟩
   by_cases ca:qq a <;> by_cases cb:qq b
   · simp only [cost,ca,cb,kK op ca cb,ite_true];omega
   · simp only [cost,ca,cb,ite_true,ite_false];omega
   · simp only [cost,ca,cb,ite_true,ite_false];omega
   · exact False.elim (c.elim ca cb)
 · have ca:¬qq a:=fun h=>c (Or.inl h)
   have cb:¬qq b:=fun h=>c (Or.inr h);refine ⟨p+1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>jK _ h,?_⟩;simp only [cost,ca,cb,ite_false];omega
theorem kk {R u} {bank:List (qG R)} {d a b} (hd:qS u d) (ha:q6 u bank a) (hb:q6 u bank b) :
   ∃ op x y,zg d a b=qL op x y∧q6 u bank x∧q6 u bank y∧cost x=cost a∧cost y=cost b:=by
 rcases qO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,zC b,rfl,ha,j6 hu hb,rfl,kj b⟩
 · exact ⟨false,zC a,b,rfl,j6 hu ha,hb,kj a,rfl⟩
theorem jW {R u} (roots:List (qG R)) {p bank a b} (d) (hd:qS u d) (hp:Reach u roots p bank)
  (ha:q6 u bank a) (hb:q6 u bank b) :
  ∃ q next,Reach u roots q next∧q6 u next (zg d a b) ∧
   (∀ v,q6 u bank v → q6 u next v)∧q+cost a+cost b≤p+1+cost (zg d a b):=by
 obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=kk hd ha hb;rw [e,← cx,← cy];exact xV roots op hp hx hy
theorem zD {α : Type} {k:Bool} {x a : α} {xs} (h:x∈qb k a xs) : x=a∨x∈xs:=by
 cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem k7 {R u} {goal:qG R} (nc:¬qq goal) {s ws}
  (h:Run u goal s ws) (roots:List (qG R)) {p bank}
  (hp:Reach u roots p bank) (hs:ki u bank ws) :
  ∃ q next,Reach u roots q next∧q6 u next goal∧q+mass ws≤p+s:=by
 classical
 induction h using Run.ind generalizing p bank with
 | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false];omega⟩
 | perm eq _ ih =>
  have f:ki u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv);obtain ⟨q,W,hW,hv,hl⟩:=ih hp f;exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
 | @two s a b rest op hd ka kb _ ih =>
  obtain ⟨r,T,hT,hz,inc,le⟩:=jW roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (qM1 _ (List.mem_cons_self ..)))
  have ht:ki u T (zg op a b :: qb ka a (qb kb b rest)):=by
   intro v h;rcases List.mem_cons.mp h with rfl | hh
   · exact hz
   · apply inc v;apply hs
     rcases zD hh with rfl | hh
     · exact List.mem_cons_self ..
     · exact qM1 _ (List.mem_cons.mpr (zD hh))
  obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht;have h5:=kV a (qb kb b rest) ka;have hlen':=kV b rest kb;rw [jU] at hl;refine ⟨q,W,hW,hv,?_⟩;rw [jU,jU];omega
def q5 (a:qn) : qG qN:=fun r=>bit r a
def v6 (f:qG qN) : qn:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem jD (f:qG qN) (r:qN) : bit r (v6 f)=f r:=by
 simp only [bit,v6,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem vr (v:qn) : v6 (q5 v)=v:=by
 apply BitVec.eq_of_getLsbD_eq;intro j hj;exact jD (q5 v) ⟨j,hj⟩
theorem kN (f:qG qN) : q5 (v6 f)=f:=by funext r;exact jD f r
theorem q1p (a:qn) : q5 (qa a)=zC (q5 a):=by funext r;exact qo _ _
theorem q0e (d:Nat) (a b:qn) : q5 (bin d a b)=zg d (q5 a) (q5 b):=by
 funext r;simp only [q5,qE,zg];split_ifs <;> rfl
theorem xy {α β : Type} (f : α → β) (d:Bool) (a : α) (l:List α) :
 (qb d a l).map f=qb d (f a) (l.map f):=by cases d <;> rfl
theorem z7 {α : Type} (k:Bool) (a : α) (l:List α)
 (hn:l.Nodup) (ha:a∉l) : (qb k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem zE (k:Bool) (a:qn) (l:List qn) :
 (qb k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma vj (a b:qn) (U:Finset qn) :
   (if decide (a∈U) then insert a (if decide (b∈U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
    else if decide (b∈U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)=U:=by
 ext j
 by_cases aa:a∈U <;> by_cases bb:b∈U
 · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,qM5,Finset.mem_erase]
   exact ⟨fun h=>h.elim (fun ha=>ha▸aa) (fun h=>h.elim (fun hb=>hb▸bb) (fun h=>h.2.2)),
     fun hj=>if ha:j=a then Or.inl ha else if hb:j=b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
 · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,qM2,ite_false,qM5,Finset.mem_erase]
   exact ⟨fun h=>h.elim (fun ha=>ha▸aa) (fun h=>h.2.2),
     fun hj=>if ha:j=a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb▸hj),ha,hj⟩⟩
 · simp only [decide_eq_false aa,decide_eq_true bb,qM2,ite_false,ite_true,qM5,Finset.mem_erase]
   exact ⟨fun h=>h.elim (fun hb=>hb▸bb) (fun h=>h.2.2),
     fun hj=>if hb:j=b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha▸hj),hj⟩⟩
 · simp only [decide_eq_false aa,decide_eq_false bb,qM2,ite_false,Finset.mem_erase]
   exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb▸hj),fun ha=>aa (ha▸hj),hj⟩⟩
theorem xA {u} {T:qn} {k S} (h:Live u T k S) (v:List qn)
  (hv:v.Nodup) (h6:v.toFinset=S) : Run u (q5 T) k (v.map q5):=by
 classical
 induction h using Live.ind generalizing v with
 | stop hp =>
  have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [h6];ext x;simp only [qMi,List.mem_singleton,Finset.mem_singleton]
  exact Run.perm (eq.map _) Run.stop
 | @binary k U a b d hd ha hb hab fresh _ ih =>
  let rest:=((U.erase a).erase b).toList
  let ka:=decide (a∈U)
  let kb:=decide (b∈U)
  let h5:=qb kb b rest
  let tail:=qb ka a h5
  have er:rest.toFinset=(U.erase a).erase b:=Finset.toList_toFinset _;have ar:a∉rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2;have br:b∉rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h);have hr:rest.Nodup:=Finset.nodup_toList _;have bm:=z7 kb b rest hr br
  have am:a∉h5:=by
   cases h:kb
   · dsimp only [h5,qb];rw [h];exact ar
   · dsimp only [h5,qb];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
  have nd:=z7 ka a h5 bm am
  have ht:tail.toFinset=U:=by
   change (qb ka a (qb kb b rest)).toFinset=U;rw [zE,zE,er];exact vj a b U
  have hf:bin d a b∉tail:=fun hz =>
   fresh (qM0 (qM0 (ht▸List.mem_toFinset.mpr hz)))
  have f:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
  change Run _ _ _ ((bin d a b :: qb ka a (qb kb b rest)).map q5) at f;rw [List.map_cons,xy,xy,q0e] at f
  have perm:(a :: b :: rest).Perm v:=by
   apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv;rw [List.toFinset_cons,List.toFinset_cons,er,h6]
   ext j
   simp only [qM5,Finset.mem_erase]
   exact ⟨fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
     fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun hj=>if ha':j=a then Or.inl ha' else if hb':j=b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
  exact Run.perm (perm.map _) (Run.two d hd ka kb f)
theorem q0t (f:qG qN) : v6 (zC f)=qa (v6 f):=by
 rw [← vr (qa (v6 f)),q1p,kN]
theorem xB (d:Bool) (f g:qG qN) : v6 (qL d f g)=v5 d (v6 f) (v6 g):=by
 apply qh;intro r;rw [jD,qu,jD,jD];cases d <;> rfl
theorem vt {u} {bank:List (qG qN)} {a} (h:q6 u bank a) :
   zf u ((bank.map v6).map (vP u)) (v6 a):=by
 rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
 · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
 · apply vf
   cases b
   · exact Or.inl (qh fun i=>(jD _ i).trans (qp i).symm)
   · exact Or.inr (qh fun i=>(jD _ i).trans (qB i).symm)
 · have:=q0t a
   refine Or.inl ?_;rw [← q0c,← this];exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem kl {u} {roots:List (qG qN)} {p bank}
  (h:Reach u roots p bank) {T k S} (run:Live u T k S)
  (sub:∀ a∈S,a∈(bank.map v6).map (vP u)) :
  ∃ l V,l≤p+k∧Live u T l V∧∀ a∈V,a∈(roots.map v6).map (vP u):=by
 induction h using Reach.ind generalizing k S with
 | start=>exact ⟨k,S,by omega,run,sub⟩
 | @two p bank a b d h ha hb ih =>
  rw [List.map_cons,List.map_cons,xB] at sub;have rep:=kS d (vt ha) (vt hb)
  obtain ⟨k', S', hk,run', sub'⟩:=kU (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
   (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm'=>List.mem_append_left _ hm'))
  obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub';exact ⟨l,V,by omega,hr,hs⟩
def j7 (a:qn) : Bool:= !(bit 0 a)
theorem q0f {u} {w:List qn} (h:w.all j7=true) : w.map (vP u)=w:=by
 have e:w.map (vP u)=w.map id:=by
  apply List.map_congr_left;intro a ha;exact xS (by have hw:=List.all_eq_true.mp h a ha;simp only [j7,qMg] at hw;exact hw)
 rw [e,List.map_id]
theorem xW {u} {roots:List qn} {p bank T} (hp:q7 T) (nT:j7 T=true) (nR:roots.all j7=true)
  (h:Reach u (roots.map q5) p bank) (hit:q6 u bank (q5 T)) :
  ∃ k S,k≤p∧Live u T k S∧∀ a∈S,a∈roots:=by
 have hm:=vt hit;rw [vr] at hm;unfold zf at hm;rw [xS (by simp only [j7,qMg] at nT;exact nT)] at hm
 have f:=hm.resolve_right (fun hn=>hn hp);obtain ⟨l,V,hl,hr,hs⟩:=kl h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact f)
 refine ⟨l,V,by omega,hr,?_⟩
 have e:(roots.map q5).map v6=roots:=by simp only [List.map_map,Function.comp_def,vr,List.map_id']
 rw [e,q0f nR] at hs;exact hs
theorem v7 {u T k S} (h:Live u T k S) {r s:qN}
  (diff:bit r T≠bit s T) : ∃ a∈S,bit r a≠bit s a:=by
 induction h using Live.ind with
 | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
 | @binary k U a b d hd ha hb hab hf _ ih =>
  obtain ⟨v,hv,hd⟩:=ih;rcases Finset.mem_insert.mp hv with rfl | hu
  · by_cases f:bit r a=bit s a
    · refine ⟨b,qM0 (qM4 ..),?_⟩
      intro beq;exact hd (by rw [qE,qE,f,beq])
    · exact ⟨a,qM4 ..,f⟩
  · exact ⟨v,qM0 (qM0 hu),hd⟩
theorem zF {u T k S} (h:Live u T k S) (roots:List qn) (a:qn)
   (sub:∀ v∈S,v∈roots) (r s:qN) (diff:bit r T≠bit s T)
   (f:∀ v∈roots,v≠a → bit r v=bit s v) : a∈S:=by
 obtain ⟨v,hv,hd⟩:=v7 h diff
 by_cases h5:v=a
 · exact h5▸hv
 · exact False.elim (hd (f v (sub v hv) h5))
theorem zh {u T k S} (h:Live u T k S) (none:u=false) {r s:qN}
  (pos:bit r T=true) (f:bit s T=false) : ∃ a∈S,bit r a=true∧bit s a=false:=by
 induction h using Live.ind with
 | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,f⟩
 | @binary k U a b d hd ha hb hab hf _ ih =>
  obtain ⟨v,hv,hp,hn⟩:=ih;rcases Finset.mem_insert.mp hv with rfl | hu
  · rw [qE] at hp hn
    subst none;rcases qO hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · simp only [ite_true,qM8,Bool.and_eq_false_iff] at hp hn
      rcases hn with hn | hn
      · exact ⟨a,qM4 ..,hp.1,hn⟩
      · exact ⟨b,qM0 (qM4 ..),hp.2,hn⟩
    · simp only [Nat.reduceEqDiff,ite_false,ite_true,qMf,Bool.or_eq_false_iff] at hp hn
      rcases hp with hp | hp
      · exact ⟨a,qM4 ..,hp,hn.1⟩
      · exact ⟨b,qM0 (qM4 ..),hp,hn.2⟩
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
  · exact ⟨v,qM0 (qM0 hu),hp,hn⟩
def q1w (u:Bool) (roots:List qn) (T:qn) (L:Nat) : Prop:=
 ∀ p bank,Reach u (roots.map q5) p bank → q6 u bank (q5 T) → L≤p
def qg (u:Bool) (T:qn) (cap:Nat) (S:Finset qn) : Prop:= ∀ k,k≤cap → ¬Live u T k S
def zU (T:qn) (roots:List qn) (a:qn) : Prop:=
 ∃ r s:qN,bit r T≠bit s T∧∀ v∈roots,v≠a → bit r v=bit s v
theorem zV {u roots T L} (hp:q7 T) (nT:j7 T=true) (nR:roots.all j7=true)
  (f:∀ a∈roots,zU T roots a)
  (h5:qg u T L roots.toFinset) : q1w u roots T (L+1):=by
 intro p bank h ha;obtain ⟨k,S,hk,run,hs⟩:=xW hp nT nR h ha
 have he:roots.toFinset=S:=by
  ext a
  rw [qMi];refine ⟨fun hm=>?_,hs a⟩;obtain ⟨r,s,hd,iso⟩:=f _ hm;exact zF run roots a hs r s hd iso
 by_contra! small
 exact h5 k (by omega) (he.symm▸run)
theorem ji {v:qn} (hv:q7 v) : ¬qq (q5 v):=by
 rintro ⟨b,h⟩
 have hr:zf false [] v:=by
  apply vf;cases b
  · exact Or.inl (qh fun i=>(congrFun h i).trans (qp i).symm)
  · exact Or.inr (qh fun i=>(congrFun h i).trans (qB i).symm)
 exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat) : qn:=BitVec.ofNat 64 a
def full:Nat:=0xffffffffffffffff
def tbF (w p:Nat) : Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem xX (w p:Nat) : tbF w p=w.testBit p:=by
 unfold tbF;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w / 2^p % 2==1)=(w / 2^p % 2 != 0)
 rcases Nat.mod_two_eq_zero_or_one (w / 2^p) with h | h <;> rw [h] <;> rfl
theorem xY (r:Nat) : Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by
 change (r % 2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def vg (w m:Nat) : Bool:= !(Nat.beq (Nat.land w m) 0)
def xN:Nat → Nat
 | 0=>0xaaaaaaaaaaaaaaaa
 | 1=>0xcccccccccccccccc
 | 2=>0xf0f0f0f0f0f0f0f0
 | 3=>0xff00ff00ff00ff00
 | 4=>0xffff0000ffff0000
 | _=>0xffffffff00000000
def nb (o a b:Nat) : Nat:=
 bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
  bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem qc (r:qN) (a:Nat) : bit r (W a)=a.testBit r.val:=by
 unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem qk (a b i:Nat) : (Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem qw (a b i:Nat) : (Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem qQ (a b i:Nat) : (Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=qMc ..
theorem q1q {a b:Nat} (h:a≠b) : Nat.beq a b=false:=by
 cases e:Nat.beq a b
 · rfl
 · exact absurd (qM3 e) h
theorem jE (w p:Nat) : vg w (Nat.pow 2 p)=w.testBit p:=by
 unfold vg;cases hw:w.testBit p
 · have hz:Nat.land w (Nat.pow 2 p)=0:=Nat.eq_of_testBit_eq fun i=>by
    rw [qk,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases hi:p=i
    · subst hi;rw [hw];rfl
    · simp only [hi,decide_false,Bool.and_false]
   rw [hz];rfl
 · have f:Nat.land w (Nat.pow 2 p)≠0:=by
    intro hz;have htb:=congrArg (fun z=>z.testBit p) hz;rw [qk,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb;exact Bool.noConfusion htb
   rw [q1q f];rfl
theorem jw (o a b:Nat) : W (nb o a b)=bin o (W a) (W b):=by
 apply qh;intro r;rw [qE,qc,qc,qc]
 by_cases h0:o=0
 · subst h0;exact qk a b _
 by_cases h1:o=1
 · subst h1;exact qw a b _
 by_cases h2:o=2
 · subst h2
   change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [qQ,qk];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
 · unfold nb;rw [q1q h0,q1q h1,q1q h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
   rw [qQ,qk];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem q1a (u:Bool) (o:Nat) (h:(u||Nat.blt o 2)=true) : ∃ e,qS u e∧∀ a b,bin o a b=bin e a b:=by
 cases u
 · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
 · by_cases h:o<4
   · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
   · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b=>?_⟩
     have h0:o≠0:=by omega
     have h1:o≠1:=by omega
     have h2:o≠2:=by omega
     simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem q20:W full=ze:=by
 apply qh;intro r;rw [qc,qB];revert r;decide +kernel
theorem q0g {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:W a=W b) : a=b:=by
 have:=congrArg BitVec.toNat h
 simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def qZ (R:List Nat) : List qn:=R.map fun i=>W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat) : Prop:=q1w u (qZ R) (W T) L
def baseOK (T:Nat) (R:List Nat) (E:List (Nat×Nat×Nat)) : Bool:=
 decide (T<2^64)&&!(T.testBit 0)&&(E.map Prod.fst==R)&&!R.isEmpty&&decide (qZ R).Nodup &&
 R.all (fun i=>!((xN i).testBit 0)) &&
 E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
  R.all (fun i=>i==e.1||(xN i).testBit e.2.1==(xN i).testBit e.2.2))
abbrev q25 (T:Nat) (R:List Nat) : Prop:=
 T<2^64∧j7 (W T)=true∧(qZ R).Nodup∧(qZ R).all j7=true ∧
 (∀ a∈qZ R,zU (W T) (qZ R) a)∧q7 (W T)
theorem jr {T R E} (h:baseOK T R E=true) : q25 T R:=by
 simp only [baseOK,qM8,decide_eq_true_eq,beq_iff_eq,qMg,List.all_eq_true] at h;obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
 have f:∀ a∈qZ R,zU (W T) (qZ R) a:=by
   intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha;rw [← hE] at hi;obtain ⟨e,h5,rfl⟩:=List.mem_map.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e h5;refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
   · rw [qc,qc];intro eq;simp only [eq,bne_self_eq_false,qM2] at h3
   · intro v hv hne
     obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv;rw [qc,qc]
     have:=h4 j hj
     simp only [qMf,beq_iff_eq] at this;rcases this with rfl | this
     · exact absurd rfl hne
     · exact this
 refine ⟨hT,?_,nd,?_,f,?_⟩
 · have:bit 0 (W T)=false:=(qc 0 T).trans h0;simp only [j7,this,Bool.not_false]
 · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
   have:bit 0 (W (xN i))=false:=(qc 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
   simp only [j7,this,Bool.not_false]
 · cases R with
   | nil=>exact False.elim (Bool.noConfusion hne)
   | cons i R =>
     obtain ⟨r,s,hd,_⟩:=f (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..));constructor
     · intro hh;rw [hh,qp,qp] at hd;exact hd rfl
     · intro hh;rw [hh,qB,qB] at hd;exact hd rfl
theorem q1x {u T R E K} (hB:baseOK T R E=true) (h:qg u (W T) K (qZ R).toFinset) :
  LowN u R T (K+1):=by
 have b:=jr hB;exact zV b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2≤R.length) : LowN u R T (K+1):=by
 apply q1x hB;intro k hk run;have b:=jr hB
 have:=vx run
 rw [List.toFinset_card_of_nodup b.2.2.1,qZ,List.length_map] at this;omega
theorem vQ:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val=q.val.testBit i.val:=by
 intro i;fin_cases i <;> decide +kernel
def jj (ws:List qn) (a b:qn) (d:Nat) (ka kb:Bool) : List qn:=
 bin d a b :: qb ka a (qb kb b ((ws.erase a).erase b))
theorem kW {l:List qn} (h:l.Nodup) (a:qn) : (l.erase a).toFinset=l.toFinset.erase a:=by
 ext x;simp only [qMi,h.mem_erase_iff,Finset.mem_erase]
theorem q0u {u} {T:qn} {cap:Nat} {ws:List qn} (hn:ws.Nodup) (out:T∉ws)
  (f:∀ a∈ws,∀ b∈ws,∀ d,qS u d → ∀ ka kb,a≠b → bin d a b∉ws →
   q7 (bin d a b) → (jj ws a b d ka kb).length≤cap →
   qg u T (cap - 1) (jj ws a b d ka kb).toFinset) :
  qg u T cap ws.toFinset:=by
 classical
 intro k hk h
 generalize he:ws.toFinset=S at h
 induction h using Live.ind with
 | stop hp=>exact out (List.mem_toFinset.mp (he.symm▸Finset.mem_singleton_self _))
 | @binary k U a b d hd ha hb hab hf tail _ =>
  have am:a∈ws:=List.mem_toFinset.mp (he.symm▸qM4 _ _);have bm:b∈ws:=List.mem_toFinset.mp (he.symm▸qM0 (qM4 _ _));have fresh:bin d a b∉ws:=fun h=>hf (he▸List.mem_toFinset.mpr h);have hz:=k5 tail _ (qM4 _ _)
  let ka:=decide (a∈U)
  let kb:=decide (b∈U)
  let rest:=(ws.erase a).erase b
  have er:rest.toFinset=(ws.toFinset.erase a).erase b:=by
   rw [show rest=(ws.erase a).erase b by rfl,kW (hn.erase _) b,kW hn a]
  have h6:((insert a (insert b U)).erase a).erase b=(U.erase a).erase b:=by
   ext j;simp only [Finset.mem_erase,qM5]
   exact ⟨fun ⟨hbj,h5,hj⟩=>⟨hbj,h5,hj.elim (fun h=>absurd h h5) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
    fun ⟨hbj,h5,hj⟩=>⟨hbj,h5,Or.inr (Or.inr hj)⟩⟩
  have ke:(qb ka a (qb kb b rest)).toFinset=U:=by
   rw [zE,zE,er,he,h6];exact vj a b U
  have rn:rest.Nodup:=(hn.erase _).erase _;have ar:a∉rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h);have br:b∉rest:=(hn.erase a).not_mem_erase;have nk:=z7 kb b rest rn br;have ax:a∉qb kb b rest:=by cases hkb:kb;exact ar;simp only [qb,ite_true,qM9,not_or];exact ⟨hab,ar⟩
  have nd:(jj ws a b d ka kb).Nodup:=by
   refine List.nodup_cons.mpr ⟨?_,z7 ka a _ nk ax⟩;intro h;exact hf (qM0 (qM0 (ke▸List.mem_toFinset.mpr h)))
  have eq:(jj ws a b d ka kb).toFinset=insert (bin d a b) U:=by
   change (bin d a b :: qb ka a (qb kb b rest)).toFinset=_;rw [List.toFinset_cons,ke]
  have sc:=vx tail;have len:(jj ws a b d ka kb).length≤cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
  exact f a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm▸tail)
def x9 (u:Bool) (o:Nat) : Bool:=u||Nat.blt o 2
def bl (b:Bool) : Nat:=bif b then 1 else 0
def qt (rest:List Nat) (a b z:Nat) (ka kb:Bool) : List qn:=W z :: qb ka (W a) (qb kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat) : Bool:=l.any fun x=>Nat.beq x z
def qJ (rest:List Nat) (a b z:Nat) (ka kb:Bool) : List Nat:=
 z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem jk (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
  ((qJ rest a b z ka kb).map W).toFinset=(qt rest a b z ka kb).toFinset:=by
 ext v;cases ka <;> cases kb <;> simp only [qJ,qt,qb,Bool.cond_false,Bool.cond_true,qM2,ite_true,ite_false,List.map_cons,List.toFinset_cons,qM5,qMi,List.mem_map]
theorem xZ (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
  (qJ rest a b z ka kb).length=(qt rest a b z ka kb).length:=by
 cases ka <;> cases kb <;> simp only [qJ,qt,qb,Bool.cond_false,Bool.cond_true,qM2,ite_true,ite_false,List.length_cons,List.length_map]
theorem q00 {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x∈qJ rest a b z ka kb) :
   x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x∈rest:=by
 cases ka <;> cases kb <;> simp only [qJ,Bool.cond_false,Bool.cond_true,qM9] at hx
 · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
 · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
 · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
 · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem vy {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(qt rest a b z ka kb).Nodup) :
  ((qJ rest a b z ka kb).map W).Nodup:=by
 apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
 have c1:((qJ rest a b z ka kb).map W).toFinset.card=(qt rest a b z ka kb).length:=by
  rw [jk,List.toFinset_card_of_nodup nk]
 rw [List.card_toFinset] at c1;rw [c1,List.length_map,xZ]
def nth:List α → Nat → Option α
 | [],_=>none
 | x :: _,0=>some x
 | _ :: xs,n+1=>nth xs n
theorem zG:∀ {l:List α} {n:Nat} {x : α},nth l n=some x → x∈l
 | [],_,_,h=>by cases h
 | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
 | _ :: _,_+1,_,h=>qM1 _ (zG h)
def asc:List Nat → Bool
 | []=>true
 | [x]=>Nat.blt x (2^64)
 | x :: y :: l=>Nat.blt x y&&asc (y :: l)
theorem q01 {l:List Nat} (h:asc l=true) : l.Pairwise (· < ·)∧∀ x∈l,x<2^64:=by
 induction l with
 | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
 | cons x l ih =>
  cases l with
  | nil=>simp only [asc,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
  | cons y l =>
   simp only [asc,qM8,Nat.blt_eq] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=List.pairwise_cons.mp i1;refine ⟨List.pairwise_cons.mpr ⟨fun v hv=>?_,i1⟩,fun v hv=>?_⟩
   · rcases List.mem_cons.mp hv with rfl | hv
     · exact h.1
     · exact h.1.trans (hy.1 v hv)
   · rcases List.mem_cons.mp hv with rfl | hv
     · exact h.1.trans (i2 y (List.mem_cons_self ..))
     · exact i2 v hv
theorem kX {l:List Nat} (h:asc l=true) : l.Nodup∧(l.map W).Nodup:=by
 obtain ⟨h1,h2⟩:=q01 h;have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h);refine ⟨nd,nd.map_on fun x hx y hy e=>q0g (h2 x hx) (h2 y hy) e⟩
def vI (u:Bool) (T k:Nat) (Ws:List (List Nat)) : Prop:=
 ∀ s∈Ws,qg u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : vI u T k []:=fun _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:vI u T k D1) (h2:vI u T k D2) : vI u T k (D1++D2):=by
 intro st hst;rcases List.mem_append.mp hst with h | h
 · exact h1 st h
 · exact h2 st h
private lemma j2 {z:Nat} {s:List Nat} (hnot0:W z≠zero) (hnot1:W z≠ze) (f:W z∉s.map W) :
   (Nat.beq z 0||Nat.beq z full||mem1 z s)=false:=by
 cases h:Nat.beq z 0||Nat.beq z full||mem1 z s
 · rfl
 · simp only [qMf] at h
   rcases h with (hz0 | hzf) | hzs
   · exact False.elim (hnot0 (by rw [qM3 hz0];rfl))
   · exact False.elim (hnot1 (by rw [qM3 hzf];exact q20))
   · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
     exact False.elim (f (by rw [← qM3 e];exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:vI u T K W')
  (h:W'.contains (R.map xN)=true) : LowN u R T (K+1):=by
 apply q1x hB;simp only [List.contains_eq_mem,decide_eq_true_eq] at h
 have:=hI (R.map xN) h
 simpa only [qZ,List.map_map,Function.comp_def] using this
def q4 {R S:Type} (rows:S → R) (a:qG R) : qG S:=fun r=>a (rows r)
theorem kO {R S:Type} (rows:S → R) (k:Bool) (a:qG R) (ws) :
 (qb k a ws).map (q4 rows)=qb k (q4 rows a) (ws.map (q4 rows)):=by cases k <;> rfl
theorem zm {R S:Type} (rows:S → R) (d) (a b:qG R) :
 q4 rows (zg d a b)=zg d (q4 rows a) (q4 rows b):=by unfold zg;split_ifs <;> rfl
theorem xb {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
  Run u (q4 rows goal) s (ws.map (q4 rows)):=by
 induction h using Run.ind with
 | stop=>exact Run.stop
 | perm p _ ih=>exact Run.perm (p.map _) ih
 | two op hd ka kb _ ih=>simp only [List.map_cons,kO,zm] at ih ⊢;exact Run.two op hd ka kb ih
theorem kh {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
  (nc:¬qq (q4 rows goal)) {roots:List (qG S)} {p bank L}
  (hp:Reach u roots p bank) (hs:ki u bank (ws.map (q4 rows)))
  (hl:∀ q bs,Reach u roots q bs → q6 u bs (q4 rows goal) → L≤q) :
  L+mass (ws.map (q4 rows))≤p+s:=by
 obtain ⟨q,bs,hq,ht,hle⟩:=k7 nc (xb rows h) roots hp hs;have hqle:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×List Nat×Bool
def SliceProp (u:Bool) (R:List Nat) (T:Nat) (s:SliceD) : Prop:=
 (∃ (f:qN → qN) (roots:List qn),(∀ r,bit (f r) (W s.1)=true) ∧
  (∀ a∈qZ R,q6 u (roots.map q5) (q4 f (q5 a))) ∧
  ¬qq (q4 f (q5 (W T))) ∧
  ∀ p bank,Reach u (roots.map q5) p bank → q6 u bank (q4 f (q5 (W T))) → s.2.1≤p) ∧
 ∀ v∈s.2.2.1,v∈R
def xd:List Nat → Bool
 | []=>true
 | x :: xs=>!(xs.contains x)&&xd xs
theorem q0v {l:List Nat} (h:xd l=true) : l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons x xs ih =>
  simp only [xd,qM8,qMg,List.contains_eq_mem,decide_eq_false_iff_not] at h;exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def rowOf:List Nat → Nat → Nat → Nat
 | [],w,_=>w
 | v :: vs,w,r=>rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem zr (v i:Nat) (b:Bool) :
   (if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b
 · simp only [qM2,↓reduceIte,Nat.zero_testBit,Bool.false_and]
 · simp only [↓reduceIte,Bool.true_and,show Nat.pow 2 v=2^v from rfl]
   by_cases h:i=v
   · subst h;rw [Nat.testBit_two_pow_self,decide_eq_true rfl]
   · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h),decide_eq_false h]
theorem q1b (vs:List Nat) (w r:Nat) (hw:w<64) (hv:∀ v∈vs,v<6) :
  rowOf vs w r<64:=by
 induction vs generalizing w r with
 | nil=>exact hw
 | cons v vs ih =>
  apply ih _ _ _ (fun x hx=>hv x (qM1 v hx));have hv6:v<6:=hv v (List.mem_cons_self ..);change Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0)<2^6;refine Nat.or_lt_two_pow hw ?_;split_ifs
  · exact Nat.pow_lt_pow_right (by omega) hv6
  · decide
theorem vA (vs:List Nat) (w r i:Nat) (hi:i∉vs) :
  (rowOf vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with
 | nil=>rfl
 | cons v vs ih =>
  have hne:i≠v:=fun h=>hi (h▸List.mem_cons_self ..);have f:i∉vs:=fun h=>hi (qM1 v h);rw [rowOf,ih _ _ f,qw,zr,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem xe (vs:List Nat) (w r j:Nat) (hj:j<vs.length) (nd:vs.Nodup)
  (hw:∀ v∈vs,w.testBit v=false) :
  (rowOf vs w r).testBit vs[j]=r.testBit j:=by
 induction vs generalizing w r j with
 | nil=>exact absurd hj (Nat.not_lt_zero _)
 | cons v vs ih =>
  obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd;cases j with
  | zero =>
   simp only [rowOf,List.getElem_cons_zero];rw [vA vs _ _ v hv_not,qw,zr,hw v (List.mem_cons_self ..),xY,decide_eq_true rfl,Bool.and_true,Bool.false_or]
  | succ j =>
   simp only [rowOf,List.getElem_cons_succ];have hj':j<vs.length:=by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj
   have hw':∀ x∈vs,(Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0)).testBit x=false:=by
    intro x hx;have f:x≠v:=fun h=>hv_not (h▸hx);rw [qw,zr,hw x (qM1 v hx),decide_eq_false f,Bool.and_false,Bool.or_false]
   rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def sliceChk (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat) (w:Nat) (flip:Bool) : Bool:=
 (!flip||u) &&
 Nat.blt w 64 &&
 R.all (fun i=>Nat.blt i 6) &&
 vs.all (fun v=>R.contains v&&!(tbF w v)) &&
 xd vs &&
 (List.range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j) &&
 (List.range 64).all (fun r=>let q:=rowOf vs w r;tbF d q&&((tbF T q^^flip)==tbF G r))
theorem q1r {u R T E R' E' G d L vs w flip} (_hB:baseOK T R E=true) (hB':baseOK G R' E'=true)
   (hL:LowN u R' G L) (h:sliceChk u R T R' G d vs w flip=true) : SliceProp u R T (d,L,vs,flip):=by
 have b':=jr hB'
 simp only [sliceChk,xX,qM8,List.all_eq_true,List.mem_range,qMf,beq_iff_eq,
   qMg,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨hfu,h5⟩,h8⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h;have hv6:∀ v∈vs,v<6:=fun v hv'=>h8 v (hvs v hv').1;have nd_vs:vs.Nodup:=q0v hnd
 let f:qN → qN:=fun r=>⟨rowOf vs w r.val,q1b vs w r.val h5 hv6⟩
 have fe (r:qN) (a:Nat) : bit (f r) (W a)=a.testBit (f r).val:=qc _ _;have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
 have hav:∀ a∈qZ R,q6 u ((qZ R').map q5) (q4 f (q5 a)):=by
   intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha;have h7:i<6:=h8 i hi
   by_cases h6:i∈vs
   · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp h6
     obtain ⟨h9,hjR'⟩:=hR' j hj
     have e:q4 f (q5 (W (xN vs[j])))=q5 (W (xN j)):=by
      funext r
      change bit (f r) (W (xN vs[j]))=bit r (W (xN j));rw [fe,qc,vQ ⟨vs[j],h7⟩ (f r),vQ ⟨j,h9⟩ r];exact xe vs w r.val j hj nd_vs (fun x hx=>(hvs x hx).2)
     rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
   · have e:q4 f (q5 (W (xN i)))=fun _=>w.testBit i:=by
      funext r
      change bit (f r) (W (xN i))=w.testBit i;rw [fe,vQ ⟨i,h7⟩ (f r)];exact vA vs w r.val i h6
     exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
 refine ⟨⟨f,qZ R', hdom,hav,?_,?_⟩,fun v hv'=>(hvs v hv').1⟩
 · cases flip
   · have obs:q4 f (q5 (W T))=q5 (W G):=by
      funext r;change bit (f r) (W T)=bit r (W G);rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
     rw [obs];exact ji b'.2.2.2.2.2
   · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
     have obs:q4 f (q5 (W T))=zC (q5 (W G)):=by
      funext r;change bit (f r) (W T)=!(bit r (W G));rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq;rw [← hq,Bool.not_not]
     rw [obs];exact fun hc=>ji b'.2.2.2.2.2 (by rw [← inv_inv' (q5 (W G))];exact jq hc)
 · cases flip
   · have obs:q4 f (q5 (W T))=q5 (W G):=by
      funext r;change bit (f r) (W T)=bit r (W G);rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
     rw [obs];exact hL
   · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
     have obs:q4 f (q5 (W T))=zC (q5 (W G)):=by
      funext r;change bit (f r) (W T)=!(bit r (W G));rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq;rw [← hq,Bool.not_not]
     intro p bank hrp ha;rw [obs] at ha;have ha':=j6 hu ha;rw [inv_inv'] at ha';exact hL p bank hrp ha'
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat) : Bool:=
 let m:=Nat.land v d
 Nat.beq m 0||Nat.beq m d||P.any (fun x=>Nat.beq x m||(u&&Nat.beq x (Nat.xor d m)))
def cn (d v:Nat) : Nat:=
 let m:=Nat.land v d
 bif Nat.beq m 0||Nat.beq m d then 1 else 0
def xC (d:Nat) : List Nat → Nat
 | []=>0
 | v :: l=>Nat.add (cn d v) (xC d l)
def q02 (u:Bool) (P:List Nat) : List (Nat×Nat×Nat) → List Nat
 | []=>P
 | c :: cs=>q02 u (bif x9 u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def xD (d:Nat) (vs:List Nat) : List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:qN → qN) (v:Nat) : qG qN:=q4 f (q5 (W v))
def PS (u:Bool) (f:qN → qN) (bank:List (qG qN)) (P:List Nat) : Prop:= ∀ v∈P,q6 u bank (RF f v)
theorem vR (f:qN → qN) (v:Nat) (r:qN) : RF f v r=v.testBit (f r).val:=qc _ _
theorem xf {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat) : RF f (Nat.land v d)=RF f v:=by
 funext r;have h:=dom r;rw [qc] at h;rw [vR,vR]
 have:(Nat.land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val):=Nat.testBit_and ..
 rw [this,h,Bool.and_true]
theorem xg {f:qN → qN} : RF f 0=fun _=>false:=by funext r;rw [vR];exact Nat.zero_testBit _
theorem q1c {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) : RF f d=fun _=>true:=by funext r;exact dom r
theorem q21 {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (m:Nat) : RF f (Nat.xor d m)=zC (RF f m):=by
 funext r;have h:=dom r;rw [qc] at h;change RF f (Nat.xor d m) r=!(RF f m r);rw [vR,vR]
 have:(Nat.xor d m).testBit (f r).val=((d.testBit (f r).val)^^(m.testBit (f r).val)):=qMc ..
 rw [this,h,Bool.true_xor]
theorem q0h {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat) : cn d v≤cost (RF f v):=by
 change (bif (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d) then 1 else 0)≤_;cases h:(Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
 · exact Nat.zero_le _
 · have c:qq (RF f v):=by
    rw [← xf dom v];rw [qMf] at h;rcases h with h | h
    · rw [qM3 h,xg];exact ⟨false,rfl⟩
    · rw [qM3 h,q1c dom];exact ⟨true,rfl⟩
   simp only [cost,c,↓reduceIte];exact Nat.le_refl 1
theorem q26 {u} {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P v} (hP:PS u f bank P)
   (h:av u d P v=true) : q6 u bank (RF f v):=by
 simp only [av,qMf,List.any_eq_true,qM8] at h;rw [← xf dom v];rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
 · rw [qM3 h,xg];exact Or.inr (Or.inl ⟨false,rfl⟩)
 · rw [qM3 h,q1c dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
 · rw [← qM3 h];exact hP x hx
 · have e:=hP x hx;rw [qM3 h,q21 dom] at e
   have e':=j6 hu e;rwa [inv_inv'] at e'
theorem q1d {u} {f:qN → qN} {roots bank p P} (o a b:Nat) (ho:x9 u o=true) (hr:Reach u roots p bank) (hP:PS u f bank P)
  (ha:q6 u bank (RF f a)) (hb:q6 u bank (RF f b)) :
  ∃ next,Reach u roots (p+1) next∧PS u f next P∧q6 u next (RF f (nb o a b))∧∀ v,q6 u bank v → q6 u next v:=by
 obtain ⟨e,he,heq⟩:=q1a u o ho;have hn:RF f (nb o a b)=zg e (RF f a) (RF f b):=by unfold RF;rw [jw,heq,q0e,zm]
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=kk (d:=e) he ha hb;refine ⟨_,Reach.two op hr hx hy,fun v hv=>jK _ (hP v hv),?_,fun v hv=>jK _ hv⟩;rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem q0i {u} {f:qN → qN} {bank P} (hP:PS u f bank P) (i:Nat) : q6 u bank (RF f (P.getD i 0)):=by
 rw [List.getD_eq_getElem?_getD];cases h:P[i]? with
 | none=>exact Or.inr (Or.inl ⟨false,xg⟩)
 | some a=>exact hP a (List.mem_of_getElem? h)
theorem q0w {u} {f:qN → qN} {roots} (cs:List (Nat×Nat×Nat)) {bank p P} (hr:Reach u roots p bank)
  (hP:PS u f bank P) : ∃ next,Reach u roots (p+cs.length) next∧PS u f next (q02 u P cs):=by
 induction cs generalizing bank p P with
 | nil=>exact ⟨bank,hr,hP⟩
 | cons c cs ih =>
  have h5:∃ next,Reach u roots (p+1) next∧PS u f next (bif x9 u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
   cases ho:x9 u c.1
   · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>jK _ (hP v hv)⟩
   · obtain ⟨next,h1,h2,h3,_⟩:=q1d c.1 _ _ ho hr hP (q0i hP c.2.1) (q0i hP c.2.2)
     refine ⟨next,h1,fun v hv=>?_⟩;rw [Bool.cond_true] at hv;rcases List.mem_append.mp hv with hv | hv
     · exact h2 v hv
     · rw [List.mem_singleton.mp hv];exact h3
  obtain ⟨next,h1,this⟩:=h5;obtain ⟨out,o1,o2⟩:=ih h1 this;exact ⟨out,by rw [List.length_cons,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
abbrev jf:=Nat×Nat×Nat×List Nat
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat) : Bool:=
 let dm:=Nat.xor d m
 P.any (fun x=>Nat.beq x m||(u&&Nat.beq x dm))
def vk (u:Bool) (d:Nat) (P:List Nat) : List Nat → Nat → Option Nat
 | [],acc=>some acc
 | v :: vs,acc =>
  let m:=Nat.land v d
  if Nat.beq m 0||Nat.beq m d then vk u d P vs (Nat.add acc 1)
  else if avD u d P m then vk u d P vs acc
  else none
def zn (d:Nat) (ka:Bool) (a:Nat) : Nat:=bif ka then cn d a else 0
def z8 (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:jf) : Bool:=
 match vk u c.1 c.2.2.2 rest 0 with
 | none=>false
 | some s0 =>
  let ma:=Nat.land a c.1
  let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if ka&&!(ca||avD u c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1
  let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if kb&&!(cb||avD u c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1
  let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka&&ca then 1 else 0) (bif kb&&cb then 1 else 0)))
  if cz||avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
  else (ca||avD u c.1 c.2.2.2 ma)&&(cb||avD u c.1 c.2.2.2 mb) &&
   Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem vS {u} {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) {v}
  (h:(Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d||avD u d P (Nat.land v d))=true) :
  q6 u bank (RF f v):=
 q26 dom hP (by simpa only [av,avD] using h)
theorem vJ {u} {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) :
  ∀ (l:List Nat) (acc s0:Nat),vk u d P l acc=some s0 →
    (∀ v∈l,q6 u bank (RF f v))∧acc+xC d l=s0
 | [],acc,s0,h=>by
  simp only [vk,Option.some.injEq] at h
  exact ⟨fun _ hv=>(by cases hv),by rw [xC,Nat.add_zero];exact h⟩
 | v :: vs,acc,s0,h=>by
  unfold vk at h;dsimp only at h
  cases hc:Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d
  · simp only [hc,qM2,↓reduceIte] at h
    cases ha:avD u d P (Nat.land v d)
    · simp only [ha,qM2,↓reduceIte] at h;cases h
    · simp only [ha,↓reduceIte] at h
      obtain ⟨ih1,h5⟩:=vJ dom hP vs acc s0 h
      refine ⟨fun x hx=>?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact vS dom hP (by rw [ha,Bool.or_true])
        · exact ih1 x hx
      · change acc+(Nat.add (bif Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d then 1 else 0) (xC d vs))=s0
        rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact h5
  · simp only [hc,↓reduceIte] at h
    obtain ⟨ih1,h5⟩:=vJ dom hP vs (Nat.add acc 1) s0 h
    refine ⟨fun x hx=>?_,?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact vS dom hP (by rw [hc,Bool.true_or])
      · exact ih1 x hx
    · change acc+(Nat.add (bif Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d then 1 else 0) (xC d vs))=s0
      rw [hc]
      simp only [Bool.cond_true,Nat.add_eq] at h5 ⊢
      omega
theorem q0j {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:List Nat) :
  xC d l≤mass (l.map (RF f)):=by
 induction l with
 | nil=>exact Nat.le_refl 0
 | cons v l ih=>rw [List.map_cons,jU];exact Nat.add_le_add (q0h dom v) ih
theorem z9 {f:qN → qN} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:List (qG qN)) :
   zn d ka a+mass l≤mass (qb ka (RF f a) l):=by
 cases ka
 · simp only [zn,qb,Bool.cond_false,qM2,ite_false,Nat.zero_add,Nat.le_refl]
 · exact Nat.add_le_add_right (q0h dom a) _
theorem xh (f:qN → qN) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
  ((qt rest a b z ka kb).map q5).map (q4 f) =
   RF f z :: qb ka (RF f a) (qb kb (RF f b) (rest.map (RF f))):=by
 cases ka <;> cases kb <;> simp only [qt,qb,qM2,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def q03 (u:Bool) (_R:List Nat) (T:Nat) (c:jf) : Prop:=
 ∃ (f:qN → qN) (roots:List qn) (bank:List (qG qN)),(∀ r,bit (f r) (W c.1)=true) ∧
  ¬qq (q4 f (q5 (W T)))∧Reach u (roots.map q5) c.2.2.1 bank∧PS u f bank c.2.2.2 ∧
  ∀ p bank,Reach u (roots.map q5) p bank → q6 u bank (q4 f (q5 (W T))) → c.2.1≤p
theorem q0x {u R T c k rest a b o ka kb} (hc:q03 u R T c) (ho:x9 u o=true)
  (nd:(qt rest a b (nb o a b) ka kb).Nodup)
  (h:z8 u k rest a b (nb o a b) ka kb c=true) :
  qg u (W T) k (qt rest a b (nb o a b) ka kb).toFinset:=by
 obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc;unfold z8 at h;cases hr0:vk u c.1 c.2.2.2 rest 0 with
 | none=>rw [hr0] at h;exact Bool.noConfusion h
 | some s0 =>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=vJ dom hP rest 0 s0 hr0;simp only [Nat.zero_add] at hs0;set ma:=Nat.land a c.1;set ca:=Nat.beq ma 0||Nat.beq ma c.1;set mb:=Nat.land b c.1;set cb:=Nat.beq mb 0||Nat.beq mb c.1;set mz:=Nat.land (nb o a b) c.1;set cz:=Nat.beq mz 0||Nat.beq mz c.1
  have hka:ka=true → (ca||avD u c.1 c.2.2.2 ma)=true:=by
   intro hkt;subst hkt;simp only [Bool.true_and] at h;cases hx:(ca||avD u c.1 c.2.2.2 ma)
   · rw [hx] at h;exact Bool.noConfusion h
   · rfl
  simp only [show (ka&&!(ca||avD u c.1 c.2.2.2 ma))=false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],qM2,↓reduceIte] at h
  have hkb:kb=true → (cb||avD u c.1 c.2.2.2 mb)=true:=by
   intro hkt;subst hkt;simp only [Bool.true_and] at h;cases hx:(cb||avD u c.1 c.2.2.2 mb)
   · rw [hx] at h;exact Bool.noConfusion h
   · rfl
  simp only [show (kb&&!(cb||avD u c.1 c.2.2.2 mb))=false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],qM2,↓reduceIte] at h
  have hsum:s0+((bif cz then 1 else 0)+((bif ka&&ca then 1 else 0)+(bif kb&&cb then 1 else 0))) =
     (xC c.1 rest+cn c.1 (nb o a b))+(zn c.1 ka a+zn c.1 kb b):=by
   have e1:(bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl;have e2:(bif ka&&ca then 1 else 0)=zn c.1 ka a:=by cases ka <;> rfl
   have e3:(bif kb&&cb then 1 else 0)=zn c.1 kb b:=by cases kb <;> rfl
   rw [← hs0,e1,e2,e3];omega
  have key:∃ q bank', Reach u (roots.map q5) q bank'∧PS u f bank' c.2.2.2∧q6 u bank' (RF f (nb o a b)) ∧
     (∀ v,q6 u bank v → q6 u bank' v) ∧
     k+q<c.2.1+((xC c.1 rest+cn c.1 (nb o a b))+(zn c.1 ka a+zn c.1 kb b)):=by
   cases hz:cz||avD u c.1 c.2.2.2 mz
   · simp only [hz,qM2,↓reduceIte,qM8,Nat.blt_eq] at h
     obtain ⟨⟨ha', hb'⟩,hlt⟩:=h;obtain ⟨next,n1,n2,n3,n4⟩:=q1d o a b ho hr hP (vS dom hP ha') (vS dom hP hb');refine ⟨_,next,n1,n2,n3,n4,?_⟩;simp only [Nat.add_eq] at hlt;rw [hsum] at hlt;exact hlt
   · simp only [hz,↓reduceIte,Nat.blt_eq] at h
     refine ⟨_,bank,hr,hP,vS dom hP hz,fun _ h=>h,?_⟩;simp only [Nat.add_eq] at h;rw [hsum] at h;exact h
  obtain ⟨q,bank', r1,r2,r3,h5,r4⟩:=key;intro k' hk run
  have h6:ki u bank' (((qt rest a b (nb o a b) ka kb).map q5).map (q4 f)):=by
   rw [xh];intro v hv;rcases List.mem_cons.mp hv with rfl | hv
   · exact r3
   have kb':∀ v∈qb kb (RF f b) (rest.map (RF f)),q6 u bank' v:=by
     intro v hv;cases kb
     · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact h5 _ (h1 x hx)
     · rcases List.mem_cons.mp hv with rfl | hv
       · exact vS dom r2 (hkb rfl)
       · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact h5 _ (h1 x hx)
   cases ka
   · exact kb' v hv
   · rcases List.mem_cons.mp hv with rfl | hv
     · exact vS dom r2 (hka rfl)
     · exact kb' v hv
  have bound:=kh f (xA run _ nd rfl) nc r1 h6 lo;rw [xh,jU] at bound;have m1:=z9 dom ka a (qb kb (RF f b) (rest.map (RF f)));have m2:=z9 dom kb b (rest.map (RF f));have m3:=q0j dom rest;have m4:=q0h dom (nb o a b);omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat×List (Nat×Nat×Nat)) : jf:=
 let s:=Z.getD c.1 (0,0,[],false)
 (s.1,s.2.1,c.2.length,q02 u (xD s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat×List (Nat×Nat×Nat))} (hZ:∀ s∈Z,SliceProp u R T s)
  (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true) : ∀ c∈C.map (mkCut u Z),q03 u R T c:=by
 intro c hc;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc;have hi:q.1<Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false)∈Z:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
 obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
 have ps:PS u f (roots.map q5) (xD (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
  intro v hv';obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv';rw [xf dom];exact base _ (List.mem_map_of_mem (hv j hj))
 obtain ⟨bank,b1,b2⟩:=q0w q.2 (Reach.start (u:=u) (roots:=roots.map q5)) ps;exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def qC (f:qN → qN) (a:qn):=v6 fun r=>bit (f r) a
theorem qx (f:qN → qN) (a:qn) (r:qN) : bit r (qC f a)=bit (f r) a:=jD _ _
theorem q04 (f:qN → qN) (d:Nat) (a b:qn) : qC f (bin d a b)=bin d (qC f a) (qC f b):=by
 apply qh;intro r;simp only [qx,qE]
theorem q05 (f:qN → qN) (onto:Function.Surjective f) : Function.Injective (qC f):=by
 intro a b h;apply BitVec.eq_of_getLsbD_eq;intro j hj;obtain ⟨r,hr⟩:=onto ⟨j,hj⟩;have he:=congrArg (bit r) h;change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b;rw [qx,qx,hr] at he;exact he
theorem zW (f:qN → qN) : qC f zero=zero∧qC f ze=ze:=by
 constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
 · exact (qx f zero ⟨j,hj⟩).trans ((qp _).trans (qp ⟨j,hj⟩).symm)
 · exact (qx f ze ⟨j,hj⟩).trans ((qB _).trans (qB ⟨j,hj⟩).symm)
theorem xE {u T k S} (h:Live u T k S) (f:qN → qN) (onto:Function.Surjective f) :
  Live u (qC f T) k (S.image (qC f)):=by
 have inj:=q05 f onto;obtain ⟨fz,fo⟩:=zW f
 have pp (v) (p:q7 v) : q7 (qC f v):=
  ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
 induction h using Live.ind with
 | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
 | @binary k U a b d hd ha hb hab hf _ ih =>
  have fresh:qC f (bin d a b)∉(insert a (insert b U)).image (qC f):=by
   intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq▸hv)
  simp only [Finset.image_insert,q04] at fresh ih ⊢;exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat → Nat
 | 0=>0x2222222222222222 | 1=>0xc0c0c0c0c0c0c0c | 2=>0xf000f000f000f0
 | 3=>0xff000000ff00 | _=>4294901760
def loM:Nat → Nat
 | 0=>0x4444444444444444 | 1=>0x3030303030303030 | 2=>0xf000f000f000f00
 | 3=>0xff000000ff0000 | _=>0xffff00000000
def keM:Nat → Nat
 | 0=>0x9999999999999999 | 1=>0xc3c3c3c3c3c3c3c3 | 2=>0xf00ff00ff00ff00f
 | 3=>0xff0000ffff0000ff | _=>0xffff00000000ffff
def zH:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def jL (i v:Nat) : Nat:=
 Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i)<<<zH i)) (Nat.land v (loM i)>>>zH i)
def xF (i:Nat) (r:qN) : qN:=
 if (hiM i).testBit r.val then Fin.ofNat 64 (r.val+zH i) else
  if (loM i).testBit r.val then Fin.ofNat 64 (r.val - zH i) else r
def kY (i:Nat) (r:qN) : Prop:=
 ((keM i).testBit r.val=true∧(xF i r).val=r.val∧(decide (zH i≤r.val)&&(hiM i).testBit (r.val - zH i))=false∧(loM i).testBit (zH i+r.val)=false) ∨
 ((keM i).testBit r.val=false∧zH i≤r.val∧(xF i r).val=r.val - zH i∧(hiM i).testBit (r.val - zH i)=true∧(loM i).testBit (zH i+r.val)=false) ∨
 ((keM i).testBit r.val=false∧(xF i r).val=zH i+r.val∧(decide (zH i≤r.val)&&(hiM i).testBit (r.val - zH i))=false∧(loM i).testBit (zH i+r.val)=true)
theorem vK:∀ (i:Fin 5) (r:qN),kY i.val r∧xF i.val (xF i.val r)=r:=by
 unfold kY;decide +kernel
theorem za (i:Nat) (hi:i<5) (v:Nat) : W (jL i v)=qC (xF i) (W v):=by
 apply qh;intro r;rw [qc,qx,qc]
 have e:(jL i v).testBit r.val=(((v.testBit r.val&&(keM i).testBit r.val) ||
     (decide (zH i≤r.val)&&(v.testBit (r.val - zH i)&&(hiM i).testBit (r.val - zH i)))) ||
     (v.testBit (zH i+r.val)&&(loM i).testBit (zH i+r.val))):=by
   have s1:((Nat.land v (hiM i)<<<zH i).testBit r.val) =
      (decide (zH i≤r.val)&&(Nat.land v (hiM i)).testBit (r.val - zH i)):=by
     simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
   have s2:((Nat.land v (loM i)>>>zH i).testBit r.val) =
      (Nat.land v (loM i)).testBit (zH i+r.val):=
     Nat.testBit_shiftRight (Nat.land v (loM i))
   unfold jL;rw [qw,qw,s1,s2,qk,qk,qk]
 rw [e];rcases (vK ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (xF i r).val=r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
   cases hd:decide (zH i≤r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
   · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
   · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
 · change (xF i r).val=r.val - zH i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
   simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
 · change (xF i r).val=zH i+r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
   cases hd:decide (zH i≤r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
   · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
   · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def j3 (l:List Nat) (v:Nat) : Nat:=l.foldl (fun v i=>jL i v) v
theorem zX:∀ (l:List Nat) (_hl:∀ i∈l,i<5) {a b:Nat},W (j3 l a)=W (j3 l b) → W a=W b
 | [],_,_,_,h=>h
 | i :: l,hl,a,b,h=>by
  have hi:i<5:=hl i (List.mem_cons_self ..)
  have hl':∀ j∈l,j<5:=fun j hj=>hl j (qM1 _ hj)
  have e:W (jL i a)=W (jL i b):=zX l hl' h
  rw [za i hi a,za i hi b] at e
  apply qh;intro r
  have e':=congrArg (bit (xF i r)) e
  rw [qx,qx,(vK ⟨i,hi⟩ r).2] at e'
  exact e'
def zo (T:Nat) (l:List Nat) : Bool:=l.all (fun i=>Nat.blt i 5)&&Nat.beq (j3 l T) T
theorem q06 {u T k} (l:List Nat) (hT:zo T l=true) (s:List Nat)
  (h:qg u (W T) k ((s.map (j3 l)).map W).toFinset) : qg u (W T) k (s.map W).toFinset:=by
 simp only [zo,qM8,List.all_eq_true,Nat.blt_eq] at hT
 have hp:∀ (l:List Nat) (hl:∀ i∈l,i<5) (T:Nat) (s:List Nat)
   (h:qg u (W (j3 l T)) k ((s.map (j3 l)).map W).toFinset),
   qg u (W T) k (s.map W).toFinset:=by
  intro l
  induction l with
  | nil=>intro _ _ s hs;rw [show (s.map (j3 []))=s from List.map_id s] at hs;exact hs
  | cons i l ih =>
   intro hl T s h;have hi:i<5:=hl i (List.mem_cons_self ..);have hl':∀ j∈l,j<5:=fun j hj=>hl j (qM1 _ hj)
   have hs':qg u (W (jL i T)) k ((s.map (jL i)).map W).toFinset:=by
    apply ih hl' (jL i T) (s.map (jL i));have e1:(s.map (jL i)).map (j3 l)=s.map (j3 (i :: l)):=by rw [List.map_map];rfl
    have e2:j3 l (jL i T)=j3 (i :: l) T:=rfl;rw [e1,e2];exact h
   intro k' hk run;have onto:Function.Surjective (xF i):=fun r=>⟨xF i r,(vK ⟨i,hi⟩ r).2⟩;have r2:=xE run (xF i) onto;rw [← za i hi T] at r2;apply hs' k' hk
   have e:((s.map (jL i)).map W).toFinset=(s.map W).toFinset.image (qC (xF i)):=by
    ext v;simp only [qMi,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,za i hi]
   rw [e];exact r2
 apply hp l hT.1 T s;rw [qM3 hT.2];exact h
def only (l:List Nat) (p n a:Nat) : Bool:=
 Nat.blt p 64&&Nat.blt n 64&&l.all (fun x=>!(Nat.testBit x p)||Nat.testBit x n||Nat.beq x a)
theorem zi (x y:Nat) (h:x&&&y=0) : x+y=x^^^y:=by
 induction x using Nat.strong_induction_on generalizing y with
 | ind x ih =>
  by_cases hx:x=0
  · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
  · have h0:x.testBit 0=false∨y.testBit 0=false:=by
     have hb:=congrArg (fun t=>t.testBit 0) h;simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb;exact hb
    have h6:(x&&&y) / 2=(x / 2)&&&(y / 2):=by
     apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_div_two,Nat.testBit_and]
    have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
     (by rw [← h6,h])
    have hdiv:(x^^^y) / 2=x / 2^^^y / 2:=by
     apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_div_two,qMc]
    have h5:x % 2=0∨x % 2=1:=Nat.mod_two_eq_zero_or_one x;have f:y % 2=0∨y % 2=1:=Nat.mod_two_eq_zero_or_one y
    have hxm:(x^^^y) % 2=(x+y) % 2:=by
     have hb:(x^^^y).testBit 0=(x+y).testBit 0:=by
       rw [qMc,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod];rcases h5 with h1 | h1 <;> rcases f with h2 | h2 <;> rw [h1,h2]
       · rfl
       · rfl
       · rfl
       · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
     simp only [Nat.testBit_zero,decide_eq_decide] at hb
     have:(x^^^y) % 2<2:=Nat.mod_lt _ (by decide)
     have:(x+y) % 2<2:=Nat.mod_lt _ (by decide)
     omega
    have hc:(x+y) / 2=x / 2+y / 2:=by
     rcases h5 with h1 | h1 <;> rcases f with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
     · omega
     · omega
     · omega
     · exact absurd h0 (by decide)
    have hd1:=Nat.div_add_mod (x^^^y) 2;have hd2:=Nat.div_add_mod (x+y) 2;omega
theorem km (a b:Nat) : b - (a&&&b)=(a&&&b)^^^b:=by
 have h0:(a&&&b)&&&((a&&&b)^^^b)=0:=by
  apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,qMc,Nat.zero_testBit];cases a.testBit i <;> cases b.testBit i <;> rfl
 have h1:(a&&&b)^^^((a&&&b)^^^b)=b:=by
  apply Nat.eq_of_testBit_eq;intro i;simp only [qMc,Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
 have f:=zi (a&&&b) ((a&&&b)^^^b) h0;rw [h1] at f;omega
theorem vl {a b K:Nat} (ha:a<2^K) : Nat.sub a (Nat.land a b)<2^K:=
 Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem jX (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&&!(b.testBit i)):=by
 change (a - (a&&&b)).testBit i=_;rw [Nat.and_comm a b];have he:=km b a;rw [he,qMc,Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
theorem qy {K v:Nat} : Nat.sub (2^K - 1) v<2^K:=by
 change (2^K - 1) - v<2^K;have hpos:0<2^K:=Nat.two_pow_pos K;omega
theorem xi {K v:Nat} (hv:v<2^K) : Nat.land (2^K - 1) v=v:=by
 apply Nat.eq_of_testBit_eq;intro i;rw [qk,Nat.testBit_two_pow_sub_one]
 by_cases hi:i<K
 · simp only [hi,decide_true,Bool.true_and]
 · have f:v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
   simp only [hi,f,decide_false,Bool.false_and]
theorem qv {K v:Nat} (hv:v<2^K) {i:Nat} (hi:i<K) :
  (Nat.sub (2^K - 1) v).testBit i=!(v.testBit i):=by
 conv_lhs=>rw [← xi hv]
 rw [jX,Nat.testBit_two_pow_sub_one];simp only [hi,decide_true,Bool.true_and]
theorem qT {K m:Nat} (hm:m<2^K) (hne:Nat.beq m (2^K - 1)=false) :
  ∃ idx<K,m.testBit idx=false:=by
 by_contra h
 have f:m=2^K - 1:=by
  apply Nat.eq_of_testBit_eq;intro idx;rw [Nat.testBit_two_pow_sub_one]
  by_cases hlt:idx<K
  · simp only [hlt,decide_true]
    cases hb:m.testBit idx
    · exact False.elim (h ⟨idx,hlt,hb⟩)
    · rfl
  · simp only [hlt,decide_false]
    exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
 rw [f,Nat.beq_refl] at hne;exact Bool.noConfusion hne
def mkRep (N:Nat) : Nat → Nat
 | 0=>0
 | m+1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem zI (N:Nat) : ∀ (m x:Nat),x<2^N → Nat.mul x (mkRep N m)<2^(m*N)
 | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=zI N m x hx
  change x*(1+mkRep N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2^(m*N)) (2^N)]
  have h1:x*mkRep N m+1≤2^(m*N):=ih
  calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
   _=mkRep N m*x*2^N+2^N:=Nat.add_comm _ _
   _=(x*mkRep N m+1)*2^N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
   _≤2^(m*N)*2^N:=Nat.mul_le_mul_right _ h1
   _=2^N*2^(m*N):=Nat.mul_comm _ _
theorem zJ (N:Nat) : ∀ (m x:Nat),x<2^N → ∀ i j,i<m → j<N →
  (Nat.mul x (mkRep N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,i,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  have e:Nat.mul x (mkRep N (m+1))=2^N*Nat.mul x (mkRep N m)+x:=by
   change x*(1+mkRep N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)];rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x*mkRep N m) (2^N)];rfl
  rw [e,Nat.testBit_two_pow_mul_add _ hx];cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
  | succ i' =>
   have hge:¬ (Nat.succ i' * N+j<N):=by
    have h1:N≤Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
   simp only [hge,↓reduceIte];rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel];exact zJ N m x hx i' j (by omega) hj
def jF (h5 f:Nat) (w:Nat) : List Nat → Nat
 | []=>0
 | m :: ms=>Nat.lor (bif vg w m then h5 else 0) (Nat.mul (jF h5 f w ms) f)
theorem xG (N w:Nat) : ∀ P:List Nat,
  jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [List.map_nil,jF,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
 | p :: ps=>by
  have ih:=xG N w ps
  simp only [List.map_cons,jF,List.length_cons,Nat.succ_mul,jE]
  apply Nat.or_lt_two_pow
  · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by
     cases w.testBit p
     · exact Nat.two_pow_pos N
     · change (2^N - 1)<2^N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
  · change jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2^N<2^(ps.length*N+N)
    rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem xH (N w:Nat) : ∀ (P:List Nat) i j (hi:i<P.length) (_hj:j<N),
  (jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
 | p :: ps,i,j,hi,hj=>by
  simp only [List.map_cons,jF,qw,jE]
  have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by
   cases w.testBit p
   · exact Nat.two_pow_pos N
   · change (2^N - 1)<2^N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  cases i with
  | zero =>
   simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
   have h2:(Nat.mul (jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j=false:=by
     change (jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2^N).testBit j=false
     rw [show jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2^N =
      jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))<<<N from (Nat.shiftLeft_eq _ N).symm]
     rw [Nat.testBit_shiftLeft];simp only [show ¬(j≥N) by omega,decide_false,Bool.false_and]
   rw [h2,Bool.or_false];cases w.testBit p
   · simp only [Bool.cond_false,Nat.zero_testBit]
   · simp only [Bool.cond_true]
     change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
  | succ i' =>
   simp only [List.getElem_cons_succ]
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N+j)=false:=by
     apply Nat.testBit_eq_false_of_lt;refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
     have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
   rw [h1,Bool.false_or];change (jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2^N).testBit (Nat.succ i' * N+j)=_
   rw [show jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2^N =
     jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))<<<N from (Nat.shiftLeft_eq _ N).symm]
   rw [Nat.testBit_shiftLeft,Nat.succ_mul];have hge:i' * N+N+j≥N:=by omega
   rw [decide_eq_true hge,Bool.true_and];have f:i' * N+N+j - N=i' * N+j:=by omega
   rw [f];exact xH N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def qH (w:Nat) : List Nat → Nat
 | []=>0
 | m :: ms=>Nat.lor (bif vg w m then 1 else 0) (Nat.mul (qH w ms) 2)
theorem vT (w:Nat) : ∀ Q:List Nat,qH w (Q.map (Nat.pow 2))<2^Q.length
 | []=>by simp only [List.map_nil,qH,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
 | q :: qs=>by
  have ih:=vT w qs
  simp only [List.map_cons,qH,List.length_cons,Nat.pow_succ,jE]
  change ((bif w.testBit q then 1 else 0)|||(qH w (qs.map (Nat.pow 2))*2))<2^qs.length*2
  rw [show 2^qs.length*2=2^(qs.length+1) by rw [Nat.pow_succ]]
  apply Nat.or_lt_two_pow
  · have h1:(bif w.testBit q then 1 else 0)<2^1:=by cases w.testBit q <;> decide
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem k8 (w:Nat) : ∀ (Q:List Nat) j (hj:j<Q.length),
  (qH w (Q.map (Nat.pow 2))).testBit j=w.testBit Q[j]
 | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
 | q :: qs,j,hj=>by
  simp only [List.map_cons,qH,qw,jE]
  cases j with
  | zero =>
   simp only [List.getElem_cons_zero]
   have h2:(Nat.mul (qH w (qs.map (Nat.pow 2))) 2).testBit 0=false:=by
    change (qH w (qs.map (Nat.pow 2))*2).testBit 0=false;rw [show qH w (qs.map (Nat.pow 2))*2=qH w (qs.map (Nat.pow 2))<<<1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft];simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
   rw [h2,Bool.or_false];cases w.testBit q <;> rfl
  | succ j' =>
   simp only [List.getElem_cons_succ]
   have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1)=false:=by
    apply Nat.testBit_eq_false_of_lt
    have:(bif w.testBit q then 1 else 0)<2^1:=by cases w.testBit q <;> decide
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
   rw [h1,Bool.false_or];change (qH w (qs.map (Nat.pow 2))*2).testBit (j' + 1)=_;rw [show qH w (qs.map (Nat.pow 2))*2=qH w (qs.map (Nat.pow 2))<<<1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft];simp only [show decide (j' + 1≥1)=true by simp,Bool.true_and,Nat.add_sub_cancel]
   exact k8 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem kn {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
   (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
   (hQ:Q.all (fun q=>Nat.blt q 64&&!(T.testBit q))=true)
   (hlt:mask<2^(P.length*Q.length))
   (hne:Nat.beq mask (2^(P.length*Q.length) - 1)=false)
   (hcov:∀ i j (_hi:i<P.length) (_hj:j<Q.length),∀ w∈l,
    mask.testBit (i*Q.length+j)=false →
    if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true) :
   qg uB (W T) k (l.map W).toFinset:=by
 obtain ⟨idx,hidx,htb⟩:=qT hlt hne
 have hQpos:0<Q.length:=by
   by_contra hq0
   have he0:Q.length=0:=by omega
   rw [he0,Nat.mul_zero] at hidx;omega
 let i:=idx / Q.length
 let j:=idx % Q.length
 have hi:i<P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
 have hj:j<Q.length:=Nat.mod_lt idx hQpos;have eidx:i*Q.length+j=idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
 have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi);have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq,qMg] at hpi hqj
 have h5:∀ w∈l,if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true:=
   fun w hw=>hcov i j hi hj w hw (eidx.symm▸htb)
 intro k' _ run;cases uB
 · obtain ⟨v,hv,h7,h6⟩:=zh run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
    (by rw [qc];exact hpi.2) (by rw [qc];exact hqj.2)
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv);rw [qc] at h7 h6;have f:=h5 x hx;simp only [h7,h6,Bool.not_true,Bool.false_or] at f;exact Bool.noConfusion f
 · obtain ⟨v,hv,hne'⟩:=v7 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
    (by rw [qc,qc,hpi.2,hqj.2];decide)
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv);apply hne';rw [qc,qc];exact h5 x hx
def ko:Nat → List α → List α → List (List α)
 | _,acc,[]=>bif acc.isEmpty then [] else [acc.reverse]
 | 0,acc,x :: xs=>acc.reverse :: ko 15 [x] xs
 | n+1,acc,x :: xs=>ko n (x :: acc) xs
def toC16 (l:List α) : List (List α):=ko 16 [] l
theorem q0y {l:List α} : ∀ {k:Nat} {acc:List α} {b:List α} {x : α},
  b∈ko k acc l → x∈b → x∈acc∨x∈l:=by
 induction l with
 | nil =>
  intro k acc b x hb hx;unfold ko at hb;cases he:acc.isEmpty
  · rw [he,Bool.cond_false,List.mem_singleton] at hb;subst hb;exact Or.inl (List.mem_reverse.mp hx)
  · rw [he,Bool.cond_true] at hb;cases hb
 | cons y ys ih =>
  intro k acc b x hb hx;cases k with
  | zero =>
    unfold ko at hb;rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inl (List.mem_reverse.mp hx)
    · rcases ih hb hx with h | h
      · rw [List.mem_singleton] at h;subst h;exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (qM1 _ h)
  | succ n =>
    unfold ko at hb;rcases ih hb hx with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl h
    · exact Or.inr (qM1 _ h)
theorem q0z {l b:List α} {x : α} (hb:b∈toC16 l) (hx:x∈b) : x∈l:=by
 rcases q0y hb hx with h | h
 · cases h
 · exact h
def vB (cs:List (List α)) (i:Nat) : Option α:=
 match nth cs (Nat.div i 16) with
 | some blk=>nth blk (Nat.mod i 16)
 | none=>none
theorem vC {l:List α} {i:Nat} {x : α} (h:vB (toC16 l) i=some x) : x∈l:=by
 unfold vB at h;cases hb:nth (toC16 l) (Nat.div i 16) with
 | none=>rw [hb] at h;cases h
 | some blk=>rw [hb] at h;exact q0z (zG hb) (zG h)
def jl (w:qn) (flip:Bool) (p n:qN) : Prop:=
 if flip then bit p w=false∧bit n w=true else bit p w=true∧bit n w=false
def kp (T:qn) (S:Finset qn) : Prop:=
 ∃ sign:qn → Bool,∀ p n,bit p T=true → bit n T=false →
  ∃ w∈S,jl w (sign w) p n
theorem kq {u d} (hd:qS u d) (a b:qn) (flip:Bool) (p n:qN)
  (h:jl (bin d a b) flip p n) :
  jl a (flip^^(d==3)) p n∨jl b (flip^^(d==2)) p n:=by
 rcases qO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
  cases flip <;> cases hpa:bit p a <;> cases hpb:bit p b <;>
  cases hna:bit n a <;> cases hnb:bit n b <;>
  simp_all [jl,qE]
theorem k9 {u T k S} (run:Live u T k S) (tight:S.card=k+1) :
  kp T S:=by
 induction k generalizing S with
 | zero =>
  obtain ⟨rfl,_⟩:=run;exact ⟨fun _=>false,fun p n hp hn=>⟨T,Finset.mem_singleton_self _,hp,hn⟩⟩
 | succ k ih =>
  obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfr,tail⟩:=run;have fresh:bin d a b∉U:=fun h=>hfr (qM0 (qM0 h));have li:=vx tail;rw [Finset.card_insert_of_notMem fresh] at li;have h7:=Finset.card_insert_le a (insert b U);have le2:=Finset.card_insert_le b U
  have ha:a∉U:=by
    intro h;rw [Finset.insert_eq_of_mem (qM0 h:a∈insert b U)] at tight;omega
  have hb:b∉U:=by
    intro h;rw [Finset.insert_eq_of_mem h] at tight h7;omega
  have eq:(insert (bin d a b) U).card=k+1:=by
    rw [Finset.card_insert_of_notMem fresh];omega
  obtain ⟨sg,f⟩:=ih tail eq
  let fa:=sg (bin d a b)^^(d==3)
  let fb:=sg (bin d a b)^^(d==2)
  let s':=fun v:qn=>if v=a then fa else if v=b then fb else sg v
  refine ⟨s', ?_⟩;intro p n hp hn;obtain ⟨v,hv,cut⟩:=f p n hp hn;rcases Finset.mem_insert.mp hv with rfl | hu
  · rcases kq hd a b (sg (bin d a b)) p n cut with ca | cb
    · exact ⟨a,qM4 _ _,by simpa [s', fa] using ca⟩
    · exact ⟨b,qM0 (qM4 _ _),
       by simpa [s', fb,Ne.symm hab] using cb⟩
  · have h6:v≠a:=fun e=>ha (e▸hu)
    have h5:v≠b:=fun e=>hb (e▸hu)
    exact ⟨v,qM0 (qM0 hu),
      by simpa [s', h6,h5] using cut⟩
def qF (w:Nat) (flip:Bool) (pair:Nat×Nat) : Bool:=
 if flip then !(w.testBit pair.1)&&w.testBit pair.2
 else w.testBit pair.1&&!(w.testBit pair.2)
def j4:List Nat → List (Nat×Nat) → Bool
 | [],ps=>!ps.isEmpty
 | w :: ws,ps =>
  if ps.isEmpty then false else
  let a:=ps.filter fun q=>!(qF w false q)
  let b:=ps.filter fun q=>!(qF w true q)
  if ps.all (fun q=>!(qF w false q)) then j4 ws b
  else if ps.all (fun q=>!(qF w true q)) then j4 ws a
  else j4 ws a&&j4 ws b
theorem zt (sign:qn → Bool) {ws:List Nat} {pairs:List (Nat×Nat)}
  (h:j4 ws pairs=true) :
  ∃ q∈pairs,∀ w∈ws,qF w (sign (W w)) q=false:=by
 induction ws generalizing pairs with
 | nil =>
  cases pairs with
  | nil=>exact False.elim (Bool.noConfusion h)
  | cons q qs=>exact ⟨q,List.mem_cons_self ..,fun _ hm=>nomatch hm⟩
 | cons w ws ih =>
  have f (b:Bool) (hp:j4 ws (pairs.filter fun q=>!(qF w b q))=true)
      (ok:∀ q∈pairs,qF w b q=false → qF w (sign (W w)) q=false) :
      ∃ q∈pairs,∀ v∈w :: ws,qF v (sign (W v)) q=false:=by
    obtain ⟨q,hq,tail⟩:=ih hp;obtain ⟨hm,miss⟩:=List.mem_filter.mp hq;refine ⟨q,hm,?_⟩;intro v hv;rcases List.mem_cons.mp hv with rfl | hv
    · exact ok _ hm (by simpa using miss)
    · exact tail _ hv
  simp only [j4] at h
  split at h
  · exact False.elim (Bool.noConfusion h)
  · split at h
    next ha =>
      apply f true h;intro q hq hq';cases he:sign (W w)
      · simpa using (List.all_eq_true.mp ha q hq)
      · exact hq'
    next =>
      split at h
      next hb =>
        apply f false h;intro q hq hq';cases he:sign (W w)
        · exact hq'
        · simpa using (List.all_eq_true.mp hb q hq)
      next =>
        simp only [qM8] at h;obtain ⟨ha,hb⟩:=h;cases he:sign (W w)
        · exact f false ha (fun _ _ miss=>by simpa [he] using miss)
        · exact f true hb (fun _ _ miss=>by simpa [he] using miss)
def zu (T k:Nat) (ws:List Nat) (pairs:List (Nat×Nat)) : Bool:=
 Nat.beq ws.length (k+1) &&
 pairs.all (fun q=>decide (q.1<64)&&decide (q.2<64)&&T.testBit q.1&&!(T.testBit q.2)) &&
 j4 ws pairs
theorem zY {T k:Nat} {ws:List Nat} {pairs:List (Nat×Nat)}
  (nd:(ws.map W).Nodup) (ok:zu T k ws pairs=true) :
  qg true (W T) k (ws.map W).toFinset:=by
 simp only [zu,qM8] at ok;have len:=qM3 ok.1.1;intro t ht run;have sc:=vx run;rw [List.toFinset_card_of_nodup nd,List.length_map] at sc;have tk:t=k:=by omega
 subst t
 have tight:(ws.map W).toFinset.card=k+1:=by
  rw [List.toFinset_card_of_nodup nd,List.length_map,len]
 obtain ⟨sign,cover⟩:=k9 run tight;obtain ⟨⟨a,b⟩,h5,f⟩:=zt sign ok.2;have valid:=List.all_eq_true.mp ok.1.2 (a,b) h5;simp only [qM8,decide_eq_true_eq,qMg] at valid
 let p:qN:=⟨a,valid.1.1.1⟩
 let n:qN:=⟨b,valid.1.1.2⟩
 have hp:bit p (W T)=true:=(qc p T).trans valid.1.2;have hn:bit n (W T)=false:=(qc n T).trans valid.2;obtain ⟨w,hw,cut⟩:=cover p n hp hn;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hw);have miss:=f v hv
 cases eq:sign (W v) <;>
  simp [jl,qF,eq,qc,p,n] at cut miss <;>
  simp [cut.1,cut.2] at miss
abbrev zK:=Nat×List (Nat×Nat)
abbrev jB:=zK
def mkSignedM (q:zK) : jB:=q
def vU (T:Nat) (q:zK):=Nat.beq q.1 T
abbrev Tabs:=List jf×List zK×List (List Nat)×List Nat×List Nat
def Tabs.cuts (t:Tabs) : List jf:=t.1
def Tabs.kws (t:Tabs) : List zK:=t.2.1
def Tabs.perms (t:Tabs) : List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs) : List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs) : List Nat:=t.2.2.2.2
def xj (u:Bool) (k n0 n1 nl:Nat) (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat) : Bool:=
 bif Nat.blt i n0 then (match vB cuts i with
  | some c=>z8 u k rest a b z ka kb c
  | none=>false)
 else bif Nat.blt i n1 then
  if u then
   match vB kwms (Nat.sub i n0) with
   | some q=>zu q.1 k (qJ rest a b z ka kb) q.2
   | none=>false
  else false
 else
  let d:=Nat.sub i n1
  match nth perms (Nat.div d nl),vB nx (Nat.mod d nl) with
  | some l,some s =>
   let kd:=qJ rest a b z ka kb
   Nat.beq kd.length s.length &&
   (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (j3 l w) s))
  | _,_=>false
def j5:List (Nat×Nat×Nat×Nat) → List (Nat×Nat)
 | []=>[(0,0)]
 | (_,_,_,kw) :: ws=>match j5 ws with
  | []=>[(kw,0)]
  | (so,sd) :: sfs=>(Nat.lor kw so,Nat.lor sd (Nat.land kw so)) :: (so,sd) :: sfs
def qW (only uw kw:Nat) : Bool:=
 let own:=Nat.land only kw
 let yes:=Nat.land own uw
 !(Nat.beq yes 0)&&!(Nat.beq own yes)
def hasTwoPairWI (only:Nat) : List (Nat×Nat×Nat×Nat) → Bool
 | []=>false
 | (_,uw,_,kw) :: ws =>
  let own:=Nat.land only kw
  let yes:=Nat.land own uw
  if !(Nat.beq yes 0)&&!(Nat.beq own yes) then true
  else hasTwoPairWI only ws
def jz (u:Bool) (k h5 o oR dR o0 kz uz ua f ub kbM:Nat) (ja jb:Bool)
  (prefWI bsWI:List (Nat×Nat×Nat×Nat)) : Bool:=
 if !u||!(Nat.beq k (Nat.add h5 (Nat.add (bl ja) (bl jb)))) then false else
 let d0:=Nat.lor dR (Nat.land oR kz)
 let o1:=bif ja then Nat.lor o0 f else o0
 let d1:=bif ja then Nat.lor d0 (Nat.land o0 f) else d0
 let d:=bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
 let only:=Nat.xor o d
 qW only uz kz ||
 (ja&&qW only ua f) ||
 (jb&&qW only ub kbM) ||
 hasTwoPairWI only prefWI ||
 hasTwoPairWI only bsWI
def vV (u:Bool) (h7 k h5 n0 n1 nl:Nat) (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (f h6:List Nat) (prefWI bsWI:List (Nat×Nat×Nat×Nat))
  (a b z uz kz ua h8 ub kbM oR dR o0 o:Nat) (ka kb:Bool) (hs:List Nat) : Option (List Nat):=
 if !(Nat.beq o h7) then some hs
 else if jz u k h5 o oR dR o0 kz uz ua h8 ub kbM ka kb prefWI bsWI then some hs
 else match hs with
  | h :: hs'=>if xj u k n0 n1 nl cuts kwms perms nx (f++h6) a b z ka kb h then some hs' else none
  | []=>none
def j0 (u:Bool) (h7 k h5 n0 n1 nl:Nat) (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (a ua h8 b ub kbM z uz kz oR dR:Nat)
  (f h6:List Nat) (prefWI bsWI:List (Nat×Nat×Nat×Nat)) (hs:List Nat) : Option (List Nat):=
 if Nat.blt k h5 then some hs else
 let o0:=Nat.lor oR kz
 if Nat.blt k (Nat.add h5 1) then
  vV u h7 k h5 n0 n1 nl cuts kwms perms nx f h6 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 o0 false false hs
 else
  let oA:=Nat.lor o0 h8
  match (if Nat.blt k (Nat.add h5 2) then some hs
   else vV u h7 k h5 n0 n1 nl cuts kwms perms nx f h6 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
  | none=>none
  | some hs1 =>
  match vV u h7 k h5 n0 n1 nl cuts kwms perms nx f h6 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 oA true false hs1 with
  | none=>none
  | some hs2 =>
  match vV u h7 k h5 n0 n1 nl cuts kwms perms nx f h6 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
  | none=>none
  | some hs3 =>
  vV u h7 k h5 n0 n1 nl cuts kwms perms nx f h6 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 o0 false false hs3
def jY (u:Bool) (h7 k h5 n0 n1 nl:Nat) (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (s:List Nat) (a ua va h8 b ub vb kbM oR dR:Nat)
  (f h6:List Nat) (prefWI bsWI:List (Nat×Nat×Nat×Nat)) (hs:List Nat) : Option (List Nat):=
 bif u then
  let z0:=Nat.land a b
  match (if Nat.beq z0 0||Nat.beq z0 full||mem1 z0 s then some hs
   else
    let uz0:=Nat.land ua ub
    j0 true h7 k h5 n0 n1 nl cuts kwms perms nx a ua h8 b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR f h6 prefWI bsWI hs) with
  | none=>none
  | some hs1 =>
  let z1:=Nat.lor a b
  match (if Nat.beq z1 0||Nat.beq z1 full||mem1 z1 s then some hs1
   else
    let uz1:=Nat.lor ua ub
    j0 true h7 k h5 n0 n1 nl cuts kwms perms nx a ua h8 b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR f h6 prefWI bsWI hs1) with
  | none=>none
  | some hs2 =>
  let z2:=Nat.xor a (Nat.land a b)
  match (if Nat.beq z2 0||Nat.beq z2 full||mem1 z2 s then some hs2
   else
    let uz2:=Nat.sub ua (Nat.land ua ub)
    j0 true h7 k h5 n0 n1 nl cuts kwms perms nx a ua h8 b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR f h6 prefWI bsWI hs2) with
  | none=>none
  | some hs3 =>
  let z3:=Nat.xor b (Nat.land a b)
  if Nat.beq z3 0||Nat.beq z3 full||mem1 z3 s then some hs3
  else
   let h9:=Nat.sub ub (Nat.land ub ua)
   j0 true h7 k h5 n0 n1 nl cuts kwms perms nx a ua h8 b ub kbM z3 h9 (Nat.xor h9 (Nat.sub vb (Nat.land vb va))) oR dR f h6 prefWI bsWI hs3
 else
  let z0:=Nat.land a b
  match (if Nat.beq z0 0||Nat.beq z0 full||mem1 z0 s then some hs
   else j0 false h7 k h5 n0 n1 nl cuts kwms perms nx a ua h8 b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR f h6 prefWI bsWI hs) with
  | none=>none
  | some hs1 =>
  let z1:=Nat.lor a b
  if Nat.beq z1 0||Nat.beq z1 full||mem1 z1 s then some hs1
  else j0 false h7 k h5 n0 n1 nl cuts kwms perms nx a ua h8 b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR f h6 prefWI bsWI hs1
def q07 (u:Bool) (h7 k h5 n0 n1 nl:Nat) (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (s:List Nat) (a ua va h8:Nat) (f:List Nat) (prefWI:List (Nat×Nat×Nat×Nat)) :
  List (Nat×Nat×Nat×Nat) → List Nat → List (Nat×Nat) → Nat → Nat → List Nat → Option (List Nat)
 | [],_,_,_,_,hs=>some hs
 | (b,ub,vb,kbM) :: bs,_ :: h6,_ :: sfs,prefO,prefD,hs =>
  let sf:=match sfs with | x :: _=>x | []=>(0,0)
  let oR:=Nat.lor prefO sf.1
  let dR:=Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
  match jY u h7 k h5 n0 n1 nl cuts kwms perms nx s a ua va h8 b ub vb kbM oR dR f h6 prefWI bs hs with
  | none=>none
  | some hs'=>q07 u h7 k h5 n0 n1 nl cuts kwms perms nx s a ua va h8 (b :: f) ((b,ub,vb,kbM) :: prefWI) bs h6 sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
 | _,_,_,_,_,hs=>some hs
def q10 (u:Bool) (h7 k h6 n0 n1 nl:Nat) (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (s:List Nat) (f:List Nat) (prefWI:List (Nat×Nat×Nat×Nat)) :
  List (Nat×Nat×Nat×Nat) → List Nat → List (Nat×Nat) → Nat → Nat → List Nat → Option (List Nat)
 | [],_,_,_,_,hs=>some hs
 | (a,ua,va,h5) :: as,_ :: asWs,_ :: sfs,prefO,prefD,hs =>
  match q07 u h7 k h6 n0 n1 nl cuts kwms perms nx s a ua va h5 f prefWI as asWs sfs prefO prefD hs with
  | none=>none
  | some hs'=>q10 u h7 k h6 n0 n1 nl cuts kwms perms nx s (a :: f) ((a,ua,va,h5) :: prefWI) as asWs sfs (Nat.lor prefO h5) (Nat.lor prefD (Nat.land prefO h5)) hs'
 | _,_,_,_,_,hs=>some hs
def q27 (u:Bool) (h6 f h5 h7:Nat) (PM QM:List Nat) (w:Nat) : Nat×Nat×Nat×Nat:=
 let uw:=jF h6 f w PM
 let vw:=Nat.mul (qH w QM) h5
 let vw':=bif u then vw else Nat.sub h7 vw
 (w,uw,vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def q1s (u:Bool) (T:Nat) (k n0 n1 nl h7 h5 h6 f:Nat) (PM QM:List Nat)
  (cuts:List (List jf)) (kwms:List (List jB))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (s hs:List Nat) : Option (List Nat):=
 if !(asc s&&!(mem1 T s)) then none
 else
  let winfo:=s.map (q27 u h7 h5 h6 f PM QM)
  q10 u f k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (j5 winfo) 0 0 hs
def levelLoop (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
  (cuts:List (List jf)) (kwms:List (List jB)) (perms:List (List Nat)) (nx:List (List (List Nat))) :
  List (List Nat) → List Nat → Bool
 | [],_=>true
 | s :: ss,hs =>
  match q1s u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
  | none=>false
  | some hs'=>levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs) : Prop:=
 (∀ c∈t.cuts,q03 u R T c)∧t.kws.all (vU T)=true∧t.perms.all (zo T)=true ∧
 t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true ∧
 t.xts.all (fun n=>Nat.blt n 64&&!(T.testBit n))=true
def ks (T:Nat) (t:Tabs) : Bool:=
 t.kws.all (vU T)&&t.perms.all (zo T) &&
 t.mts.all (fun p=>Nat.blt p 64&&tbF T p) &&
 t.xts.all (fun n=>Nat.blt n 64&&!(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c∈t.cuts,q03 u R T c) (h:ks T t=true) : TabsP u R T t:=by
 simp only [ks,xX,qM8] at h;exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem q08 {u R T t k next o rest a b ja jb i} (ht:TabsP u R T t)
   (hn:∀ s∈next,qg u (W T) k (s.map W).toFinset)
   (ho4:x9 u o=true) (nk:(qt rest a b (nb o a b) ja jb).Nodup)
   (sub:∀ x∈qJ rest a b (nb o a b) ja jb,x<2^64)
   (hi:xj u k t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i=true) :
   qg u (W T) k (qt rest a b (nb o a b) ja jb).toFinset:=by
 unfold xj at hi;dsimp only at hi;cases h1:Nat.blt i t.cuts.length
 · rw [h1,Bool.cond_false] at hi
   cases h2:Nat.blt i (t.cuts.length+t.kws.length)
   · rw [h2,Bool.cond_false] at hi
     cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length+t.kws.length)) next.length) with
     | none=>rw [hp1] at hi;exact Bool.noConfusion hi
     | some l =>
      cases hn1:vB (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length+t.kws.length)) next.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
       rw [hp1,hn1] at hi;dsimp only at hi;simp only [qM8] at hi;obtain ⟨h6,hall0⟩:=hi
       have hall:∀ x∈qJ rest a b (nb o a b) ja jb,mem1 (j3 l x) s=true:=by
        cases hel:l.isEmpty
        · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
        · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
          have h8:l=[]:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
          subst h8;exact hall0
       have hsym:=List.all_eq_true.mp ht.2.2.1 l (zG hp1)
       have hlt5:∀ j∈l,j<5:=by
        simp only [zo,qM8,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
       rw [← jk];apply q06 l hsym
       have h5:(((qJ rest a b (nb o a b) ja jb).map (j3 l)).map W).toFinset⊆(s.map W).toFinset:=by
        intro v hv;rw [qMi,List.mem_map] at hv;obtain ⟨y,hy,rfl⟩:=hv;rw [List.mem_map] at hy;obtain ⟨x,hx,rfl⟩:=hy;have hm:=hall x hx;obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm;rw [qMi];exact List.mem_map.mpr ⟨y,hy,by rw [qM3 he]⟩
       have ndp:(((qJ rest a b (nb o a b) ja jb).map (j3 l)).map W).Nodup:=by
        have hgen:∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (j3 l)).map W).Nodup:=by
          intro kr
          induction kr with
          | nil=>intro _;exact List.nodup_nil
          | cons x xs ih =>
           intro hd;simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢;refine ⟨?_,ih hd.2⟩
           rintro ⟨_,⟨y,hy,rfl⟩,he⟩
           exact hd.1 ⟨y,hy,zX l hlt5 he⟩
        exact hgen _ (vy nk)
       have f:(s.map W).toFinset.card≤(((qJ rest a b (nb o a b) ja jb).map (j3 l)).map W).toFinset.card:=by
        rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,qM3 h6];have hle:=List.toFinset_card_le (s.map W);rw [List.length_map] at hle;exact hle
       rw [Finset.eq_of_subset_of_card_le h5 f];exact hn s (vC hn1)
   · rw [h2,Bool.cond_true] at hi
     cases hu:u with
     | false=>simp [hu] at hi
     | true =>
      simp only [hu,ite_true] at hi;cases hg:vB (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
      | none=>rw [hg] at hi;exact Bool.noConfusion hi
      | some qm =>
       rw [hg] at hi;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (vC hg);have h7:vU T q=true:=List.all_eq_true.mp ht.2.1 q hq;have h9:q.1=T:=qM3 h7;rw [← jk];apply zY (vy nk);simpa only [mkSignedM,h9] using hi
 · rw [h1,Bool.cond_true] at hi
   cases hg:vB (toC16 t.cuts) i with
   | none=>rw [hg] at hi;exact Bool.noConfusion hi
   | some q=>rw [hg] at hi;exact q0x (ht.1 q (vC hg)) ho4 nk hi
def qX (u:Bool) (P Q:List Nat) (x:Nat×Nat×Nat×Nat) : Prop:=
 x.2.1<2^(P.length*Q.length) ∧
 x.2.2.1<2^(P.length*Q.length) ∧
 x.2.2.2<2^(P.length*Q.length) ∧
 x.1<2^64 ∧
 ∀ i j (_hi:i<P.length) (_hj:j<Q.length),
  x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i] ∧
  x.2.2.1.testBit (i*Q.length+j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
  x.2.2.2.testBit (i*Q.length+j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i]&&!(x.1.testBit Q[j])))
def qi (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat) : Prop:=
 mask<2^(P.length*Q.length) ∧
 ∀ i j (_hi:i<P.length) (_hj:j<Q.length),∀ w∈l,
  mask.testBit (i*Q.length+j)=false →
  if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem kt (u:Bool) (P Q:List Nat) : qi u P Q 0 []:=
 ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem qe {u P Q m1 m2 l1 l2} (h1:qi u P Q m1 l1) (h2:qi u P Q m2 l2) :
   qi u P Q (Nat.lor m1 m2) (l1++l2):=by
 refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>?_⟩;rw [qw,Bool.or_eq_false_iff] at hm;rcases List.mem_append.mp hw with hw | hw
 · exact h1.2 i j hi hj w hw hm.1
 · exact h2.2 i j hi hj w hw hm.2
theorem js {u P Q x} (hx:qX u P Q x) : qi u P Q x.2.2.2 [x.1]:=by
 refine ⟨hx.2.2.1,fun i j hi hj w hw hm=>?_⟩;rw [List.mem_singleton] at hw;subst hw;have htb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at htb;cases hu:u <;> simp only [hu,qM2,ite_false,ite_true] at htb ⊢
 · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
   (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
 · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
   (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem q0k (u:Bool) (P Q:List Nat) {w:Nat} (hw:w<2^64) :
   let vw:=Nat.mul (qH w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
   let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
   qX u P Q (w,jF (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
     vw',
     bif u then Nat.xor (jF (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
     else Nat.land (jF (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
 set M:=P.length;set N:=Q.length;set uw:=jF (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2));set vw:=Nat.mul (qH w (Q.map (Nat.pow 2))) (mkRep N M);set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw;have h6:uw<2^(M*N):=xG N w P;have hvw:vw<2^(M*N):=zI N M (qH w (Q.map (Nat.pow 2))) (vT w Q)
 have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1=2^(M*N) - 1:=rfl
 have hvw':vw' < 2^(M*N):=by
   cases hu:u
   · simp only [vw', hu,Bool.cond_false,hall];exact qy
   · simp only [vw', hu,Bool.cond_true];exact hvw
 have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw')<2^(M*N):=by
   cases u
   · exact Nat.and_lt_two_pow _ hvw'
   · exact Nat.xor_lt_two_pow h6 hvw'
 refine ⟨h6,hvw', hkw,hw,fun i j hi hj=>?_⟩;have h5:=xH N w P i j hi hj
 have h7:vw.testBit (i*N+j)=w.testBit Q[j]:=by
   rw [zJ N M (qH w (Q.map (Nat.pow 2))) (vT w Q) i j hi hj,k8 w Q j hj]
 have f:i*N+j<M*N:=by
   calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
     _=(i+1)*N:=by rw [Nat.succ_mul]
     _≤M*N:=Nat.mul_le_mul_right N hi
 have etv':vw'.testBit (i*N+j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
   cases hu:u
   · simp only [vw', hu,Bool.cond_false,qM2,↓reduceIte]
     rw [hall,qv hvw f,h7]
   · simp only [vw', hu,Bool.cond_true,↓reduceIte];exact h7
 refine ⟨h5,etv', ?_⟩;cases u
 · dsimp only [M,N,vw'] at h5 etv' ⊢
   rw [Bool.cond_false,qk,h5,etv'];simp only [qM2,↓reduceIte]
 · dsimp only [M,N,vw'] at h5 etv' ⊢
   rw [Bool.cond_true,qQ,h5,etv'];simp only [↓reduceIte]
theorem ku {u:Bool} {P Q:List Nat} {z kz:Nat}
   (f:kz<2^(P.length*Q.length))
   (hz_bit:∀ i j (_hi:i<P.length) (_hj:j<Q.length),
    kz.testBit (i*Q.length+j) =
     (if u=true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i]&&!(z.testBit Q[j])))) :
   qi u P Q kz [z]:=by
 refine ⟨f,fun i j hi hj w hw hm=>?_⟩;rw [List.mem_singleton] at hw;subst hw;have eb:=hz_bit i j hi hj;rw [hm] at eb;cases hu:u <;> simp only [hu,ite_true,ite_false,qM2] at eb ⊢
 · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
    (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
 · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
    (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem qd (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
  ((rest++z :: qb ja a (qb jb b [])).map W).toFinset=(qt rest a b z ja jb).toFinset:=by
 ext v;cases ja <;> cases jb <;> simp only [qt,qb,qM2,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,qM5,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
def qI (u:Bool) (P Q:List Nat) (o d:Nat) (l:List (Nat×Nat×Nat×Nat)) : Prop:=
 (∀ x∈l,qX u P Q x) ∧
 o<2^(P.length*Q.length) ∧
 d<2^(P.length*Q.length) ∧
 (∀ e<P.length*Q.length,
  (o.testBit e=false → ∀ x∈l,x.2.2.2.testBit e=false) ∧
  (o.testBit e=true → d.testBit e=false →
   ∀ x∈l,∀ y∈l,x.2.2.2.testBit e=true → y.2.2.2.testBit e=true → x.1=y.1))
theorem zb (u:Bool) (P Q:List Nat) : qI u P Q 0 0 []:=
 ⟨fun _ h=>(by cases h),Nat.two_pow_pos _,Nat.two_pow_pos _,
  fun _ _=>⟨fun _ _ h=>(by cases h),fun _ _ _ h=>(by cases h)⟩⟩
theorem zL {u P Q x} (hx:qX u P Q x) : qI u P Q x.2.2.2 0 [x]:=by
 refine ⟨fun y hy=>by rw [List.mem_singleton.mp hy];exact hx,hx.2.2.1,Nat.two_pow_pos _,fun e _=>⟨?_,?_⟩⟩
 · intro ho y hy;rw [List.mem_singleton.mp hy];exact ho
 · intro _ _ y hy z hz _ _;rw [List.mem_singleton.mp hy,List.mem_singleton.mp hz]
theorem vm {u P Q o1 d1 o2 d2 l1 l2}
   (h1:qI u P Q o1 d1 l1) (h2:qI u P Q o2 d2 l2) :
   qI u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1++l2):=by
 refine ⟨fun x hx=>(List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
   Nat.or_lt_two_pow h1.2.1 h2.2.1,
   Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
   fun e he=>⟨?_,?_⟩⟩
 · intro ho x hx
   rw [qw,Bool.or_eq_false_iff] at ho;rcases List.mem_append.mp hx with hx | hx
   · exact (h1.2.2.2 e he).1 ho.1 x hx
   · exact (h2.2.2.2 e he).1 ho.2 x hx
 · intro ho hd x hx y hy hxb hyb
   rw [qw,qMf] at ho;rw [qw,qw,qk,Bool.or_eq_false_iff,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hd;obtain ⟨⟨hd1,hd2⟩,hdisj⟩:=hd;rcases ho with h6 | ho2
   · have f:o2.testBit e=false:=hdisj.resolve_left (by rw [h6];decide)
     have hx1:x∈l1:=(List.mem_append.mp hx).resolve_right fun h=>Bool.noConfusion (((h2.2.2.2 e he).1 f x h).symm.trans hxb);have hy1:y∈l1:=(List.mem_append.mp hy).resolve_right fun h=>Bool.noConfusion (((h2.2.2.2 e he).1 f y h).symm.trans hyb);exact (h1.2.2.2 e he).2 h6 hd1 x hx1 y hy1 hxb hyb
   · have h5:o1.testBit e=false:=hdisj.resolve_right (by rw [ho2];decide)
     have hx2:x∈l2:=(List.mem_append.mp hx).resolve_left fun h=>Bool.noConfusion (((h1.2.2.2 e he).1 h5 x h).symm.trans hxb);have hy2:y∈l2:=(List.mem_append.mp hy).resolve_left fun h=>Bool.noConfusion (((h1.2.2.2 e he).1 h5 y h).symm.trans hyb);exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem jm {u P Q o d l x} (hl:qI u P Q o d l) (hx:qX u P Q x) :
  qI u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l++[x]):=by
 have hm:=vm hl (zL hx);have hd0:Nat.lor d 0=d:=Nat.eq_of_testBit_eq fun i=>by rw [qw,Nat.zero_testBit,Bool.or_false]
 rwa [hd0] at hm
theorem zv {u P Q o d l x} (hx:qX u P Q x) (hl:qI u P Q o d l) :
  qI u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l):=by
 have hm:=vm (zL hx) hl;have hd0:Nat.lor 0 d=d:=Nat.eq_of_testBit_eq fun i=>by rw [qw,Nat.zero_testBit,Bool.false_or]
 rw [hd0,List.singleton_append] at hm;exact hm
theorem ql {u P Q o d l x} (hx:qX u P Q x) (hl:qI u P Q o d l) :
  qI u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l):=by
 have hm:=zv hx hl
 rwa [show Nat.lor x.2.2.2 o=Nat.lor o x.2.2.2 from Nat.or_comm _ _,
   show Nat.land x.2.2.2 o=Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem kf {u P Q o d l} (h:qI u P Q o d l) : qi u P Q o (l.map Prod.fst):=by
 refine ⟨h.2.1,fun i j hi hj w hw hm=>?_⟩;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hw
 have hlt:i*Q.length+j<P.length*Q.length:=by
   calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
    _=(i+1)*Q.length:=by rw [Nat.succ_mul]
    _≤P.length*Q.length:=Nat.mul_le_mul_right Q.length hi
 have h0:=(h.2.2.2 (i*Q.length+j) hlt).1 hm x hx;have htb:=((h.1 x hx).2.2.2.2 i j hi hj).2.2;rw [h0] at htb;cases hu:u <;> simp only [hu,qM2,ite_false,ite_true] at htb ⊢
 · cases h1:x.1.testBit P[i] <;> cases h2:x.1.testBit Q[j] <;>
    (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at htb;exact htb))
 · cases h1:x.1.testBit P[i] <;> cases h2:x.1.testBit Q[j] <;>
    (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at htb;exact htb))
theorem vu:∀ l:List (Nat×Nat×Nat×Nat),j5 l≠[]
 | []=>by decide
 | _ :: tl=>by unfold j5;cases j5 tl <;> exact List.cons_ne_nil _ _
theorem kZ (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat×Nat×Nat×Nat)),
  (∀ x∈ws,qX u P Q x) →
  qI u P Q ((j5 ws).headD (0,0)).1 ((j5 ws).headD (0,0)).2 ws
 | [],_=>zb u P Q
 | x :: xs,f=>by
  have ih:=kZ u P Q xs (fun y hy=>f y (qM1 _ hy))
  have hx:=f x (List.mem_cons_self ..)
  unfold j5
  cases hs:j5 xs with
  | nil=>exact False.elim (vu xs hs)
  | cons sf tl =>
   rw [hs] at ih
   simp only [List.headD_cons] at ih ⊢
   exact zv hx ih
theorem jZ {K m:Nat} (hm:m<2^K) (hne:Nat.beq m 0=false) :
  ∃ e<K,m.testBit e=true:=by
 by_contra h
 have hm0:m=0:=Nat.eq_of_testBit_eq fun e=>by
  rw [Nat.zero_testBit]
  by_cases he:e<K
  · cases hb:m.testBit e
    · rfl
    · exact False.elim (h ⟨e,he,hb⟩)
  · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
 rw [hm0,Nat.beq_refl] at hne;exact Bool.noConfusion hne
theorem v8 {K own uw:Nat} (ho:own<2^K)
  (hne:Nat.beq own (Nat.land own uw)=false) :
  ∃ e<K,own.testBit e=true∧uw.testBit e=false:=by
 by_contra h
 have heq:own=Nat.land own uw:=Nat.eq_of_testBit_eq fun e=>by
  rw [qk]
  by_cases he:e<K
  · cases hb:own.testBit e
    · rfl
    · cases hu:uw.testBit e
      · exact False.elim (h ⟨e,he,hb,hu⟩)
      · rfl
  · have h0:own.testBit e=false:=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h0,Bool.false_and]
 rw [← heq,Nat.beq_refl] at hne;exact Bool.noConfusion hne
theorem zM {T k o d:Nat} {P Q ws:List Nat} {l:List (Nat×Nat×Nat×Nat)} {x:Nat×Nat×Nat×Nat}
  (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
  (hQ:Q.all (fun q=>Nat.blt q 64&&!(T.testBit q))=true)
  (hex:qI true P Q o d l) (hx:x∈l)
  (hnd:(ws.map W).Nodup) (h7:ws.length=k+1)
  (hfin:((l.map Prod.fst).map W).toFinset=(ws.map W).toFinset)
  (hit:qW (Nat.xor o d) x.2.1 x.2.2.2=true) :
  qg true (W T) k (ws.map W).toFinset:=by
 unfold qW at hit;simp only [qM8,qMg] at hit;obtain ⟨hyes_ne,h5⟩:=hit;have hxinv:=hex.1 x hx;set K:=P.length*Q.length;set own:=Nat.land (Nat.xor o d) x.2.2.2;have h6:own<2^K:=Nat.and_lt_two_pow _ hxinv.2.2.1;have f:Nat.land own x.2.1<2^K:=Nat.and_lt_two_pow _ hxinv.1;obtain ⟨e1,he1,hyes1⟩:=jZ f hyes_ne;rw [qk,qM8] at hyes1
 obtain ⟨e2,he2,hown2,huw2⟩:=v8 h6 h5;intro t ht run;have sc:=vx run;rw [List.toFinset_card_of_nodup hnd,List.length_map,h7] at sc;have tk:t=k:=by omega
 subst t
 have tight:(ws.map W).toFinset.card=k+1:=by
  rw [List.toFinset_card_of_nodup hnd,List.length_map,h7]
 obtain ⟨sg,cover⟩:=k9 run tight
 have forced:∀ e,e<K → own.testBit e=true → sg (W x.1)=!(x.2.1.testBit e):=by
  intro e he hown;have hown':=hown;dsimp only [own] at hown';rw [qk,qM8] at hown';obtain ⟨hxd,hkw⟩:=hown'
  have ho_t:o.testBit e=true:=by
   cases ho0:o.testBit e
   · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
   · rfl
  have hd_f:d.testBit e=false:=by
   rw [qQ,ho_t] at hxd;cases hd0:d.testBit e
   · rfl
   · rw [hd0] at hxd;exact False.elim (Bool.noConfusion hxd)
  have hQpos:0<Q.length:=by
   by_contra hq0
   have he0:Q.length=0:=by omega
   dsimp only [K] at he;rw [he0,Nat.mul_zero] at he;omega
  let i:=e / Q.length
  let j:=e % Q.length
  have hi:i<P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact he)
  have hj:j<Q.length:=Nat.mod_lt e hQpos;have eidx:i*Q.length+j=e:=by rw [Nat.mul_comm];exact Nat.div_add_mod e Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi);have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq,qMg] at hpi hqj
  let p:qN:=⟨P[i],hpi.1⟩
  let n:qN:=⟨Q[j],hqj.1⟩
  obtain ⟨v,hv,cut⟩:=cover p n ((qc p T).trans hpi.2) ((qc n T).trans hqj.2);rw [← hfin,qMi,List.mem_map] at hv;obtain ⟨w1,hw1,rfl⟩:=hv;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hw1;have hyinv:=hex.1 y hy
  have hy_kw:y.2.2.2.testBit e=true:=by
   rw [← eidx,(hyinv.2.2.2.2 i j hi hj).2.2];simp only [↓reduceIte];cases hs:sg (W y.1) <;> simp only [jl,hs,↓reduceIte,qM2,qc,p,n] at cut <;> rw [cut.1,cut.2] <;> rfl
  have h8:y.1=x.1:=(hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw;rw [h8] at cut;have hxu:x.2.1.testBit e=x.1.testBit P[i]:=by rw [← eidx];exact (hxinv.2.2.2.2 i j hi hj).1
  rw [hxu];cases hs:sg (W x.1) <;> simp only [jl,hs,↓reduceIte,qM2,qc,p,n] at cut <;> rw [cut.1] <;> rfl
 have f1:=forced e1 he1 hyes1.1;have f2:=forced e2 he2 hown2;rw [hyes1.2] at f1;rw [huw2] at f2;exact Bool.noConfusion (f1.symm.trans f2)
theorem j8 {only:Nat} : ∀ {ws:List (Nat×Nat×Nat×Nat)},
  hasTwoPairWI only ws=true → ∃ x∈ws,qW only x.2.1 x.2.2.2=true
 | [],h=>by cases h
 | x :: xs,h=>by
  unfold hasTwoPairWI at h
  cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0)&&!(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
  · simp only [hc,qM2,↓reduceIte] at h
    obtain ⟨y,hy,hit⟩:=j8 h
    exact ⟨y,qM1 _ hy,hit⟩
  · exact ⟨x,List.mem_cons_self ..,hc⟩
def kv (oR dR o0 kz f kbM:Nat) (ja jb:Bool) : Nat:=
 let d0:=Nat.lor dR (Nat.land oR kz)
 let o1:=bif ja then Nat.lor o0 f else o0
 let d1:=bif ja then Nat.lor d0 (Nat.land o0 f) else d0
 bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
theorem kx {u:Bool} {R:List Nat} {t:Tabs} {T k h6 o oR dR o0 a b z uz kz ua h7 ub kbM:Nat} {ja jb:Bool}
  {f h5:List Nat} {prefWI bsWI kidWI:List (Nat×Nat×Nat×Nat)}
  (ht:TabsP u R T t)
  (nd:(qt (f++h5) a b z ja jb).Nodup)
  (rlen_eq:h6=(f++h5).length)
  (hex:u=true → qI true t.mts t.xts o (kv oR dR o0 kz h7 kbM ja jb) kidWI)
  (hfin:((kidWI.map Prod.fst).map W).toFinset=(qt (f++h5) a b z ja jb).toFinset)
  (hz_m:∃ vz,(z,uz,vz,kz)∈kidWI)
  (ha_m:ja=true → ∃ va,(a,ua,va,h7)∈kidWI)
  (hb_m:jb=true → ∃ vb,(b,ub,vb,kbM)∈kidWI)
  (hp_m:∀ x∈prefWI,x∈kidWI)
  (hs_m:∀ x∈bsWI,x∈kidWI)
  (h:jz u k h6 o oR dR o0 kz uz ua h7 ub kbM ja jb prefWI bsWI=true) :
  qg u (W T) k (qt (f++h5) a b z ja jb).toFinset:=by
 cases hu:u with
 | false=>simp only [jz,hu,Bool.not_false,Bool.true_or,↓reduceIte] at h;cases h
 | true =>
  subst hu;simp only [jz,Bool.not_true,Bool.false_or] at h;cases hlen_b:Nat.beq k (Nat.add h6 (Nat.add (bl ja) (bl jb)))
  · simp only [hlen_b,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hlen_b,Bool.not_true,qM2,↓reduceIte] at h
    have hkeq:k=(f++h5).length+(bl ja+bl jb):=by
      have e:=qM3 hlen_b;rw [← rlen_eq];exact e
    have hkid_len:(qJ (f++h5) a b z ja jb).length=k+1:=by
      cases ja <;> cases jb <;>
       simp only [qJ,bl,Bool.cond_true,Bool.cond_false,List.length_cons] at hkeq ⊢ <;> omega
    have hfin':((kidWI.map Prod.fst).map W).toFinset=((qJ (f++h5) a b z ja jb).map W).toFinset:=by
      rw [hfin,jk]
    rw [← jk]
    have run1:∀ x∈kidWI,qW (Nat.xor o (kv oR dR o0 kz h7 kbM ja jb)) x.2.1 x.2.2.2=true →
       qg true (W T) k ((qJ (f++h5) a b z ja jb).map W).toFinset:=
      fun x hx hit=>zM ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (vy nd) hkid_len hfin' hit
    simp only [qMf,qM8] at h;rcases h with (((hz | ⟨hja,ha⟩) | ⟨hjb,hb⟩) | hp) | hs
    · obtain ⟨vz,hzm⟩:=hz_m;exact run1 _ hzm hz
    · obtain ⟨va,ham⟩:=ha_m hja;exact run1 _ ham ha
    · obtain ⟨vb,hbm⟩:=hb_m hjb;exact run1 _ hbm hb
    · obtain ⟨x,hx,hit⟩:=j8 hp;exact run1 x (hp_m x hx) hit
    · obtain ⟨x,hx,hit⟩:=j8 hs;exact run1 x (hs_m x hx) hit
theorem v3 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
   {next:List (List Nat)} {s:List Nat} {a b o uz kz ua h7 ub kbM oR dR o0 oM:Nat} {ja jb:Bool}
   {f h5 hs hs':List Nat} {prefWI bsWI kidWI:List (Nat×Nat×Nat×Nat)} {extra:List Nat}
   (ht:TabsP u R T0 t) (hn:∀ sx∈next,qg u (W T0) k (sx.map W).toFinset)
   (ho4:x9 u o=true) (nk:(qt (f++h5) a b (nb o a b) ja jb).Nodup)
   (sub:∀ x∈qJ (f++h5) a b (nb o a b) ja jb,x<2^64)
   (rlen_eq:s.length - 2=(f++h5).length)
   (hmc:qi u t.mts t.xts oM ((f++h5)++extra))
   (h8:(((f++h5)++extra).map W).toFinset=(qt (f++h5) a b (nb o a b) ja jb).toFinset)
   (hex:u=true → qI true t.mts t.xts oM (kv oR dR o0 kz h7 kbM ja jb) kidWI)
   (hfinWI:u=true → ((kidWI.map Prod.fst).map W).toFinset=(qt (f++h5) a b (nb o a b) ja jb).toFinset)
   (hz_m:u=true → ∃ vz,(nb o a b,uz,vz,kz)∈kidWI)
   (ha_m:u=true → ja=true → ∃ va,(a,ua,va,h7)∈kidWI)
   (hb_m:u=true → jb=true → ∃ vb,(b,ub,vb,kbM)∈kidWI)
   (hp_m:u=true → ∀ x∈prefWI,x∈kidWI)
   (hs_m:u=true → ∀ x∈bsWI,x∈kidWI)
   (hbr:vV u (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
    t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
    f h5 prefWI bsWI a b (nb o a b) uz kz ua h7 ub kbM oR dR o0 oM ja jb hs=some hs') :
   qg u (W T0) k (qt (f++h5) a b (nb o a b) ja jb).toFinset:=by
 unfold vV at hbr;cases hc:Nat.beq oM (2^(t.mts.length*t.xts.length) - 1)
 · rw [← h8];exact kn ht.2.2.2.1 ht.2.2.2.2 hmc.1 hc hmc.2
 · simp only [hc,Bool.not_true,qM2,↓reduceIte] at hbr
   cases h6:jz u k (s.length - 2) oM oR dR o0 kz uz ua h7 ub kbM ja jb prefWI bsWI with
   | true =>
    cases hu:u with
    | false=>simp only [jz,hu,Bool.not_false,Bool.true_or,↓reduceIte] at h6;cases h6
    | true =>
     subst hu;exact kx ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) h6
   | false =>
    simp only [h6,qM2,↓reduceIte] at hbr;cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
     dsimp only at hbr;cases hi:xj u k t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (f++h5) a b (nb o a b) ja jb h
     · rw [hi] at hbr;cases hbr
     · exact q08 ht hn ho4 nk sub hi
theorem xk {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
   {next:List (List Nat)} {s:List Nat} {a ua va h8 b ub vb kbM o uz kz oR dR:Nat} {ja jb:Bool}
   {f h5 hs hs':List Nat} {prefWI bsWI:List (Nat×Nat×Nat×Nat)}
   (ht:TabsP u R T0 t) (hn:∀ sx∈next,qg u (W T0) k (sx.map W).toFinset)
   (ndW:(s.map W).Nodup) (hlt_s:∀ x∈s,x<2^64) (ho4:qS u o)
   (hperm:(a :: b :: (f++h5)).Perm s)
   (hfit:(f++h5).length+(bl ja+bl jb)≤k)
   (ha_w:qX u t.mts t.xts (a,ua,va,h8)) (hb_w:qX u t.mts t.xts (b,ub,vb,kbM))
   (y3:W (nb o a b)∉s.map W)
   (hpWs:f=prefWI.map Prod.fst) (hbWs:h5=bsWI.map Prod.fst)
   (hexR:qI u t.mts t.xts oR dR (prefWI++bsWI))
   (hkz:qi u t.mts t.xts kz [nb o a b])
   (hwz:u=true → ∃ vz,qX true t.mts t.xts (nb o a b,uz,vz,kz))
   (hchk:j0 u (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
     t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
     a ua h8 b ub kbM (nb o a b) uz kz oR dR f h5 prefWI bsWI hs=some hs') :
   qg u (W T0) k (qt (f++h5) a b (nb o a b) ja jb).toFinset:=by
 have _:=R;set z:=nb o a b
 have x1:x9 u o=true:=by
   cases u
   · rcases ho4 with h | ⟨h,_⟩
     · simpa only [x9,Bool.false_or,Nat.blt_eq] using h
     · exact Bool.noConfusion h
   · rfl
 have ndp:((a :: b :: (f++h5)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW;simp only [List.map_cons,List.nodup_cons,qM9,not_or] at ndp
 have nk:(qt (f++h5) a b z ja jb).Nodup:=by
   have n1:=z7 jb (W b) _ ndp.2.2 ndp.2.1
   have n2:W a∉qb jb (W b) ((f++h5).map W):=by
     cases jb
     · exact ndp.1.2
     · simp only [qb,ite_true,qM9,not_or];exact ndp.1
   refine List.nodup_cons.mpr ⟨?_,z7 ja _ _ n1 n2⟩;intro hm;apply y3
   have sub:W z∈(a :: b :: (f++h5)).map W:=by
     rcases zD hm with h | h
     · rw [h];exact List.mem_cons_self ..
     · rcases zD h with h | h
       · rw [h];exact qM1 _ (List.mem_cons_self ..)
       · exact qM1 _ (qM1 _ h)
   exact (hperm.map W).mem_iff.mp sub
 have sub:∀ x∈qJ (f++h5) a b z ja jb,x<2^64:=by
   intro x hx';rcases q00 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
   · have la:Nat.land a b<2^64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
     dsimp only [z,nb]
     cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
       first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
   · exact ha_w.2.2.2.1
   · exact hb_w.2.2.2.1
   · exact hlt_s x (hperm.mem_iff.mp (qM1 _ (qM1 _ hx')))
 have x2:qi u t.mts t.xts oR (f++h5):=by
   have h:=kf hexR;rwa [List.map_append,← hpWs,← hbWs] at h
 have hka:=js ha_w;have hkb:=js hb_w;have hfstR:(prefWI++bsWI).map Prod.fst=f++h5:=by rw [List.map_append,hpWs,hbWs]
 have rlen_eq:s.length - 2=(f++h5).length:=by
   have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
 have h7:∀ (ex:List (Nat×Nat×Nat×Nat)),
     (((prefWI++bsWI)++ex).map Prod.fst).map W=((f++h5)++ex.map Prod.fst).map W:=by
   intro ex;rw [List.map_append,hfstR]
 have y6:Nat.blt k (s.length - 2)=false:=by
   rw [rlen_eq];cases h0:Nat.blt k (f++h5).length
   · rfl
   · rw [Nat.blt_eq] at h0;omega
 unfold j0 at hchk;simp only [y6,qM2,↓reduceIte] at hchk;set y1:=2^(t.mts.length*t.xts.length) - 1;set n0:=t.cuts.length;set n1:=t.cuts.length+t.kws.length;set nl:=next.length;set cuts:=toC16 t.cuts;set kwms:=toC16 (t.kws.map mkSignedM);set nx:=toC16 next;set o0:=Nat.lor oR kz
 have y4:∀ {hs0 hs1:List Nat},ja=false → jb=false →
     vV u y1 k (s.length - 2) n0 n1 nl cuts kwms t.perms nx f h5 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 o0 false false hs0=some hs1 →
     qg u (W T0) k (qt (f++h5) a b z ja jb).toFinset:=by
   intro hs0 hs1 hja hjb hbr;subst hja hjb;cases hu:u
   · subst hu
     exact v3 (kidWI:=[]) ht hn x1 nk sub rlen_eq (qe x2 hkz) (qd (f++h5) a b z false false)
       (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
       (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
       (fun hh=>Bool.noConfusion hh) hbr
   · subst hu
     obtain ⟨vz,y0⟩:=hwz rfl
     let h6:Nat×Nat×Nat×Nat:=(z,uz,vz,kz)
     exact v3 (kidWI:=(prefWI++bsWI)++[h6]) ht hn x1 nk sub rlen_eq
       (qe x2 hkz) (qd (f++h5) a b z false false)
       (fun _=>jm hexR y0)
       (fun _=>by rw [h7 [h6]];exact qd (f++h5) a b z false false)
       (fun _=>⟨vz,List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
       (fun _ hh=>Bool.noConfusion hh) (fun _ hh=>Bool.noConfusion hh)
       (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ hx))
       (fun _ x hx=>List.mem_append_left _ (List.mem_append_right _ hx)) hbr
 cases h9:Nat.blt k (Nat.add (s.length - 2) 1)
 · simp only [h9,qM2,↓reduceIte] at hchk
   set oA:=Nat.lor o0 h8
   cases h1:(if Nat.blt k (Nat.add (s.length - 2) 2)=true then some hs
       else vV u y1 k (s.length - 2) n0 n1 nl cuts kwms t.perms nx f h5 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
   | none=>rw [h1] at hchk;cases hchk
   | some hs1 =>
     rw [h1] at hchk;dsimp only at hchk;cases h2:vV u y1 k (s.length - 2) n0 n1 nl cuts kwms t.perms nx f h5 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 oA true false hs1 with
     | none=>rw [h2] at hchk;cases hchk
     | some hs2 =>
       rw [h2] at hchk;dsimp only at hchk;cases h3:vV u y1 k (s.length - 2) n0 n1 nl cuts kwms t.perms nx f h5 prefWI bsWI a b z uz kz ua h8 ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
       | none=>rw [h3] at hchk;cases hchk
       | some hs3 =>
         rw [h3] at hchk;dsimp only at hchk;cases ja <;> cases jb
         · exact y4 rfl rfl hchk
         · cases hu:u
           · subst hu
             exact v3 (kidWI:=[]) ht hn x1 nk sub rlen_eq
               (by have h:=qe (qe x2 hkz) hkb;rwa [List.append_assoc] at h)
               (qd (f++h5) a b z false true)
               (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
               (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
               (fun hh=>Bool.noConfusion hh) h3
           · subst hu
             obtain ⟨vz,y0⟩:=hwz rfl
             let h6:Nat×Nat×Nat×Nat:=(z,uz,vz,kz)
             let bWI:Nat×Nat×Nat×Nat:=(b,ub,vb,kbM)
             exact v3 (kidWI:=((prefWI++bsWI)++[h6])++[bWI]) ht hn x1 nk sub rlen_eq
               (by have h:=qe (qe x2 hkz) hkb;rwa [List.append_assoc] at h)
               (qd (f++h5) a b z false true)
               (fun _=>jm (jm hexR y0) hb_w)
               (fun _=>by rw [List.append_assoc,h7 ([h6]++[bWI])];exact qd (f++h5) a b z false true)
               (fun _=>⟨vz,List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
               (fun _ hh=>Bool.noConfusion hh)
               (fun _ _=>⟨vb,List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
               (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
               (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
         · cases hu:u
           · subst hu
             exact v3 (kidWI:=[]) ht hn x1 nk sub rlen_eq
               (by have h:=qe (qe x2 hkz) hka;rwa [List.append_assoc] at h)
               (qd (f++h5) a b z true false)
               (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
               (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
               (fun hh=>Bool.noConfusion hh) h2
           · subst hu
             obtain ⟨vz,y0⟩:=hwz rfl
             let h6:Nat×Nat×Nat×Nat:=(z,uz,vz,kz)
             let y2:Nat×Nat×Nat×Nat:=(a,ua,va,h8)
             exact v3 (kidWI:=((prefWI++bsWI)++[h6])++[y2]) ht hn x1 nk sub rlen_eq
               (by have h:=qe (qe x2 hkz) hka;rwa [List.append_assoc] at h)
               (qd (f++h5) a b z true false)
               (fun _=>jm (jm hexR y0) ha_w)
               (fun _=>by rw [List.append_assoc,h7 ([h6]++[y2])];exact qd (f++h5) a b z true false)
               (fun _=>⟨vz,List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
               (fun _ _=>⟨va,List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
               (fun _ hh=>Bool.noConfusion hh)
               (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
               (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
         · have y5:Nat.blt k (Nat.add (s.length - 2) 2)=false:=by
             rw [rlen_eq];simp only [bl,Bool.cond_true] at hfit;cases y7:Nat.blt k (Nat.add (f++h5).length 2)
             · rfl
             · rw [Nat.blt_eq] at y7;change k<(f++h5).length+2 at y7;omega
           simp only [y5,qM2,↓reduceIte] at h1;cases hu:u
           · subst hu
             exact v3 (kidWI:=[]) ht hn x1 nk sub rlen_eq
               (by have h:=qe (qe (qe x2 hkz) hka) hkb;rwa [List.append_assoc,List.append_assoc] at h)
               (qd (f++h5) a b z true true)
               (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
               (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh) (fun hh=>Bool.noConfusion hh)
               (fun hh=>Bool.noConfusion hh) h1
           · subst hu
             obtain ⟨vz,y0⟩:=hwz rfl
             let h6:Nat×Nat×Nat×Nat:=(z,uz,vz,kz)
             let y2:Nat×Nat×Nat×Nat:=(a,ua,va,h8)
             let bWI:Nat×Nat×Nat×Nat:=(b,ub,vb,kbM)
             exact v3 (kidWI:=(((prefWI++bsWI)++[h6])++[y2])++[bWI]) ht hn x1 nk sub rlen_eq
               (by have h:=qe (qe (qe x2 hkz) hka) hkb;rwa [List.append_assoc,List.append_assoc] at h)
               (qd (f++h5) a b z true true)
               (fun _=>jm (jm (jm hexR y0) ha_w) hb_w)
               (fun _=>by rw [List.append_assoc,List.append_assoc,h7 ([h6]++([y2]++[bWI]))];exact qd (f++h5) a b z true true)
               (fun _=>⟨vz,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
               (fun _ _=>⟨va,List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
               (fun _ _=>⟨vb,List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
               (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
               (fun _ x hx=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
 · simp only [h9,↓reduceIte] at hchk
   rw [Nat.blt_eq,rlen_eq] at h9;change k<(f++h5).length+1 at h9;cases ja <;> cases jb
   · exact y4 rfl rfl hchk
   · simp only [bl,Bool.cond_false,Bool.cond_true] at hfit;omega
   · simp only [bl,Bool.cond_false,Bool.cond_true] at hfit;omega
   · simp only [bl,Bool.cond_true] at hfit;omega
theorem v9 {P Q:List Nat} {z uz vz:Nat}
  (h6:z<2^64)
  (h5:uz<2^(P.length*Q.length)) (f:vz<2^(P.length*Q.length))
  (hz_bit:∀ i j (_hi:i<P.length) (_hj:j<Q.length),
   uz.testBit (i*Q.length+j)=z.testBit P[i]∧vz.testBit (i*Q.length+j)=z.testBit Q[j]) :
  qX true P Q (z,uz,vz,Nat.xor uz vz):=by
 refine ⟨h5,f,Nat.xor_lt_two_pow h5 f,h6,fun i j hi hj=>?_⟩;obtain ⟨eu,ev⟩:=hz_bit i j hi hj;refine ⟨eu,by simp only [↓reduceIte];exact ev,by simp only [↓reduceIte,qQ,eu,ev]⟩
theorem xI {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
   {next:List (List Nat)} {s:List Nat} {a ua va y1 b ub vb kbM oR dR o:Nat} {ja jb:Bool}
   {f h8 hs hs_out:List Nat} {prefWI bsWI:List (Nat×Nat×Nat×Nat)}
   (ht:TabsP u R T t) (hn:∀ sx∈next,qg u (W T) k (sx.map W).toFinset)
   (ndW:(s.map W).Nodup) (hlt_s:∀ x∈s,x<2^64) (ho4:qS u o)
   (hperm:(a :: b :: (f++h8)).Perm s) (hfit:(f++h8).length+(bl ja+bl jb)≤k)
   (ha:qX u t.mts t.xts (a,ua,va,y1)) (hb:qX u t.mts t.xts (b,ub,vb,kbM))
   (hpWs:f=prefWI.map Prod.fst) (hbWs:h8=bsWI.map Prod.fst)
   (hexR:qI u t.mts t.xts oR dR (prefWI++bsWI))
   (h5:W (nb o a b)∉s.map W) (hnot0:W (nb o a b)≠zero) (hnot1:W (nb o a b)≠ze)
   (hpk:jY u (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
    t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
    s a ua va y1 b ub vb kbM oR dR f h8 prefWI bsWI hs=some hs_out) :
   qg u (W T) k (qt (f++h8) a b (nb o a b) ja jb).toFinset:=by
 have y0:=fun hs1 hs2 uz kz hkz hwz hchk =>
   xk ht hn ndW hlt_s ho4 hperm hfit ha hb h5 hpWs hbWs hexR (uz:=uz) (kz:=kz) hkz hwz (hs:=hs1) (hs':=hs2) hchk
 have x2:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have h7:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1;have x1:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have h6:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1;dsimp only at x2 h7 x1 h6;unfold jY at hpk;cases u
 · simp only [Bool.cond_false] at hpk
   simp only [qM2,↓reduceIte] at h7 h6
   cases hr0:(if Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||mem1 (Nat.land a b) s then some hs
      else j0 false (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        a ua y1 b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR f h8 prefWI bsWI hs) with
   | none=>rw [hr0] at hpk;cases hpk
   | some hs1 =>
    rw [hr0] at hpk;dsimp only at hpk;rcases ho4 with ho2 | ⟨hf,_⟩
    · have y3:o=0∨o=1:=by omega
      rcases y3 with rfl | rfl
      · have hns:=j2 hnot0 hnot1 h5
        change (Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||mem1 (Nat.land a b) s)=false at hns;simp only [hns,qM2,↓reduceIte] at hr0
        have hkz:=ku (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
          (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
          rw [qk,qk,qw,x2 i j hi hj,x1 i j hi hj,h7 i j hi hj,h6 i j hi hj];change _=(if false=true then _ else ((Nat.land a b).testBit _&&!((Nat.land a b).testBit _)));rw [qk,qk];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
        exact y0 hs hs1 0 _ hkz (fun hh=>Bool.noConfusion hh) hr0
      · have hns:=j2 hnot0 hnot1 h5
        change (Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||mem1 (Nat.lor a b) s)=false at hns;simp only [hns,qM2,↓reduceIte] at hpk
        have hkz:=ku (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
          (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
          rw [qk,qw,qk,x2 i j hi hj,x1 i j hi hj,h7 i j hi hj,h6 i j hi hj];change _=(if false=true then _ else ((Nat.lor a b).testBit _&&!((Nat.lor a b).testBit _)));rw [qw,qw];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
        exact y0 hs1 hs_out 0 _ hkz (fun hh=>Bool.noConfusion hh) hpk
    · exact Bool.noConfusion hf
 · simp only [Bool.cond_true] at hpk
   simp only [↓reduceIte] at h7 h6
   cases hr0:(if Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||mem1 (Nat.land a b) s then some hs
      else
        let uz0:=Nat.land ua ub
        j0 true (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua y1 b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR f h8 prefWI bsWI hs) with
   | none=>rw [hr0] at hpk;cases hpk
   | some hs1 =>
    rw [hr0] at hpk;dsimp only at hpk
    cases hr1:(if Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||mem1 (Nat.lor a b) s then some hs1
        else
          let uz1:=Nat.lor ua ub
          j0 true (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
           t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
           a ua y1 b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR f h8 prefWI bsWI hs1) with
    | none=>rw [hr1] at hpk;cases hpk
    | some hs2 =>
      rw [hr1] at hpk;dsimp only at hpk
      cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0||Nat.beq (Nat.xor a (Nat.land a b)) full||mem1 (Nat.xor a (Nat.land a b)) s then some hs2
          else
           let uz2:=Nat.sub ua (Nat.land ua ub)
           j0 true (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua y1 b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR f h8 prefWI bsWI hs2) with
      | none=>rw [hr2] at hpk;cases hpk
      | some hs3 =>
        rw [hr2] at hpk;dsimp only at hpk;have y2:o=0∨o=1∨o=2∨o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
        rcases y2 with rfl | rfl | rfl | rfl
        · have hns:=j2 hnot0 hnot1 h5
          change (Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||mem1 (Nat.land a b) s)=false at hns;simp only [hns,qM2,↓reduceIte] at hr0
          have h9:∀ i j (_hi:i<t.mts.length) (_hj:j<t.xts.length),
            (Nat.land ua ub).testBit (i*t.xts.length+j)=(nb 0 a b).testBit t.mts[i] ∧
            (Nat.land va vb).testBit (i*t.xts.length+j)=(nb 0 a b).testBit t.xts[j]:=fun i j hi hj=>by
           rw [qk,qk,x2 i j hi hj,x1 i j hi hj,h7 i j hi hj,h6 i j hi hj];change _=(Nat.land a b).testBit _∧_=(Nat.land a b).testBit _;rw [qk,qk];exact ⟨rfl,rfl⟩
          have hw:=v9 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) h9;exact y0 hs hs1 (Nat.land ua ub) _ (js hw) (fun _=>⟨Nat.land va vb,hw⟩) hr0
        · have hns:=j2 hnot0 hnot1 h5
          change (Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||mem1 (Nat.lor a b) s)=false at hns;simp only [hns,qM2,↓reduceIte] at hr1
          have h9:∀ i j (_hi:i<t.mts.length) (_hj:j<t.xts.length),
            (Nat.lor ua ub).testBit (i*t.xts.length+j)=(nb 1 a b).testBit t.mts[i] ∧
            (Nat.lor va vb).testBit (i*t.xts.length+j)=(nb 1 a b).testBit t.xts[j]:=fun i j hi hj=>by
           rw [qw,qw,x2 i j hi hj,x1 i j hi hj,h7 i j hi hj,h6 i j hi hj];change _=(Nat.lor a b).testBit _∧_=(Nat.lor a b).testBit _;rw [qw,qw];exact ⟨rfl,rfl⟩
          have hw:=v9 (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) h9;exact y0 hs1 hs2 (Nat.lor ua ub) _ (js hw) (fun _=>⟨Nat.lor va vb,hw⟩) hr1
        · have hns:=j2 hnot0 hnot1 h5
          change (Nat.beq (Nat.xor a (Nat.land a b)) 0||Nat.beq (Nat.xor a (Nat.land a b)) full||mem1 (Nat.xor a (Nat.land a b)) s)=false at hns;simp only [hns,qM2,↓reduceIte] at hr2
          have h9:∀ i j (_hi:i<t.mts.length) (_hj:j<t.xts.length),
            (Nat.sub ua (Nat.land ua ub)).testBit (i*t.xts.length+j)=(nb 2 a b).testBit t.mts[i] ∧
            (Nat.sub va (Nat.land va vb)).testBit (i*t.xts.length+j)=(nb 2 a b).testBit t.xts[j]:=fun i j hi hj=>by
           rw [jX,jX,x2 i j hi hj,x1 i j hi hj,h7 i j hi hj,h6 i j hi hj];change _=(Nat.xor a (Nat.land a b)).testBit _∧_=(Nat.xor a (Nat.land a b)).testBit _;rw [qQ,qk,qQ,qk];exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
          have hw:=v9 (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@vl ua ub _ ha.1) (@vl va vb _ ha.2.1) h9;exact y0 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (js hw) (fun _=>⟨Nat.sub va (Nat.land va vb),hw⟩) hr2
        · have hns:=j2 hnot0 hnot1 h5
          change (Nat.beq (Nat.xor b (Nat.land a b)) 0||Nat.beq (Nat.xor b (Nat.land a b)) full||mem1 (Nat.xor b (Nat.land a b)) s)=false at hns;simp only [hns,qM2,↓reduceIte] at hpk
          have h9:∀ i j (_hi:i<t.mts.length) (_hj:j<t.xts.length),
            (Nat.sub ub (Nat.land ub ua)).testBit (i*t.xts.length+j)=(nb 3 a b).testBit t.mts[i] ∧
            (Nat.sub vb (Nat.land vb va)).testBit (i*t.xts.length+j)=(nb 3 a b).testBit t.xts[j]:=fun i j hi hj=>by
           rw [jX,jX,x1 i j hi hj,x2 i j hi hj,h6 i j hi hj,h7 i j hi hj];change _=(Nat.xor b (Nat.land a b)).testBit _∧_=(Nat.xor b (Nat.land a b)).testBit _;rw [qQ,qk,qQ,qk];exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
          have hw:=v9 (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@vl ub ua _ hb.1) (@vl vb va _ hb.2.1) h9;exact y0 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (js hw) (fun _=>⟨Nat.sub vb (Nat.land vb va),hw⟩) hpk
theorem q0m {u:Bool} {h7 k h6 n0 n1 nl:Nat} {cuts:List (List jf)} {kwms:List (List jB)}
  {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat}
  {a ua va h9:Nat} :
  ∀ (ws:List (Nat×Nat×Nat×Nat)) (wsWs f:List Nat) (prefWI:List (Nat×Nat×Nat×Nat))
  (prefO prefD:Nat) (hs hs_out:List Nat),
  wsWs=ws.map Prod.fst → f=prefWI.map Prod.fst →
  (∀ x∈ws,qX u P Q x) → qI u P Q prefO prefD prefWI →
  q07 u h7 k h6 n0 n1 nl cuts kwms perms nx s a ua va h9 f prefWI ws wsWs (j5 ws) prefO prefD hs=some hs_out →
  ∀ w∈ws,∃ (pW bW:List Nat) (pWI bWI:List (Nat×Nat×Nat×Nat)) (oR dR:Nat) (hs' hs_r:List Nat),
   (w.1 :: (pW++bW)).Perm (f++ws.map Prod.fst) ∧
   pW=pWI.map Prod.fst∧bW=bWI.map Prod.fst ∧
   qI u P Q oR dR (pWI++bWI) ∧
   jY u h7 k h6 n0 n1 nl cuts kwms perms nx s a ua va h9 w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs'=some hs_r:=by
 intro ws
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ _ w hw;cases hw
 | cons hd tl ih =>
  intro wsWs f prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw;cases wsWs with
  | nil=>cases hwsWs
  | cons b0 tlWs =>
   have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2;have hhd:qX u P Q hd:=hws hd (List.mem_cons_self ..);have htl:∀ x∈tl,qX u P Q x:=fun x hx=>hws x (qM1 _ hx);have x1:=kZ u P Q tl htl;unfold q07 at hgo;cases hst:j5 tl with
   | nil=>exact False.elim (vu tl hst)
   | cons sf sfs =>
    have hsuf_eq:j5 (hd :: tl)=(Nat.lor hd.2.2.2 sf.1,Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs:=by
     unfold j5;rw [hst]
    rw [hsuf_eq] at hgo;dsimp only at hgo;have h8:qI u P Q sf.1 sf.2 tl:=by simp only [hst,List.headD_cons] at x1;exact x1
    have hexR:=vm hexP h8
    cases h5:jY u h7 k h6 n0 n1 nl cuts kwms perms nx s a ua va h9 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
       (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) f tlWs prefWI tl hs with
    | none=>rw [h5] at hgo;cases hgo
    | some hs1 =>
     rw [h5] at hgo;dsimp only at hgo;rcases List.mem_cons.mp hw with rfl | hw
     · refine ⟨f,tlWs,prefWI,tl,Nat.lor prefO sf.1,Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1),hs,hs1,?_,hpWs,htlWs,hexR,h5⟩
       rw [htlWs,List.map_cons];exact List.perm_middle.symm
     · have hexP':=ql hhd hexP
       have hgo'':q07 u h7 k h6 n0 n1 nl cuts kwms perms nx s a ua va h9 (hd.1 :: f) (hd :: prefWI) tl tlWs (j5 tl)
         (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1=some hs_out:=by
        rw [hst];exact hgo
       obtain ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp', hp1,hb1,hex', hpk'⟩:=
        ih tlWs (hd.1 :: f) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons,hpWs]) htl hexP' hgo'' w hw
       refine ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp'.trans ?_,hp1,hb1,hex', hpk'⟩;rw [List.map_cons];exact List.perm_middle.symm
theorem q1t {u:Bool} {h6 k h5 n0 n1 nl:Nat} {cuts:List (List jf)} {kwms:List (List jB)}
  {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat} :
  ∀ (ws:List (Nat×Nat×Nat×Nat)) (wsWs f:List Nat) (prefWI:List (Nat×Nat×Nat×Nat))
  (prefO prefD:Nat) (hs hs_out:List Nat),
  wsWs=ws.map Prod.fst → f=prefWI.map Prod.fst →
  (∀ x∈ws,qX u P Q x) → qI u P Q prefO prefD prefWI →
  q10 u h6 k h5 n0 n1 nl cuts kwms perms nx s f prefWI ws wsWs (j5 ws) prefO prefD hs=some hs_out →
  ∀ x∈ws,∀ y∈ws,x.1≠y.1 →
   (∃ (pW bW:List Nat) (pWI bWI:List (Nat×Nat×Nat×Nat)) (oR dR:Nat) (hs' hs_r:List Nat),
    (x.1 :: y.1 :: (pW++bW)).Perm (f++ws.map Prod.fst) ∧
    pW=pWI.map Prod.fst∧bW=bWI.map Prod.fst ∧
    qI u P Q oR dR (pWI++bWI) ∧
    jY u h6 k h5 n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs'=some hs_r) ∨
   (∃ (pW bW:List Nat) (pWI bWI:List (Nat×Nat×Nat×Nat)) (oR dR:Nat) (hs' hs_r:List Nat),
    (y.1 :: x.1 :: (pW++bW)).Perm (f++ws.map Prod.fst) ∧
    pW=pWI.map Prod.fst∧bW=bWI.map Prod.fst ∧
    qI u P Q oR dR (pWI++bWI) ∧
    jY u h6 k h5 n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs'=some hs_r):=by
 intro ws
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ _ x hx;cases hx
 | cons hd tl ih =>
  intro wsWs f prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy;cases wsWs with
  | nil=>cases hwsWs
  | cons a0 tlWs =>
   have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2;have hhd:qX u P Q hd:=hws hd (List.mem_cons_self ..);have htl:∀ z∈tl,qX u P Q z:=fun z hz=>hws z (qM1 _ hz);unfold q10 at hgo;cases hst:j5 tl with
   | nil=>exact False.elim (vu tl hst)
   | cons sf sfs =>
    have hsuf_eq:j5 (hd :: tl)=(Nat.lor hd.2.2.2 sf.1,Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs:=by
     unfold j5;rw [hst]
    rw [hsuf_eq] at hgo;dsimp only at hgo;cases hbk0:q07 u h6 k h5 n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 f prefWI tl tlWs (sf :: sfs) prefO prefD hs with
    | none=>rw [hbk0] at hgo;cases hgo
    | some hs1 =>
     rw [hbk0] at hgo;dsimp only at hgo
     have hbk:q07 u h6 k h5 n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 f prefWI tl tlWs (j5 tl) prefO prefD hs=some hs1:=by
       rw [hst];exact hbk0
     rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
     · exact absurd rfl hxy
     · obtain ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp', hp1,hb1,hex', hpk'⟩:=q0m tl tlWs f prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
       refine Or.inl ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,(List.Perm.cons x.1 hp').trans ?_,hp1,hb1,hex', hpk'⟩;rw [List.map_cons];exact List.perm_middle.symm
     · obtain ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp', hp1,hb1,hex', hpk'⟩:=q0m tl tlWs f prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
       refine Or.inr ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,(List.Perm.cons y.1 hp').trans ?_,hp1,hb1,hex', hpk'⟩;rw [List.map_cons];exact List.perm_middle.symm
     · have hexP':=ql hhd hexP
       have hgo':q10 u h6 k h5 n0 n1 nl cuts kwms perms nx s (hd.1 :: f) (hd :: prefWI) tl tlWs (j5 tl)
          (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1=some hs_out:=by rw [hst];exact hgo
       have h7:=ih tlWs (hd.1 :: f) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons,hpWs]) htl hexP' hgo' x hx' y hy' hxy
       have hm:((hd.1 :: f)++tl.map Prod.fst).Perm (f++(hd :: tl).map Prod.fst):=by
         rw [List.map_cons];exact List.perm_middle.symm
       rcases h7 with ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp', hp1,hb1,hex', hpk'⟩ | ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp', hp1,hb1,hex', hpk'⟩
       · exact Or.inl ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp'.trans hm,hp1,hb1,hex', hpk'⟩
       · exact Or.inr ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hp'.trans hm,hp1,hb1,hex', hpk'⟩
theorem q22 {u R T E t k next s hs hs_out} (hB:baseOK T R E=true) (ht:TabsP u R T t)
   (hn:∀ sx∈next,qg u (W T) k (sx.map W).toFinset)
   (h:q1s u T k t.cuts.length (t.cuts.length+t.kws.length) next.length
     (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
     (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
     (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs=some hs_out) :
   qg u (W T) (k+1) (s.map W).toFinset:=by
 have b:=jr hB;unfold q1s at h;dsimp only at h;cases hpre:asc s&&!(mem1 T s)
 · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
 · simp only [hpre,Bool.not_true,qM2,↓reduceIte] at h
   simp only [qM8,qMg] at hpre;obtain ⟨ha,hT⟩:=hpre;obtain ⟨nd,ndW⟩:=kX ha;have lt:=(q01 ha).2
   have hTm:W T∉s.map W:=by
     intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
     have:=q0g (lt x hx) b.1 e;subst this
     have:mem1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
     rw [hT] at this;exact Bool.noConfusion this
   let winfo:=s.map (q27 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
     (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
     (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have hfst:winfo.map Prod.fst=s:=by
     rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
   have f:∀ x∈winfo,qX u t.mts t.xts x:=by
     intro x hx;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx;exact q0k u t.mts t.xts (lt w hw)
   apply q0u ndW hTm;intro a' ha' b' hb' d hd ka kb hab fresh hprop y2;obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha';obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb';have hac:a≠c:=fun h=>hab (by rw [h])
   have y4:∃ xa∈winfo,xa.1=a:=by
     rw [← hfst] at ham;obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham;exact ⟨xa,hxa,e⟩
   have y3:∃ xc∈winfo,xc.1=c:=by
     rw [← hfst] at hcm;obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm;exact ⟨xc,hxc,e⟩
   obtain ⟨xa,hxa,h9⟩:=y4;obtain ⟨xc,hxc,h8⟩:=y3;have y1:xa.1≠xc.1:=by rw [h9,h8];exact hac
   have x2:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1=2^(t.mts.length*t.xts.length) - 1:=rfl
   have hgo':q10 u (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s [] [] winfo s (j5 winfo) 0 0 hs=some hs_out:=by rw [← x2];exact h
   have y0:=q1t winfo s [] [] 0 0 hs hs_out hfst.symm rfl f (zb u t.mts t.xts) hgo' xa hxa xc hxc y1
   have h5:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
      qX u t.mts t.xts (p1,u1,v1,k1) → qX u t.mts t.xts (p2,u2,v2,k2) →
      (p1 :: p2 :: (pW++bW)).Perm s →
      pW=pWI.map Prod.fst → bW=bWI.map Prod.fst →
      qI u t.mts t.xts oR dR (pWI++bWI) →
      jY u (2^(t.mts.length*t.xts.length) - 1) k (s.length - 2)
       t.cuts.length (t.cuts.length+t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
       s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs'=some hs_r →
      qS u o → W (nb o p1 p2)=bin d (W a) (W c) →
      ((pW++bW).length+(bl ja+bl jb)≤k) →
      qg u (W T) k (qt (pW++bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
     intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm h6 h7 hexR hpk ho4 hW hfit;exact xI ht hn ndW lt ho4 hperm hfit hp1 hp2 h6 h7 hexR (hW▸fresh) (hW▸hprop.1) (hW▸hprop.2) hpk
   rw [Nat.add_sub_cancel];rcases y0 with ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hperm,h6,h7,hexR,hpk⟩ | ⟨pW,bW,pWI,bWI,oR,dR,hs', hs_r,hperm,h6,h7,hexR,hpk⟩
   · rw [hfst,List.nil_append,h9,h8] at hperm
     rw [h9,h8] at hpk
     have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW++bW).map W):=by
      have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1;have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
     have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW++bW).length:=by rw [rp.length_eq,List.length_map]
     have x1:(pW++bW).length+(bl ka+bl kb)≤k:=by
      have h:=y2;unfold jj at h;cases ka <;> cases kb <;> simp only [qb,qM2,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
     have r:=h5 (h9▸f xa hxa) (h8▸f xc hxc) hperm h6 h7 hexR hpk hd (jw d a c) x1
     have e:(jj (s.map W) (W a) (W c) d ka kb).toFinset=(qt (pW++bW) a c (nb d a c) ka kb).toFinset:=by
      unfold jj qt;rw [jw];ext v;cases ka <;> cases kb <;> simp only [qb,qM2,ite_true,ite_false,List.toFinset_cons,qM5,qMi,rp.mem_iff]
     rw [e];exact r
   · rw [hfst,List.nil_append,h9,h8] at hperm
     rw [h9,h8] at hpk
     have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW++bW).map W):=by
      have e:=((List.Perm.swap _ _ _).trans hperm).map W;have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1;have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
     have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW++bW).length:=by rw [rp.length_eq,List.length_map]
     have x1:(pW++bW).length+(bl kb+bl ka)≤k:=by
      have h:=y2;unfold jj at h;cases ka <;> cases kb <;> simp only [qb,qM2,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
     have hfl:=q0q hd;have r:=h5 (h8▸f xc hxc) (h9▸f xa hxa) hperm h6 h7 hexR hpk hfl.1 (by rw [jw];exact (xw hd _ _).symm) x1
     have e:(jj (s.map W) (W a) (W c) d ka kb).toFinset=(qt (pW++bW) c a (nb (zT d) c a) kb ka).toFinset:=by
      unfold jj qt;rw [jw,xw hd];ext v;cases ka <;> cases kb <;> simp only [qb,qM2,ite_true,ite_false,List.toFinset_cons,qM5,qMi,rp.mem_iff,or_left_comm]
     rw [e];exact r
theorem zN {u R T E t k next} (hB:baseOK T R E=true) (ht:TabsP u R T t)
  (hn:∀ sx∈next,qg u (W T) k (sx.map W).toFinset) :
  ∀ (Ws:List (List Nat)) (hs:List Nat),
  levelLoop u T k t.cuts.length (t.cuts.length+t.kws.length) next.length
   (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
   (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
   (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs=true →
  vI u T (k+1) Ws
 | [],_,_,_,h=>by cases h
 | s :: ss,hs,hl,st,hst=>by
  unfold levelLoop at hl
  cases h1:q1s u T k t.cuts.length (t.cuts.length+t.kws.length) next.length
     (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
     (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
     (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
  | none=>rw [h1] at hl;cases hl
  | some hs' =>
   rw [h1] at hl;dsimp only at hl
   rcases List.mem_cons.mp hst with rfl | hst
   · exact q22 hB ht hn h1
   · exact zN hB ht hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) : Bool:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
 Nat.beq M t.mts.length&&Nat.beq N t.xts.length &&
 Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
 Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
 Nat.beq repM (mkRep t.xts.length t.mts.length) &&
 Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
 (PM==t.mts.map (Nat.pow 2))&&(QM==t.xts.map (Nat.pow 2))
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat×Nat×Nat)) (t:Tabs)
  (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:List (List jf)) (kwms:List (List jB)) : Prop:=
 baseOK T R E=true∧TabsP u R T t ∧
 n0=t.cuts.length∧n1=t.cuts.length+t.kws.length ∧
 M=t.mts.length∧N=t.xts.length ∧
 pow2N=Nat.pow 2 t.xts.length ∧
 blkM=Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
 repM=mkRep t.xts.length t.mts.length ∧
 allM=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
 PM=t.mts.map (Nat.pow 2)∧QM=t.xts.map (Nat.pow 2) ∧
 cuts=toC16 t.cuts∧kwms=toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB:baseOK T R E=true) (ht:TabsP u R T t)
  (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM=true) :
  DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)):=by
 simp only [cfgChk,qM8,beq_iff_eq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
 exact ⟨hB,ht,qM3 h0,qM3 h1,
  qM3 hM,qM3 hN,qM3 hpow,
  qM3 hblk,qM3 hrep,qM3 hall,
  hPM,hQM,rfl,rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
  (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
  (hI:vI u T k next) (hnl:nl=next.length) (hnx:nx=toC16 next)
  (h:levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
  vI u T (k+1) Wpart:=by
 obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC;subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx;exact zN hB ht hI Wpart hs h
def ky (cs:List (List Nat)) (i:Nat) : Nat:=
 match vB cs i with | some v=>v | none=>0
def q0n (v:Nat) : Nat → List Nat → List Nat
 | 0,acc=>acc
 | n+1,acc=>q0n v n (v :: acc)
def fOf (T:Nat) (x:Fin 6 → Bool) : Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat) : Nat:=if T.testBit 0 then T^^^full else T
def theInputs:List qn:=qZ [0,1,2,3,4,5]
def vW (r:qN) (i:Fin 6) : Bool:=bit r (theInputs.getD i.val zero)
theorem q1u:List.ofFn (fun i:Fin 6=>theInputs.getD i.val zero)=theInputs:=rfl
theorem q1v (r:qN) : List.ofFn (vW r)=theInputs.map (bit r):=by rw [← q1u,List.map_ofFn];rfl
theorem q23:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=by
 intro p;unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 change (if p.val.testBit 0=true then 2^0 else 0)+(if p.val.testBit 1=true then 2^1 else 0) +
  (if p.val.testBit 2=true then 2^2 else 0)+(if p.val.testBit 3=true then 2^3 else 0) +
  (if p.val.testBit 4=true then 2^4 else 0)+(if p.val.testBit 5=true then 2^5 else 0)=p.val
 have hp:=p.isLt
 have hb:∀ (k:Nat),(if p.val.testBit k=true then 2^k else 0)=(p.val / 2^k % 2)*2^k:=by
  intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod];rcases Nat.mod_two_eq_zero_or_one (p.val / 2^k) with h | h <;> rw [h] <;> simp
 simp only [hb];omega
theorem q11 (r:qN) (i:Fin 6) : vW r i=r.val.testBit i.val:=by
 match i with
 | ⟨0,_⟩=>exact (qc r (xN 0)).trans (vQ 0 r)
 | ⟨1,_⟩=>exact (qc r (xN 1)).trans (vQ 1 r)
 | ⟨2,_⟩=>exact (qc r (xN 2)).trans (vQ 2 r)
 | ⟨3,_⟩=>exact (qc r (xN 3)).trans (vQ 3 r)
 | ⟨4,_⟩=>exact (qc r (xN 4)).trans (vQ 4 r)
 | ⟨5,_⟩=>exact (qc r (xN 5)).trans (vQ 5 r)
theorem q12 (r:qN) : PEqualNP.MetaComplexity.tableIndex (vW r)=r.val:=by
 have he:vW r=fun i:Fin 6=>r.val.testBit i.val:=funext (q11 r);rw [he];exact q23 r
theorem xJ (T:Nat) : ∀ r:qN,bit r (W T)=fOf T (vW r):=by
 intro r;rw [qc];simp only [fOf,q12]
theorem q0o (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:qN) :
  bit r ((jJ C.gates theInputs).getD i zero)=(C.wires (List.ofFn (vW r))).getD i false:=by
 rw [← q19,x8 _ _ _ (fun g hg=>(h g hg).1),q1v];rfl
theorem q1e {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw^^^full else T_raw) [0,1,2,3,4,5] E=true)
  (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
  (mono:u=false → ∀ g∈C.gates,isNot g=false)
  (h0:T_raw.testBit 0=false∨u=true)
  (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x)=fOf T_raw x) :
  ∃ k,k≤C.gates.countP (fun g=>!isNot g)∧Live u (W (if T_raw.testBit 0 then T_raw^^^full else T_raw)) k theInputs.toFinset:=by
 let Tp:=if T_raw.testBit 0 then T_raw^^^full else T_raw
 have b:=jr hB
 have goalEq:(jJ C.gates theInputs).getD C.output zero=W T_raw:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:qN:=⟨j,hj⟩;exact (q0o C legal C.output r).trans ((computes (vW r)).trans (xJ T_raw r).symm)
 have f:vP u (W T_raw)=W Tp:=by
  cases hb0:T_raw.testBit 0
  · have ht:Tp=T_raw:=by simp only [Tp,hb0,qM2,ite_false]
    have hbw:bit 0 (W T_raw)=false:=(qc 0 T_raw).trans hb0;rw [ht,xS hbw]
  · have hu:u=true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
    subst hu;have ht:Tp=T_raw^^^full:=by simp only [Tp,hb0,ite_true]
    have hbw:bit 0 (W T_raw)=true:=(qc 0 T_raw).trans hb0;rw [ht];unfold vP;simp only [hbw,Bool.true_and,ite_true];apply qh;intro r;rw [qo,qc,qc];have hfr:full.testBit r.val=true:=by have:=r.isLt;revert r;decide +kernel
    rw [qMc,hfr];cases T_raw.testBit r.val <;> rfl
 have out:=zB (u:=u) (jJ C.gates theInputs) C.output;unfold zf at out;rw [goalEq,f] at out;obtain ⟨k,S,hk,run,sub⟩:=q1n (u:=u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2));unfold theInputs at sub;rw [q0f b.2.2.2.1] at sub
 have eq:S=theInputs.toFinset:=by
  ext a;constructor
  · exact fun h=>List.mem_toFinset.mpr (sub a h)
  · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact zF run theInputs a sub r s hd iso
 exact ⟨k,hk,eq▸run⟩
theorem q1f {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E=true) (h6:LowN u [0,1,2,3,4,5] T L) :
  ∀ k,k<L → ¬Live u (W T) k theInputs.toFinset:=by
 intro k small run;have nd:theInputs.Nodup:=(jr hB).2.2.1;have f:=xA run theInputs nd rfl;obtain ⟨q,bank,h5,hit,_⟩:=k7 (ji (jr hB).2.2.2.2.2) f (theInputs.map q5) Reach.start (fun _ h=>Or.inl h);have bound:=h6 q bank h5 hit;omega
private lemma xl (gs:List Gate) :
  gs.countP isNot+gs.countP (fun q=>!isNot q)=gs.length:=by
 induction gs with
 | nil=>exact rfl
 | cons g gs ih =>
  rw [List.countP_cons,List.countP_cons];cases isNot g <;> simp only [qM2,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3:Nat) : Bool:=
 Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64 &&
 Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2 &&
 T.testBit p0&&!(T.testBit p1)&&T.testBit p2&&!(T.testBit p3)
def onMap (m:Nat → Nat) (i:Nat) (f:Nat → Bool) : Bool:=
 (List.range 64).all (fun r=>(xN i).testBit (m r % 64)==f r)
def zZ (u:Bool) (m:Nat → Nat) (R':List Nat) (i:Nat) : Bool:=
 onMap m i (fun _=>false)||onMap m i (fun _=>true) ||
 R'.any (fun j=>onMap m i (fun r=>(xN j).testBit r) ||
  (u&&onMap m i (fun r=>!((xN j).testBit r))))
def kg (u:Bool) (m:Nat → Nat) (R:List Nat) (T:Nat) (R':List Nat)
  (G d:Nat) (vs:List Nat) (flip:Bool) : Bool:=
 (!flip||u)&&vs.all (fun v=>R.contains v)&&R.all (zZ u m R') &&
 (List.range 64).all (fun r=>d.testBit (m r % 64)&&((T.testBit (m r % 64)^^flip)==G.testBit r))
def zc (m:Nat → Nat) (r:qN) : qN:=⟨m r.val % 64,Nat.mod_lt _ (by decide)⟩
theorem zO {m i g} (h:onMap m i g=true) :
  q4 (zc m) (q5 (W (xN i)))=fun r=>g r.val:=by
 funext r
 have e:=List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt);change bit (zc m r) (W (xN i))=g r.val;rw [qc];exact beq_iff_eq.mp e
theorem q1g {m i u R'} (h:zZ u m R' i=true) :
   q6 u ((qZ R').map q5) (q4 (zc m) (q5 (W (xN i)))):=by
 simp only [zZ,qMf,List.any_eq_true,qM8] at h;rcases h with (h | h) | ⟨j,hj,f⟩
 · exact Or.inr (Or.inl ⟨false,zO h⟩)
 · exact Or.inr (Or.inl ⟨true,zO h⟩)
 · have hav:q6 u ((qZ R').map q5) (q5 (W (xN j))):=
     Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
   rcases f with pos | ⟨hu,qa⟩
   · have e:(fun r:qN=>(xN j).testBit r.val)=q5 (W (xN j)):=by
      funext r;exact (qc r _).symm
     rw [zO pos,e];exact hav
   · have e:(fun r:qN=>!((xN j).testBit r.val))=zC (q5 (W (xN j))):=by
      funext r;exact congrArg Bool.not (qc r _).symm
     rw [zO qa,e];exact j6 hu hav
theorem q09 {u R T R' E' G d L vs flip} (m:Nat → Nat)
   (hB':baseOK G R' E'=true) (hL:LowN u R' G L)
   (h:kg u m R T R' G d vs flip=true) : SliceProp u R T (d,L,vs,flip):=by
 have b':=jr hB'
 simp only [kg,qM8,List.all_eq_true,List.mem_range,qMf,
   beq_iff_eq,qMg,List.contains_eq_mem,decide_eq_true_eq] at h
 obtain ⟨⟨⟨hfu,hvs⟩,h5⟩,hr⟩:=h
 let f:=zc m
 have fe (r:qN) (a:Nat) : bit (f r) (W a)=a.testBit (m r.val % 64):=qc _ _;have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
 have hav:∀ a∈qZ R,q6 u ((qZ R').map q5) (q4 f (q5 a)):=by
   intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha;exact q1g (h5 i hi)
 refine ⟨⟨f,qZ R',hdom,hav,?_,?_⟩,hvs⟩
 · cases flip
   · have obs:q4 f (q5 (W T))=q5 (W G):=by
      funext r;change bit (f r) (W T)=bit r (W G);rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
     rw [obs];exact ji b'.2.2.2.2.2
   · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
     have obs:q4 f (q5 (W T))=zC (q5 (W G)):=by
      funext r;change bit (f r) (W T)=!(bit r (W G));rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq;rw [← hq,Bool.not_not]
     rw [obs];exact fun hc=>ji b'.2.2.2.2.2 (by rw [← inv_inv' (q5 (W G))];exact jq hc)
 · cases flip
   · have obs:q4 f (q5 (W T))=q5 (W G):=by
      funext r;change bit (f r) (W T)=bit r (W G);rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
     rw [obs];exact hL
   · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
     have obs:q4 f (q5 (W T))=zC (q5 (W G)):=by
      funext r;change bit (f r) (W T)=!(bit r (W G));rw [fe,qc]
      have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq;rw [← hq,Bool.not_not]
     intro p bank hrp ha;rw [obs] at ha;have ha':=j6 hu ha;rw [inv_inv'] at ha';exact hL p bank hrp ha'
def tieRow (vs:List Nat) (d j:Nat) (zC:Bool) (r:Nat) : Nat:=
 let w:=rowOf vs 0 r
 Nat.lor w (if w.testBit j^^zC then 2^d else 0)
namespace Packed
abbrev jt:=Nat×Nat×List Nat
def kA (s:jt) : jt:=
 if 28≤s.2.1 then s else
  match s.2.2 with
  | []=>s
  | w :: ws=>(s.1+(w<<<s.2.1),s.2.1+504,ws)
def vn (s:jt) (n:Nat) : jt:=(s.1>>>n,s.2.1-n,s.2.2)
def vD (code:Nat → Nat×Nat) : Nat → Nat → jt → List Nat → List Nat
 | 0,_,_,acc=>acc.reverse
 | n+1,fresh,h5,acc =>
  let s:=kA h5
  let a:=code s.1
  let f:=s.1>>>a.2
  if a.1=8192 then vD code n fresh (vn s (a.2+13)) ((f&&&8191)::acc)
  else if a.1=8193 then vD code n (fresh+1) (vn s a.2) (fresh::acc)
  else if a.1=8194 then vD code n fresh (vn s (a.2+4)) (q0n (acc.headD 0) ((f&&&15)+4) acc)
  else vD code n fresh (vn s a.2) (a.1::acc)
def hints (code:Nat → Nat×Nat) (ops fresh:Nat) (data:List Nat) : List Nat:=
 vD code ops fresh (0,0,data) []
def x0 (words:List (List Nat)) (width:Nat) : Nat → jt → List Nat → List Nat×jt
 | 0,st,acc=>(acc.reverse,st)
 | n+1,st,acc =>
  let s:=kA st
  let f:=ky words (s.1&&&((1<<<width)-1))
  x0 words width n (vn s width) (f::acc)
def k0:List Nat → Nat → List Nat
 | [],_=>[]
 | a :: as,mask=>if mask % 2=1 then a :: k0 as (mask>>>1) else k0 as (mask>>>1)
def kB (v:Nat) : List Nat → List Nat
 | []=>[v]
 | w :: ws=>if Nat.ble v w then v :: w :: ws else w :: kB v ws
def kC:List Nat → List Nat → List Nat
 | [],tail=>tail
 | v :: vs,tail=>kB v (kC vs tail)
def kD (roots:List Nat) (words:List (List Nat)) (width nw:Nat) : Nat → jt → List (List Nat)
 | 0,_=>[]
 | n+1,st =>
  let s:=kA st
  let f:=k0 roots s.1
  let p:=x0 words width ((s.1>>>nw)&&&15) (vn s (nw+4)) []
  kC f p.1 :: kD roots words width nw n p.2
def states (roots:List Nat) (words:List (List Nat)) (width n:Nat) (data:List Nat) : List (List Nat):=
 kD roots words width roots.length n (0,0,data)
def x3 (palette:List (List Nat)) (width:Nat) : Nat → jt → List Nat
 | 0,_=>[]
 | n+1,st =>
  let s:=kA st
  let m:=(1<<<width)-1
  let p:=ky palette (s.1&&&m)
  let q:=ky palette ((s.1>>>width)&&&m)
  let t:=kA (vn s (2*width))
  let r:=ky palette (t.1&&&m)
  let v:=ky palette ((t.1>>>width)&&&m)
  (p+(q<<<16)+(r<<<32)+(v<<<48)) :: x3 palette width n (vn t (2*width))
def words (palette:List (List Nat)) (w n:Nat) (data:List Nat) : List Nat:=
 x3 palette w n (0,0,data)
end Packed
private theorem q1y {α : Type} (x y : α) : (bif true then x else y)=x:=rfl
private theorem q28 {α : Type} (x y : α) : (bif false then x else y)=y:=rfl
private theorem q1h {α : Type} (c:Bool) (x : α) : (bif c then x else x)=x:=by cases c <;> rfl
private theorem xK {α : Type} {c:Bool} {x y z:Option α} (h:(bif c then x else y)=z) :
   (c=true∧x=z)∨(c=false∧y=z):=by
 cases c
 · exact Or.inr ⟨rfl,h⟩
 · exact Or.inl ⟨rfl,h⟩
inductive Live2N (target:qn) : Nat → Nat → Finset qn → Prop where
 | stop (hp:q7 target) : Live2N target 0 0 {target}
 | binary {b r:Nat} {U:Finset qn} {a c:qn} {d:Nat}
  (hd:d<2) (ha:q7 a) (hc:q7 c) (hac:a≠c)
  (hfresh:bin d a c∉insert a (insert c U))
  (tail:Live2N target b r (insert (bin d a c) U)) :
  Live2N target (b+1) r (insert a (insert c U))
 | unot {b r:Nat} {U:Finset qn} {a:qn}
  (ha:q7 a) (hfresh:qa a∉insert a U)
  (tail:Live2N target b r (insert (qa a) U)) :
  Live2N target b (r+1) (insert a U)
theorem jV {f b r S} (h:Live2N f b r S) : ∀ a∈S,q7 a:=by
 induction h with
 | stop hp=>exact fun _ ha=>(Finset.mem_singleton.mp ha).symm▸hp
 | binary _ ha hc _ _ _ ih =>
  simp only [Finset.forall_mem_insert];exact ⟨ha,hc,fun x hx=>ih x (qM0 hx)⟩
 | unot ha _ _ ih =>
  simp only [Finset.forall_mem_insert];exact ⟨ha,fun x hx=>ih x (qM0 hx)⟩
theorem jG {f b r S} (h:Live2N f b r S) : S.card≤b+1:=by
 induction h with
 | stop=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
 | @binary _ _ U a c d _ _ _ _ hf _ ih =>
  have hu:bin d a c∉U:=fun hm=>hf (qM0 (qM0 hm));rw [Finset.card_insert_of_notMem hu] at ih
  have:=Finset.card_insert_le (a:=a) (s:=insert c U)
  have:=Finset.card_insert_le (a:=c) (s:=U);omega
 | @unot _ _ U a _ hf _ ih =>
  have hu:qa a∉U:=fun hm=>hf (qM0 hm);rw [Finset.card_insert_of_notMem hu] at ih
  have:=Finset.card_insert_le (a:=a) (s:=U);omega
theorem vh {f b r S} (h:Live2N f b r S) {p q:qN}
  (heq:∀ a∈S,bit p a=bit q a) : bit p f=bit q f:=by
 induction h with
 | stop=>exact heq f (Finset.mem_singleton_self _)
 | @binary _ _ U a c d _ _ _ _ _ _ ih =>
  refine ih fun x hx=>?_;rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [qE,qE,heq a (qM4 ..),heq c (qM0 (qM4 ..))]
  · exact heq x (qM0 (qM0 hx))
 | @unot _ _ U a _ _ _ ih =>
  refine ih fun x hx=>?_;rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [qo,qo,heq a (qM4 ..)]
  · exact heq x (qM0 hx)
private lemma zP {d:Nat} (hd:d<2) {a c:qn} {p q:qN}
   (ha:bit p a=true → bit q a=true) (hc:bit p c=true → bit q c=true) :
   bit p (bin d a c)=true → bit q (bin d a c)=true:=by
 rw [qE,qE];rcases (show d=0∨d=1 by omega) with rfl | rfl
 · simp only [↓reduceIte,qM8];exact fun h=>⟨ha h.1,hc h.2⟩
 · simp only [Nat.reduceEqDiff,↓reduceIte,qMf];exact fun h=>h.imp ha hc
theorem jn {f b S} (h:Live2N f b 0 S) {p q:qN}
  (hle:∀ a∈S,bit p a=true → bit q a=true) : bit p f=true → bit q f=true:=by
 generalize hr:(0:Nat)=r at h
 induction h with
 | stop=>exact hle f (Finset.mem_singleton_self _)
 | @binary _ _ _ a c d hd _ _ _ _ _ ih =>
  refine ih (fun x hx=>?_) hr;rcases Finset.mem_insert.mp hx with rfl | hx
  · exact zP hd (hle a (qM4 ..)) (hle c (qM0 (qM4 ..)))
  · exact hle x (qM0 (qM0 hx))
 | unot=>omega
theorem v4 {f b r S} (h:Live2N f b r S) (hr:r≤1)
  {p0 q1 p2 q3:qN}
  (ht0:bit p0 f=true) (ht1:bit q1 f=false)
  (ht2:bit p2 f=true) (ht3:bit q3 f=false)
  (hc:∀ a∈S,(bit p0 a=true → bit q1 a=true)∧(bit q1 a=true → bit p2 a=true)∧(bit p2 a=true → bit q3 a=true)) :
  False:=by
 induction h with
 | stop=>exact Bool.noConfusion (ht1▸(hc f (Finset.mem_singleton_self _)).1 ht0)
 | @binary _ _ _ a c d hd _ _ _ _ _ ih =>
  refine ih hr fun x hx=>?_;rcases Finset.mem_insert.mp hx with rfl | hx
  · have ha:=hc a (qM4 ..);have hcc:=hc c (qM0 (qM4 ..))
    exact ⟨zP hd ha.1 hcc.1,zP hd ha.2.1 hcc.2.1,zP hd ha.2.2 hcc.2.2⟩
  · exact hc x (qM0 (qM0 hx))
 | @unot _ r _ a _ _ tail _ =>
  obtain rfl:r=0:=by omega
  have ha:=hc a (qM4 ..)
  have hdisj:(bit p0 (qa a)=true → bit q1 (qa a)=true)∨(bit p2 (qa a)=true → bit q3 (qa a)=true):=by
    rw [qo,qo,qo,qo];cases h0:bit p0 a <;> cases h1:bit q1 a <;> cases h2:bit p2 a <;> cases h3:bit q3 a <;> simp_all
  rcases hdisj with h01 | h23
  · exact Bool.noConfusion (ht1▸jn tail (fun x hx=>(Finset.mem_insert.mp hx).elim (·▸h01) fun h=>(hc x (qM0 h)).1) ht0)
  · exact Bool.noConfusion (ht3▸jn tail (fun x hx=>(Finset.mem_insert.mp hx).elim (·▸h23) fun h=>(hc x (qM0 h)).2.2) ht2)
private lemma xL (d:Nat) (hd:d<2) (s a1 c1 a2 c2:Bool)
  (h1:(if d=0 then a1&&c1 else if d=1 then a1||c1 else if d=2 then a1&&!c1 else !a1&&c1)=s)
  (h2:(if d=0 then a2&&c2 else if d=1 then a2||c2 else if d=2 then a2&&!c2 else !a2&&c2)=!s) :
  (a1=s∧a2=!s)∨(c1=s∧c2=!s):=by
 rcases (show d=0∨d=1 by omega) with rfl | rfl <;>
  cases s <;> cases a1 <;> cases c1 <;> cases a2 <;> cases c2 <;> simp_all
theorem kP {f b r S} (h:Live2N f b r S) (tight:S.card=b+1) :
  ∃ sign:qn → Bool,∀ p q:qN,bit p f=true → bit q f=false →
    ∃ w∈S,bit p w=sign w∧bit q w=!(sign w):=by
 classical
 induction h with
 | stop=>exact ⟨fun _=>true,fun _ _ hp hq=>⟨f,Finset.mem_singleton_self _,hp,hq⟩⟩
 | @binary b _ U a c d hd _ _ hac hf tail ih =>
  have hs:=jG tail;have h8:bin d a c∉U:=fun hm=>hf (qM0 (qM0 hm));rw [Finset.card_insert_of_notMem h8] at hs;have h1:=Finset.card_insert_le (a:=a) (s:=insert c U);have h2:=Finset.card_insert_le (a:=c) (s:=U);have x1:U.card=b:=by omega
  obtain ⟨sign,h5⟩:=ih (by rw [Finset.card_insert_of_notMem h8,x1])
  let sz:=sign (bin d a c)
  refine ⟨fun w=>if w=a then sz else if w=c then sz else sign w,fun p q hp hq=>?_⟩;obtain ⟨w,hw,h7,h6⟩:=h5 p q hp hq;rcases Finset.mem_insert.mp hw with rfl | hwU
  · rw [qE] at h7 h6
    rcases xL d hd sz _ _ _ _ h7 h6 with ⟨hp1,hq1⟩ | ⟨hp1,hq1⟩
    · exact ⟨a,qM4 ..,by simp [hp1],by simp [hq1]⟩
    · exact ⟨c,qM0 (qM4 ..),by simp [hac.symm,hp1],by simp [hac.symm,hq1]⟩
  · have haU:a∉U:=fun hm=>by
      rw [Finset.insert_eq_of_mem (qM0 hm)] at tight;omega
    have hcU:c∉U:=fun hm=>by
      have:=Finset.card_insert_le (a:=a) (s:=U);rw [Finset.insert_eq_of_mem hm] at tight;omega
    have h9:w≠a:=fun e=>haU (e▸hwU);have hwc:w≠c:=fun e=>hcU (e▸hwU);exact ⟨w,qM0 (qM0 hwU),by simp [h9,hwc,h7],by simp [h9,hwc,h6]⟩
 | @unot b _ U a _ hf tail ih =>
  have hs:=jG tail;have h8:qa a∉U:=fun hm=>hf (qM0 hm);rw [Finset.card_insert_of_notMem h8] at hs
  have:=Finset.card_insert_le (a:=a) (s:=U)
  have haU:a∉U:=fun hm=>by rw [Finset.insert_eq_of_mem hm] at tight;omega
  obtain ⟨sign,h5⟩:=ih (by rw [Finset.card_insert_of_notMem h8];omega)
  refine ⟨fun w=>if w=a then !(sign (qa a)) else sign w,fun p q hp hq=>?_⟩;obtain ⟨w,hw,h7,h6⟩:=h5 p q hp hq;rcases Finset.mem_insert.mp hw with rfl | hwU
  · rw [qo] at h7 h6
    refine ⟨a,qM4 ..,?_,?_⟩
    · simp only [↓reduceIte];cases hx:bit p a <;> simp_all
    · simp only [↓reduceIte,Bool.not_not];cases hx:bit q a <;> simp_all
  · have h9:w≠a:=fun e=>haU (e▸hwU)
    exact ⟨w,qM0 hwU,by simp [h9,h7],by simp [h9,h6]⟩
private lemma vv {α : Type} [DecidableEq α] (f : α → Nat) (a : α) (s:Finset α) :
   (insert a s).sum f≤f a+s.sum f:=by
 by_cases h:a∈s
 · rw [Finset.insert_eq_of_mem h];exact Nat.le_add_left ..
 · rw [Finset.sum_insert h]
theorem zp {f:qN → qN} {h5:qn} (nc:¬qq (q4 f (q5 h5)))
  {b r:Nat} {S:Finset qn} (h:Live2N h5 b r S) (roots:List (qG qN)) {p bank}
  (hp:Reach true roots p bank)
  (hs:∀ a∈S,q6 true bank (q4 f (q5 a))) :
  ∃ q next,Reach true roots q next∧q6 true next (q4 f (q5 h5)) ∧
   q+(S.sum fun a=>cost (q4 f (q5 a)))≤p+b:=by
 classical
 induction h generalizing p bank with
 | stop =>
  refine ⟨p,bank,hp,hs h5 (Finset.mem_singleton_self _),?_⟩;simp only [Finset.sum_singleton,cost,nc,↓reduceIte,Nat.add_zero,Nat.le_refl]
 | @binary _ _ U a c d hd _ _ _ hf _ ih =>
  have h6:q4 f (q5 (bin d a c))=zg d (q4 f (q5 a)) (q4 f (q5 c)):=by
   funext x;change bit (f x) (bin d a c)=_;rw [qE]
   rcases (show d=0∨d=1 by omega) with rfl | rfl <;> rfl
  obtain ⟨p1,bank1,hp1,hz,inc,hle⟩:=jW roots d (Or.inl hd) hp
   (hs a (qM4 ..)) (hs c (qM0 (qM4 ..)))
  rw [← h6] at hz hle
  obtain ⟨q,next,hq,hgt,hsum⟩:=ih hp1 fun x hx =>
   (Finset.mem_insert.mp hx).elim (·▸hz) fun h7=>inc _ (hs x (qM0 (qM0 h7)))
  rw [Finset.sum_insert (fun hm=>hf (qM0 (qM0 hm)))] at hsum
  have:=vv (fun x=>cost (q4 f (q5 x))) a (insert c U)
  have:=vv (fun x=>cost (q4 f (q5 x))) c U
  exact ⟨q,next,hq,hgt,by omega⟩
 | @unot _ _ U a _ hf _ ih =>
  have h6:q4 f (q5 (qa a))=zC (q4 f (q5 a)):=by
   funext x;exact qo (f x) a
  have hna:q6 true bank (q4 f (q5 (qa a))):=
   h6▸j6 rfl (hs a (qM4 ..))
  obtain ⟨q,next,hq,hgt,hsum⟩:=ih hp fun x hx =>
   (Finset.mem_insert.mp hx).elim (·▸hna) fun h7=>hs x (qM0 h7)
  rw [Finset.sum_insert (fun hm=>hf (qM0 hm)),h6,kj] at hsum
  have:=vv (fun x=>cost (q4 f (q5 x))) a U
  exact ⟨q,next,hq,hgt,by omega⟩
theorem vE {f:qN → qN} (l:List Nat) (nd:(l.map W).Nodup) :
  ((l.map W).toFinset).sum (fun a=>cost (q4 f (q5 a)))=mass (l.map (RF f)):=by
 induction l with
 | nil=>simp only [List.map_nil,List.toFinset_nil,Finset.sum_empty,mass,List.sum_nil]
 | cons x xs ih =>
  obtain ⟨hx,hnd⟩:=List.nodup_cons.mp nd;rw [List.map_cons,List.toFinset_cons,Finset.sum_insert (by rwa [qMi]),ih hnd,List.map_cons,jU]
def jd (T:qn) (b r:Nat) (S:Finset qn) : Prop:=
 ∀ b' r', b'≤b → r'≤r → ¬ Live2N T b' r' S
private lemma qz (p:Nat) (hp:p<64) : full.testBit p=true:=
 (show ∀ r:qN,full.testBit r.val=true by decide +kernel) ⟨p,hp⟩
private lemma xM (d:Nat) (k:Bool) (x:Nat) :
  (bif k&&(Nat.beq (Nat.land x d) 0||Nat.beq (Nat.land x d) d) then 1 else 0)=zn d k x:=by
 cases k <;> simp only [zn,cn,Bool.false_and,Bool.true_and,Bool.cond_false,Bool.cond_true]
private lemma kE {α} {k:Bool} {a x : α} {l:List α} (h:x∈qb k a l) : (x=a∧k=true)∨x∈l:=by
 cases k <;> simp only [qb,qM2,↓reduceIte,qM9] at h
 · exact Or.inr h
 · exact h.imp (⟨·,rfl⟩) id
private lemma ju {a:qn} (h:q7 a) : q7 (qa a):=
 ⟨fun h0=>h.2 (qh fun r=>by have e:=congrArg (bit r) h0;rw [qo,qp] at e;rw [qB];cases hx:bit r a <;> simp_all),
  fun h1=>h.1 (qh fun r=>by have e:=congrArg (bit r) h1;rw [qo,qB] at e;rw [qp];cases hx:bit r a <;> simp_all)⟩
private lemma jc (a:qn) : qa (qa a)=a:=
 qh fun r=>by rw [qo,qo,Bool.not_not]
private lemma vX (a:qn) : qa a≠a:=fun h=>by
 have e:=congrArg (bit ⟨0,by decide⟩) h;rw [qo] at e;cases hx:bit ⟨0,by decide⟩ a <;> simp_all
private lemma qf (a:Nat) : qa (W a)=W (Nat.xor a full):=
 qh fun r=>by rw [qo,qc,qc,qQ,qz r.val r.isLt];cases a.testBit r.val <;> rfl
private lemma vL {a c:qn} (h:qa a=qa c) : a=c:=by
 rw [← jc a,← jc c,h]
private lemma jH (d:Nat) (hd:d<2) (a:qn) : ¬q7 (bin d (qa a) a):=by
 intro hp;rcases (show d=0∨d=1 by omega) with rfl | rfl
 · exact hp.1 (qh fun r=>by rw [qE,qo,qp];simp only [↓reduceIte];cases bit r a <;> rfl)
 · exact hp.2 (qh fun r=>by rw [qE,qo,qB];simp only [Nat.reduceEqDiff,↓reduceIte];cases bit r a <;> rfl)
private lemma jM {d:Nat} (hd:d<2) (a c:qn) : bin d a c=bin d c a:=
 qh fun r=>by
  rw [qE,qE]
  rcases (show d=0∨d=1 by omega) with rfl | rfl
  · simp only [↓reduceIte];exact Bool.and_comm ..
  · simp only [Nat.reduceEqDiff,↓reduceIte];exact Bool.or_comm ..
private lemma xm {d:Nat} (hd:d<2) (a c:qn) :
  bin d (qa a) (qa c)=qa (bin (1 - d) a c):=
 qh fun r=>by
  rw [qE,qo,qo,qo,qE]
  rcases (show d=0∨d=1 by omega) with rfl | rfl <;>
   cases bit r a <;> cases bit r c <;> decide
def qA (k:Bool) (x:qn) (U:Finset qn) : Finset qn:=if k then insert x U else U
private lemma qP (k:Bool) (x:qn) (l:List qn) :
  (qb k x l).toFinset=qA k x l.toFinset:=by
 cases k <;> simp only [qb,qA,qM2,↓reduceIte,List.toFinset_cons]
private lemma jC (k1 k2:Bool) (x1 x2:qn) (U:Finset qn) :
  qA k1 x1 (qA k2 x2 U)=qA k2 x2 (qA k1 x1 U):=by
 cases k1 <;> cases k2 <;> simp only [qA,qM2,↓reduceIte,Finset.insert_comm]
inductive Live2NF (target:qn) : Nat → Nat → Finset qn → Prop where
 | stop (hp:q7 target) : Live2NF target 0 0 {target}
 | stopNot (hp:q7 target) : Live2NF target 0 1 {qa target}
 | binary {b r:Nat} {U:Finset qn} {a c:qn} {d:Nat}
  (hd:d<2) (ha:q7 a) (hc:q7 c) (hac:a≠c)
  (hfresh:bin d a c∉insert a (insert c U))
  (tail:Live2NF target b r (insert (bin d a c) U)) :
  Live2NF target (b+1) r (insert a (insert c U))
 | fused1 {b r:Nat} {U:Finset qn} {a c:qn} {d:Nat} {kz:Bool}
  (hd:d<2) (ha:q7 a) (hc:q7 c) (hac:a≠c)
  (hna:qa a∉insert a (insert c U))
  (hfresh:bin d (qa a) c∉insert a (insert c U))
  (hne_z:bin d (qa a) c≠qa a)
  (tail:Live2NF target b r (insert (bin d (qa a) c) (qA kz (qa a) U))) :
  Live2NF target (b+1) (r+1) (insert a (insert c U))
 | fused2 {b r:Nat} {U:Finset qn} {a c:qn} {d:Nat} {kz1 kz2:Bool}
  (hd:d<2) (ha:q7 a) (hc:q7 c) (hac:a≠c) (hkz:kz1=true∨kz2=true)
  (hna:qa a∉insert a (insert c U))
  (hnc:qa c∉insert a (insert c U))
  (hfresh:bin d (qa a) (qa c)∉insert a (insert c U))
  (hne1:bin d (qa a) (qa c)≠qa a)
  (hne2:bin d (qa a) (qa c)≠qa c)
  (tail:Live2NF target b r (insert (bin d (qa a) (qa c)) (qA kz1 (qa a) (qA kz2 (qa c) U)))) :
  Live2NF target (b+1) (r+2) (insert a (insert c U))
theorem qr {f b r S} (h:Live2NF f b r S) : Live2N f b r S:=by
 classical
 induction h with
 | stop hp=>exact Live2N.stop hp
 | stopNot hp =>
  have h1:Live2N f 0 1 (insert (qa f) ∅):=
   Live2N.unot (ju hp) (by simp only [jc,qM5,Finset.notMem_empty,or_false];exact (vX f).symm)
    (by rw [jc];exact Live2N.stop hp)
  exact h1
 | @binary _ _ U a c d hd ha hc hac hf _ ih =>
  exact Live2N.binary hd ha hc hac hf ih
 | @fused1 b r U a c d kz hd ha hc hac hna hf hnez _ ih =>
  have h7:qa a≠c:=fun e=>hna (e▸qM0 (qM4 ..))
  have hf1:bin d (qa a) c∉insert (qa a) (insert c U):=fun hm =>
   (Finset.mem_insert.mp hm).elim hnez fun h2=>hf (qM0 h2)
  have heq:insert (qa a) (insert c (qA kz (qa a) U))=insert (qa a) (insert c U):=by
   cases kz <;> simp only [qA,qM2,↓reduceIte] <;> (ext x;simp only [qM5];tauto)
  exact Live2N.unot ha hna (heq▸Live2N.binary hd (ju ha) hc h7 (heq.symm▸hf1) ih)
 | @fused2 b r U a c d kz1 kz2 hd ha hc hac _ hna hnc hf hne1 hne2 _ ih =>
  have hnanc:qa a≠qa c:=fun e=>hac (vL e)
  have hnc_in:qa c∉insert c (insert (qa a) U):=fun hm =>
   (Finset.mem_insert.mp hm).elim (vX c) fun h2 =>
    (Finset.mem_insert.mp h2).elim (fun h3=>hnanc h3.symm) fun h4=>hnc (qM0 (qM0 h4))
  have h8:bin d (qa a) (qa c)∉insert (qa a) (insert (qa c) U):=fun hm =>
   (Finset.mem_insert.mp hm).elim hne1 fun h2 =>
    (Finset.mem_insert.mp h2).elim hne2 fun h4=>hf (qM0 (qM0 h4))
  have heq:insert (qa a) (insert (qa c) (qA kz1 (qa a) (qA kz2 (qa c) U)))=insert (qa a) (insert (qa c) U):=by
   cases kz1 <;> cases kz2 <;> simp only [qA,qM2,↓reduceIte] <;> (ext x;simp only [qM5];tauto)
  have hbin:Live2N f (b+1) r (insert (qa a) (insert (qa c) U)):=
   heq▸Live2N.binary hd (ju ha) (ju hc) hnanc (heq.symm▸h8) ih
  have h6:insert (qa c) (insert (qa a) U)=insert (qa a) (insert (qa c) U):=Finset.insert_comm ..;have h5:insert c (insert (qa a) U)=insert (qa a) (insert c U):=Finset.insert_comm ..;exact Live2N.unot ha hna (h5▸Live2N.unot hc hnc_in (h6▸hbin))
def q8 (T:qn) (b r:Nat) (S:Finset qn) : Prop:=
 ∀ b' r', b'≤b → r'≤r → ¬ Live2NF T b' r' S
theorem jN {T b r S} (h:jd T b r S) : q8 T b r S:=
 fun b' r' hb hr hf=>h b' r' hb hr (qr hf)
def kF (a c z:Nat) : Prop:=
 (∃ o,o<2∧z=nb o a c) ∨
 (∃ o,o<2∧z=nb o (Nat.xor a full) c) ∨
 (∃ o,o<2∧z=nb o (Nat.xor a full) (Nat.xor c full))
theorem xO {R T_raw Tp c b r rest a b2 z ka kb}
  (hTp:Tp=plainOf T_raw) (hc:q03 true R Tp c)
  (hz_kind:kF a b2 z)
  (nd:(qt rest a b2 z ka kb).Nodup)
  (h:z8 true b rest a b2 z ka kb c=true) :
  jd (W T_raw) b r (qt rest a b2 z ka kb).toFinset:=by
 obtain ⟨f,roots,bank,dom,z3,hr,hP,lo⟩:=hc
 have hraw:q5 (W T_raw)=q5 (W Tp)∨q5 (W T_raw)=zC (q5 (W Tp)):=by
  rw [hTp];unfold plainOf;cases h0:T_raw.testBit 0
  · left;simp only [qM2,↓reduceIte]
  · right;simp only [↓reduceIte];funext x
    change bit x (W T_raw)=!(bit x (W (T_raw^^^full)));rw [qc,qc,qMc,qz x.val x.isLt];cases T_raw.testBit x.val <;> rfl
 have z0:zC (q4 f (zC (q5 (W Tp))))=q4 f (q5 (W Tp)):=by
  funext x;simp only [q4,zC,Bool.not_not]
 have y7:¬qq (q4 f (q5 (W T_raw))):=
  hraw.elim (·▸z3) fun he hcon=>z3 (z0▸jq (he▸hcon))
 have y2:∀ bk,q6 true bk (q4 f (q5 (W T_raw))) → q6 true bk (q4 f (q5 (W Tp))):=fun bk ha =>
  hraw.elim (fun he=>he▸ha) fun he=>z0▸j6 rfl (he▸ha)
 unfold z8 at h;cases p5:vk true c.1 c.2.2.2 rest 0 with
 | none=>rw [p5] at h;cases h
 | some s0 =>
  rw [p5] at h;dsimp only at h;obtain ⟨havR,y8⟩:=vJ dom hP rest 0 s0 p5;rw [Nat.zero_add] at y8
  let h6 (x:Nat):=Nat.beq (Nat.land x c.1) 0||Nat.beq (Nat.land x c.1) c.1
  let h5 (x:Nat):=h6 x||avD true c.1 c.2.2.2 (Nat.land x c.1)
  have y9:∀ x,h5 x=true → q6 true bank (RF f x):=fun x hx =>
    vS dom hP (by simpa only [h5,h6,Bool.or_assoc] using hx)
  cases y1:ka&&!(h5 a)
  · simp only [h5,h6] at y1;simp only [y1,qM2,↓reduceIte] at h
    cases y0:kb&&!(h5 b2)
    · simp only [h5,h6] at y0;simp only [y0,qM2,↓reduceIte] at h
      have hka:ka=true → q6 true bank (RF f a):=fun hkt=>y9 a (by cases h':h5 a <;> simp_all [h5,h6])
      have hkb:kb=true → q6 true bank (RF f b2):=fun hkt=>y9 b2 (by cases h':h5 b2 <;> simp_all [h5,h6])
      have p6:qt rest a b2 z ka kb=W z :: qb ka (W a) (qb kb (W b2) (rest.map W)):=by cases ka <;> cases kb <;> rfl
      have y3:((qt rest a b2 z ka kb).toFinset).sum (fun w=>cost (q4 f (q5 w))) =
          mass ((qt rest a b2 z ka kb).map (q4 f ∘ q5)):=by
        have hkr:qt rest a b2 z ka kb=(qJ rest a b2 z ka kb).map W:=by cases ka <;> cases kb <;> rfl
        rw [hkr] at nd ⊢;rw [vE _ nd,List.map_map];rfl
      have y6:s0+(bif ka&&h6 a then 1 else 0)+(bif kb&&h6 b2 then 1 else 0) ≤
          mass (qb ka (RF f a) (qb kb (RF f b2) (rest.map (RF f)))):=by
        have:=z9 dom ka a (qb kb (RF f b2) (rest.map (RF f)))
        have:=z9 dom kb b2 (rest.map (RF f))
        have h4:=q0j dom rest;rw [y8] at h4;simp only [h6];rw [xM,xM];omega
      dsimp only [h6] at y6;have hm:=xh f rest a b2 z ka kb;rw [List.map_map] at hm
      have h7:((qt rest a b2 z ka kb).toFinset).sum (fun w=>cost (q4 f (q5 w))) =
          cost (RF f z)+mass (qb ka (RF f a) (qb kb (RF f b2) (rest.map (RF f)))):=by
        rw [y3,hm,jU]
      have hcn:=q0h dom z;have hk0:(bif Nat.beq (Nat.land z c.1) 0||Nat.beq (Nat.land z c.1) c.1 then 1 else 0)=cn c.1 z:=rfl
      have h8:∀ {bk} (inc:∀ w,q6 true bank w → q6 true bk w) {x},
          x∈qb ka (W a) (qb kb (W b2) (rest.map W)) →
          (ka=true → q6 true bank (RF f a)) → (kb=true → q6 true bank (RF f b2)) →
          q6 true bk (q4 f (q5 x)):=by
        intro bk inc x hx ha' hb';rcases kE hx with ⟨rfl,hkt⟩ | hx
        · exact inc _ (ha' hkt)
        · rcases kE hx with ⟨rfl,hkt⟩ | hx
          · exact inc _ (hb' hkt)
          · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx;exact inc _ (havR v hv)
      cases z2:h5 z
      · have hcz':((Nat.beq (Nat.land z c.1) 0||Nat.beq (Nat.land z c.1) c.1)||avD true c.1 c.2.2.2 (Nat.land z c.1))=false:=z2
        simp only [hcz', qM2,↓reduceIte,qM8,Nat.blt_eq,Nat.add_eq] at h;obtain ⟨⟨hca,hcb⟩,hlt⟩:=h;have y5:=y9 a hca;have y4:=y9 b2 hcb;have p7:h6 z=false:=by cases h':h6 z;rfl;simp [h5,h'] at z2
        have hcz0':(Nat.beq (Nat.land z c.1) 0||Nat.beq (Nat.land z c.1) c.1)=false:=p7;rw [hcz0', Bool.cond_false] at hlt
        have h9:∀ o x y,o<2 → RF f (nb o x y)=zg o (RF f x) (RF f y):=fun o x y ho=>by
          funext r0;change bit (f r0) (W (nb o x y))=_;rw [jw,qE]
          unfold zg qL RF q4 q5;rcases (show o=0∨o=1 by omega) with rfl | rfl <;> simp only [↓reduceIte,Nat.reduceEqDiff] <;> rfl
        have x2:∀ x,RF f (Nat.xor x full)=zC (RF f x):=fun x=>by
          funext r0;change bit (f r0) (W (Nat.xor x full))=!(bit (f r0) (W x))
          rw [qc,qc,qQ,qz (f r0).val (f r0).isLt];cases x.testBit (f r0).val <;> rfl
        have p4:∃ p1 bank1,Reach true (roots.map q5) p1 bank1∧q6 true bank1 (RF f z) ∧
            (∀ w,q6 true bank w → q6 true bank1 w)∧p1≤c.2.2.1+1+cost (RF f z):=by
          rcases hz_kind with ⟨o,ho2,rfl⟩ | ⟨o,ho2,rfl⟩ | ⟨o,ho2,rfl⟩
          · obtain ⟨p1,z1,hp1,hz1,inc,x1⟩:=jW (roots.map q5) o (Or.inl ho2) hr y5 y4
            rw [← h9 o a b2 ho2] at hz1 x1;exact ⟨p1,z1,hp1,hz1,inc,by omega⟩
          · obtain ⟨p1,z1,hp1,hz1,inc,x1⟩:=jW (roots.map q5) o (Or.inl ho2) hr (x2 a▸j6 rfl y5) y4
            rw [← h9 o _ b2 ho2] at hz1 x1;exact ⟨p1,z1,hp1,hz1,inc,by omega⟩
          · obtain ⟨p1,z1,hp1,hz1,inc,x1⟩:=jW (roots.map q5) o (Or.inl ho2) hr (x2 a▸j6 rfl y5) (x2 b2▸j6 rfl y4)
            rw [← h9 o _ _ ho2] at hz1 x1;exact ⟨p1,z1,hp1,hz1,inc,by omega⟩
        obtain ⟨p1,bank1,hp1,hz1,inc,x1⟩:=p4;intro b' r' hb' _ run
        obtain ⟨q,next,hq,hgt,hle⟩:=zp y7 run (roots.map q5) hp1 fun x hx=>by
          rw [qMi,p6] at hx;exact (List.mem_cons.mp hx).elim (·▸hz1) fun hx=>h8 inc hx (fun _=>y5) (fun _=>y4)
        have:=lo q next hq (y2 next hgt)
        rw [h7] at hle;omega
      · have hcz':((Nat.beq (Nat.land z c.1) 0||Nat.beq (Nat.land z c.1) c.1)||avD true c.1 c.2.2.2 (Nat.land z c.1))=true:=z2
        simp only [hcz', ↓reduceIte,Nat.blt_eq,Nat.add_eq] at h;intro b' r' hb' _ run
        obtain ⟨q,next,hq,hgt,hle⟩:=zp y7 run (roots.map q5) hr fun x hx=>by
          rw [qMi,p6] at hx;exact (List.mem_cons.mp hx).elim (·▸y9 z z2) fun hx=>h8 (fun _=>id) hx hka hkb
        have:=lo q next hq (y2 next hgt)
        rw [h7] at hle;omega
    · simp only [h5,h6] at y0;simp only [y0,↓reduceIte] at h;cases h
  · simp only [h5,h6] at y1;simp only [y1,↓reduceIte] at h;cases h
abbrev Q4:=Nat×Nat×Nat×Nat
def vM (T:Nat) (D:List Q4) : Bool:=
 D.all fun c=>Nat.blt c.1 64&&Nat.blt c.2.1 64&&Nat.blt c.2.2.1 64&&Nat.blt c.2.2.2 64 &&
  T.testBit c.1&&!(T.testBit c.2.1)&&T.testBit c.2.2.1&&!(T.testBit c.2.2.2)
def jg (D:List Q4) (p:Nat) : Q4:=
 match D with
 | []=>(0,0,0,0)
 | (p0,q1,p2,q3) :: rest =>
  let (m0,m1,m2,m3):=jg rest p
  (Nat.add (Nat.mul 2 m0) (bif Nat.beq p0 p then 1 else 0),
   Nat.add (Nat.mul 2 m1) (bif Nat.beq q1 p then 1 else 0),
   Nat.add (Nat.mul 2 m2) (bif Nat.beq p2 p then 1 else 0),
   Nat.add (Nat.mul 2 m3) (bif Nat.beq q3 p then 1 else 0))
def buildCB (D:List Q4) : List (Nat×Q4):=
 ((List.range 64).map fun p=>(Nat.pow 2 p,jg D p)).filter fun e =>
  !(Nat.beq (Nat.lor (Nat.lor e.2.1 e.2.2.1) (Nat.lor e.2.2.2.1 e.2.2.2.2)) 0)
def qD (w:Nat) : List (Nat×Q4) → Q4 → Q4
 | [],acc=>acc
 | (bm,q0,q1,q2,q3) :: rest,(m0,m1,m2,m3) =>
  if Nat.beq (Nat.land w bm) 0 then qD w rest (m0,m1,m2,m3)
  else qD w rest (Nat.lor m0 q0,Nat.lor m1 q1,Nat.lor m2 q2,Nat.lor m3 q3)
def j9 (f m0 m1 m2 m3:Nat) : Nat:=
 Nat.lor (Nat.land m0 (Nat.sub f m1)) (Nat.lor (Nat.land m1 (Nat.sub f m2)) (Nat.land m2 (Nat.sub f m3)))
private lemma x4 (p:Nat) : ∀ (D:List Q4),
  (jg D p).1<2^D.length∧(jg D p).2.1<2^D.length ∧
  (jg D p).2.2.1<2^D.length∧(jg D p).2.2.2<2^D.length
 | []=>by simp only [jg,List.length_nil,Nat.pow_zero];omega
 | (p0,q1,p2,q3) :: rest=>by
  have ih:=x4 p rest
  have step:∀ {m k:Nat} (b:Bool),m<2^k → Nat.add (Nat.mul 2 m) (bif b then 1 else 0)<2^(k+1):=by
   intro m k b h;rw [Nat.pow_succ];cases b <;> simp only [Nat.add_eq,Nat.mul_eq,Bool.cond_false,Bool.cond_true] <;> omega
  exact ⟨step _ ih.1,step _ ih.2.1,step _ ih.2.2.1,step _ ih.2.2.2⟩
private lemma vF (p:Nat) : ∀ (D:List Q4) (j:Nat) (_hj:j<D.length),
  (jg D p).1.testBit j=Nat.beq D[j].1 p ∧
  (jg D p).2.1.testBit j=Nat.beq D[j].2.1 p ∧
  (jg D p).2.2.1.testBit j=Nat.beq D[j].2.2.1 p ∧
  (jg D p).2.2.2.testBit j=Nat.beq D[j].2.2.2 p
 | [],_,hj=>absurd hj (Nat.not_lt_zero _)
 | (p0,q1,p2,q3) :: rest,0,_=>by
  have hb:∀ (x:Nat) (b:Bool),(Nat.add (Nat.mul 2 x) (bif b then 1 else 0)).testBit 0=b:=fun x b=>by
   cases b <;> simp only [Nat.add_eq,Nat.mul_eq,Bool.cond_false,Bool.cond_true,Nat.add_zero,Nat.testBit_zero]
   · simp only [Nat.mul_mod_right];decide
   · rw [show (2*x+1) % 2=1 by omega];decide
  exact ⟨hb _ _,hb _ _,hb _ _,hb _ _⟩
 | (p0,q1,p2,q3) :: rest,j+1,hj=>by
  have ih:=vF p rest j (Nat.lt_of_succ_lt_succ hj)
  have hs:∀ (x:Nat) (b:Bool),(Nat.add (Nat.mul 2 x) (bif b then 1 else 0)).testBit (j+1)=x.testBit j:=fun x b=>by
   rw [Nat.testBit_succ];cases b <;> simp only [Nat.add_eq,Nat.mul_eq,Bool.cond_false,Bool.cond_true,Nat.add_zero]
   · rw [show 2*x / 2=x by omega]
   · rw [show (2*x+1) / 2=x by omega]
  exact ⟨(hs _ _).trans ih.1,(hs _ _).trans ih.2.1,(hs _ _).trans ih.2.2.1,(hs _ _).trans ih.2.2.2⟩
private lemma vY {K w:Nat} : ∀ (cb:List (Nat×Q4)) (acc:Q4),
  (∀ e∈cb,e.2.1<2^K∧e.2.2.1<2^K∧e.2.2.2.1<2^K∧e.2.2.2.2<2^K) →
  (acc.1<2^K∧acc.2.1<2^K∧acc.2.2.1<2^K∧acc.2.2.2<2^K) →
  (qD w cb acc).1<2^K∧(qD w cb acc).2.1<2^K ∧
  (qD w cb acc).2.2.1<2^K∧(qD w cb acc).2.2.2<2^K
 | [],_,_,ha=>ha
 | (bm,q0,q1,q2,q3) :: rest,(m0,m1,m2,m3),hcb,ha=>by
  have he:=hcb _ (List.mem_cons_self ..)
  have hr:=fun e h=>hcb e (qM1 _ h)
  unfold qD;split
  · exact vY rest (m0,m1,m2,m3) hr ha
  · exact vY rest _ hr ⟨Nat.or_lt_two_pow ha.1 he.1,Nat.or_lt_two_pow ha.2.1 he.2.1,
    Nat.or_lt_two_pow ha.2.2.1 he.2.2.1,Nat.or_lt_two_pow ha.2.2.2 he.2.2.2⟩
private lemma vZ {w j:Nat} : ∀ (cb:List (Nat×Q4)) (acc:Q4),
  (qD w cb acc).1.testBit j=(acc.1.testBit j||cb.any fun e=>vg w e.1&&e.2.1.testBit j) ∧
  (qD w cb acc).2.1.testBit j=(acc.2.1.testBit j||cb.any fun e=>vg w e.1&&e.2.2.1.testBit j) ∧
  (qD w cb acc).2.2.1.testBit j=(acc.2.2.1.testBit j||cb.any fun e=>vg w e.1&&e.2.2.2.1.testBit j) ∧
  (qD w cb acc).2.2.2.testBit j=(acc.2.2.2.testBit j||cb.any fun e=>vg w e.1&&e.2.2.2.2.testBit j)
 | [],_=>by simp only [qD,List.any_nil,Bool.or_false,and_self]
 | (bm,q0,q1,q2,q3) :: rest,(m0,m1,m2,m3)=>by
  unfold qD
  cases h:Nat.beq (Nat.land w bm) 0
  · simp only [h,qM2,↓reduceIte,List.any_cons,vg,Bool.not_false,Bool.true_and]
    have ih:=vZ (w:=w) (j:=j) rest (Nat.lor m0 q0,Nat.lor m1 q1,Nat.lor m2 q2,Nat.lor m3 q3)
    simp only [qw,Bool.or_assoc] at ih;exact ih
  · simp only [h,↓reduceIte,List.any_cons,vg,Bool.not_true,Bool.false_and,Bool.false_or]
    exact vZ (w:=w) (j:=j) rest (m0,m1,m2,m3)
private lemma zj (w:Nat) (D:List Q4) :
  (qD w (buildCB D) (0,0,0,0)).1<2^D.length ∧
  (qD w (buildCB D) (0,0,0,0)).2.1<2^D.length ∧
  (qD w (buildCB D) (0,0,0,0)).2.2.1<2^D.length ∧
  (qD w (buildCB D) (0,0,0,0)).2.2.2<2^D.length:=by
 refine vY (buildCB D) (0,0,0,0) (fun e he=>?_) ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩;obtain ⟨f,_⟩:=List.mem_filter.mp he;obtain ⟨p,_,rfl⟩:=List.mem_map.mp f;exact x4 p D
private lemma jO {w j:Nat} {D:List Q4} (hj:j<D.length) (f:Q4 → Nat)
   (h5:∀ p,(f (jg D p)).testBit j=Nat.beq (f D[j]) p)
   (h6:∀ q:Q4,(f q).testBit j=true → (Nat.lor (Nat.lor q.1 q.2.1) (Nat.lor q.2.2.1 q.2.2.2)).testBit j=true)
   (h7:f D[j]<64) :
   ((buildCB D).any fun e=>vg w e.1&&(f e.2).testBit j)=w.testBit (f D[j]):=by
 apply Bool.eq_iff_iff.mpr;constructor
 · intro h
   obtain ⟨e,he,hb⟩:=List.any_eq_true.mp h;simp only [qM8] at hb;obtain ⟨p,_,rfl⟩:=List.mem_map.mp (List.mem_filter.mp he).1;rw [h5] at hb;obtain rfl:=qM3 hb.2;rw [jE] at hb;exact hb.1
 · intro hw
   refine List.any_eq_true.mpr ⟨(Nat.pow 2 (f D[j]),jg D (f D[j])),?_,?_⟩
   · refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨f D[j],List.mem_range.mpr h7,rfl⟩,?_⟩
     cases hz:Nat.beq (Nat.lor (Nat.lor (jg D (f D[j])).1 (jg D (f D[j])).2.1)
        (Nat.lor (jg D (f D[j])).2.2.1 (jg D (f D[j])).2.2.2)) 0
     · rfl
     · exfalso
       have h0:=qM3 hz;have ht:=h6 (jg D (f D[j])) (by rw [h5,Nat.beq_refl])
       rw [h0,Nat.zero_testBit] at ht;cases ht
   · simp only [qM8,jE,h5,Nat.beq_refl,and_true];exact hw
private lemma zk {T w:Nat} {D:List Q4} (hD:vM T D=true) (j:Nat) (hj:j<D.length) :
  (qD w (buildCB D) (0,0,0,0)).1.testBit j=w.testBit D[j].1 ∧
  (qD w (buildCB D) (0,0,0,0)).2.1.testBit j=w.testBit D[j].2.1 ∧
  (qD w (buildCB D) (0,0,0,0)).2.2.1.testBit j=w.testBit D[j].2.2.1 ∧
  (qD w (buildCB D) (0,0,0,0)).2.2.2.testBit j=w.testBit D[j].2.2.2:=by
 have hDj:=List.all_eq_true.mp hD D[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq] at hDj;have ht:=vZ (w:=w) (j:=j) (buildCB D) (0,0,0,0);simp only [Nat.zero_testBit,Bool.false_or] at ht;rw [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]
 exact ⟨jO hj Prod.fst (fun p=>(vF p D j hj).1) (fun q h=>by simp [qw,h]) hDj.1.1.1.1.1.1.1,
   jO hj (fun q=>q.2.1) (fun p=>(vF p D j hj).2.1) (fun q h=>by simp [qw,h]) hDj.1.1.1.1.1.1.2,
   jO hj (fun q=>q.2.2.1) (fun p=>(vF p D j hj).2.2.1) (fun q h=>by simp [qw,h]) hDj.1.1.1.1.1.2,
   jO hj (fun q=>q.2.2.2) (fun p=>(vF p D j hj).2.2.2) (fun q h=>by simp [qw,h]) hDj.1.1.1.1.2⟩
def qY (D:List Q4) (dm:Nat) (l:List Nat) : Prop:=
 dm<2^D.length∧∀ (j:Nat) (_hj:j<D.length),dm.testBit j=false →
  ∀ w∈l,(w.testBit D[j].1=true → w.testBit D[j].2.1=true) ∧
   (w.testBit D[j].2.1=true → w.testBit D[j].2.2.1=true) ∧
   (w.testBit D[j].2.2.1=true → w.testBit D[j].2.2.2=true)
theorem x5 (D) : qY D 0 []:=⟨Nat.two_pow_pos _,fun _ _ _ _ hw=>absurd hw List.not_mem_nil⟩
theorem vd {D:List Q4} {w m0 m1 m2 m3:Nat}
  (hm:m0<2^D.length∧m1<2^D.length∧m2<2^D.length∧m3<2^D.length)
  (htb:∀ j (_hj:j<D.length),
   m0.testBit j=w.testBit D[j].1∧m1.testBit j=w.testBit D[j].2.1 ∧
   m2.testBit j=w.testBit D[j].2.2.1∧m3.testBit j=w.testBit D[j].2.2.2) :
  qY D (j9 (2^D.length - 1) m0 m1 m2 m3) [w]:=by
 refine ⟨Nat.or_lt_two_pow (Nat.and_lt_two_pow _ qy)
  (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ qy) (Nat.and_lt_two_pow _ qy)),fun j hj h0 x hx=>?_⟩
 rw [List.mem_singleton.mp hx];unfold j9 at h0;rw [qw,qw,qk,qk,qk,qv hm.2.1 hj,qv hm.2.2.1 hj,qv hm.2.2.2 hj] at h0;obtain ⟨e0,e1,e2,e3⟩:=htb j hj;rw [e0,e1,e2,e3] at h0
 cases h00:w.testBit D[j].1 <;> cases h01:w.testBit D[j].2.1 <;>
  cases h02:w.testBit D[j].2.2.1 <;> cases h03:w.testBit D[j].2.2.2 <;> simp_all
theorem qM {D dm1 dm2 l1 l2} (h1:qY D dm1 l1) (h2:qY D dm2 l2) :
  qY D (Nat.lor dm1 dm2) (l1++l2):=by
 refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun j hj hf w hw=>?_⟩;rw [qw,Bool.or_eq_false_iff] at hf;exact (List.mem_append.mp hw).elim (h1.2 j hj hf.1 w) (h2.2 j hj hf.2 w)
theorem q0a {T b r:Nat} {D:List Q4} {dm:Nat} {l:List Nat}
  (hD:vM T D=true) (hr:r≤1) (hcov:qY D dm l) (hne:Nat.beq dm (2^D.length - 1)=false) :
  jd (W T) b r (l.map W).toFinset:=by
 obtain ⟨j,hj,f⟩:=qT hcov.1 hne;have hDj:=List.all_eq_true.mp hD D[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq,qMg] at hDj;obtain ⟨⟨⟨⟨⟨⟨⟨hp0,hq1⟩,hp2⟩,h5⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hDj;intro _ r' _ hr' run
 refine v4 run (Nat.le_trans hr' hr)
  (p0:=⟨D[j].1,hp0⟩) (q1:=⟨D[j].2.1,hq1⟩) (p2:=⟨D[j].2.2.1,hp2⟩) (q3:=⟨D[j].2.2.2,h5⟩)
  ((qc _ _).trans ht0) ((qc _ _).trans ht1) ((qc _ _).trans ht2) ((qc _ _).trans ht3) fun a ha=>?_
 obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ha);have hwc:=hcov.2 j hj f w hw
 exact ⟨fun h=>(qc _ _).trans (hwc.1 ((qc _ _).symm.trans h)),
   fun h=>(qc _ _).trans (hwc.2.1 ((qc _ _).symm.trans h)),
   fun h=>(qc _ _).trans (hwc.2.2 ((qc _ _).symm.trans h))⟩
theorem vG {T b r:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
   (h8:uB=true∨(uB=false∧r=0))
   (hP:∀ p∈P,p<64∧T.testBit p=true)
   (hQ:∀ q∈Q,q<64∧T.testBit q=false)
   (hcov:qi uB P Q mask l)
   (hne:Nat.beq mask (2^(P.length*Q.length) - 1)=false) :
   jd (W T) b r (l.map W).toFinset:=by
 obtain ⟨idx,hidx,hm0⟩:=qT hcov.1 hne;have hQpos:0<Q.length:=by cases h9:Q.length;rw [h9,Nat.mul_zero] at hidx;omega;exact Nat.succ_pos _
 let i:=idx / Q.length;let j:=idx % Q.length
 have hj:j<Q.length:=Nat.mod_lt idx hQpos;have hi:i<P.length:=Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
 rw [show idx=i*Q.length+j by rw [Nat.mul_comm];exact (Nat.div_add_mod idx Q.length).symm] at hm0
 obtain ⟨h5,h7⟩:=hP P[i] (List.getElem_mem hi);obtain ⟨f,h6⟩:=hQ Q[j] (List.getElem_mem hj);intro _ r' _ hr' run;rcases h8 with rfl | ⟨rfl,rfl⟩
 · have h:=vh run (p:=⟨P[i],h5⟩) (q:=⟨Q[j],f⟩) fun a ha=>by
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ha);rw [qc,qc];exact hcov.2 i j hi hj w hw hm0
   rw [qc,qc,h7,h6] at h;cases h
 · obtain rfl:r'=0:=by omega
   have h:=jn run (p:=⟨P[i],h5⟩) (q:=⟨Q[j],f⟩) (fun a ha h1=>by
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ha);rw [qc] at h1 ⊢;have hkm:=hcov.2 i j hi hj w hw hm0;simp only [qM2,↓reduceIte,h1,Bool.not_true,Bool.false_or] at hkm;exact hkm) ((qc _ _).trans h7)
   rw [qc,h6] at h;cases h
theorem z4 {T b r o d:Nat} {P Q ws:List Nat} {l:List Q4} {x:Q4}
  (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
  (hQ:Q.all (fun q=>Nat.blt q 64&&!(T.testBit q))=true)
  (hex:qI true P Q o d l) (hx:x∈l)
  (hnd:(ws.map W).Nodup) (h5:ws.length=b+1)
  (hfin:((l.map Prod.fst).map W).toFinset=(ws.map W).toFinset)
  (hit:qW (Nat.xor o d) x.2.1 x.2.2.2=true) :
  jd (W T) b r (ws.map W).toFinset:=by
 simp only [qW,qM8,qMg] at hit;have hxinv:=hex.1 x hx;set K:=P.length*Q.length;set own:=Nat.land (Nat.xor o d) x.2.2.2;obtain ⟨e1,he1,hyes1⟩:=jZ (Nat.and_lt_two_pow _ hxinv.1) hit.1;rw [Nat.testBit_and,qM8] at hyes1;obtain ⟨e2,he2,hown2,huw2⟩:=v8 (Nat.and_lt_two_pow _ hxinv.2.2.1) hit.2;intro b' _ hb' _ run
 have tight:(ws.map W).toFinset.card=b+1:=by rw [List.toFinset_card_of_nodup hnd,List.length_map,h5]
 have:=jG run;obtain rfl:b'=b:=by omega
 obtain ⟨sg,cover⟩:=kP run tight
 have forced:∀ e<K,own.testBit e=true → sg (W x.1)=x.2.1.testBit e:=fun e he hown=>by
  rw [qk,qM8] at hown
  have ho_t:o.testBit e=true:=by
   cases ho0:o.testBit e;exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hown.2));rfl
  have hd_f:d.testBit e=false:=by
   rw [qQ,ho_t] at hown;cases hd0:d.testBit e;rfl;rw [hd0] at hown;cases hown.1
  have hQpos:0<Q.length:=by
   by_contra hq0;have hq:Q.length=0:=by omega
   dsimp only [K] at he;rw [hq,Nat.mul_zero] at he;omega
  let i:=e / Q.length;let j:=e % Q.length
  have hi:i<P.length:=Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj:j<Q.length:=Nat.mod_lt e hQpos;have eidx:i*Q.length+j=e:=by rw [Nat.mul_comm];exact Nat.div_add_mod e Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi);have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq,qMg] at hpi hqj;obtain ⟨v,hv,hpv,f⟩:=cover ⟨P[i],hpi.1⟩ ⟨Q[j],hqj.1⟩ ((qc _ T).trans hpi.2) ((qc _ T).trans hqj.2);rw [← hfin,qMi,List.mem_map] at hv
  obtain ⟨_,hw1,rfl⟩:=hv;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hw1
  have hy_kw:y.2.2.2.testBit e=true:=by
   rw [← eidx,((hex.1 y hy).2.2.2.2 i j hi hj).2.2];simp only [↓reduceIte];rw [qc] at hpv f;rw [hpv,f];cases sg (W y.1) <;> rfl
  rw [(hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hown.2] at hpv;have hxu:x.2.1.testBit e=x.1.testBit P[i]:=by rw [← eidx];exact (hxinv.2.2.2.2 i j hi hj).1
  rw [hxu];rw [qc] at hpv;exact hpv.symm
 have f1:=forced e1 he1 hyes1.1;have f2:=forced e2 he2 hown2;rw [hyes1.2] at f1;rw [huw2] at f2;exact Bool.noConfusion (f1.symm.trans f2)
theorem kG {x2 b r S} (h:Live2NF x2 b r S) (f:qN → qN) (hf:Function.Surjective f) :
  Live2NF (qC f x2) b r (S.image (qC f)):=by
 classical
 have h7:∀ a c,qC f a=qC f c → a=c:=fun a c e=>by
  apply qh;intro i;obtain ⟨j,rfl⟩:=hf i;have:=congrArg (bit j) e;rwa [qx,qx] at this
 have h6:∀ a,q7 a → q7 (qC f a):=fun a ha =>
  ⟨fun h0=>ha.1 (h7 _ _ (h0.trans (qh fun i=>by rw [qx,qp,qp]).symm)),
   fun h1=>ha.2 (h7 _ _ (h1.trans (qh fun i=>by rw [qx,qB,qB]).symm))⟩
 have h8:∀ d a c,qC f (bin d a c)=bin d (qC f a) (qC f c):=fun d a c =>
  qh fun i=>by rw [qx,qE,qE,qx,qx]
 have h5:∀ a,qC f (qa a)=qa (qC f a):=fun a =>
  qh fun i=>by rw [qx,qo,qo,qx]
 have h9:∀ {v:qn} {T:Finset qn},v∉T → qC f v∉T.image (qC f):=fun hv hm=>by
  obtain ⟨_,hx,he⟩:=Finset.mem_image.mp hm;exact hv (h7 _ _ he▸hx)
 induction h with
 | stop hp=>rw [Finset.image_singleton];exact Live2NF.stop (h6 _ hp)
 | stopNot hp=>rw [Finset.image_singleton,h5];exact Live2NF.stopNot (h6 _ hp)
 | @binary _ _ _ a c d hd ha hc hac x1 _ ih =>
  rw [Finset.image_insert,Finset.image_insert];rw [Finset.image_insert,h8] at ih
  exact Live2NF.binary hd (h6 a ha) (h6 c hc) (fun e=>hac (h7 a c e))
    (by rw [← h8,← Finset.image_insert,← Finset.image_insert];exact h9 x1) ih
 | @fused1 _ _ U a c d kz hd ha hc hac hna x1 hnez _ ih =>
  rw [Finset.image_insert,Finset.image_insert]
  have y0:(qA kz (qa a) U).image (qC f)=qA kz (qa (qC f a)) (U.image (qC f)):=by
    cases kz <;> simp only [qA,qM2,↓reduceIte,Finset.image_insert,h5]
  rw [Finset.image_insert,h8,h5,y0] at ih
  exact Live2NF.fused1 hd (h6 a ha) (h6 c hc) (fun e=>hac (h7 a c e))
    (by rw [← h5,← Finset.image_insert,← Finset.image_insert];exact h9 hna)
    (by rw [← h5,← h8,← Finset.image_insert,← Finset.image_insert];exact h9 x1)
    (fun e=>hnez (h7 _ _ (by rw [h8,h5];exact e))) ih
 | @fused2 _ _ _ a c d kz1 kz2 hd ha hc hac hkz hna hnc x1 hne1 hne2 _ ih =>
  rw [Finset.image_insert,Finset.image_insert]
  have y0:∀ U:Finset qn,(qA kz1 (qa a) (qA kz2 (qa c) U)).image (qC f) =
     qA kz1 (qa (qC f a)) (qA kz2 (qa (qC f c)) (U.image (qC f))):=fun U=>by
    cases kz1 <;> cases kz2 <;> simp only [qA,qM2,↓reduceIte,Finset.image_insert,h5]
  rw [Finset.image_insert,h8,h5,h5,y0] at ih
  exact Live2NF.fused2 hd (h6 a ha) (h6 c hc) (fun e=>hac (h7 a c e)) hkz
    (by rw [← h5,← Finset.image_insert,← Finset.image_insert];exact h9 hna)
    (by rw [← h5,← Finset.image_insert,← Finset.image_insert];exact h9 hnc)
    (by rw [← h5,← h5,← h8,← Finset.image_insert,← Finset.image_insert];exact h9 x1)
    (fun e=>hne1 (h7 _ _ (by rw [h8,h5,h5];exact e)))
    (fun e=>hne2 (h7 _ _ (by rw [h8,h5,h5];exact e))) ih
theorem kQ {T b r} (l:List Nat) (hT:zo T l=true) (s:List Nat)
  (h:q8 (W T) b r ((s.map (j3 l)).map W).toFinset) : q8 (W T) b r (s.map W).toFinset:=by
 simp only [zo,qM8,List.all_eq_true,Nat.blt_eq] at hT
 have hp:∀ (l:List Nat),(∀ i∈l,i<5) → ∀ (T:Nat) (s:List Nat),
   q8 (W (j3 l T)) b r ((s.map (j3 l)).map W).toFinset → q8 (W T) b r (s.map W).toFinset:=by
  intro l;induction l with
  | nil=>intro _ _ s hs;rw [show s.map (j3 [])=s from List.map_id s] at hs;exact hs
  | cons i l ih =>
   intro hl T s h;have hi:=hl i (List.mem_cons_self ..)
   have hs':q8 (W (jL i T)) b r ((s.map (jL i)).map W).toFinset:=by
    apply ih (fun j hj=>hl j (qM1 _ hj)) (jL i T) (s.map (jL i));have e1:(s.map (jL i)).map (j3 l)=s.map (j3 (i :: l)):=by rw [List.map_map];rfl
    rw [e1];exact h
   intro b' r' hb' hr' run;have r2:=kG run (xF i) (fun x=>⟨xF i x,(vK ⟨i,hi⟩ x).2⟩);rw [← za i hi T] at r2;refine hs' b' r' hb' hr' ?_
   have e:((s.map (jL i)).map W).toFinset=(s.map W).toFinset.image (qC (xF i)):=by
    ext v;simp only [qMi,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,za i hi]
   exact e▸r2
 apply hp l hT.1 T s;rw [qM3 hT.2];exact h
def jh (T b r:Nat) (ws:List (List Nat)) : Prop:=
 ∀ s∈ws,(∀ w∈s,w<2^64)∧(s.map W).Nodup∧q8 (W T) b r (s.map W).toFinset
theorem Level2N_nil (T b r:Nat) : jh T b r []:=fun _ h=>False.elim (List.not_mem_nil h)
theorem Level2N_append {T b r W1 W2} (h1:jh T b r W1) (h2:jh T b r W2) : jh T b r (W1++W2):=
 fun s hs=>(List.mem_append.mp hs).elim (h1 s) (h2 s)
structure W2N where
 w:Nat
 u:Nat
 v:Nat
 kT:Nat
 kM:Nat
 m0:Nat
 m1:Nat
 m2:Nat
 m3:Nat
 dm:Nat
def W2N.to4 (x:W2N) : Q4:=(x.w,x.u,x.v,x.kT)
def xP (r h6 f h5 h7 h8:Nat) (PM QM:List Nat) (CB:List (Nat×Q4)) (w:Nat) : W2N:=
 let uw:=jF h6 f w PM
 let vw:=Nat.mul (qH w QM) h5
 let kwT:=Nat.xor uw vw
 let kwM:=Nat.land uw (Nat.sub h7 vw)
 if Nat.beq r 0 then ⟨w,uw,vw,kwT,kwM,0,0,0,0,0⟩
 else
  let (m0,m1,m2,m3):=qD w CB (0,0,0,0)
  ⟨w,uw,vw,kwT,kwM,m0,m1,m2,m3,j9 h8 m0 m1 m2 m3⟩
def q0p (l:List W2N) : List Q4:=l.map W2N.to4
def vi:List W2N → List Q4
 | []=>[(0,0,0,0)]
 | x :: xs=>match vi xs with
  | []=>[(x.kT,0,x.kM,x.dm)]
  | (oT,dT,oM,dm) :: rest =>
   (Nat.lor x.kT oT,Nat.lor dT (Nat.land x.kT oT),Nat.lor x.kM oM,Nat.lor x.dm dm) :: (oT,dT,oM,dm) :: rest
def xn (b n0 nl:Nat) (cuts:List (List jf)) (perms:List (List Nat)) (nx:List (List (List Nat)))
  (rest:List Nat) (a c z:Nat) (ka kb:Bool) (h:Nat) : Bool:=
 bif Nat.blt h n0 then
  match vB cuts h with | some cut=>z8 true b rest a c z ka kb cut | none=>false
 else
  let d:=Nat.sub h n0
  match nth perms (Nat.div d nl),vB nx (Nat.mod d nl) with
  | some l,some s =>
   let kd:=qJ rest a c z ka kb
   Nat.beq kd.length s.length &&
   (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (j3 l w) s))
  | _,_=>false
def ve (b f h6 h9 h7 n0 nl:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (h5 h8:List Nat) (prefWI bsWI:List Q4)
  (a c z uz y0 ua y2 uc y1 x1 y3 x2 oT oM dm:Nat) (ka kb:Bool) (hs:List Nat) : Option (List Nat):=
 bif !(Nat.beq oT h6) then some hs
 else bif Nat.beq f 0&&!(Nat.beq oM h6) then some hs
 else bif Nat.beq f 1&&!(Nat.beq dm h9) then some hs
 else bif jz true b h7 oT x1 y3 x2 y0 uz ua y2 uc y1 ka kb prefWI bsWI then some hs
 else match hs with
  | h :: hs'=>bif xn b n0 nl cuts perms nx (h5++h8) a c z ka kb h then some hs' else none
  | []=>none
def jA (b r h8 h9 f n0 nl:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (h5 h7:List Nat) (prefWI bsWI:List Q4)
  (a c z uz y1 z0 z1 ua x2 y6 y8 uc x1 y5 y7 y0 y4 y9 z2:Nat) (hs:List Nat) : Option (List Nat):=
 let h6:=Nat.lor y0 y1;let y2:=Nat.lor y9 z0;let y3:=Nat.lor z2 z1
 let h1:=bif Nat.blt b (Nat.add f 2) then some hs
  else ve b r h8 h9 f n0 nl cuts perms nx h5 h7 prefWI bsWI
   a c z uz y1 ua x2 uc x1 y0 y4 h6 (Nat.lor (Nat.lor h6 x2) x1) (Nat.lor (Nat.lor y2 y6) y5) (Nat.lor (Nat.lor y3 y8) y7) true true hs
 match h1 with
 | none=>none
 | some hs1 =>
  let h2:=bif Nat.blt b (Nat.add f 1) then some hs1
   else ve b r h8 h9 f n0 nl cuts perms nx h5 h7 prefWI bsWI
    a c z uz y1 ua x2 uc x1 y0 y4 h6 (Nat.lor h6 x2) (Nat.lor y2 y6) (Nat.lor y3 y8) true false hs1
  match h2 with
  | none=>none
  | some hs2 =>
   let h3:=bif Nat.blt b (Nat.add f 1) then some hs2
    else ve b r h8 h9 f n0 nl cuts perms nx h5 h7 prefWI bsWI
     a c z uz y1 ua x2 uc x1 y0 y4 h6 (Nat.lor h6 x1) (Nat.lor y2 y5) (Nat.lor y3 y7) false true hs2
   match h3 with
   | none=>none
   | some hs3 =>
    bif Nat.blt b f then some hs3
    else ve b r h8 h9 f n0 nl cuts perms nx h5 h7 prefWI bsWI
     a c z uz y1 ua x2 uc x1 y0 y4 h6 h6 y2 y3 false false hs3
def jP (b r h5 h6 h7 n0 nl:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nx:List (List (List Nat)))
  (f y4:List Nat) (prefWI bsWI:List Q4)
  (a c z uz y6 h9 y2 ua y8 x2 y1 uc y7 x1 y0 y5 y9 h8 y3:Nat) (hs:List Nat) : Option (List Nat):=
 bif Nat.beq r 0&&!(Nat.beq (Nat.lor (Nat.lor (Nat.lor h8 h9) x2) x1) h5)
   || Nat.beq r 1&&!(Nat.beq (Nat.lor (Nat.lor (Nat.lor y3 y2) y1) y0) h6) then some hs
 else jA b r h5 h6 h7 n0 nl cuts perms nx f y4 prefWI bsWI
  a c z uz y6 h9 y2 ua y8 x2 y1 uc y7 x1 y0 y5 y9 h8 y3 hs
def z5 (h5 h6 f:Nat) (x:W2N) : W2N:=
 let u:=Nat.sub h6 x.u
 let v:=Nat.sub h6 x.v
 let kM:=bif Nat.beq h5 0 then Nat.land u x.v else 0
 bif Nat.beq h5 1 then
  let m0:=Nat.sub f x.m0;let m1:=Nat.sub f x.m1
  let m2:=Nat.sub f x.m2;let m3:=Nat.sub f x.m3
  ⟨Nat.xor x.w full,u,v,x.kT,kM,m0,m1,m2,m3,j9 f m0 m1 m2 m3⟩
 else ⟨Nat.xor x.w full,u,v,x.kT,kM,0,0,0,0,0⟩
def k3 (b r h5 h6 h7 n0 nlB:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxB:List (List (List Nat))) (allWs:List Nat)
  (f h8:List Nat) (prefWI bsWI:List Q4)
  (xa xc:W2N) (h9 y2 x1 y1:Nat) (hs:List Nat) : Option (List Nat):=
 let w0:=Nat.land xa.w xc.w
 let h0:=if Nat.beq w0 0||Nat.beq w0 full||mem1 w0 allWs then some hs
  else
   let u0:=Nat.land xa.u xc.u;let v0:=Nat.land xa.v xc.v
   let y0:=bif Nat.beq r 0 then Nat.land u0 (Nat.sub h5 v0) else 0
   let y3:=bif Nat.beq r 1 then j9 h6 (Nat.land xa.m0 xc.m0) (Nat.land xa.m1 xc.m1) (Nat.land xa.m2 xc.m2) (Nat.land xa.m3 xc.m3) else 0
   jP b r h5 h6 h7 n0 nlB cuts perms nxB f h8 prefWI bsWI
    xa.w xc.w w0 u0 (Nat.xor u0 v0) y0 y3 xa.u xa.kT xa.kM xa.dm xc.u xc.kT xc.kM xc.dm h9 y2 x1 y1 hs
 match h0 with
 | none=>none
 | some hs1 =>
  let w1:=Nat.lor xa.w xc.w
  bif Nat.beq w1 0||Nat.beq w1 full||mem1 w1 allWs then some hs1
  else
   let u1:=Nat.lor xa.u xc.u;let v1:=Nat.lor xa.v xc.v
   let x2:=bif Nat.beq r 0 then Nat.land u1 (Nat.sub h5 v1) else 0
   let dm1:=bif Nat.beq r 1 then j9 h6 (Nat.lor xa.m0 xc.m0) (Nat.lor xa.m1 xc.m1) (Nat.lor xa.m2 xc.m2) (Nat.lor xa.m3 xc.m3) else 0
   jP b r h5 h6 h7 n0 nlB cuts perms nxB f h8 prefWI bsWI
    xa.w xc.w w1 u1 (Nat.xor u1 v1) x2 dm1 xa.u xa.kT xa.kM xa.dm xc.u xc.kT xc.kM xc.dm h9 y2 x1 y1 hs1
def vo (b f h8 h9 h6 n0 nlR1:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxR1:List (List (List Nat))) (allWs:List Nat)
  (h5 h7:List Nat) (prefWI bsWI:List Q4)
  (xa xc xz:W2N) (w uw vw kwM dmw x1 y1 x2 y0:Nat) (hs:List Nat) : Option (List Nat):=
 bif Nat.beq w 0||Nat.beq w full||Nat.beq w xz.w||mem1 w allWs then some hs
 else
  let kwT:=Nat.xor uw vw
  match jP b f h8 h9 h6 n0 nlR1 cuts perms nxR1 h5 h7 prefWI bsWI
    xa.w xc.w w uw kwT kwM dmw xa.u xa.kT xa.kM xa.dm xc.u xc.kT xc.kM xc.dm x1 y1 x2 y0 hs with
  | none=>none
  | some hs1 =>
   bif Nat.blt b (Nat.add h6 1) then some hs1
   else
    jP b f h8 h9 (Nat.add h6 1) n0 nlR1 cuts perms nxR1
     (xz.w :: h5) h7 (xz.to4 :: prefWI) bsWI
     xa.w xc.w w uw kwT kwM dmw xa.u xa.kT xa.kM xa.dm xc.u xc.kT xc.kM xc.dm
     (Nat.lor x1 xz.kT) (Nat.lor y1 (Nat.land x1 xz.kT)) (Nat.lor x2 xz.kM) (Nat.lor y0 xz.dm) hs1
def zd (b f h5 h6 h8 n0 nlR1:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxR1:List (List (List Nat))) (allWs:List Nat)
  (h7 h9:List Nat) (prefWI bsWI:List Q4)
  (xa xc:W2N) (x1 y1 x2 y0:Nat) (hs:List Nat) : Option (List Nat):=
 let zw:=Nat.xor xa.w full
 bif mem1 zw allWs then some hs
 else
  let xz:=z5 f h5 h6 xa
  let u0:=Nat.land xz.u xc.u;let v0:=Nat.land xz.v xc.v
  let km0:=bif Nat.beq f 0 then Nat.land u0 (Nat.sub h5 v0) else 0
  let y2:=bif Nat.beq f 1 then j9 h6 (Nat.land xz.m0 xc.m0) (Nat.land xz.m1 xc.m1) (Nat.land xz.m2 xc.m2) (Nat.land xz.m3 xc.m3) else 0
  match vo b f h5 h6 h8 n0 nlR1 cuts perms nxR1 allWs h7 h9 prefWI bsWI
    xa xc xz (Nat.land zw xc.w) u0 v0 km0 y2 x1 y1 x2 y0 hs with
  | none=>none
  | some hs1 =>
   let u1:=Nat.lor xz.u xc.u;let v1:=Nat.lor xz.v xc.v
   let km1:=bif Nat.beq f 0 then Nat.land u1 (Nat.sub h5 v1) else 0
   let dm1:=bif Nat.beq f 1 then j9 h6 (Nat.lor xz.m0 xc.m0) (Nat.lor xz.m1 xc.m1) (Nat.lor xz.m2 xc.m2) (Nat.lor xz.m3 xc.m3) else 0
   vo b f h5 h6 h8 n0 nlR1 cuts perms nxR1 allWs h7 h9 prefWI bsWI
    xa xc xz (Nat.lor zw xc.w) u1 v1 km1 dm1 x1 y1 x2 y0 hs1
def vp (b h7 h8 h5 n0 nlR2:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxR2:List (List (List Nat))) (allWs:List Nat)
  (f h6:List Nat) (prefWI bsWI:List Q4)
  (xa xc xz1 xz2:W2N) (w uw vw kwM h9 x2 x1 y0:Nat) (hs:List Nat) : Option (List Nat):=
 bif Nat.beq w 0||Nat.beq w full||Nat.beq w xz1.w||Nat.beq w xz2.w||mem1 w allWs then some hs
 else
  let kwT:=Nat.xor uw vw
  let o1:=Nat.lor h9 xz1.kT;let d1:=Nat.lor x2 (Nat.land h9 xz1.kT);let m1:=Nat.lor x1 xz1.kM
  match jP b 0 h7 h8 (Nat.add h5 1) n0 nlR2 cuts perms nxR2
    (xz1.w :: f) h6 (xz1.to4 :: prefWI) bsWI
    xa.w xc.w w uw kwT kwM 0 xa.u xa.kT xa.kM 0 xc.u xc.kT xc.kM 0 o1 d1 m1 0 hs with
  | none=>none
  | some hs1 =>
   let o2:=Nat.lor h9 xz2.kT;let d2:=Nat.lor x2 (Nat.land h9 xz2.kT);let m2:=Nat.lor x1 xz2.kM
   match jP b 0 h7 h8 (Nat.add h5 1) n0 nlR2 cuts perms nxR2
     (xz2.w :: f) h6 (xz2.to4 :: prefWI) bsWI
     xa.w xc.w w uw kwT kwM 0 xa.u xa.kT xa.kM 0 xc.u xc.kT xc.kM 0 o2 d2 m2 0 hs1 with
   | none=>none
   | some hs2 =>
    bif Nat.blt b (Nat.add h5 2) then some hs2
    else
     jP b 0 h7 h8 (Nat.add h5 2) n0 nlR2 cuts perms nxR2
      (xz1.w :: xz2.w :: f) h6 (xz1.to4 :: xz2.to4 :: prefWI) bsWI
      xa.w xc.w w uw kwT kwM 0 xa.u xa.kT xa.kM 0 xc.u xc.kT xc.kM 0
      (Nat.lor o2 xz1.kT) (Nat.lor d2 (Nat.land o2 xz1.kT)) (Nat.lor m2 xz1.kM) 0 hs2
def zx (b f h6 h7 n0 nlR2:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxR2:List (List (List Nat))) (allWs:List Nat)
  (h5 h8:List Nat) (prefWI bsWI:List Q4)
  (xa xc:W2N) (h9 y0 x1 x2:Nat) (hs:List Nat) : Option (List Nat):=
 let z1w:=Nat.xor xa.w full;let z2w:=Nat.xor xc.w full
 bif mem1 z1w allWs||mem1 z2w allWs then some hs
 else
  let xz1:=z5 0 f h6 xa;let xz2:=z5 0 f h6 xc
  let u0:=Nat.land xz1.u xz2.u;let v0:=Nat.land xz1.v xz2.v
  let km0:=Nat.land u0 (Nat.sub f v0)
  match vp b f h6 h7 n0 nlR2 cuts perms nxR2 allWs h5 h8 prefWI bsWI
    xa xc xz1 xz2 (Nat.land z1w z2w) u0 v0 km0 h9 y0 x1 x2 hs with
  | none=>none
  | some hs1 =>
   let u1:=Nat.lor xz1.u xz2.u;let v1:=Nat.lor xz1.v xz2.v
   let km1:=Nat.land u1 (Nat.sub f v1)
   vp b f h6 h7 n0 nlR2 cuts perms nxR2 allWs h5 h8 prefWI bsWI
    xa xc xz1 xz2 (Nat.lor z1w z2w) u1 v1 km1 h9 y0 x1 x2 hs1
def jI (b r h7 h8 h5 n0 nlB nlR1 nlR2:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxB nxR1 nxR2:List (List (List Nat))) (allWs:List Nat)
  (f h6:List Nat) (prefWI bsWI:List Q4)
  (xa xc:W2N) (h9 y0 x1 x2:Nat) (hs:List Nat) : Option (List Nat):=
 match k3 b r h7 h8 h5 n0 nlB cuts perms nxB allWs f h6 prefWI bsWI xa xc h9 y0 x1 x2 hs with
 | none=>none
 | some hs1 =>
  bif Nat.beq r 0 then some hs1
  else
   let r1:=Nat.sub r 1
   match zd b r1 h7 h8 h5 n0 nlR1 cuts perms nxR1 allWs f h6 prefWI bsWI xa xc h9 y0 x1 x2 hs1 with
   | none=>none
   | some hs2 =>
    match zd b r1 h7 h8 h5 n0 nlR1 cuts perms nxR1 allWs f h6 prefWI bsWI xc xa h9 y0 x1 x2 hs2 with
    | none=>none
    | some hs3 =>
     bif Nat.beq r 2&&!(Nat.blt b (Nat.add h5 1)) then
      zx b h7 h8 h5 n0 nlR2 cuts perms nxR2 allWs f h6 prefWI bsWI xa xc h9 y0 x1 x2 hs3
     else some hs3
def kH (b r h6 h7 h5 n0 nlB nlR1 nlR2:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxB nxR1 nxR2:List (List (List Nat))) (allWs:List Nat)
  (xa:W2N) (f:List Nat) (prefWI:List Q4) (pOT pDT pOM pDM:Nat) :
  List W2N → List Q4 → List Nat → Option (List Nat)
 | [],_,hs=>some hs
 | xc :: xs,_ :: sfs,hs =>
  let sf:=match sfs with | y :: _=>y | []=>(0,0,0,0)
  match jI b r h6 h7 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 allWs f (xs.map W2N.w) prefWI (q0p xs) xa xc
    (Nat.lor pOT sf.1) (Nat.lor (Nat.lor pDT sf.2.1) (Nat.land pOT sf.1)) (Nat.lor pOM sf.2.2.1) (Nat.lor pDM sf.2.2.2) hs with
  | none=>none
  | some hs1 =>
   kH b r h6 h7 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 allWs xa (xc.w :: f) (xc.to4 :: prefWI)
    (Nat.lor pOT xc.kT) (Nat.lor pDT (Nat.land pOT xc.kT)) (Nat.lor pOM xc.kM) (Nat.lor pDM xc.dm) xs sfs hs1
 | _,[],hs=>some hs
def xo (b r h6 h7 h5 n0 nlB nlR1 nlR2:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxB nxR1 nxR2:List (List (List Nat))) (allWs:List Nat)
  (f:List Nat) (prefWI:List Q4) (pOT pDT pOM pDM:Nat) :
  List W2N → List Q4 → List Nat → Option (List Nat)
 | [],_,hs=>some hs
 | xa :: xs,_ :: sfs,hs =>
  match kH b r h6 h7 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 allWs xa f prefWI pOT pDT pOM pDM xs sfs hs with
  | none=>none
  | some hs1 =>
   xo b r h6 h7 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 allWs (xa.w :: f) (xa.to4 :: prefWI)
    (Nat.lor pOT xa.kT) (Nat.lor pDT (Nat.land pOT xa.kT)) (Nat.lor pOM xa.kM) (Nat.lor pDM xa.dm) xs sfs hs1
 | _,[],hs=>some hs
def q0b (T b r n0 nlB nlR1 nlR2 h8 h6 h7 f h5:Nat) (PM QM:List Nat)
  (CB:List (Nat×Q4)) (cuts:List (List jf)) (perms:List (List Nat))
  (nxB nxR1 nxR2:List (List (List Nat))) (s hs:List Nat) : Option (List Nat):=
 if !(asc s&&!(mem1 T s)&&(Nat.beq r 0||!(mem1 (Nat.xor T full) s))) then none
 else bif Nat.beq b 0 then some hs
 else
  let wis:=s.map (xP r h8 h6 h7 f h5 PM QM CB)
  let sfs:=vi wis
  xo (Nat.sub b 1) r f h5 (Nat.sub s.length 2) n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s [] [] 0 0 0 0 wis sfs hs
def vq (T b r n0 nlB nlR1 nlR2 h6 f h5 h7 h8:Nat) (PM QM:List Nat)
  (CB:List (Nat×Q4)) (cuts:List (List jf)) (perms:List (List Nat))
  (nxB nxR1 nxR2:List (List (List Nat))) : List (List Nat) → List Nat → Bool
 | [],_=>true
 | s :: rest,hs =>
  match q0b T b r n0 nlB nlR1 nlR2 h6 f h5 h7 h8 PM QM CB cuts perms nxB nxR1 nxR2 s hs with
  | none=>false
  | some hs'=>vq T b r n0 nlB nlR1 nlR2 h6 f h5 h7 h8 PM QM CB cuts perms nxB nxR1 nxR2 rest hs'
abbrev Tabs2N:=List jf×List (List Nat)×List Nat×List Nat×List Q4
def Tabs2N.cuts (t:Tabs2N) : List jf:=t.1
def Tabs2N.perms (t:Tabs2N) : List (List Nat):=t.2.1
def Tabs2N.mts (t:Tabs2N) : List Nat:=t.2.2.1
def Tabs2N.xts (t:Tabs2N) : List Nat:=t.2.2.2.1
def Tabs2N.chains (t:Tabs2N) : List Q4:=t.2.2.2.2
def Tabs2NP (R:List Nat) (T Tp:Nat) (t:Tabs2N) : Prop:=
 Tp=plainOf T∧(∀ c∈t.cuts,q03 true R Tp c)∧t.perms.all (zo T)=true ∧
 t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true ∧
 t.xts.all (fun n=>Nat.blt n 64&&!(T.testBit n))=true∧vM T t.chains=true
def zQ (T Tp:Nat) (t:Tabs2N) : Bool:=
 Nat.beq (plainOf T) Tp&&t.perms.all (zo T) &&
 t.mts.all (fun p=>Nat.blt p 64&&tbF T p) &&
 t.xts.all (fun n=>Nat.blt n 64&&!(tbF T n))&&vM T t.chains
theorem mkTabs2NP {R T Tp t} (hc:∀ c∈t.cuts,q03 true R Tp c) (h:zQ T Tp t=true) :
  Tabs2NP R T Tp t:=by
 simp only [zQ,xX,qM8] at h;exact ⟨(qM3 h.1.1.1.1).symm,hc,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
def jo (r:Nat) (P Q:List Nat) (D:List Q4) (x:W2N) : Prop:=
 qX true P Q x.to4∧qi false P Q x.kM [x.w] ∧
 (r≠0 →
  x.m0<2^D.length∧x.m1<2^D.length∧x.m2<2^D.length∧x.m3<2^D.length ∧
  (∀ j (_hj:j<D.length),
   x.m0.testBit j=x.w.testBit D[j].1∧x.m1.testBit j=x.w.testBit D[j].2.1 ∧
   x.m2.testBit j=x.w.testBit D[j].2.2.1∧x.m3.testBit j=x.w.testBit D[j].2.2.2) ∧
  qY D x.dm [x.w])
private lemma qK {P Q:List Nat} {z uz vz kz:Nat} (hwi:qX true P Q (z,uz,vz,kz)) :
  qi false P Q (Nat.land uz (Nat.sub (2^(P.length*Q.length) - 1) vz)) [z]:=by
 refine ⟨Nat.and_lt_two_pow _ qy,fun i j hi hj w hw hm=>?_⟩;rw [List.mem_singleton.mp hw];simp only [qM2,↓reduceIte]
 have hlt:i*Q.length+j<P.length*Q.length:=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ hi)
 have h1:=hwi.2.2.2.2 i j hi hj;simp only [↓reduceIte] at h1;rw [qk,qv hwi.2.1 hlt,h1.1,h1.2.1] at hm;cases hz1:z.testBit P[i] <;> cases hz2:z.testBit Q[j] <;> simp_all
theorem q13 {T:Nat} (r:Nat) (P Q:List Nat) (D:List Q4) (hD:vM T D=true) {w:Nat} (hw:w<2^64) :
   jo r P Q D (xP r (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length)
    (mkRep Q.length P.length) (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1)
    (Nat.sub (Nat.pow 2 D.length) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) (buildCB D) w):=by
 have hwi:=q0k true P Q hw;dsimp only [Bool.cond_true] at hwi;have hkm:=qK hwi;unfold xP;cases hr0:Nat.beq r 0
 · simp only [qM2,↓reduceIte]
   have hlt:=zj w D;have htb:=zk (w:=w) hD;exact ⟨hwi,hkm,fun _=>⟨hlt.1,hlt.2.1,hlt.2.2.1,hlt.2.2.2,htb,vd hlt htb⟩⟩
 · simp only [↓reduceIte];exact ⟨hwi,hkm,fun hne=>absurd (qM3 hr0) hne⟩
theorem zy {r:Nat} {P Q:List Nat} {D:List Q4} :
  ∀ (ws:List W2N),(∀ x∈ws,jo r P Q D x) →
  ∃ sf rest,vi ws=sf :: rest ∧
   qI true P Q sf.1 sf.2.1 (q0p ws) ∧
   qi false P Q sf.2.2.1 (ws.map W2N.w) ∧
   (r≠0 → qY D sf.2.2.2 (ws.map W2N.w))
 | [],_=>⟨(0,0,0,0),[],rfl,zb true P Q,kt false P Q,fun _=>x5 D⟩
 | x :: xs,hws=>by
  have hx:=hws x (List.mem_cons_self ..)
  obtain ⟨sf,rest,heq,hex,hkm,hdm⟩:=zy xs fun y hy=>hws y (qM1 _ hy)
  exact ⟨(Nat.lor x.kT sf.1,Nat.lor sf.2.1 (Nat.land x.kT sf.1),Nat.lor x.kM sf.2.2.1,Nat.lor x.dm sf.2.2.2),
   sf :: rest,by unfold vi;rw [heq],zv hx.1 hex,qe hx.2.1 hkm,fun hr=>qM (hx.2.2 hr).2.2.2.2.2 (hdm hr)⟩
private lemma x6 {r pOT pDT pOM pDM:Nat} {P Q:List Nat} {D:List Q4}
   {f:List Nat} {prefWI:List Q4} {x:W2N}
   (hpw:f=prefWI.map Prod.fst) (hx:jo r P Q D x)
   (hexP:qI true P Q pOT pDT prefWI) (hkmP:qi false P Q pOM f) (hdmP:r≠0 → qY D pDM f) :
   (x.w :: f=(x.to4 :: prefWI).map Prod.fst) ∧
   qI true P Q (Nat.lor pOT x.kT) (Nat.lor pDT (Nat.land pOT x.kT)) (x.to4 :: prefWI) ∧
   qi false P Q (Nat.lor pOM x.kM) (x.w :: f) ∧
   (r≠0 → qY D (Nat.lor pDM x.dm) (x.w :: f)):=
 ⟨by rw [List.map_cons,hpw];rfl,ql hx.1 hexP,
  (show Nat.lor x.kM pOM=Nat.lor pOM x.kM from Nat.or_comm _ _)▸qe hx.2.1 hkmP,
  fun hr=>(show Nat.lor x.dm pDM=Nat.lor pDM x.dm from Nat.or_comm _ _)▸qM (hx.2.2 hr).2.2.2.2.2 (hdmP hr)⟩
theorem xp {R:List Nat} {T Tp b r:Nat} {t:Tabs2N} {next:List (List Nat)} {rest:List Nat} {a c z:Nat} {ka kb:Bool} {h:Nat}
   (ht:Tabs2NP R T Tp t) (hn:∀ s∈next,q8 (W T) b r (s.map W).toFinset)
   (hz_kind:kF a c z)
   (nk:(qt rest a c z ka kb).Nodup)
   (hi:xn b t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a c z ka kb h=true) :
   q8 (W T) b r (qt rest a c z ka kb).toFinset:=by
 unfold xn at hi;cases h1:Nat.blt h t.cuts.length
 · rw [h1,Bool.cond_false] at hi;dsimp only at hi
   cases hp1:nth t.perms (Nat.div (Nat.sub h t.cuts.length) next.length) with
   | none=>rw [hp1] at hi;cases hi
   | some l =>
    cases hn1:vB (toC16 next) (Nat.mod (Nat.sub h t.cuts.length) next.length) with
    | none=>rw [hp1,hn1] at hi;cases hi
    | some s =>
     rw [hp1,hn1] at hi;simp only [qM8] at hi;obtain ⟨h6,hall0⟩:=hi
     have hall:∀ x∈qJ rest a c z ka kb,mem1 (j3 l x) s=true:=by
      cases hel:l.isEmpty
      · rwa [hel,Bool.cond_false,List.all_eq_true] at hall0
      · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
        cases l with | nil=>exact hall0 | cons _ _=>cases hel
     have hsym:=List.all_eq_true.mp ht.2.2.1 l (zG hp1);have hlt5:∀ j∈l,j<5:=by simp only [zo,qM8,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
     rw [← jk];apply kQ l hsym
     have h5:(((qJ rest a c z ka kb).map (j3 l)).map W).toFinset⊆(s.map W).toFinset:=fun v hv=>by
      obtain ⟨_,hy,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv);obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy;obtain ⟨y,hy,he⟩:=List.any_eq_true.mp (hall x hx);exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,by rw [qM3 he]⟩)
     have ndp:(((qJ rest a c z ka kb).map (j3 l)).map W).Nodup:=by
      have hgen:∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (j3 l)).map W).Nodup:=by
        intro kr;induction kr with
        | nil=>intro _;exact List.nodup_nil
        | cons x xs ih =>
         intro hd;simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,zX l hlt5 he⟩,ih hd.2⟩
      exact hgen _ (vy nk)
     have f:(s.map W).toFinset.card≤(((qJ rest a c z ka kb).map (j3 l)).map W).toFinset.card:=by
      rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,qM3 h6];exact (List.toFinset_card_le (s.map W)).trans (by rw [List.length_map])
     rw [Finset.eq_of_subset_of_card_le h5 f];exact hn s (vC hn1)
 · rw [h1,Bool.cond_true] at hi
   cases hg:vB (toC16 t.cuts) h with
   | none=>rw [hg] at hi;cases hi
   | some q=>rw [hg] at hi;exact jN (xO ht.1 (ht.2.1 q (vC hg)) hz_kind nk hi)
theorem k4 {R:List Nat} {t:Tabs2N} {T Tp b r h6 o oR dR o0 a c z uz kz ua h8 uc h7:Nat} {ka kb:Bool}
   {f h5:List Nat} {prefWI bsWI kidWI:List Q4}
   (ht:Tabs2NP R T Tp t) (nd:(qt (f++h5) a c z ka kb).Nodup) (rlen_eq:h6=(f++h5).length)
   (hex:qI true t.mts t.xts o (kv oR dR o0 kz h8 h7 ka kb) kidWI)
   (hfin:((kidWI.map Prod.fst).map W).toFinset=(qt (f++h5) a c z ka kb).toFinset)
   (hz_m:∃ vz,(z,uz,vz,kz)∈kidWI) (ha_m:ka=true → ∃ va,(a,ua,va,h8)∈kidWI)
   (hc_m:kb=true → ∃ vc,(c,uc,vc,h7)∈kidWI)
   (hp_m:∀ x∈prefWI,x∈kidWI) (hs_m:∀ x∈bsWI,x∈kidWI)
   (h:jz true b h6 o oR dR o0 kz uz ua h8 uc h7 ka kb prefWI bsWI=true) :
   jd (W T) b r (qt (f++h5) a c z ka kb).toFinset:=by
 simp only [jz,Bool.not_true,Bool.false_or] at h;cases hlen_b:Nat.beq b (Nat.add h6 (Nat.add (bl ka) (bl kb)))
 · simp only [hlen_b,Bool.not_false,↓reduceIte] at h;cases h
 · simp only [hlen_b,Bool.not_true,qM2,↓reduceIte] at h
   have hkeq:b=(f++h5).length+(bl ka+bl kb):=rlen_eq▸qM3 hlen_b
   have hkid_len:(qJ (f++h5) a c z ka kb).length=b+1:=by
     cases ka <;> cases kb <;> simp only [qJ,bl,Bool.cond_true,Bool.cond_false,List.length_cons] at hkeq ⊢ <;> omega
   rw [← jk]
   have run1:∀ x∈kidWI,qW (Nat.xor o (kv oR dR o0 kz h8 h7 ka kb)) x.2.1 x.2.2.2=true →
      jd (W T) b r ((qJ (f++h5) a c z ka kb).map W).toFinset:=fun x hx hit =>
     z4 ht.2.2.2.1 ht.2.2.2.2.1 hex hx (vy nd) hkid_len (by rw [hfin,jk]) hit
   simp only [qMf,qM8] at h;rcases h with (((hz | ⟨hka,ha⟩) | ⟨hkb,hc⟩) | hp) | hs
   · obtain ⟨_,hzm⟩:=hz_m;exact run1 _ hzm hz
   · obtain ⟨_,ham⟩:=ha_m hka;exact run1 _ ham ha
   · obtain ⟨_,hcm⟩:=hc_m hkb;exact run1 _ hcm hc
   · obtain ⟨x,hx,hit⟩:=j8 hp;exact run1 x (hp_m x hx) hit
   · obtain ⟨x,hx,hit⟩:=j8 hs;exact run1 x (hs_m x hx) hit
theorem vN {R:List Nat} {T Tp b h5 h7 a c z uz h9 ua x2 uc x1 y0 y4 y1 oT oM dm:Nat}
   {t:Tabs2N} {next:List (List Nat)} {ka kb:Bool}
   {f h6 hs hs':List Nat} {prefWI bsWI kidWI:List Q4} {extraM extraD:List Nat}
   (ht:Tabs2NP R T Tp t) (hn:∀ sx∈next,q8 (W T) b h5 (sx.map W).toFinset)
   (hz_kind:kF a c z)
   (nk:(qt (f++h6) a c z ka kb).Nodup) (rlen_eq:h7=(f++h6).length)
   (hex:qI true t.mts t.xts oT (kv y0 y4 y1 h9 x2 x1 ka kb) kidWI)
   (hfinWI:((kidWI.map Prod.fst).map W).toFinset=(qt (f++h6) a c z ka kb).toFinset)
   (hz_m:∃ vz,(z,uz,vz,h9)∈kidWI) (ha_m:ka=true → ∃ va,(a,ua,va,x2)∈kidWI)
   (hc_m:kb=true → ∃ vc,(c,uc,vc,x1)∈kidWI)
   (hp_m:∀ x∈prefWI,x∈kidWI) (hs_m:∀ x∈bsWI,x∈kidWI)
   (y7:h5=0 → qi false t.mts t.xts oM ((f++h6)++extraM) ∧
     (((f++h6)++extraM).map W).toFinset=(qt (f++h6) a c z ka kb).toFinset)
   (hdm1:h5=1 → qY t.chains dm ((f++h6)++extraD) ∧
     (((f++h6)++extraD).map W).toFinset=(qt (f++h6) a c z ka kb).toFinset)
   (hbr:ve b h5 (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) h7
     t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
     f h6 prefWI bsWI a c z uz h9 ua x2 uc x1 y0 y4 y1 oT oM dm ka kb hs=some hs') :
   q8 (W T) b h5 (qt (f++h6) a c z ka kb).toFinset:=by
 have hP:∀ p∈t.mts,p<64∧T.testBit p=true:=fun p hp=>by
   have h:=List.all_eq_true.mp ht.2.2.2.1 p hp;simp only [qM8,Nat.blt_eq] at h;exact h
 have hQ:∀ q∈t.xts,q<64∧T.testBit q=false:=fun q hq=>by
   have h:=List.all_eq_true.mp ht.2.2.2.2.1 q hq;simp only [qM8,Nat.blt_eq,qMg] at h;exact h
 unfold ve at hbr;cases y6:Nat.beq oT (2^(t.mts.length*t.xts.length) - 1)
 · exact jN (hfinWI▸vG (Or.inl rfl) hP hQ (kf hex) y6)
 · simp only [y6,Bool.not_true,qM2,↓reduceIte] at hbr
   cases hr0:Nat.beq h5 0&&!(Nat.beq oM (2^(t.mts.length*t.xts.length) - 1))
   · simp only [hr0,qM2,↓reduceIte] at hbr
     cases hr1:Nat.beq h5 1&&!(Nat.beq dm (2^t.chains.length - 1))
     · simp only [hr1,qM2,↓reduceIte] at hbr
       cases h8:jz true b h7 oT y0 y4 y1 h9 uz ua x2 uc x1 ka kb prefWI bsWI
       · simp only [h8,qM2,↓reduceIte] at hbr
         cases hs with
         | nil=>cases hbr
         | cons h hs'' =>
          dsimp only at hbr;cases hi:xn b t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (f++h6) a c z ka kb h
          · rw [hi] at hbr;cases hbr
          · exact xp ht hn hz_kind nk hi
       · exact jN (k4 ht nk rlen_eq hex hfinWI hz_m ha_m hc_m hp_m hs_m h8)
     · simp only [qM8,qMg] at hr1
       obtain ⟨hdm,y3⟩:=hdm1 (qM3 hr1.1);exact jN (y3▸q0a ht.2.2.2.2.2 (by have:=qM3 hr1.1;omega) hdm hr1.2)
   · simp only [qM8,qMg] at hr0
     have y5:=qM3 hr0.1;obtain ⟨hkm,y2⟩:=y7 y5;exact jN (y2▸vG (Or.inr ⟨rfl,y5⟩) hP hQ hkm hr0.2)
private lemma q1i {T:Nat} {P Q:List Nat} {x:Q4}
  (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
  (hQ:Q.all (fun q=>Nat.blt q 64&&!(T.testBit q))=true)
  (hx:qX true P Q x) :
  qX true P Q (Nat.xor x.1 full,Nat.sub (2^(P.length*Q.length) - 1) x.2.1,
   Nat.sub (2^(P.length*Q.length) - 1) x.2.2.1,x.2.2.2) ∧
  qi false P Q (Nat.land (Nat.sub (2^(P.length*Q.length) - 1) x.2.1) x.2.2.1) [Nat.xor x.1 full]:=by
 have h5:∀ i (_:i<P.length),P[i]<64:=fun i hi=>by
  have h:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi);simp only [qM8,Nat.blt_eq] at h;exact h.1
 have f:∀ j (_:j<Q.length),Q[j]<64:=fun j hj=>by
  have h:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq] at h;exact h.1
 have hidx:∀ i j (_:i<P.length) (_:j<Q.length),i*Q.length+j<P.length*Q.length:=fun i j hi hj =>
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ hi)
 have hwi:qX true P Q (Nat.xor x.1 full,Nat.sub (2^(P.length*Q.length) - 1) x.2.1,
   Nat.sub (2^(P.length*Q.length) - 1) x.2.2.1,x.2.2.2):=by
  refine ⟨qy,qy,hx.2.2.1,Nat.xor_lt_two_pow hx.2.2.2.1 (by decide),fun i j hi hj=>?_⟩
  have h0:=hx.2.2.2.2 i j hi hj;simp only [↓reduceIte] at h0 ⊢
  rw [qv hx.1 (hidx i j hi hj),qv hx.2.1 (hidx i j hi hj),h0.1,h0.2.1,h0.2.2,
    qQ,qQ,qz _ (h5 i hi),qz _ (f j hj)]
  cases x.1.testBit P[i] <;> cases x.1.testBit Q[j] <;> simp
 refine ⟨hwi,Nat.and_lt_two_pow _ hx.2.1,fun i j hi hj w hw hm=>?_⟩;rw [List.mem_singleton.mp hw];simp only [qM2,↓reduceIte];have h0:=hx.2.2.2.2 i j hi hj;simp only [↓reduceIte] at h0;rw [qk,qv hx.1 (hidx i j hi hj),h0.1,h0.2.1] at hm;rw [qQ,qQ,qz _ (h5 i hi),qz _ (f j hj)]
 cases h1:x.1.testBit P[i] <;> cases h2:x.1.testBit Q[j] <;> simp_all
private lemma q24 {T:Nat} {D:List Q4} {a m0 m1 m2 m3:Nat}
  (hD:vM T D=true)
  (hm:m0<2^D.length∧m1<2^D.length∧m2<2^D.length∧m3<2^D.length)
  (htb:∀ j (_:j<D.length),
   m0.testBit j=a.testBit D[j].1∧m1.testBit j=a.testBit D[j].2.1 ∧
   m2.testBit j=a.testBit D[j].2.2.1∧m3.testBit j=a.testBit D[j].2.2.2) :
  qY D (j9 (2^D.length - 1) (Nat.sub (2^D.length - 1) m0) (Nat.sub (2^D.length - 1) m1)
   (Nat.sub (2^D.length - 1) m2) (Nat.sub (2^D.length - 1) m3)) [Nat.xor a full]:=by
 refine vd ⟨qy,qy,qy,qy⟩ fun j hj=>?_;have hDj:=List.all_eq_true.mp hD D[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq] at hDj;obtain ⟨e0,e1,e2,e3⟩:=htb j hj
 rw [qv hm.1 hj,qv hm.2.1 hj,qv hm.2.2.1 hj,qv hm.2.2.2 hj,
   e0,e1,e2,e3,qQ,qQ,qQ,qQ,
   qz _ hDj.1.1.1.1.1.1.1,qz _ hDj.1.1.1.1.1.1.2,
   qz _ hDj.1.1.1.1.1.2,qz _ hDj.1.1.1.1.2]
 exact ⟨by cases a.testBit D[j].1 <;> rfl,by cases a.testBit D[j].2.1 <;> rfl,
    by cases a.testBit D[j].2.2.1 <;> rfl,by cases a.testBit D[j].2.2.2 <;> rfl⟩
private lemma qU {a b:Nat} (h:b≤a) : Nat.blt a b=false:=by
 cases h':Nat.blt a b;rfl;rw [Nat.blt_eq] at h';omega
private theorem xq {b f h5 h7 h8 n0 nl:Nat} {cuts:List (List jf)}
  {perms:List (List Nat)} {nx:List (List (List Nat))} {h6 h9:List Nat} {prefWI bsWI:List Q4}
  {a c z uz y0 ua y2 uc y1 x1 y3 x2 oT oM dm:Nat} {ka kb:Bool} {hs:List Nat}
  (hr:f=0∨f=1)
  (hM:f=0 → Nat.beq oM h5=false) (hD:f=1 → Nat.beq dm h7=false) :
  ve b f h5 h7 h8 n0 nl cuts perms nx h6 h9 prefWI bsWI
    a c z uz y0 ua y2 uc y1 x1 y3 x2 oT oM dm ka kb hs=some hs:=by
 unfold ve;cases hT:Nat.beq oT h5 with
 | false=>rfl
 | true =>
  rcases hr with hr | hr
  · rw [hr,hM hr];rfl
  · rw [hr,hD hr];rfl
private theorem vO {x y K:Nat} (hlt:y<2^K)
  (f:∀ i,x.testBit i=true → y.testBit i=true) (hne:Nat.beq y (2^K - 1)=false) :
  Nat.beq x (2^K - 1)=false:=by
 cases hb:Nat.beq x (2^K - 1) with
 | true =>
  have hx:x=2^K - 1:=qM3 hb
  have hy:y=2^K - 1:=by
   apply Nat.eq_of_testBit_eq;intro idx;rw [Nat.testBit_two_pow_sub_one]
   by_cases hlt':idx<K
   · simp only [hlt', decide_true]
     have h1:x.testBit idx=true:=by simp only [hx,Nat.testBit_two_pow_sub_one,hlt', decide_true]
     exact f idx h1
   · simp only [hlt', decide_false]
     exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hy,Nat.beq_refl] at hne;exact Bool.noConfusion hne
 | false=>rfl
private theorem q29 {x y z:Nat} {i:Nat} (h:x.testBit i=true) :
  (Nat.lor (Nat.lor x y) z).testBit i=true:=by
 simp only [qw];revert h;cases hx:x.testBit i <;> cases hy:y.testBit i <;> cases hz:z.testBit i <;> simp [hx,hy,hz]
private theorem q2a {x y z:Nat} {i:Nat} (h:(Nat.lor x y).testBit i=true) :
  (Nat.lor (Nat.lor x y) z).testBit i=true:=by
 simp only [qw];revert h;cases hx:x.testBit i <;> cases hy:y.testBit i <;> cases hz:z.testBit i <;> simp [hx,hy,hz]
private theorem q2b {x y z:Nat} {i:Nat} (h:(Nat.lor x z).testBit i=true) :
  (Nat.lor (Nat.lor x y) z).testBit i=true:=by
 simp only [qw];revert h;cases hx:x.testBit i <;> cases hy:y.testBit i <;> cases hz:z.testBit i <;> simp [hx,hy,hz]
private theorem kR {b r y5 n0 nl K L:Nat} {cuts:List (List jf)}
  {perms:List (List Nat)} {nx:List (List (List Nat))} {x1 y6:List Nat} {prefWI bsWI:List Q4}
  {a c z uz h9 h5 h6 ua y4 y0 y2 uc y3 x2 y1 h8 y9 f h7:Nat} (hs:List Nat)
  (hr:r=0∨r=1)
  (hM:r=0 → Nat.beq (Nat.lor (Nat.lor (Nat.lor f h5) y0) x2) (2^K - 1)=false)
  (y7:r=0 → Nat.lor (Nat.lor (Nat.lor f h5) y0) x2<2^K)
  (hD:r=1 → Nat.beq (Nat.lor (Nat.lor (Nat.lor h7 h6) y2) y1) (2^L - 1)=false)
  (y8:r=1 → Nat.lor (Nat.lor (Nat.lor h7 h6) y2) y1<2^L) :
  jA b r (2^K - 1) (2^L - 1) y5 n0 nl cuts perms nx x1 y6 prefWI bsWI
   a c z uz h9 h5 h6 ua y4 y0 y2 uc y3 x2 y1 h8 y9 f h7 hs=some hs:=by
 have key:∀ (hs':List Nat) (oT oM dm:Nat) (ka kb:Bool),
   (∀ i,oM.testBit i=true → (Nat.lor (Nat.lor (Nat.lor f h5) y0) x2).testBit i=true) →
   (∀ i,dm.testBit i=true → (Nat.lor (Nat.lor (Nat.lor h7 h6) y2) y1).testBit i=true) →
   ve b r (2^K - 1) (2^L - 1) y5 n0 nl cuts perms nx x1 y6 prefWI bsWI
    a c z uz h9 ua y4 uc y3 h8 y9 (Nat.lor h8 h9) oT oM dm ka kb hs'=some hs':=by
  intro hs' oT oM dm ka kb hsubM hsubD
  exact xq hr (fun hr0=>vO (y7 hr0) hsubM (hM hr0))
   (fun hr1=>vO (y8 hr1) hsubD (hD hr1))
 have z0:=key hs (Nat.lor (Nat.lor (Nat.lor h8 h9) y4) y3)
   (Nat.lor (Nat.lor (Nat.lor f h5) y0) x2) (Nat.lor (Nat.lor (Nat.lor h7 h6) y2) y1)
   true true (fun _ h=>h) (fun _ h=>h)
 have z1:=key hs (Nat.lor (Nat.lor h8 h9) y4) (Nat.lor (Nat.lor f h5) y0)
   (Nat.lor (Nat.lor h7 h6) y2) true false (fun _ h=>q2a h) (fun _ h=>q2a h)
 have z2:=key hs (Nat.lor (Nat.lor h8 h9) y3) (Nat.lor (Nat.lor f h5) x2)
   (Nat.lor (Nat.lor h7 h6) y1) false true (fun _ h=>q2b h) (fun _ h=>q2b h)
 have z3:=key hs (Nat.lor h8 h9) (Nat.lor f h5) (Nat.lor h7 h6) false false
   (fun _ h=>q29 h) (fun _ h=>q29 h)
 unfold jA;dsimp only;simp only [z0,z1,z2,z3,q1h]
private theorem vH {R:List Nat} {T Tp b r h7 a c z uz h9 y5 z1 ua va y0 y7 uc vc x2 y6 z0 y9 y3 z3 y4 z2:Nat}
   {t:Tabs2N} {next:List (List Nat)} {ka kb:Bool}
   {f h5 hs hs':List Nat} {prefWI bsWI:List Q4}
   (ht:Tabs2NP R T Tp t) (hn:∀ sx∈next,q8 (W T) b r (sx.map W).toFinset)
   (hz_kind:kF a c z)
   (rlen_eq:h7=(f++h5).length)
   (ndAC:((a :: c :: (f++h5)).map W).Nodup)
   (h6:W z∉(a :: c :: (f++h5)).map W)
   (hfit:(f++h5).length+(bl ka+bl kb)≤b)
   (hpw:f=prefWI.map Prod.fst) (hbw:h5=bsWI.map Prod.fst)
   (ha:qX true t.mts t.xts (a,ua,va,y0)) (hc:qX true t.mts t.xts (c,uc,vc,x2))
   (hkaM:r=0 → qi false t.mts t.xts y7 [a]) (hkcM:r=0 → qi false t.mts t.xts y6 [c])
   (hdma:r=1 → qY t.chains z0 [a]) (hdmc:r=1 → qY t.chains y9 [c])
   (hexR:qI true t.mts t.xts y3 z3 (prefWI++bsWI))
   (hkmR:r=0 → qi false t.mts t.xts y4 (f++h5))
   (hdmR:r=1 → qY t.chains z2 (f++h5))
   (hzWI:∃ vz,qX true t.mts t.xts (z,uz,vz,h9))
   (hkzM:r=0 → qi false t.mts t.xts y5 [z])
   (hdmZ:r=1 → qY t.chains z1 [z])
   (hchk:jA b r (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) h7
     t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) f h5 prefWI bsWI
     a c z uz h9 y5 z1 ua y0 y7 z0 uc x2 y6 y9 y3 z3 y4 z2 hs=some hs') :
   q8 (W T) b r (qt (f++h5) a c z ka kb).toFinset:=by
 have nk:(qt (f++h5) a c z ka kb).Nodup:=by
   have hnd_ac:=List.nodup_cons.mp ndAC;have hnd_c:=List.nodup_cons.mp hnd_ac.2;cases ka <;> cases kb <;> simp only [qt,qb,qM2,↓reduceIte,List.nodup_cons]
   · exact ⟨fun hm=>h6 (qM1 _ (qM1 _ hm)),hnd_c.2⟩
   · exact ⟨fun hm=>h6 (qM1 _ hm),hnd_c⟩
   · exact ⟨fun hm=>h6 ((List.mem_cons.mp hm).elim (·▸List.mem_cons_self ..) (fun hm=>qM1 _ (qM1 _ hm))),
      fun hm=>hnd_ac.1 (qM1 _ hm),hnd_c.2⟩
   · exact ⟨h6,hnd_ac.1,hnd_c⟩
 obtain ⟨vz,y8⟩:=hzWI;have h8:=ql y8 hexR;have hfstR:(prefWI++bsWI).map Prod.fst=f++h5:=by rw [List.map_append,← hpw,← hbw]
 unfold jA at hchk;dsimp only at hchk
 split at hchk;· cases hchk
 rename_i hs1 h1
 split at hchk;· cases hchk
 rename_i hs2 h2
 split at hchk;· cases hchk
 rename_i hs3 h3
 cases ka <;> cases kb
 · clear h1 h2 h3
   have hnb:Nat.blt b h7=false:=qU (by simp only [bl,Bool.cond_false] at hfit;omega)
   simp only [hnb,qM2,↓reduceIte] at hchk
   exact vN ht hn hz_kind nk rlen_eq (by simpa only [kv,Bool.cond_false] using h8)
     (by simp only [List.map_cons,hfstR];rfl) ⟨vz,List.mem_cons_self ..⟩ (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h)
     (fun _ hy=>qM1 _ (List.mem_append_left _ hy)) (fun _ hy=>qM1 _ (List.mem_append_right _ hy))
     (fun hr0=>⟨qe (hkmR hr0) (hkzM hr0),qd (f++h5) a c z false false⟩)
     (fun hr1=>⟨qM (hdmR hr1) (hdmZ hr1),qd (f++h5) a c z false false⟩) hchk
 · clear h1 h2 hchk
   have hnb:Nat.blt b (Nat.add h7 1)=false:=qU (by simp only [bl,Bool.cond_false,Bool.cond_true,Nat.add_eq] at hfit ⊢;omega)
   simp only [hnb,qM2,↓reduceIte] at h3
   have y1:((((c,uc,vc,x2) :: (z,uz,vz,h9) :: (prefWI++bsWI)).map Prod.fst).map W).toFinset=(qt (f++h5) a c z false true).toFinset:=by
     change (W c :: W z :: ((prefWI++bsWI).map Prod.fst).map W).toFinset=(W z :: W c :: (f++h5).map W).toFinset;rw [hfstR,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,Finset.insert_comm]
   exact vN ht hn hz_kind nk rlen_eq (ql hc h8) y1
     ⟨vz,qM1 _ (List.mem_cons_self ..)⟩ (fun h=>Bool.noConfusion h) (fun _=>⟨vc,List.mem_cons_self ..⟩)
     (fun _ hy=>qM1 _ (qM1 _ (List.mem_append_left _ hy)))
     (fun _ hy=>qM1 _ (qM1 _ (List.mem_append_right _ hy)))
     (fun hr0=>⟨by have h:=qe (qe (hkmR hr0) (hkzM hr0)) (hkcM hr0);rwa [List.append_assoc] at h,qd (f++h5) a c z false true⟩)
     (fun hr1=>⟨by have h:=qM (qM (hdmR hr1) (hdmZ hr1)) (hdmc hr1);rwa [List.append_assoc] at h,qd (f++h5) a c z false true⟩) h3
 · clear h1 h3 hchk
   have hnb:Nat.blt b (Nat.add h7 1)=false:=qU (by simp only [bl,Bool.cond_false,Bool.cond_true,Nat.add_eq] at hfit ⊢;omega)
   simp only [hnb,qM2,↓reduceIte] at h2
   have y2:((((a,ua,va,y0) :: (z,uz,vz,h9) :: (prefWI++bsWI)).map Prod.fst).map W).toFinset=(qt (f++h5) a c z true false).toFinset:=by
     change (W a :: W z :: ((prefWI++bsWI).map Prod.fst).map W).toFinset=(W z :: W a :: (f++h5).map W).toFinset;rw [hfstR,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,Finset.insert_comm]
   exact vN ht hn hz_kind nk rlen_eq (ql ha h8) y2
     ⟨vz,qM1 _ (List.mem_cons_self ..)⟩ (fun _=>⟨va,List.mem_cons_self ..⟩) (fun h=>Bool.noConfusion h)
     (fun _ hy=>qM1 _ (qM1 _ (List.mem_append_left _ hy)))
     (fun _ hy=>qM1 _ (qM1 _ (List.mem_append_right _ hy)))
     (fun hr0=>⟨by have h:=qe (qe (hkmR hr0) (hkzM hr0)) (hkaM hr0);rwa [List.append_assoc] at h,qd (f++h5) a c z true false⟩)
     (fun hr1=>⟨by have h:=qM (qM (hdmR hr1) (hdmZ hr1)) (hdma hr1);rwa [List.append_assoc] at h,qd (f++h5) a c z true false⟩) h2
 · clear h2 h3 hchk
   have hnb:Nat.blt b (Nat.add h7 2)=false:=qU (by simp only [bl,Bool.cond_true,Nat.add_eq] at hfit ⊢;omega)
   simp only [hnb,qM2,↓reduceIte] at h1
   have x1:((((c,uc,vc,x2) :: (a,ua,va,y0) :: (z,uz,vz,h9) :: (prefWI++bsWI)).map Prod.fst).map W).toFinset=(qt (f++h5) a c z true true).toFinset:=by
     change (W c :: W a :: W z :: ((prefWI++bsWI).map Prod.fst).map W).toFinset=(W z :: W a :: W c :: (f++h5).map W).toFinset
     rw [hfstR,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,
       Finset.insert_comm (W a) (W z),Finset.insert_comm (W c) (W z),Finset.insert_comm (W c) (W a)]
   exact vN ht hn hz_kind nk rlen_eq (ql hc (ql ha h8)) x1
     ⟨vz,qM1 _ (qM1 _ (List.mem_cons_self ..))⟩
     (fun _=>⟨va,qM1 _ (List.mem_cons_self ..)⟩) (fun _=>⟨vc,List.mem_cons_self ..⟩)
     (fun _ hy=>qM1 _ (qM1 _ (qM1 _ (List.mem_append_left _ hy))))
     (fun _ hy=>qM1 _ (qM1 _ (qM1 _ (List.mem_append_right _ hy))))
     (fun hr0=>⟨by have h:=qe (qe (qe (hkmR hr0) (hkzM hr0)) (hkaM hr0)) (hkcM hr0);rwa [List.append_assoc,List.append_assoc] at h,qd (f++h5) a c z true true⟩)
     (fun hr1=>⟨by have h:=qM (qM (qM (hdmR hr1) (hdmZ hr1)) (hdma hr1)) (hdmc hr1);rwa [List.append_assoc,List.append_assoc] at h,qd (f++h5) a c z true true⟩) h1
theorem jp {R:List Nat} {T Tp b r h8 a c z uz y6 x1 y3 ua va y8 y0 uc vc y7 x2 y2 y1 y5 y9 h9 y4:Nat}
   {t:Tabs2N} {next:List (List Nat)} {ka kb:Bool}
   {f h5 hs hs':List Nat} {prefWI bsWI:List Q4}
   (ht:Tabs2NP R T Tp t) (hn:∀ sx∈next,q8 (W T) b r (sx.map W).toFinset)
   (hz_kind:kF a c z)
   (rlen_eq:h8=(f++h5).length)
   (ndAC:((a :: c :: (f++h5)).map W).Nodup)
   (h7:W z∉(a :: c :: (f++h5)).map W)
   (hfit:(f++h5).length+(bl ka+bl kb)≤b)
   (hpw:f=prefWI.map Prod.fst) (hbw:h5=bsWI.map Prod.fst)
   (ha:qX true t.mts t.xts (a,ua,va,y8)) (hc:qX true t.mts t.xts (c,uc,vc,y7))
   (hkaM:r=0 → qi false t.mts t.xts y0 [a]) (hkcM:r=0 → qi false t.mts t.xts x2 [c])
   (hdma:r=1 → qY t.chains y2 [a]) (hdmc:r=1 → qY t.chains y1 [c])
   (hexR:qI true t.mts t.xts y5 y9 (prefWI++bsWI))
   (hkmR:r=0 → qi false t.mts t.xts h9 (f++h5))
   (hdmR:r=1 → qY t.chains y4 (f++h5))
   (hzWI:∃ vz,qX true t.mts t.xts (z,uz,vz,y6))
   (hkzM:r=0 → qi false t.mts t.xts x1 [z])
   (hdmZ:r=1 → qY t.chains y3 [z])
   (hchk:jP b r (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) h8
    t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) f h5 prefWI bsWI
    a c z uz y6 x1 y3 ua y8 y0 y2 uc y7 x2 y1 y5 y9 h9 y4 hs=some hs') :
   q8 (W T) b r (qt (f++h5) a c z ka kb).toFinset :=by
 unfold jP at hchk;rcases xK hchk with ⟨hfast,hchk⟩ | ⟨hfast,hchk⟩
 · injection hchk with e
   have h6:(Nat.beq r 0=true ∧
     Nat.beq (Nat.lor (Nat.lor (Nat.lor h9 x1) y0) x2) (2^(t.mts.length*t.xts.length) - 1)=false) ∨
     (Nat.beq r 1=true ∧
     Nat.beq (Nat.lor (Nat.lor (Nat.lor y4 y3) y2) y1) (2^t.chains.length - 1)=false):=by
    simp only [qMf,qM8,qMg] at hfast;exact hfast
   exact vH ht hn hz_kind rlen_eq ndAC h7 hfit hpw hbw ha hc hkaM hkcM hdma hdmc hexR hkmR hdmR
    hzWI hkzM hdmZ
    (Eq.trans (kR (K:=t.mts.length*t.xts.length) (L:=t.chains.length) hs
     (by rcases h6 with ⟨h0,_⟩ | ⟨h1,_⟩;exact Or.inl (qM3 h0);exact Or.inr (qM3 h1))
     (by intro hr0;rcases h6 with ⟨_,hM⟩ | ⟨h1,_⟩;exact hM;rw [hr0] at h1;exact Bool.noConfusion h1)
     (by intro hr0;exact (qe (qe (qe (hkmR hr0) (hkzM hr0)) (hkaM hr0)) (hkcM hr0)).1)
     (by intro hr1;rcases h6 with ⟨h0,_⟩ | ⟨_,hD⟩;rw [hr1] at h0;exact Bool.noConfusion h0;exact hD)
     (by intro hr1;exact (qM (qM (qM (hdmR hr1) (hdmZ hr1)) (hdma hr1)) (hdmc hr1)).1))
     (congrArg Option.some e))
 · exact vH ht hn hz_kind rlen_eq ndAC h7 hfit hpw hbw ha hc hkaM hkcM hdma hdmc hexR hkmR hdmR
    hzWI hkzM hdmZ hchk
private lemma zz {T r f:Nat} {P Q:List Nat} {D:List Q4} {x:W2N}
   (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
   (hQ:Q.all (fun q=>Nat.blt q 64&&!(T.testBit q))=true)
   (hD:vM T D=true) (hr:f=1 → r≠0) (hx:jo r P Q D x) :
   let xz:=z5 f (2^(P.length*Q.length) - 1) (2^D.length - 1) x
   xz.w=Nat.xor x.w full ∧
   qX true P Q xz.to4 ∧
   (f=0 → qi false P Q xz.kM [xz.w]) ∧
   (f=1 →
    xz.m0<2^D.length∧xz.m1<2^D.length∧xz.m2<2^D.length∧xz.m3<2^D.length ∧
    (∀ j (_hj:j<D.length),
     xz.m0.testBit j=xz.w.testBit D[j].1∧xz.m1.testBit j=xz.w.testBit D[j].2.1 ∧
     xz.m2.testBit j=xz.w.testBit D[j].2.2.1∧xz.m3.testBit j=xz.w.testBit D[j].2.2.2) ∧
    qY D xz.dm [xz.w]):=by
 obtain ⟨hwi,hkm⟩:=q1i hP hQ hx.1;dsimp only [W2N.to4] at hwi hkm;dsimp only [z5];cases h5:Nat.beq f 1
 · simp only [qM2,q28]
   refine ⟨trivial,hwi,fun hr0=>by simp only [hr0,Nat.beq_refl,q1y];exact hkm,
    fun hr1=>by rw [hr1] at h5;cases h5⟩
 · simp only [q1y]
   have hr1:f=1:=qM3 h5;have hxd:=hx.2.2 (hr hr1);refine ⟨trivial,hwi,fun hr0=>by omega,fun _=>?_⟩
   have htb:∀ j (_hj:j<D.length),
     (Nat.sub (2^D.length - 1) x.m0).testBit j=(Nat.xor x.w full).testBit D[j].1 ∧
     (Nat.sub (2^D.length - 1) x.m1).testBit j=(Nat.xor x.w full).testBit D[j].2.1 ∧
     (Nat.sub (2^D.length - 1) x.m2).testBit j=(Nat.xor x.w full).testBit D[j].2.2.1 ∧
     (Nat.sub (2^D.length - 1) x.m3).testBit j=(Nat.xor x.w full).testBit D[j].2.2.2:=fun j hj=>by
    have hDj:=List.all_eq_true.mp hD D[j] (List.getElem_mem hj);simp only [qM8,Nat.blt_eq] at hDj;obtain ⟨e0,e1,e2,e3⟩:=hxd.2.2.2.2.1 j hj
    rw [qv hxd.1 hj,qv hxd.2.1 hj,qv hxd.2.2.1 hj,qv hxd.2.2.2.1 hj,
      e0,e1,e2,e3,qQ,qQ,qQ,qQ,
      qz _ hDj.1.1.1.1.1.1.1,qz _ hDj.1.1.1.1.1.1.2,
      qz _ hDj.1.1.1.1.1.2,qz _ hDj.1.1.1.1.2]
    exact ⟨by cases x.w.testBit D[j].1 <;> rfl,by cases x.w.testBit D[j].2.1 <;> rfl,
       by cases x.w.testBit D[j].2.2.1 <;> rfl,by cases x.w.testBit D[j].2.2.2 <;> rfl⟩
   exact ⟨qy,qy,qy,qy,htb,q24 hD ⟨hxd.1,hxd.2.1,hxd.2.2.1,hxd.2.2.2.1⟩ hxd.2.2.2.2.1⟩
private lemma kI {P Q:List Nat} {x y:W2N} (hx:qX true P Q x.to4) (hy:qX true P Q y.to4) :
  qX true P Q (Nat.land x.w y.w,Nat.land x.u y.u,Nat.land x.v y.v,Nat.xor (Nat.land x.u y.u) (Nat.land x.v y.v)):=by
 refine ⟨Nat.and_lt_two_pow _ hy.1,Nat.and_lt_two_pow _ hy.2.1,
  Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hy.1) (Nat.and_lt_two_pow _ hy.2.1),
  Nat.and_lt_two_pow _ hy.2.2.2.1,fun i j hi hj=>?_⟩
 have h1:=hx.2.2.2.2 i j hi hj;have h2:=hy.2.2.2.2 i j hi hj;dsimp only [W2N.to4] at h1 h2;simp only [↓reduceIte] at h1 h2 ⊢;simp only [qk,qQ,h1.1,h2.1,h1.2.1,h2.2.1,and_self]
private lemma xr {P Q:List Nat} {x y:W2N} (hx:qX true P Q x.to4) (hy:qX true P Q y.to4) :
  qX true P Q (Nat.lor x.w y.w,Nat.lor x.u y.u,Nat.lor x.v y.v,Nat.xor (Nat.lor x.u y.u) (Nat.lor x.v y.v)):=by
 refine ⟨Nat.or_lt_two_pow hx.1 hy.1,Nat.or_lt_two_pow hx.2.1 hy.2.1,
  Nat.xor_lt_two_pow (Nat.or_lt_two_pow hx.1 hy.1) (Nat.or_lt_two_pow hx.2.1 hy.2.1),
  Nat.or_lt_two_pow hx.2.2.2.1 hy.2.2.2.1,fun i j hi hj=>?_⟩
 have h1:=hx.2.2.2.2 i j hi hj;have h2:=hy.2.2.2.2 i j hi hj;dsimp only [W2N.to4] at h1 h2;simp only [↓reduceIte] at h1 h2 ⊢;simp only [qw,qQ,h1.1,h2.1,h1.2.1,h2.2.1,and_self]
private lemma q1j {D:List Q4} {x y:W2N}
  (hx:x.m0<2^D.length∧x.m1<2^D.length∧x.m2<2^D.length∧x.m3<2^D.length ∧
   (∀ j (_hj:j<D.length),x.m0.testBit j=x.w.testBit D[j].1∧x.m1.testBit j=x.w.testBit D[j].2.1 ∧
    x.m2.testBit j=x.w.testBit D[j].2.2.1∧x.m3.testBit j=x.w.testBit D[j].2.2.2))
  (hy:y.m0<2^D.length∧y.m1<2^D.length∧y.m2<2^D.length∧y.m3<2^D.length ∧
   (∀ j (_hj:j<D.length),y.m0.testBit j=y.w.testBit D[j].1∧y.m1.testBit j=y.w.testBit D[j].2.1 ∧
    y.m2.testBit j=y.w.testBit D[j].2.2.1∧y.m3.testBit j=y.w.testBit D[j].2.2.2)) :
  qY D (j9 (2^D.length - 1) (Nat.land x.m0 y.m0) (Nat.land x.m1 y.m1) (Nat.land x.m2 y.m2) (Nat.land x.m3 y.m3)) [Nat.land x.w y.w]:=by
 refine vd ⟨Nat.and_lt_two_pow _ hy.1,Nat.and_lt_two_pow _ hy.2.1,Nat.and_lt_two_pow _ hy.2.2.1,Nat.and_lt_two_pow _ hy.2.2.2.1⟩ fun j hj=>?_;have ea:=hx.2.2.2.2 j hj;have ec:=hy.2.2.2.2 j hj;simp only [qk,ea.1,ea.2.1,ea.2.2.1,ea.2.2.2,ec.1,ec.2.1,ec.2.2.1,ec.2.2.2,and_self]
private lemma q1z {D:List Q4} {x y:W2N}
  (hx:x.m0<2^D.length∧x.m1<2^D.length∧x.m2<2^D.length∧x.m3<2^D.length ∧
   (∀ j (_hj:j<D.length),x.m0.testBit j=x.w.testBit D[j].1∧x.m1.testBit j=x.w.testBit D[j].2.1 ∧
    x.m2.testBit j=x.w.testBit D[j].2.2.1∧x.m3.testBit j=x.w.testBit D[j].2.2.2))
  (hy:y.m0<2^D.length∧y.m1<2^D.length∧y.m2<2^D.length∧y.m3<2^D.length ∧
   (∀ j (_hj:j<D.length),y.m0.testBit j=y.w.testBit D[j].1∧y.m1.testBit j=y.w.testBit D[j].2.1 ∧
    y.m2.testBit j=y.w.testBit D[j].2.2.1∧y.m3.testBit j=y.w.testBit D[j].2.2.2)) :
  qY D (j9 (2^D.length - 1) (Nat.lor x.m0 y.m0) (Nat.lor x.m1 y.m1) (Nat.lor x.m2 y.m2) (Nat.lor x.m3 y.m3)) [Nat.lor x.w y.w]:=by
 refine vd ⟨Nat.or_lt_two_pow hx.1 hy.1,Nat.or_lt_two_pow hx.2.1 hy.2.1,Nat.or_lt_two_pow hx.2.2.1 hy.2.2.1,Nat.or_lt_two_pow hx.2.2.2.1 hy.2.2.2.1⟩ fun j hj=>?_;have ea:=hx.2.2.2.2 j hj;have ec:=hy.2.2.2.2 j hj;simp only [qw,ea.1,ea.2.1,ea.2.2.1,ea.2.2.2,ec.1,ec.2.1,ec.2.2.1,ec.2.2.2,and_self]
theorem xt {R:List Nat} {T Tp b r o h7 x1 h8 h9:Nat} {t:Tabs2N} {nextB:List (List Nat)}
   {s:List Nat} {xa xc:W2N} {ka kb:Bool} {f h5 hs hs_out:List Nat} {prefWI bsWI:List Q4}
   (ht:Tabs2NP R T Tp t) (hnB:∀ sx∈nextB,q8 (W T) b r (sx.map W).toFinset)
   (ho2:o<2) (ndW:(s.map W).Nodup) (hperm:(xa.w :: xc.w :: (f++h5)).Perm s)
   (hfit:(f++h5).length+(bl ka+bl kb)≤b)
   (hpw:f=prefWI.map Prod.fst) (hbw:h5=bsWI.map Prod.fst)
   (hxa:jo r t.mts t.xts t.chains xa) (hxc:jo r t.mts t.xts t.chains xc)
   (h6:W (nb o xa.w xc.w)∉s.map W) (hnot0:W (nb o xa.w xc.w)≠zero) (hnot1:W (nb o xa.w xc.w)≠ze)
   (hexR:qI true t.mts t.xts h7 x1 (prefWI++bsWI))
   (hkmR:qi false t.mts t.xts h8 (f++h5))
   (hdmR:r=1 → qY t.chains h9 (f++h5))
   (hpk:k3 b r (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) (s.length - 2)
     t.cuts.length nextB.length (toC16 t.cuts) t.perms (toC16 nextB) s f h5 prefWI bsWI
     xa xc h7 x1 h8 h9 hs=some hs_out) :
   q8 (W T) b r (qt (f++h5) xa.w xc.w (nb o xa.w xc.w) ka kb).toFinset:=by
 have rlen_eq:s.length - 2=(f++h5).length:=by have:=hperm.length_eq;simp only [List.length_cons] at this;omega
 have ndAC:((xa.w :: xc.w :: (f++h5)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW;have hfr2:W (nb o xa.w xc.w)∉(xa.w :: xc.w :: (f++h5)).map W:=fun hm=>h6 ((hperm.map W).subset hm);have hns:(Nat.beq (nb o xa.w xc.w) 0||Nat.beq (nb o xa.w xc.w) full||mem1 (nb o xa.w xc.w) s)=false:=j2 hnot0 hnot1 h6;unfold k3 at hpk;dsimp only at hpk
 split at hpk
 · cases hpk
 · rename_i hs1 h0
   rcases (show o=0∨o=1 by omega) with rfl | rfl
   · change (Nat.beq (Nat.land xa.w xc.w) 0||Nat.beq (Nat.land xa.w xc.w) full||mem1 (Nat.land xa.w xc.w) s)=false at hns
     simp only [hns,qM2,↓reduceIte] at h0;have hwi:=kI hxa.1 hxc.1
     exact jp ht hnB (Or.inl ⟨0,by decide,rfl⟩) rlen_eq ndAC hfr2 hfit hpw hbw hxa.1 hxc.1 (fun _=>hxa.2.1) (fun _=>hxc.2.1)
      (fun hr1=>(hxa.2.2 (by omega)).2.2.2.2.2) (fun hr1=>(hxc.2.2 (by omega)).2.2.2.2.2)
      hexR (fun _=>hkmR) hdmR ⟨_,hwi⟩ (fun hr0=>by simp only [hr0,Nat.beq_refl,↓reduceIte];exact qK hwi)
      (fun hr1=>by
       simp only [hr1,Nat.beq_refl,↓reduceIte];have haD:=hxa.2.2 (by omega);have hcD:=hxc.2.2 (by omega)
       exact q1j ⟨haD.1,haD.2.1,haD.2.2.1,haD.2.2.2.1,haD.2.2.2.2.1⟩ ⟨hcD.1,hcD.2.1,hcD.2.2.1,hcD.2.2.2.1,hcD.2.2.2.2.1⟩) h0
   · change (Nat.beq (Nat.lor xa.w xc.w) 0||Nat.beq (Nat.lor xa.w xc.w) full||mem1 (Nat.lor xa.w xc.w) s)=false at hns
     simp only [hns,qM2,↓reduceIte] at hpk;have hwi:=xr hxa.1 hxc.1
     exact jp ht hnB (Or.inl ⟨1,by decide,rfl⟩) rlen_eq ndAC hfr2 hfit hpw hbw hxa.1 hxc.1 (fun _=>hxa.2.1) (fun _=>hxc.2.1)
      (fun hr1=>(hxa.2.2 (by omega)).2.2.2.2.2) (fun hr1=>(hxc.2.2 (by omega)).2.2.2.2.2)
      hexR (fun _=>hkmR) hdmR ⟨_,hwi⟩ (fun hr0=>by simp only [hr0,Nat.beq_refl,↓reduceIte];exact qK hwi)
      (fun hr1=>by
       simp only [hr1,Nat.beq_refl,↓reduceIte];have haD:=hxa.2.2 (by omega);have hcD:=hxc.2.2 (by omega)
       exact q1z ⟨haD.1,haD.2.1,haD.2.2.1,haD.2.2.2.1,haD.2.2.2.2.1⟩ ⟨hcD.1,hcD.2.1,hcD.2.2.1,hcD.2.2.2.1,hcD.2.2.2.2.1⟩) hpk
private lemma jv {z:Nat} {s:List Nat} (h:W z∉s.map W) : mem1 z s=false:=by
 cases hm:mem1 z s;rfl;obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm;exact False.elim (h (List.mem_map.mpr ⟨y,hy,by rw [qM3 he]⟩))
private lemma jQ {w z:Nat} (h:W w≠W z) : Nat.beq w z=false:=by
 cases hb:Nat.beq w z;rfl;exact False.elim (h (by rw [qM3 hb]))
theorem zR {R:List Nat} {T Tp b r o x2 y2 h9 x1:Nat} {t:Tabs2N} {nextR1:List (List Nat)}
   {s:List Nat} {xa xc:W2N} {kz ka kc:Bool} {f h5 hs hs_out:List Nat} {prefWI bsWI:List Q4}
   (ht:Tabs2NP R T Tp t) (hnR1:∀ sx∈nextR1,q8 (W T) b (r - 1) (sx.map W).toFinset)
   (hr:0<r) (ho2:o<2) (ndW:(s.map W).Nodup) (hperm:(xa.w :: xc.w :: (f++h5)).Perm s)
   (hfit:(f++h5).length+(bl kz+bl ka+bl kc)≤b)
   (hpw:f=prefWI.map Prod.fst) (hbw:h5=bsWI.map Prod.fst)
   (hxa:jo r t.mts t.xts t.chains xa) (hxc:jo r t.mts t.xts t.chains xc)
   (hna:W (Nat.xor xa.w full)∉s.map W)
   (h8:W (nb o (Nat.xor xa.w full) xc.w)∉s.map W)
   (hnez:W (nb o (Nat.xor xa.w full) xc.w)≠W (Nat.xor xa.w full))
   (hnot0:W (nb o (Nat.xor xa.w full) xc.w)≠zero) (hnot1:W (nb o (Nat.xor xa.w full) xc.w)≠ze)
   (hexR:qI true t.mts t.xts x2 y2 (prefWI++bsWI))
   (hkmR:qi false t.mts t.xts h9 (f++h5))
   (hdmR:r - 1=1 → qY t.chains x1 (f++h5))
   (hfg:zd b (r - 1) (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) (s.length - 2)
     t.cuts.length nextR1.length (toC16 t.cuts) t.perms (toC16 nextR1) s f h5 prefWI bsWI
     xa xc x2 y2 h9 x1 hs=some hs_out) :
   q8 (W T) b (r - 1)
     (qt (qb kz (Nat.xor xa.w full) (f++h5)) xa.w xc.w (nb o (Nat.xor xa.w full) xc.w) ka kc).toFinset:=by
 have rlen_eq:s.length - 2=(f++h5).length:=by have:=hperm.length_eq;simp only [List.length_cons] at this;omega
 have ndAC:((xa.w :: xc.w :: (f++h5)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW;set zw:=Nat.xor xa.w full;have y1:mem1 zw s=false:=jv hna;unfold zd at hfg;dsimp only at hfg;simp only [show mem1 (Nat.xor xa.w full) s=false from y1,qM2,↓reduceIte] at hfg;set xz:=z5 (r - 1) (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) xa
 obtain ⟨hxzw,h6,y5,h7⟩:=zz ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 (fun _=>by omega) hxa
 have run_op:∀ (w uw vw kwM dmw:Nat) (hs0 hs1:List Nat),
     w=nb o zw xc.w →
     qX true t.mts t.xts (w,uw,vw,Nat.xor uw vw) →
     (r - 1=0 → qi false t.mts t.xts kwM [w]) →
     (r - 1=1 → qY t.chains dmw [w]) →
     vo b (r - 1) (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) (s.length - 2)
      t.cuts.length nextR1.length (toC16 t.cuts) t.perms (toC16 nextR1) s f h5 prefWI bsWI
      xa xc xz w uw vw kwM dmw x2 y2 h9 x1 hs0=some hs1 →
     q8 (W T) b (r - 1)
      (qt (qb kz zw (f++h5)) xa.w xc.w w ka kc).toFinset:=fun w uw vw kwM dmw hs0 hs1 hw hwiW hkmW hdmW hco=>by
   subst hw;have hns1:=j2 hnot0 hnot1 h8;have y0:Nat.beq (nb o zw xc.w) xz.w=false:=jQ (by rw [hxzw];exact hnez)
   have hns_all:(Nat.beq (nb o zw xc.w) 0||Nat.beq (nb o zw xc.w) full||Nat.beq (nb o zw xc.w) xz.w||mem1 (nb o zw xc.w) s)=false:=by
     simp only [Bool.or_eq_false_iff] at hns1 ⊢;exact ⟨⟨⟨hns1.1.1,hns1.1.2⟩,y0⟩,hns1.2⟩
   unfold vo at hco;simp only [hns_all,qM2,↓reduceIte] at hco
   split at hco;· cases hco
   rename_i hs_mid hc0
   have hzk:kF xa.w xc.w (nb o zw xc.w):=Or.inr (Or.inl ⟨o,ho2,rfl⟩);have hfr_ac:W (nb o zw xc.w)∉(xa.w :: xc.w :: (f++h5)).map W:=fun hm=>h8 ((hperm.map W).subset hm);cases kz
   · simp only [qb,qM2,↓reduceIte]
     have y6:(f++h5).length+(bl ka+bl kc)≤b:=by
      rw [show bl false=0 from rfl,Nat.zero_add] at hfit;exact hfit
     exact jp ht hnR1 hzk rlen_eq ndAC hfr_ac y6 hpw hbw hxa.1 hxc.1 (fun _=>hxa.2.1) (fun _=>hxc.2.1)
      (fun hr1=>(hxa.2.2 (by omega)).2.2.2.2.2) (fun hr1=>(hxc.2.2 (by omega)).2.2.2.2.2)
      hexR (fun _=>hkmR) hdmR ⟨_,hwiW⟩ hkmW hdmW hc0
   · simp only [qb,↓reduceIte]
     have hfit1:((xz.w :: f)++h5).length+(bl ka+bl kc)≤b:=by
      rw [show bl true=1 from rfl] at hfit;simp only [List.cons_append,List.length_cons];omega
     have hnb:Nat.blt b (Nat.add (s.length - 2) 1)=false:=qU (by simp only [List.cons_append,List.length_cons,Nat.add_eq] at hfit1 ⊢;omega)
     simp only [hnb,qM2,↓reduceIte] at hco;have y3:Nat.add (s.length - 2) 1=((xz.w :: f)++h5).length:=by simp only [List.cons_append,List.length_cons,Nat.add_eq];omega
     have hna_ac:W xz.w∉(xa.w :: xc.w :: (f++h5)).map W:=fun hm=>by
      rw [hxzw] at hm;exact hna ((hperm.map W).subset hm)
     have y4:((xa.w :: xc.w :: ((xz.w :: f)++h5)).map W).Nodup:=by
      have hnd1:=List.nodup_cons.mp ndAC;have hnd2:=List.nodup_cons.mp hnd1.2;simp only [List.cons_append,List.map_cons,List.nodup_cons,qM9] at hna_ac ⊢;push_neg at hna_ac;refine ⟨?_,?_,hna_ac.2.2,hnd2.2⟩
      · rintro (h | h | h)
        · exact hnd1.1 (h▸List.mem_cons_self ..)
        · exact hna_ac.1 h.symm
        · exact hnd1.1 (qM1 _ h)
      · rintro (h | h)
        · exact hna_ac.2.1 h.symm
        · exact hnd2.1 h
     have hfr1:W (nb o zw xc.w)∉(xa.w :: xc.w :: ((xz.w :: f)++h5)).map W:=by
      simp only [List.cons_append,List.map_cons,qM9]
      rintro (h | h | h | h)
      · exact hfr_ac (h▸List.mem_cons_self ..)
      · exact hfr_ac (qM1 _ (h▸List.mem_cons_self ..))
      · exact hnez (by rw [hxzw] at h;exact h)
      · exact hfr_ac (qM1 _ (qM1 _ h))
     have hpw1:xz.w :: f=(xz.to4 :: prefWI).map Prod.fst:=by rw [List.map_cons,hpw];rfl
     have y8:qI true t.mts t.xts (Nat.lor x2 xz.kT) (Nat.lor y2 (Nat.land x2 xz.kT)) ((xz.to4 :: prefWI)++bsWI):=by
      rw [List.cons_append];exact ql h6 hexR
     have y7:r - 1=0 → qi false t.mts t.xts (Nat.lor h9 xz.kM) ((xz.w :: f)++h5):=fun hr0=>by
      rw [List.cons_append];exact (show Nat.lor xz.kM h9=Nat.lor h9 xz.kM from Nat.or_comm _ _)▸qe (y5 hr0) hkmR
     have hdm1:r - 1=1 → qY t.chains (Nat.lor x1 xz.dm) ((xz.w :: f)++h5):=fun hr1=>by
      rw [List.cons_append];exact (show Nat.lor xz.dm x1=Nat.lor x1 xz.dm from Nat.or_comm _ _)▸qM (h7 hr1).2.2.2.2.2 (hdmR hr1)
     have hfin_eq:(qt (zw :: (f++h5)) xa.w xc.w (nb o zw xc.w) ka kc).toFinset =
        (qt ((xz.w :: f)++h5) xa.w xc.w (nb o zw xc.w) ka kc).toFinset:=by rw [hxzw,List.cons_append]
     rw [hfin_eq]
     exact jp ht hnR1 hzk y3 y4 hfr1 hfit1 hpw1 hbw hxa.1 hxc.1 (fun _=>hxa.2.1) (fun _=>hxc.2.1)
      (fun hr1=>(hxa.2.2 (by omega)).2.2.2.2.2) (fun hr1=>(hxc.2.2 (by omega)).2.2.2.2.2)
      y8 y7 hdm1 ⟨_,hwiW⟩ hkmW hdmW hco
 split at hfg;· cases hfg
 rename_i hs1 h0
 rcases (show o=0∨o=1 by omega) with rfl | rfl
 · have hwi0:qX true t.mts t.xts (Nat.land zw xc.w,Nat.land xz.u xc.u,Nat.land xz.v xc.v,Nat.xor (Nat.land xz.u xc.u) (Nat.land xz.v xc.v)):=by
     have:=kI h6 hxc.1;rwa [hxzw] at this
   exact run_op _ _ _ _ _ hs hs1 rfl hwi0
     (fun hr0=>by simp only [hr0,Nat.beq_refl,↓reduceIte];exact qK hwi0)
     (fun hr1=>by
      simp only [hr1,Nat.beq_refl,↓reduceIte];have hzD:=h7 hr1;have hcD:=hxc.2.2 (by omega)
      have h:=q1j ⟨hzD.1,hzD.2.1,hzD.2.2.1,hzD.2.2.2.1,hzD.2.2.2.2.1⟩ ⟨hcD.1,hcD.2.1,hcD.2.2.1,hcD.2.2.2.1,hcD.2.2.2.2.1⟩;rwa [hxzw] at h) h0
 · have hwi1:qX true t.mts t.xts (Nat.lor zw xc.w,Nat.lor xz.u xc.u,Nat.lor xz.v xc.v,Nat.xor (Nat.lor xz.u xc.u) (Nat.lor xz.v xc.v)):=by
     have:=xr h6 hxc.1;rwa [hxzw] at this
   exact run_op _ _ _ _ _ hs1 hs_out rfl hwi1
     (fun hr0=>by simp only [hr0,Nat.beq_refl,↓reduceIte];exact qK hwi1)
     (fun hr1=>by
      simp only [hr1,Nat.beq_refl,↓reduceIte];have hzD:=h7 hr1;have hcD:=hxc.2.2 (by omega)
      have h:=q1z ⟨hzD.1,hzD.2.1,hzD.2.2.1,hzD.2.2.2.1,hzD.2.2.2.2.1⟩ ⟨hcD.1,hcD.2.1,hcD.2.2.1,hcD.2.2.2.1,hcD.2.2.2.2.1⟩;rwa [hxzw] at h) hfg
theorem zq {R:List Nat} {T Tp b o y4 y7 h7 z3:Nat} {t:Tabs2N} {nextR2:List (List Nat)}
   {s:List Nat} {xa xc:W2N} {kz1 kz2 ka kc:Bool} {f h5 hs hs_out:List Nat} {prefWI bsWI:List Q4}
   (ht:Tabs2NP R T Tp t) (hnR2:∀ sx∈nextR2,q8 (W T) b 0 (sx.map W).toFinset)
   (ho2:o<2) (hkz:kz1=true∨kz2=true) (ndW:(s.map W).Nodup)
   (hperm:(xa.w :: xc.w :: (f++h5)).Perm s)
   (hfit:(f++h5).length+(bl kz1+bl kz2+bl ka+bl kc)≤b)
   (hpw:f=prefWI.map Prod.fst) (hbw:h5=bsWI.map Prod.fst)
   (hxa:jo 2 t.mts t.xts t.chains xa) (hxc:jo 2 t.mts t.xts t.chains xc)
   (hna:W (Nat.xor xa.w full)∉s.map W) (hnc:W (Nat.xor xc.w full)∉s.map W)
   (x2:W (nb o (Nat.xor xa.w full) (Nat.xor xc.w full))∉s.map W)
   (hne1:W (nb o (Nat.xor xa.w full) (Nat.xor xc.w full))≠W (Nat.xor xa.w full))
   (hne2:W (nb o (Nat.xor xa.w full) (Nat.xor xc.w full))≠W (Nat.xor xc.w full))
   (hnot0:W (nb o (Nat.xor xa.w full) (Nat.xor xc.w full))≠zero)
   (hnot1:W (nb o (Nat.xor xa.w full) (Nat.xor xc.w full))≠ze)
   (hexR:qI true t.mts t.xts y4 y7 (prefWI++bsWI))
   (hkmR:qi false t.mts t.xts h7 (f++h5))
   (hfg:zx b (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) (s.length - 2)
     t.cuts.length nextR2.length (toC16 t.cuts) t.perms (toC16 nextR2) s f h5 prefWI bsWI
     xa xc y4 y7 h7 z3 hs=some hs_out) :
   q8 (W T) b 0
     (qt (qb kz1 (Nat.xor xa.w full) (qb kz2 (Nat.xor xc.w full) (f++h5)))
      xa.w xc.w (nb o (Nat.xor xa.w full) (Nat.xor xc.w full)) ka kc).toFinset:=by
 have rlen_eq:s.length - 2=(f++h5).length:=by have:=hperm.length_eq;simp only [List.length_cons] at this;omega
 have ndAC:((xa.w :: xc.w :: (f++h5)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW;have z2:W xa.w≠W xc.w:=fun e=>(List.nodup_cons.mp ndAC).1 (e▸List.mem_cons_self ..);set z1w:=Nat.xor xa.w full;set z2w:=Nat.xor xc.w full
 have y9:W z1w≠W z2w:=fun e=>by
   have:qa (W xa.w)=qa (W xc.w):=by rw [qf,qf];exact e
   exact z2 (vL this)
 have y5:mem1 z1w s=false:=jv hna;have hm2:mem1 z2w s=false:=jv hnc;unfold zx at hfg;dsimp only at hfg;simp only [show mem1 (Nat.xor xa.w full) s=false from y5,show mem1 (Nat.xor xc.w full) s=false from hm2,Bool.or_self,qM2,↓reduceIte] at hfg;set xz1:=z5 0 (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) xa
 set xz2:=z5 0 (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) xc;obtain ⟨hz1e,h9,y1,_⟩:=zz ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 (fun h=>by omega) hxa
 obtain ⟨h6,h8,y0,_⟩:=zz ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 (fun h=>by omega) hxc
 have hna_ac:W xz1.w∉(xa.w :: xc.w :: (f++h5)).map W:=fun hm=>by
   rw [hz1e] at hm;exact hna ((hperm.map W).subset hm)
 have hnc_ac:W xz2.w∉(xa.w :: xc.w :: (f++h5)).map W:=fun hm=>by
   rw [h6] at hm;exact hnc ((hperm.map W).subset hm)
 have run_op:∀ (w uw vw kwM:Nat) (hs0 hs1:List Nat),
     w=nb o z1w z2w →
     qX true t.mts t.xts (w,uw,vw,Nat.xor uw vw) →
     qi false t.mts t.xts kwM [w] →
     vp b (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) (s.length - 2)
      t.cuts.length nextR2.length (toC16 t.cuts) t.perms (toC16 nextR2) s f h5 prefWI bsWI
      xa xc xz1 xz2 w uw vw kwM y4 y7 h7 z3 hs0=some hs1 →
     q8 (W T) b 0
      (qt (qb kz1 z1w (qb kz2 z2w (f++h5))) xa.w xc.w w ka kc).toFinset:=fun w uw vw kwM hs0 hs1 hw hwiW hkmW hco=>by
   subst hw;have hns1:=j2 hnot0 hnot1 x2;have z1:Nat.beq (nb o z1w z2w) xz1.w=false:=jQ (by rw [hz1e];exact hne1)
   have z0:Nat.beq (nb o z1w z2w) xz2.w=false:=jQ (by rw [h6];exact hne2)
   have hns_all:(Nat.beq (nb o z1w z2w) 0||Nat.beq (nb o z1w z2w) full||Nat.beq (nb o z1w z2w) xz1.w||Nat.beq (nb o z1w z2w) xz2.w||mem1 (nb o z1w z2w) s)=false:=by
     simp only [Bool.or_eq_false_iff] at hns1 ⊢;exact ⟨⟨⟨⟨hns1.1.1,hns1.1.2⟩,z1⟩,z0⟩,hns1.2⟩
   unfold vp at hco;simp only [hns_all,qM2,↓reduceIte] at hco
   split at hco;· cases hco
   rename_i hs_m1 hc1
   split at hco;· cases hco
   rename_i hs_m2 hc2
   have hzk:kF xa.w xc.w (nb o z1w z2w):=Or.inr (Or.inr ⟨o,ho2,rfl⟩);have hfr_ac:W (nb o z1w z2w)∉(xa.w :: xc.w :: (f++h5)).map W:=fun hm=>x2 ((hperm.map W).subset hm);have hnd_a:=List.nodup_cons.mp ndAC;have hnd_c:=List.nodup_cons.mp hnd_a.2;cases kz1 <;> cases kz2
   · rcases hkz with h | h <;> cases h
   · simp only [qb,qM2,↓reduceIte]
     have hfit1:((xz2.w :: f)++h5).length+(bl ka+bl kc)≤b:=by
      simp only [bl,Bool.cond_false,Bool.cond_true,List.cons_append,List.length_cons] at hfit ⊢;omega
     have x1:Nat.add (s.length - 2) 1=((xz2.w :: f)++h5).length:=by simp only [List.cons_append,List.length_cons,Nat.add_eq];omega
     have p4:((xa.w :: xc.w :: ((xz2.w :: f)++h5)).map W).Nodup:=by
      simp only [List.cons_append,List.map_cons,List.nodup_cons,qM9] at hnc_ac ⊢;push_neg at hnc_ac;refine ⟨?_,?_,hnc_ac.2.2,hnd_c.2⟩
      · rintro (h | h | h)
        · exact hnd_a.1 (h▸List.mem_cons_self ..)
        · exact hnc_ac.1 h.symm
        · exact hnd_a.1 (qM1 _ h)
      · rintro (h | h)
        · exact hnc_ac.2.1 h.symm
        · exact hnd_c.1 h
     have hfr2:W (nb o z1w z2w)∉(xa.w :: xc.w :: ((xz2.w :: f)++h5)).map W:=by
      simp only [List.cons_append,List.map_cons,qM9]
      rintro (h | h | h | h)
      · exact hfr_ac (h▸List.mem_cons_self ..)
      · exact hfr_ac (qM1 _ (h▸List.mem_cons_self ..))
      · exact hne2 (by rw [h6] at h;exact h)
      · exact hfr_ac (qM1 _ (qM1 _ h))
     have hfin_eq:(qt (z2w :: (f++h5)) xa.w xc.w (nb o z1w z2w) ka kc).toFinset =
        (qt ((xz2.w :: f)++h5) xa.w xc.w (nb o z1w z2w) ka kc).toFinset:=by rw [h6,List.cons_append]
     rw [hfin_eq]
     exact jp ht hnR2 hzk x1 p4 hfr2 hfit1 (by rw [List.map_cons,hpw];rfl) hbw hxa.1 hxc.1
      (fun _=>hxa.2.1) (fun _=>hxc.2.1) (fun h=>by omega) (fun h=>by omega)
      (by rw [List.cons_append];exact ql h8 hexR)
      (fun _=>by rw [List.cons_append];exact (show Nat.lor xz2.kM h7=Nat.lor h7 xz2.kM from Nat.or_comm _ _)▸qe (y0 rfl) hkmR)
      (fun h=>by omega) ⟨_,hwiW⟩ (fun _=>hkmW) (fun h=>by omega) hc2
   · simp only [qb,qM2,↓reduceIte]
     have hfit1:((xz1.w :: f)++h5).length+(bl ka+bl kc)≤b:=by
      simp only [bl,Bool.cond_false,Bool.cond_true,List.cons_append,List.length_cons] at hfit ⊢;omega
     have x1:Nat.add (s.length - 2) 1=((xz1.w :: f)++h5).length:=by simp only [List.cons_append,List.length_cons,Nat.add_eq];omega
     have p5:((xa.w :: xc.w :: ((xz1.w :: f)++h5)).map W).Nodup:=by
      simp only [List.cons_append,List.map_cons,List.nodup_cons,qM9] at hna_ac ⊢;push_neg at hna_ac;refine ⟨?_,?_,hna_ac.2.2,hnd_c.2⟩
      · rintro (h | h | h)
        · exact hnd_a.1 (h▸List.mem_cons_self ..)
        · exact hna_ac.1 h.symm
        · exact hnd_a.1 (qM1 _ h)
      · rintro (h | h)
        · exact hna_ac.2.1 h.symm
        · exact hnd_c.1 h
     have hfr1:W (nb o z1w z2w)∉(xa.w :: xc.w :: ((xz1.w :: f)++h5)).map W:=by
      simp only [List.cons_append,List.map_cons,qM9]
      rintro (h | h | h | h)
      · exact hfr_ac (h▸List.mem_cons_self ..)
      · exact hfr_ac (qM1 _ (h▸List.mem_cons_self ..))
      · exact hne1 (by rw [hz1e] at h;exact h)
      · exact hfr_ac (qM1 _ (qM1 _ h))
     have hfin_eq:(qt (z1w :: (f++h5)) xa.w xc.w (nb o z1w z2w) ka kc).toFinset =
        (qt ((xz1.w :: f)++h5) xa.w xc.w (nb o z1w z2w) ka kc).toFinset:=by rw [hz1e,List.cons_append]
     rw [hfin_eq]
     exact jp ht hnR2 hzk x1 p5 hfr1 hfit1 (by rw [List.map_cons,hpw];rfl) hbw hxa.1 hxc.1
      (fun _=>hxa.2.1) (fun _=>hxc.2.1) (fun h=>by omega) (fun h=>by omega)
      (by rw [List.cons_append];exact ql h9 hexR)
      (fun _=>by rw [List.cons_append];exact (show Nat.lor xz1.kM h7=Nat.lor h7 xz1.kM from Nat.or_comm _ _)▸qe (y1 rfl) hkmR)
      (fun h=>by omega) ⟨_,hwiW⟩ (fun _=>hkmW) (fun h=>by omega) hc1
   · simp only [qb,↓reduceIte]
     have y2:((xz1.w :: xz2.w :: f)++h5).length+(bl ka+bl kc)≤b:=by
      simp only [bl,Bool.cond_true,List.cons_append,List.length_cons] at hfit ⊢;omega
     have hnb:Nat.blt b (Nat.add (s.length - 2) 2)=false:=qU (by simp only [List.cons_append,List.length_cons,Nat.add_eq] at y2 ⊢;omega)
     simp only [hnb,qM2,↓reduceIte] at hco;have y3:Nat.add (s.length - 2) 2=((xz1.w :: xz2.w :: f)++h5).length:=by simp only [List.cons_append,List.length_cons,Nat.add_eq];omega
     have y8:((xa.w :: xc.w :: ((xz1.w :: xz2.w :: f)++h5)).map W).Nodup:=by
      simp only [List.cons_append,List.map_cons,List.nodup_cons,qM9] at hna_ac hnc_ac ⊢;push_neg at hna_ac hnc_ac;refine ⟨?_,?_,?_,hnc_ac.2.2,hnd_c.2⟩
      · rintro (h | h | h | h)
        · exact hnd_a.1 (h▸List.mem_cons_self ..)
        · exact hna_ac.1 h.symm
        · exact hnc_ac.1 h.symm
        · exact hnd_a.1 (qM1 _ h)
      · rintro (h | h | h)
        · exact hna_ac.2.1 h.symm
        · exact hnc_ac.2.1 h.symm
        · exact hnd_c.1 h
      · rintro (h | h)
        · exact y9 (by rw [hz1e,h6] at h;exact h)
        · exact hna_ac.2.2 h
     have y6:W (nb o z1w z2w)∉(xa.w :: xc.w :: ((xz1.w :: xz2.w :: f)++h5)).map W:=by
      simp only [List.cons_append,List.map_cons,qM9]
      rintro (h | h | h | h | h)
      · exact hfr_ac (h▸List.mem_cons_self ..)
      · exact hfr_ac (qM1 _ (h▸List.mem_cons_self ..))
      · exact hne1 (by rw [hz1e] at h;exact h)
      · exact hne2 (by rw [h6] at h;exact h)
      · exact hfr_ac (qM1 _ (qM1 _ h))
     have hfin_eq:(qt (z1w :: z2w :: (f++h5)) xa.w xc.w (nb o z1w z2w) ka kc).toFinset =
        (qt ((xz1.w :: xz2.w :: f)++h5) xa.w xc.w (nb o z1w z2w) ka kc).toFinset:=by rw [hz1e,h6,List.cons_append,List.cons_append]
     rw [hfin_eq]
     exact jp ht hnR2 hzk y3 y8 y6 y2 (by rw [List.map_cons,List.map_cons,hpw];rfl) hbw hxa.1 hxc.1
      (fun _=>hxa.2.1) (fun _=>hxc.2.1) (fun h=>by omega) (fun h=>by omega)
      (by rw [List.cons_append,List.cons_append];exact ql h9 (ql h8 hexR))
      (fun _=>by
        rw [List.cons_append,List.cons_append];have y5:=(show Nat.lor xz2.kM h7=Nat.lor h7 xz2.kM from Nat.or_comm _ _)▸qe (y0 rfl) hkmR;exact (show Nat.lor xz1.kM (Nat.lor h7 xz2.kM)=Nat.lor (Nat.lor h7 xz2.kM) xz1.kM from Nat.or_comm _ _)▸qe (y1 rfl) y5)
      (fun h=>by omega) ⟨_,hwiW⟩ (fun _=>hkmW) (fun h=>by omega) hco
 split at hfg;· cases hfg
 rename_i hs1 h0
 rcases (show o=0∨o=1 by omega) with rfl | rfl
 · have hwi0:qX true t.mts t.xts (Nat.land z1w z2w,Nat.land xz1.u xz2.u,Nat.land xz1.v xz2.v,Nat.xor (Nat.land xz1.u xz2.u) (Nat.land xz1.v xz2.v)):=by
     have:=kI h9 h8;rwa [hz1e,h6] at this
   exact run_op _ _ _ _ hs hs1 rfl hwi0 (qK hwi0) h0
 · have hwi1:qX true t.mts t.xts (Nat.lor z1w z2w,Nat.lor xz1.u xz2.u,Nat.lor xz1.v xz2.v,Nat.xor (Nat.lor xz1.u xz2.u) (Nat.lor xz1.v xz2.v)):=by
     have:=xr h9 h8;rwa [hz1e,h6] at this
   exact run_op _ _ _ _ hs1 hs_out rfl hwi1 (qK hwi1) hfg
private def xu (b r x1 x2 h5 n0 nlB nlR1 nlR2:Nat) (cuts:List (List jf))
  (perms:List (List Nat)) (nxB nxR1 nxR2:List (List (List Nat))) (s:List Nat)
  (P Q:List Nat) (D:List Q4) (f:List Nat) (xa xc:W2N) : Prop:=
 ∃ (pW bW:List Nat) (pWI bWI:List Q4) (h6 h9 h7 h8:Nat) (hs' hs_r:List Nat),
  (xa.w :: xc.w :: (pW++bW)).Perm f∧pW=pWI.map Prod.fst∧bW=bWI.map Prod.fst ∧
  qI true P Q h6 h9 (pWI++bWI)∧qi false P Q h7 (pW++bW) ∧
  (r≠0 → qY D h8 (pW++bW)) ∧
  jI b r x1 x2 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s pW bW pWI bWI xa xc h6 h9 h7 h8 hs'=some hs_r
theorem x7 {b r h6 h7 h5 n0 nlB nlR1 nlR2:Nat} {cuts:List (List jf)}
  {perms:List (List Nat)} {nxB nxR1 nxR2:List (List (List Nat))} {s P Q:List Nat} {D:List Q4} {xa:W2N} :
  ∀ (ws:List W2N) (f:List Nat) (prefWI:List Q4) (pOT pDT pOM pDM:Nat) (hs hs_out:List Nat),
  f=prefWI.map Prod.fst → (∀ x∈ws,jo r P Q D x) →
  qI true P Q pOT pDT prefWI → qi false P Q pOM f → (r≠0 → qY D pDM f) →
  kH b r h6 h7 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s xa f prefWI pOT pDT pOM pDM ws (vi ws) hs=some hs_out →
  ∀ xc∈ws,xu b r h6 h7 h5 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s P Q D (xa.w :: (f++ws.map W2N.w)) xa xc:=by
 intro ws;induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ xc hx;cases hx
 | cons hd tl ih =>
  intro f prefWI pOT pDT pOM pDM hs hs_out hpw hws hexP hkmP hdmP hgo xc hx;have hhd:=hws hd (List.mem_cons_self ..);have htl:∀ y∈tl,jo r P Q D y:=fun y hy=>hws y (qM1 _ hy);obtain ⟨sf,sfs,hsuf_tl,h9,h8,x1⟩:=zy tl htl
  have hsuf_eq:vi (hd :: tl)=(Nat.lor hd.kT sf.1,Nat.lor sf.2.1 (Nat.land hd.kT sf.1),
      Nat.lor hd.kM sf.2.2.1,Nat.lor hd.dm sf.2.2.2) :: sf :: sfs:=by unfold vi;rw [hsuf_tl]
  rw [hsuf_eq] at hgo;unfold kH at hgo;dsimp only at hgo
  split at hgo
  · cases hgo
  · rename_i hs1 hpk
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨f,tl.map W2N.w,prefWI,q0p tl,_,_,_,_,hs,hs1,
       List.Perm.cons xa.w (by rw [List.map_cons];exact List.perm_middle.symm),
       hpw,by unfold q0p;rw [List.map_map];rfl,
       vm hexP h9,qe hkmP h8,fun hr=>qM (hdmP hr) (x1 hr),hpk⟩
    · obtain ⟨hpw', hexP', hkmP', hdmP'⟩:=x6 hpw hhd hexP hkmP hdmP
      obtain ⟨pW,bW,pWI,bWI,x2,y2,y0,y1,hs', hs_r,hp', rest⟩:=
       ih (hd.w :: f) (hd.to4 :: prefWI) _ _ _ _ hs1 hs_out hpw' htl hexP' hkmP' hdmP' (by rw [← hsuf_tl] at hgo;exact hgo) xc hx'
      exact ⟨pW,bW,pWI,bWI,x2,y2,y0,y1,hs', hs_r,
       hp'.trans (List.Perm.cons xa.w (by rw [List.map_cons];exact List.perm_middle.symm)),rest⟩
theorem q14 {b r x1 x2 h9 n0 nlB nlR1 nlR2:Nat} {cuts:List (List jf)}
  {perms:List (List Nat)} {nxB nxR1 nxR2:List (List (List Nat))} {s P Q:List Nat} {D:List Q4} :
  ∀ (ws:List W2N) (f:List Nat) (prefWI:List Q4) (pOT pDT pOM pDM:Nat) (hs hs_out:List Nat),
  f=prefWI.map Prod.fst → (∀ x∈ws,jo r P Q D x) →
  qI true P Q pOT pDT prefWI → qi false P Q pOM f → (r≠0 → qY D pDM f) →
  xo b r x1 x2 h9 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s f prefWI pOT pDT pOM pDM ws (vi ws) hs=some hs_out →
  ∀ xa∈ws,∀ xc∈ws,xa.w≠xc.w →
    xu b r x1 x2 h9 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s P Q D (f++ws.map W2N.w) xa xc ∨
    xu b r x1 x2 h9 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s P Q D (f++ws.map W2N.w) xc xa:=by
 intro ws;induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ xa hx;cases hx
 | cons hd tl ih =>
  intro f prefWI pOT pDT pOM pDM hs hs_out hpw hws hexP hkmP hdmP hgo xa hxa xc hxc hne;have hhd:=hws hd (List.mem_cons_self ..);have htl:∀ y∈tl,jo r P Q D y:=fun y hy=>hws y (qM1 _ hy);obtain ⟨sf,sfs,hsuf_tl,_,_,_⟩:=zy tl htl
  have hsuf_eq:vi (hd :: tl)=(Nat.lor hd.kT sf.1,Nat.lor sf.2.1 (Nat.land hd.kT sf.1),
      Nat.lor hd.kM sf.2.2.1,Nat.lor hd.dm sf.2.2.2) :: sf :: sfs:=by unfold vi;rw [hsuf_tl]
  rw [hsuf_eq] at hgo;unfold xo at hgo
  split at hgo
  · cases hgo
  · rename_i hs1 hbk0
    have hbk:kH b r x1 x2 h9 n0 nlB nlR1 nlR2 cuts perms nxB nxR1 nxR2 s hd f prefWI pOT pDT pOM pDM tl (vi tl) hs=some hs1:=by
      rw [hsuf_tl];exact hbk0
    have hm:(hd.w :: (f++tl.map W2N.w)).Perm (f++(hd :: tl).map W2N.w):=by rw [List.map_cons];exact List.perm_middle.symm
    rcases List.mem_cons.mp hxa with rfl | hxa' <;> rcases List.mem_cons.mp hxc with rfl | hxc'
    · exact absurd rfl hne
    · obtain ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp', rest⟩:=
        x7 tl f prefWI pOT pDT pOM pDM hs hs1 hpw htl hexP hkmP hdmP hbk xc hxc'
      exact Or.inl ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp'.trans hm,rest⟩
    · obtain ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp', rest⟩:=
        x7 tl f prefWI pOT pDT pOM pDM hs hs1 hpw htl hexP hkmP hdmP hbk xa hxa'
      exact Or.inr ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp'.trans hm,rest⟩
    · obtain ⟨hpw', hexP', hkmP', hdmP'⟩:=x6 hpw hhd hexP hkmP hdmP
      have hm2:((hd.w :: f)++tl.map W2N.w).Perm (f++(hd :: tl).map W2N.w):=hm
      rcases ih (hd.w :: f) (hd.to4 :: prefWI) _ _ _ _ hs1 hs_out hpw' htl hexP' hkmP' hdmP' (by rw [← hsuf_tl] at hgo;exact hgo) xa hxa' xc hxc' hne with
        ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp', rest⟩ |
        ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp', rest⟩
      · exact Or.inl ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp'.trans hm2,rest⟩
      · exact Or.inr ⟨pW,bW,pWI,bWI,h5,h8,h6,h7,hs', hs_r,hp'.trans hm2,rest⟩
theorem zS {T:qn} {b r:Nat} {ws:List qn} (hn:ws.Nodup) (out:T∉ws) (y7:0<r → qa T∉ws)
  (y0:0<b → ∀ a∈ws,∀ c∈ws,∀ d,d<2 → ∀ ka kb,a≠c → bin d a c∉ws →
    q7 (bin d a c) → (ws.length - 2)+(bl ka+bl kb)≤b - 1 →
    q8 T (b - 1) r (bin d a c :: qb ka a (qb kb c ((ws.erase a).erase c))).toFinset)
  (y3:0<b → 0<r → ∀ a∈ws,∀ c∈ws,∀ d,d<2 → ∀ kz ka kc,a≠c →
    qa a∉ws → bin d (qa a) c∉ws → bin d (qa a) c≠qa a → q7 (bin d (qa a) c) →
    (ws.length - 2)+(bl kz+bl ka+bl kc)≤b - 1 →
    q8 T (b - 1) (r - 1) (bin d (qa a) c :: qb ka a (qb kc c (qb kz (qa a) ((ws.erase a).erase c)))).toFinset)
  (y2:0<b → 2≤r → ∀ a∈ws,∀ c∈ws,∀ d,d<2 → ∀ kz1 kz2 ka kc,a≠c → (kz1=true∨kz2=true) →
    qa a∉ws → qa c∉ws → bin d (qa a) (qa c)∉ws →
    bin d (qa a) (qa c)≠qa a → bin d (qa a) (qa c)≠qa c → q7 (bin d (qa a) (qa c)) →
    (ws.length - 2)+(bl kz1+bl kz2+bl ka+bl kc)≤b - 1 →
    q8 T (b - 1) (r - 2)
      (bin d (qa a) (qa c) :: qb ka a (qb kc c (qb kz1 (qa a) (qb kz2 (qa c) ((ws.erase a).erase c))))).toFinset) :
  q8 T b r ws.toFinset:=by
 classical
 intro b' r' hb' hr' h;generalize he:ws.toFinset=S at h
 have h8:∀ {a c:qn},a∈ws → c∈ws → a≠c →
    ((ws.erase a).erase c).toFinset=(ws.toFinset.erase a).erase c ∧
    a∉(ws.erase a).erase c∧c∉(ws.erase a).erase c ∧
    ((ws.erase a).erase c).length=ws.length - 2:=fun {a c} am cm hac=>by
  refine ⟨by ext x;simp only [qMi,Finset.mem_erase,hn.mem_erase_iff,(hn.erase a).mem_erase_iff],
    fun hm=>(hn.mem_erase_iff (a:=a) (b:=a)).mp (List.mem_of_mem_erase hm) |>.1 rfl,
    fun hm=>((hn.erase a).mem_erase_iff (a:=c) (b:=c)).mp hm |>.1 rfl,?_⟩
  rw [List.length_erase_of_mem (hn.mem_erase_iff.mpr ⟨hac.symm,cm⟩),List.length_erase_of_mem am];omega
 have h5:∀ {a c:qn} {U:Finset qn},a∈ws → c∈ws → a≠c →
    ws.toFinset=insert a (insert c U) →
    (qb (decide (a∈U)) a (qb (decide (c∈U)) c ((ws.erase a).erase c))).toFinset=U ∧
    (qb (decide (a∈U)) a (qb (decide (c∈U)) c ((ws.erase a).erase c))).Nodup ∧
    (qb (decide (a∈U)) a (qb (decide (c∈U)) c ((ws.erase a).erase c))).length=(ws.length - 2)+(bl (decide (a∈U))+bl (decide (c∈U))):=by
  intro a c U am cm hac hS;obtain ⟨er,y9,y8,lenr⟩:=h8 am cm hac;have z1:((ws.erase a).erase c).Nodup:=(hn.erase a).erase c
  have z2:∀ x,x≠a → x≠c → (x∈(ws.erase a).erase c↔x∈U):=fun x hxa hxc=>by
    rw [← qMi,er,Finset.mem_erase,Finset.mem_erase,hS,qM5,qM5];exact ⟨fun h=>(h.2.2.resolve_left hxa).resolve_left hxc,fun h=>⟨hxc,hxa,Or.inr (Or.inr h)⟩⟩
  refine ⟨?_,?_,?_⟩
  · ext x;simp only [qb,qMi,qM9,decide_eq_true_eq]
    by_cases hxa:x=a
    · subst x;by_cases haU:a∈U <;> by_cases hcU:c∈U <;> simp [haU,hcU,hac,y9]
    by_cases hxc:x=c
    · subst x;by_cases haU:a∈U <;> by_cases hcU:c∈U <;> simp [haU,hcU,hxa,y8]
    have:=z2 x hxa hxc
    by_cases haU:a∈U <;> by_cases hcU:c∈U <;> simp [haU,hcU,hxa,hxc,this]
  · by_cases haU:a∈U <;> by_cases hcU:c∈U <;> simp [qb,haU,hcU,hac,y9,y8,z1]
  · by_cases haU:a∈U <;> by_cases hcU:c∈U <;> simp [qb,bl,haU,hcU,lenr] <;> omega
 cases h with
 | stop=>exact out (List.mem_toFinset.mp (he.symm▸Finset.mem_singleton_self _))
 | stopNot=>exact y7 (by omega) (List.mem_toFinset.mp (he.symm▸Finset.mem_singleton_self _))
 | @binary b1 _ U a c d hd _ _ hac hf tail =>
  have am:a∈ws:=List.mem_toFinset.mp (he.symm▸qM4 _ _);have cm:c∈ws:=List.mem_toFinset.mp (he.symm▸qM0 (qM4 _ _));have fresh:bin d a c∉ws:=fun hm=>hf (he▸List.mem_toFinset.mpr hm);obtain ⟨hU,h6,f⟩:=h5 am cm hac he
  have y5:bin d a c∉qb (decide (a∈U)) a (qb (decide (c∈U)) c ((ws.erase a).erase c)):=by
    rw [← qMi,hU];exact fun hm=>hf (qM0 (qM0 hm))
  have x2:(bin d a c :: qb (decide (a∈U)) a (qb (decide (c∈U)) c ((ws.erase a).erase c))).toFinset=insert (bin d a c) U:=by
    rw [List.toFinset_cons,hU]
  have h7:(ws.length - 2)+(bl (decide (a∈U))+bl (decide (c∈U)))≤b - 1:=by
    have h1:=jG (qr tail);rw [← x2,List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨y5,h6⟩),List.length_cons,f] at h1;omega
  exact y0 (by omega) a am c cm d hd (decide (a∈U)) (decide (c∈U)) hac fresh
    (jV (qr tail) _ (qM4 _ _)) h7 b1 r' (by omega) (by omega) (x2▸tail)
 | @fused1 b1 r1 U a c d kz hd _ _ hac hna hf hnez tail =>
  have am:a∈ws:=List.mem_toFinset.mp (he.symm▸qM4 _ _);have cm:c∈ws:=List.mem_toFinset.mp (he.symm▸qM0 (qM4 _ _));have h9:qa a∉ws:=fun hm=>hna (he▸List.mem_toFinset.mpr hm);have fresh:bin d (qa a) c∉ws:=fun hm=>hf (he▸List.mem_toFinset.mpr hm);obtain ⟨hU,h6,f⟩:=h5 am cm hac he;have x1:qa a∉U:=fun hm=>hna (qM0 (qM0 hm))
  have hwU:bin d (qa a) c∉U:=fun hm=>hf (qM0 (qM0 hm))
  have x2:(bin d (qa a) c :: qb (decide (a∈U)) a (qb (decide (c∈U)) c (qb kz (qa a) ((ws.erase a).erase c)))).toFinset =
      insert (bin d (qa a) c) (qA kz (qa a) U):=by
    simp only [List.toFinset_cons,qP];rw [jC (decide (c∈U)) kz,jC (decide (a∈U)) kz,← qP,← qP,hU]
  have h7:(ws.length - 2)+(bl kz+bl (decide (a∈U))+bl (decide (c∈U)))≤b - 1:=by
    have h1:=jG (qr tail);cases kz
    · simp only [qA,qM2,↓reduceIte] at h1
      rw [Finset.card_insert_of_notMem hwU,← hU,List.toFinset_card_of_nodup h6,f] at h1;rw [show bl false=0 from rfl];omega
    · simp only [qA,↓reduceIte] at h1
      have hw1:bin d (qa a) c∉insert (qa a) U:=fun hm=>(Finset.mem_insert.mp hm).elim hnez hwU;rw [Finset.card_insert_of_notMem hw1,Finset.card_insert_of_notMem x1,← hU,List.toFinset_card_of_nodup h6,f] at h1;rw [show bl true=1 from rfl];omega
  exact y3 (by omega) (by omega) a am c cm d hd kz (decide (a∈U)) (decide (c∈U)) hac h9 fresh hnez
    (jV (qr tail) _ (qM4 _ _)) h7 b1 r1 (by omega) (by omega) (x2▸tail)
 | @fused2 b1 r1 U a c d kz1 kz2 hd _ _ hac hkz hna hnc hf hne1 hne2 tail =>
  have am:a∈ws:=List.mem_toFinset.mp (he.symm▸qM4 _ _);have cm:c∈ws:=List.mem_toFinset.mp (he.symm▸qM0 (qM4 _ _));have h9:qa a∉ws:=fun hm=>hna (he▸List.mem_toFinset.mpr hm);have y6:qa c∉ws:=fun hm=>hnc (he▸List.mem_toFinset.mpr hm);have fresh:bin d (qa a) (qa c)∉ws:=fun hm=>hf (he▸List.mem_toFinset.mpr hm)
  obtain ⟨hU,h6,f⟩:=h5 am cm hac he;have x1:qa a∉U:=fun hm=>hna (qM0 (qM0 hm));have y4:qa c∉U:=fun hm=>hnc (qM0 (qM0 hm));have hwU:bin d (qa a) (qa c)∉U:=fun hm=>hf (qM0 (qM0 hm));have hnanc:qa a≠qa c:=fun e=>hac (vL e)
  have y1:(qb (decide (a∈U)) a (qb (decide (c∈U)) c (qb kz1 (qa a) (qb kz2 (qa c) ((ws.erase a).erase c))))).toFinset =
      qA kz1 (qa a) (qA kz2 (qa c) U):=by
    simp only [qP]
    rw [jC (decide (c∈U)) kz1,jC (decide (a∈U)) kz1,
       jC (decide (c∈U)) kz2,jC (decide (a∈U)) kz2,← qP,← qP,hU]
  have x2:(bin d (qa a) (qa c) :: qb (decide (a∈U)) a (qb (decide (c∈U)) c (qb kz1 (qa a) (qb kz2 (qa c) ((ws.erase a).erase c))))).toFinset =
      insert (bin d (qa a) (qa c)) (qA kz1 (qa a) (qA kz2 (qa c) U)):=by rw [List.toFinset_cons,y1]
  have h7:(ws.length - 2)+(bl kz1+bl kz2+bl (decide (a∈U))+bl (decide (c∈U)))≤b - 1:=by
    have h1:=jG (qr tail);cases kz1 <;> cases kz2 <;> simp only [qA,qM2,↓reduceIte] at h1
    · rcases hkz with h | h <;> cases h
    · have hw1:bin d (qa a) (qa c)∉insert (qa c) U:=fun hm=>(Finset.mem_insert.mp hm).elim hne2 hwU
      rw [Finset.card_insert_of_notMem hw1,Finset.card_insert_of_notMem y4,← hU,List.toFinset_card_of_nodup h6,f] at h1;rw [show bl false=0 from rfl,show bl true=1 from rfl];omega
    · have hw1:bin d (qa a) (qa c)∉insert (qa a) U:=fun hm=>(Finset.mem_insert.mp hm).elim hne1 hwU
      rw [Finset.card_insert_of_notMem hw1,Finset.card_insert_of_notMem x1,← hU,List.toFinset_card_of_nodup h6,f] at h1;rw [show bl true=1 from rfl,show bl false=0 from rfl];omega
    · have z0:qa a∉insert (qa c) U:=fun hm=>(Finset.mem_insert.mp hm).elim hnanc x1
      have z3:bin d (qa a) (qa c)∉insert (qa a) (insert (qa c) U):=fun hm =>
       (Finset.mem_insert.mp hm).elim hne1 fun hm=>(Finset.mem_insert.mp hm).elim hne2 hwU
      rw [Finset.card_insert_of_notMem z3,Finset.card_insert_of_notMem z0,Finset.card_insert_of_notMem y4,← hU,List.toFinset_card_of_nodup h6,f] at h1;rw [show bl true=1 from rfl];omega
  exact y2 (by omega) (by omega) a am c cm d hd kz1 kz2 (decide (a∈U)) (decide (c∈U)) hac hkz h9 y6 fresh hne1 hne2
    (jV (qr tail) _ (qM4 _ _)) h7 b1 r1 (by omega) (by omega) (x2▸tail)
theorem q1k {R:List Nat} {T Tp b r:Nat} {t:Tabs2N} {nextB nextR1 nextR2:List (List Nat)} {s hs hs_out:List Nat}
   (z0:T<2^64) (hr_le:r≤2) (ht:Tabs2NP R T Tp t)
   (hnB:∀ sx∈nextB,q8 (W T) (b - 1) r (sx.map W).toFinset)
   (hnR1:∀ sx∈nextR1,q8 (W T) (b - 1) (r - 1) (sx.map W).toFinset)
   (hnR2:∀ sx∈nextR2,q8 (W T) (b - 1) (r - 2) (sx.map W).toFinset)
   (h:q0b T b r t.cuts.length nextB.length nextR1.length nextR2.length
     (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
     (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (Nat.sub (Nat.pow 2 t.chains.length) 1)
     (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) (buildCB t.chains)
     (toC16 t.cuts) t.perms (toC16 nextB) (toC16 nextR1) (toC16 nextR2) s hs=some hs_out) :
   (∀ w∈s,w<2^64)∧(s.map W).Nodup∧q8 (W T) b r (s.map W).toFinset:=by
 unfold q0b at h;dsimp only at h;cases hpre:asc s&&!(mem1 T s)&&(Nat.beq r 0||!(mem1 (Nat.xor T full) s))
 · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
 · simp only [hpre,Bool.not_true,qM2,↓reduceIte] at h
   simp only [qM8,qMf,qMg] at hpre;obtain ⟨_,ndW⟩:=kX hpre.1.1;have lt:=(q01 hpre.1.1).2;refine ⟨lt,ndW,?_⟩
   have hTm:W T∉s.map W:=fun hm=>by
     obtain ⟨x,hx,e⟩:=List.mem_map.mp hm;have:=q0g (lt x hx) z0 e;subst this
     have:mem1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [hpre.1.2] at this;cases this
   have z1:0<r → qa (W T)∉s.map W:=fun hr hm=>by
     have p4:Nat.beq r 0=false:=by cases r with | zero=>omega | succ _=>rfl
     have p7:=hpre.2.resolve_left (by rw [p4];decide)
     obtain ⟨x,hx,e⟩:=List.mem_map.mp hm;rw [qf] at e
     have:=q0g (lt x hx) (Nat.xor_lt_two_pow z0 (by decide)) e;subst this
     have:mem1 (Nat.xor T full) s=true:=List.any_eq_true.mpr ⟨Nat.xor T full,hx,Nat.beq_refl _⟩
     rw [p7] at this;cases this
   have y0:∀ pW bW x y,(x :: y :: (pW++bW)).Perm s →
       (((s.map W).erase (W x)).erase (W y)).toFinset=((pW++bW).map W).toFinset:=fun pW bW x y hp=>by
     have hpw:=hp.map W;have hnd2:=hpw.nodup_iff.mpr ndW;have z3:=(List.nodup_cons.mp hnd2).1;have z2:=(List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
     ext v;simp only [qMi,(ndW.erase _).mem_erase_iff,ndW.mem_erase_iff]
     exact ⟨fun ⟨hvy,p5,hm⟩=>((List.mem_cons.mp (hpw.symm.subset hm)).resolve_left p5 |> List.mem_cons.mp).resolve_left hvy,
       fun hm=>⟨fun e=>z2 (e▸hm),fun e=>z3 (e▸qM1 _ hm),hpw.subset (qM1 _ (qM1 _ hm))⟩⟩
   cases hb0:Nat.beq b 0
   · simp only [hb0,qM2,↓reduceIte] at h
     let wis:=s.map (xP r (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
       (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
       (Nat.sub (Nat.pow 2 t.chains.length) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) (buildCB t.chains))
     have hfst:wis.map W2N.w=s:=by
       rw [List.map_map];exact (List.map_congr_left fun w _=>by unfold xP;split <;> rfl).trans (List.map_id s)
     have h5:∀ x∈wis,jo r t.mts t.xts t.chains x:=fun _ hx=>by
       obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx;exact q13 r t.mts t.xts t.chains ht.2.2.2.2.2 (lt w hw)
     have hgo:=q14 wis [] [] 0 0 0 0 hs hs_out rfl h5 (zb true t.mts t.xts)
       (kt false t.mts t.xts) (fun _=>x5 t.chains) h
     have hlen_map:(s.map W).length=s.length:=List.length_map ..;apply zS ndW hTm z1
     ·
       intro _ _ ha' _ hc' d hd ka kb hac h7 hprop hfit;obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha';obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hc';obtain ⟨xa,hxa,rfl⟩:=List.mem_map.mp (hfst▸ham);obtain ⟨xc,hxc,rfl⟩:=List.mem_map.mp (hfst▸hcm)
       have h8:∀ {pW bW pWI bWI y2 y5 y3 y4 hs' hs_r x y jx jy},
          (x.w :: y.w :: (pW++bW)).Perm s → pW=pWI.map Prod.fst → bW=bWI.map Prod.fst →
          qI true t.mts t.xts y2 y5 (pWI++bWI) → qi false t.mts t.xts y3 (pW++bW) →
          (r≠0 → qY t.chains y4 (pW++bW)) →
          jo r t.mts t.xts t.chains x → jo r t.mts t.xts t.chains y →
          jI (b - 1) r (2^(t.mts.length*t.xts.length) - 1) (2^t.chains.length - 1) (s.length - 2)
           t.cuts.length nextB.length nextR1.length nextR2.length (toC16 t.cuts) t.perms (toC16 nextB) (toC16 nextR1) (toC16 nextR2)
           s pW bW pWI bWI x y y2 y5 y3 y4 hs'=some hs_r →
          (pW++bW).length+(bl jx+bl jy)≤b - 1 →
          W (nb d x.w y.w)∉s.map W → q7 (W (nb d x.w y.w)) →
          q8 (W T) (b - 1) r (qt (pW++bW) x.w y.w (nb d x.w y.w) jx jy).toFinset:=by
         intro pW bW pWI bWI y2 y5 y3 y4 hs' hs_r x y jx jy hp hpw1 h6 hex' hkm' hdm' hx hy hpa hfit' hfr' hpr';unfold jI at hpa;split at hpa;· cases hpa
         rename_i hs1 hbin
         exact xt ht hnB hd ndW hp hfit' hpw1 h6 hx hy hfr' hpr'.1 hpr'.2 hex' hkm' (fun hr1=>hdm' (by omega)) hbin
       rcases hgo xa hxa xc hxc (fun e=>hac (by rw [e])) with
         ⟨pW,bW,pWI,bWI,y2,y5,y3,y4,hs', hs_r,hp', hpw1,h6,hex', hkm', hdm', hpa'⟩ |
         ⟨pW,bW,pWI,bWI,y2,y5,y3,y4,hs', hs_r,hp', hpw1,h6,hex', hkm', hdm', hpa'⟩
       · rw [List.nil_append,hfst] at hp'
         have hfit':(pW++bW).length+(bl ka+bl kb)≤b - 1:=by have:=hp'.length_eq;simp only [List.length_cons] at this;omega
         have hfin:(bin d (W xa.w) (W xc.w) :: qb ka (W xa.w) (qb kb (W xc.w) (((s.map W).erase (W xa.w)).erase (W xc.w)))).toFinset =
           (qt (pW++bW) xa.w xc.w (nb d xa.w xc.w) ka kb).toFinset:=by
          rw [← jw d xa.w xc.w];have he:=y0 pW bW xa.w xc.w hp';cases ka <;> cases kb <;> simp only [qt,qb,qM2,↓reduceIte,List.toFinset_cons,he]
         rw [hfin];exact h8 hp' hpw1 h6 hex' hkm' hdm' (h5 xa hxa) (h5 xc hxc) hpa' hfit' (by rwa [jw]) (by rwa [jw])
       · rw [List.nil_append,hfst] at hp'
         have hfit':(pW++bW).length+(bl kb+bl ka)≤b - 1:=by have:=hp'.length_eq;simp only [List.length_cons] at this;omega
         have f:=jM hd (W xa.w) (W xc.w)
         have hfin:(bin d (W xa.w) (W xc.w) :: qb ka (W xa.w) (qb kb (W xc.w) (((s.map W).erase (W xa.w)).erase (W xc.w)))).toFinset =
           (qt (pW++bW) xc.w xa.w (nb d xc.w xa.w) kb ka).toFinset:=by
          rw [f,← jw d xc.w xa.w]
          have he1:(((s.map W).erase (W xa.w)).erase (W xc.w)).toFinset=(((s.map W).erase (W xc.w)).erase (W xa.w)).toFinset:=by
           ext v;simp only [qMi,(ndW.erase _).mem_erase_iff,ndW.mem_erase_iff]
           exact ⟨fun ⟨h1,h2,h3⟩=>⟨h2,h1,h3⟩,fun ⟨h1,h2,h3⟩=>⟨h2,h1,h3⟩⟩
          have he:=he1.trans (y0 pW bW xc.w xa.w hp');simp only [qt,List.toFinset_cons,qP,he];rw [jC ka kb]
         rw [hfin]
         exact h8 hp' hpw1 h6 hex' hkm' hdm' (h5 xc hxc) (h5 xa hxa) hpa' hfit'
          (by rw [jw,← f];exact h7) (by rw [jw,← f];exact hprop)
     ·
       intro _ hrpos _ ha' _ hc' d hd kz ka kc hac hna h7 hnez hprop hfit;obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha';obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hc';obtain ⟨xa,hxa,rfl⟩:=List.mem_map.mp (hfst▸ham);obtain ⟨xc,hxc,rfl⟩:=List.mem_map.mp (hfst▸hcm);have hr0:Nat.beq r 0=false:=by cases r with | zero=>omega | succ _=>rfl
       have y7:∀ {pW bW},(xa.w :: xc.w :: (pW++bW)).Perm s →
          (bin d (qa (W xa.w)) (W xc.w) :: qb ka (W xa.w) (qb kc (W xc.w) (qb kz (qa (W xa.w)) (((s.map W).erase (W xa.w)).erase (W xc.w))))).toFinset =
          (qt (qb kz (Nat.xor xa.w full) (pW++bW)) xa.w xc.w (nb d (Nat.xor xa.w full) xc.w) ka kc).toFinset:=fun {pW bW} hp=>by
         rw [qf,← jw d (Nat.xor xa.w full) xc.w];have he:=y0 pW bW xa.w xc.w hp
         have hkr:qt (qb kz (Nat.xor xa.w full) (pW++bW)) xa.w xc.w (nb d (Nat.xor xa.w full) xc.w) ka kc =
           W (nb d (Nat.xor xa.w full) xc.w) :: qb ka (W xa.w) (qb kc (W xc.w) ((qb kz (Nat.xor xa.w full) (pW++bW)).map W)):=by
          cases ka <;> cases kc <;> rfl
         have h9:(qb kz (Nat.xor xa.w full) (pW++bW)).map W=qb kz (W (Nat.xor xa.w full)) ((pW++bW).map W):=by
          cases kz <;> rfl
         rw [hkr,h9];simp only [List.toFinset_cons,qP,he]
       rcases hgo xa hxa xc hxc (fun e=>hac (by rw [e])) with
         ⟨pW,bW,pWI,bWI,y2,y5,y3,y4,hs', hs_r,hp', hpw1,h6,hex', hkm', hdm', hpa'⟩ |
         ⟨pW,bW,pWI,bWI,y2,y5,y3,y4,hs', hs_r,hp', hpw1,h6,hex', hkm', hdm', hpa'⟩
       · rw [List.nil_append,hfst] at hp'
         unfold jI at hpa';split at hpa';· cases hpa'
         simp only [hr0,qM2,↓reduceIte] at hpa'
         split at hpa';· cases hpa'
         rename_i hs1 hs2 hf1
         have hfit':(pW++bW).length+(bl kz+bl ka+bl kc)≤b - 1:=by have:=hp'.length_eq;simp only [List.length_cons] at this;omega
         rw [y7 hp']
         exact zR ht hnR1 hrpos hd ndW hp' hfit' hpw1 h6 (h5 xa hxa) (h5 xc hxc)
          (by rwa [← qf]) (by rw [jw,← qf];exact h7) (by rw [jw,← qf];exact hnez)
          (by rw [jw,← qf];exact hprop.1) (by rw [jw,← qf];exact hprop.2)
          hex' hkm' (fun _=>hdm' (by omega)) hf1
       · rw [List.nil_append,hfst] at hp'
         unfold jI at hpa';split at hpa';· cases hpa'
         simp only [hr0,qM2,↓reduceIte] at hpa'
         split at hpa';· cases hpa'
         split at hpa';· cases hpa'
         rename_i hs1 hs2 hs3 hf2
         have hp_sw:(xa.w :: xc.w :: (pW++bW)).Perm s:=(List.Perm.swap xc.w xa.w (pW++bW)).trans hp';have hfit':(pW++bW).length+(bl kz+bl ka+bl kc)≤b - 1:=by have:=hp_sw.length_eq;simp only [List.length_cons] at this;omega
         rw [y7 hp_sw]
         exact zR ht hnR1 hrpos hd ndW hp_sw hfit' hpw1 h6 (h5 xa hxa) (h5 xc hxc)
          (by rwa [← qf]) (by rw [jw,← qf];exact h7) (by rw [jw,← qf];exact hnez)
          (by rw [jw,← qf];exact hprop.1) (by rw [jw,← qf];exact hprop.2)
          hex' hkm' (fun _=>hdm' (by omega)) hf2
     ·
       intro _ hr2 _ ha' _ hc' d hd kz1 kz2 ka kc hac hkz hna hnc h7 hne1 hne2 hprop hfit;obtain rfl:r=2:=by omega
       obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha';obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hc';obtain ⟨xa,hxa,rfl⟩:=List.mem_map.mp (hfst▸ham);obtain ⟨xc,hxc,rfl⟩:=List.mem_map.mp (hfst▸hcm)
       have y9:Nat.blt (Nat.sub b 1) (Nat.add (Nat.sub s.length 2) 1)=false:=qU (by
         rcases hkz with rfl | rfl <;> simp only [bl,Bool.cond_true,Nat.add_eq,Nat.sub_eq] at hfit ⊢ <;> omega)
       have y6:∀ {pW bW x y jz1 jz2 jx jy},(x :: y :: (pW++bW)).Perm s →
          (bin d (qa (W x)) (qa (W y)) :: qb jx (W x) (qb jy (W y) (qb jz1 (qa (W x)) (qb jz2 (qa (W y)) (((s.map W).erase (W x)).erase (W y)))))).toFinset =
          (qt (qb jz1 (Nat.xor x full) (qb jz2 (Nat.xor y full) (pW++bW))) x y (nb d (Nat.xor x full) (Nat.xor y full)) jx jy).toFinset:=fun {pW bW x y jz1 jz2 jx jy} hp=>by
         rw [qf,qf,← jw d (Nat.xor x full) (Nat.xor y full)];have he:=y0 pW bW x y hp
         have hkr:qt (qb jz1 (Nat.xor x full) (qb jz2 (Nat.xor y full) (pW++bW))) x y (nb d (Nat.xor x full) (Nat.xor y full)) jx jy =
           W (nb d (Nat.xor x full) (Nat.xor y full)) :: qb jx (W x) (qb jy (W y) ((qb jz1 (Nat.xor x full) (qb jz2 (Nat.xor y full) (pW++bW))).map W)):=by
          cases jx <;> cases jy <;> rfl
         have h9:∀ (k:Bool) (u:Nat) (l:List Nat),(qb k u l).map W=qb k (W u) (l.map W):=fun k u l=>by cases k <;> rfl
         rw [hkr,h9,h9];simp only [List.toFinset_cons,qP,he]
       rcases hgo xa hxa xc hxc (fun e=>hac (by rw [e])) with
         ⟨pW,bW,pWI,bWI,y2,y5,y3,y4,hs', hs_r,hp', hpw1,h6,hex', hkm', hdm', hpa'⟩ |
         ⟨pW,bW,pWI,bWI,y2,y5,y3,y4,hs', hs_r,hp', hpw1,h6,hex', hkm', hdm', hpa'⟩
       · rw [List.nil_append,hfst] at hp'
         unfold jI at hpa';split at hpa';· cases hpa'
         simp only [show Nat.beq 2 0=false from rfl,qM2,↓reduceIte] at hpa'
         split at hpa';· cases hpa'
         split at hpa';· cases hpa'
         simp only [show Nat.beq 2 2=true from rfl,y9,Bool.not_false,Bool.and_self,↓reduceIte] at hpa';have hfit':(pW++bW).length+(bl kz1+bl kz2+bl ka+bl kc)≤b - 1:=by have:=hp'.length_eq;simp only [List.length_cons] at this;omega
         rw [y6 hp']
         exact zq ht hnR2 hd hkz ndW hp' hfit' hpw1 h6 (h5 xa hxa) (h5 xc hxc)
          (by rwa [← qf]) (by rwa [← qf])
          (by rw [jw,← qf,← qf];exact h7)
          (by rw [jw,← qf,← qf];exact hne1)
          (by rw [jw,← qf,← qf];exact hne2)
          (by rw [jw,← qf,← qf];exact hprop.1)
          (by rw [jw,← qf,← qf];exact hprop.2)
          hex' hkm' hpa'
       · rw [List.nil_append,hfst] at hp'
         unfold jI at hpa';split at hpa';· cases hpa'
         simp only [show Nat.beq 2 0=false from rfl,qM2,↓reduceIte] at hpa'
         split at hpa';· cases hpa'
         split at hpa';· cases hpa'
         simp only [show Nat.beq 2 2=true from rfl,y9,Bool.not_false,Bool.and_self,↓reduceIte] at hpa';have hfit':(pW++bW).length+(bl kz2+bl kz1+bl kc+bl ka)≤b - 1:=by have:=hp'.length_eq;simp only [List.length_cons] at this;omega
         have f:=jM hd (qa (W xa.w)) (qa (W xc.w))
         have p6:(bin d (qa (W xa.w)) (qa (W xc.w)) :: qb ka (W xa.w) (qb kc (W xc.w) (qb kz1 (qa (W xa.w)) (qb kz2 (qa (W xc.w)) (((s.map W).erase (W xa.w)).erase (W xc.w)))))).toFinset =
           (bin d (qa (W xc.w)) (qa (W xa.w)) :: qb kc (W xc.w) (qb ka (W xa.w) (qb kz2 (qa (W xc.w)) (qb kz1 (qa (W xa.w)) (((s.map W).erase (W xc.w)).erase (W xa.w)))))).toFinset:=by
          rw [f]
          have y8:∀ (k:Bool) (x:qn) (l:List qn),(qb k x l).toFinset=qA k x l.toFinset:=fun k x l=>by
           cases k <;> simp only [qb,qA,qM2,↓reduceIte,List.toFinset_cons]
          have y1:∀ (k1 k2:Bool) (x1 x2:qn) (U:Finset qn),qA k1 x1 (qA k2 x2 U)=qA k2 x2 (qA k1 x1 U):=fun k1 k2 x1 x2 U=>by
           cases k1 <;> cases k2 <;> simp only [qA,qM2,↓reduceIte,Finset.insert_comm]
          have he1:(((s.map W).erase (W xa.w)).erase (W xc.w)).toFinset=(((s.map W).erase (W xc.w)).erase (W xa.w)).toFinset:=by
           ext v;simp only [qMi,(ndW.erase _).mem_erase_iff,ndW.mem_erase_iff]
           exact ⟨fun ⟨h1,h2,h3⟩=>⟨h2,h1,h3⟩,fun ⟨h1,h2,h3⟩=>⟨h2,h1,h3⟩⟩
          simp only [List.toFinset_cons,y8,he1];rw [y1 ka kc,y1 kz1 kz2]
         rw [p6,y6 hp']
         exact zq ht hnR2 hd hkz.symm ndW hp' hfit' hpw1 h6 (h5 xc hxc) (h5 xa hxa)
          (by rwa [← qf]) (by rwa [← qf])
          (by rw [jw,← qf,← qf,← f];exact h7)
          (by rw [jw,← qf,← qf,← f];exact hne2)
          (by rw [jw,← qf,← qf,← f];exact hne1)
          (by rw [jw,← qf,← qf,← f];exact hprop.1)
          (by rw [jw,← qf,← qf,← f];exact hprop.2)
          hex' hkm' hpa'
   · simp only [hb0,↓reduceIte] at h
     have hbe0:b=0:=qM3 hb0;exact zS ndW hTm z1 (fun hb=>by omega) (fun hb=>by omega) (fun hb=>by omega)
theorem kJ {R:List Nat} {T Tp b r:Nat} {t:Tabs2N} {nextB nextR1 nextR2:List (List Nat)}
  (f:T<2^64) (hr_le:r≤2) (ht:Tabs2NP R T Tp t)
  (hIB:jh T (b - 1) r nextB) (hIR1:jh T (b - 1) (r - 1) nextR1) (hIR2:jh T (b - 1) (r - 2) nextR2) :
  ∀ (Wpart:List (List Nat)) (hs:List Nat),
  vq T b r t.cuts.length nextB.length nextR1.length nextR2.length
    (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
    (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (Nat.sub (Nat.pow 2 t.chains.length) 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) (buildCB t.chains)
    (toC16 t.cuts) t.perms (toC16 nextB) (toC16 nextR1) (toC16 nextR2) Wpart hs=true →
  jh T b r Wpart:=by
 intro Wpart;induction Wpart with
 | nil=>intro _ _;exact Level2N_nil T b r
 | cons s rest ih =>
  intro hs h;unfold vq at h
  split at h
  · cases h
  · rename_i hs' hst
    exact fun x hx=>(List.mem_cons.mp hx).elim
     (·▸q1k f hr_le ht (fun sx h=>(hIB sx h).2.2) (fun sx h=>(hIR1 sx h).2.2) (fun sx h=>(hIR2 sx h).2.2) hst)
     (ih hs' h x)
def DagCfg2N (R:List Nat) (T Tp:Nat) (t:Tabs2N)
  (n0 blkM M N pow2N repM allM allD:Nat) (PM QM:List Nat) (CB:List (Nat×Q4)) (cuts:List (List jf)) : Prop:=
 T<2^64∧Tabs2NP R T Tp t∧n0=t.cuts.length∧M=t.mts.length∧N=t.xts.length ∧
 pow2N=Nat.pow 2 t.xts.length∧blkM=Nat.sub (Nat.pow 2 t.xts.length) 1∧repM=mkRep t.xts.length t.mts.length ∧
 allM=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1∧allD=Nat.sub (Nat.pow 2 t.chains.length) 1 ∧
 PM=t.mts.map (Nat.pow 2)∧QM=t.xts.map (Nat.pow 2)∧CB=buildCB t.chains∧cuts=toC16 t.cuts
def xQ (T:Nat) (t:Tabs2N) (n0 h6 M N f h5 h7 h8:Nat) (PM QM:List Nat) : Bool:=
 Nat.blt T (2^64)&&Nat.beq n0 t.cuts.length&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length &&
 Nat.beq f (Nat.pow 2 N)&&Nat.beq h6 (Nat.sub f 1)&&Nat.beq h5 (mkRep N M) &&
 Nat.beq h7 (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1)&&Nat.beq h8 (Nat.sub (Nat.pow 2 t.chains.length) 1) &&
 (PM==t.mts.map (Nat.pow 2))&&(QM==t.xts.map (Nat.pow 2))
theorem mkDagCfg2N {R T Tp t n0 blkM M N pow2N repM allM allD PM QM} (ht:Tabs2NP R T Tp t)
  (hc:xQ T t n0 blkM M N pow2N repM allM allD PM QM=true) :
  DagCfg2N R T Tp t n0 blkM M N pow2N repM allM allD PM QM (buildCB t.chains) (toC16 t.cuts):=by
 simp only [xQ,qM8,beq_iff_eq,Nat.blt_eq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hT,h0⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hallD⟩,hPM⟩,hQM⟩:=hc;have eM:=qM3 hM;have eN:=qM3 hN;subst eM eN;have epow:=qM3 hpow;subst epow
 exact ⟨hT,ht,qM3 h0,rfl,rfl,rfl,qM3 hblk,
  qM3 hrep,qM3 hall,qM3 hallD,hPM,hQM,rfl,rfl⟩
theorem levelStep2N {R T Tp t b r nextB nextR1 nextR2 Wpart n0 nlB nlR1 nlR2 blkM M N pow2N repM allM allD PM QM CB cuts nxB nxR1 nxR2}
  (hs:List Nat) (hr_le:Nat.blt r 3=true) (hC:DagCfg2N R T Tp t n0 blkM M N pow2N repM allM allD PM QM CB cuts)
  (hIB:jh T (b - 1) r nextB) (hIR1:jh T (b - 1) (r - 1) nextR1) (hIR2:jh T (b - 1) (r - 2) nextR2)
  (hnlB:nlB=nextB.length) (hnlR1:nlR1=nextR1.length) (hnlR2:nlR2=nextR2.length)
  (hnxB:nxB=toC16 nextB) (hnxR1:nxR1=toC16 nextR1) (hnxR2:nxR2=toC16 nextR2)
  (h:vq T b r n0 nlB nlR1 nlR2 blkM pow2N repM allM allD PM QM CB cuts t.perms nxB nxR1 nxR2 Wpart hs=true) :
  jh T b r Wpart:=by
 obtain ⟨hTlt,ht,e0,_,_,epow,eblk,erep,eall,eallD,ePM,eQM,eCB,ecuts⟩:=hC;subst e0 epow eblk erep eall eallD ePM eQM eCB ecuts hnlB hnlR1 hnlR2 hnxB hnxR1 hnxR2;exact kJ hTlt (by rw [Nat.blt_eq] at hr_le;omega) ht hIB hIR1 hIR2 Wpart hs h
private lemma q15 (w:List qn) (g:Gate)
   (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2) :
   (gv w g∈w∨¬q7 (gv w g)) ∨
   (isNot g=false∧∃ d a c,d<2∧a∈w∧c∈w∧q7 a∧q7 c∧a≠c∧gv w g=bin d a c) ∨
   (isNot g=true∧∃ a,a∈w∧q7 a∧gv w g=qa a):=by
 obtain ⟨op,l⟩:=g;obtain ⟨ho,hl⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho
 have f:∀ i,w.getD i zero∈w∨¬q7 (w.getD i zero):=fun i=>by
   simp only [List.getD_eq_getElem?_getD];cases hw:w[i]? with | none=>exact Or.inr (fun hp=>hp.1 rfl) | some v=>exact Or.inl (List.mem_of_getElem? hw)
 have h5:∀ (d:Nat) (isOr:Bool) (_:d<2) (_:∀ a c,v5 isOr a c=bin d a c) (a c:qn),
     (a∈w∨¬q7 a) → (c∈w∨¬q7 c) →
     (bin d a c∈w∨¬q7 (bin d a c)) ∨
     ∃ d' a' c', d' < 2∧a'∈w∧c'∈w∧q7 a'∧q7 c'∧a'≠c'∧bin d a c=bin d' a' c':=fun d isOr hd hpeq a c ha hc=>by
   by_cases hp:q7 (bin d a c)
   · by_cases hm:bin d a c∈w
     · exact Or.inl (Or.inl hm)
     · have h6:∀ {y:qn},(y∈w∨¬q7 y) → bin d a c=y → False:=fun hy he =>
        hm (he.symm▸hy.resolve_right fun h=>h (he▸hp))
       have h7:∀ {v:qn},(v=zero∨v=ze) → bin d a c=v → False:=fun hv he =>
        hv.elim (fun e=>hp.1 (he.trans e)) (fun e=>hp.2 (he.trans e))
       have pa:q7 a:=⟨fun h0=>by
          subst h0;cases isOr
          · exact h7 (Or.inl rfl) (qh fun r=>by rw [← hpeq,qu,qp];rfl)
          · exact h6 hc (qh fun r=>by rw [← hpeq,qu,qp];rfl),
        fun h1=>by
          subst h1;cases isOr
          · exact h6 hc (qh fun r=>by rw [← hpeq,qu,qB];rfl)
          · exact h7 (Or.inr rfl) (qh fun r=>by rw [← hpeq,qu,qB];rfl)⟩
       have pc:q7 c:=⟨fun h0=>by
          subst h0;cases isOr
          · exact h7 (Or.inl rfl) (qh fun r=>by rw [← hpeq,qu,qp];simp)
          · exact h6 ha (qh fun r=>by rw [← hpeq,qu,qp];simp),
        fun h1=>by
          subst h1;cases isOr
          · exact h6 ha (qh fun r=>by rw [← hpeq,qu,qB];simp)
          · exact h7 (Or.inr rfl) (qh fun r=>by rw [← hpeq,qu,qB];simp)⟩
       have hac:a≠c:=fun he=>by
        subst he;exact h6 ha (qh fun r=>by rw [← hpeq,qu];cases isOr <;> cases bit r a <;> rfl)
       exact Or.inr ⟨d,a,c,hd,ha.resolve_right (fun h=>h pa),hc.resolve_right (fun h=>h pc),pa,pc,hac,rfl⟩
   · exact Or.inl (Or.inr hp)
 rcases ho with rfl | rfl | rfl
 · cases l with
   | nil=>exact Or.inl (Or.inr (fun hp=>hp.2 rfl))
   | cons i l=>cases l with
     | nil =>
       have h1:gv w ⟨GateOp.and,[i]⟩=w.getD i zero:=qh fun r=>by
        simp only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil];rw [qu,qB];simp
       rw [h1];exact Or.inl (f i)
     | cons j l=>cases l with
       | nil =>
        have h2:gv w ⟨GateOp.and,[i,j]⟩=bin 0 (w.getD i zero) (w.getD j zero):=qh fun r=>by
          simp only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil];rw [qu,qu,qB,qE];simp
        rw [h2];exact (h5 0 false (by omega) (fun _ _=>rfl) _ _ (f i) (f j)).imp id (fun h=>Or.inl ⟨rfl,h⟩)
       | cons _ _=>simp only [List.length_cons] at hl;omega
 · cases l with
   | nil=>exact Or.inl (Or.inr (fun hp=>hp.1 rfl))
   | cons i l=>cases l with
     | nil =>
       have h1:gv w ⟨GateOp.or,[i]⟩=w.getD i zero:=qh fun r=>by
        simp only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil];rw [qu,qp];simp
       rw [h1];exact Or.inl (f i)
     | cons j l=>cases l with
       | nil =>
        have h2:gv w ⟨GateOp.or,[i,j]⟩=bin 1 (w.getD i zero) (w.getD j zero):=qh fun r=>by
          simp only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil];rw [qu,qu,qp,qE];simp
        rw [h2];exact (h5 1 true (by omega) (fun _ _=>rfl) _ _ (f i) (f j)).imp id (fun h=>Or.inl ⟨rfl,h⟩)
       | cons _ _=>simp only [List.length_cons] at hl;omega
 · cases l with
   | nil =>
     have h0:gv w ⟨GateOp.not,[]⟩=ze:=qh fun r=>by
       simp only [gv,List.map_nil,List.headD_nil];rw [qo,qp,qB];rfl
     rw [h0];exact Or.inl (Or.inr fun hp=>hp.2 rfl)
   | cons i _ =>
     change (qa (w.getD i zero)∈w∨¬q7 (qa (w.getD i zero)))∨_
     by_cases hm:qa (w.getD i zero)∈w;· exact Or.inl (Or.inl hm)
     by_cases hp:q7 (qa (w.getD i zero))
     · have pa:q7 (w.getD i zero):=
        ⟨fun h0=>hp.2 (by rw [h0];exact qh fun r=>by rw [qo,qp,qB];rfl),
         fun h1=>hp.1 (by rw [h1];exact qh fun r=>by rw [qo,qB,qp];rfl)⟩
       exact Or.inr (Or.inr ⟨rfl,w.getD i zero,(f i).resolve_right (fun h=>h pa),pa,rfl⟩)
     · exact Or.inl (Or.inr hp)
private inductive Op2N where
 | bin (d:Nat) (a c:qn)
 | unot (a:qn)
private def Op2N.isNot:Op2N → Bool
 | .bin _ _ _=>false
 | .unot _=>true
private def qR:List Op2N → Nat
 | []=>0
 | Op2N.bin _ _ _ :: rest=>qR rest+1
 | Op2N.unot _ :: rest=>qR rest
private def q9:List Op2N → Nat
 | []=>0
 | Op2N.bin _ _ _ :: rest=>q9 rest
 | Op2N.unot _ :: rest=>q9 rest+1
private def qj:List Op2N → Nat
 | []=>0
 | Op2N.bin _ _ _ :: rest=>qj rest
 | Op2N.unot _ :: rest=>rest.length+qj rest
private lemma jR (P:List Op2N) : P.length=qR P+q9 P:=by
 induction P with
 | nil=>rfl
 | cons op rest ih=>cases op <;> simp only [List.length_cons,qR,q9] <;> omega
private def qV:List Op2N → Finset qn → Prop
 | [],_=>True
 | Op2N.bin d a c :: rest,W =>
  d<2∧a∈W∧c∈W∧q7 a∧q7 c∧a≠c∧q7 (bin d a c)∧bin d a c∉W ∧
  qV rest (insert (bin d a c) W)
 | Op2N.unot a :: rest,W =>
  a∈W∧q7 a∧qa a∉W∧qV rest (insert (qa a) W)
private def je:List Op2N → Finset qn → Finset qn
 | [],W=>W
 | Op2N.bin d a c :: rest,W=>je rest (insert (bin d a c) W)
 | Op2N.unot a :: rest,W=>je rest (insert (qa a) W)
private lemma jS {f b r S} (h:Live2NF f b r S) :
  ∀ W:Finset qn,S⊆W →
    ∃ Q:List Op2N,qV Q W∧f∈je Q W∧qR Q≤b∧q9 Q≤r:=by
 classical
 have hmem_sub:∀ {Q W},W⊆je Q W:=by
  intro Q;induction Q with
  | nil=>intro W;exact Finset.Subset.refl _
  | cons op rest ih =>
    intro W;cases op with
    | bin d a c=>exact (Finset.subset_insert _ _).trans ih
    | unot a=>exact (Finset.subset_insert _ _).trans ih
 have h8:∀ {b r W a c d} (hd:d<2) (ha:q7 a) (hc:q7 c) (hac:a≠c)
    (h6:a∈W) (h9:c∈W) (hpz:q7 (bin d a c)),
    (∃ Q,qV Q (insert (bin d a c) W)∧f∈je Q (insert (bin d a c) W)∧qR Q≤b∧q9 Q≤r) →
    ∃ Q,qV Q W∧f∈je Q W∧qR Q≤b+1∧q9 Q≤r:=by
  intro b r W a c d hd ha hc hac h6 h9 hpz ⟨Q,hQ,ht,hb,hr⟩
  by_cases hz:bin d a c∈W
  · rw [Finset.insert_eq_of_mem hz] at hQ ht
    exact ⟨Q,hQ,ht,by omega,hr⟩
  · exact ⟨Op2N.bin d a c :: Q,⟨hd,h6,h9,ha,hc,hac,hpz,hz,hQ⟩,ht,by simp [qR];omega,hr⟩
 have h7:∀ {b r W a} (ha:q7 a) (h6:a∈W),
    (∃ Q,qV Q (insert (qa a) W)∧f∈je Q (insert (qa a) W)∧qR Q≤b∧q9 Q≤r) →
    ∃ Q,qV Q W∧f∈je Q W∧qR Q≤b∧q9 Q≤r+1:=by
  intro b r W a ha h6 ⟨Q,hQ,ht,hb,hr⟩
  by_cases hz:qa a∈W
  · rw [Finset.insert_eq_of_mem hz] at hQ ht
    exact ⟨Q,hQ,ht,hb,by omega⟩
  · exact ⟨Op2N.unot a :: Q,⟨h6,ha,hz,hQ⟩,ht,hb,by simp [q9];omega⟩
 have h2n:=qr h;clear h
 induction h2n with
 | stop =>
  intro W h5;exact ⟨[],trivial,h5 (Finset.mem_singleton_self _),Nat.zero_le _,Nat.zero_le _⟩
 | @binary b r U a c d hd ha hc hac _ tail ih =>
  intro W h5;have h6:a∈W:=h5 (qM4 ..);have h9:c∈W:=h5 (qM0 (qM4 ..));have hUw:U⊆W:=fun x hx=>h5 (qM0 (qM0 hx));have hsub':insert (bin d a c) U⊆insert (bin d a c) W:=Finset.insert_subset_insert _ hUw;exact h8 hd ha hc hac h6 h9 (jV tail _ (qM4 ..)) (ih _ hsub')
 | @unot b r U a ha _ tail ih =>
  intro W h5;have h6:a∈W:=h5 (qM4 ..);have hUw:U⊆W:=fun x hx=>h5 (qM0 hx);have hsub':insert (qa a) U⊆insert (qa a) W:=Finset.insert_subset_insert _ hUw;exact h7 ha h6 (ih _ hsub')
private lemma zA {f:qn} (hp:q7 f) :
  ∀ (m:Nat×Nat×Nat) (P:List Op2N) (W:Finset qn),
   m=(q9 P,P.length,qj P) →
   qV P W → f∈je P W → q9 P≤2 →
   ∃ b r S,b≤qR P∧r≤q9 P∧S⊆W∧Live2NF f b r S:=by
 classical
 intro m
 induction m using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)) with
 | h m ih =>
  intro P W hm hV ht hn2
  have h5:∀ (P':List Op2N) (W':Finset qn),
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P') (q9 P,P.length,qj P) →
    qV P' W' → f∈je P' W' → q9 P'≤2 →
    ∃ b r S,b≤qR P'∧r≤q9 P'∧S⊆W'∧Live2NF f b r S:=fun P' W' hlt hV' ht' hn2' =>
   ih _ (hm▸hlt) P' W' rfl hV' ht' hn2'
  cases P with
  | nil =>
   exact ⟨0,0,{f},Nat.zero_le _,Nat.zero_le _,Finset.singleton_subset_iff.mpr ht,Live2NF.stop hp⟩
  | cons op rest =>
   cases op with
   | bin d a c =>
    obtain ⟨hd,h8,x2,ha,hc,hac,hpz,u5,w7⟩:=hV
    have hlt:Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 rest,rest.length,qj rest)
       (q9 (Op2N.bin d a c :: rest),(Op2N.bin d a c :: rest).length,qj (Op2N.bin d a c :: rest)):=
      Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))
    obtain ⟨b,r,S,hb,hr,y1,y0⟩:=h5 rest (insert (bin d a c) W) hlt w7 ht hn2
    by_cases hzm:bin d a c∈S
    · let U:=S.erase (bin d a c)
      have hUw:U⊆W:=fun x hx=>by
       have:=y1 (Finset.mem_erase.mp hx).2
       exact (Finset.mem_insert.mp this).resolve_left (Finset.mem_erase.mp hx).1
      have v2:bin d a c∉insert a (insert c U):=fun h=>by
       rcases Finset.mem_insert.mp h with h1 | h2
       · exact u5 (by rw [h1];exact h8)
       · rcases Finset.mem_insert.mp h2 with h3 | h4
         · exact u5 (by rw [h3];exact x2)
         · exact u5 (hUw h4)
      have hnf':Live2NF f b r (insert (bin d a c) U):=(Finset.insert_erase hzm).symm▸y0
      exact ⟨b+1,r,insert a (insert c U),by simp only [qR];omega,hr,
       Finset.insert_subset h8 (Finset.insert_subset x2 hUw),Live2NF.binary hd ha hc hac v2 hnf'⟩
    · have hSw:S⊆W:=fun x hx=>(Finset.mem_insert.mp (y1 hx)).resolve_left fun e=>hzm (e▸hx)
      exact ⟨b,r,S,by simp only [qR];omega,hr,hSw,y0⟩
   | unot a =>
    obtain ⟨h8,ha,h9,w7⟩:=hV
    by_cases u1:qa a=f
    · have u7:a=qa f:=by rw [← u1,jc]
      exact ⟨0,1,{qa f},Nat.zero_le _,by simp only [q9];omega,
       Finset.singleton_subset_iff.mpr (u7▸h8),Live2NF.stopNot hp⟩
    · cases rest with
      | nil =>
       have u2:f∈W:=(Finset.mem_insert.mp ht).resolve_left (Ne.symm u1);exact ⟨0,0,{f},Nat.zero_le _,Nat.zero_le _,Finset.singleton_subset_iff.mpr u2,Live2NF.stop hp⟩
      | cons hg rest2 =>
       cases hg with
       | bin d x y =>
         obtain ⟨hd,hx1,hy1,hx,hy,hxy,hpw,y2,p5⟩:=w7
         by_cases huse:x=qa a∨y=qa a
         ·
           have w6:∃ (c:qn),c∈W∧q7 c∧a≠c ∧
               bin d (qa a) c=bin d x y ∧
               bin d (qa a) c∉insert (qa a) W∧q7 (bin d (qa a) c):=by
             rcases huse with rfl | rfl
             · have w8:y∈W:=(Finset.mem_insert.mp hy1).resolve_left hxy.symm
               have hi:a≠y:=fun e=>jH d hd a (e▸hpw);exact ⟨y,w8,hy,hi,rfl,y2,hpw⟩
             · have w9:x∈W:=(Finset.mem_insert.mp hx1).resolve_left hxy
               have hk:a≠x:=fun e=>jH d hd a (by subst e;rw [jM hd (qa a) a];exact hpw)
               have hcm:=jM hd (qa a) x;exact ⟨x,w9,hx,hk,hcm,hcm▸y2,hcm▸hpw⟩
           obtain ⟨c,x2,hc,hac,y3,p6,z0⟩:=w6;set w:=bin d (qa a) c;have hVr2':qV rest2 (insert w (insert (qa a) W)):=y3▸p5;have ht2':f∈je rest2 (insert w (insert (qa a) W)):=y3▸ht
           have w5:Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 rest2,rest2.length,qj rest2)
               (q9 (Op2N.unot a :: Op2N.bin d x y :: rest2),(Op2N.unot a :: Op2N.bin d x y :: rest2).length,qj (Op2N.unot a :: Op2N.bin d x y :: rest2)):=
             Prod.Lex.left _ _ (by simp only [q9];omega)
           obtain ⟨b,r,S,hb,hr,y1,y0⟩:=h5 rest2 (insert w (insert (qa a) W)) w5 hVr2' ht2' (by simp only [q9] at hn2;omega)
           by_cases y6:w∈S
           · let S1:=S.erase w
             have p9:S1⊆insert (qa a) W:=fun v hv =>
               (Finset.mem_insert.mp (y1 (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
             have hnez:w≠qa a:=fun e=>p6 (e▸qM4 ..);have x1:w∉W:=fun hm=>p6 (qM0 hm)
             let U:=S1.erase (qa a)
             have hUw:U⊆W:=fun v hv =>
               (Finset.mem_insert.mp (p9 (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
             have h7:qa a∉insert a (insert c U):=fun hm=>by
               rcases Finset.mem_insert.mp hm with h1 | h2
               · exact h9 (by rw [h1];exact h8)
               · rcases Finset.mem_insert.mp h2 with h3 | h4
                 · exact h9 (by rw [h3];exact x2)
                 · exact h9 (hUw h4)
             have y5:w∉insert a (insert c U):=fun hm=>by
               rcases Finset.mem_insert.mp hm with h1 | h2
               · exact x1 (by rw [h1];exact h8)
               · rcases Finset.mem_insert.mp h2 with h3 | h4
                 · exact x1 (by rw [h3];exact x2)
                 · exact x1 (hUw h4)
             have y9:Live2NF f b r (insert w (qA (decide (qa a∈S1)) (qa a) U)):=by
               by_cases hzm:qa a∈S1
               · simp only [qA,hzm,decide_true,↓reduceIte]
                 have heq:insert w (insert (qa a) U)=S:=by dsimp only [U,S1];rw [Finset.insert_erase hzm,Finset.insert_erase y6]
                 exact heq▸y0
               · simp only [qA,hzm,decide_false,qM2,↓reduceIte]
                 have heq:insert w U=S:=by dsimp only [U,S1];rw [Finset.erase_eq_of_notMem hzm,Finset.insert_erase y6]
                 exact heq▸y0
             exact ⟨b+1,r+1,insert a (insert c U),by simp only [qR];omega,by simp only [q9];omega,
               Finset.insert_subset h8 (Finset.insert_subset x2 hUw),
               Live2NF.fused1 hd ha hc hac h7 y5 hnez y9⟩
           ·
             have hS_sub:S⊆insert (qa a) W:=fun v hv=>(Finset.mem_insert.mp (y1 hv)).resolve_left fun e=>y6 (e▸hv);obtain ⟨Q,z3,z2,v0,u8⟩:=jS y0 (insert (qa a) W) hS_sub
             let P':=Op2N.unot a :: Q
             have hP'V:qV P' W:=⟨h8,ha,h9,z3⟩
             have u9:Q.length≤rest2.length:=by
               have h1:=jR Q;have h2:=jR rest2;omega
             have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
                 (q9 (Op2N.unot a :: Op2N.bin d x y :: rest2),(Op2N.unot a :: Op2N.bin d x y :: rest2).length,qj (Op2N.unot a :: Op2N.bin d x y :: rest2)):=by
               have u3:q9 P'≤q9 (Op2N.unot a :: Op2N.bin d x y :: rest2):=by simp only [P', q9];omega
               rcases Nat.lt_or_eq_of_le u3 with u4 | heq_n
               · exact Prod.Lex.left _ _ u4
               · rw [heq_n];exact Prod.Lex.right _ (Prod.Lex.left _ _ (by simp only [P', List.length_cons];omega))
             obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V z2 (by simp only [P', q9] at *;omega)
             exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;omega,by simp only [P', q9] at hr' ⊢;omega,hsub', hnf'⟩
         ·
           push_neg at huse;have w9:x∈W:=(Finset.mem_insert.mp hx1).resolve_left huse.1;have w8:y∈W:=(Finset.mem_insert.mp hy1).resolve_left huse.2;have x1:bin d x y∉W:=fun hm=>y2 (qM0 hm);have q0:qa a≠bin d x y:=fun e=>y2 (e▸qM4 ..);have h7:qa a∉insert (bin d x y) W:=fun hm=>(Finset.mem_insert.mp hm).elim q0 h9
           have h6:insert (qa a) (insert (bin d x y) W)=insert (bin d x y) (insert (qa a) W):=Finset.insert_comm ..
           let P':=Op2N.bin d x y :: Op2N.unot a :: rest2
           have hP'V:qV P' W:=⟨hd,w9,w8,hx,hy,hxy,hpw,x1,qM0 h8,ha,h7,h6▸p5⟩;have hP't:f∈je P' W:=by change f∈je rest2 (insert (qa a) (insert (bin d x y) W));rw [h6];exact ht
           have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
               (q9 (Op2N.unot a :: Op2N.bin d x y :: rest2),(Op2N.unot a :: Op2N.bin d x y :: rest2).length,qj (Op2N.unot a :: Op2N.bin d x y :: rest2)):=by
             have e1:q9 P'=q9 (Op2N.unot a :: Op2N.bin d x y :: rest2):=by simp only [P', q9]
             have e2:P'.length=(Op2N.unot a :: Op2N.bin d x y :: rest2).length:=by simp only [P', List.length_cons]
             rw [e1,e2];exact Prod.Lex.right _ (Prod.Lex.right _ (by simp only [P', qj,List.length_cons];omega))
           obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V hP't (by simp only [P', q9] at *;omega)
           exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;exact hb', by simp only [P', q9] at hr' ⊢;exact hr', hsub', hnf'⟩
       | unot c =>
         obtain ⟨hc1,hc,y7,p5⟩:=w7;have w1:c≠qa a:=fun e=>y7 (by rw [e,jc];exact qM0 h8)
         have x2:c∈W:=(Finset.mem_insert.mp hc1).resolve_left w1;have p4:qa c∉W:=fun hm=>y7 (qM0 hm);have hac:a≠c:=fun e=>y7 (e▸qM4 ..);have y4:q9 rest2=0:=by simp only [q9] at hn2;omega
         by_cases v1:qa c=f
         · have u6:c=qa f:=by rw [← v1,jc]
           exact ⟨0,1,{qa f},Nat.zero_le _,by simp only [q9];omega,
             Finset.singleton_subset_iff.mpr (u6▸x2),Live2NF.stopNot hp⟩
         · cases rest2 with
           | nil =>
             have u2:f∈W:=((Finset.mem_insert.mp ht).resolve_left (Ne.symm v1) |> Finset.mem_insert.mp).resolve_left (Ne.symm u1);exact ⟨0,0,{f},Nat.zero_le _,Nat.zero_le _,Finset.singleton_subset_iff.mpr u2,Live2NF.stop hp⟩
           | cons k2 rest3 =>
             cases k2 with
             | unot e=>simp only [q9] at y4;omega
             | bin d x y =>
               obtain ⟨hd,hx2,hy2,hx,hy,hxy,hpw,y8,p7⟩:=p5
               by_cases huse_a:x=qa a∨y=qa a
               · by_cases huse_c:x=qa c∨y=qa c
                 ·
                   have y3:bin d (qa a) (qa c)=bin d x y:=by
                     rcases huse_a with rfl | rfl <;> rcases huse_c with h | h
                     · exact absurd (vL h) hac
                     · rw [h]
                     · rw [h];exact jM hd (qa a) (qa c)
                     · exact absurd (vL h) hac
                   set w:=bin d (qa a) (qa c);have hVr3':qV rest3 (insert w (insert (qa c) (insert (qa a) W))):=y3▸p7;have ht3':f∈je rest3 (insert w (insert (qa c) (insert (qa a) W))):=y3▸ht;have z1:w∉insert (qa c) (insert (qa a) W):=y3▸y8
                   have w4:Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 rest3,rest3.length,qj rest3)
                       (q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3),
                        (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length,
                        qj (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3)):=
                     Prod.Lex.left _ _ (by simp only [q9];omega)
                   obtain ⟨b,r,S,hb,hr,y1,y0⟩:=h5 rest3 (insert w (insert (qa c) (insert (qa a) W))) w4 hVr3' ht3' (by simp only [q9] at y4;omega)
                   have hr0:r=0:=by simp only [q9] at y4;omega
                   subst hr0
                   by_cases y6:w∈S
                   · let S1:=S.erase w
                     have k1:S1⊆insert (qa c) (insert (qa a) W):=fun v hv =>
                       (Finset.mem_insert.mp (y1 (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
                     have hne1:w≠qa a:=fun e=>z1 (e▸qM0 (qM4 ..));have hne2:w≠qa c:=fun e=>z1 (e▸qM4 ..);have x1:w∉W:=fun hm=>z1 (qM0 (qM0 hm))
                     by_cases hkeep:qa a∈S1∨qa c∈S1
                     · let U:=(S1.erase (qa a)).erase (qa c)
                       have hUw:U⊆W:=fun v hv=>by
                         have h1:=Finset.mem_erase.mp hv;have h2:=Finset.mem_erase.mp h1.2;exact ((Finset.mem_insert.mp (k1 h2.2)).resolve_left h1.1 |> Finset.mem_insert.mp).resolve_left h2.1
                       have h7:qa a∉insert a (insert c U):=fun hm =>
                         (Finset.mem_insert.mp hm).elim (fun h=>h9 (by rw [h];exact h8)) fun hm =>
                           (Finset.mem_insert.mp hm).elim (fun h=>h9 (by rw [h];exact x2)) fun h=>h9 (hUw h)
                       have hnc_in:qa c∉insert a (insert c U):=fun hm =>
                         (Finset.mem_insert.mp hm).elim (fun h=>p4 (by rw [h];exact h8)) fun hm =>
                           (Finset.mem_insert.mp hm).elim (fun h=>p4 (by rw [h];exact x2)) fun h=>p4 (hUw h)
                       have y5:w∉insert a (insert c U):=fun hm =>
                         (Finset.mem_insert.mp hm).elim (fun h=>x1 (by rw [h];exact h8)) fun hm =>
                           (Finset.mem_insert.mp hm).elim (fun h=>x1 (by rw [h];exact x2)) fun h=>x1 (hUw h)
                       have hkz:decide (qa a∈S1)=true∨decide (qa c∈S1)=true:=by
                         simpa only [decide_eq_true_eq] using hkeep
                       have y9:Live2NF f b 0 (insert w (qA (decide (qa a∈S1)) (qa a) (qA (decide (qa c∈S1)) (qa c) U))):=by
                         by_cases h1:qa a∈S1 <;> by_cases h2:qa c∈S1
                         · simp only [qA,h1,h2,decide_true,↓reduceIte]
                           have w3:qa c∈S1.erase (qa a):=Finset.mem_erase.mpr ⟨fun e=>hac (vL e).symm,h2⟩
                           have heq:insert w (insert (qa a) (insert (qa c) U))=S:=by
                            dsimp only [U];rw [Finset.insert_erase w3,Finset.insert_erase h1,Finset.insert_erase y6]
                           exact heq▸y0
                         · simp only [qA,h1,h2,decide_true,decide_false,qM2,↓reduceIte]
                           have w2:qa c∉S1.erase (qa a):=fun hm=>h2 (Finset.mem_erase.mp hm).2
                           have heq:insert w (insert (qa a) U)=S:=by
                            dsimp only [U];rw [Finset.erase_eq_of_notMem w2,Finset.insert_erase h1,Finset.insert_erase y6]
                           exact heq▸y0
                         · simp only [qA,h1,h2,decide_true,decide_false,qM2,↓reduceIte]
                           have heq:insert w (insert (qa c) U)=S:=by
                            dsimp only [U];rw [Finset.erase_eq_of_notMem h1,Finset.insert_erase h2,Finset.insert_erase y6]
                           exact heq▸y0
                         · rcases hkeep with h | h <;> contradiction
                       exact ⟨b+1,2,insert a (insert c U),by simp only [qR];omega,by simp only [q9];omega,
                         Finset.insert_subset h8 (Finset.insert_subset x2 hUw),
                         Live2NF.fused2 hd ha hc hac hkz h7 hnc_in y5 hne1 hne2 y9⟩
                     ·
                       push_neg at hkeep
                       have hSw:S⊆insert w W:=fun v hv=>by
                         by_cases hvw:v=w
                         · exact hvw▸qM4 ..
                         · have u0:v∈S1:=Finset.mem_erase.mpr ⟨hvw,hv⟩
                           have:=((Finset.mem_insert.mp (k1 u0)).resolve_left (fun e=>hkeep.2 (e▸u0)) |> Finset.mem_insert.mp).resolve_left (fun e=>hkeep.1 (e▸u0))
                           exact qM0 this
                       set d':=1 - d;have hd':d' < 2:=by omega
                       set w':=bin d' a c;have hdm:w=qa w':=xm hd a c
                       have hpw':q7 w':=by
                         have z0:q7 w:=y3▸hpw;rw [hdm] at z0;rw [← jc w'];exact ju z0
                       by_cases hw'W:w'∈W
                       · obtain ⟨Q,z3,z2,v0,u8⟩:=jS y0 (insert (qa w') W) (hdm▸hSw)
                         let P':=Op2N.unot w' :: Q
                         have hP'V:qV P' W:=⟨hw'W,hpw', hdm▸x1,z3⟩
                         have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
                            (q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3),
                             (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length,
                             qj (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3)):=
                           Prod.Lex.left _ _ (by simp only [P', q9];omega)
                         obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V z2 (by simp only [P', q9];omega)
                         exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;omega,by simp only [P', q9] at hr' ⊢;omega,hsub', hnf'⟩
                       · have p8:S⊆insert (qa w') (insert w' W):=hSw.trans (hdm▸Finset.insert_subset_insert _ (Finset.subset_insert _ _))
                         obtain ⟨Q,z3,z2,v0,u8⟩:=jS y0 (insert (qa w') (insert w' W)) p8
                         let P':=Op2N.bin d' a c :: Op2N.unot w' :: Q
                         have hnw':qa w'∉insert w' W:=fun hm=>(Finset.mem_insert.mp hm).elim (vX w') (hdm▸x1);have hP'V:qV P' W:=⟨hd', h8,x2,ha,hc,hac,hpw', hw'W,qM4 ..,hpw', hnw', z3⟩
                         have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
                            (q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3),
                             (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length,
                             qj (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3)):=
                           Prod.Lex.left _ _ (by simp only [P', q9];omega)
                         obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V z2 (by simp only [P', q9];omega)
                         exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;omega,by simp only [P', q9] at hr' ⊢;omega,hsub', hnf'⟩
                   ·
                     have hS_sub:S⊆insert (qa c) (insert (qa a) W):=fun v hv=>(Finset.mem_insert.mp (y1 hv)).resolve_left fun e=>y6 (e▸hv);obtain ⟨Q,z3,z2,v0,u8⟩:=jS y0 (insert (qa c) (insert (qa a) W)) hS_sub
                     let P':=Op2N.unot a :: Op2N.unot c :: Q
                     have hP'V:qV P' W:=⟨h8,ha,h9,hc1,hc,y7,z3⟩
                     have u9:Q.length≤rest3.length:=by
                       have h1:=jR Q;have h2:=jR rest3;omega
                     have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
                         (q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3),
                          (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length,
                          qj (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3)):=by
                       have e1:q9 P'=q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3):=by simp only [P', q9] at *;omega
                       rw [e1];exact Prod.Lex.right _ (Prod.Lex.left _ _ (by simp only [P', List.length_cons];omega))
                     obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V z2 (by simp only [P', q9];omega)
                     exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;omega,by simp only [P', q9] at hr' ⊢;omega,hsub', hnf'⟩
                 ·
                   push_neg at huse_c;have hx1:x∈insert (qa a) W:=(Finset.mem_insert.mp hx2).resolve_left huse_c.1;have hy1:y∈insert (qa a) W:=(Finset.mem_insert.mp hy2).resolve_left huse_c.2;have y2:bin d x y∉insert (qa a) W:=fun hm=>y8 (qM0 hm);have q2:qa c≠bin d x y:=fun e=>y8 (e▸qM4 ..)
                   have hnc_in:qa c∉insert (bin d x y) (insert (qa a) W):=fun hm=>(Finset.mem_insert.mp hm).elim q2 y7;have h6:insert (qa c) (insert (bin d x y) (insert (qa a) W))=insert (bin d x y) (insert (qa c) (insert (qa a) W)):=Finset.insert_comm ..
                   let P':=Op2N.unot a :: Op2N.bin d x y :: Op2N.unot c :: rest3
                   have hP'V:qV P' W:=⟨h8,ha,h9,hd,hx1,hy1,hx,hy,hxy,hpw,y2,qM0 hc1,hc,hnc_in,h6▸p7⟩;have hP't:f∈je P' W:=by change f∈je rest3 (insert (qa c) (insert (bin d x y) (insert (qa a) W)));rw [h6];exact ht
                   have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
                       (q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3),
                        (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length,
                        qj (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3)):=by
                     have e1:q9 P'=q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3):=by simp only [P', q9]
                     have e2:P'.length=(Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length:=by simp only [P', List.length_cons]
                     rw [e1,e2];exact Prod.Lex.right _ (Prod.Lex.right _ (by simp only [P', qj,List.length_cons];omega))
                   obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V hP't (by simp only [P', q9] at *;omega)
                   exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;exact hb', by simp only [P', q9] at hr' ⊢;exact hr', hsub', hnf'⟩
               ·
                 push_neg at huse_a
                 have hx1:x∈insert (qa c) W:=by
                   rcases Finset.mem_insert.mp hx2 with h | h
                   · exact h▸qM4 ..
                   · exact qM0 ((Finset.mem_insert.mp h).resolve_left huse_a.1)
                 have hy1:y∈insert (qa c) W:=by
                   rcases Finset.mem_insert.mp hy2 with h | h
                   · exact h▸qM4 ..
                   · exact qM0 ((Finset.mem_insert.mp h).resolve_left huse_a.2)
                 have y2:bin d x y∉insert (qa c) W:=fun hm =>
                   y8 ((Finset.mem_insert.mp hm).elim (fun h=>h▸qM4 ..) fun h=>qM0 (qM0 h))
                 have w0:qa a≠bin d x y:=fun e=>y8 (e▸qM0 (qM4 ..))
                 have h7:qa a∉insert (bin d x y) (insert (qa c) W):=fun hm =>
                   (Finset.mem_insert.mp hm).elim w0 fun hm =>
                     (Finset.mem_insert.mp hm).elim (fun e=>hac (vL e)) h9
                 have h6:insert (qa a) (insert (bin d x y) (insert (qa c) W))=insert (bin d x y) (insert (qa c) (insert (qa a) W)):=by
                   ext v;simp only [qM5];tauto
                 let P':=Op2N.unot c :: Op2N.bin d x y :: Op2N.unot a :: rest3
                 have hP'V:qV P' W:=⟨x2,hc,p4,hd,hx1,hy1,hx,hy,hxy,hpw,y2,
                   qM0 (qM0 h8),ha,h7,h6▸p7⟩
                 have hP't:f∈je P' W:=by change f∈je rest3 (insert (qa a) (insert (bin d x y) (insert (qa c) W)));rw [h6];exact ht
                 have hlt':Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q9 P', P'.length,qj P')
                     (q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3),
                      (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length,
                      qj (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3)):=by
                   have e1:q9 P'=q9 (Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3):=by simp only [P', q9]
                   have e2:P'.length=(Op2N.unot a :: Op2N.unot c :: Op2N.bin d x y :: rest3).length:=by simp only [P', List.length_cons]
                   rw [e1,e2];exact Prod.Lex.right _ (Prod.Lex.right _ (by simp only [P', qj,List.length_cons];omega))
                 obtain ⟨b', r', S', hb', hr', hsub', hnf'⟩:=h5 P' W hlt' hP'V hP't (by simp only [P', q9] at *;omega)
                 exact ⟨b', r', S', by simp only [P', qR] at hb' ⊢;exact hb', by simp only [P', q9] at hr' ⊢;exact hr', hsub', hnf'⟩
private lemma xv {h5:qn} (gs:List Gate) (w:List qn) (W0:Finset qn)
  (h8:∀ v,v∈W0↔v∈w∧q7 v)
  (legal:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
  (hp:q7 h5) (hout:h5∈jJ gs w) :
  ∃ P:List Op2N,qV P W0∧h5∈je P W0 ∧
    qR P≤gs.countP (fun g=>!isNot g)∧q9 P≤gs.countP isNot:=by
 classical
 induction gs generalizing w W0 with
 | nil=>exact ⟨[],trivial,(h8 h5).mpr ⟨hout,hp⟩,Nat.zero_le _,Nat.zero_le _⟩
 | cons g gs ih =>
  set z:=gv w g
  let W1:Finset qn:=if q7 z then insert z W0 else W0
  have y0:∀ v,v∈W1↔v∈w++[z]∧q7 v:=fun v=>by
    dsimp only [W1]
    by_cases hpz:q7 z
    · simp only [hpz,↓reduceIte,qM5,List.mem_append,List.mem_singleton,h8]
      exact ⟨fun h=>h.elim (fun e=>⟨Or.inr e,e▸hpz⟩) fun ⟨hw,hpv⟩=>⟨Or.inl hw,hpv⟩,
        fun ⟨h,hpv⟩=>h.elim (fun hw=>Or.inr ⟨hw,hpv⟩) Or.inl⟩
    · simp only [hpz,↓reduceIte,List.mem_append,List.mem_singleton,h8]
      exact ⟨fun ⟨hw,hpv⟩=>⟨Or.inl hw,hpv⟩,fun ⟨h,hpv⟩=>⟨h.resolve_right (fun e=>hpz (e▸hpv)),hpv⟩⟩
  obtain ⟨P,hPV,hPt,hPb,hPn⟩:=ih (w++[z]) W1 y0 (fun a ha=>legal a (qM1 _ ha)) hout
  have h6:∀ (h_same:z∈w∨¬q7 z),W1=W0:=fun h_same=>by
    dsimp only [W1];by_cases hpz:q7 z
    · simp only [hpz,↓reduceIte];exact Finset.insert_eq_of_mem ((h8 z).mpr ⟨h_same.resolve_right (· hpz),hpz⟩)
    · simp only [hpz,↓reduceIte]
  rcases q15 w g (legal g (List.mem_cons_self ..)) with x2 | ⟨h9,d,a,c,hd,ha,hc,pa,pc,hac,f⟩ | ⟨h9,a,ha,pa,f⟩
  · rw [h6 x2] at hPV hPt
    exact ⟨P,hPV,hPt,by rw [List.countP_cons];cases isNot g <;> simp <;> omega,by rw [List.countP_cons];cases isNot g <;> simp <;> omega⟩
  · by_cases x1:z∈w
    · rw [h6 (Or.inl x1)] at hPV hPt
      exact ⟨P,hPV,hPt,by rw [List.countP_cons];cases isNot g <;> simp <;> omega,by rw [List.countP_cons];cases isNot g <;> simp <;> omega⟩
    · by_cases hpz:q7 z
      · have h7:W1=insert z W0:=if_pos hpz
        rw [h7] at hPV hPt;change z=bin d a c at f;rw [f] at hPV hPt hpz x1
        exact ⟨Op2N.bin d a c :: P,
         ⟨hd,(h8 a).mpr ⟨ha,pa⟩,(h8 c).mpr ⟨hc,pc⟩,pa,pc,hac,hpz,fun hm=>x1 ((h8 _).mp hm).1,hPV⟩,
         hPt,by rw [List.countP_cons,h9];simp [qR];omega,by rw [List.countP_cons,h9];simp [q9];omega⟩
      · rw [h6 (Or.inr hpz)] at hPV hPt
        exact ⟨P,hPV,hPt,by rw [List.countP_cons];cases isNot g <;> simp <;> omega,by rw [List.countP_cons];cases isNot g <;> simp <;> omega⟩
  · by_cases x1:z∈w
    · rw [h6 (Or.inl x1)] at hPV hPt
      exact ⟨P,hPV,hPt,by rw [List.countP_cons];cases isNot g <;> simp <;> omega,by rw [List.countP_cons];cases isNot g <;> simp <;> omega⟩
    · change z=qa a at f
      have hpz:q7 z:=f▸ju pa;have h7:W1=insert z W0:=if_pos hpz;rw [h7] at hPV hPt;rw [f] at hPV hPt x1
      exact ⟨Op2N.unot a :: P,
        ⟨(h8 a).mpr ⟨ha,pa⟩,pa,fun hm=>x1 ((h8 _).mp hm).1,hPV⟩,
        hPt,by rw [List.countP_cons,h9];simp [qR];omega,by rw [List.countP_cons,h9];simp [q9];omega⟩
theorem xR {T_raw:Nat} {E} (hB:baseOK (plainOf T_raw) [0,1,2,3,4,5] E=true)
  (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C) (hn2:C.gates.countP isNot≤2)
  (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x)=fOf T_raw x) :
  ∃ b r,b≤C.gates.countP (fun g=>!isNot g)∧r≤C.gates.countP isNot∧Live2NF (W T_raw) b r theInputs.toFinset:=by
 classical
 have bOk:=jr hB
 have hWT_prop:q7 (W T_raw):=by
  have hp:=bOk.2.2.2.2.2;unfold plainOf at hp;cases h0:T_raw.testBit 0
  · simpa only [h0,qM2,↓reduceIte] using hp
  · simp only [h0,↓reduceIte] at hp
    have he:W (T_raw^^^full)=qa (W T_raw):=(qf T_raw).symm;rw [he] at hp
    exact ⟨fun h0=>hp.2 (h0▸qh fun r=>by rw [qo,qp,qB];rfl),
     fun h1=>hp.1 (h1▸qh fun r=>by rw [qo,qB,qp];rfl)⟩
 have goalEq:(jJ C.gates theInputs).getD C.output zero=W T_raw:=
  BitVec.eq_of_getLsbD_eq fun j hj=>(q0o C legal C.output ⟨j,hj⟩).trans ((computes (vW ⟨j,hj⟩)).trans (xJ T_raw ⟨j,hj⟩).symm)
 have hout:W T_raw∈jJ C.gates theInputs:=by
  rw [← goalEq];simp only [List.getD_eq_getElem?_getD] at goalEq ⊢;cases hw:(jJ C.gates theInputs)[C.output]? with
  | none=>rw [hw] at goalEq;exact False.elim (hWT_prop.1 goalEq.symm)
  | some _=>exact List.mem_of_getElem? hw
 have f:∀ v,v∈theInputs.toFinset.filter q7↔v∈theInputs∧q7 v:=fun v=>by
  simp only [Finset.mem_filter,qMi]
 obtain ⟨P,hPV,hPt,hPb,hPn⟩:=xv C.gates theInputs (theInputs.toFinset.filter q7) f legal hWT_prop hout;obtain ⟨b,r,S,hb,hr,h7,run⟩:=zA hWT_prop _ P _ rfl hPV hPt (by omega)
 have hS_sub:∀ a∈S,a∈theInputs:=fun a ha=>((f a).mp (h7 ha)).1
 have h6:S=theInputs.toFinset:=by
  ext a;refine ⟨fun h=>List.mem_toFinset.mpr (hS_sub a h),fun ha=>?_⟩
  obtain ⟨r1,r2,hd,iso⟩:=bOk.2.2.2.2.1 a (List.mem_toFinset.mp ha)
  by_contra hna
  have h5:=vh (qr run) fun x hx=>iso x (hS_sub x hx) fun e=>hna (e▸hx);unfold plainOf at hd;cases h0:T_raw.testBit 0
  · simp only [h0,qM2,↓reduceIte] at hd;exact hd h5
  · simp only [h0,↓reduceIte] at hd
    rw [qc,qc,qMc,qMc,qz r1.val r1.isLt,qz r2.val r2.isLt] at hd;rw [qc,qc] at h5;exact hd (by rw [h5])
 exact ⟨b,r,by omega,by omega,h6▸run⟩
private lemma jT {p q:qN} (f:Nat.beq (p.val&&&q.val) p.val=true) :
   ∀ a∈theInputs.toFinset,bit p a=true → bit q a=true:=by
 intro a ha h1
 have step:∀ i:Fin 6,bit p (W (xN i.val))=true → bit q (W (xN i.val))=true:=fun i hi=>by
   rw [qc,vQ i p] at hi;rw [qc,vQ i q];have e:=congrArg (·.testBit i.val) (qM3 f);rw [Nat.testBit_and,hi,Bool.true_and] at e;exact e
 simp only [theInputs,qZ,List.map_cons,List.map_nil,qMi,qM9,List.not_mem_nil,or_false] at ha;rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
 · exact step ⟨0,by decide⟩ h1
 · exact step ⟨1,by decide⟩ h1
 · exact step ⟨2,by decide⟩ h1
 · exact step ⟨3,by decide⟩ h1
 · exact step ⟨4,by decide⟩ h1
 · exact step ⟨5,by decide⟩ h1
theorem tooSmall_exact_2not {T Tp V p0 p1 p2 p3:Nat} {E}
   (hTp:Nat.beq (plainOf T) Tp=true) (hnm:nm2OK T p0 p1 p2 p3=true)
   (hB:baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 3))
   (h2n:jh T (V - 3) 2 [[xN 0,xN 1,xN 2,xN 3,xN 4,xN 5]])
   {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V) : False:=by
 have hTpEq:plainOf T=Tp:=qM3 hTp;have hB':baseOK (plainOf T) [0,1,2,3,4,5] E=true:=hTpEq.symm▸hB;obtain ⟨C,legal,hs,correct⟩:=h;change C.gates.length≤t at hs;have hsum:=xl C.gates
 by_cases hn3:3≤C.gates.countP isNot
 · obtain ⟨k,hk,run⟩:=q1e hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
   exact q1f hB hf k (by omega) (hTpEq▸run)
 · obtain ⟨b,r,hb,hr,run⟩:=xR hB' C legal (by omega) correct
   by_cases hr1:r≤1
   · simp only [nm2OK,qM8,Nat.blt_eq,qMg] at hnm
     obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
     exact v4 (qr run) hr1 (p0:=⟨p0,hp0⟩) (q1:=⟨p1,hp1⟩) (p2:=⟨p2,hp2⟩) (q3:=⟨p3,hp3⟩)
      ((qc _ _).trans ht0) ((qc _ _).trans ht1) ((qc _ _).trans ht2) ((qc _ _).trans ht3)
      fun a ha=>⟨jT h01 a ha,jT h12 a ha,jT h23 a ha⟩
   · have himp:=(h2n [xN 0,xN 1,xN 2,xN 3,xN 4,xN 5] (List.mem_singleton_self _)).2.2
     exact himp b r (by omega) (by omega) run
abbrev ms:= @q09 true
abbrev msF:= @q1r true
abbrev LN:=vI true
abbrev L2:=jh
abbrev CC:=Nat×List (Nat×Nat×Nat)
theorem sp_nil {R T} : ∀ s∈([] : List SliceD),SliceProp true R T s:=fun _ h=>False.elim (List.not_mem_nil h)
theorem sp_cons {R T x xs} (h1:SliceProp true R T x) (h2:∀ s∈xs,SliceProp true R T s) :
 ∀ s∈x :: xs,SliceProp true R T s:=fun _ h=>(List.mem_cons.mp h).elim (·▸h1) (h2 _)
abbrev s0 {R T}:=@sp_nil R T
abbrev s1 {R T x xs}:=@sp_cons R T x xs
abbrev mf (w:Nat) {R T E R' E' G d L vs flip} (hB:baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN true R' G L) (h:sliceChk true R T R' G d vs w flip=true):=msF (d:=d) (vs:=vs) (w:=w) (flip:=flip) hB hB' hL h
abbrev mS:=@ms
abbrev cB (T R E):=baseOK T R E=true
abbrev dC (R:List Nat) (T:Nat) (E:List (Nat×Nat×Nat)) (t:Tabs) (n0 n1 bM M N p2:Nat):=DagCfg true R T E t n0 n1 bM M N p2 (mkRep N M) (2^(M*N)-1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) (toC16 t.cuts) (toC16 (t.kws.map mkSignedM))
theorem st0 {R T E t n0 n1 bM M N p2 rM aM PM QM C K} (k:Nat) (hC:DagCfg true R T E t n0 n1 bM M N p2 rM aM PM QM C K) (W:List (List Nat)) (hs:List Nat) (h:levelLoop true T k n0 n1 0 bM p2 rM aM PM QM C K t.perms [] W hs=true):LN T (k+1) W:=levelStep_fast (Wpart:=W) (nl:=0) (nx:=[]) hs hC (LevelN_nil true T k) rfl rfl h
theorem st1 {R T E t n0 n1 bM M N p2 rM aM PM QM C K k next} (nl:Nat) (nx:List (List (List Nat))) (hC:DagCfg true R T E t n0 n1 bM M N p2 rM aM PM QM C K) (hI:LN T k next) (hnl:nl=next.length) (hnx:nx=toC16 next) (W:List (List Nat)) (hs:List Nat) (h:levelLoop true T k n0 n1 nl bM p2 rM aM PM QM C K t.perms nx W hs=true):LN T (k+1) W:=levelStep_fast (Wpart:=W) (nl:=nl) (nx:=nx) hs hC hI hnl hnx h
theorem mkDC {R T E t n0 n1 bM M N p2} (hB:baseOK T R E=true) (hT:TabsP true R T t) (h:cfgChk t n0 n1 bM M N p2 (mkRep N M) (2^(M*N)-1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))=true):dC R T E t n0 n1 bM M N p2:=mkDagCfg hB hT h
set_option maxRecDepth 16384 in
def wPal:=toC16 ([0,65535,65280,52428,61680,52224,43690,21845,34952,65450,21760,43520,64250,56797,255,3855,17476,3840,61166,52360,64764,41120,65484,61440,56576,49344,65416,63736,20560,44970,17408,204,65520,64000,64240,3850,61098,3084,65365,60928,1280,62965,170,2570,12336,52416,65530,21840,56661,13107,13090,238,61600,8738,13056,3852,13104,62708,21828,65518,52462,52292,19532,240,45232,61632,62194,61132,21930,56780,53196,12850,65314,3148,64716,3340,17612,47802,56540,3916,65440,65348,43656,60652,3276,65278,4352,4368,36744,47872,8874,48042,236,64748,35980,65472,50372,64752,64170,2730,244,64186,61692,61488,30464,3598,1290,48058,61690,252,20300,26214,30532,20292,65356,24396,15420,53184,13260,52942,65360,35020,44718,41634,65328,12528,34,34986,41130,49356,28784,250,35466,62448,43680,52476,53199,13311,1285,44975,61695,62720,52424,30583,55512,22015,51400,34816,43775,3072,35976,85,51,32896]:List Nat)
set_option maxRecDepth 16384 in
def wBank:=toC16 (Packed.words wPal 8 448 [0x50505090909090c040000010101000902090207070101020200000a0a02020a020a020c040c04060000000100000007010000060600000404000006000600,0x3030808080806060600030003000303000001050105010201020103010311111111121212120c04060009090202020002002a2a2a2a161616160700010005,0x50a020202060608081f1f1f1f090200003232323202050205101010100b0b0b0b010102020f0f0000060806081c041c040d0d0d0d0e000100130513050101,0x333333330a0a0a0a03050305010300000104010407010101010201000d010303010106000a0200000c0c0c0c07010701202020200d010d0114141414020205,0x3737372c2c2c2c2b2b2b2b12031203151515153636363635353535131305050101050518181818030305050d0d0101010601000d0301030f000f0034343434,0x131322222222121203030101040404040400010a01022e200202281102020d0100003838383801020000090202020d0d00000c0404041c0400000100030037,0x9090902240524050c0c04040e0e0101070a01022e2009023d3d3d3d3c3c3c3c1c1c1c1c3b3b3b3b3a3a3a3a23232323020202000e000102393939391313,0x1000000030003414141414040404001030303010301000d000d000a0a0a020e00890028110a021d110902000002023f3f3f3f191919193e3e3e3e020000,0x252525494949494848484847474747464646461a1a1a1a1d1d1d1d4545454544444444434343434242424201000200010400001616000007010a022e200000,0x10201050101080009090000181802020a0002001c0404040d0001000e0e8989940e010126010202010401000d0113051d110000000200024a4a4a4a25,0x5251515151505050504f4f4f4f1b1b1b1b4e4e4e4e4d4d4d4d4c4c4c4c4b4b4b4b060b060b0404191901010200010004001600160014140000060b00000608,0x2626000001010a0207100103011e0105300105058a00010007011e052f200a0201000102020002020600090201060106041404145454545453535353525252,0x808080900020006000b00060008001203060012030000061500008e2d0505101003030b0b0000080800008d8d02021e1e05050707010001070000020a0202,0x5858575757575656565627272727282828285555555503030300010202020300000006060b0b06150615020217170217021701010300140014000108010806,0x6766666666656565656464646417171717636363636262626261616161606060605f5f5f5f5e5e5e5e5d5d5d5d5c5c5c5c5b5b5b5b5a5a5a5a595959595858,0x701070003031e058c0401000e000105970001000d0103050d0105059695130531310000310031000000010003010303020200028b0f06008a0f0000676767,0x70d073030303007070202070704040107010126260101071c0104031e0305031003038c0401041e051e050a680a68232311110c0004000702070223112311,0x1305030505050105000013050505090009008e2d13052929000029290101180218020f0f0f000f0000000f0f252507008f000d0d07070f250f25078f00000d,0x6b6a6a6a6a6969696901040404060b06000606151509060200120603002424050512000300060015000b000b00211721170800080009020600010108081313,0x7a7a7a7a797979797878787877777777767676767575757574747474737373737272727271717171707070706f6f6f6f6e6e6e6e6d6d6d6d6c6c6c6c6b6b6b,0x2f2f2f86868686858585858484848483838383212121218282828281818181808080802d2d2d2d7f7f7f7f7e7e7e7e7d7d7d7d242424247c7c7c7c7b7b7b7b,0x42c06120612071007100b020b02260226022904290408030803020a020a02090209040c040c0310031010031003001000100110011000120012878787872f,0x100030301000006090002080300030b000202080003030f2b0f2b0e000e000700070000060006050305031f031f032a062a060906090619031903042c,0x9101000001011e058c04012090049004071e01052802110207010100070201028b0f8a0f1c040c040303010301000e00010e00000e01000003000100013101,0x11818011801188b060f001d1d111126000100290001001d111d110e0e01000e0e00000e0e1f1f0a0a68680e1f0103980001009100010007011c0407040704,0x9219270527051a021a021b041b0401080808010008000108000022040b00220400000c0421172e022e021b040800040499001b040000888803038803880301,0x6930693141414000114010014000000020b0200010b01002121171727270505010801001a1a020202020b000404150001010b00220422040c000c009219,0x6060b0001020305010403190106010809091a1a0c0c1b1b0608060001030205010102050103041901010608091a091a0c1b0c1b0116010001050505010005,0x1616030316031603010101030c0c0c04060b0b0b0615151502050505])
def xRoots6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def ft (vs:List Nat) (w0 d j:Nat) (inv:Bool) (r:Nat):Nat:=let w:=rowOf vs w0 r;Nat.lor w (if w.testBit j^^inv then 2^d else 0)
def ft2 (vs:List Nat) (d1 j1:Nat) (i1:Bool) (d2 j2:Nat) (i2:Bool) (r:Nat):Nat:=let w:=rowOf vs 0 r;Nat.lor (Nat.lor w (if w.testBit j1^^i1 then 2^d1 else 0)) (if w.testBit j2^^i2 then 2^d2 else 0)
def hb (v i:Nat) (x y:Nat×Nat):Nat×Nat:=bif v.testBit i then x else y
set_option maxRecDepth 16384 in
def hCodeSub (v:Nat):Nat×Nat:=(hb v 0 (hb v 1 (hb v 2 (0,3) (1,3)) (hb v 2 (hb v 3 (hb v 4 (hb v 5 (15,6) (hb v 6 (hb v 7 (18,8) (24,8)) (hb v 7 (36,8) (25,8)))) (hb v 5 (7,6) (hb v 6 (14,7) (12,7)))) (hb v 4 (hb v 5 (4,6) (10,6)) (6,5))) (hb v 3 (hb v 4 (hb v 5 (hb v 6 (hb v 7 (28,8) (23,8)) (13,7)) (19,6)) (9,5)) (8192,4)))) (hb v 1 (hb v 2 (hb v 3 (8193,4) (hb v 4 (hb v 5 (8194,6) (hb v 6 (27,7) (hb v 7 (31,8) (33,8)))) (11,5))) (hb v 3 (5,4) (hb v 4 (hb v 5 (hb v 6 (21,7) (26,7)) (hb v 6 (20,7) (17,7))) (hb v 5 (8,6) (hb v 6 (16,7) (22,7)))))) (hb v 2 (2,3) (3,3))))
def hhSub:=Packed.hints hCodeSub
set_option maxRecDepth 16384 in
def hCodeRoot (v:Nat):Nat×Nat:=(hb v 0 (hb v 1 (hb v 2 (hb v 3 (hb v 4 (hb v 5 (hb v 6 (63,7) (34,7)) (hb v 6 (6,7) (hb v 7 (hb v 8 (125,9) (11,9)) (60,8)))) (hb v 5 (7,6) (hb v 6 (2,7) (hb v 7 (hb v 8 (35,9) (56,9)) (43,8))))) (hb v 4 (hb v 5 (hb v 6 (8194,7) (30,7)) (hb v 6 (24,7) (48,7))) (0,5))) (hb v 3 (13,4) (hb v 4 (hb v 5 (hb v 6 (hb v 7 (47,8) (12,8)) (19,7)) (17,6)) (hb v 5 (23,6) (hb v 6 (hb v 7 (49,8) (42,8)) (hb v 7 (70,8) (29,8))))))) (8192,2)) (hb v 1 (hb v 2 (8193,3) (hb v 3 (9,4) (hb v 4 (14,5) (18,5)))) (hb v 2 (hb v 3 (31,4) (hb v 4 (1,5) (10,5))) (5,3))))
def hhRoot:=Packed.hints hCodeRoot
def n0_T:=0x6666666666666666
def n0_R:=[0,1]
def n0_E:=[(0,0,1),(1,0,2)]
theorem n0_B:cB n0_T n0_R n0_E:=by decide +kernel
def n0_Z:List SliceD:=[]
theorem n0_Z_ok:∀ s∈n0_Z,SliceProp true n0_R n0_T s:=s0
def n0_C:List CC:=[]
def n0_t:Tabs:=(n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
theorem n0_tp:TabsP true n0_R n0_T n0_t:=mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n0_cfg:dC n0_R n0_T n0_E n0_t 0 1 3 2 2 4:=mkDC n0_B n0_tp (by decide +kernel)
def n0_I:=[xN 0,xN 1]
def n0_d2:=Packed.states n0_I wBank 9 1 [3]
theorem n0_l2:LN n0_T 2 n0_d2:=st0 1 n0_cfg n0_d2 (hhSub 0 0 []) (by decide +kernel)
theorem n0_L:LowN true n0_R n0_T 3:=lowSearch n0_B n0_l2 (by decide +kernel)
def n1_T:=0x606060606060606
def n1_R:=[0,1,2]
def n1_E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B:cB n1_T n1_R n1_E:=by decide +kernel
def n1_Z:List SliceD:=[]
theorem n1_Z_ok:∀ s∈n1_Z,SliceProp true n1_R n1_T s:=s0
def n1_C:List CC:=[]
def n1_t:Tabs:=(n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[],[0]],[1,2],[0,3,5,6])
theorem n1_tp:TabsP true n1_R n1_T n1_t:=mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n1_cfg:dC n1_R n1_T n1_E n1_t 0 1 15 2 4 16:=mkDC n1_B n1_tp (by decide +kernel)
def n1_I:=[xN 0,xN 1,xN 2]
def n1_d3:=Packed.states n1_I wBank 9 1 [7]
theorem n1_l3:LN n1_T 3 n1_d3:=st0 2 n1_cfg n1_d3 (hhSub 0 0 []) (by decide +kernel)
theorem n1_L:LowN true n1_R n1_T 4:=lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T:=0x1616161616161616
def n2_R:=[0,1,2]
def n2_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem n2_B:cB n2_T n2_R n2_E:=by decide +kernel
def n2_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false),(0x5555555555555555,3,[1,2],false),(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem n2_Z_ok:∀ s∈n2_Z,SliceProp true n2_R n2_T s:=s1 (mf 0 n2_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n2_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n2_B n0_B n0_L (by decide +kernel)) (s0)))
def n2_C:List CC:=[(0,[]),(1,[]),(2,[])]
def n2_t:Tabs:=(n2_C.map (mkCut true n2_Z),[(n2_T,[])],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,4],[0,3,5,6])
theorem n2_tp:TabsP true n2_R n2_T n2_t:=mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n2_cfg:dC n2_R n2_T n2_E n2_t 3 4 15 3 4 16:=mkDC n2_B n2_tp (by decide +kernel)
def n2_I:=[xN 0,xN 1,xN 2]
def n2_st:=Packed.states n2_I wBank 9
def n2_d2:=n2_st 1 [0x60340b18]
theorem n2_l2:LN n2_T 2 n2_d2:=st0 1 n2_cfg n2_d2 (hhSub 0 0 []) (by decide +kernel)
def n2_x2:=toC16 n2_d2
theorem n2_len2:1=n2_d2.length:=by decide +kernel
def n2_d3:=n2_st 3 [0x1291ed71e301a13]
theorem n2_l3:LN n2_T 3 n2_d3:=st1 1 n2_x2 n2_cfg n2_l2 n2_len2 rfl n2_d3 (hhSub 1 0 [0x35]) (by decide +kernel)
def n2_x3:=toC16 n2_d3
theorem n2_len3:3=n2_d3.length:=by decide +kernel
def n2_d4:=n2_st 1 [0xb0f]
theorem n2_l4:LN n2_T 4 n2_d4:=st1 3 n2_x3 n2_cfg n2_l3 n2_len3 rfl n2_d4 (hhSub 5 0 [0x5a72af]) (by decide +kernel)
def n2_x4:=toC16 n2_d4
theorem n2_len4:1=n2_d4.length:=by decide +kernel
def n2_d5:=n2_st 1 [7]
theorem n2_l5:LN n2_T 5 n2_d5:=st1 1 n2_x4 n2_cfg n2_l4 n2_len4 rfl n2_d5 (hhSub 12 0 [0x9cbe3b5f7af]) (by decide +kernel)
theorem n2_L:LowN true n2_R n2_T 6:=lowSearch n2_B n2_l5 (by decide +kernel)
def n3_T:=0x1818181818181818
def n3_R:=[0,1,2]
def n3_E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem n3_B:cB n3_T n3_R n3_E:=by decide +kernel
def n3_Z:List SliceD:=[]
theorem n3_Z_ok:∀ s∈n3_Z,SliceProp true n3_R n3_T s:=s0
def n3_C:List CC:=[]
def n3_t:Tabs:=(n3_C.map (mkCut true n3_Z),[(n3_T,[])],[[],[0]],[3,4],[0,1,2,5,6,7])
theorem n3_tp:TabsP true n3_R n3_T n3_t:=mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n3_cfg:dC n3_R n3_T n3_E n3_t 0 1 63 2 6 64:=mkDC n3_B n3_tp (by decide +kernel)
def n3_I:=[xN 0,xN 1,xN 2]
def n3_d4:=Packed.states n3_I wBank 9 1 [7]
theorem n3_l4:LN n3_T 4 n3_d4:=st0 3 n3_cfg n3_d4 (hhSub 0 0 []) (by decide +kernel)
theorem n3_L:LowN true n3_R n3_T 5:=lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T:=0x1a1a1a1a1a1a1a1a
def n4_R:=[0,1,2]
def n4_E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem n4_B:cB n4_T n4_R n4_E:=by decide +kernel
def n4_Z:List SliceD:=[]
theorem n4_Z_ok:∀ s∈n4_Z,SliceProp true n4_R n4_T s:=s0
def n4_C:List CC:=[]
def n4_t:Tabs:=(n4_C.map (mkCut true n4_Z),[(n4_T,[])],[[]],[1,3,4],[0,2,5,6,7])
theorem n4_tp:TabsP true n4_R n4_T n4_t:=mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n4_cfg:dC n4_R n4_T n4_E n4_t 0 1 31 3 5 32:=mkDC n4_B n4_tp (by decide +kernel)
def n4_I:=[xN 0,xN 1,xN 2]
def n4_d3:=Packed.states n4_I wBank 9 1 [7]
theorem n4_l3:LN n4_T 3 n4_d3:=st0 2 n4_cfg n4_d3 (hhSub 0 0 []) (by decide +kernel)
theorem n4_L:LowN true n4_R n4_T 4:=lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T:=0x1e1e1e1e1e1e1e1e
def n5_R:=[0,1,2]
def n5_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B:cB n5_T n5_R n5_E:=by decide +kernel
def n5_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem n5_Z_ok:∀ s∈n5_Z,SliceProp true n5_R n5_T s:=s1 (mf 0 n5_B n0_B n0_L (by decide +kernel)) (s0)
def n5_C:List CC:=[(0,[])]
def n5_t:Tabs:=(n5_C.map (mkCut true n5_Z),[(n5_T,[])],[[],[0]],[1,2,4],[0,5,6])
theorem n5_tp:TabsP true n5_R n5_T n5_t:=mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n5_cfg:dC n5_R n5_T n5_E n5_t 1 2 7 3 3 8:=mkDC n5_B n5_tp (by decide +kernel)
def n5_I:=[xN 0,xN 1,xN 2]
def n5_d3:=Packed.states n5_I wBank 9 1 [7]
theorem n5_l3:LN n5_T 3 n5_d3:=st0 2 n5_cfg n5_d3 (hhSub 1 0 [7]) (by decide +kernel)
theorem n5_L:LowN true n5_R n5_T 4:=lowSearch n5_B n5_l3 (by decide +kernel)
def n7_T:=0x8e8e8e8e8e8e8e8e
def n7_R:=[0,1,2]
def n7_E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem n7_B:cB n7_T n7_R n7_E:=by decide +kernel
def n7_Z:List SliceD:=[]
theorem n7_Z_ok:∀ s∈n7_Z,SliceProp true n7_R n7_T s:=s0
def n7_C:List CC:=[]
def n7_t:Tabs:=(n7_C.map (mkCut true n7_Z),[(n7_T,[])],[[],[0]],[1,2,7],[0,5,6])
theorem n7_tp:TabsP true n7_R n7_T n7_t:=mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n7_cfg:dC n7_R n7_T n7_E n7_t 0 1 7 3 3 8:=mkDC n7_B n7_tp (by decide +kernel)
def n7_I:=[xN 0,xN 1,xN 2]
def n7_d3:=Packed.states n7_I wBank 9 1 [7]
theorem n7_l3:LN n7_T 3 n7_d3:=st0 2 n7_cfg n7_d3 (hhSub 0 0 []) (by decide +kernel)
theorem n7_L:LowN true n7_R n7_T 4:=lowSearch n7_B n7_l3 (by decide +kernel)
def n11_T:=0x12a012a012a012a
def n11_R:=[0,1,2,3]
def n11_E:=[(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
theorem n11_B:cB n11_T n11_R n11_E:=by decide +kernel
def n11_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x303030303030303,3,[0,3],false)]
theorem n11_Z_ok:∀ s∈n11_Z,SliceProp true n11_R n11_T s:=s1 (mf 0 n11_B n4_B n4_L (by decide +kernel)) (s1 (mf 0 n11_B n4_B n4_L (by decide +kernel)) (s1 (mf 0 n11_B n0_B n0_L (by decide +kernel)) (s0)))
def n11_C:List CC:=[(0,[]),(1,[]),(2,[])]
def n11_t:Tabs:=(n11_C.map (mkCut true n11_Z),[(n11_T,[])],[[],[1]],[3,5,8],[0,2,4,6,7,9,10,11,12,13,15])
theorem n11_tp:TabsP true n11_R n11_T n11_t:=mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n11_cfg:dC n11_R n11_T n11_E n11_t 3 4 2047 3 11 2048:=mkDC n11_B n11_tp (by decide +kernel)
def n11_I:=[xN 0,xN 1,xN 2,xN 3]
def n11_st:=Packed.states n11_I wBank 9
def n11_d2:=n11_st 2 [0x528488a541222]
theorem n11_l2:LN n11_T 2 n11_d2:=st0 1 n11_cfg n11_d2 (hhSub 0 0 []) (by decide +kernel)
def n11_x2:=toC16 n11_d2
theorem n11_len2:2=n11_d2.length:=by decide +kernel
def n11_d3:=n11_st 20 [0xa51b270488cc6122643048990a3d264284898546229310488c4e4e23428f09cc446851707174a8ba84291e84898ba122a228489906122a0720ca9b01226]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3:LN n11_T 3 n11_d3:=st1 2 n11_x2 n11_cfg n11_l2 n11_len2 rfl n11_d3 (hhSub 4 0 [0x556a5]) (by decide +kernel)
def n11_x3:=toC16 n11_d3
theorem n11_len3:20=n11_d3.length:=by decide +kernel
def n11_d4:=n11_st 37 [0xe091389c2e4e1113938384e5c0e13938f47c4e3d2713a98b4ba365d13958487c4e122e0b930ac98122e07130b88a3e831b6c0fb647c64342b0b048b81c162e,0x438f9386cc63e861f0b8489c2212271e848987a122e1e8489c1c3e271f310d838c4560e2f168387a5c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4:LN n11_T 4 n11_d4:=st1 20 n11_x3 n11_cfg n11_l3 n11_len3 rfl n11_d4 (hhSub 49 0 [0x17bc9e696a0b96a02815da4ceecd1b09cc2249853a9f669a59c8b0d4a6232b125317cd6643b696b55d]) (by decide +kernel)
def n11_x4:=toC16 n11_d4
set_option maxHeartbeats 0 in
theorem n11_len4:37=n11_d4.length:=by decide +kernel
def n11_d5:=n11_st 8 [0xb8f8447c7a3e121f070f89c7c983e161f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5:LN n11_T 5 n11_d5:=st1 37 n11_x4 n11_cfg n11_l4 n11_len4 rfl n11_d5 (hhSub 92 45 [0x68d0150f54b0e8078668efa01d1f960401021081047d6654990e82e460148f6aba03c101e8bcb334172a4cb01b89285f7406c20351f66b91a6efdd680ac6b5,0x27575cc402810138b0130808c5e405620221160100b26403c2cc404a10168809465994e812040922023101108b0080476]) (by decide +kernel)
def n11_x5:=toC16 n11_d5
theorem n11_len5:8=n11_d5.length:=by decide +kernel
def n11_d6:=n11_st 1 [0xf]
theorem n11_l6:LN n11_T 6 n11_d6:=st1 8 n11_x5 n11_cfg n11_l5 n11_len5 rfl n11_d6 (hhSub 24 0 [0x19eeb67abdf9d315a57435f73af]) (by decide +kernel)
theorem n11_L:LowN true n11_R n11_T 7:=lowSearch n11_B n11_l6 (by decide +kernel)
def n12_T:=0x12e012e012e012e
def n12_R:=[0,1,2,3]
def n12_E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n12_B:cB n12_T n12_R n12_E:=by decide +kernel
def n12_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[3,1,2],false),(0x505050505050505,3,[1,3],false),(0x303030303030303,3,[0,3],false)]
theorem n12_Z_ok:∀ s∈n12_Z,SliceProp true n12_R n12_T s:=s1 (mf 0 n12_B n4_B n4_L (by decide +kernel)) (s1 (mf 0 n12_B n1_B n1_L (by decide +kernel)) (s1 (mf 0 n12_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n12_B n0_B n0_L (by decide +kernel)) (s0))))
def n12_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[])]
def n12_t:Tabs:=(n12_C.map (mkCut true n12_Z),[(n12_T,[])],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13])
theorem n12_tp:TabsP true n12_R n12_T n12_t:=mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n12_cfg:dC n12_R n12_T n12_E n12_t 4 5 511 5 9 512:=mkDC n12_B n12_tp (by decide +kernel)
def n12_I:=[xN 0,xN 1,xN 2,xN 3]
def n12_st:=Packed.states n12_I wBank 9
def n12_d3:=n12_st 3 [0xa51b6d0f8987a3e26]
theorem n12_l3:LN n12_T 3 n12_d3:=st0 2 n12_cfg n12_d3 (hhSub 0 0 []) (by decide +kernel)
def n12_x3:=toC16 n12_d3
theorem n12_len3:3=n12_d3.length:=by decide +kernel
def n12_d4:=n12_st 14 [0x9c36631f430f8a87c2cda2e0b0f8b8c8162e0b364b822162c1f0f9907c22162d0b0f4b81c162e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4:LN n12_T 4 n12_d4:=st1 3 n12_x3 n12_cfg n12_l3 n12_len3 rfl n12_d4 (hhSub 6 0 [0x5a52caa]) (by decide +kernel)
def n12_x4:=toC16 n12_d4
theorem n12_len4:14=n12_d4.length:=by decide +kernel
def n12_d5:=n12_st 9 [0x171f190f9247c223e3d1f070f920782c3c161f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5:LN n12_T 5 n12_d5:=st1 14 n12_x4 n12_cfg n12_l4 n12_len4 rfl n12_d5 (hhSub 33 0 [0x37612895b4b0bd8abc6fb9ae469bab3be98ad2d3]) (by decide +kernel)
def n12_x5:=toC16 n12_d5
theorem n12_len5:9=n12_d5.length:=by decide +kernel
def n12_d6:=n12_st 1 [0xf]
theorem n12_l6:LN n12_T 6 n12_d6:=st1 9 n12_x5 n12_cfg n12_l5 n12_len5 rfl n12_d6 (hhSub 26 0 [0x1cc1b0dd5f38e97138e3f6b2d7]) (by decide +kernel)
theorem n12_L:LowN true n12_R n12_T 7:=lowSearch n12_B n12_l6 (by decide +kernel)
def n16_T:=0x198019801980198
def n16_R:=[0,1,2,3]
def n16_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n16_B:cB n16_T n16_R n16_E:=by decide +kernel
def n16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,5,[0,1,3],false),(0x5555555555555555,4,[2,3,1],false),(0xf000f000f000f0,3,[0,1],true),(0x1111111111111111,3,[2,3],false)]
theorem n16_Z_ok:∀ s∈n16_Z,SliceProp true n16_R n16_T s:=s1 (mf 0 n16_B n3_B n3_L (by decide +kernel)) (s1 (mf 0 n16_B n1_B n1_L (by decide +kernel)) (s1 (mf 4 n16_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n16_B n0_B n0_L (by decide +kernel)) (s0))))
def n16_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[])]
def n16_t:Tabs:=(n16_C.map (mkCut true n16_Z),[(n16_T,[])],[[],[0]],[3,4,7,8],[0,1,2,5,6,9,10,11,12,13,14,15])
theorem n16_tp:TabsP true n16_R n16_T n16_t:=mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n16_cfg:dC n16_R n16_T n16_E n16_t 4 5 4095 4 12 4096:=mkDC n16_B n16_tp (by decide +kernel)
def n16_I:=[xN 0,xN 1,xN 2,xN 3]
def n16_st:=Packed.states n16_I wBank 9
def n16_d3:=n16_st 3 [0x14e2a280b370b03cdb2c]
theorem n16_l3:LN n16_T 3 n16_d3:=st0 2 n16_cfg n16_d3 (hhSub 0 0 []) (by decide +kernel)
def n16_x3:=toC16 n16_d3
theorem n16_len3:3=n16_d3.length:=by decide +kernel
def n16_d4:=n16_st 13 [0x12b1f15134a422a82907228a90e482e2a920b42c892d6d8fb707c3c552d0b0782e78320b078f110162c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4:LN n16_T 4 n16_d4:=st1 3 n16_x3 n16_cfg n16_l3 n16_len3 rfl n16_d4 (hhSub 8 0 [0x16aa28b45a]) (by decide +kernel)
def n16_x4:=toC16 n16_d4
theorem n16_len4:13=n16_d4.length:=by decide +kernel
def n16_d5:=n16_st 39 [0x50d8d1145634091504460520e1a15a287c90172f19120bc1c482e6e8ba2c5d163e831b0b05cbc64162f320fb5c6c22162d0f05cbc641e2f0b078b1103ea91b,0x871f2a8fb7c7c1c3f2c1b150f9746dbc3c841d24934ac224d2b1e934ac1c4d2b538d8d06c22342b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5:LN n16_T 5 n16_d5:=st1 13 n16_x4 n16_cfg n16_l4 n16_len4 rfl n16_d5 (hhSub 152 0 [0x921201fc26039f80036d80e362421f200f903f01cfe0804d004fe00047181fc80568e3ee46c8008000db6039fda65d54a240240e316a62e45b4a03a6c3afff,0x1e395d8362ea]) (by decide +kernel)
def n16_x5:=toC16 n16_d5
set_option maxHeartbeats 0 in
theorem n16_len5:39=n16_d5.length:=by decide +kernel
def n16_d6:=n16_st 13 [0x171f190f9247c243e0e1f138f9346c983e341b1a0f9207c2c3e1e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l6:LN n16_T 6 n16_d6:=st1 39 n16_x5 n16_cfg n16_l5 n16_len5 rfl n16_d6 (hhSub 325 37 [0xa083ac07e2f2ffe1861b4f3be0841c4f206ddffca900d96c36c07231b2509bfdbf63e1b735cc0347e01a0e1501b003110d83b434c4036dda1c657fb751f0db,0x80258086324718120600fc63cb203110006e36e3fdbe8f812c43602310db6022102c00402258361ffe04410db80787fe1cfdf8e300e8f6187f86d07c8acc81,0x7f3f9e00f0794d4ffe0805210e73fe79ffe1078051171f803b1a4e628200110c0008e300f270278c73980040d98ec6c73fdbe8f8603673cfc06]) (by decide +kernel)
def n16_x6:=toC16 n16_d6
theorem n16_len6:13=n16_d6.length:=by decide +kernel
def n16_d7:=n16_st 1 [0xf]
theorem n16_l7:LN n16_T 7 n16_d7:=st1 13 n16_x6 n16_cfg n16_l6 n16_len6 rfl n16_d7 (hhSub 28 0 [0x12f0bfb5990e9bbc82e5fe66b91abbd54c5e95a5a]) (by decide +kernel)
theorem n16_L:LowN true n16_R n16_T 8:=lowSearch n16_B n16_l7 (by decide +kernel)
def n22_T:=0x23e023e023e023e
def n22_R:=[0,1,2,3]
def n22_E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n22_B:cB n22_T n22_R n22_E:=by decide +kernel
def n22_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem n22_Z_ok:∀ s∈n22_Z,SliceProp true n22_R n22_T s:=s1 (mS (fun r=>rowOf [1,2,3] 1 (r^^^3)) n7_B n7_L (by decide +kernel)) (s1 (mf 0 n22_B n1_B n1_L (by decide +kernel)) (s0))
def n22_C:List CC:=[(0,[]),(1,[])]
def n22_t:Tabs:=(n22_C.map (mkCut true n22_Z),[(n22_T,[])],[[],[1]],[1,2,3,4,5,9],[0,6,8,10,11,13])
theorem n22_tp:TabsP true n22_R n22_T n22_t:=mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n22_cfg:dC n22_R n22_T n22_E n22_t 2 3 63 6 6 64:=mkDC n22_B n22_tp (by decide +kernel)
def n22_I:=[xN 0,xN 1,xN 2,xN 3]
def n22_st:=Packed.states n22_I wBank 9
def n22_d3:=n22_st 1 [0x12d17]
theorem n22_l3:LN n22_T 3 n22_d3:=st0 2 n22_cfg n22_d3 (hhSub 0 0 []) (by decide +kernel)
def n22_x3:=toC16 n22_d3
theorem n22_len3:1=n22_d3.length:=by decide +kernel
def n22_d4:=n22_st 1 [0x301f]
theorem n22_l4:LN n22_T 4 n22_d4:=st1 1 n22_x3 n22_cfg n22_l3 n22_len3 rfl n22_d4 (hhSub 2 0 [7]) (by decide +kernel)
def n22_x4:=toC16 n22_d4
theorem n22_len4:1=n22_d4.length:=by decide +kernel
def n22_d5:=n22_st 1 [0xf]
theorem n22_l5:LN n22_T 5 n22_d5:=st1 1 n22_x4 n22_cfg n22_l4 n22_len4 rfl n22_d5 (hhSub 5 0 [0x7df]) (by decide +kernel)
theorem n22_L:LowN true n22_R n22_T 6:=lowSearch n22_B n22_l5 (by decide +kernel)
def n24_T:=0x24e024e024e024e
def n24_R:=[0,1,2,3]
def n24_E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n24_B:cB n24_T n24_R n24_E:=by decide +kernel
def n24_Z:List SliceD:=[]
theorem n24_Z_ok:∀ s∈n24_Z,SliceProp true n24_R n24_T s:=s0
def n24_C:List CC:=[]
def n24_t:Tabs:=(n24_C.map (mkCut true n24_Z),[(n24_T,[])],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,13,14])
theorem n24_tp:TabsP true n24_R n24_T n24_t:=mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n24_cfg:dC n24_R n24_T n24_E n24_t 0 1 511 5 9 512:=mkDC n24_B n24_tp (by decide +kernel)
def n24_I:=[xN 0,xN 1,xN 2,xN 3]
def n24_d4:=Packed.states n24_I wBank 9 1 [0xf]
theorem n24_l4:LN n24_T 4 n24_d4:=st0 3 n24_cfg n24_d4 (hhSub 0 0 []) (by decide +kernel)
theorem n24_L:LowN true n24_R n24_T 5:=lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T:=0x25a025a025a025a
def n25_R:=[0,1,2,3]
def n25_E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n25_B:cB n25_T n25_R n25_E:=by decide +kernel
def n25_Z:List SliceD:=[(0x3333333333333333,4,[0,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem n25_Z_ok:∀ s∈n25_Z,SliceProp true n25_R n25_T s:=s1 (mf 0 n25_B n4_B n4_L (by decide +kernel)) (s1 (mf 2 n25_B n1_B n1_L (by decide +kernel)) (s0))
def n25_C:List CC:=[(0,[]),(1,[])]
def n25_t:Tabs:=(n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[]],[3,4,9],[0,2,5,7,8,11,12,13])
theorem n25_tp:TabsP true n25_R n25_T n25_t:=mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n25_cfg:dC n25_R n25_T n25_E n25_t 2 3 255 3 8 256:=mkDC n25_B n25_tp (by decide +kernel)
def n25_I:=[xN 0,xN 1,xN 2,xN 3]
def n25_st:=Packed.states n25_I wBank 9
def n25_d3:=n25_st 1 [0xca4c2a]
theorem n25_l3:LN n25_T 3 n25_d3:=st0 2 n25_cfg n25_d3 (hhSub 0 0 []) (by decide +kernel)
def n25_x3:=toC16 n25_d3
theorem n25_len3:1=n25_d3.length:=by decide +kernel
def n25_d4:=n25_st 4 [0x328f9307c683e4a1f]
theorem n25_l4:LN n25_T 4 n25_d4:=st1 1 n25_x3 n25_cfg n25_l3 n25_len3 rfl n25_d4 (hhSub 2 0 [0]) (by decide +kernel)
def n25_x4:=toC16 n25_d4
theorem n25_len4:4=n25_d4.length:=by decide +kernel
def n25_d5:=n25_st 1 [0xf]
theorem n25_l5:LN n25_T 5 n25_d5:=st1 4 n25_x4 n25_cfg n25_l4 n25_len4 rfl n25_d5 (hhSub 10 0 [0x7fb2d6a1f]) (by decide +kernel)
theorem n25_L:LowN true n25_R n25_T 6:=lowSearch n25_B n25_l5 (by decide +kernel)
def n34_T:=0x35e035e035e035e
def n34_R:=[0,1,2,3]
def n34_E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n34_B:cB n34_T n34_R n34_E:=by decide +kernel
def n34_Z:List SliceD:=[(0x3333333333333333,4,[3,0,2],false),(0x1111111111111111,3,[2,3],false),(0x505050505050505,3,[1,3],false),(0x33003300330033,3,[0,2],false)]
theorem n34_Z_ok:∀ s∈n34_Z,SliceProp true n34_R n34_T s:=s1 (mf 0 n34_B n5_B n5_L (by decide +kernel)) (s1 (mf 0 n34_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n34_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n34_B n0_B n0_L (by decide +kernel)) (s0))))
def n34_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[])]
def n34_t:Tabs:=(n34_C.map (mkCut true n34_Z),[(n34_T,[])],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14])
theorem n34_tp:TabsP true n34_R n34_T n34_t:=mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n34_cfg:dC n34_R n34_T n34_E n34_t 4 5 255 7 8 256:=mkDC n34_B n34_tp (by decide +kernel)
def n34_I:=[xN 0,xN 1,xN 2,xN 3]
def n34_st:=Packed.states n34_I wBank 9
def n34_d3:=n34_st 1 [0xc81c3030]
theorem n34_l3:LN n34_T 3 n34_d3:=st0 2 n34_cfg n34_d3 (hhSub 0 0 []) (by decide +kernel)
def n34_x3:=toC16 n34_d3
theorem n34_len3:1=n34_d3.length:=by decide +kernel
def n34_d4:=n34_st 2 [0x190c0a41c302c]
theorem n34_l4:LN n34_T 4 n34_d4:=st1 1 n34_x3 n34_cfg n34_l3 n34_len3 rfl n34_d4 (hhSub 2 0 [0xaa]) (by decide +kernel)
def n34_x4:=toC16 n34_d4
theorem n34_len4:2=n34_d4.length:=by decide +kernel
def n34_d5:=n34_st 4 [0x190f84878603a301f]
theorem n34_l5:LN n34_T 5 n34_d5:=st1 2 n34_x4 n34_cfg n34_l4 n34_len4 rfl n34_d5 (hhSub 17 0 [0x1627036e17f94df]) (by decide +kernel)
def n34_x5:=toC16 n34_d5
theorem n34_len5:4=n34_d5.length:=by decide +kernel
def n34_d6:=n34_st 1 [0xf]
theorem n34_l6:LN n34_T 6 n34_d6:=st1 4 n34_x5 n34_cfg n34_l5 n34_len5 rfl n34_d6 (hhSub 28 0 [0x122838f0dcb5c5ad54b8e3edf]) (by decide +kernel)
theorem n34_L:LowN true n34_R n34_T 7:=lowSearch n34_B n34_l6 (by decide +kernel)
def n35_T:=0x36c036c036c036c
def n35_R:=[0,1,2,3]
def n35_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n35_B:cB n35_T n35_R n35_E:=by decide +kernel
def n35_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3],false)]
theorem n35_Z_ok:∀ s∈n35_Z,SliceProp true n35_R n35_T s:=s1 (mf 1 n35_B n2_B n2_L (by decide +kernel)) (s0)
def n35_C:List CC:=[(0,[])]
def n35_t:Tabs:=(n35_C.map (mkCut true n35_Z),[(n35_T,[])],[[]],[2,3,5,6,8],[0,1,4,7,10,12,13])
theorem n35_tp:TabsP true n35_R n35_T n35_t:=mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n35_cfg:dC n35_R n35_T n35_E n35_t 1 2 127 5 7 128:=mkDC n35_B n35_tp (by decide +kernel)
def n35_I:=[xN 0,xN 1,xN 2,xN 3]
def n35_d6:=Packed.states n35_I wBank 9 1 [0xf]
theorem n35_l6:LN n35_T 6 n35_d6:=st0 5 n35_cfg n35_d6 (hhSub 3 0 [0x26dfb7]) (by decide +kernel)
theorem n35_L:LowN true n35_R n35_T 7:=lowSearch n35_B n35_l6 (by decide +kernel)
def n36_T:=0x36e036e036e036e
def n36_R:=[0,1,2,3]
def n36_E:=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n36_B:cB n36_T n36_R n36_E:=by decide +kernel
def n36_Z:List SliceD:=[(0xf000f000f000f0,3,[0,1],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x505050505050505,3,[1,3],false)]
theorem n36_Z_ok:∀ s∈n36_Z,SliceProp true n36_R n36_T s:=s1 (mf 4 n36_B n0_B n0_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [1,2,3] 1 (r^^^3)) n7_B n7_L (by decide +kernel)) (s1 (mf 0 n36_B n0_B n0_L (by decide +kernel)) (s0)))
def n36_C:List CC:=[(0,[]),(1,[]),(2,[])]
def n36_t:Tabs:=(n36_C.map (mkCut true n36_Z),[(n36_T,[])],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
theorem n36_tp:TabsP true n36_R n36_T n36_t:=mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n36_cfg:dC n36_R n36_T n36_E n36_t 3 4 511 7 9 512:=mkDC n36_B n36_tp (by decide +kernel)
def n36_I:=[xN 0,xN 1,xN 2,xN 3]
def n36_st:=Packed.states n36_I wBank 9
def n36_d2:=n36_st 2 [0x3f15380c054aa28]
theorem n36_l2:LN n36_T 2 n36_d2:=st0 1 n36_cfg n36_d2 (hhSub 0 0 []) (by decide +kernel)
def n36_x2:=toC16 n36_d2
theorem n36_len2:2=n36_d2.length:=by decide +kernel
def n36_d3:=n36_st 14 [0xe1fb80c87e2a461c3847e2a3815230b07e2a161c0395454111f8a8e154366f15164b86caa3e25270f88c94171f19078923e34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3:LN n36_T 3 n36_d3:=st1 2 n36_x2 n36_cfg n36_l2 n36_len2 rfl n36_d3 (hhSub 4 0 [0xaad75]) (by decide +kernel)
def n36_x3:=toC16 n36_d3
theorem n36_len3:14=n36_d3.length:=by decide +kernel
def n36_d4:=n36_st 69 [0x8ad58122e089e8ac228b270b154b42e3e27190f89c923e270b138ac223e271f048b82c4a0b9d1287c5cab0b174c07c3c2a2e0f0f8b82c1e249e4bc7910162e,0x6111516844bc5a2a0917178245c0e16048d8220e091b038ce5c0e3317045c45a892515ccc7c942a2e08aac9cde172b089bcb41c6f2e990fcc47c50552d1413,0x4cc5a0e1fa30e81ce11f9d039185c3f15150fc545c5e15170387e2c3a070a858780e2f0b0f01c7b2a088387e7411070a8f0220e2f1e38c1c4c2a16168447e5,0xc64e2b3d98cacc84e2b321ecacc8ad2e9b0bcd46e68366716048f02267091e19858123c08998247811339684]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4:LN n36_T 4 n36_d4:=st1 14 n36_x3 n36_cfg n36_l3 n36_len3 rfl n36_d4 (hhSub 47 0 [0x2c26c97b35c9a17adcd6e5b96c698cd56db893126289db56ea52d3ad75]) (by decide +kernel)
def n36_x4:=toC16 n36_d4
set_option maxHeartbeats 0 in
theorem n36_len4:69=n36_d4.length:=by decide +kernel
def n36_d5:=n36_st 108 [0x82f14048b9583e7a1b2f8d924905e112417838905c28241722c7c2c172f19058bc7c3e1624978442c5e160917058945c1e24978443c5e0e0f170583c5c881f,0x16178441c5e0e0913038245ca61f420f8487822652f9c0fb887d503ee41f9b8f9282e561125178c094560e25172ac7cde3eae1f1405cbc64282f14124bc222,0x22e08848b81c3c670917198245c2c0917844245e671f330f838c4540e1f950387e5c0e1517038bc5c0e16170441c5c0e2697038e05c621b1f8d8a87cbc3e0e,0x3d8d844f656111613844c65e119f97990225e1156978441e4f3e1b728d8b07dbc3d3d1e19134ae783e4d4695cec7a743c700b958c0e056e31f9c8fa187c581,0xa18fa247e843c871e2a8fd047d5e3aaf1f470ea387dce3ce61ea00f37c78922c27088f9386c224e2b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5:LN n36_T 5 n36_d5:=st1 69 n36_x4 n36_cfg n36_l4 n36_len4 rfl n36_d5 (hhSub 398 37 [0xf0f8a80747e6b464fb1d5d69797c9829dbe09b04db7ca38ff6e94729ba5e6e8d6c932f749429ae5b6cced6df7308adfae6b72d8d3354ada626ed65d6bcf35,0xbfc05631f7180b04054202816e59b713717602910138b7f804c2db7ddcd80944767ff9cdf774e808c7b60221ed80885bff8d00e88b36020100f0fcf96759c0,0xcf3bdbe0118f8f86cfb9f80dc436603410180f7701b0be602816f9f36c06a203310178b01a8b6c04e2d80d45b6c064202e17cd80987bb9b6c04a3fbbbbfefd,0x1d8cdee0150b0220f3e5db8108640208ff036fdd005a2dbe0261020080f85b9f013012880fc407a2ff0d9f73053ceb97dc0231802616d80945b01e080ec79,0x7166c36e1b35d6476f3ff2781b761b70d9810c7c6ff79f7f0240811867900623c08e20451fdcdd2]) (by decide +kernel)
def n36_x5:=toC16 n36_d5
set_option maxHeartbeats 0 in
theorem n36_len5:108=n36_d5.length:=by decide +kernel
def n36_d6:=n36_st 26 [0x2e3e711f190fba07c923e2c1f088f83c7c9a3e8d1f180f9c07c7a3e121e090f838781c3e271f328f9307c683e4a1f140f9207c2c3e1e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6:LN n36_T 6 n36_d6:=st1 108 n36_x5 n36_cfg n36_l5 n36_len5 rfl n36_d6 (hhSub 562 37 [0x805fee27c96ed80786007467ff35990eb5d6c936fb6f2f828ff2edc6dd2666ec849b9e42f3f8dc9ecdedcb6fb7fc1a671aadb4b6dd38ad85729f9af9fc6e4,0x5a3ddfeefffe6fbf77eff9ce7dfe738367cfbbffdcfb7f80805bdd6cbff63b7efdfa7e8fbee3efbc7cf9fffcfff67b7ef3be16de7f3feffec04630044305a0,0xcfd3fe71b79ff0250feff9c5ba4ffbcef27f006a2e39dfed8edfbf70220b1dbf779fce017080b467f3a74eeec05c202d17e7f1762b1b9fce9d3f017080a840,0xd8cfe7f1b805b10298f779fba7ffb81587f7d39f4e02288100406e202f101488088475935bffeffbffdffefffef3bbf3b81387c8036193cef27f1b81b7e5db,0x7e7dfffefdfa7fcc76f0f6f3cefc3dbf7fc0501eff9fd69a9b79fbf77efff9fbceeff0308fffb2a43621db81807f4ff9fff80b63ff02308104407020301e02,0x36e04b1ff808c]) (by decide +kernel)
def n36_x6:=toC16 n36_d6
theorem n36_len6:26=n36_d6.length:=by decide +kernel
def n36_d7:=n36_st 1 [0xf]
theorem n36_l7:LN n36_T 7 n36_d7:=st1 26 n36_x6 n36_cfg n36_l6 n36_len6 rfl n36_d7 (hhSub 26 0 [0x3a3f35990eaebc82e5499dd250bd9ae469954c5696b5]) (by decide +kernel)
theorem n36_L:LowN true n36_R n36_T 8:=lowSearch n36_B n36_l7 (by decide +kernel)
def n37_T:=0x37c037c037c037c
def n37_R:=[0,1,2,3]
def n37_E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n37_B:cB n37_T n37_R n37_E:=by decide +kernel
def n37_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3],false)]
theorem n37_Z_ok:∀ s∈n37_Z,SliceProp true n37_R n37_T s:=s1 (mf 1 n37_B n2_B n2_L (by decide +kernel)) (s0)
def n37_C:List CC:=[(0,[])]
def n37_t:Tabs:=(n37_C.map (mkCut true n37_Z),[(n37_T,[])],[[],[1]],[2,3,4,5,6,8],[0,7,10,11,12])
theorem n37_tp:TabsP true n37_R n37_T n37_t:=mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n37_cfg:dC n37_R n37_T n37_E n37_t 1 2 31 6 5 32:=mkDC n37_B n37_tp (by decide +kernel)
def n37_I:=[xN 0,xN 1,xN 2,xN 3]
def n37_d6:=Packed.states n37_I wBank 9 1 [0xf]
theorem n37_l6:LN n37_T 6 n37_d6:=st0 5 n37_cfg n37_d6 (hhSub 3 0 [0x36dfb7]) (by decide +kernel)
theorem n37_L:LowN true n37_R n37_T 7:=lowSearch n37_B n37_l6 (by decide +kernel)
def n42_T:=0x3ce03ce03ce03ce
def n42_R:=[0,1,2,3]
def n42_E:=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n42_B:cB n42_T n42_R n42_E:=by decide +kernel
def n42_Z:List SliceD:=[]
theorem n42_Z_ok:∀ s∈n42_Z,SliceProp true n42_R n42_T s:=s0
def n42_C:List CC:=[]
def n42_t:Tabs:=(n42_C.map (mkCut true n42_Z),[(n42_T,[])],[[]],[1,7,8],[0,5,10,12,15])
theorem n42_tp:TabsP true n42_R n42_T n42_t:=mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n42_cfg:dC n42_R n42_T n42_E n42_t 0 1 31 3 5 32:=mkDC n42_B n42_tp (by decide +kernel)
def n42_I:=[xN 0,xN 1,xN 2,xN 3]
def n42_d4:=Packed.states n42_I wBank 9 1 [0xf]
theorem n42_l4:LN n42_T 4 n42_d4:=st0 3 n42_cfg n42_d4 (hhSub 0 0 []) (by decide +kernel)
theorem n42_L:LowN true n42_R n42_T 5:=lowSearch n42_B n42_l4 (by decide +kernel)
def n43_T:=0x3da03da03da03da
def n43_R:=[0,1,2,3]
def n43_E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n43_B:cB n43_T n43_R n43_E:=by decide +kernel
def n43_Z:List SliceD:=[(0x3333333333333333,4,[3,0,2],false),(0x1111111111111111,3,[2,3],false),(0x33003300330033,3,[0,2],false)]
theorem n43_Z_ok:∀ s∈n43_Z,SliceProp true n43_R n43_T s:=s1 (mf 0 n43_B n5_B n5_L (by decide +kernel)) (s1 (mf 0 n43_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n43_B n0_B n0_L (by decide +kernel)) (s0)))
def n43_C:List CC:=[(0,[]),(1,[]),(2,[])]
def n43_t:Tabs:=(n43_C.map (mkCut true n43_Z),[(n43_T,[])],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
theorem n43_tp:TabsP true n43_R n43_T n43_t:=mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n43_cfg:dC n43_R n43_T n43_E n43_t 3 4 511 7 9 512:=mkDC n43_B n43_tp (by decide +kernel)
def n43_I:=[xN 0,xN 1,xN 2,xN 3]
def n43_st:=Packed.states n43_I wBank 9
def n43_d4:=n43_st 4 [0x551d070a8b0543aa81d]
theorem n43_l4:LN n43_T 4 n43_d4:=st0 3 n43_cfg n43_d4 (hhSub 0 0 []) (by decide +kernel)
def n43_x4:=toC16 n43_d4
theorem n43_len4:4=n43_d4.length:=by decide +kernel
def n43_d5:=n43_st 9 [0x711f190f9347c603e121e070f0387cca3e341f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5:LN n43_T 5 n43_d5:=st1 4 n43_x4 n43_cfg n43_l4 n43_len4 rfl n43_d5 (hhSub 15 0 [0x2df1b658dd77f5]) (by decide +kernel)
def n43_x5:=toC16 n43_d5
theorem n43_len5:9=n43_d5.length:=by decide +kernel
def n43_d6:=n43_st 1 [0xf]
theorem n43_l6:LN n43_T 6 n43_d6:=st1 9 n43_x5 n43_cfg n43_l5 n43_len5 rfl n43_d6 (hhSub 26 0 [0x1069a4f3abd3e44ed2ba7abedf]) (by decide +kernel)
theorem n43_L:LowN true n43_R n43_T 7:=lowSearch n43_B n43_l6 (by decide +kernel)
def n46_T:=0x3ee03ee03ee03ee
def n46_R:=[0,1,2,3]
def n46_E:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n46_B:cB n46_T n46_R n46_E:=by decide +kernel
def n46_Z:List SliceD:=[]
theorem n46_Z_ok:∀ s∈n46_Z,SliceProp true n46_R n46_T s:=s0
def n46_C:List CC:=[]
def n46_t:Tabs:=(n46_C.map (mkCut true n46_Z),[(n46_T,[])],[[]],[1,2,5,6,8,9],[0,4,10,11,12,13])
theorem n46_tp:TabsP true n46_R n46_T n46_t:=mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n46_cfg:dC n46_R n46_T n46_E n46_t 0 1 63 6 6 64:=mkDC n46_B n46_tp (by decide +kernel)
def n46_I:=[xN 0,xN 1,xN 2,xN 3]
def n46_d4:=Packed.states n46_I wBank 9 1 [0xf]
theorem n46_l4:LN n46_T 4 n46_d4:=st0 3 n46_cfg n46_d4 (hhSub 0 0 []) (by decide +kernel)
theorem n46_L:LowN true n46_R n46_T 5:=lowSearch n46_B n46_l4 (by decide +kernel)
def n47_T:=0x6bc06bc06bc06bc
def n47_R:=[0,1,2,3]
def n47_E:=[(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
theorem n47_B:cB n47_T n47_R n47_E:=by decide +kernel
def n47_Z:List SliceD:=[(0x5555555555555555,4,[1,3,2],false),(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff,4,[1,0,2],true),(0x3333333333333333,4,[2,0,3],false),(0xf000f000f000f00,3,[0,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1],true),(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0x55005500550055,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n47_Z_ok:∀ s∈n47_Z,SliceProp true n47_R n47_T s:=s1 (mf 0 n47_B n4_B n4_L (by decide +kernel)) (s1 (mf 1 n47_B n0_B n0_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [1,0,2] 0 (r^^^1)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [2,0,3] 0 (r^^^2)) n4_B n4_L (by decide +kernel)) (s1 (mf 8 n47_B n0_B n0_L (by decide +kernel)) (s1 (mf 8 n47_B n1_B n1_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [3,0,1] 0 (r^^^3)) n5_B n5_L (by decide +kernel)) (s1 (mf 1 n47_B n0_B n0_L (by decide +kernel)) (s1 (mf 0 n47_B n0_B n0_L (by decide +kernel)) (s0)))))))))
def n47_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def n47_t:Tabs:=(n47_C.map (mkCut true n47_Z),[(n47_T,[])],[[]],[2,3,4,5,7,9,10],[0,1,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp:TabsP true n47_R n47_T n47_t:=mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n47_cfg:dC n47_R n47_T n47_E n47_t 9 10 511 7 9 512:=mkDC n47_B n47_tp (by decide +kernel)
def n47_I:=[xN 0,xN 1,xN 2,xN 3]
def n47_st:=Packed.states n47_I wBank 9
def n47_d4:=n47_st 1 [0x605d2b]
theorem n47_l4:LN n47_T 4 n47_d4:=st0 3 n47_cfg n47_d4 (hhSub 0 0 []) (by decide +kernel)
def n47_x4:=toC16 n47_d4
theorem n47_len4:1=n47_d4.length:=by decide +kernel
def n47_d5:=n47_st 32 [0x2bc751c3a8e1f738f3987a903e631e568f3947e8e3ca71e180f9987c2227271809cbcba3e841fa30bd145cde3aae1d570f89c505cdd17560bd106d5236a91f,0x52c7caa3f4a1ea48f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5:LN n47_T 5 n47_d5:=st1 1 n47_x4 n47_cfg n47_l4 n47_len4 rfl n47_d5 (hhSub 48 0 [0x156db1c76bafca56dab15ffc8ed6dfe5fe85b556b7f947]) (by decide +kernel)
def n47_x5:=toC16 n47_d5
theorem n47_len5:32=n47_d5.length:=by decide +kernel
def n47_d6:=n47_st 24 [0xb8f9c47c643ee81f248f8b07c223e0f1f268fa347c603e701f1e8f8487c1c3e271f328f9307c683e4a1f140f9207c2c3e1e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6:LN n47_T 6 n47_d6:=st1 32 n47_x5 n47_cfg n47_l5 n47_len5 rfl n47_d6 (hhSub 494 37 [0xed1fca54e998ff6186f56529797b76ffcbe7ae5fba3f250b8fc5afdb58e04d8039a00a2d00303f13d72f7df025542dacaedfc01c77fb0078280d2806540038,0x502800762bd776b7f965a5118aaab62aafffd6b97ebc71d1fff6968ac50a95ebdaed9175e7fafaff7ce5e0b8fc87e56f52f2f85a2fe0ac32fb4bffb7cf5df1,0x28d401c3006a5a2d4a1435d65a9fa00f0d7a5d028405001d1000ec141415c2d140645f9e52d665e3528003828320070c4aa806ba94a5050f2fbeddb680510,0x5168a52d509a8f1fa294b56d14a505e1caf94b528b45e143a9faeae52d1614a52f144e9404622d850110978b15fa1422801600804b55e3f4001ad]) (by decide +kernel)
def n47_x6:=toC16 n47_d6
theorem n47_len6:24=n47_d6.length:=by decide +kernel
def n47_d7:=n47_st 1 [0xf]
theorem n47_l7:LN n47_T 7 n47_d7:=st1 24 n47_x6 n47_cfg n47_l6 n47_len6 rfl n47_d7 (hhSub 24 29 [0x5804032dddf35990eaebc82e5499dd250bd9ae46995]) (by decide +kernel)
theorem n47_L:LowN true n47_R n47_T 8:=lowSearch n47_B n47_l7 (by decide +kernel)
def n50_T:=0x7bc07bc07bc07bc
def n50_R:=[0,1,2,3]
def n50_E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n50_B:cB n50_T n50_R n50_E:=by decide +kernel
def n50_Z:List SliceD:=[(0x5555555555555555,4,[3,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[1,0,3],true),(0x1111111111111111,3,[2,3],false),(0xff00ff00ff00ff,4,[1,0,2],true),(0x55005500550055,3,[1,2],false),(0xa0a0a0a0a0a0a0a,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n50_Z_ok:∀ s∈n50_Z,SliceProp true n50_R n50_T s:=s1 (mf 0 n50_B n5_B n5_L (by decide +kernel)) (s1 (mf 1 n50_B n5_B n5_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [1,0,3] 0 (r^^^3)) n4_B n4_L (by decide +kernel)) (s1 (mf 0 n50_B n0_B n0_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [1,0,2] 0 (r^^^1)) n4_B n4_L (by decide +kernel)) (s1 (mf 0 n50_B n0_B n0_L (by decide +kernel)) (s1 (mf 1 n50_B n0_B n0_L (by decide +kernel)) (s0)))))))
def n50_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n50_t:Tabs:=(n50_C.map (mkCut true n50_Z),[(n50_T,[])],[[]],[2,3,4,7,8,9,10],[0,6,11,12,13,14,15])
theorem n50_tp:TabsP true n50_R n50_T n50_t:=mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n50_cfg:dC n50_R n50_T n50_E n50_t 7 8 127 7 7 128:=mkDC n50_B n50_tp (by decide +kernel)
def n50_I:=[xN 0,xN 1,xN 2,xN 3]
def n50_st:=Packed.states n50_I wBank 9
def n50_d5:=n50_st 5 [0x321f088f8c07c503c1e1e]
theorem n50_l5:LN n50_T 5 n50_d5:=st0 4 n50_cfg n50_d5 (hhSub 20 0 [0x1f7e9f282b7f8afdf]) (by decide +kernel)
def n50_x5:=toC16 n50_d5
theorem n50_len5:5=n50_d5.length:=by decide +kernel
def n50_d6:=n50_st 1 [0xf]
theorem n50_l6:LN n50_T 6 n50_d6:=st1 5 n50_x5 n50_cfg n50_l5 n50_len5 rfl n50_d6 (hhSub 26 0 [0x358366a0c20563efbefa5f717]) (by decide +kernel)
theorem n50_L:LowN true n50_R n50_T 7:=lowSearch n50_B n50_l6 (by decide +kernel)
def n52_T:=0x8ee08ee08ee08ee
def n52_R:=[0,1,2,3]
def n52_E:=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n52_B:cB n52_T n52_R n52_E:=by decide +kernel
def n52_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem n52_Z_ok:∀ s∈n52_Z,SliceProp true n52_R n52_T s:=s1 (mf 0 n52_B n7_B n7_L (by decide +kernel)) (s0)
def n52_C:List CC:=[(0,[])]
def n52_t:Tabs:=(n52_C.map (mkCut true n52_Z),[(n52_T,[])],[[],[0]],[1,2,5,6,7,11],[0,4,9,10,15])
theorem n52_tp:TabsP true n52_R n52_T n52_t:=mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n52_cfg:dC n52_R n52_T n52_E n52_t 1 2 31 6 5 32:=mkDC n52_B n52_tp (by decide +kernel)
def n52_I:=[xN 0,xN 1,xN 2,xN 3]
def n52_d4:=Packed.states n52_I wBank 9 1 [0xf]
theorem n52_l4:LN n52_T 4 n52_d4:=st0 3 n52_cfg n52_d4 (hhSub 2 0 [0x3b7]) (by decide +kernel)
theorem n52_L:LowN true n52_R n52_T 5:=lowSearch n52_B n52_l4 (by decide +kernel)
def n54_T:=0xabe0abe0abe0abe
def n54_R:=[0,1,2,3]
def n54_E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n54_B:cB n54_T n54_R n54_E:=by decide +kernel
def n54_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[2,3,0],true),(0x55005500550055,3,[1,2],false)]
theorem n54_Z_ok:∀ s∈n54_Z,SliceProp true n54_R n54_T s:=s1 (mf 0 n54_B n1_B n1_L (by decide +kernel)) (s1 (mf 2 n54_B n7_B n7_L (by decide +kernel)) (s1 (mf 0 n54_B n0_B n0_L (by decide +kernel)) (s0)))
def n54_C:List CC:=[(0,[]),(1,[]),(2,[])]
def n54_t:Tabs:=(n54_C.map (mkCut true n54_Z),[(n54_T,[])],[[]],[1,2,3,4,5,7,9,11],[0,6,8,10,12,13,15])
theorem n54_tp:TabsP true n54_R n54_T n54_t:=mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
theorem n54_cfg:dC n54_R n54_T n54_E n54_t 3 4 127 8 7 128:=mkDC n54_B n54_tp (by decide +kernel)
def n54_I:=[xN 0,xN 1,xN 2,xN 3]
def n54_st:=Packed.states n54_I wBank 9
def n54_d3:=n54_st 4 [0x1d42c2c750f0a1d24ae917]
theorem n54_l3:LN n54_T 3 n54_d3:=st0 2 n54_cfg n54_d3 (hhSub 0 0 []) (by decide +kernel)
def n54_x3:=toC16 n54_d3
theorem n54_len3:4=n54_d3.length:=by decide +kernel
def n54_d4:=n54_st 12 [0x388b095d82c2d758b0b4e22c27760fbac7c68282c3d0a0b4be282d1a0a0b8f43e5f1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4:LN n54_T 4 n54_d4:=st1 4 n54_x3 n54_cfg n54_l3 n54_len3 rfl n54_d4 (hhSub 18 0 [0x36ed6d95b6e9b6f5]) (by decide +kernel)
def n54_x4:=toC16 n54_d4
theorem n54_len4:12=n54_d4.length:=by decide +kernel
def n54_d5:=n54_st 12 [0x388f8c87c583a2c1f088ea347ce03e651f1a0f8a074503e161d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5:LN n54_T 5 n54_d5:=st1 12 n54_x4 n54_cfg n54_l4 n54_len4 rfl n54_d5 (hhSub 49 0 [0x3d1adb7ec6e6b9906b6ccab8db7136692f4c915bdb6575ac1d9f]) (by decide +kernel)
def n54_x5:=toC16 n54_d5
theorem n54_len5:12=n54_d5.length:=by decide +kernel
def n54_d6:=n54_st 1 [0xf]
theorem n54_l6:LN n54_T 6 n54_d6:=st1 12 n54_x5 n54_cfg n54_l5 n54_len5 rfl n54_d6 (hhSub 28 0 [0x27b3637234ce355a679e2f6f2d7d5f]) (by decide +kernel)
theorem n54_L:LowN true n54_R n54_T 7:=lowSearch n54_B n54_l6 (by decide +kernel)
def n58_T:=0x244ee000244ee
def n58_R:=[0,1,2,3,4]
def n58_E:=[(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n58_B:cB n58_T n58_R n58_E:=by decide +kernel
def n58_Z:List SliceD:=[]
theorem n58_Z_ok:∀ s∈n58_Z,SliceProp true n58_R n58_T s:=s0
def n58_C:List CC:=[]
def n58_t:Tabs:=(n58_C.map (mkCut true n58_Z),[(n58_T,[])],[[]],[1,2,5,7,14,17],[0,9,12,15,16,18,19,21,25,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp:TabsP true n58_R n58_T n58_t:=mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg:dC n58_R n58_T n58_E n58_t 0 1 1023 6 10 1024:=mkDC n58_B n58_tp (by decide +kernel)
def n58_I:=[xN 0,xN 1,xN 2,xN 3,xN 4]
def n58_d5:=Packed.states n58_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5:LN n58_T 5 n58_d5:=st0 4 n58_cfg n58_d5 (hhSub 0 0 []) (by decide +kernel)
theorem n58_L:LowN true n58_R n58_T 6:=lowSearch n58_B n58_l5 (by decide +kernel)
def n67_T:=0xa54fe000a54fe
def n67_R:=[0,1,2,3,4]
def n67_E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n67_B:cB n67_T n67_R n67_E:=by decide +kernel
def n67_Z:List SliceD:=[]
theorem n67_Z_ok:∀ s∈n67_Z,SliceProp true n67_R n67_T s:=s0
def n67_C:List CC:=[]
def n67_t:Tabs:=(n67_C.map (mkCut true n67_Z),[(n67_T,[])],[[]],[1,2,4,5,10,12,19],[0,8,9,13,18,20,21,23,27,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp:TabsP true n67_R n67_T n67_t:=mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg:dC n67_R n67_T n67_E n67_t 0 1 1023 7 10 1024:=mkDC n67_B n67_tp (by decide +kernel)
def n67_I:=[xN 0,xN 1,xN 2,xN 3,xN 4]
def n67_d5:=Packed.states n67_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l5:LN n67_T 5 n67_d5:=st0 4 n67_cfg n67_d5 (hhSub 0 0 []) (by decide +kernel)
theorem n67_L:LowN true n67_R n67_T 6:=lowSearch n67_B n67_l5 (by decide +kernel)
def n68_T:=0xabafe000abafe
def n68_R:=[0,1,2,3,4]
def n68_E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem n68_B:cB n68_T n68_R n68_E:=by decide +kernel
def n68_Z:List SliceD:=[(0xcccccccccccccccc,5,[3,0,2,4],false),(0xf0f0f0f0f0f0f0f,5,[4,3,1,0],false),(0xc0c0c0c0c0c0c0c,4,[3,4,0],true),(0xf00ff00f,7,[0,1,2,4],false)]
theorem n68_Z_ok:∀ s∈n68_Z,SliceProp true n68_R n68_T s:=s1 (mS (fun r=>rowOf [3,0,2,4] 2 (r^^^1)) n52_B n52_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,3,1,0] 0 (r^^^15)) n52_B n52_L (by decide +kernel)) (s1 (mf 2 n68_B n7_B n7_L (by decide +kernel)) (s1 (mS (tieRow [0,1,2,4] 3 2 false) n54_B n54_L (by decide +kernel)) (s0))))
def n68_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(2,1,3)]),(3,[(3,0,1)])]
def n68_t:Tabs:=(n68_C.map (mkCut true n68_Z),[(n68_T,[])],[[]],[1,2,4,5,6,9,12,15,17,19],[0,8,10,14,16,18,21,22,23,25,27,28,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp:TabsP true n68_R n68_T n68_t:=mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg:dC n68_R n68_T n68_E n68_t 6 7 8191 10 13 8192:=mkDC n68_B n68_tp (by decide +kernel)
def n68_I:=[xN 0,xN 1,xN 2,xN 3,xN 4]
def n68_st:=Packed.states n68_I wBank 9
def n68_d4:=n68_st 2 [0x2f8a098781a17c5078]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4:LN n68_T 4 n68_d4:=st0 3 n68_cfg n68_d4 (hhSub 0 0 []) (by decide +kernel)
def n68_x4:=toC16 n68_d4
theorem n68_len4:2=n68_d4.length:=by decide +kernel
def n68_d5:=n68_st 32 [0x581f0bb591eac077581ed5c6f561bd5477541ed4c6f521bd4477501ed3c7a671ea987ae41e8a0985c1a0a0b94e1ed347a7a14164be282c97c505d2f8ee983d,0xaf8f6bc3dae8fab83ead8f6b47c2cac0f859]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l5:LN n68_T 5 n68_d5:=st1 2 n68_x4 n68_cfg n68_l4 n68_len4 rfl n68_d5 (hhSub 18 0 [0x2da453fb6492293c56c]) (by decide +kernel)
def n68_x5:=toC16 n68_d5
theorem n68_len5:32=n68_d5.length:=by decide +kernel
def n68_d6:=n68_st 26 [0xb10fd1e3f0c8fc263f200fc743f3e0f4f83f0c0f4383f160fc1e3fb08fec03f588fc003f1e8fc243f070fc4e3f260fc683f140f4503f0b0f43c3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l6:LN n68_T 6 n68_d6:=st1 32 n68_x5 n68_cfg n68_l5 n68_len5 rfl n68_d6 (hhSub 97 29 [0x4c3d80128f9d0118b802210db8b40100cb39effb7d3ea3b7f9facf276c5664c7577bc827ca9773d9fbbd825dcf642ffcd9ecd7234d154fffc9db8a5a7b7aa,0]) (by decide +kernel)
def n68_x6:=toC16 n68_d6
theorem n68_len6:26=n68_d6.length:=by decide +kernel
def n68_d7:=n68_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l7:LN n68_T 7 n68_d7:=st1 26 n68_x6 n68_cfg n68_l6 n68_len6 rfl n68_d7 (hhSub 44 29 [0x20196eef9759861f643abbde782fcbcee933ba4a17b35cb1a66aa7c5ed]) (by decide +kernel)
theorem n68_L:LowN true n68_R n68_T 8:=lowSearch n68_B n68_l7 (by decide +kernel)
def n69_T:=0xaf3fa000af3fa
def n69_R:=[0,1,2,3,4]
def n69_E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem n69_B:cB n69_T n69_R n69_E:=by decide +kernel
def n69_Z:List SliceD:=[]
theorem n69_Z_ok:∀ s∈n69_Z,SliceProp true n69_R n69_T s:=s0
def n69_C:List CC:=[]
def n69_t:Tabs:=(n69_C.map (mkCut true n69_Z),[(n69_T,[])],[[]],[3,6,8,9,15,17],[0,2,10,11,16,21,22,25])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp:TabsP true n69_R n69_T n69_t:=mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg:dC n69_R n69_T n69_E n69_t 0 1 255 6 8 256:=mkDC n69_B n69_tp (by decide +kernel)
def n69_I:=[xN 0,xN 1,xN 2,xN 3,xN 4]
def n69_d5:=Packed.states n69_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5:LN n69_T 5 n69_d5:=st0 4 n69_cfg n69_d5 (hhSub 0 0 []) (by decide +kernel)
theorem n69_L:LowN true n69_R n69_T 6:=lowSearch n69_B n69_l5 (by decide +kernel)
def n75_T:=0xf3afa000f3afa
def n75_R:=[0,1,2,3,4]
def n75_E:=[(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,0,16)]
theorem n75_B:cB n75_T n75_R n75_E:=by decide +kernel
def n75_Z:List SliceD:=[(0x99999999,8,[0,2,3,4],false)]
theorem n75_Z_ok:∀ s∈n75_Z,SliceProp true n75_R n75_T s:=s1 (mS (tieRow [0,2,3,4] 1 0 false) n36_B n36_L (by decide +kernel)) (s0)
def n75_C:List CC:=[(0,[])]
def n75_t:Tabs:=(n75_C.map (mkCut true n75_Z),[(n75_T,[])],[[]],[1,4,7,11,12,13,16],[0,10,14,15,20,24,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp:TabsP true n75_R n75_T n75_t:=mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg:dC n75_R n75_T n75_E n75_t 1 2 127 7 7 128:=mkDC n75_B n75_tp (by decide +kernel)
def n75_I:=[xN 0,xN 1,xN 2,xN 3,xN 4]
def n75_d7:=Packed.states n75_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l7:LN n75_T 7 n75_d7:=st0 6 n75_cfg n75_d7 (hhSub 4 0 [0xfb7edfb7]) (by decide +kernel)
theorem n75_L:LowN true n75_R n75_T 8:=lowSearch n75_B n75_l7 (by decide +kernel)
def n77_T:=0xff2fa000ff2fa
def n77_R:=[0,1,2,3,4]
def n77_E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
theorem n77_B:cB n77_T n77_R n77_E:=by decide +kernel
def n77_Z:List SliceD:=[(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x1111111111111111,4,[2,3,4],false),(0x33003300330033,4,[2,0,4],true)]
theorem n77_Z_ok:∀ s∈n77_Z,SliceProp true n77_R n77_T s:=s1 (mf 0 n77_B n46_B n46_L (by decide +kernel)) (s1 (mf 2 n77_B n42_B n42_L (by decide +kernel)) (s1 (mf 0 n77_B n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [2,0,4] 0 (r^^^4)) n4_B n4_L (by decide +kernel)) (s0))))
def n77_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[])]
def n77_t:Tabs:=(n77_C.map (mkCut true n77_Z),[(n77_T,[])],[[]],[1,3,4,5,6,9,12,13,15,17,18],[0,2,8,11,21,22,25,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp:TabsP true n77_R n77_T n77_t:=mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg:dC n77_R n77_T n77_E n77_t 4 5 511 11 9 512:=mkDC n77_B n77_tp (by decide +kernel)
def n77_I:=[xN 0,xN 1,xN 2,xN 3,xN 4]
def n77_st:=Packed.states n77_I wBank 9
def n77_d4:=n77_st 3 [0x1d0c8a7631f2c46456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4:LN n77_T 4 n77_d4:=st0 3 n77_cfg n77_d4 (hhSub 0 0 []) (by decide +kernel)
def n77_x4:=toC16 n77_d4
theorem n77_len4:3=n77_d4.length:=by decide +kernel
def n77_d5:=n77_st 5 [0x803f1d0fc6437588f8683e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l5:LN n77_T 5 n77_d5:=st1 3 n77_x4 n77_cfg n77_l4 n77_len4 rfl n77_d5 (hhSub 5 0 [0x16db45a]) (by decide +kernel)
def n77_x5:=toC16 n77_d5
theorem n77_len5:5=n77_d5.length:=by decide +kernel
def n77_d6:=n77_st 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l6:LN n77_T 6 n77_d6:=st1 5 n77_x5 n77_cfg n77_l5 n77_len5 rfl n77_d6 (hhSub 16 0 [0x26216f6ff70b29f]) (by decide +kernel)
theorem n77_L:LowN true n77_R n77_T 7:=lowSearch n77_B n77_l6 (by decide +kernel)
def n86_T:=0xd8ddf0f0ffffcc00
def n86_R:=[0,1,2,3,4,5]
def n86_E:=[(0,48,49),(1,8,10),(2,32,36),(3,2,10),(4,0,16),(5,4,36)]
theorem n86_B:cB n86_T n86_R n86_E:=by decide +kernel
def n86_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,8,[2,3,5,1,4],true),(0xf0f0f0f0f0f0f0f,8,[5,0,3,1,4],false),(0x3333333333333333,7,[0,3,5,2,4],false),(0x3c003c003c003c00,7,[0,1,4,5],true),(0xc03c0300c03c030,8,[4,5,0,3],true),(0x5555555555555555,6,[5,1,3,2,4],true),(0x3c3c000000003c3c,7,[0,3,2,5],false),(0xaaaa5555aaaa5555,8,[2,3,5,1,0],true),(0x4444444444444444,5,[5,3,2,4],true),(0x30003000300030,4,[4,0,5],true),(0xffffffff00000000,6,[1,3,4,0,2],true),(0xa0a0a0a0a0a0a0a0,6,[5,3,4,1],true),(0x3000300030003000,4,[4,0,5],true),(0xaa00aa00aa00aa00,6,[2,5,4,1],true),(0xaaaaaaaa55555555,8,[2,3,0,1,4],true),(0xa000a000a000a0,4,[4,1,5],true),(0xa500a5a500a500,7,[2,5,1,4],true),(0x50a050a050a050a0,7,[4,0,1,5],true)]
set_option maxHeartbeats 0 in
theorem n86_Z_ok:∀ s∈n86_Z,SliceProp true n86_R n86_T s:=s1 (mS (fun r=>rowOf [2,3,5,1,4] 1 (r^^^5)) n75_B n75_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,0,3,1,4] 0 (r^^^29)) n68_B n68_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [0,3,5,2,4] 0 (r^^^29)) n77_B n77_L (by decide +kernel)) (s1 (mS (fun r=>ft [0,1,4,5] 8 2 1 true (r^^^8)) n35_B n35_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [4,5,0,3] 1 3 false 2 4 true (r^^^3)) n16_B n16_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,1,3,2,4] 0 (r^^^6)) n67_B n67_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [0,3,2,5] 1 2 true 4 5 false (r^^^10)) n34_B n34_L (by decide +kernel)) (s1 (mS (fun r=>tieRow [2,3,5,1,0] 4 0 false (r^^^5)) n75_B n75_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,3,2,4] 2 (r^^^2)) n24_B n24_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,0,5] 4 (r^^^3)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [1,3,4,0,2] 32 (r^^^15)) n69_B n69_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,3,4,1] 5 (r^^^1)) n25_B n25_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,0,5] 12 (r^^^3)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [2,5,4,1] 9 (r^^^3)) n22_B n22_L (by decide +kernel)) (s1 (mS (fun r=>tieRow [2,3,0,1,4] 5 0 false (r^^^5)) n75_B n75_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,1,5] 5 (r^^^1)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [2,5,1,4] 0 2 false 3 5 true (r^^^3)) n12_B n12_L (by decide +kernel)) (s1 (mS (fun r=>ft [4,0,1,5] 4 3 0 true (r^^^3)) n11_B n11_L (by decide +kernel)) (s0))))))))))))))))))
def n86_C:List CC:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,2,4)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(0,2,4)]),(1,[(2,0,4)]),(6,[(3,0,3)]),(11,[]),(7,[(3,0,2)]),(12,[]),(2,[(0,0,2)]),(13,[]),(14,[]),(2,[(0,0,4)]),(15,[]),(1,[(2,0,4),(2,2,5)]),(0,[(2,2,4),(1,3,5)]),(1,[(2,0,4),(1,3,5)]),(0,[(3,2,4)]),(1,[(0,1,4)]),(0,[(3,2,4),(1,3,5)]),(0,[(1,2,4)]),(1,[(0,0,4)]),(1,[(0,0,4),(0,1,5)]),(1,[(0,0,2)]),(16,[(0,0,1)]),(1,[(2,2,4)]),(1,[(0,2,4)]),(1,[(0,0,1)]),(17,[(0,1,3)]),(17,[(0,0,1)]),(0,[(2,2,3)]),(1,[(2,0,3)]),(0,[(1,2,3)]),(0,[(3,3,4)]),(1,[(3,3,4)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(1,[(1,3,4),(0,0,5)]),(1,[(0,0,1),(2,4,5)]),(1,[(0,0,1),(2,2,5)]),(1,[(0,0,1),(1,2,5)]),(1,[(0,1,4),(2,0,5)]),(1,[(0,1,4),(2,2,5)]),(1,[(0,1,4),(1,2,5)])]
def n86_t:Tabs:=(n86_C.map (mkCut true n86_Z),[(n86_T,[])],[[]],[10,11,14,16,17,18,20,21,22,24,25,26,28,29,36,37,38,39,44,45,46,48,50,52,55,59,60,62],[2,3,5,6,8,9,12,32,33,34,42,43,49,53,56,57,58,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_tp:TabsP true n86_R n86_T n86_t:=mkTabsP (cutsGood n86_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_cfg:dC n86_R n86_T n86_E n86_t 53 54 262143 28 18 262144:=mkDC n86_B n86_tp (by decide +kernel)
def n86_st:=Packed.states xRoots6 wBank 9
def n86_d5:=n86_st 2 [0x1bbb4b80680c9a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l5:LN n86_T 5 n86_d5:=st0 4 n86_cfg n86_d5 (hhSub 0 0 []) (by decide +kernel)
def n86_x5:=toC16 n86_d5
theorem n86_len5:2=n86_d5.length:=by decide +kernel
def n86_d6:=n86_st 31 [0x590fc001095c380015cee00174040193c0312975650197c031a97c0376975640197837019780512974030396c030397c0b00094f20580cb606800ba0300cba,0xf012972b30116d671f804253e9b4040815c101297566081784108178100416c1401094f20a040b659800b677800b6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l6:LN n86_T 6 n86_d6:=st1 2 n86_x5 n86_cfg n86_l5 n86_len5 rfl n86_d6 (hhSub 11 54 [0x7bea4a037101b0f2406c3c9]) (by decide +kernel)
def n86_x6:=toC16 n86_d6
theorem n86_len6:31=n86_d6.length:=by decide +kernel
def n86_d7:=n86_st 52 [0x82f828022d8007d2f800f12f818002f808002f800722f812002f8008f2f826002f800252e8063f000065f0d8005f0147e0001cb60001cbe05800b603000ba,0x104a5dbcc4a5ddac7fb50ff691fc9e3fbc84a5dda07f1d8fe1812976023e97c040117c090117c024797c130117c0212974101f804102f884022f804082d804,0xb31dde03ebbc77b78fa0c0213e040297d6e1fd683f8847f1c0ff6d1fed83f894fa5d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l7:LN n86_T 7 n86_d7:=st1 31 n86_x6 n86_cfg n86_l6 n86_len6 rfl n86_d7 (hhSub 244 54 [0xde9bdc03214a6abfeee0190f7500ec407420381019080d87dadc93ed62f4b169906d402610198f53355549a640663ccf00d052cf5334cd557bdd5ed557b549,0xecdee0178ff55dd404c10250eea59009440602cd755269967806229659aea66b99e49a53799adef24d7f6b140863eab7b5ddcc810840783efa026101c8d6f7,0x4cd021881407fa5533d01184cfdf40451f4a81445524af42f4de80f053e935fd2405c3e892bec20288cde677535c0a03e85abb8defa04f101e08094409633b,0xabc8202988202488150475752ba9318c6040481318c9f9]) (by decide +kernel)
def n86_x7:=toC16 n86_d7
set_option maxHeartbeats 0 in
theorem n86_len7:52=n86_d7.length:=by decide +kernel
def n86_d8:=n86_st 15 [0x7d1fde23f8307f020fe721fc123fa3c7f098fe251ede63f87c7f790fe181fc043f0007e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l8:LN n86_T 8 n86_d8:=st1 52 n86_x7 n86_cfg n86_l7 n86_len7 rfl n86_d8 (hhSub 637 54 [0xb29dd4fa99dfff75700e86bbab99a9daf69349aeeee6799e6799eef6b7b5ab7b5bdaded6f6b2792792792792594f24fa9addd5dd5ffeeae66ab56aef69349a,0x29e499326a06ac07135fd24c9e90246a354ebc02d10c34c4c4c9005829e9f5e24d00b05299c6373266799e67bbd9df67677d9df677d67d9d4eea7753ba9dd4,0x536f5b77b7bc02819132253004e290138a64e4f27503560389afea4e4a78246a354ea12186966326264899d3ebd24d19202914a6700ac62644c4c0150a4054,0xa0055ebab9aeb22a57fecd2a02a0718ca8015540463ebf585759ac6409c2c80fc7d7ae31b8918ca925492a05b1319502b0aa05310d95f7df7d026886de80f8,0x2a632a1933204216401c6e303366f7df4ce6baca546ffb340c02a00e579506540403ebf585759ac640a02c81047d7a0a8015540442a86409e2c8100591c632,0xf24d2951bfeca8cc8c5318c0651060aea6d5eacccc64c4ce6f5e91a8c600e881106d31b8b6b230542a05c100f0fafd69898340a22340863c6fae03a1ea0018,0x4d9a6b40ba2e4a0521281184a36d31b95b4016aaf5d5c96a7936c8aadff96a6cd318c664664045131869b953000c66cdefbe99c864]) (by decide +kernel)
def n86_x8:=toC16 n86_d8
theorem n86_len8:15=n86_d8.length:=by decide +kernel
def n86_d9:=n86_st 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l9:LN n86_T 9 n86_d9:=st1 15 n86_x8 n86_cfg n86_l8 n86_len8 rfl n86_d9 (hhSub 41 54 [0x3bbb870e1c3ba367d3a74e9ac11b6ffff836fd1b7]) (by decide +kernel)
theorem n86_L:LowN true n86_R n86_T 10:=lowSearch n86_B n86_l9 (by decide +kernel)
def raw:=0xd8ddf0f0ffffcc00
def t2_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,8,[2,3,5,1,4],true),(0xf0f0f0f0f0f0f0f,8,[5,0,3,1,4],false),(0xaa00aa00aa00aa0,8,[2,5,1,4],true),(0x5555555555555555,6,[5,1,3,2,4],true),(0xffffffff00000000,6,[1,3,4,0,2],true),(0x3333333333333333,7,[0,3,5,2,4],false),(0xa0a0a0a0a0a0a0a0,6,[5,3,4,1],true),(0xaa00aa00aa00aa00,6,[2,5,4,1],true),(0x22002200220022,4,[4,2,5],false),(0xcccccccccccccccc,6,[5,3,0,2,4],true),(0xa000a000a000a00,4,[1,4,5],false),(0x2200220022002200,4,[4,2,5],false),(0xc030c030c030c03,7,[4,0,1,5],true),(0xa5a50000a5a500,7,[2,5,1,4],true),(0x50a050a0050a050a,7,[4,1,3,5],true),(0x50a050a050a050a0,7,[4,0,1,5],true),(0xaa005500aa00550,8,[3,5,1,4],true),(0x3000300030003000,4,[4,0,5],true),(0x4444444444444444,5,[5,3,2,4],true),(0x2121848421218484,7,[2,3,4,5],true),(0x2121212184848484,7,[2,3,4,5],true),(0x2828282828282828,7,[3,5,1,4],true),(0xc03c0300c03c030,8,[4,5,0,3],true),(0xaa00aa005500550,8,[3,5,1,4],true),(0xa500a5a500a500,7,[2,5,1,4],true),(0x20002000200020,3,[4,5],false),(0xa000a000a000a0,4,[4,1,5],true),(0x3c003c003c003c00,7,[0,1,4,5],true),(0x3c3c000000003c3c,7,[0,3,2,5],false),(0x1428142814281428,8,[3,2,5,4],true),(0x2000200020002000,3,[4,5],false),(0x2424242424242424,7,[3,2,4,5],true)]
set_option maxHeartbeats 0 in
theorem t2_Z_ok:∀ s∈t2_Z,SliceProp true n86_R n86_T s:=s1 (mS (fun r=>rowOf [2,3,5,1,4] 1 (r^^^5)) n75_B n75_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,0,3,1,4] 0 (r^^^29)) n68_B n68_L (by decide +kernel)) (s1 (mS (fun r=>ft [2,5,1,4] 1 3 2 true (r^^^3)) n36_B n36_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,1,3,2,4] 0 (r^^^6)) n67_B n67_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [1,3,4,0,2] 32 (r^^^15)) n69_B n69_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [0,3,5,2,4] 0 (r^^^29)) n77_B n77_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,3,4,1] 5 (r^^^1)) n25_B n25_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [2,5,4,1] 9 (r^^^3)) n22_B n22_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,2,5] 1 (r^^^2)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,3,0,2,4] 2 (r^^^2)) n58_B n58_L (by decide +kernel)) (s1 (mf 9 n86_B n7_B n7_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,2,5] 9 (r^^^2)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>ft [4,0,1,5] 0 3 1 false (r^^^9)) n54_B n54_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [2,5,1,4] 0 2 false 3 4 true (r^^^3)) n12_B n12_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [4,1,3,5] 0 3 true 2 5 false (r^^^1)) n11_B n11_L (by decide +kernel)) (s1 (mS (fun r=>ft [4,0,1,5] 4 3 0 true (r^^^3)) n11_B n11_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [3,5,1,4] 0 4 false 2 3 true (r^^^2)) n36_B n36_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,0,5] 12 (r^^^3)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [5,3,2,4] 2 (r^^^2)) n24_B n24_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [2,3,4,5] 0 2 false 1 4 true (r^^^9)) n43_B n43_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [2,3,4,5] 0 2 false 1 5 true (r^^^9)) n43_B n43_L (by decide +kernel)) (s1 (mS (fun r=>ft [3,5,1,4] 1 2 1 true (r^^^2)) n37_B n37_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [4,5,0,3] 1 3 false 2 4 true (r^^^3)) n16_B n16_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [3,5,1,4] 0 5 false 2 3 true (r^^^2)) n36_B n36_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [2,5,1,4] 0 2 false 3 5 true (r^^^3)) n12_B n12_L (by decide +kernel)) (s1 (mf 5 n86_B n0_B n0_L (by decide +kernel)) (s1 (mS (fun r=>rowOf [4,1,5] 5 (r^^^1)) n4_B n4_L (by decide +kernel)) (s1 (mS (fun r=>ft [0,1,4,5] 8 2 1 true (r^^^8)) n35_B n35_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [0,3,2,5] 1 2 true 4 5 false (r^^^10)) n34_B n34_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [3,2,5,4] 0 3 true 1 2 true (r^^^7)) n47_B n47_L (by decide +kernel)) (s1 (mf 13 n86_B n0_B n0_L (by decide +kernel)) (s1 (mS (fun r=>ft2 [3,2,4,5] 0 2 false 1 2 true (r^^^10)) n50_B n50_L (by decide +kernel)) (s0))))))))))))))))))))))))))))))))
def t2_C:List CC:=[(0,[]),(1,[]),(2,[]),(0,[(1,2,4)]),(1,[(1,0,4)]),(3,[]),(4,[]),(5,[]),(2,[(1,1,3)]),(6,[]),(7,[]),(1,[(0,0,4)]),(1,[(0,0,4),(0,1,5)]),(8,[]),(9,[]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(10,[]),(11,[]),(12,[]),(7,[(2,1,2)]),(1,[(0,2,4)]),(13,[(0,0,1)]),(12,[(0,0,1)]),(12,[(0,1,3)]),(1,[(1,0,4),(0,1,5)]),(14,[]),(5,[(0,2,3)]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[(3,0,2)]),(20,[(0,0,2)]),(21,[]),(22,[]),(1,[(0,0,3)]),(1,[(1,3,4)]),(1,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(0,3,4)]),(23,[]),(5,[(0,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(2,2,5)]),(1,[(0,0,1),(1,2,5)]),(0,[(3,2,4)]),(5,[(0,0,4)]),(1,[(0,1,4)]),(1,[(0,1,4),(2,2,5)]),(1,[(0,1,4),(1,2,5)]),(2,[(2,1,3)]),(1,[(2,1,3)]),(1,[(0,1,3)]),(2,[(0,1,3)]),(24,[(0,0,3)]),(24,[(0,0,1),(0,3,4)]),(0,[(0,2,4),(0,0,2)]),(24,[]),(12,[(0,0,2)]),(25,[]),(24,[(0,0,1)]),(12,[(0,0,1),(2,2,4)]),(26,[]),(13,[]),(12,[(0,2,3)]),(12,[(0,1,3),(0,2,3)]),(13,[(0,0,3)]),(16,[(3,0,1)]),(2,[(0,0,1)]),(0,[(0,0,2)]),(1,[(1,0,3)]),(1,[(1,0,3),(0,1,5)]),(15,[(0,1,3)]),(15,[(0,0,1)]),(12,[(2,1,2)]),(12,[(0,1,2)]),(0,[(0,0,2),(1,3,4)]),(19,[(0,0,3)]),(0,[(1,3,4),(0,2,5),(0,0,2)]),(0,[(0,1,3),(0,0,2)]),(0,[(0,1,3),(1,4,5),(0,0,2)]),(5,[(0,0,4),(0,2,3)]),(0,[(2,1,2),(0,0,2)]),(24,[(0,0,1),(2,1,3)]),(0,[(0,0,2),(2,1,4)]),(0,[(0,0,2),(1,4,5)]),(2,[(0,0,1),(1,3,4)]),(6,[(0,0,2)]),(0,[(1,2,3)]),(20,[]),(2,[(1,1,2)]),(0,[(1,3,4)]),(19,[]),(2,[(1,2,3)]),(0,[(1,3,4),(0,2,5)]),(19,[(0,0,2)]),(2,[(3,0,2)]),(0,[(0,1,3),(1,2,5)]),(2,[(3,0,2),(1,1,4)]),(7,[(2,1,2),(1,3,4)]),(2,[(3,0,2),(1,3,4)]),(27,[]),(28,[]),(27,[(0,0,3)]),(27,[(0,0,2)]),(0,[(0,2,4),(2,1,2)]),(24,[(0,0,1),(3,3,4)]),(2,[(1,0,1)]),(29,[(3,0,2)]),(0,[(2,1,2),(1,4,5)]),(0,[(3,2,4),(1,3,5)]),(0,[(2,2,3)]),(6,[(2,0,2)]),(2,[(1,0,3)]),(29,[(3,0,3)]),(15,[(3,0,1)]),(15,[(3,0,1),(2,3,4)]),(30,[]),(0,[(2,0,4)]),(15,[(3,0,3),(2,1,4)]),(31,[(2,1,2)]),(0,[(2,2,4),(1,3,5)]),(2,[(2,0,3)]),(0,[(3,3,4)])]
def t2_D:List Q4:=[(48,56,60,61),(24,56,60,61),(36,34,50,58),(17,49,51,58),(11,43,59,58),(17,49,48,56),(10,41,45,61),(10,42,50,58),(10,42,26,58),(16,34,50,58),(11,43,47,61),(17,49,51,43),(51,34,50,58),(10,42,46,58),(10,8,24,56),(25,57,59,58),(44,12,28,53),(10,34,50,58),(17,3,11,43),(10,42,59,58),(16,57,59,58),(37,53,55,58),(18,3,11,43),(16,8,10,42),(16,56,50,58),(36,32,48,49),(16,41,45,61),(16,56,26,58),(16,56,60,53),(10,42,46,61),(16,56,59,58),(11,34,50,58),(16,49,51,57),(14,34,50,58),(11,41,45,61),(17,33,37,53),(21,49,50,58),(36,5,37,53),(10,43,27,58),(16,56,25,57),(36,8,10,42),(36,12,44,61),(44,4,20,53),(10,2,26,58),(10,42,59,35),(11,43,50,42),(16,49,25,57),(16,56,60,61),(17,8,10,42),(17,32,48,56),(17,49,52,57),(20,32,36,53),(37,4,36,12),(37,53,45,61),(37,53,55,61),(44,12,28,61),(50,56,60,61),(50,58,59,43),(51,35,50,58),(60,61,29,53),(60,61,45,53)]
def t2_t:Tabs2N:=(t2_C.map (mkCut true t2_Z),[[]],[10,11,14,15,17,18,20,21,22,23,24,25,26,27,28,29,36,37,38,39,44,45,47,48,50,51,52,55,59,60,62,63],[2,3,4,5,6,7,8,9,12,32,33,34,35,40,41,42,43,49,53,56,57,58,61],t2_D)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_tp:Tabs2NP n86_R raw n86_T t2_t:=mkTabs2NP (cutsGood t2_Z_ok (by decide +kernel)) (by decide +kernel)
def t2_PM:=t2_t.mts.map (Nat.pow 2)
def t2_QM:=t2_t.xts.map (Nat.pow 2)
def t2_CB:=buildCB t2_D
def t2_C16:=toC16 t2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_cfg:DagCfg2N n86_R raw n86_T t2_t 125 8388607 32 23 8388608 (mkRep 23 32) (2^(32*23)-1) (2^61-1) t2_PM t2_QM t2_CB t2_C16:=mkDagCfg2N t2_tp (by decide +kernel)
def t2_st:=Packed.states xRoots6 wBank 9
def t2_d1_3:=t2_st 1 [0xd483d0d0]
theorem t2_l1_3:L2 raw 3 1 t2_d1_3:=levelStep2N (b:=3) (r:=1) (nlB:=0) (nlR1:=0) (nlR2:=0) (nxB:=[]) (nxR1:=[]) (nxR2:=[]) (hhRoot 0 0 []) rfl t2_cfg (Level2N_nil raw 2 1) (Level2N_nil raw 2 0) (Level2N_nil raw 2 0) rfl rfl rfl rfl rfl rfl (by decide +kernel)
def t2_x1_3:=toC16 t2_d1_3
theorem t2_len1_3:1=t2_d1_3.length:=by decide +kernel
def t2_d1_4:=t2_st 13 [0x5520743481a73481a40d39bd0f0033d8b8033d4b80d018ac7402c0c913c00c912e0fc155a9a41a0a8c4e8158540e690681a313a056061000d10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_4:L2 raw 4 1 t2_d1_4:=levelStep2N (b:=4) (r:=1) (nlB:=1) (nlR1:=0) (nlR2:=0) (nxB:=t2_x1_3) (nxR1:=[]) (nxR2:=[]) (hhRoot 2 0 [0x33f9f]) rfl t2_cfg t2_l1_3 (Level2N_nil raw 3 0) (Level2N_nil raw 3 0) t2_len1_3 rfl rfl rfl rfl rfl (by decide +kernel)
def t2_x1_4:=toC16 t2_d1_4
theorem t2_len1_4:13=t2_d1_4.length:=by decide +kernel
def t2_d2_4:=t2_st 4 [0x3f0562c00440561510001103f0358a00440560d1000110]
theorem t2_l2_4:L2 raw 4 2 t2_d2_4:=levelStep2N (b:=4) (r:=2) (nlB:=0) (nlR1:=1) (nlR2:=0) (nxB:=[]) (nxR1:=t2_x1_3) (nxR2:=[]) (hhRoot 0 0 []) rfl t2_cfg (Level2N_nil raw 3 2) t2_l1_3 (Level2N_nil raw 3 0) rfl t2_len1_3 rfl rfl rfl rfl (by decide +kernel)
def t2_x2_4:=toC16 t2_d2_4
theorem t2_len2_4:4=t2_d2_4.length:=by decide +kernel
def t2_d1_5:=t2_st 67 [0x53c8b0002b9e40d1883cf8032d8ba23018627c0680c033a83406189d00b15818068902c1a0334816061000d3015818066d01840033e0340111001280680c9a,0x8d301580400074481615039e42000084e403110067c01878033e01a7f2e8120d002dd0a068004275248005738924002b9d4920680cca2c03406691601ab,0x1180d204804d269054fe5d05400213a8d0155a9e468001d0f20a8c41e7c001f053068020003a441a008c40094024020503a2420003dce41588000034505620,0x2f03456001d8010281c6a8902d22003d122002f04c061b9f00d399640d3995cf2069ccba068dc066c0346e5c03406073481a562680cb82e80c56079f0010,0x16482083917243041c80120820f059084a600be800074c07235281b4051a940da498186e7c3d8005e3e40055054e6743c82a372e1ea]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_5:L2 raw 5 1 t2_d1_5:=levelStep2N (b:=5) (r:=1) (nlB:=13) (nlR1:=0) (nlR2:=0) (nxB:=t2_x1_4) (nxR1:=[]) (nxR2:=[]) (hhRoot 35 126 [0xc98225db6042a088410ea3c0b08211042a9e0403b3e9a607f702150432981e103f208570211cfe7c1068209]) rfl t2_cfg t2_l1_4 (Level2N_nil raw 4 0) (Level2N_nil raw 4 0) t2_len1_4 rfl rfl rfl rfl rfl (by decide +kernel)
def t2_x1_5:=toC16 t2_d1_5
set_option maxHeartbeats 0 in
theorem t2_len1_5:67=t2_d1_5.length:=by decide +kernel
def t2_d2_5:=t2_st 22 [0xa800da06910007c03478003e0b07e06801122c0358a004c01ac5001f01a06800ea069b0ba058ac1a00448560610001300583440004c0560d001b40d10000f8,0x268024701220683f05400891a02b16002601a0a800ea0a9b0ba048540a6d02c5615002242b00880008802c2a20002602b0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_5:L2 raw 5 2 t2_d2_5:=levelStep2N (b:=5) (r:=2) (nlB:=4) (nlR1:=13) (nlR2:=0) (nxB:=t2_x2_4) (nxR1:=t2_x1_4) (nxR2:=[]) (hhRoot 20 126 [0x201c080701fd03fa981fd03fb80fc81e103f3b3e07573f9fcf81d5]) rfl t2_cfg t2_l2_4 t2_l1_4 (Level2N_nil raw 4 0) t2_len2_4 t2_len1_4 rfl rfl rfl rfl (by decide +kernel)
def t2_x2_5:=toC16 t2_d2_5
theorem t2_len2_5:22=t2_d2_5.length:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def t2_g1_6 {W:List (List Nat)} (hs:List Nat):=levelStep2N (b:=6) (r:=1) (Wpart:=W) (nlB:=67) (nlR1:=0) (nlR2:=0) (nxB:=t2_x1_5) (nxR1:=[]) (nxR2:=[]) hs rfl t2_cfg t2_l1_5 (Level2N_nil raw 5 0) (Level2N_nil raw 5 0) t2_len1_5 rfl rfl rfl rfl rfl
def t2_d1_6_0:=t2_st 128 [0x844003f16c3f918064f918625e86844003b01202019bc0100040ea00800107900400083e80202019b4010101cf20695cb306888ba03040ba0300cba0680c9b,0x3000ae790181a033680c0f019f4061883cf8035c4ba035c0ba05818067902c0c033e800572d81a032782a742cc2a222e82a072cc02220780138008c41e7c91,0x7d04c0c033e81a005b9d40d0015cf206800ae7d03466033681a032681a032e81a00019b40d1981cf2068cc0e7d03400073c81a00039f40d1897406002dcea0,0x66f0ac00073d85600119f40b00084e605a50b60580400074c84000019f8200001cf4033ecba02018066d018fe5d0980c033e80c00109d4090300cfa0c81806,0x5f0040a033680205039e4010281cfa008005c79004002e3e8a2032e816007b9cc0b15800068b02c560011a6420003f0f40588000034d016200008d30158000,0xcde048e45c7b0240a2e3d872352fae43f00472033680205081d4011c8b8f2008e45c7d0040a2e3c80205171f45108174090280cde048140e7b2500a5f0146a,0x84e60083c00074c802310780138002d8be23000066f11800073d88c31001f81a0005ce60d000067706800073983400119d41a18800ecb98fc051095c091c80,0x9f419008000e9904c020003a6415001d0f20a800e87d054065d05466073c82a33039f4150001cf20a8000e7d054625d0012a753985e003a9cc003a95c0f000,0xe000233a818190001d2600180b61e000067e0f000073d000212b802003f9f426008000e9900400213a812010001d3200a50007d00400353e802007e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_6_0:L2 raw 6 1 t2_d1_6_0:=t2_g1_6 (hhRoot 126 165 [0x14126e047a0924120d0239044bb0235044b81508231045bb0209c07440e8e04434032410ae0443810c8211041a0824102e020103fa07e40c881f9bfe3f99fc,0x219042a09c4136eb0422bdd1f809a51e8fcfa3f026947e7f013288130820d4c12ea60984102a7812ea60805304b20755304a221025901f209540fee01f3809,0x124e01f20a2407c8285d409a691e8f01f38609f4064ec304fa9e7f025504aa09e4138826d04f208770]) (by decide +kernel)
def t2_d1_6_1:=t2_st 109 [0x4015d1741b5d179751f81205041ec0102820f200814107d004042e3c88e027f9e84705020f423808107a00ae85b3f8205711000033f08800039e8380001ce6,0x68b41d3b1e4042880cda0214420750043a763c802602cc0224801f4f81dc3401111f24405020f422008107a008c05b024d25b0f014083d07802041e8013497,0x71a9ec930300cfa0300c6a7d0186e5c0186e033e00c03039e4060181cfa03158ba035d8ba030dcbc009dc00750046e5cae07f2b03cbd0100c6a6f00806503,0x7c2ec020003a64010001c6a99004000780a64b80017c5607800fc1c80c6a6f0e406503680610278202e2d8722e1a9ec05170d4f60280c6a6f01406503680a,0x14084c8b201010213200948146d00486083c8860f041e8100416c6b209780129008da00904b92c80410798986e003f20400109d400109c8e6591a8b6008dc0,0x1720401840ce020405c735dcc059be47b5f820b60204010731a4105b2f8020a3697a01051e40181828f800904147c00482023e17801051b40108020f22c804,0xa041cc41041790401020f45c8081073304205b258105b10c10c03d120002f80035281f4931b800fc1b800a07c3e800073d2f000039ec0d1997435281763728,0xb41094e41041684108020f482028107a1642008399720]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_6_1:L2 raw 6 1 t2_d1_6_1:=t2_g1_6 (hhRoot 73 184 [0x62827105320b24166829505d3b311e8f05cbb3e0b1417082b9054b80aa702a1c053a0a5700c881ad035a0a45b827503f20a44146828d47a3d1e093416680f9,0xbd417ee605f3999302c20b9417082d105db9f035a982d9c05eb80a88151c059a0ae4178e05a381]) (by decide +kernel)
def t2_d1_6:List (List Nat):=(t2_d1_6_0 ++ t2_d1_6_1)
theorem t2_l1_6:L2 raw 6 1 t2_d1_6:=Level2N_append (t2_l1_6_0) (t2_l1_6_1)
def t2_x1_6:=toC16 t2_d1_6
set_option maxHeartbeats 0 in
theorem t2_len1_6:237=t2_d1_6.length:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def t2_g2_6 {W:List (List Nat)} (hs:List Nat):=levelStep2N (b:=6) (r:=2) (Wpart:=W) (nlB:=22) (nlR1:=67) (nlR2:=0) (nxB:=t2_x2_5) (nxR1:=t2_x1_5) (nxR2:=[]) hs rfl t2_cfg t2_l2_5 t2_l1_5 (Level2N_nil raw 5 0) t2_len2_5 t2_len1_5 rfl rfl rfl rfl
def t2_d2_6_0:=t2_st 128 [0xb18002e8d0152cc3401001d601361760900808008d054045d05002003c81201029b60b00808f205854b32c034b306b18ba06808ba06800ba1b0349b05834b3,0x29f40d029740b15818009902c1a003c81606100013015818007d02c1a003e80c20001f015259740d259740663974062586cf8c7000ba4de34006d26c020036,0x1f41906800fa09834007d2481a003a8b00d001e45806800fa2c018007963c0c003c80cc82e81a0f001f44603000fa0d0180075018d85d0d81a0036812060,0xb0a800fa04880007a04c40003d0340b001cc20029799200175910017590001740622000f81c0180075030320600254061e000f813034007d0241a00368120d,0x8d0540a5d14c02003c8162b00801120585400790ac40003d22e20001e80b0088000980681620002480b00814f2058800a7a0e000570e016003985601001b40,0xa0f001f41a04800e60d0a4007306802003a8026c001f44402978380295c3c029780900814da0d014ae298040a7914e30053d230052f01251029f409008000a,0x7001001d45400800da13054007d0242a003e83215001f4130a800fa3405400791a02a003e9382f001cc9c0015c01649743b00800da1486c007a0bc38003d02,0x8f20a26802024493447011e8cb23808f40a0048e024c02801029e41423814f40a02402024481247011e81323808f423814bc048f0007a04c88003d002ca2e8,0x320126c123c011e81322008f42a004046d064120101224014f1743b00808da1486c047a0053a5d0bc38023d10001011b4090083c0489024020202a34530080,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_6_0:L2 raw 6 2 t2_d2_6_0:=t2_g2_6 (hhRoot 124 126 [0x876a47e47821ddb0219044a08570059d58108e1ff041b8104ec0837604139f47a3f3e0814100e03aa08140fee03a208040fee03f380ea81f9cf81d1cfed59f,0x9f4120e1e02bba3047b811cec08f7014904725dd1f91e8f046a08d411682594c118823104520957022dd8100822d01f298229c98225044b1ec0887021dc08,0x2138084e478249049209240848109021b1ec08d63048a]) (by decide +kernel)
def t2_d2_6_1:=t2_st 15 [0x61d3d2361d2f0da5a0e9e51a029783c0e9786d00874f200b30ba2a0053c6d024022d36876014e9b43b14804d31d804486d0a402243c8521b121e82f0e0b4f4,0x1b63]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_6_1:L2 raw 6 2 t2_d2_6_1:=t2_g2_6 (hhRoot 0 0 []) (by decide +kernel)
def t2_d2_6:List (List Nat):=(t2_d2_6_0 ++ t2_d2_6_1)
theorem t2_l2_6:L2 raw 6 2 t2_d2_6:=Level2N_append (t2_l2_6_0) (t2_l2_6_1)
def t2_x2_6:=toC16 t2_d2_6
set_option maxHeartbeats 0 in
theorem t2_len2_6:143=t2_d2_6.length:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def t2_g1_7 {W:List (List Nat)} (hs:List Nat):=levelStep2N (b:=7) (r:=1) (Wpart:=W) (nlB:=237) (nlR1:=0) (nlR2:=0) (nxB:=t2_x1_6) (nxR1:=[]) (nxR2:=[]) hs rfl t2_cfg t2_l1_6 (Level2N_nil raw 6 0) (Level2N_nil raw 6 0) t2_len1_6 rfl rfl rfl rfl rfl
def t2_d1_7_0:=t2_st 128 [0x7800fc0780cbf1883cbd00040ae00040be00020b600020be0100c9e0100cbe0101cb60101cbe1b01cb71b08cbb0580cb703088ba0300cbb13840be0f040be,0x80c312f818072dc080327c08072dc00212bc12032fc26032fc0222001f40101976011981cf3008cc0e7d8040e598040e5d80400073cc0200039f6011897622,0xb02c00033f81600039ec0b0008cfa005e4be0001cb60001cbe030cc067d018065d01800033e80c33039e4061981cfa030000e7901800073e80c312e80c032f,0x7c394b974054b974050193c050197c050396c050397c0511974000197c001716c001717c0b00094f605800807b02c00fc3d81600019ec0b0008cf2058002e7,0x119f43107800fc1b0000e7b0d800073f86c00119f4051297c052017c050b97c390193c390197c390817c050815c050817c391716c391717c051716c05171,0xa0080066074c802001981d3a008000e7900400073e80231001f400bd17c1b0001cf60d800467d07000073d83800119f40f0005cf607800067f03c00073d81e,0x33f81200039ec940017c001a97c090008cfa0c8002e7b06400033f800fd2f83200039ec190008cfa09800067f04c00073d82600119f400bd97c010000cf,0x81800119f4040000cde020000e7b01000233e84c000b9ec003f97c260000cfe130000e7b09800233e8006a109dc001095c001097c0900084ee001a8e47b024,0xc00100ee003ecbe060000e7b03000073f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_7_0:L2 raw 7 1 t2_d1_7_0:=t2_g1_7 (hhRoot 379 283 [0xd0252981294d9d011a8239b04620887f8229c08d702250432001807f7010a8008440db010e820daf80824618028014402884f01008f8f8accff9f007169992,0x4cb5b47b3028900954128c780a177ffe04a40281c09f4601d104f2074413ae1f03660261049207163d1e1800e08774608e4120820da6c34c104e1a69e1823,0xed05ea0ba40255019380bc4172800324064c60b8416482514c16e82cd058a074416cc6988f0c0c3052a1254248e02bd056a0ab415482a505220a3413481c5c,0xe6097b80ce40c064b80cd4603034d06620d141968c0d24194831501cc39b981b6032106220bf418ab9e030d1818e8309062a1cdcc01f98f0182800c0406482,0xf41dce1e1838506120b341ce83c5a09031c60e041ccd1c036d9e0de41b48265c0e141ba836500d841c0eb06e20d74130e18c38dcc2608036c06a20cf41a2b9,0xf24e0c6416883c5062b183f18c1f282a90783fce01f683bd07c3182a507734018883ad078b1e075205570c1d2e1e1830d0743b03bd02ab87816683d5079a0e,0x8c02882c13c79860fb41f6e1c6015e811c60f6415c88c1fe82b5d860f541fc88c4613a406e83d107120d5416a82b1021b8e0436b606420ab41fa83cd063a0]) (by decide +kernel)
def t2_d1_7_1:=t2_st 128 [0x840be3590cbe61040be06020b702040af02020b700888047d004205d80414083cc02082cc02082ec0202041e601219762207808fc2183cbd21020b70a040b7,0x6010b8be0a0084a7b05004403d828027f9ec1405040f60a008207b028105b05004173d814082f8280a041ec1401020f661840be015f0be01020b601020be35,0x20f65d0fc1c05020f60e008107b03c04173d81e0a041ec0f01020f62183c147e10c1e023f014102f8840a041ec4201020f602820b602820be01040be010b8b,0x1f40101040fa83004147d00414083c8020a041f40101028109900404083c80202041f40121828fa0090c047d00414c43e815052f805052f8360a041ec1b010,0x905020f604808107b06404173d814692f8d23f008d25f06414083d83202041ec1305020f609808107b029305f009305f02a105f00a105f41c020a3e8020a08,0x42537814bf2f804bf2f8180a041ec0c01020f602028207701004103b8080a041ec0401020f6130082e7b02a125f00a125f09814083d84c02041ec021097c0,0xfc3f8a4445a86002223e448252f848402f8490c2f849002f8490d2fa183f806165ddf47f07884b7008881e7c806145d9182e5b918445e8682e5b868445e830,0x1807704980b7108fe011097695c096e953a96e2f3a96e2f1116a95c016e751fc3e01111f22d1297c2d2017c2d8797c2dbf97c2d8817d0f1fc030e2ee]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_7_1:L2 raw 7 1 t2_d1_7_1:=t2_g1_7 (hhRoot 200 317 [0x2168429027398278509005eb0a0b8141420e80352108420c8c082a005a84110a0b830058de15c2068409c002c40401d802c401ab8219c02c410ae0422cec0c,0x506ab403d4e03d4210d70a72021e843120539200873821a815eb9cfb60a3b819cec0537050d01eb805880f5a029a02d420e80f5c03d420cd6af827ed7024a0,0xa025b404844848096dcb32c096d009d1208aa2540e27f844d0472ce972b0463fec1b6c8226d8221ae1504f87c01638058853d38c2bd7383801621124058844,0x8b211041f4e07bb40f470395fe0e47f812d9665838d]) (by decide +kernel)
def t2_d1_7_2:=t2_st 120 [0x8be06074ec7b030ec5b816225f01072033780805019bc041c840ee020142077010722e3d80805171ec041ca5cfa020152e7d0105c5be087f02084af35180b7,0x8ee002f88a002d88a002f806352fc06502ec6e3e8dc065e80c0e5b80c0e5faec0e5b80c465d81c465981c465d9587f0e894be0e900be0e9d8b60e9d8be0ec4,0xe0dc00033f00003039ec000181cfe5d8000e7b0000e353d80007809ec000188cfa0001c46790000e233e80c332e8ac002fa26002da26002f8a4002f8ee002b,0xc808be08310be290089e29008be3b808be22808b622808be208fa410817a100416e590416e961fddc002fb06002f92600019fc00018d4fe0000ca07d0dc005,0xd804084c1ec0204300f68a8289e8a828bec2028be60828b660828be8a040be290289e29028be4b028be4c828b64c828be21820b621820be4b008be4c808b64,0x420517c41011784101040fc5e0289e5e028bec2828be08020b605040107b16414083d814084c1ec0a04300f608020be2c828be01040107b050145b16404083,0x5b8108a5bc08425d884e45bad0d45b804a45d804ee5d80444453cc30522f70e022fb0c022f97c0a2797c0a2f97a0a2d97a0a2fa060a2f0820a2f0820a081f8,0x6248a5be208a5b8308a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_7_2:L2 raw 7 1 t2_d1_7_2:=t2_g1_7 (hhRoot 281 339 [0x18071f0903762071f8c008e21564236a782aa819108fb296601e9c0323861e2787606500c302529d023ac8006508ba0046900d202a8808cb82a6808c380355,0x212842b884ad4f0569075a13c4270e666049d090b9812676012570f0248e1e184ddc026c84a907eb8135703651807e63030c0129c3c07e6a8508c266e0091b,0x5a904028ae006e73260e9d70163616040d997767b0a2387c0afb5ec050dbd998284e0ae332ec413f4e7ae027ccb3300decb0604f5b12149ea094a9856d096,0x13a7f85a52593504fda0903787014d4298d80a5b60294e605a10b1b9981674292e6660501cc3d85210a7a1477660b2a14e7028ce0a7380dce0579d8810c830,0xcec5866004ed6e]) (by decide +kernel)
def t2_d1_7:List (List Nat):=(t2_d1_7_0 ++ (t2_d1_7_1 ++ t2_d1_7_2))
theorem t2_l1_7:L2 raw 7 1 t2_d1_7:=Level2N_append (t2_l1_7_0) (Level2N_append (t2_l1_7_1) (t2_l1_7_2))
def t2_x1_7:=toC16 t2_d1_7
set_option maxHeartbeats 0 in
theorem t2_len1_7:376=t2_d1_7.length:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def t2_g2_7 {W:List (List Nat)} (hs:List Nat):=levelStep2N (b:=7) (r:=2) (Wpart:=W) (nlB:=143) (nlR1:=237) (nlR2:=0) (nxB:=t2_x2_6) (nxR1:=t2_x1_6) (nxR2:=[]) hs rfl t2_cfg t2_l2_6 t2_l1_6 (Level2N_nil raw 6 0) t2_len2_6 t2_len1_6 rfl rfl rfl rfl
def t2_d2_7_0:=t2_st 128 [0x2ed8e3f92c365e92c385e80404273e80200139f5951fc5e1e2d43e010f1f2290f16a1800878f9008083c7d004001e3eb283fc70005f64c7f66804bb66808be,0x2f812052fc02052ec180b2dc080b2dc16012cc16022d816002d81601001e6360596e0c0317604031760d1ec0c022e80c002e81a002ec6c062ec16062cc024b,0x2db2c002e870002be3a3f82402003ec2601001f6151ec2a002ed903f8041e003ec8c002fc34002bcd83f82404003f80202001f4140016c051f86c0427c6c00,0xf205818007d034005f47c005f0180a5f02c0c003d8024b001f4c70017d980017c4b0d800fc25870007e018965d018965f004011e3e9360027936002fb2e00,0xfa04818007d0640c003e82606001f40d001740606800fa03668007d01a3e003e80c1b001f4060e000fa0303c007d01b32003e86c06001f406029740b0300,0x1ec3605800f605814b615800be05824007b02c26003d81601001f420001780b07800f605814be00802407d670005f66c005d0300c003e80806001f426030,0x100014fa1b014be29800b628800ba0602c007b01016003d8162b001ec0b8b800f62d82c007b02c02003c8740b001ec0b0d800f605870007b02c40003d01620,0x4c052f812052f832052f826052f8b6052f802052e874052f836052f838052f81e052f8a6052d8a6052f8a2052e8a2052f81200029fc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_7_0:L2 raw 7 2 t2_d2_7_0:=t2_g2_7 (hhRoot 614 126 [0x2aa86603f22aa801540655567c0fc8071cfd0b97d4067db81d900764370ddb8180274269a749c8098e65dc80988131ccbb901310242052404ede230004e8,0xf8032b9e2010770e69dc46085700e500e29d2930136e9a69821101929e20841dc00c920100134d34f0d34f260bd0a1fe8102ea0403407f6ab0201ad55407f4,0xac08b40ac821d02b25e38cbe02b205640ac8159c0836801148141c05270225de781148225c7032a0887cffe15e0110821dc086410a8211043208341048211a,0x6092439b9d47180c901938122817982410103b0122d5471970482020700f280fe38c0a482358c11e8239160011823511c62c0001188b00561c40110d50215a,0x38e300727547540904601022b6c09941308c0794172f80fc8d801f9000fe800025d009640cdb0255000ec80074400c90192066c094701d101731824d255554,0x702a1c0aa7f829d054bb605420a76b0299d814a82910503b028d051209c4134d50285050209f413c826104aae6e719704d209d4124d5502712e09b70269737,0xb6412c82d5c0b6416882d5d1e182cd4f6d1c71f9c60b24166d82c5246094764f0f0e3d18c2c01580ad4b82c1057b4302adc0ae402b50563815482a5055a09b,0x2017c82e506120c0417a82dd05a20178826505fa307701920be4178a7860b34064edb02ed2605d20bb440b14172825d05a2032764ee005ce00b84170805ba0,0x64a0c853b8063a0c64134805fa06000730e60639b98315db031504db8188830d06120bc5cf0219060a0c04186c607f5cf10083b803fa0bf455002a8550c019,0x1cc19ce066a0cb70321d818ce062a0c64198e065a1ddcf0311db606520c95cdcc134e0]) (by decide +kernel)
def t2_d2_7_1:=t2_st 128 [0x8120f001ec1307800f60083c007d118005f0680057068005f1b0005f27c005f338005f030005f0d8080037b3c002f86d9d001f43600800fa06014be02014be,0xa648fc010d800fa3c000be64000be1d800be14800b614800be0c860007706002003e8301b001f8010e000fa0f870007e33c005f200005f280005f04402003e,0x44005f4847e06004007d01002003e84c01001f40900800fa0c804007d04c02003e82a002e902002f8183a001dcd00017c4f0017c2f0016c2f0017c1f00800f,0x77030080037904002f888002f1943f0e000570e0005f0e012003ba3a002f8a8002f81819001dc1904800f61e000bc1304c007b288005f1b8005f284005f3,0x46dc907f918fe420215e4200976420117c0c0a16e040a16e1400966140116c1400808f321050b700970bb910fe5c0d97a5c0e17a610017c0c2d000fa06010,0x130cfad1808be7f008bed1008be35814be0a1ac047b004b8023ea44022fb42022f8b81b011f85c0e008fc35970be00809847d680045f67c045b4947f04804,0x4790e828023d8281b011ec140e008f60a11c047a0508e023d88414011ec140296ccb0117c1404808f60a04c047b05002023e88e022f0280f011ec140297c01,0xce0117c4202008eed2008be21004047d02404053f80202029f4420297c530116c51011740c0a008f602050047b05134023d828cb011ec5b0a008f60a0040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_7_1:L2 raw 7 2 t2_d2_7_1:=t2_g2_7 (hhRoot 367 214 [0xe6679f983598c1aa83518c606931c60d07034dc052419ec71c786c09f7798349068a0d070195f3f3c0ca6f02d1c09e779c71f9833d3f988c13ac7188174b9e,0xac97d81b68369069b8188815902b205676d818282dd8e38f024d8ea3118d81b2c602141a8e5e664799981b0c60d741aeb7700a141ac8068b18355030397991,0x4028e056b808683910722043638e3f3c0cc6f12305620e3631a9cc5000539c781c4e06fb81c2832d062bb606f20e063d81baea06e20df41bc837506e207f40,0x4057800ca9809b74d34c05a82194c05a9042002602c4002420174801ba0e3638e3c0ce6f123057a0e24080001c28335bc0b9702b907ba705d20174838100ba,0xec41d6e20840e94206840900ea41d2b7700e841ce881ccc183a1ae0e741ccd7af5ebdd8395d880e5530162000cdaf895857ae1fd715ebdd800080221aa042b,0x1e0e043a0f0419cec0ea4106e077b5c10083bd20841dc0201aaa064a0015543005a807720ed440ec403b9016a02d405a83ad4d3075202c40588076a0]) (by decide +kernel)
def t2_d2_7_2:=t2_st 128 [0x4045f06002023e8301b011f89d1f8021c011f41f0e008fc92008be40008be50008be08804047d0241e023d8260f011ec0107808fa0d008be91808be4f808be,0xe68808be02004047d02402023681201011f41900808fa09804047d204045f340045f3187e27808be17808b617808be0086c047d1e0045f0ec045f0a4045b0a,0xed38fe044f93fa61ff4a3f984045f030080237904022f888022f01809011bc380117c540117c1904808f61e008bc4f0fc2609808f637008be92808be50808b,0xe1c169f84f1fd9e0427f563fa00025da80025d83c3a5f6a87f048041e7984c020f3cf523f918265bc647f0d010af0d024b70d0a4b70d04cb70d004bb0d6a0b,0xd0e8485f6b8485f6b4485f6b0485f0ec485f0a4485b0a4485f06002243e8301b121f801121761c0e97c790e17a2f0e16a1f17870f50fa8c387c87c021c3e43,0xdc32292df5e3f8ec024d8ec025d860760136c3029009e6290d96a181486cf50c004367c830485f010485f098485f024485f064485f04c485f16c485f004485,0x696c2f1697ca31697401169761b0e97c790d97a040086cdb1d8fe780215e780097678d917c3b4e97c0c1d93fb11fc18292dc08292df60292dc76292dc4c292,0x131697c01169743a1697db51697db41697db31697c4f1697c2f1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_7_2:L2 raw 7 2 t2_d2_7_2:=t2_g2_7 (hhRoot 266 241 [0x832d078203d407a83a1aaa83dab8431d55e9cea83b8a15ef83cdbb3ef801ec8ae0f5409cdd977cd5c21683d1c10a70f7181e4e078b5ebeaf5c212806522bd7,0x47efe8000f507d35ebd7bb06721124222900208066a0f94044107c20fb421ee00b35ebd7bb066210e421a901ee8840018570e60f8407a80f500835404541e2,0xff41fc8081c8e59b6026b603b6c1e68351b01da0fd407680edc003c995e1983c5662c1f8806521146c1a4de0345bccd98111068208a40a2844d00db9e7e7,0xcef0202de33bcbc154026404c8099013381ac813d07b20f442028401c0ff4082d83d506ab760fe4082809d0004ef98f3003b809d07a3184557e02740b88401,0x18090812102435c1ae802ca2f808507eb5f2580486be580990132004c811108120266578677978]) (by decide +kernel)
def t2_d2_7_3:=t2_st 91 [0x4f8e83a5f030740433c18d22f808d22f89ec92f8082f2dd382f2dc9e2f2dd383fedc7f0c8bcb727a8cbb27804bb0f824026ded87f020b4be048b4be0c8b4be,0x874ba00874bb06010026d9e4025d81002053e904012ec02d32e80809009b63800976540093654009761904804f300a90ba1304c02799b8025da058c5f03102,0x264e5f1513c5f0e07f061509f0c984b70c874be060f0bd020f0bd048f0b506290be02290be09874be09910b5510109f09ee0be50c84be02498be30804bb00,0x5a85e83008053b81804029bcd50297c6e0297d280297cd40297c0429814f6021440a7d010a65b810a25da09945f010885e811a65f0243a5f0e008578e24e5f,0xdbc0e97c610e97c5a0e974d60e97c0c36874f62d074bb061b4b706010b46d830081d378081d2f8091a2f409bb2f9aa6e2dc09ba2f9983f013725b811985f1e,0x612d1765a6b1766d0e96c6d0e97]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_7_3:L2 raw 7 2 t2_d2_7_3:=t2_g2_7 (hhRoot 155 259 [0x81c4a6dd34eb83894d34c19682154c0888385aa4d3c0e041f283dd08b204141f0b74d307bb1a6980eda73118179780d96f257806c32bc5e6035d081b403218,0xbc0d542328461a142c19c8066a0ba4208805d29d841d16cf58331020360416ec7ec1f68391bbb4c0b01da3e0fa41c6d800ca0194032d78c22ee00e29809967,0x419c00c01940328065af18469084b8034a69816108458082a05e0]) (by decide +kernel)
def t2_d2_7:List (List Nat):=((t2_d2_7_0 ++ t2_d2_7_1) ++ (t2_d2_7_2 ++ t2_d2_7_3))
theorem t2_l2_7:L2 raw 7 2 t2_d2_7:=Level2N_append (Level2N_append (t2_l2_7_0) (t2_l2_7_1)) (Level2N_append (t2_l2_7_2) (t2_l2_7_3))
def t2_x2_7:=toC16 t2_d2_7
set_option maxHeartbeats 0 in
theorem t2_len2_7:475=t2_d2_7.length:=by decide +kernel
def t2_d1_8:=t2_st 94 [0x33039fc000396c000397c001988cfa0008cba18800be11000be1980cbf018fe000197e330396e330397e071dc0e3f8000e5b8000e5f8cc465d800465d8c47f,0xbe05310be11008be05040bf080fe020817e0a0416e0a0417e081dc103f808105b808105f90c7f00094be00100be0005cbe000cc067f000065f00066073d800,0x3f8084a5f008805f0082e5f41c145f028205f00814103f804102fa0c0a2f814082d814082f8040a041ec0205020fe01020b601020be8a028be21828be21808,0x7f04884bf351c8b70c85cb700888bb0fc40bf0f894bf0f900bf0f85cbf0f888bd870fe181297e188697e182017e180b97e181117b0b1fc1e172dc440f2f614,0x58ff8a1fd123f9487f3b8fe451dc8a3f8888a5b832245f8304a5f830805f8302e5f830445f8104a5f810805f812225f8102e5f810445f8982e5b9a8425f884,0xc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_8:L2 raw 8 1 t2_d1_8:=levelStep2N (b:=8) (r:=1) (nlB:=376) (nlR1:=0) (nlR2:=0) (nxB:=t2_x1_7) (nxR1:=[]) (nxR2:=[]) (hhRoot 1222 401 [0xecf490245039200e481c918010680393fc0cb03920809040e4825ff006a1b0180b9703ba00ee81dd180104803da98180b971408f75e3ee54a4a520462001f1,0xd2c00668040a01440fe97c04aa001c91aff864dc302c0251c0324827504dbfc126e1ffc3cbcbff760854582a517feef592ff877b2592c124ffbbb04220a86e,0x3c8d8178c6603350014082790012eedaf60ff3011c800806800032e86590ca25f0138805104ca01441308259019b808d410e821900b6406680cd38051bd4a6,0x32d05c20ac40285073a79f800c07740ee81b0185f02e0f841ea83c107320e141bce0351c069380ce419482dd00af41568c05cbc65e32f1e465cb835dc19f43,0x4828dd6034a83e907b204a41b2e18129c3c06ab80d3700e6833105ca0144812918360712072409481c9cc0ac41f283c5074a0e241be8361c303920727019e8,0x3a006686b10d5a1a74be03dd07920ea41c8838106e2033701a082ed05d2016082b5053209f414a9f039dc5e3db3036d00a440948180e481c90034ce181801b,0x6c46007f23f8cb03620806c412c202dcb63ee549481fe8000e0ca45cbd550325059b555981f897a06420b26aab0e0f441ca97a9f3c1a2831d05735553f3005,0x80362305d8dfc0588b000d88036201c04290843fc20880b1fe02c72f2ffdd843d1608945ffbb25ebfe1dec964b081bfeeec21c8221bb3dd2410240d881b100,0xc46d857cc092200086200098286877b061f10f10e9f841ddaf6c1fe60401028001b670e0212841908f208b4114803f202e73e7ba696001fae04150363600d8,0x2518029681b1d809281b1cc112429685210a12140426681b103638126423e84490709f33f36aad3f6a0f7f9558500993b0186c1fd7cc092a360004c50dea1b,0x9036206c7024ede01c2487c13f6a7e2184d5091200928c006c40d881800b1198044d089a2c102a88541024a134405881250163812c70252e01b5090a120401,0x35085a709f35f66d80c13867d7182015542a2812509ba02c409280b1c096b812a700da81b1036236002c43868c0a6206c76024a06c7305310a4a143428284d,0x743ea7cf09420c7422ad54fcdb018609db55c6180054d09d202e43b487550eca1c9437cdf39027ed57d990c0461017203a6e60a92139418683090117422284,0xd2f3816cffdd85710ad37409420d16eeee974bbb0af22bbb0ada15942008239bb38575bbc7ddd0e05d85610f0faaa064a11b6aab0e1f40c84234d5660a7a14,0x5b5ff4023a1717fd02e0d5d0052dc82eacae41724f23ca4796601650b5b7774cbce05ff012a1676bf858dfe1666c0ee416965616871e47961e5805c42c2ddd,0xd85e50afa14a41dc83b504d20406ab48f60ec7fdfbe0eb75d92f5ddb74c546ecdbd851d6e0e55b8840347666cf502e485a10af2034420e825d01a35fc08e8,0x95ca5605dc80088631a00110c821586818f41f8b7a01d80d1bd209fa064b40c868312b7a063b77a41bd1bd1bb36f6dc29e83d11081ded87bd27f0bf203a408,0x6cf670dea1bc6c340d87b1bba59ece1bb433e8679bb0f921f17fb367ff1faf5ffb95cae572bb0dd22c33a8bff772b158ad98aeee92b386e50ce3761eb6572b,0x8ed07f1f721f1f7f9877e02547e98fb90f8fbfcc3bf67774a49fe61c3daddd241ea]) rfl t2_cfg t2_l1_7 (Level2N_nil raw 7 0) (Level2N_nil raw 7 0) t2_len1_7 rfl rfl rfl rfl rfl (by decide +kernel)
def t2_x1_8:=toC16 t2_d1_8
set_option maxHeartbeats 0 in
theorem t2_len1_8:94=t2_d1_8.length:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def t2_g2_8 {W:List (List Nat)} (hs:List Nat):=levelStep2N (b:=8) (r:=2) (Wpart:=W) (nlB:=475) (nlR1:=376) (nlR2:=0) (nxB:=t2_x2_7) (nxR1:=t2_x1_7) (nxR2:=[]) hs rfl t2_cfg t2_l2_7 t2_l1_7 (Level2N_nil raw 7 0) t2_len2_7 t2_len1_7 rfl rfl rfl rfl
def t2_d2_8_0:=t2_st 128 [0xa3f82c7705800b7030f606001764b1fc18272fc08272fc02272ec04272f800272f8181e2fc081e2fc021e2ec3e1e2f4301e2f4041e2f8001e2fa383fb347f,0x7c0b0016c0b0017c009017c0600174060017c4b0017c008f17c0c0017e040017e090017e130017e01001761b0017e1c0017e0f0017e020017c361fc6c002fc,0xbe02000be13000be04800be0c800be09800be2d800be00800ba1d000be0f800be0d800be0c000be0e000be08800be07800be18000be1b000be028fc00029,0x116c140117c026197c6b0117c5c0117c026117c0c0117e040117e090117e130117e01011761b0117e1c0117e0f0117e421fc84022fc283b850045b9707f060,0x117c040117c260117c090117c190117c130117c5b0117c01011743a0117c1f0117c1b0117c180117c1c0117c110117c0f0117c300117c420117c020297c140,0x81c2fc021c2ec3e1c2f59e3f830225f810225fa007f500fe11009760c0797e040797e090796e130796e0107976461fc343f830605f810605fa7c7f670fe0c0,0x523b860525b8a47f0c0a4bf0c860bf0c04cbf2d860bf0c004bb1d060bf0c06cbd120fc181217c241fc181c2fc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_8_0:L2 raw 8 2 t2_d2_8_0:=t2_g2_8 (hhRoot 3120 126 [0x484800a5033e082bbf7e24000a5006ccf30700090040200c0208dfbf00600bfaf8adfbfa5fa5fbcf79ce02940528014a35fc2bcfdfd2f3df9f39c0c0c018,0xcf1800c0800d5c17efbf835f4045406a8219042201b406a820d04130757c03681f900dacc038d006ad0068e6cbcc73e665f7cb365ec39f32fbe5b310ce7cf8,0xac085749a608a4112d2749a6980714d300e35554a27466cc038e39c0fc8004060884100a5102101cf3e7cf9e3000029408607020061080442080c40e79f3e7,0x7fedffd562ef583f83f9fcfbd61ef5b3bd02010ef5aa81f7a155542801fdc2aa801c9fe3371fe85280c1434a58f79e52ba51fd3694b3300b89c0e425209810,0x85252bc6c22088ddbe4dbb74db89be0b04220b3042160216021104210808422621080442088221000c9019240300205c04200724813007b53008f5b80305b3,0x15d552fd2fcafc39c0c0528014a31739c0001a00340668041a09741048241d806c80d90036406c801b2036439b980d90300019a000b900038d82085d05282a,0xa08e7cc1c0235b163ff8231bc6bf639ce0116822900600044a088462011c740600087410c8014a01ce010a8211009a4805701f5c024da0060000c0c000113e,0xec1820904b37c13cd5025504a209341248245048209b5304c298071a17a50be2fa808f411c806db0716201223e08c46bec1c5880508f822d91efdb58185030,0x73804da09c53e0954134e05720a56ce73804ca09f6c977ac01eff056b673804c36439ec02aff4f27a87b97054b07060a46a0e0ea0eaa0ea0e8112c71978c12,0xa3aa8e8b97aa2e5e8bd004f20b676663e1e3cd1c6fe3d801ef9b60c1b33cc580060d80c4023d41f82e738001a0034066827504ea004412c80d939c0271050a,0xb6daab6aad55b366cd958029d05320a57603de80291051a01448285d85172e5c172e5c0281180b7705563d1ea7eaa2f545ea8be3ff3ca2e09f755501290253,0x9415880c900af4064830905ea0602621c989b4f9f182b9200c9cc4f3cc0ad70815082b103a201568305c2c01d100602a9c0108002a505422789f3c6a13c60d,0x4037506b2039805bae6018682f9006000b640045a08a4005aa0b446201182f18d400c0362626059bb00c90593806482c5200c9cd9b36cc01920b076008400a,0xb0325d9cc190e73063a0365cf366cd98e60c6418a805da0ba41888061a0c2403050602017e82f9d839805eae60178b9ec00cc1b005da0ba4600364005ca0b8,0x9f9cfa9e0d041e6d833d06ba0ce418c8335f3183f7f9fbfcfe781a52f1bf7efdfe3fcccc7e32b1f135517d1ecf3c05b20ec4000d06620cb41bc83290623b6d,0xd541c4835106420b94619b366da9fc780c0af7cd80c0e79ef3279c74fc1e8d834d070a0d2418e82e10719b369f3e32665e60ccccdb0345030be7e64cde7b7,0x106ca0d5632e5e3c5e306ba0bc416ad6d3f517aa2f545dff983d906b3404a41c6972f59b366a7e5f23c02170222e66c0bdf30085c089be7bcc9e71d3f07ab6,0xd45e9ff98375ad401f0d0129072a5eb6db68cb978cb972e5e38cb972e5e308ea11b42288449086a10a632f1837107fa0f741dac1c1c1836d06d20d941b0839,0xda0e841cee00e6419e936c0434812667cf8c1ca93313cc22a839107d20e3440e2480e1419ce021a4d824ad54f085b9e60e041f2d837d06d273806f20cd6b4f,0xa409833e79724612841e893313cc1e6931003c907e22078a407820d0406e90264901de83b9076a0ec76c12e41d6849daaa9e10c63cf307520fb41dcd83a506,0x9ea13c498266d517d184a907e212273cc1f683f9001a0fa41f283a507c20d276204b9094b551e7983dd08120fd406c9ce0a241fa807b20e841ea83452601b,0xb04220b304216021028d02110421080842c411082208840420016a02d4806010840fd70006c48134db818218f79e52d295d28fe9b4a5998059647014b21290,0x6dfb071620a0b23df60e2c414046bec0c281850802860e2c40ff6f1af00227c2bd55495f8e7030300600069ce000b900fe4288ec22088ddbe4dbb74db89be0,0xc027db21ce7bb39c592f5ea0f0fa8383a83a83830523070608a6bd70fae10760c106d5504190a5a09e420a8411081a102428ea61454038d281f4080a143403,0xef402188551c7c3e66af9abd77f5f600bbe6cc0306cc43bb085a3dc60c3100af4fc001e738001a02e4214852501b2738084a14c4e701084290853db052a739,0x3e7d708aa4016b988879842c114421c8089a1124835d844500100c0420088380087a10e44f9f53c6000f47aad53f507d63f43aaa086b80928125d55eabd570,0x7118805701f5c6a0060036262608dbb00b508d3805a8465200b5cd9b36cc016a420210046108bbb008b21134043d089202d400b5016a15a40198087262626d,0x1eefc3be3fcc7e2f9f136aaaf8860034006848d08f202ec8091212142d0ec006c800c341848c0048108fa02ce858101cdcc2b68180021d0432004790023a84,0x7a212a425285ad430aaa021e19b369f3eb932ef06660cccdb04a1030a86864cbe8790e7d4fbb079a127424c8585092a12450c043c1fbfcfdfe7f3c0d087d7,0x366cd4fc3f2bdfbf81875bbe6bf818a50f21910ebd3fbb07aa12d425885b1430ab201ce3366cda9fd7c04e7330604adcccd80bbe6c04e710efa1910ebd3fbb,0x941ee85dd09c2137426c84d509a213342dc858d0afb5c3ebd70fae132426284c10aca1536b4fd41f541f541efd0eaa825e84b9ad401ec8125024a16d43c3eb,0x164404fd09f3856bf3f507d3f4309ea13c6a81f08125024a16f6febfb6d5c3c3c3c3ebd70f0f0f0faf7c320862d0c421834300d70fae1de0c27684e909ca17,0x60fb42f085250a421654e0e73826c016402c86619f3eb851d266221884028c851520511262007d2143428493005900b37f065daa9e181710eec1f285050a02,0xf50739c14483f5015142a085c92601ea40d033e78792bdf0a7a4cc4430a7214d44207e214c42969300f52068d20529c19f6f86690cca0106aaa78609af8877,0x560286aafa4a94bc2f8841139cefef86a5260d33541f7eb8561bf7f10c2ae8559001a00341fc85550aa21736fe2067d0cdb555f10c06c80d90a9a15242f683,0x15a40ca977bc2fe9ce0780421083a0a740ca81950acb7bf7fa981ad5fbf0d5b99fbf7e067706adb15d50091be8024692a52f7e17d420a9ce77e0676fe7efec,0x6da33a060108520a940a081410af201b42bad0071bf858fbf77ef5552fd3fffbe15c40c6977bce7014b7c5f084a0a840c481890adb7dfdb0b1faf5eaaa7ffe,0xcefbf7ebbc368ebc1e6857db0dcb77feee5772bf61b36578fbb0c1210c47bd86e1bff77720db21b16f1f761814216ddddedfd9b300da01b59b3be01b436080,0xdf79ce0296f8bbbe110656cf257920b03aeefb0deb775494a57dd8615087a739eefdddf61bc6ea9295f76184421c9cf69e4f3366ce8cd9b366183421ad5276,0x470142020760dfa1c06f07a23e02840508709027204e403680a1be01b59806da00a1a06210892161680368081daf6bf061d088b78011d8577554bf41f1fbf7,0x3a16570625005c40ce02c8e0027404ee1290969696c163640277008196664b3017102e200b88171005c40b8802e205c40b889480589014a0f79ec574a3fa4a,0x5404a8769027204e4316d507490e521c8422881350b420845fd3fd52fc0e8a02176bd786290e4a11372fdb6d82ceec02742cce013a0606072f3979cbce5201,0x81965c8398cb3259ac3c4ddfbbed9dffbbaa5dcae57863108b377673dddc8396cafd7e075508ab61d45feff7e074dbfb64d9e66025404a8095a0095012a02,0x1b6b0d937fffb367fffe3effdc83b8dc80badcae52bbb0c6b976117707bdffb0b4b290215b960eebfe4cc3b68]) (by decide +kernel)
def t2_d2_8_1:=t2_st 83 [0x125f87c325f87c265f87d465d87c025d87c745f8b47e0f8b4be168fe0c0d97e040d97e010d976781ff7a3f8ec7f0c0ecbf06060bf0c010bf13060bf0c024bf,0xfb447f930fc0c0097604009762600976090097619009761300976811fc183a2fc74042fda03fb487e278fe1f2797e1f0217e2f1dc3e2f2dc5e3f87c5e5f87c,0xfad31f818092fc08092fc703f8e0125fefc7f2a0fe0c0c97e190217e190496e3c1f5483f030265f810265f898265ba887f5104cbf370ffbe1fd423f96c085,0x6168bb06358bf0e8fc0c0e97c1d1fc181d2fc18042bc180427c18042fdaa042fc086e2fe50042fcf23f9e4085f811a85f8100a5f0100a5fa087f13010bf22,0x1847f06184bf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_8_1:L2 raw 8 2 t2_d2_8_1:=t2_g2_8 (hhRoot 1372 488 [0xce0721992c0f4b7a7c561e043be8099aaa4a57863939c312e011840bec83c88779bc39ae4afc1e7404adf81d943ccde1d872583c68095bf03aed85a9958759,0xb9bc1eae1f01220246f806d0ed201b404887b100dacc036d0048d0320846d0b5b401b4008ec2bd5541f1fbefbc31e9ce0780469963e56fdfd254be02140409,0x121024384a425a5a582dacb48090df010b20e0b9992cc05940b2802ca0594016502ca00b2816502ca25207bce16c40c58ae947f4948e0244042e0f7b83da87,0x8edf00da1c26a83f6df0f937c23a85c90432ff7faa5e1fa72febfb60b8b7f01210b83809080a5014a0296487243921ca404840b280a5380b7b823880b7380,0xa9772b94af0c8a11e6eece73dddc9987d1b007a20143fccb64ef0feb972b00aa1fc65a4ce4cc08e811d010b20e1b920f9b2ccc965fc9b3becf011d023a0474,0xfff8fbbff7fee405a6e41c56e52b95ca577619272ec23ee277bff6175652043b72c1747fc99c99df010b20e23720fab2ccc965fb102377d85cdd72677feeee,0xb7ff545cbbd60fe0fe3ff877a0ca355479ef57ef4f8ac404d55252bc326848139c238e12103a2036f0fb3820953f787fdcbfac2f0dfbb0bba17675fffecd9f,0x56b5401c441ed13ffc561de93f5544fd31f49f1f95e1964e70ca3a8246d555530835aa6106212275041683d96eddbdd2c02add5d52e578655090a73decdff,0x14372b36601b433486650a7a127415cd5500714f64f00594dba69d134d3669b30cc355934c24ca69a7802ca77f7f00aa015402a8055a06e16601b432e8495,0x454fa7d3f49fa27d3e1ef7006d0cda1296a81eee04f203953c03d5310929b74d34d9a6ceab269df09429a69e01ea988514c2f2e108b7ff803d007b54045682,0xd2dbb7bb007b757754b94af0ce212c4e73ddfcdffb7ff541e5deb07f07f3f977a3877a095b9deaf88754f001100220044008df00db55afebe12a6fe10c2988,0x97a4b00ab806e8059bb0bd3762116eea97295e19f425c9ce7b95df77e3e56cdfbfa5ddcb30e7b95dfa27c569faaaaa4af0cea12d4e7095baaf888507c2ddb,0x9a9b76e9b7137c160842cc10841a1408470220881dc40421005900ab882244960f9402c80dd208496f89640d0213044004498577554bf4bf2bce7014b7c5f,0x240bea17c4817b4080805910a2ddbb7114a4b0d1a40992210b616b10101b66cd9b3c7e3f1ecd9db315a77beec34492ec26292c9640ef6cefbefd844111bb71,0x60902f4de09b37dca572bf1f2b66fdfbfa5dca52b9661ce7b9588b9117a9f10ac42c88554eaa92bc3489ce1a17009a22db2622b708a1099a0164454889d07d,0x76e219536edd36e26f82c1085982108e04209ca0441103b880842205fd007b834c902fc88cd25886107da09f4008930aec42ed55257869539c0f009c213741,0xa7c42b10d355495e1a842769ce1397001ba9f11b223541f8dfc201d362112b6cd9b3678fc7e3d9b3b662b4ef7dd869d25d84e92592c81ded9df7df7f088223,0x701963e5621c5fbfa07c10e33873e90c9661213b308f1db610da189739e60c42187430c861501b20364308860dc1824302e01b20364138842538601c9fd7ef,0xa01940068180e0294e7033800e36082174a55252bf000d001a70c5383bdf120b841ae09e224053e21d706a509ea0fe448eec23f705f911f29fc23d6f0f7378,0xc0f03e2e071dc0ddb98019405280a538030338018e431aec00328065c060be24b6fe0c637f5f00cb7f3000dbe1034316e10f202940528030300034006800c,0xdd52e5786a909fa73ddf12ba2526f89314f001100220044008df12b29a62516f8939be13e75f12837c494df11a222c444c8641be21f4032863d107201940c,0x2f88b5bf622f6c44]) (by decide +kernel)
def t2_d2_8:List (List Nat):=(t2_d2_8_0 ++ t2_d2_8_1)
theorem t2_l2_8:L2 raw 8 2 t2_d2_8:=Level2N_append (t2_l2_8_0) (t2_l2_8_1)
def t2_x2_8:=toC16 t2_d2_8
set_option maxHeartbeats 0 in
theorem t2_len2_8:211=t2_d2_8.length:=by decide +kernel
def t2_d1_9:=t2_st 4 [0x128fe401fc2e3f8887f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l1_9:L2 raw 9 1 t2_d1_9:=levelStep2N (b:=9) (r:=1) (nlB:=94) (nlR1:=0) (nlR2:=0) (nxB:=t2_x1_8) (nxR1:=[]) (nxR2:=[]) (hhRoot 175 211 [0xba52782c19f3c126cf9f3e949f3eaaeaae7d35d9e7cf06720c94562ba061203468068cf9f2d72d72db5bfa3f05eb2bc16ecaf902d1bdfde705027382255ee7,0x554a1f7aa6aa3d503410662dffb7fe7de80bf47c1728f8fffa528162d50251aaaa50fbd53551ea819e83290642dec186b7ba52954a4fa5280be6c170dd82d5,0x68a0cd5bff6ffc3bd2a94aa501808f82ed1f1fff4a502c9aa04ab55]) rfl t2_cfg t2_l1_8 (Level2N_nil raw 8 0) (Level2N_nil raw 8 0) t2_len1_8 rfl rfl rfl rfl rfl (by decide +kernel)
def t2_x1_9:=toC16 t2_d1_9
theorem t2_len1_9:4=t2_d1_9.length:=by decide +kernel
def t2_d2_9:=t2_st 22 [0x183f8107f130fe091fc323f84c7f2d8fe011ec743f87c7f0d8fe181fc383f8447f078fe301fc043f0087f000fc001fc4e3f8787f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_9:L2 raw 9 2 t2_d2_9:=levelStep2N (b:=9) (r:=2) (nlB:=211) (nlR1:=94) (nlR2:=0) (nxB:=t2_x2_8) (nxR1:=t2_x1_8) (nxR2:=[]) (hhRoot 1544 126 [0xec44110401c6c7b9e949f3e7cfa4f9f3e93ef1f764bbece7bd8562baac0356a806acf9f3f5f7e3ef79cf8e73e8ee7d7df7e7efbef25f7df4a5f7bfbe979ce7,0x9c0215042201068209040a080713100388a50bd501fd2e29403f25f56aa019f19b2f0739c6c2b15d564ea939f3e7e5e5dde3f7e73e39cfabb9ec44110401c6,0x11e8239046bb68cbd004625c11697d8b804539b6c4c4d558bd5179f3e7e6cd9b1fbf1ee7dbdce0864e739e87b9cb9ce0894e739c0fe9c0221043a08676c03b,0x136804d20994130825dc4c400e22940faa0fa07d550004b23365e0e7014a71b6db474095762f1d0251c5e3a049b3e7edb6d197ac5c0249048bb639ce700904,0x14880f0f0fc1e0a340289050b9b6c4c4d5583ea83e7cf9f9b366c7eff3b9c1269773821d39ce7a1ee70f39c1409ce7382012ee7009f413c8275d81208009c4,0x39df9dfbf7f4a528fdfdfb6db57a0593b07d7a058b83ebd02c19f3f6db6ae1f583c7b9c15e805720ad4158e05238156805520a94150829d05320a576d5c3e8,0x60a74128d8185b030a1deffd82d1befbefb059b79cf7df7ecdffb7fe3ddfe2eeff0777f3df81997edde97d257caf95edde8fdf832d7efdf82990eefcefdfbf,0xf2a5d8ae57caf25f7ca57dd8335cbb05439673d9e442ef6ce52bf616b16bffff33ffff1ffc16ad8185158f7bc81defd7df7ebefbe94befabe97dd833105db7,0xe01423e3e0286c57afbc0ba9f7bf5f7de4befbe94befabe97dd833905e3760a9412a8f7b1fbefbec16cde73df7dfb125ac92d62b158f8fe663f8fc7d27cfb9,0x2e97f2a009505cb804a82e102f202565af02eb7df2be52bc0b88171067b80e7c3cb6d805c40b882a9c02e205c700b8817102e3980b7652040b7ec2b158f8f,0x2b1f1fc02447c7c048d8ac0b4df783cd3ef7ebefbc97df7d297df57d2fbb06820bd6ec15682591ef63f7df7d82f1bce7befbf4b6db624b6db605dbb0095a55,0x4023a0c06fe023a0bf7011d05f205b408e8169bef903b1be57ca57839f0f2db6016502ca0d1700b281650563805940b2e016502ca05973017aca40826fd856,0x820daad5b37ff3eb537ff4a56f7a55294a042d1f7f57d03d11fc7ff0ef4aa06935473d1eb077a056b55545de954a555040d96d7f125b6d7f6d4aa060afe54d,0xff4a528e7a3d60ef40d46aa815ed5555294a5556db6d9de810c420a83d5076a0e641c2877a41d41c1834d05f307507060ae412ea7507060884fbd20c184d41,0xabfff8055bff74aabaff4b087360f76ec1c4debbec7ffddd835505fb760b04130dddd9cf67b00e37777feeeeab55fd3eb537fedffcf7a3fabeaf8f83d91f1f,0x76e11e53a4f9ede78a8ddbb74db830d6e4137087a220b12f103e11084ddb884206b2411ce238b108210816290441103b8931085b62581012136d7fff847500,0xff847d007bfff803dbff7757fe95575fe961106c1fadd838dbbc7ddebbec7ffddd835d0603760b24132dddd9eeece7b3d8071bbbbff77641626c2c40202423,0x536edd36e0c85b904dc82c4bc57c40fe4421376e211ce238b10821081b09042059a4110440ee24c4216c03a48409824b212ec18e8319062bb04a1b062377f,0x3e036406c8365060a036406c82d104d20e701b2701b20a470241c036406c82254fa7c06ca7c19280d9042241625fc03a484104ad2527cf6f3c54251bb76e12,0x22004400680110672003410aed827684dd098a12c498250e066a1254242a7c19884694fd2a8196d6a27c19480d94f845508320ff41dced7e074a0e453e0dd5,0x8900220d042368011067a0084008840dbf7ebe107420083bd07520e54008837900220e7001a7001bb6c003400683690612003400682d504da0034006822900,0x51d0a32145497f6be138426484b5a550349abf4d400220d16f84]) rfl t2_cfg t2_l2_8 t2_l1_8 (Level2N_nil raw 8 0) t2_len2_8 t2_len1_8 rfl rfl rfl rfl (by decide +kernel)
def t2_x2_9:=toC16 t2_d2_9
theorem t2_len2_9:22=t2_d2_9.length:=by decide +kernel
def t2_d2_10:List (List Nat):=[[xN 0,xN 1,xN 2,xN 3,xN 4,xN 5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t2_l2_10:L2 raw 10 2 t2_d2_10:=levelStep2N (b:=10) (r:=2) (nlB:=22) (nlR1:=4) (nlR2:=0) (nxB:=t2_x2_9) (nxR1:=t2_x1_9) (nxR2:=[]) (hhRoot 63 126 [0x1b6db52808076a52807f7529403f33e9b6db5294d439ce7d8e739f639ce7c73d0e739e87cf9cf9f]) rfl t2_cfg t2_l2_9 t2_l1_9 (Level2N_nil raw 9 0) t2_len2_9 t2_len1_9 rfl rfl rfl rfl (by decide +kernel)
theorem t2_rt2:L2 raw 10 2 [[xN 0,xN 1,xN 2,xN 3,xN 4,xN 5]]:=t2_l2_10
def wit:Circuit:=⟨[⟨.or,[0,3]⟩,⟨.and,[4,0]⟩,⟨.and,[6,5]⟩,⟨.and,[3,1]⟩,⟨.and,[5,2]⟩,⟨.not,[8]⟩,⟨.not,[7]⟩,⟨.or,[4,9]⟩,⟨.and,[1,7]⟩,⟨.and,[13,11]⟩,⟨.and,[12,10]⟩,⟨.or,[14,16]⟩,⟨.or,[15,17]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13:=⟨wit,legal,by decide,by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13≤t:=by
  by_contra! hlt
  exact tooSmall_exact_2not (T:=raw) (Tp:=n86_T) (V:=13) (p0:=16) (p1:=56) (p2:=60) (p3:=61) (by decide +kernel) (by decide +kernel) n86_B n86_L t2_rt2 h hlt
end PEqualNP.Outside.V_meta_133832__k13
theorem PEqualNP.Outside.V_meta_133832__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15626911199923260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15626911199923260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_133832__k13.upper,PEqualNP.Outside.V_meta_133832__k13.lower⟩
