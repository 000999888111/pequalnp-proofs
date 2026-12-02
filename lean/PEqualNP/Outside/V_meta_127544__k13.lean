import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127544__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 64
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a &&& ~~~b else ~~~a&&&b
def ei (a:Sig):Prop:=a≠zero∧a≠one
def ej (u:Bool) (d:Nat):Prop:=d < 2∨(u=true∧d < 4)
def fX (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
theorem ek {u d} (h:ej u d):d=0∨d=1∨(u=true∧d=2)∨(u=true∧d=3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d=0∨d=1∨d=2∨d=3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem hD {u d} (h:ej u d) (a b:Sig):bin d a b=bin (fX d) b a:=by
  rcases ek h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,fX,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem jx {u d} (h:ej u d):ej u (fX d)∧fX (fX d)=d:=by
  rcases ek h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def es (u:Bool) (target:Sig):Nat→Finset Sig→Prop
  | 0,S=>S={target}∧ei target
  | k + 1,S=>∃ (U:Finset Sig) (a b:Sig) (d:Nat),ej u d∧S=insert a (insert b U)∧
      ei a∧ei b∧a≠b∧
      bin d a b ∉ insert a (insert b U)∧es u target k (insert (bin d a b) U)
theorem es.stop {u} {target:Sig} (hp:ei target):es u target 0 {target}:=⟨rfl,hp⟩
theorem es.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:ej u d)
    (ha:ei a) (hb:ei b) (hab:a≠b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:es u target k (insert (bin d a b) U)) :
    es u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem es.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),es u target k S→Prop}
    (stop:∀ (hp:ei target),motive 0 {target} (es.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:ej u d)
      (ha:ei a) (hb:ei b) (hab:a≠b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:es u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail→
      motive (k + 1) (insert a (insert b U)) (es.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:es u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma g3 {u target k S} (h:es u target k S):∀ a ∈ S,ei a:=by
  induction h using es.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gC {u target k S} (h:es u target k S):S.card≤k + 1:=by
  induction h using es.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma eB (i):bit i zero=false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma eK (i):bit i one=true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma fk (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma f6 (i d) (a b:Sig):bit i (bin d a b) =
    (if d=0 then bit i a&&bit i b else if d=1 then bit i a||bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a)&&bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem eA {a b:Sig} (h:∀ i,bit i a=bit i b):a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u&&bit 0 a then neg a else a
theorem jy (a:Sig):nrm false a=a:=rfl
theorem jY (a:Sig):bit 0 (nrm true a)=false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,fk,Bool.not_true]
theorem j6 {u} {a:Sig} (h:bit 0 a=false):nrm u a=a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a)=a:=by simp only [neg,BitVec.not_not]
theorem jn (a:Sig):nrm true (neg a)=nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,fk,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem j7 {a:Sig} (h:ei (neg a)):ei a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem j8 {u} {a:Sig} (h:ei (nrm u a)):ei a:=by
  unfold nrm at h
  split at h
  · exact j7 h
  · exact h
def f3 (d:Bool) (a b:Sig):=if d then a|||b else a&&&b
theorem f2 (i) (d:Bool) (a b:Sig):bit i (f3 d a b) =
    (if d then bit i a||bit i b else bit i a&&bit i b):=by cases d <;> [simp only [f3,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [f3,bit,ite_true,BitVec.getLsbD_or]]
theorem jz (d:Bool) (a b:Sig) :
    ∃ e,e < 4∧nrm true (f3 d a b)=bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply eA
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,f2,ha,hb,f6,fk,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (f3 false) one
  | .or=>xs.foldr (f3 true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def eZ:List Gate→List Sig→List Sig
  | [],w=>w
  | g::gs,w=>eZ gs (w++[gv w g])
def ep (w:List Sig) (v:Sig):Prop:=v ∈ w∨¬ei v
def fy (u:Bool) (w:List Sig) (v:Sig):Prop:=ep w (nrm u v)
private lemma hF (a:Sig) :
    bin 0 a one=a∧bin 1 a zero=a∧
    bin 0 a zero=zero∧bin 1 a one=one∧
    bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a∧
    bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a∧
    bin 0 one a=a∧bin 1 one a=one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply eA <;> intro i <;>
    simp only [f6,eB,eK,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jK:neg zero=one∧neg one=zero:=by decide
private lemma fD {w:List Sig} {a:Sig} (h:ep w a) :
    a=zero∨a=one∨a ∈ w∧ei a:=by
  by_cases hz:a=zero
  · exact Or.inl hz
  by_cases ho:a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def fu (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,ej u d∧a ∈ w∧b ∈ w∧ei a∧ei b∧a≠b∧z=bin d a b
private lemma jo {u w a b} (d:Nat) (hd:ej u d) (ha:ep w a) (hb:ep w b)
    (no:u=true→a≠one∧b≠one) :
    ep w (bin d a b)∨fu u w (bin d a b):=by
  have rz:ep w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:ep w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=hF a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=hF b
  by_cases he:a=b
  · subst b
    left
    rcases ek hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases fD ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases ek hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases fD hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases ek hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem g4 (a:Sig):nrm true a≠one:=by
  intro h
  have:=jY a
  rw [h,eK] at this
  exact Bool.noConfusion this
theorem gD {u w a b} (d:Bool) (ha:fy u w a) (hb:fy u w b) :
    fy u w (f3 d a b)∨fu u w (nrm u (f3 d a b)):=by
  cases u
  · have e:f3 d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=jo (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold fy
    simp only [jy] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=jz d a b
    unfold fy
    rw [eq]
    exact jo e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨g4 a,g4 b⟩)
theorem f4 {u w} {v:Sig} (h:v=zero∨v=one):fy u w v:=by
  refine Or.inr fun hp => ?_
  have:=j8 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma fK {u} (w:List Sig) (i:Nat):fy u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact f4 (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jL {w a} (h:fy true w a):fy true w (neg a):=by
  unfold fy
  rwa [jn]
def el (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma jM (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono:u=false→el g=false) :
    fy u (w.map (nrm u)) (gv w g)∨(el g=false∧fu u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):fy u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (f3 d) (if d then zero else one))∨
      fu u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (f3 d) (if d then zero else one))):=by
    have unit (v:Sig):f3 d v (if d then zero else one)=v:=by
      apply eA
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,f2,eK,Bool.and_true];simp only [ite_true,f2,eB,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (f4 (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (fK w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact gD d (fK w i) (fK w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact f4 (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jK]))
    | cons i l=>exact jL (fK w i)
private lemma gE {u target} {w:List Sig} {z:Sig} {k S c} (h:es u target k S)
    (hz:ep w z∨(c=1∧fu u w z)) (sub:∀ a ∈ S,a ∈ w++[z]) :
    ∃ k' S',k'≤k + c∧es u target k' S'∧∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w∨a=z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=g3 h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:es u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu:∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,es.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a≠z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma jZ {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono:u=false→∀ g ∈ gs,el g=false)
    (hp:ei target) (hout:target ∈ (eZ gs w).map (nrm u)) :
    ∃ k S,k≤gs.countP (fun g => !el g)∧es u target k S∧∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,es.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w++[gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=jM u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':ep (w.map (nrm u)) (nrm u (gv w g))∨
        ((if el g then 0 else 1)=1∧fu u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=gE ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:el g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma jN (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (eB _).symm
  | some a=>rfl
private lemma k0 (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g)=g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,jN]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact eK _
    | cons a l ih =>
      change bit i (f3 false _ _)=(_&&_)
      rw [f2];exact congrArg (fun x=>bit i (w.getD a zero)&&x) ih
  · induction l with
    | nil=>exact eB _
    | cons a l ih =>
      change bit i (f3 true _ _)=(_||_)
      rw [f2];exact congrArg (fun x=>bit i (w.getD a zero)||x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [fk,eB]
    | cons a l=>exact fk _ _
private lemma gO (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (eZ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (eZ gs (w++[gv w g])).map _=_
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,k0 i g w (hg g (List.mem_cons_self ..))]
abbrev ed (R:Type):=R→Bool
def inv {R} (a:ed R):ed R:=fun r => !(a r)
def eh {R} (isOr:Bool) (a b:ed R):ed R :=
  if isOr then fun r=>a r||b r else fun r=>a r&&b r
def fY {R} (d:Nat) (a b:ed R):ed R :=
  if d=0 then eh false a b else if d=1 then eh true a b else
    if d=2 then eh false a (inv b) else eh false (inv a) b
def e8 {R} (a:ed R):Prop:=∃ b:Bool,a=fun _=>b
noncomputable def f0 {R} (a:ed R):Nat:=by
  classical exact if e8 a then 1 else 0
noncomputable def ga {R} (xs:List (ed R)):Nat:=(xs.map f0).sum
def e4 {R} (u:Bool) (pool:List (ed R)) (v:ed R):Prop :=
  v ∈ pool∨e8 v∨(u=true∧inv v ∈ pool)
def gg {R} (u:Bool) (pool xs:List (ed R)):=∀ a ∈ xs,e4 u pool a
def eg {R} (u:Bool) (roots:List (ed R)):Nat→List (ed R)→Prop
  | 0,b=>b=roots
  | p + 1,c=>∃ (op:Bool) (bank:List (ed R)) (a b:ed R),eg u roots p bank∧e4 u bank a∧
      e4 u bank b∧c=eh op a b::bank
theorem eg.start {R u} {roots:List (ed R)} : eg u roots 0 roots:=rfl
theorem eg.two {R u} {roots:List (ed R)} {p bank a b} (op:Bool) (h:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b):eg u roots (p + 1) (eh op a b::bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem eg.ind {R u} {roots:List (ed R)} {motive:∀ p bank,eg u roots p bank→Prop}
    (start:motive 0 roots eg.start)
    (two:∀ {p bank a b} (op:Bool) (h:eg u roots p bank) (ha:e4 u bank a)
      (hb:e4 u bank b),motive p bank h→
      motive (p + 1) (eh op a b::bank) (eg.two op h ha hb))
    {p bank} (h:eg u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def kept {α : Type} (save:Bool) (x : α) (xs:List α):=if save then x::xs else xs
def Run {R} (u:Bool) (goal:ed R):Nat→List (ed R)→Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs=>∃ (op:Nat) (ka kb:Bool) (a b:ed R) (rest:List (ed R)),ej u op∧(a::b::rest).Perm zs∧
      Run u goal s (fY op a b::kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:ed R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:ed R} {s:Nat} {xs zs:List (ed R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:ed R} {s:Nat} {a b:ed R} {rest:List (ed R)} (op:Nat) (hd:ej u op) (ka kb:Bool)
    (h:Run u goal s (fY op a b::kept ka a (kept kb b rest))):Run u goal (s + 1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:ed R} {motive:∀ s ws,Run u goal s ws→Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h→motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:ej u op) (ka kb:Bool) (h:Run u goal s (fY op a b::kept ka a (kept kb b rest))),
      motive s _ h→motive (s + 1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ff {R} (a:ed R) (xs):ga (a::xs)=f0 a + ga xs:=by simp only [ga,List.map_cons,List.sum_cons]
theorem gF {R} (a:ed R) (xs) (k:Bool):ga xs≤ga (kept k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem eL {R} {a:ed R} (h:e8 a):e8 (inv a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:ed R):inv (inv a)=a:=by funext r;simp only [inv,Bool.not_not]
theorem hG {R} (a:ed R):f0 (inv a)=f0 a:=by
  have:e8 (inv a)↔e8 a:=⟨fun h=>inv_inv' a ▸ eL h,eL⟩
  by_cases h:e8 a
  · simp only [f0,h,this.mpr h,ite_true]
  · simp only [f0,h,show ¬e8 (inv a) from fun x=>h (this.mp x),ite_false]
theorem fg {R u} {bank:List (ed R)} {a} (hu:u=true) (h:e4 u bank a):e4 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (eL h))
  · exact Or.inl h
theorem gy {R} {a b:ed R} (op) (h:e8 a) (g:e8 b):e8 (eh op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem gz {R u} (op) {a b:ed R} {bank}
    (h:e8 a∨e8 b) (ha:e4 u bank a) (hb:e4 u bank b):e4 u bank (eh op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [eh,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [eh,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [eh,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [eh,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [eh,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [eh,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [eh,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [eh,ite_true,Bool.or_true]⟩)
theorem eM {R u} {bank v} (w:ed R) (h:e4 u bank v):e4 u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem j9 {R u} (roots:List (ed R)) {p bank a b} (op) (hp:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ q next,eg u roots q next∧e4 u next (eh op a b)∧
      (∀ v,e4 u bank v→e4 u next v)∧q + f0 a + f0 b≤p + 1 + f0 (eh op a b):=by
  classical
  by_cases c:e8 a∨e8 b
  · refine ⟨p,bank,hp,gz op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:e8 a <;> by_cases cb:e8 b
    · simp only [f0,ca,cb,gy op ca cb,ite_true];omega
    · simp only [f0,ca,cb,ite_true,ite_false];omega
    · simp only [f0,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬e8 a:=fun h=>c (Or.inl h)
    have cb : ¬e8 b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,eg.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>eM _ h,?_⟩
    simp only [f0,ca,cb,ite_false];omega
theorem gh {R u} {bank:List (ed R)} {d a b} (hd:ej u d) (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ op x y,fY d a b=eh op x y∧e4 u bank x∧e4 u bank y∧f0 x=f0 a∧f0 y=f0 b:=by
  rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,fg hu hb,rfl,hG b⟩
  · exact ⟨false,inv a,b,rfl,fg hu ha,hb,hG a,rfl⟩
theorem hH {R u} (roots:List (ed R)) {p bank a b} (d) (hd:ej u d) (hp:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ q next,eg u roots q next∧e4 u next (fY d a b)∧
      (∀ v,e4 u bank v→e4 u next v)∧q + f0 a + f0 b≤p + 1 + f0 (fY d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=gh hd ha hb
  rw [e,← cx,← cy]
  exact j9 roots op hp hx hy
theorem fL {α : Type} {k:Bool} {x a : α} {xs} (h:x ∈ kept k a xs):x=a∨x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem g5 {R u} {goal:ed R} (nc : ¬e8 goal) {s ws}
    (h:Run u goal s ws) (roots:List (ed R)) {p bank}
    (hp:eg u roots p bank) (hs:gg u bank ws) :
    ∃ q next,eg u roots q next∧e4 u next goal∧q + ga ws≤p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [ga,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f0,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have hsub:gg u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [ga,← (eq.map f0).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hH roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:gg u T (fY op a b::kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases fL hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (fL hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=gF a (kept kb b rest) ka
    have hlen':=gF b rest kb
    rw [ff] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ff,ff]
    omega
def e6 (a:Sig):ed Row:=fun r=>bit r a
def eX (f:ed Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem eH (f:ed Row) (r:Row):bit r (eX f)=f r:=by
  simp only [bit,eX,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem fa (v:Sig):eX (e6 v)=v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact eH (e6 v) ⟨j,hj⟩
theorem gA (f:ed Row):e6 (eX f)=f:=by funext r;exact eH f r
theorem k3 (a:Sig):e6 (neg a)=inv (e6 a):=by funext r;exact fk _ _
theorem jp (d:Nat) (a b:Sig):e6 (bin d a b)=fY d (e6 a) (e6 b):=by
  funext r;simp only [e6,f6,fY];split_ifs <;> rfl
theorem hJ {α β : Type} (f : α→β) (d:Bool) (a : α) (l:List α) :
    (kept d a l).map f=kept d (f a) (l.map f):=by cases d <;> rfl
theorem fv {α : Type} (k:Bool) (a : α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem fM (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma f7 (a b:Sig) (U:Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)=U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j=a then Or.inl ha else if hb:j=b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j=a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j=b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem hK {u} {T:Sig} {k S} (h:es u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset=S):Run u (e6 T) k (v.map e6):=by
  classical
  induction h using es.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset=(U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=fv kb b rest hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,kept];rw [h];exact ar
      · dsimp only [mid,kept];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=fv ka a mid bm am
    have ht:tail.toFinset=U:=by
      change (kept ka a (kept kb b rest)).toFinset=U
      rw [fM,fM,er]
      exact f7 a b U
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map e6) at progress
    rw [List.map_cons,hJ,hJ,jp] at progress
    have perm:(a::b::rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun hj=>if ha':j=a then Or.inl ha' else if hb':j=b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem jA (f:ed Row):eX (inv f)=neg (eX f):=by
  rw [← fa (neg (eX f)),k3,gA]
theorem hO (d:Bool) (f g:ed Row):eX (eh d f g)=f3 d (eX f) (eX g):=by
  apply eA;intro r;rw [eH,f2,eH,eH];cases d <;> rfl
theorem fb {u} {bank:List (ed Row)} {a} (h:e4 u bank a) :
    fy u ((bank.map eX).map (nrm u)) (eX a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply f4
    cases b
    · exact Or.inl (eA fun i=>(eH _ i).trans (eB i).symm)
    · exact Or.inr (eA fun i=>(eH _ i).trans (eK i).symm)
  · have:=jA a
    refine Or.inl ?_
    rw [← jn,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem gi {u} {roots:List (ed Row)} {p bank}
    (h:eg u roots p bank) {T k S} (run:es u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map eX).map (nrm u)) :
    ∃ l V,l≤p + k∧es u T l V∧∀ a ∈ V,a ∈ (roots.map eX).map (nrm u):=by
  induction h using eg.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hO] at sub
    have rep:=gD d (fb ha) (fb hb)
    obtain ⟨k',S',hk,run',sub'⟩:=gE (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm'=>List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def et (a:Sig):Bool := !(bit 0 a)
theorem jq {u} {w:List Sig} (h:w.all et=true):w.map (nrm u)=w:=by
  have e:w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact j6 (by have hw:=List.all_eq_true.mp h a ha;simp only [et,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem jc {u} {roots:List Sig} {p bank T} (hp:ei T) (nT:et T=true) (nR:roots.all et=true)
    (h:eg u (roots.map e6) p bank) (hit:e4 u bank (e6 T)) :
    ∃ k S,k≤p∧es u T k S∧∀ a ∈ S,a ∈ roots:=by
  have hm:=fb hit
  rw [fa] at hm
  unfold fy at hm
  rw [j6 (by simp only [et,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=gi h (es.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(roots.map e6).map eX=roots:=by simp only [List.map_map,Function.comp_def,fa,List.map_id']
  rw [e,jq nR] at hs
  exact hs
theorem eY {u T k S} (h:es u T k S) {r s:Row}
    (diff:bit r T≠bit s T):∃ a ∈ S,bit r a≠bit s a:=by
  induction h using es.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a=bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [f6,f6,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem fN {u T k S} (h:es u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T≠bit s T)
    (isolated:∀ v ∈ roots,v≠a→bit r v=bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=eY h diff
  by_cases veq:v=a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem fA {u T k S} (h:es u T k S) (none:u=false) {r s:Row}
    (pos:bit r T=true) (negRow:bit s T=false):∃ a ∈ S,bit r a=true∧bit s a=false:=by
  induction h using es.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [f6] at hp hn
      subst none
      rcases ek hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [ite_true,Bool.and_eq_true,Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a,Finset.mem_insert_self ..,hp.1,hn⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a,Finset.mem_insert_self ..,hp,hn.1⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp,hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def kh (u:Bool) (roots:List Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e6 T)→L≤p
def e7 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop:=∀ k,k≤cap→¬es u T k S
def fZ (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T≠bit s T∧∀ v ∈ roots,v≠a→bit r v=bit s v
theorem g0 {u roots T L} (hp:ei T) (nT:et T=true) (nR:roots.all et=true)
    (essential:∀ a ∈ roots,fZ T roots a)
    (noRun:e7 u T L roots.toFinset):kh u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=jc hp nT nR h ha
  have he:roots.toFinset=S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact fN run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem eC {v:Sig} (hv:ei v) : ¬e8 (e6 v):=by
  rintro ⟨b,h⟩
  have hr:fy false [] v:=by
    apply f4
    cases b
    · exact Or.inl (eA fun i=>(congrFun h i).trans (eB i).symm)
    · exact Or.inr (eA fun i=>(congrFun h i).trans (eK i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gP (w p:Nat):tbF w p=w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1)=(w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem jd (r:Nat):Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by
  change (r % 2 == 1)=r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def gQ (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat→Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem ea (r:Row) (a:Nat):bit r (W a)=a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem ee (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem ey (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem fr (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem k4 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem f8 (w p:Nat):gQ w (Nat.pow 2 p)=w.testBit p:=by
  unfold gQ
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p)=0:=Nat.eq_of_testBit_eq fun i=>by
      rw [ee,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p=i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p)≠0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [ee,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [k4 hnz];rfl
theorem jO (o a b:Nat):W (nb o a b)=bin o (W a) (W b):=by
  apply eA;intro r;rw [f6,ea,ea,ea]
  by_cases h0:o=0
  · subst h0;exact ee a b _
  by_cases h1:o=1
  · subst h1;exact ey a b _
  by_cases h2:o=2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val=_
    rw [fr,ee];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [k4 h0,k4 h1,k4 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [fr,ee];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem jP (u:Bool) (o:Nat) (h:(u||Nat.blt o 2)=true):∃ e,ej u e∧∀ a b,bin o a b=bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o≠0:=by omega
      have h1:o≠1:=by omega
      have h2:o≠2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem km:W full=one:=by
  apply eA;intro r;rw [ea,eK];revert r;decide +kernel
theorem ki {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a=W b):a=b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def ex (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def Lw (u:Bool) (R:List Nat) (T L:Nat):Prop:=kh u (ex R) (W T) L
def bOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0)&&(E.map Prod.fst == R) && !R.isEmpty&&decide (ex R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev kq (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64∧et (W T)=true∧(ex R).Nodup∧(ex R).all et=true∧
  (∀ a ∈ ex R,fZ (W T) (ex R) a)∧ei (W T)
theorem eI {T R E} (h:bOK T R E=true):kq T R:=by
  simp only [bOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ ex R,fZ (W T) (ex R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [ea,ea];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [ea,ea]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T)=false:=(ea 0 T).trans h0;simp only [et,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i))=false:=(ea 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [et,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,eB,eB] at hd;exact hd rfl
      · intro hh;rw [hh,eK,eK] at hd;exact hd rfl
theorem kj {u T R E K} (hB:bOK T R E=true) (h:e7 u (W T) K (ex R).toFinset) :
    Lw u R T (K + 1):=by
  have b:=eI hB
  exact g0 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lCt {u T R E K} (hB:bOK T R E=true) (h:K + 2≤R.length):Lw u R T (K + 1):=by
  apply kj hB
  intro k hk run
  have b:=eI hB
  have:=gC run
  rw [List.toFinset_card_of_nodup b.2.2.1,ex,List.length_map] at this
  omega
theorem fh:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val=q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def eD (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b::kept ka a (kept kb b ((ws.erase a).erase b))
theorem gG {l:List Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset=l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem jB {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,ej u d→∀ ka kb,a≠b→bin d a b ∉ ws→
      ei (bin d a b)→(eD ws a b d ka kb).length≤cap→
      e7 u T (cap - 1) (eD ws a b d ka kb).toFinset) :
    e7 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset=S at h
  induction h using es.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=g3 tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset=(ws.toFinset.erase a).erase b:=by
      rw [show rest=(ws.erase a).erase b by rfl,gG (hn.erase _) b,gG hn a]
    have her:((insert a (insert b U)).erase a).erase b=(U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(kept ka a (kept kb b rest)).toFinset=U:=by
      rw [fM,fM,er,he,her]
      exact f7 a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=fv kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb;exact ar;simp only [kept,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(eD ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,fv ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(eD ws a b d ka kb).toFinset=insert (bin d a b) U:=by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset=_;rw [List.toFinset_cons,ke]
    have sc:=gC tail
    have len:(eD ws a b d ka kb).length≤cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def gR (u:Bool) (o:Nat):Bool:=u||Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def eR (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z::kept ka (W a) (kept kb (W b) (rest.map W))
def f1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def ez (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z::(bif ka then a::(bif kb then b::rest else rest) else bif kb then b::rest else rest)
theorem fG (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((ez rest a b z ka kb).map W).toFinset=(eR rest a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gj (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (ez rest a b z ka kb).length=(eR rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem je {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ ez rest a b z ka kb) :
    x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [ez,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gH {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(eR rest a b z ka kb).Nodup) :
    ((ez rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((ez rest a b z ka kb).map W).toFinset.card=(eR rest a b z ka kb).length:=by
    rw [fG,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gj]
def nth:List α→Nat→Option α
  | [],_=>none
  | x::_,0=>some x
  | _::xs,n + 1=>nth xs n
theorem gd:∀ {l:List α} {n:Nat} {x : α},nth l n=some x→x ∈ l
  | [],_,_,h=>by cases h
  | _::_,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _::_,_ + 1,_,h=>List.mem_cons_of_mem _ (gd h)
def asc:List Nat→Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x::y::l=>Nat.blt x y&&asc (y::l)
theorem jQ {l:List Nat} (h:asc l=true):l.Pairwise (· < ·)∧∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem jC {l:List Nat} (h:asc l=true):l.Nodup∧(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=jQ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ki (h2 x hx) (h2 y hy) e⟩
def LN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,e7 u (W T) k (s.map W).toFinset
theorem LN0 (u T k):LN u T k []:=fun _ h=>by cases h
theorem LNa {u T k D1 D2} (h1:LN u T k D1) (h2:LN u T k D2):LN u T k (D1++D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma eJ {z:Nat} {s:List Nat} (hnot0:W z≠zero) (hnot1:W z≠one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0||Nat.beq z full||f1 z s)=false:=by
  cases h:Nat.beq z 0||Nat.beq z full||f1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact km))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem lSr {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W')
    (h:W'.contains (R.map xN)=true):Lw u R T (K + 1):=by
  apply kj hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [ex,List.map_map,Function.comp_def] using this
def e5 {R S:Type} (rows:S→R) (a:ed R):ed S:=fun r=>a (rows r)
theorem gB {R S:Type} (rows:S→R) (k:Bool) (a:ed R) (ws) :
    (kept k a ws).map (e5 rows)=kept k (e5 rows a) (ws.map (e5 rows)):=by cases k <;> rfl
theorem fE {R S:Type} (rows:S→R) (d) (a b:ed R) :
    e5 rows (fY d a b)=fY d (e5 rows a) (e5 rows b):=by unfold fY;split_ifs <;> rfl
theorem gS {R S:Type} {u} (rows:S→R) {goal s ws} (h:Run u goal s ws) :
    Run u (e5 rows goal) s (ws.map (e5 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,gB,fE] at ih ⊢;exact Run.two op hd ka kb ih
theorem gb {R S:Type} {u} (rows:S→R) {goal s ws} (h:Run u goal s ws)
    (nc : ¬e8 (e5 rows goal)) {roots:List (ed S)} {p bank L}
    (hp:eg u roots p bank) (hs:gg u bank (ws.map (e5 rows)))
    (hl:∀ q bs,eg u roots q bs→e4 u bs (e5 rows goal)→L≤q) :
    L + ga (ws.map (e5 rows))≤p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=g5 nc (gS rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SD:=Nat × Nat × List Nat × Bool
def SP (u:Bool) (R:List Nat) (T:Nat) (s:SD):Prop :=
  (∃ (f:Row→Row) (roots:List Sig),(∀ r,bit (f r) (W s.1)=true)∧
    (∀ a ∈ ex R,e4 u (roots.map e6) (e5 f (e6 a)))∧
    ¬e8 (e5 f (e6 (W T)))∧
    ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e5 f (e6 (W T)))→s.2.1≤p)∧
  ∀ v ∈ s.2.2.1,v ∈ R
def gk:List Nat→Bool
  | []=>true
  | x::xs => !(xs.contains x)&&gk xs
theorem gI {l:List Nat} (h:gk l=true):l.Nodup:=by
  induction l with
  | nil=>exact List.nodup_nil
  | cons x xs ih =>
    simp only [gk,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def eQ:List Nat→Nat→Nat→Nat
  | [],w,_=>w
  | v::vs,w,r=>eQ vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem fl (v i:Nat) (b:Bool) :
    (if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_testBit,Bool.false_and]
  · simp only [↓reduceIte,Bool.true_and,show Nat.pow 2 v=2 ^ v from rfl]
    by_cases h:i=v
    · subst h;rw [Nat.testBit_two_pow_self,decide_eq_true rfl]
    · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h),decide_eq_false h]
theorem hS (vs:List Nat) (w r:Nat) (hw:w < 64) (hv:∀ v ∈ vs,v < 6) :
    eQ vs w r < 64:=by
  induction vs generalizing w r with
  | nil=>exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx=>hv x (List.mem_cons_of_mem v hx))
    have hv6:v < 6:=hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem eS (vs:List Nat) (w r i:Nat) (hi:i ∉ vs) :
    (eQ vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil=>rfl
  | cons v vs ih =>
    have hne:i≠v:=fun h=>hi (h ▸ List.mem_cons_self ..)
    have hni:i ∉ vs:=fun h=>hi (List.mem_cons_of_mem v h)
    rw [eQ,ih _ _ hni,ey,fl,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem fm (vs:List Nat) (w r j:Nat) (hj:j < vs.length) (nd:vs.Nodup)
    (hw:∀ v ∈ vs,w.testBit v=false) :
    (eQ vs w r).testBit vs[j]=r.testBit j:=by
  induction vs generalizing w r j with
  | nil=>exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [eQ,List.getElem_cons_zero]
      rw [eS vs _ _ v hv_not,ey,fl,hw v (List.mem_cons_self ..),jd,decide_eq_true rfl,Bool.and_true,Bool.false_or]
    | succ j =>
      simp only [eQ,List.getElem_cons_succ]
      have hj':j < vs.length:=by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj
      have hw':∀ x ∈ vs,(Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0)).testBit x=false:=by
        intro x hx
        have hxv:x≠v:=fun h=>hv_not (h ▸ hx)
        rw [ey,fl,hw x (List.mem_cons_of_mem v hx),decide_eq_false hxv,Bool.and_false,Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw',← Nat.pow_one 2,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def hU (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat) (w:Nat) (flip:Bool):Bool :=
  (!flip||u) &&
  Nat.blt w 64 &&
  R.all (fun i=>Nat.blt i 6) &&
  vs.all (fun v=>R.contains v && !(tbF w v)) &&
  gk vs &&
  (List.range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j) &&
  (List.range 64).all (fun r=>let q:=eQ vs w r;tbF d q&&((tbF T q ^^ flip) == tbF G r))
theorem mS {u R T E R' E' G d L vs w flip} (_hB:bOK T R E=true) (hB':bOK G R' E'=true)
    (hL:Lw u R' G L) (h:hU u R T R' G d vs w flip=true):SP u R T (d,L,vs,flip):=by
  have b':=eI hB'
  simp only [hU,gP,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu,hw64⟩,hR6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6:∀ v ∈ vs,v < 6:=fun v hv'=>hR6 v (hvs v hv').1
  have nd_vs:vs.Nodup:=gI hnd
  let f:Row→Row:=fun r=>⟨eQ vs w r.val,hS vs w r.val hw64 hv6⟩
  have fe (r:Row) (a:Nat):bit (f r) (W a)=a.testBit (f r).val:=ea _ _
  have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
  have hav:∀ a ∈ ex R,e4 u ((ex R').map e6) (e5 f (e6 a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have hi6:i < 6:=hR6 i hi
    by_cases hiv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj6,hjR'⟩:=hR' j hj
      have e:e5 f (e6 (W (xN vs[j])))=e6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j]))=bit r (W (xN j))
        rw [fe,ea,fh ⟨vs[j],hi6⟩ (f r),fh ⟨j,hj6⟩ r]
        exact fm vs w r.val j hj nd_vs (fun x hx=>(hvs x hx).2)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e:e5 f (e6 (W (xN i)))=fun _=>w.testBit i:=by
        funext r
        change bit (f r) (W (xN i))=w.testBit i
        rw [fe,fh ⟨i,hi6⟩ (f r)]
        exact eS vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
  refine ⟨⟨f,ex R',hdom,hav,?_,?_⟩,fun v hv'=>(hvs v hv').1⟩
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact eC b'.2.2.2.2.2
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs];exact fun hc=>eC b'.2.2.2.2.2 (by rw [← inv_inv' (e6 (W G))];exact eL hc)
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact hL
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=fg hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0||Nat.beq m d||P.any (fun x=>Nat.beq x m||(u&&Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0||Nat.beq m d then 1 else 0
def hV (d:Nat):List Nat→Nat
  | []=>0
  | v::l=>Nat.add (cn d v) (hV d l)
def jf (u:Bool) (P:List Nat):List (Nat × Nat × Nat)→List Nat
  | []=>P
  | c::cs=>jf u (bif gR u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def hX (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row→Row) (v:Nat):ed Row:=e5 f (e6 (W v))
def PS (u:Bool) (f:Row→Row) (bank:List (ed Row)) (P:List Nat):Prop:=∀ v ∈ P,e4 u bank (RF f v)
theorem fs (f:Row→Row) (v:Nat) (r:Row):RF f v r=v.testBit (f r).val:=ea _ _
theorem gT {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat):RF f (Nat.land v d)=RF f v:=by
  funext r;have h:=dom r;rw [ea] at h;rw [fs,fs]
  have:(Nat.land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem gU {f:Row→Row} : RF f 0=fun _=>false:=by funext r;rw [fs];exact Nat.zero_testBit _
theorem jR {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true):RF f d=fun _=>true:=by funext r;exact dom r
theorem kn {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (m:Nat):RF f (Nat.xor d m)=inv (RF f m):=by
  funext r;have h:=dom r;rw [ea] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [fs,fs]
  have:(Nat.xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem jS {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat):cn d v≤f0 (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d) then 1 else 0)≤_
  cases h:(Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:e8 (RF f v):=by
      rw [← gT dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,gU];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,jR dom];exact ⟨true,rfl⟩
    simp only [f0,c,↓reduceIte];exact Nat.le_refl 1
theorem ks {u} {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v=true):e4 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← gT dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,gU];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,jR dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,kn dom] at e
    have e':=fg hu e;rwa [inv_inv'] at e'
theorem jT {u} {f:Row→Row} {roots bank p P} (o a b:Nat) (ho:gR u o=true) (hr:eg u roots p bank) (hP:PS u f bank P)
    (ha:e4 u bank (RF f a)) (hb:e4 u bank (RF f b)) :
    ∃ next,eg u roots (p + 1) next∧PS u f next P∧e4 u next (RF f (nb o a b))∧∀ v,e4 u bank v→e4 u next v:=by
  obtain ⟨e,he,heq⟩:=jP u o ho
  have hn:RF f (nb o a b)=fY e (RF f a) (RF f b):=by unfold RF;rw [jO,heq,jp,fE]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=gh (d:=e) he ha hb
  refine ⟨_,eg.two op hr hx hy,fun v hv=>eM _ (hP v hv),?_,fun v hv=>eM _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem jr {u} {f:Row→Row} {bank P} (hP:PS u f bank P) (i:Nat):e4 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,gU⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem jD {u} {f:Row→Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:eg u roots p bank)
    (hP:PS u f bank P):∃ next,eg u roots (p + cs.length) next∧PS u f next (jf u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big:∃ next,eg u roots (p + 1) next∧PS u f next (bif gR u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:gR u c.1
      · refine ⟨_,eg.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>eM _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=jT c.1 _ _ ho hr hP (jr hP c.2.1) (jr hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1)=p + 1 + cs.length by omega];exact o1,o2⟩
abbrev fB:=Nat × Nat × Nat × List Nat
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  let dm:=Nat.xor d m
  P.any (fun x=>Nat.beq x m||(u&&Nat.beq x dm))
def fp (u:Bool) (d:Nat) (P:List Nat):List Nat→Nat→Option Nat
  | [],acc=>some acc
  | v::vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0||Nat.beq m d then fp u d P vs (Nat.add acc 1)
    else if avD u d P m then fp u d P vs acc
    else none
def g6 (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def gV (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:fB):Bool :=
  match fp u c.1 c.2.2.2 rest 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0||Nat.beq ma c.1
    if ka && !(ca||avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0||Nat.beq mb c.1
    if kb && !(cb||avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0||Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka&&ca then 1 else 0) (bif kb&&cb then 1 else 0)))
    if cz||avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca||avD u c.1 c.2.2.2 ma)&&(cb||avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem fH {u} {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) {v}
    (h:(Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d||avD u d P (Nat.land v d))=true) :
    e4 u bank (RF f v) :=
  ks dom hP (by simpa only [av,avD] using h)
theorem fI {u} {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),fp u d P l acc=some s0→
      (∀ v ∈ l,e4 u bank (RF f v))∧acc + hV d l=s0
  | [],acc,s0,h=>by
    simp only [fp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [hV,Nat.add_zero];exact h⟩
  | v::vs,acc,s0,h=>by
    unfold fp at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=fI dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact fH dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d then 1 else 0) (hV d vs))=s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=fI dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fH dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d then 1 else 0) (hV d vs))=s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem k5 {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:List Nat) :
    hV d l≤ga (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ff];exact Nat.add_le_add (jS dom v) ih
theorem gJ {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:List (ed Row)) :
    g6 d ka a + ga l≤ga (kept ka (RF f a) l):=by
  cases ka
  · simp only [g6,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (jS dom a) _
theorem jt (f:Row→Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((eR rest a b z ka kb).map e6).map (e5 f) =
      RF f z::kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def k6 (u:Bool) (_R:List Nat) (T:Nat) (c:fB):Prop :=
  ∃ (f:Row→Row) (roots:List Sig) (bank:List (ed Row)),(∀ r,bit (f r) (W c.1)=true)∧
    ¬e8 (e5 f (e6 (W T)))∧eg u (roots.map e6) c.2.2.1 bank∧PS u f bank c.2.2.2∧
    ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e5 f (e6 (W T)))→c.2.1≤p
theorem jE {u R T c k rest a b o ka kb} (hc:k6 u R T c) (ho:gR u o=true)
    (nd:(eR rest a b (nb o a b) ka kb).Nodup)
    (h:gV u k rest a b (nb o a b) ka kb c=true) :
    e7 u (W T) k (eR rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold gV at h
  cases hr0:fp u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=fI dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0||Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0||Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0||Nat.beq mz c.1
    have hka:ka=true→(ca||avD u c.1 c.2.2.2 ma)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(ca||avD u c.1 c.2.2.2 ma)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca||avD u c.1 c.2.2.2 ma))=false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb=true→(cb||avD u c.1 c.2.2.2 mb)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb||avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb||avD u c.1 c.2.2.2 mb))=false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka&&ca then 1 else 0) + (bif kb&&cb then 1 else 0))) =
        (hV c.1 rest + cn c.1 (nb o a b)) + (g6 c.1 ka a + g6 c.1 kb b):=by
      have e1:(bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl
      have e2:(bif ka&&ca then 1 else 0)=g6 c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb&&cb then 1 else 0)=g6 c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key:∃ q bank',eg u (roots.map e6) q bank'∧PS u f bank' c.2.2.2∧e4 u bank' (RF f (nb o a b))∧
        (∀ v,e4 u bank v→e4 u bank' v)∧
        k + q < c.2.1 + ((hV c.1 rest + cn c.1 (nb o a b)) + (g6 c.1 ka a + g6 c.1 kb b)):=by
      cases hz:cz||avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=jT o a b ho hr hP (fH dom hP ha') (fH dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,fH dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:gg u bank' (((eR rest a b (nb o a b) ka kb).map e6).map (e5 f)):=by
      rw [jt]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),e4 u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact fH dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact fH dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=gb f (hK run _ nd rfl) nc r1 supp lo
    rw [jt,ff] at bound
    have m1:=gJ dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=gJ dom kb b (rest.map (RF f))
    have m3:=k5 dom rest
    have m4:=jS dom (nb o a b)
    omega
def mC (u:Bool) (Z:List SD) (c:Nat × List (Nat × Nat × Nat)):fB :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,jf u (hX s.1 s.2.2.1) c.2)
theorem cG {u R T} {Z:List SD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,SP u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true):∀ c ∈ C.map (mC u Z),k6 u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (roots.map e6) (hX (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [gT dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=jD q.2 (eg.start (u:=u) (roots:=roots.map e6)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mC,Nat.zero_add] using b1,b2,lo⟩
def fF (vs:List Nat) (src dst r:Nat):Nat :=
  if tbF (eQ vs 0 r) src then Nat.lor (eQ vs 0 r) (Nat.pow 2 dst) else eQ vs 0 r
theorem jU (vs:List Nat) (src dst r:Nat) (hv:∀ v ∈ vs,v < 6) (hd:dst < 6) :
    fF vs src dst r < 64:=by
  have hq:eQ vs 0 r < 2 ^ 6:=hS vs 0 r (by decide) hv
  unfold fF
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem gW (vs:List Nat) (src dst r i:Nat) (hi:i≠dst) :
    (fF vs src dst r).testBit i=(eQ vs 0 r).testBit i:=by
  unfold fF
  split_ifs
  · rw [ey]
    have hp:(Nat.pow 2 dst).testBit i=false:=by
      have htb:=fl dst i true
      simp only [↓reduceIte,Bool.true_and,decide_eq_false hi] at htb
      exact htb
    rw [hp,Bool.or_false]
  · rfl
theorem gX (vs:List Nat) (src dst r:Nat) (hd:dst ∉ vs) :
    (fF vs src dst r).testBit dst=(eQ vs 0 r).testBit src:=by
  have h0:(eQ vs 0 r).testBit dst=false:=by
    rw [eS vs 0 r dst hd];exact Nat.zero_testBit dst
  unfold fF
  rw [gP]
  cases hb:(eQ vs 0 r).testBit src
  · simp only [Bool.false_eq_true,↓reduceIte,h0]
  · simp only [↓reduceIte,ey]
    change ((eQ vs 0 r).testBit dst||(2 ^ dst).testBit dst)=true
    rw [h0,Bool.false_or,Nat.testBit_two_pow_self]
def gl (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat)
    (src dst:Nat) (flip:Bool):Bool :=
  (!flip||u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i=>Nat.blt i 6&&(vs.contains i||i == dst)) &&
  vs.all (fun v=>R.contains v) &&
  gk vs &&
  (List.range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j) &&
  (List.range 64).all (fun r=>let q:=fF vs src dst r;tbF d q&&((tbF T q ^^ flip) == tbF G r))
theorem mEq {u R T E R' E' G d L vs src dst flip} (_hB:bOK T R E=true) (hB':bOK G R' E'=true)
    (hL:Lw u R' G L) (h:gl u R T R' G d vs src dst flip=true):SP u R T (d,L,vs,flip):=by
  have b':=eI hB'
  simp only [gl,gP,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq,decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu,hdst⟩,hsrc⟩,hndst⟩,hR⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6:∀ v ∈ vs,v < 6:=fun v hv'=>(hR v (hvs v hv')).1
  have nd_vs:vs.Nodup:=gI hnd
  let f:Row→Row:=fun r=>⟨fF vs src dst r.val,jU vs src dst r.val hv6 hdst⟩
  have fe (r:Row) (a:Nat):bit (f r) (W a)=a.testBit (f r).val:=ea _ _
  have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
  have hav:∀ a ∈ ex R,e4 u ((ex R').map e6) (e5 f (e6 a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hi6,hid⟩:=hR i hi
    by_cases hiv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj6,hjR'⟩:=hR' j hj
      have hneq:vs[j]≠dst:=fun e=>hndst (e ▸ List.getElem_mem hj)
      have e:e5 f (e6 (W (xN vs[j])))=e6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j]))=bit r (W (xN j))
        rw [fe,ea,fh ⟨vs[j],hi6⟩ (f r),fh ⟨j,hj6⟩ r]
        change (fF vs src dst r.val).testBit vs[j]=r.val.testBit j
        rw [gW vs src dst r.val vs[j] hneq]
        exact fm vs 0 r.val j hj nd_vs (fun _ _=>Nat.zero_testBit _)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst:i=dst:=by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js,hjs,hs_eq⟩:=List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6,hjsR'⟩:=hR' js hjs
      have e:e5 f (e6 (W (xN i)))=e6 (W (xN js)):=by
        funext r
        change bit (f r) (W (xN i))=bit r (W (xN js))
        rw [fe,ea,fh ⟨i,hi6⟩ (f r),fh ⟨js,hjs6⟩ r]
        change (fF vs src dst r.val).testBit i=r.val.testBit js
        rw [hidst,gX vs src dst r.val hndst,← hs_eq]
        exact fm vs 0 r.val js hjs nd_vs (fun _ _=>Nat.zero_testBit _)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f,ex R',hdom,hav,?_,?_⟩,fun v hv'=>hvs v hv'⟩
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact eC b'.2.2.2.2.2
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs];exact fun hc=>eC b'.2.2.2.2.2 (by rw [← inv_inv' (e6 (W G))];exact eL hc)
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact hL
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=fg hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def eN (f:Row→Row) (a:Sig):=eX fun r=>bit (f r) a
theorem eE (f:Row→Row) (a:Sig) (r:Row):bit r (eN f a)=bit (f r) a:=eH _ _
theorem jg (f:Row→Row) (d:Nat) (a b:Sig):eN f (bin d a b)=bin d (eN f a) (eN f b):=by
  apply eA;intro r;simp only [eE,f6]
theorem jh (f:Row→Row) (onto:Function.Surjective f):Function.Injective (eN f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b
  rw [eE,eE,hr] at he
  exact he
theorem g1 (f:Row→Row):eN f zero=zero∧eN f one=one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (eE f zero ⟨j,hj⟩).trans ((eB _).trans (eB ⟨j,hj⟩).symm)
  · exact (eE f one ⟨j,hj⟩).trans ((eK _).trans (eK ⟨j,hj⟩).symm)
theorem hY {u T k S} (h:es u T k S) (f:Row→Row) (onto:Function.Surjective f) :
    es u (eN f T) k (S.image (eN f)):=by
  have inj:=jh f onto
  obtain ⟨fz,fo⟩:=g1 f
  have pp (v) (p:ei v):ei (eN f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using es.ind with
  | stop hp=>simp only [Finset.image_singleton];exact es.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:eN f (bin d a b) ∉ (insert a (insert b U)).image (eN f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,jg] at fresh ih ⊢
    exact es.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat→Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM:Nat→Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM:Nat→Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM:Nat→Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def fi (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i)<<<shM i)) (Nat.land v (loM i)>>>shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def gK (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val=true∧(sig i r).val=r.val∧(decide (shM i≤r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i + r.val)=false)∨
  ((keM i).testBit r.val=false∧shM i≤r.val∧(sig i r).val=r.val - shM i∧(hiM i).testBit (r.val - shM i)=true∧(loM i).testBit (shM i + r.val)=false)∨
  ((keM i).testBit r.val=false∧(sig i r).val=shM i + r.val∧(decide (shM i≤r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i + r.val)=true)
theorem fJ:∀ (i:Fin 5) (r:Row),gK i.val r∧sig i.val (sig i.val r)=r:=by
  unfold gK;decide +kernel
theorem gf (i:Nat) (hi:i < 5) (v:Nat):W (fi i v)=eN (sig i) (W v):=by
  apply eA;intro r;rw [ea,eE,ea]
  have e:(fi i v).testBit r.val=(((v.testBit r.val&&(keM i).testBit r.val) ||
      (decide (shM i≤r.val)&&(v.testBit (r.val - shM i)&&(hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val)&&(loM i).testBit (shM i + r.val))):=by
    have s1:((Nat.land v (hiM i)<<<shM i).testBit r.val) =
        (decide (shM i≤r.val)&&(Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2:((Nat.land v (loM i)>>>shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold fi;rw [ey,ey,s1,s2,ee,ee,ee]
  rw [e]
  rcases (fJ ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val=r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i≤r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val=r.val - shM i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val=shM i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i≤r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def eT (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>fi i v) v
theorem gL:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (eT l a)=W (eT l b)→W a=W b
  | [],_,_,_,h=>h
  | i::l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (fi i a)=W (fi i b):=gL l hl' h
    rw [gf i hi a,gf i hi b] at e
    apply eA;intro r
    have e':=congrArg (bit (sig i r)) e
    rw [eE,eE,(fJ ⟨i,hi⟩ r).2] at e'
    exact e'
def j0 (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5)&&Nat.beq (eT l T) T
theorem ji {u T k} (l:List Nat) (hT:j0 T l=true) (s:List Nat)
    (h:e7 u (W T) k ((s.map (eT l)).map W).toFinset):e7 u (W T) k (s.map W).toFinset:=by
  simp only [j0,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:e7 u (W (eT l T)) k ((s.map (eT l)).map W).toFinset),
      e7 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (eT []))=s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':e7 u (W (fi i T)) k ((s.map (fi i)).map W).toFinset:=by
        apply ih hl' (fi i T) (s.map (fi i))
        have e1:(s.map (fi i)).map (eT l)=s.map (eT (i::l)):=by rw [List.map_map];rfl
        have e2:eT l (fi i T)=eT (i::l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(fJ ⟨i,hi⟩ r).2⟩
      have r2:=hY run (sig i) onto
      rw [← gf i hi T] at r2
      apply hs' k' hk
      have e:((s.map (fi i)).map W).toFinset=(s.map W).toFinset.image (eN (sig i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,gf i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Unit
def mK (_:KwD):KwM:=()
def k7 (_:Nat) (_:KwD):Bool:=false
def jV (_:List Nat) (_:KwM):Bool:=false
theorem jW {T k:Nat} {l:List Nat} (_nd:(l.map W).Nodup) (_size:l.length=k + 1) (_lt:∀ x ∈ l,x < 2 ^ 64) (q:KwD)
    (hT:k7 T q=true) (_h:jV l (mK q)=true):e7 false (W T) k (l.map W).toFinset:=by
  cases hT
def oL:List Nat→Nat
  | []=>0
  | x::xs=>Nat.add x (Nat.mul (oL xs) 1152921504606846976)
theorem fC (x y:Nat) (h:x&&&y=0):x + y=x^^^y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x=0
    · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0=false∨y.testBit 0=false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x&&&y) / 2=(x / 2)&&&(y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x^^^y) / 2=x / 2^^^y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2=0∨x % 2=1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2=0∨y % 2=1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x^^^y) % 2=(x + y) % 2:=by
        have hb:(x^^^y).testBit 0=(x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have:(x^^^y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have:(x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc:(x + y) / 2=x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x^^^y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem gm (a b:Nat):b - (a&&&b)=(a&&&b)^^^b:=by
  have h0:(a&&&b)&&&((a&&&b)^^^b)=0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a&&&b)^^^((a&&&b)^^^b)=b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=fC (a&&&b) ((a&&&b)^^^b) h0
  rw [h1] at hadd
  omega
theorem f9 {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem eU (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i && !(b.testBit i)):=by
  change (a - (a&&&b)).testBit i=_
  rw [Nat.and_comm a b]
  have he:=gm b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem g7 {K v:Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem gY {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v=v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [ee,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem g8 {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← gY hv]
  rw [eU,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem eW {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1)=false) :
    ∃ idx < K,m.testBit idx=false:=by
  by_contra h
  have hm_eq:m=2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq;intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt:idx < K
    · simp only [hlt,decide_true]
      cases hb:m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def ew (N:Nat):Nat→Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (ew N m) (Nat.pow 2 N))
theorem fP (N:Nat):∀ (m x:Nat),x < 2 ^ N→Nat.mul x (ew N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [ew,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=fP N m x hx
    change x * (1 + ew N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (ew N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * ew N m + 1≤2 ^ (m * N):=ih
    calc x + ew N m * x * 2 ^ N < 2 ^ N + ew N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _=ew N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _=(x * ew N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (ew N m) x,Nat.add_mul,Nat.one_mul]
      _≤2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _=2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem fQ (N:Nat):∀ (m x:Nat),x < 2 ^ N→∀ i j,i < m→j < N→
    (Nat.mul x (ew N m)).testBit (i * N + j)=x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (ew N (m + 1))=2 ^ N * Nat.mul x (ew N m) + x:=by
      change x * (1 + ew N m * 2 ^ N)=_
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (ew N m)]
      rw [Nat.mul_comm (ew N m) x,Nat.mul_comm (x * ew N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N≤Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact fQ N m x hx i' j (by omega) hj
def eO (blkM pow2N:Nat) (w:Nat):List Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then blkM else 0) (Nat.mul (eO blkM pow2N w ms) pow2N)
theorem j1 (N w:Nat):∀ P:List Nat,
    eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,eO,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p::ps=>by
    have ih:=j1 N w ps
    simp only [List.map_cons,eO,List.length_cons,Nat.succ_mul,f8]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem j2 (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j)=w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p::ps,i,j,hi,hj=>by
    simp only [List.map_cons,eO,ey,f8]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j=false:=by
        change (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j=false
        rw [show eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))<<<N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp only [show ¬(j≥N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j=true
        rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j)=false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j)=_
      rw [show eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))<<<N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j≥N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i' * N + N + j - N=i' * N + j:=by omega
      rw [hsub]
      exact j2 N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ef (w:Nat):List Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then 1 else 0) (Nat.mul (ef w ms) 2)
theorem ft (w:Nat):∀ Q:List Nat,ef w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ef,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q::qs=>by
    have ih:=ft w qs
    simp only [List.map_cons,ef,List.length_cons,Nat.pow_succ,f8]
    change ((bif w.testBit q then 1 else 0)|||(ef w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2=2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem g9 (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (ef w (Q.map (Nat.pow 2))).testBit j=w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q::qs,j,hj=>by
    simp only [List.map_cons,ef,ey,f8]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ef w (qs.map (Nat.pow 2))) 2).testBit 0=false:=by
        change (ef w (qs.map (Nat.pow 2)) * 2).testBit 0=false
        rw [show ef w (qs.map (Nat.pow 2)) * 2=ef w (qs.map (Nat.pow 2))<<<1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1)=false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (ef w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1)=_
      rw [show ef w (qs.map (Nat.pow 2)) * 2=ef w (qs.map (Nat.pow 2))<<<1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1≥1)=true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact g9 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem gn {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q))=true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1)=false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j)=false→
      if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true) :
    e7 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=eW hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length=0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j=idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=fA run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ea];exact hpi.2) (by rw [ea];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ea] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=eY run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ea,ea,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [ea,ea];exact hw0 x hx
def go:Nat→List α→List α→List (List α)
  | _,acc,[]=>bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x::xs=>acc.reverse::go 15 [x] xs
  | n + 1,acc,x::xs=>go n (x::acc) xs
def t16 (l:List α):List (List α):=go 16 [] l
theorem jF {l:List α} : ∀ {k:Nat} {acc:List α} {b:List α} {x : α},
    b ∈ go k acc l→x ∈ b→x ∈ acc∨x ∈ l:=by
  induction l with
  | nil =>
    intro k acc b x hb hx;unfold go at hb
    cases he:acc.isEmpty
    · rw [he,Bool.cond_false,List.mem_singleton] at hb;subst hb;exact Or.inl (List.mem_reverse.mp hx)
    · rw [he,Bool.cond_true] at hb;cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold go at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h;subst h;exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold go at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem jG {l b:List α} {x : α} (hb:b ∈ t16 l) (hx:x ∈ b):x ∈ l:=by
  rcases jF hb hx with h | h
  · cases h
  · exact h
def fR (cs:List (List α)) (i:Nat):Option α :=
  match nth cs (Nat.div i 16) with
  | some blk=>nth blk (Nat.mod i 16)
  | none=>none
theorem g2 {l:List α} {i:Nat} {x : α} (h:fR (t16 l) i=some x):x ∈ l:=by
  unfold fR at h
  cases hb:nth (t16 l) (Nat.div i 16) with
  | none=>rw [hb] at h;cases h
  | some blk=>rw [hb] at h;exact jG (gd hb) (gd h)
abbrev Tb:=List fB × List KwD × List (List Nat) × List Nat × List Nat
def Tb.cuts (t:Tb):List fB:=t.1
def Tb.kws (t:Tb):List KwD:=t.2.1
def Tb.perms (t:Tb):List (List Nat):=t.2.2.1
def Tb.mts (t:Tb):List Nat:=t.2.2.2.1
def Tb.xts (t:Tb):List Nat:=t.2.2.2.2
def gZ (u:Bool) (k n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match fR cuts i with
    | some c=>gV u k rest a b z ka kb c
    | none=>false)
  else bif Nat.blt i n1 then
    if !u&&Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match fR kwms (Nat.sub i n0) with
      | some q=>jV (ez rest a b z ka kb) q
      | none=>false
    else false
  else
    let d:=Nat.sub i n1
    match nth perms (Nat.div d nl),fR nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=ez rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>f1 w s) else kd.all (fun w=>f1 (eT l w) s))
    | _,_=>false
def en:List (Nat × Nat × Nat × Nat)→List Nat
  | []=>[0]
  | (_,_,_,kw)::ws=>match en ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def fS (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h::hs'=>if gZ u k n0 n1 nl cuts kwms perms nx (prefWs++bsWs) a b z ka kb h then some hs' else none
    | []=>none
def eo (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor kRest kz
  match fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>none
  | some hs1 =>
  match fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none=>none
  | some hs2 =>
  match fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none=>none
  | some hs3 =>
  fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def eV (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0||Nat.beq z0 full||f1 z0 s then some hs
      else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0||Nat.beq z1 full||f1 z1 s then some hs1
      else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0||Nat.beq z2 full||f1 z2 s then some hs2
      else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0||Nat.beq z3 full||f1 z3 s then some hs3
    else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0||Nat.beq z0 full||f1 z0 s then some hs
      else eo false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0||Nat.beq z1 full||f1 z1 s then some hs1
    else eo false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def jj (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM)::bs,_::bsWs,_::sfs,prefK,hs =>
    let sfAfter:=match sfs with | x::_=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs'=>jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b::prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def jH (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM)::as,_::asWs,_::sfs,prefK,hs =>
    match jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs'=>jH u allM k rlen n0 n1 nl cuts kwms perms nx s (a::prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def kt (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=eO blkM pow2N w PM
  let vw:=Nat.mul (ef w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def k8 (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s hs:List Nat):Option (List Nat) :=
  if !(asc s && !(f1 T s)) then none
  else
    let winfo:=s.map (kt u blkM pow2N repM allM PM QM)
    jH u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (en winfo) 0 hs
def fw (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:List (List fB)) (kwms:List (List KwM)) (perms:List (List Nat)) (nx:List (List (List Nat))) :
    List (List Nat)→List Nat→Bool
  | [],_=>true
  | s::ss,hs =>
    match k8 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs'=>fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TP (u:Bool) (R:List Nat) (T:Nat) (t:Tb):Prop :=
  (∀ c ∈ t.cuts,k6 u R T c)∧t.kws.all (k7 T)=true∧t.perms.all (j0 T)=true∧
  t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n))=true
def gp (T:Nat) (t:Tb):Bool :=
  t.kws.all (k7 T)&&t.perms.all (j0 T) &&
  t.mts.all (fun p=>Nat.blt p 64&&tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mTP {u R T t} (hc:∀ c ∈ t.cuts,k6 u R T c) (h:gp T t=true):TP u R T t:=by
  simp only [gp,gP,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem jk {u R T t k next o rest a b ja jb i} (ht:TP u R T t)
    (hn:∀ s ∈ next,e7 u (W T) k (s.map W).toFinset)
    (ho4:gR u o=true) (nk:(eR rest a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ ez rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:gZ u k t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) rest a b (nb o a b) ja jb i=true) :
    e7 u (W T) k (eR rest a b (nb o a b) ja jb).toFinset:=by
  unfold gZ at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2:Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1] at hi;exact Bool.noConfusion hi
      | some l =>
        cases hn1:fR (t16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩:=hi
          have hall:∀ x ∈ ez rest a b (nb o a b) ja jb,f1 (eT l x) s=true:=by
            cases hel:l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0:l=[]:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
              subst hl0;exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (gd hp1)
          have hlt5:∀ j ∈ l,j < 5:=by
            simp only [j0,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
          rw [← fG]
          apply ji l hsym
          have hsub:(((ez rest a b (nb o a b) ja jb).map (eT l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp:(((ez rest a b (nb o a b) ja jb).map (eT l)).map W).Nodup:=by
            have hgen:∀ kr:List Nat,(kr.map W).Nodup→((kr.map (eT l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil=>intro _;exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,gL l hlt5 he⟩
            exact hgen _ (gH nk)
          have hcard:(s.map W).toFinset.card≤(((ez rest a b (nb o a b) ja jb).map (eT l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (g2 hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu:(!u&&Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k)=true
      · simp only [hkwu,ite_true] at hi
        cases hg:fR (t16 (t.kws.map mK)) (Nat.sub i t.cuts.length) with
        | none=>rw [hg] at hi;exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← fG]
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (g2 hg)
          have hqok:k7 T q=true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen':(ez rest a b (nb o a b) ja jb).length=k + 1:=by
            rw [gj]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact jW (gH nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi;exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg:fR (t16 t.cuts) i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact jE (ht.1 q (g2 hg)) ho4 nk hi
def fT (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.2 < 2 ^ (P.length * Q.length)∧
  x.1 < 2 ^ 64∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i]∧
    x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j]))∧
    x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def e9 (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length)∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j)=false→
    if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem gq (u:Bool) (P Q:List Nat):e9 u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem em {u P Q m1 m2 l1 l2} (h1:e9 u P Q m1 l1) (h2:e9 u P Q m2 l2) :
    e9 u P Q (Nat.lor m1 m2) (l1++l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [ey,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem eP {u P Q x} (hx:fT u P Q x):e9 u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem k9 (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ef w (Q.map (Nat.pow 2))) (ew Q.length P.length)
    let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    fT u P Q (w,eO (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (eO (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (eO (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ef w (Q.map (Nat.pow 2))) (ew N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=j1 N w P
  have hvw:vw < 2 ^ (M * N):=fP N M (ef w (Q.map (Nat.pow 2))) (ft w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1=2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact g7
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=j2 N w P i j hi hj
  have etv:vw.testBit (i * N + j)=w.testBit Q[j]:=by
    rw [fQ N M (ef w (Q.map (Nat.pow 2))) (ft w Q) i j hi hj,g9 w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _=(i + 1) * N:=by rw [Nat.succ_mul]
      _≤M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,g8 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,ee,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,fr,etu,etv']
    simp only [↓reduceIte]
theorem gM (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,fT u P Q x)→
    e9 u P Q ((en ws).headD 0) (ws.map Prod.fst)
  | [],_=>gq u P Q
  | x::xs,hxs=>by
    have ih:=gM u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=eP (hxs x (List.mem_cons_self ..))
    unfold en
    cases hs:en xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0=x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [ey,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact em hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using em hx ih
theorem gr {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u=true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    e9 u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem h6 {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j)=z.testBit P[i]∧vz.testBit (i * Q.length + j)=z.testBit Q[j]) :
    e9 u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ g7
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _=(i + 1) * Q.length:=by rw [Nat.succ_mul]
      _≤P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [ee,g8 hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [fr,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem eF (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest++z::kept ja a (kept jb b [])).map W).toFinset=(eR rest a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem fU {u:Bool} {R:List Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TP u R T0 t) (hn:∀ sx ∈ next,e7 u (W T0) k (sx.map W).toFinset)
    (ho4:gR u o=true) (nk:(eR (prefWs++bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ ez (prefWs++bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2=(prefWs++bsWs).length) (hfit:(prefWs++bsWs).length + (bl ja + bl jb)≤k)
    (hmc:e9 u t.mts t.xts m ((prefWs++bsWs)++extra))
    (hefin:(((prefWs++bsWs)++extra).map W).toFinset=(eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:fS u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs=some hs') :
    e7 u (W T0) k (eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold fS at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:gZ u k t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) (prefWs++bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact jk ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact gn ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem h7 {u:Bool} {R:List Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TP u R T0 t) (hn:∀ sx ∈ next,e7 u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:ej u o)
    (hperm:(a::b::(prefWs++bsWs)).Perm s)
    (hfit:(prefWs++bsWs).length + (bl ja + bl jb)≤k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:e9 u t.mts t.xts kRest (prefWs++bsWs))
    (hka:e9 u t.mts t.xts kaM [a]) (hkb:e9 u t.mts t.xts kbM [b])
    (hkz:e9 u t.mts t.xts kz [nb o a b])
    (hchk:eo u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs=some hs') :
    e7 u (W T0) k (eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:gR u o=true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [gR,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a::b::(prefWs++bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(eR (prefWs++bsWs) a b z ja jb).Nodup:=by
    have n1:=fv jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((prefWs++bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,fv ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a::b::(prefWs++bsWs)).map W:=by
      rcases fL hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases fL h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ ez (prefWs++bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases je hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold eo at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2=(prefWs++bsWs).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=t16 t.cuts
  set kwms:=t16 (t.kws.map mK)
  set nx:=t16 next
  set m0:=Nat.lor kRest kz
  cases h1:fS u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:fS u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:fS u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact fU ht hn opk nk sub rlen_eq hfit (em hkR hkz) (eF (prefWs++bsWs) a b z false false) hchk
        · exact fU ht hn opk nk sub rlen_eq hfit (by have h:=em (em hkR hkz) hkb;rwa [List.append_assoc] at h) (eF (prefWs++bsWs) a b z false true) h3
        · exact fU ht hn opk nk sub rlen_eq hfit (by have h:=em (em hkR hkz) hka;rwa [List.append_assoc] at h) (eF (prefWs++bsWs) a b z true false) h2
        · exact fU ht hn opk nk sub rlen_eq hfit (by have h:=em (em hkR hkz) (em hka hkb);rwa [List.append_assoc] at h) (eF (prefWs++bsWs) a b z true true) h1
theorem j3 {u:Bool} {R:List Nat} {T:Nat} {t:Tb} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TP u R T t) (hn:∀ sx ∈ next,e7 u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:ej u o)
    (hperm:(a::b::(prefWs++bsWs)).Perm s) (hfit:(prefWs++bsWs).length + (bl ja + bl jb)≤k)
    (ha:fT u t.mts t.xts (a,ua,va,kaM)) (hb:fT u t.mts t.xts (b,ub,vb,kbM))
    (hkR:e9 u t.mts t.xts kRest (prefWs++bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b)≠zero) (hnot1:W (nb o a b)≠one)
    (hpk:eV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs=some hs_out) :
    e7 u (W T) k (eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    h7 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (eP ha) (eP hb) (kz:=kz) hkz (hs:=hs1) (hs':=hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold eV at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s then some hs
        else eo false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o=0∨o=1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=eJ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=gr (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [ee,ee,ey,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ee,ee];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=eJ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||f1 (Nat.lor a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=gr (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [ee,ey,ee,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [ey,ey];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s then some hs
        else eo true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||f1 (Nat.lor a b) s then some hs1
          else eo true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0||Nat.beq (Nat.xor a (Nat.land a b)) full||f1 (Nat.xor a (Nat.land a b)) s then some hs2
            else eo true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o=0∨o=1∨o=2∨o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=h6 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.land a b).testBit _∧_=(Nat.land a b).testBit _
              rw [ee,ee];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||f1 (Nat.lor a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=h6 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.lor a b).testBit _∧_=(Nat.lor a b).testBit _
              rw [ey,ey];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0||Nat.beq (Nat.xor a (Nat.land a b)) full||f1 (Nat.xor a (Nat.land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=h6 (u:=true) (z:=nb 2 a b) (@f9 ua ub _ ha.1) (@f9 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [eU,eU,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.xor a (Nat.land a b)).testBit _∧_=(Nat.xor a (Nat.land a b)).testBit _
              rw [fr,ee,fr,ee]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0||Nat.beq (Nat.xor b (Nat.land a b)) full||f1 (Nat.xor b (Nat.land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=h6 (u:=true) (z:=nb 3 a b) (@f9 ub ua _ hb.1) (@f9 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [eU,eU,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _=(Nat.xor b (Nat.land a b)).testBit _∧_=(Nat.xor b (Nat.land a b)).testBit _
              rw [fr,ee,fr,ee]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem ju {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List fB)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ w ∈ ws,∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
      (w.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
      e9 u P Q kRest (pW++bW)∧
      eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs'=some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:fT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,fT u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=gM u P Q tl htl
      unfold jj at hgo
      cases hst:en tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold en;cases en tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:en (hd::tl)=(Nat.lor hd.2.2.2 sf)::sf::sfs:=by
          unfold en;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:e9 u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=em hkP hsf_cov
        cases hpk_eq:eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP':e9 u P Q (Nat.lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=em (eP hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1::prefWs) tl tlWs (en tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1::prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem kc {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List fB)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jH u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1→
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1::y.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
        e9 u P Q kRest (pW++bW)∧
        eV u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r)∨
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (y.1::x.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
        e9 u P Q kRest (pW++bW)∧
        eV u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs'=some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:fT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ z ∈ tl,fT u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold jH at hgo
      cases hst:en tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold en;cases en tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:en (hd::tl)=(Nat.lor hd.2.2.2 sf)::sf::sfs:=by
          unfold en;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:jj u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf::sfs) prefK hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:jj u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (en tl) prefK hs=some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ju tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ju tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP':e9 u P Q (Nat.lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=em (eP hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':jH u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1::prefWs) tl tlWs (en tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1::prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1::prefWs)++tl.map Prod.fst).Perm (prefWs++(hd::tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem ko {u R T E t k next s hs hs_out} (hB:bOK T R E=true) (ht:TP u R T t)
    (hn:∀ sx ∈ next,e7 u (W T) k (sx.map W).toFinset)
    (h:k8 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ew t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) s hs=some hs_out) :
    e7 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=eI hB
  unfold k8 at h
  dsimp only at h
  cases hpre:asc s && !(f1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=jC ha
    have lt:=(jQ ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ki (lt x hx) b.1 e;subst this
      have:f1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let winfo:=s.map (kt u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ew t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:winfo.map Prod.fst=s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ winfo,fT u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact k9 u t.mts t.xts (lt w hw)
    apply jB ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a≠c:=fun h=>hab (by rw [h])
    have ha_ex:∃ xa ∈ winfo,xa.1=a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex:∃ xc ∈ winfo,xc.1=c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1≠xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1=2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':jH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
        s [] winfo s (en winfo) 0 hs=some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=kc winfo s [] 0 hs hs_out hfst.symm hwinfo (gq u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        fT u t.mts t.xts (p1,u1,v1,k1)→fT u t.mts t.xts (p2,u2,v2,k2)→
        (p1::p2::(pW++bW)).Perm s→
        e9 u t.mts t.xts kRest (pW++bW)→
        eV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs'=some hs_r→
        ej u o→W (nb o p1 p2)=bin d (W a) (W c)→
        ((pW++bW).length + (bl ja + bl jb)≤k)→
        e7 u (W T) k (eR (pW++bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact j3 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW++bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW++bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW++bW).length + (bl ka + bl kb)≤k:=by
        have h:=hlen;unfold eD at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (jO d a c) fits
      have e:(eD (s.map W) (W a) (W c) d ka kb).toFinset=(eR (pW++bW) a c (nb d a c) ka kb).toFinset:=by
        unfold eD eR;rw [jO];ext v;cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW++bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW++bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW++bW).length + (bl kb + bl ka)≤k:=by
        have h:=hlen;unfold eD at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=jx hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [jO];exact (hD hd _ _).symm) fits
      have e:(eD (s.map W) (W a) (W c) d ka kb).toFinset=(eR (pW++bW) c a (nb (fX d) c a) kb ka).toFinset:=by
        unfold eD eR;rw [jO,hD hd];ext v;cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem fV {u R T E t k next} (hB:bOK T R E=true) (ht:TP u R T t)
    (hn:∀ sx ∈ next,e7 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    fw u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ew t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) Ws hs=true→
    LN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s::ss,hs,hl,st,hst=>by
    unfold fw at hl
    cases h1:k8 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ew t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ko hB ht hn h1
      · exact fV hB ht hn ss hs' hl st hst
def jX (t:Tb) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length&&Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ew t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2))&&(QM == t.xts.map (Nat.pow 2))
def DC (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tb)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:List (List fB)) (kwms:List (List KwM)):Prop :=
  bOK T R E=true∧TP u R T t∧
  n0=t.cuts.length∧n1=t.cuts.length + t.kws.length∧
  M=t.mts.length∧N=t.xts.length∧
  pow2N=Nat.pow 2 t.xts.length∧
  blkM=Nat.sub (Nat.pow 2 t.xts.length) 1∧
  repM=ew t.xts.length t.mts.length∧
  allM=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1∧
  PM=t.mts.map (Nat.pow 2)∧QM=t.xts.map (Nat.pow 2)∧
  cuts=t16 t.cuts∧kwms=t16 (t.kws.map mK)
theorem mDC {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB:bOK T R E=true) (ht:TP u R T t)
    (hc:jX t n0 n1 blkM M N pow2N repM allM PM QM=true) :
    DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM (t16 t.cuts) (t16 (t.kws.map mK)):=by
  simp only [jX,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,rfl,rfl⟩
theorem lSF {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LN u T k next) (hnl:nl=next.length) (hnx:nx=t16 next)
    (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
    LN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact fV hB ht hI Wpart hs h
def jl (cs:List (List Nat)) (i:Nat):Nat :=
  match fR cs i with | some v=>v | none=>0
def kp:Nat→Nat→List Nat→List Nat
  | 0,_,a=>a
  | k + 1,w,a=>kp k (Nat.div w 16) (Nat.mod w 16::a)
def uWs (lk:Nat):List Nat→List Nat
  | []=>[]
  | [w]=>kp lk w []
  | w::ws=>kp 128 w (uWs lk ws)
def h8 (v:Nat):Nat→List Nat→List Nat
  | 0,acc=>acc
  | n + 1,acc=>h8 v n (v::acc)
def fW (pal:List (List Nat)) (prev:Nat):Nat→List Nat→List Nat→List Nat
  | 0,_,acc=>acc.reverse
  | _ + 1,[],acc=>acc.reverse
  | n + 1,b::bs,acc =>
    if Nat.blt b 11 then
      let h:=jl pal b
      fW pal h n bs (h::acc)
    else if Nat.blt b 14 then
      match bs with
      | x::rest =>
        let h:=jl pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        fW pal h n rest (h::acc)
      | []=>acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r::rest =>
        if Nat.beq r 15 then
          match rest with
          | r0::r1::rest2 =>
            fW pal prev n rest2 (h8 prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _=>acc.reverse
        else fW pal prev n rest (h8 prev (Nat.add r 2) acc)
      | []=>acc.reverse
    else
      match bs with
      | a::rest =>
        if Nat.blt a 13 then
          match rest with
          | b2::rest2 =>
            let h:=jl pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            fW pal h n rest2 (h::acc)
          | []=>acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0::n1::n2::rest2 =>
            let h:=Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            fW pal h n rest2 (h::acc)
          | _=>acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0::n1::n2::n3::rest2 =>
            let h:=Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            fW pal h n rest2 (h::acc)
          | _=>acc.reverse
        else
          match rest with
          | n0::n1::n2::n3::n4::n5::rest2 =>
            let h:=Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            fW pal h n rest2 (h::acc)
          | _=>acc.reverse
      | []=>acc.reverse
def dH (pal:List (List Nat)) (tokens lk:Nat) (ws:List Nat):List Nat :=
  fW pal 0 tokens (uWs lk ws) []
def fO (T:Nat) (x:Fin 6→Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def h9 (T:Nat):Nat:=if T.testBit 0 then T^^^full else T
def ec:List Sig:=ex [0,1,2,3,4,5]
def fc (r:Row) (i:Fin 6):Bool:=bit r (ec.getD i.val zero)
theorem kf:List.ofFn (fun i:Fin 6=>ec.getD i.val zero)=ec:=rfl
theorem kg (r:Row):List.ofFn (fc r)=ec.map (bit r):=by rw [← kf,List.map_ofFn];rfl
theorem jm:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0=true then 2 ^ 0 else 0) + (if p.val.testBit 1=true then 2 ^ 1 else 0) +
    (if p.val.testBit 2=true then 2 ^ 2 else 0) + (if p.val.testBit 3=true then 2 ^ 3 else 0) +
    (if p.val.testBit 4=true then 2 ^ 4 else 0) + (if p.val.testBit 5=true then 2 ^ 5 else 0)=p.val
  have hp:=p.isLt
  have hb:∀ (k:Nat),(if p.val.testBit k=true then 2 ^ k else 0)=(p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem gN (r:Row) (i:Fin 6):fc r i=r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (ea r (xN 0)).trans (fh 0 r)
  | ⟨1,_⟩=>exact (ea r (xN 1)).trans (fh 1 r)
  | ⟨2,_⟩=>exact (ea r (xN 2)).trans (fh 2 r)
  | ⟨3,_⟩=>exact (ea r (xN 3)).trans (fh 3 r)
  | ⟨4,_⟩=>exact (ea r (xN 4)).trans (fh 4 r)
  | ⟨5,_⟩=>exact (ea r (xN 5)).trans (fh 5 r)
theorem jI (r:Row):PEqualNP.MetaComplexity.tableIndex (fc r)=r.val:=by
  have he:fc r=fun i:Fin 6=>r.val.testBit i.val:=funext (gN r)
  rw [he];exact jm r
theorem j4 (T:Nat):∀ r:Row,bit r (W T)=fO T (fc r):=by
  intro r;rw [ea];simp only [fO,jI]
theorem jv (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((eZ C.gates ec).getD i zero)=(C.wires (List.ofFn (fc r))).getD i false:=by
  rw [← jN,gO _ _ _ (fun g hg=>(h g hg).1),kg];rfl
def jw (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hA (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    fc (jw b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [gN]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val=_
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1:(bif b1 then 2 else 0)=2 * a1:=by cases b1 <;> rfl
  have h2:(bif b2 then 4 else 0)=4 * a2:=by cases b2 <;> rfl
  have h3:(bif b3 then 8 else 0)=8 * a3:=by cases b3 <;> rfl
  have h4:(bif b4 then 16 else 0)=16 * a4:=by cases b4 <;> rfl
  have h5:(bif b5 then 32 else 0)=32 * a5:=by cases b5 <;> rfl
  have c0:a0≤1:=by cases b0 <;> decide
  have c1:a1≤1:=by cases b1 <;> decide
  have c2:a2≤1:=by cases b2 <;> decide
  have c3:a3≤1:=by cases b3 <;> decide
  have c4:a4≤1:=by cases b4 <;> decide
  have c5:a5≤1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0)=b0;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2=a0 by omega];cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0)=b1;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2=a1 by omega];cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0)=b2;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2=a2 by omega];cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0)=b3;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2=a3 by omega];cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0)=b4;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2=a4 by omega];cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0)=b5;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2=a5 by omega];cases b5 <;> rfl
theorem j5 (x:Fin 6→Bool) :
    fc (jw (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=by
  funext i;rw [hA]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem wOK {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((eZ C.gates ec).getD C.output zero == W T)=true) :
    ∀ x:Fin 6→Bool,C.eval (List.ofFn x)=fO T x:=by
  have heq':(eZ C.gates ec).getD C.output zero=W T:=eq_of_beq heq
  intro x
  rw [← j5 x]
  change (C.wires (List.ofFn (fc (jw (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false=_
  rw [← jv C h C.output (jw (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',j4]
theorem gu {T_raw:Nat} {E} (hB:bOK (if T_raw.testBit 0 then T_raw^^^full else T_raw) [0,1,2,3,4,5] E=true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u=false→∀ g ∈ C.gates,el g=false)
    (h0:T_raw.testBit 0=false∨u=true)
    (computes:∀ x:Fin 6→Bool,C.eval (List.ofFn x)=fO T_raw x) :
    ∃ k,k≤C.gates.countP (fun g => !el g)∧es u (W (if T_raw.testBit 0 then T_raw^^^full else T_raw)) k ec.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw^^^full else T_raw
  have b:=eI hB
  have goalEq:(eZ C.gates ec).getD C.output zero=W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:Row:=⟨j,hj⟩
    exact (jv C legal C.output r).trans ((computes (fc r)).trans (j4 T_raw r).symm)
  have hnorm:nrm u (W T_raw)=W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp=T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw)=false:=(ea 0 T_raw).trans hb0
      rw [ht,j6 hbw]
    · have hu:u=true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp=T_raw^^^full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw)=true:=(ea 0 T_raw).trans hb0
      rw [ht];unfold nrm;simp only [hbw,Bool.true_and,ite_true]
      apply eA;intro r;rw [fk,ea,ea]
      have hfr:full.testBit r.val=true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=fK (u:=u) (eZ C.gates ec) C.output
  unfold fy at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jZ (u:=u) C.gates ec legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ec at sub
  rw [jq b.2.2.2.1] at sub
  have eq:S=ec.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact fN run ec a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gw {u:Bool} {T L:Nat} {E} (hB:bOK T [0,1,2,3,4,5] E=true) (low:Lw u [0,1,2,3,4,5] T L) :
    ∀ k,k < L→¬es u (W T) k ec.toFinset:=by
  intro k small run
  have nd:ec.Nodup:=(eI hB).2.2.1
  have steps:=hK run ec nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=g5 (eC (eI hB).2.2.2.2.2) steps (ec.map e6) eg.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem jJ (g:Gate) (hg:g.op=GateOp.and∨g.op=GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false=true→b.getD i false=true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false)=true→
    g.op.eval (g.inputs.map fun i=>b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem eG (gs:List Gate) (hgs:∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or)
    (a b:List Bool) (hlen:a.length=b.length) (hle:∀ i,a.getD i false=true→b.getD i false=true) :
    ∀ i,(gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false=true→
    (gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false=true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg'=>hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j=a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact jJ g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma f5 (gs:List Gate)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (hno:∀ g ∈ gs,el g=false) :
    ∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [el,h,Bool.true_eq_false] at this
private lemma gc (gs:List Gate) (h:gs.countP el=1) :
    ∃ pre g post,gs=pre++g::post∧el g=true∧
      (∀ x ∈ pre,el x=false)∧(∀ x ∈ post,el x=false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:el g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g::pre,g',post,by rw [eq];rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h'=>False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP el=0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:el x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma fx (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length=a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma fj (p q:Nat) (hle:p&&&q=p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false=true→
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false=true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn];omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p&&&q).testBit i=p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma gx {wa wb:List Bool} {va vb:Bool} (hlen:wa.length=wb.length)
    (hle:∀ i,wa.getD i false=true→wb.getD i false=true) (hveq:va=vb) :
    ∀ i,(wa++[va]).getD i false=true→(wb++[vb]).getD i false=true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i=wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma fd (g:Gate) (hg:g.op=GateOp.not) {wa wb:List Bool}
    (hle:∀ i,wa.getD i false=true→wb.getD i false=true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false)=true→
      g.op.eval (g.inputs.map fun j=>wa.getD j false)=true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval];decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false=true:=by cases hq:wa.getD idx false;exact absurd hq hwt;rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma fq (gs:List Gate) :
    gs.countP el + gs.countP (fun q => !el q)=gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases el g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def kk (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1)&&T.testBit p2 && !(T.testBit p3)
theorem tS2 {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (h9 T) Tp=true)
    (hnm:kk T p0 p1 p2 p3=true)
    (hB:bOK Tp [0,1,2,3,4,5] E=true)
    (hf:Lw true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T^^^full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':bOK (if T.testBit 0 then T^^^full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [kk,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0&&&p1=p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1&&&p2=p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2&&&p3=p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have twoNots:2≤C.gates.countP el:=by
    by_contra hlt2
    have hle1:C.gates.countP el≤1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct];unfold fO;have:=jm ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP el) with h0 | hpos
    · have hno:∀ g ∈ C.gates,el g=false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false=true :=
        eG C.gates (f5 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (fj p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP el=1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=gc C.gates h1
      have lgpre:∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost:∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op=GateOp.not:=by cases hgo:g.op <;> simp only [el,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w++[q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit:∀ p:Nat,C.wires (x p)=post.foldl stepW (preW p++[gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01:∀ i,(preW p0).getD i false=true→(preW p1).getD i false=true :=
        eG pre (f5 pre lgpre hpre) (x p0) (x p1) rfl (fj p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false=true→(preW p2).getD i false=true :=
        eG pre (f5 pre lgpre hpre) (x p1) (x p2) rfl (fj p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false=true→(preW p3).getD i false=true :=
        eG pre (f5 pre lgpre hpre) (x p2) (x p3) rfl (fj p2 p3 h23)
      have l01:(preW p0).length=(preW p1).length:=by
        dsimp only [preW,stepW];rw [fx,fx];simp only [x,List.length_ofFn]
      have l23:(preW p2).length=(preW p3).length:=by
        dsimp only [preW,stepW];rw [fx,fx];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2=false:=by
          by_contra hv2t
          have h2t:gval p2=true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=fd g hgop hpre12 h2t
          change gval p1=true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3=false:=by
          by_contra hv3t
          have h3t:gval p3=true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=fd g hgop hpre23 h3t
          change gval p2=true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=gx l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false=true:=by
          rw [wsplit p3]
          apply eG post (f5 post lgpost hpost) (preW p2++[gval p2]) (preW p3++[gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3)=false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0=true:=fd g hgop hpre01 hv1
        have hstep01:=gx l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false=true:=by
          rw [wsplit p1]
          apply eG post (f5 post lgpost hpost) (preW p0++[gval p0]) (preW p1++[gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fq C.gates
  have lt:C.gates.countP (fun q => !el q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gu hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gw hB hf k (by omega) (hTpEq ▸ run)
def kl (T p0 p1:Nat):Bool :=
  Nat.blt p0 64&&Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tS1 {T Tp V p0 p1:Nat} {E} (hTp:Nat.beq (h9 T) Tp=true)
    (hnm:kl T p0 p1=true)
    (hB:bOK Tp [0,1,2,3,4,5] E=true)
    (hf:Lw true [0,1,2,3,4,5] Tp (V - 1))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T^^^full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':bOK (if T.testBit 0 then T^^^full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [kl,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0,hp1⟩,h01'⟩,ht0⟩,ht1⟩:=hnm
  have h01:p0&&&p1=p0:=Nat.eq_of_beq_eq_true h01'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have oneNot:1≤C.gates.countP el:=by
    by_contra hlt1
    have h0:C.gates.countP el=0:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct];unfold fO;have:=jm ⟨p,hp⟩;simp only at this;rw [this]
    have hno:∀ g ∈ C.gates,el g=false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw:(C.wires (x p1)).getD C.output false=true :=
      eG C.gates (f5 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (fj p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fq C.gates
  have lt:C.gates.countP (fun q => !el q) < V - 1:=by omega
  obtain ⟨k,hk,run⟩:=gu hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gw hB hf k (by omega) (hTpEq ▸ run)
theorem tS0 {T Tp V:Nat} {E} (hTp:Nat.beq (h9 T) Tp=true)
    (hB:bOK Tp [0,1,2,3,4,5] E=true)
    (hf:Lw true [0,1,2,3,4,5] Tp V)
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T^^^full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':bOK (if T.testBit 0 then T^^^full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have hsum:=fq C.gates
  have lt:C.gates.countP (fun q => !el q) < V:=by omega
  obtain ⟨k,hk,run⟩:=gu hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gw hB hf k (by omega) (hTpEq ▸ run)

theorem zN {P:SD→Prop}:∀ s∈([] : List SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:List SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xffff0000ffff0000
def y2:=0xcccccccccccccccc
def y3:=0xaaaaaaaaaaaaaaaa
def y4:=0xff00ff00ff00ff00
def y5:=0xffffffff00000000
def y6:=0xffffffffff00ff00
def y7:=0xff000000ff0000
def y8:=0x3333000033330000
def y9:=0xffffccccffffcccc
def ya:=0x5050505050505050
def yb:=0xeeeeeeeeeeeeeeee
def yc:=0xffccffccffccffcc
def yd:=0xffaaffaaffaaffaa
def ye:=0xffffffffffffff00
def yf:=0xffffff00ffffff00
def yg:=0xfff0fff0fff0fff0
def yh:=0xffffffffffff0000
def yi:=0xfcfcfcfcfcfcfcfc
def yj:=0xffff0000ff00
def yk:=0xfffff0f0fffff0f0
def yl:=0xccccffffccccffcc
def ym:=0xa0a0a0a0a0a0a0a
def yn:=0x3030303030303030
def yo:=0xfffffffffff0fff0
def yp:=0xa0a0a0a0a0a0a0a0
def yq:=0xfffffffff0f0f0f0
def yr:=0xf000f000f000f0
def yt:=0xfafafafafafafafa
def yu:=0xff00ff00ff0000
def yv:=0xccffccccccffcccc
def yw:=0x3333333333003300
def yx:=0xffaa0000ffaa0000
def yy:=0xffeeffeeffeeffee
def yz:=0xf0f00000f0f0
def yA:=0xff22ff22ff22ff22
def yB:=0xf0f00000f0f0000
def yC:=0xff00f000ff00f0
def yD:=0xf0f0f0f0f000f00
def yE:=0x33000000330000
def yF:=0xc0c0c0c0c0c0c0c
def yG:=0xaaaaa0a0aaaaa0a0
def yH:=0xe0e0e0e0e0e0e0e
def yI:=0xff30ff30ff30ff30
def yJ:=0xee00ee00ee00ee
def yK:=0x3333303033333030
def yL:=0x4444444444444444
def yM:=0xff00cc00ff00cc
def yN:=0xffffffffcccccccc
def yO:=0xff000000ff00
def yP:=0x5555505055555050
def yQ:=0xffff0000ff000000
def yR:=0xffffffffffccffcc
def yS:=0xf0fff0f0f0fff0f0
def yT:=0x5555000055550000
def yU:=0xf0f00000f0f00000
def yV:=0xcccc0000cccc
def yW:=0xaaaa0000aaaa
def yX:=0x3330333033303330
def yY:=0xf0f0c0c0f0f0c0c
def yZ:=0xffffaaaaffffaaaa
def y00:=0xff33ff00ff33ff00
def y01:=0xff00ff00000000
def y02:=0x2222222222222222
def y03:=0xffaa0000ffaa
def y04:=0xc0c0c0c0c0c0c0c0
def y05:=0xfff00000fff00000
def y06:=0xe0e0e0e0e0e0e0e0
def y07:=0xffff5050ffff5050
def y08:=0xfff00000fff0
def y09:=0x3333330033333300
def y0a:=0xf0a0f0a0f0a0f0a
def y0b:=0x8888aaaa8888aaaa
def y0c:=0xaaaa0000aaaa0000
def y0d:=0xfcfc0000fcfc
def y0e:=0x5544554455445544
def y0f:=0xffffff00ffff00
def y0g:=0xf5f5f0f0f5f5f0f0
def y0h:=0xf3f3f0f0f3f3f0f0
def y0i:=0xaeaeaeaeaeaeaeae
def y0j:=0x3333333333303330
def y0k:=0x3322332233223322
def y0l:=0xa0aaa0a0a0aaa0a0
def y0m:=0x5f5f00005f5f0000
def y0n:=0xcc00cc00cc00cc00
def y0o:=0xccccffeeccccffee
def y0p:=0xcc00cc00cc00cc
def y0q:=0xfffffcfcfffffcfc
def y0r:=0x5f5f5f5f5f005f00
def y0s:=0xaaffaaaaaaffaaaa
def y0t:=0xaa00aaaaaa00aaaa
def y0u:=0xaaaaaaaaaa00aa00
def y0v:=0xff00ff00f000f0
def y0w:=0xf000f000f000f00
def y0x:=0x5550555055505550
def y0y:=0xf0a0f0a0f0a0f0a0
def y0z:=0xf0f0c0c0f0f0c0c0
def y0A:=0xa2a2a0a0a2a2a0a0
def y0B:=0xa0a0f0f0a0a0f0f0
def y0C:=0xcccceeeecccceeee
def y0D:=0xffffffccffffffcc
def y0E:=0xf000f000f000f000
def y0F:=0xff50ff50ff50ff50
def y0G:=0xff00ffaaff00ffaa
def y0H:=4294967040
def y0I:=0x3333333333330000
def y0J:=0x5555555550505050
def y0K:=0xffff0000fff0
def y0L:=0xccccffffcc00ff00
def y0M:=0xffffa0a0ffffa0a0
def y0N:=0xeeee0000eeee
def y0O:=0xfefefefefefefefe
def y0P:=0x5555444455554444
def y0Q:=0x5055505050555050
def y0R:=0x5555555555005500
def y0S:=0xffffffffffffcccc
def y0T:=0x8888888888888888
def y0U:=0xaa00aa00aa00aa
def y0V:=0xccccc0c0ccccc0c0
def y0W:=0xff220000ff220000
def y0X:=0xf0e0f0e0f0e0f0e
def y0Y:=0xf000f0f0f000f0f0
def y0Z:=0xa0a0a0a0a0f0a0f0
def y10:=0xaaaa8888aaaa8888
def y11:=0xaf00af00af00af00
def y12:=0xff00aa00ff00aa
def y13:=0x3232323232323232
def y14:=0xff300000ff300000
def y15:=0xffee0000ffee0000
def y16:=0xafaf0000afaf0000
def y17:=0xa0ffa0a0a0ffa0a0
def y18:=0x3333000033000000
def y19:=0xf0f0fffff0f0fff0
def y1a:=0xf5f5f5f5f5f0f5f0
def y1b:=0xffaaff00ffaaff00
def y1c:=0xff0fff00ff0fff00
def y1d:=0xfffffff0fffffff0
def y1e:=0xf0f0f0f0c0c0c0c
def y1f:=0xf0f0f0f0f0f0000
def y1g:=0xfa00fa00fa00fa
def y1h:=0x5454545454545454
def y1i:=0xfffcfffcfffcfffc
def y1j:=0xff300000ff30
def y1k:=0xfffafffafffafffa
def y1l:=0xeeee0000eeee0000
def y1m:=16711920
def y1n:=0xffff0f0fffff0f00
def y1o:=0xaaaaffffaa00ff00
def y1p:=0x33003000330030
def y1q:=0xffff0000f0f0
def y1r:=0xff00ff00cc00cc
def y1s:=0xf0ff0f00f0ff0f0
def y1t:=0xffffffff00ff0000
def y1u:=0xf0f0f0f0f000f000
def y1v:=0xffffffffaaaaaaaa
def y1w:=0xfc00fc00fc00fc
def y1x:=0xafafaeaeafafaeae
def y1y:=0xfafa0000fafa
def y1z:=0xffffeeeeffffeeee
def y1A:=0xbabababababababa
def y1B:=0xff0eff0eff0eff0e
def y1C:=0xff220000ff22
def y1D:=0x30003000300030
def y1E:=0xcfcecfcecfcecfce
def y1F:=0xffffcc00ffffcc00
def y1G:=0xf0f03030f0f03030
def y1H:=0xffffccccff00cc00
def y1I:=0xcccc0000cccc00cc
def y1J:=4294954188
def y1K:=0xf300f000f300f0
def y1L:=0xf0fffff0f00ff00
def y1M:=0xb0b0b0b0b0b0b0b0
def y1N:=0xdcdcdcdcdcdcdcdc
def y1O:=0xf0c0f0c0f0c0f0c
def y1P:=0xae00ae00ae00ae
def y1Q:=0xff000f00ff000f00
def y1R:=0xffe0ffe0ffe0ffe0
def y1S:=0xffee0000ffee
def y1T:=0xcfcfcccccfcfcccc
def y1U:=0xff005000ff0050
def y1V:=0xff005000ff005000
def y1W:=0x4c4c5f5f4c4c5f4c
def y1X:=0xc0c0f0f0c0c0f0c0
def y1Y:=0xc0c0f0f0c0c0f0c
def y1Z:=0xff0aff0aff0aff0a
def y20:=0xccccffffccccff00
def y21:=0xf0f3f0f0f0f3f0f0
def y22:=0xff00ffffff00fff0
def y23:=0xaa000000aa0000
def y24:=0xffff0000ffcc
def y25:=0xaaaaffffaaaaffaa
def y26:=0xf0f00000f0f000f0
def y27:=0xffccffeeffccffee
def y28:=0xffcc0000ffcc0000
def y29:=0xf0f0f0f0f0f0f00
def y2a:=0xff00ffffff00ff00
def y2b:=0x5555555555505550
def y2c:=0xfffffffffffff0f0
def y2d:=4042322160
def y2e:=0x5500550055005500
def y2f:=0x8c8c8c8c8c8c8c8c
def y2g:=0xae00ae00ae00ae00
def y2h:=0xff00aa00ff00aa00
def y2i:=0x30f030f030f030f0
def y2j:=0xfe00fe00fe00fe
def y2k:=0xd000d000d000d0
def y2l:=0xeee0eee0eee0eee0
def y2m:=0xf020f020f020f020
def y2n:=0xf0e0f0e0f0e0f0e0
def y2o:=0x5000500050005000
def y2p:=0x5555550055555500
def y2q:=0x5f0000005f0000
def y2r:=0xffaacc88ffaacc88
def y2s:=0xffaa0000ffaa00aa
def y2t:=0x3333333333333300
def y2u:=0xaaaaaaa0aaaaaaa0
def y2v:=0xf0000000f0000
def y2w:=0xaaaa0000aaaa00aa
def y2x:=4008636142
def y2y:=4210752250
def y2z:=0xffffffff50505050
def y2A:=0xf0f0fffff000ff00
def y2B:=0xfafaf0f0fafaf0f0
def y2C:=0xf0f0fafaf0f0fafa
def y2D:=730144440490
def y2E:=0x3333333330303030
def y2F:=0xaaaaaaaaa0a0a0a0
def y2G:=0xf0f0f0f0f0c0f0c
def y2H:=0xbbbbaaaabbbbaaaa
def y2I:=0xf0f0f0f0f0f00000
def y2J:=0xaafaaafaaafaaafa
def y2K:=0xeaeaeaeaeaeaeaea
def y2L:=0xf4f4f4f4f4f4f4f4
def y2M:=0xff0cff0cff0cff0c
def y2N:=0xf0fcf0fcf0fcf0fc
def y2O:=0xfafac8c8fafac8c8
def y2P:=0xff00fff0ff00fff0
def y2Q:=0xffff3030ffff3030
def y2R:=0x1010101010101010
def y2S:=0xccfcccfcccfcccfc
def y2T:=0xfff000d0fff000d0
def y2U:=0xfff2fff2fff2fff2
def y2V:=0xf3f2f3f2f3f2f3f2
def y2W:=0xcceecceecceeccee
def y2X:=0xafafaf00afafaf00
def y2Y:=0xf0f0f000f0f0f0
def y2Z:=0xf0f0f000f0f0f000
def y30:=0xa2a2a0a0a2a2a0a2
def y31:=0x5f5f5f5f5f5f5f00
def y32:=0xa0a2a0a0a0a2a0a0
def y33:=0xfffaf0f0fffaf0f0
def y34:=0x55ffff0055ff00
def y35:=0xa0a0a0a0a0a0a0f0
def y36:=0x4444555544445544
def y37:=0xcccc0000ccff0000
def y38:=0xaa88aaaaaa88aaaa
def y39:=0xf3f3f3f3f3f0f3f0
def y3a:=0xff00a000ff00a0
def y3b:=0xafafafafaf00af00
def y3c:=0xcc88ffaacc88ffaa
def y3d:=56294136361728
def y3e:=0xffff3333ffff3300
def y3f:=0xf0f00000f0ff0000
def y3g:=0x5555555555555500
def y3h:=4294945450
def y3i:=0x3300332233003322
def y3j:=0xff00ff00ff00cc
def y3k:=0xff88ffaaff88ffaa
def y3l:=0xccffccfcccffccfc
def y3m:=0xff00ff00ff00f0
def y3n:=4294963440
def y3o:=0xffffffff0000f0f0
def y3p:=0x55000000550000
def y3q:=0xc0f0c0c0c0f0c0c
def y3r:=0xfafafafafaf0faf0
def y3s:=0xf0f0f0f0f0fff000
def y3t:=0xf5f5f5f5f5f5f0f0
def y3u:=0xf0f0f000f0f0f00
def y3v:=0xffffffffffaaffaa
def y3w:=0x5555555555550000
def y3x:=0xaa00aa00aa00aa00
def y3y:=0xf400f400f400f4
def y3z:=0xbbb0bbb0bbb0bbb0
def y3A:=0xffc0ffc0ffc0ffc0
def y3B:=0xaaa0aaa0aaa0aaa0
def y3C:=0xcececececececece
def y3D:=0xf0c0f0c0f0c0f0c0
def y3E:=0x3333222233332222
def y3F:=0xaaaafafaaaaafafa
def y3G:=52982716575792
def y3H:=0x3332333233323332
def y3I:=0xf0fef0fef0fef0fe
def y3J:=0xc0d0c0d0c0d0c0d0
def y3K:=0xee0eee0eee0eee0e
def y3L:=0xf020f020f020f02
def y3M:=0x1111000011110000
def y3N:=0x50005000500050
def y3O:=88304527626320
def y3P:=0xfffff000fffff000
def y3Q:=0x50ff505050ff5050
def y3R:=0xaeaeafafaeaeafae
def y3S:=0xff0a0000ff0a0000
def y3T:=0x55ffff0000ff00
def y3U:=0x8888aaaa8888aa88
def y3V:=0xccccffffccc0fff0
def y3W:=0xccddccccccddcccc
def y3X:=0xf0f5f0f0f0f5f0f0
def y3Y:=0xccccffffccccffee
def y3Z:=0xf5f5f5f5f5f5f5f0
def y40:=0xffeeff00ffeeff00
def y41:=0xeeeeeeeeee00ee00
def y42:=0xfafafafafa00fa00
def y43:=0x5555ffff5500ff00
def y44:=0xffffffffffffffcc
def y45:=16711884
def y46:=0xfffff0f0ff00f000
def y47:=0xffffccccffcccccc
def y48:=0x33003300330000
def y49:=0xffaaff88ffaaff88
def y4a:=0x5151505051515050
def y4b:=0xff0fff0cff0fff0c
def y4c:=0x3333333333333030
def y4d:=0xccffccffccffcccc
def y4e:=0xf5f5f5f0f5f5f5f0
def y4f:=0xf0f0f0f0fffffff0
def y4g:=0xffff0000ffaa
def y4h:=0xa0a0a0a0a0a0f0f0
def y4i:=0xaaffaaffaaffaaaa
def y4j:=0xaaaaaaaaaaa0aaa0
def y4k:=0xccccccccccc0ccc0
def y4l:=0xf0f0f0f0f0f0f000
def y4m:=0x5555555555555050
def y4n:=0xaaaaaa00aaaaaa00
def y4o:=0xeeeecccceeeecccc
def y4p:=0xff55ff00ff55ff00
def y4q:=0x303000003030000
def y4r:=0xfffffffffcfcfcfc
def y4s:=0xffffffff33330000
def y4t:=0xffff0000cccc
def y4u:=0xffff0000fffff0f0
def y4v:=0xffffffaaffffffaa
def y4w:=0xffffffffffffaaaa
def y4x:=61680
def y4y:=0x7070707070707070
def y4z:=0x4c4c4c4c4c4c4c4c
def y4A:=0x5f005f005f005f00
def y4B:=0xafaaafaaafaaafaa
def y4C:=0xcc0ccc0ccc0ccc0c
def y4D:=0xff44ff44ff44ff44
def y4E:=0xccc0ccc0ccc0ccc0
def y4F:=0xf2f2f2f2f2f2f2f2
def y4G:=0xfc00fc00fc00fc00
def y4H:=0xacacacacacacacac
def y4I:=0xff000300ff000300
def y4J:=0xffff00aeffff00ae
def y4K:=0xaeae0000aeae
def y4L:=0x3333101033331010
def y4M:=0xafaf8c8cafaf8c8c
def y4N:=0xfcfcececfcfcecec
def y4O:=0xccccfcfcccccfcfc
def y4P:=0xfffffafafffffafa
def y4Q:=0xf0f0a0a0f0f0a0a
def y4R:=0xf0f3c3c0f0f3c3c
def y4S:=0xaaaababaaaaababa
def y4T:=0xffc00000ffc00000
def y4U:=0xfcecfcecfcecfcec
def y4V:=0xce00ce00ce00ce
def y4W:=0xff32ff32ff32ff32
def y4X:=0xf010f010f010f010
def y4Y:=0xe000e000e000e
def y4Z:=0xfffefffefffefffe
def y50:=0xc0c4c0c4c0c4c0c4
def y51:=0x1110111011101110
def y52:=0xeefeeefeeefeeefe
def y53:=0xcfcf0000cfcf0000
def y54:=0xf1f1f0f0f1f1f0f0
def y55:=0xfcfcccccfcfccccc
def y56:=0xf8f8f8f8f8f8f8f8
def y57:=0xecececececececec
def y58:=0xffff5000ffff5000
def y59:=0xfc00fcfcfc00fcfc
def y5a:=0xffff30f0ffff30f0
def y5b:=0xcc00fcf0cc00fcf0
def y5c:=0x4040404040404040
def y5d:=0x3030f0f03030f0f0
def y5e:=0xf0f0fcfcf0f0fcfc
def y5f:=0xc0ccccc0c0ccccc
def y5g:=0xcccc0c0ccccc0c0c
def y5h:=0xff505050ff505050
def y5i:=0x50505000505050
def y5j:=0xcccccc00cccccc
def y5k:=0x5555440055554400
def y5l:=0x5555500055555000
def y5m:=0xcccc0000cccc0000
def y5n:=0xff000000ff000000
def y5o:=0xff00cc00ff00cc00
def y5p:=0xafafaaaaafafaaaa
def y5q:=0x55ffff0050fff0
def y5r:=0xccddffffccccffcc
def y5s:=0xccffccccccf0ccc0
def y5t:=0xa0a0ffffa000ff00
def y5u:=0xffff5f5fffff5f00
def y5v:=0xa0a00000a0ff0000
def y5w:=0xa0a0ffffa0a0ffa0
def y5x:=0x5055505550555050
def y5y:=0xffccffffffccffcc
def y5z:=0xffaaff00ffaaffaa
def y5A:=0xff00ffeeff00ffee
def y5B:=0xffffffa0ffffffa0
def y5C:=0xff00fffaff00fffa
def y5D:=0xfa00fafafa00fafa
def y5E:=0x5555000055ff0000
def y5F:=0x3322000033220000
def y5G:=0xffaaf0a0ffaaf0a0
def y5H:=0xffaaffaaffaa0000
def y5I:=0xffeeccccffeecccc
def y5J:=0xf0f0fffaf0f0fffa
def y5K:=0xffeeffccffeeffcc
def y5L:=0x3322330033223300
def y5M:=0xccccccccccffccee
def y5N:=0xff00fc00ff00fc
def y5O:=0xff00ff00fc00fc
def y5P:=0xffffaaaaffffaa00
def y5Q:=0xaa008800aa0088
def y5R:=0xf000c000f000c
def y5S:=0xff00ff00ffffffcc
def y5T:=0xccccffffc0c0f0f0
def y5U:=0xffff00ffffff00f0
def y5V:=0xff0fff0fff0cff0c
def y5W:=0xff00ffffff00ffcc
def y5X:=0xf0fffff0f0fff00
def y5Y:=0xf0f0fffff0f0ff00
def y5Z:=0xff00fffff000f0f0
def y60:=0xccffccffccfcccfc
def y61:=0xff0000f0fff0f0
def y62:=0xa0a0a0f0a0a0a0f0
def y63:=0xf0faf0f0f0faf0f0
def y64:=0xfaf0fafafaf0fafa
def y65:=0x88aa888888aa8888
def y66:=0xf0f0f0f0fff0f00
def y67:=0xf0fff0fff0fff0f0
def y68:=0xf000f000f000f0f0
def y69:=0x5555555555ff5500
def y6a:=2868882090
def y6b:=4043305200
def y6c:=0xfffffffff000f0f0
def y6d:=0xffffffffeeeeeeee
def y6e:=0xf0f0e0e0f0f0e0e
def y6f:=0xfafa0000fafa0000
def y6g:=0xf5f50000f5f50000
def y6h:=4289396650
def y6i:=16711850
def y6j:=0xffffaaaaff00aa00
def y6k:=0xddddccccddddcccc
def y6l:=0x5555545455555454
def y6m:=0xffcc0000ffcc
def y6n:=4291624908
def y6o:=0xf0f0f0c0f0f0f0c
def y6p:=0x2222000022220000
def y6q:=0x5555555544444444
def y6r:=0x5555555055555550
def y6s:=0x3333333033333330
def y6t:=0xffffffff00ff00f0
def y6u:=0xffff0f0fff000f00
def y6v:=0xffffffffff0fff00
def y6w:=0xffffffff55555500
def y6x:=0xf3f3f3f0f3f3f3f0
def y6y:=0xaaaa0000aaff0000
def y6z:=0xffff5555ffff5500
def y6A:=0xf0f00000fff0000
def y6B:=0xff0fff0fff0fff00
def y6C:=0xffa0ffa0ffa0ffa0
def y6D:=0xfaf0faf0faf0faf0
def y6E:=0x50f050f050f050f0
def y6F:=0xaa0aaa0aaa0aaa0a
def y6G:=0xa0aaa0aaa0aaa0aa
def y6H:=0xaaa0aaa0aaa0aaa
def y6I:=0x7770777077707770
def y6J:=0xc4c0c4c0c4c0c4c
def y6K:=0x888c888c888c888c
def y6L:=0xc8c8c8c8c8c8c8c8
def y6M:=0xcc88cc88cc88cc88
def y6N:=0xf030f030f030f030
def y6O:=0xa8a8a8a8a8a8a8a8
def y6P:=0xf3f0f3f0f3f0f3f0
def y6Q:=0xcfcccfcccfcccfcc
def y6R:=0x3300330033003300
def y6S:=0xeecceecceecceecc
def y6T:=0xfef0fef0fef0fef0
def y6U:=0xff510000ff510000
def y6V:=0xfefe0000fefe
def y6W:=0xeeeee0e0eeeee0e0
def y6X:=0xb8b8b8b8b8b8b8b8
def y6Y:=0xbbbbb0b0bbbbb0b0
def y6Z:=0xccccfefeccccfefe
def y70:=0xfcfca8a8fcfca8a8
def y71:=0x3c3c3c3c3c3c3c3c
def y72:=0x3f303f303f303f30
def y73:=0xcfc0cfc0cfc0cfc
def y74:=0xff00fffcff00fffc
def y75:=0xee00ee00ee00ee00
def y76:=0xf0f0a0a0f0f0a0a0
def y77:=0xcf00cf00cf00cf00
def y78:=0xfcf0fcf0fcf0fcf0
def y79:=55190329766450
def y7a:=0xffffdcdcffffdcdc
def y7b:=0xa0a0a2a2a0a0a2a2
def y7c:=0xc4c4c4c4c4c4c4c4
def y7d:=0xa2a2a2a2a2a2a2a2
def y7e:=0x3f3f00003f3f0000
def y7f:=0xffee00ceffee00ce
def y7g:=0xd0fff000d0fff0
def y7h:=0xfefe3030fefe3030
def y7i:=0xf1f1c0c0f1f1c0c0
def y7j:=0x3032303230323032
def y7k:=0xfcdcfcdcfcdcfcdc
def y7l:=0xff10ff10ff10ff10
def y7m:=0xfefef0f0fefef0f0
def y7n:=0xbbbabbbabbbabbba
def y7o:=9570295239278626
def y7p:=0x2a2a2a2a2a2a2a2a
def y7q:=0x8c8cfcfc8c8cfcfc
def y7r:=0xafffa0f0afffa0f0
def y7s:=0x50ff500050ff5000
def y7t:=0xafaf8c00afaf8c00
def y7u:=0xffff4040ffff4040
def y7v:=0xffff8c8cffff8c8c
def y7w:=0xffffaf00ffffaf00
def y7x:=0x8c8ccccc8c8ccccc
def y7y:=0xff50ff00ff50ff00
def y7z:=0xaf00ff00af00ff00
def y7A:=0x4040cccc4040cccc
def y7B:=0x5050500050505000
def y7C:=0xfcfcfc00fcfcfc00
def y7D:=0x5050545450505454
def y7E:=0xaa00af00aa00af00
def y7F:=0x5050000050500000
def y7G:=0xffff0f00ffff0f00
def y7H:=0xff00f000ff00f000
def y7I:=0xffaaaaaaffaaaaaa
def y7J:=0xfff0f0f0fff0f0f0
def y7K:=0xccddccccccffcccc
def y7L:=0xc0fff0f0c0fff0c0
def y7M:=0xeeffeeeeeeffee00
def y7N:=0x55000000ff0000
def y7O:=0xffaacc88ffaaccaa
def y7P:=0x3322000033aa00aa
def y7Q:=0xffaacc88ff88cc88
def y7R:=0xccccffeecceeffee
def y7S:=0xccddccddccddcccc
def y7T:=0xaaffffffaaffff00
def y7U:=0xaabbaabbaabbaa00
def y7V:=0xaaffff00aaff00
def y7W:=0xfffff000fff00
def y7X:=0xf300f3f3f300f3f0
def y7Y:=0xffffff00fffff0
def y7Z:=0xff88ffaaff88ff88
def y80:=0xff44ff55ff44ff44
def y81:=0xff0cff0fff0cff0c
def y82:=0x5544555555445544
def y83:=0xffffffffff5fff00
def y84:=0xffffffffffa0ffa0
def y85:=0xccccffceccccffce
def y86:=0xffaa00aaffaa
def y87:=0x55005500550000
def y88:=0xc0c0f0e0c0c0f0e
def y89:=0xccccccccccccffee
def y8a:=0x5555ffff5555ff00
def y8b:=0xaaaaffffaaaaff00
def y8c:=0xffffffffff55ff00
def y8d:=0x7777554477775544
def y8e:=0xff00cc00ff0fcc0c
def y8f:=0xf0f0f0f0f0f0f0c
def y8g:=0xaaa2aaa0aaa2aaa0
def y8h:=0x7777555577774444
def y8i:=0x33ff00ff33f300f0
def y8j:=0xf3f3f0f0f3f0f0f0
def y8k:=0xff000f00ff000c
def y8l:=0xfff0f0f0cff0c0c
def y8m:=0xff000000ff330000
def y8n:=0xfffffffffff0ff00
def y8o:=0xff00ffffff00f0f0
def y8p:=0xff00ff0fff00ff00
def y8q:=0x3333333333333330
def y8r:=0xcccccfcfcccccfcc
def y8s:=0xfff0ff00fff0f0
def y8t:=0xffffff00fff0f0
def y8u:=0xff000000ff0f0000
def y8v:=0x3333003333330030
def y8w:=0x3333000033333030
def y8x:=0xff000000ff00f0
def y8y:=0xa2a2a2a0a2a2a2a0
def y8z:=0x55ff555555005500
def y8A:=0xccffcccccc00cc00
def y8B:=0xf0fff0f0f000f000
def y8C:=0xf000f0f0f000f00
def y8D:=0xfff0f0f0f000f00
def y8E:=0xfff0fffffff0fff0
def y8F:=0xaaffaaaaaaffaa00
def y8G:=0xff00ffffff00ffaa
def y8H:=0x55ff555555ff5500
def y8I:=0xf0fff0f0f0fff000
def y8J:=0xfff0f0f0fff0f00
def y8K:=0xf0f0f0f0fff0000
def y8L:=0xf0f0f0f0f0ff0000
def y8M:=0xf0f0f0f0f00ff00
def y8N:=0x33003300300030
def y8O:=0xff000f00ff0000
def y8P:=0x3333303033303030
def y8Q:=0xf0f0f0f0f0ff0f0
def y8R:=0xf0f0f0f0f0fff00
def y8S:=0xff00ff00fff0f0
def y8T:=0xffffffff0000eeee
def y8U:=0xf0f0f0f0e0e0e0e
def y8V:=0xffff0000eeee
def y8W:=15597806
def y8X:=0xff5fff00ff5fff00
def y8Y:=0x5f5f5f005f5f5f00
def y8Z:=0xfffa0000fffa
def y90:=0xfffaff00fffaff00
def y91:=0x3333323233333232
def y92:=16384250
def y93:=0xff0a0000ff0a
def y94:=56221121917730
def y95:=0xf0a0ffaaf0a0ffaa
def y96:=0xcccc0044cccc0044
def y97:=0xffffffff0000ffaa
def y98:=65450
def y99:=0xffff5555ff005500
def y9a:=0x55ff00ff55550000
def y9b:=0xff03ff00ff03ff00
def y9c:=0x5555555554545454
def y9d:=0xffff0000fcfc
def y9e:=0xfffffffffffcfffc
def y9f:=0x303030303000300
def y9g:=0xffff5544ffff5544
def y9h:=0xafaeafaeafaeafae
def y9i:=0xffff0f0cffff0f0c
def y9j:=0xf0f30000f0f30000
def y9k:=0xffcfffccffcfffcc
def y9l:=0xaaaaaa88aaaaaa88
def y9m:=4294967244
def y9n:=0xffffffff0000ffcc
def y9o:=0xffff0000ffffffcc
def y9p:=0xaaaaa8a8aaaaa8a8
def y9q:=0xffffffff00ff00cc
def y9r:=0x8800aa008800aa
def y9s:=0xfff3fff0fff3fff0
def y9t:=0xffff5555ffff4444
def y9u:=0xffff0f0fffff0c0c
def y9v:=858993408
def y9w:=0xffff00ffffff00cc
def y9x:=0xffffffff0000fff0
def y9y:=0xf0ff00fff0f00000
def y9z:=0xfffffffffffffff0
def y9A:=0xf0f00000f00
def y9B:=0x3303330033033300
def y9C:=0xf0f00000f000000
def y9D:=0xfffffffff0fff0f0
def y9E:=0xccccffffccccfcfc
def y9F:=0xfafafaf0fafafaf0
def y9G:=0xcccccceeccccccee
def y9H:=0xf0f0f0faf0f0f0fa
def y9I:=0x888888aa888888aa
def y9J:=0xffffffff33333300
def y9K:=0xfffffffff0f0f000
def y9L:=0xaaaaaaaaffffffaa
def y9M:=0xccccccccffffffcc
def y9N:=0xf0f0f0f0000000f0
def y9O:=0xeeeeeeeeeecceecc
def y9P:=0xaaaaaaaaaa88aa88
def y9Q:=0xfffff0f0fffff000
def y9R:=0xcfcfcfcfcfcccfcc
def y9S:=0xfffff0f0fff0f0f0
def y9T:=0xaaaaaaaaaaaaaa00
def y9U:=0xff00ff00ff00aa
def y9V:=0xff55ff55ff55ff00
def y9W:=0xff33ff33ff33ff00
def y9X:=0xffff2222ffff2222
def y9Y:=0xdddd0000dddd0000
def y9Z:=0xfffffffffafafafa
def ya0:=0xffff0a0affff0a0a
def ya1:=0xf0faf0faf0faf0fa
def ya2:=0xffff00aaffff00aa
def ya3:=0xff550000ff550000
def ya4:=37529424241186
def ya5:=4293984240
def ya6:=0xfafaaaaafafaaaaa
def ya7:=0xaaaaaaaafafafafa
def s0_T:=0x2e2e2e2e2e2e2e2e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4,8,32]
def s0_QM:List Nat:=[1,16,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[]
def s0_d_2:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 3:=lSr s0_B s0_l_2 (by decide +kernel)

def s1_T:=0x606060606060606
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8,16,32,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0,1,2,3]]
def s1_d_1:List (List Nat):=[[yt,yi],[ym,yF]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[y2,y0,yt],[ym,y2,y0],[y3,y0,yi],[yF,y3,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 4 4 [257]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=4) (nx:=s1_x_2) (dH s1_P 4 4 [291]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0xbcbcbcbcbcbcbcbc
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[4,8,16,32,128]
def s2_QM:List Nat:=[1,2,64]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0,1,2,3]]
def s2_d_1:List (List Nat):=[[y4y,y2],[y4z,y0]]
set_option maxHeartbeats 0 in
theorem s2_l_1:LN true s2_T 1 s2_d_1:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1:=t16 s2_d_1
theorem s2_n_1:2=s2_d_1.length:=rfl
def s2_d_2:List (List Nat):=[[y0T,y2,y0],[yL,y2,y0],[yp,y2,y0],[ya,y2,y0]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=2) (nx:=s2_x_1) (dH s2_P 2 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2:=t16 s2_d_2
theorem s2_n_2:4=s2_d_2.length:=rfl
def s2_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=4) (nx:=s2_x_2) (dH s2_P 4 4 [291]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0xbebebebebebebebe
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,16,32,128]
def s3_QM:List Nat:=[1,64]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0,1,2,3]]
def s3_d_1:List (List Nat):=[[ya,yb],[yL,yt]]
set_option maxHeartbeats 0 in
theorem s3_l_1:LN true s3_T 1 s3_d_1:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1:=t16 s3_d_1
theorem s3_n_1:2=s3_d_1.length:=rfl
def s3_d_2:List (List Nat):=[[y3,yb,y0],[yL,y3,y0],[y3,y2,yt],[ya,y3,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=2) (nx:=s3_x_1) (dH s3_P 4 4 [272]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2:=t16 s3_d_2
theorem s3_n_2:4=s3_d_2.length:=rfl
def s3_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=4) (nx:=s3_x_2) (dH s3_P 4 4 [291]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0xaff8aff8aff8aff8
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[(13107,4,[0,2,3],false),(50115,4,[0,1,3],false),(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zC (mS (w:=0) s4_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s4_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s4_B s3_B s3_L (by decide +kernel)) (zN)))
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(2,[(1,0,1)]),(0,[(3,0,1)]),(2,[(3,0,1)]),(0,[(0,0,2)]),(2,[(1,0,2)]),(0,[(3,0,2)]),(2,[(3,0,2)]),(2,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[8,16,32,64,128,256,512,1024,2048,8192,32768]
def s4_QM:List Nat:=[1,2,4,4096,16384]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 13 13 31 11 5 32 0x4210842108421 0x7fffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[3,2,5,17,12,13,14,15,16,18,19,20,21,0,1,4],[6,7,8,9,10,11,22,23,24]]
def s4_d_3:List (List Nat):=[[y3,y2,y0,y6C],[y4A,y3,y2,y0],[y3,y2,y6D,y4],[y6E,y3,y2,y4],[y3,y2,y0E,yg],[y2J,y2,y0,y4],[y6F,y2,y0,y4],[y4B,y2,y0,y4],[y6G,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=0) (nx:=[]) (dH s4_P 2 4 [45747]) s4_cfg (LN0 true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3:=t16 s4_d_3
theorem s4_n_3:9=s4_d_3.length:=rfl
def s4_d_4:List (List Nat):=[[yp,y3,y2,y0,y4],[y3,y2,y0,yt,y4],[ym,y3,y2,y0,y4],[ya,y3,y2,y0,y4],[y3x,y3,y2,y0,y4],[y3,y2,y0,y4,yd],[y0U,y3,y2,y0,y4],[y2e,y3,y2,y0,y4],[y3,y2,y0E,y0,y4],[y3,y2,y0,y4,yg],[yr,y3,y2,y0,y4],[y0w,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s4_l_4:LN true s4_T 4 s4_d_4:=lSF (nl:=9) (nx:=s4_x_3) (dH s4_P 42 51 [0x1056b42121210b5b62078b7b8020220b9ba1032139a10b0b121]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4:=t16 s4_d_4
theorem s4_n_4:12=s4_d_4.length:=rfl
def s4_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s4_l_5:LN true s4_T 5 s4_d_5:=lSF (nl:=12) (nx:=s4_x_4) (dH s4_P 26 34 [0xe140567839ab00041e00040e0b1bbbcbd]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 6:=lSr s4_B s4_l_5 (by decide +kernel)

def s5_T:=0x8ea08ea08ea08ea
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(52428,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=2) s5_B s0_B s0_L (by decide +kernel)) (zN)
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,8,32,64,128,2048]
def s5_QM:List Nat:=[1,4,16,256,512,1024,4096,8192,16384,32768]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0]]
def s5_d_4:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s5_l_4:LN true s5_T 4 s5_d_4:=lSF (nl:=0) (nx:=[]) (dH s5_P 2 2 [0]) s5_cfg (LN0 true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 5:=lSr s5_B s5_l_4 (by decide +kernel)

def s6_T:=0x1a1a1a1a1a1a1a1a
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,8,16]
def s6_QM:List Nat:=[1,4,32,64,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0,1,2,3]]
def s6_d_1:List (List Nat):=[[y3,y1M],[y2K,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_1:LN true s6_T 1 s6_d_1:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1:=t16 s6_d_1
theorem s6_n_1:2=s6_d_1.length:=rfl
def s6_d_2:List (List Nat):=[[y3,yb,y0],[yL,y3,y0],[y3,y04,y0],[yn,y3,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=2) (nx:=s6_x_1) (dH s6_P 2 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2:=t16 s6_d_2
theorem s6_n_2:4=s6_d_2.length:=rfl
def s6_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=4) (nx:=s6_x_2) (dH s6_P 4 4 [291]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x88fa88fa88fa88fa
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s7_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[]
def s7_d_3:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=lSr s7_B s7_l_3 (by decide +kernel)

def s8_T:=0x8a808a808a808a8
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[8,32,128,2048]
def s8_QM:List Nat:=[1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 0xffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[]
def s8_d_3:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0x25a025a025a025a
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(43605,4,[2,1,0],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zC (mS (w:=2) s9_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s9_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s9_B s6_B s6_L (by decide +kernel)) (zN)))
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(1,[(0,2,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,1)])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,8,16,64,512]
def s9_QM:List Nat:=[1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,1,2,11,9,10,12,3,4,5,6,7,8,13,14,15],[16,17,18]]
def s9_d_3:List (List Nat):=[[y4A,y3,y2,y0],[y1g,y3,y2,y0],[ym,ya,y2,y4],[y6H,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3:=t16 s9_d_3
theorem s9_n_3:4=s9_d_3.length:=rfl
def s9_d_4:List (List Nat):=[[yp,y3,y2,y0,y4],[y3,y2,y0,yt,y4],[ym,y3,y2,y0,y4],[ya,y3,y2,y0,y4],[y3x,y3,y2,y0,y4],[y3,y2,y0,y4,yd],[y3,y2,y0E,y0,y4],[y3,y2,y0,y4,yg],[yr,y3,y2,y0,y4],[y0w,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_4:LN true s9_T 4 s9_d_4:=lSF (nl:=4) (nx:=s9_x_3) (dH s9_P 34 36 [0x124102510301310781026019a1001b0b110]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4:=t16 s9_d_4
theorem s9_n_4:10=s9_d_4.length:=rfl
def s9_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_5:LN true s9_T 5 s9_d_5:=lSF (nl:=10) (nx:=s9_x_4) (dH s9_P 24 33 [0x10e14536b2b3220e110010e1b4b5b6b7]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=lSr s9_B s9_l_5 (by decide +kernel)

def s10_T:=0x8e8e8e8e8e8e8e8e
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,4,8,128]
def s10_QM:List Nat:=[1,16,32,64]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[]
def s10_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x2c2c2c2c2c2c2c2c
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[4,8,32]
def s11_QM:List Nat:=[1,2,16,64,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0,1,2,3]]
def s11_d_1:List (List Nat):=[[y2,y06],[y1N,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_1:LN true s11_T 1 s11_d_1:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1:=t16 s11_d_1
theorem s11_n_1:2=s11_d_1.length:=rfl
def s11_d_2:List (List Nat):=[[y2,yb,y0],[y02,y2,y0],[yp,y2,y0],[ya,y2,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=2) (nx:=s11_x_1) (dH s11_P 2 2 [1]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:4=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=4) (nx:=s11_x_2) (dH s11_P 4 4 [291]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=lSr s11_B s11_l_3 (by decide +kernel)

def s12_T:=0x8bc08bc08bc08bc
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(255,4,[0,1,2],false),(43690,3,[1,2,3],false),(52428,4,[2,3,0],true),(21845,4,[1,2,3],false),(52275,4,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=0) s12_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s12_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) s12_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s12_B s1_B s1_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s12_B s11_B s11_L (by decide +kernel)) (zN)))))
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(1,[]),(2,[]),(3,[(2,0,2)]),(3,[(1,0,2)]),(0,[(3,0,1)]),(3,[]),(3,[(2,1,2)]),(0,[(3,0,2)]),(0,[]),(4,[]),(3,[(1,1,2)])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[2,3,4,5,7,11],[0,1,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[4,8,16,32,128,2048]
def s12_QM:List Nat:=[1,2,64,256,512,1024,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 12 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[1,2,0,3,6,9,12,13,10,5,18,19,20,22,24,14],[15,16,25,33,48,17,21,7,23,4,26,30,35,36,38,39],[40,43,11,8,27,28,29,31,32,34,37,41,42,44,45,46],[47,49]]
def s12_d_2:List (List Nat):=[[y3y,yF,yL],[yF,y3z,y4]]
set_option maxHeartbeats 0 in
theorem s12_l_2:LN true s12_T 2 s12_d_2:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2:=t16 s12_d_2
theorem s12_n_2:2=s12_d_2.length:=rfl
def s12_d_3:List (List Nat):=[[y0p,yr,y0T,y0],[y6I,y2,y0,y4],[y3y,y3,y2,y0],[yF,y3,y1M,y4],[yF,yL,y2L,y4],[y3y,yL,y2,y0],[yF,yL,y1M,y4],[yF,yL,y4,yg],[yr,yF,yL,y4],[y3z,y2,y0,y4],[yL,y4C,y0,y4],[y6J,y3,y0,y4],[y0p,yr,yF,y3],[yr,y0x,y2,y0],[y6K,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=lSF (nl:=2) (nx:=s12_x_2) (dH s12_P 4 4 [26231]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3:=t16 s12_d_3
theorem s12_n_3:15=s12_d_3.length:=rfl
def s12_d_4:List (List Nat):=[[y0p,y0T,y0,y4],[y0T,y2,y0,y4,yg],[yr,y0T,y2,y0,y4],[y3,y2,y0,y2L,y4],[y3,y1M,y2,y0,y4],[y3,y2,y0,y4,y4D],[yF,yL,y3,y0,y4],[yL,y2,y0,y2L,y4],[yL,y1M,y2,y0,y4],[yL,y2,y0,y4,y4D],[yF,yL,y0,y4],[yL,y2,y0,y4,yg],[yr,yL,y2,y0,y4],[y3,y6L,y2,y0,y4],[y1g,y3,y2,y0,y4],[y2f,y3,y2,y0,y4],[y3,y2,y0,y4,y0F],[y3,y6M,y2,y0,y4],[yr,y3,y2,y0,yd],[y3,y2,y0y,y0,y4],[y0a,y3,y2,y0,y4],[yF,y3,y04,y0,y4],[y3,y2,y0,y4,y3A],[y3,y04,y2,y4,yg],[yr,y3,y04,y2,y4],[y3,y2,y0,y4,y2M],[y0p,yF,y3,y0,y4],[yF,y3,y2,y4,yg],[yr,yF,y3,y2,y4],[y3,y2,y0,y2N,y4],[y3,y2,y6N,y0,y4],[y0p,yr,y3,y2,y0],[y3B,y2,y0,y4,yg],[y0x,y2,y0,y4,yg],[y0x,y2,y0,y4],[y3,y4E,y2,y0,y4],[yr,y3,y2,y0,yg],[y3,y4C,y2,y0,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=15) (nx:=s12_x_3) (dH s12_P 95 122 [0x20123226376002b403b5be0033b50b6139ba14abe04311b6ab0b10bbb01b2b120200203bc21bd3230212b322b0b1b3103216b303b70bf00c8b7302b7b2]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4:=t16 s12_d_4
theorem s12_n_4:38=s12_d_4.length:=rfl
def s12_d_5:List (List Nat):=[[y0T,y2,y0,y4],[yL,y3,y2,y0,y4],[yL,y2,y0,y4],[y3,y2,y0,yt,y4],[ya,y3,y2,y0,y4],[y3,y2,y0,y4,yd],[y3,y04,y2,y0,y4],[yF,y3,y2,y0,y4],[y0p,y3,y2,y0,y4],[y3,y2,y0,y4,yg],[yr,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=38) (nx:=s12_x_4) (dH s12_P 240 54 [0x141343424321e121e06227b420e010b50b62ba02014001404090401a1410b00b10bb091e1b21e29bdb3940040e24b70013020bf20e010c9032ca0240e1440400,0x40202e0cb0015c0cc00cd30303011b81e02ce8211b81c1c23003b81e02cf8211a1b2b81e1c3c4c53003228d08d1113161e0c321125c67bdc7c73d24030d3d4c1,0xc4d518152b92e05b93003811d622b95b4b3bcbcc05c2c55c62b952]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5:=t16 s12_d_5
theorem s12_n_5:11=s12_d_5.length:=rfl
def s12_d_6:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s12_l_6:LN true s12_T 6 s12_d_6:=lSF (nl:=11) (nx:=s12_x_5) (dH s12_P 26 34 [0x46117b44b54b64ba45a1b0151b115bbb25]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 7:=lSr s12_B s12_l_6 (by decide +kernel)

def s13_T:=0xacacacacacacacac
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[4,8,32,128]
def s13_QM:List Nat:=[1,2,16,64]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[]
def s13_d_2:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s13_l_2:LN true s13_T 2 s13_d_2:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 3:=lSr s13_B s13_l_2 (by decide +kernel)

def s14_T:=0x3e3e3e3e3e3e3e3e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[]
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,4,8,16,32]
def s14_QM:List Nat:=[1,64,128]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,1,2,3]]
def s14_d_1:List (List Nat):=[[y2,y4F],[y3C,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_1:LN true s14_T 1 s14_d_1:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1:=t16 s14_d_1
theorem s14_n_1:2=s14_d_1.length:=rfl
def s14_d_2:List (List Nat):=[[y2,yb,y0],[y02,y2,y0],[y2,y0,yt],[ym,y2,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=2) (nx:=s14_x_1) (dH s14_P 2 2 [1]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:4=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=4) (nx:=s14_x_2) (dH s14_P 4 4 [291]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 4:=lSr s14_B s14_l_3 (by decide +kernel)

def s15_T:=0x2828282828282828
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[8,32]
def s15_QM:List Nat:=[1,2,4,16,64,128]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 0 0 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0,1,2,3]]
def s15_d_1:List (List Nat):=[[y0T,yp],[ym,y02]]
set_option maxHeartbeats 0 in
theorem s15_l_1:LN true s15_T 1 s15_d_1:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1:=t16 s15_d_1
theorem s15_n_1:2=s15_d_1.length:=rfl
def s15_d_2:List (List Nat):=[[y0T,y3,y0],[y02,y3,y0],[yp,y3,y2],[ym,y3,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_2:LN true s15_T 2 s15_d_2:=lSF (nl:=2) (nx:=s15_x_1) (dH s15_P 4 4 [257]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2:=t16 s15_d_2
theorem s15_n_2:4=s15_d_2.length:=rfl
def s15_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=4) (nx:=s15_x_2) (dH s15_P 4 4 [291]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0xbec0bec0bec0bec
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(52275,4,[0,1,2],false),(13107,4,[0,3,2],false),(3855,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=1) s16_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s16_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s16_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s16_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s16_B s2_B s2_L (by decide +kernel)) (zN)))))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(1,[(3,1,2)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(3,[]),(4,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[2,3,5,6,7,8,9,11],[0,1,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[4,8,32,64,128,256,512,2048]
def s16_QM:List Nat:=[1,2,16,1024,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 9 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[3,0,1,8,7,4,9,21,2,11,12,14,5,6,10,13],[15,16,17,18,19,20,22]]
def s16_d_3:List (List Nat):=[[y1w,y0w,y3,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3:=t16 s16_d_3
theorem s16_n_3:1=s16_d_3.length:=rfl
def s16_d_4:List (List Nat):=[[y6O,y2,y0,yi,y4],[y1h,y2,y0,yi,y4],[y3,y0,yi,y4,yc],[y0w,y3,y2,yi,y4],[y3,y2,y0,y4G,y4],[y3,y2,y0,y4,y1i],[y1w,y3,y2,y0,y4],[y1O,y3,y2,y0,y4],[y3,y2,y0,y6P,y4],[y3B,y2,y0,y4,yg],[y0x,y2,y0,y4,yg],[yX,y3,y2,y0,y4],[y0w,y3,y2,y4,yg],[y3,y2,y6Q,y0,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=lSF (nl:=1) (nx:=s16_x_3) (dH s16_P 18 19 [0x1280e05600210615215]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4:=t16 s16_d_4
theorem s16_n_4:14=s16_d_4.length:=rfl
def s16_d_5:List (List Nat):=[[y3,y2,y0,yi,y4],[y3,y2,y0,y4,yc],[y6R,y3,y2,y0,y4],[y3,y2,y0,y4,yg],[y0w,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=14) (nx:=s16_x_4) (dH s16_P 98 122 [0xb1b1b2b2262121b314e034394e03ab4b0b5088212194e00e13b03b600201e0022040b703040e12b82121b914b00ba3e07373321124bb0473e055a33733]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5:=t16 s16_d_5
theorem s16_n_5:5=s16_d_5.length:=rfl
def s16_d_6:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_6:LN true s16_T 6 s16_d_6:=lSF (nl:=5) (nx:=s16_x_5) (dH s16_P 24 26 [0x21212121212146434b3493a3b4]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 7:=lSr s16_B s16_l_6 (by decide +kernel)

def s17_T:=0xada0ada0ada0ada
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(13107,4,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=0) s17_B s6_B s6_L (by decide +kernel)) (zN)
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,3,4,6,7,9,11],[0,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[2,8,16,64,128,512,2048]
def s17_QM:List Nat:=[1,4,32,256,1024,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[0]]
def s17_d_4:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=0) (nx:=[]) (dH s17_P 2 3 [229]) s17_cfg (LN0 true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 5:=lSr s17_B s17_l_4 (by decide +kernel)

def s18_T:=0xaec0aec0aec0aec
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=1) s18_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s18_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s18_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s18_B s13_B s13_L (by decide +kernel)) (zN))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[4,8,32,64,128,512,2048]
def s18_QM:List Nat:=[1,2,16,256,1024,4096,8192,16384,32768]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 6 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[2,0,4,6,5,1,3,7,8]]
def s18_d_3:List (List Nat):=[[y3B,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 0 0 []) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=t16 s18_d_3
theorem s18_n_3:1=s18_d_3.length:=rfl
def s18_d_4:List (List Nat):=[[y3,y0,y4,yc],[y3,y2,y0,y4,yg],[y0w,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_4:LN true s18_T 4 s18_d_4:=lSF (nl:=1) (nx:=s18_x_3) (dH s18_P 8 8 [290468192]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=t16 s18_d_4
theorem s18_n_4:3=s18_d_4.length:=rfl
def s18_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=3) (nx:=s18_x_4) (dH s18_P 23 25 [0x10122122121210e330e04748]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 6:=lSr s18_B s18_l_5 (by decide +kernel)

def s19_T:=0xacbebc00acbebc
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(858993459,5,[2,0,3,4],false),(168430090,3,[1,3,4],false),(1426085120,4,[1,2,4],false),(5570645,4,[1,4,2],false),(572662306,3,[2,3,4],false),(4042322160,4,[4,3,1,0],true),(3284386755,4,[0,1,3,4],false),(65535,6,[0,3,1,2],false),(1431655765,6,[1,3,2,4],false),(3425946675,7,[0,2,1,4],false),(65280,4,[0,1,2],false),(16711680,3,[0,1,2],false),(3435934515,7,[0,2,3,1],false),(255,4,[0,1,2],false),(4027576335,5,[1,0,2,4],false),(4042264335,6,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=0) s19_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=1) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s19_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s19_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=1) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) s19_B s7_B s7_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s19_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s19_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s19_B s9_B s9_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s19_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=8) s19_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=16) s19_B s13_B s13_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) s19_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s19_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s19_B s17_B s17_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s19_B s18_B s18_L (by decide +kernel)) (zN))))))))))))))))
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(0,2,1),(1,0,3)]),(5,[]),(6,[]),(7,[(1,2,3),(0,3,2)]),(2,[(1,0,2)]),(8,[(2,0,2)]),(7,[(2,2,3),(1,4,0)]),(9,[(3,0,1)]),(9,[(1,2,1)]),(8,[(1,0,2)]),(9,[(1,2,3)]),(10,[]),(11,[]),(7,[(1,0,2),(0,4,1)]),(8,[(2,0,3)]),(7,[(1,0,2)]),(12,[(1,3,1)]),(8,[(3,0,2)]),(8,[(2,2,3)]),(7,[(3,0,3),(3,4,1)]),(7,[(3,0,3)]),(8,[(3,2,3)]),(8,[(3,0,3)]),(7,[(3,2,0)]),(3,[(3,0,1)]),(7,[(0,3,0)]),(3,[(0,2,1)]),(8,[(0,0,2)]),(7,[(0,2,3)]),(7,[(3,2,3)]),(13,[]),(7,[(1,2,3)]),(7,[(2,2,3)]),(7,[(3,0,2)]),(3,[(1,0,1)]),(8,[(1,0,3)]),(14,[]),(10,[(3,0,2)]),(10,[(1,2,0)]),(7,[(1,0,3)]),(3,[(2,2,1)]),(8,[]),(9,[]),(12,[]),(15,[]),(9,[(3,2,1)]),(7,[]),(8,[(1,2,3)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[2,3,4,5,7,9,10,11,12,13,15,18,19,21,23],[0,1,6,8,14,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[4,8,16,32,128,512,1024,2048,4096,8192,32768,262144,524288,2097152,8388608]
def s19_QM:List Nat:=[1,2,64,256,16384,65536,131072,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 53 53 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[1,2,0,3,16,6,17,4,8,46,21,49,14,10,22,34],[35,51,59,36,65,53,54,56,9,55,57,61,58,73,33,116],[12,66,71,72,74,32,92,106,40,115,47,48,5,60,62,11],[63,64,15,20,68,23,69,70,25,76,78,88,89,90,91,93],[94,95,37,107,108,110,111,112,52,67,24,75,77,79,80,83],[84,85,86,87,96,97,103,104,105,109,113,41,44,125,13,81],[82,98,99,100,101,102,38,39,114,45,117,118,119,120,121,122],[128,129,132,133,134,135,136,137,138,139,145,146,147,148,149,150],[151,162,163,177,7,18,19,26,27,28,29,30,31,42,43,123],[124,126,127,130,131,140,141,142,143,144,50,152,153,154,155,156],[157,158,159,160,161,164,165,166,167,168,169,170,171,172,173,174],[175,176]]
def s19_d_4:List (List Nat):=[[y4H,yb,yi,y4,y1],[y0N,ya,yi,y4,y1],[y3,y2O,yi,y4,y1],[yO,y3,y0z,yi,y4],[y1x,yi,y4,y1,y9],[y3,y0,yi,y4I,y9],[y1P,y2g,y2,y0,y1],[y2g,y0i,y6S,y0,y1],[y2g,y0i,y2,y6T,y1],[y0i,y2,y0,y4,y4J],[y1P,y0i,y2,y0,y4J],[y1P,y0i,y2,y0,y6U],[y4K,y1P,y2,y0,y1]]
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4:=t16 s19_d_4
theorem s19_n_4:13=s19_d_4.length:=rfl
def s19_d_5:List (List Nat):=[[ya,yb,yi,y4,y1],[y0N,ya,y2,y0,y4,y1],[y3,y2,y06,yi,y4,y1],[yJ,y3,y2,y0,yi,y1],[y0N,y3,y0,yi,y4,y1],[y0N,yF,y3,y0,y4,y1],[y3,y2,y06,y4,y1,yk],[y6V,y3,y2,y0,y4],[y0N,yJ,y3,y2,y0,y1],[y3,y2,y6W,y0,y4,y1],[y3,y6X,y0,yi,y4,y1],[y3,y6Y,y2,y0,y4,y1],[y1y,ya,y2,y0,y4,y1],[y3,yt,yi,y4,y1,y9],[y3,y2,y0,y2O,y4,y1],[y3,y2,y6Z,y0,y4,y1],[y3,y1N,y0,y4,y1,y9],[y3,y2,y0,y0F,y1,y07],[y3,y2,y0,yi,y0F,y1],[y3,y11,y2,y0,yi,y1],[y4L,y3,y2,y0,y4,y1],[ya,y2,y0,y2h,y1],[y3,y4H,y2,yi,y4,y1],[ya,y3,yi,y4,y1,y9],[y3,y4M,y2,y0,y4,y1],[y3,y2,y0,y70,y4,y1],[y3,y2,y0,yi,y2h,y1],[y12,y3,y2,y0,yi,y1],[y3,y2,y0,y4N,y4,y1],[y3,y0,y4N,y4,y1],[y71,y3,y0,y4,y1],[y72,y3,y2,y0,y4,y1],[y08,y3,y04,y2,y0,y4],[y3,y2,y3D,yi,y4,y1],[y3,y2,y0z,yi,y4,y1],[y3,y0z,yi,y4,y1,y9],[y3,y0z,yi,y4,y1],[yY,y3,yi,y4,y1,y9],[y0d,y3,y0,yi,y4,y9],[yO,y3,y0,yi,y4,y9],[y73,y3,y2,y0,y4,y1],[y3,y2,y0,yi,y2P,y1],[y3,y2,y0,yi,y1Q,y1],[y3,y2,y0,yi,y74,y1],[y3,y2,y0,yi,y4I,y1],[y2g,y0i,y2,y0,y4,y1],[y2g,y0i,y2,y0,y1],[y1P,y0i,y2,y0,y4,y1],[y1P,y0i,y2,y0,y1],[y4K,y0i,y2,y0,y4,y1],[y0i,y2,y0,y4,y1,yf],[yO,y0i,y2,y0,y4,y1],[yF,y3,y0,y4,y1,y2Q],[yO,yF,y3,y0,y4,y9],[yF,y3,y2,y0,y2P,y1],[yF,y3,y2,y0,y1Q,y1],[y1j,yn,y3,y2,y0,y4],[y1O,yn,y3,y2,y4,y1],[yY,yn,y3,y2,y4,y1],[y08,yn,y3,y2,y0,y4],[yO,y3,y2,y0z,y0,y4],[y1x,y2,y0,y4,y1,y9],[y1x,y2,y0,y4,y1],[yO,y3,y2,y4O,y0,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5:LN true s19_T 5 s19_d_5:=lSF (nl:=13) (nx:=s19_x_4) (dH s19_P 92 6 [0x220ba0e4bb11bb0bb0020bebe0e010e1300703e002ba0e2710e0d1d150e1f498bcbf0c1bcbdd1c1b2250b7b70d27c00e070d3d4b7b70d5d60b970b901030d1bc,12517488]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5:=t16 s19_d_5
theorem s19_n_5:64=s19_d_5.length:=rfl
def s19_d_6_0:List (List Nat):=[[ya,y2,yb,y0,y4,y1],[y3,y2,yb,y0,yi,y4,y1],[y3,yb,y0,yi,y4,y1],[yF,y3,yb,y0,y4,y1],[y3,y2,yb,y0,y4,y1,y9],[y3,y2,y06,y0,y4,y1],[y3,y2,y0,y0O,y4,y1],[yH,y3,y2,y0,y4,y1],[y2R,y3,y2,y0,y4,y1],[y3,y2,y75,yb,y0,y1],[yJ,y3,y2,yb,y0,y1],[yJ,y3,y2,y0,y1],[y3,y2,y0,y4,y1,y1z],[y0N,y3,y2,yb,y0,y4,y1],[y0N,y3,y2,y0,y4,y1],[y3,y2,yb,y0,y4,y1,yk],[y3,y2,y0,y2L,y4,y1],[y3,y1M,y2,y0,y4,y1],[yL,y3,y0,yi,y4,y1],[yL,y3,y2,y0,y4,y1,yk],[ya,y2,y0,yt,y4,y1],[y3,y2,yt,yi,y4,y1],[yn,y3,y2,yt,y4,y1],[y13,y3,y2,y0,y4,y1],[y3,y2,y0,yt,y4,y1,y9],[y3,y2,y0,y4,y1,y4P],[y1y,y3,y2,y0,yt,y4,y1],[y1y,y3,y2,y0,y4,y1],[y3,y2,y1N,y0,y4,y1],[ya,y3,y2,y0,y0F,y1],[y3,y2,y0,y0F,y1],[ya,y3,y11,y2,y0,y1],[y3,y11,y2,y0,y1],[ya,y3,y2,y0,y4,y1,y07],[y3,y2,y0,y4,y1,y07],[ya,y2e,y2,y0,y4,y1],[ya,y2,y0,y4,y1,yZ],[ya,y3,y2,y0,yi,y4,y1],[ya,y3,y2,yi,y4,y1],[yn,ya,y3,y2,y4,y1],[ya,y3,y2,y0,y4,y1,y9],[ya,y3,y2,y0,y4,y1,yk],[y3,y2,y0,yi,y4,yd,y1],[y2e,y3,y2,y0,yi,y4,y1],[y3,y2,y0,yi,y4,y1,yZ],[y3E,y3,y2,y0,y4,y1],[y3,y2,y76,y0,y4,y1],[y4Q,y3,y2,y0,y4,y1],[y3,y2,y0,y2h,y1,yZ],[y3,y2,y0,y2h,y1],[y12,y3,y2,y0,y1,yZ],[y12,y3,y2,y0,y1],[y3,y2,y2K,y0,y4,y1],[yn,y3,y2,y0,y4,y1],[y3,y04,y0,yi,y4,y1],[y3,y04,y2,y0,y4,yg,y1],[y0w,y3,y04,y2,y0,y4,y1],[y3,y04,y2,y0,y4,y1,yk],[y3,y04,y2,y0,y4,y1,yf],[yO,y3,y04,y2,y0,y4,y1],[y1h,y3,y2,y0,yi,y4,y1],[y1h,y3,y2,y0,y4,y1],[yn,y3,y2,y0,yi,y4,y1],[yn,y3,y0,yi,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0:LN true s19_T 6 s19_d_6_0:=lSF (nl:=64) (nx:=s19_x_5) (dH s19_P 1100 27 [0x2002200220e11070ba00110e23c50e0bb10271022be51010f23bc220e1ba0b10e4b110e2bf22112e001202012e00e4c110d744610100202002101200be0e3103,0x608b70e270e13300110084006d20e02e00020120030105050e25050e170e111003306080e030e33110e01010e1f4a0601e00311010e310e440c001001e20110,0x1e4010e210100bc70747404040e3bd770e266303001016086c000122121120550311300f4bbb00bfc16e0d80010b7564d3050e42e5010305050e12200202e401,0x30608202e102e002d5a20e1221164252d60e120070070010300b900771517272700c6712212110e070010e02e00020021123113876700b375710c6f0e060e22,0x2750e030300101608b90010012d9620110311300dab90077665566002020e2db70220311376780e07070e0130dc04010e1100170101e0010e21101011041100,0xc7701e17474010104041e30e01107070e060f0f30030e23107010101010e210103e1011303e20c870767f0f060f0fdc60080010010106dd262c2660e05053131,0xe110e210010e31107010e1140e280e14700710e23e00c9001020b2c7c807501007702027f107707ba701715b177b100de711202020e2710e0200220e07b300b,0x3db24664060f1101de46f4c013003010171071002df005f12f1320020e07503113211200f4d767f4ef4f0e32f240f252020e1103010560f50f510e040e020520,0x30105010e250e13030e133700730e231101101010030e0c910313010100f12703e376740330330604331e001e0030e010e170070e1101001e201101e4010e21,0x100f1370747404042e1002e20220e130108060e32e00103060800202202002025f14a2e05005ca0f155c3f16c5b4212b5243264207210705002702022001030,0x6080700b100b12e1002e2a0e022]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1:List (List Nat):=[[y3,y2,y0,yi,y4,yc,y1],[y3,y2,y0,yi,y4,y1,y9],[y3,y0,yi,y4,y1,y9],[y3,y2,y0E,y0,yi,y4,y1],[yr,y3,y2,y0,yi,y4,y1],[yz,y3,y2,y0,yi,y4,y1],[y3,y2,y0,y4G,yi,y4,y1],[y1w,y3,y2,y0,yi,y4,y1],[y3,y2,y0,y4,y1,y0q],[y0d,y3,y2,y0,yi,y4,y1],[y0d,y3,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1,yf],[yO,y3,y2,y0,yi,y4,y1],[y3,y0i,y2,y0,y4,y1],[y0i,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1],[yF,yn,y3,y0,y4,y1],[yF,y3,y0,y4,y1,y9],[yF,y3,y2,y0E,y0,y4,y1],[yr,yF,y3,y2,y0,y4,y1],[yz,yF,y3,y2,y0,y4,y1],[yF,y3,y2,y0,y4,y1,yf],[yO,yF,y3,y2,y0,y4,y1],[y3,y1A,y2,y0,y4,y1],[yn,y3,y2,y0,y4,yI,y1],[yn,y3,y2,y77,y0,y4,y1],[yn,y3,y2,y0,y4,y1,y2Q],[y3,y2,y0,y4,y1,y2Q],[yn,y3,y2,y0,y4,yc,y1],[yn,y3,y2,y0,y4,y1,y9],[yn,y3,y2,y0,y4,yg,y1],[y0w,yn,y3,y2,y0,y4,y1],[yn,y3,y2,y0,y4,y1,yk],[yn,y3,y2,y0,y4,y1,yf],[yO,yn,y3,y2,y0,y4,y1],[y3,y2,y0,y78,y4,y1],[y2i,y3,y2,y0,y4,y1],[y3,y2,y3D,y0,y4,y1],[y1O,y3,y2,y0,y4,y1],[y0P,y3,y2,y0,y4,y1,y9],[y0P,y3,y2,y0,y4,y1],[y3,y2,y0z,y0,y4,y1,y9],[y3,y2,y0z,y0,y4,y1],[yY,y3,y2,y0,y4,y1,y9],[yY,y3,y2,y0,y4,y1],[yO,y3,y2,y0,y4,y9],[y3,y2,y0E,y0,yg,y1],[y0x,y2,y0,y4,y1],[yX,y3,y2,y0,y4,y1],[y08,y3,y2,y0,y4],[y3,y2,y2S,y0,y4,y1],[yP,y3,y2,y0,y4,y1,yk],[yP,y3,y2,y0,y4,y1],[y3,y0V,y2,y0,y4,y1,yk],[yK,y3,y2,y0,y4,y1,yk],[yK,y3,y2,y0,y4,y1],[y3,y3F,y2,y0,y4,y1],[y3,y2,y4O,y0,y4,y1],[y3,y2,y0,y2P,y1],[y3,y2,y0,y1Q,y1],[yz,yO,y3,y2,y0,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1:LN true s19_T 6 s19_d_6_1:=lSF (nl:=64) (nx:=s19_x_5) (dH s19_P 864 57 [0x2f17531310322f185464505c6de00220f00f010f02bdbda8f038a4408b8cb22f04c5020af05f061533151010b45e0313165208f19f1af035510012a020220361,0xe063355b866b8556631b51153534cb31462e30e1b20b20b20b202e10e2330011080602e30e1f26f270f28f290d40f2a02eb05050505d4f1bf1cd4027710102e0,0x20a2e03113856520f142e00e022f1d0e0502e0abd2282c30e1f07cc2201c5f04010b820f08f090daf1b1212b52432f1c164cc0e070e0b3b3020722002301080,0x60e23b4f1e100a0081010af1d6a252b400252531310013010320f0aa6405040f0bc5b305b4f0cf15a010b5043046331010332e53356310385650e12e30103060,0x800220360e22320f170e1221040810100123321e02205458115f0a4411411060027020e210302210700600600bd7f2bf2c42f00560e22404200f180f010e2103,0x22560c3f1ff2dcd280f0256150ce0511245255311352205f0b56244244211226f2ccbccbdbd44f1f661140010e11f200401e001010e211011010105701e1747,0x4010105051e2001e023322102844811551141e24e25541e241e9f1655f0c1e5001010110e111440220211284481050027020e2103060107006006f520b452255,0x10015525523113260255660070e1620720e130101060f530f21f2e001010e266022031132562b8c41010e2101010100f05f0801e14e1010104041e33030e2303,0x30300f06f0903e1466403303306043e141e05f2e6c464e01164554e2]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6:List (List Nat):=(s19_d_6_0 ++ s19_d_6_1)
theorem s19_l_6:LN true s19_T 6 s19_d_6:=(LNa s19_l_6_0 s19_l_6_1)
def s19_x_6:=t16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:125=s19_d_6.length:=by decide +kernel
def s19_d_7:List (List Nat):=[[y3,y2,yb,y0,y4,y1],[yL,y3,y2,y0,y4,y1],[y3,y2,y0,yt,y4,y1],[ya,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yd,y1],[y2e,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yZ],[y3,y04,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1],[yF,y3,y2,y0,y4,y1],[yn,y3,y2,y0,y4,y1],[y3,y0n,y2,y0,y4,y1],[y3,y2,y0,y4,yc,y1],[y3,y2,y0,y4,y1,y9],[y3,y2,y0E,y0,y4,y1],[y3,y2,y0,y4,yg,y1],[yr,y3,y2,y0,y4,y1],[y0w,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yk],[yz,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yf],[yO,y3,y2,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7:LN true s19_T 7 s19_d_7:=lSF (nl:=125) (nx:=s19_x_6) (dH s19_P 1423 76 [0x212112e2090e0ba101010101e02bbbe2bc02112132bf2d80c10b70d20c03d33cf011d51d603d840b9c6f0e0401030d90d831312292e3db2e0dc2e012e032e0d0,0x2e042e2120e11010101022c72e212e401030c80f2b31311010019010c209c21010101005c970f10720b7027de31137f117f2101101101305053301e003f2140d,0xff12f130431310c29027f240c072011031f251f14013f153f1604f17f180b0dd410ba190010c201919010f0010f011900f02f0370cb31137f047dd0110130f05,0xdd31311010e21e20101e0041100f06701e22010213747401010301010304041e530113010110211031203010301e10311031e0010010e0f001101e20100f197,0x1e17674010106041e2010090e0f0110414011411040440f1a7031137674720b9027f26010306040f270df0b00f2833133133f29f2a010311f1bf1c1e02e0f1d,0x212e30e1ca0ca0ca0ca02e2cc2e012e032e0d02e0422f082e90f090f1e0f0a0c3c3f0bf0cc32bbbeb12c7b15c95f02f03b115b751f1ff2db1f06b1f19b1f1ab1,0xb822f0822cec4ceccc42f2f2f232f30f312aa2e0f325f335b85f345f54351f55153b845f22f56f5754b8f35f36b82e1f58f592e1192e2f372e012e032e0d02e0,0x422bc2e0b2757b27b27b27b272e3f382e3f392e0f3a5f3b5f075f3c5f07f3df3ef07010f5a0c001cec4f372e003f5b101f5c304f5df5e0b0b4420b3200f1000c,0xbb30b30b30b3022cec422f382f3f2f5f2f402b40f410f420f430b4b4f44f45b42e03212e3131313113113132e3f602e0f612232e0b52e042e312e53113466431,0x3121e021ef302f2f2f3f221221e0312442441e2f621e2f634e12e0141e241e04112bfcd2cdf11cdf0464464664cd16b961f64f652f30f312f39f402442d7d722,0x4224e264464664f66f676f226b0f68f694b644f4646341d73412e01010010301030e110101010023cf32030f32f3a0311346640113e0033b503341f471013306,0x43131ef2091e4f6a1e1f0955f411e221e021f6b4e11f471e331454e051e141e34b61e14f6c1101010101021f6d01120131e0011401141010e01001101010100,0xf33f3b01e14e101e1f2010440441e33e111323cf3e021e03e3b53e04131313131311311313f1e55f4231134664331e0f201456533131b5f0dd9f0dc8f0d55f05,0x64464664f0d15df51f6ef6ff0a55f4364464664f7025f2252f71f72654e054b646b05454e3635153416b0b0010f730b00102b0f740b0b02044034b01f75016b0,0x3f766b0b6da0da0e2604040600f34f3c064464664044046046b04b044b644f4841ef60f0bf35f3df441e14e1121e021b51e14e11b51e2b51141e531e03e11132,0x343e023e043e043e01e131313131e233133f0cf36f3ef45311344f464e031134e1f484331e14]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7:=t16 s19_d_7
theorem s19_n_7:22=s19_d_7.length:=rfl
def s19_d_8:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s19_l_8:LN true s19_T 8 s19_d_8:=lSF (nl:=22) (nx:=s19_x_7) (dH s19_P 40 73 [0x9ba9bb9be9bc9bf9c19b79b6d2c0d3d5d6b9cfcfb6c6d0d0f0ed9dbdcb6c7c8b6b6c2c9b6]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 9:=lSr s19_B s19_l_8 (by decide +kernel)

def s20_T:=0xbcbebc00bcbebc
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(168430090,3,[1,3,4],false),(3284386755,4,[0,1,3,4],false),(65535,6,[0,3,1,2],false),(255,4,[0,1,2],false),(1426085120,4,[1,2,4],false),(572662306,3,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=1) s20_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s20_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s20_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s20_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s20_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) s20_B s0_B s0_L (by decide +kernel)) (zN))))))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,2,3),(1,2,3)]),(3,[]),(4,[]),(5,[]),(2,[(2,2,3),(1,4,0)]),(2,[(3,2,3),(1,4,0)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(2,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[2,3,4,5,7,9,10,11,12,13,15,18,19,20,21,23],[0,1,6,8,14,16,17,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[4,8,16,32,128,512,1024,2048,4096,8192,32768,262144,524288,1048576,2097152,8388608]
def s20_QM:List Nat:=[1,2,64,256,16384,65536,131072,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 17 17 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[0,4,3,5,2,17,16,18,19,13,1,21,23,12,20,14],[22,15,6,7,8,9,10,11,24,25]]
def s20_d_4:List (List Nat):=[[yO,y3,y04,yi,y4],[yO,y0i,y2,y0,y4],[yO,y1A,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4:=t16 s20_d_4
theorem s20_n_4:3=s20_d_4.length:=rfl
def s20_d_5:List (List Nat):=[[y3,y04,yi,y4,y1],[yO,y3,y04,y2,y0,y4],[yO,y3,y2,y0,yi,y4],[y0i,y2,y0,y4,y1],[yO,yF,y3,y2,y0,y4],[y1A,y2,y0,y4,y1],[yO,yn,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=lSF (nl:=3) (nx:=s20_x_4) (dH s20_P 20 24 [0xe0a45e02130b777100b8881]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5:=t16 s20_d_5
theorem s20_n_5:7=s20_d_5.length:=rfl
def s20_d_6:List (List Nat):=[[y3,y2,yb,y0,y4,y1],[yL,y3,y2,y0,y4,y1],[y3,y2,y0,yt,y4,y1],[ya,y3,y2,y0,y4,y1],[y3,y04,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1],[yF,y3,y2,y0,y4,y1],[yn,y3,y2,y0,y4,y1],[yO,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_6:LN true s20_T 6 s20_d_6:=lSF (nl:=7) (nx:=s20_x_5) (dH s20_P 203 114 [0x10e310e0110e1201040b90110e010e21020ba040e01001001001e20e43030030010201040bb0110e03030e01020bc04010e110013010110e230e01020b20430,0x500b270033101030530e0332112499498130b30311003921124b4340e03a0b4b00e0b50e01090e01020b6040e1a0b6b12ec1e52e178b0b12e5]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6:=t16 s20_d_6
theorem s20_n_6:9=s20_d_6.length:=rfl
def s20_d_7:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s20_l_7:LN true s20_T 7 s20_d_7:=lSF (nl:=9) (nx:=s20_x_6) (dH s20_P 42 48 [0x1517181b321122612b0b5b1bd21122662211226622622be2]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 8:=lSr s20_B s20_l_7 (by decide +kernel)

def s21_T:=0xaaffffecaaffffec
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[(50529027,4,[0,3,4],false),(808464432,4,[0,3,4],false),(858993459,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zC (mS (w:=0) s21_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s21_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s21_B s4_B s4_L (by decide +kernel)) (zN)))
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,31],[0,1,4,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s21_QM:List Nat:=[1,2,16,16777216,67108864,268435456,1073741824]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 3 3 127 25 7 128 (oL [72624976668147841,0x810204081020408,283691315109952]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[0,2,1]]
def s21_d_6:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s21_l_6:LN true s21_T 6 s21_d_6:=lSF (nl:=0) (nx:=[]) (dH s21_P 22 30 [0xe5201e50e510e210e220e220e01e1]) s21_cfg (LN0 true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 7:=lSr s21_B s21_l_6 (by decide +kernel)

def s22_T:=0x1e1e1e1e1e1e1e1e
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[]
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zN
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[2,4,8,16]
def s22_QM:List Nat:=[1,32,64,128]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 0 0 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0,1,2,3,4]]
def s22_d_1:List (List Nat):=[[yb,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_1:LN true s22_T 1 s22_d_1:=lSF (nl:=0) (nx:=[]) (dH s22_P 0 0 []) s22_cfg (LN0 true s22_T 0) rfl rfl (by decide +kernel)
def s22_x_1:=t16 s22_d_1
theorem s22_n_1:1=s22_d_1.length:=rfl
def s22_d_2:List (List Nat):=[[y3,yb,y0],[y2,yb,y0],[yb,y0],[y02,y2,y0],[yL,y3,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_2:LN true s22_T 2 s22_d_2:=lSF (nl:=1) (nx:=s22_x_1) (dH s22_P 2 2 [0]) s22_cfg s22_l_1 s22_n_1 rfl (by decide +kernel)
def s22_x_2:=t16 s22_d_2
theorem s22_n_2:5=s22_d_2.length:=rfl
def s22_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=5) (nx:=s22_x_2) (dH s22_P 5 5 [4660]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 4:=lSr s22_B s22_l_3 (by decide +kernel)

def s23_T:=0x35a035a035a035a
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(43605,4,[2,1,0],false),(3855,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=2) s23_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s23_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s23_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s23_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s23_B s0_B s0_L (by decide +kernel)) (zN)))))
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(2,[]),(0,[(1,1,2)]),(3,[]),(0,[]),(1,[]),(4,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,8,16,64,256,512]
def s23_QM:List Nat:=[1,4,32,128,1024,2048,4096,8192,16384,32768]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 10 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[1,2,4,10,11,7,8,9,0,3,5,6,12]]
def s23_d_3:List (List Nat):=[[y2,y0,yd,yg],[y0w,y2,y0,yd]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=0) (nx:=[]) (dH s23_P 3 3 [2048]) s23_cfg (LN0 true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3:=t16 s23_d_3
theorem s23_n_3:2=s23_d_3.length:=rfl
def s23_d_4:List (List Nat):=[[y2,y0,y4,yd],[y3,y2,y0,y4,yg],[y0w,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s23_l_4:LN true s23_T 4 s23_d_4:=lSF (nl:=2) (nx:=s23_x_3) (dH s23_P 19 21 [0x10e210134923a01b02014]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4:=t16 s23_d_4
theorem s23_n_4:3=s23_d_4.length:=rfl
def s23_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s23_l_5:LN true s23_T 5 s23_d_5:=lSF (nl:=3) (nx:=s23_x_4) (dH s23_P 25 28 [0x1102e332e0015061061015747b1]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 6:=lSr s23_B s23_l_5 (by decide +kernel)

def s24_T:=0xafbebc00afbebc
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(168430090,4,[1,3,4],false),(572662306,4,[2,3,4],false),(1426085120,4,[1,2,4],false),(255,4,[0,1,2],false),(50529027,4,[0,4,3],false),(65535,6,[0,3,1,2],false),(1431655765,6,[1,3,2,4],false),(5570645,4,[1,4,2],false),(65280,4,[0,1,2],false),(858993459,7,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=1) s24_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=1) s24_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=8) s24_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s24_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s24_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s24_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s24_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s24_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=8) s24_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s24_B s16_B s16_L (by decide +kernel)) (zN))))))))))
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(1,[(2,0,2)]),(2,[(1,0,2)]),(2,[(1,1,2),(1,0,2)]),(3,[]),(4,[]),(5,[(0,3,2),(1,3,2)]),(5,[(2,3,2),(1,4,0)]),(5,[(3,3,2),(1,4,0)]),(6,[(1,0,3)]),(5,[(1,0,3)]),(7,[(1,0,1)]),(6,[(1,2,3)]),(0,[]),(1,[(1,0,2)]),(2,[(1,1,2)]),(1,[]),(2,[(2,1,2)]),(2,[]),(8,[]),(5,[(3,0,3)]),(5,[(0,0,3)]),(5,[(1,0,2)]),(9,[(2,0,3)]),(9,[(3,1,3)]),(5,[(0,3,2)]),(5,[(1,3,2)]),(9,[(1,1,3)]),(5,[(2,3,2)]),(5,[(3,3,2)]),(7,[]),(6,[]),(5,[]),(9,[(1,1,2)]),(9,[(3,1,2)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(9,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[2,3,4,5,7,9,10,11,12,13,15,16,17,18,19,21,23],[0,1,6,8,14,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[4,8,16,32,128,512,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608]
def s24_QM:List Nat:=[1,2,64,256,16384,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 38 38 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0,4,5,2,1,13,9,19,18,16,11,10,23,32,12,31],[27,38,41,45,30,37,39,42,44,48,43,20,36,40,46,47],[49,51,35,15,26,50,52,54,29,56,8,14,24,25,53,55],[3,6,7,17,21,22,28,33,34,57]]
def s24_d_4:List (List Nat):=[[y3,y2O,y4,y1,y0q],[y4R,y3,y4,y1,y9],[y4R,y3,y4,y1,y0q],[yO,y3,y0z,y4,y0q],[y1x,y4,y1,y9,y0q],[yO,y4S,y0,y4,y9],[yY,y3,y4,y2Q,y9],[yO,y1x,y0,y4,y9]]
set_option maxHeartbeats 0 in
theorem s24_l_4:LN true s24_T 4 s24_d_4:=lSF (nl:=0) (nx:=[]) (dH s24_P 3 3 [64]) s24_cfg (LN0 true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4:=t16 s24_d_4
theorem s24_n_4:8=s24_d_4.length:=rfl
def s24_d_5:List (List Nat):=[[y3,yt,y4,y1,y9,y0q],[y3,y0,y2O,y4,y1,y9],[y79,y3,y0,y4,y1,y9],[y3,y0,y4,y07,y9],[y3,y0,y4,y1,y9,y7a],[y3,y4M,y0,y4,y1,y9],[ya,y3,y4,y1,y9,y0q],[y3,y0z,y4,y1,y9,y0q],[y3,y0z,y4,y1,y0q],[yO,y3,y0z,y0,y4,y9],[yY,y3,y4,y1,y9,y0q],[yO,y3,y0,y4,y9,y0q],[y4S,y0,y4,y1,y9],[y3G,yY,y3,y4,y1,y9],[y3G,yO,y3,y0,y4,y9],[yY,y1x,y0,y4,y1,y9],[y1x,y0,y4,y1,y9],[yY,y7b,y0,y4,y1,y9],[yO,yY,y3,y0,y4,y9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=lSF (nl:=8) (nx:=s24_x_4) (dH s24_P 70 95 [0xb6343b604d50110440e040e04bb20e0c2d6b722b7bc00213b71300d7bf44bbbd031bf3313bc0e1cf0bc0cfb8440b83]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5:=t16 s24_d_5
theorem s24_n_5:19=s24_d_5.length:=rfl
def s24_d_6:List (List Nat):=[[y3,y0,yt,y4,y1,y9],[y3,y2,yt,y4,y1,yk],[y1y,y3,y2,y0,y4,y1],[y3,y2,y0,y0F,y1],[y3,y11,y2,y0,y1],[y3,y2,y0,y4,y1,y07],[ya,y3,y0,y4,y1,y9],[ya,y3,y2,y4,y1,yk],[y3,y2,y0,y2h,y1],[y12,y3,y2,y0,y1],[y3,y0,y4,y1,y9,y1z],[y0P,y3,y0,y4,y1,y9],[y3,y0z,y0,y4,y1,y9],[y3,y0,y4,y1,y9,y0q],[y3G,y3,y0,y4,y1,y9],[yY,y3,y0,y4,y1,y9],[yO,y3,y0,y4,y9],[y0x,y2,y0,y4,y1],[y3,y2,y0,y2P,y1],[y3,y2,y0,y1Q,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=lSF (nl:=19) (nx:=s24_x_5) (dH s24_P 638 104 [0xe360e030b00b60103010b00bb0c20b0a44223b335b0b0d0d05c8b01516113133003003499406301331005500b0b0d855b04040e238030530538002404342427,0x4220302027022838310104040e21010411401e001e2024041141101010030302c0b7224242c820e010113130e537001100c0b700110bc0bf0e160060630c00bd,0xaa442b02c8722112d922b355b3353b3c02e033004040050e05101e00101005404114114114110110110101e230034934053038314040e230300540497491050,0x10e060e7aa331010030744da0b130e53010603030060060e0600aa33440e43010b1010d1d200b8c300d2c422b6bd0030300b8c30bed1bec9c513132e20e2ca0e,0x60e13700110b5b50c90e2c6dbcb223d30cc0d436bec913311b120e2cdcd0be0c6cdce2231131e631173a3a3e2a3a1331c4c5cbce11313704040e23503503030,0x5404349497499030505705583833030e0500230303030022023321272210301020113832020e21010101002201e70110110101e2]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6:=t16 s24_d_6
theorem s24_n_6:20=s24_d_6.length:=rfl
def s24_d_7:List (List Nat):=[[y3,y2,y0,yt,y4,y1],[ya,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yd,y1],[y2e,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yZ],[y3,y0,y4,y1,y9],[y3,y2,y0E,y0,y4,y1],[y3,y2,y0,y4,yg,y1],[yr,y3,y2,y0,y4,y1],[y0w,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yk],[yz,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yf],[yO,y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s24_l_7:LN true s24_T 7 s24_d_7:=lSF (nl:=20) (nx:=s24_x_6) (dH s24_P 918 16 [0x404006206020226060606002940542050249494949b649b006605805505bb05b051055801b01055c201b08b9b00250242024202201228b702e01bc012bf02214,0x242002020626b406056056b40022402424242bd42202802202b8022c08b984040e2361360101130538005404341420502494974910301020502050501366131,0x31105a7010150149014201050102311013101314040050e0531013613030054043414114110301010113134040050e0510567016166010110540494149b24914,0x205024905010501020502051e35c30501585c46e1b66bd17611b2616be6c517711b2b21cac6cbd31b211cc11717b1e02020010506010e1101010100112120102,0x201e70121e001e001e12101e00101e23532358328383383368b43536358d435312e113312238328dc177271121321e377271322173138113887310205020602e,0x2e0011328012702113030e050023030303002201331127221013212102702113131e051e061e0dd1e021181e825a225a21e1b91e22e11ec21e825b3225bbb3,0x2b815b3115b31b3655b36552e117211b5b22b5122b5b522b5b5177271121221e87811782e00205020602e002e001101228ce02121de22b52020e050021050105,0x220122112b22210270210122121e2383838383e213131353631c7e11331e638321e0331e438321e43131e551e061e071e021e071e021e3ab9ab9ab9ab91e5c,0x1e11e3c11cc1ef10]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7:=t16 s24_d_7
theorem s24_n_7:14=s24_d_7.length:=rfl
def s24_d_8:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s24_l_8:LN true s24_T 8 s24_d_8:=lSF (nl:=14) (nx:=s24_x_7) (dH s24_P 42 84 [0xb1bab4b1b4b6b4bbb4c2b4b7b4bcb4b2b1bab1bab1bab1bab1babfb1bab2bdb8c3c4b2bec5b2b2cac6b2]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 9:=lSr s24_B s24_l_8 (by decide +kernel)

def s25_T:=0x6e6e6e6e6e6e6e6e
def s25_R:List Nat:=[0,1,2]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[]
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zN
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[2,4,8,32,64]
def s25_QM:List Nat:=[1,16,128]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 0 0 7 5 3 8 4681 32767 s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[0,1,2,3]]
def s25_d_1:List (List Nat):=[[y3,y7c],[y7d,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_1:LN true s25_T 1 s25_d_1:=lSF (nl:=0) (nx:=[]) (dH s25_P 0 0 []) s25_cfg (LN0 true s25_T 0) rfl rfl (by decide +kernel)
def s25_x_1:=t16 s25_d_1
theorem s25_n_1:2=s25_d_1.length:=rfl
def s25_d_2:List (List Nat):=[[yp,y3,y2],[ym,y3,y2],[y3,y04,y2],[yF,y3,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_2:LN true s25_T 2 s25_d_2:=lSF (nl:=2) (nx:=s25_x_1) (dH s25_P 2 2 [1]) s25_cfg s25_l_1 s25_n_1 rfl (by decide +kernel)
def s25_x_2:=t16 s25_d_2
theorem s25_n_2:4=s25_d_2.length:=rfl
def s25_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=4) (nx:=s25_x_2) (dH s25_P 4 4 [291]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 4:=lSr s25_B s25_l_3 (by decide +kernel)

def s26_T:=0xbcfefc00bcfefc
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(168430090,3,[1,3,4],false),(5570645,4,[1,2,4],false),(1431633920,4,[1,2,3],false),(3284386755,5,[1,0,3,4],false),(3435934515,7,[0,2,3,1],false),(572662306,3,[2,3,4],false),(4042264335,7,[0,1,3,2],false),(16711680,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=1) s26_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s26_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=16) s26_B s1_B s1_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s26_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) s26_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=1) s26_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s26_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=16) s26_B s2_B s2_L (by decide +kernel)) (zN))))))))
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,3,1)]),(5,[]),(6,[(1,1,3)]),(4,[(3,1,3)]),(6,[(3,1,3)]),(4,[(1,3,2),(3,0,4)]),(7,[(3,0,1)]),(6,[(1,3,2),(3,0,4)]),(7,[(3,0,2)]),(7,[]),(4,[(1,3,2)]),(6,[(1,3,2)]),(4,[]),(6,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,23],[0,1,8,16,17,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,8388608]
def s26_QM:List Nat:=[1,2,256,65536,131072,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 18 18 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[0,1,2,5,3,4,6,13,18,10,21,22,19,20,24,7],[23,28,8,9,25,26,27,29,31,11,12,30,32,33,34,14],[35,36,37,38,15,39,16,17]]
def s26_d_3:List (List Nat):=[[y3,yi,y4,y4T]]
set_option maxHeartbeats 0 in
theorem s26_l_3:LN true s26_T 3 s26_d_3:=lSF (nl:=0) (nx:=[]) (dH s26_P 0 0 []) s26_cfg (LN0 true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3:=t16 s26_d_3
theorem s26_n_3:1=s26_d_3.length:=rfl
def s26_d_4:List (List Nat):=[[y3,yi,y4,y3A,y1],[y3,y2,y0,y4,y4T],[y7e,y3,yi,y4,y1],[y0i,y0,y4,yc,y1],[y1A,y2,y4,yg,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=1) (nx:=s26_x_3) (dH s26_P 4 4 [2176]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:5=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y3,y2,y0,y4,y3A,y1],[y3,y04,yi,y4,y1],[y3,y0,yi,y4,yc,y1],[y0p,y3,y0,yi,y4,y1],[y3,y2,yi,y4,yg,y1],[yr,y3,y2,yi,y4,y1],[y3,y2,y0,y4,y1i,y1],[y1w,y3,y2,y0,y4,y1],[y0i,y2,y0,y4,y1],[y3,y2,y0,y4,y2M,y1],[yF,y3,y0,y4,yc,y1],[y1A,y2,y0,y4,y1],[y3,y2,y0,y4,yI,y1],[yn,y3,y2,y4,yg,y1],[y0e,y2,y0,y4,yc,y1],[y0e,y2,y0,y4,y1],[y1O,y3,y2,y0,y4,y1],[y3,y2,y0,y2N,y4,y1],[y0x,y2,y0,y4,yg,y1],[y0x,y2,y0,y4,y1],[yX,y3,y2,y0,y4,y1],[y3,y2,y2S,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=5) (nx:=s26_x_4) (dH s26_P 49 60 [0x108b120e04800b20e05034160105240a3a0b400b00b00b71b89001bebf30]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=t16 s26_d_5
theorem s26_n_5:22=s26_d_5.length:=rfl
def s26_d_6:List (List Nat):=[[y3,y2,yb,y0,y4,y1],[yL,y3,y2,y0,y4,y1],[y3,y2,y0,yt,y4,y1],[ya,y3,y2,y0,y4,y1],[y3,y04,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1],[yF,y3,y2,y0,y4,y1],[yn,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yc,y1],[y0p,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yg,y1],[yr,y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_6:LN true s26_T 6 s26_d_6:=lSF (nl:=22) (nx:=s26_x_5) (dH s26_P 303 109 [0x10e411010e0110e110102020e110e210102020e01001001001e00e5110303003001010102020e13030e01010202010e110013010e340e0801020b430b10e133,0x101030b140e0b2a5544b0b5661b3b915225140ba041100451bb4142260e0440b633b40e0bc0e01050e0c00102050e140bd00b71e2010c1c2b2b61131e09b80b3,0xc31317c455272251001e00c54031322711a31311931e2010c6c7b0bd3b34c80101e0990017c966272260e2ca030e01020700b50e1190]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6:=t16 s26_d_6
theorem s26_n_6:12=s26_d_6.length:=rfl
def s26_d_7:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_7:LN true s26_T 7 s26_d_7:=lSF (nl:=12) (nx:=s26_x_6) (dH s26_P 37 50 [0x181b11b21a1e2212b0b5b3b91babb1cb2251b6bc1cc2261217]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 8:=lSr s26_B s26_l_7 (by decide +kernel)

def s27_T:=0x6f606f606f606f6
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(65280,4,[0,1,2],false),(255,4,[2,0,1],false),(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(43690,3,[3,1,2],true),(52428,3,[3,0,2],true)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=8) s27_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s27_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s27_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s27_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=1) s27_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=2) s27_B s13_B s13_L (by decide +kernel)) (zN))))))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(1,1,0),(2,2,0)]),(1,[(2,1,0),(1,2,0)]),(0,[(2,0,2),(2,1,2)]),(1,[(2,1,0)]),(2,[]),(1,[(1,1,0)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(2,2,0)]),(3,[]),(1,[(1,2,0)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(4,[]),(5,[]),(1,[]),(0,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[2,4,16,32,64,128,512,1024]
def s27_QM:List Nat:=[1,8,256,2048,4096,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 18 18 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[4,5,7,10,18,19,6,20,21,9,11,14,12,15,0,1],[2,3,8,13,16,17]]
def s27_d_3:List (List Nat):=[[y0,yt,yi,y4],[yF,y0,yt,y4],[ym,y0,yi,y4],[ym,yF,y0,y4]]
set_option maxHeartbeats 0 in
theorem s27_l_3:LN true s27_T 3 s27_d_3:=lSF (nl:=0) (nx:=[]) (dH s27_P 4 8 [3014964662]) s27_cfg (LN0 true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3:=t16 s27_d_3
theorem s27_n_3:4=s27_d_3.length:=rfl
def s27_d_4:List (List Nat):=[[y2,y0,yt,y4],[ym,y2,y0,y4],[y3,y0,yi,y4],[yF,y3,y0,y4]]
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=4) (nx:=s27_x_3) (dH s27_P 32 36 [0x450162621610780b74793ab1ab13a39589b8]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:4=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=4) (nx:=s27_x_4) (dH s27_P 30 37 [0x1b0131b0415b002103b2738b202200b922ba0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 6:=lSr s27_B s27_l_5 (by decide +kernel)

def s28_T:=0x3de03de03de03de
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(21845,4,[1,2,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=0) s28_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s28_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s28_B s3_B s3_L (by decide +kernel)) (zN)))
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[2,4,8,16,64,128,256,512]
def s28_QM:List Nat:=[1,32,1024,2048,4096,8192,16384,32768]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 3 3 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0,1,2]]
def s28_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=0) (nx:=[]) (dH s28_P 12 16 [4756628500804321]) s28_cfg (LN0 true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 6:=lSr s28_B s28_l_5 (by decide +kernel)

def s29_T:=0x2de02de02de02de
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(43690,3,[3,2,1],true),(255,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zC (mS (w:=0) s29_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s29_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=1) s29_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) s29_B s3_B s3_L (by decide +kernel)) (zN))))
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,4,8,16,64,128,512]
def s29_QM:List Nat:=[1,32,256,1024,2048,4096,8192,16384,32768]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 4 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[1,0,3,2,4]]
def s29_d_4:List (List Nat):=[[ym,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s29_l_4:LN true s29_T 4 s29_d_4:=lSF (nl:=0) (nx:=[]) (dH s29_P 1 1 [1]) s29_cfg (LN0 true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4:=t16 s29_d_4
theorem s29_n_4:1=s29_d_4.length:=rfl
def s29_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s29_l_5:LN true s29_T 5 s29_d_5:=lSF (nl:=1) (nx:=s29_x_4) (dH s29_P 20 23 [0xe31341232310e010e21212]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 6:=lSr s29_B s29_l_5 (by decide +kernel)

def s30_T:=0x6fe06fe06fe06fe
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=0) s30_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s30_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s30_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=8) s30_B s1_B s1_L (by decide +kernel)) (zN))))
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[2,4,8,16,32,64,128,512,1024]
def s30_QM:List Nat:=[1,256,2048,4096,8192,16384,32768]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 4 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[2,0,1,3,4]]
def s30_d_4:List (List Nat):=[[y3,y2,yb,y0,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=0) (nx:=[]) (dH s30_P 1 1 [1]) s30_cfg (LN0 true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4:=t16 s30_d_4
theorem s30_n_4:1=s30_d_4.length:=rfl
def s30_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_5:LN true s30_T 5 s30_d_5:=lSF (nl:=1) (nx:=s30_x_4) (dH s30_P 26 27 [0x1412100100131320020023230e1]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 6:=lSr s30_B s30_l_5 (by decide +kernel)

def s31_T:=0x7fa07fa07fa07fa
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=2) s31_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s31_B s25_B s25_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s31_B s6_B s6_L (by decide +kernel)) (zN))))
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[2,8,16,32,64,128,256,512,1024]
def s31_QM:List Nat:=[1,4,2048,4096,8192,16384,32768]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 5 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0,3,1,4,2,5,6]]
def s31_d_4:List (List Nat):=[[y3x,y3,y2,y0,y4],[y3,y2,y0,y4,yd]]
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=0) (nx:=[]) (dH s31_P 5 5 [9218]) s31_cfg (LN0 true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4:=t16 s31_d_4
theorem s31_n_4:2=s31_d_4.length:=rfl
def s31_d_5:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s31_l_5:LN true s31_T 5 s31_d_5:=lSF (nl:=2) (nx:=s31_x_4) (dH s31_P 18 22 [0xe1201e356330020e521e1]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 6:=lSr s31_B s31_l_5 (by decide +kernel)

def s32_T:=0x1fe01fe01fe01fe
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=0) s32_B s22_B s22_L (by decide +kernel)) (zN)
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[1,2,3,4,5,6,7,8],[0,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[2,4,8,16,32,64,128,256]
def s32_QM:List Nat:=[1,512,1024,2048,4096,8192,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 1 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0]]
def s32_d_4:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=0) (nx:=[]) (dH s32_P 2 3 [236]) s32_cfg (LN0 true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 5:=lSr s32_B s32_l_4 (by decide +kernel)

def s33_T:=8724891056406334
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(16711680,4,[0,1,2],false),(21845,4,[3,1,2],false),(255,4,[0,1,2],false),(1431633920,4,[1,2,3],false),(2290649224,3,[4,2,3],true),(3342387,4,[0,2,4],false),(286331153,3,[2,3,4],false),(1431655765,6,[1,2,3,4],false),(1347440720,3,[4,1,3],true),(2863289685,6,[1,3,2,0],false),(84215045,3,[1,3,4],false),(50529027,3,[0,3,4],false),(2779096485,6,[1,3,0,4],false),(858980352,4,[0,2,3],false),(858993459,6,[0,2,3,4],false),(16711935,6,[0,4,1,2],false),(4042264335,5,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=16) s33_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s33_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s33_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=16) s33_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=3) s33_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) s33_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=0) s33_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s33_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=4) s33_B s13_B s13_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s33_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=0) s33_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s33_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s33_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=16) s33_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s33_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=0) s33_B s31_B s31_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s33_B s32_B s32_L (by decide +kernel)) (zN)))))))))))))))))
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,1,0),(2,2,0)]),(0,[(2,0,1)]),(2,[(3,1,0)]),(3,[(1,0,2),(1,1,2)]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(1,1,0)]),(7,[(1,0,2),(1,1,2)]),(1,[(3,0,1)]),(3,[(2,0,2)]),(1,[(2,2,0)]),(3,[(1,1,2)]),(1,[(1,2,0)]),(8,[]),(2,[(3,2,0),(1,3,1)]),(9,[(3,0,2),(1,4,1)]),(5,[(2,0,2)]),(10,[]),(11,[]),(5,[(0,0,2)]),(1,[]),(12,[(1,2,1)]),(2,[(1,0,1)]),(13,[]),(14,[(1,0,1)]),(7,[(1,1,2)]),(7,[(2,1,2)]),(14,[(1,1,2),(0,4,3)]),(13,[(1,1,2)]),(7,[(2,0,2)]),(2,[(1,0,2)]),(15,[(3,3,0),(1,4,2)]),(2,[(3,2,0)]),(12,[(2,1,2)]),(0,[]),(12,[]),(7,[(1,0,2)]),(7,[]),(15,[(1,0,3)]),(15,[(3,0,3)]),(7,[(3,0,2)]),(15,[(0,3,0)]),(15,[(3,3,0)]),(2,[]),(16,[]),(14,[]),(15,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[1,2,3,4,5,8,9,10,11,12,13,14,15,17,18,19,20],[0,6,7,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[2,4,8,16,32,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576]
def s33_QM:List Nat:=[1,64,128,65536,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 50 50 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[6,7,0,5,3,16,20,2,8,37,23,46,21,25,26,49],[40,41,22,48,10,13,39,42,33,28,27,15,29,9,35,53],[14,19,32,58,59,38,51,52,54,63,30,50,55,64,24,57],[61,62,65,79,45,56,60,66,71,131,44,67,69,72,73,75],[86,88,90,31,92,97,134,145,68,80,82,87,89,94,98,102],[103,104,105,146,70,17,74,78,81,84,91,93,95,96,101,106],[109,113,116,117,129,130,135,141,144,160,172,83,99,100,108,112],[115,118,119,121,124,125,126,127,128,132,133,137,143,159,11,76],[77,85,107,110,111,114,120,122,136,138,139,140,142,147,148,162],[175,178,179,180,202,12,123,34,36,149,150,155,156,157,161,164],[165,173,174,176,181,214,215,216,219,221,236,239,240,47,1,151],[152,153,154,158,163,166,167,168,169,170,171,177,43,182,183,184],[185,187,188,189,192,193,196,197,198,199,203,204,205,206,210,211],[212,213,217,222,225,226,227,230,237,238,243,244,4,18,186,190],[191,194,195,200,201,207,208,209,218,220,223,224,228,229,231,232],[233,234,235,241,242]]
def s33_d_2:List (List Nat):=[[y0,yI,y7f],[yA,yy,y2T]]
set_option maxHeartbeats 0 in
theorem s33_l_2:LN true s33_T 2 s33_d_2:=lSF (nl:=0) (nx:=[]) (dH s33_P 1 1 [2]) s33_cfg (LN0 true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2:=t16 s33_d_2
theorem s33_n_2:2=s33_d_2.length:=rfl
def s33_d_3:List (List Nat):=[[y3,y1B,yI,y1],[yb,yI,y1R,y1],[yb,y1B,yI,y1],[y0,y14,yI,yy],[y1j,y0,yI,yy],[yr,yb,y14,yI],[y1j,yr,yb,yI],[y2j,y2,y1R,y1],[yr,yX,yb,y05],[y2k,yy,yg,y1],[y0W,yA,yy,yg],[y1C,yA,yy,yg],[yA,y15,yy,yg],[y1S,yA,yy,yg],[yA,yy,y05,yg],[y08,yA,yy,yg],[y4U,yA,yg,y1],[y2,y0,yA,y2T],[y7g,y2,yA,yg],[y2,yA,y2T,yg],[y2,yA,y2T],[y4V,y0a,y0,yx]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3:LN true s33_T 3 s33_d_3:=lSF (nl:=2) (nx:=s33_x_2) (dH s33_P 18 28 [0xd022f73274cb22fa1f732e1cb277]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_x_3:=t16 s33_d_3
theorem s33_n_3:22=s33_d_3.length:=rfl
def s33_d_4_0:List (List Nat):=[[yb,y0,y4,y4W,y1],[yJ,y13,y0,y4,y1],[y13,yb,y4,yg,y1],[y1g,y2,yb,yg,y1],[yJ,y1N,y0,y4,y1],[yH,y2,y0,y4,yx],[yH,y3,y4,yI,y1],[yn,y3,y4,y1B,y1],[y3H,yb,y4,yg,y1],[y2,y2l,y4,y1k,y1],[yn,yb,y0,y4,y14],[y06,yb,y4,yI,y1],[yH,yb,y4,yI,y1],[y0,yI,yy,y1],[yr,yb,yI,y1],[y7,yb,y0,yI,y1],[yb,y0,y4,y14,yI],[y1j,yb,y0,y4,yI],[yn,yb,y4,y1R,y1],[yn,yb,y4,y1B,y1],[yb,y0,y7h,y4,y1],[yn,yb,y0,y4,y05],[yn,yb,y4,y05,yg],[y08,yn,yb,y4,yg],[yJ,y0,y3I,yc,y1],[yJ,y4X,y0,yc,y1],[yb,y0,y7i,y4,y1],[y2,y0O,y4,y1R,y1],[y2j,y2,y06,y4,y1],[y2j,y2,yb,yg,y1],[y2,yb,y1B,yg,y1],[yH,y2,y0,y4,y15],[y3J,y0,y4,yy,y1],[y0X,y2,y0,y4,y15],[yJ,y7j,y0,y4,y1],[yJ,y0,y7k,y4,y1],[yr,yX,yb,yg,y1],[yX,yb,y0,y4,y05],[y08,yX,yb,y0,y4],[yr,y2,yb,y05,yg],[y08,yr,y2,yb,yg],[yX,y2l,yb,y4,y1],[y4Y,yX,yb,y4,y1],[yX,yb,y4,y05,yg],[y08,yX,yb,y4,yg],[y2,y2l,y4,y4Z,y1],[y1D,y3K,yb,y4,y1],[y2m,y0,yA,yc,y1],[y0,yA,yc,y2U,y1],[y2k,y0,yA,yc,y1],[y3L,y0,yA,yc,y1],[y0,y0W,yA,yc],[y1C,y0,yA,yc],[y0,yA,yy,yg,y1],[yA,yy,yg,y1],[y2m,y0,y4,yy,y1],[y2k,y0,y4,yy,y1],[yJ,y0,yA,yy,y1],[y0,y4,y0W,yA,yy],[y1C,y0,y4,yA,yy],[y0,y4,yA,y15,yy],[y1S,y0,y4,yA,yy],[y2,y2m,yA,yg,y1],[y2k,y2,yA,yg,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_0:LN true s33_T 4 s33_d_4_0:=lSF (nl:=22) (nx:=s33_x_3) (dH s33_P 92 15 [0x230d00d0cb0cc0110e1c4cd00d1da2c4d12cdda2cb8cc88d40d40e1c8e10747747e2477c902c272b9c9db2d522d6ced2d702c92f43f5adbf43274d5f5ad6f432,0x2cef5adc774c9ba]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_1:List (List Nat):=[[y2,y0,y0W,yA,yg],[y1C,y2,y0,yA,yg],[y2,y0W,yA,yg],[y1C,y2,yA,yg],[y2,yA,y05,yg],[y08,y2,yA,yg],[y0,y4U,y4,yA,y1],[y2,y2m,y4,y2U,y1],[y2,y0,y4,y0W,y2U],[y1E,y0,y4,yA,y1],[y3L,y2,y0,y4,y0W],[y2,y0,y14,yI,yd],[y1j,y2,y0,yI,yd],[y0X,y2,y0,y4,yx],[y2,y0y,y2V,y4,y1],[y2,y0,y2V,y4,yx],[y1E,y0y,y0,y4,y1],[y4V,y0a,y0,yd,y1],[y0a,y1E,y0,y4,yx],[y1E,y0,y4,yx],[y0a,y50,y0,y4,yx],[y3,y0,y14,yI,yc],[y1j,y3,y0,yI,yc],[yr,y3,yI,y1i,y1],[yr,y3,y2,y14,yI],[y1j,yr,y3,y2,yI],[yJ,y2n,y0,yc,y1],[yJ,y0X,y0,yc,y1],[y0X,y0,y4,yc,y15],[yJ,y0,yc,y15],[y1S,yJ,y0,yc],[yr,yX,y3,y2,y05]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_1:LN true s33_T 4 s33_d_4_1:=lSF (nl:=22) (nx:=s33_x_3) (dH s33_P 70 114 [0x4f00244db4774f0d7e047e0f01f192d5277d244c5c0ba7e0c074d77dc0b985f1af1a4c4fa2cd200dddd0e0f432f1ae00c4cd2d1da0e12c60c8]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4:List (List Nat):=(s33_d_4_0 ++ s33_d_4_1)
theorem s33_l_4:LN true s33_T 4 s33_d_4:=(LNa s33_l_4_0 s33_l_4_1)
def s33_x_4:=t16 s33_d_4
set_option maxHeartbeats 0 in
theorem s33_n_4:96=s33_d_4.length:=by decide +kernel
def s33_d_5_0:List (List Nat):=[[y13,yb,y0,y4,y1],[yJ,y2,y0,yt,y4,y1],[y2,yb,yt,y4,yg,y1],[yr,y2,yb,yt,y4,y1],[y1g,y2,yb,y0,y4,y1],[y1N,yb,y0,y4,y1],[y2,yb,y0,y4,y0F,y1],[yJ,ya,y2,y0,y4,y1],[ya,y2,yb,y4,yg,y1],[y0k,yb,y0,y4,y1],[y2,y06,y0,y4,yd,y1],[yH,y2,y0,y4,yd,y1],[yJ,y2,y0,yd,y1],[y0a,y2,yb,y0,y4,y1],[y2,yb,y0,y4,yx],[yH,yT,y2,y0,y4,y1],[y3,yb,y0,y4,yI,y1],[yH,yn,y3,y4,y1],[yJ,yn,y3,y0,y4,y1],[yn,y3,yb,y4,yg,y1],[y3,y06,y0,y4,yc,y1],[yH,y3,y0,y4,yc,y1],[yJ,y3,y0,yc,y1],[y3,y2,y0,y4,y1R,y1],[y3,y2,y06,y4,yg,y1],[yr,y3,y2,y0O,y4,y1],[y2j,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1B,y1],[yr,yH,y3,y2,y4,y1],[yr,y3,y2,yb,yg,y1],[y2,yb,y4,yg,y1k,y1],[y0x,y2,yb,y4,yg,y1],[yX,y3,yb,y4,yg,y1],[y3,y2,y2l,y4,yg,y1],[y51,y3,y2,y4,yg,y1],[y3,y2,yb,y4,y05,yg],[y08,y3,y2,yb,y4,yg],[yr,y2J,y2,yb,y4,y1],[yr,y3,y2,y52,y4,y1],[yr,y3,y2,y3K,y4,y1],[yn,yb,y0,y4,yI,y1],[yb,y0,y4,yI,y1],[y1D,yb,y0,y4,y1],[yn,y53,yb,y0,y4,y1],[yn,y06,yb,y4,y1],[yH,yn,yb,y0,y4,y1],[yH,yn,yb,y4,y1],[yn,y0,y4,yy,y1],[yJ,yn,yb,y0,y4,y1],[yJ,yn,y0,y4,y1],[yn,y1l,yb,y0,y4,y1],[yn,yb,y0,y4,yg,y1],[yn,yb,y4,yg,y1],[yr,yn,yb,y4,y1],[yB,yn,yb,y0,y4,y1],[y7,yn,yb,y0,y4,y1],[y06,yb,y0,y4,yc,y1],[yH,yb,y0,y4,yc,y1],[yJ,yb,y0,yc,y1],[yJ,y0,yc,y1],[y06,yb,y0,y4,y1,y9],[yH,yb,y0,y4,y1,y9],[y1l,yb,y0,y4,y9],[yb,y0z,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0:LN true s33_T 5 s33_d_5_0:=lSF (nl:=96) (nx:=s33_x_4) (dH s33_P 411 6 [0x3201d00220e0cbcc6811cb01cc18c42816110126c423e00b1220e0cd5b101b121cd05130720633220e01e000300d110302210e2220e01243b700b70b70d10b70,0xab7b730e03da08628008d4800da0088080880b9b980e21002028080e28220d3086242102e00050d405201ba51c8c91c4b2251b9b951c9c0c5616161ba10e0611,0xdbb3d5d601ce10881161d21e1001d7dc2f0022330101220e01e020e1d5080f0d808bf808080f01800d6008800101ce0e122110010e038e408e1001e12211f190,0x38116ddb3b9be1e122118816f02f031e18861bac161d2112211b322d713080018022028080e1282208f1b8f041002822b21001b222b212208202f4482e182e08,8389355]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_1:List (List Nat):=[[y2,yb,y0,y4,y1R,y1],[y2,y06,y0O,y4,y1],[y2,y06,y0,y4,yy,y1],[y2,y06,yb,y4,yg,y1],[yJ,y2,y0,y0O,y4,y1],[y2,y1l,y0,y0O,y4,y1],[y2,yb,y0O,y4,yg,y1],[yr,y2,yb,y0O,y4,y1],[y2j,y2,yb,y0,y4,y1],[y2,yb,y0,y4,y1B,y1],[yH,y2,y0,y4,yy,y1],[yH,y3M,y2,y0,y4,y1],[yH,y2,yb,y4,yg,y1],[yr,yH,y2,yb,y4,y1],[y2,yb,y0,y4,y7l,y1],[yJ,y2R,y2,y0,y4,y1],[y2R,y2,yb,y4,yg,y1],[yJ,y2,y0,yy,y1],[y0X,y2,yb,y0,y4,y1],[y2,yb,y0,y4,y15],[y0k,y0,y4,yy,y1],[y2,y2n,y0,y4,yy,y1],[y0X,y2,y0,y4,yy,y1],[y2,y0,y4,y15,yy],[y1S,y2,y0,y4,yy],[y2,yb,y0,y3I,y4,y1],[yJ,y2,y0,y3I,y4,y1],[yJ,y2,y4X,y0,y4,y1],[y2,yb,y0,y7m,y4,y1],[y2,yb,y0,y54,y4,y1],[yX,yb,y0,y4,yg,y1],[yX,yb,y0,y4,y1],[yr,y2,yb,yg,y1],[y2,yb,y0,y4,y05,yg],[y2,yb,y0,y4,y05],[y08,y2,yb,y0,y4,yg],[yX,yb,y4,yg,y1],[y2,y2l,yb,y4,yg,y1],[y2,yb,y4,yg,y4Z,y1],[y4Y,y2,yb,y4,yg,y1],[y51,y2,yb,y4,yg,y1],[y2,yb,y4,y05,yg],[y08,y2,yb,y4,yg],[y1D,yr,yb,y4,y1],[yr,y2,yb,y52,y4,y1],[yr,y2,y3K,yb,y4,y1],[yb,y0,y55,y4,y1],[y1T,yb,y0,y4,y1],[y0,yA,yc,y1],[y0,y4,yA,yy,y1],[y2,y0,yA,yg,y1],[y2,yA,yg,y1],[y2,y2m,y0,y4,yA,y1],[y2,y0,y4,yA,y2U,y1],[y2k,y2,y0,y4,yA,y1],[y3L,y2,y0,y4,yA,y1],[y2,y0,y4,y0W,yA],[y1C,y2,y0,y4,yA],[yr,y02,y2,yg,y1],[y02,y2,y4,y05,yg],[y08,y02,y2,y4,yg],[y1g,y2,y0,yd,y1],[y2,y0,yt,y4,yx],[y3,y2,y0,y4,y4W,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1:LN true s33_T 5 s33_d_5_1:=lSF (nl:=96) (nx:=s33_x_4) (dH s33_P 535 73 [0xf0d810f4582b12a280e180880f4580f1c10e01b9008cb00cc8d828620220f1c0d8f010182f0e2010f1d30be1f0e200c1100202b12cd05102210e0220e012040b,0x700b7020f1d0b702b7b70f0f1072e01e00e010e110f30b700b70240b7b70f30b702e20c6022702e00208282f1ef1bf462f04200131e0f05f10f06330e0110220,0xe01e1622151f0522f11f07cff02cff10f1124c2cfddb2b2aab2e1a2af08f03b3f06f07b9be1e12211f1ff091f05f20f121b9f1ff21c8f21d8b22be1f0e2b2f09,0x54c0b2e1cff20b2e0f112e4b27c522f08f122e0f0711bac161d2226f2261e0b16f22c11330b222b2b10b122ab233100b2220b2e0f0af13f31f32100147747001,0x4f2377f1444774f151f1611f17f24001f47c71c272f332f2522f48f491e1f15100f345f26577477433f4af3554a5471f161e44774be5b9f264f2777f2844f367,0x7f374f4b7f0af1737f34f38f135f386f4c47574f31f24f26f5b773f325f39b74f234e1b7f3344f4a4f2744f4cf394e037e64c67f14772f25277f357f287e0355,0x775155c0b2c04f3644c0c04e057e24c52c57f377e256ba320e4bd0a33bdbd0bd0ad070242]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_2:List (List Nat):=[[y13,y3,y2,y4,yg,y1],[y1g,y3,y2,yg,y1],[y2,y0,y0F,yd,y1],[yr,y3,y2,y0F,y1],[y3,y2,y0y,y0,y4,yx],[y03,y3,y2,y0y,y0,y4],[y0a,y3,y2,y0,y4,yx],[y03,y0a,y3,y2,y0,y4],[y3,y1E,y0,y4,y1],[y2,y0,yI,yd,y1],[y2,y0y,y0,y4,yy,y1],[y0a,y2,y0,y4,yy,y1],[y2,y2n,y0,y4,yd,y1],[y0X,y2,y0,y4,yd,y1],[y2,y0,y4,yx,yy],[y03,y2,y0,y4,yy],[y2,y0,y2V,y4,yd,y1],[y3J,y2,y0,y4,yd,y1],[y0k,y2,y0y,y0,y4,y1],[y0a,y0k,y2,y0,y4,y1],[y0k,y2,y0,y4,yx],[y03,y0k,y2,y0,y4],[y0k,y2,y0,y2V,y4,y1],[y0k,y3J,y2,y0,y4,y1],[y0a,y2,y0y,y0,y4,y1],[y2,y0y,y0,y4,y1k,y1],[y2,y0y,y0,y4,yx,yd],[y03,y2,y0y,y0,y4,yd],[y2,y0,y4,yx,y1k],[y0a,y1E,y0,y4,yd,y1],[y1E,y0,y4,yd,y1],[y0a,y50,y0,y4,yd,y1],[y0a,y2,y0,y4,yx,yd],[y0a,y2,y0,y4,yx],[y03,y0a,y2,y0,y4,yd],[yn,y2W,y0,y4,y1],[y3,y0,yi,y4,yI,y1],[y1w,y3,y0,yc,y1],[y1w,y3,y2,yg,y1],[y3,y1A,y2,y4,yg,y1],[yn,y3,y2,y0,y4,y14],[y3,y0,yI,yc,y1],[y3,y0,y4,yI,y1i,y1],[yr,y3,y2,yI,y1],[y7,y3,y2,y0,yI,y1],[y3,y2,y0,y4,y14,yI],[y1j,y3,y2,y0,y4,yI],[yn,y3,y2,y0,y4,y05],[yn,y3,y2,y4,y05,yg],[y08,yn,y3,y2,y4,yg],[y3,y2n,y0,y4,yc,y1],[y0X,y3,y0,y4,yc,y1],[y1D,y0,y4,yy,y1],[y2n,y0,y4,yc,yy,y1],[y0X,y0,y4,yc,yy,y1],[yJ,y0,yc,yy,y1],[y0,y4,yc,y15,yy],[y1S,y0,y4,yc,yy],[yr,yX,y3,y2,yg,y1],[yX,y3,y2,y0,y4,y05],[y08,yX,y3,y2,y0,y4],[yr,y3,y2,y05,yg],[y08,yr,y3,y2,yg],[y3H,y3,y2,y4,yg,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_2:LN true s33_T 5 s33_d_5_2:=lSF (nl:=96) (nx:=s33_x_4) (dH s33_P 366 44 [0x7cc5612c45e1bd5e0b90023006512b15e0432340b7020c600500550085f5c0e010100ce001133f3af3b0e11c30e2f3cb700b70b740b7b70f3cb70b202e00c602,0x2702e00f3d1f291f0f1f3d010e0f2904e024e37e1027e30f0ff2a2f5dc30bd0bd00bdbdc30bd0bd01f2adef3e0e0c7c700f5cf5cf2a0500f1af3f0e0f0b0b70f,0x3e0f3f0f0b00a3c32c3e60c6330110220e01e006b1211020e11b1121e05e0db00ce00110020f2bf4d0f40b12611261d211f401f4ef4f2d7dcf3af2b4f4e424f0,0xf3bf4d2f4f2ddf02f030e3101ce0022110010e010e0f50010f2cf511002e010f5000f2c00220b2f41202f2d0b7e000f51b70b70f4102402e2022c602020f2d7,0xf05f0c4f10f0c2f0644f115e1f0c95959522f0757c8]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_3:List (List Nat):=[[y3,y7n,y2,y4,yg,y1],[yX,y3,y2,y4,y05,yg],[y08,yX,y3,y2,y4,yg]]
set_option maxHeartbeats 0 in
theorem s33_l_5_3:LN true s33_T 5 s33_d_5_3:=lSF (nl:=96) (nx:=s33_x_4) (dH s33_P 3 9 [64977162002]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5:List (List Nat):=((s33_d_5_0 ++ s33_d_5_1) ++ (s33_d_5_2 ++ s33_d_5_3))
theorem s33_l_5:LN true s33_T 5 s33_d_5:=(LNa (LNa s33_l_5_0 s33_l_5_1) (LNa s33_l_5_2 s33_l_5_3))
def s33_x_5:=t16 s33_d_5
set_option maxHeartbeats 0 in
theorem s33_n_5:195=s33_d_5.length:=by decide +kernel
def s33_d_6_0:List (List Nat):=[[y2,yb,y0,yt,y4,y1],[ya,y2,yb,y0,y4,y1],[y2,yb,y0,y4,yd,y1],[yT,y2,yb,y0,y4,y1],[yn,y3,yb,y0,y4,y1],[y3,yb,y0,y4,yc,y1],[y3,y2,y06,y0,y4,y1],[y3,y2,y0,y0O,y4,y1],[yH,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yy,y1],[yJ,y3,y2,y0,y4,y1],[y3,y2,yb,y0,y4,yg,y1],[y3,y2,yb,y4,yg,y1],[yr,y3,y2,yb,y0,y4,y1],[yr,y3,y2,yb,y4,y1],[yn,yb,y0,y4,y1],[yb,y0,y4,yc,y1],[yb,y0,y4,y1,y9],[y2,y06,yb,y0,y4,y1],[y2,yb,y0,y0O,y4,y1],[yH,y2,yb,y0,y4,y1],[y2R,y2,yb,y0,y4,y1],[y2,yb,y0,y4,yy,y1],[y2,y0,y4,yy,y1],[yJ,y2,yb,y0,y4,y1],[yJ,y2,y0,y4,y1],[y2,y1l,yb,y0,y4,y1],[y3M,y2,yb,y0,y4,y1],[y2,yb,y0,y4,yg,y1],[y2,yb,y4,yg,y1],[yr,y2,yb,y0,y4,y1],[yr,y2,yb,y4,y1],[y2,yb,yU,y0,y4,y1],[yB,y2,yb,y0,y4,y1],[y7,y2,yb,y0,y4,y1],[y2,y0,y4,yA,y1],[y02,y0,y4,yc,y1],[y02,y2,y0,y4,yg,y1],[y02,y2,y4,yg,y1],[yr,y02,y2,y0,y4,y1],[yr,y02,y2,y4,y1],[y2,y0,yt,y4,yd,y1],[yT,y2,y0,yt,y4,y1],[y13,y3,y2,y0,y4,y1],[y3,y0,yt,y4,yc,y1],[y0p,y3,y0,yt,y4,y1],[y3,y2,yt,y4,yg,y1],[yr,y3,y2,yt,y4,y1],[y3,y2,y0,y4,y1k,y1],[y1g,y3,y2,y0,y4,y1],[y3,y2,y1N,y0,y4,y1],[y3,y2,y0,y4,y0F,y1],[ya,y2,y0,y4,yd,y1],[ya,y3,y0,y4,yc,y1],[y0p,ya,y3,y0,y4,y1],[ya,y3,y2,y4,yg,y1],[yr,ya,y3,y2,y4,y1],[y0k,y3,y2,y0,y4,y1],[y3,y2,y0y,y0,y4,yd,y1],[y3,y2,y0y,y0,y4,y1],[y0a,y3,y2,y0,y4,yd,y1],[y0a,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yx,yd],[y3,y2,y0,y4,yx]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0:LN true s33_T 6 s33_d_6_0:=lSF (nl:=195) (nx:=s33_x_5) (dH s33_P 2299 48 [0x3360e010e1d00bf3306ca0e110e2cba033ccc420cd2a220e1d10e61332da02022a33600b1330e050d4c8b13310010e3c922db0d5002001d62001001002242241,0x1b100ce330ad2202b3003e003e002203e0030323023343b300b2220d70b20232b2b20330e033003301dc02200606010606060e15f000f0df01600bb0bb020123,0x3030b2220f190dd002001f022303030242241e00102288308138006ca80db8131300f198002f03824224f1b60050e155050e1bf805f0420f44242243801083,0x183e081002f458242248e0005d588d78005f00dd85f1c0e2bb0bb0bb0201200b2220100100221160051004a2023413310110221e0383285860042241e081c718,0xcb8d4201d6102822b21f0d01f021022115beccbec830301f0110f1b55d38080d8a311b91be1e02112bef0ebef1db222b21b91e0f0f2e0112f3055f1e42241d8f,0x46f0530031080086b1c4c1b1166f04f1c6d8b1f10b1c1166f066f11d81e0ba1c11e02112b222b21ba112e01124224030e0b51e00f07f1f0f0910b3202f206f12,0xf21f22010f0af13f310f320b301f23f146f1516b36f161b31f17f240f47021011f331f25201010312b222021e121100f091b222b21e02e112e10f480f4902e4,0xf342e2b52ecf262ef10181013838e0006f12f248f488e0002f4a82822a0b1f3580f278f28b100bf0e0d00bf0bf0b1f350e2f36f37080f4bf3820f4c2a220180b,0x5381188002f5b82822a8e000f21f22f478f498800b1f3988f3af3bf3c00d10e082f3d02022a00600b10b10e0b10f29f2ab100bb100100c922f270f3900201de2,0xe0b222011b100f3e100af3f202b3011010f0a201e0201f0b12e1021e12f2b00f4db222b211de2e1b2f4022f4e01e008332e08f4f8b100822a18c71f1301f3310,0x228f368f29201de02822b21e4c7328f508f2c1de1822b21e2f3121e0f25112112e1121e12b222b22e1108b52e03438f32b2802f3420228f518b12b28200f378b,0x280220b2b2b7b73e0220f410b12b2020843b300b2220f3a0b20202b2b2151e3f23f141e2010f2df0c22f28f4bf3bf2a11808012b11f182e0b222b21b1f52af53,0x2f5e2b3a11be21e121e2f5f12e1121e12f74f75f76f77b222b211f182e1b2f6022f61b21e0060f091800822b11b122a161e36f151122b1f38f3cb1112b11f181,0x2b122b21e1f621b1f78b1f421f181b122b211c121e1212e1121e12b222b22e14310b1f2e1b11066b2b1228080b2b22e0b2b12b1ab2b1b122b1ab21a0f630a118,0x82e0b2a2b1b143b3f16b2b222b2e1b12b1212e002e08202b12a2e2731f172e91e171e0f541171711f791e1477471f641f651171f7af7bf7cf7d47743e0717e,0xa4f7e77f7f40bb0bb71bb1f54017170bb10101477471e17100147741e07e1477451b95b9551f641135351e40101751f2f7e047741554a757341be171be1f651,0x171b95b95477471e171e1477411f2f7e14f6677f674366310017751477461ba6ba61e5751f2f174774ba66ba1e2f2f147741c1171e17477471e1747747e10e2b,0x60033b6b660e1200b6f5520010e024224330af68003003e0023e10330e0bd33bdbd0bd02320330e030e03312f8002422400d000600660050bff5660bb0e2bb00,0xbd0c20b6b620b620e14224bf0bfbf1bf1bf00bfbf8b18b1e0b6c7c7bd88b6b62b6b624224cc5e0b6535355bd151f56b6b65255b6f57231353b92422465e06363,0x6655c46e0b666bd1f0416b6b62b66242240e050e0500500b60e15b6506004a20234633060210016113ba32004224cd6ba6ba60b6f55606bdb6b65b6f576500d1,0x3003030050500500b1301320b1242245b1da5b95b950bcf58502053530bcbc10105e0bcf6931513b920042240e13320bcf5800220e2142240bc00d3bc00503,0x30e2c22bc020e142240e0bb0bb00bcbcb101b11b1e000b1e0bf882bcb1242248b18b1bcc7bcb15515d3125d32554224c85d353535bcbc65e06133ba323663556,0x61b16125bcf696524224b16bc6bcb103300172030e0506233242240e0c90e0f810f8107017477401e03032006500f82f83b1630613620660df61010dfb100233,0x24224df6302301600500f84f853501253150fa305110023324224ce55005d955c3d9d95d90e1a0a0343aa440a4e00b00a0e1b0b0f8200f843e30d23a030f683a,0x40b03a440a3a4b70b7040b0b7b0440ab7a44b0e144aa4e2]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_1:List (List Nat):=[[y03,y3,y2,y0,y4,yd],[y03,y3,y2,y0,y4],[y2,y0,yi,y4,yd,y1],[yn,y2,y0,y4,yd,y1],[y2,y0,y4,yd,yy,y1],[y0k,y2,y0,y4,yd,y1],[y0k,y2,y0,y4,y1],[y2,y0y,y0,y4,yd,y1],[y2,y0,y4,yd,y1k,y1],[y3N,y2,y0,y4,yd,y1],[y0a,y2,y0,y4,yd,y1],[y2,y0,y4,yx,yd],[y03,y2,y0,y4,yd],[y2,y2W,y0,y4,y1],[y0U,y2,y0,yi,y4,y1],[y0U,yn,y2,y0,y4,y1],[y1h,y3,y2,y0,y4,y1],[yn,y3,y0,yi,y4,y1],[y3,y0,yi,y4,yc,y1],[y3,y2,yi,y4,yg,y1],[yr,y3,y2,yi,y4,y1],[y3,y2,y0,y4,y1i,y1],[y1w,y3,y2,y0,y4,y1],[y7,y3,y2,y0,yi,y4,y1],[y3,y1A,y2,y0,y4,y1],[yn,y3,y2,y0,y4,yI,y1],[y3,y2,y0,y4,yI,y1],[y1D,y3,y2,y0,y4,y1],[yn,y3,y2,y53,y0,y4,y1],[yn,y3,y0,y4,yc,y1],[yn,y3,y2,y0,y4,yg,y1],[yn,y3,y2,y4,yg,y1],[yr,yn,y3,y2,y4,y1],[yB,yn,y3,y2,y0,y4,y1],[y7,yn,y3,y2,y0,y4,y1],[y3,y0,y4,yc,yy,y1],[y0,y4,yc,yy,y1],[y7o,y0,y4,yc,y1],[y3,y0,y4,yc,y1i,y1],[y1D,y3,y0,y4,yc,y1],[y3,y2,y0z,y0,y4,y1],[yY,y3,y2,y0,y4,y1],[y0x,y3,y2,y0,y4,y1],[yX,y3,y2,y0,y4,yg,y1],[yX,y3,y2,y0,y4,y1],[yr,y3,y2,y0,yg,y1],[yr,y3,y2,yg,y1],[y3,y2,y0,y4,y05,yg],[y3,y2,y0,y4,y05],[y08,y3,y2,y0,y4,yg],[y08,y3,y2,y0,y4],[y3,y2,y4,yg,y1k,y1],[y0x,y3,y2,y4,yg,y1],[y3,y2,y4,yg,y1i,y1],[yX,y3,y2,y4,yg,y1],[y3,y2,y4,y05,yg],[y08,y3,y2,y4,yg],[y3,y2J,y2,y0,y4,y1],[y3,y2,y2S,y0,y4,y1],[yr,y3,y2J,y2,y4,y1],[y3N,yr,y3,y2,y4,y1],[yr,y3,y2,y2S,y4,y1],[y1D,yr,y3,y2,y4,y1],[y3,y2,y0,y55,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1:LN true s33_T 6 s33_d_6_1:=lSF (nl:=195) (nx:=s33_x_5) (dH s33_P 1874 117 [0x232330a30303030323e02e0090e199f8300f8533233233232323232e133b33e4239332c60c60209c6b3229e12010e2100101120120e1422410e31201f8600210,0xe142240e010100f0a001e00e010010e2f0b002211f8700f88fa400fa51010d60e0b2f89202f8a004b0202940e0fa60fa72132004224010e0f0b0011f8b00f8c1,0x4f8d707f8e40f0b10fa80fa971103747741010701e07477471e1747747e11010dfdff87f8b002b532f59d94224dfdff8f00f5966f90f910b60e3b6b6f8f0e0,0xd9050b60f550e0bdf920e04b0202940e2df0bcf58004029204b00bc00d3bc00f5d060e01faa0fab0fac11002b532f59df4224d9d9f88f8cd9d9f590f5d055f93,0xc3f94f95c3b70b7040b0b7b0440b0b7b0400f8900f8d4b0e144b0b04f900f920f93f944e1ae09e0202c629292e199b0c60c60209c69200f8a00f8e29e12f9100,0xf953e311010f96201e0212e108080201e02822021e12a22a2e1003535001e05151e321124224363660f96010051e021124224151e30030033103250242240e05,0x5500b15b101003f6a0e1510560b10e2100101e00e12001f6b20010e0242241011b95b951e051e2512151f6c21e32422415e01161e051e0baf04bab11e061121,0x1242240e013030010e01001e001004a2023430031e00b1021e320042241e4b101f6b1051f6c1142420e160066030031330206242240bff976f6a1002f070e016,0x11fadb3dc1f1f1101f861030301f6a1101f6d1020fae1e001161f6e1e32001f98faf4a2fb023430030e0101422400f090e010e0101e0240f200e21201f6d0022,0xe2142240100f0a001100101011f2351016f99b3b9f97d3b9512112114224f011f141e451e06f9af9b1e32161161ba66ba61261f6e112422461f151e3b3f1642,0x42f982f17bb0bb020120e1bb0e0b22201e00fb100fb21010f02002204b02029421e121100f9c1fb300fb4b222b21e2fb5f252e101bb12e10b2fb622fb700bb0b,0xb1bb1f540bb1477471e17100147741e07e14774010e31e00e0101010f6b0e04b0202940e2101f6d0042240100f9c00110010103b1f263e5931014009b12e0962,0x4224962293e210412e09524224b33e093009b359220e33011203250242240e25050bc5bc11211f2d5101f6ff9df9e30030e1112012102422400f0c0e010e0101,0xe43b15e21516116565e16651b161e1696b01d8f185f2f15e295b0151f6f191b0b0f7059f715f525c05c05b05c25c25cf55f9ab0b0cf55f9d545b0f7044594e0b,0x5953c2af53c2aac25c254ab0c2a44c2c24cf55f994b0b0cfb044aa445b0e0445ae04e295252995af5e5c55c55953535f0855f9b99b355f9e5259f712e095233,0x23323232332332e133b33e4239332b355b32b39b3b32259e02f0e5b65b95b95e1bdb6b6151fb8b65b65f57b9b95e04b0252945515f1e125d32b9b94224f1d5bc,0x5b95b95bce05e01e1b95b951e25151515f6c115e04b025294b9fb9f1eb9512112114224f0f1f5f1e451e0f6ff9ffa0c0f46f60c0f66cf4b0b0c0b044c0c04c05,0xc054b0b0cfb044b0cf4cf55f9f4e1b0b0f709e02c592c592f082f082e199b0c5f05f61c5f67f08299c592c55c55299f0892f0855fa099f710e260e0660e31130,0x32206242240b6b66003030010e010e01011001220124224116ba6bae06b666f106b666bd1f06612b6624224b6b6baba661b1616bcf694629264b0ba66ba6d3b1,0x6bc6bcb11161e0b11e0baf06bab11e06112112422411ba66ba6161f6e422416116161f621e300f2e0030300a60440b1443021b0b120b124224ab3]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_2:List (List Nat):=[[y3,y2,yU,y0,y4,yk],[y3F,y2,y0,y4,y1],[y3,y2,y1T,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s33_l_6_2:LN true s33_T 6 s33_d_6_2:=lSF (nl:=195) (nx:=s33_x_5) (dH s33_P 87 104 [0xb13939b12263f724e133b33e4239332322360b10209b1b32322329969232232e100f630030300a44050b344123020b024224b0b0]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6:List (List Nat):=(s33_d_6_0 ++ (s33_d_6_1 ++ s33_d_6_2))
theorem s33_l_6:LN true s33_T 6 s33_d_6:=(LNa s33_l_6_0 (LNa s33_l_6_1 s33_l_6_2))
def s33_x_6:=t16 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6:131=s33_d_6.length:=by decide +kernel
def s33_d_7:List (List Nat):=[[y3,y2,yb,y0,y4,y1],[y2,yb,y0,y4,y1],[y02,y2,y0,y4,y1],[y3,y2,y0,yt,y4,y1],[ya,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yd,y1],[y2,y0,y4,yd,y1],[y0U,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yZ],[yT,y3,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1],[yn,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yc,y1],[y3,y0,y4,yc,y1],[y0p,y3,y0,y4,y1],[y3,y2,y0,y4,y1,y9],[y8,y3,y2,y0,y4,y1],[y3,y2,y0,y4,yg,y1],[y3,y2,y4,yg,y1],[yr,y3,y2,y0,y4,y1],[yr,y3,y2,y4,y1],[y3,y2,yU,y0,y4,y1],[y3,y2,y0,y4,y1,yk],[yz,y3,y2,y0,y4,y1],[yB,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,yf],[y7,y3,y2,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7:LN true s33_T 7 s33_d_7:=lSF (nl:=131) (nx:=s33_x_6) (dH s33_P 1849 32 [0x33133b5b5010113b50d03b50cb310cc3b5013b53b33b33c43e01b8010cd10d11b8013e108da0d48c80ca110c98db018a3e10a1d5d6ced21a33a133ab5e01b8b8,0x1b8d711dc1b811b3f001b8b3f0df01f19dd1f02f03f1bf041f44b3b3f451f1cd8f0ef1d1f0fb3b3f301b31f1eb5b5b83b53b53b5f463b513e11b81b811f051b8,0x1133a1f10f06f11f071a33a133a30d03b5033b5330ca0caca30f1f3b503b53e0f096050010d4010f20bf0f12bff210a3303e065f226f0a56335610f136f31016,0xa3e10aa33a0cab5010f320ca013e0015f230ca510a3e15a30cb3b50330ca33d330f143b503e16050b10f15b1f160b133065f176f2456335a33a310cc3b5013b5,0xf1f3b50f1433133b5b5010113b539393b0101010b41b40010c9010f4713301b4e11f33f250f130caf48f49a33a3e0133aaf34af263e0f4a3f350a1f271f2811,0xb41b411f36f031f37f4b191b01b4e11f38f4cf5bf39b099b0b5e01919b0f3a99f3bb03b5f3c3b513b53b5e0b43e11f3d1f2911b41b41133a1b4e11a33a133a33,0xb33e42393323e023e3b30b30209b3b3232233123233a29e1232233a23233a2e2123232a23e241334a334a334a3341434a4343e1c43e2f093e043b033443e3b30,0xb3040b0b3b0443344b0e144334e200b80b805050030d4030f2a10f275f3d0505011b8110de0b8de10f3e1b8010101e15f3fb1f0b1b15b15110f2bb1f4d01b1a0,0x3b130a1b31f40030f4e0ca030deb81e001f4ff500f2c110ab3303f51a00cdb8d70b80b8606010f286f2906060110de11b810f411b8010101f2df0c6f1816b36f,0x521b31f53010d11dc0bb1f0501bb0bb0101e00030c91f03031b501bb0b30110f3e110f411e3b80101e109110b01e50f2b0f2c11b0b3b3b01e603130abbf12bbf,0x151b4b4bbb411f5ef5fbbf741bb99b01b4e111f75f761b099b01b8b81919191b01b8b81c7b81b81b81b8b41b3b81b3b8c7f21c7f161b4b4c7b41c7b3b3b01b4e,0x11b0b3b3b01b3193e0b3f003e52393323223e02323e010102091b3231323e1a329e1232233f7723233f6021223221232329233430a4a3e24aab34aab3414b34a,0x4141130b33a0303040b03a44334101040b01b34413e0134b0e1443344144141d5f1c5f1015be5f225be5f171b4b45b41535f13535f61595b0115f3f11f2df0c1,0x1b41b41e05f2b11f62f78191b01b41b4f42b4f2e1e2b0b059e05b0b4b4f421919b0f63af54539f793f645a1d6d8bef0611b4b4beb41bef65bef7abe9beb011b4,0x1b411f7b1f7c191b0b4b4f2e1919b0f7d99f7eb0636f7f6ca6311b1f2f6f2c1e2b4f42b46a9363b0a1cef0e6f1116c16f0a6c16f241b4b46b41696b011b1f0b1,0x16f1811b41b41191b011b4f42b4f2e1b416b09969b0b01919c1f66f67c11f55f681b4f2eb4b099b01d2f1dc1f0711b4b4c1b41c19c1b011b41b41191b019193a,0xf0f3ab143c2a334a36364ab03a4433441b1f80b114a6b1b164b0b0b1b0443343e0414b04a414aa4b0b06b043f563e04a4a44b0433b33e42393323223e02323e0,0xb355b32b39b3b3232233123233b3259e023f56323e1a32e2123232923323e1f5723e1b5233b3233133a2329232123e1b33e423933232236b1b162b39b1b32322,0x329969233233f72329223243c2a4a3341af584aa13e0414b04a414aa3af303aa35354ab03a44334b355f524b0b0b3b04433445b0e044a3e0f7234e133b33e423,0x93324224432323431b31b32191b3242244123234b329e1242244b023234b021323232a3233432a4a2341294a214a294a292332113af1e3a13a3a2a93a242241f,0x401f53219192422429e1242242123213]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7:=t16 s33_d_7
theorem s33_n_7:27=s33_d_7.length:=rfl
def s33_d_8:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s33_l_8:LN true s33_T 8 s33_d_8:=lSF (nl:=27) (nx:=s33_x_7) (dH s33_P 48 105 [0xb5d0cbb5ccb8b5c4b5cdb5d1dab5d4b4b5c8b5c9b8dbb8d5b8d6ceb8d2b4b8d7b8dcb4f00f0df01f19b4ddf02f03f1bb4f04b4f44]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 9:=lSr s33_B s33_l_8 (by decide +kernel)

def s34_T:=0xabfefc00abfefc
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(858993459,7,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=0) s34_B s16_B s16_L (by decide +kernel)) (zN)
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,19,21,23],[0,1,8,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,2097152,8388608]
def s34_QM:List Nat:=[1,2,256,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 1 1 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[0]]
def s34_d_7:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s34_l_7:LN true s34_T 7 s34_d_7:=lSF (nl:=0) (nx:=[]) (dH s34_P 2 5 [61361]) s34_cfg (LN0 true s34_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 8:=lSr s34_B s34_l_7 (by decide +kernel)

def s35_T:=0xe8e8e8e8e8e8e8e8
def s35_R:List Nat:=[0,1,2]
def s35_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[]
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zN
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[8,32,64,128]
def s35_QM:List Nat:=[1,2,4,16]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 0 0 15 4 4 16 4369 65535 s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[]
def s35_d_3:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s35_l_3:LN true s35_T 3 s35_d_3:=lSF (nl:=0) (nx:=[]) (dH s35_P 0 0 []) s35_cfg (LN0 true s35_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 4:=lSr s35_B s35_l_3 (by decide +kernel)

def s36_T:=0x36e036e036e036e
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(43690,4,[1,2,3],true),(21845,4,[1,2,3],false),(13107,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=zC (mS (w:=4) s36_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s36_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s36_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=1) s36_B s35_B s35_L (by decide +kernel)) (zC (mS (w:=0) s36_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s36_B s0_B s0_L (by decide +kernel)) (zN))))))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(5,[]),(0,[(2,1,2)])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[2,4,8,32,64,256,512]
def s36_QM:List Nat:=[1,16,128,1024,2048,4096,8192,16384,32768]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 12 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[4,5,6,0,1,2,3,10,7,8,9,12,13,11,14,15]]
def s36_d_4:List (List Nat):=[[y3,y2,y3D,y4,yc],[y1O,y3,y2,y4,yc]]
set_option maxHeartbeats 0 in
theorem s36_l_4:LN true s36_T 4 s36_d_4:=lSF (nl:=0) (nx:=[]) (dH s36_P 2 2 [52]) s36_cfg (LN0 true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4:=t16 s36_d_4
theorem s36_n_4:2=s36_d_4.length:=rfl
def s36_d_5:List (List Nat):=[[y2,y0,y4,yd],[y0U,y2,y0,y4],[y3,y2,y0,y4,yc],[y0p,y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s36_l_5:LN true s36_T 5 s36_d_5:=lSF (nl:=2) (nx:=s36_x_4) (dH s36_P 72 81 [0x56650e11e156565165610012e501089980e72121aa0070e04b04343b1307211200433470e0b270700]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5:=t16 s36_d_5
theorem s36_n_5:4=s36_d_5.length:=rfl
def s36_d_6:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s36_l_6:LN true s36_T 6 s36_d_6:=lSF (nl:=4) (nx:=s36_x_5) (dH s36_P 26 30 [0x2121433401b02b1043340b3b404343]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 7:=lSr s36_B s36_l_6 (by decide +kernel)

def s37_T:=0x1616161616161616
def s37_R:List Nat:=[0,1,2]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:List SD:=[]
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=zN
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[2,4,16]
def s37_QM:List Nat:=[1,8,32,64,128]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 0 0 31 3 5 32 1057 32767 s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s37_d_1:List (List Nat):=[[yb,y56],[y57,yt],[y2K,yi]]
set_option maxHeartbeats 0 in
theorem s37_l_1:LN true s37_T 1 s37_d_1:=lSF (nl:=0) (nx:=[]) (dH s37_P 0 0 []) s37_cfg (LN0 true s37_T 0) rfl rfl (by decide +kernel)
def s37_x_1:=t16 s37_d_1
theorem s37_n_1:3=s37_d_1.length:=rfl
def s37_d_2:List (List Nat):=[[y3,y2,y56],[y4y,y3,y2],[y0T,yb,y0],[y3,y57,y0],[y4z,y3,y0],[yp,y2,yt],[y2,y2K,y0],[y7p,y2,y0],[y3,y04,yi]]
set_option maxHeartbeats 0 in
theorem s37_l_2:LN true s37_T 2 s37_d_2:=lSF (nl:=3) (nx:=s37_x_1) (dH s37_P 6 6 [1122816]) s37_cfg s37_l_1 s37_n_1 rfl (by decide +kernel)
def s37_x_2:=t16 s37_d_2
theorem s37_n_2:9=s37_d_2.length:=rfl
def s37_d_3:List (List Nat):=[[y0T,y3,y2,y0],[y3,y2,yb,y0],[y02,y3,y2,y0],[yL,y3,y2,y0],[yp,y3,y2,y0],[y3,y2,y0,yt],[ym,y3,y2,y0],[ya,y3,y2,y0],[y3,y04,y2,y0],[y3,y2,y0,yi],[yF,y3,y2,y0],[yn,y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s37_l_3:LN true s37_T 3 s37_d_3:=lSF (nl:=9) (nx:=s37_x_2) (dH s37_P 12 12 [19792655513668]) s37_cfg s37_l_2 s37_n_2 rfl (by decide +kernel)
def s37_x_3:=t16 s37_d_3
theorem s37_n_3:12=s37_d_3.length:=rfl
def s37_d_4:List (List Nat):=[[y3,y2,y0]]
set_option maxHeartbeats 0 in
theorem s37_l_4:LN true s37_T 4 s37_d_4:=lSF (nl:=12) (nx:=s37_x_3) (dH s37_P 12 13 [317029647424176]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 5:=lSr s37_B s37_l_4 (by decide +kernel)

def s38_T:=0xbbc0bbc0bbc0bbc
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:List SD:=[(50115,4,[0,3,1],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(43690,4,[1,2,3],false),(52428,4,[2,3,0],true),(21845,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=zC (mEq (src:=1) (dst:=2) s38_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s38_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s38_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s38_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=2) s38_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s38_B s37_B s37_L (by decide +kernel)) (zN))))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(3,[(2,0,2)]),(4,[]),(1,[(0,0,2)]),(1,[(3,0,2)]),(5,[]),(3,[]),(0,[]),(5,[(2,0,1)]),(5,[(1,1,2)]),(1,[]),(2,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[2,3,4,5,7,8,9,11],[0,1,6,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[4,8,16,32,128,256,512,2048]
def s38_QM:List Nat:=[1,2,64,1024,4096,8192,16384,32768]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 14 14 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[4,1,7,2,3,0,14,15,16,12,8,9,17,18,11,13],[5,6,10,19,20,21]]
def s38_d_3:List (List Nat):=[[yL,y0,y4,y2M],[yL,y0,y2N,y4],[y3z,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s38_l_3:LN true s38_T 3 s38_d_3:=lSF (nl:=0) (nx:=[]) (dH s38_P 1 1 [5]) s38_cfg (LN0 true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3:=t16 s38_d_3
theorem s38_n_3:3=s38_d_3.length:=rfl
def s38_d_4:List (List Nat):=[[yF,yL,y0,y4],[y0p,yL,y0,y4],[yL,y2,y0,y4,yg],[y3,y2,y0,y4,y2M],[y0p,yF,y3,y0,y4],[y3,y2,y0,y2N,y4],[y0x,y2,y0,y4,yg],[y3,y4E,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s38_l_4:LN true s38_T 4 s38_d_4:=lSF (nl:=3) (nx:=s38_x_3) (dH s38_P 28 30 [0x155165513475034348051617b5b624]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4:=t16 s38_d_4
theorem s38_n_4:8=s38_d_4.length:=rfl
def s38_d_5:List (List Nat):=[[yL,y2,y0,y4],[yF,y3,y2,y0,y4],[y0p,y3,y2,y0,y4],[y3,y2,y0,y4,yg]]
set_option maxHeartbeats 0 in
theorem s38_l_5:LN true s38_T 5 s38_d_5:=lSF (nl:=8) (nx:=s38_x_4) (dH s38_P 92 108 [0x201a413a4310e06130e0731813244211003b1b0300b70610550b22442331b8b010e044070b23003b382b32424b9aba0b0013913e011]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5:=t16 s38_d_5
theorem s38_n_5:4=s38_d_5.length:=rfl
def s38_d_6:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s38_l_6:LN true s38_T 6 s38_d_6:=lSF (nl:=4) (nx:=s38_x_5) (dH s38_P 20 24 [0x2200262e59070b40809b19b4]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 7:=lSr s38_B s38_l_6 (by decide +kernel)

def s39_T:=0xafbcfc00afbcfc
def s39_R:List Nat:=[0,1,2,3,4]
def s39_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:List SD:=[(65280,4,[0,1,2],false),(3233857728,4,[3,4,0],true),(3284386755,7,[0,1,4,3],false),(168430090,3,[1,4,3],false),(3342387,4,[0,2,4],false),(1431655765,7,[1,2,3,4],false),(1426085120,4,[1,2,4],false),(572662306,3,[2,4,3],false),(286331153,4,[2,3,4],false),(21845,4,[1,2,3],false),(1145324612,4,[2,3,4],true),(3425946675,7,[0,2,1,4],false),(5570645,4,[1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s39_Z_ok:∀ s∈s39_Z,SP true s39_R s39_T s:=zC (mS (w:=8) s39_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=6) s39_B s10_B s10_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s39_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=1) s39_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s39_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s39_B s36_B s36_L (by decide +kernel)) (zC (mS (w:=8) s39_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) s39_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s39_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s39_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=2) s39_B s35_B s35_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s39_B s38_B s38_L (by decide +kernel)) (zC (mS (w:=0) s39_B s14_B s14_L (by decide +kernel)) (zN)))))))))))))
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2)]),(1,[]),(2,[(3,0,1),(3,4,2),(2,1,2)]),(3,[]),(4,[(3,0,1)]),(2,[(3,0,1),(1,4,2)]),(2,[(3,0,1),(3,4,2)]),(5,[(3,1,0)]),(2,[(3,0,1),(3,4,1),(1,5,2)]),(6,[(1,0,2)]),(7,[]),(8,[]),(5,[(1,1,3),(0,2,4)]),(2,[(3,0,1),(1,4,2),(3,3,5)]),(9,[]),(2,[(3,0,1),(2,1,2)]),(6,[(2,1,2)]),(2,[(3,0,1),(1,3,2),(3,4,5)]),(10,[]),(4,[]),(0,[(3,0,1)]),(4,[(3,0,2)]),(2,[(3,0,1)]),(2,[(3,0,1),(3,4,1)]),(5,[(2,1,2)]),(2,[(3,0,1),(1,4,3)]),(11,[(3,0,1)]),(5,[(0,1,2)]),(5,[(3,1,2)]),(5,[(2,1,3)]),(5,[(1,1,3)]),(5,[(2,0,3)]),(2,[(3,0,1),(1,3,2)]),(2,[(3,0,1),(3,3,2)]),(2,[(2,1,2)]),(0,[]),(5,[(0,0,2),(3,2,3)]),(5,[(1,0,3),(0,1,2)]),(11,[(1,2,3)]),(5,[(0,1,2),(1,4,3)]),(5,[(0,1,2),(3,2,3)]),(12,[]),(6,[]),(11,[]),(5,[(1,0,3)]),(2,[]),(2,[(1,3,2)]),(2,[(3,3,2)]),(5,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,15,16,17,18,19,21,23],[0,1,8,9,14,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp:TP true s39_R s39_T s39_t:=mTP (cG s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:List Nat:=[4,8,16,32,64,128,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608]
def s39_QM:List Nat:=[1,2,256,512,16384,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s39_cfg:DC true s39_R s39_T s39_E s39_t 49 49 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s39_PM s39_QM s39_C16 s39_K16:=mDC s39_B s39_tp (by decide +kernel)
def s39_P:List (List Nat):=[[1,0,3,4,14,11,19,35,10,7,9,18,12,15,29,30],[34,51,20,48,49,50,52,53,63,64,65,71,31,56,58,59],[61,62,66,67,68,69,70,28,89,42,55,57,60,24,88,43],[44,54,72,73,74,75,21,27,83,85,92,98,102,45,6,26],[77,80,82,84,86,90,93,94,99,100,101,104,108,111,121,41],[22,76,78,79,81,87,91,95,96,97,103,105,109,110,115,116],[117,118,119,120,122,123,124,133,5,106,107,112,113,114,125,129],[36,135,136,137,39,40,2,8,13,16,17,23,25,32,33,126],[127,128,130,131,132,37,38,134,138,139,140,141,46,47]]
def s39_d_3:List (List Nat):=[[y0d,y1U,ya,y2],[yz,ya,y1V,y9],[y0d,ya,y4,y1F],[y0d,y7,ya,y0n],[y0d,y2X,y2,y4]]
set_option maxHeartbeats 0 in
theorem s39_l_3:LN true s39_T 3 s39_d_3:=lSF (nl:=0) (nx:=[]) (dH s39_P 0 0 []) s39_cfg (LN0 true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3:=t16 s39_d_3
theorem s39_n_3:5=s39_d_3.length:=rfl
def s39_d_4:List (List Nat):=[[yz,y2f,y16,y2,y4],[ya,y7q,y2,y4,y1],[ya,y0,y4,y58,y9],[ya,y7r,y2,y4,y1],[ya,y7s,y2,y0,y1],[y0d,ya,y2,y4,y07],[y1U,ya,y2,yi,y1],[yz,ya,y4,y07,y9],[ya,y0,y1V,y1,y9],[yV,yz,ya,y4,y07],[yz,ya,y2,y1V,y1],[yz,ya,y2,y1V,y07],[yz,y1U,ya,y2,y07],[y0d,ya,y16,y2,y4],[ya,yi,y4,y1,y1F],[y0d,ya,y0n,y4,y1],[y7,ya,y0n,yi,y1],[y0d,ya,y2,y4,yf],[y0d,y7,ya,y2,y4],[y2X,y2,yi,y4,y1],[ya,y2,y59,y4,y1],[ya,y2,y4,y1,y5a],[y7,y2i,ya,y2,y1],[y7t,y2,y0,y4,y1],[ya,y5b,y2,y4,y1],[y0d,y3,y0,y4,y1F],[y0d,y7,y3,y0n,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4:LN true s39_T 4 s39_d_4:=lSF (nl:=5) (nx:=s39_x_3) (dH s39_P 26 42 [0x10b9b9ba1ba11baf3b02b630b6bbbbbc0bbbc2b6bb]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4:=t16 s39_d_4
theorem s39_n_4:27=s39_d_4.length:=rfl
def s39_d_5_0:List (List Nat):=[[ya,y2,y0,y4,y1,y7u],[y5c,y16,y2,y0,y4,y1],[y2f,y16,y2,y0,y4,y1],[ya,y2,y0,y4,y1,y7v],[yz,ya,y2f,y2,y4,y1],[ya,y2,y0,y4,y1,y58],[y2o,y2,y0,y0F,y1],[y2o,ya,y0,y4,y1,y9],[y2o,ya,y2,y4,y1,yk],[y7,y2o,ya,y2,y0,y1],[ya,y2,yi,y4,y0F,y1],[ya,y2,y0,y4,y1,y7w],[ya,y11,y0,y4,y1,y9],[ya,y11,y2,y4,y1,yk],[yz,ya,y11,y2,y4,y1],[ya,y11,y2,y0,y1,yf],[ya,y7x,y0,y4,y1],[ya,y2,y0,y7y,y1],[ya,y7z,y2,y0,y1],[ya,y2,yi,y4,y1,y07],[ya,y0,y4,y1,y07,y9],[yV,ya,y0,y4,y1,y07],[yz,ya,y2,y4,y1,y07],[yz,ya,y2,y4,y07],[ya,y2,y0,y1V,y1,y07],[ya,y2,y0,y1V,y1],[y1U,ya,y2,y0,y1,y07],[y1U,ya,y2,y0,y1],[y3O,ya,y0,y4,y1,y9],[y3O,ya,y2,y4,y1,yk],[y7A,ya,y0,y4,y1],[ya,y16,y2,yi,y4,y1],[yz,ya,y16,y2,y4],[ya,y0n,yi,y4,y1],[yV,ya,yi,y4,y1],[y0d,ya,y2,y4,y1],[ya,y2,yi,y4,y1,yf],[y7,ya,y2,yi,y4,y1],[y2i,ya,y2,y4,y1],[ya,y2,y0,y4,y1,y1F],[yz,ya,y0n,y2,y4,y1],[y7,ya,y0n,y2,y0,y1],[y5d,ya,y2,y4,y1],[yz,ya,y4,y1,y9],[ya,y2,y1G,y4,y1],[yV,yz,ya,y2,y4,y1],[yV,ya,y5e,y4,y1],[yV,ya,y1G,y0,y4,y1],[yV,ya,y1G,y4,y1],[yV,ya,y4,y1,yk],[yV,yz,ya,y0,y4,y1],[yV,yz,ya,y4,y1],[ya,y2,y0,y4,y1,y3P],[y7,ya,y2,y0E,y0,y1],[y5f,ya,y0,y4,y1],[yz,ya,y5g,y2,y4,y1],[yz,ya,y2,y1Q,y4,y1],[ya,y2,y0,y4,y5h,y1],[y2,y0,y4,y5h,y1],[y5i,y2,y0,y4,y1],[y5j,ya,y0,y4,y1],[y2Y,ya,y2,y4,y1],[y7B,y2,y0,y4,y1],[ya,y2X,y2,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_0:LN true s39_T 5 s39_d_5_0:=lSF (nl:=27) (nx:=s39_x_4) (dH s39_P 393 115 [0x20f2d312123102f0320f039b90f3c31029ba20b911b62123232e01e0321e3ab611bb1bc1a33830112bc22321e128221e1821e122321e130d6053cf1c21ad01c3,0x1531e0211c2c3c412101e2d1c51d1b1b11b1b131e033d03e0b1c43c51a1e1aacff3d1e149433118511f030305c621212b91122808330e0bd30be3bf223033008,0xb255b20e2b20d6c6be0e1b20c7c88c930c7030cabfc8220e02cb202e0033c02d7bd310230d8200c0bf12001e2a0100c210011011002e00020030e438303300,0x800b20830e138b20010b24001100b20011501c31e14210e021120110f3e1431123e11e031e0241131e022321e13311851e122001e12212821e3]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_1:List (List Nat):=[[y2X,y2,y0,y4,y1],[ya,y3Q,y2,y0,y4,y1],[ya,y2,y0Y,y4,y1],[yV,y1h,y0,y4,y1],[y1h,y2,y0,y4,y1,yf],[y7,y1h,y2,y0,y4,y1],[y3,y0,yi,y4,y1,y1F],[y0d,y3,y0n,y0,y4,y1],[y7,y3,y0n,y0,yi,y1],[y0d,y3,y2,y0,y4,yf],[y0d,y7,y3,y2,y0,y4],[y2p,y2,y0,yi,y4,y1],[y3,y2,y2Z,yi,y4,y1],[y3,y2,y0,y7C,y4,y1],[y3,y2,y0,y59,y4,y1],[y3,y2,y0,y4,y1,y5a],[y7,y2i,y3,y2,y0,y1],[y5k,y2,y0,y4,y1,y1F],[y5k,y2,y0,y4,y1],[y3,y5b,y2,y0,y4,y1],[yV,y0P,y0,y4,y1],[yV,y7D,y0,y4,y1],[yV,y3,y1G,y4,y1,yk],[yV,yz,y3,y1G,y4,y1],[yV,yP,y0,y4,y1],[y5l,y2,y0,y4,y1,y3P],[y5l,y2,y0,y4,y1],[yP,y7E,y2,y0,y4,y1],[y5i,y2Y,y2,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_1:LN true s39_T 5 s39_d_5_1:=lSF (nl:=27) (nx:=s39_x_4) (dH s39_P 97 3 [0x21c9f3f1e22112001e100102b003bd22d960bed9dabfda0c70c8da82a892ca1cb1e0c098b7dbdbb72e3b78b7b7d88a0e38800100b28310801109db1121e12232,481]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5:List (List Nat):=(s39_d_5_0 ++ s39_d_5_1)
theorem s39_l_5:LN true s39_T 5 s39_d_5:=(LNa s39_l_5_0 s39_l_5_1)
def s39_x_5:=t16 s39_d_5
set_option maxHeartbeats 0 in
theorem s39_n_5:93=s39_d_5.length:=by decide +kernel
def s39_d_6_0:List (List Nat):=[[y5c,ya,y2,y0,y4,y1],[ya,y2f,y2,y0,y4,y1],[y2o,ya,y2,y0,y4,y1],[ya,y2,y0,y4,y0F,y1],[y3N,ya,y2,y0,y4,y1],[ya,y11,y2,y0,y4,y1],[y7F,ya,y2,y0,y4,y1],[ya,y2,y0,y4,y1,y07],[y3O,ya,y2,y0,y4,y1],[ya,y16,y2,y0,y4,y1],[ya,y2,yi,y4,y1],[ya,y0n,y2,y0,y4,y1],[ya,y5m,y2,y0,y4,y1],[ya,y0,y4,y1,y9],[yV,ya,y2,y0,y4,y1],[yV,ya,y0,y4,y1],[ya,y2,y0E,y0,y4,y1],[yr,ya,y2,y0,y4,y1],[ya,y2,yU,y0,y4,y1],[ya,y2,y4,y1,yk],[yz,ya,y2,y0,y4,y1],[yz,ya,y2,y4,y1],[ya,y2,y0,y5n,y4,y1],[ya,y2,y0,y4,y1,yf],[yO,ya,y2,y0,y4,y1],[y7,ya,y2,y0,y4,y1],[y1h,y2,y0,y4,y1],[y3,y0n,y0,yi,y4,y1],[yV,y3,y0,yi,y4,y1],[y0d,y3,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1,yf],[y7,y3,y2,y0,yi,y4,y1],[y2i,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,y1F],[y3,y0n,y0,y4,y1,y9],[yz,y3,y0n,y2,y0,y4,y1],[y7,y3,y0n,y2,y0,y1],[y5d,y3,y2,y0,y4,y1],[y0P,y2,y0,y4,y1],[yV,y3,y0,y4,y1,y9],[yV,y3,y0,y4,y9],[yM,y3,y2,y0,y1],[y0P,y0,y4,y1,y9],[y3,y0E,y0,y4,y1,y9],[yz,y3,y0,y4,y1,y9],[y3,y0,y5o,y4,y1,y9],[y3,y0,y5o,y1,y9],[yM,y3,y0,y1,y9],[y3,y2,y1G,y0,y4,y1],[yV,yz,y3,y2,y0,y4,y1],[yV,y3,y0,y5e,y4,y1],[yV,y3,y1G,y0,y4,y1],[yV,y3,y0,y4,y1,yk],[yV,yz,y3,y0,y4,y1],[y3,y2,y0,y4,y1,y3P],[y7,y3,y2,y0E,y0,y1],[y0x,y2,y0,y4,y1],[y4B,y2,y0,y4,y1],[y3,y2,y0,y4,y1,y7G],[y5f,y3,y0,y4,y1],[yP,y2,y0,y4,y1],[y3,y2,y0,y7H,y1],[yC,y3,y2,y0,y1],[yz,y3,y5g,y2,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_0:LN true s39_T 6 s39_d_6_0:=lSF (nl:=93) (nx:=s39_x_5) (dH s39_P 1810 34 [0x2020b021131b9210e0220322ba00f150e03020020e090338b620e330931131bb310e1f4030030bc11200322d2231d6212e01cf121132c23d023c333aa21cf1,0x131e0c4f41813110112121101e821100113f0412dc1e323221121e0821e5cccc2121e030032102e01d1313e1c5322c6bdbe3121100113bf12b31e0c71e0c8112,0x8221121e0821e1b1b1112121e0c9f2dcacb30302b42c0d720b402b1913d8d9131daf162211200322421132b4221e022182f058f172b41bab6441e121e000113f,0x18110011291e3f06f031e121f190f150e2903c4838c98f060e1f070e5dd0e6f0803de3f092823038083110e230f1a001d33100f070e0110030cd3f0a18218010,0xc11100110f1b1e30e01e2040c211c51caf0510e411010e0df10e31e10010100c102832110e230f0b311300300380e1dd0e0b2311010e110f0c383830f1c0f1df,0x1e31130e05e031131cb81311010f00f0df0e1e2221220220e4311001f0f210110023f0112121100110f04101e32012001e101e32212021101001f1f1001e00b3,0x1e301e00e1d011c61b4f171040011010e0f0010e31e10010100b302e010e11121130020220e2f0d211010e1122929120e1f10211f200e0200bc211bd1c0d721f,0x19cd11010dff0cf0e1e2441f2e1f2f21f1113133101031f21131e101021f22131e8aa1be21f1211f301f31def421131101121101e5213131012101e24413e01e,0x6f32121100113f041100112f231e1aac31f09f43f0a1e0f011e40e72b0232b02b00e9f240e63f253f26220080f070e150e0f27500110f286f13220050560e180,0xdd5050080f2400311010b519229b5050e010e0131130e0b000b00f0800f280e1b50e0f29f2adeaf255f2b50f3301f29f4411005101f45f09af26f13611f2a2e1,0x10e02052001101f46210020f1a0e2520026f345d3959292f47f48f275113735530701e0202036637060101733a5a50e71751e0006701107302f49230373cd027,0x670e0633f356f35f0a116f3476f136762e10e111211310010020f1b0e051e10e240e32b02b02b0250ebf2c0e64b7b74a55a0e151160058585050080f2c0e5363,0x43061010738380e13e1050e438530ef201a1a10010710101e10e71b0a10e110e07110010e3b0e14b0b04040ec4b7b740e4f2c0af4aa60e1110017610e2110670,0x30a44a1161160e540df001e000100470040e0ab0ab0e20eb1751e0676710010730e4b0e50ef206f4b670700601a1a10101e1070e41b0a10e310010e2702e100,0x20f0b10e0250e35202113100120020e223003f0c0553050050560e180f1c5050080f4c00300b5311010b51003030e05858588f1df1e3e01131b50133f36f370f,0x3600300b50040f005050080f38110101e030610107403b500b5f37005885113113004e0f0df0e1e000174f39f0f9f399292f4df4e763030112e0011363706010,0x172276760033f3a6f3af01667611760e721131a210e211010e071011010e071e20e310e0311212f1410e211010e06101101001e20092920e0660e1110011003e,0x1210032282002311310035125002f1f3112125121101021e20e4100211f4f1b4210e211010e0f38101101001e20e73b1b13b1e10e960e260e236361a1a10010,0x710101e10e717a10e110e0711001020f10]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6_1:List (List Nat):=[[yz,y3,y2,y0,y1Q,y4,y1],[y5p,y2,y0,y4,y1],[y3,y1T,y0,y4,y1],[y2,y0,y4,y7I,y1],[y5j,y3,y0,y4,y1],[y3,y2,y4,y7J,y1],[y2Y,y3,y2,y0,y4,y1],[y2Y,y3,y2,y4,y1],[y2p,y2,y0,y4,y1],[y3,y2,y2Z,y0,y4,y1],[y3,yv,y0,y4,y1],[y3,y2,y0Y,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s39_l_6_1:LN true s39_T 6 s39_d_6_1:=lSF (nl:=93) (nx:=s39_x_5) (dH s39_P 388 59 [0x122f20241220e7411212410e211010e041011010e041e20e7411414410e211010e05101101001e226323113322814434121132422f11214213121e3241383835,0x35311315035155858f213113185131131441e20e131130e314410110e210e0410010101e20012292e0f112200311211310012242e1f22263244211314212422f,0x5022623211314213242311212413113144341e22a2a2f122e0ce211a1a212f2b82811db177871211db1721141e042292e1f122e0030f332771101101621e0727,0x70e9a11a14a10e3110010e05101101001e22e5f232030441101101001e2]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6:List (List Nat):=(s39_d_6_0 ++ s39_d_6_1)
theorem s39_l_6:LN true s39_T 6 s39_d_6:=(LNa s39_l_6_0 s39_l_6_1)
def s39_x_6:=t16 s39_d_6
set_option maxHeartbeats 0 in
theorem s39_n_6:76=s39_d_6.length:=by decide +kernel
def s39_d_7:List (List Nat):=[[ya,y2,y0,y4,y1],[y3,y04,y2,y0,y4,y1],[y3,y2,y0,yi,y4,y1],[y3,y0n,y2,y0,y4,y1],[y3,y2,y0,y4,yc,y1],[y3,y5m,y2,y0,y4,y1],[y3,y2,y0,y4,y1,y9],[y3,y0,y4,y1,y9],[yV,y3,y2,y0,y4,y1],[yV,y3,y0,y4,y1],[y8,y3,y2,y0,y4,y1],[y3,y2,y0E,y0,y4,y1],[y3,y2,y0,y4,yg,y1],[yr,y3,y2,y0,y4,y1],[y0w,y3,y2,y0,y4,y1],[y3,y2,yU,y0,y4,y1],[y3,y2,y0,y4,y1,yk],[yz,y3,y2,y0,y4,y1],[yB,y3,y2,y0,y4,y1],[y3,y2,y0,y5n,y4,y1],[y3,y2,y0,y4,y1,yf],[yO,y3,y2,y0,y4,y1],[y7,y3,y2,y0,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_7:LN true s39_T 7 s39_d_7:=lSF (nl:=76) (nx:=s39_x_6) (dH s39_P 1448 9 [0xb900ba9e0b6bbbcd6cfc2d0c300c400f15d10f040c50c6bdbe0bf0c70c80c9cacb0c0d7d8d9090e250e7325252520e450e050e050e050ee50e636360e2b00e3b,0xc409090e2b00da5b05b05b05b00e8f160e5f050ea60e070e040e0f17006f186f0639858935300355008d138535858355350e15f190e0355f07355400f16050,0xe06350030dd350306070f08036636de0e731130910100b01b0a10e3610e310e0610110e01010e010011501e2410161019858915300355008c531131851355c11,0x500105f091516151610e33110e04351031101041e2040e2b00e35b05b0545409090e2b00f1a0e6dd0e070e1400d3cd0ef304764060d40e270f0a0504d500d5c6,0x474d54e2d500b0f1bdf07040f0b0e24774f0cf1c007f1dd3c1cd39853589355350e15f1e353635360e035050535e0008bd38535858050f05050b535063506350,0xd3cd004306040f00036345e2f0d5f0e5656d3cdd55c1c15c1be5c156545467764f0ff0144764100410090e0d510e010e0101710161050e7511414510e211010,0xe2401101001e23002292dc29262dc002bf3262dc2dc22500350e3303030df36026d20e0246f1f26640062600202036636f100e7a11a090910100ce0f2017a10e,0x2110e01010e010e07100610e310e0711d201e24101710192d21d22915070f0210675d426610014171714a0022d2002c7a11212a10e161101076712610e061072,0x71171e070e1ccf2e0e1990ea60e0f2f0e040e73663cce10e960e460e1363640021924291424002c84112124115004f02454f1110e27110104e0124b314171416,0x1002110e0424101e10e7b40c9b1b4b1b4b14b1409090e2b40f210e9f0f0ea70e040e44774060f220e270f120b30292b32b329250e1f305244267727f3160e040,0x22b30b302b3cacb424242420e1f0807040f0bf00f010207270240e14477410e04f3210e09910e1f2310e1f020e0101710161040e7411414410e211010e04101,0x1010e241e134434e2c0194e0f244949143141341441363615304d4354f251036116314434114404f264f274f281036117314411461441641414acea6aceceace,0xd7a11a14a1a9791719ace7f136f186f51611617767165101570611617717f29101770164161414416639173619351030153610301714416736434f14f144f14d,0x8311314413636311316736131131771141616419a414a915440f2a10445d41440104f2b147144a4a4a44a4d9a141a414a16f066f526de117614e116f10117614,17469358436]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_x_7:=t16 s39_d_7
theorem s39_n_7:23=s39_d_7.length:=rfl
def s39_d_8:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s39_l_8:LN true s39_T 8 s39_d_8:=lSF (nl:=23) (nx:=s39_x_7) (dH s39_P 44 82 [0x9b89b89b8b89b8b99b89b89b89b8bab6f02f02bbbcd4d4d6cfc2d0c3c4d1c5c6bdbebfc7c8c9cacbc0]) s39_cfg s39_l_7 s39_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 9:=lSr s39_B s39_l_8 (by decide +kernel)

def s40_T:=0xeac8eac8eac8eac8
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s40_B:bOK s40_T s40_R s40_E=true:=by decide +kernel
def s40_Z:List SD:=[]
theorem s40_Z_ok:∀ s∈s40_Z,SP true s40_R s40_T s:=zN
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s40_t:Tb:=(s40_C.map (mC true s40_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s40_tp:TP true s40_R s40_T s40_t:=mTP (cG s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM:List Nat:=[8,64,128,512,2048,8192,16384,32768]
def s40_QM:List Nat:=[1,2,4,16,32,256,1024,4096]
def s40_C16:=t16 s40_t.cuts
def s40_K16:=t16 (s40_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s40_cfg:DC true s40_R s40_T s40_E s40_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s40_PM s40_QM s40_C16 s40_K16:=mDC s40_B s40_tp (by decide +kernel)
def s40_P:List (List Nat):=[]
def s40_d_3:List (List Nat):=[[y3,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s40_l_3:LN true s40_T 3 s40_d_3:=lSF (nl:=0) (nx:=[]) (dH s40_P 0 0 []) s40_cfg (LN0 true s40_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L:Lw true s40_R s40_T 4:=lSr s40_B s40_l_3 (by decide +kernel)

def s41_T:=8512685312196158
def s41_R:List Nat:=[0,1,2,3,4]
def s41_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s41_B:bOK s41_T s41_R s41_E=true:=by decide +kernel
def s41_Z:List SD:=[(1426085120,4,[1,2,4],false),(858980352,4,[0,2,3],false),(3342387,4,[0,2,4],false),(2863311530,4,[2,4,3,1],true),(2779096485,6,[1,3,0,4],false),(255,4,[0,1,2],false),(1431633920,4,[1,2,3],false),(16711935,6,[0,4,1,2],false)]
set_option maxHeartbeats 0 in
theorem s41_Z_ok:∀ s∈s41_Z,SP true s41_R s41_T s:=zC (mS (w:=8) s41_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=16) s41_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s41_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=1) s41_B s40_B s40_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s41_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s41_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=16) s41_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s41_B s31_B s31_L (by decide +kernel)) (zN))))))))
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s41_t:Tb:=(s41_C.map (mC true s41_Z),[],[[]],[1,2,3,4,5,9,10,11,12,13,17,18,19,20],[0,6,7,8,14,15,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp:TP true s41_R s41_T s41_t:=mTP (cG s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM:List Nat:=[2,4,8,16,32,512,1024,2048,4096,8192,131072,262144,524288,1048576]
def s41_QM:List Nat:=[1,64,128,256,16384,32768,65536,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s41_C16:=t16 s41_t.cuts
def s41_K16:=t16 (s41_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s41_cfg:DC true s41_R s41_T s41_E s41_t 8 8 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s41_PM s41_QM s41_C16 s41_K16:=mDC s41_B s41_tp (by decide +kernel)
def s41_P:List (List Nat):=[[0,1,3,2,8,10,14,9,5,4,11,12,13,6,7]]
def s41_d_4:List (List Nat):=[[yH,yn,y3,y4,y1],[yn,y06,yb,y4,y1],[yH,yn,yb,y4,y1]]
set_option maxHeartbeats 0 in
theorem s41_l_4:LN true s41_T 4 s41_d_4:=lSF (nl:=0) (nx:=[]) (dH s41_P 0 0 []) s41_cfg (LN0 true s41_T 3) rfl rfl (by decide +kernel)
def s41_x_4:=t16 s41_d_4
theorem s41_n_4:3=s41_d_4.length:=rfl
def s41_d_5:List (List Nat):=[[yn,y3,yb,y0,y4,y1],[yH,y3,y2,y0,y4,y1],[yn,yb,y0,y4,y1],[y2,y06,yb,y0,y4,y1],[yH,y2,yb,y0,y4,y1],[y13,y3,y2,y0,y4,y1],[yn,y3,y0,yi,y4,y1]]
set_option maxHeartbeats 0 in
theorem s41_l_5:LN true s41_T 5 s41_d_5:=lSF (nl:=3) (nx:=s41_x_4) (dH s41_P 25 27 [0x4104001e1751e007032015020]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5:=t16 s41_d_5
theorem s41_n_5:7=s41_d_5.length:=rfl
def s41_d_6:List (List Nat):=[[y3,y2,yb,y0,y4,y1],[y2,yb,y0,y4,y1],[y02,y2,y0,y4,y1],[y3,y2,y0,yt,y4,y1],[y3,y2,y0,yi,y4,y1],[yn,y3,y2,y0,y4,y1],[y7,y3,y2,y0,y1]]
set_option maxHeartbeats 0 in
theorem s41_l_6:LN true s41_T 6 s41_d_6:=lSF (nl:=7) (nx:=s41_x_5) (dH s41_P 148 51 [0xe210102020e210100141192720e11e20e11e251001e4a2b0230031e130031e301010010e91e10e11e10e11e1010e120e12020e02121b10e38112b201102021e,0x6161130031e3022061e030031e14151e061e10eb10010e81e9]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6:=t16 s41_d_6
theorem s41_n_6:7=s41_d_6.length:=rfl
def s41_d_7:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s41_l_7:LN true s41_T 7 s41_d_7:=lSF (nl:=7) (nx:=s41_x_6) (dH s41_P 39 44 [0x470510a090e21081b01b110031e1300381183b30106]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L:Lw true s41_R s41_T 8:=lSr s41_B s41_l_7 (by decide +kernel)

def s42_T:=0xaffcfc00affcfc
def s42_R:List Nat:=[0,1,2,3,4]
def s42_E:List (Nat×Nat×Nat):=[(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B:bOK s42_T s42_R s42_E=true:=by decide +kernel
def s42_Z:List SD:=[(286331153,4,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s42_Z_ok:∀ s∈s42_Z,SP true s42_R s42_T s:=zC (mS (w:=0) s42_B s6_B s6_L (by decide +kernel)) (zN)
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tb:=(s42_C.map (mC true s42_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,8,9,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp:TP true s42_R s42_T s42_t:=mTP (cG s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM:List Nat:=[4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s42_QM:List Nat:=[1,2,256,512,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s42_C16:=t16 s42_t.cuts
def s42_K16:=t16 (s42_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s42_cfg:DC true s42_R s42_T s42_E s42_t 1 1 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s42_PM s42_QM s42_C16 s42_K16:=mDC s42_B s42_tp (by decide +kernel)
def s42_P:List (List Nat):=[[0]]
def s42_d_5:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s42_l_5:LN true s42_T 5 s42_d_5:=lSF (nl:=0) (nx:=[]) (dH s42_P 2 3 [233]) s42_cfg (LN0 true s42_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L:Lw true s42_R s42_T 6:=lSr s42_B s42_l_5 (by decide +kernel)

def s43_T:=0xaffefc00affefc
def s43_R:List Nat:=[0,1,2,3,4]
def s43_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B:bOK s43_T s43_R s43_E=true:=by decide +kernel
def s43_Z:List SD:=[(858993459,7,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s43_Z_ok:∀ s∈s43_Z,SP true s43_R s43_T s:=zC (mS (w:=0) s43_B s16_B s16_L (by decide +kernel)) (zN)
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s43_t:Tb:=(s43_C.map (mC true s43_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,8,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp:TP true s43_R s43_T s43_t:=mTP (cG s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s43_QM:List Nat:=[1,2,256,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_C16:=t16 s43_t.cuts
def s43_K16:=t16 (s43_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s43_cfg:DC true s43_R s43_T s43_E s43_t 1 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s43_PM s43_QM s43_C16 s43_K16:=mDC s43_B s43_tp (by decide +kernel)
def s43_P:List (List Nat):=[[0]]
def s43_d_7:List (List Nat):=[[y3,y2,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s43_l_7:LN true s43_T 7 s43_d_7:=lSF (nl:=0) (nx:=[]) (dH s43_P 2 5 [61345]) s43_cfg (LN0 true s43_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L:Lw true s43_R s43_T 8:=lSr s43_B s43_l_7 (by decide +kernel)

def stop_T:=0x4c5d5f5f4c5f5f40
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(876173328588,3,[5,2,0],false),(9570295239278626,4,[4,5,2],false),(168430090,4,[1,3,4],false),(1347440720,4,[1,3,4],false),(13369548,3,[4,2,0],false),(1431655765,6,[1,2,3,4],false),(0xffff00000000ffff,9,[1,3,4,2,0],false),(0xffff000000000000,4,[0,2,3,1],true),(4294967295,8,[1,3,4,2,0],false),(0x5555555555555555,7,[1,5,2,3,4],false),(0xaaaaaaaa55555555,9,[1,3,4,2,0],false),(0xff00ff00ff00ff,8,[1,4,5,2,0],false),(844437815230467,4,[4,5,0],false),(0xc3c3c3c3c3c3c3c3,9,[5,3,4,1,0],false),(52428,3,[3,2,0],false),(0xaaaa5555aaaa5555,8,[1,3,5,2,0],false),(0x1010101010101010,4,[5,3,4],false),(0xf00ff00ff00ff00f,9,[1,5,4,0,2],false),(0xa000a000a000a,4,[1,4,5],false),(0x3333333333333333,8,[5,3,4,2,0],false),(84215045,4,[1,3,4],false),(0x3333333300000000,4,[0,4,3,2],true),(808464432,4,[3,4,0],false),(0x202020202020202,4,[3,5,4],false),(572662306,4,[3,4,2],false),(0x303030303030303,6,[5,0,3,4],false),(0xf0f00f0ff0f00f0f,6,[1,5,3,0,2],false),(72340172838076673,4,[5,3,4],false),(0xaa55aa55aa55aa55,8,[1,5,4,2,0],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=2) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=1) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=2) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) stop_B s4_B s4_L (by decide +kernel)) (zC (mEq (src:=4) (dst:=5) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=48) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) stop_B s21_B s21_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=5) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=0) stop_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=0) stop_B s25_B s25_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=2) stop_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) stop_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=4) stop_B s14_B s14_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) stop_B s39_B s39_L (by decide +kernel)) (zC (mS (w:=1) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) stop_B s41_B s41_L (by decide +kernel)) (zC (mS (w:=0) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=32) stop_B s40_B s40_L (by decide +kernel)) (zC (mS (w:=4) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=1) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) stop_B s31_B s31_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) stop_B s42_B s42_L (by decide +kernel)) (zC (mS (w:=0) stop_B s14_B s14_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) stop_B s43_B s43_L (by decide +kernel)) (zN)))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(3,2,1)]),(5,[(0,2,3),(1,3,2)]),(6,[(0,4,3),(1,4,1),(1,1,2),(3,5,7)]),(7,[]),(8,[(3,4,3),(3,2,1)]),(6,[(3,4,3),(1,4,1),(1,1,2),(0,6,2)]),(8,[(3,4,3),(3,1,2)]),(6,[(1,4,1),(1,0,2),(1,1,2),(0,5,6)]),(6,[(1,4,1),(1,1,2),(2,5,2),(1,7,0)]),(6,[(1,4,1),(1,1,2),(3,4,6),(3,7,3)]),(6,[(1,0,1),(3,4,5),(3,0,2),(1,1,2)]),(6,[(1,0,1),(3,0,2),(1,1,2)]),(9,[(3,3,4),(1,5,0),(1,3,1)]),(10,[(3,0,2),(3,1,2),(1,1,4),(3,5,7)]),(5,[(3,3,2),(1,4,0)]),(11,[(1,3,1),(1,1,2)]),(2,[(3,0,2)]),(12,[]),(13,[(3,3,2),(3,1,2),(1,1,0)]),(14,[]),(2,[(3,0,1)]),(15,[(1,1,2),(1,4,5)]),(8,[(1,1,2)]),(16,[(1,1,0)]),(12,[(0,2,0)]),(17,[(3,4,2),(1,4,1)]),(17,[(3,4,2),(1,4,1),(3,2,6)]),(9,[(1,3,1),(0,3,4)]),(5,[(3,3,2)]),(6,[(0,4,3),(1,4,1),(1,1,2),(0,6,2)]),(6,[(0,4,3),(1,4,1),(1,1,2)]),(5,[(1,2,3)]),(18,[]),(5,[(3,2,3)]),(19,[(3,1,2),(1,1,0),(0,2,6)]),(19,[(3,1,2),(1,1,0),(3,2,6)]),(6,[(0,4,3),(1,1,2),(3,5,6)]),(17,[(1,4,1),(3,2,5),(1,6,0)]),(6,[(2,4,3),(1,5,1),(1,1,2)]),(10,[(3,4,3),(1,4,1),(0,6,2)]),(6,[(3,4,3),(1,4,1),(1,1,2)]),(8,[(3,4,3),(1,1,2)]),(11,[(3,1,2),(1,5,0)]),(6,[(1,4,1),(3,0,2),(1,1,2)]),(5,[(0,2,3)]),(6,[(1,4,1),(1,1,2),(3,2,6),(1,7,0)]),(15,[(1,4,1),(1,1,2)]),(20,[]),(10,[(1,1,4),(3,2,5)]),(6,[(1,4,1),(1,1,2),(0,5,2)]),(10,[(1,4,1),(0,5,2),(1,2,5)]),(15,[(1,1,2),(3,4,5)]),(10,[(1,4,1),(2,5,2),(1,2,5)]),(6,[(1,4,1),(1,0,2),(1,1,2)]),(6,[(1,4,1),(1,1,2),(3,4,6)]),(10,[(1,1,4),(3,2,5),(1,6,0)]),(11,[(0,4,1),(1,1,2)]),(21,[]),(6,[(1,0,1),(3,4,5),(1,1,2)]),(5,[(1,0,2)]),(16,[]),(10,[(1,0,1),(3,0,2),(1,1,2)]),(10,[(1,0,1),(3,0,2),(1,1,4)]),(10,[(1,0,1),(3,0,2),(1,2,4)]),(19,[(1,1,0),(3,2,5)]),(10,[(1,0,1),(1,1,4),(3,5,2)]),(10,[(1,0,1),(1,1,4),(3,2,6)]),(3,[(1,0,1)]),(22,[]),(13,[(3,1,2),(1,5,3),(1,1,0)]),(13,[(3,3,2),(1,5,3),(0,4,6)]),(10,[(1,0,2),(1,2,4),(3,1,6)]),(10,[(3,0,2),(3,1,2),(1,1,4)]),(10,[(3,0,2),(1,1,4),(3,5,6)]),(10,[(3,0,2),(1,2,4),(3,1,6)]),(11,[(3,3,1),(1,1,2)]),(10,[(3,1,2),(1,5,0),(1,1,4)]),(11,[(1,3,2),(3,1,2),(1,6,0)]),(6,[(3,1,2),(1,5,4),(1,1,2)]),(11,[(2,4,1),(1,1,2)]),(11,[(0,4,2),(1,1,2)]),(11,[(1,3,2),(1,1,2)]),(11,[(1,3,1),(1,5,2)]),(11,[(3,3,2),(1,1,2)]),(6,[(1,1,2),(3,4,5),(1,6,3)]),(6,[(1,1,2),(3,4,5),(3,6,3)]),(13,[(3,3,2)]),(11,[(2,4,1),(1,5,0)]),(13,[(3,3,2),(1,1,2)]),(13,[(3,3,2),(3,1,2)]),(13,[(3,3,2),(1,1,0)]),(13,[(3,3,2),(3,1,0)]),(13,[(3,3,2),(1,2,0)]),(15,[(1,1,2)]),(13,[(1,1,2),(3,3,5)]),(13,[(1,1,2),(1,5,0)]),(13,[(3,1,2),(1,1,0)]),(13,[(1,1,0),(3,3,5)]),(13,[(1,1,0),(1,2,0)]),(16,[(1,2,0)]),(13,[(1,1,0),(1,2,5)]),(13,[(1,2,0),(3,3,5)]),(5,[]),(19,[(1,1,2),(3,1,2)]),(17,[(3,4,2),(1,5,4)]),(19,[(3,1,2),(1,1,0)]),(19,[(1,1,0),(0,2,5)]),(17,[(1,4,1),(0,2,5)]),(6,[(0,4,3),(1,1,2)]),(17,[(1,4,1),(1,2,5)]),(17,[(1,4,1),(3,2,5)]),(20,[(3,0,2)]),(6,[(1,4,3)]),(6,[(1,4,3),(1,1,2)]),(23,[(1,0,1)]),(6,[(2,4,3),(1,1,2)]),(8,[(3,4,3)]),(6,[(3,4,3)]),(6,[(3,4,3),(1,1,2)]),(8,[(3,0,1)]),(24,[]),(6,[(1,4,1),(1,1,2)]),(11,[(1,3,1),(3,0,5)]),(11,[(2,1,2)]),(6,[(1,4,1),(1,1,2),(3,2,6)]),(10,[(1,4,1),(1,0,5)]),(10,[(1,4,1),(0,5,2)]),(6,[(1,4,1),(1,1,2),(2,5,2)]),(10,[(1,1,4),(1,2,5)]),(6,[(1,4,1),(2,5,2),(1,6,0)]),(11,[(2,4,2),(1,1,2)]),(11,[(1,1,2),(0,4,5)]),(18,[(3,0,1)]),(11,[(2,4,1)]),(15,[(2,0,4)]),(23,[]),(6,[(3,1,2),(1,1,2)]),(25,[]),(6,[(1,3,2),(3,0,5)]),(11,[(3,0,1)]),(10,[(1,0,1),(3,0,2)]),(19,[(1,1,2)]),(10,[(1,0,1),(1,1,2)]),(10,[(1,0,1),(1,1,4)]),(10,[(1,0,1),(3,5,2)]),(10,[(1,0,1),(1,2,4)]),(8,[(3,2,1)]),(11,[(1,0,1)]),(6,[(1,0,1),(1,1,2)]),(10,[(1,0,2),(3,1,2)]),(10,[(1,0,2),(3,1,5)]),(10,[(1,0,2),(1,2,4)]),(15,[(0,0,4)]),(17,[(3,0,2),(1,5,4),(0,3,6)]),(10,[(3,0,2),(1,5,1)]),(8,[(3,0,2)]),(25,[(1,3,0)]),(10,[(3,0,2),(1,5,4)]),(6,[(1,0,2),(3,0,2)]),(5,[(3,0,3)]),(19,[(1,2,0)]),(10,[(3,0,2),(1,1,2)]),(10,[(3,0,2),(3,1,2)]),(10,[(3,0,2),(1,1,4)]),(6,[(1,3,2),(3,1,5)]),(10,[(3,0,2),(1,2,4)]),(6,[(3,0,2),(1,1,2)]),(19,[(1,2,0),(3,1,5)]),(6,[(1,0,2),(3,3,5)]),(11,[(1,3,2),(3,1,5)]),(25,[(0,1,3)]),(26,[]),(11,[(1,3,1),(0,4,5),(3,0,5)]),(11,[(1,3,1),(0,4,5)]),(11,[(1,3,1),(2,5,2)]),(11,[(1,3,1)]),(11,[(1,3,2),(3,0,5)]),(10,[(1,1,2),(3,0,5)]),(10,[(3,1,2),(1,5,0)]),(8,[(3,1,2),(1,5,0)]),(10,[(3,1,2),(1,5,4)]),(8,[(3,1,2)]),(10,[(3,1,2),(1,1,4)]),(11,[(1,3,2),(3,1,2)]),(10,[(3,1,2),(1,2,4)]),(17,[(1,4,1),(3,4,5)]),(10,[(1,2,4),(3,1,5)]),(15,[(2,1,4)]),(11,[(0,4,1)]),(17,[(3,4,2),(1,5,4),(0,3,6)]),(6,[(3,1,2),(1,5,3),(3,4,6)]),(11,[(3,1,2)]),(11,[(1,1,2)]),(8,[(1,0,1)]),(11,[(3,3,2)]),(6,[(1,1,2),(3,3,5)]),(6,[(1,1,2),(0,3,5)]),(8,[(3,2,1),(1,5,0)]),(6,[(1,1,2),(3,2,5),(1,6,0)]),(11,[(3,1,2),(1,5,3)]),(11,[(0,4,2),(1,5,1)]),(6,[(1,1,2),(3,4,5)]),(11,[(3,3,2),(1,5,1)]),(6,[(1,0,2),(1,1,2)]),(6,[(1,1,2),(0,4,5)]),(11,[(1,1,2),(3,3,5)]),(6,[(1,4,0),(3,0,2)]),(19,[(2,4,3)]),(15,[]),(27,[]),(6,[(1,4,0),(2,5,3)]),(13,[(1,1,2)]),(13,[(3,1,2)]),(13,[(1,1,0)]),(13,[(3,1,0)]),(13,[(1,2,0)]),(17,[(1,4,2)]),(17,[(3,4,2)]),(10,[(1,1,2)]),(19,[(3,1,2)]),(10,[(3,1,2)]),(19,[(1,1,0)]),(17,[(1,4,1)]),(15,[(1,3,4)]),(10,[(1,1,4)]),(6,[(1,4,1),(0,5,2)]),(6,[(1,4,1),(2,5,2)]),(11,[(2,4,2)]),(5,[(1,0,3)]),(6,[(1,4,2),(3,1,5)]),(6,[(3,2,4)]),(6,[(3,4,2),(1,5,3)]),(6,[(3,4,2),(3,5,3)]),(6,[(1,1,2)]),(6,[(1,0,2)]),(8,[(1,0,2)]),(6,[(3,0,2)]),(6,[(1,3,2)]),(6,[(3,3,2)]),(6,[(3,1,2)]),(6,[(1,0,1),(3,0,2)]),(10,[(1,0,1)]),(11,[(3,0,2)]),(10,[(1,0,2)]),(19,[(3,1,0)]),(6,[(2,0,2)]),(25,[(2,3,0)]),(19,[(2,2,0)]),(13,[(3,3,2),(1,5,3)]),(6,[(2,1,2)]),(10,[(3,0,2)]),(6,[(0,3,2)]),(11,[(1,0,2)]),(6,[(0,1,2)]),(11,[(3,3,1)]),(11,[(1,3,2)]),(6,[(1,3,1)]),(17,[(1,2,1)]),(6,[(1,3,2),(3,4,5)]),(6,[(2,3,2)]),(11,[(1,3,2),(0,4,5)]),(10,[(1,2,4)]),(28,[(1,2,4)]),(6,[(3,1,2),(1,5,4)]),(15,[(0,1,4)]),(6,[(3,1,2),(1,5,3)]),(6,[(3,1,2),(3,5,3)]),(10,[(1,1,4),(3,4,5)]),(6,[(0,0,2)]),(5,[(3,0,2)]),(8,[(0,2,1)]),(6,[(1,1,2),(3,2,5)]),(11,[(0,4,2)]),(11,[(0,1,2)]),(10,[(1,2,4),(3,4,5)]),(19,[]),(13,[]),(6,[(1,4,0)]),(17,[]),(11,[]),(10,[]),(8,[]),(17,[(2,3,4)]),(6,[(1,4,1)]),(6,[(1,4,2)]),(6,[]),(6,[(3,4,2)]),(6,[(1,0,3)]),(6,[(1,0,1)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[6,8,9,10,11,12,14,16,17,18,19,20,22,26,27,30,32,33,34,35,36,38,40,41,42,43,44,46,48,50,51,52,54,58,59,62],[0,1,2,3,4,5,7,13,15,21,23,24,25,28,29,31,37,39,45,47,49,53,55,56,57,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[64,256,512,1024,2048,4096,16384,65536,131072,262144,524288,1048576,4194304,67108864,134217728,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,281474976710656,0x4000000000000,0x8000000000000,4503599627370496,0x40000000000000,0x400000000000000,0x800000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,128,8192,32768,2097152,8388608,16777216,33554432,268435456,536870912,2147483648,137438953472,549755813888,35184372088832,0x800000000000,562949953421312,9007199254740992,0x80000000000000,72057594037927936,0x200000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 294 294 268435455 36 28 268435456 (oL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[0,1,2,3,8,4,22,65,24,28,107,37,73,27,142,62],[128,38,21,20,52,11,125,36,91,29,144,284,226,180,197,98],[113,53,117,152,186,110,146,160,280,286,238,165,47,138,26,140],[213,224,33,164,196,69,141,227,64,92,259,240,161,198,126,260],[297,30,35,193,296,40,88,124,127,233,178,295,303,300,17,151],[163,229,19,121,239,403,86,199,298,299,314,389,108,221,301,302],[309,311,312,313,315,304,306,333,334,335,373,378,382,390,429,431],[461,462,423,586,174,222,254,290,294,310,317,25,305,308,347,371],[376,381,402,404,405,408,416,434,442,465,469,484,119,133,638,653],[172,218,257,16,316,318,307,32,319,323,324,327,331,346,361,369],[374,375,380,386,401,406,407,410,411,422,433,445,87,452,458,463],[466,592,594,603,622,636,645,689,713,750,212,249,329,330,340,341],[343,349,364,365,368,377,383,388,398,414,418,424,435,436,437,439],[444,448,449,454,457,459,460,464,467,471,472,481,395,427,451,535],[536,567,588,593,620,640,695,696,705,748,242,321,325,326,337,338],[49,344,348,357,359,372,379,384,385,391,397,412,413,417,421,426],[428,430,432,455,456,468,470,475,476,477,478]]
def stop_d_3:List (List Nat):=[[y1W,yd,y1,yo],[y7,y1W,y3,yo],[y7,y30,yl,yo]]
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=0) (nx:=[]) (dH stop_P 0 0 []) stop_cfg (LN0 true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:3=stop_d_3.length:=rfl
def stop_d_4:List (List Nat):=[[y5q,yp,y2,y1,y6],[yp,y2,yx,yo,ye],[y31,y2,yd,y1,yo],[yp,yl,yd,y1,yo],[y1W,y0,yd,y1,y6],[y17,y3,yl,y0,y6],[y7,yp,y3,yl,yo],[y7,y1W,y3,y0,y6],[y1W,y3,y4,y1,yo],[y7,ym,y3,yl,yo],[ya,y5r,y0,y1,y6],[ya,y7K,y0,y1,y6],[y18,y0e,y3,y0,ye],[y32,yv,y0,y1,y6],[y0A,yv,y0,y1,y6],[yw,y3,y5s,y0,y1],[y0f,y0l,y2,y0,y6],[y7,y0l,yl,y0,y6],[y7,y0Q,yl,y0,y6],[y7,y3,y1X,yl,yo],[y7,y1Y,y3,yl,yo],[y3,y7L,yl,y0,y6],[y7,y3R,yl,y0,y6],[y7,y30,yl,y0,y6],[y30,yl,y4,y1,yo]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4:LN true stop_T 4 stop_d_4:=lSF (nl:=3) (nx:=stop_x_3) (dH stop_P 8 23 [0xf3df3df10f10f3df10f09e0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4:=t16 stop_d_4
theorem stop_n_4:25=stop_d_4.length:=rfl
def stop_d_5_0:List (List Nat):=[[y3,y2,y7M,y0,y1,y6],[yj,y2q,y3,y2,y0,y6],[y2q,y5t,y3,y2,y0,y6],[yp,y2,yx,y1,yk,y6],[y1m,yp,y2,yd,y1,y6],[y0r,y2,yd,y1,yo],[y0r,y2,y0,yd,y1,ye],[y0r,y2,y0,yd,y1,y5u],[y0r,y5v,y2,y0,yd,y1],[yp,y2,yx,y1,y6,yo],[yp,y2,yd,y1,yo,ye],[yj,yp,y2,yd,y1,yo],[y0K,yp,y2,yd,y1,y6],[yp,y2,yx,y33,y1,y6],[yp,y2,y0,yx,y6,ye],[y31,y2,y0,yd,y1,y6],[yp,yl,y0,yd,y1,y6],[y17,y3,y2,y0,yQ,y6],[yj,y17,y3,y2,y0,y6],[y7,y0r,y3,y2,y1,yo],[yj,y7,yp,y3,y2,yo],[y0K,y7,yp,y3,y2,y6],[y7,y5w,y3,y2,y0,y6],[y7,yp,y3,yl,y0,y6],[y31,y3,y2,y4,y1,yo],[yp,y3,yl,y4,y1,yo],[y1W,y3,y0,y4,y1,y6],[y7,y3,yl,y0,yt,y6],[y3,y2,y0,y3S,y6,ye],[y3,yl,y0,y1Z,y1,y6],[yj,y7,ym,y3,y2,yo],[y0K,y7,ym,y3,y2,y6],[y7,ym,y3,yl,y0,y6],[ym,y3,yl,y4,y1,yo],[y3T,ya,y2,y0,y1,y6],[ya,y2,y0,yx,y6,ye],[ya,yl,y0,yd,y1,y6],[y7,ya,y3,yl,y0,y6],[y7N,ya,y2,y0,y1,y6],[yw,y3,y0,yd,y9,ye],[y3,y2,y0,y2r,y6,ye],[y3,y2,y0,yd,y1H,ye],[y3,yl,y0,yd,y1,y6],[y3,y2,y0,y7O,y1,y6],[y7P,y3,y2,y0,y1,y6],[y8,y3,y0,yd,yR,ye],[y3,yl,y0,yd,y6,yh],[y0Z,y2,yd,y1,y6,ye],[y18,y3,y2,y0,yd,ye],[y0j,y3,y0,yd,y1,ye],[yj,y0j,y3,y0,yd,y1],[y5q,y3,y2,y0,y1,y6],[y3,y2,y0,yx,yo,ye],[y3,yl,y0,yd,y1,yo],[y3,y2,y0,yx,y1n,y6],[yD,y3,y2,y0,yx,ye],[yD,y3,yl,y0,yd,y1],[y3,y5r,y0,yd,y1,y6],[y34,y3,y2,y0,y1,y6],[y34,y3,y2,y0,yx,y6],[y34,y3,y2,y0,y6,ye],[y0b,y0o,y0,yd,y1,y6],[y3,y0o,y0,yd,y6,ye],[y3,y2,y0,y7Q,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=25) (nx:=stop_x_4) (dH stop_P 75 30 [0x12e03e025fd0051f3df10f09f10f0521f10fd00612f09fd007f1d5f05f1ef120f1e00f2345f12f09f24f05f12f1df24f230f11e0fd0091fd00a45ba1055005,0x50e0f3df1000f05fd00600505fd00c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[y3,y7R,y0,yd,y1,y6],[y35,y2,yd,y1,y6,ye],[y3,y7S,y0,y1,y6,ye],[y3,yl,y0,yd,y6,ye],[y3,yl,y0,y2s,y1,y6],[y3U,yl,y0,yd,y1,y6],[y36,yl,y0,yd,y1,y6],[y3,y1I,y0,y2s,y1,y6],[y3,y2,y0,y2s,y6,ye],[y0f,y0c,y3,y2,y0,y6],[yj,y7,y3,y2,y0g,y6],[yj,y7,y0B,y3,y2,y6],[y3,y1o,y7T,y2,y0,y1],[y18,y0e,y3,y0,y1,y6],[y0e,y3,y0L,y0,y1,y6],[y8,y0e,y3,y0,y6,ye],[y0e,y3,y37,y0,y1,y6],[yw,y0e,y3,y0,y1,ye],[yj,yw,y0e,y3,y0,y1],[y3,y7U,y2,y0,y1,y6],[y2t,y0e,y3,y0,y1,y6],[y0e,y3,yl,y0,y1,y6],[y8,y0A,y0,yc,yf,y5],[y8,y0A,y0,yc,y1,y6],[y8,yG,y0,yc,yf,y5],[y8,yG,y0,yc,y1,y6],[y8,y2u,y0,yc,yf,y5],[y3,y20,y0,yc,yf,y5],[y3,y3V,y0,yc,y1,y6],[y3,y20,y0,yc,y1,y6],[yw,yG,y0,yc,y1,y6],[yE,yG,y2,y0,y1,y6],[y0K,yw,y3,y0,yc,y1],[yw,y3,y0,yc,y1,y1n],[y18,y3,y0,yc,ye],[y3,yl,y0,yc,y1,yo],[y38,y3,yv,y0,y1,y6],[y3,yv,y0,y21,y1,y6],[yE,y32,y2,y0,y1,y6],[y32,yv,y0,y4,y1,y5],[y7,y0l,y2,y0,y9,y6],[y7,y3,yl,y0,y6],[y0b,y3,yv,y0,y1,y6],[y0A,yv,y0,y4,y1,y5],[y3,yv,y0,y0h,y1,y6],[yE,y0A,y2,y0,y1,y6],[y7,y8,y0A,y2,y0,y6],[y8,y3,yv,y0,yk,y6],[y7,y8,yG,y2,y0,y6],[y1p,yC,y8,y3,y0,y6],[y7,y3,y2,y0L,y0,yq],[y7,y3,y2,y20,y0,y6],[y8,y3,yv,y0,yS,y6],[y7,y8,y0l,y2,y0,y6],[y7,y3,y2,y0L,y0,yo],[y7,y3,y2,y3V,y0,y6],[yG,y2,yv,y0,y1,y6],[y0f,yB,y3,y2,y0,y6],[yw,y3,y2,y0,y22,y1],[y3,y1X,yl,y4,y1,yq],[y1Y,y3,yl,y4,y1,yq],[y7V,y7,y3,y2,y0,y6],[y23,y0f,y3,y2,y0,y6],[y7,y3,y0s,yl,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=25) (nx:=stop_x_4) (dH stop_P 34 78 [0xfd00dfd00e050e1fd00f1fd00f1fd00f10e1f580fd00ff13e0451f13e01fd012001fd012400f17]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y3,y0s,yl,y0,y1,y6],[y3,y3W,y0,y1,y6,ye],[yj,y7,y3,y2,y3X,y6],[y3,y2,y0,yx,y6,ye],[y34,y7,y3,y2,y0,y6],[y0f,y0t,y3,y2,y0,y6],[y7,y0t,y3,yl,y0,y6],[y0l,y2,yv,y0,y1,y6],[y3,yv,y0,y39,y1,y6],[yw,y3,yv,y0,y1,yo],[y3,y2,y5s,y0,y1,y6],[yE,y0l,y2,y0,y1,y6],[y7,y0l,y2,y0,yQ,y6],[yj,y7,y0l,y2,y0,y6],[y7,y0Q,y2,y0,yQ,y6],[yj,y7,y0Q,y2,y0,y6],[y0f,y3,y2,y0,yS,y6],[y7,y3,yl,y0,yS,y6],[y7W,y7,y3,y2,y0,y6],[y2v,y0f,y3,y2,y0,y6],[y7,y3,yl,y0Y,y0,y6],[y0f,y0u,y3,y2,y0,y1],[y7,y3,y3Y,y0,y6],[y24,y7,yD,y3,y2,y0],[y3,y2,y0,y7X,y1,y6],[y7,y0f,y3,y2,y0,yo],[y7,y3,y2,yl,y0,yo],[y7,y3,yl,y0,yo],[y7,y7Y,y3,y2,y0,y6],[y0f,yD,y3,y2,y0,y1],[y7,yD,y3,yl,y0,y1],[y7,y0f,yD,y3,y2,y0],[y7,yD,y3,yl,y0],[y0f,y3,y2,y0,yQ],[y7,y0f,y3,yl,y0,y6],[y7,y0f,y3,y1I,y0,y6],[y0f,y2w,y3,y2,y0,y6],[y0f,y3,yl,y0,y6],[y0f,y3,y2,y0,y19,y6],[y7,y3,y25,yl,y0,y6],[y7,y2w,y3,yl,y0,y6],[y7,y3,yl,y0,y19,y6],[y7,y3,yl,y26,y0,y6],[y7,y3U,y3,yl,y0,y6],[y7,y36,y3,yl,y0,y6],[y7,y3,y1X,yl,y0,y6],[y7,y1Y,y3,yl,y0,y6],[yu,y3,y2,y1a,y1,y6],[yu,y0Z,y3,y2,y1,y6],[yu,y5x,y2,y0,y1,y6],[yu,y3,yl,y0,y6],[y3R,yl,y0,y4,y1,y5],[y3,y1X,yl,y4,y1,yo],[y1Y,y3,yl,y4,y1,yo],[y3,yl,y0,y5y,y1,yo],[yu,y3,y2,y3Z,y1,y6],[yu,y35,y3,y2,y1,y6],[y3,yl,y0,y5z,y1,y6],[y3,yl,y0,y7Z,y1,y6],[y3,yl,y0,y80,y1,y6],[y3R,yl,y0,y4,y1,y6],[y30,yl,y0,y4,y1,y6],[y3,yl,y0,y81,y1,y6],[y82,y3,yl,y0,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=25) (nx:=stop_x_4) (dH stop_P 55 103 [0xe2f13f25f25f3ef26f27b8f26f2745455f12f1144f28f1f44550544045505440f29045f28f59f3ff1f45f28f5af1ff59f5af3f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2))
def stop_x_5:=t16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:192=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[y3,y0o,y0,y4,y1,y5],[y8,y3,y0,yy,y1,y6],[y2x,y8,y3,y0,y4,yh],[y7,y8,y3,yb,y0,y6],[yH,y3,y2,y4,y1,y5,ye],[y7,yH,y3,y2,y1,y6],[yH,y3,y2,y4,y1,y6,yh],[yH,y3,y2,y4,y1,y6,ye],[yw,y3,y0,yy,y1,y6],[y3,y2,y0,yy,y1,y6,ye],[y3,y2,y0,y40,y1,y5,y6],[y3,y2,y0,y40,y1,y6],[y3,y2,y0,y5A,y1,y6],[y7,y3,y2,y41,y0,y1,y6],[y3,y2,y41,y0,y4,y1,ye],[y3,y2,y0,y0W,y1,y6],[y3,y2,y0,yA,y1,y6,ye],[y02,y3,yv,y0,y1,y6],[y7,y3,y2,y0,y0M,y6],[y3a,y3,y2,y0,y1,y6],[y3a,y3,y2,y0,y0M,y6],[y0m,y3,y2,y4,yk,y6],[y7,y0m,y3,y2,y0,y6],[y2q,y3,y2,y0,y1,y6],[y0m,y3,y2,y0,y4,y6,ye],[yj,y0m,y3,y2,y0,y4,y6],[y2q,y0m,y3,y2,y0,y6],[y0m,y3,y2,y0,y4,y6,y83],[y0m,y5t,y3,y2,y0,y4,y6],[yp,y2,yd,y1,yk,y6],[yp,y2,y4,yx,y1,yk,y5],[y0r,y2,y0,yd,y1,y6],[y0r,y2,y0,yd,y1],[yp,y2,yd,y1,y6,yo],[yp,y2,y0,yx,y1,y6],[yp,y2,y0,yd,yQ,y1,y6],[yp,y2,y0,yd,y1,y6,ye],[yj,yp,y2,y0,yd,y1,y6],[yp,y2,y4,yx,y33,y1,y5],[yC,yp,y3,y2,y1,yf,y5],[y7,yp,y3,y2,y1,yk,y6],[yC,yp,y3,y2,y1,y6],[y1m,yp,y3,y2,y4,y1,y6],[y17,y3,y2,y0,y1,yf,y5],[y7,y17,y3,y2,y0,y1,y6],[y17,y3,y2,y0,y1,y5B,y5],[y17,y3,y2,y0,y1,y6],[y7,yp,y3,y2,yS,y1,y6],[y7,y3,y2,y0,y1,y84],[y7,y0r,y3,y2,y0,y1,y6],[y7,y0r,y3,y2,y0,y1],[y7,yp,y3,y2,y1,y6,yo],[y7,yp,y3,y2,y0,yQ,y6],[yj,y7,yp,y3,y2,y0,y6],[y0r,y3,y2,y4,y1,yo],[y0r,y3,y2,y0,y4,y1,ye],[y0r,y3,y2,y0,y4,y1,y5u],[y0r,y5v,y3,y2,y0,y4,y1],[yp,y3,y2,y4,y1,yo,ye],[yj,yp,y3,y2,y4,y1,yo],[y0K,yp,y3,y2,y4,y1,y6],[y31,y3,y2,y0,y4,y1,y6],[y5w,y3,y2,y0,y4,y1,y6],[yp,y3,yl,y0,y4,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 521 17 [0xe150e55b7110e0b70e0505e04550e45106106fd0170e052010e32160e05080080e316110e0f4050e15010d3b2900209110e52010e310e020f3d025b2be110e3,0x55050010010e1110e110010f131226e042244005510e1460224644226e04224e06440e022033003003020e120e320e2510e520e0f06080620fd01f0020e320e2,0xf0908f0906202e432e06e013113f0523112132e03f1d1f052152112e15e1225f1e2e45f12fd0075e222f1e2e45f235f242e5fd0055fd00552ef305f1e2326e01,0x3113f11232e031121f2af413f2b2e1112e311bebef5b2f052f11211f5cd7f42fd022532f5c1f07f122f25f2a32f42bc31f07f3e1321f5c5f41d71f5b260113e0,0x1b0113e5633b03b0663f1d0b06b6400b61b00e166022b6b066f26f270b001226e04224e064402e0105f28552e15e1f2865e12e0f2811f1ff29f2600fd0274045,0xf595f3ff27fd01f5f0a45f1f32e15f1e323355335f28220f12b65f232b65fd005bc2f24f5af2a2f5d2f41f1f2f2bf2910802f25f5afd029012002f590fd140fd,0x2a04045f3ef5df3f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[y3,y2,y0,y5C,y1,y6],[y2y,yu,y3,y2,y0,y4,y1],[y7,y3,y2,y0,y5D,y1,y6],[y7,y3,y2,y0,y42,y1,y6],[y7,y3,y2,y0,yt,yQ,y6],[yj,y7,y3,y2,y0,yt,y6],[yu,y3,y2,y0,yt,y1,y6],[y3,yl,y0,yt,y4,y1,y5],[y3,y2,y0,y42,y4,y1,ye],[y3,yl,y0,yt,y4,y1,y6],[y3,y2,y0,y3S,y1,y6],[y3,y2,y0,y1Z,yQ,y1,y6],[y3,y2,y0,y1Z,y1,y6,ye],[yj,y3,y2,y0,y1Z,y1,y6],[y3,y85,y0,y4,y1,y5],[ym,y8,y3,y0,yc,yf,y5],[ym,y8,y3,y0,yc,y1,y6],[ym,yw,y3,y0,yc,y1,y6],[yE,ym,y3,y2,y0,y1,y6],[y7,ym,y3,y2,y0,y9,y6],[yM,ym,y3,y2,y0,y1,y6],[y7,ym,y8,y3,y2,y0,y6],[yC,ym,y3,y2,y1,yf,y5],[y7,ym,y3,y2,y1,yk,y6],[yC,ym,y3,y2,y1,y6],[y1m,ym,y3,y2,y4,y1,y6],[ym,y3,y2,yv,y0,y1,y6],[y7,ym,y3,y2,yS,y1,y6],[y7,ym,y3,y2,y1,y6,yo],[y7,ym,y3,y2,y0,yQ,y6],[yj,y7,ym,y3,y2,y0,y6],[ym,y3,y2,y4,y1,yo,ye],[yj,ym,y3,y2,y4,y1,yo],[y0K,ym,y3,y2,y4,y1,y6],[ym,y3,yl,y0,y4,y1,y6],[y4L,y3,y0,y4,y1,y6],[y1U,y3,y2,y0,y1,y6],[yu,y3,y2,y0,y4,y1,y2z],[y3b,y2,y0,yd,y1,y6],[ya,y2,y0,yx,y1,y6],[ya,y2,y0,yd,yQ,y1,y6],[ya,y2,y0,yd,y1,y6,ye],[yj,ya,y2,y0,yd,y1,y6],[y7,ya,y2,y0,y1b,y1,y5],[ya,y2,y0,y1b,y1,y6],[y7,ya,y0c,y2,y0,y1,y6],[ya,y43,y2,y0,y4,y1,y6],[y7,y3Q,y3,y2,y0,y1,y6],[y23,y7,ya,y2,y0,y1,y6],[y7,y3,y3b,y2,y0,y1,y6],[y7,ya,y0u,y2,y0,y1,y6],[y7,ya,y3,y2,y0,yQ,y6],[yj,y7,ya,y3,y2,y0,y6],[yu,ya,y3,y2,y0,y1,y6],[ya,y3,yl,y0,y4,y1,y5],[y3,y3b,y2,y0,y4,y1,ye],[ya,y5E,y2,y0,y4,y1,y6],[ya,y0u,y2,y0,y4,y1,ye],[yj,ya,y0u,y2,y0,y4,y1],[ya,y3,yl,y0,y4,y1,y6],[y5F,y3,y2,y0,y1,y6],[y0k,y3,y0,y1,y9,y6],[y0k,y3,y0,y1,y6,yR],[y0k,y3,y2,y0,y1,y6,ye]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 219 87 [0x1e10e12202fb0fb0221020e35fd1420e0fd02bfd142b232fd02bf5e12f5c50e15090190192002011601e2339931002102211f5ffb1fb2f5ff602f5f2fb1f5e0f,0x60fb20010e13110e1221e10221e122121e1fd02cfd009f81fd00afd02c1fd02d1323f81fd02e31fd02df8211fd02cfd009131e122121e025ba2f6145145ba1fd,0x2e12fd00945f82f610110e4501be110e1150e610161019020e050050e210e116100109520e210500150010]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[y3,y3c,y0,y4,y1,y9,y5],[y8,y3,y0,yd,y1,y9,y6],[yw,y3,y0,yd,y1,y9,y6],[y3,y2,y0,y2r,y1,y9,y6],[y3,y2,y0,y2r,y1,y6],[y3,y2,y0,yd,y9,y6,ye],[y3,y2,y0,yd,y1,y1H,y6],[y3,y2,y0,yd,y1,y6,y44],[y45,y3,y2,y0,yd,y1,y6],[y3d,y3,y2,y0,yd,y1,y6],[y8,y0b,y2,y0,yd,y1,y6],[y3,y3c,y0o,y0,y4,y1,y5],[y18,y3,y2,y0,yd,y1,y6],[y3,y2,y0L,y0,yd,y1,y6],[y8,y3,y0,yd,y1,y6,yR],[y8,y3,y2,y0,yd,y6,ye],[yK,y3,y0,yd,y1,y6],[y3,y2,y0,yx,y1,yk,y6],[y3,y2,y0,y5G,y1,y6],[y3,y2,y0,yd,y1,y46,y6],[y1m,y3,y2,y0,yd,y1,y6],[y3,y2,y0,y2A,yd,y1,y6],[y3,y2,y0,yx,y6,yh],[y3,y2,y0,yx,y5,y6,ye],[y3,y2,y0,y5H,y1,y6],[yj,y3,y2,y0,yd,y6,yh],[y3,yl,y0,yd,y1,y5,y6],[y0Z,y2,yd,y1,y6],[y0R,y2,y0,yd,y1,y6,ye],[yw,y3,y0,yd,y1,y6,yR],[y3,y2,y0,yd,y1,yR,ye],[yj,y3,y2,y0,yd,y1,yR],[y24,y3,y2,y0,yd,y1,y6],[y3,y2,y0,yd,y1,y3e,y6],[y3,y37,y2,y0,yd,y1,y6],[yw,y3,y2,y0,yd,y1,ye],[yj,yw,y3,y2,y0,yd,y1],[y0j,y3,y0,yd,y1,y6],[y3,y2,y0,yx,y1,y6,yo],[y3,y2,y0,yd,y1,yo,ye],[yj,y3,y2,y0,yd,y1,yo],[y0K,y3,y2,y0,yd,y1,y6],[y3,y2,y0,yd,y1,y1n,y6],[y3,y2,y3f,y0,yd,y1,y6],[yD,y3,y2,y0,yx,y1,y6],[yD,y3,y2,y0,yd,y1,ye],[yj,yD,y3,y2,y0,yd,y1],[y03,y3,y2,y0,yx,y1,y6],[y3T,y3,y2,y0,yd,y1,y6],[y3,y2,y0,yx,yd,y6,ye],[y3,y2,y0,y5I,y1,y6],[y3,y2,y0,yx,y33,y1,y6],[y3T,y3,y2,y0,yx,y1,y6],[y3,y2,y0,yx,y1,y6,ye],[y3,y2,y0,yx,y6,ye],[yj,y3,y2,y0,yx,y1,y6],[y03,y3,y0o,y0,yd,y1,y6],[y3,y0o,y0,yd,y1,y6],[y03,y3,y2,y0,yd,y6,ye],[y3,y2,y0,yd,y1,y47,y6],[y86,y3,y2,y0,yd,y1,y6],[yj,y3,y2,y0,yd,yQ,y1],[y3g,y2,y0,yd,y1,y6,ye],[y2t,y3,y2,y0,yd,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 341 86 [0x10110f071f2c01be110510e155f2dfd00c5f2cf2d5f2e1511f2e310233113f07135d11fb310e013320e0fd03031d151fb4150d111fd1535fd0305fd153500330,0x350033f05d31102e03102e0320e13e01311313f1d31322115e122d30502210e211f83fb515e0f83fd0321e52e71ef205f84fd00e5f84fd033501e00fd1530bc,0xf07110d7d10e3f071910e0fd0300f2c010e13300350033f85fb6f11f5c1100fd159f62f2a2f85f62bcf072f432f41fb6d71d3f2bfb7b91201f5cfb70f86bc2f8,0x62fd15e2d701e0c611d3151fd036fd037fd00611be1010e110e05050f5bd311001d30e1fd03800f42f81fd006fd006115500f62f8605fd03605fd038fd1620e0,0x13d3010fd1631b7100510e151fd164fd00dfd164d3f0711fd03910fb81fd03ac610c61f070fb93fd03b0e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[y87,y3,y2,y0,y1,y6,ye],[yj,y3,y2,y0,yd,y6,ye],[yj,y3,yl,y0,yd,y1,y6],[y3,y2,yl,y0,yd,y1,y6],[y3,yl,y0,yd,y1,y6],[yj,y3,y1I,y0,yd,y1,y6],[yj,y3,y2,y0,y2s,y1,y6],[y3,y2,y0,y2s,yd,y1,y6],[y0b,y0o,y0,y4,yd,y1,y5],[y3,y0o,y0,y5J,y4,y1,y5],[y88,y3,y0o,y0,y4,y1,y5],[y3,y0o,y0,y4,y5,yh],[y3,y89,y0,y4,y1,y5],[y3,y3Y,y0,y4,y1,y5],[y3,y2,y0,y5K,y1,y6],[y7,y3,y2,y0,y2B,y1,y6],[y5L,y3,y2,y0,y1,y6],[y3,y2,y0,y1b,y1,y6,ye],[yj,y3,y2,y0,y1b,y1,y6],[y7,y43,y3,y2,y0,y1,y6],[yj,y7,y0c,y3,y2,y0,y6],[y8a,y3,y2,y0,y4,y1,y6],[y3,y8b,y2,y0,y4,y1,y6],[y3,y5M,y0,y4,y1,y5],[y3,y5M,y0,y4,y1,y6],[y3h,yu,y3,y2,y0,y4,y1],[y3,y0C,y0,yc,y1,y6],[y3,y2,y0,y27,y1,y6],[y3,y0C,y0,y27,y1,y6],[y7,y3,y0C,y0,y1,y6],[y7,y3,y2,y0,y2C,y1,y6],[y3,y2,y0,y0G,y27,y1,y6],[y3i,y3,y2,y0,y0G,y1,y6],[y3i,y3,y2,y0,y1,y6],[y3,y2,y0,y0G,y00,y1,y5],[y8,y3,y2,y0,y0G,yf,y5],[y8,y3,y2,y0,y0G,y1,y6],[yw,y3,y2,y0,y0G,y1,y6],[yW,y8,y3,y0,yc,yf,y5],[yW,y8,y3,y0,yc,y1,y6],[yW,yw,y3,y0,yc,y1,y6],[yW,yE,y3,y2,y0,y1,y6],[yW,y7,y8,y3,y2,y0,y6],[yW,y3,y2,yv,y0,y1,y6],[y3,y2,y0g,y4,y1,y5,ye],[y7,y3,y2,y0g,y1,y6],[y3,y2,y0g,y4,y1,y6,yh],[yj,y3,y2,y0g,y4,y1,y5],[y3,y2,y0g,y4,y1,y6,ye],[yj,y3,y2,y0g,y4,y1,y6],[y0B,y3,y2,y4,y1,y5,ye],[y7,y0B,y3,y2,y1,y6],[y0B,y3,y2,y4,y1,y6,yh],[yj,y0B,y3,y2,y4,y1,y5],[y0B,y3,y2,y4,y1,y6,ye],[yj,y0B,y3,y2,y4,y1,y6],[y7,y3,y2,y0,y1,y8c],[y7,y3,y1o,y2,y0,y1,y6],[y7,y3,y1o,y2,y0,y1],[yj,y7,yT,y3,y2,y0,y6],[y3,y1o,y2,y0,y4,y1,yh],[y3,y1o,y2,y0,y4,y1,ye],[y5N,y3,y2,y0,y1,y6],[yK,y3,y0,y4,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 266 1 [0xfd168d3b238f63d3f07151fd03cfd16af635310e1fd16bf87f3ef82005500f43fd15e0055f63fd032d11f885fd16af881d30fd1631f17540045e20e1450e1509,0x1010e110e020410e35019110e11d30200130e0350fd03d0502030e310e350e110e350e010010e110e020010e150e03010e3310e150010e350e71101b40011010,0x10101e00e120e02b010e0f89080e0120800120f896010e3260e1f64080e0120800120f6410e320e04b8025010d30e2b01b000f89f6442008d38010e120e030e1,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[y5O,y3,y2,y0,y1,y6],[y3,yv,y0,yi,y1,y6],[y0j,y3,y0,y4,y1,y6],[y8,y8d,y3,y0,y4,y1,y5],[y8,y0e,y3,y0,y1,y6],[yw,y0e,y3,y0,y1,y6],[y0e,y3,y2,y0,yQ,y1,y6],[y0e,y3,y2,y0,y1,y6,ye],[yj,y0e,y3,y2,y0,y1,y6],[y8,y0b,y3,y0,yc,yf,y5],[y8,y0b,y3,y0,yc,y1,y6],[y8,y0A,y0,y4,yc,y1,y5],[y8,y3,y0,y0h,yc,yf,y5],[y8,y3,y0,y0h,yc,y1,y6],[y8,y3,y0,y00,yc,yk,y5],[y8,yG,y0,y4,yc,y1,y5],[y8,y3,y0,yc,yk,yf,y5],[y8,y3,y0,yc,y1,yk,y6],[y8,y3,y0,yc,yk,y6],[y8,y3,y0,y1c,yc,y5],[yB,y8,y3,y0,yc,y6],[y8,y3,y0,yc,yf,y5,yq],[y8,y3,y0,yc,y1,yq,y6],[y8,y3,y0,y4,yc,yq,yh],[y2D,y8,y3,y0,yc,yf,y5],[y8,y3,y0,yc,yf,y1d,y5],[y8,y3,y0,yc,yf,y5,ye],[y8,y3,y0,yc,y5,ye],[y0H,y8,y3,y0,yc,y5],[y8,y3,y0,yc,y6,yh],[y18,y3,y0,yc,y1,y6],[y3,y0L,y0,yc,y1,y6],[y8,y3,y0,yc,y1,y6,yo],[y8,y3,y0,yc,y1,y6,ye],[y8,y3,y0,yc,y6,ye],[y3,yl,y0,y4,y1,y5],[y8,y3,y0,y4,yR,yh],[yG,y2,y0,yc,y1,yf,y5],[yG,y2,y0,yc,y1,y6],[yE,yG,y2,y0,y4,y1,y5],[yK,y3,y0,yc,y1,y6],[yw,y3,y0,yc,y1,yk,y6],[yE,y3,y2,y0,y1,yk,y6],[y1p,y3,y2,y0,y1,y6],[yE,y3,y2,y0,y1,yq,y6],[y1q,y3,y2,y0,yc,y1,y6],[yj,y3,y2,y0,yc,y1,yq],[y0I,y3,y0,y4,yc,y1,yq],[y48,y3,y2,y0,y4,y1,yq],[y3,y2,y0,y22,yc,y1,y5],[y09,y3,y0,yc,y1,y1d,y5],[y2u,y2,y0,yc,y1,yf,y5],[y0I,y3,y0,yc,y1,y6],[y48,y3,y2,y0,y1,y6],[y3,y2,y0,yc,y1,y5P,y6],[y0u,y3,y2,y0,yc,y1,ye],[y3,y37,y0,yc,y1,y6],[yw,y3,y0,yc,y1,yo],[yD,yw,y3,y0,yc,y1],[yw,y3,y0,yc,y1,ye],[yj,yw,y3,y0,yc,y1],[y0j,y3,y0,yc,y1,y6],[yE,y3,y2,y0,y1,y6,yo],[yj,y3,y2,y0,yc,y1,yo]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 425 1 [0x10e11001f130e210e050e030e130011f44fba00b7b7f2ffd00ff44f65110066f66f45001f44fd03f1f8a91f2ff661f30fd03fdd1fbb1f4501010f177f67f46f,0x67101060f46101060614f31f8bf31101066f8b10106e09b7b79900161199b40e160e0f580e1600f580e1b7fd0421b490fd0431090b4fd044b4b401016fbc1010,0xfbd0e15b45b4b459900110e190e15005e085b7b45981150e550f4405f58005fba1551055010e05050f68fd043110b4900da0e05f58055b45f2f5b4b459900110,0x450e150e14480e3f31be9e3be9f8b9f8cbef2032f200e450b700300b4f8c110956f2011010e32005002fd04610101fd047b41461fbc90e210b7b4510e315101,0x50f650e6110e056e09f40699551611f409f32115611fbe5e1600f580e0b40f66990e055010095005050e3f450e41060030e0202fd046110fd189fd048fd047,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[y0K,y3,y2,y0,yc,y1,y6],[y3,y2,y0,yc,y1,y1n,y6],[yD,y3,y2,y0,yc,y1,ye],[y3,y2,y0,y28,y1,y6,ye],[yj,y3,y2,y0,y28,y1,y6],[yE,y38,y3,y2,y0,y1,y6],[yE,y3,yv,y0,y1,y6],[yE,y3,y2,y0,y21,y1,y6],[yE,y3,y2,y0,y1,y6,ye],[y2t,y3,y0,yc,y1,y6],[y3,yl,y0,yc,y1,y6],[y38,y3,yv,y0,y4,y1,y5],[y3,yv,y0,y21,y4,y1,y5],[yE,y32,y2,y0,y4,y1,y5],[yM,y3,y2,y0,y49,y1,y5],[y3,y2,y0,y49,y1,y9,y6],[y7,y10,y3,y2,y0,y9,y6],[yM,y10,y3,y2,y0,y1,y6],[y8,y0P,y0b,y0,y4,y1,y5],[y8,y0A,y0,y4,y1,y9,y5],[y8,y4a,y0,y4,y1,y9,y5],[yM,y8,y3,y0,y4,yk,y5],[yC,y8,y3,y0,y4,y9,y5],[yM,y8,y3,y0,yf,y5],[y7,y8,y3,y0,y9,y6],[yM,y8,y3,y0,y1,y6],[y1J,y8,y3,y0,y4,yh],[y7,yG,y2,y0,y4,y9,y5],[yM,yG,y2,y0,y4,y1,y5],[yC,y3,y2,y0,y9,y6],[yM,y3,y2,y0,y4b,y1,y5],[y7,yY,y3,y2,y0,y9,y6],[yM,yY,y3,y2,y0,y1,y6],[y7,yY,y3,y2,y0,y1,y6],[y3,y2,y0,y8e,y4,y1,y5],[y0v,y3,y2,y0,y4,y9,yh],[y0v,y3,y2,y0,y4,y1,y0S],[yu,y3,y2,y0,y4,y9,yq],[y3j,y3,y2,y0,y4,y1,yq],[y7,y0t,y3,y2,y0,y9,y6],[y7,y0l,y2,y0,y4,y9,y5],[y7,y3,y2,y0,yS,y9,y6],[y7,yw,y3,y0,y9,y6],[y7,y3,y2,y0,y1H,y6],[y3d,y7,y3,y2,y0,y6],[y5Q,yM,y3,y2,y0,y1,y6],[y5R,yM,y3,y2,y0,y1,y6],[yM,yw,y3,y0,y1,y6],[yw,y3,y0,y4,y9,yh],[yu,y3,y2,y0,y9,y6],[y3,y2,y0,y4,y1H,yh],[y3j,y3,y2,y0,y1,y6],[y3,y2,y0,y5S,y1,y6],[yw,y3,y0,y4,y9,ye],[y3,y2,y0,y4,y1H,ye],[y8f,y3,y2,y4,y1,y6],[y3,yl,y0,y4,y1,y6],[y3,y2,y0,y00,y3k,y1,y5],[y0b,y3,yv,y0,y4,y1,y5],[yE,y0b,y3,y2,y0,y1,y6],[y8,y3,y2,y0,y3k,yf,y5],[y8,y3,y2,y0,y3k,y1,y6],[y7,y8,y0b,y3,y2,y0,y6],[y0A,y2,y0,y4,y00,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 224 64 [0x101f32510fbe105e0001b110f130f1300fd04a0e15fd04afd18c1b10e310f30b450fbb0e350fd1895005050f13fbffd04afbffd18c00110103fd04b11414005,0xe35016005010e2540505e045544116964e001042fd04c2f8df8d10e41450011450e7d105451010e010e44480e3115e5005e10e010e110e050110045e00e010e,0x24f2c0490e0400f2e5e0005e040030e33d10e0450e1d1055001f1310f130e310]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y1K,y3,y2,y0,y00,y1,y5],[y3,yv,y0,y0h,y4,y1,y5],[yE,y0A,y2,y0,y4,y1,y5],[yE,y3,y2,y0,y0h,y1,y6],[y8,y0A,y2,y0,y4,yf,y5],[y7,y8,y0A,y2,y0,y4,y5],[y8,y0A,y2,y0,y4,y1,y6],[y1K,y8,y3,y2,y0,yf,y5],[y1K,y8,y3,y2,y0,y1,y6],[y7,y8,y3,y2,y0,y0h,y6],[y1K,y3,y2,y0,y1,yf,y5],[y1K,y3,y2,y0,y1,y6],[y7,y3,y2,y0,y0h,y1,y6],[yC,y8,y3,y2,y0,y00,y5],[y8g,y2,y0,y4,y00,y1,y5],[yG,y2,y0,y4,y00,y1,y5],[yC,y3,y2,y0,y00,y1,y5],[y8,y3,yv,y0,y4,yk,y5],[y8,y3,yv,y0,yf,y5],[y8,y3,yv,y0,y1,y6],[yE,y8,y3,y2,y0,yk,y6],[y8,y8h,y3,y0,y4,y1,y5],[y8,y3,y5T,y0,y4,y1,yN],[y7,y8,y3,y0,y4,yN,yq],[y0v,y8,y3,y0,y4,y1,yN],[y8,y3,y0,y4,yN,ye],[y7,y8,y3,y0,yN,y6],[y1r,y8,y3,y0,y1,y6],[y1r,y8,y3,y0,y4,yh],[yu,y8,y3,y0,y4,yN],[y8,yG,y2,y0,y4,yf,y5],[y7,y8,yG,y2,y0,y4,y5],[y8,yG,y2,y0,y4,y1,y6],[yC,y8,y3,y2,y0,yf,y5],[y7,y8,y3,y2,y0,yk,y6],[yC,y8,y3,y2,y0,y1,y6],[y1p,yC,y8,y3,y0,y4,y5],[yC,y8,y3,y2,y0,y6],[y8,y2E,y3,y0,y4,yh],[y7,y8,y3,y2,y0,yq,y6],[y3,y2,y0L,y0,y4,y1,yq],[y0v,y8,y3,y2,y0,y1,y6],[y8i,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y5U,y5],[y0v,y8,y3,y2,y0,y4,yh],[yu,y8,y3,y2,y0,y4,yq],[y3,y2,y20,y0,y4,y1,y5],[y8,y2u,y2,y0,y4,yf,y5],[y3,y2,y20,y0,y4,yf,y5],[y7,y3,y2,y0L,y0,y1,y6],[y7,y8,y3,y2,y0,y6,ye],[y7,y8,y0t,y3,y2,y0,y6],[y8,y3,yv,y0,yS,y4,y5],[y7,y8,y3,yv,y0,y6],[y7,y8,y0l,y2,y0,y4,y5],[y7,y8,y3,y2,y0,yS,y6],[y7,y3,y2,y0L,y0,y5],[y7,y18,y3,y2,y0,y6],[y7,y3,y2,y0L,y0,y6],[y7,y8,y3,y0,y6,yR],[y7,y8,y3,y2,y0,y6,yo],[yu,y8,y3,y2,y0,y6],[y3,y2,y8j,y4,y1,y6],[y3,y2,y0L,y0,y4,y1,yo]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 323 113 [0xf69b7f47f69f1af476f1a10bef679f48bef1af46f480e3f4810100110e12233f4706b610e01f4900500f1300f470e150100f49050f49614414120e04490e040,0xea5016001010e254050e3b1e00e19840e4bef319f6abef20f8bf6a0f49f6a110e24199f6b6f6b44966966440e080e1f4afd04d110fd04e402f4a0e13200140fd,0x4f0080808fbc0fbd085b8005450e050f0a001011f6c0e1f6c050e150160059f6df6cf6d11058b85e0005f0a5fd01255f0a5055050f4a50e850fd027fd027005,0x5f0ab85e0005f0a5fd01205d150f0a50550e0fc050e650e1d101456010fc00fc1fd04d1410585e2b4b45e003e1030e130e0300fd04e402fc0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7:List (List Nat):=[[y8,y3,y0,y4,yR,ye],[y3,y2,y3V,y0,y4,y1,y6],[y3,y2,y20,y0,y4,y1,y6],[y3,y2,y0,y4,y22,y1,yN],[y3,y2,y0,y4,y5V,y1,yh],[y8k,y3,y2,y0,y4,y1,y5],[y1e,y3,y2,y0,y4,y1,ye],[y8l,y3,y2,y0,y4,y1,y5],[y7,y1e,y3,y2,y0,y1,y6],[yj,y1e,y3,y2,y0,y4,y1],[yu,y1e,y3,y2,y0,y4,y1],[y1r,yw,y3,y0,y1,y6],[y3,y2,y0,y8m,y1,y6],[y3,y2,y0,y5W,y1,y6],[y0j,y3,y0,y4,y1,yh],[y1s,yG,y2,y4,y1,y5],[yC,yG,y2,yU,y4,y1,y5],[y1s,yP,y2,y4,y1,y5],[y1s,yK,y3,y4,y1,y5],[yC,y1s,y3,y2,y4,y1,y5],[y1s,y3,y2,y4,y1,y6],[y01,y1s,y3,y2,y4,y1],[y5X,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y1,y8n],[y7,y1L,y3,y2,y0,y1,y6],[y7,y1L,y3,y2,y0,y1],[yj,y7,y3,y2,yU,y0,y6],[y1L,y3,y2,y0,y4,y1,yh],[y3,y2,y0,y5Y,y4,y1,y5],[y1L,y3,y2,y0,y4,y1,ye],[y5X,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y5Y,y4,y1,y6],[y7,yG,y0V,y0,y4,y1,y5],[yG,y0V,y0,y4,y1,y6],[y7,yK,yG,y0,y4,y1,y5],[yK,yG,y0,y4,y1,y6],[yC,yG,y2,y0,y1,y6],[y09,yG,y2,y0,y4,y1,y5],[yG,y2,yv,y0,y4,y1,y5],[y7,yG,y2,y0,y1,y6],[yw,yG,y2,y0,y4,y1,y6],[y7,yK,yP,y0,y4,y1,y5],[yK,yP,y0,y4,y1,y6],[yC,yP,y2,y0,y1,y6],[y7,yP,y2,y0,y1,y6],[yu,yP,y2,y0,y4,y1,y5],[yC,y3,y0V,y0,y1,y6],[yC,yK,y3,y0,y1,y6],[y1p,yK,y3,y0,y1,y6],[y7,yK,y3,y0,y1,y6],[y3,y2,yv,y0,y1,yk,y6],[y3,y2,y0,y4,y8o,y1,y5],[yC,y3,y2,y3l,y0,y1,y6],[y3,y2,y3l,y0,y1,y6],[y1p,yC,y3,y2,y0,y1,y6],[yC,y3,y2,y0,y8p,y1,y6],[yC,yw,y3,y2,y0,y1,y6],[y4c,y3,y0,y4,y1,y6],[y3m,y3,y2,y0,y1,y6],[y8q,y3,y0,y4,y1,y6],[y3,y8r,y0,y4,y1,y6],[y3n,yu,y3,y2,y0,y4,y1],[y1m,y3m,y3,y2,y0,y4,y1],[y8s,y3,y2,y0,y4,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7:LN true stop_T 6 stop_d_6_7:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 294 102 [0xe24fd1530490e04001f68200fc10da0da00f0a40422010e010010e040e11010e3404b10020e33434224200420e3220020e320e04250520e3500600450080800,0x43e39949494344334993e1443e02994423e2494323f8ed32f8ef20be4234b04f6a443be92f8c4993e144331199112233491e3221e144141166113e1464600330,0x33943e300b70e130e0500b70e1300400405f8e1f49101040010e1500f6b230e0540030e13110e11033490030e1330e3300304]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8:List (List Nat):=[[yu,y3,y2,y0,y4,y1,y3o],[y7,y3,y2,y0,y2A,y1,y6],[yj,y7,yB,y3,y2,y0,y6],[yu,y2F,y2,y0,y4,y1,yq],[yu,y0J,y2,y0,y4,y1,yq],[y7,y0J,y2,y0,y1,y6],[y3,y2,yv,y0,y1,yq,y6],[y7,y3,y2,y0,y5Z,y1,y6],[y8t,y3,y2,y0,y4,y1,y5],[y1q,yw,y3,y2,y0,y4,y1],[y3,y2,y60,y0,y1,y6],[y3,y2,y0,y8u,y1,y6],[y3,y2,y0,y22,y1,y6],[y3,y2,yl,y0,y4,y1,yq],[y3,yl,y0,y4,y1,yq],[y8v,y3,y0,y4,y1,y5],[y0v,y0I,y3,y2,y0,y4,y1],[y3,y2,y4d,y0,y4,y1,yq],[y8w,y3,y0,y4,y1,y6],[y8x,y3,y2,y0,y1,y6],[y7,y61,y3,y2,y0,y1,y6],[y3,y2,y4e,y4,y1,y5,ye],[y62,y3,y2,y4,y1,y5,ye],[y09,y2u,y2,y0,y4,y1,y5],[y09,y8y,y2,y0,y4,y1,y5],[y7,y0l,y2,y0,y1,yf,y5],[y7,y0Q,y2,y0,y1,yf,y5],[y3,y2,y0,y4f,y4,y1,ye],[y3,y2,y3Z,y4,y1,y5,ye],[y35,y3,y2,y4,y1,y5,ye],[y3,yl,y0,y4,y5,ye],[y7,y3,y2,y0,y63,y1,y6],[yj,y23,y7,y3,y2,y0,y6],[y3,y0s,y2,y0,y1,y1t,y6],[y3,y0s,y2,y0,y1,y6,ye],[y7,y3,y0s,y2,y0,yQ,y6],[yj,y7,y3,y0s,y2,y0,y6],[y3,y0s,y2,y0,yQ,y1,y6],[yj,y3,y0s,y2,y0,y1,y6],[y7,y3,y3W,y0,y1,y6],[y7,y3,y2,y3X,y1,y6],[y3p,y3,y2,y0,y1,y6,ye],[yj,y3p,y7,y3,y2,y0,y6],[y0t,y3,y2,yv,y0,y1,y6],[yE,y0t,y3,y2,y0,y1,y6],[y7,y3,y2,y0,y64,y1,y6],[y7,y8z,y3,y2,y0,y1,y6],[y7,y0t,y3,y2,y0,yQ,y6],[yj,y7,y0t,y3,y2,y0,y6],[y0l,y2,yv,y0,y4,y1,y5],[y3,y2,yv,y0,yS,y1,y6],[y7,y3q,y3,y2,y0,y1,y6],[y3,y2,yv,y0,y1,y6,ye],[y7,y3,y2,y8A,y0,y1,y6],[y65,y3,y2,yv,y0,y1,y6],[y3q,y3,y2,yv,y0,y1,y6],[yw,y3,yv,y0,y1,y6],[y3,y2,yv,y0,y1,y6,yo],[y7,y3,y2,y0,y21,y1,y6],[yE,y0l,y2,y0,y4,y1,y5],[yE,y3,y2,y0,yS,y1,y6],[y0Q,y2,y0,y4,y1,y5,y1t],[y7,y0l,y2,y0,yS,y1,y6],[y7,y0l,y2,y0,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8:LN true stop_T 6 stop_d_6_8:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 247 19 [0x50fd0500022b61e3221e144fd051102041f4b010e11010e512211004f4b0020f17f1744fc2f8f554fd0524fd0520e120030330e03110e22334633fd00631545,0x50045e1400b6fd1a3fd03d01bad31d31fd0531fd053fc30e0fd0531d31d3f6e1501010e2b0020e0d302b010e0510e120e02b010e0f90d3e030fc405f0af90fd0,0x1f45001e0012fd054fc5be3f33f3310f6c1e00501010e015105101010e0f1300fc60e110100f34500fd0511f3410b1fc70fd04a0b61f6ff6f11b6b0f33f6fbeb,0xe33b6b0f8df6df4cf91]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9:List (List Nat):=[[y7,y0Q,y2,y0,yS,y1,y6],[y7,y0Q,y2,y0,y1,y5,y6],[y7,y0Q,y2,y0,y1,y6],[y7,y3,y2,y0,y8B,y1,y6],[y7,y8C,y3,y2,y0,y1,y6],[y7,y3,y2,y0,yS,yQ,y6],[yj,y7,y3,y2,y0,yS,y6],[yj,y2v,y7,y3,y2,y0,y6],[y7,y8D,y3,y2,y0,y1,y6],[y7,y3,y2,y0Y,y0,yQ,y6],[yj,y7,y3,y2,y0Y,y0,y6],[y7,y3,y2,y1a,y1,y5,y6],[y7,y0Z,y3,y2,y1,y5,y6],[y7,y3,yl,y0,y5,y6],[y7,y0u,y3,y2,y0,y1,ye],[y7,yD,y3,y2,y0,y1,ye],[y7,y29,y3,y2,y0,y1,y6],[y7,y3,y2,y0,y8E,y1,y6],[y7,y3,y2,y0,y2a,y1,yo],[y7,yD,y3,y2,y0,y2a,y1],[y7,y3,y8F,y2,y0,y1,y6],[y7,y3,y2,y0,y3r,y1,y6],[yj,y7,y0u,y3,y2,y0,y1],[y7,y3,y2,y0,y8G,y1,y6],[y4g,y7,y3,y2,y0,y6],[y7,y8H,y3,y2,y0,y1,y6],[y7,y3,y2,y1a,y1,y6],[y7,y0Z,y3,y2,y1,y6],[y7,yD,y3,y2,y0,y1,yR],[y7,y2G,y3,y2,y0,y1,y6],[y24,y7,y3,y2,y0,y6],[y7,y3,y2,y0,y39,y1,y6],[y7,yw,y3,y2,y0,y1,yo],[y7,yD,yw,y3,y2,y0,y1],[y7,y3,y2,y0,y8I,y1,y6],[y7,y3,y2,y0,y22,y1,y6],[y7,y2b,y2,y0,y1,y6],[y7,y0j,y3,y0,y1,y6],[yj,y7,y3,y2,y0,yo],[y0K,y7,y3,y2,y0,y6],[y7,y8J,y3,y2,y0,y1,y6],[yj,y7,yD,y3,y2,y0,y1],[yj,y7,yD,y3,y2,y0],[yj,y7,y3,y2,y0,yQ],[y7,y3,y2,y0,y47,y6],[y7,y3,yl,y0,y1,y6],[y7,y3,y2,y0,y19,y1,y6],[yj,y7,y0f,y3,y2,y0,y6],[yj,y0f,y3,y2,y0,y6],[yj,y7,y3,y25,y2,y0,y6],[yj,y7,y2w,y3,y2,y0,y6],[yj,y7,y3,yl,y0,y6],[y7,y3,y2,yl,y0,y6],[y7,y3,yl,y0,y6],[yj,y7,y3,y1I,y0,y6],[yj,y7,y3,y2,y0,y19,y6],[yj,y7,y3,y2,y26,y0,y6],[y3,y2,y1a,y4,y1,y6,yh],[y3,y2,y1a,y4,y1,y5,ye],[y0Z,y3,y2,y4,y1,y6,yh],[y0Z,y3,y2,y4,y1,y5,ye],[yu,y0R,y3,y2,y0,y1,y6],[y8K,y3,y2,y0,y4,y1,y6],[yu,y3,y2,y1u,y0,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9:LN true stop_T 6 stop_d_6_9:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 368 57 [0x2b6221e12211221e1f92f93021b6f4cf92b8f94f91f93fd1b8fd0500025f4d452e1040545544550505e0445450e022520400b6040e1524fd0550e01e040f9501,0x50114b01e3221122b01e055631e3226e11155b15f7030e1d10050e0404f70fc60fd1be3b61004b1f34f4b4415515e0041e3221e14400f400e3330e254f1b4f96,0xf974e1f1ff5f4e1554f710050f29fb1f0b0f7205f0b5055f985e2450fc8055040e45050f6e0e350440e34404f7204054fc9f9905b85f7355f9a55f9b5e0fc845,0xf35f73f365fc9f9a5f355f365e0f745f9c00450e3f0a00f0a00f0a0f0a0505050f9650fc30fc50e2f940f4d0405f4e00f75f3ffb0fb2f615445f9d0fca050505,0x4f9745f985f9955d15545f9bf74540f9c4551f4f5121fcb5110f4ffcb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10:List (List Nat):=[[y66,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y8L,y4,y1,y6],[yu,yD,y3,y2,y0,y1,y6],[y3,y2,y0,y3s,y4,y1,y5],[y3,y2,y3t,y4,y1,y6,yh],[y4h,y3,y2,y4,y1,y6,yh],[y8M,y3,y2,y0,y4,y1,yh],[yu,y3,y4i,y2,y0,y1,y6],[y3,y2,y4d,y0,y1,y6],[yu,y3,y2,y0,y67,y1,y6],[yu,y3,y2,y68,y0,y1,y6],[yj,yu,y3,y2,y0,y6],[y3,yl,y0,y4,y6,yh],[y3,y25,yl,y0,y4,y1,y5],[y3,yl,y0,y19,y4,y1,y5],[y3,yl,y26,y0,y4,y1,y5],[y36,y3,yl,y0,y4,y1,y5],[y3,y1X,yl,y0,y4,y1,y5],[y1Y,y3,yl,y0,y4,y1,y5],[y3,y2,y0,y3r,y4,y1,ye],[yj,y3,y2,y0,y3r,y4,y1],[y69,y3,y2,y0,y4,y1,y6],[y69,y3,y2,y0,y4,y1,ye],[yu,y0u,y3,y2,y0,y1,ye],[y3,y3Y,y0,y4,y1,y6],[y3,y2,y1a,y4,y1,y6,ye],[y0Z,y3,y2,y4,y1,y6,ye],[y24,yD,y3,y2,y0,y4,y1],[y2G,y3,y2,y0,y4,y1,ye],[yj,y2G,y3,y2,y0,y4,y1],[yj,y3,y2,y0,y39,y4,y1],[yD,y3,y2,y0,y4,y1,y3e],[y0K,yw,y3,y2,y0,y4,y1],[yw,y3,y2,y0,y4,y1,y1n],[y18,y3,y2,y0,y4,ye],[yD,y3,y2,y0,y4,y1,ye],[y66,y3,y2,y0,y4,y1,y6],[y4j,y4k,y0,y4,y1,y6],[y0j,y4j,y0,y4,y1,y6],[y0j,y2b,y0,y4,y1,y6],[y0v,y3,y4k,y0,y1,y6],[y0v,y0j,y3,y0,y1,y6],[y8N,y0j,y3,y0,y1,y6],[y0j,y3,y0,y4,y1,ye],[yj,y0j,y3,y0,y4,y1],[y3,y2,yl,y0,y4,y1,yo],[y3,yl,y0,y4,y1,yo],[y8O,yD,y3,y2,y0,y1,y6],[y3,y2,y0,y3s,y4,y1,y6],[yD,y3,y2,y0,y3s,y4,y1],[y3,y2,y0,y3s,y4,y1,ye],[yu,yD,y3,y2,y0,y1,ye],[yD,y3,yl,y0,y4,y1],[y8P,y3,y0,y4,y1,y6],[y3,y2,y3Z,y4,y1,y6,ye],[y35,y3,y2,y4,y1,y6,ye],[yu,y3g,y3,y2,y0,y1,y6],[yu,y3,y2,y4l,y0,y1,y6],[yu,y29,y3,y2,y0,y1,y6],[y3,y4i,y2,y0,y1,y6,ye],[y3,yl,y0,y4,y6,ye],[y3,y25,yl,y0,y4,y1,y6],[y2w,y3,yl,y0,y4,y1,y6],[yj,y3,y2,y0,y5z,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10:LN true stop_T 6 stop_d_6_10:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 300 106 [0x5188118811b40010e0b40050e010b6f9e5e1f9f5e145f83554550045e34f9f550e0440fd02a04045fc2fd1d9f17f8f4240bafd03b8810e0450e1f950550f4f5f,0x84fcb55b1f7033d701f4bf32fbe50e4b40b4fd0300b40e0f580e04083e399494943443344993e14433449f403e14433441166441133464643003300303353440,0xf400e130e050e3f850e1405505030050e0fb60e2fd189fd052fd048f96f5df60f43fd05244fd1dafccfcdfd052445544fd0524f97fd052425e045e1fd15e5e5,0xf72f980e130e1300fcefd059fb9fcffd05a101fcefcf44b61b80fd053f63554550045e14f9f00fd03c00f35fd1df0f36fd1df91d30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11:List (List Nat):=[[y3,yl,y0,y19,y4,y1,y6],[y3,yl,y26,y0,y4,y1,y6],[y3,yl,y0,y2a,y1,y6],[y3U,y3,yl,y0,y4,y1,y6],[y36,y3,yl,y0,y4,y1,y6],[y3,y1X,yl,y0,y4,y1,y6],[y1Y,y3,yl,y0,y4,y1,y6],[y3,yl,y0,y5y,y1,y6],[y3,y1I,y0,y2a,y1,y6],[y3,y2,y3t,y4,y1,y5,ye],[y4h,y3,y2,y4,y1,y5,ye],[y8Q,y3,y2,y4,y1,y5],[y8R,y3,y2,y0,y4,y1,y5],[yu,y4m,y2,y0,y4,y1,y5],[y8S,y3,y2,y0,y4,y1,y5],[y6a,yu,y3,y2,y0,y4,y1],[yu,y5x,y2,y0,y4,y1,y5],[y6b,yu,y3,y2,y0,y4,y1],[yu,y3,y2,y0,y4,y1,y6c]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11:LN true stop_T 6 stop_d_6_11:=lSF (nl:=192) (nx:=stop_x_5) (dH stop_P 82 16 [0x54f7440f9cfd03c5540e1450550d10e0505fd1e00fd16bf4efa00f87f75fd02a04045fd1daf9dfd1e2fd1e3f500fccfca0fd1e50e150fcd500505011545e1451,0x15e04140401f9e00]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=(((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11))))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa (LNa stop_l_6_0 (LNa stop_l_6_1 stop_l_6_2)) (LNa stop_l_6_3 (LNa stop_l_6_4 stop_l_6_5))) (LNa (LNa stop_l_6_6 (LNa stop_l_6_7 stop_l_6_8)) (LNa stop_l_6_9 (LNa stop_l_6_10 stop_l_6_11))))
def stop_x_6:=t16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:723=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[y8,y2H,yb,y0,y4,y1,y5],[y8,y0b,yb,y0,y4,y1,y5],[y8,y3,y0,y4,y1,y1z,y5],[y8,y3,y0C,y0,y4,y1,y5],[y8,y3,y06,yb,y4,y1,y5],[yH,y8,y3,yb,y4,y1,y5],[y8,y3,y0,y4,yy,y1,y5],[yJ,y8,y3,y0,y4,y1,y5],[y0N,y8,y3,y0,y4,y1,y5],[y8,y3,y0,y4,y1,y5,y6d],[y2x,y8,y3,y0,y4,y1,y5],[y8,y3,yb,y0,y4,yf,y5],[y7,y8,y3,yb,y0,y4,y5],[y8,y3,yb,y0,y4,y1,y6],[y01,y8,y3,yb,y0,y4,y1],[y8,y3,yb,y0,y4,y5,yh],[yH,y3,y2,y4,y1,yf,y5],[y7,yH,y3,y2,y4,y1,y5],[yH,y3,y2,y4,y1,y5,y6],[yH,y3,y2,y4,y1,y6],[y01,yH,y3,y2,y4,y1],[yH,y3,y2,y4,y1,y5,yh],[y0X,y3,y2,y4,y1,y5],[y3,y2,y0,yy,y1,y6],[y1S,y3,y2,y0,y4,y1,y5],[yJ,y3,y2,y0,y4,y1,y5,yh],[y3,y2,y0,y4,y40,y1,y5],[y3,y2,y1l,y0,y4,y1,y5,y6],[y3,y2,y1l,y0,y4,y1,y6],[y01,y3,y2,y1l,y0,y4,y1],[y6e,y3,y2,y4,y1,y5],[y3,y2,y0,y4,y5A,y1,y5],[y3,y2,y0,y4,y1,y5,y8T],[y0N,y3,y2,y0,y4,y1,y6],[y0N,y01,y3,y2,y0,y4,y1],[y8U,y3,y2,y4,y1,y5],[y8V,y3,y2,y0,y4,y1,y5],[y2x,y3,y2,y0,y4,y1,y6],[y2x,y3,y2,y0,y4,y1,yh],[y09,y3,yb,y0,y4,y1,y5],[y3,y2,yb,y0,y4,y1,y5,ye],[y7,y3,y2,yb,y0,y1,y6],[yw,y3,yb,y0,y4,y1,y5],[y3,y2,yb,y0,y4,y1,y6,yh],[yw,y3,yb,y0,y4,y1,y6],[y3,y2,y41,y0,y4,y1,y6],[y8W,y3,y2,y0,y4,y1,y6],[y3,y2,yb,y0,y4,y1,y6,ye],[y0I,y3,yb,y0,y4,y1,y5],[y3,y2,y0,yA,y1,y6],[y3,y2,y0,y4,y0W,y1,y5],[y1C,y3,y2,y0,y4,y1,y5],[y02,y3,yv,y0,y4,y1,y5],[y7,y02,y3,y2,y0,y1,y6],[y02,y3,y2,y0,y4,y1,y6,ye],[y3,y2,y0,y4,y0M,yf,y5],[y7,y3,y2,y0,y4,y1,y0M,y5],[y7,y3,y2,y0,y4,y0M,y5],[y3a,y3,y2,y0,y4,y1,y0M,y5],[y3,y2,y0,y4,y1,y0M,y6],[y3,y2,y0,y4,y0M,y5B,y5],[y3a,y3,y2,y0,y4,y0M,y5],[y3,y2,y0,y4,y0M,y6],[y0m,y3,y2,y4,y1,yk,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1744 128 [0x100b70e2b710e3b70e250010e170b7b70e390e250e231040b70bd0e7500501030e030b70e450301b70e5590e250e11b70e4b900b7110b70b70b70b750e370e1,0x5050e250031b7b70bd0b70e010e130010e550e150e4de00b7110b70b70bd00b70e35f100e4550e11b70e550e1611090e250e010140e340010e240e43104045b7,0xbd0e550e250551145e34001155114b75e145f09550e5106106fd05d0e6590e250e490e050e4106106fd05e0e2505f050e210e1de30e3510611006fd05f0e1f1,0xe4590e2f050550055050e110e1330e010b710b7fd0600e5b70e05e10058b75b7b75b75b7fd0615e5f095e04b75b7b75e1001602300110ef20f1d0202030101,0xe6802160e48f1e0012212e51ea010101018010122120f12020f1d05001e26100101210102303232100101e00101101e10010010e11010010e0f1e1120f23052,0xe11e200112102201e22100101100220100101100110ea2e812155001010f1220f1d080202e0001e221001011002202e11001011001101e10e51010e311011020,0x21001121e401101e2010011010e0f1011010f2411001102202e10c40e011b201010f11051010e1de0e02020e4202010e620248040510be1010110e6900320e3f,0x2af410e4402f2a10402040520110911010e73020e0f410e010e04050e020220202001102110e52020e31e2001011002202e11001011001101e10e51010e31101,0x1020210010e59020030e24f2b0e3204020010e52e00020e9201010e1de0e02030e1f2b0e010050401010e410e1220201010e130e02020e4202010e21e2001011,0x2202e11001011001101e10e51010e31101102021010e130e02020e4202010e22200201e20012e1021211010240e11e85100514124522002e040220e0121e04,0x554f09400448220e010e1330e0106106fd0630e4500510fd064f1db24904010e310010e1210e010610e010e1f051006fd06500b0f1e0e2f5b040050e010e1330,0xe2106106fd0660e65f4050e15010fd067f1222fd06849040080e210e1c630e3110611006fd0660e1f240e45950e05001e191e301011002332051b211010450e0,0x1f5b12f4251e250c601123322120540e01e4510051412455010fd069f23f11b8f424904080e130e1330e0b70b7b70b7fd06a0e65b75001001161e101e0010110,0x1e2010e010010e110100110036053630f250e010b210110f3e05be10110e3320e55f250e25025001010e0de0e0103020e45020e350010e1110e310010610e05f,0x260e21001010e0f260e23010e01010e21010010610e05f3eb80e010180443423242660064462323040464462014240244266b0b64e00432236e1233244662442,0xb6b00e040464f274662260b0b64e222342324d334c413046e04461010232313106464464f270414064f062e14e15445443432324266466446232364e06446442,0x44232236e1233244662442b6b06e046464f1f463232e23223223c4232d3323223326e4446644623232323232366446f1f2e04e1030e0210230330e130e520302]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y0m,y3,y2,y4,yk,y5],[y0m,y3,y2,y0,y4,yf,y5],[y7,y0m,y3,y2,y0,y4,y5],[y0m,y3,y2,y0,y4,y1,y6],[y0m,y3,y2,y0,y4,y8X,y5],[y2q,y0m,y3,y2,y0,y4,y5],[y0m,y3,y2,y0,y4,y6],[yp,y2,yd,yg,y1,y5],[yp,y2,y4,yd,y1,yk,y5],[yp,y2,y0,yd,y1,y6],[yp,y2,y0,y4,yx,y1,y5],[yp,y2,y0g,y4,y1,y5],[yT,yp,y2,y4,y1,yk,y5],[yP,yp,y2,y4,y1,y5],[yp,y3,y2,y4,y1,yk,yf,y5],[y7,yp,y3,y2,y4,y1,yk,y5],[yC,yp,y3,y2,y4,y1,y5],[yp,y3,y2,y4,y1,yk,y6],[y8Y,y3,y2,y0,y4,y1,y5],[yp,y3,y2,y4,y1,yf,y1d,y5],[y7,yp,y3,y2,y0,y1,yf,y5],[y7,y17,y3,y2,y0,y4,y1,y5],[y17,y3,y2,y0,y4,y1,y5],[y7,yp,y3,y2,yS,y4,y1,y5],[y7,yp,y3,y2,y0,y1,y6],[y0r,y3,y2,y0,y4,y1,y6],[y0r,y3,y2,y0,y4,y1],[yp,y3,y2,y4,y1,y6,yo],[yp,y3,y2,y0,y4,yQ,y1,y6],[yp,y3,y2,y0,y4,y1,y6,ye],[yj,yp,y3,y2,y0,y4,y1,y6],[y13,y8,y3,y0,y4,y1,y5],[y8,y3,y0,yt,y4,y1,y9,y5],[y3H,y3,y0,y4,y1,y5],[y8Z,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y90,y1,y5],[y3,y2,y0,y6f,y4,y1,y6],[yP,y2,y0,y4,y1,y5],[y91,y3,y0,y4,y1,y5],[y3,y2,y0,y4,y5C,y1,y5],[y1y,y7,y3,y2,y0,y4,y1,y5],[y1y,y3,y2,y0,y4,y1,y6],[y2y,y7,y3,y2,y0,y4,y1,y5],[y2y,y3,y2,y0,y4,y1,y6],[y2y,y3,y2,y0,y4,y1,yh],[y7,y3,y2,y0,yt,y1,yf,y5],[y3,y2,y0,yt,y4,y1,y5,ye],[y0H,y3,y2,y0,yt,y4,y1,y5],[y7,y3,y2,y0,y5D,y4,y1,y5],[y7,y3,y2,y0,yt,y1,y5,y6],[y7,y3,y2,y0,yt,y1,y6],[y3,y2,y0,yt,y4,y1,y6,yh],[yj,y3,y2,y0,yt,y4,y1,y5],[y3,y2,y0,y42,y4,y1,y6],[y92,y3,y2,y0,y4,y1,y6],[y3,y2,y0,yt,y4,yQ,y1,y6],[y3,y2,y0,yt,y4,y1,y6,ye],[yj,y3,y2,y0,yt,y4,y1,y6],[yu,y3,y2,y0,yt,y4,y1,y5],[y8,y3,y3C,y0,y4,y1,y5],[y3,y2,y0,y1Z,y1,y6],[y3,y2,y0,y4,y3S,y1,y5],[y93,y3,y2,y0,y4,y1,y5],[y3,y2,y6g,y4,y1,yk,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1595 121 [0x2030e52e00302300202303323232e10e13303032030030303f2902323320e8230e5320e3bc020e010e12030e3330020e08020e68f590e01030e3300110010e0,0xf060e1405200230e530f2920e160e1f59020f5a0f5d0e8230e5320e3bc020e02030e33300220e08020e68fd1400e02030e23f290260600fd14000fb00fd14230,0x2e202230232322030e060066060032023232e012e012e11e02e91121161313161612122121212121213e12ef1032e06e013113323662f5e22f5f2311212e312,0xe0121e02edfb1fb21121121121161616161621e12e0f5e2e2f602e1fd14812122a1212f81f82f07f6122112e511bee022fd14c22f5f2e033bee02fd14822112e,0x112e0121e12e012ea12121e271712121232212e51b01b012b012e572b022323b92e132e432277131133b0b02e21121ef2021e221e02e91ef402e10e013216f2c,0x32326011f2d3e01b01e133223e963633b03366f2c663f2e3e50330f293e16326f5e32322b0311313b06e1131136f2d3363f2e2e13fd15001030e3300110010e3,0x20e24020ef003b011f2c62fb3010f214040482b6b0fb36b64060fb4b6331b003100113010fd15346601062e060244266b6b06e2fb36e0b6f8366003b02fd06d0,0x1f840fb46f8306f066b61b01266f84611226b0160fd065061ca11064f27460f59664f0646f85fb6661661b6b0b6b01166f2d6fd1596f62f43311310011533511,0x50152e0004502e05fb15232325e5235fb72535f852e05f86fd029532235e123fb732656562e15fd15e5fd15f3232e23226fb2362232322332556556fd0055fd0,0x55236263232356656fb63e85fb7336326f60323b0322b0311316e1131136fd1592e2fd160fd1613fd162220fd06ffd070004204045f81313212f62c5fd069b4,0xfd072b84f5a4f86242fd163f82bc31fd16032b6c52fd1645213fb8132215dafd07354f5d45f61d7fd161f430010010010e3101030e26190e2501fd0740010101,0x10e6101121e1011001101e1011002202e10e21101102021e0010012e000110112e11e1221e122be10110e5320e9402be101101010e532030e54050e021ef812,0xe51e72e1010101010e6101e2011001101e1011002202e10e21101102021e10110102303144114fd1661101102442141e0010012330041fd1661101e054451e53,0x3141202404241e20012e10212110024001eb2214124422002e0402200112122114b4224fb922123b24b9141010b91fd16822ba141e2010fd1681122161e20101,0x1b010140f63141fd16afd16bb94b91411f87c71f881511b92154b01e7010112323e0011004501e0f6312fd16e51e2001233221204401e733141244014012fd16,0xafd07623fd16e4b9141f87fd076fd16f1511b92154fd16b811b91bafb9f87030e13030e21b7b7010e65b70e2501e122121221121121212121121212212f511f5,0x11f511f511f51112e8f892e2b22e1f64fd172fd02bf4422012020e3210e52f890e2202202102140fba0411022103302e54b042e002023230e13b90e22]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[ym,y8,y3,y0,y4,yc,y1,y5],[ym,y3,y2,y0,yc,y1,yf,y5],[ym,y3,y2,y0,yc,y1,y6],[ym,y3,y2,y0,y4,y1,y0D,y5],[yE,ym,y3,y2,y0,y4,y1,y5],[ym,y8,y3,y0,y4,y1,y9,y5],[ym,y3,y2,y0,y4,y9,yf,y5],[y7,ym,y3,y2,y0,y4,y9,y5],[yM,ym,y3,y2,y0,y4,y1,y5],[ym,y3,y2,y0,y4,y1,y9,y6],[ym,y3,y2,y0,y4,y00,y1,y5],[ym,y8,y3,y2,y0,y4,yf,y5],[y7,ym,y8,y3,y2,y0,y4,y5],[ym,y8,y3,y2,y0,y4,y1,y6],[ym,y3,y2,y4,y1,yk,yf,y5],[y7,ym,y3,y2,y4,y1,yk,y5],[yC,ym,y3,y2,y4,y1,y5],[ym,y3,y2,y4,y1,yk,y6],[ym,y09,y3,y2,y0,y4,y1,y5],[ym,y3,y2,y4,y1,yf,y1d,y5],[y7,ym,y3,y2,y0,y1,yf,y5],[ym,y3,y2,yv,y0,y4,y1,y5],[y7,ym,y3,y2,yS,y4,y1,y5],[y7,ym,y3,y2,y0,y1,y6],[ym,y3,y2,y0,y4,y1,y6,yR],[ym,yw,y3,y2,y0,y4,y1,y6],[ym,y3,y2,y4,y1,y6,yo],[ym,y3,y2,y0,y4,yQ,y1,y6],[ym,y3,y2,y0,y4,y1,y6,ye],[yj,ym,y3,y2,y0,y4,y1,y6],[y7,y3,y2,y0,y4,y1,y07,y5],[y3,y2,y0,y4,y1,y07,y6],[y3,y16,y2,y0,y4,y1,y6],[y7,y3,y2,y0,y4,y1,y5,y2z],[y3,y2,y0,y4,y1,y2z,y6],[y3,y2,y0,y4,y1,y2z,yh],[ya,y2,y0,yd,y1,y6],[ya,y2,y0,y4,yx,y1,y5],[ya,y2,y0,y4,y1b,y1,y5],[ya,y0c,y2,y0,y4,y1,yf,y5],[y7,ya,y0c,y2,y0,y4,y1,y5],[ya,y0c,y2,y0,y4,y1,y6],[ya,y4n,y2,y0,y4,y1,yf,y5],[y7,ya,y3,y2,y0,y1,yf,y5],[ya,y3,y2,y0,y4,y1,y5,ye],[y0H,ya,y3,y2,y0,y4,y1,y5],[y7,y3Q,y3,y2,y0,y4,y1,y5],[y23,y7,ya,y2,y0,y4,y1,y5],[y7,ya,y3,y2,y0,y1,y5,y6],[y7,ya,y3,y2,y0,y1,y6],[ya,y3,y2,y0,y4,y1,y6,yh],[yj,ya,y3,y2,y0,y4,y1,y5],[y3,y3b,y2,y0,y4,y1,y6],[ya,y0u,y2,y0,y4,y1,y6],[ya,y3,y2,y0,y4,yQ,y1,y6],[ya,y3,y2,y0,y4,y1,y6,ye],[yj,ya,y3,y2,y0,y4,y1,y6],[yu,ya,y3,y2,y0,y4,y1,y5],[y5F,y3,y2,y0,y4,y1,y5],[y94,y3,y2,y0,y4,y1,y5],[y0k,y3,y0,y4,y1,y9,y5],[y0k,y3,y2,y0,y1,y6],[y8,y3,y0,y4,yd,y1,y9,y5],[y3,y2,y0,yd,y1,y9,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 974 123 [0x11717f2ff65f2f91611001e120201e00b0905b09561e7f651f661196961f4512300223020332f450b717b7919f8a302023f30f5103002923f8a1f3002303201,0x1f2f919011fbb023001f510321f451f659fbb0e01b0f6732601f461e333223e177f67b0b03f313e1220220011312e131139e113113b0f4633b03f312e13f8b02,0x30013210e01f67621103002123fbc0020fbd0b022022b611fbcf45fbdb01122661001e00440b644b0611611f8afbbf46b0f68b0fd183f8cf5103002923b10230,0x1f51032121f66933223225311312e131139e113113b0f682e2f20f323fbe22f64002303212fd183fd078fd172b8bc43232f2032b6fd0783223fd18813221f44,0x554f32f8c1e0041e131e0031e90103fd05f2e03201401e0013f061211534301101010e33020e44050e220e02420302141e221e231e3010112e31401101221203,0x2441e302e331124b4004b42e1324fa10202e0121101e321ecfd18c1ef602e51fbf1e2f181e1f8dfd18ffd02dfd190121e1221e22fbf1e12e1131e53133131f6,0x913f471e1221131e0f69f1a131331e03e01f471e13f481e0f1a1231e04b21313fd02e31230301131311f491f69131f6a122141baba10f4901f6a1e5221e00011,0x60410141f6b1e26f1a1f4a1e0fd199f6c33131323311f6dfd07a1133113fc012145fd0091e3fd18c1e20012332011004301e3221f6b12fc1513131131e03e01f,0x18113f8e1e2f4a12fd19ff4b0310f8d3112fd199fd07b4fc11313fd18ffd19f3123f6dfd07b133113fc212145fd190f4bf6c1331311fa1babaf6d00110010e03,0x20e450201be110e310e05f8f0050010100de03020e45020e150e616101707020e35fd1a30e1500501101101101010f8f0e010f0c101e00101e061e101101e30,0x10200fd1a301010fd1a4110092029250fc3050f6e1f370161001e1511001fd1a31e0f371f371f90992323001fd1a9fc41e251e0fa2fd03afc5f33fc6f34]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y3,y2,y0,y4,y2r,y1,y9,y5],[y3,y2,y0,y4,y2r,y1,y5],[y8,y0b,y2,y0,y4,yd,y1,y5],[y8,y3,y3c,y2,y0,y4,y1,y5],[y3,y3c,y2,y0,y4,y1,y5],[y8,y3,y2,y0,yd,y1,y6],[y03,y8,y3,y2,y0,y4,y1,y5],[yK,y3,y0,y4,yd,y1,y5],[y3,y2,y0,yd,y1,yk,y6],[y3,y2,y0,y4,yx,y1,yk,y5],[y3,y2,y0,y4,y5G,y1,y5],[y3,y2,y95,y0,y4,y1,y5],[yB,y3,y2,y0,yd,y1,y6],[y03,yB,y3,y2,y0,y4,y1,y5],[y3,y2,y0,yx,y1,y5,y6],[y3,y2,y0,yd,y1,y6,yh],[y3,y2,y0,yd,yQ,y1,y5,y6],[y3,y2,y0,yd,y1,y5,y6,ye],[yj,y3,y2,y0,yd,y1,y5,y6],[y0R,y2,y0,yd,y1,y6],[y3,y2,y0,yd,y1,y6,yR],[yw,y3,y2,y0,yd,y1,y6],[y3,y2,y0,yd,y1,y6,yo],[yD,y3,y2,y0,yd,y1,y6],[y3,y2,y0,yx,yd,y1,y6],[y3,y2,y0,yx,y1,y6],[y03,y3,y2,y0,yd,y1,y6],[y3,y2,y0,yd,yQ,y1,y6],[y3,y2,y0,yd,y1,y6,ye],[yj,y3,y2,y0,yd,y1,y6],[y03,y3,y2,y0,y4,yx,y1,y5],[y3,y2,y0,y4,y5I,y1,y5],[y3,y2,y0,y4,yx,y33,y1,y5],[y3,y2,y0,y4,yx,y5,yh],[y03,y3,y0o,y0,y4,yd,y1,y5],[y3,y0o,y0,y4,yd,y1,y5],[y03,y3,y2,y0o,y0,y4,y1,y5],[y03,y3,y0o,y0,y4,y1,y5],[y3,y2,y0o,y0,y4,y1,y5],[y3,y0o,y0,y4,y1,y5],[y03,y3,y96,y0,y4,y1,y5],[y03,y3,y2,y0,y5J,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y97],[y98,y3,y2,y0,y4,y1,y5],[y03,y3,y2,y0,y4,y5,yh],[y4g,y3,y2,y0,y4,y1,y5],[y6h,y3,y2,y0,y4,y1,yh],[y3,y2,y0,y4,y5H,y1,y5],[y8,y3,y2W,y0,y4,y1,y5],[y0U,y8,y3,y0,y4,y1,y9,y5],[y8,y3,y4o,y0,y4,y1,y5],[y3,y2,y0,y4,y5K,y1,y5],[y3,y2,y4o,y0,y4,y1,y6],[y3,y2,y0,y2B,y4,y1,yf,y5],[y7,y3,y2,y0,y2B,y4,y1,y5],[y3,y2,y0,y2B,y4,y1,y6],[y3,y2,y0,y1b,yc,y1,y5],[y5L,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y1b,y1,y5],[y3,y2,y0,y1b,y1,y6],[y0c,y2,y0,y4,y1,yZ,y6],[y0c,y3,y2,y0,yc,y1,y6],[y7,y0c,y3,y2,y0,y1,y6],[y43,y3,y2,y0,y4,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1705 44 [0x10fd1a91be1e000101023230101e1bbfc41101102442bbbb10e0fc71f6e01e0001e0f6f0de01123320110011024421b711f6e1bb1e2bbbb1e2fc71af37123320,0x1f8f101e2f4cf03f07f91116100511b701f10101f3711f921990051f93fd0301010b7093e0030e03e5f0d3fd1b63304403e122f5e2e43a121213229e01313193,0xfd1b62e2323f94223fd1b81212132e0fd1b93f4d3f5ffb5110e0f942e0322331202e010102212100303b02fd1b82202202e21002210101221033001102e332b0,0x2e01e032a1931322112e03f033fd1bb22002232009923220032206221e121215510102e11102802e055082f9502fd0362f708002e2a2e012128bbbb1bb1bb2e4,0x8f952e0b2b22e08fd1be12121f03fd1bf221f031f0751552112f03f07f0331f70b2b231f03b5f9611fb5211255fd1bffd0811e82f971e9c61ef202e71e75fd1c,0x2fd03b56100511fd082c61e3001fd1a41f921e0fa31fa399232300511fd082c61e2f72fd1c5f03f33f07f981e3fa31233201f0c101e0f4cfc8f34fc91e161005,0x11f4001f2410f9011fa311990051f99f7322f602e132e23c61212129e01313193f9a2e2323f9b232e13c612121f35f36f0333f742e11e032a19313221123f9c3,0xf4e2e332e25992322f75232e0f9dfca21e20011fd0831e30102e2112f4f1e0fd083c63c61e0f4f101fd0831f5c1f9efd03610012fd148121fbf011d301011d30,0x1f5c1f5c11010e0f9f00f8f0e110100fd1d9200f94202f9b2f750110fd083fd0830fd1dac60fccfcd0fd036fce1e2fcf1fd1df1e12e1f4f1c411c6c63f0321e2,0xc61e0f4f1e0c61fd1e0fd084f81f8d00313155001fa01f4c2323fd0830fd0831c61010055f07f07fd1e3c6f03e0f07fd1e3f82fd18fb8b8bcf52bcfd1c23f52c,0x6131f501f11fc3fa2f93f72f991f331fd1e5f35f9d2323f9efccfcdfd1e0d3f52b2b2bcb2c6f52c6131fd1e61f03e0f07fd1e7c6fd1e7f07f0731131fd1e8fd1,0xe9fd1eaf34fd1eb112332c6c61e0fd1ecfd083c4fd1e7f03fd1e3f03f61fd19055d75d75e0fd1c5f73f36fcafcefd038c65c6d75fd1e3fd1e7fd081fd08101e0,0xf4f1be110010e120030e45f9f0e3205050fd14cfb5110e0fd1d92e211550022fd03d2f9522fd03d80202e00010fcf11fd1ee1b711010e0f6f010b71b711b71e2,0xb7fd1df1101405141b7b7101141001e04fd1ef4b70de40115445114de4de4410011001001010e610102030e62050e250f17001f171f171011001405141b70fd1,0xf00e650500deb700440544500de00de05de05de04fd1f10fd08651e141de49461e34e11e544fd1ef9232e110110102e3420303420101242102140fd1f204112e,0x1033022424245fd1f154242e01121221142e0424fd054241e00140fd1f301e02e10110112e001e1221e12e1002e03022001121e04b44fd0872e212010102e103,0x3fd0882fd1be22022012010e010e1330e330161b70e5590e2500110e030e1130e1177b70e5590e250be110010e19020030e05fd1f40e320501010019110e110,0xe1102030e1fd1f40e010e15050e1340e0320b00206b6fd1f53e3c413132e11010990e23b0003205343b0fd1f522be110e690010010e180e1101010e03020e650,0x201be110e319005fd1f60e230030e210080b6f690e34010013a131f47011301013031311010e0fd1f400fd1f60e1101003b0003b00b03b030c40e010b2a0320f,0xd1f70fd1f80e21d300be10e010201010e29060e0fd1f40e010e0b405910110e410e010e1c4001001c40e43040e2fd1f5060e040fd1f9b6f1a10e3fd1fa311310,0x12332501532200450e0af48a5335500335fd1f93300]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y0c,y3,y2,y0,y4,y1,y6,ye],[yj,y0c,y3,y2,y0,y4,y1,y6],[y3E,y3,y0,y4,y1,y9,y5],[yK,y3,y0,y4,y1,yZ,y5],[y12,y3,y2,y0,y1,yf,y5],[y7,y3,y2,y0,y1,yZ,y6],[y3h,y7,y3,y2,y0,y4,y1,y5],[y6i,y3,y2,y0,y4,y1,y5],[y12,y3,y2,y0,y1,y5,y6],[y12,y3,y2,y0,y1,y6],[y12,y3,y2,y0,y4,y1,y5,yh],[y3h,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y6j,y5],[y3,y2,y0,y4,y1,y6j,y6],[y6i,y3,y2,y0,y4,y1,y6],[yu,y3,y2,y0,y4,y1,yZ,y5],[y3,y0C,y0,y4,yc,y1,y5],[y3,y0C,y0,y4,y1,y9,y5],[y3,y2,y0,y4,y27,y1,y5],[y3,y2,y0C,y0,y4,y1,y6],[y3,y0C,y0,y4,y27,y1,y5],[y3,y0C,y0,y4,y1,y1z,y5],[y3,y0C,y0,y4,y1,yf,y5],[y7,y3,y0C,y0,y4,y1,y5],[y3,y0C,y0,y4,y1,y6],[y3,y2,y0,y2C,y4,y1,yf,y5],[y7,y3,y2,y0,y2C,y4,y1,y5],[y3,y2,y0,y2C,y4,y1,y6],[y3,y2,y0,y4,y0G,y27,y1,y5],[y3i,y3,y2,y0,y4,y0G,y1,y5],[y3i,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y0G,y1,y9,y5],[y8,y3,y2,y0,y4,y0G,y1,y5],[y3,y2,y0,y0G,y1,yf,y5],[y3,y2,y0,y0G,y1,y6],[yW,y8,y3,y0,y4,yc,y1,y5],[yW,y3,y2,y0,yc,y1,yf,y5],[yW,y3,y2,y0,yc,y1,y6],[yW,yE,y3,y2,y0,y4,y1,y5],[yW,y7,y3,y2,y0,y4,y9,y5],[yW,yM,y3,y2,y0,y4,y1,y5],[yW,y3,y2,y0,y4,y00,y1,y5],[yW,y8,y3,y2,y0,y4,yf,y5],[yW,y7,y8,y3,y2,y0,y4,y5],[yW,y8,y3,y2,y0,y4,y1,y6],[yW,y09,y3,y2,y0,y4,y1,y5],[yW,y3,y2,yv,y0,y4,y1,y5],[yW,y7,y3,y2,y0,y1,y6],[y3,y2,y0,y4,y1,y99,y6],[yW,yw,y3,y2,y0,y4,y1,y6],[y8,y3,y6k,y0,y4,y1,y5],[yP,y2,y0g,y4,y1,y5],[y3,y2,y0g,y4,y1,y9,y5],[y8,y3,y2,y0g,y4,y1,y5],[y3,y2,y0g,y4,y1,yf,y5],[y7,y3,y2,y0g,y4,y1,y5],[y3,y2,y0g,y4,y1,y5,y6],[y3,y2,y0g,y4,y1,y6],[y01,y3,y2,y0g,y4,y1],[y3,y2,y0g,y4,y1,y5,yh],[y0B,y3,y2,y4,y1,yf,y5],[y7,y0B,y3,y2,y4,y1,y5],[y0B,y3,y2,y4,y1,y5,y6],[y0B,y3,y2,y4,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1341 45 [0xfd1f7b800fd1fbfd03d80fd1fc0130fd1f8500fd1fa0e5100104020e650054904093030e03e34fd089040fd08943e60e01100110101101e1441e3d21d2221010,0xe01e00104b0611b0414e014102404241101140fd1fd01e02e2103301e5421e1411221e121eb2e2442441ef10f061e221efe0242b0242b04e124ba131441e0011,0x12e10212110023001ea412441e201e00102e10101e00303421e101e401e201023231401e00122120403451e101140fd1fe01e0233221204301e641244ba11f,0xb514bafd1ff10010e310e39010010e25fd2000e3101030e010fd08b0e310e140b70030e750305010010e39020030e25fd2010e320501001100110e01010e1fd2,0xe0de0e110102030e1fd2010e010e15050e1330010e590b70030e25fd2020e3305010fd08b0e340b70b9003030e7503050100130e7340e0de0e640301030e2,0x30b70e240310e54fd203003001313101a10de013031319030e0fd20200de0e1505003b90034053430de0e0fd2033e004050110b0320101fd2043e01012e11010,0x993e04b0303b0001105343b0fd20422109fd2051101fd20601010e03020e65020090e15fd207004401001fd2081010101fd209fd20a03030e04fd20933104010,0x13011441e131313113113131313113191fd205fd2011fd206fd207141fd20a141fd20bb03b03b0343b03431e04d2f06c4b243324e11011fd20cfd20d0101fd20,0xc1100190fd20001e06996190fd20101e25b4951101101e0fd20d1fd20e1fd20f12101fd20f014100101401fd2080011001fd209001fd20c011fd210101fd20a0,0x1fd20ffd20dfd21001100101100131fd2111e000140fd203041ca4fd20446114e111fd211fd20f112301104fd21044a50131335510102323e054051502323301,0x145330b43001fd20b012fd20e010e310e21d4110e5170e2501e321efe02e51e72e1710110010e39020030e780208001010e03020e480201710110e5190e280b,0x10110e7320e9fd2120201010e23020e2802b010e48fd2130021eb010101012e618010122120fd214020fd2120fd2150010011b01e101e00101101e2010e0100,0x10e1101001e02003202323010e0fd2131120fd2160fa41e20012e112102201001121e1011001101010e71100220e22e2121880010102e3fd21420fd212080202,0xe000606003200110ef20fa502060201010e680260e58fd21900212e71ea010101018010122120fd21a020fa50fd21b001e20010161010662062626100101e001,0x1101e10010010e11010010e0fd2191120fd21c0fd21d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y01,y0B,y3,y2,y4,y1],[y0B,y3,y2,y4,y1,y5,yh],[y7,y3,y2,y0,y4p,y1,y5],[y3,y2,y0,y4,y4p,y1,y5,yh],[yK,yT,y3,y0,y4,y1,y5],[yT,y3,y2,y0,y4,y1,y5,ye],[y7,yT,y3,y2,y0,y1,y6],[y3,y1o,y2,y0,y4,y1,y5],[yT,y3,y2,y0,y4,y1,y6,yh],[yj,yT,y3,y2,y0,y4,y1,y5],[y3,y1o,y2,y0,y4,y1,y6],[y3,y1o,y2,y0,y4,y1],[yT,y3,y2,y0,y4,y1,y6,ye],[yj,yT,y3,y2,y0,y4,y1,y6],[y9a,y3,y2,y0,y4,y1],[y7,y3,y2,y0,y1,y1v,y6],[y6l,y2,y0,y4,y1,y5],[y5N,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y0q,y6],[y3,y2,y0,y4,y9b,y1,y5],[y4q,y3,y2,y0,y4,y1,y6],[y9c,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y4r,y6],[y5O,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y4r,yh],[y9d,y3,y2,y0,y4,y1,y5],[y3,y2,y0,yi,y4,y1,y5,ye],[y3,yv,y0,yi,y4,y1,y5],[y7,y3,y2,y0,yi,y1,y6],[y3,y2,y0,yi,y4,y1,y6,yh],[y3,y2,y0,y4,y1,y6,y9e],[y9f,y3,y2,y0,y4,y1,y6],[y3,y2,y0,yi,y4,y1,y6,ye],[y3,y2,y0,y4,y1,y9g,y5],[y8,y0e,y3,y0,y4,y1,y5],[y0e,y3,y2,y0,y1,y6],[y8,y0b,y3,y0,y4,yc,y1,y5],[y8,y3,y0,y0h,y4,yc,y1,y5],[y8,y3,y0,y00,yc,y1,y5],[y8,y3,y0,y4,y1,y0D,y5],[y8,y3,y0,yc,yg,y1,y5],[y8,y3,y0,y4,yc,y1,yk,y5],[y8,y3,y0,y4,yc,yk,y5],[yB,y8,y3,y0,y4,yc,y5],[y8,y3,y0,y4,yc,y1,y5,yq],[y8,y3,y0,yc,y1,yf,y5],[y8,y3,y0,yc,yf,y5],[y8,y3,y0,yc,y1,y5,y6],[y8,y3,y0,yc,y1,y6],[y6m,y8,y3,y0,y4,y1,y5],[y8,y3,y0,y4,y1,y5,yR],[y6n,y8,y3,y0,y4,y1,y5],[y8,y3,y0,y4,yc,y5,yh],[y9h,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y9i,y5],[y3,y2,y0,y9j,y4,y1,y5],[yG,y2,y0,y4,yc,y1,y5],[yK,y3,y0,y4,yc,y1,y5],[y3,y2,y0,yc,y1,yk,yf,y5],[y3,y2,y0,yc,y1,yk,y6],[yE,y3,y2,y0,y4,y1,yk,y5],[y1p,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y1c,yc,y1,y5],[y3,y2,y0,y4,y9k,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1534 49 [0x2e11e200112102201e2001011002e002100101100110ea2e812188001010fd21a20fa5080202e00e010e5100b010e44db0e084204030e430033003b30e53fd08,0xf003e1003030e230fd212fa54b2d70010e110110e42010e3b0fd213006fd2190e14db00fd21ffd220b010010e0b000fd2211e121e50012e1021211004501e30e,0x11e00102e11801010fd22202fd214fd21a224fd22230800bc0120fd215fd21b451e1b01e50012332051b211010450e01e00102b0251fd21f120fd223051e2001,0x1b01e101e001011010012b05201c41b211010fd223501010e010010e21100b020010e0fd220fd216fd21cb8d34fd223fd1fc80fd1fb0120fa4fd21d5fd03845f,0xd2211e20012e101e1002201001e2011001e101010e711002e0020e11e301310b61221141e1010611b00104e11401001e2011001101e2010e61010011002202e1,0xe21101102023010e21030e42030e030e13fd224003030c4001010e1fd05f30e210e1fd224030050500130e4300310e930201030e030e4505033030e331001e2,0x11001101e2010e61010011002202e10e21101102022030c6001010e130e6fd226020e41100503010e21030e5110030e03003fd2260e130a0e330e7204600301,0xe22030e42030e030e030e060400160020e120010e250e15fd2270010e0fd2270e63066001060e310e260400500604008003030c6001010e1fd06630e1300fd2,0x260e35001030e030e65033030e330e160408011001e041e001042e10101e22e1fd2291e0001b7114141e0b71b7b71e0b7fd22a11b7b71ef00c41e231ef90fd22,0xa1e2fd22b2e5fd22cfd22dfd03ffd22e1010fd22ffd2306fd2311700701060fd232fd2330e370fd2340e2bf0050e050e210140b70e65005761167661167b7e01,0xb71006616b31b7116776676b1b146fd23510fd236670fa6410fd234646e17b7b77766b7b7006e0976e0b1fd2386616117447b10e0600fd2390e380e5b760b70e,0x18fd23a0e064fd0911fd23bfd23c70410fd23d70e4101fd20c00fd2366070e780580010fd22f0fd23206010e01011050561f2f1100101fd23e051fd042110010,0xfd23f76075fd23b6501001010100fd240fd2410fd24251e10505e3b751fd0431b185fd23c65751e001011085fd24305f58585fd241550e010fd2300fd2330601,0xe010110fd244505fd24561f65110f1001fd22a01fd20d051fd043110010fa6fd23860fd23a5fd2466501001010100fd247fd2480f58500cb0110e310e340e6d,0x1014045b70e55f380e31051e151e05110011461e15e300585b75fd044b15b75fd23d5785e1fd2435e08fd2415505f38501514001ef812e51e72e11e401033002,0x30101e223320110e332030e530200ddbe3dd3bebeb09be9bee1fd23599232399fd24bbebeddfa7bee044fd24d24420e7100300b760b70030e25fd24e0e33050f,0xd24b1fd23610061066069229e1fa719191b8b86e0fa6fd2381610109fd24e6fd24f6060e06f761610109fa8326659b456fd24d110f7601030e03010e45020e16,0xe15fa80e9fd23960030010e180e030010e16010030e52050]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[yB,y3,y2,y0,yc,y1,y6],[y3,y2,y0,yc,y1,yf,y5,yq],[y3,y2,y0,yc,y1,yq,y6],[yE,y3,y2,y0,y4,y1,y5,yq],[y3,y2,y0,y4,y1,yq,yR],[y3,y2,y0,y4,yc,y1,yq,yh],[y1q,y3,y2,y0,y4,yc,y1,y5],[y2D,y3,y2,y0,yc,y1,yf,y5],[y09,y3,y0,yc,y1,yf,y5],[y3,y2,y0,yc,y1,yf,y1d,y5],[y3,y2,y0,y28,y1,yf,y5],[yE,y3,y2,y0,y1,yf,y5],[y3,y2,y0,yc,y1,yf,y5,ye],[y3,y2,y0,yc,y1,y5,ye],[y0H,y3,y2,y0,yc,y1,y5],[yw,y3,y0,yc,y1,y5,y6],[y3,y2,y0,y28,y1,y5,y6],[yE,y3,y2,y0,y1,y5,y6],[y3,y2,y0,yc,y1,y6,yh],[yj,y3,y2,y0,yc,y1,y5],[y0u,y3,y2,y0,yc,y1,y6],[yw,y3,y0,yc,y1,y6],[y3,y2,y0,yc,y1,y6,yo],[yD,y3,y2,y0,yc,y1,y6],[y3,y2,y0,y28,y1,y6],[y3,y2,y0,yc,y1,y0D,y6],[yE,y3,y2,y0,yc,y1,y6],[yE,y3,y2,y0,y1,y6],[y3,y2,y0,yc,yQ,y1,y6],[y3,y2,y0,yc,y1,y6,ye],[yj,y3,y2,y0,yc,y1,y6],[y9l,y3,y2,y0,y4,y1,y0D,y5],[y09,y3,y0,y4,y1,y0D,y5],[y6o,y3,y2,y0,y4,y1,y0D,y5],[yM,y3,y2,y0,y1,y0D,y5],[y3,y2,y0,y4,y1,y5,y44],[y9m,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y9n],[yE,y38,y3,y2,y0,y4,y1,y5],[yE,y3,yv,y0,y4,y1,y5],[yE,y3,y2,y0,y21,y4,y1,y5],[yE,y3,y2,y0,y00,y1,y5],[yw,y3,y0,y4,y1,y5,yR],[y3,y2,y0,y4,y1,yR,yh],[y24,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y9o,y5],[y0I,y3,y0,y4,yc,y1,y5],[y48,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y49,y1,y9,y5],[y10,y2,y0,y4,y1,y1z,y5],[y8,y10,y3,y0,y4,y1,y9,y5],[y10,y3,y2,y0,y4,y9,yf,y5],[y7,y10,y3,y2,y0,y4,y9,y5],[y10,y3,y2,y0,y4,y1,y0D,y5],[yM,y10,y3,y2,y0,y4,y1,y5],[y10,y3,y2,y0,y4,y1,y9,y6],[y6e,y3,y2,y4,y1,y9,y5],[y8,y0P,y3,y0,y4,y1,y9,y5],[y8,y0P,y3,y0,y4,y1,y5],[y8,y3,y2H,y0,y4,y1,y9,y5],[y8,y0b,y3,y0,y4,y1,y9,y5],[y8,y3,y0,y0h,y4,y1,y9,y5],[y8,y3,y0,y4,yg,y1,y9,y5],[y8,y3,y0,y4,y9,yk,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1322 19 [0x1090e260e4b4050290e4fd23a60e060e030fd0931fd23b6b490692299fd094191916e0fd23c10106b45e16f77120102e1090fd253b4fd254166032420302fd0,0x951f776944224411645524244664e221121fd096fd23dfd255b4b4004fd256001fd25701001fd2534201011fd23e10e1bf0e1fd2580e480fd2591fd23f6fd258,0x1006106010e160e2bf0e2880e410e180fd240b4810b48105008b4b8b88558fd241001b418b489988001b411800550e190e380e3fd2420e111580501e05f4051b,0x415b465b45101011080585001e80106e11501101221e050808e00011551102250522552251fd046110105f776508058500228191b8b88558fd243b481810108f,0xd25ab4b16968e0b221810108f785e11b4001551195155158511005fd047558500fd2545850e05055110015956150fd08201e00fd25c501191e251e15151512fd,0x25d5010b40b406010e010fd2440e0fd25e1e061f66110f2401fd22b01fd20e051b4110010fd24f605b4fd25f65fd2600e11101100b4fd26105fd26269229e1fd,0x94191916e0fd2466e0b4fd25f1610109fd2636565e06fd264366216101022b4fd265090fd26666511910015610010fd267505522fd0055e065e2fd260556565,0x3552fd26851001e201e00101101e2010e010010010011010011006606e101ca01e0011f140fd2690fd26a0110010e3bf1060060e3ca10e05050010100c806060,0xe250510010e11010010010e0101001101fd26b0fa9ca0fd26d0601102505b2100161f45101fd20f051fd04611010e210100f76605fd264650f79050fd22c0190,0xe210e1fd24400500960e010e120050e1505fd09900f11fd22dfd25db49191b8b8b455fd247fd248b400b4fd2611b41010b4fd26fb4fd2686969fd269f79b200b,0x21b41010b4f7805fd09905e0005119150fd27005115956150fd09905115b4005fd22e5fd04755da55005fd262fd2655fd26a55005050510e310160e5520e110e,0x45303001010e145202003030e35031131001233205500110e04500554510010e74620030e910100fd271fd26b0fd271001fd2720e350e05fa900fd272002fd27,0x31fd26d0e110e150e41014560e61030e2f380e040e03480e3c50e05041003010e1d10e02030e42010e2480e1401e251e0010500232301e00151e15500520e510,0xe0b7b10b70fd25550e25fd25a0e2501030e03020e4501fd25650e05f7800101fd274fd275100170fd08b00be0b90e31e1fd27611010e0fd2740fd277fd275010,0xfd2761fd27704300210010ed50205010b311fd27811001b7114141b7114b7b71e1b7b7110110b3fd2783fd279fd27a0b340b30140606464774b744b74e0004f,0xd27b4f7a4b144b314e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[yB,y8,y3,y0,y4,y9,y5],[yY,y8,y3,y0,y4,y1,y9,y5],[y8,y3,y0,y4,y9,yf,y5],[y7,y8,y3,y0,y4,y9,y5],[yM,y8,y3,y0,y4,y1,y5],[y8,y3,y0,y4,y1,y9,y6],[y01,y8,y3,y0,y4,y1,y9],[y8,y3,y0,y4,y9,y5,yh],[y8,y3,y0,y4,y1,y5,y0S],[y1J,y8,y3,y0,y4,y1,y5],[yG,y2,y0,y4,y1,y9,y5],[yP,y2,y0,y4,y1,y9,y5],[yK,y3,y0,y4,y1,y9,y5],[y7,y3,y2,y0,y4,y9,yk,y5],[yM,y3,y2,y0,y4,y1,yk,y5],[yC,y3,y2,y0,y4,y1,y9,y5],[yM,y3,y2,y0,y4,y9,yk,y5],[yC,y3,y2,y0,y4,y9,y5],[y3,y2,y0,y4,y9,yk,y6],[y3,y2,y0,y4,y1c,y9,y5],[yB,y3,y2,y0,y4,y9,y6],[y9p,y2,y0,y4,y1,y9,y5],[y6l,y2,y0,y4,y1,y9,y5],[y3,y2,y0,y4,y4b,y1,y9,y5],[yY,y3,y2,y0,y4,y9,yf,y5],[y7,yY,y3,y2,y0,y4,y9,y5],[yY,y3,y2,y0,y4,y1,y0D,y5],[yM,yY,y3,y2,y0,y4,y1,y5],[yY,y3,y2,y0,y4,y1,y9,y6],[y3,y2,y0,y4,y4b,y1,y5],[yY,y3,y2,y0,y4,y1,yf,y5],[y7,yY,y3,y2,y0,y4,y1,y5],[yY,y3,y2,y0,y4,y1,y6],[y0J,y2,y0,y4,y1,y9,y5],[y7,y3,y2,y0,y4,y9,y5,yq],[yM,y3,y2,y0,y4,y1,y5,yq],[y0v,y3,y2,y0,y4,y1,y9,y5],[y3,y2,y0,y4,y9,yq,yh],[y3,y2,y0,y4,y1,yq,y0S],[y09,y3,y0,y4,y1,y9,y5],[y7,y3,y2,y0,y9,yf,y5],[yM,y3,y2,y0,y1,yf,y5],[y09,y3,y0,y4,y9,yf,y5],[yM,y3,y2,y0,y9,yf,y5],[y3,y2,y0,y4,y9,y5,ye],[y0H,y3,y2,y0,y4,y9,y5],[y7,y3,y2,y0,y1,y9,y6],[y7,y0t,y3,y2,y0,y4,y9,y5],[y7,y3,y2,y0,yS,y4,y9,y5],[y7,y3,y2,y0,y9,y5,y6],[y7,y3,y2,y0,y9,y6],[yM,y3,y2,y0,y1,y9,y6],[y5Q,yM,y3,y2,y0,y4,y1,y5],[y5R,yM,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y9q],[y45,y3,y2,y0,y4,y1,y5],[yM,y3,y2,y0,y1,y5,y6],[yM,y3,y2,y0,y1,y6],[yM,y3,y2,y0,y4,y1,y5,yh],[yw,y3,y0,y4,y1,y9,y5],[y3,y2,y0,y4,y9,y6,yh],[y3,y2,y0,y4,y1,y6,y0S],[y1J,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y1H,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1207 84 [0xe040e140e3b7b70e3801b7340e416040e2fd27d0e6550e070e250e3160e15f530e050e01b70e550e1fd27b0e0fd27d0e05fd27f0050e4105f370014060e2f53,0xe1fd27f050050055050050e1101b10b70e45500545b754b7545485e7faa55140e32014045b70e450e05051e045e31005455485e145faa5547342794e0744924,0xb9323434fd281be44fd2824b14e124421e84144923231e74424420e71300b740b70bd0030e8503050fd281104141010fd2821fd27b104041001f7a4411fd27b4,0x1e060441144676f7a6e04fd28346699622446e041414e02424004e164fd2836414112440e56040e640e140e14090020e16020e1830070e340be0b9003030e750,0x305010010e34020030e7502050106fd2840160020166019f7b63020e0fd2840fd286012400f7b6fd2863e01311010330013e063011023321011060101361fd28,0x7311310010e0630011034353e1006634536fd287331e84144923231e7442442440fd09a14422030fd09b1440200fd28804fd289fd28a2fd068b1fd0684fd09c4,0x4b440044554e0fd2894fd28b4242e040fd068b1442244b445524244fd28a4fd28c44242240e51014060e850050e940e810e1fd27d0e340e440e650e6fd27d0e1,0x50545e100141545495e2455141150e190e350e510e41050140b60010e2f5300400440600fd2870e04054040f540fd28e1fd28f1104054551415510105e044550,0x50550e010f540e2fd28f060110405100161f8a1fd276001514110100caf531ca010fd290600f7b54455fd291050fd292010e1ca0e1150fd2770010e3fd27f504,0x600fd286005050501fd27400fd2932fd28400fd29430010e54520030e7503113150c50512332550110e05545005545115541522050220022514145101050055,0x44504054500fd29301e00e0ca0ca060fd29400f060e0152050b2100161f3010140514110100ca0e0fd27f1ca010fd2950440544504055241010510440e6c50e0,0x14060450e85fd2960e25bb5545e2005fd296141545495e44fd29755fd29855141125500bb030010e150e04520030e050010e1fd2990010100503113100123320,0x55fd29a5500110e15511bb5e04550055455453131551010e0232355020255015105145fd2985525110e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[y3d,y3,y2,y0,y4,y1,y5],[yw,y3,y0,y4,y1,y9,y6],[y3,y2,y0,y4,y9,y6,ye],[y3,y2,y0,y4,y1,y1H,y6],[y3,y2,y0,y4,y1,y6,y44],[y45,y3,y2,y0,y4,y1,y6],[y3d,y3,y2,y0,y4,y1,y6],[y0I,y3,y0,y4,y1,y9,y5],[y0I,y3,y0,y4,y9,y5,yh],[yu,y3,y2,y0,y4,y9,y5],[y1J,y3,y2,y0,y4,y9,yh],[y1J,y3,y2,y0,y4,y1,y0S],[y0I,y3,y0,y4,y1,y5,y0S],[y3j,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y5S,y1,y5],[y6p,y2H,y2,y0,y4,y1,y5],[y8,y3,y2,y54,y4,y1,y5],[y0b,y3,y2,y0,y4,y00,y1,y5],[yE,y0b,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y3k,y1,y5],[y8,y0b,y3,y2,y0,y4,yf,y5],[y7,y8,y0b,y3,y2,y0,y4,y5],[y8,y0b,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y0h,y4,y00,y1,y5],[yE,y3,y2,y0,y0h,y4,y1,y5],[y8,y0A,y2,y0,y4,y1,y5],[y8,y4a,y2,y0,y4,y1,y5],[y1K,y8,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y0h,y4,yf,y5],[y7,y8,y3,y2,y0,y0h,y4,y5],[y8,y3,y2,y0,y0h,y4,y1,y6],[y4a,y2,y0,y4,y1,y5],[y1K,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y0h,y4,y1,yf,y5],[y7,y3,y2,y0,y0h,y4,y1,y5],[y3,y2,y0,y0h,y4,y1,y6],[y8,y3,y1T,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y00,yk,y5],[y7,y8,y3,y2,y0,y00,y5],[y9r,y3,y2,y0,y4,y00,y1,y5],[y3,y2,y0,y4,y00,y9s,y1,y5],[y3,y2,y0,y4,y00,y1,yk,y5],[y3,y2,y0,y4,y00,y1,y5,yq],[y7,y3,y2,y0,y00,y1,y5],[y3,y2,y0,y4,y00,y1,y5,yh],[y8,y3,yv,y0,y4,y1,y5],[yE,y8,y3,y2,y0,y4,yk,y5],[yE,y8,y3,y2,y0,yf,y5],[yE,y8,y3,y2,y0,y1,y6],[y8,y3,y0,y4,y1,y4s,yN],[y8,y3,y2,y0,y4,y1,y4s,yq],[y8,y6q,y3,y0,y4,y1,y5],[y8,y3,y0,y4,y1,yN,yq],[y8,y3,y0,y4,yf,y5,yN],[y7,y8,y3,y0,y4,y5,yN],[y8,y3,y0,y4,y1,yN,y6],[y1r,y8,y3,y0,y4,y1,y5],[y8,y3,y0,y4,y1,yN,yh],[y8,y3,y0,y4,yN,yh],[y4t,y8,y3,y0,y4,y1,y5],[yX,y8,y3,y0,y4,y1,y5],[y8,yG,y2,y0,y4,y1,y5],[y8,yP,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,yk,yf,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1260 30 [0x10300d103020e020e411002450e150e8c501f900014060450e1fd2900e1fd295050e05fd29b0e25fa25545e2005fd29b141545495e24fd29755fd29c5514115,0xfc553131551010e023235e04fd2910515025255015105145fd29c5500f33030c6001010e150e0452060030fd29d0e0500fd29900503113150c5051233255fd,0x29a0110e0fc65e0455005545545010300d103020e0b20e010e05f340e0450e1fd2920550e610b740b70450e550e15e000545445485e5001198451155005fd04c,0x5500fd28b5e0fd2975e14500545e105e0faa45e04554005010e910b745b70e4503010e22030e5110050e2fd28c50e05fd2990031311010850023235e1fd29a55,0x110e155118501fd09d0e3be10e01010e03020e4502017110e5190e2500fd29f00110e0100fd2a00fd2a1fd29f1010101fd2a2fd2a3101fd2a200fd22f1010fd,0x2a41001fd2a101fd2a300fc7fd230fd2a4fd2a510e1fd2a60320fd2a7006fd2a810fd2a93773fd2797be33bebefd2a5fd2a8be993b1b137e3fd23179fd27997b,0x177fd09e997b1fd2aafd2abfd2acb1e01e1fd27a123321e32b1b121e4b71e0fd27a11b11991e1b1b106201060fd2a66fd2adfd2ae6fd2aa1010fd23200fd2ad6,0x6060fd2ab1010fd2af0026fd2a9fd2ac1010fd23300fd2ae60fd2af1ef812e51e72e131131001130033022023323e1fd2b0663f7c33bc10e1fd2b0003206fd2,0xa760e0306b6100fd2b23e3a131313e0003130103fd05f6600360036301336f7c0032053436fd2b2330e11030e2110e5590e2506fd234461fd2b3660e8f21f210,0xe155001fd29f100fd2b4110e0fd2a62fd2b511060fd2b660306fd09f14203020e510e5400850e04080fd2a00e11fd2a70e5501b70e55fab0e0fac0e05fd2b900,0x50fab61fd2ba0e1fac0010e2f21f210e1550e0110e0fd2b900105010fd2a10e0fd2a9060e05050caca0e35fd2ba050e150040450e45cc0e3b1f01200fd0a240b,0x400fd2bb1e0001b7114141b7114b7e11e1b7b77b36424b12e04fd2bc2774b74e09b74e0554fd2bd4b14fd2be4e374e1b3140e61404560e55fd2bf0e310e070e1,0x5f150ea1fd2bd56005fd2c00e110e6b20e05bb0014060450e1fd2c00e1fad050e25fd2bf0e210e01b70e710e1b10b150e05fad0e05fd2c20e44b104400440480,0xea50e0bb0d80b10f010e220e0b28b1b1f01b1b1bb0bbd80b100b184480b1f010b100b184748700f3800fd2c204fd2bf08fd2c34b10410e0d00140e3100480e14,0xe030010010e35003030e4360e2503723442332befd2b5fd24dbe9924427e3fd23579494e099fd2c4fd2c5fd2c6b1e01e14123321e324421e4b71e041141991e,0x1b1b1b8fd2c41fd23610400fd2c706]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9:List (List Nat):=[[y7,y8,y3,y2,y0,y4,yk,y5],[yC,y8,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y1,yk,y6],[yC,y8,y3,y2,y0,y4,y5],[y8,y3,y2,y0,y4,yk,y6],[y8,y3,y2,y0,y4,y1c,y5],[yB,y8,y3,y2,y0,y4,y6],[y8,y3,y2,y5T,y0,y4,y1,y5],[y8,y0J,y2,y0,y4,y1,y5],[y8,y2E,y3,y0,y4,y1,y5],[y8,y3,y2,y0,y4,yf,y5,yq],[y7,y8,y3,y2,y0,y4,y5,yq],[y8,y3,y2,y0,y4,y1,yq,y6],[y0v,y8,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y1,yq,yh],[y8,y3,y2,y0,y4,yq,yh],[y1q,y8,y3,y2,y0,y4,y1,y5],[y7,y8,y3,y2,y0,yf,y5],[y8,y3,y2,y0,y4,yf,y5,yh],[y8,y3,y2,y0,y4,y1,y5,ye],[y2D,y8,y3,y2,y0,y4,yf,y5],[y8,y3,y0,y4,yf,y0D,y5],[y8,y3,y2,y0,y4,yf,y1d,y5],[y8,y3,y2,y0,y4,yf,y5,ye],[y8,y3,y2,y0,y4,y5,ye],[y0H,y8,y3,y2,y0,y4,y5],[y7,y8,y3,y2,y0,y1,y6],[y7,y8,y0t,y3,y2,y0,y4,y5],[y7,y8,y3,yv,y0,y4,y5],[y7,y8,y3,y2,y0,yS,y4,y5],[y7,y8,y3,y2,y0,y5,y6],[y7,y8,y3,y2,y0,y6],[y3,y2,y0L,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y1,y6,yh],[y8,y3,y2,y0,y4,y6,yh],[y18,y3,y2,y0,y4,y1,y6],[y3,y2,y0L,y0,y4,y1,y6],[y8,y3,y0,y4,y1,y6,yR],[y8,y3,y2,y0,y4,y1,y6,yo],[y8,y3,y2,y0,y4,y1,y6,ye],[y8,y3,y2,y0,y4,y6,ye],[y8,y3,y0,y4,y5,yh,y0S],[yu,y8,y3,y2,y0,y4,y5],[y3,y2,y0,y4,y1,y9t,y5],[y7,y3,y2,y0,y4,y1,yN,yq],[y0v,y3,y2,y0,y4,y1,yN],[y1q,y3,y2,y0,y4,y1,yN],[y3,y2,y0,y4,y5V,y1,y5],[y3,y2,y0,y4,y1,y9u,y5],[y1e,y3,y2,y0,y4,y1,yf,y5],[y7,y1e,y3,y2,y0,y4,y1,y5],[y1e,y3,y2,y0,y4,y1,y6],[y1e,y3,y2,y0,y4,y1,yh],[y09,y3,y0,y4,y1,y5,yN],[y3,y2,y0,y4,y1,yN,ye],[y9v,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y1,yN,y6],[yw,y3,y0,y4,y1,yN,y6],[y1r,y3,y2,y0,y1,y6],[y4t,y3,y2,y0,y4,y1,y6],[yj,y3,y2,y0,y4,y1,yN],[y3,y2,y0,y4,y1,y9w,y5],[y1r,y3,y2,y0,y4,y1,yh],[y0I,y3,y0,y4,y1,yN,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9:LN true stop_T 7 stop_d_7_9:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1496 55 [0xb8fabfd2c5110fd2c80b8601006fd2b6b8f7afd2c7f7db8f766fd2c61fa641006fd2c80f7d6e011fd2ca16096b4b4f7a6fd2b3676676e1b16e1b1fd2cb662244,0x226fd2ba66966996996e1fd238661611944006e09fd2cb6b19b40e6660e0fd2390e466060e2b40e010e4600b4020e320e069060e0fd23a0e0608310fd2bc901e,0x14123321e324421e4b71e041141991e1b4b40030e030e450010010e350b70e35fd2cc00fd0a61fd23b410b4906b490fd0a71fd2bd10fd2cd326f7703024fd2ce,0xfd0a81fd23c104fd2cdfd2cf90b400fd2d02010fd2d10032fd0a92fd2befd2cffd2d23200b1fd0aa44040e044b1f010202b1b4b7b7fd068b1fd068b4fd0aab4b,0x4b7b7fd23db4b700b7fd2cc445588b4fd2d2b4fd2d380910940e3fac0e6f21f210e1480854001080e05b8800da8540015800101fd209fd23e0e31014060e2fd2,0x7d0e150056fd2d51fd23f4100fd2c7fd2d6fd2405400188005e1005b45b45b4b45e0fd2415505fd2bf501514b45995e080e590e150e4b4b40e0fd2420e050e1c,0xa0e1110e0fd2b90e25010b60e0fd2b2060e040fd2d70ca01fd2100ca0e1f5300ca040fd2c8600fd2d805101fd2d90e1fd2da0e0fac50e3160e1505fd2db00b8f,0xd2da0fd2dc110fd2dd8158080585e00505e2fd2de5ca51fd04d1ca5105fd2c015ca05e0fd2cd650e1ca001010fd2d900fd2db00ca0fd2dd060fd2d805010fd2a,0x40f53ca0fd2af060fd2df505fd2e010f0501ca61fbb151fd04d11ca010fd01710fd2e11ca05fd2e2655da31315fd04e105d1150da5e3405502332052e0500545,0x50125110e0fd2ce5e18fd2de550505b8800b185400158080e05e105f15055b45b4bb55b4b45e0fd2435505f38501514b45995e28fd2e3550e01030e13fd2e400,0x260010e020e150fd06ff4c0fd06f0e0fd2440e250e1fd2df0505fd0ab005da3131f9155fd04e105d1150da5e0fd2455e0405502332055b22501054550100fd2e,0x55e1fd2d7fd2e05505050e450e1d1f92001404560e2fd2e10500fad05fd2e60e310366fd2644fd2e5030fd2e7fd0a81fd246410fd2e2fd2cfb490b8f7900dafd,0x247540015fd2d88005e105fd0ab055b45b4f9355b4b45e0fd2485505fd2e6501514b45995e0b4fd2e30e154552545b74548b75e40055faa45e015819885e0005,0xe1005f555fd04ff555e005fd2c350fd2d35e0fd2e35511001e041e001042e30101e22e14b132fd2bd1e02e0342211212e16fd2be2e366fd28ab11221122fd2e9,0x2232422442e14b13e01311010330013e06304402112fd2ea3e11311010330023040fd2eb43e023320430e0fae20fd2ed03fd0ad2f7e311310010e06300430311,0x53322006e0f7e22faefd2ef330e1fd2ea300383300b1b1faefd2f0220e220e12014560e610bc0e4fd2bf0e040e0fae330e240e050410e01030e03020e650e110,0xe4b10e45b2b60010e1fd2c00040600f7e0e454010e6101bb00160450e3fd2f1050e41b101e00e0b202060b100b10e0fd2f2520101100161b110140514110100b,0x10e0fad1b1010fd2f10440544504053010e1b20e02030e1fd2f30e01005010bb0e4404b10e04005013350b20050e050d70e5fd2ef0e530010e310e1402003450,0xe811005030e130e2810e5fd2c20b100b1b10e0500cc0e24480e4500]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10:List (List Nat):=[[yu,y3,y2,y0,y4,y1,yN],[y3,y2,y0,y4,y5W,y1,y5],[y6r,y2,y0,y4,y1,y5],[y6s,y3,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y9x],[y2b,y2,y0,y4,y1,y5],[y0j,y3,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yo,yh],[y0K,y3,y2,y0,y4,y1,y5],[yG,y2,yU,y4,y1,yk,y5],[yP,y2,yU,y4,y1,yk,y5],[yK,y3,yU,y4,y1,yk,y5],[y1s,y3,y2,y4,y1,yk,y5],[y1s,y3,y2,y4,y1,y5],[yC,y3,y2,yU,y4,y1,yk,y5],[y3,y2,yU,y4,y1,yk,y6],[y01,y3,y2,yU,y4,y1,yk],[y3,y2,yU,y0,y4,y1,y5,ye],[y3,y2,yU,yS,y4,y1,y5],[y7,y3,y2,yU,y0,y1,y6],[y1L,y3,y2,y0,y4,y1,y5],[y3,y2,yU,y0,y4,y1,y6,yh],[yj,y3,y2,yU,y0,y4,y1,y5],[y1L,y3,y2,y0,y4,y1,y6],[y1L,y3,y2,y0,y4,y1],[y3,y2,yU,y0,y4,y1,y6,ye],[yj,y3,y2,yU,y0,y4,y1,y6],[y3,y2,y0,y9y,y4,y1],[yG,y0V,y0,y4,y1,y5],[yK,yG,y0,y4,y1,y5],[y7,yG,y2,y0,y4,y1,yk,y5],[yC,yG,y2,y0,y4,y1,y5],[yG,y2,y0,y4,y1,yk,y6],[yG,y2,y0,y4,y1,yf,y5],[y7,yG,y2,y0,y4,y1,y5],[yG,y2,y0,y4,y1,y6],[yP,y0V,y0,y4,y1,y5],[yK,yP,y0,y4,y1,y5],[y7,yP,y2,y0,y4,y1,yk,y5],[yC,yP,y2,y0,y4,y1,y5],[yP,y2,y0,y4,y1,yk,y6],[yP,y2,y0,y4,y1,yf,y5],[y7,yP,y2,y0,y4,y1,y5],[yP,y2,y0,y4,y1,y5,y6],[yP,y2,y0,y4,y1,y6],[y01,yP,y2,y0,y4,y1],[yP,y2,y0,y4,y1,y5,yh],[y7,y3,y0V,y0,y4,y1,yk,y5],[yC,y3,y0V,y0,y4,y1,y5],[y3,y0V,y0,y4,y1,yk,y6],[yK,y3,y2,y0,y4,y1,y6],[y7,yK,y3,y0,y4,y1,yk,y5],[yC,yK,y3,y0,y4,y1,y5],[yK,y3,y0,y4,y1,yk,y6],[y1p,yK,y3,y0,y4,y1,y5],[yK,y3,y0,y4,y1,yf,y5],[y7,yK,y3,y0,y4,y1,y5],[yK,y3,y0,y4,y1,y5,y6],[yK,y3,y0,y4,y1,y6],[y01,yK,y3,y0,y4,y1],[yK,y3,y0,y4,y1,y5,yh],[yB,y3,y2,y4,y1,yk,y6],[y09,y3,y2,y0,y4,y1,yk,y5],[yC,y3,y2,y0,y1,yf,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10:LN true stop_T 7 stop_d_7_10:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1604 97 [0x3340e080100b60e2fd2c30e0fd2f00e330010e7b102003b180e24fd2f30e320101ef812e51e72e1030303030e6303e2033003303e1033003303e10e23f0d03,0x30303e313166431010332303430202430303341ef812e51e72e1030303030e6303e2033003303e1033003303e10e23fd06603303fd2f403e12233a3322b4b44b,0x43003fd2f44b4332e14f1b03c50322346303113100123300220332330337743e04f3943e222be3fd0af3e1b93fd2f5433fd2f64322332e03e02323fd2f72242e,0x303e00e03fd2f80e23e1020e033fd2f52323fd2f763b30303fd2f8030fd2f9432e0332322360060fd0b0fd0b00032024423002023002302e10e52040e34fd2,0xfa02fd2fb0402fd2f6fd2f940320440040e14fd2fa0e2402020020023230e13fd2fb024b2fd2fc03e0030e720e9201b00e540e14f0600fd2fefd2ff60e1fd300,0x211210012e1022004502e05110e12e35520502e15805020fd301024fd3013080e06fd302204531131001233205200450e02252b025e005026255fd2fe220fd30,0x305522b0500526520562200fd303506002e202260202b002060e060060e26200620060e0fd2ff4fd303fd3048006fd3052045fd3002002e60220022020202020,0xe62e1022002e0020262200220e23efa09be79be79474773373e5fd0af3e5be44fd30633fd3073ec797974493ef01fd0b144fd30833fd3093e4be1fd306fd3084,0x33239779233233b642be23323e37733fd2f6344f0f3fd30a3e71994993fd3073393fd309343e144be3f0f33f0f3fd30a334343434bc342bcfd24bf0f4fd2c494,0x4fd30b2323be4f0f44b644bc4424423b6239fd30cfd24d9233244bebe2442b6e0b0fd281fd2c5be4be4f0f4fd30d4b639393e2aa3bea34c43d3d3343a93399be,0xfa79bef0f944fd2c6944fd30ebe3be3be343be343bef0f44f0ffd30d3e04e11efe13e51e73e9797974493ef01fd08944fd30f33fd3103e4b0b61fd30f4133117,0x71133133122123323e1773344b03fd3113e12e133c499491313193fd3102423e04413131b03fd3112e143431eb23231e04141e124421e5233241e024421e241e,0x4fd3121ef602e5141e1221224424e11efe1232323231e2fd3121124e11e52e11212e11ef012e11e12e112124b142141b12e342141fd3132242e146fd3061043,0x113166113313314413e36e23e04463fd3143e7fd30713131664663fd05f46343e1441313163fd3143343434301030e03010010e0fa80e35053006906030e1fd2,0x4e0e0f0d0e15050e1361fd308fd30f4609603e3003304403e199763e544f0d3fd315339e046313e5fd3093e1fd3103030e04403f0d30f0d3fd315334353430e0,0xb703030b70e45030e390e15fd3160e7400430040340e0f0d0e64030e2b703030b70e240300fd0890060e24fd3170055050305053ef00540303e2040304050e09,0x303060f0d00fd3160e35053e10f0dfd1b630f0d043034350360034053430f0d0e0fd3173e0040503303e7fd05f03e003030303030e53e10330033003300330e,0x2550e04083ed554304080303e00e030e0313030330e130e13030360306fd30b1410e14b8003301f2cf674fd2c703304e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11:List (List Nat):=[[y3,y2,yv,y0,y4,y1,yk,y5],[y7,y3,y2,y0,y1,yk,y6],[y7,y3,y2,y0,y4,y1,y5,y2c],[y3n,y7,y3,y2,y0,y4,y1,y5],[yC,y3,y2,y0,y1,yk,y6],[yC,y3,y2,y3l,y0,y4,y1,y5],[y3,y2,y3l,y0,y4,y1,y5],[y1p,yC,y3,y2,y0,y4,y1,y5],[yC,y3,y2,y0,y4,y1,y5,y6t],[y3,y2,y0,y4,y1,y5,y6t],[y1m,yC,y3,y2,y0,y4,y1,y5],[y1m,y3,y2,y0,y4,y1,y5],[yC,y3,y2,y0,y1,y5,y6],[yC,y3,y2,y0,y1,y6],[yC,y3,y2,y0,y4,y1,y5,yh],[y3,y2,y0,y4,y1,y6,y2c],[y3n,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y46,y5],[yw,y3,y2,y0,y4,y1,yk,y6],[y3,y2,y0,y4,y1,y46,y6],[y3,y2,y0,y4,y1,y6,y9z],[y1m,y3,y2,y0,y4,y1,y6],[y9A,y3,y2,y0,y4,y1,y6],[yu,y3,y2,y0,y4,y1,yk,y5],[y4m,y2,y0,y4,y1,y5],[y4c,y3,y0,y4,y1,y5],[y3m,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y4,y1,y5,y3o],[y3,y2,y0,y4,y1,y3o,y6],[yz,yB,y3,y2,y4,y1,y6],[yz,y01,yB,y3,y2,y4,y1],[yz,y3u,y3,y2,y4,y1,y5],[yz,y7,y3,y2,y0,y1,y6],[y3,y2,y0,y4,y1,y6u,y5],[y3,y2,y0,y4,y1,y6u,y6],[yz,y1f,y3,y2,y4,y1,y5],[yz,yu,y3,y2,y0,y4,y1,y5],[y3,y2,y1T,y0,y4,y1,y6],[y9B,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y1c,y1,y5],[y3,y2,y0,y4,y1c,y1,y5,y6v],[y3,y2,y0,y4,y1c,y1,y5,yh],[yB,y3,y2,y0,y4,y1,y5,ye],[y7,yB,y3,y2,y0,y1,y6],[y3,y2,y0,y2A,y4,y1,y5],[yB,y3,y2,y0,y4,y1,y6,yh],[yj,yB,y3,y2,y0,y4,y1,y5],[y9C,y3,y2,y0,y4,y1,y6],[yB,y3,y2,y0,y4,y1,y6,y6v],[yB,y3,y2,y0,y2A,y4,y1,y6],[y3,y2,y0,y2A,y4,y1,y6],[yB,y3,y2,y0,y4,y1,y6,ye],[yj,yB,y3,y2,y0,y4,y1,y6],[y7,y2F,y2,y0,y4,y1,y5,yq],[y2F,y2,y0,y4,y1,yq,y6],[y2F,y2,y0,y4,y1,yq,yh],[y7,y0J,y2,y0,y4,y1,y5,yq],[y0J,y2,y0,y4,y1,yq,y6],[y0J,y2,y0,y4,y1,yq,yh],[y0J,y2,y0,y4,y1,yf,y5],[y7,y0J,y2,y0,y4,y1,y5],[y0J,y2,y0,y4,y1,y6],[y2E,y3,y2,y0,y4,y1,y6],[y2E,y3,y2,y0,y4,y1,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11:LN true stop_T 7 stop_d_7_11:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1376 6 [0xfd30c1fab102341010fd31822fd318f76b8464623f2df464b0b64fd30d1414fd3124fd2c814fd0650104fd3176040e04e5f39b611040240424229944b83123e4,0xfd30a3e1fd3114963fd3143393fd315343e14343436019fd31a30010e11030e6205060e15fd31b0019069fd2cafd31c34243e21314b443101013034303030202,0x342343431131001230233022043e04b43343431155413224432233223e34b13443e544344343b01b0136fd31afd31bfd31cfa86633b8f06f0644b813234fd31d,0xb239363f2e33f313343b0343b0633664fd2834f7dfd2cb644fd31e634363434e1224ba2254e0332233c6131319949491310103fd31f33442203130f713fd3202,0x2131304331131001230203e0430032003343113322b4b44b43344224431311010232033020253020243251103236b82030b4fd30e1fd24f4100fd31e95fd1b95,0x31315510102320335405150232330402453e5c6131319949491310103fd321334433f713fd32043433113100123023e0042033fd150f8bf4dfd0b3b4b44b4334,0x43344331e033c4130fd322031133035b223013435335e24332ba2262b6fd313f55844bafd3231ef812e51e72e1030303030e6303e2033003303e1033003303e1,0xe23fd31f03303033113100113303302203113fd32430337e03e044f713fd3203342040242e212122661010462202e04402402e2030244211422040fd2fa4030,0xb00020e3220fd2fb2020020040e030030e34c2c2411b01001004e3226e04226b0460460442e0121225510105202e2020252030342251102e131312255101055,0x3232254051502e20403452e03232e10042422f712bafd326ba24300190e130e1501030e65050e1301030e03010e65020660e3560e330e310e54030020820e04,0x200fd30280e120e53010b60e240e040fd327b00e2600fd328313133101055002323e00220045025110e058530e1280800fd2fc0620e0801030e230e4530e330,0xe1534003131fd1bb533101055002323e005200450e05fd327330e1fd305fd05080fd3040630e0fd328422332142e3122992332492e234422332e3332442e0322,0x32e54b423324b42e2323324fd32922332e53223422332b642e3c622991312492e2344121312e33324421132212e1a224b4324b42e23324fd32a2232e431eb232,0x31e04141e124421e5233241e024421e241e04fd32b1efe1232323231e2fd32b1124e101020e02010e220e350120020e1fd0b50050e120e020020e58020e3fd2c,13110802]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12:List (List Nat):=[[y09,y3,y2,y0,y4,y1,y5,yq],[y3,y2,y0,y4,y1,yq,ye],[y3,y2,yv,y0,y4,y1,y5,yq],[y7,y3,y2,y0,y4,y1,y1t,yq],[y7,y3,y2,y0,y4,y1,y5,y9D],[y7,y3,y2,y0,y4,y5Z,y1,y5],[y7,y3,y2,y0,y1,yq,y6],[y7,y3,y2,y0,y4,y1,yq,yh],[y1q,y7,y3,y2,y0,y4,y1,y5],[yw,y3,y2,y0,y4,y1,yq],[yD,y3,y2,y4,y1,yq,y6],[y0v,y3,y2,y0,y1,y6],[y1q,y3,y2,y0,y4,y1,y6],[yj,y3,y2,y0,y4,y1,yq],[y3,y2,y60,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5U,y5],[y0v,y3,y2,y0,y4,y1,yh],[y0I,y3,y2,y0,y4,y1,yq],[y3,y2,y2I,y4,y1,yq,yh],[y1f,y3,y2,y4,y1,yq,yh],[yu,y3,y2,y0,y4,y1,yq,yh],[yu,y3,y2,y0,y4,y1,yq],[y3,y2,y9E,y0,y4,y1,y5],[y3,y2,y0,y4,y22,y1,y5],[y7,y3,y2,y0,y4,y1,y4u,y5],[y3,y2,y0,y4,y1,y4u,y6],[y7,y61,y3,y2,y0,y4,y1,y5],[y2d,y7,y3,y2,y0,y1,y6],[y2d,yD,y3,y2,y4,y1,y6],[y3,y2,y0,y9F,y4,y1,yf,y5],[y4n,y2,y0,y4,y1,y4v,y5],[y3,y9G,y0,y4,y1,yf,y5],[y3,y2,y0,y9H,y4,y1,yf,y5],[y2D,y09,y3,y2,y0,y4,y1,y5],[y3,y2,y4e,y4,y1,yf,y5],[y62,y3,y2,y4,y1,yf,y5],[y3,y2,y0,y4,y1,yf,y6w],[y2p,y3,y2,y0,y4,y1,y5,ye],[y3,y2,y4e,y4,y1,y5],[y3,y2,y0,y4,y1,y6w],[y6o,y3,y2,y0,y4,y1,yf,y5],[y3,y2,y0,y6x,y4,y1,yf,y5],[y09,y3,y2,y0,y4,y1,y1d,y5],[y09,y3,y2,y0,y4,y1,y5,ye],[y09,y9I,y3,y2,y0,y4,y1,y5],[y09,y3,y2,y0,y6x,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y9J],[y3,y2,y0,y4,y1,yf,y9K],[y3,y2,y2Z,y0,y4,y1,y5,ye],[y2u,y2,y0,y4,y1,yf,y5],[y6r,y2,y0,y4,y1,yf,y5],[y6s,y3,y0,y4,y1,yf,y5],[y3u,y3,y2,y0,y4,y1,y5,ye],[y7,y3,y0s,y2,y0,y1,yf,y5],[y7,y0t,y3,y2,y0,y1,yf,y5],[y3,y2,yv,y0,y1,yf,y5],[y7,y3,y2,y0,yS,y1,yf,y5],[y7,y3,y2,y0Y,y0,y1,yf,y5],[y7,y3,y2,y0,y1,y5,ye],[y0H,y7,y3,y2,y0,y1,y5],[y1f,y3,y2,y0,y4,y1,yf,y5],[yu,y3,y2,y0,y1,yf,y5],[y29,y3,y2,y0,y4,y1,yf,y5],[y0H,y3,y2,y0,y4,y1,ye]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12:LN true stop_T 7 stop_d_7_12:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1041 104 [0x420302fd0b61410bce04f524422b4b44b4004b4b242424e1f1bf1b4004424220fd0b71fd0b810422030fd32c200fd0b9402b6143fd32d22fd32cf776402240fd,0x32d224c922b6e04fd0bb1414fd32b4fd2cd1010ba4e00404e50e0fd0bcfd0bd40f71422442e1442662f40669e06e1441611f4055669fd32f33233212e133225e,0x242352fd0be22452325221212e0fd3302e9fd3312e212ef40644fd2cf644b42e6fd0be4e1211210012e0002f39fd33222012324202e1fd253f394fd32f22442e,0x14fd333fd334442242e04e02442d7e04c644fd254fd0bc005544fd0bc44fd0bc0020010e11020e71100202002fd3300e12e01214fd2d11410104fd3354212024,0xf71030342e111242022002e03002e102e1fd289fd2d2fd28afd3362e1f1bf1b2e14422b4fd2562e1b7b7fd068b1b4b4b7b7fd255b444b7b755b4fd3362e1482e,0x32e3332e133224848482e40fd0bf848022fd337fd25622442282202b6e0fd329fd0bfb6fd32afd28bfd2d300baba44f1bf1b0e0220010020e322020e6202020,0xe0202e2121fd257f391010fd2e92e202e044f392fd3322203302e0061044332e1313166461310103fd05f2e032033440313063f062e103432fd33a03fd33a430,0x3411b010014ba044004e0226e04226b0464e13e253e053e02e15e042240e032001fd0c0be1010e010130e7340e9403340110101b010110e7320e9fd33b026060,0x620e1110ef20fd33c020110e7420e9402fd33bfd33c4b231001121e1011001101e2010e61010011002202e10e21101102021001e2011001101e2010e6101001,0x1002202e10e2110110202011034bc10e1fd2b0040320b866fd33d1fd258410b88500b18500110e010e02fd33e10105431310010104523235505050e04050e024,0xe7420e94024b23343bcfd259f0f4fd2d5944fd33dbe343be4e0b644bc4434431eb23231e04141e124420e64300340e94030021e0f210e1f210e1fac0080e680,0xb83fd33ffd340288b8400ba428448004800440e440e8420e14b8004ba018084480048440e04040420340bc00fd3410e3410e4404]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13:List (List Nat):=[[y3g,y3,y2,y0,y4,y1,y5,ye],[y2t,y3,y2,y0,y4,y1,y5],[y3,y2,y4l,y0,y4,y1,y5,ye],[y29,y3,y2,y0,y4,y1,y5,ye],[yu,y3,y2,y0,y1,y5,ye],[yj,y3,y2,y0,y4,y5,ye],[y3,y2,y0,y4f,y4,y1,yf,y5],[y0H,y3,y9L,y2,y0,y4,y1,y5],[y3,y2,y9M,y0,y4,y1,y5],[y0H,y3,y2,y0,y4f,y4,y1,y5],[y0H,y3,y2,y9N,y0,y4,y1,y5],[y7,y3,y2,y0,y63,y4,y1,y5],[y23,y7,y3,y2,y0,y1,y6],[y3,y0s,y2,y0,y4,y1,y5,y1t],[y6a,y7,y3,y2,y0,y4,y1,y5],[y7,y3,y0s,y2,y0,y1,y5,y6],[y7,y3,y0s,y2,y0,y1,y6],[y3,y0s,y2,y0,y1,y6],[y7,y3,y3W,y0,y4,y1,y5],[y7,y3,y2,y3X,y4,y1,y5],[y3p,y7,y3,y2,y0,y1,y6],[y0t,y3,y2,yv,y0,y4,y1,y5],[yE,y0t,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y64,y4,y1,y5],[y7,y0t,y3,y2,y0,y1,y6],[y3,y2,yv,y0,yS,y4,y1,y5],[y7,y3q,y3,y2,y0,y4,y1,y5],[y7,y3,y2,yv,y0,y1,y6],[y65,y3,y2,yv,y0,y4,y1,y5],[y3q,y3,y2,yv,y0,y4,y1,y5],[y3,y2,yv,y0,y1,y5,y6],[y3,y2,yv,y0,y1,y6],[y7,y3,y2,y0,y21,y4,y1,y5],[yE,y3,y2,y0,yS,y4,y1,y5],[yE,y7,y3,y2,y0,y1,y6],[y3,y2,y0,yS,y4,y1,y5,y1t],[y7,y0l,y2,y0,yS,y4,y1,y5],[y7,y0l,y2,y0,y4,y1,y5],[y7,y0Q,y2,y0,yS,y4,y1,y5],[y7,y0Q,y2,y0,y4,y1,y5],[y6b,y7,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,yS,y1,y5,y6],[y7,y3,y2,y0,yS,y1,y6],[y0Q,y2,y0,y4,y1,y5],[y2v,y7,y3,y2,y0,y1,y6],[y3,y2,y0Y,y0,y4,y1,y5,y1t],[y7,y3,y2,y0,y4,y1,y5,y6c],[y7,y3,y2,y0Y,y0,y1,y5,y6],[y7,y3,y2,y0Y,y0,y1,y6],[y7,y3,y2,y0,y1,y1t,y6],[y7,y0R,y3,y2,y0,y1,y5,y6],[y7,y3,y2,y1u,y0,y1,y5,y6],[y7,yD,y3,y2,y0,y1,y5,y6],[y7,y3,y2,y0,y1,y6,yh],[y7,y3,y2,y0,yQ,y5,y6],[yj,y7,y3,y2,y0,y1,y5],[yj,y7,y3,y2,y0,y5,y6],[y7,y3,y2,y0,y1,y6,ye],[y7,y3,y2,y0,y2a,y1,y6],[y7,y0u,y3,y2,y0,y1,y6],[y7,y3,y2,y0,y1,y6,y3v],[y7,y0R,y3,y2,y0,y1,y6],[y7,y3,y2,y0,y1,y6,yR],[y7,yw,y3,y2,y0,y1,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13:LN true stop_T 7 stop_d_7_13:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1307 116 [0xfd342fd3434b2341401030e03020e65010b4b40e35b45004b23442b202434884484ba41844848484e355fd3445e441545e145e14540e0320fd341300330010e4,0x52030e61050e42fd34130e2302b6fd3450010b60e2fd34506001040c9010e43b6f6a0e0fd34681ba4ba131fd3471023042412fd347fd05322ba1410101e0b61e,0x22b0b02112fd348fd05320e1100161b010140b6141e0fd349fd34a1e9c41ef10c41e231ed2e5fd34bfd348fd053fd34c01010e2b0020e2802b010e48fd34d0e0,0x1010e23020e2802b010e48fd34e0e210e0fd34d0e0ca00b0fd34e006f0600f08004db00c9c90011010e2b0020e0d302b010e0fd35001100131fd3511fd3523b0,0x101fd3531e00101fd351fd35211330010016fd353b660140b644fd35400f54fd2d9fd355fd356fd357110fd2da6310106fd35801013610fd359010fd3510e1f,0xa90e1fd358060e0fd35a05ca0b60010e0fd04a0e1fd2dbca060fd3590e1ca0e01fd35b040051010e0fd35c1020e0fd35dca51151fd05115e0fd04a85150105fd,0xb8558152205025e0fd32c65080585001ca00f261fd35c0101161fbc101fd211051fd05110cafa910fd2271fd04a00ca0e0fd2b91ca010fd35e60fd35d00ca0e,0x15b1050f0c0fd318605fd35f650fd35a05fd27260e0302b61fd3606fd3611fd3620e010b60e0fd36006001040c9010fd3520e0fa90e0fd362060e0f79050e05,0xb6fd36363ba4ba322fd0c23be1fd3643b6b039fd357fd3619be33befd33fbcbebe3b6b63b6e0b0fd28efd2dcf0ff0fbefd33fbef0ff0fb6fd365b6b6b032b6fd,0x3661e52332fd3401e02fd363fd0c321e2fd3401e0fd367fd36811032043433b6fd367ba44bab0b0fd358fd3620606e0b8b833f84fbdb6fd364fd3651b61fd366,0xfd3681010fd28ffd2dd0e2440fd36944fd36afd36bfd36c1ef812e51e72e10e010b60e2c2006040c9b00e360e030e0fd36d4ba232ba28420302422ba44ba2266,0xc260606e02261b016b01010660e0440644fd36e00fd36ffd370fd3478e0b84ba4e0814148101064480404e2001122fd371fd372140ba1422ba40ba4422ba40ba,0x4452288b842484d9814148101064484e300410405455445e105054450505e00048c34e3b5005e100848400484804045c355fd3735e6445455445e544545e0fd3,0x48d3fd35af79b840404db4b2fd3744b61414fd2d80010104fd375644fd37604db04e0d9003223b155b123324455022404f58b61b61b6b6101055006fd3776fd3,0x6afd378fd379501454d90e05db050fd37ab6c40b6c9b61155112fd374b6334410016fd37bb66044011b6f4a14415e0fd374fd37c51e32201310fd37d1a141e40,0x104b0611b04401db1041fd37e41011fd37f01e6221e0001e0b0fd380116fd38104101b6b01e1411b0b05510e55f0200b10e1fd2f3b60010e1fd2e1040e14fd38,0x2600fd3830e0500db0e1fd38410e020e1f0c10e0fd35e0e45f0c010b60e0fd3850600fd2df0e0fd2920010caca0e0fd2900e24fd386fd3870e05]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14:List (List Nat):=[[y7,y3,y2,y1u,y0,y1,y6],[y7,y3,y2,y0,y1,y6,yo],[y7,yD,y3,y2,y0,y1,y6],[y7,y3,y2,y0,yQ,y1,y6],[y7,y3,y2,y0,yQ,y6],[yj,y7,y3,y2,y0,y1,y6],[yj,y7,y3,y2,y0,y6],[y3,y2,y1a,y4,y1,y5,y6],[y0Z,y3,y2,y4,y1,y5,y6],[y6y,y3,y2,y0,y4,y1,y5,y6],[y0R,y3,y2,y0,y4,y1,y6,yh],[y0R,y3,y2,y0,y4,y1,y5,ye],[y3,y2,y1a,y4,y1,y5],[y3,y2,y0,y4,y1,y6z,y5],[y3,y2,y0,y4,y1,y3e,y5],[yw,y3,y2,y0,y4,y1,yh],[y6A,y3,y2,y0,y4,y1,y5,y6],[y3,y2,y1u,y0,y4,y1,y6,yh],[y3,y2,y1u,y0,y4,y1,y5,ye],[y2b,y2,y0,y4,y1,y5,y6],[y0j,y3,y0,y4,y1,y5,y6],[y3,y2,y3f,y0,y4,y1,y5,y6],[yD,y3,y2,y0,y4,y1,y6,yh],[yD,y3,y2,y0,y4,y1,y5,ye],[y3,y2,y0,y4,y1,y1n,y5],[yD,y3,y2,y0,y4,y1,yh],[y3w,y3,y2,y0,y4,y1,y6,yh],[y0I,y3,y2,y0,y4,y1,y6],[y3,y2,y2I,y0,y4,y1,y6,yh],[y1f,y3,y2,y0,y4,y1,y6,yh],[y1f,y3,y2,y0,y4,y1,y6],[yu,y3,y2,y0,y1,y6,yh],[yu,y3,y2,y0,y1,y6],[yj,y3,y2,y0,y4,y6,yh],[y3,yl,y0,y4,y1,y5,y6],[yj,y3,y25,y2,y0,y4,y1,y5],[yj,y3,yl,y0,y4,y1,y5],[y3,y2,yl,y0,y4,y1,y5],[y3,yl,y0,y4,y1,y5],[yj,y3,y1I,y0,y4,y1,y5],[yj,y3,y2,y0,y19,y4,y1,y5],[yj,y3,y2,y26,y0,y4,y1,y5],[y3,y2,y9O,y0,y4,y1,y6],[y3,y2,y0,y3r,y4,y1,y6],[y3,y2,y0,y4,y1,y5P,y6],[y5E,y3,y2,y0,y4,y1,y6],[y0u,y3,y2,y0,y4,y1,y6,ye],[y0u,y3,y2,y0,y4,y1,ye],[yj,y0u,y3,y2,y0,y4,y1],[y4g,y3,y2,y0,y4,y1,y6],[y3,y2,y1a,y4,y1,y6],[y0Z,y3,y2,y4,y1,y6],[y3,y2,y0,y4,y1,y6z,y6],[y6y,y3,y2,y0,y4,y1,y6],[y0R,y3,y2,y0,y4,y1,y6,ye],[y9P,y3,y2,y0,y4,y1,y6,yR],[yw,y3,y0,y4,y1,y6,yR],[y3,y2,y0,y4,y1,yR,yo],[yD,y3,y2,y0,y4,y1,yR],[y2G,y3,y2,y0,y4,y1,y6,yR],[y2G,y3,y2,y0,y4,y1,y6],[y1r,y3,y2,y0,y1,y6,yR],[y3,y2,y0,y4,y1,yR,ye],[yj,y3,y2,y0,y4,y1,yR]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14:LN true stop_T 7 stop_d_7_14:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1740 116 [0x22550fd38806552261b011010554404406f1c64465522fd35ffd2646424fd3783302240fd3894fd332fd159f684b0b64fd0bb1414fd38a4fd2e24fd38614fd06,0x50104fd38b64e0f1c4e2fd38c04db4044fd38d440fd38e0fd36a225e12fd375fd37933b611b6100144044066b0b055fd382fd38764645fd375fd38f5fd390fd3,0x4b0e220e010e25c501400440e74400440e1404db005fd3910fd3490fd3550e2fd36b0fd36f00f0600104db05dbfd02700fd027f62fd16afd183fd19904405445,0xfd0270fd0270e0fd39200fd2df5050044054455fd391d94c3c3411b6140fd393041ca4fd394464400fd34cfd0385e10505fd1fa44fd221fd37c4f0a54500fd30,0x44fd3284fd38f05fd391404fd395fd396c35fd3975fd39855fd399fd39afd39b5fd2925fd39c5fd39d5fd39e5fd391dbfd346fd34afd350fd356f0a55f0afd0,0x1ffd36cfd36dfd3705445f0a55f0af43fd16bf8cf6c5445f0a5f0a5e34fd38c45fd39021ef402e61fd3711e122122fd39ffd05925fd3a0fd059511212e51121e,0xf30fd3721e122122fd3a1fd05a25fd3a2fd05a511b21040204031205fd39ffd3a1223140c421fd3a351fd3a0fd3a24b2b61e221ef212e51e72e11101e50102e3,0x110101e222020130e5320480e6401030030e2f150e280b4b40e2fd2960e24980e050402040352053240fd3a45fd3a5554b2fd0c81ef402e5141e1221224424e1,0x1155050305053ef00540303e2040304050e04020402305340fd3a735fd3a85e0f0bb24fd0c9431317755101043e00323040ba43e02302330033b22003e082e1b,0x1b15e13f0b22f0bf0b22fd3aafd3ab224fd05531188101030e03020010e0f780e35010b4bb0b40e0fd25a0e25b450e054f0b32688630238e131131001330fd07,0x230042034052288998834882e1884424b841844848844884484e58fd3ad181b688fd3ae8f7888fd3af8fd3b08f0644b81ba244b81b688b4b6f87b6f6d8448b64,0x4fd3a3b48b4884fd29748fd2e3b44488448fd3a544fd3a84db4e0fd3b155fd3b25e3c525541fd1bf5545e145e34fd3b15e04f96554455445e105050505445544,0x5e14fd37305055fd0ca55045fd3b205fd0cb5045fd34405fd0cb500513fd3b3121545fd3b35f175515fd3b45fd3b5055fd0ca55054fd3445e0d10e054550045e,0x14550505f1700da300100da0da0e650502030e62010fd33350e150f1700fd3b6f17f88f17fc00d1f17004405445fd3b70fd3b80e650500d1fd02a0044054fd33,0x445fd0ca00d100d105d105d104fd0ca0fd0ca5511955d15956155b155154551e05e045e145e145e145fd3b495323fd0cc40fd3b5632526451010019110e110e1,0x102030e1fd0820e010e11010e13003e3c613132e11010993353032003401321b0fd37b22fd3b9fd3baaa3e0130fd25cfd0cd5510103323234404140db4db3e15,0x5140101030e23020010e0c90e240011af8ea0030e130e130e05b2b8fd0cef524b6554400fd3b9bcbcb2e0bc00bcfd0cebcfd19fbcfd055bcbc11fd25dfd05555,0xfd055fd374b6fd3bd5e01e005115e133255bc5400fd3ba5e0c6550550d7f4bd75e5fd37c1e00140fd3be01e02332041a1101e054301e54b01e04fd37e12441e2,0xb01ef6121232323231e2fd3801125fd3bffd05951e761e026262662561e5f971efd0fd3811125fd3c0fd05a51e101e701023234b01e1401e0014db12115e0403,0x1010e23020e0b20e010e0405b011010e410e0205fd3bffd3c0b8b2bcc4fd1c2fd3a35fd08201fd08200bb0e21001fa30014560e1500fd2f10e1106996224466,0x44641414242455446464e21411211545545e095225565e2225fd3825e0fd3c1512400b1311310010e0630043031123e100663600346fd38333fd3c2fd3c3010e,0x250e11bb0010e050e1fd2f145600b10e310f720bc0e4fd2e60e040e0fd3c2490e2400c50e050410e15019550f02005050fd1c50d70e5fd3c30e5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15:List (List Nat):=[[y24,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y39,y4,y1,y6],[y3,y2,y0,y4,y1,y3e,y6],[y3,y37,y2,y0,y4,y1,y6],[yw,y3,y2,y0,y4,y1,yo],[yD,yw,y3,y2,y0,y4,y1],[yw,y3,y2,y0,y4,y1,ye],[yj,yw,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,y9Q,y6],[y6A,y3,y2,y0,y4,y1,y6],[y3,y2,y1u,y0,y4,y1,y6,ye],[y4j,y2,y0,y4,y1,y6,yo],[y2b,y2,y0,y4,y1,y6,yo],[y2b,y2,y0,y4,y1,y6],[y3,y4k,y0,y4,y1,y6,yo],[y0j,y3,y2,y0,y4,y1,y6],[y0j,y3,y0,y4,y1,y6,yo],[y0j,y3,y0,y4,y1,y6],[yD,y3,y2,y4,y1,y6,yo],[y0v,y3,y2,y0,y1,y6,yo],[y3,y2,y0,y4,y1,yo,ye],[yj,y3,y2,y0,y4,y1,yo],[y0K,y3,y2,y0,y4,y1,y6],[y3,y2,y9R,y0,y4,y1,y6],[yD,y3,y2,y0,y4,y1,y1n,y6],[y3,y2,y0,y4,y1,y1n,y6],[yD,y3,y2,y3f,y0,y4,y1,y6],[y3,y2,y3f,y0,y4,y1,y6],[yD,y3,y2,y0,y4,y1,y6,ye],[yD,y3,y2,y0,y4,y1,ye],[yj,yD,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,y47,y6],[y3,y2,y0,y4,y1,y9S,y6],[y9T,y3,y2,y0,y4,y1,y6,ye],[y3g,y3,y2,y0,y4,y1,y6,ye],[y2t,y3,y2,y0,y4,y1,y6],[y3,y2,y4l,y0,y4,y1,y6,ye],[y29,y3,y2,y0,y4,y1,y6,ye],[y29,y3,y2,y0,y4,y1,y6],[yu,y3,y2,y0,y1,y6,ye],[yj,y3,y2,y0,y4,y6,ye],[yj,y3,y25,y2,y0,y4,y1,y6],[yj,y2w,y3,y2,y0,y4,y1,y6],[yj,y3,yl,y0,y4,y1,y6],[y3,y2,yl,y0,y4,y1,y6],[y3,yl,y0,y4,y1,y6],[yj,y3,y1I,y0,y4,y1,y6],[yj,y3,y2,y0,y19,y4,y1,y6],[y3,y2,y0,y19,y4,y1,y6],[yj,y3,y2,y26,y0,y4,y1,y6],[yj,y3,y2,y0,y2a,y1,y6],[yu,y3,y2,y0,y4,y1,y5,y4w],[y9U,y3,y2,y0,y4,y1,y5,yh],[y3,y2,y3t,y4,y1,y5,yh],[y4h,y3,y2,y4,y1,y5,yh],[y3,y2,y0,y4,y9V,y1,y5,yh],[y3w,y3,y2,y0,y4,y1,y5,ye],[y3,y2,y3t,y4,y1,y5],[y3j,y3,y2,y0,y4,y1,y5,yh],[y3,y2,y0,y4,y9W,y1,y5],[y3,y2,y2I,y4,y1,y5,y2c],[y3,y2,y2I,y0,y4,y1,y5,ye],[y4m,y2,y0,y4,y1,y5,yh],[y4c,y3,y0,y4,y1,y5,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15:LN true stop_T 7 stop_d_7_15:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 1754 68 [0x3010e1d10e02030e1fd2f30e01005010f980e4404fd3c10e1fd38404403e3a131313e0003130103fd0666600365330133220034013216fd38533b4fd3c4fc800,0x130e73204fd3c50e110e1db040e05040101300b4fc90e1c50e13020e0b20e010e140011b40e0fd25e0e440e080e0522442263b424466966996996e1fd25f6644,0x16119556fd386699fd3c651e0215515655fd3c75225525525352fd3c55569565e0fd2605e065e0fd3870bc00b40e4fd0ab0e0b40b4f990b40e0fd2610e1fd29b,0xe24990e08055010e1509550f0c00500d700fd3c40e7daf730da0e0fd2620e52e13131665510102e032046546540414064f062e15e040301030e23020e440520,0x20e320060e0205f0bfd0c8fd3a553e51994993fd3cb3393fd3cc343e14433b93b94e033443e02e133c699491313193fd3cd2423e0442e24e0334221efc123232,0x3231e2fd38a1124e13e5fd3cb1313166464663fd066343e1443363fd3ce4e03344301030e03010010e020e35013006906030e1fd2630e0fd0b50e15050e13009,0xe046313e5fd3cc3e1fd3cd353e14433fd0b53fd3cf44030443090303060fd0b500fd3d00e35053e10fd0b5f9a30fd0b5043034350360034053430fd0b50e0fd3,0x8b3e004fd3d105fd3d23e053313e35e133543353fd0be45532292242e032312e23b92e24963fd3ce3393fd3cf2e0323fd0be4e033422fd160f20f35f1bbc4f52,0x4422b4b44b44004fd3d14b4f0b42424e0f1b4f1b404c504e2620224fd3d3fd3d4442243324e2fd161f32f36fd0bcd74c644fd265fd0bc4004fd3d25544fd0bc4,0xfd38cfd0bc40031131001233004f39fd3322401335420fd162fbef74f39fd266f394fd3c63344f394fd38d3344300190e130e1501030e65010e13003305fd3d5,0x5f0b2f9cfd0cf3131fd267fd0cf5510104fd3c73303234404140db4db3e15e0402403f0b550130f4e0e73020e54005630e130e05fd0c94fd3a855bcbc0044b2b,0x200fd3d7fd0c9f9df0b22fd268f0b5e1f0bf0b22f0bfd375f0bfd3d95e16202255fd3da552552533255f0b5d70054550550fca5e5fd38ffd390fa0030010e350,0x20030e1fd3920010e1b1050e25fd0d00050103e3a1313193991310103fd3db0e1534403130232330302445323f52b8bc01f52443b6fd0d1fd3dcfd3ddb8fd1e6,0x4bc3f50414fd3defd0ce01030e03020010e0f780e35010b4fd1e50b40e0fd26f0e25b450e054f0b3442fd3dffd0c9f0b02434fd3e0fd0c831131001330fd0723,0x43034023e1939e33fd0d23434fd0d2fd37633fd3e1fd1e6b4b44484e0b841fd3bd4b644fd3de4b448b44484fd3d9fd3df44fd3e044db4e1fd3b14455fd3e25,0xe3c5541fd1e75545e145e14fd3b154513fd3e31215c6554fd397135fd3e493f5cfd3e55045fd3985fd3e35fd3e45515fd3e65fd3e7055fd3e8550d154fd3e200,0xfd1e8554550045e14fd399550505da00da3001fd1e90e0da0da0e1fd2700e0d10e150502030e1fd0990e010e15010fd3d350e1fd39a0550fd3e900fd3eafb8fd,0x16ffd188fc20d1fd1ead10d104405445fd3eb0fd3ec0e0fd3ed00d10e150500d1fd02a0044054fd3d445fd3da0d10d100d1fd393fd39b5d1fd0ca04fd3e20fd0,0xcb5511955d15956155fd3ee55115455fd1eb5545e145e14fd39c5e145fd3e695323fd0cc540fd39d3e01313310109e13e0453032003405320fd0ccfd39433fd3,0xe7632526455fd39e32235e0fd3e85e0fd3ee23325515455c5c65545e145e14d95e1451fb54fd1ff24ba1304412e21218e0218182e3fd3aa21fd3ef182282e182,0xe81218e021818fd3ab21fd3f0182282e1818421403fd3effd3f04b2d71e221ef212e51e72e24ba0105f5504400130e5320b450e85012232332e03fd3f12e034b,0x2fd0d22e112124b442141b42e342141fd3f32242e14550e04083e94304080303e000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16:List (List Nat):=[[yu,y3,y2,y0,y4,y1,y5,y2c],[y3m,y3,y2,y0,y4,y1,y5,yh],[y4x,y1f,y3,y2,y4,y1,y5],[y4x,yu,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y6B,y1,y5,yh],[y1f,y3,y2,y0,y4,y1,y5,ye],[y3,y2,y0,y4,y6B,y1,y5],[yu,y3,y4i,y2,y0,y4,y1,y5],[y3,y2,y4d,y0,y4,y1,y5],[yu,y3,y2,y0,y67,y4,y1,y5],[yu,y3,y2,y68,y0,y4,y1,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_7_16:LN true stop_T 7 stop_d_7_16:=lSF (nl:=723) (nx:=stop_x_6) (dH stop_P 127 79 [0x26b6fd3f3f5584fd32324ba2204e023fd3f1232e1f71fd326248825202402b206431318810107e03e00313e088fd0723045023028131bafd3f5fd3adf5503001,0xe0f550e1502030e7110050fd33750e05fd3ae008323b6fd3f6bafd3f7fd3af3282fd3f8bafd3b0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16)))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa (LNa stop_l_7_0 stop_l_7_1) (LNa stop_l_7_2 stop_l_7_3)) (LNa (LNa stop_l_7_4 stop_l_7_5) (LNa stop_l_7_6 stop_l_7_7))) (LNa (LNa (LNa stop_l_7_8 stop_l_7_9) (LNa stop_l_7_10 stop_l_7_11)) (LNa (LNa stop_l_7_12 stop_l_7_13) (LNa stop_l_7_14 (LNa stop_l_7_15 stop_l_7_16)))))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:1035=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y3,yb,y0,yi,y4,y1,y5],[y8,y3,yb,y0,y4,y1,y5],[y3,y2,y06,yb,y4,y1,y5],[y3,y2,y0,y0O,y4,y1,y5],[yH,y3,y2,yb,y4,y1,y5],[yH,y3,y2,y0,y4,y1,y5],[yH,y3,y2,y4,y1,y5],[y3,y2,y0,y4,yy,y1,y5],[yJ,y3,y2,y0,y4,y1,y5],[y3,y2,y1l,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y1z,y5],[y0N,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y6d],[y2x,y3,y2,y0,y4,y1,y5],[y3,y2,yb,y0,y4,y1,yf,y5],[y7,y3,y2,yb,y0,y4,y1,y5],[y3,y2,yb,y0,y4,y1,y5,y6],[y3,y2,yb,y0,y4,y1,y6],[y01,y3,y2,yb,y0,y4,y1],[y3,y2,yb,y0,y4,y1,y5,yh],[y3,y2,y0,y4F,y4,y1,y5],[y3,y2,y0,y4,yA,y1,y5],[y3,y2,y0,y4,y1,y9X,y5],[y3,y2,y9Y,y0,y4,y1,y5],[y02,y3,y2,y0,y4,y1,yf,y5],[y7,y02,y3,y2,y0,y4,y1,y5],[y02,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y0M,y5],[y3,y2,y0,y4,y0M,y5],[y0m,y3,y2,y0,y4,y1,y5],[y0m,y3,y2,y0,y4,y5],[yp,y2,y0,y4,yd,y1,y5],[yT,yp,y2,y0,y4,y1,y5],[yp,y3,y2,y4,yg,y1,y5],[yp,y3,y2,y4,y1,yk,y5],[yp,y3,y2,y0,y4,y1,yf,y5],[y7,yp,y3,y2,y0,y4,y1,y5],[yp,y3,y2,y0,y4,y1,y6],[y13,y3,y2,y0,y4,y1,y5],[y3,y2,y0,yt,y4,y1,y9,y5],[y8,y3,y2,y0,yt,y4,y1,y5],[y3,y2,y0,y4,y1k,y1,y5],[y1g,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y6f,y4,y1,y5],[y3,y2,y0,y4,y1,y4P,y5],[y1y,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y9Z],[y2y,y3,y2,y0,y4,y1,y5],[y3,y2,y0,yt,y4,y1,yf,y5],[y7,y3,y2,y0,yt,y4,y1,y5],[y3,y2,y0,yt,y4,y1,y5,y6],[y3,y2,y0,yt,y4,y1,y6],[y01,y3,y2,y0,yt,y4,y1],[y3,y2,y0,yt,y4,y1,y5,yh],[y3,y2,y3C,y0,y4,y1,y5],[y3,y2,y0,yt,y4,y1,y5],[y3,y2,y0,y4,y1Z,y1,y5],[y3,y2,y0,y4,y1,ya0,y5],[y3,y2,y0,y6g,y4,y1,y5],[ym,y3,y2,y0,y4,yc,y1,y5],[ym,y3,y2,y0,y4,y1,y9,y5],[ym,y8,y3,y2,y0,y4,y1,y5],[ym,y3,y2,y4,yg,y1,y5],[ym,y3,y2,y4,y1,yk,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 4869 62 [0x12e11212e03002120110012021212e002202023bd002020e520201e0022002202e10e2d40e032020e32b00220202031f3d07f103030f0900f057a07303b70e21,0x105051b3b3b7b31b71b30110017051b71b7f1dbdbd0b7f1e0bd00f120f230070f0907f24050f115f2a007b70077b7075b7b7500f4100f2b05f5b05f4208f250f,0xd0d351e001e121e4011001101e2021100110e210e0f1d1010121f7f01210102e002e40101010107010701120112010e21101102021001121e4011001101e2010,0x110e51010121f7f011002202e1010101010d5010fd0d601120112010e21101102021e22110021121bd011002202e11e001e3011001101e10110e210e0f1e101,0x101010107010701120112010e2110110202e0121bd112e0112e031e42e0311232e032e71e12e0b311221121e121212121e02311221e27171212112322112e0,0x32e032e51b01b012b012e41f7f12b3123112313232e21e531312121e3f7f1f7f1b1121f3e1f261f27f2812f1f2f29fd0d721001121e101101e001101e2010e31,0x1010e0f121010012101121bd0101121f5902202e10110e2112f3f01e00d5010f5a011201120102021101e0010101010112011301011070107011201170110011,0x61e101e00101101e2010e01001010e0f231010011009202e10e2110110f5d0210010311930127121701100119012121010701031010e47007101002930322010,0xfd1400701011028c70722092009202e10e2fb0fd14202f5e08021001e2011001101e5010e310e0f0901e0010011002e002121bd0101121f5f2e10e2101010101,0x10110710202120112014301e00301077a0307122034302010fb10701011220fb2470210012121011001140121211010e3707007f241010092004202e10e24f60,0x2fd14804021001e2011001101e5010e310e0f111010011011002202e3121bd0101121f810e2110110101010102020c701010f82121221e122112e03112e5112,0xe0711272e07221e42121e2212121121e02121e27515f2a12712212212e5141812f6112e1fd14c2e010e010610110e110e3f410010e1f2c06fd0d800b0f3e0e87,0x1007001b20400320e9f2d0201010e3700100100703020e280210e010610e010e1f2b06fd0d900b0f260e6ba080e38f2e001e321ea21e1510101e00105fd150,0x12f56112f271e121e02fb014112b201e02f6101e05701e0570112e518010122120fb3020f2d05001e001e461e101e00101101e101e00b0110e01001010e0f5b1,0x1010fb4116f5601e0b0f280101011f3f01011b50fd142010f60011fd153011f8301011009202925010e0f2e1120f84051e200112010112e212102201e001e421,0xe10110011001e002110e310e0f42112fd0db01e02f1f01010101010f5e010fd1480101100220e2282e612132e08558f25001810108fd15622fd0dc2e0f292b82,0xf5d28242e0b22e0fd14c22870212470212e3fb320f2d080202e0001e531e5bd1efc131e223232e11e6b91e0b91e021e031e923321001161e101e1001e2010110,0x1e2010e01001010101010e11010013101021e10303603e10110e211af8501e00fb6010fd1590102110a110a031001e2011001e1001e201e3010e410010101010,0x110100110033403021e103e20e21010101011011031040302110a1e00101101e2011a1e1011001e101e1010101011010e410011010011301120101010101301e,0xac701e02b20110033b903e20e2110110803010e01010e7300100300101010010610110e7320e9bc0200300100100301010e0f620e0103020e2802010e01010e,0x61010010610e48f43001e001106110a1101011f8501011b50a010c4010a110c61e101e261e101e00101101e2010e010010e11010011003605363010e0f431130,0xfb7053232e2323233a223322c4c433aa213321c42e23326e34b346b3b3614b341b3bd2442232322332233223321332e1664f8646fd15efd15f614f2241fd160f,0x3a24fd16142a2e24a4a2e14a4a223232e232323a232c42e23326e2b36b32a62232323232e16fd1626fd1632afd16462a2aa203210133010b30bd01013fb83032,0xb32b3010f220f3a01022028a0a223002e2023003223302e3030e360b3060b3206003200233fb8fd16622b3032e1060fb9060fd1680af6302a028a0a2232236b3,0xb3623fd16632b36fd16afd16b62aa23232e23232e33326e12a6223232e2af8762a12e0121e22e0121b52ec1121121e32116161612121226f8822122121e02e1f,0xd16e2e613216161262fd16f12e1f891212e01212e511d412112e0f6412e011b012122312e012e0a12e0121e12e012e1c4c42e71121121e2d41d4121212b02212,0xe0fd1722e71b01b012b012e43313321311332131b51e0233233223223116131e026f8813123113e01133131b023121311611611311316161312e11616136123e,0x26323e12233223323323323323323e0233fb8fd1663e022322332733232fd16e3323322322fd17233213213f44232e036e277677313b33313323326fba6f2f3e,0x2f6523f663232e133223e126bc160fd0d8061cb11066f22660b5064f86460fb920264f2224260f45664fd0df46b2b266166166bcb03bc3131b02bcbc116e1161,0x6e0fba623f8a32623bc6161f306f3066112bcbc2022fbb6f6706f3a622b6331b012316612f463e0622f306112b6b626b0160fd0d9061d611066f3a660b506fd1,0x5efd15f660fd168ba6b6fd0e166bac966166166b6b0b6b0116e1f2f6b661f30166b6f316626b0116e0f5626161c11e26e0dc26161b526e0fd161fd16426e0f63,0xf8726e0dcdc26e0f8bfbc116161e06261e126fd16f16123a131b03a131b01131121161161616161613626123f6626323fbd26316616f312e0f68fd183c5f8c01,0xe001e001102110311010101010b9010b90102110b91e00101e061e1011001101e203110010e01010e0f201010011003202e10e2110110802161e60101e0f321f,0x3271992323011001401fd0d6b910110b91e05141e8b1b12b1b121e1f321233201b91e0011fd0d61b91e32b1b121e061e2b711bd0101f201e0f3211b117199011,0x1fd0d6051b11e2b1b11e321efd0bd1e4fbe1ea212e51ebd51e0fd1881e021e02112e11ee21e031e3b91e0b91e021e0b91e561ef3131e023232e11e72b9b921,0x12b9121b903113301011001130121211010010fd0d6010b90e510100233220303200332032e1010fd1890b901011028b90b9220e2b9fd18a02b908021ef30f,0xa11ef10bd1e4fd18c1e52e11212e11ef10b912e1121e0211331e13311b9fd0d64b911223e12211b9fbf4b91e2224b94b9221e12b912b91e2311311212113121e,0x241fd0d6141213212332332e1141f8d14fd18f12b924421ef70f181efa02e5121ef102e11b91e2b9121221e122112e0b9112e5112e0b9112b92e0b9221e42212,0x21e2212121121e02121e241b1121212212e7141fd19012f6912e1f472e0161e60101e5bc123230110014010b91e14b9101b2141e1f1a1f1a1e12f48f4921e523,0x3201b91e0011f6a1b9f1a1e02c7c72161e201011b01011001f8d0ba1fd19011f1a1e0f6bf4a1e021efa0212e51e1b914112b21e12f691e15b91e14b91e1f6b1e,0x122122fd199fd0762c7f48c7f6c1e561efe1b01e2232323231e6fd18a1e0fd18f1e0f6d1e0fc01e4f4a112fc1f8efd076fd19f1e52e1121e221212e11e321ef2,0x121e22e11e6b91e0b91e32e6121b9228b1e021b11b12e5b82b928242e0b22e0f47228b912124b9121fd19921f481f4b22c72e1c7120021220102112212120110,0x120212103211021120e370e0fc210101e0012e0f7f0201020b00107020702e002e002022002202e10e22b002202021e321efa121e22e51e6b91e0b91e021e02,0x1e92e11e1221212121121221122112121212112121e322112d41d41d4121212e0121e12ea321b01b012b02f8f12e1fd1a32e0fd1a42ef1112e012e5b0e1744d4,0x212e012d42ee12e5b044b0212e012b022b02e132eb002e402212201022002e102e2020010d401020e5202002e1d52e0010220022fc32202e2010b0020102302e,0x1c702e1b20e22b00220202611001e001101e02023031e00b0dd05b0dd561edf6e6171e2321e076dd611f3711ddf901e0fd1a91fc41dd12661001e00d47004403,0x732023032d42544561163131e171fa27fa27d4977d492d42323737b1fc5f331fd1a91fc6f34b111b1b12b1b123032d42373202661b70fc20b71bd110d4700d47,0x5b1753113fa27273e0d4221fc7fc41e02b1b12b7b761161b7f7f1b7f6e71fa217b177d4977d497b1f6ff4cf91b1e02331231e0223121e23223b53232e21e321,0x123311311331312121e0711b011311317171312e11b01b013b0123e2b0323e12233223e023232323322322fc333213223d52e132323232322322332132132e19,0x79b0977977313f7f331332332b0f92b0f933e2fd1b623f943232e133223e12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yz,ym,y3,y2,y4,y1,y5],[ym,y3,y2,y0,y4,y1,yf,y5],[y7,ym,y3,y2,y0,y4,y1,y5],[ym,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y07,y5],[y3,y16,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y2z],[ya,y2,y0,y4,yd,y1,y5],[y0U,ya,y2,y0,y4,y1,y5],[ya,y0c,y2,y0,y4,y1,y5],[ya,yT,y2,y0,y4,y1,y5],[ya,y3,y2,y0,y4,y1,yf,y5],[y7,ya,y3,y2,y0,y4,y1,y5],[ya,y3,y2,y0,y4,y1,y5,y6],[ya,y3,y2,y0,y4,y1,y6],[y01,ya,y3,y2,y0,y4,y1],[ya,y3,y2,y0,y4,y1,y5,yh],[y0k,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yd,y1,y9,y5],[y8,y3,y2,y0,y4,yd,y1,y5],[y3,y2,y0,yd,yg,y1,y5],[y0a,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yd,y1,yk,y5],[yB,y3,y2,y0,y4,yd,y1,y5],[y3,y2,y0,yd,y1,y5,y6],[y3,y2,y0,yd,y1,y6],[y3,y2,y0,y4,yx,yd,y1,y5],[y3,y2,y0,y4,yx,y1,y5],[y3,y2,y0,y4,y1,y4v,y5],[y03,y3,y2,y0,y4,yd,y1,y5],[y03,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y3v],[y6h,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yd,y1,y5,yh],[y3,y2,y2W,y0,y4,y1,y5],[y3,y2,y0,ya1,y4,y1,y5],[y3,y2,y0,y4,y1,ya2,y5],[y3,y2,y0,y4,ya3,y1,y5],[y0U,y3,y2,y0,y4,y1,y9,y5],[y0U,y8,y3,y2,y0,y4,y1,y5],[y3,y2,y4o,y0,y4,y1,y5],[y3,y2,y0,y2B,y4,y1,y5],[y3,y2,y0,y4,y1b,y1,y5],[y0c,y2,y0,y4,y1,yZ,y5],[y0c,y3,y2,y0,y4,yc,y1,y5],[y0c,y3,y2,y0,y4,y1,y9,y5],[y8,y0c,y3,y2,y0,y4,y1,y5],[y0c,y3,y2,y0,y4,y1,yf,y5],[y7,y0c,y3,y2,y0,y4,y1,y5],[y0c,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,yZ,y9,y5],[y8,y3,y2,y0,y4,y1,yZ,y5],[y3E,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yZ,yk,y5],[y3,y2,y0,y4,yZ,yk,y5],[yB,y3,y2,y0,y4,y1,yZ,y5],[yB,y3,y2,y0,y4,yZ,y5],[y4Q,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yZ,yf,y5],[y7,y3,y2,y0,y4,y1,yZ,y5],[y12,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yZ,y5,y6],[y3,y2,y0,y4,y1,yZ,y6],[y01,y3,y2,y0,y4,y1,yZ]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 4114 118 [0x2e21212212e0122b02e232ef00b92ef606e2d46d42e16b06b022b02e4661001e00b0bc00440303242343202b244b261163131e0f37b0fc5f6f1fd1a91fd1b8b0,0xb0f92b023fd1b932b023bcbc1b01f4db0f4db0bc112bcbc2033b022022b63e01131fd1bbfc412f953e0b022f4dbc112b6b62661001e00b0b000b0b60bab0b6ba,0x611611f33f4cb0b0f93b0b6b01f4d1b0b0b6f70b0b0266112b03a1e422b0f8f3b0121b53a2b03c42b03a2b03c62b01e1261e1611211231313131e0311211f901,0x1b01f341f911fd1be1fd1bf13b02b0123f942b0323f962b031b0b01b0f702e0f97fd1c2fd078fa31e1231231e23311311fd0e43e01133113fa1212113121e247,0x177113b33311373bd13121321223223223322332e1141f721133113f3a13fd1c51231e02332e03e1220311330110012121011001130121210107030102330322,0x10f220301011023303221010e47007101003200232202e10e23f9802303021e1221221e2212122112112e11122112f1812121e24171271221123112212212ef,0x141fc812fc91221123112e1f992e3323221e621edb51efe021e6212e51e72f731e2f9a1e221e12e11ea31e231e221e731ef0123232e11e723323e01e12331e,0x2331b93121213733123e1213f9b331e122332213121e27171312132123232e11f351f3613f7412323321e1fa11e721e4fd0e41ee21e931e42f181ef202e71e72,0xe11e000116011004101011431e103141b21e2611f3511f9c31e2fd02e1e623231e0f4e1f4e1e12f75f9d2011fca130131e0f4f131e62332f4e1e02fd07afd07a,0x21e00011601100f72101fc81ba1e2611f361ba1e1f4e1e0fcbf9e1e621e23131e12fc91e12b21e1331e1331e22112113112f181e3331ec2e51fcb1e122122f9f,0xfd07b2fd07af75fd07afd1d91ec61e8fd1c51e0f981e0dc1e0fd1da1e961e1f731e2f741e2fcc1ef80232323231e2f9e112fcdfcefd07bfcf1e02121e021e52e,0x11212e11ea21e831e031e921e431ef202e11e12e03232e032323232e0f992e0b2121233121233232e2332e0f182e03312121bbe021bb1bb2e3f9f21f751fd1df,0x22fd07a2e1fd07a01e001e001102110311010101010fd1e0010fa00102110bb1e00101e061e1011001101e30102001010e0fd1e201010bb11001710107202e10,0xe211bbfd1e301e00802611010e01e3b30101fd1e21e0f501f50716117e023231e6bbfd1e51101401fd1e6fd1e710110fa01e05141e0bbbb2bbbb21e2fd1e81af,0x50123321e101fd1e01e0011fd1e91fd1ea112bbbb211611010e01b71e001f1211b301f5011bb1716117e01e2bbfd1eb1101fd1ec051bb1bbbb1e12e0f8812212,0x12e1312212212121211212112117131317171212e1112e01e02e73a12212212121213e12e9121b5112e0112e031e42e0311232e032e71e1221121121e1212121,0x21e021121e271712121232212232e61b01b012b012e5fd16e2e032e43a121216227e01313173fd1ed2e1b32e132e032332131b0b02fd1ee22fd1ef24223fd1f0,0x1212331212e91e032a1731321b03102321101132fd1f12e6020e0226020772e432232b02fd1f22202fd1f302e11e122121212e01212211221122a12212121211,0x211bb1bb1bb112bb11221bb1bb2112ef20fd1f41212e11122112b222b2b212212e1fd1f52f0322fd1f6fd1f7f03fd1f81e42fd16f121f731b5b5a1a1af161c61,0xfd1f91f511211f3f11fd1e31fd1e51fd1eb1fd1fa1fd1fb21122fd1ee2fd1f22fd1fc2fd1fdfd1fefd1ff1fd2001c4f16f161c61b2fd201fd202f03fd2032110,0x101e1001e4010212e21121e62fd1fe11fd2041d2112e11e0fd20410121212210012f89121f9a01100311fb5301011fb50121211010e310fd205010fd1e00e110,0x100b02002fd206322030fd1ef202e1010a010300f0800f080f08f08fd1f4fd1ff0f082f08011028c70c52208fd2070fd0e621ef122e1121e22e21ebd212e1121,0xe021e4fd2081fd2091e12e11e1fd2041f08112e21ea2121121e22fd20011fd2041e3212122431e1d7311fd20afd20bfd20cfd20d4fa01fd20e1b322fd20f3432,0x211d2a431e2224fd2104fd211221e12121e2d71141121211d4121e241fd1ec14121b021242fd1f32e114d21d2d214d212d224fd2124fd0e721ef322e7121e221,0xea2e11c71e2fd213121221e122112e0bb112e5112e03112c52e0fd211221e42121e2212121121e02121e241bb121212212e5141fd0e812fd0e812e1fd2142e3b,0x82e4121b4228bbe021bb1bb2e932c32fd1f5221c31c328fd207224fd2122e0b22e0fd214228fd21512124fd21112122f032e1f0311001e10101e161e10110011,0x1e101e003110e01010010e0fd21611010312011301010101010701070112011701011003603e10e21101108031e331e5a1efc131e423232e11e6b91e0b91e02,0x1e031e923321ef82b033433121e23e21ef30313443121e0a1e00011b01e1011001e20101e101e2010e310101010e11010011001131201033b003e20101010100,0x100101101101301e0ac701e02b208030010016171e001401731011031e051416101101e4fa41fa49923231e7f0ef0e2f0ef0e21031e17310100110fd216011b3,0x6171e001705171e3713fa4123321e32d8d8211610110171e0fa411d81991e1d8d813003133010311371317011001303131033103130e370e0fa510109203e002,0x10fd2190701070b30101320a570203b9003b903e10e25fd21a03a0803323223322323e1a2133213323232232e4332313e013b9979b0979723323e023232b932,0x332e1313e0b9313b9332e01223e122b0fd21bb0fd21c23fd21d323233210013a131f9b03113003113301013031311010e0fd21e00f08010fd219010fd21f0e11,0x10033b0030233b020303b003e10330f080e0fd2200af08afd2210a3a0f080b2010102aa0a320a030e23020e211c4e103021010e610101010032003202b911b9,0x2e20e210104fd22202a3e004022121010e27060e0fd21e0e0100100fd2190030010e0805be1100110e89010010e28fd2230e31010040e27060e5104057710e03,0x10e39020030e7802080e0300b3001001001d500330e03020e4802070e0fa50e0b307060e480507e010e070e5890e280040e2fd21b060e51040b2bcf3510e11,0x30e7320e0f080e6bc0200300b5001001001d500330e23020e28020b60e2fd21c060e0fd2200e0b50e080bab6f3610e78fd224003c4c4010fd21a0a01063fd21d,0xa36010af08fd2210a0a1b50110aaf160c6afd22510013a131f7401a10a11fd2223c40131311010e0fd22300f080e1101003b0003b00b03b030f080e0fd2243e,0xfd2260fd2271010e014a1e5411b30101fd228144761172323110101e441e04414a1011031e0514124421e14123321e371724421e0010e01b71e041e001f091,0x1b3041776117110101e071bbbb51bb101e001e001102110311010101010bd01030102110bb1e00101e3011001101e30102001010e0fd22801010bb1100110077,0x2072e10e2110110802e132e43a12121944762271313173fd2292e13322b32e1323b044b0b822b0131b04232e53a1212331212ef9032ea9b09b02e273e32ef003,0x2e53e122b02e23a2eb1121731321b0312232b92e202202009797602022332e3b0e1020b0b0232ec3e12323e1232efa09b09b02e272ef60b02e61e122112e031e,0x42e0311232e032e71e121121e321212121e021121e271712121232212232e61b01b012b012e31010e010a1e001e30101e14b0611b023231e0401b51011fd22a1,0x41141e10a1e143101414124421e5233241e0d21d224421010e01e0010b0b0611b01411010114fd22b11b61ba1fd22c1ef0021e031e3b51e031e021e0fd22d1ef,0xa12b02b02e111fd22a1e3fd22efd22f1e12fd230fd0ea21e041ef802e0112e61411b51e1fd22e1e122123124424e112b21e12fd2311e15fd2321e14fd22d1ef3,0xfd2221ef7124b02b0b0161e2b0242b01e2fd22b1e0b51e4fd22f1121c414e11fd2331e0fd2341e72e11212e1121e221eba1efd02e3121e221ea31]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y3,y2,y0,y4,y1,yZ,y5,yh],[y3,y2,y0,y4,y1,y5,y4w],[y3h,y3,y2,y0,y4,y1,y5],[y3,y2,y0C,y0,y4,y1,y5],[y3,y0C,y0,y4,y1,y5],[y3,y2,y0,y2C,y4,y1,y5],[y3,y2,y0,y4,y0G,y1,y5],[y3,y2,y0,y4,y1,yZ,y5],[yW,y3,y2,y0,y4,yc,y1,y5],[yW,y3,y2,y0,y4,y1,y9,y5],[yW,y8,y3,y2,y0,y4,y1,y5],[yW,y3,y2,y0,y4,y1,yf,y5],[yW,y7,y3,y2,y0,y4,y1,y5],[yW,y3,y2,y0,y4,y1,y6],[y3,y2,y6k,y0,y4,y1,y5],[y3,y2,y0,y0g,y4,y1,y5],[y3,y2,y0g,y4,y1,y5],[y0B,y3,y2,y4,y1,y5],[y3,y2,y0,y4,y4p,y1,y5],[yT,y3,y2,y0,y4,y1,y9,y5],[y8,yT,y3,y2,y0,y4,y1,y5],[yT,y3,y2,y0,y4,y1,yk,y5],[yT,y3,y2,y0,y4,yk,y5],[yB,yT,y3,y2,y0,y4,y1,y5],[yB,yT,y3,y2,y0,y4,y5],[yT,y3,y2,y0,y4,y1,yf,y5],[y7,yT,y3,y2,y0,y4,y1,y5],[yT,y3,y2,y0,y4,y1,y5,y6],[yT,y3,y2,y0,y4,y1,y6],[y01,yT,y3,y2,y0,y4,y1],[yT,y3,y2,y0,y4,y1,y5,yh],[y3,y2,y0,y4,y1,y9,y5,y1v],[y8,y3,y2,y0,y4,y1,y5,y1v],[y3,y2,y0,y4,y1,y1v,yq],[y3,y2,y0,y4,y1,yf,y5,y1v],[y7,y3,y2,y0,y4,y1,y5,y1v],[y3,y2,y0,y4,y1,y1v,y6],[y3,y2,y0,y4,y1i,y1,y5],[y3,y2,y0,y4,y1,y0q,y5],[y4q,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y4r],[y3,y2,y0,yi,y4,y1,yf,y5],[y7,y3,y2,y0,yi,y4,y1,y5],[y3,y2,y0,yi,y4,y1,y5,y6],[y3,y2,y0,yi,y4,y1,y6],[y01,y3,y2,y0,yi,y4,y1],[y3,y2,y0,yi,y4,y1,y5,yh],[y0e,y3,y2,y0,y4,y1,y5],[y8,y3,y0,y4,yc,y1,y5],[y3,y2,y0,yc,yg,y1,y5],[y1O,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yc,y1,yk,y5],[yB,y3,y2,y0,y4,yc,y1,y5],[y3,y2,y0,y4,yc,y1,y5,yq],[y3,y2,y0,yc,y1,yf,y5],[y3,y2,y0,yc,y1,y5,y6],[y3,y2,y0,yc,y1,y6],[y3,y2,y0,y4,y28,y1,y5],[y3,y2,y0,y4,yc,y1,y0D,y5],[y3,y2,y0,y4,y1,y0D,y5],[y6m,y3,y2,y0,y4,y1,y5],[yE,y3,y2,y0,y4,yc,y1,y5],[yE,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yc,y1,y5,yR]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 4548 51 [0x242e44a121214bbb422842141bb2e9b822fd23042141fd23532e042e2b22e0fd0eb224b2121233121241ef322e7121e221ef002e1131121221e122112e0bb112,0xe5112e0fd22d112b22e03221e42121e2212121121e02121e241bb121212212e5141fd22c12fd23112e1fd0eb2e0130703173301031131310110013031310331b,0x903130b9070fd236070de070fa6070f05130a17039203e002010fd23807010101070bd320a570203b9003b903e10e25fd23903a080337373e2a3de3a3c43e1b9,0x33b97fd23a7de7fd23b7f053a73b93b93b93b93e2defd23cdefd23d3afd23ede3a3aa3323223223233213321323232232e4332313e013b9979b0979723323e02,0x3232332b932e1313e0b9312e013b933223e122b0fd23fb0fd24023fd24132323321e131311311313311331131313131131b01e3fd242fd23811fd243fd2441fd,0x2451fd2461a13133b013b0233b0233b03b03e51d2fd2471d2d21ad2afd2481a3a1e1d2e0b532ae1323aa31eba1ef512e3121e22e21ef10312e1121e0211001dd,0xfd23601e067dd601101e0dd0fd2383031e25dddd51e101101e4fd249911321e0f3811ddfd24b1e041fa7141200140fa6041b347460fd245401e30130344b354,0x4501103431314fd08b1414744923234fd24d141fd24e4f0e114424421e000170f05071b367760fd24670115d87531134423321fd24ffa71e0244277011077fd2,0x4971414e099f76fa8f77d8e000140fd23c041cb4fd23f4604d2fd247440b51e001e134340b54e101103031310fd0c0f38d24f76141fd253232314d214b644bc1,0x124421e0001b60fd23d0b61d66fd240b660d2b6011bab6b6ba31131fd254fa712332441124420110fd24dfa81414d24fd2554b63c4a119c4fd239fd23e3c41c4,0x1c1363fd2413c43611c4c4d2fd2483c41c41b51e03c44f163c64fd2561e13131e0a11a3c41e1d33131131911fd24b11d2141f77141fd25713b01b0343b03431d,0x241d2fd2553e04e110101e10101e1d41e1011001101e101e0010010e01010e0fd25810101103110201010101010b30103110bb110201100772072e10e2110110,0x8021e12e0f641122112e11122112fa11e121212121e0231122112311221e271712121e22322112e032e032e5112322112e032e032e51b01b012b012e31e12f64,0x121fd2591e13131212113121e2fd25a1f781b112132123232e11fd25c1fd25d1fd25efd25f12fd2602fd261fd0ec22112162116212b3b32b3b32e11e5b91b912,0x121e3b31b31bb121fd2621fd2631fd264fd26512fd2662fd267fd0ed210011b01e101e00101e20101101e2010e01001010101010e110100110011312010b0202,0xe1011010e0fd268011011010b2010301e0cfcf01e02b20fd26902010e37fd25a006b30e57004f19005f00d41001010010e37020030e7802080e0100a00300100,0x11001a0e03020e4802010e0fd2580e0b3007f78006b30e58fd0f1005cc01d41001010e5170e2802e07262e032e0b32b02b82323b92e0faf2e0322fd1722e4323,0xc41212197971310103fd26a20220300b0e1030b0b02ed72e8b32e332ef603c42ea9b09b03e32e732e13e122b02e400100a0030010011002a0e220e4202020e32,0x3002b30e52fd0f3002322020220e320320e52020032a020202e002320e12320e2202e100702002e002e00e22202e0002e402202e2020e2202002202e102b0022,0x10e3b0fd25c006fd2620e5f08004cf00b2b2b0100100110e6b000320e9fd26b0200100a0030010011001a0e23020e2802010e3b0fd25d006fd2630e0fd2680e,0xb50e18fd0f400bac9b010010e0b00e38fa9001e52fd25e112fd2641121e0211301e02cf01e02b201e04cf01e05fd26d21e341e801010102e718010122120f79,0x20fd26b0fd26f001e00101010101e0b0fd25f01e06fd265011c401011c40101a01e0cfcf01e0fd270fd27110011b01e101e00101e2d31e2010e010010e11010,0x1100b0b020b02b02b0010e0fa91120fd2720fd27301121fd274121b201e30012e112102201e00101010101e02fd26001e02fd266010101010131001121e1011,0x1e2a1010e711002e0020e12e08282e0fd2612e0fd2672fd2692b8232e0c72e0b22332e242e0121880010102e5f7920fd26b080202e0001e251e44141010472,0x3234761171e50101e0440104244241301e201341e24123321e324420131e0011d8131e051e2b71e041141101f1111b307e161171e10101b4b4010d8712eff09b,0x9b094472e232ef50b044b02e232232e532e4a2e21e241ea01023234b2611bc1e0414110101e0010424420131e001141341e6233241e024420131e0011b6131b,0xa1e4010b0b0611b0141e04fd275110101010b6b61ef60a1ef112323161e2b02332331e2fd2751e7a1121a1e2a4e111aa1e1c61e0001313101103301031101303,0x1311010e3630e1101003301e003303e10630e236033060306033203e00203033003e2033003303e0a0103313fd2763e2030e773bd3030033003303e40e210301,0xfd27703fd27803306303033203e002033101330373e0010fd27903010360233033230303e3033003303e303030e53030033003303e10e23fd27a03303033002,0xe2023002302e13e0a0103213fd27b2030e62030022032003202e13e00e23f7a0230103010fd27d03f530230c703030fd27f3e00660010130060e9100320e8600,0x30060036040e9faa0201030e0fd2810e0603020060030030060e2802066001060e310e6ba060e38fd2820022313122313131311212e05510101010113e123231,0x351634332603f7a33602b235603e05603358020323220fd283030faa050010b0016313136010a1101f5110601303131e0611060660060060e110101e00360036,0x536301060601060fd278060fd27a560fd284560f7b060e0fd2823e00fd2860521121030132e303023e1603201020122121330103110110013011211020220e5,0x1e00320032001030601060306030e12232323e01318232e0550010103e12323b83f0138343203f53302b238603e046033fd28330faa080202e0001eb21e021e8,0xfd2871e0d51e021e021ef31fd2881e321e02e51e42fd2891e12e1010fd28a0fd28b06010fd28c00bf1010f5400bf1b5011050561f6e1011010f1201fd28801fd,0x249051fd091106fd28e60bf1bd00bd10fd28ffd29060fd2915fd292650b3b300bffd293fd2940bf0bf05bffd295fd2960bf5bf010f5401fd297010fd2981fd29,0x9008fd29a0fd0f551e1661671e0211261619191919116161661166116616616fd28e16161216621e26e5116b36116216161616e076e276e0fd048b1b1fd0481e,0x2fd29b1e2a1e731e8fd29c1e0fd29d1e031e021efc13e51e73e1673232b0b0dd7fd29e1dd1716b86b8e06e0fd28ffd2901610107fd29f6623236060e066fd2a0,0x6069706166b1fd2a16e044fd2a216103313107fd2a324426657b15010dd0e260e0fd2a40e0100100fd2a50030010e08053002b00e8fd2916020030060e38fd2a,0x60e320606dd3232b0b0dd7fd0f61dd1716e4fd2926610106623236565e066fd2a766b4fd2a86606970616644fd2a9264fd2aa4622121033131022fd2abb1070f,0xd2ac66100161f371100101f38001fd2ad081fd093110100b5b50cb0cb00cbfd293fd29401cb0010fd2ae101010010fd2a0600fd2af76076fd2a76801fd2b0001,0xf7c01cbb30010f7c101001108080fd2b2fd2b30fd2b481e161dd1e0211281dd15f0211b4fd0941151b4115151f0cb51c1515fd295115c1115f0211c15115fd2,0xb515516b16856b4fd2a8665f025b476571fd2b6515fab1125c1115f022b211b2b2511525f028fac8fd0995fd0995b4fd2b385fd2b91e461f901e0f3f11fd289f,0xd2231fd24b1fd2ba1fd094116161b5b51c1c11c1fd2961c1c11c1fd2bb16616fd2a16fd2a66fd2bc6fd2bd1fd2befd2bf1fd2c0fad1c1c11f02b2fd2c2fd2c3f,0xd099fd2c41001e2011001e20101101e2010e31010101001001101001100113120106606e101011b301101001fd2b00101011fd2b6fd2be01e001bf01e0c7c701,0xe02b20808100110010e7bf60100160060e3d605fd2bf0e110010e0bf1010e05050100161fd1a9101100140fd2c5301031151411010e3cb0e0f540bffd2c61010,0x6600440620302fd2c7354450e2c8fd2c805c805c80110405520f7d5fd2ca021101e00101011b50101e10311020101010101cb110fd2cb11021001e201100110,0x1e2010e3101001fd29710100110044064460010010110110404010100c8060600cb00cb0e050510010e56010010e25fd2c00e110e011010031101fd2cc30fd2c,0xdc802fd2ce303620fd2cfbf011025c70c552100161fc41011001fa7051fd09511010e6101006600fd2a2605fd2a96500f7c0bf005bffabfad0bf5bf080510011,0x10e9fd0f76010016560060e25c10e1b10e2110110e020e310]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[y3,y2,y0,y4,y1,y5,yR],[y6n,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yc,y1,y5,yh],[y10,y3,y2,y0,y4,y1,y9,y5],[y3,y2,y0,y4,y1,y9,y1z,y5],[ya4,y3,y2,y0,y4,y1,y9,y5],[y0P,y3,y2,y0,y4,y1,y9,y5],[y0P,y3,y2,y0,y4,y1,y5],[y8,y3,y0,y4,y1,y9,y5],[y3,y2,y0,y4,yg,y1,y9,y5],[y3,y2,y0,y4,y1,y9,yk,y5],[y3,y2,y0,y4,y9,yk,y5],[yB,y3,y2,y0,y4,y1,y9,y5],[yB,y3,y2,y0,y4,y9,y5],[y3,y2,y0,y4,y1,y9,y0q,y5],[yY,y3,y2,y0,y4,y1,y9,y5],[yY,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y9,y5,yq],[y3,y2,y0,y4,y1,y9,yf,y5],[y3,y2,y0,y4,y9,yf,y5],[y7,y3,y2,y0,y4,y1,y9,y5],[y7,y3,y2,y0,y4,y9,y5],[y3,y2,y0,y4,y1,y9,y0D,y5],[yM,y3,y2,y0,y4,y1,y9,y5],[yM,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y9,y5,y6],[y3,y2,y0,y4,y1,y9,y6],[y01,y3,y2,y0,y4,y1,y9],[y3,y2,y0,y4,y1,y9,y5,yh],[y3,y2,y0,y4,y9,y5,yh],[y3,y2,y0,y4,y1,y9,y5,y0S],[y3,y2,y0,y4,y1,y5,y0S],[y1J,y3,y2,y0,y4,y1,y9,y5],[y1J,y3,y2,y0,y4,y1,y5],[y6p,y8,y3,y2,y0,y4,y1,y5],[y8,y3,y2H,y2,y0,y4,y1,y5],[y3,y2H,y2,y0,y4,y1,y5],[y3M,y8,y3,y2,y0,y4,y1,y5],[y8,y0b,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y0h,y4,y1,y5],[y3,y2,y0,y0h,y4,y1,y5],[y4q,y8,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y00,y1,y5],[y3,y2,y0,y4,y00,y1,y5],[yE,y8,y3,y2,y0,y4,y1,y5],[y8,y3,y2,y0,y4,y1,y5,y4s],[y8,y3,y0,y4,y1,y5,yN],[y8,y3,y2,y0,y4,yg,y1,y5],[y8,y3,y2,y0,y4,y1,yk,y5],[y8,y3,y2,y0,y4,yk,y5],[yB,y8,y3,y2,y0,y4,y1,y5],[yB,y8,y3,y2,y0,y4,y5],[y8,y3,y2,y0,y4,y1,y5,yq],[y8,y3,y2,y0,y4,y1,yf,y5],[y8,y3,y2,y0,y4,yf,y5],[y7,y8,y3,y2,y0,y4,y1,y5],[y7,y8,y3,y2,y0,y4,y5],[y8,y3,y2,y0,y4,y1,y5,y6],[y8,y3,y2,y0,y4,y1,y6],[y01,y8,y3,y2,y0,y4,y1],[y8,y3,y2,y0,y4,y1,y5,yh],[y8,y3,y2,y0,y4,y5,yh],[y6q,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yN,yq]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 5009 93 [0x100161dd1011001405141dd301031e0010e3c10e0fd2981101100f0cfd2d00660044054fd2aa45f02620302b130e25c105f020b1b104fd2d105f020c70f7d0c5,0xfd2d21ef4031e021e8fd2d31e0c711f021eff0fd2991e7644654451e7544532328fd09681dd18b88b8e08558fd29a001810108fd2d4b1b12323fd2ab86768b4,0x8e0c38fac880c38fd2b308188448204fd2d1402b218104f7d14108fd2d50505e00e1100167760fd2d67004101e0544500774410fd2d73031171fd2d87fd2d899,0xb93b93fd2d9fd2da1fd2db1fd2dcfd2ddf0e11f0ef0e3f0ef0e310fd2d7010110e4f0900fd22840200760b30070fd2de0ed750e03205050500700fa607060e31,0x10505303010fd08b0e340b90030e7503050e01001171601100410173141500d4114110110fd08b1e0fd2df1fd2dffd2e07727271e7bbbb2bbbb21eb21e021e,0x8b31e031e021e021e421e9fd08b1ef00fd2e01e52e71e72e10fd2e10fd2e20fd2e30b30e2b3b30bdb3b20505b3f32fa2b30f50fa400440fd2d80f090fd2dffd2,0xe054450fd2e4b3004fd2e540fd2e6b3bd00bdfd2e7544500fd2e800fd2e900f5400fd2ea05fd2eb05fae0b3b304fd2ed0f15550f7e5fd2ef0677661713131661,0x10161fd2e46fd2e46060e06623236e11616e0064746076e0303606373544511b1b12b1b12779447323274fd2f01414fd2f164474fd2e57414b30104fd2f2604,0x90724b33234300644fd2f3b844fd2f4040fd2f54b14e7b303313102e044254456996679976679694247297449794476e577fd2e56174419764476e22b3442979,0x776449644fd2f664747fd2f764fd2f84b1b14b37b3441424e374b1401070e240e560405079030020e2fd2e60e09076020030ea80820800909010e0197700fd2f,0x907006608b107860066996079090207287986060e37fd2e66060066062002969680e2b1fd2fa08b18080300770fd2fb0010fd2fc0e5fd2f24060b3030370ee65,0xe0230505050711710010e0fd2fd7090746110662544577373700676fd2e77fd2e794749630360bdfd2fefd2ff6fd3006fd301fd302b166b1b13b1b13e11313e,0x1373e013e113fd3033e013e0bd3132323e223ef9076e27673e9b33e26fd3046fd30533fd3063e47732324774fd0f81414fd30764e0744710104923236545e04,0xfd308644fd3094b1040fd30a4e1fd30b4404470474244fd30c4422422033433022440140bc0010140e5fd2e80e1b30e1fd30d0440600fd3040440e0c80e0fd30,0xe00b50e1fd30f0e640500b500cb00100140400405100161fc510110fd2d9001014051411010e0cb00cb0bffd2e801cb0010fd31010100660600fd2fe04740754,0x4501c80010fd3110c8fd30e05c805c80b3b5b500101505004fd3120fd313501070e27060e31040501fd24d0b60010e2fd2e90e0fd2f360600fd3050e0fd30e0e,0x44fd3140e2805ba080010fd315010e010fd31670760fd30ecb01108f190f155100161f3310110fd2da00151fd09a11010e3bffd2e910100660600fd2ff5fd308,0x6501001005c8fd317fd3180c85c85050fd2db00170010e3f5400fd30d40600fd30060070e1c80e0fd2c80e5150e01505050507010e26070e2c80e010e015050f,0xd2dc0010e5fd2eafd2f60600fd30100fd3110e2fd2c800c805fd3190e1505050fd31a301e003010c80bf016203fd31b3020fd2c8cb0b50b30101520fd31c5fd3,0x1d02100161fc61011001fd24e051fd09b11010e0d600c80d60e0fd2ea101006600fd2f4605fd3096500fd30f0c8005c8fd31efd31f0c85c80fd32005bb531315,0x1415141551415e0101015b30105fd3214b1232354455445e14fd31715b55155fd31e05055f005511045fd32205fd0d05045fd31205f15552b205fd32355fd324,0x2b255fd32505f7d55fd31d05fd32600100161f34101fd1e510c80140fd2dda010c41151411010e0c100c801c1010fd2eb0bffd2eb1c1010fd327066004fd2f8,0x40fd2fa660fd27806fd302fd30654450c80c800c8fd314fd31801c8b50c8010c8fd319fd31f5c8f0001104fd3280fd0d055fd3290fd32a5fd32b0fd32c511bb1,0x15b1565f00c808f0050f00520f00025f00100161b11011001f0e0f0e301031e0010e31f80010fae0bffae06600b1b160b1620302b1300c800c8010c8010c80,0x118448323284814184454fd2ed840014b30104fd32d844823234864485458b844fd3204804084405f1904f155e042b24e0fd0fa244b204d014102200b455b4f0,0x1b1b1bb5bbf0e5f0e55bb5f0044fd09c58448b45b45e3ccfd2ed55d055d081d05415fd32e5b1f015f0155b154fd30b45f008474875e3fd32255f0054fd31258f,0xd32f5f19255fd330524b3b2b2541524f15f15f0e00bb70010e3f7e00fd32d40f0100b14560070eb50e0b105f1905fd3310e0250b400b4f01b1b1bb0bbf0e0044,0x5445f0e30103bb1b40b40e3d00e0f7e50500ccfd3320b1f010044054fd30c45f00f0120302b130e25fd32305f00010f7d010fd33304050b1b15f00fd3314115,0x10014545055050f155511055200f0e55bb545e1fd2ef0048fd0fb55b15e54545fd3305e005fd33105f0043514153515c75c55142534352515fd3345fd31d514b,0x25b341525fd331d0b455b4f0eb1b1bb5bbf0e584485445b45b45e28fd0fc545fd2ef55fd0fc55f005b1fd0fb584485445545855fd32455f0054fd0fa45f00001,0x700fa507060e31050501fd33500330e030b90e450307e10e5590e25001fd33501e0713fd2e1127721e32bbbb20010f3d01e000110f09011b361710110017051,0xbb11b71e0fd2e111bb1771e1bbbb1ef20d51ee21e021e8b31e031e021e021ef402e71e72e10030100fd258007fd336006bd0e37005fd0f1005cc001101fd09d0,0xe07020e450201d4110e5170e2501e0033101fd09dfd2e27b933b91fd337fd3381e03d8d8300170f05071b367760fd3397001705d87570f1007fd1e870077fd28,0xa71fd2e217d8799fd33afd33bfd33cd8e03773fd2e3706b30336e026fd33dfd33e6e03b1b137e3fd33f1717fd3407007fd0fd17bd0107bdfd28b76fd2e367b17,0x7b3099077b107fd34100977660157b15fd342fd343fd344b1e03eca313e013fd3453ef0073313e11373bd6e27673e8b333b33e813e0fd346313bd3e0231323,0xe226fd3476fd34833fd3493e4002010700fd34a070e36050507030e13306bd0e45030770e5590e250010fd3370e0fd33d0600bf00fd2cf0e010e05050cb0170c,0xb0e0fd28c0e2f5400b30e350760fd34b0e4fd34c0e2bf0e01050550100161fc7101100311fd34d30101fd24f051fd09f11010e0cb00bf010cb010bf0e1101006,0x6002fd34e362030fd34f605fd350650bffd2cf0bf0e0fd35105bf05bf0b30b20101025cf0f3b520fd35205001010700fd35307060e110505010fd3380e0fd33e,0x60e0fd2cf00bf0e05050d6d60e55fd3540e0fd3550e05fd35600505bb5d85e0b15f015e2805cc05c55e025d05fd0a25171d05e3405fd35750105f7e15b30b18,0xfd35855765e205050505f15085cc05150e0bb0d80b10b30e2b1b1025fd35705cc2020f7e00ccb2b2b3b1b1bb0bbd8004405445b10f110b1fd3590b1b3004b140,0xb154fd35a45ccb1bd00bdb100fd35b00fd35c05fd35d05cc00fd29800fd35e04fd35fccfd3600cc5cc0b10f7e00fd361b15b3b33113fd2e46273e06261661066,0x7330336e0112b1b1276677661716e1fd28e6616bd0106fd3621fd2e416b166060e06e5067766075765b1b13223442332b8fd34ffd2a2b86e224427e19797e0fd,0x3631717fd36477fd28f7674fd2e56417bd0107bd44606907006fd3656fd366070fd367fd368b166b1e157b159727297fd2e576299626fd34bfd3546e1b1e1697,0x9676799766796979e079797676e0766fd290676617bd9619767b16776e1977696969767fd3696b1fd36a6b1b17977b1900300bd00100201070e0fd34a0e0bd07,0xe480502030e133002bd0e480207079070e3fd2e60e08090760e5808007bdbd010209090107007197700fd36b07008b10780720290fd2e67029706bd20e28086,0x706769960790879867060700fd29107060b1670066069680b1fd36c08b1322344273e0b3226fd350fd2a96e02fd3584faf4b122022733033fd36d22b7b77e3f,0xd0ff1717fd36eb7b7fd2927646474fd35a471b7bd010b7fd36f996565e0fd370fd371fd372b1070fd373fd374b4fd375b4b10797097fd37666010bc0e0fd3470,0x600b50e0f7c0e21040b20cb01f7600170cb0e0fd2930e2fd2e800cb0e0f5400b30040fd365600760e0bf0e0fd3770e4fd378050fd37905010fd33a0fd2e8cb0f,0xd342060bf100fd35501011050510f4101cb61f6f1011001fd37a051fd0a611cb010fd05d00cbbffd2940bf0bf010fd37b01cb010fd35b1cb006600fd37c76075,0xfd370650bffd37705bf05bf0fd37dfd37e0fd37f500bf00b500100101070e0fd3530e0b307060e2805010b60e0fd348060e0fd3510e0b50e080ba0d601fa80d6,0xe3fd2e900d6080fd36660e1fd3770e08fd3800e080500b5b3b50101010fd381010fd38200d610fd38370760fd377bf08fd0f10f155010fd33b0fd2e9c80fd34,0x306010fd34c00bf1050510f2b01d661f4c1011051fd0a711d6010fd05e00bf0bf010fd35c1d6006605fd3716505bffd384fd3850bf5bf311355233251b55e0fa,0xb1e002b255cf05c552b205fd0f155cf05c555fd3865c1bb551fd0a815171c15e0fd295551514105fd35d15c10105fd29815b30b1b15fd372655765e18fd38405,0x55cc550fd3875fd38805fd0ab50fd3795fd37e05f1550e0a1101fd33ca0fd2ebc806fd344fd3490fd27a660bf1b50bf0fd356bffad010110fd3895cf0c55fd3,0x8a10f5b01c161f91101fd1eb10bf01f77051fd0a811c1010fd05f00c1bffd2960bf0bf010fd2eb01c110fd38b1c1006600fd368fd36a60fd36c5fd38c650bf0b,0xf00bffd380fd3855bfcc0fd38dfd38e0fd0ab5025cc520cc511bb10cc01cc5b1565ccbf08cc50cc031101d830faec802b130362010bf0bf0101e00f4201f8061,0xb11011001d801f80010fd06000bf0bf0010fae01f8006600b1b160b100bf00bf3223442332b8fd3528b88802b2404c5288b18d08bbd888fd0aa8171d088d0854,0xfd2ed84d004fd35f40104f7e14b308b1f018fd374867685fd37858fd38780fd3790805cc08f155e0005bb5d85fd2edd05b15f015e2cc255f15528b1b1b45f255,0xb4d0f01b1b1bb5bbd855ccb4b4fd0aa58b4b48b4d05b45fd06155fd29a5d05e0d0ccfd3605cc5cc815fd38f81d055b1f0155b4fd375b45cc8b47b48755fd3885,0x5cc5b4fd37e58fd3908ccf151eb21e021e8fd3911e0d51e021e021e421ed21ebfd3591e52e71e72e132322722723232323232232e072e0723326e27447fd35a2,0xe1123312e0323232322b1322372b2b2644fd39264fd2aa4b1b123732fd39344fd30c44b123732fd3942b12b333122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y1e,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yf,y5,yN],[y7,y3,y2,y0,y4,y1,y5,yN],[y3,y2,y0,y4,y1,yN,y6],[y3,y2,y0,y4,y1,y5,yN,yR],[y1r,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yN,yh],[y3,y2,y0,y4,y1,y5,yN,y0S],[y4t,y3,y2,y0,y4,y1,y5],[y0x,y3,y2,y0,y4,y1,y5],[yX,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y05,y1,y5],[y3,y2,y0,y4,y1,y1d,y5],[y08,y3,y2,y0,y4,y1,y5],[y2v,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,yo],[ya5,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yg,y1,y5,yh],[y3,y2,y0,ya6,y4,y1,y5],[yB,y3,y2,y0,y4,y1,y5],[y3,y2,yU,y4,y1,yk,y5],[y3,y2,yU,y0,y4,y1,yf,y5],[y7,y3,y2,yU,y0,y4,y1,y5],[y3,y2,yU,y0,y4,y1,y5,y6],[y3,y2,yU,y0,y4,y1,y6],[y01,y3,y2,yU,y0,y4,y1],[y3,y2,yU,y0,y4,y1,y5,yh],[yG,y2,y0,y4,y1,yk,y5],[yG,y2,y0,y4,y1,y5],[yP,y3,y2,y0,y4,y1,y5],[yP,y2,y0,y4,y1,yk,y5],[yP,y2,y0,y4,y1,y5],[y3,y0V,y0,y4,y1,yk,y5],[yK,y3,y2,y0,y4,y1,y5],[yK,y3,y0,y4,y1,yk,y5],[yK,y3,y0,y4,y1,y5],[yB,y3,y2,y4,y1,yk,y5],[y3,y2,y0,y4,y1,yk,yf,y5],[y7,y3,y2,y0,y4,y1,yk,y5],[yC,y3,y2,y0,y4,y1,yk,y5],[yC,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yk,y5,y6],[y3,y2,y0,y4,y1,yk,y6],[y01,y3,y2,y0,y4,y1,yk],[y3,y2,y0,y4,y1,yk,y5,yh],[y3,y2,y0,y4,y1,y5,y2c],[y3n,y3,y2,y0,y4,y1,y5],[y3,y3F,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yk,y5],[y3,y2,y0,y4,y1,y5,y3o],[yz,yB,y3,y2,y4,y1,y5],[yz,y3,y2,y0,y4,y1,yf,y5],[yz,y7,y3,y2,y0,y4,y1,y5],[yz,y3,y2,y0,y4,y1,y5,y6],[yz,y3,y2,y0,y4,y1,y6],[yz,y01,y3,y2,y0,y4,y1],[yz,y3,y2,y0,y4,y1,y5,yh],[y3,y5p,y2,y0,y4,y1,y5],[y3,y2,y1T,y0,y4,y1,y5],[yB,y3,y2,y0,y4,y1c,y1,y5],[y3,y2,y0,y4,y1c,y1,y5],[yB,y3,y2,y0,y4,y1,yf,y5],[y7,yB,y3,y2,y0,y4,y1,y5],[yB,y3,y2,y0,y4,y1,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 4657 42 [0x3321213e013b22e013e113fd3953e013e0fd3963e0fd100223e0122323223223232323232e33e0276e27672332232323232232326fd3976fd39823fd39932323,0xfd39a3230130bc0010e3fd35b00b10e1fd39b040e23204b2600fd3970ef404fd39c002b200b100f7d00fd39d00b11001030e23020e34f19002b200b100f1900c,0x500b1b60010e1fd35c0ba0e1fd3928600fd3980e24fd39e0e910100161b1101bb10bb0140b1a010c61151411010e0c100c10c10e0fd35d0b2b211c10110fd39f,0x6600440660f7a06b1fd3995474570f570e0fd39e01b10c1010f57b1fd3a05b2b20cf0fd3230c50fd3a104fd39c05fd3a25b1b5b50c11e001dd00130010e050e,0x3f0c45600b120030e1b10e0b10e9101101001b1301e003010b202016203b13020b1f020b10fd3a30b10fd1025b12b20b11e001100161b11011001bb051b11101,0xe0b100b10b10e0fd35e11011006600b1605b1b165b10e25f57b1fd3a00b15b10b1fd3a405b1b400b4ab1b1bb0bba00440b1a00ab18448b40b40e3d00d000d0f,0xd35ffd3600b2b281d00410fd3a50b1f0100440b10f530b1fd39a8474870e3fd2d100fd3a404fd39c08fd3a60c7b100c50b14b2b24b1c7c70410c5b100b130010,0xe050e3cc45b100b120030ebb10e0b1005050fd0fc00c543014103010b1b2b2020b1142034302010fd3a70b1010b1d0420b14102b100b1e20bbbb004408448b10,0xb10e3b10b100b1fd36180400b1b10044084b148b10e24fd3a108b104b10b141ec2b51e121e831e031e021e021e921e531e221ef602e51e72e103110133033023,0x301e00106020106070607025706321300313131011001303131103130e06060060e0fd362130103036003603e10e256036080330063e10630036133010b0303e,0x16030e310601060e13060036002336201033603e2010601020060060660360330266c7c706362b20803ef40a313e013fd3a83e5b8676b87647477313bd3e0137,0x3fd3a93ef10b844c23c23e0c23e163e323e223361413341664661423e0162416642613e124fd3aa463236363633b033636343b03e16336e54463443636363343,0xe3646466346436344303310133010703013e003f22036023303323003e2033003303e2030e470073030033003303e10e23df033030332322322323223223232e,0x3223e1a2133213fd3ab23326676676447237323313bd3e01373fd3ac232323232322323e0644f0423dc3232e13fd3ad3233c73e2fd3ae3e221213e013e06312,0x23e012231332e01363e063e32322322323223223232e33326e444623322323232322322364462363232332332232323e0131b1b1b4338b1e031b11b12b823e22,0x32322c331c31c38343233fd3ad332b23863e1463e12fd1052e03fd1051e221e9b91eff021e221e12e71e6b91e031e021e021e92e103210133010703013e0010f,0x220301022023303223002e20230022302e3030e4700720300320023322b32e10e23df02303023002032230023002303fd3af232fd3b02e10e96b3030fd3b1204,0xe333b3b3fd3b2fd3b302b302b30e230fd3b404fd3b502fd3b62e00402233201bc00230eb40e5df004cf00b2b260e1320e9fd3b70202030e3200b5003001003f,0xd3b800220e280201b00e560e0f3a0e0b50e18fd0f400bac960e58fd3b90021212e7151266206060602216212302622cf02622b202e04dc02e05fd3ba242e7680,0x202e20fd3bb020fd3b70fd3bc00600206212b0012e102260202b00b02b02010601062060e060060e160602660106060106df06e0dcdc06e0fd3bdfd3be062066,0xfd3b526062626060e0fd3b92e00fd3bf0fd3c02e200202e1fd3c12e0b202e4602202002022122012e102200220010601022020e62e001060201023022022fd3b,0x622020e12e8882880060602e0fd1062b8232e0c72e0b2233242e5fd3bb20fd3b7080202e0003ef50fa13e59797947477373fd3c23e273fd3c33e7fd3af3e8f0f,0x44fd3c43f0f3e2fd3c533fd3c63e1b93eb7373e2a3a3aa3c4c43e1b933b97fd29e7f0f7fd2f07fd3633b173b93b93b93b93e2f0ffd3c7f0ffd3c83afd3c9a3a3,0xaa31ec2d51e121e831e031e021e021e72f441e121e831e031e021e021ef402e51e72e23232232232323223223e1a2e2332979b0947477313fd3ca3e01373fd3c,0xb2332232322fd3b0223e22e1b044fd3cc313e013fd3cd23fd3ce3232e1332e03e1221e22fd25912f441e2313121213121e2fd2f11fd3641b112132123232e11f,0xd3cf1fd3d01fd3d1fd3d212fd3d32fd3d4fd10723ef50fd3c2313e013fd3ca3e5667667647477373bd3373e6b33e8644fd3d5313e013fd3d633fd3d73e163ea0,0x39101330330233036101070fd2a3010bd07020102570b132330703673e1073007303e16703e007070fd29f070f0d070fd2f2070bd330b15703036003603e10e2,0x5fd3d803b10803e67979774479373bd3ef50fd3c33e4fd3cb3e7fd3b13e8f0d44fd3d93f0d3e2fd3da33fd3db3e1b33eb7737337f0d7fd3dc7bd7bd737b13e3f,0xd1ed3f0d3fd2293fd26a3e1f0d3b33b33b33e2f0dfd3ddf0dfd3de3fd3dffd3e0f0d3fd3e13fd3e2fd08f30330330e63b33e0b203033003033003e003e80e370,0x73303033030e330303fd3e303e0b330303e2fbaf924b0bc4fd3c71414fd3cf3232fd2a0c24fd36514cb0104fd3dd644fd3e46040e020b332303b84c24404b54,0xc24fd3e5c244c24e20b53432423014e1244232236fd3e6fd2a26233244b8b86e02442f2ff93b0b0b6fd3c4fd3c81b61fd3ccfd3d0fd2f3fd3661fd3d5fd0d90,0x10fd3d9fd3de6060e0b84b840c20c2c24fd3e74c266bafd3e8fd3e9ba32236776233233c242b8b83123323e3fd3c53e1fd3cd7763fd3d63373fd3da3e0fd3b43,0xe144b83e3c23fd3ea3363e4b01b013361fd3ebfd3ecfd3edfd2a361623e1b813e0c2b5c2b362b8132fd3eefd3effd3f0fd3f1323b0363f6533fd1b633b03b83b,0x3b03e16336b866b86fd2f5fd2f76fd367fd3693b163b8336336363e2b8c2fd3e5b8c2c23c2c2fd3f2fd3f3b8c23c23fd3f4fd0a93e02e133a1313fd3d13e223,0x2b1b14b113f563153fd3df3443644b12423e423234413b531c23fd3f23243232e134434e132b233fd3f533fd3f632b235fd3f73e14fd3f13e1439363f6633f94,0x33b0fd1ee3b8c234b03b0b03afd3c6fd3c9313c431fd3cefd3d2343b06336b86fd2a16b8c264fd2f84fd368fd36a61fd3d7f563fd278319fd3d8fd3dbfd3e064,0x4fd3f8b836366fd3b5463fd3e33dffd3e36343b8c244c2fd3e7b81c2b53c231c2c2fd3eafd3f33e04664e2fd3f93fd3fa4fd3fb3fd3fc2e23232e133c2233233,0x2233223e023223223232323223223e0a2133213fd3d32332b866b86b1b16b1b1313fd0db3e013b13fd3e1232322fd3b6223e2b8c2b8c2313e013c22e0332233a,0x2323fd3d43e02324b1b43d03383fd3e243644b12423e224b3323e0b84b833fd3f443b844fd3fd223242e032b23e0fd108234b23e02e334323223223232323232,0xe23e0a2133213fd3fe23329797947477237323313bd3e01373fd3ff232323232e13e0f7144fd3e823fd3f5323313e013fd4002332e13e221213e013e0b131223,0xe122313e0fd3f1313b2332e13e123223223232323232e3332b4b1b4b1b44b14b1b1233223232323223223fd0b344fd3e923fd3f632323fd1083231e621eab91e,0xc2b31e121e831e0b91e021e021ef402e71e72e1323223223232323223223e0a2133213fa12e2332b866b8647477313bd3e01373bd2332232322b3223e22e1b84,0x4c2313e013c223c23232e1332e03e12efb012e012e16e244b322b32e112b3212ef60644fd40122fd4022e112dc212e1faf2e332b22e2b3b3fd0b0fd3b32e2006,0x6203e02e10b9203b90e62203023002023002302e10e52040e34fd40302fd4040402411bc10010e046f22440b54420134324240b54e16b032326646644604602,0x23230fd40564e064464424426c2c2611b010010e06606c2bafd4016ba32236e12332446624426b0660660646464fd406462112152122126dc221b52322622fd,0x40222622b22e14dc2e15fd4072e966244264462e042e5442242e34424e1242621212b021662661266216e0dc26e01b546c2264dc264fd40862622622b0262262,0x2b0242b024226626e4446644626262646e0fd4032426e0446fd4062e04e12e81212e01262e012e11262e012232eb62ef806e52e7fd4046e12e282b42e0fd1062,0xb8232e0faf2e0b22e1332e14b22e54f0142644f012e042e54fd40942644fd40a2242e141ea21e531e221ea21e021e831e031e021e021ef402e51e72e13006330,0x103913e1073007303e1033603e00e370e0fd34a30506103e002010fd2a50701070b30102320b15702036003603e10e25fd40b03b1080303030e230030030e010,0xe0303023030e6300320e030e930230063e10b03003b0133010b0303e16030e0fd2a400df010fd2a5010fd40c00fd2f900fd36b30600336030133620303603e10,0x330df0e0fd40d0dfdf03df0b30b2010202fd40ecf0f3b320fd40f03010bc0e240e56040b2b000230e8600320e0df0e6fd4100200300b500200102030e333002b,0x30e2802010b60e2c20e0fd40d0e0b50e080bab00e260e38fd4110031131531331df312202b233cf03c532b203e04cf03e05fd4122e13e223288b1b1306060602,0x3243e1232388020323220fd413030fd4100fd41400]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[yB,y3,y2,y0,y4,y1,y6],[y01,yB,y3,y2,y0,y4,y1],[yB,y3,y2,y0,y4,y1,y5,yh],[y2F,y2,y0,y4,y1,y5,yq],[y0J,y3,y2,y0,y4,y1,y5],[y0J,y2,y0,y4,y1,y5,yq],[y0J,y2,y0,y4,y1,y5],[y2E,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yf,y5,yq],[y7,y3,y2,y0,y4,y1,y5,yq],[y3,y2,y0,y4,y1,yq,y6],[y0v,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yq,yh],[y1q,y3,y2,y0,y4,y1,y5],[y3,ya7,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y4u,y5],[y2d,y3,y2,y0,y4,y1,yf,y5],[y2d,y7,y3,y2,y0,y4,y1,y5],[y2d,y3,y2,y0,y4,y1,y6],[y4n,y3,y2,y0,y4,y1,yf,y5],[y3,y2,y0,y4,y1,yf,y4v,y5],[y2D,y3,y2,y0,y4,y1,yf,y5],[y2p,y3,y2,y0,y4,y1,yf,y5],[y2p,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yf,y0D,y5],[y09,y3,y2,y0,y4,y1,yf,y5],[y09,y3,y2,y0,y4,y1,y5],[y3,y2,y2Z,y0,y4,y1,yf,y5],[y3,y2,y0,y4,y1,yf,y1d,y5],[y3u,y3,y2,y0,y4,y1,yf,y5],[y3u,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,y1,yf,y5],[y3,y2,y0,y4,y1,yf,y5,yh],[y3,y2,y0,y4,y1,yf,y5,ye],[y3,y2,y0,y4,y1,y5,ye],[y0H,y3,y2,y0,y4,y1,yf,y5],[y0H,y3,y2,y0,y4,y1,y5],[y23,y7,y3,y2,y0,y4,y1,y5],[y7,y3,y0s,y2,y0,y4,y1,y5],[y3,y0s,y2,y0,y4,y1,y5],[y3p,y7,y3,y2,y0,y4,y1,y5],[y7,y0t,y3,y2,y0,y4,y1,y5],[y7,y3,y2,yv,y0,y4,y1,y5],[y3,y2,yv,y0,y4,y1,y5],[yE,y7,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0,yS,y4,y1,y5],[y3,y2,y0,yS,y4,y1,y5],[y2v,y7,y3,y2,y0,y4,y1,y5],[y7,y3,y2,y0Y,y0,y4,y1,y5],[y7,y3,y2,y0,y4,y1,y5,y1t],[y7,y3,y2,y0,y1,y5,y6],[y7,y3,y2,y0,y1,y6],[y7,y3,y2,y0,y4,y1,y5,yh],[y3,y2,y0,y4,y1,y5,y6,y3v],[y0R,y3,y2,y0,y4,y1,y5,y6],[y0R,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y6,yR],[yw,y3,y2,y0,y4,y1,y5,y6],[yw,y3,y2,y0,y4,y1,y5],[y3,y2,y1u,y0,y4,y1,y5,y6],[y3,y2,y0,y4,y1,y5,y6,yo],[yD,y3,y2,y0,y4,y1,y5,y6],[yD,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y6,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 4514 19 [0xa31013a010fd40b0fd27a013fd3e3c2010df0df010660fd415fd416cf0c5fd417fd41830063e10b0fd1f230df0b0b030b03b03b06030e0fd2a600df00fd2fa0,0xfd36c60600360063fd3e366fd40363630df0e0fd4113e00fd4190fd41a023322032e20032e133df03320303210133010b103013e0010df03010223002e20230,0x223022030e4b100b10320023322fd4040e1322338383e0fd40f3b82202b2303c52e33e02328800606023243323238fd050fd41330fd410080202e0002efb0f1,0x82e1979794472272e33232ef20fd10944fd41b22fd41c2e33232e1fd41d2e33232e21ec2b21e121e831e031e021e021e72a1e121e831e031e021e021ef402e51,0xe72efd0a2e1979b094472272e1123212ef20b044fd41e22fd41f2e1123212e1fd4202e33232e21e22f1812a1e2313121213121e2fd3071fd36e1b11213212323,0x2e11fd4211fd4221f18fd42312f182f18f1820221012202302e00221010702010207020702e002212002e2022002202e202e00070e0fd0b5070e0fd36f202e00,0x22002202e10e22fd42402202fd425022bcbc32324b2bc4fd0df1414fd421fd2a7f044fd370644fd4264b21010232364e0b2464e0c944b2040f044e10404244f,0xd42744220224330334224432236fd428fd2a96233244662fd4294faf4c922022fd42a33033fd42b22b6b6b0b0b6fd41bfd0e11b61fd41efd422fd308fd371fd3,0x92c910106ba6bae06464f044fd42c4c90f040f04fd42dc90fd3e80fd42e6632322a22a232232232322afd41cf16212c621fd41ffd42332232e033266fd2a866f,0x4644fd372213f7a312fd42464fd2aa4b4fd42f232323232b2b222dc3223fd4306f0444f04fd42c2123dc312f042fd4312e1cf3fd3f53c52fd43244fd42744fd,0x43322b5b53dc226312e01212e012fd4342e012e412232e0fd4352e0fd1022e0b22e312efa06e2fd30a6fd37322fd3932ef106f046f0422f042fd4312e3fd4362,0xe032322a22a2323232322afd41dfd10a22a2fd42032232e0332b4fd2abb4f1bb44fd30b4fd374fd37523f5332fd425b44fd30c4b4fd437232323232b2b222fd4,0x383223fd439f1b44fd42d23fd3ad32fd436f1b4fd4274fd43afd43b2c7233c52e4c7c73223c52e01212e012fd43c2e012e612fd43d2e012232ef017fd2ac7f39,0x744fd37622fd3942eef3944fd42e22fd4322e61e621ee21e82b21e121e8b91e0b91e021e021ef402e71e72e132322322323232322322332133212e23326e24b1,0x4b1b1313b33e013b13bd2332232322322322332233223223644fd43e313e013f3a23fd43f3232e13e12e03e122411bc10014606400440202343242303446bc32,0x32664664462323446464e064464424422023fd4403262303611b01001baba06600fd43e606c932236e12332446624426b066ba66ba646464fd441462621212b0,0x2136263126621336dc26331263fd43f263cf2133dc2633b5b532322622b023223223232323223326e44466446232323232633233fd44266446fd4412e04e1040,0xe2fd443060e71040b2bcf9c0e110fd4443030e73b00e9bc0310fd4441101001e6010242b0611b01e041411fd22a1e141d24132442414100140fd445041cb4fd4,0x46464d2fd2471e34e1303110fd0c0fd2add24fd37a141fd447b03431414b644bc113443010e3b0fd448006fd4490e73004fd44a00b2b2b010e210110fd0c00e6,0xb020e9fd44b021e00101010101e02fd44c01e02b301010101010b5010301e02fd44d01e02b21001121e101e1001e0fd0c001e2010e61010011002202e10e2110,0x1102020140bc0010e3fd37b00cb0e0fd2c60e0440600fd44e0e5fd30f0e3100104054040010bc0e0fd44f0600b50e0f7c0e0bf0e010e01040b20cb01fd4470cb,0xe0fd2ae0e1fd3100e2fd2c600cb040fd45060e9fd45105031101fd45230fd2c6cb02fd45330362010bf0bf010bd0b50101025fd4540fd39d5210f2c01cb61fd,0x1b81011001fd253051fd0b611cb010fd06300bf0bf0e0fd30d0cb010fd39b1cb006600fd3e4605fd426650e25bf05bf080501bc002b00eb40e73004fd45500b2,0xb20e160f222020e9fd45602f8afd1b9343b0bc4fd4571414fd458fd2afc24fd37c644fd45014cb0104fd45960f22430300b84e0c24c24fd3e54c24e164423443,0x4e1010bc0e240e72040b20b030eb30360f060e8fd45a0303310133010703013e0010f220301030b50102023303323003e2033003303e2030e070070070073030,0x3e0f06003e0fd40503e10e23df03303030fd45b0fd45c00fd45d0f7c00fd45e0fd45f0b5b50b5b2b20408f2100f21f30f1af4df4e044004408448f210f210e0,0xfd30e00fd3770e180400440044084480b5b5040404fd4600fd46143232b24bc141884fd378b444800101023234b2644fd462b84e0844b204b540c34fd4634404,0x4e002b2404f3b204b244b204142200bc44fd44bb24bc141fd2b2c34fd37db444fd451001010fd45644fd45a4b2644fd464b84e0c34fd4604b2c34fd46344004,0x4d904b204fd4654e0200bcf2dbcb4bcf48bcf75b8c3bcb8bc44fd26bb2b244f52b2bc34143fd4661b4faab4fd064b8c3fd2b3b4b8c3b44fd3124fd379fd37eb2,0x4fd39c4b2b2b414f7d41b4fd467b8c3fd072b8fd3b744fd410b24fd4274b2b2fd46824342fd4693b8c344c3fd460b84c34b2b2c3c9fd46a4b244c544f14fd46b,0x4b2fd465010bc0e2fd46c060e72040440e7440e4fd4610e54fd46504b203fd46d101bc3010fd46e0fd39d0102fd46f303fd4702010b20c5010b20b201024fd46,0x5b2bc00b4bcf49bcf9d0b5bc00440b244b2b40b40e0fd2b400b500fd31300fd37fb20400b5b500440b244b20b50e0fd46104b50b2b204f3b04b20010b60e2fd4,0x710600fd220001080ba01fd10b00330e230b00e2803b6f4f0e48fd4720e01fd10b01e0b6131e12b0b02fd45b1e02fd473fd10c2001100100161b01011001b60b,0xa1fd4741e1fd45b1e0fd475fd4761ef20d51ee21e021e8b51e031e021e021ef402e51e42fd4771e12e1003010e0fd4780e0d600b0fd479006f3a00fd26800f08,0x8fd0f400bac9001101fd10d0e2b0020e2802b010e48fd47a001e0033101fd10d1fd47bfd47c1b033b0fd45cbc113b6b630010016fd47db660d2b6001b60bab,0x6b6bad2b600fd315fd3811fd45c1d2d2b6fd47eb6b6010fd47b00d600fd2cd0e010fd47f0600fd45d0e0805d60b60010e0d60e3fd3828060fd4800e5c80e01ba,0x80e38fd481001d600f621fd482301031161fd1bb1011001fd254051fd0b710bffd2cd10fd2811d60e0c80c800d60e0fd3531fd0b8010fd0b86203fd48330201,0xcb0c8010b50b30101520f195fd0fa0206600fd3e6605fd4286500fd45d0c8005c8fd484fd4850c85c80805001010b60e0fd4860600fd351001080ba010fd47c,0xe0fd2cd00d60fd4870600f7c0e08050e48fd488003b0b036fd47ffd487606fd06d0336e02fd45ec2b8b83fd489fd10e3f46f95b6fd48afd48b1b61fd48cfd48,0xd1010fd316fd38300c2fd06d0e0c2c200c260bafd42afd48ebab8fd45eb8c2c2fd48ffd490c2c23eaa313e013fd4913ee13e0137b866b86776773e8fd06d33fd,0x3b83e613e0c2313b53e0231323e22b8c2b8c233c23e4002010b60e2c200fd40d006080ba0b0030e33306f3a0e28030e48fd49200b022b06e1c263022606f3afd,0x45f6e02fd493fd10f261b016b01010660e06600c260bafd4946ba66006fd45f6e0fd495fd496668fd4738b68e2fd4898fd49344b8b80bac904c5bae028fd0b98,0x1b6188001010fd42986fd42a68b84b84c34fd497480c34fd46004b580e080ba008fd475282b688fd4848fab88fd48f8fd4958b5b5bac92b24fd4974dbbac92ba,0x24fd4604c9c9b2b2b688cab6f6bb6fcb8448bac94fd2754fd0bbbac9b644fd498ca8fd065884fd31748fd384baca4fd39e4cabac9ca4488448bac94fd42c4fd4,0x41bac9fd49944fd49a4c94fd49b4db4db4fd49c4fd46044fd49dfd49e4b5b5fd472fd476fd477fd47ac4fd47ecafd481fd485fd488fadcaf06fd490fd492fd49,0x6b5e0c9b2fd49fdbfd4a0cfcaf2ef43caf31f4af70f9efd224fd22bfd255fa9fd4a1fd4a2fd0bbfd4a3cafd282fd065fd065cafd314fd318cafd380fd385cafd,0x4a4cafd4a5fd3b9fd3e7fd406fd411fd4a6fd4a7f06fd4a8fd4a9fd4aafd49fdbfd4abfd4ac32238e1233244b8b802b2404c5288d98fd0bd81b6188001010fd4,0x2d86fd3e868b84b84c34fd49b480c34fd46004b580ba0bae0001e45a1ef202e6112141e1221211324424e21141121fd0e83131e52fd4ad112fd4ae1121e02114,0x1fd4af1e12b51e12b213321e021e42fd1101e35a1e72e51fd4981e122122fd4b0fd0ce25fd4b1fd0ce51ee2fd4b21e12b31e8fd4b31e0d51e12b51e121e221ef,0x2021ef302e71e72e1bb55141514131315545101015c1105fd2d05e0445544523235405055f025e1b1040504054554001e3311355233251f0c55221545b402b25,0x5b501e55b4bb551b4151b41b45e0fd2b55e04105fd39f15c10105fd2d015c15b4655b4655805055f0c550b4050b4050e031101b430fd2d0f0202b430362010b2,0x2010fd0f10fd4b40fd3260fd111025c1f0cb501e20fd15001c161b11011001fd112051b411c1010fd06600fd0f70c10e0fd3210c10110f0c11f0c006600b160,0x5b4fd42f65f0c0e25c105f0c08fd4b505f0c21212e715125525525e1221521242fd4b622622b521122b223352e1dc226225dc2e15fd4992252e3fd4b7fd0c925,0xfd4b8fd0c952533223e223233a1313fd4b9b4b43443644b413f563153fd4ba3e125dc23e2443243232e234434e2334343362e031131531331521343fd4bb32b2,0x33b53113262e23e22325535535e1353e0fd43033fd442323e025fd0be5fd49a325323223fd4bcfd0c835fd4bdfd0c85353321213e01373e013e113b22e013e0f,0xd4be3e0fd100223e0b5312323232e23223223232e03223233255755765652373232332fd0be32323232323325f1c5f1c23f1c32323fd4bf323b4fb3ab4afd199,0xaf9fb8c3fd1f5ab8c3a44f79aa44afd4b0aa414c6fd4c01b4fd283b4fd067b8c3facb4b8c3b44fd3224fd387fd388b44fd2d14b4fd4b5b414fd32341b4fd4c1b,0x8c3c3b8fd3bb44fd413fd4b74fd3ad4fd4bcfd4bffd4c264fd3f546fd4c3fd4c4b8c344c3fd49bb2e0b81c3b54c341c3c3fd4c5fd4c64c7cfc744c54fd4c74b2,0xb24b5c7c74c3414c5c5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6:List (List Nat):=[[y3,y2,y0,y4,yQ,y1,y5,y6],[y3,y2,y0,y4,y1,y5,y6,ye],[yj,y3,y2,y0,y4,y1,y5,y6],[yj,y3,y2,y0,y4,y1,y5],[y0u,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y6,y3v],[y0R,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y6,yR],[yw,y3,y2,y0,y4,y1,y6],[y3,y2,y1u,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y6,yo],[yD,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,yQ,y1,y6],[y3,y2,y0,y4,y1,y6,ye],[yj,y3,y2,y0,y4,y1,y6],[y3,y2,y0,y4,y1,y5,yh,y4w],[y3w,y3,y2,y0,y4,y1,y5,yh],[y3w,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,yh,y0S],[y0I,y3,y2,y0,y4,y1,y5,yh],[y0I,y3,y2,y0,y4,y1,y5],[y3,y2,y2I,y0,y4,y1,y5,yh],[y3,y2,y0,y4,y1,y5,yh,y2c],[y4x,y3,y2,y0,y4,y1,y5,yh],[y1f,y3,y2,y0,y4,y1,y5,yh],[y1f,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,yh,ye],[yu,y3,y2,y0,y4,y1,y5,yh],[yu,y3,y2,y0,y4,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6:LN true stop_T 8 stop_d_8_6:=lSF (nl:=1035) (nx:=stop_x_7) (dH stop_P 2418 118 [0xfd1f65313154455445e015155050505023235445544515b5512525e04fd49c05055fd1135e0402b255b501152b255f14045cf05c5545cf05c5500fd1f7c3b244,0xb2bc44fd4b13131b4b455b244b2b444b41515b244b2fd4b844fd4bd232344b844b24b2b24c94c94e25cf445fd46b554e1b544c53113155fd4c8551c12332155b,0x2251b55452b255b551152b255c7fd1f8554455445e94455445e14fd49e5e2f145e045fd4c745fd1145545fd46b45f3b5e03fd4c9151d73515fd4cafd4cbfd4cc,0x5fd3265fd4cd1b352fd4ce353fd4cf2515f14b2b2525d914fd46bb2525d9b5b5515f142d755dad7f6cd7fd1d95d9d75d744fd26f5f1444c65da5da5e0fd2b955,0xd9da545e0fd3a255f145d9fd0735fd3bc44fd41454fd43345f145d94d95d9d9fd49d55d955f145f144f144f3bf1453c6c6115fd4d03a11363fd4d13a36115af1,0x6f163b21a1b53aafd4d23c4afd4d31e43a131fcc11af16f161a1a3131e0f163c61e031511fd2ba11fd1151515151513b01b03b0353b031fd115fd1151fd115fd,0x4a13e05fd4d4fd4d5fd0d15fd4d61ef20f161ef31242b024b02b0b0161e2b01e2fd4a21121e0a4e11cf1e2fd4d71c61edb0fd4d81e16fd4d91e0b51e2b21e2fd,0x4da1e0fd4db11a1e2b01e5fd1f91ebfd1101ef402b02b02b0b025b01e2fd4a31125fd4dcfd0ce5100161fd1be101fd1fa10f5701405141fd4dda010c61e0010e,0xc100c10c10e0fd38b11c1110fd4de0c1fd4de0660044054fd4df45fd4e0660fd28406fd4e1fd4e20f570e0fd4a45f02f020f57fd4e3fd3a004fd4e405fd4e50,0xcf0fd32a0c50fd4e61e00a1101b4a0fd4dec106b4fd4e70f7b660c11b50c10f0cb2b2010fd3890fd4e80fd32c0fd4e91e10fb401c161fd1bf101fd1fb10fd0f7,0x1fd257051b411c1010fd06600c1fd0f7fd2bb0c10c100fd3270c10110fd4de11c106600fd3f8605b4fd4ea65fd4eb0fd0f70e0fd4a55f0cf0c0b4fd4ec05fd4,0xed625226212b0212e1522622b02b0252b022156512625625565566565e226621562651266fd4ee266fd4ef56f1c2662652626e0dc265656656fd4a62e05fd4f0,0xfd0c9539363fbd33f9633b0fd1fc36f04343b034b03b0b03afd4f1f16313c631fd4f2fd4f36336e0fd2bc66f04644fd38c64fd4df4b4fd4ea61fd4f4f563fd28,0x4319fd4f5fd4f6fd4f76363634366dc463fd4f83f1cfd4f86f0444f04fd4a73e0f04f04fd4f9fd43144fd4fa44fd4fb4cf3fd3fa3c54fd4fc4663a31313a315f,0xd4fd3f7b513fd4f8dc315f1c3b2513fd415fd4fefd4ff3fd3fcfd500fd50156635363e2b0fd1fd35f1c3b03b03b0b035b06335e0fd2bd55f1c6565e0fd4e055f,0xd4eb53f1c6fd0be36363563fd4f866fd0be5f1cf1c5f1cfd4a83e05fd502fd503fd0c85fd504fd06f00fd06ff68fc1f97fcd0fd116fd201fd1160fd1160a414a,0x104405445fd06f0fd06f0e0fd2c200fd116010fd505010fd3890e150500fd116fd0700064fd506460fd4150440544501fd116b50cf010b2fd113b20fd1160cf,0xfd116fd4a9fd4aa5fd0f4fd1130c5c55f3bd94cfe00c55f3bb4f84fb7b4fd183f8efd1c2fceb8c3fd202c3b8c3fd22644fd272fd4d4fd4d544f52fd4dcfd50,0x7a414c6fd5081b4fd286b4fd069b8c3fd2c3b4b8c3b44fd3284fd38dfd38eb44fd4e44b4fd4ecb414fd32a41b4fd509b8c3fd072b8fd3bf44fd419fd4f04fd4f,0xa4fd502fd503fd50a64fd3fa46fd50bfd50cb8c344c3fd49fb2e0c3c3fd50dfd4c64cfe04c54fd50e4d9fd50e4c5c55c4fd50f151fd510a515fd511fd512fd51,0x35fd32c5fd5141c156fd515fd5165fd3fcfd5176515fd518d9cf5b25d91b54fd50ec35f3bcfda55daf8cfd19ffa3fcf5d9fd203d95d9fd22744fd2735fd4d644,0xc65da5da5e0fd2c455d9da545e0fd4e555fd4ed5d9fd0735fd3c044fd41a54fd4fb45fd5045d94d95d9d9fd4abfd4ac5f14f145f3b4fd50e4f3bfd1142e04a21,0x21224b442141b4b42282e742141fd519b822fd51a2242e03232422fd0eb3232e08282e0fd51b2e0fd51c2fd51d2b824232e0c72e0b22332e042e1fd117212124,0xa8e0218182e3fd4c021fd51e182282e181ec2fd51f1e12b31e8b21e031e12c71e121e221e9a1e421ef302e71e72e184844832324554fd38f0084d0404fd33284,0x4884482323480408b844fd5200505e044b10044fd0fa4413223442332b8b48b858cc4522802b2404c528818b48b48b4b48b488b454fd32e4504fd3a540804fd3,0x3284d0b488b4b48b480b4080505e00e03b4101b430fd332d002b4303b42010fd5210fd2d5010bd0b20201025c70c551b40fd1560b4d0f01b1b1bb0bbd800bbd8,0x5b4b45b4d00b40fd06a00fd2d40d00e0fd32d0d0050cc5cc00b1f0100b1f0105b4fd437b45cc0e25fd4c105cc08052e88828e0268682e0fd1062b824232e0c7,0x2e0b223342e0fd4382e04fd5222e1fd4c226fd523682282e183e223233a2323fd5244b443944b4b43d03383fd5253324fd52223e243f7144fd526b833fd52732,0x42e33433fd1082e582b42e0fd1062b823322faf2332e54b442644b42e44fd52842644fd5292242e14322338383e0fd52a3b8342232b23e0c52e13e02328e038e,0x13433fd4393323e024fd528fd4c338fd52bfd0d283282e0383321213e01373e013e113fd52c3e013e0b22e33e1223232e232323232e33329898e078872373232,0x3232332fd40932232328fd462fd0d2823fd4c43232332b24bc44fd51e3232884b44b2b444b4b44484b2fd52344fd52b23234e0b2b84c34c34fd46a84e6f1444c,0x544f3b44132238e1233244842b882b2484c52b8b818fd0bf8fd519b68e6fd43a88fd526fd529844c34fd4c548b8c34fd46ab84c38ba8bae088db83fd52d181b6,0x3818fd52e8fd2d58182fd52f383fd5302c3fd46ab28b58b2ba2b81bac92b28c78dbc5ba1b688f55b6f4bb6fd1dfb8c3b6b88fd235b68bac9b6b6fd0bfbaf558f,0x558b88f55b888fd32f88fd390ba8fd3a68bac9b8c3c3b88fd3fdfd40a8bac9fd43bc9bac9b8c3fd463b8c38bac9c3c9fd4c6b8c9bac9bac988dbba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 (LNa stop_l_8_1 stop_l_8_2)) (LNa (LNa stop_l_8_3 stop_l_8_4) (LNa stop_l_8_5 stop_l_8_6)))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:413=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[y3,y2,yb,y0,y4,y1,y5],[y02,y3,y2,y0,y4,y1,y5],[yp,y3,y2,y0,y4,y1,y5],[y3,y2,y0,yt,y4,y1,y5],[ym,y3,y2,y0,y4,y1,y5],[ya,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,yd,y1,y5],[y0U,y3,y2,y0,y4,y1,y5],[y0c,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yZ,y5],[yW,y3,y2,y0,y4,y1,y5],[yT,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y1v],[y3,y2,y0,yi,y4,y1,y5],[y3,y2,y0,y4,yc,y1,y5],[y3,y2,y0,y4,y1,y9,y5],[y8,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,yN],[y3,y2,y0,y4,yg,y1,y5],[y3,y2,yU,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yk,y5],[yz,y3,y2,y0,y4,y1,y5],[yB,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,yq],[y2d,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,yf,y5],[y7,y3,y2,y0,y4,y1,y5],[y3,y2,y0,y4,y1,y5,y6],[y3,y2,y0,y4,y1,y6],[y01,y3,y2,y0,y4,y1],[y3,y2,y0,y4,y1,y5,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=413) (nx:=stop_x_8) (dH stop_P 3129 22 [0x1ab31a1b31b3b32b3121b31e1717121211aa17f3d1cd21e2cdcd1cdf101bb122f09b3fd1191f052f1df1ef121bd1b51f231f241b57f111f2a7f411d52b21f2b2,0xf5b1b21b02127272e11f421f251f3ef2612f272f28fd11a21aa1acd3bd1f1f3a1b31a1f291a1b53a1f593a1f3f3b21a3a1b21a1a1ab33a131b31e13131313113,0x1b91e2cd1cd1a1313b91b93b93e21f5a1f5d1afd14013a3aa32aa2a6ab3fd1192bd6ab3cd2ab32a6afd11bfd11b2a6ab5c02ae0fb0fd1422ae0f5ef5f2b22aaf,0xd11d2a2ab2ce32b33a22ab32a2a32fb13a23a232fb22a2e0a2b333b326e2b36b32a6223f602b3323fd1482b3322a2a26f816f822af6162a2aa21e12ab32a1b31,0xb3b31e13131212113121b31f051bd1fd14c1e2f2c1f2d1b1122aa132123232e11b51f2e1fd1501b5b9fb31fb4b9fd1531d52b21f832f841b21fd1561f851fb6f,0xd15912f622f43c722aa3bd2fb73a2b32af863a2fd15e3a2b53a2fd15f3a2fd1602b22a2a2b232322a2a2ab332323232e3f7f33f7f2b0fd1617b07fd1627fd163,0x2b17223fd1642fd11f323fb82fd166322a2a2b0fb9b0fd1682af63b02a2aa21b3f861b31b31bd1b32aa1b51fd11b1b31b51b33fd16a1b33fd16b1b22f871b32b,0x211b31b312a1b32ab311f881fd16e13fd16f131f892f18121f1813121e2b31b31bb12132123232e11f641fd1721f44fba12f2f2f65fd07a21e12fb1121f881ab,0x51a1b51b5b5a1a121211d4121e2b31f231b31f661f451f8a1bb121b0f3021c02b31f2e1b32fbb2f672f462e11aa1c01c01c0c0f31f8b1c02c0fbcfbd1f68fd18,0x3f8c1d52b21f202f321b22fbefd12021aa1a1fd1881a1b33a1fd1893a1b31ac03a1fd18a3a1fa13b21a3a1b21e13a131fd16e1a1a1ab531313131131b01e2fd1,0x8c1fbf1a1313b01b03b03e21c01c01ac013a3aa33aa3a7f8d3a7b33a3fd18f3a3b33aafd1903aab5aad53b23a3a3b237373a3e0fd16f3a3ae0f693ae03e1b933,0xb97f477f087f1a7f483a73b93b93b93b93e2f08f49f08f6a3af6ba3a3aa31e12121e2aaf69aa1d51d5d521211d4121e2f4a1fd1991b31f2a1b31f6c1bb121b02,0x12f6dfc02fc1f8e2b31fb41b32fd19f2e11f4b1fc21b51f681b51f8f1fd1a3fd1a412fc3ae02f6efd12122b21f372f901b23aa3a7afd1a9fc43a7ab3cd3a3fa2,0x3a3b33aafc53aab5aaf333b23a3a3b237373e2a3a3ae0c4e03e1b933b97fc67d27f347fc73a73b93b93b93b93e2d2f6fd2f4c3af91a3a3aa31d5f331b31f921d,0x51b31b32d5f93fd1b61d52d5b3f941b51fd1b81d51b5ae01b22d5f3cf3c1c72d5b2fd11d1e12fb2121f891e1aa1d5c4e021211d4121e2fd1b91f4d1bb121b021,0x2fd1bbf952f70fd1be2e11fd1bf1f961f97fd1c212fa32f72fd12321e12121e231312ab22a1b21b2b213121e2fd1c51f981a121a1f2b1b31a1321232322fc822,0xa2a1f831b32a1fc91f991af7312a1a1f201b51a2aa23a1f371c73a2aa37f3d36b33e2a3f053a3b33d4363d43d43e16b3b33bd6bd6bdbd6e2b36b33b1633bdbd6,0x3636363e26b53f9a6b33b56b33f9b6b33f353b23f363b33b26f746f9c3f4ef7563f9d3fcafd12431e161fd1611e3a1f231a1f4ff471fc61f021fd0f6116161b3,0xb51b31b51b5b51cdcd1cdfcb1cd1f0216f9e61c01b36f9a6bd1f9f6fd1d96fd1da6fcc6f021b3b31c0fcd1c0c01c0c0fcefcf1c0f02c01fd1dffd1e0fa01fd1e,0x2fd1e3f501b2fd1e5fd1e61fd1e7f02b2f02fd1e8fd125f02b3cdcdb3b3f2cfd162b3c8f45fd18cc8f1af4af34fd1b9fd1e9afd1eaf2afd1ebafd1ecfd1edf00,0xfd1c5fd0f8f00b3e2cdb3c8b3b3cdb3b3cdfd1eecdcdfd1eeb3cdb3f00b3fd1efb3c8b3fd1f0fd1f1b3fd1f2fd1f3b3b3fd1f4f9bb3bdfd1f5fd1f6b3fd1f7b3,0xf00c8fd1f8fd1f9c8fd1fafd1fbc8b5fd1fcfa0c8b5fd1fdfd1fec8fd1fffd200c8f00fd201b3e0f00fd202fd203f19e0f00b2fd204fd205fd206fd207f19b2f,0xd208afd209fd20afd20bd5fd20cacdfd1eecdbdbdfd20dfd20efd20ff35b3b3bfb5fd210fd211fd212f50bfb5b3e0ccb2fd213f3cfd0f1c7ccb2b3cdf10cdb3c,0xdb3f2dfd163b3bff8afbfbff48fd199fc7f4dccf98fd0ffccb3cdb3bde0b3cdfcbb3cdbfb3b3cdfd1eeb3b3cdb3cdfd214b3cdccb3fd215b3bfb3fd216fa4b3f,0xa5fd219b3fd21ab3ccbffd21bfd21cbffd21dfd21ebffd21ffd220bfccfd221ccfd222fd223fd0f1fd0f1ccb1bbab1ab1b1bbabbabbabbabbb2aab2b1abbf2ba,0xab1fd224b1e2cdb1f57b1cdcdb1cdfd214b2b3b2b1b3b2e2b3b1b3b1b3b1b3b1b2b1fd225b1b2ceb1b3b1f36b1bdb1fd226f57fd227f57fd228b2cefd229f57b,0x2ceb1b5fd22afd1e6f57b5b1fd22bb2cefd22cf19b2f19b1f3cfd22dfd205f19c7b1fd22eb1b3b33b0363f6033fd16433b0f3036c03a3f2e3a3fd22f3b03b03e,0x16336e0f9e66c06b33f9a3bd6fd2306fd1ef6fd2153b1636b3b56b33b53b5b56363e26b3b36c06c03c0c063c06fd2313fd2326fd2333fd2343b23fd2353fd236,0x3b23fa6fd105362b922a2fd2382a2b32e162b02b92b92e3b36b36b32bd26626e2b36b32b3622b3b32b56fd11b2b36b5b3b3fd2392b22b3f3cf3c2c72b3b2ce26,0x26b3b3fd23a2b3e02e16fd23b6fd23c2fd23dfd23e62fd23f2fd240fd100237373fd14833fb833f673c23f6dfc03fd1bbf953afd241fd2423fb43a3fd243fd24,0x4fd2453e173377fd1d97c27fd1f0fd1f17fd216fa47b3fd246cd3f9b3bd7fd247fd248fd2493b173b33b33b3b3fd23ab3b33f383fd239f383e1c2fd24bc2fa7c,0x2b53fd2323b5fd24dfd24e3fd24ff76c23fa8b3e03f77faf33b23fd2533fd2543b22a2fd2552b32a2b36b32bd6b32b3b32b56fd11b2b36b5b3b3fd2562b22fd2,0x572b32b262b922b322fd166262b02b92b92e36626e2b36b32b36226262b3e2fd2582e16fd2596fd25a2f78fd25c62fd25d2fd25efd10823a3fd25f3d53a3bd7f,0xd2603f357b33f38fd2563b5fd261fd2623fd234dfb5b3e03b23f3c3c73b237373e2f463df3fc1f8e3f70fd1be3e173377fd1da7df7fd1f2fd1f37fa5fd2193b1,0x73b33b33b3b33f38b3b3fd2583e1dffd263dffd2643fd265fd266df3fd2673fd268fd0f3332322a22a232323232e0fc822ce2afd269fd11d2f832a2fd26afd26,0xbfa923327fcc7f047fd1f77fd21a2b1fd22572ce2b33f363bd2fd26d232323232b3b22b32b22b2b2f04f79f04fd26f2cefd270f042ce2b53fd2353b52fd2712c,0xefd272faf2faf2f3c3fd2533c72fd2732b3b32a2fd2742b32a2b33b32bd3b32b2b22b53fd11b2b33b52c73fd2752b33f3c2b3ce32322a22a232323232e33326e,0x2b36b32b162232323232b22b32b3b26fd2766fd2772cefd27862ce2cefd1082cbf42f5acbf81fd156fb9f64b5c0c0b5f49f4bf6ffd1bffd279afd27af68fd27b,0xaf7afd27db2fc9fd0dfb2cbf74cbfd0d8b5c0fcdcbb5c0cbfd1f8fd1f9cbfd21bfd21ccbb3f53fa0cbb3fd27ffaab2fd227cbb2b5c0f22b5fd23bfd24bfd259f,0xd263fd281b3fd282fd232f22b3fd283fd284b2f79fd276b2b5b5c0b5b5c0f7bc0c0f7bb2c0c0b5b2c0b5e0b2fd286cfb2e0fd287fd288fd289fd28ab2b2fd28b,0xafd28cf54fd28ed5fd28fad6b3fd290fd291fd292f50d6b3f3ab3fd293fd294fd295fd234fd296b3c0f7bc0b5e0c9b2fd297f3cfd0f4c7c9b2d6f25f5dd6f82f,0x85fd168fd172b5c0c0b5f6afc2f4cf96c9f99fd0e1c9d6f9cfd0d9fd0d9b5c0d6b5d6fd1fafd1fbd6fd21dfd21ec9fd228d6c9b5c0f3ab5fd23cfa7fd25afd26,0x4c9fd26ffd277c9b5b5c0f7bb5b5c0b5c0c0fd298fd299b5c0c9c0c9fd29afd0f4c9af3eac1afb6af44ac0f31ab5c0afd1a3af97b2ceaf73af16b2f16aafd29b,0xf20aafd29cfd29dc1f4ef56f56b5c0fcec1b5c0c1fd1ffc1fd21fb2c1cefd229c1c1b2cec1b3fd29efd1e6c1b3fd29ffd2a0b5c0dcb5fd23dfd24ff78fd265b2,0xcecefd270cefd278b2cefd2a1b3fd2a2fd235dcb3fd2a3fd2a4b5c0c0b5c0fd298b2b5b2b5b5b2c0b2ceb2e1cecefd2a5cfcfb2cffd2a6f3cfd2a7fd288cfc7f,0xd2a8fd2a9b5e0c1f26fd140c1f61fd159f63fbab5c0f8bc0b5c0f6bfd1a4f91fd1c2fd2aafd2abf16fd2acc1f75f56f56b5c0fcfc1b5c0c1fd200c1fd220c1fd,0x2adc1fd2aeb5c0dcb5fd23ef76fd25cfd266fd2affd2b0dcf7cb5c0c0b5c0fd299c0c0cefd2b2fd2b3cffd2b4b2ab2ab2ceb2f80b2ceb2cec0cec0b2ceb2ceaf,0x27af80af62af2fac0ab5afc3afa3f80f9dfd0dbfd0dbb5c0f80b5f80fd201f80fd221b5c0c0b5fd23ffa8fd25dfd267b5c0b5c0af28ad0af43af65afbeac3af6,0xeaf72b2ceaafd10ab2aafd2b5f37aafd2b6fabd0fcad0fd0dcd0fd1e8d0c3d0fd202fd203d0fd222fd223b2cefd22cd0b2ced0b3facfd205d0b3fd2b9fd2bac3,0xfa6fd106c3fd240f77fd25efd268b2cefd272ceb2cefd2bbb3fd2bcfd253fd2bdb3fd2befd2bfc3fd286c3fd29ab2cefd2a5c3b2cec3b5fd2c0fd288c3b5fadf,0xd2c2b2ceb2c7c7b2e2c7e0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:31=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y3,y2,y0,y4,y1,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=31) (nx:=stop_x_9) (dH stop_P 62 47 [0xcdf3df10cdf09f05f1df1ec0f12f23c0f24f11f2af41cef2bfd11dfd11dcdf5bcdfd119cdf42cdc0cdf25cdf3ecdf26cdcec0f27fd11bfd11bf28f1ff29f59ce,0xf3ff5acec0f5dc0fd140c0fb0fd142c0cef5ecef5ff3cce]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5502659182624464704
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 4]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [17, 7]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 49) (p2 := 51) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127544__k13

theorem PEqualNP.Outside.V_meta_127544__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5502659182624464704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5502659182624464704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127544__k13.upper, PEqualNP.Outside.V_meta_127544__k13.lower⟩
