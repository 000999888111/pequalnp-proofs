import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130720__k13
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

def y0:=0xaaaaaaaaaaaaaaaa
def y1:=0xff00ff00ff00ff00
def y2:=0xf0f0f0f0f0f0f0f0
def y3:=0xffff0000ffff0000
def y4:=0xffffffff00000000
def y5:=0xcccccccccccccccc
def y6:=0xffffffffff00ff00
def y7:=0xffff000000000000
def y8:=0xffff0000ff000000
def y9:=0xffff0000ff00
def ya:=0xeeeeeeeeeeeeeeee
def yb:=0xff000000ff0000
def yc:=0xf0f00000f0f0
def yd:=0xffccffccffccffcc
def ye:=0xf0f0f0f0f000f00
def yf:=0xfff0fff0fff0fff0
def yg:=0xffffffffcccccccc
def yh:=0xffff0000
def yi:=0xffffffffffccffcc
def yj:=0xfffff0f0fffff0f0
def yk:=0xff00ffffff00ff00
def yl:=0xa0a0a0a0a0a0a0a0
def ym:=0xaaaaaaaaaaaa
def yn:=0xff00ff00cc00cc
def yo:=0xf0f00000f0f0000
def yp:=0xaaaa00aaaaaa
def yq:=0xf0f00000f0f00000
def yr:=0xaaaa0000aaaa
def yt:=0xfff0fff000000000
def yu:=0xf0f0f0f0f000f000
def yv:=0xf0f0f0f00000000
def yw:=0xffff00000000
def yx:=0xfff00000fff00000
def yy:=0xffffa0a0ffffa0a0
def yz:=0xff000000ff000000
def yA:=0xfff0fff0ff00ff00
def yB:=0xffffff00ff00ff00
def yC:=0xff00ff00000000
def yD:=0xffff0000ffcc00cc
def yE:=0xffa0ffa0ffa0ffa0
def yF:=0xffccffcc
def yG:=0xf0f0f0f0fffff0f0
def yH:=0xffffff00ffffff00
def yI:=0xa0a0a0a0a0aaa0aa
def yJ:=0x5f5f5f5f5f005f00
def yK:=0xffff0f0fff000f00
def yL:=0xf0f0f0f000000000
def yM:=0xf0000ffff0000
def yN:=0xf0f00000ffff0000
def yO:=0xffffffffffff0000
def yP:=0xf000f000f000f00
def yQ:=0xff0fff0fff00ff00
def yR:=0xff000000ff00
def yS:=0xf0f00000f0ff0000
def yT:=0xffffffff0000
def yU:=0xeeeeeeee
def yV:=0xfcfcfcfcfcfcfcfc
def yW:=0x3333303033333030
def yX:=0xa0a0a0a0a0a0a0a
def yY:=0xaaaa0000aaaa0000
def yZ:=0xfff0ffff0000ff00
def y10:=0xf0f00000f000
def y11:=0xffff0f0f00000000
def y12:=0xf0fffff0f00ff00
def y13:=0xfffffffff0f0f0f0
def y14:=0x8888888888888888
def y15:=0xff00f000ff00f0
def y16:=0xa0a0a0a0aaaaaaaa
def y17:=0xfffff0f0f0f0f0f0
def y18:=0xf0f000f0f0f0
def y19:=0xff00f000ff00f000
def y1a:=0xf000f000f000f000
def y1b:=0xfff0ff00fff0ff00
def y1c:=0xff00fff0ff00fff0
def y1d:=0xffffcccccccccccc
def y1e:=0xf0f0f0f00000f0f0
def y1f:=0x2222222222222222
def y1g:=0xf000f000f000f0
def y1h:=0xff00ffaaffaaffaa
def y1i:=0xee00ee00ee00ee
def y1j:=0xffffaaaaffaaaaaa
def y1k:=0xffccffffffccffcc
def y1l:=0xff00ffff00000000
def y1m:=0xffff0f0fffff0f00
def y1n:=0xffffaaaaaaaaaaaa
def y1o:=0xaa00aa00aa00aa
def y1p:=0x3333000033330000
def y1q:=0xfffff0f00000f0f0
def y1r:=0xffffff00ff00
def y1s:=0xfff00000ff000000
def y1t:=0xf0f0000ffff0000
def y1u:=0xffff0f0fffff0000
def y1v:=0xf0f0f0f0
def y1w:=0xcc00cc00cc00cc
def y1x:=0xaaaaaa00aaaaaa
def y1y:=0xff000f00ff000f00
def y1z:=0xeeee00eeeeee
def y1A:=0xffffa0a0ffa0a0a0
def y1B:=0xffffffccffcc
def y1C:=0xff0f0000ff000000
def y1D:=0xff00ff00ffeeffee
def y1E:=0xffa00000ffa00000
def y1F:=0xa0ffa0a0a0ffa0a0
def y1G:=0xf0ff0f00f0ff0f0
def y1H:=0xf0f00000f0f000f0
def y1I:=0xffff555500000000
def y1J:=0xff00ffaaff00ffaa
def y1K:=0xf0fffff00000000
def y1L:=0xff00ff00ffffff00
def y1M:=0xfff0ffffff00ff00
def y1N:=0xfffff0f0ffff0000
def y1O:=0xffffccccffcccccc
def y1P:=0xfffff0f0fff0f0f0
def y1Q:=0xff000000000000
def y1R:=0xffffffff00ff0000
def y1S:=0xccc0ccc0ccc0ccc0
def y1T:=0xfc00fc00fc00fc00
def y1U:=0xfff0f0f0fff0f0f0
def y1V:=0xf0fff0f0f0fff0f0
def y1W:=0xffff0f0fffcc0fcc
def y1X:=0xfffff0000ff00
def y1Y:=0xffff5555ff005500
def y1Z:=0xffffffffffa0ffa0
def y20:=0xff000000cc00cc
def y21:=0xfff00000fff000f0
def y22:=0xffff00ccffcc
def y23:=0xa0aaaaa0aaaaaaa
def y24:=0xffffa0a0ffaaa0aa
def y25:=0xffffffff00ee00ee
def y26:=0xeeeeeeeeeeee
def y27:=0xffff0a0affff0a0a
def y28:=0xf0f0fffff0f0
def y29:=0xf0f00000f0000000
def y2a:=0xff00cc00cc00cc
def y2b:=0xfffff0f000000000
def y2c:=0xffff0000f0f00000
def y2d:=0xffffff0000000000
def y2e:=0xffff0000fffff0f0
def y2f:=0xf0f0f0f0f0f0
def y2g:=0xff0f0000ff0f0000
def y2h:=0xff0000
def y2i:=0xccccffffcccccccc
def y2j:=0x888a888a888a888a
def y2k:=0xf2f2f2f2f2f2f2f2
def y2l:=0x3330333033303330
def y2m:=0xaa0aaa00aa0aaa
def y2n:=0x88888a8a88888a8a
def y2o:=0xcc00cf00cc00cf00
def y2p:=0xfcfc0000fcfc0000
def y2q:=0xcc00ff00cc00ff00
def y2r:=0xccccffccccccffcc
def y2s:=0xffffccccffffcccc
def y2t:=0xf000ff00f000ff00
def y2u:=0xaaa0aaa0aaa0aaa
def y2v:=0xaaaa00aaaaaa00aa
def y2w:=0xffaaffaaffaaffaa
def y2x:=0xa0a0a0a0a0eea0ee
def y2y:=0xaaaa0022aa22
def y2z:=0xff00ffeeffeeffee
def y2A:=0xfff0ff00ffffff00
def y2B:=0xff00ffffffffff00
def y2C:=0xffccffccffcc
def y2D:=0xfffff0f0ff00f000
def y2E:=0xfffcfffcffccffcc
def y2F:=0xcccceeeeeeeeeeee
def y2G:=0x5f5f00005f5f0000
def y2H:=0xffaaff00ffaaff00
def y2I:=0xffff0000f0f0
def y2J:=0xffff00000f0f0000
def y2K:=0xfff00000fff0
def y2L:=0xffff00f0ffff00f0
def y2M:=0xff000000ffff0000
def y2N:=0xffffff00
def y2O:=0xaaaaaaaa
def y2P:=0xddd0ddd0ddd0ddd0
def y2Q:=0xff88ff88ff88ff88
def y2R:=0xaaa0aaa0aaa0aaa0
def y2S:=0xc0c0c0c0c0c0c0c
def y2T:=0x300ff000300ff00
def y2U:=0xf3f3f0f0f3f3f0f0
def y2V:=0x8888aaaa8888aaaa
def y2W:=0xf0ff0000f0ff0000
def y2X:=0xfffff000fffff000
def y2Y:=0xf0f000f0f0f000f0
def y2Z:=0xfafafafafafafafa
def y30:=0xcccc0000cccc
def y31:=0x5555000055550000
def y32:=0xf000fffccffcc
def y33:=0xffffa0a0ff00a000
def y34:=0xf0f0a0a0ffffa0a0
def y35:=0xf0f0f0f0f0ccf0cc
def y36:=0xf0fafaf0faaafaa
def y37:=0xffffa0a0a0a0a0a0
def y38:=0xa0a0a0a0ffffa0a0
def y39:=0xffff0000eeeeeeee
def y3a:=0xffff0000ffa00000
def y3b:=0x5f005f00000000
def y3c:=0xf0f00000f000000
def y3d:=0xffcc0000ffccffcc
def y3e:=0xf0f0f0fcccccccc
def y3f:=0xf000f00cc00cc
def y3g:=0xfff0fff00000fff0
def y3h:=0xf0f000fff0f0
def y3i:=0xffcfffcfffccffcc
def y3j:=0xcccceeeecceeeeee
def y3k:=0xaa00aaaaaa00aaaa
def y3l:=0x5f0000005f0000
def y3m:=0xffffffffa0a0a0a0
def y3n:=0x5f5f5f5f00000000
def y3o:=0xff0aff0aff0aff0a
def y3p:=0xf5f50000f5f50000
def y3q:=0xffffffffaaaa0000
def y3r:=0x5555ffff00000000
def y3s:=0xffaaffaaff00ff00
def y3t:=0xf0f0ffff00000000
def y3u:=0xff0fff00ff0fff00
def y3v:=0xff0fff0f00000000
def y3w:=0xfffffffff0f00000
def y3x:=0xf000000ff0000
def y3y:=0xf0000000f00000
def y3z:=0xf0000000f0000
def y3A:=0xf000f0f0f000f0f0
def y3B:=0xff00ff00ff0000
def y3C:=0xff000000ff00ff00
def y3D:=0xaaaaaaaa00000000
def y3E:=0xf200f200f200f2
def y3F:=0x88008800880088
def y3G:=0xff22ff22ff22ff22
def y3H:=0x22002200220022
def y3I:=0xcceecceecceeccee
def y3J:=0xcc44cc44cc44cc44
def y3K:=0xfc00fc00fc00fc
def y3L:=0xff0cff0cff0cff0c
def y3M:=0xaa88aa88aa88aa88
def y3N:=0xaa22aa22aa22aa22
def y3O:=0xfc00ff00fc00ff00
def y3P:=0xf300f000f300f000
def y3Q:=0xff33ff30ff33ff30
def y3R:=0x300030003000300
def y3S:=0x303000003030000
def y3T:=0xf0c0f0c0f0c0f0c
def y3U:=0xffcc0000ffcc0000
def y3V:=0x3300000033000000
def y3W:=0xff00cc00ff00cc00
def y3X:=0xcfcccfcccfcccfcc
def y3Y:=0xf0000000f000000
def y3Z:=0xffccccccffcccccc
def y40:=0x3300330033003300
def y41:=0xfff00000fff0000
def y42:=0xffff0f00ffff0f00
def y43:=0xf00ff000f00ff00
def y44:=0xf0f0f000f0f0f0
def y45:=0xf0f0fff0f0f0fff0
def y46:=0x5454545454545454
def y47:=0xfcfc0000fcfc
def y48:=0xaeaeaeaeaeaeaeae
def y49:=0xffff0c0cffff0c0c
def y4a:=0x4444444444444444
def y4b:=0x5050505050505050
def y4c:=0x5500550055005500
def y4d:=0xf0f00030f030
def y4e:=0xaaaa00eeaaee
def y4f:=0xffffff00ffeeffee
def y4g:=0xff000000ee00ee
def y4h:=0xffff5555cc444444
def y4i:=0xf000fff00ff00
def y4j:=0xf0ff0f00f00f000
def y4k:=0x5f5f5f5f5f445f44
def y4l:=0xffff5555ff445544
def y4m:=0xf0fffff0fccffcc
def y4n:=0xa0a000aaa0aa
def y4o:=0xffe0ffe0ffeeffee
def y4p:=0xffeeff00ffeeffee
def y4q:=0xffa00000ffff0000
def y4r:=0xffff0a0aff000a00
def y4s:=0xffff0a0aff0a0a0a
def y4t:=0xffff0000ffccffcc
def y4u:=0xffcc554455445544
def y4v:=0xfff0f000fff0f0
def y4w:=0xffff00cccccc
def y4x:=0xffff0000cccc00cc
def y4y:=0xffff00f0ffff00c0
def y4z:=0xff0f0000ff3f0000
def y4A:=0xaaa0aaa0aaa2aaa2
def y4B:=0xffff000fffff000c
def y4C:=0xfff00000fff30000
def y4D:=0xaa00aaaaaa22aaaa
def y4E:=0xffffff00ffccff00
def y4F:=0xcfcfffffcfccffcc
def y4G:=0xffffafafffaaafaa
def y4H:=0xffffcfcfffcccfcc
def y4I:=0xfffcffffffccffcc
def y4J:=0xcf00cf00cc00cc
def y4K:=0xf00ff0f0f00ff0f0
def y4L:=0xff00ffff00ff0000
def y4M:=0xf0f0f0f0fcc0fcc
def y4N:=0xfff0ff00ff00ff00
def y4O:=0xa0a0aaaaa0aaaaaa
def y4P:=0xee00ee
def y4Q:=0xe0e0e0e0eeeeeeee
def y4R:=0xee00ee00eeeeeeee
def y4S:=0xeeee0000eeeeeeee
def y4T:=0xffa0ffa000000000
def y4U:=0xffa0ffa0
def y4V:=0xff00a000ff00a0
def y4W:=0xffff0000a0a00000
def y4X:=0xff5fff5fff00ff00
def y4Y:=0xa0a00000ffff0000
def y4Z:=0xff0a0000ff0a0000
def y50:=0xff000a00ff000a
def y51:=0xffff00000a0a0000
def y52:=0xfff5fff5ff00ff00
def y53:=0xa0a0000ffff0000
def y54:=0xffff000000aa0000
def y55:=0xaa0000ffff0000
def y56:=0xff55ffffff00ff00
def y57:=0x5555ffff5500ff00
def y58:=0xffffff55ff00ff00
def y59:=0xffaa0000ff000000
def y5a:=0xff000000550000
def y5b:=0xff000000ff00aa
def y5c:=0xff0000aaffaaaa
def y5d:=0xffff0000aaaaaaaa
def y5e:=0xf000f000c000c0
def y5f:=0xf000f000c000c
def y5g:=0xff000000cc0000
def y5h:=0xff000000cc
def y5i:=0xffff0000000f0000
def y5j:=0xfff0fff0fff0
def y5k:=0xfff0fff0fff00000
def y5l:=0xfff00000fff0fff0
def y5m:=0xffff000000f00000
def y5n:=0xf00000ffff0000
def y5o:=0xffff00f000f000f0
def y5p:=0xf000f0ffff00f0
def y5q:=0xff0fffffff00ff00
def y5r:=0xfffffff0ff00ff00
def y5s:=0xffffff0fff00ff00
def y5t:=0xff00f000ff0000
def y5u:=0xf0f0f0ff0f0f0f0
def y5v:=0xf0fff0f000ff0000
def y5w:=0xf0f0f0fff00ff00
def y5x:=0xf0f0f0f0ffff0000
def y5y:=0xffffff00f0f0f000
def y5z:=0xff000000f00000
def y5A:=0xff00fffff000f0f0
def y5B:=0xffff0000f0f0f0f0
def y5C:=0xffffff00fff0ff00
def y5D:=0xff00ffffff00fff0
def y5E:=0xff0000000f0000
def y5F:=0xff000000ff00f0
def y5G:=0xff0000f0fff0f0
def y5H:=0xf0000000ff0000
def y5I:=0xff000f00ff0000
def y5J:=0xf0f0f000ffffff00
def y5K:=0xfff0f0f00ff0000
def y5L:=0xaa00aaaaaaaaaaaa
def y5M:=0xf0f0f0f0f0fff0f0
def y5N:=0xf0f0f0f0f000f0f0
def y5O:=0xaaaa0000aa000000
def y5P:=0xccccffffccccffcc
def y5Q:=0xffffffccffccffcc
def y5R:=0xfff0fffffff0fff0
def y5S:=0xf000f0f0f000f00
def y5T:=0xffffffff0a0a0a0a
def y5U:=0xf5f5f5f500000000
def y5V:=0xffff00aaffff00aa
def y5W:=0xff550000ff550000
def y5X:=0xffffffff00aa00aa
def y5Y:=0xff55ff5500000000
def y5Z:=0xffffffff0000aaaa
def y60:=0xffffaaaaffff0000
def y61:=0x55550000ffff0000
def y62:=0xff00ff00ffaaffaa
def y63:=0xffff0000ffffaaaa
def y64:=0xffff000055550000
def y65:=0xfff0fff0
def y66:=0xffffffff00f000f0
def y67:=0xfffff0f0
def y68:=0xffffffff0000f0f0
def y69:=0xffffffff0f0f0000
def y6a:=0xff00ff00f000f0
def y6b:=0xff00ff00fff0fff0
def y6c:=0xffffffffffffff00
def y6d:=0xff00000000
def y6e:=0xaa000000aa0000
def y6f:=0xccffccffcccccccc
def y6g:=0xffff00ffffff0000
def s0_T:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[]
def s0_d_2:List (List Nat):=[[y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 3:=lSr s0_B s0_l_2 (by decide +kernel)

def s1_T:=0x1a1a1a1a1a1a1a1a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zC (mS (w:=0) s1_B s0_B s0_L (by decide +kernel)) zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,8,16]
def s1_QM:List Nat:=[1,4,32,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0]]
def s1_d_3:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=0) (nx:=[]) (dH s1_P 2 3 [0xe1]) s1_cfg (LN0 true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x8282828282828282
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zC (mS (w:=1) s2_B s0_B s0_L (by decide +kernel)) zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,128]
def s2_QM:List Nat:=[1,4,8,16,32,64]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 1 1 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0]]
def s2_d_3:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=0) (nx:=[]) (dH s2_P 2 3 [0xe1]) s2_cfg (LN0 true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x8e8e8e8e8e8e8e8e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,128]
def s3_QM:List Nat:=[1,16,32,64]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[]
def s3_d_3:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0x2e2e2e2e2e2e2e2e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,32]
def s4_QM:List Nat:=[1,16,64,128]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[]
def s4_d_2:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2:LN true s4_T 2 s4_d_2:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 3:=lSr s4_B s4_l_2 (by decide +kernel)

def s5_T:=0x88b288b288b288b2
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[3,2,1],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,2,1],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true),(0xa0a0a0a0a0a0a0a,3,[1,3],true)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=1) s5_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s5_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s5_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) s5_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=1) s5_B s0_B s0_L (by decide +kernel)) zN))))
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(4,[]),(2,[]),(3,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,4,5,7,11,15],[0,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,16,32,128,2048,32768]
def s5_QM:List Nat:=[1,4,8,64,256,512,1024,4096,8192,16384]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[2,3,4,0,5,7,8,10,6,9,11,12,13,14,15,25],[16,17,18,21,26,27,19,20,22,23,24,28,29,30,31,32],[33,1]]
def s5_d_2:List (List Nat):=[[y0,y2P,yd],[y2j,yd,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2:LN true s5_T 2 s5_d_2:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2:=t16 s5_d_2
theorem s5_n_2:2=s5_d_2.length:=rfl
def s5_d_3:List (List Nat):=[[y14,y5,y2k,y1],[y0,y5,y2Q,yf],[y1o,y14,y2,yd],[y14,y0,yd,yf],[y3E,y0,y5,y1],[y1f,y0,yd,yf],[y0,y5,y2P,y1],[y0,y1S,y2,yd],[y0,y1S,yd,yf],[y2l,y0,yd,yf],[y2j,y5,y2,y1],[y2j,y5,y1,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=2) (nx:=s5_x_2) (dH s5_P 4 4 [0x4488]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3:=t16 s5_d_3
theorem s5_n_3:12=s5_d_3.length:=rfl
def s5_d_4:List (List Nat):=[[y1f,y14,y5,y2,y1],[y0,y5,y2,y1,y2Q],[y3F,y0,y5,y2,y1],[y1o,y14,y5,y2,y1],[y14,y0,y2,y1,yd],[y1w,y14,y0,y2,y1],[y14,y0,y5,y1,yf],[y1f,y0,y5,y2k,y1],[y0,y5,y2k,y1],[y0,y5,y2,y1,y3G],[y3H,y0,y5,y2,y1],[y1f,y0,y2,y1,yd],[y1w,y1f,y0,y2,y1],[y1f,y0,y5,y1,yf],[y0,y5,y3I,y2,y1],[y0,y3J,y5,y2,y1],[y1o,y0,y5,y2,yd],[y3K,y0,y5,y2,y1],[y0,y5,y2,y1,y3L],[y3M,y0,y5,y2,y1],[y1w,y0,y5,y2,yd],[y0,y5,y2,yd,yf],[y0,y5,yd,yf],[y3N,y0,y5,y2,y1],[y0,y1S,y5,y2,y1],[y2l,y0,y5,y2,y1],[y2R,y0,y5,y1,yf],[y0,y1S,y5,y1,yf],[y2l,y0,y5,y1,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4:LN true s5_T 4 s5_d_4:=lSF (nl:=12) (nx:=s5_x_3) (dH s5_P 70 81 [0x14815056018164040e0292020e072a7120e0502200b0006711b1b2002010b00b3122001b10b510b22]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4:=t16 s5_d_4
theorem s5_n_4:29=s5_d_4.length:=rfl
def s5_d_5:List (List Nat):=[[y14,y0,y5,y2,y1],[y1f,y0,y5,y2,y1],[y1o,y0,y5,y2,y1],[y0,y5,y2,yV,y1],[y2S,y0,y5,y2,y1],[y0,y5,y2,y1,yd],[y1w,y0,y5,y2,y1],[y0,y5,y2,y1,yf],[y0,y5,y1,yf],[y1g,y0,y5,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5:LN true s5_T 5 s5_d_5:=lSF (nl:=29) (nx:=s5_x_4) (dH s5_P 173 101 [0x43e00e11851334330060097a040e1b00b10e11b2b3143e000b5b6b70115bbb3bc0e36013e0b81e00e8220e022012bd220e22e0be210e0200209b51b8bf0b3011,0xb41e0b91ba1102021b4500c0110220b417b61b41e10e6220b91c122c220e11e10a0b701e1c302011ba1e0c422c50ea10e71e1]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5:=t16 s5_d_5
theorem s5_n_5:10=s5_d_5.length:=rfl
def s5_d_6:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6:LN true s5_T 6 s5_d_6:=lSF (nl:=10) (nx:=s5_x_5) (dH s5_P 26 30 [0x4383c63001353069017a11b0b10b21]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 7:=lSr s5_B s5_l_6 (by decide +kernel)

def s6_T:=0x3e3e3e3e3e3e3e3e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zC (mS (w:=0) s6_B s0_B s0_L (by decide +kernel)) zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,16,32]
def s6_QM:List Nat:=[1,64,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0]]
def s6_d_3:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=0) (nx:=[]) (dH s6_P 2 3 [0xe1]) s6_cfg (LN0 true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x2828282828282828
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=1) s7_B s0_B s0_L (by decide +kernel)) zN
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[8,32]
def s7_QM:List Nat:=[1,2,4,16,64,128]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 1 1 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0]]
def s7_d_3:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=0) (nx:=[]) (dH s7_P 2 3 [0xe1]) s7_cfg (LN0 true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=lSr s7_B s7_l_3 (by decide +kernel)

def s8_T:=0xacacacacacacacac
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[4,8,32,128]
def s8_QM:List Nat:=[1,2,16,64]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[]
def s8_d_2:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2:LN true s8_T 2 s8_d_2:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 3:=lSr s8_B s8_l_2 (by decide +kernel)

def s9_T:=0xaac0aac0aac0aac
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[2,3,0],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zC (mS (w:=1) s9_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s9_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=2) s9_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s9_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s9_B s8_B s8_L (by decide +kernel)) zN))))
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[],[2]],[2,3,5,7,9,11],[0,1,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[4,8,32,128,512,2048]
def s9_QM:List Nat:=[1,2,16,64,256,1024,4096,8192,16384,32768]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[1,2,3,5,0,4]]
def s9_d_3:List (List Nat):=[[y2R,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3:=t16 s9_d_3
theorem s9_n_3:1=s9_d_3.length:=rfl
def s9_d_4:List (List Nat):=[[y0,y5,y2,y1,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4:LN true s9_T 4 s9_d_4:=lSF (nl:=1) (nx:=s9_x_3) (dH s9_P 5 5 [0x34102]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4:=t16 s9_d_4
theorem s9_n_4:1=s9_d_4.length:=rfl
def s9_d_5:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5:LN true s9_T 5 s9_d_5:=lSF (nl:=1) (nx:=s9_x_4) (dH s9_P 16 18 [0x4e900110e111002325]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=lSr s9_B s9_l_5 (by decide +kernel)

def s10_T:=0x2c2c2c2c2c2c2c2c
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zC (mS (w:=1) s10_B s0_B s0_L (by decide +kernel)) zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[4,8,32]
def s10_QM:List Nat:=[1,2,16,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 1 1 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0]]
def s10_d_3:List (List Nat):=[[y0,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=0) (nx:=[]) (dH s10_P 2 3 [0xe1]) s10_cfg (LN0 true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x2aca2aca2aca2aca
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],true),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mS (w:=1) s11_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s11_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s11_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s11_B s8_B s8_L (by decide +kernel)) zN)))
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(3,[]),(2,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,3,6,7,9,11,13],[0,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,8,64,128,512,2048,8192]
def s11_QM:List Nat:=[1,4,16,32,256,1024,4096,16384,32768]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[2,1,3,0,4]]
def s11_d_4:List (List Nat):=[[y1w,y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4:LN true s11_T 4 s11_d_4:=lSF (nl:=0) (nx:=[]) (dH s11_P 1 1 [0x0]) s11_cfg (LN0 true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4:=t16 s11_d_4
theorem s11_n_4:1=s11_d_4.length:=rfl
def s11_d_5:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5:LN true s11_T 5 s11_d_5:=lSF (nl:=1) (nx:=s11_x_4) (dH s11_P 10 13 [0x3e91e302421e3]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 6:=lSr s11_B s11_l_5 (by decide +kernel)

def s12_T:=0x288028802880288
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=1) s12_B s1_B s1_L (by decide +kernel)) zN
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[8,128,512]
def s12_QM:List Nat:=[1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[0]]
def s12_d_4:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=0) (nx:=[]) (dH s12_P 2 3 [0xe7]) s12_cfg (LN0 true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 5:=lSr s12_B s12_l_4 (by decide +kernel)

def s13_T:=0x3ee03ee03ee03ee
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=0) s13_B s1_B s1_L (by decide +kernel)) zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[2,4,8,32,64,128,256,512]
def s13_QM:List Nat:=[1,16,1024,2048,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0]]
def s13_d_4:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=0) (nx:=[]) (dH s13_P 2 3 [0xe5]) s13_cfg (LN0 true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 5:=lSr s13_B s13_l_4 (by decide +kernel)

def s14_T:=0x388038803880388
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=1) s14_B s1_B s1_L (by decide +kernel)) zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[8,128,256,512]
def s14_QM:List Nat:=[1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0]]
def s14_d_4:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=0) (nx:=[]) (dH s14_P 2 3 [0xe5]) s14_cfg (LN0 true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 5:=lSr s14_B s14_l_4 (by decide +kernel)

def s15_T:=0xaea0aea0aea0aea
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,8,32,64,128,512,2048]
def s15_QM:List Nat:=[1,4,16,256,1024,4096,8192,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[]
def s15_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0xeacaeacaeacaeaca
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[]
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zN
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,8,64,128,512,2048,8192,16384,32768]
def s16_QM:List Nat:=[1,4,16,32,256,1024,4096]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[]
def s16_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 4:=lSr s16_B s16_l_3 (by decide +kernel)

def s17_T:=0x388fa8a0388fa8a
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,7,[4,3,2,1],true),(0x3333333333333333,6,[3,0,2,4],false),(0xf0f0f0f0f0f0f0f,6,[0,3,4,1],false),(0x5555555555555555,5,[3,2,1,4],false),(0xff00ff00ff00ff00,5,[0,2,1,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xffff0000ffff,4,[0,3,2,1],false),(0x1111111111111111,4,[3,2,4],false),(0x5500550055005500,4,[2,1,4],false),(0x3300330033003300,4,[0,2,4],false),(0xf0f00000f0f0000,4,[0,3,1],false),(0x303030303030303,3,[3,0,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0x333300003333,3,[3,0,2],false),(0xf000f000f000f00,3,[0,4,1],false),(0x1100110011001100,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=1) s17_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s17_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s17_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s17_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=8) s17_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=16) s17_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=2) s17_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s17_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s17_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=8) s17_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) s17_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=16) s17_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s17_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=6) s17_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s17_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) s17_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=8) s17_B s0_B s0_L (by decide +kernel)) zN))))))))))))))))
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(1,3,2)]),(12,[]),(6,[]),(4,[]),(5,[]),(10,[]),(11,[]),(0,[(1,3,1)]),(2,[(1,3,1)]),(13,[]),(0,[(3,3,1)]),(2,[(3,3,1)]),(0,[(1,3,0)]),(0,[(3,3,0)]),(7,[]),(0,[(1,2,1)]),(0,[(3,2,1)]),(15,[]),(0,[(1,2,0)]),(1,[(1,2,3)]),(0,[(3,2,0)]),(1,[(3,2,3)]),(0,[(0,1,0)]),(14,[]),(0,[(1,1,0)]),(0,[(2,1,0)]),(0,[(3,1,0)]),(0,[(1,3,2),(1,3,1)]),(0,[(1,3,2),(3,2,1)]),(0,[(1,3,2),(0,4,1)]),(0,[(1,3,2),(3,4,1)]),(0,[(1,3,2),(0,4,0)]),(0,[(1,3,2),(3,4,0)]),(3,[]),(8,[]),(0,[(1,3,1),(0,4,0)]),(9,[]),(16,[]),(2,[(3,3,2),(3,4,0)]),(0,[(3,3,0),(3,4,1)]),(0,[(3,3,0),(2,1,0)]),(0,[(1,2,0),(3,3,4)]),(0,[(1,2,0),(0,1,0)]),(0,[(1,2,0),(0,1,4)]),(1,[(1,2,3),(0,0,4)]),(2,[(0,1,2),(2,0,4)]),(5,[(2,0,3)]),(0,[(0,1,0),(1,2,4)]),(0,[(2,1,0),(1,4,3)]),(0,[(1,3,2),(1,2,0),(0,1,5)]),(5,[(0,1,0)]),(0,[(1,2,0),(3,3,4),(0,1,0)]),(2,[(3,3,2),(3,4,0),(0,1,2)]),(2,[(3,3,2),(0,1,2),(2,0,5)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,3,7,9,11,12,13,14,15,19,23,24,25],[0,2,4,5,6,8,10,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[2,8,128,512,2048,4096,8192,16384,32768,524288,0x800000,0x1000000,0x2000000]
def s17_QM:List Nat:=[1,4,16,32,64,256,1024,65536,131072,262144,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 57 57 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[9,8,12,17,40,25,1,2,4,22,57,47,60,61,63,58],[59,11,62,37,68,5,3,46,69,80,48,64,65,24,16,67],[70,76,77,7,44,14,20,26,66,19,72,41,54,36,71,73],[74,75,45,78,79,6,13,82,83,86,23,90,28,29,55,56],[52,53,30,31,32,33,34,35,38,39,42,43,49,50,51,10],[15,18,81,21,84,85,87,88,89,91,92,93,94,95,27,96],[97,98,99,0]]
def s17_d_4:List (List Nat):=[[y0,y5,y1T,yz,yj],[y2T,y0,y5,y1,yj],[y2m,y5,yV,y19,y3],[yP,yW,y0,yz,y1],[y2n,y2o,y2,y1,y3],[yW,y2n,y2,yz,y1],[y1x,yW,y2,yz,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=0) (nx:=[]) (dH s17_P 4 8 [0x80f03f04]) s17_cfg (LN0 true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4:=t16 s17_d_4
theorem s17_n_4:7=s17_d_4.length:=rfl
def s17_d_5:List (List Nat):=[[y0,y2,y2p,y1,yd,y3],[y0,y5,y1T,y1,y3,yj],[y0,y5,y2p,y1,yj],[y0,y5,yV,yz,y1,yj],[y0,y5,yV,y19,y1,y3],[y0,y5,yV,y19,y3],[y0,y5,y2,y1T,yz,y3],[y2T,y0,y5,y2,y1,y3],[y0,y5,y2,y3O,y1,y3],[y0,y5,y2,y3P,y1,y3],[y0,y5,y2,y2U,yz,y1],[y0,y2q,y2r,y2,y1,y3],[yP,yW,y0,y1,y3],[yP,y0,y5,yz,y1,yj],[y0,y2o,y5,y2,y1,y3],[yW,y0,y5,y2,yz,y1],[yW,y2n,y2,y1,y3],[yW,y0,y2,y1,y3Q,y3],[yW,y0,y2o,y2,y1,y3],[yW,y0,y2,yz,y1],[y1x,y5,y2,yz,y1,yj],[y2m,y5,y2,y19,y1,y3],[y2m,y5,y2,y19,y3],[y1x,y5,y2,y1,y1U,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5:LN true s17_T 5 s17_d_5:=lSF (nl:=7) (nx:=s17_x_4) (dH s17_P 90 126 [0x1223a8228803b430e03abb12b02f05b5002b0ab0b08b40544b00010022b1001b10402c92e0b2242d0d02b7f060290b2d1b7d1b30e1b100b3bf45bcbcb5bfbf]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5:=t16 s17_d_5
theorem s17_n_5:24=s17_d_5.length:=rfl
def s17_d_6:List (List Nat):=[[y0,y2,yV,y1,yd,y3],[yP,y0,y5,yV,y1,y3],[y0,y5,yV,y1,y3,yj],[y0,y5,y2,y1T,y1,y3],[y3R,y0,y5,y2,y1,y3],[y0,y5,y2,y2p,y1,y3],[y3S,y0,y5,y2,y1,y3],[y0,y5,y2,yV,yz,y1,y3],[y1p,y0,y2,y1,yd,y3],[y3T,y0,y5,y2,y1,y3],[y0,y5,y2,y1,y3U,y3],[y3V,y0,y5,y2,y1,y3],[y0,y5,y2,yz,y1,y2s],[y0,y5,y2,y3W,y1,y3],[y1p,y2V,y5,y2,y1,y3],[y2V,y5,y2,y1,y3],[y0,y5,y2,y2U,y1,y3],[y1p,y0,y2q,y5,y2,y1,y3],[y0,y2q,y5,y2,y1,y3],[y1p,y0,y5,y2,yz,y1],[yR,y1p,y0,y5,y2,y1],[y0,y5,y2,y1,yx,y3],[y0,y5,y3X,y2,y1,y3],[y3Y,y0,y5,y2,y1,y3],[y0,y5,y2,y2W,y1,y3],[yP,y0,y5,y1,y3,yj],[yP,y0,y5,y2,yz,y1,y3],[yW,y0,y5,y2,y1,y3],[yW,y0,y2,y1,y3],[y0,y5,y2,yz,y1,yj],[y0,y5,y2,y19,y1,y3],[y0,y5,y2,y19,y3],[y15,y0,y5,y2,y3],[yo,y0,y5,y2,yz,y1],[y1x,y5,y2,yz,y1,y3],[y1x,y5,y2,y1,y3],[y0,y5,y2,y1,y3Z,y3],[y0,y5,y2,yz,y1,y1U,y3],[y0,y5,y2,y1,y1U,y3],[y0,y5,y2r,y2,y1,y3],[y0,y2r,y2,y1,y3],[y0,y5,y2,y1V,y1,y3],[y0,y5,y1V,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6:LN true s17_T 6 s17_d_6:=lSF (nl:=24) (nx:=s17_x_5) (dH s17_P 699 63 [0x2b6f07f071e101e02b621e001001a211bbbb12e410e112f08f0810112e0100922bb0029e10b4220b50010110b10b20b70e11f09e211801e92b48813003b31255,0xf0a2e21200312212ca8f0be20e3a8e310e2b500811c02e15e02f0cd2002e011c120c22e1c20030bbb821200b18282b31032e41e001011b8b8001e40255cb1e72,0x3b62e112b635d253f0d1e30202e01e5225e02b8b82e41e1221cce001e00e41e1b85b851e30eb2c3c32e4f0ef0e4e322b8b822334eff032d024e392422502e6,0x29020200cd11210e0c40f0f442e01e0234e4b9400110220221e623e24400c43e01e33143310131e10e2110011014f104e00e11e0440114e90ea1e04e22e01e0,0x2e21e130022b6225e024e02e3020e24545121200310ea22302e00e020e0101440022bdc50e010e63ce420c5225e02440e3211d310e0922990e092920e22cf02c,0x9e1d40e12d52d620e4c9e50e2bd0e2c60e1d7c7d7d7b10e0cf0c60e030e1c50e1cbcb0010145bce0d845bce1b201212b02b020ef00bce9d9bce200b70e0b02b0,0x20ed1ef600ef20440330e110e0103e10e34554e53bebf3bfbfc7334e2334efe03f11f11334e4221e0212e201e4f12be02030e1142252e4002e00ea12214e20e2,0x1e20e41e5422f13ea0e1b91120ee2204eb0e01e10ec1e34ef70001e030021e3]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6:=t16 s17_d_6
theorem s17_n_6:43=s17_d_6.length:=rfl
def s17_d_7:List (List Nat):=[[y0,y5,y2,yV,y1,y3],[y0,y5,y2,y1,yd,y3],[y40,y0,y5,y2,y1,y3],[y0,y5,y2,y1,y3,y2s],[y1p,y0,y5,y2,y1,y3],[y0,y5,y2,y1,yf,y3],[yP,y0,y5,y2,y1,y3],[y0,y5,y2,y1,y3,yj],[yo,y0,y5,y2,y1,y3],[y0,y5,y2,yz,y1,y3],[y0,y5,y2,y1,y3,yH],[yR,y0,y5,y2,y1,y3],[yb,y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7:LN true s17_T 7 s17_d_7:=lSF (nl:=43) (nx:=s17_x_6) (dH s17_P 464 79 [0x6e1bbef606e37e166a6e77e2b477b57e08b1bada8dabab28b7bac88c8bab3c0101e2f14ef2066a6e61e6c11e271e2cdb62b626e01e2c41e0c81e0dbe461e071e,0xb21e3b91e0c81e3dbeb6e41e9ca2ca21e26e00e1f15ed16ea0060ef00bd0e2c50e21e1bac3e5d3c3cf60e12d42b320bab91e1d5d61e16e0c3eb16e1011c116e,0x2001601120e13c610c71e207e01e2f16e81ef3001e3710e41e2d81e00112cee4112d92b221e10e02be0e1cbf17122107e0cee717b47e01e2002001e00100dc07,0x7dd101f18ef6000b50e092920e21060e2f190f1a0e2dc0e8de0e2f1b0f1c0e210f1d0e1dfe4010e0b30e3be0e010e2dfed0e1c22c220edf000e115ecf1ef1f5e,0x91c01011ccf20cc13b91e20bd03c630f21f22003be00110dd00de00f000e01e20e01e30e11e10e2f23e41ef600ea10e31e00e250e0f011100f24f250e1160e75,0x1e1f01ee10e01e20e1c70ec101e051e0f021e9f26f271e1070e01151e10f02e801e901e10e11e30]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7:=t16 s17_d_7
theorem s17_n_7:13=s17_d_7.length:=rfl
def s17_d_8:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8:LN true s17_T 8 s17_d_8:=lSF (nl:=13) (nx:=s17_x_7) (dH s17_P 26 41 [0xf28ed6a676b46b56b16b27b77b37c07c1cdc4b9bd]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 9:=lSr s17_B s17_l_8 (by decide +kernel)

def s18_T:=0x88b2bab288b2bab2
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(0xffff0000ffff0000,7,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=16) s18_B s5_B s5_L (by decide +kernel)) zN
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,4,5,7,9,11,12,13,15,17,20,21,23,27,31],[0,2,3,6,8,10,14,16,18,19,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,16,32,128,512,2048,4096,8192,32768,131072,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s18_QM:List Nat:=[1,4,8,64,256,1024,16384,65536,262144,524288,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 21 21 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20]]
def s18_d_7:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7:LN true s18_T 7 s18_d_7:=lSF (nl:=0) (nx:=[]) (dH s18_P 24 37 [0x123456789ab0e2b1b2b3b4b5b6b7b8e3b9ec]) s18_cfg (LN0 true s18_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 8:=lSr s18_B s18_l_7 (by decide +kernel)

def s19_T:=0x828a828a828a828a
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=1) s19_B s10_B s10_L (by decide +kernel)) zN
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,8,128,512,32768]
def s19_QM:List Nat:=[1,4,16,32,64,256,1024,2048,4096,8192,16384]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0]]
def s19_d_4:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=0) (nx:=[]) (dH s19_P 2 3 [0xe7]) s19_cfg (LN0 true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 5:=lSr s19_B s19_l_4 (by decide +kernel)

def s20_T:=0x88fa88fa88fa88fa
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[]
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zN
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s20_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[]
def s20_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 4:=lSr s20_B s20_l_3 (by decide +kernel)

def s21_T:=0xaee0aee0aee0aee
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[]
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zN
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[2,4,8,32,64,128,512,2048]
def s21_QM:List Nat:=[1,16,256,1024,4096,8192,16384,32768]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[]
def s21_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 4:=lSr s21_B s21_l_3 (by decide +kernel)

def s22_T:=0xaeef0ee0aeef0ee
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(0x3333333333333333,6,[0,2,3,4],false),(0xcccccccccccccccc,5,[3,4,2,0],true),(0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x2222222222222222,4,[3,2,4],true),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x5050505050505050,3,[1,3,4],false),(0x555500005555,3,[2,1,3],false),(0x2200220022002200,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=0) s22_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=2) s22_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s22_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=16) s22_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=1) s22_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=10) s22_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=4) s22_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s22_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=9) s22_B s0_B s0_L (by decide +kernel)) zN))))))))
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(4,[]),(8,[]),(7,[]),(6,[]),(1,[]),(2,[]),(3,[]),(5,[]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(5,[(2,0,1)]),(0,[(2,1,3),(3,1,3)]),(0,[(3,1,3),(3,4,2)]),(5,[(0,2,0)]),(0,[(2,1,3),(3,1,3),(3,5,2)])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,2,3,5,6,7,12,13,14,15,17,18,19,21,22,23,25,27],[0,4,8,9,10,11,16,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[2,4,8,32,64,128,4096,8192,16384,32768,131072,262144,524288,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s22_QM:List Nat:=[1,16,256,512,1024,2048,65536,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 18 18 16383 18 14 16384 (oL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[2,3,4,6,7,5,18,19,20,21,22,23,26,8,45,0],[24,27,28,32,33,25,29,30,31,34,35,37,38,11,41,42],[44,1,17,13,14,15,16,9,36,10,39,40,43,12,46,47],[48,49,50,51]]
def s22_d_3:List (List Nat):=[[yo,y0,y1y,yd],[y0,y5,y2t,y1y]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=0) (nx:=[]) (dH s22_P 0 0 []) s22_cfg (LN0 true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3:=t16 s22_d_3
theorem s22_n_3:2=s22_d_3.length:=rfl
def s22_d_4:List (List Nat):=[[y0,y2,y1y,yd,y3],[yc,yo,y0,y1,yd],[y2u,y5,y1,y3,y2X],[yo,y0,y5,y1y,y1],[yc,y0,y5,y2t,y1],[y2v,y5,y2Y,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=2) (nx:=s22_x_3) (dH s22_P 7 8 [0x667671c7]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4:=t16 s22_d_4
theorem s22_n_4:6=s22_d_4.length:=rfl
def s22_d_5:List (List Nat):=[[yX,ya,y2,y1,y3],[yY,ya,y2,y1,y3],[yc,y0,ya,y2,y1,y3],[y0,yq,y2,y1,yd,y3],[y0,y2,y1,yd,y3,yj],[yc,y0,y2,y1,yd,y3],[yo,y0,y2,y1,yd,y3],[y2u,y5,y2,y1,y3],[yP,y0,y5,y1a,y3],[y0,y5,y1a,y1,y3,yj],[yo,y0,y5,y1a,y1,y3],[y2u,y5,y1a,y1,y3],[y0,y5,y1a,y1,y3,y2X],[y41,y0,y5,y1a,y1,y3],[yP,y0,y5,yq,y1,y3],[yc,yP,y0,y5,y1,y3],[yP,y0,y5,y1,y3,y42],[yP,y0,y5,y2W,y1,y3],[y43,y0,y5,y2,y1,y3],[yR,y0,y5,yq,y2,y1],[y0,y5,y2,yz,y1,yj],[y0,y5,y2,y19,y1,y3],[y0,y5,y2,y1y,y1,y3],[yc,yo,y0,y5,y1],[yc,y0,y5,y2,yz,y1],[y0,y5,y2t,y2,y1,y3],[yR,yo,y0,y5,y2,y1],[yR,y0,y5,y2,yz],[y0,y5,y2,yz,y1,y1U],[y44,y0,y5,y2,yz,y1],[y2v,y5,y2,y1,y3],[yR,y2v,y5,y2,y1],[yR,y0,y5,y2,y45,y1],[yR,y0,y5,y2Y,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=lSF (nl:=6) (nx:=s22_x_4) (dH s22_P 128 27 [0x10e2110e11e00102e00e4120e0112206771e10e11e002e00e123313c80e03300228300831250e03115002045060390441391e0a117c910150ca002a13014e00e,0x1e40e1120e14e0b040cb0e24b0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5:=t16 s22_d_5
theorem s22_n_5:34=s22_d_5.length:=rfl
def s22_d_6:List (List Nat):=[[y0,ya,y2,y1,y3],[yl,y0,y5,y2,y1,y3],[yX,y0,y5,y2,y1,y3],[yY,y0,y5,y2,y1,y3],[yr,y0,y5,y2,y1,y3],[y0,y2,y1,yd,y3],[y0,y5,y1a,y2,y1,y3],[y0,y5,y1a,y1,y3],[yP,y0,y5,y2,y1,y3],[yP,y0,y5,y1,y3],[y0,y5,yq,y2,y1,y3],[y0,y5,y2,y1,y3,yj],[yc,y0,y5,y2,y1,y3],[yo,y0,y5,y2,y1,y3],[y0,y5,y2,yz,y1,y3],[y0,y5,y2,yz,y1],[yR,y0,y5,y2,y1,y3],[yR,y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=lSF (nl:=34) (nx:=s22_x_5) (dH s22_P 353 102 [0xe460e570ef6012820e31e10550e61e40110e11e001e10550e61e206001e00e41e001e10550e012e10e470e3110e112001e10550e012e10e41e10e1120efe09a,0xb0b50ef403ba330e2350e92214410e020b13b63b70e9bb0e8b2b20eab103bc3bd0e820550e22014410e920b10e0b82b920e5b2e000b102be2bf20efb01e65019,0xcc13300cd113b831e1c02e5acee2b62212e1c14cf4403e0001055011300d0228c21122b0c23b93e01c3c441e255012200d11e1b5d2b72e11c31c51e80150e712,0x31001c1c4110e31b3110ef50b2b20e51d3d410e4b30e340d5040550e03223110edc044c501b30e5d600b2e004d74d80b30efd0]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6:=t16 s22_d_6
theorem s22_n_6:18=s22_d_6.length:=rfl
def s22_d_7:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7:LN true s22_T 7 s22_d_7:=lSF (nl:=18) (nx:=s22_x_6) (dH s22_P 37 61 [0xb4b46b4e07c68c60e190a00b4e2b0b4e4b5ba00b1b6b7bbbcbdb8b90bebf0]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 8:=lSr s22_B s22_l_7 (by decide +kernel)

def s23_T:=0xaaacc000aaacc
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=0) s23_B s9_B s9_L (by decide +kernel)) zN
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[2,3,6,7,9,11,13,15,17,19],[0,1,4,5,8,10,12,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[4,8,64,128,512,2048,8192,32768,131072,524288]
def s23_QM:List Nat:=[1,2,16,32,256,1024,4096,16384,65536,262144,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 5 5 0x3fffff 10 22 0x400000 (oL [0x100000400001,0x4000010000040,0x100000400001000,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,2,3,4]]
def s23_d_6:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6:LN true s23_T 6 s23_d_6:=lSF (nl:=0) (nx:=[]) (dH s23_P 7 11 [0x123e24ef81]) s23_cfg (LN0 true s23_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 7:=lSr s23_B s23_l_6 (by decide +kernel)

def s24_T:=0xaaaafc00aaaafc
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=0) s24_B s9_B s9_L (by decide +kernel)) zN
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[],[1],[3],[1,3]],[2,3,4,5,6,7,9,11,13,15,17,19,21,23],[0,1,8,10,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[4,8,16,32,64,128,512,2048,8192,32768,131072,524288,0x200000,0x800000]
def s24_QM:List Nat:=[1,2,256,1024,4096,16384,65536,262144,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 1 1 262143 14 18 262144 (oL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0]]
def s24_d_6:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=lSF (nl:=0) (nx:=[]) (dH s24_P 2 5 [0xef32]) s24_cfg (LN0 true s24_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 7:=lSr s24_B s24_l_6 (by decide +kernel)

def s25_T:=0xac00ac00ac00ac
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[]
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zN
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[4,8,32,128]
def s25_QM:List Nat:=[1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[]
def s25_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=0) (nx:=[]) (dH s25_P 0 0 []) s25_cfg (LN0 true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 4:=lSr s25_B s25_l_3 (by decide +kernel)

def s26_T:=0x88ba88ba88ba88ba
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[]
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zN
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[2,8,16,32,128,2048,32768]
def s26_QM:List Nat:=[1,4,64,256,512,1024,4096,8192,16384]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[]
def s26_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3:LN true s26_T 3 s26_d_3:=lSF (nl:=0) (nx:=[]) (dH s26_P 0 0 []) s26_cfg (LN0 true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 4:=lSr s26_B s26_l_3 (by decide +kernel)

def s27_T:=0xaafeae00aafeae
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(0x5555555555555555,4,[3,1,2,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xcccccccccccccccc,4,[4,3,2,0],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x555500005555,3,[3,1,2],false),(0x3030303030303030,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=0) s27_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=0) s27_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) s27_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=0) s27_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) s27_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s27_B s4_B s4_L (by decide +kernel)) zN)))))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(1,[]),(5,[]),(3,[]),(4,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[1,2,3,5,7,9,10,11,12,13,14,15,17,19,21,23],[0,4,6,8,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[2,4,8,32,128,512,1024,2048,4096,8192,16384,32768,131072,524288,0x200000,0x800000]
def s27_QM:List Nat:=[1,16,64,256,65536,262144,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 6 6 65535 16 16 65536 (oL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[3,5,1,4,0,6,7,12,13,8,9,10,11,2,14,15],[16,17,18,19]]
def s27_d_4:List (List Nat):=[[ya,y2,y1,y2w,y3],[y5,y2Z,y1,y2w,y3],[y46,y0,y2,y1,y3],[y47,y0,y2,y1,y3],[y0,y48,y2,y1,y3],[y0,y2,y1,y3,y49],[y30,yR,y0,y2,y1],[yR,y0,y5,y1,yj]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=0) (nx:=[]) (dH s27_P 2 3 [0xe1]) s27_cfg (LN0 true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:8=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[y0,ya,y2,y1,y3],[y4a,y0,y2,y1,y3],[y0,y5,y2Z,y1,y3],[y4b,y0,y5,y1,y3],[y0,y5,y2,y1,y2w,y3],[y4c,y0,y5,y2,y1,y3],[y0,y2,yV,y1,y3],[y2S,y0,y2,y1,y3],[y0,y2,y1,y3,y2s],[y30,y0,y2,y1,y3],[y0,y5,y1,y3,yj],[yc,y0,y5,y1,y3],[y0,y5,y2,y1,y3,yH],[yR,y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=8) (nx:=s27_x_4) (dH s27_P 90 105 [0x1244542021e022001e606400110e0100331e35603290e03032ab00e0b100330031e320e0110e0201e171e300180033113e001e178]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5:=t16 s27_d_5
theorem s27_n_5:14=s27_d_5.length:=rfl
def s27_d_6:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=14) (nx:=s27_x_5) (dH s27_P 49 59 [0x4252b2640903a4b04b141e0007080020202b30b42303030b53b601b7b81]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=lSr s27_B s27_l_6 (by decide +kernel)

def s28_T:=0xaafcaafcaafcaafc
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=0) s28_B s8_B s8_L (by decide +kernel)) zN
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[4,8,16,32,64,128,512,2048,8192,32768]
def s28_QM:List Nat:=[1,2,256,1024,4096,16384]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0]]
def s28_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3:LN true s28_T 3 s28_d_3:=lSF (nl:=0) (nx:=[]) (dH s28_P 1 1 [0x0]) s28_cfg (LN0 true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 4:=lSr s28_B s28_l_3 (by decide +kernel)

def s29_T:=0xeefaeefaeefaeefa
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[]
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zN
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s29_QM:List Nat:=[1,4,256,4096]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[]
def s29_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3:LN true s29_T 3 s29_d_3:=lSF (nl:=0) (nx:=[]) (dH s29_P 0 0 []) s29_cfg (LN0 true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 4:=lSr s29_B s29_l_3 (by decide +kernel)

def s30_T:=0xeaeaffcceaeaffcc
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,16,17),(1,0,2),(2,18,22),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(0x5555555555555555,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0xff00ff00ff00ff,4,[1,0,4,2],false),(0x303030303030303,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=0) s30_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) s30_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=4) s30_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=0) s30_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s30_B s8_B s8_L (by decide +kernel)) zN))))
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(4,[]),(3,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,4,5,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s30_QM:List Nat:=[1,2,16,32,65536,262144,0x100000,0x1000000,0x4000000,0x10000000]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 5 5 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,0x40100401]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[5,2,0,1,3,6,4]]
def s30_d_3:List (List Nat):=[[y31,y5,y2,yH]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3:LN true s30_T 3 s30_d_3:=lSF (nl:=0) (nx:=[]) (dH s30_P 0 0 []) s30_cfg (LN0 true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3:=t16 s30_d_3
theorem s30_n_3:1=s30_d_3.length:=rfl
def s30_d_4:List (List Nat):=[[y31,y5,y2,y1,y3],[y0,y5,y2,y3,yH]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=1) (nx:=s30_x_3) (dH s30_P 2 2 [0x0]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4:=t16 s30_d_4
theorem s30_n_4:2=s30_d_4.length:=rfl
def s30_d_5:List (List Nat):=[[y0,y5,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5:LN true s30_T 5 s30_d_5:=lSF (nl:=2) (nx:=s30_x_4) (dH s30_P 10 12 [0x2e00314e0156]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 6:=lSr s30_B s30_l_5 (by decide +kernel)

def s31_T:=0xa8eea8eea8eea8ee
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s3_B s3_L (by decide +kernel)) zN
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[2,4,8,32,64,128,2048,8192,32768]
def s31_QM:List Nat:=[1,16,256,512,1024,4096,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0]]
def s31_d_4:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=0) (nx:=[]) (dH s31_P 2 3 [0xe3]) s31_cfg (LN0 true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 5:=lSr s31_B s31_l_4 (by decide +kernel)

def s32_T:=0xffe0ffe0ffe0ffe
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=0) s32_B s6_B s6_L (by decide +kernel)) zN
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[],[0],[2],[0,2]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[2,4,8,16,32,64,128,256,512,1024,2048]
def s32_QM:List Nat:=[1,4096,8192,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0]]
def s32_d_4:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=0) (nx:=[]) (dH s32_P 2 3 [0xea]) s32_cfg (LN0 true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 5:=lSr s32_B s32_l_4 (by decide +kernel)

def s33_T:=0xaca0aca0aca0aca
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=2) s33_B s4_B s4_L (by decide +kernel)) zN
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[2,8,64,128,512,2048]
def s33_QM:List Nat:=[1,4,16,32,256,1024,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0]]
def s33_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3:LN true s33_T 3 s33_d_3:=lSF (nl:=0) (nx:=[]) (dH s33_P 1 1 [0x0]) s33_cfg (LN0 true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 4:=lSr s33_B s33_l_3 (by decide +kernel)

def s34_T:=0x8f808f808f808f8
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=1) s34_B s4_B s4_L (by decide +kernel)) zN
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[],[0]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[8,16,32,64,128,2048]
def s34_QM:List Nat:=[1,2,4,256,512,1024,4096,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[0]]
def s34_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3:LN true s34_T 3 s34_d_3:=lSF (nl:=0) (nx:=[]) (dH s34_P 1 1 [0x0]) s34_cfg (LN0 true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 4:=lSr s34_B s34_l_3 (by decide +kernel)

def s35_T:=0xefe0efe0efe0efe
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[(0x5555555555555555,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zC (mS (w:=0) s35_B s4_B s4_L (by decide +kernel)) zN
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048]
def s35_QM:List Nat:=[1,256,4096,8192,16384,32768]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[[0]]
def s35_d_3:List (List Nat):=[[y0,y5,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3:LN true s35_T 3 s35_d_3:=lSF (nl:=0) (nx:=[]) (dH s35_P 1 1 [0x0]) s35_cfg (LN0 true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 4:=lSr s35_B s35_l_3 (by decide +kernel)

def stop_T:=0xfa0a0ffeea0ee
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,8,24),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0x3333333333333333,9,[0,2,3,4,5],false),(0xcccccccccccccccc,8,[5,4,3,2,0],true),(0xff00ff00ff00ff,8,[0,1,4,5,2],false),(0x5555555555555555,7,[4,1,2,3,5],false),(0xaaaaaaaaaaaaaaaa,7,[5,4,3,2],true),(0xf0f0f0f0f0f0f0f,7,[4,0,1,3,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0x2222222222222222,7,[5,4,3,2],true),(0x8888888888888888,7,[5,4,3,2],true),(0xffffffff,6,[4,0,2,1,3],false),(0x505050505050505,6,[4,1,3,5],false),(0x303030303030303,6,[4,0,3,5],false),(0x33003300330033,6,[0,4,5,2],false),(0x1111111111111111,5,[4,3,2,5],false),(0x4444444444444444,5,[5,3,2,4],true),(0x5555000055550000,5,[1,3,2,5],false),(0xcccccccc00000000,5,[0,2,3,4],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0x55005500550055,4,[1,4,5,2],false),(0xc0c0c0c0c0c0c0c,4,[3,5,4],true),(0xcc00cc00cc00cc00,4,[0,2,4,5],false),(0x33333333,4,[0,4,3,2],false),(0xf000f000f000f,4,[4,0,1,5],false),(0xf000f000f000f0,4,[0,1,4,5],false),(0xf0f0f0f,4,[4,0,1,3],false),(0xff000000ff,4,[0,2,1,5],false),(0xff000000ff0000,4,[0,1,5,2],false),(65535,4,[0,2,1,3],false),(0x101010101010101,4,[4,3,5],false),(0x404040404040404,4,[3,5,4],true),(0x202020202020202,4,[3,5,4],true),(0x1111000011110000,4,[3,2,5],false),(0x2200220022002200,3,[2,4,5],false),(0x50505050,3,[4,1,3],false),(0x55000000550000,3,[1,5,2],false),(0x3000300030003,3,[4,0,5],false),(0xc000c000c000c000,3,[0,4,5],false),(0x3030303,3,[4,0,3],false),(0x33000000330000,3,[0,5,2],false),(0x101000001010000,3,[3,5],false),(0x22002200000000,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=0) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=2) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) stop_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=1) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=4) stop_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=1) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=3) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) stop_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=0) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=2) stop_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=16) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=34) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=16) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=0) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=2) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=10) stop_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=0) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=4) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=0) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=16) stop_B s35_B s35_L (by decide +kernel)) (zC (mS (w:=0) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=2) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=16) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=9) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=4) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=16) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=14) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=16) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=16) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=33) stop_B s0_B s0_L (by decide +kernel)) zN))))))))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(7,[]),(2,[]),(2,[(1,0,1)]),(10,[]),(1,[]),(8,[]),(2,[(0,0,4)]),(15,[]),(6,[]),(2,[(2,0,4)]),(40,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(9,[]),(2,[(1,1,3)]),(0,[(1,1,2)]),(7,[(1,3,2)]),(0,[(2,1,2)]),(17,[]),(0,[(0,1,3)]),(2,[(0,4,2)]),(0,[(1,1,3)]),(7,[(1,3,1)]),(2,[(1,4,2)]),(0,[(2,1,3)]),(2,[(2,4,2)]),(0,[(3,1,3)]),(7,[(3,3,1)]),(2,[(3,4,2)]),(0,[(0,1,4)]),(2,[(0,4,3)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(7,[(3,3,0)]),(2,[(3,4,3)]),(0,[(1,2,3)]),(7,[(1,2,1)]),(7,[(3,2,1)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(7,[(0,1,0)]),(2,[(0,2,3)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(2,[(3,2,3)]),(7,[(3,1,0)]),(2,[(1,0,1),(0,0,4)]),(2,[(1,0,1),(2,0,2)]),(10,[(2,1,2)]),(13,[]),(31,[]),(39,[]),(28,[]),(6,[(1,0,1)]),(33,[]),(2,[(1,0,1),(1,4,2)]),(36,[]),(2,[(1,0,1),(3,4,2)]),(34,[]),(20,[]),(10,[(1,2,3)]),(10,[(3,2,3)]),(1,[(3,1,0)]),(8,[(1,3,2)]),(18,[]),(8,[(1,3,1)]),(2,[(0,0,4),(1,5,2)]),(8,[(3,3,1)]),(2,[(0,0,4),(3,5,2)]),(27,[]),(8,[(3,3,0)]),(2,[(0,0,4),(3,4,2)]),(26,[]),(32,[]),(1,[(3,2,1)]),(8,[(3,2,1)]),(3,[(1,3,4)]),(1,[(1,2,0)]),(5,[(1,3,4)]),(1,[(3,2,0)]),(5,[(3,3,4)]),(1,[(0,1,0)]),(8,[(0,1,0)]),(1,[(2,1,0)]),(8,[(2,3,2)]),(0,[(2,0,1),(1,5,2)]),(30,[]),(8,[(2,3,1)]),(2,[(2,0,4),(1,5,2)]),(8,[(0,3,1)]),(2,[(2,0,4),(3,5,2)]),(8,[(0,3,0)]),(0,[(2,0,1),(3,5,4)]),(6,[(1,2,4)]),(8,[(1,1,2)]),(0,[(0,0,3),(1,5,2)]),(25,[]),(8,[(3,1,0)]),(0,[(0,0,3),(3,5,4)]),(3,[(1,1,3)]),(5,[(1,2,3)]),(6,[(1,1,2)]),(1,[(1,3,1)]),(1,[(2,3,1)]),(4,[(2,3,1)]),(7,[(2,3,1)]),(12,[]),(9,[(1,3,4)]),(2,[(2,1,3)]),(4,[(3,1,0)]),(5,[(1,2,4)]),(6,[(1,1,4)]),(3,[(1,1,4)]),(1,[(2,3,2)]),(24,[]),(2,[(1,1,3),(0,4,2)]),(2,[(1,1,3),(1,4,2)]),(4,[(1,3,1)]),(2,[(1,1,3),(2,4,2)]),(2,[(1,1,3),(3,4,2)]),(11,[]),(1,[(1,2,1)]),(4,[(1,2,1)]),(0,[(1,1,2),(2,1,3)]),(0,[(1,1,2),(1,2,4)]),(0,[(1,1,2),(0,5,3)]),(7,[(1,3,2),(0,4,1)]),(0,[(1,1,2),(0,5,4)]),(6,[(1,3,4)]),(6,[(2,3,4)]),(0,[(0,1,3),(1,5,2)]),(0,[(0,1,3),(3,5,4)]),(0,[(0,1,3),(1,2,4)]),(2,[(1,4,2),(0,4,3)]),(7,[(1,3,1),(3,2,4)]),(23,[]),(0,[(1,1,3),(3,2,5)]),(0,[(1,1,3),(1,2,4)]),(2,[(1,4,2),(0,2,3)]),(0,[(1,1,3),(0,5,4)]),(7,[(1,3,1),(0,4,0)]),(2,[(1,4,2),(0,5,3)]),(0,[(2,1,3),(1,5,2)]),(22,[]),(0,[(2,1,3),(1,5,4)]),(0,[(2,1,3),(3,5,4)]),(2,[(2,4,2),(3,4,2)]),(0,[(2,1,3),(3,1,4)]),(2,[(2,4,2),(3,4,3)]),(0,[(2,1,3),(1,2,4)]),(0,[(2,1,3),(3,2,4)]),(2,[(2,4,2),(0,2,3)]),(0,[(3,1,3),(1,2,4)]),(0,[(0,1,4),(1,5,2)]),(2,[(0,4,3),(1,5,2)]),(1,[(1,3,0)]),(0,[(1,1,4),(0,3,4)]),(0,[(1,1,4),(0,3,5)]),(1,[(2,3,0)]),(0,[(3,1,4),(3,5,0)]),(2,[(3,4,3),(3,5,0)]),(0,[(3,1,4),(1,5,2)]),(2,[(3,4,3),(1,5,2)]),(0,[(3,1,4),(3,5,3)]),(7,[(3,3,0),(3,4,1)]),(0,[(3,1,4),(3,2,3)]),(1,[(1,1,0)]),(0,[(3,1,4),(2,3,4)]),(0,[(1,2,3),(0,5,4)]),(7,[(3,2,1),(1,4,3)]),(0,[(3,2,3),(1,5,1)]),(7,[(3,2,1),(2,4,3)]),(0,[(3,2,3),(2,5,1)]),(0,[(3,2,3),(0,5,4)]),(0,[(3,2,3),(3,5,4)]),(0,[(3,2,3),(1,2,4)]),(0,[(3,2,3),(0,3,4)]),(29,[]),(16,[]),(0,[(1,2,4),(0,1,5)]),(0,[(1,2,4),(3,1,5)]),(0,[(1,2,4),(0,3,4)]),(0,[(1,2,4),(0,3,5)]),(0,[(1,2,4),(3,3,5)]),(0,[(3,2,4),(0,3,4)]),(0,[(0,3,4),(2,0,5)]),(2,[(0,2,3),(2,0,5)]),(2,[(0,2,3),(1,1,5)]),(0,[(0,3,4),(1,1,5)]),(2,[(0,2,3),(1,4,5)]),(2,[(0,2,3),(2,4,5)]),(0,[(0,3,4),(1,2,5)]),(2,[(0,2,3),(3,5,3)]),(0,[(2,3,4),(1,5,1)]),(0,[(2,3,4),(3,5,1)]),(2,[(3,2,3),(1,5,1)]),(0,[(3,3,4),(1,5,2)]),(7,[(3,1,0),(1,4,2)]),(0,[(3,3,4),(3,5,2)]),(1,[(0,4,3),(1,5,1)]),(2,[(1,0,1),(0,0,4),(1,6,2)]),(2,[(1,0,1),(0,0,4),(3,4,2)]),(5,[(1,1,2),(1,3,4)]),(5,[(1,1,2),(3,3,4)]),(4,[(1,3,2),(0,4,1)]),(1,[(1,3,2),(0,5,1)]),(2,[(1,0,1),(0,4,2)]),(10,[(0,2,3)]),(1,[(1,3,1),(0,5,0)]),(4,[(3,3,0),(3,4,1)]),(1,[(3,3,0),(3,5,1)]),(10,[(1,2,3),(0,0,4)]),(1,[(3,1,0),(1,5,2)]),(4,[(3,1,0),(1,4,2)]),(6,[(1,0,2)]),(8,[(1,3,2),(0,1,0)]),(8,[(1,3,2),(0,4,1)]),(8,[(1,3,2),(0,4,0)]),(0,[(0,0,1),(1,5,2),(0,6,4)]),(8,[(1,3,2),(2,4,0)]),(8,[(1,3,2),(2,1,0)]),(7,[(1,3,1),(1,3,2)]),(8,[(1,3,1),(1,3,2)]),(6,[(1,0,3)]),(7,[(1,3,1),(3,3,0)]),(8,[(1,3,1),(3,3,0)]),(7,[(1,3,1),(0,1,0)]),(8,[(1,3,1),(0,1,0)]),(6,[(3,0,3)]),(2,[(0,0,4),(0,4,2)]),(8,[(3,3,0),(1,4,2)]),(8,[(3,3,0),(3,4,1)]),(8,[(3,2,1),(1,4,3)]),(8,[(1,2,0),(3,3,4)]),(1,[(1,2,0),(0,1,0)]),(1,[(1,2,0),(0,1,5)]),(3,[(1,3,4),(0,0,5)]),(5,[(1,3,4),(0,0,5)]),(8,[(1,2,0),(0,1,4)]),(7,[(0,1,0),(1,3,4)]),(8,[(0,1,0),(1,3,4)]),(1,[(2,4,3),(1,5,1)]),(8,[(1,2,0),(3,1,4)]),(1,[(1,2,0),(3,3,5)]),(1,[(2,1,0),(1,5,3)]),(8,[(0,3,1),(1,4,2)]),(1,[(0,3,1),(1,5,2)]),(1,[(0,3,1),(3,5,0)]),(8,[(0,3,1),(3,4,0)]),(1,[(0,3,1),(1,3,1)]),(38,[]),(12,[(0,3,1)]),(5,[(1,2,3),(2,5,4)]),(2,[(0,4,2),(2,1,3)]),(1,[(1,3,1),(0,3,0)]),(6,[(1,1,2),(2,5,4)]),(12,[(1,3,1)]),(3,[(1,1,3),(2,5,4)]),(2,[(1,4,2),(2,1,3)]),(4,[(1,3,1),(0,4,0)]),(1,[(2,3,1),(3,5,0)]),(4,[(2,3,1),(3,4,0)]),(8,[(2,3,1),(3,4,0)]),(7,[(2,3,1),(3,4,0)]),(2,[(2,4,2),(3,5,3)]),(1,[(2,3,1),(3,3,1)]),(3,[(1,1,3),(3,2,4)]),(1,[(2,3,1),(3,3,0)]),(4,[(2,3,1),(3,3,0)]),(12,[(2,3,1)]),(2,[(2,4,2),(2,1,3)]),(1,[(3,3,1),(3,5,0)]),(12,[(3,3,1)]),(2,[(3,4,2),(2,1,3)]),(8,[(0,3,0),(1,4,2)]),(1,[(0,3,0),(1,5,2)]),(1,[(0,3,0),(1,5,1)]),(1,[(0,3,0),(3,5,1)]),(1,[(3,3,0),(1,5,1)]),(8,[(0,1,0),(2,3,4)]),(1,[(0,1,0),(2,3,5)]),(35,[]),(7,[(1,3,2),(2,3,1)]),(1,[(1,3,2),(2,3,1)]),(1,[(1,3,2),(2,5,1)]),(1,[(2,3,2),(1,5,1)]),(1,[(2,3,2),(3,5,1)]),(4,[(0,3,1),(1,4,2)]),(37,[]),(5,[(1,2,4),(3,3,5)]),(9,[(3,4,3)]),(4,[(1,3,1),(3,2,4)]),(3,[(1,1,4),(3,3,5)]),(4,[(2,3,1),(1,4,2)]),(0,[(1,1,2),(2,1,3),(1,2,4)]),(2,[(2,4,2),(0,4,3)]),(0,[(1,1,2),(1,2,4),(0,5,3)]),(0,[(1,1,2),(1,2,4),(0,5,4)]),(0,[(1,1,2),(1,2,4),(0,3,4)]),(6,[(1,2,4),(2,3,4)]),(0,[(1,1,2),(1,2,4),(0,3,6)]),(2,[(0,4,2),(3,2,3)]),(0,[(1,1,2),(0,5,4),(3,6,3)]),(2,[(3,2,3),(3,5,4)]),(2,[(3,4,3),(1,4,2)]),(0,[(0,1,3),(1,5,2),(1,2,4)]),(7,[(0,3,1),(1,4,2)]),(0,[(0,1,3),(3,5,4),(1,6,2)]),(5,[(1,3,4),(1,2,5)]),(0,[(0,1,3),(1,2,4),(3,5,6)]),(2,[(0,4,2),(3,5,3)]),(0,[(0,1,3),(1,2,4),(3,1,6)]),(0,[(0,1,3),(1,2,4),(0,3,6)]),(0,[(1,1,3),(3,2,5),(1,2,4)]),(0,[(1,1,3),(1,2,4),(0,3,6)]),(0,[(1,1,3),(1,2,4),(0,5,4)]),(0,[(1,1,3),(1,2,4),(0,5,6)]),(0,[(1,1,3),(0,5,4),(1,2,6)]),(0,[(2,1,3),(1,5,2),(1,2,4)]),(7,[(2,3,1),(1,4,2)]),(0,[(2,1,3),(3,5,4),(1,2,4)]),(0,[(2,1,3),(3,1,4),(1,6,2)]),(0,[(2,1,3),(1,2,4),(3,5,6)]),(0,[(2,1,3),(1,2,4),(3,1,6)]),(0,[(2,1,3),(1,2,4),(0,3,6)]),(0,[(3,1,3),(1,2,4),(0,3,6)]),(2,[(0,4,3),(1,1,5)]),(16,[(1,1,2)]),(2,[(0,4,3),(0,5,2)]),(2,[(3,4,3),(1,1,5)]),(0,[(3,1,4),(1,5,2),(3,2,3)]),(0,[(3,1,4),(1,5,2),(0,6,3)]),(6,[(0,2,3)]),(0,[(3,1,4),(1,5,2),(3,6,3)]),(0,[(3,1,4),(3,5,3),(1,6,2)]),(0,[(3,1,4),(3,5,3),(3,2,3)]),(0,[(3,1,4),(3,2,3),(1,6,5)]),(1,[(1,2,0),(3,1,5)]),(0,[(3,2,3),(1,2,4),(3,1,6)]),(0,[(3,2,3),(1,2,4),(0,3,4)]),(14,[]),(1,[(1,2,0),(0,3,5)]),(0,[(1,2,4),(3,1,5),(3,6,3)]),(0,[(1,2,4),(3,1,5),(0,3,4)]),(0,[(1,2,4),(3,1,5),(3,6,0)]),(0,[(1,2,4),(3,1,5),(1,6,3)]),(0,[(1,2,4),(0,3,4),(2,0,6)]),(0,[(1,2,4),(0,3,4),(3,6,5)]),(9,[(3,0,4)]),(16,[(2,0,3)]),(0,[(1,2,4),(0,3,5),(2,0,6)]),(0,[(1,2,4),(0,3,5),(1,1,6)]),(0,[(1,2,4),(0,3,5),(0,1,6)]),(0,[(1,2,4),(0,3,5),(2,1,6)]),(0,[(1,2,4),(0,3,5),(3,1,6)]),(0,[(0,3,4),(1,0,5),(1,1,5)]),(0,[(0,3,4),(2,0,5),(1,2,5)]),(2,[(0,2,3),(2,0,5),(1,6,1)]),(2,[(0,2,3),(2,0,5),(1,4,5)]),(0,[(0,3,4),(3,2,5)]),(16,[(2,3,2)]),(1,[(3,1,0),(3,5,2)]),(1,[(0,4,3),(1,5,1),(1,3,2)]),(6,[(1,0,1),(1,0,3)]),(1,[(0,4,3),(1,5,1),(3,3,0)]),(1,[(0,4,3),(1,5,1),(0,1,0)]),(22,[(1,1,2)]),(1,[(0,4,3),(1,3,2),(0,6,1)]),(2,[(1,0,1),(0,0,4),(0,4,2)]),(1,[(0,4,3),(3,3,0),(3,6,1)]),(5,[(1,1,2),(1,3,4),(0,0,6)]),(1,[(0,4,3),(0,1,0),(1,5,6)]),(10,[(1,2,3),(0,2,3)]),(10,[(0,2,3),(3,4,0)]),(2,[(0,0,4),(1,5,2),(0,4,2)]),(7,[(1,3,1),(1,3,2),(0,5,1)]),(8,[(1,3,1),(1,3,2),(0,5,1)]),(8,[(1,3,2),(1,2,0),(3,3,5)]),(3,[(3,2,4),(1,5,3),(0,6,0)]),(1,[(0,3,1),(1,3,1),(3,5,6)]),(12,[(2,3,1),(3,4,2)]),(21,[]),(0,[(1,1,2),(2,1,3),(1,2,4),(3,6,7)]),(0,[(1,1,2),(2,1,3),(1,2,4),(0,5,4)]),(0,[(1,1,2),(1,2,4),(0,5,3),(0,3,4)]),(0,[(1,1,2),(1,2,4),(0,5,4),(3,7,3)]),(2,[(0,4,3),(3,5,2)]),(0,[(1,1,2),(1,2,4),(0,3,6),(2,0,7)]),(0,[(1,1,2),(1,2,4),(0,3,6),(2,1,7)]),(10,[(1,2,3),(1,1,4)]),(0,[(2,1,3),(3,5,4),(1,2,4),(3,1,7)]),(0,[(2,1,3),(3,5,4),(1,2,4),(0,3,7)]),(3,[(1,3,4),(1,1,5)]),(0,[(3,2,3),(1,2,4),(3,1,6),(0,3,4)]),(19,[]),(9,[(1,3,4),(3,0,4)]),(1,[(1,2,0),(0,1,5),(2,4,6)]),(0,[(1,2,4),(3,1,5),(3,6,0),(3,6,3)]),(0,[(1,2,4),(3,1,5),(3,6,0),(0,3,4)]),(0,[(1,2,4),(3,1,5),(0,3,4),(2,0,7)]),(0,[(1,2,4),(0,3,4),(3,2,6)]),(0,[(1,2,4),(0,3,5),(0,1,6),(2,0,7)]),(2,[(0,2,3),(3,5,3),(1,1,6)]),(1,[(0,1,0),(3,5,0),(1,6,2)]),(1,[(0,4,3),(1,5,1),(1,3,2),(0,7,1)]),(2,[(1,0,1),(0,0,4),(1,6,2),(0,4,2)]),(10,[(1,2,3),(0,2,3),(3,5,0)]),(8,[(1,3,2),(1,2,0),(3,3,5),(0,4,0)]),(0,[(1,1,2),(2,1,3),(1,2,4),(3,6,7),(0,5,4)]),(0,[(1,1,2),(2,1,3),(1,2,4),(0,5,4),(3,8,3)]),(0,[(1,1,2),(2,1,3),(1,2,4),(3,6,7),(0,5,4),(3,9,3)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[1,2,3,5,6,7,13,15,17,18,19,21,22,23,24,25,26,27,28,29,30,31,37,39,45,47,48,49,50,51],[0,4,8,9,10,11,12,14,16,20,32,33,34,35,36,38,40,41,42,43,44,46,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[2,4,8,32,64,128,8192,32768,131072,262144,524288,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x2000000000,0x8000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000]
def stop_QM:List Nat:=[1,16,256,512,1024,2048,4096,16384,65536,0x100000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 416 416 0x3ffffffff 30 34 0x400000000 (oL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[11,56,61,14,74,59,4,9,101,1,6,2,8,112,119,83],[183,105,44,115,45,87,49,39,26,58,216,241,242,17,98,65],[116,106,24,19,72,81,257,75,21,294,31,78,94,15,68,293],[416,355,295,23,3,420,255,77,80,35,417,421,418,419,425,426],[182,108,201,36,422,424,217,7,191,430,433,440,279,148,260,104],[134,187,423,427,428,429,432,441,442,96,240,67,431,435,443,489],[63,69,91,117,673,43,439,446,457,243,200,107,607,48,436,437],[455,313,458,467,470,487,140,496,497,507,515,516,123,674,680,55],[82,434,444,445,448,453,454,460,465,481,491,495,510,354,512,514],[517,523,71,110,111,602,622,623,651,652,665,28,438,447,456,459],[461,463,468,472,473,476,304,484,486,490,492,499,504,506,509,518],[520,521,525,534,583,584,597,598,604,195,618,621,625,645,671,672],[345,197,12,13,400,449,451,462,464,474,475,477,353,479,480,483],[488,493,494,498,502,503,505,508,511,513,519,522,51,215,533,535],[541,543,546,549,550,551,557,559,560,577,578,581,592,156,614,620],[626,627,637,638,639,641,649,653,664,667,668,675,682,708,38,79],[88,89,29,158,204,450,452,469,471,482,485]]
def stop_d_2:List (List Nat):=[[y0,yZ,y1W]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2:LN true stop_T 2 stop_d_2:=lSF (nl:=0) (nx:=[]) (dH stop_P 0 0 []) stop_cfg (LN0 true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2:=t16 stop_d_2
theorem stop_n_2:1=stop_d_2.length:=rfl
def stop_d_3:List (List Nat):=[[yJ,y2x,yt,y3],[yM,yJ,ya,y3],[y0,y5,yZ,yK],[yc,y0,yZ,yi],[y9,y0,yt,y1W],[y10,y0,yZ,yi],[y0,y2,yZ,yD]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=1) (nx:=stop_x_2) (dH stop_P 2 4 [0xd5d5]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:7=stop_d_3.length:=rfl
def stop_d_4:List (List Nat):=[[ya,yx,yy,y4,y6],[ya,yt,y3,yy,y6],[yJ,y2x,yf,y3,y4],[yJ,ya,yx,y3,y4],[yJ,ya,yt,y3],[yM,yl,ya,y3,y6],[y1z,y2,y1,y1A,y4],[yM,yJ,y0,y5,y3],[yM,y0,y5,yK,y6],[y9,y0,y5,yt,yK],[yc,yM,y0,y6,yi],[yc,y32,y0,y3,y6],[yc,y9,y0,yt,yi],[yc,y0,y5,yZ,y6],[y1X,y0,y2,y7,yi],[y1B,y0,y2,yx,y6],[y0,y2,yZ,y3,yi],[y10,y9,y0,yt,yi],[y9,y0,y2,yZ,yi],[y9,y0,y2,yt,yD],[y9,y0,yf,y1W,y4],[y2y,y2,yf,yD,y4],[y4d,y0,yf,yD,y4],[y10,y0,y5,yZ,y6],[y0,y2,y1,yD,y11],[y0,y2,yk,y7,yD],[y2y,y2,yk,yD,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4:LN true stop_T 4 stop_d_4:=lSF (nl:=7) (nx:=stop_x_3) (dH stop_P 34 71 [0x550d5550d5055df5dfdff015fd19ff01f02f02f01f02f02daf00f00f092f090daf01f00]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4:=t16 stop_d_4
theorem stop_n_4:27=stop_d_4.length:=rfl
def stop_d_5_0:List (List Nat):=[[ya,yf,y3,yy,y4,y6],[ya,y1,yx,yy,y4],[ya,y1,yt,y3,yy,y4],[ya,y1,yQ,y3,yy,y4],[ya,y2,y1,y7,yy,y6],[ya,y2,y1,y8,yy,y4],[ya,y2,y1,y3,y33,y4],[yJ,ya,yf,y3,y4],[yl,ya,yx,y3,y4,y6],[yl,ya,yt,y3,y6],[yM,yl,ya,y1,y3,y4],[yl,ya,y1,y1C,y3,y4],[ya,yN,y34,y1,y3,y4],[yJ,y2x,y2,y1,y3,y4],[yJ,ya,y2,y1,y7,y3],[ya,y2,y1,y3,y1A,y4],[ya,y2,y1,y8,y1A,y4],[y1z,yl,y2,y1,y8,y4],[y4e,y2,y1,y3,y1Y,y4],[yr,y1z,y2,y1,y8,y4],[y0,y2,y1D,y7,y3,yB],[y0,y2,y1,y7,y3,y4f],[y4g,y0,y2,y1,y7,y3],[yM,y0,ya,y2,y3,y6],[y0,y2,y2z,y7,y3,y6],[y0,y5,y2,y1E,y7,y1Z],[y0,y5,yx,yy,y4,y6],[y0,y5,yt,y3,yy,y6],[yJ,y0,y5,yx,y3,y4],[yJ,y0,y5,yt,y3],[yM,yl,y0,y5,y3,y6],[y1F,y0,y5,yN,y1,y4],[yF,y0,yA,y3,yj,y4],[yF,y0,y2,y2A,y3,y4],[yT,y0,y2,y2B,yd,y3],[yn,y1G,y0,y1,y3,y4],[yp,y2,y1,y8,y4h,y4],[yh,y20,y0,y2,yk,y3],[y0,y5,yt,y3,yK,y6],[y9,y0,y5,yf,yK,y4],[yc,y0,yt,y3,y6,yi],[yc,y9,y0,yf,y4,yi],[yc,yM,y0,y5,y6],[yc,y4i,y0,y5,y3,y6],[yc,y9,y0,y5,yt,y6],[y0,y5,yf,y3,y1q,y6],[y1X,y0,y2,y3,y4,yi],[y0,y2,yx,y7,y6,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=27) (nx:=stop_x_4) (dH stop_P 124 115 [0xd50df15fd1991fd1991d5fd19a5e11df55110e0f010e3f02220da00500d5f025e00df5e10da05005f0050e05f00bf0e02f0111500f090f090e2f005fd19b1d55,0xdf5f025505fd19c0e0da0e05e1f175f17f00205fd19df0af03f03f04f18f19f195e1b3f0a4f1afd19bfd19bf04fd19e4f03f1af194f0ef0ef21]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[y9,y0,y2,yx,y4,yi],[yM,y0,y2,y3,y6,yi],[y32,y0,y2,y3,y6],[y9,y0,y2,yt,y3,yi],[y9,y0,y2,yt,yi],[y1B,y0,y2,yf,y3,y6],[y9,y0,y2,yf,y7,yi],[y0,y2,yf,yD,y3,y4],[y10,y9,y0,yf,y4,yi],[y9,y0,y2,y21,y4,yi],[y9,y0,y2,yf,yD,y4],[y0,y2,yf,yD,y4],[y0,y5,yu,yx,y7,y6],[y1X,y0,y5,y2,y7,y6],[y1r,y0,y5,y2,yx,y6],[y0,y5,y2,yZ,y3,y6],[y9,yM,y0,y5,y2,y6],[y10,y9,y0,y5,yt,y6],[y9,y0,y5,y2,yZ,y6],[y0,y5,y2,y21,y7,y6],[y4j,y0,y5,y1,y3,y4],[y0,yq,y2,y1,yD,y4],[y9,y0,y2,y1,y11,yi],[y9,ye,y0,y5,y1,y11],[yc,y0,y2,y1,yD,y4],[y9,yb,y0,y2,y7,yi],[y9,yb,y0,y2,yD,y4],[yI,yS,y1,y3,y4,yi],[ye,y4k,yI,y1,y3,y4],[y0,yS,y35,y1,y3,y4],[ym,y1B,y2,y1,y3,y6],[ym,y9,y2,y1,y7,yi],[y9,y0,y2,yk,y7,yi],[y9,y0,y2,y1,y7,yD],[yp,y2,y1,y8,y4l,y4],[yp,y22,y2,y1,y8,y4],[y23,y2,y1,y8,y4,yi],[y4m,y0,y2,y1,y8,y4],[y0,y2,yk,yD,y3,y4],[y9,y0,y2,y1,y1W,y4],[y10,y0,y2,y1,yD,y4],[y0,y1H,y2,y1,yD,y4],[y9,y0,y2,yk,yD,y4],[y0,y2,yk,yD,y4],[y2y,y9,y2,y1,yD,y4],[y9,y20,y0,y2,yD,y4],[y0,y5,yu,y1s,y7,y6],[y5,y2,y1,y3,y24,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=27) (nx:=stop_x_4) (dH stop_P 98 54 [0xf89f1bf04002f182e1f1b2f19f89f0f2f46f89f220e4f890f21f8902f33f0f2f892200f220e0f34002f61f0ef1bf1a4b3f03f2bf0ff2b4f4620f1020f100020,0x200f1cf1c0e2110f1c00f33200f10200f1c00f1d22f1c00f1d0e1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y5,y2,y1,y8,y24,y4],[y36,y5,y2,y1,y8,y4],[y23,ye,y5,y1,y8,y4],[yI,y5,yS,y1,y8,y4],[y9,yI,y5,yS,y1,y4],[y9,ye,yI,y5,y1,y7],[ye,y5,y1,y3,y24,y4],[ye,y5,y1,y8,y24,y4],[y4n,ye,y5,y1,y8,y4],[y9,y12,yI,y5,y1,y4],[ym,y9,ye,y5,y1,y7],[y9,ye,y0,y5,yk,y7],[ye,y36,y5,y1,y8,y4],[yp,ye,y5,y1h,y8,y4],[yp,ye,y5,y1,y8,y1I]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=27) (nx:=stop_x_4) (dH stop_P 2 2 [0x0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2))
def stop_x_5:=t16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5:111=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[ya,y1,yf,y3,yy,y4],[yv,ya,y1,y3,yy,y4],[ya,y2,y1,y3,yy,y4,y6],[yC,ya,y2,y1,y3,yy,y4],[ya,y2,y1,y7,yy,y4],[yl,y2,y1,y3,y4,y25],[y1i,yv,yl,y1,y3,y4],[yl,y2,y1,y1D,y3,y4],[yU,yl,y1,yf,y3,y4],[yU,yv,yl,y1,y3,y4],[yl,ya,yf,y3,y4,y6],[yl,ya,y1,yx,y3,y4],[yl,ya,y1,yt,y3,y4],[yl,ya,y1,yQ,y3,y4],[yl,ya,yN,y1,y3,y4],[y1F,ya,y2,y1,y3,y4],[yJ,ya,y2,y1,y3,y4],[yl,ya,y2,y1,y7,y3,y6],[yl,ya,y2,y1,y8,y3,y4],[yl,ya,y2,y1,y8,y4],[ya,y2,y1,y3,y37,y4],[y38,ya,y2,y1,y3,y4],[yr,y2,y1,y3,y4,y25],[yr,y2,y1,y1D,y3,y4],[yr,yb,ya,y2,y3,y4,y6],[ya,y2,y1,y3,y1Y,y4],[yr,ye,ya,y1,y3,y4],[yr,ya,y2,y1,y7,y3,y6],[yr,ya,y2,y1,y8,y3,y4],[yr,ya,y2,y1,y8,y4],[yr,ya,y2,y1,y3,yB,y4],[yr,ya,yG,y1,y3,y4],[yb,y0,y2,y3,y4,y25],[y0,y2,y1,y1D,y7,y3],[y0,y2,y1,y39,y3,y4],[y0,y2,y1,y7,y39,y3],[yU,y0,y2,y1,y7,y3,yB],[y0,ya,y2,yx,y3,y4,y6],[y0,ya,y2,yt,y3,y6],[yM,y0,ya,y2,y1,y3,y4],[y0,y2,y1,y4o,y3,y4],[y0,ya,y2,y1,y1C,y3,y4],[yb,y0,ya,y2,y7,y3,y6],[ym,ya,y2,y1,y7,y3,y6],[y26,y0,y2,y1,y7,y3,y6],[yp,ya,y2,y1,y8,y3,y4],[y1z,y0,y2,y1,y8,y3,y4],[yp,ya,y2,y1,y8,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 517 61 [0xfd16f1e2fd16f1e0d5fd0cdfd1701df1101001f01fd1701155fd1711f02fd170e11e001011fd1711e2fd1711e055fc91d501fd170daf001f091fc911fd17005f,0xd1721151e151151e151e05da551ea001e00e110e41e10e41ef000e11e00e0110e11e10e31e001e30011001e05f1e110e51e7001150e0d55e10f170e1f0a220f0,0x3001011050e21e2fd17301e1df11fd1741fd1741e12f0afd175225e205e1f015e00e05e00510e1f03005f0455c4020e0f02c40e0220020200f182001e0f1901e,0x5fd1761fd17612e11e02551e22e01e12e11221e02212fd0cd00f1a010e22110e122f1722c420e0200f0e0daf0e1501f211f00c00112fd1772c00e020f1bc00e0,0xf0f0e1fd177200fd1781151e051e051e45e01e20e0110e51e00e01e70e31e90e1110110e3f4610055110e15e005e0005e00e21010e01c00c0fd1770e2f220e01,0x1e0550e31001e501e2f33001e1f340e21e30e11e40115511f34f610e3f33f340e2f0a05e0002f03220550e15002fd179fd17905f2b50e111f045fd17af2b1e2,0x1e20e1f1801bf011bf01e001f1010010e110010f22c00c0fd1770e2d600]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[y1z,y0,y2,y1,y8,y4],[ym,ya,y2,y1,y3,yB,y4],[y0,y2,y1,y2z,y7,y3,y4],[y26,y0,y2,y1,y3,yB,y4],[y0,y2,y1,y2z,y3,y4],[y0,y2,y1,y4p,y3,y4],[y0,y5,y2,yE,y7,y3,y6],[y0,y5,y2,yE,y8,y3,y4],[y0,y5,y2,yE,y8,y4],[y0,y5,y2,y1E,y3,y4,y1Z],[y0,y5,y2,y1E,yE,y7,y4],[y0,y5,y2,yE,y7,y3,y1Z],[y0,y5,y2,yE,y3a,y3,y4],[y0,y5,y2,yE,y3a,y4],[y0,y5,y2,y4q,yE,y3,y4],[yh,y3b,y0,y5,y2,yE,y3],[y0,y5,yf,y3,yy,y4,y6],[y0,y5,y1,yx,yy,y4],[y0,y5,y1,yt,y3,yy,y4],[y0,y5,y1,yQ,y3,yy,y4],[y0,y5,y2,y1,y7,yy,y6],[y0,y5,y2,y1,y8,yy,y4],[y0,y5,y2,y1,y3,y33,y4],[yJ,y0,y5,yf,y3,y4],[yl,y0,y5,yx,y3,y4,y6],[yl,y0,y5,yt,y3,y6],[yM,yl,y0,y5,y1,y3,y4],[yo,yJ,y0,y5,y1,y3,y4],[yo,yl,y0,y5,y1,y8,y4],[yl,y0,y5,y1,y1C,y3,y4],[y0,y5,yN,y34,y1,y3,y4],[yb,yl,y0,y5,yN,y1,y4],[yv,y1F,y0,y5,y1,y3,y4],[y1F,y0,y5,y2,y3,y4,y6],[yb,yJ,y0,y5,y2,y3,y4],[yJ,y0,y5,y2,y1,y7,y3],[y0,y5,y2,y1,y3,y1A,y4],[y0,y5,y2,y1,y8,y1A,y4],[y3c,yl,y0,y5,y1,y8,y4],[y0,y5,y2,y1,y8,y27,y4],[y0,y5,y2,y1,y3,y4r,y4],[y0,y5,y2,y1,y8,y4s,y4],[ye,y0,y5,y1J,y3,y4],[y0,y5,y2,y1J,y7,y3,y6],[ye,y0,y5,y1,y3,y1I],[y0,yd,y1b,y3,yj,y4],[yF,y0,y2,y1b,y3,y4],[y1K,y0,y1,yd,y3,yj,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 226 127 [0xd6e10e3f0f0e1d6001001200f100e02e001e2001e20e11e50011410120e1c02e00e1f1c10f1cf1c10120e1c02e00e11d5fd0e2f1d0f231511df11fd17bfd17bf,0xd17c1fd17bfd17bfd17d1f1dfd17b5e1f011f235f020da501f0010f09020e15fd17e0e4f170e3f475e0f485e000f1df47f0a5e3f235e10f4800f030e05005500,0x5f2c50e05f04f2c5522fd17ff180f19f6220f6202121521f0e50f21020e0f1bc0020e02100120e0c0020e02e102e000105e400551e12dbe0d0e1cbfd0fadbdb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[y1G,y0,y1,yd,y3,y4],[y0,yd,yA,y3,yj,y4],[yF,y0,yL,y1,y3,yj,y4],[y28,y0,y2,y1,yd,y3,y4],[y0,y2,y1,yd,y3,y1q,y4],[yF,y0,y2,y1,y3,y11],[yF,yc,yv,y0,y1,y3,y4],[yc,y0,y2,y1L,yd,y3,y4],[y0,y2,yd,y1M,y3,y4],[yF,y0,y2,yA,y3,y4],[yF,y1t,y0,y2,y1,y3,y4],[yF,y16,y2,y1,y3,y4],[y0,y2,yd,y2A,y3,y4],[yF,y0,yN,y2,y1,y3,y4],[y0,y2,y1,y4t,y3,y4],[yF,ym,y2,y1,y3,y4],[yF,y0,y2,yk,y3,y4],[ym,y2,y1,y4u,y7,y3,y4],[ym,y2,y1,yd,y3,y17,y4],[ym,y2C,y2,y1,y3,y4],[y2C,y0,y2,y1,y3,y17,y4],[y0,y2,yk,yd,y7,y3],[yT,y0,y2,y1,yd,y3],[yh,y0,y2,yk,yd,y3],[y0,y2,yk,y3d,y3,y4],[yc,y0,yf,y3,y4,yg,y6],[y1G,y0,y1,y3,y4,yg],[yn,y0,yq,y1,y3,yj,y4],[y12,y0,y2,y1,y3,y4,yg],[y0,yA,y3,yj,y4,yg],[y3e,y0,y1,y3,yj,y4],[yn,y0,yL,y1,y3,yj,y4],[yn,y0,y2,y1c,y3,y4],[yc,yn,yo,y0,y1,y3,y4],[yc,y0,y1,yQ,y3,y4,yg],[y4v,y0,y2,y1,y3,y4,yg],[y0,y2,y1,y3,yK,y4,yg],[yc,y0,y2,y1,y8,y4,yg],[yn,y0,y2,yA,y3,y4],[y3f,y0,y2,y1,y3,y4],[y3f,y0,y2,yA,y3,y4],[yn,y0,y2,y1,y3,y1N,y4],[yn,y1t,y0,y2,y1,y3,y4],[yn,y16,y2,y1,y3,y4],[yn,y0,y2,yQ,y3,y4],[yn,y0,y2,y1,y3,y1u,y4],[yn,y0,yN,y2,y1,y3,y4],[yn,y0,y2,y7,y3,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 213 76 [0x1e1fd180db1e3002f492e1112f4920fd10afd10a11fd181b2e022f0501e2221e22b2221100110e3f49cbe0020cbcccc0e3b20d0e128802f8a0f8a0e3fd1820e5,0xb7e10e0b20e1110e22b200b7e30e1118811018e00e0fca0e71e80e31e004411fd180f8b11f8b0e01e22e31e12211001e0022d0e11100f8b0d4411010d40010e3,0x220e32ce0e32e20e32ce0020f11f112e200f11f112e0ce0e0ce02e00e92d4e00e3d70e1d70e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[y9,y0,y2,y1,y7,yg],[yp,y2,y1,y8,y4,yg],[y18,y0,y2,y1,y8,y4,yg],[y4w,y0,y2,y1,y8,y4],[y9,y0,y2,yk,y4,yg],[y9,y0,y2,y1,y4x,y4],[yn,y0,y2,y1,y3,y4y,y4],[yn,y0,y2,y1,y4z,y3,y4],[yn,y4A,y2,y1,y3,y4],[yn,y0,y2,y1,y3,y4B,y4],[yn,y0,y2,y1,y4C,y3,y4],[yn,y4D,y2,y1,y3,y4],[yn,y0,y2,y3,y4E,y4],[ym,yn,y2,y1,y3,y4],[yn,y0,y2,y3,yB,y4],[y20,y0,y2,y1,y3,y4],[yn,y0,y2,yk,y3,y4],[yT,y0,y2,y1,y3,yg],[yh,y0,y2,yk,y3,yg],[y20,y0,y2,yk,y3,y4],[y0,y5,yf,y3,yK,y4,y6],[yc,y0,yf,y3,y4,y6,yi],[yc,y0,y5,yt,y3,y6],[yc,y0,y5,yf,y7,y3,y6],[yh,yc,y0,y5,yf,y3,y6],[yc,y0,y5,yf,y8,y4,y6],[yc,y9,y0,y5,yf,y4,y6],[yc,yM,y0,y5,y1,y4],[y0,y5,y1,yf,y3,y1q,y4],[yc,y0,y5,yf,y3,yB,y4],[y0,y2,yx,y3,y4,y6,yi],[y0,y2,yt,y3,y6,yi],[y0,y2,yf,y7,y3,y6,yi],[y9,y0,y2,yf,y3,y4,yi],[y9,y0,y2,yf,y4,yi],[y0,y5,yu,yx,y3,y4,y6],[y0,y5,yu,yf,y7,y3,y6],[y1X,y0,y5,y2,y3,y4,y6],[y0,y5,y2,yx,y7,y6],[y9,y0,y5,y2,yx,y4,y6],[yM,y0,y5,y2,y3,y6],[y0,y5,y2,yt,y8,y6],[y9,y0,y5,y2,yt,y3,y6],[y9,y0,y5,y2,yt,y6],[y0,y5,y2,yA,y8,y4],[y9,y0,y5,y2,yf,y7,y6],[y0,y5,y2,y3g,y3,y6],[y9,y0,y5,y2,yf,y8,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 316 85 [0x1e000101e000110e0fcb0e0440e7440e31e2020e0110e4110011001e10ce02e00e32e00eafd1290ef002e20e72e10e3d70e91e40f4a0020fd0dafd0da2e20e02,0x20d7f4a5fd183f4bb4f35f63f36f2dfd11255b3e02b3f4bfd179fd17944f63fd1844e1f374f644f4cf65445f124e0f35f2df4c15e1fd17afd17a884484f3744f,0x65440b2f8cf66f8dfd1000e12f632e1b2f4db20b20fd1d200f380f670e1b2f66fccf390fcd2f2df8d2f38f39f6822f690f39f8e0f8f0e520f670e4b3f6ab3f6a,0x3f8cf9045e5f66fd1854e1f6a54f904fd1de4f8d0f9114e2f92f2bfd186f2cf6b45f4dfd18644b34f37fd187f6b4f930e24e20024004e004020b32f923f382f,0x4cf91f93420f4e2fcef91440e320e0f670e1f910e342e00e224f94f39f91f910e5f6bf12f120330e42114]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[yp,y5,y2,yf,y8,y4,y6],[y18,y0,y5,yf,y8,y4,y6],[y0,y5,y2,y21,y3,y4,y6],[y10,y9,y0,y5,yf,y4,y6],[y9,y0,y5,y2,y21,y4,y6],[y0,y5,y2,yk,yx,y4],[y1G,y0,y5,y1,y3,y4,y6],[y12,y0,y5,y1,y3,yj,y4],[y0,y5,yq,y1,y3,y2D,y4],[y12,y0,y2,y1,y3,y4,yi],[ye,y0,yq,y1,y3,y4,yi],[y0,yq,y2,y1,y8,y4,yi],[y9,y0,yq,y2,y1,y4,yi],[ye,y12,y0,y5,y1,y3,y4],[y12,y0,y5,y2,y1,y8,y4],[y9,y12,y0,y5,y2,y1,y4],[y12,y0,y4F,y2,y1,y3,y4],[ye,y0,y5,yq,y1,y8,y4],[y9,ye,y0,y5,yq,y1,y4],[y0,yA,y2E,y3,yj,y4],[y0,y5,y1s,yA,yj,y4],[y0,y5,yL,y1,y3,y2D,y4],[y15,y0,y5,y2,y7,y3,y6],[yh,y15,y0,y5,y2,y3,y6],[y28,y0,y5,y2,y1,y3,y6],[y0,y5,y2,y1,y3,y1q,y6],[y3h,y0,y5,y2,y1,y3,y4],[y5,y2,y1,y8,y1j,yj,y4],[yp,y5,y2,y1,y8,yj,y4],[y3h,y0,y5,y2,y1,y8,y4],[y0,y5,y2,y1c,y7,y3,y6],[yh,y0,y5,y2,y1c,y3,y6],[y0,y2,y1,y3,y11,y6,yi],[ye,y0,y5,y1,y3,y11,y6],[y0,y5,y2,y1,y8,y11,y6],[y9,y0,y5,y2,y1,y11,y6],[yo,y0,y5,y1,y3,yK,y4],[yc,y0,y1,yQ,y3i,y3,y4],[yc,y0,y5,y1,y1C,y4],[yv,y0,y5,y1,y3,yK,y4],[yc,y0,y5,y2,y1,y8,y4],[yh,yc,yb,y0,y5,y2,y6],[y0,y2,y1,y3,yK,y4,yi],[ye,y0,y5,y1,y3,yK,y4],[y0,y5,y2,y1,y8,yK,y4],[y9,y0,y5,y2,y1,yK,y4],[y5,y2,y1,y3,yK,y4G,y4],[y0,y2,y1,y3,yK,y4H,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 156 25 [0xfd18844fd18944103f94f35f68f4e1f94f690f911e22e011221e0f6c1fd180141f6c2f6c2001fd18a120e01fcf20c420020e120e022bf001e42e6f491e14e12e,0x1e0412015f6bf6b0e01f36fd182f6dfd11ee0fd18bf3afd18cc11f6d11f3a110d4f3bfd17ffd17f22bfbf448e144140fd18d0d401fd1810520e0c020e1120f3,0x5001a0e01afd18a2d420fd181]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[yc,ye,y0,y1,y3,y4,yi],[yc,y0,y2,y1,y8,y4,yi],[yc,y9,y0,y2,y1,y4,yi],[yc,ye,y0,y5,y1,y8,y4],[yc,y9,ye,y0,y5,y1,y4],[yc,y5,y2,y1,y8,y1j,y4],[yc,y0,y2,y1,y8,y1O,y4],[y0,y2,y1M,y4I,y3,y4],[y0,y5,y2,y1s,y1M,y4],[y16,y5,y2,y1,y8,y4],[y4J,y0,y2,yQ,y3,y4],[y0,y2,yk,y1k,y3,y4],[y0,y5,y4K,y1,y3,y4],[y0,y5,y2,y1,y4L,y3],[y0,y5,y2,y1,y1l,y8],[y0,y2,yk,y3,y4,yi],[ye,y0,y5,yk,y3,y4],[y0,y5,y2,yk,y8,y4],[yb,y0,y2,y7,y3,y6,yi],[y9,yb,y0,y2,y3,y4,yi],[y9,yb,y0,y2,y4,yi],[yb,y0,y5,yu,y7,y3,y6],[yb,ye,y0,y5,y7,y3,y6],[y9,yb,ye,y0,y5,y3,y4],[y9,yb,y0,y5,y2,y7,y6],[y4M,y0,y1,y3,y4],[y0,y2,y1,y3,y1m,y4,yi],[y0,yS,y2,y1,y3,y4,yi],[ye,yI,y1,y3,y4,yi],[ye,y0,y1,y3,y1m,y4,yi],[ye,y0,yS,y1,y3,y4,yi],[ye,y0,y35,y1,y3,y4],[ym,y2,y1,y7,y3,y6,yi],[y1r,y0,y2,y1,y7,y3,yi],[y1B,y0,y2,y1,y7,y3,y6],[y1B,y0,y2,y1,y3,y6],[y9,y0,y2,y1,y7,y3,yi],[y9,y0,y2,y1,y7,yi],[yp,y2,y1,y8,y3,y4,yi],[y22,y0,y2,y1,y8,y3,y4],[yp,y2,y1,y8,y4,yi],[y0,y29,y2,y1,y8,y4,yi],[y18,y0,y2,y1,y8,y4,yi],[y22,y0,y2,y1,y8,y4],[y22,y0,y2,y1,y4],[y9,y0,y2,yk,y3,y4,yi],[y9,y0,y2,y1,yD,y3,y4],[y10,y9,y0,y2,y1,y4,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 264 50 [0x11020f6df95f2d00f3a1e22e11e02e2b2b21e24e12e0121121120440020e12e0d0e12d4e00e2101001e12e010e4400202020e422b20e32e102e00e050e142e00,0xe222440b2dbf240e0f240e0f24f6e02e00e7105fd18e0e21f240e2fd18f0e12f05ef100eb20e22f4f20221200f6f0e31f4ff9620e32010e3211f9610e7fd182f,0x97f50b200fd182b20f970b200dbe2fccdb0e3dbdb0e0b200f24f3c0e0f3d00f5000f390e1f8900dbdb010010e1f980e1f70010e0fd1f420fd1f5110eaf701012,0x120e91efe00e2b2f9900f3cf990e2f6ef3d200f6df9af71f68]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y9,y0,y1H,y2,y1,y4,yi],[y9,y0,y2,yk,y4,yi],[y9,y0,y2,y1,yD,y4],[y0,y5,yS,yu,y1,y3,y4],[ye,y0,y5,yu,y1,y7,y3],[y0,y5,yu,y1s,y3,y4,y6],[y0,y5,yu,yA,y7,y3,y6],[y0,y5,yu,yA,y8,y3,y4],[y0,y5,yu,yA,y8,y4],[ym,y5,yu,y1,y7,y3,y6],[y1r,y0,y5,yu,y1,y7,y3],[yp,y5,yu,y1,y8,y3,y4],[yp,y5,yu,y1,y8,y4],[yI,y5,y2,y1,y7,y3,y6],[yI,y5,y2,y1,y8,y3,y4],[yI,y5,y2,y1,y8,y4],[y0,y5,y2,y1,y8,y1m,y4],[y9,y0,y5,yS,y2,y1,y4],[y9,ye,y0,y5,y2,y1,y7],[yp,ye,y5,y2,y1,y8,y4],[ye,y0,y5,y29,y1,y8,y4],[y18,ye,y0,y5,y1,y8,y4],[y10,y9,ye,y0,y5,y1,y4],[y9,ye,y0,y5,y1H,y1,y4],[yI,y5,yS,y1,y3,y4,y6],[ye,yJ,yI,y5,y1,y3,y4],[ye,yI,y5,y1,y7,y3,y6],[ye,yI,y5,y1,y8,y3,y4],[ye,yI,y5,y1,y8,y4],[y9,ye,yI,y5,y1,y3,y4],[y9,ye,yI,y5,y1,y4],[ye,y0,y5,y1,y8,y1m,y4],[y9,ye,y0,y5,y1,y1m,y4],[ye,y0,y5,yS,y1,y8,y4],[y9,ye,y0,y5,yS,y1,y4],[ym,ye,y5,y1,y7,y3,y6],[y1r,ye,y0,y5,y1,y7,y3],[y9,ye,y0,y5,y1,y7,y3],[y9,ye,y0,y5,y1,y7],[yp,ye,y5,y1,y8,y3,y4],[yp,ye,y5,y1,y3,y4],[ye,y0,y5,y1,y8,yK,y4],[yp,ye,y5,y1,y8,y4],[y9,ye,y0,y5,yk,y3,y4],[y9,ye,y12,y0,y5,y1,y4],[y9,ye,y0,y5,yk,y4],[ym,ye,y5,y1,y3,y4],[y9,y5,y2,y1,y7,y1n]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 299 103 [0xf9b20e1f3cf720f3e002e100220e3f7122f9b0f720f3e0e7f3d0e1f9c0f8e0e1f7300f3d0e3500b3f5115b3f5110120212c10e2bfe02e00e22c101e00b500f05,0xbfe00bfbf00f520e0bfbf1501f9d12012bf220e020f53bf0020e2bf20e21b50f9ebffd1910bf0f54202020200f3a1f4ffd19221c4f3ff40c405200225fd1930,0xf55212f3ff74520e02e2bf002020f9ff750020e0c4220202f400f55f76220200f55002e202020e4f3af3f00f40fd1940fa0050e0500b50f560e1f55b50e1fa00,0xb500f5205e90e2f7520fd20cf75f520f770e1fd20ef520e0f520e020050f56f762020e1f5602e102e005e70e11e20e0880e111]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7:List (List Nat):=[[y0,y5,y2,y1h,y7,y3,y6],[ym,y2F,y2,y1,y7,y3,y6],[ym,y5,y2,y1h,y7,y3,y6],[ym,y9,y5,y2,y1,y7,y6],[y2a,y0,y2,y7,y3,y6],[y9,y0,y2,y1,y7,y1d],[y9,y0,y5,y2,yk,y7,y6],[yp,y9,y5,y2,y1,y8,y4],[y9,y0,y5,y2,yk,y8,y4],[y5,y2,y1,y3,y1j,y1P,y4],[yp,y3j,y2,y1,y8,y3,y4],[yp,y5,y2,y1h,y8,y4,y6],[yp,y5,y2,y1,y8,y1I,y6],[yp,y5,y2,y1,y8,y1Y,y4],[y23,y5,y2,y1,y8,y4,y6],[yp,y5,y2,y1,y8,y4],[y5,y2,y1,y8,y1j,y1P,y4],[y18,y5,y2,y1,y8,y1j,y4],[yp,y3j,y2,y1,y8,y4],[yp,y2,y1,y8,y1O,y4],[yp,y5,y2,y1,y8,y1P,y4],[y18,y0,y2,y1,y8,y1O,y4],[y23,y5,y2,y1,y8,y4],[y0,y5,y2,y4N,y8,y4],[y4O,y5,y2,y1,y8,y4],[y10,y0,y5,y2,y1,y8,y4],[y0,y5,y1H,y2,y1,y8,y4],[y9,y0,y2,yk,y1k,y4],[yT,y5,y2,y1,y3,y1n],[ym,y2F,y2,y1,y3,yB,y4],[ym,y5,y2,y1h,y3,yB,y4],[ym,y2a,y2,y1,y3,y4],[ym,y5,yG,y1,y3,y4],[y2a,y0,y2,y3,yB,y4],[yT,y0,y2,y1,y3,y1d],[y0,y2,yk,y1k,y7,y3],[yT,y0,y5,y2,y1,y2B,y3],[yT,y0,y5,yG,y1,y3],[yh,y0,y5,yG,yk,y3],[y0,y5,yG,yk,y3,y4],[yh,y0,y5,y2,yk,y2B,y3],[yh,y0,y2,yk,y1k,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7:LN true stop_T 6 stop_d_6_7:=lSF (nl:=111) (nx:=stop_x_5) (dH stop_P 194 71 [0x11fd16a1010f5011fa0fd1950fd195088b5e18b5e01e000188008e0004f3c11f560fd191040f5200120040120010e0bf01f7741fd20e1f2ee000fd1f4fd196b,0xff541bfe00e04e100bfe00fd191fd16a0d60e2d68e00e0bfbf008e1442d0e142e04e22bf002e04e02020e51e5f2f220e51bfbf0f05e000d7d71e10e12e40e088,0x11b2b211fd1971b2b2fd198fd198b21fca110e0101e0fd16d0e02e002e311fd16de31e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=(((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa (LNa stop_l_6_0 stop_l_6_1) (LNa stop_l_6_2 stop_l_6_3)) (LNa (LNa stop_l_6_4 stop_l_6_5) (LNa stop_l_6_6 stop_l_6_7)))
def stop_x_6:=t16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6:378=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[ya,y2,y1,y3,yy,y4],[y1i,yl,y2,y1,y3,y4],[yU,yl,y2,y1,y3,y4],[yl,ya,y1,yf,y3,y4],[yo,yl,ya,y1,y3,y4],[yv,yl,ya,y1,y3,y4],[yb,yl,ya,y2,y1,y3,y4],[yl,ya,y2,y1,y3,y4,y6],[yC,yl,ya,y2,y1,y3,y4],[yl,ya,y2,y1,y7,y3,y4],[yh,yl,ya,y2,y1,y3,y4],[yr,y1i,y2,y1,y3,y4],[yU,yr,y2,y1,y3,y4],[yr,yb,ya,y2,y1,y3,y4],[yr,ya,y2,y1,y3,y4,y6],[yr,yC,ya,y2,y1,y3,y4],[yr,ya,y2,y1,y7,y3,y4],[yh,yr,ya,y2,y1,y3,y4],[y0,y2,y1,y3,y4,y25],[y4P,y0,y2,y1,y3,y4],[y1i,yv,y0,y2,y1,y3,y4],[y1i,yb,y0,y2,y3,y4],[y1i,y0,y2,y1,y7,y3,y4],[y0,y2,y1,y1D,y3,y4],[yU,y0,y2,y1,yf,y3,y4],[yU,yv,y0,y2,y1,y3,y4],[yU,yb,y0,y2,y1,y3,y4],[yU,y0,y2,y1,y7,y3,y4],[yU,y0,y2,y1,y7,y3],[yU,yh,y0,y2,y1,y3],[y0,ya,y2,yf,y3,y4,y6],[y0,ya,y2,y1,yx,y3,y4],[y0,ya,y2,y1,yt,y3,y4],[y15,y0,ya,y2,y1,y3,y4],[y0,ya,y2,y1,y3,y2b,y4],[y0,ya,y2,y1,y2c,y3,y4],[y0,y4Q,y2,y1,y3,y4],[y0,ya,y2,y1,yQ,y3,y4],[y0,ya,yN,y2,y1,y3,y4],[y0,ya,y2,y1,y3,y2d,y4],[yb,y3k,ya,y2,y1,y3,y4],[y1Q,y0,ya,y2,y1,y3,y4],[y0,ya,y2,y1,y1l,y3,y4],[yb,y0,ya,y2,y3,y4,y6],[yb,y0,ya,y2,y1,y7,y3,y4],[ye,y0,ya,y1,y3,y4],[y0,ya,y2,y1,y7,y3,y6],[y0,ya,y2,y1,y8,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 1151 127 [0x1e3fc9fc91edfc9fc91e1d51eb6e21e3df1e5fd0cdf01fd0cdf021e1da1ef2091e3f001ef60fa1e11e8f091e30e11ef00f171e69e101ef10f0a1ebf031e10e11,0xe46c206e4011d516e300c2c2fa1fa110101e20c2c2f0ac21e0011200f040fa1fa1bef18bee2f19bee15001e9bee111bee11ef40c9c91e5c9c91e352fd0ce21e1,0xe010cce0bee0f1abee5f0ebebe116cc06e4df6e400ccccf09cce6f03cc01120e15001121f211e922be1e00020051e62e0121221e02e112fa1ca0e020f01cae4,0xf1b0e49001022f0422fd0cf2001010022be0220e2f0f0f460f2200101001020e199001011002be0e02010e050e020f0250e3fd0d020e3501e55f33551e1da1e,0x1b71e0591e251e051e45be1e05520200f0f5501e101101f341e601bebe0110e21ea0e31001e00e21eff091e3f611ef300e11edf2b1e691ef110e11e4001ed005,0x51bcbc11bc101e0f10fd03400ca0cafd0cfcae000cae40f1c0e490010551010050f1d0f100e3f230f470f4800101001005505e0005e0099001105e005010e8,0x501e20e1b71e0591e251e40f2c0500f235501e10101b70e31f621e10e21e60e31e10e21e0f001e00e6f610ec1e20e9f490ef9090ef501ef310e21e40e01e50e5,0x1e00e31e5f091e401e00e11ef50f491e2bce21e300200f25f251efc00e31e30e01e40e01e60e510e11e1011f171e00ecf2b0ea1e20e51e00ef00f8a0ec1f0a1e,0x70e01e30e01e1001e10e11e05f1e0ea1e00e31e5f031e401e00e21e60e0110e31e60e31e301e0001e10e05fca001e10e01ee0e91e2001e8f8a1e2f8b1eeb7e01,0xef300fcb05001e20efe11efb00e02f042e105e10c20e52c4e10f4a220f4b001011050e21e1f181e1fd0d1e01e4fd0d21e2fd0d21e0bee01e82f4afd0d3225005,0xe1005f195e3050e6510e65fd0d4e40e2f4b00511f352e0001ec20051e42e0121e22fd03c1e7fd0d51e0501e251e60202e001ea0e01e20e51e30eb1ef01f631e6,0xe01ee0e11e10e02f1a220e2c4c40e5210e12e602c4020200f2d1120e11e1fd0d6e01e2f0e1e7fa21fa211bee1110220221e625e001e50e41e10e01e20ea1e00,0xe01e70020051e42e012101e02fd0340e220110e122112e3020e022050e75e3050e4510e0121200510ea225002e10e020e010100220f100e5100f370e010e110e,0x3501101120f370e2beef100e8f1d0ef11f0f00f640f230e2f4c0e11550e250e1f370e1f25f250010100f460e3f6510e3f47f480e5f8c10e41212bf2bf20ef00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y0,ya,y2,y1,y8,y4],[y9,y0,ya,y2,y1,y4],[y0,y4R,y2,y1,y3,y4],[yC,y0,ya,y2,y1,y7,y3],[ym,ya,y2,y1,y7,y3,y4],[y26,y0,y2,y1,y7,y3,y4],[y26,y0,y2,y1,y3,y4],[y0,ya,y2,y1,y7,y3,yB,y4],[y0,ya,y2,y1,y3,yB,y4],[y0,ya,yG,y1,y3,y4],[y0,y4S,y2,y1,y3,y4],[y0,ya,y2,y1,yk,y3,y4],[y0,ya,y2,yk,y3,y4],[yb,y0,y5,y2,yE,y3,y4],[y0,y5,y2,yE,y3,y4,y6],[yC,y0,y5,y2,yE,y3,y4],[y0,y5,y2,y1,y1E,y3,y4],[y3l,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,yE,y7,y3,y4],[y0,y5,y2,y1E,yE,y3,y4],[y3l,y0,y5,y2,yE,y3,y4],[y0,y5,y2,y4T,yE,y3,y4],[y0,y5,y2,yE,y3,y4,y1Z],[y4U,y0,y5,y2,yE,y3,y4],[y3b,y0,y5,y2,yE,y3,y4],[y0,y5,y2,yE,y7,y3,y4],[yh,y0,y5,y2,yE,y3,y4],[y0,y5,y1,yf,y3,yy,y4],[yv,y0,y5,y1,y3,yy,y4],[y4V,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,yy,y4,y6],[yC,y0,y5,y2,y1,y3,yy,y4],[y0,y5,y2,y1,y7,yy,y4],[y2G,y0,y5,y2,y1,y3,y4,y6],[y2G,y0,y5,y2,y1,y7,y4],[y0,y5,y2,y1,y7,y3,y3m],[y0,y5,y2,y1,y4W,y3,y4],[y0,y5,y2,y1,y4X,y3,y4],[y4Y,y0,y5,y2,y1,y3,y4],[yh,y3n,y0,y5,y2,y1,y3],[yl,y0,y5,yf,y3,y4,y6],[yl,y0,y5,y1,yx,y3,y4],[yl,y0,y5,y1,yt,y3,y4],[yo,yl,y0,y5,y1,y3,y4,y6],[yl,y0,y5,y1,yQ,y3,y4],[yl,y0,y5,yN,y1,y3,y4],[yb,yv,yl,y0,y5,y1,y3,y4],[y1F,y0,y5,y2,y1,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 1062 60 [0xe1f220e9f660ef10f8d0e8bf2bf20ee1ef020efb01ef700ef001e90e21e30e010e210e010e05e1050e05e00e31e20e01b71e05b7b71e151e40f4d0500f64550,0x1e101e2fd1d21100101e45b7b71e60f380500f4c5501e101ecf671e60e01ef310e11e10f4d0f3801fcb02050e1100220f2c0e8210e02e4002e00eebee20e5f62,0xefb0bee50e91efe0fcc1e60e01ee0e11ef200e01e00f0bf0b01e10e01e00e01e60e01e10ec1edfd0dae21e9f0bf0b1e5f0bf0b1ec001e050021ef7000200511,0x2e012e010e52e00e1d30010e010e022fd0db4420e01010022f390fcd0f68001010e2c2c20e2d3d3001102e502010e22e002e00501e1401e08e014a01e04e0040,0x1ec24e8001e8213003112e01e02401fd0dc1ba020020200f39552f26341031e1fd083e01e2fd0dde01e0fd0dd1fd0dd1e0f26f0c1e52250051e02f69f26f8e1e,0xc212005112e012e012f25e525d30512fd0defd0df5e40511f25f252200220e22e00e1d30010e01010022fd0dbf69220e022f8f0f6a0f90001010e6d3d3001122,0x105011f25f250e0fd0e00e2f26f25e10120c2c221e022d3d3221102e211fd1de25e02e05e0205f925e2c21e1fd0dc1e05d301e05e42f262f8e1f8f5501e101e7,0x1fd0dbfd0db011022f2601e2fd0e10e1f92001e1d51e0f57fd0e21e3fd0e21f57f57fd0e31e000f93f57fd0e41f4e1101001fcefd0e41155fd0e4e1f94fd0e4,0xe11e00101e1df11fd0e51e2fd0e51fd0e61fd0e61001155001ef003003112e01e02f57f01d81fc91f9301fd0e402f6cfcf130f6d001d81fc911fd0e43010f020,0x55011da11fd0e7115e0155fd0e815e21e151e0500f6c551e201024001c911fd0e9881001e001e001e15e018e15e18e01e10011005e50e31e101e20e0110e15a0,0xe31e10ef602a0e32e5003020041120e1301e640e01102203e31188331e04e30e111010133001e100225e1f935e10f3a00f040e020e1c20e3f955e0f245e00110,0x50e21e4f1201e1f4e1e1f1811fd0eafd0ea0fd08311fd0831fd0eafd0eafd0dd1e1fd0eaf95fd0ea775e80e1fce5e10f190e35e1005e10510e1f24005f6e5e11,0x1f4f2e0c91f6f122b4e20e3f94b400f1a0e420e2fd0eb0e150d000f96d0001e2f9701e7f0e1e1fd0a91fd0a91fd0ec1fd0ec1d0d05e11f505e0d0f3c10d0f500,0x21e9dc1ea300311f211122fd0ae1f57f57fd0ed1f57f571e0f3c11f3df57]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[yb,yl,y0,y5,y2,y3,y4,y6],[yJ,y0,y5,y2,y1,y3,y4],[yl,y0,y5,y2,y1,y7,y3,y6],[yl,y0,y5,y2,y1,y8,y3,y4],[yl,y0,y5,y2,y1,y8,y4],[y0,y5,y2,y1,y3,y37,y4],[yl,y0,y5,y2,y1,y3,yB,y4],[y38,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y4Z,y3,y4],[y0,y5,y2,y1,y3o,y7,y3,y4],[y50,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y27,y4,y6],[yC,y0,y5,y2,y1,y3,y27,y4],[y0,y5,y2,y3p,y1,y3,y4,y6],[y0,y5,y2,y1,y51,y3,y4],[y0,y5,y2,y1,y52,y3,y4],[y53,y0,y5,y2,y1,y3,y4],[yX,y0,y5,y2,y1,y7,y3,y6],[yX,y0,y5,y2,y1,y8,y3,y4],[yX,y0,y5,y2,y1,y8,y4],[y0,y5,y2,y1,y54,y3,y4],[y55,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y2H,y3,y4],[yC,y0,y5,y2,y2H,y3,y4],[y0,y5,y2,y1,y7,y3,y3q],[y0,y5,y2,y1,y56,y3,y4],[yh,y3r,y0,y5,y2,y1,y3],[y57,y0,y5,y2,y1,y3,y4],[ye,yY,y0,y5,y1,y3,y4],[yY,y0,y5,y2,y1,y8,y4],[yY,y0,y5,yG,y1,y3,y4],[y0,y5,y2,y1J,y3,y4,y6],[y0,y5,y2,y1,y1J,y7,y3,y4],[y0,y5,y2,y1,y3,y58,y4],[y0,y5,y2,y1,y3,y1I,y6],[yr,yb,y0,y5,y2,y3,y4,y6],[y0,y5,y2,y1,y3,y1Y,y4],[yr,ye,y0,y5,y1,y3,y4],[yr,y0,y5,y2,y1,y7,y3,y6],[yr,y0,y5,y2,y1,y8,y3,y4],[yr,y0,y5,y2,y1,y8,y4],[yr,y0,y5,y2,y1,y3,yB,y4],[yr,y0,y5,yG,y1,y3,y4],[yb,y0,y5,y2,y3s,y3,y4],[y0,y5,y2,y1,y59,y3,y4],[y5a,y0,y5,y2,y1,y3,y4],[y5b,y0,y5,y2,y1,y3,y4],[y5c,y0,y5,y2,y1,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 781 25 [0xf3d255200f982e10cae00fd0eee10eb5e0411440e2f1b0e950f3a00b4f4fb400f9800f700fd0ef0f390f6c80f70f0f501f1f0fcd01fd1f4144fcfc04f4601a01,0x5c1f6fc100c00f1ff1f0e3c00f680e14fd1f5c0440e2f220e120e1c00e1f2e0e2c1f99c1011f331e1fd0f41e0501e055fd0f51e05a01e05e01e65e120201e420,0x2012282e0a05150ef201e7f341e10e71e00e01e1401e08e014a01e04e01401e52e030034401ba02032f26341ef1030031e22e0121e02fd05dfd0f61c3c31702f,0x9a130f71001fd0f61173010030d1117400141e20e01e10e15a0e31e10ef802a0e32e10e33020041120e11e641e202203e311883e1fd0ef0501f1f01f27144f9a,0x24012012bf220022f1ff1f0e62f9b2440e2220e0c00020e2bf20e61e10e15a0e31e10ef601e10ef201221e500251e12e012e00e52e2020e352e002e0050e31e1,0x5e10e11e10e92a0e32e5020ea3001e00e01330eafd0f7e10e0122110ef405504e08825e80fd0f8fd0f80ee550e140040f1ff1f0e0422c10ef1044004e20011,0xfd0f9fd0f90e0122550ea110e52e00e02e3f720020e010110f3e0e01010e01ba020200f3e0ed2a0e32e302e00ed30e13300550050f9c040e03e10e0101300200,0x41f100e0f1c0e7cae00e3f2ee00e25512120ec25e40fd0f8fd0f80e150f720e855f9c5e20f1d0e15e00e4fd0ef0f3e00f2301f1f0e0f47014a0440c00f1ff1f0,0xe0c022c10e9f480e4c0c00e1f2e0e02020e2f2c01a001e2fd0f9fd0f90e0122550e8f620010e01e10e51e40ea10e61e20e14a0e31e80ea1ea0e610e21e00e71e,0x80eb10e01e00e71e90e81e000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y0,y5,y2,y1,y5d,y3,y4],[y0,y2,yd,y1b,y3,y4],[y1K,y0,y2,y1,yd,y3,y4],[y0,yq,y1,yd,y3,yj,y4],[yF,y0,yq,y2,y1,y3,y4],[y0,yL,y1,yd,y3,yj,y4],[yF,y0,y2,y1,y3,yj,y4],[y0,y2,y1,yd,y7,y3,yj,y4],[yh,y0,y2,y1,yd,y3,yj,y4],[y0,y2,y1,yd,y3,y2b,y4],[y0,y2,y1,yd,y3,y11,y4],[yc,yo,y0,y1,yd,y3,y4],[yc,yv,y0,y1,yd,y3,y4],[yF,yc,y0,y2,y1,y3,y4],[yc,y0,y2,y1,yd,y7,y3,y4],[yh,yc,y0,y2,y1,yd,y3,y4],[y0,y2,y3t,y1,yd,y3,y4],[yF,yo,y0,y2,y1,y3,y4],[y0,y2,yd,yA,y3,y4],[y0,y2,y1,yd,y3,y1N,y4],[y1t,y0,y2,y1,yd,y3,y4],[yF,y0,yL,y2,y1,y3,y4],[y0,y2,y1,yd,y2c,y3,y4],[y2I,y0,y2,y1,yd,y3,y4],[y0,y2,y1,yd,y3,y2e,y4],[y0,y2,y1,yd,y2J,y3,y4],[y16,y2,y1,yd,y3,y4],[y0,y2,y1,yd,y3,y1u,y4],[y0,yN,y2,y1,yd,y3,y4],[yF,yv,y0,y2,y1,y3,y4],[yF,y0,y2,y1,y7,y3,y4],[yF,yw,y0,y2,y1,y3,y4],[ym,y2,y1,yd,y7,y3,y4],[ym,y2,y1,yd,y3,y4],[y0,y2,y1,yd,y7,y3,y17,y4],[y2f,y0,y2,y1,yd,y7,y3,y4],[y2C,y0,y2,y1,y7,y3,y4],[yw,y0,y2,y1,yd,y7,y3],[y0,y2,y1,yd,y7,y3,yO],[y0,yG,y1,yd,y3,y4],[y0,y1e,y1,yd,y3,y4],[y0,y2,y1L,yd,y3,y4],[yh,yw,y0,y2,y1,yd,y3],[yw,y0,y2,yk,yd,y3,y4],[y0,y2,yk,yd,y3,y4],[yw,y0,y2,y1,y3d,y3,y4],[yc,y0,y1,yf,y3,y4,yg],[y0,y2,yf,y3,y4,yg,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 987 34 [0x1e10e01e20e25a0e31e10ed1b6e0fd0faef6012e011f731b6e61e08112fd0fbe1f51fd0fb8e228281811001100102200fd0fce1b2002008e0b6fd0fde0f9db,0x6e011fd0fcb2b281e22f7321e2f531f9d11fd0fedbe0d1d10fd100e3d1e4cbe1fd102f51fd102e1cbc9cb00b2cbdbdbcbfd102fd1021e22f9e21e52110e1fd10,0x3f541e00fd07afd07af13fd105e52fd1060fd1060fd107fd107cbdbe0c9f13f54f130fd107e2cbcbb200f13d81122fd105f3f212c7f40fd0d5fd10810100202e,0x110202e002fd0d5e0b202fd0d5b2b2101e2fd109fd10a10fd10be0b2f140fd10cfd10c10101e10202fd10dfd10d02fd109e0b202fd109e0b2f55b2101e4f531,0xe28e11e28e01fd10edbdb8b6c6b6fd10f0e12200c6c6fd099fd099c6e0811fd110fd11111fd110f740fd112e0fd06dfd06dfd112e2f06fd10600fd106cbe0fd1,0x13e0cbf30cbcb0e0cbb2f55fd113fd113cbe0dbcbf74fd113fd113f40f58118f06fd112f3fc61f9fbd81ef002f75210e012aa1001e2211fd114b2b210fd115e0,0xc9c91122c9e1f13e0fd116e0cbcbf1300b2c9c9cbf13f13db221b6e0f11ef801b6e1011f9e1b6e70011011200fd118fd118f76fd118f12112cfe02b2001ee011,0x20112fd119dbe0b2e0001e8001200120112001e8b611fd11afa0810e0cbcc0eccb0f760e1cbdbdbfa0cb0e0f54cbcb00cb0e51212e00efa01e20ec1e00ef101e,0x40eff01e50ef401e222002cce0f14e602e41e200221101120e211200ccccf56ccb2001ed201120112fd11bdbe0b2e00011010fd0ece1180e081088fd20c8e000,0x22022110b628e1122fa2f778b20f13f1e0eaf130f560e3f13dbdbf77cbcb0e3f13f74f13e00e0b20e3b2fd20e0e6b2fd20fb2b20b2f13cbb20b2b20e6b2b20e0,0xb20b2ba0e9b2f13f13cb0b20fd2100e3b2b20e1b2b200bafd211bae01fd212188108e5bae18fd213880bab2b201e0001e3f0de00bae1f14e60f0de00bae01e20,0xb2011011880e111800babafd20fbaba001fd0f5fd212882fd21412fd11c118fd11dfd11e0e28a0e68fd21388fd214fd11e8e90e1818fa3881e00e1118e01008,0xe00e31e108e20f78110efc082c6e30ef521e20ef8282f9f20eff01f780e2110fa4001ee0e012f07110fd218001b2fa31e30100b2e1101e2010e0f0be0fd0da1e,0x20e012e41e2002202f071e10e01bbe2200110200f0bf0bfd210f0bb2fa300fa41e80fd2180e110a0010ea1e005500b8c5e0fd11fe111fd219f41e04e1fd120fd,0x120110e52fd2192e1442030e12230050e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y0,y2,y1,yx,y3,y4,yg],[y2K,y0,y2,y1,y3,y4,yg],[y0,y2,y1,y3,y2L,y4,yg],[y0,y2,y1,y2g,y3,y4,yg],[y1g,y0,y1,y3,yj,y4,yg],[y0,y2,y1,y1b,y3,y4,yg],[y0,yq,y1,y3,yj,y4,yg],[y0,yq,y2,y1,y3,y4,yg,y6],[yn,y0,yq,y2,y1,y3,y4],[y0,yL,y1,y3,yj,y4,yg],[y15,y0,y2,y1,y3,y4,yg],[yn,y0,y2,y1,y3,yj,y4],[yh,y0,y2,y1,y3,yj,y4,yg],[y0,y2,y1,y1c,y3,y4,yg],[yc,yo,y0,y1,y3,y4,yg],[yc,yv,y0,y1,y3,y4,yg],[yc,yb,y0,y2,y1,y3,y4,yg],[yc,y0,y2,y1,y3,y4,yg,y6],[yc,yn,y0,y2,y1,y3,y4],[yh,yc,y0,y2,y1,y3,y4,yg],[y0,y2,y1,y3u,y3,y4,yg],[yn,yo,y0,y2,y1,y3,y4],[y0,y2,y1,yA,y3,y4,yg],[y0,y2,yA,y3,y4,yg],[y0,y2,y1,y3,y1N,y4,yg],[y1t,y0,y2,y1,y3,y4,yg],[y3e,y0,y2,y1,y3,y4],[yn,y0,yL,y2,y1,y3,y4],[y0,y2,y1,y2c,y3,y4,yg],[y2I,y0,y2,y1,y3,y4,yg],[y0,y2,y1,y3,y2e,y4,yg],[y0,y2,y1,y2J,y3,y4,yg],[y16,y2,y1,y3,y4,yg],[y0,y2,y1,yQ,y3,y4,yg],[y0,y2,y1,y3,y1u,y4,yg],[y0,yN,y2,y1,y3,y4,yg],[yn,yv,y0,y2,y1,y3,y4],[yb,y0,y2,y3,yH,y4,yg],[y0,y2,y1,y7,y3,yH,y4,yg],[y0,y2,y1,y3,y2d,yH,y4,yg],[yb,y0,y2,y3,y4,yg,y6],[y0,yu,y1,y3,y4,yg],[ye,y0,y1,y3,y4,yg],[yn,y0,y2,y3,y4,y6],[y0,y2,y1,y7,y3,yg,y6],[y0,y2,y1,y8,y3,y4,yg],[y0,y2,y1,y8,y4,yg],[y9,y0,y2,y1,y3,y4,yg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 946 62 [0xfd0dde5104014424e12012244fd0d2fd078223003400fd0d2554fd0d21e82201e0003100fd121fd1211e12fd121f4155fd121fd1211ee20112fd122fd07911b3,0xb3fd122fd1223001fd122e11ee01e2b80112e0fd123fd07c11300140014e01e1221e15121e100221e1b822fd07810102fd1241e00102b8e0442fd078fd0782fd,0xfbfd0fb2400230032e11e32e111fd21a151fd0fefd0fefd21b1e120100fd21c1c5d441d11d1d12020d1d111d1e3cee022022ce00d72fd21bceced4d41e22fa5,0x21e321fd103fd21e00fd103fa61e001e000112e311030032e2fd1282e012fd079e011fd07afd07a2e511fd1290202e0fd21b2e1fa62e3fd079ceced700221b32,0xf4110102fd12a1e00101e12f41e12fd22001103002e21e1fd21a1e24e31e041fd10efd2211441b845500220044fa74e311fd110fd111fd110d4e0fd223d44200,0x3100fd224fd2191c5d4fa81fd09afd09a2002fd12900fd129cee12fd2202f41e022ce00d7fd06dfd06dced4d4f0611f41f41cee0fd221ced4e05c5141ee22112,0x21e130012e1112e1c9e111200c92e4d1200d7c9c92e0fd2212fd07c0eb2e10e52b8e001120e4fd118fd11800fa941120e622faa001b8e0f11ef201b8e1011fa5,0x1b8e741123e122f11e0fd2283e14001ef000112fd119fd2291133413e14001ea001201120014001e8b8fd11afd22a3341e10e1110510f05e0faaf05e6011b8e0,0xf1eeb00510011fd21e1b8e10e03011440e03e10e4cefaace0ecce0fa90e1cefd229cefd22ace0e0fa6cece0020e51212e00ef801e20ec1e00ef101e40eff01e3,0xef401e22201e200310cce0f2802e01e2002e201120e3cce0fd22b3e14001e10e62e602fa722020e3fd22c41120e6221001ea20112fd11bfab1133413e14001e,0x1010fd0ece1140e0410220221103110fa224e022fa2fd22e334fa2110e2110eb20fd22b0e022fd22c2e002fab2fd22e20e22d4e40e21e20110101001001e02e0,0xe020e22230e14e20efd0b8ef000efc0c5ef100ef14d42d420e8fac0eb300550e230e140e1fac0e13030e010fad0e64f280e4121242fa820ef304010ef40fd23,0x10ec42fd23220efd0fd2330e41e30330e610e310b70e31e10e310010fad0e7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y9,y0,y2,y1,y4,yg],[y5e,yn,y0,y2,y1,y3,y4],[y5f,yn,y0,y2,y1,y3,y4],[y5g,yn,y0,y2,y1,y3,y4],[y5h,yn,y0,y2,y1,y3,y4],[yn,y0,y2,y1,y7,y3,y4],[yw,yn,y0,y2,y1,y3,y4],[ym,y2,y1,y3,y4,yg],[y0,y2,y1,y3,yB,y4,yg],[y0,y2,y1,y7,y3,yg,yO],[y0,yG,y1,y3,y4,yg],[y0,y1e,y1,y3,y4,yg],[yh,yw,y0,y2,y1,y3,yg],[y0,y2,y1,yk,y3,y4,yg],[y0,y2,yk,y3,y4,yg],[yc,y0,y5,yf,y3,y4,y6],[yc,y0,y5,y1,yx,y3,y4],[yc,y0,y5,y1,yt,y3,y4],[yc,y0,y5,y1,yf,y7,y3,y4],[yh,yc,y0,y5,y1,yf,y3,y4],[y0,y2,yf,y3,y4,y6,yi],[y0,y5,yu,yf,y3,y4,y6],[y0,y5,y2,yx,y3,y4,y6],[y0,y5,y2,yt,y3,y6],[y0,y5,y2,yA,y3,y4,y6],[y0,y5,y2,yf,y7,y3,y6],[yh,y0,y5,y2,yf,y3,y6],[y0,y5,y2,yf,y8,y3,y4,y6],[y0,y5,y2,yf,y8,y4,y6],[y9,y0,y5,y2,yf,y3,y4,y6],[y9,y0,y5,y2,yf,y4,y6],[y0,y5,y2,y1,yx,y7,y4],[yw,y0,y5,y2,y1,yx,y4],[y2K,y0,y5,y2,y1,y7,y4],[yM,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y5i,y3,y4],[y0,y5,y2,yf,y3,yB,y4],[y5j,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y5k,y3,y4],[y0,y5,y2,y1,y3g,y3,y4],[y0,y5,y2,yk,yf,y3,y4],[y0,y5,y2,y1,y5l,y3,y4],[y0,y5,y2,y1,y7,y2L,y4],[y0,y5,y2,y1,y2g,y7,y4],[y0,y5,y2,y1,y5m,y3,y4],[y0,y5,y1,y3v,y3,yj,y4],[y5n,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y5o,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 1038 30 [0xe11e20fd2340e5fad0e2fd2350ef912e00e222d32fd2362fd23720e42e10e32ce002e10e020fd2380022f052fd2392fd23a20e22e30e32d4e40e020fd23b2e3,0xfd23c20e8220e32e00e02e3dd0e72e00ed110e9d7fd23dd7d72ce200d7fd23e0e5fac0e1d7d70e0d7e00e0d70fd23f0e1ce22ce0d70fd2400e3d7d70e9d7d700,0x1e2f28ee05101e20031005011440e2bae0fd23dba0014001e20e22e4002e00e3fd23e0ed2210e01e00e31130fae00110efa042c5e70ef121e20eff01fae0e01e,0x10faf0e110e0110ec2e70010020e4f0bf0b00fd2400ed22fd23f30e01e20101e20e2f0be0fd0da12e01e2002e20e01fd23423e122f0be0fd2433e1faf34001e1,0x55b4cd22b4e0fd244c4e1fd219fd12bfb0fd12b44c34fd246c3e0b4e04f79f7afd249fd24abdbd1e07e11188441e04e65500b3e05b3b3fd0d4fd0d4fd12cfd12,0xc4e114144fd12c4fd2464e3fd24b44fd24cfd11f1fd1201fd24dbdf794e057f12f7a40e52fb02e3fd24e220fd24f0022f110e1fb10e0fd2510fd2520e3f59e00,0xe12e00e22b4b40fd253220cf0010110fd2540e2f4afd12df95c344fd24efd12d0404424e0fd253c3e04434e0f7b44f7c4e0fd2574800f4b00fd12e5f2455c3c3,0x3e15050e32e0023e10202e0fd24f2fd12efd12e3e142c3c3fd246c3c3cf002c33e2fd25833f084fd25900f5afd25b0e52e00e1f110010e22b4e40c3442030022,0x3040f7d00101005e5fb1fd12f005e0f79fd2545e035e04f7c5533005bbb9fd25d0e2f6bfd25e050e7f6bf7a00440e2520fd1312b42fd2494e350b90f310e2fd2,0x600020e4fd131002fd2612e14420fd2590022f7d22b9b9f310e020b422fd26205fd2512fd24afd2572f5a1fd25d0f3120fd26322fd2640fd25df310e8fd2520e,0x110e020fd25b0010110e05e38e15e0425e00025e085f7c5570e024e51e02fd2652114e01e1fd132fd1325e01e05e10015e4fb2fb25e322fb2fb21e0001122004,0x2240e01103e3f35fd133f6ef1555883344b34fd24b83fd2583e10eb12120ed25e22e05e1fd24d52e142e1112332e0010011220100101100110100155f7ef7e55,0xf7ef7e0ef401e3001e10eff0f15f12e30fd25e00311330e21e72e41e12e11e5010021fd2651e230021e9fd134fd13401e05e61e5551e130031e0b31e0fd08ffd,0x8fb3e32200fd08ffd08fb31e101e241e08e14e31e000228e1001e001e60e51e10ed1e1fd135fd1355e12200221ef1040e01102203e31e18833118e01e4fd0c2,0xfd0c201e0b3e6202fd0c2fd0c201e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[y5p,y0,y5,y2,y1,y3,y4],[y0,y5,y1,y1b,y3,yj,y4],[yb,y0,y5,y2,y1b,y3,y4],[y0,y5,y2,y1b,y3,y4,y6],[y0,y5,y2,y1,y7,y3,y3w],[y0,y5,y2,y1,y5q,y3,y4],[y1K,y0,y5,y1,y3,yj,y4],[yh,y1K,y0,y5,y2,y1,y3],[y1G,y0,y5,y1,y3,y4],[y0,y5,yq,y1,y3,yj,y4,y6],[y0,yq,y2,y1,y3,y4,y6,yi],[y12,y0,y5,y2,y1,y3,y4,y6],[y12,y0,y5,y2,y1,y3,y4],[ye,y0,y5,yq,y1,y3,y4,y6],[y0,y5,yq,y2,y1,y8,y4,y6],[y0,y5,yq,y2,y1,y8,y4],[y9,y0,y5,yq,y2,y1,y4,y6],[y0,y5,y1,yA,y3,yj,y4],[y0,y5,yA,y3,yj,y4],[y0,y5,yL,y1,y3,yj,y4,y6],[y15,y0,y5,y2,y3,y4,y6],[y15,y0,y5,y2,y1,y7,y3,y4],[yh,y15,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y7,y3,yj,y6],[yh,y0,y5,y2,y1,y3,yj,y6],[y0,y5,y2,y1,y8,y3,yj,y4],[y0,y5,y2,y1,y8,yj,y4],[y0,y5,y2,y1,y3,y2b,y6],[y0,y5,y2,y1,y3,y2D,y4],[y0,y5,y2,y2M,y1,y3,yj,y4],[yh,yC,y0,y5,y2,y1,y3,yj],[y28,y0,y5,y2,y1,y3,y4],[yh,y0,y5,y2,y1,y3,y1q,y4],[y0,y5,y2,y1,y3,y1q,y4],[y0,y5,y2,y1,y3,y5r,y4],[y0,y5,y2,y1c,y3,y4,y6],[y0,y5,y2,y1,y1c,y7,y3,y4],[yh,y0,y5,y2,y1,y1c,y3,y4],[y0,y5,y2,y1,y3,y5s,y4],[y0,y5,y2,y1,y3,y11,y6],[yc,yo,y0,y5,y1,y3,y4,y6],[yh,yc,yo,y0,y5,y1,y4],[yc,y0,y5,y1,yQ,y3,y4],[yc,y0,y5,yN,y1,y3,y4],[yc,yv,y0,y5,y1,y3,y4,y6],[y2h,yc,y0,y5,y2,y1,y3,y4],[yc,yb,y0,y5,y2,y3,y4,y6],[yh,yc,yb,y0,y5,y2,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 831 6 [0x1e60e71e90e3110e11e42f732e01e428e11551e42e4021441e121e02e00e02fd136b422fd1372fd136fd1362fd0fb2e2b4e12442332e11128e02e0880e01004e,0x10e11e12fd138b4210102e2a0202232e502b4224e12402002100138552e01e6f9d1551e644113e18e11e18e11ef61f531e6fd21a1e44fb384e2fd0fe12fb31f,0xd26741fd268120f3600fd269f36f7fd4fd26bfb4fd100fd10020e0221fd269fd13ab4f80f5bf5c10011fd2702aafd13ae0b4e0f80b40112202e0f5c0044001c4,0xe1fd13bfd13bfd21cfd13a2fd267b4b44488c4c4f7ffd13c20b400f80f81fb5fd26bfd13d200400f5bc1f811bfe54e02028e14e0c1e0224004e000224e124e1f,0xb4120100f5c1fb51e72f9e22112e01e401e352fd08a221e001001551efa0fb61eafa51e1fd2741e2cf1e152fd08a21e8fd10312f3b05410fd27512e002e03311,0x212fd13e2fd13e2e3fd276fd2772212c7c70c72010fd08b1212c7fd2760c7c72212c7fd2775fd08ffd08ffd276fd2781fd2791f6b0fd277d81211244fd27ac12,0xfd13ffd27bfd27cc00202e0fd13fe22fd13f2e0412e04402e0fb7240022fd1402e032e57440302e00022121322fd14110102e2a02022fd1412e2fd2682e102e1,0xfd2752e20201012100121b3b31e6550011022001e6f3f15e01e15fd278511f151e101e3f401e2b3b3f151e64e00202fd279b3b31e62fd14210102e2a0202232e,0x102e14e420101210012c4e02fd143fd1432e010012e000232e1112fb8fb92212bdbdfd14411212bdfb8bd2bd001212bdbd22bd1fb92c4e22e2a0202232e504e4,0x2010121001c4c433c4c4fd10dfd10d331fd2801fd145fd145551b4e0fba440303e10fd28211fd28313f12fb31fd284441fd10e14881551e144881e34e2118844,0x88b4c4e100b4b40022c4c4fd099fd099f82fd146fa7fd1464e3f3b4fd286f3b4e01e0401e188448e2114e0001fd2874f12fd110141fd27a71fd288c70441fbbb,0xd24fbb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[y0,y5,y2,y1,y3,yK,y4,y6],[y0,y5,y2,y1,y3,yK,y4],[yc,y0,y2,y1,y3,y4,y6,yi],[yc,ye,y0,y5,y1,y3,y4,y6],[yc,y0,y5,y2,y1,y7,y3,y6],[yh,yc,y0,y5,y2,y1,y3,y6],[yc,y0,y5,y2,y1,y8,y3,y4],[yc,y0,y5,y2,y1,y8,y4,y6],[yc,y0,y5,y2,y1,y8,y4],[yc,y9,y0,y5,y2,y1,y4,y6],[yc,y0,y5,y2,y2M,y1,y3,y4],[yh,yc,yC,y0,y5,y2,y1,y3],[yc,y0,y5,y2,y1,y3,yB,y4],[yh,y28,y0,y5,y2,y1,y3,y4],[yh,yc,y0,y5,yG,y1,y3,y4],[yc,y0,y5,y2,y1,y1L,y3,y4],[y0,y5,y2,y1,y1M,y3,y4],[y0,y5,y2,y1M,y3,y4],[yo,y0,y5,y2,y1,y8,y4],[y0,y2,y1,yA,y2E,y3,y4],[yb,y0,y5,y2,yA,y3,y4],[y0,y5,y2,y1,y1s,y3,y4],[y3x,y0,y5,y2,y1,y3,y4],[y0,y2,yA,y2E,y3,y4],[y0,y5,y2,y1s,yA,y3,y4],[y3x,y0,y5,y2,yA,y3,y4],[yh,y0,y5,y2,yA,y3,y4],[y5t,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y1N,y4,y6],[y1t,y0,y5,y2,y1,y3,y4,y6],[y5u,y0,y5,y1,y3,y4],[y0,y5,y2,y5v,y1,y3,y4],[y5w,y0,y5,y2,y1,y3,y4],[y0,y5,yL,y2,y1,y8,y4],[y0,y5,y2,y5x,y1,y3,y4],[y0,y5,y2,y1,y3,y5y,y4],[y5z,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y5A,y3,y4],[y0,y5,y2,yk,y3,y4,y13],[y0,y5,y2,y1,y5B,y3,y4],[y0,y5,y2,y1,y3,y5C,y4],[y0,y5,y2,y1,y5D,y3,y4],[y5E,y0,y5,y2,y1,y3,y4],[yv,y0,y5,y1,y3,y2e,y4],[y5F,y0,y5,y2,y1,y3,y4],[y5G,y0,y5,y2,y1,y3,y4],[yb,y16,y5,y2,y1,y3,y4],[y16,y5,y2,y1,y3,y4,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 779 37 [0xc420fd28afd147fd2440b4f5db422f5efbc301c4e1fd28e01c4e0fd10dfd10d02fd28fa0fd147e0fd224fd147fd10dfd10db4e0fd284b4e2f5d0b4fd287b4e0,0x20f5e010121001200fd280f3600fd28afb0f36fd290d4fd291fd292fd112fd112200fbab400f5d41fd290fd148fd293fd294fb80fd279f79fb21fd2781fb90f7,0xa8fbb22f581f06114e0200fd282c100f5efd291fd149fd249c1fd2931c000c00220440220224004bfbffd295bffb2fb2fd296fd149fa8fd149fb2fb24224e002,0xfd283100fbcfd288fd2921fd24a1fd294271454200220f061fd24d17fb2fb25110055154200220f9f71ec2f75221e12a01e021e8221e43e121e33e21efd0fd,0x2971e63e11e2c3e21e4fbd1e13e511200c002e80e014e22fd14af6f2442e04e214b62122f11e4102e1fd14be20e02e0b6e01e0fd14b112b22fd14b2e00f12112,0xb2002201e622c3c31e70020031e12e0110112e01001e3401e18e014a01e04e00401ee24e8001e32e20112120031e12e01e2241b6e0f11ef201b6e1fd14b1b6e1,0xf1111fb61b6e31e0f12112b22fd14b2f11e5f76f11b21fd14c1e44f111e34f1101e0f12f124e014c31e2fd14d11fd2741e12230031e024e2001e322c3c31e221,0x20031e12e0112212e012440e61c3c3011022cf01e4fd14c0e21e103301ef202003112e01e024fd11911fd085024120400100204001fd11a1b4b4f15334110e84,0x115e30efb11e7fd09ffd09f4e01eb300211440e2f08ef020e64404f1f0e34e20040f7d0e14e300440e020ef70110e31e50ed1e20ef5012e30efb012e00ef602e,0xe21e0010e02e11eb0e51e20efd012e1002e00ef501e20e01e401e00ef301e30ee15eb0ef401e80e91101e00e71e90ed1eb002003112e0101e0242020100cc0,0xe4cc00102e11002270220e23040f5f0010100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[yh,y16,y5,y2,y1,y3,y4],[y0,y2,y1,yQ,y3i,y3,y4],[yb,y0,y5,y2,yQ,y3,y4],[y0,y5,y2,y1,y1C,y3,y4],[y5H,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y1,y1u,y4],[y5I,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y1u,y4,y6],[y0,y5,y2,y1,y2A,y3,y4],[y0,y5,yN,y2,y1,yH,y4],[yb,y0,y5,yN,y2,y1,y4],[y0,y5,yN,y2,y1,y3,y4,y6],[y0,y5,y5J,y2,y1,y3,y4],[y5K,y0,y5,y2,y1,y3,y4],[yv,y0,y5,y2,y1,y8,y4],[y9,yv,y0,y5,y2,y1,y4],[y2N,yb,y0,y5,y2,y3,y4],[y0,y5,yG,y1,y3,yH,y4],[y9,y0,y5,y2,y1,y4],[y0,y5,y2,yk,y3,y4],[yb,y0,y5,y2,y1,y2g,y4],[y3y,y0,y5,y1V,y1,y3,y4],[y3z,y0,y5,y3A,y1,y3,y4],[yb,y5L,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y3,yB,y4],[y1Q,y0,y5,y2,y1,y3,y1R],[yb,y0,y5,y2,y3,y1R,y6],[y0,y5,y2,y1,y7,y3,y1R],[yb,y0,y5,y5M,y1,y3,y4],[yb,y0,y5,y5N,y1,y3,y4],[yb,y0,y5,y2,y1L,y3,y4],[y2h,y0,y5,y2,y1,y1l,y3],[yb,y0,y5,y2,yk,y3,y4],[yb,y0,y5,y2,y1l,y3,y6],[yh,y0,y5,y2,y1,y1l,y3],[y0,y5,y2,yk,y3,y4,y6],[yb,y0,y2,y3,y4,y6,yi],[yb,y0,y5,yu,y3,y4,y6],[yb,ye,y0,y5,y3,y4,y6],[yb,y0,y5,y2,y7,y3,y6],[yh,yb,y0,y5,y2,y3,y6],[yb,y0,y5,y2,y8,y4,y6],[y9,yb,y0,y5,y2,y3,y4,y6],[y9,yb,y0,y5,y2,y4,y6],[ym,yb,y5,y2,y1,y3,y4],[yb,y0,y5,yG,y1,y3,y4],[yb,y0,y5,y1e,y1,y3,y4],[y0,yu,y1,y3,y4,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 823 71 [0x1e501770110e21e40e310e111fd0ebe502e6c6022f822e1fd29afd14e2b2b20e0f3b2f3b2b2002202e5100232fd14fd0e1240224e02100f2dfd150f96fd1511,0x4014104bf8e024a04024e024040244c14fd2864202e210014e000112e3002e24e22fd152d0e124e01e12123112e0101e0244001ec2003112e01e024fd11b117,0x202413040012fd153d0e7fd20cd0e32d0101028e228e300221e02e0121008811223303e002e432fd154f502e14e3024fa2102004001172341ea2e01e202e01ea,0x112e911010012fd1552e04e00e020f5f022f1ff1f0e624e20e240020e224e0001ea0e11e122fd156fd1560e61e30e310e04e10e240e21e40e52e400101e00e,0x71efa10ef601ef80fbe1e63e11ea001e03e51e22e01e40241e12e01e001e02442fbf2e01151e12e01e022fbf2e01241e12e01e02e04401e9002003112e0101e0,0x242e002e102e032d0e024e10e12e3020fd29d0e12e0020e64e00e3400440e34e20e42e40e9220e81e30ea1e00e4110e4220e110e64fd29d44fd29e0e120201eb,0xe02003112e01001100112e00e02e0d0242e10442e00e23e00e1330310e72e00e1f8300102e110022f8420e020e0223040f2900101002e00e020e022f832e00e,0x2f420e0fc00fd2a40e3f59e02e00e020e0101002e00e022fd2a50e010e02e00e020e022f842e40e6fd157fd2a60e0fd2a70e05e04e2031133f37fd1584e1f42f,0xd158fd2a5fd2a6004bb4e0f434e801f6bf6b0e11010e34fbb0e1102e20e020e022f292004e20e14e00e1200401fc011fd2a7f43040e0200f43442e20e01010e5,0xfd2a40e51eb003003884e1014e20e42e40e82e20e81e30ea1e00ef80f05ecfd2a90ef60]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9:List (List Nat):=[[ye,y0,y2,y1,y3,y4,yi],[ye,y0,y1,y3,y4,yi],[y0,y2,y1,y7,y3,y6,yi],[y0,y2,y1,y8,y3,y4,yi],[y0,y2,y1,y8,y4,yi],[y9,y0,y2,y1,y3,y4,yi],[y9,y0,y2,y1,y4,yi],[ye,y0,y5,yu,y1,y3,y4],[y0,y5,yu,y2,y1,y7,y3,y6],[y0,y5,yu,y2,y1,y8,y3,y4],[y0,y5,yu,y2,y1,y8,y4],[y0,y5,yu,yA,y3,y4,y6],[y0,y5,yu,y1,y7,y3,y6],[y0,y5,yu,y1,y8,y3,y4],[y0,y5,yu,y1,y8,y4],[y9,y0,y5,yu,y1,y4],[y0,y5,yu,y1,y7,y3,y4],[yI,y5,y2,y1,y3,y4,y6],[y0,y5,y2,y1,y3,y1m,y4,y6],[y0,y5,yS,y2,y1,y3,y4,y6],[ye,y0,y5,y2,y1,y7,y3,y6],[ye,y0,y5,y2,y1,y8,y3,y4],[ye,y0,y5,y2,y1,y8,y4],[y9,ye,y0,y5,y2,y1,y3,y4],[y9,ye,y0,y5,y2,y1,y4],[ye,yI,y5,y1,y3,y4,y6],[ye,y0,y5,y1,y3,y1m,y4,y6],[ye,y0,y5,yS,y1,y3,y4,y6],[ye,y0,y5,y1,y7,y3,y6],[ye,y0,y5,y1,y8,y3,y4],[ye,y0,y5,y1,y8,y4],[y9,ye,y0,y5,y1,y3,y4],[y9,ye,y0,y5,y1,y4],[ye,y0,y5,y1,y7,y3,y4],[yw,ye,y0,y5,y1,y3,y4],[ym,y5,y2,y1,y3,y4,y6],[y9,y0,y5,y2,y1,y7,y4],[y5,y2,y1,y7,y3,y1n,y6],[ym,y0,y5,y2,y1,y7,y3,y6],[ym,y5,y2,y1,y7,y3,y6],[y0,y2,y1,y7,y3,y1d,y6],[y0,y5,y2,y1,y7,y3,y17,y6],[y2f,y0,y5,y2,y1,y7,y3,y6],[y1r,y0,y5,y2,y1,y7,y3,y6],[y1r,y0,y5,y2,y1,y7,y3],[y9,y0,y5,y2,y1,y7,y3,y6],[y9,y0,y5,y2,y1,y7,y6],[y9,y0,y5,y2,y1,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9:LN true stop_T 7 stop_d_7_9:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 1107 4 [0xe220f850e32fc12fd2ab20e02210e7f7f2fd29020ef10fd2ac0e12fd2ad2fd2ae20e1fd2af0fd07d0ef91fd2b000fb10e5b20e1f420e1fac00fd2b10fd2b20f,0xd2b300fd2b40fd2b50e6fd2b6f850e4f362f362fd26b2fd29120ef00fd2b7010ef40fd2b80ecfd2b92fd2ba20ef80fd2bb0fd2bc0e4f3622f360fd2bd0f830e7,0xfd2b40fd2be0f160e3fd2510fb42fd29220e5fc0fd2a40e1fd2b40fd2b50ebfd2bf22fd2c000fd2c10e5fd2b50fd2c20f160ef20fd2520efc0201122fd15afd1,0x5a0e62e111fd2c310e82fd0f80e622c30e0b42b420e2220e0fc20fd0ef030fd2540fc20101f1f0204421242c1201212c12c1220e7bfbf02f1f0e720e322f7d2e,0x42c120e22e20c12c120e92e20e1f050010e02b4b40c3fd2c5220cfcf022fd2c60fd2c70fd2c8001010e2fd2c9b50e0b50e0fd2c60fc20e1b30e1fd2a50e1fd2,0xca0e01010e4fd2cb10e2b50e2b5e00e6fd2c701212c12c120ef21fd2cc0e4b5b50e7b5b50e7fd2c80e0c12c120ef401efc10e91e50e81e20e1b3fd15a0e31e50,0xe71e10120e020100c40e4f85001022c300c4200101002270220e2fd2cd0fd2ce0fd2cf0010100fc11c3c31702fd2d0130b4001fd2abfd15b020110b4fd2c374f,0xd2d10fd2cdfd0ef003fd15c55fc20fd2d20fd2cef1f02b4112fd2d0240520b42b42f812fd2932e00e020fd2cf022f1ff1f0e62f5e2440e7fd2d30e320e4fd2d4,0x2fd2d520e11b4b4220b422b42001fd1560211fd2d1fb52fd29420fd2d21f5c1220fd2d622fd2d7200fd2d20e2201122fd156fd1560ef312e3c3c3fd2d8c30221,0x2020500fd2d90e4fd2ac00fd15dfd15d0220e2fd2da0fd2db0fd2dc00fd2dd0fd2de00c31fd2adfd15e02fd2dffd2e0fba0f5d00b4fd2d8fd2c3fd2aefd15b20,0xb400f80fd2e1fd2e20fd2dab5005fc20e1fd2e30e1b50e2fd15c0e050e1fd2a60e1fd2e40e0fd2e50fd2e60fd2dbb502f5d2b42fd2df2fd2e10e4fd2e7fd2e80,0xe6b5e00efe0fd2dc00b5e00e22fd2e92fd2d420eefd2ea0eab5b50ef202f80b420e2b5e10e1fd2eb0f840e7fd2e500fd2ddb502fd2e02fd2e20ef20fd2a7fd2e,0x50fd2e60e12fd2ecfd2d620e3b5e00e0fd2ed0e5fd2e60e2fd2de00b5e00ef615eb005fd2ee5e00e15b5b50e4fd15c0e7550e05e80b5b50e150f840e35e50e35,0x500c4e70e4ba0010551010050fd2ee040e33040f0d00101001e20e0110e81e40e1b5e00e3fad001e70e51100330e1550e430e140e33030e010fd2efb50fd2f00,0xf64fd15f001fd2f1fd15ffd2f28008e1fd2b0fd15f55fd2c9fd2e3030304f0df0d4e0003f258e0fd2f31330055b5b5030304fd0c0fd0c048e0b5fd2f43e00e03,0xb5e01b5fd2f5b5b55fd0c2fd0c2b315e1f7e1b50330e0f25b50fd2b1fd160fd2cafd2e4030308f86dce11130e1f86e0f25f25338e15e08e2f86f86400b50300f,0xd2b411fd2e50f430800b500fd2f60e2880e0fd2f30e3b50e1fd2b50010fd25d010100fd2d20fd2e60e0f91e0f86f861ef400e01ebfd2ef1e6f86e101fd2f51e8,0x8e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10:List (List Nat):=[[yw,y0,y5,y2,y1,y8,y4],[yp,y5,y2,y1,y8,y3,y4,y6],[yp,y5,y2,y1,y3,y4,y6],[y9,y0,y5,y2,y1,y8,y3,y4],[y9,y0,y5,y2,y1,y8,y4],[y5,y2,y1,y8,y3,y1j,y4],[yp,y0,y5,y2,y1,y8,y3,y4],[yp,y5,y2,y1,y8,y3,y4],[y0,y2,y1,y8,y3,y1O,y4],[y0,y5,y2,y1,y8,y3,y1P,y4],[y18,y0,y5,y2,y1,y8,y3,y4],[yp,y5,y2,y1,y8,y4,y6],[y0,y5,y29,y2,y1,y8,y4,y6],[y18,y0,y5,y2,y1,y8,y4,y6],[y1Q,y0,y5,y2,y8,y4,y6],[y5O,y0,y5,y2,y1,y8,y4],[y5,y2,y1,y8,y1j,y4],[yp,y0,y5,y2,y1,y8,y4],[yp,y5,y2,y1,y8,y4],[y0,y2,y1,y8,y1O,y4],[y0,y5,y29,y2,y1,y8,y4],[y0,y5,y2,y1,y8,y1P,y4],[y18,y0,y5,y2,y1,y8,y4],[y3c,y0,y5,y2,y1,y8,y4],[y9,y0,y5,y2,yk,y3,y4,y6],[y10,y9,y0,y5,y2,y1,y4,y6],[y9,y0,y5,y1H,y2,y1,y4,y6],[y9,y0,y5,y2,yk,y4,y6],[y9,y0,y5P,y2,y1,y4],[y9,y0,y5,y2,yk,y4],[y5,y2,y1,y3,y1n,y17,y4],[y5,y2,y1,y3,y1n,yB,y4],[y5,y2,y1,y7,y3,y1n,yO],[y0,y5,y2,y1,y1h,y7,y3,y4],[ym,y0,y5,y2,y1,y3,yB,y4],[ym,y2F,y2,y1,y7,y3,y4],[ym,y5,y2,y1,y1h,y7,y3,y4],[ym,y2,y1,y3,y1d,y4],[ym,y5,y2,y1,y3,y17,y4],[ym,y5,y2,y1,y3,yB,y4],[yh,ym,y5,y2,y1,y3,y4],[y0,y2,y1,y3,y1d,y17,y4],[y0,y2,y1,y3,y1d,yB,y4],[y2a,y0,y2,y1,y7,y3,y4],[y0,y2,y1,y7,y3,y1d,yO],[yh,y0,y5,y2,y1,y3,y17,y4],[y2f,y0,y5,y2,y1,y3,yB,y4],[y0,y2,y1,y3,yB,y5Q,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10:LN true stop_T 7 stop_d_7_10:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 1118 125 [0xe240b5b50e0422c1040f290e3440e04004e20e04e10f520fd2b6d6fd2cbfd2e704e08818800fd2f7c4e90e4f850010551010050fd2e8040e38e00d60010100b,0x5040e11b50e0401880e2b5e10e0c122c10fd2f80f290e7880e4fd2f710e2b5e00e2f31012120e340e18010e54a0e94fd2f9f2744fd27bfd29540e94010e9b50e,0x3f65d610040c00f2e0fd2fad60e2c048e0d64f8504144d6e04e05144fd27cbf448e70014e204af2e4f85040f2ee142f05242fd2962020202028e2004e22204e3,0xfd2f952fd1644e11022c12e0c10f271f05114e0f520fd2fb0e1fd2fcc000fd2fd00f520e3fd2b800d6d6fd2600bf0fd2cc00fd2d30fd2ea040e388fd2f7010e0,0xfd2fe20fd2b9fd16520f5bc1fd2d41200fd282c100f5efd2bafd166fd261c1fd2d5102e302022f292004e20e14e00e040fd2ff040b5b50e0422c10eb44004e10,0xe9f2ef2e0ef004fd300fd30140ef50fd2ff0e6440c00b5b50e0c022c10eaf660e0d6c00c00e240e8f2e0e1d6fd302d6e0c0bfe1f0de00e040040d6e2f0de10d6,0xfd303d6e2fd231d6e00f0de04fd304bf4400448e10e04e1f2ee9fd303f2ee802e042fd3052e240020202e0b5e0fd0c0e20e04e20e12bfe20c04fd3064c1bf4e0,0x24b504028e14e0c1e02fd3072400224e124e02fd164fd300fd304c00202e0fd164e22fd1642e042e14402e0c1c14002c000c00220440220224004bfbffd301bf,0xf7ef7efd305fd166fd232fd166f7ef7e4224e20e02c0fd308022b5b52202e44e22fd167f992442e04e22420e034fd2bd11fd2eb00fd2f60fd2f80020200fd283,0xfbcfd309fd2bf1fd2631fd2d6fd30afd2c0120100f5c1fd2d720e1fd2f6fd2f80f290e32e00e1fd2c100102e110022fd2ed20e022001efd1b5b51e10e01e60e1,0x1ed01efc0fd30b1e2fd2341e8bbe02fd0f5fd16855055a335b3b345e3055b3b31015e50e38a0e3550015150e040e03e00ee330e51130fd30c1e001ba020200fd,0x2f00e32020e2f4dfd1691010ba001e25a11ba1e05b71e251e45fd30dfd16a5fd16afd16afd2f1551e2550ba1f851fd30ef0df0dfd2f2f0d0b7301e3f85ee1515,0x1e2515e241148bae1fd30f3e141413e71e5fd2121e23351e13e0fd16be055b3b31e13e2fd30dfd169fd30e88018e1ba8ba0818335515150404e38f0df0d0e210,0x1e701fd3101e10e21e40e11e00e21125e32442e1332e341012e213e10010102e4402e2fd311223342b510e02e0a0e33e100baba2fd16ce30fd16c0e0808aba8,0xfd30f882f052028fd31188fd0c0e2b5fd2f4b58e1d78008e0008e4031fd3121121e20200220fd11d1515f7e8020e02e48e32fd3118288b522002e10800220]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11:List (List Nat):=[[y0,y5,yG,y1,y7,y3,y4],[y0,y5,y1e,y1,y7,y3,y4],[y0,y5,y2,y1,yk,y7,y3],[y0,y5,y2,yk,y7,y3],[yT,y0,y5,y2,y1,y3,y4],[y3B,y0,y5,y2,y1,y7,y3],[yT,y0,y5,y2,y1,y7,y3],[yT,y0,y5,y2,y1,y3],[yT,y0,y5,y2,y1,y4],[y0,y5,y1e,yG,y1,y3,y4],[yh,yw,y0,y5,yG,y1,y3],[yw,y0,y5,yG,y1,y3,y4],[yh,y0,y5,y2,yk,y3,y4],[yh,yT,y0,y5,y2,y1,y3],[yh,y0,y5,y2,y1,yk,y3],[yh,y0,y5,y2,yk,y3],[y0,y2i,y2,y1,yk,y3,y4],[y0,y2i,y2,yk,y3,y4],[y0,y2i,y2,y3C,y3,y4],[yw,y0,y2,yk,y1k,y3,y4],[y0,y2,y1,yk,y1k,y3,y4],[y0,y2,yk,y1k,y3,y4],[y0,y5,y2,yk,y5R,y3,y4],[y5S,y0,y5,y2,yk,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11:LN true stop_T 7 stop_d_7_11:=lSF (nl:=378) (nx:=stop_x_6) (dH stop_P 490 62 [0xe44fd31040e34b5b50e2115e20e61e0001e20e01e00e14b5b50e21e30e71e101e433118fa31e1dcdc331e33e101f861e103001e0001ed3e11e7fd3131e23e11,0xed3e11f861e231ea0e91ef000e6fae001e70e510e21e104e00e01004e5880e11e33fd30c1e18e013fd31201e408e21e90fd31440e01ef80f781ef200e415510e,0xf041e20e41e50e11101fd3151101e10fd3160ea11b5b50e01225e00fd3170e310e641e0001e00e81fd3171e1022bb01e8fd16d0e1faf001e5003003e101ea01f,0xd3151e10e210ef101e60fa40011dce01ef30fd3161e00fd3180dc133001ef40fd3191efd02f071e32a0e31e701f2f1e13e10e01e13e21efb0f07e01e43e11eaf,0x2f1e13e51efc0fd16efd16e1e50e01ee0e11eaf2ff2f1f0bfd2181e0b2fd3131e1f2f1f0be0b2e01b2122d0e412e810f2ff2f1012b22f2f2e00e121b52b2002e,0x10dcdc1e222d0e0f0be0fd0da1e2d01b212e41e2212211f2ff2f11fd30b2b22f2f2f0be7fd210f0bb2fd3131fd16dfd3191e82e41e12e11e02e0551fd2651e23,0x21e020fd0cafd0ca1e122f0bf0b1e02e21e020031e12e0112e01e02e1551]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=(((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2)) (LNa stop_l_7_3 (LNa stop_l_7_4 stop_l_7_5))) (LNa (LNa stop_l_7_6 (LNa stop_l_7_7 stop_l_7_8)) (LNa stop_l_7_9 (LNa stop_l_7_10 stop_l_7_11))))
def stop_x_7:=t16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7:552=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[yl,ya,y2,y1,y3,y4],[yr,ya,y2,y1,y3,y4],[y1i,y0,y2,y1,y3,y4],[yU,y0,y2,y1,y3,y4],[y0,ya,y2,y1,yf,y3,y4],[y0,ya,y2,y1,y3,yj,y4],[yo,y0,ya,y2,y1,y3,y4],[y0,ya,y2,y1,y3,y4,y13],[yv,y0,ya,y2,y1,y3,y4],[y0,ya,y2,y1,y3,yH,y4],[yb,y0,ya,y2,y1,y3,y4],[y0,ya,y2,y1,y3,y4,y6],[yC,y0,ya,y2,y1,y3,y4],[y0,ya,y2,y1,y7,y3,y4],[y0,ya,y2,y1,y3,y4,yO],[yh,y0,ya,y2,y1,y3,y4],[yw,y0,ya,y2,y1,y3,y4],[y0,y5,y2,y1,yE,y3,y4],[y0,y5,y2,yE,y3,y4],[y0,y5,y2,y1,y3,yy,y4],[y2G,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y4,y3m],[y3n,y0,y5,y2,y1,y3,y4],[yl,y0,y5,y1,yf,y3,y4],[yo,yl,y0,y5,y1,y3,y4],[yv,yl,y0,y5,y1,y3,y4],[yb,yl,y0,y5,y2,y1,y3,y4],[yl,y0,y5,y2,y1,y3,y4,y6],[yC,yl,y0,y5,y2,y1,y3,y4],[yl,y0,y5,y2,y1,y7,y3,y4],[yh,yl,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3o,y3,y4],[y0,y5,y2,y1,y3,y27,y4],[y0,y5,y2,y3p,y1,y3,y4],[y0,y5,y2,y1,y3,y4,y5T],[y0,y5,y2,y5U,y1,y3,y4],[yb,yX,y0,y5,y2,y1,y3,y4],[yX,y0,y5,y2,y1,y3,y4,y6],[yC,yX,y0,y5,y2,y1,y3,y4],[yX,y0,y5,y2,y1,y7,y3,y4],[yh,yX,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y5V,y4],[y0,y5,y2,y1,y5W,y3,y4],[y0,y5,y2,y1,y3,y4,y5X],[y0,y5,y2,y1,y5Y,y3,y4],[y1o,y0,y5,y2,y1,y7,y3,y4],[y0,y5,y2,y1,y2H,y3,y4],[y0,y5,y2,y1,y3,y4,y3q]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=552) (nx:=stop_x_7) (dH stop_P 2149 57 [0x669e16e5d56e89e1df9e6f01966f026e5da6e2f00fa1b1b1f09fa1f17fa1f0af03b1f04b16696e996e59e1f189e6f1996e9fd034b1b1f1afd034f0efd034f21f,0x1bb1f0fb19e3fd0350fd0360099fd0360fd0360e0f460f2209df9ebf189e20d9e0fd035f44f441100f330d9e1f34d9e1f6100f44e09e10fd039e10f2b0f2200f,0x44e09e1f019e9f199e40f10fd0390fd039f44f441100f1c0f44f44f1d0e1f23f4700f48f4466fd0106e0f026ef30c2e36e7c2e3d9d9c2edf10c26e30e166bebe,0x6e60d9e2f2cd9e0bef62bee0b1bee0f49bee00bebe5001ef506e4b196e5f44f44d8d8f44edd8d8f44f4466bebe6e5b1b16b16e2beb1e20b1e2f8afd03c2fd03c,0x56e0b1e2fcab1e00b1e161196e3f44f441e701e0bebe06e01bebe0101e5da1ef90f60f601e5f60f601ef30fd03e2fd03e55b11e06006e8006ed096e10efa06e7,0x60ef40f8b0e2b16e3be696e3110be99001be1fcb60e1bef4abee00bee0b111bef4bbebe6e0fd0226e0f006e8dede6e7bebe00dedef33dee6f1cde6e2066beb,0xe6e2006601120e15001ef41d9e1b1e21e6fc3fc31ef500b1e3d9b10e4b1e2f35b1e00b1e10bce3f63bc6110e11e1f25befd040be1e20e0fd040f2d0e1f25f370,0xbce0f09bce9f1abcecd9f34d91e20bcbcf1dbc0d9e01e2002001e00100f640d9d9f4c0010e1f170e9f0e0e560e490ef7090e0f220e1f2c0e0c42c420e26060e2,0xbe0f650e2f640e8f8c0e2f660f8d0e210f4d0ed90e2fd1d2060e0be0e3f2d0e010e6f0a0e9f210efb0fd0422fd04220edf380e2f2af2a1f031e0b7eaf6760011,0xb7b7f1bb7eaf61b7e6fccf39b7e9f23f47b70510115be115be1e200550fcdf68005f2d00110f4c00f8c00f380e01e20e01ef510ef801ef200ea10e31e00e490e,0x260e9bef690e1660e7f2a0e4f040e9f0f0ef80f480e21e20ef00101ea9001e0f8e1e9f8ff6a1e10d90e011f2a01efa0f20f201e5f20f201ec01e10e11e30e06e,0xf21010c2f0cd3e0c2e5d3e1c2e7d3d3c2c26ef900f0cf0c1e02f900f0cf0cfd1def0ce0f92f26f931e12f4ef2630e123fce001e06ef601c2d3d3c2e5d3d3c2e2,0x6e6f9411f6cfcff6df3af95f241f6e1e2d51e7d8d86ef00d8d86e311fd046fd0461edfd046fd0461e1f4f1eb6e41e3f6f1e201e2f96f57f97f57f506e01f3c1e,0x231e001ef9001e0f4e1e331e001efe0c9c91e5c9c91ef20fd049f3dfd04944f984e01e06ef010ef30a0e090e36e8006e60ef00f700e2fd1f40e21e3636e40033,0xaa3e1096e5003fd1f53e003e01e03f993e06ef30336e400ccccdee53e16eb011440e03e1f9a36ed0b066066f4f6e7c2f02c2e76e37e16e4c2c26600d3d3c2e9d,0x3d3c2c26e0011f0ce0f71f0ce07f9b7e2f727e15001ef007e1617e11efc0da1e3f60f606e5f60f606611c9c91e5c9c91e35f3efd04c551e0600667696e107e4f,0x9c7e5f73776ee0f0866f6f6e20e06e1def00dee56e5dede6600ccccdee5ccccdede011f510e15001e1dc1f9d21f4e1ecd0176110050051e2fc4fc411bce001f0,0xcf90f0ce11e200411f091e3bc1bc1f0cf0cdd1f0cf0c1e0f5101e0f53f0c220ca0f45f450e3ca0fd1de0e1caf97caf3dca0e06060e3ca0f9e00f170e120e5960,0x60e5a001050f7100b4f3eb40606007070f530e3f540f3f0f40001010e0660e1530e3990060e0aa00106600776005010e05e10fd054fd0540e350f920e15f5054,0x40e2f0a0e1550e7fd0555e200501e2fd056fd05611b7e001fcef24110b961e05f555561331e0f3c1e0f98110f70013311f031e3b71e0b7e01e0b71ba1e05a01e,0x5e01e4571e055f740500f545501e101e101f9f0e16e00e61770660e21e5fc5fc50e310f6e0e11e30e010f9a00f040e1110e71e00e21e16ef2100fd00ae1002a,0xfc6e1fd05ae7fc6fc6fd05afd05a6ef7001120e1f26f751e12f27f2730e123f76001ef51fd05cfd05c1edfd05cfd05c1e1776e61e896e271e201e2fa0fd05df5,0x6fd05dfd20c6e01e231e001efe1d1d11e5d1d11ef7001e0f27f2706e0131e001e34f77fd05f4e26ef410ef30a0e090e36e8006e5090ef30fd20e0e21e36ef010,0x3a3a00393300f1ef1efd061e53e46ef10003fd20f3e003e01e03fd2103e0011440e03e11e022f2722f271ec2276110050051e2fc4fc411bce002e11e10041e3,0x2e01221e02e112fd00a20022f45f450e62f562f7720e06060e322f2700220eaa001050c300c4200606007070220e2fd2110fd2120fd213001010e0660e1530e7,0xaa00106600776005010e05e10fd054fd0540e65fd20c5440e25e10e3fd0425e200501e2fd056fd05611b7e00f761061e05f2761e0331e20031e5b7e01e0ba1e0,0x5a01e05e01e4571e05520500fd2115501e101e101f270e16e00e61770660e21e5fc5fc50e61e20e21e10e31e00e21ef610ef806ed0ef10660ef216e30e06e70e,0xfd06ea0ef2060ef306e8006ef200ef30a0e090e36ed0ef50fd2140e21e36ef010e8a0e090ef106ea0ef301e00fa30e9fd056fd05600b71e2001e00e01e0001e0,0x1e00e41e20e31e20e15a0e361e00e71e101e06ef60fc3fc36e700f87e1002afd063e1fd064e7fd063fd063fd064fd0646ef700f87e1f78f87e2fa4f87e300f2,0x630e1238001e06eb006ef200ef30a0e090e36ed0eefd2180e290e21e1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[y3r,y0,y5,y2,y1,y3,y4],[yb,yY,y0,y5,y2,y1,y3,y4],[yY,y0,y5,y2,y1,y3,y4,y6],[yC,yY,y0,y5,y2,y1,y3,y4],[yY,y0,y5,y2,y1,y7,y3,y4],[yh,yY,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y1J,y3,y4],[y0,y5,y2,y1,y3,y4,y5Z],[y0,y5,y2,y1,y3,y1I,y4],[yr,yb,y0,y5,y2,y1,y3,y4],[yr,y0,y5,y2,y1,y3,y4,y6],[yr,yC,y0,y5,y2,y1,y3,y4],[yr,y0,y5,y2,y1,y7,y3,y4],[yh,yr,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3s,y3,y4],[y0,y5,y2,y1,y3,y60,y4],[y61,y0,y5,y2,y1,y3,y4],[yb,y3D,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y62,y3,y4],[y0,y5,y2,y1,y3,y63,y4],[y0,y5,y2,y1,y64,y3,y4],[y2O,yb,y0,y5,y2,y1,y3,y4],[y2O,y0,y5,y2,y1,y7,y3,y4],[y0,yq,y2,y1,yd,y3,y4],[y0,y2,y1,yd,y3,yj,y4],[yc,y0,y2,y1,yd,y3,y4],[yo,y0,y2,y1,yd,y3,y4],[y0,yL,y2,y1,yd,y3,y4],[y0,y2,y1,yd,y3,y4,y13],[y1v,y0,y2,y1,yd,y3,y4],[yv,y0,y2,y1,yd,y3,y4],[yF,y0,y2,y1,y3,y4],[y0,y2,y1,yd,y7,y3,y4],[y0,y2,y1,yd,y3,y4,yO],[yh,y0,y2,y1,yd,y3,y4],[yw,y0,y2,y1,yd,y3,y4],[y0,y2,y1,yf,y3,y4,yg],[y1g,y0,y2,y1,y3,y4,yg],[y0,yq,y2,y1,y3,y4,yg],[y0,y2,y1,y3,yj,y4,yg],[yc,y0,y2,y1,y3,y4,yg],[yo,y0,y2,y1,y3,y4,yg],[y0,yL,y2,y1,y3,y4,yg],[y0,y2,y1,y3,y4,yg,y13],[y1v,y0,y2,y1,y3,y4,yg],[yv,y0,y2,y1,y3,y4,yg],[y0,y2,y1,y3,yH,y4,yg],[yb,y0,y2,y1,y3,y4,yg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=552) (nx:=stop_x_7) (dH stop_P 2248 7 [0x116e30033aa3e1096e5003fd2193e00e211396efd000fd066fd066fd067e53e16e9011440e03e1fd21a31e0b0190e36bce11ea0050051e2fc4fc411bc1e32f78,0x210b00010041e3f87f874e1014e1cae10f45f450e0ca22b40e76060e3ca0fd21b0e1cae30e4a0010556060050fd21c040e38e00fa5001010e0660e1530e7aa00,0x1105e005010e05e10fd054fd0540e05e30fa40eb550e5501e2fd056fd05611b71e28e2615960e4110fd21801331e15961e4ba1e05a01e05e48e71e001e10190e,0x16e000990060e31fd21e1e10e21e5fc5fc50e01e20e710fd21a0e1110e11e00e21e16ef0100f88e100bcbcdde1bce7ddddbcbc6ef7001e1bc00fa60f88e10011,0xbcbcf2630e123fd220001e06ef010ef30a0e090e36ef20070ef501030e21e36ef20336e5336e400babab7e73a00393e56ef400114403fd221303e1fa73e310e1,0x33101e3001e2fc4fc411bc1e2bc10e010044660bce561e200500511f1a11bc1e2bc1f88f88dd101e0fd223f8800cae10f45f450e0ca22b40ca0fa60e8ca0fa76,0x60e3ca0fd22400f0e0e1cae00e396060e5a0010556060050fa80fd2230e3fa90faa0fd22800101006060e35535e10fd054fd0540e05e20e7553600990060e0a,0xa001105e005010e2f210e15e00e8501e2fd056fd05611b71e2fd22010e3100311f1b11b71e05961e455ba1e05a01e05e4fd2290500fa95501e10101b70060e09,0x60e31fd22a1e10e21e5fc5fc50e01e20e8f0f0e11e10e31e00e21e16ef010e8a0e090eb6ef500e2fd22b0e4fd22c0e010efe36ed0ee660eff06e20e760ef626e,0x50eb1e00e31ee0e8fc4fc400bc1e30fd22b0e0b01e20e91e00e66ef30006e70e8a0e090eb6ef50001e00e71e00fab0eb6ef0100fd066fd0661edfd066fd0661e,0xf7001e201e2fd22e0e41e101130e11ef606e31ecbaba1edbaba1ef7001e2fab101e10e4130e11e301e2dcfac0e12fab0e2fc4fc400bc01e10e11e10e31ea0e51,0xe40e31e00e4fd056fd05600b701e10e13fad01e10e01e10e01e50e23a0e51e20e71e1011f14101f14101b6e0d1ef201b6e3cdfd231cde310d1e31b6fd01b1b6b,0x6010b6fd232b6e7fd233b6e51e08e2cde0d1e5fd234d18181e322d812d81d8d81e2f14101f14101d81d812c7e112e01b6fd233b6b61c6e2fd235c6e11e0c7edf,0x30edfd236f301b6b6fd2371fd2381c6fd239c6e001c61b6b60101f141b6e2bde210b6a1ab601b6fd0161b6b6010b6fd23ab6e11bde01f06e1fd06d1e2f581f58,0x1b6bde11b6e6fd23bb6e2fd23c1e0bde5f06e5fd23df06fd23e1fd23f11f1410101f141c6e2fc7e2201a2a101b6b62c6c60201fd2401c9ef5012e41b61c6e0fd,0x23bc6e11e08e22828112c9e1faec981811b6b601f14001b6e0f1eef200e2b6b6cffafcfe300b6b6aa1a0b60f591b6b6fd243b6e0fd244b6b6c600b6e00e0b6e0,0x11fd2351b6e10e0b6b6011011cfe2011f1ee2fb0f1eb20010ef41b62b620b60e3c6c60ef81fd2460e2f790eab6e10edf7a0e0fd2490eff01e20e1b60ef802c6,0xe00900c6c6f14fd24a0e22f08e2002c6aa2a0c60f592c6c6fd24bc6e0fd24cc6c6b6b6ccef50002e00e02e00b62c6c6fd23cc6e400dede02020e220200ccccfd,0x24dccb200b20090900f59ecaee0fd071e0fd234fd236fd23dfaefb000fd24d0fd071e6fd24e00fd24fbaef40fb1fd251bae70b9e00bae08b6fd252c6fd253b68,0xc68fd237fd23e8b200b20b7b7008b9ee00bae3fd254f59bae9fd24eba0e0b2f7bf320f7c0e0b2f7b0ef411e20e1b60e2c60ef41f7c0e3f320edc6fd2570e1b6f,0xd2580e2fd2590e2b00e7ba0eff08fd238fd23f80efe0f5a01f140e11f141b61c61c61b600bbfd25bbbf7dbbe300f20e4fd25df20f590e0b2f7bba1e20e2f20e0,0xfd0721e20e1bbe00f20e01e200b201100110bbe200110f20e2fd24ff20b2f7b0e0f5a05d3eff00d2e0b80e2b85c5c5fd25ec5e7d2b8020200f310d2e5c5fd260,0xc5e0fd261c5e030e1532d3e45005d3e2c2c21f280e11f280e02b8d31b8b8fd262b8e0fd263b8e00e0b831fd076e41b8e0fc6ef20002b8e0011fd2641b8e70112,0xe3fc6e0d2b3001fc6e21e0d1efd01b8e2fd265b8e001b8c9134010431d1e41b8e2fb3b8e941144fd267fd0784d1e2fd2684e21d1e01e422fd0791e2f28101f2,0x81015e12f30e0fd07a15c5c5fd264c5e0fb3c5e5fd269c5e2f30e2fd079112201c5e1f7f52fd079522f30e0fd26b1b8b851fb41f30e1531050132f30e51e0b8b,0x80101f281b8e2f80b8e001b8c513b8010b831b8b8010b8f061e2f581f411e2f581f581f06e1fd06d1b8fd25eb8e6f5bb8e2f5cb8e2f06f4111fd270f41f81f41,0xb3f06e2fb5b31fb61f06e21e0c5c50101c91c5e2fd274c5e001b8b8531050135c5c50501c9ef7015151b81c5e0f5bc5e5411252fd07c522c9e0fd275514e0121,0xe23301f1eef900e233fd276fd2773e10d2133fd2783e0fd2793e2f1efd27a00510011fd2691b8e10e0331005011440e2f1ee0fd27b3e1f1ee2110ef01b85b855,0xb80e9330efd0fd27c0e2fb70ef6030e8fb80e0fb90ef311e20e1b80efe03e1090033ccfd2800e23fba3e003e0fd2823e0fd2833e2ccfd07dfd07dccef5000522,0xb85c5c5f5cc5e402e102020e3cce0fd2843e1400cccc3de1e20e01e2f28001f280e5fd07ee0fd07f02e01e2b81c51b81c51002e200d2e1f82d2d2f82d2eafd2,0x86001fd07ee1fd28730e1132fd07ee5112f280e1dddd2b82c52c52b82f82d2e1230e1432fc4e4ddef4002e042fd27024002e2002f8200d2e0fd288d2e64e200d,0xdddbcbc]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y0,y2,y1,y3,y4,yg,y6],[yC,y0,y2,y1,y3,y4,yg],[yn,y0,y2,y1,y3,y4],[y0,y2,y1,y7,y3,y4,yg],[y0,y2,y1,y3,y4,yg,yO],[yh,y0,y2,y1,y3,y4,yg],[yw,y0,y2,y1,y3,y4,yg],[yc,y0,y5,y1,yf,y3,y4],[y0,y5,y2,yf,y3,y4,y6],[y0,y5,y2,y1,yx,y3,y4],[y2K,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,yt,y3,y4],[y65,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,yf,y7,y3,y4],[y0,y5,y2,y1,yf,y3,y4,yO],[yh,y0,y5,y2,y1,yf,y3,y4],[yw,y0,y5,y2,y1,yf,y3,y4],[y0,y5,y2,y1,y3,y2L,y4],[y0,y5,y2,y1,y2g,y3,y4],[y0,y5,y2,y1,y3,y4,y66],[y0,y5,y2,y1,y3v,y3,y4],[y1g,y0,y5,y1,y3,yj,y4],[y1g,y0,y5,y2,y1,y7,y3,y4],[yh,y1g,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y1b,y3,y4],[y0,y5,y2,y1,y3,y4,y3w],[y1K,y0,y5,y2,y1,y3,y4],[y0,y5,yq,y1,y3,yj,y4],[yb,y0,y5,yq,y2,y1,y3,y4],[y0,y5,yq,y2,y1,y3,y4,y6],[yC,y0,y5,yq,y2,y1,y3,y4],[y0,y5,yq,y2,y1,y7,y3,y4],[yh,y0,y5,yq,y2,y1,y3,y4],[y0,y5,yL,y1,y3,yj,y4],[yb,y0,y5,y2,y1,y3,yj,y4],[y15,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,yj,y4,y6],[yC,y0,y5,y2,y1,y3,yj,y4],[y0,y5,y2,y1,y7,y3,yj,y4],[yh,y0,y5,y2,y1,y3,yj,y4],[y0,y5,y2,y1,y3,y2b,y4],[y67,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y1c,y3,y4],[y0,y5,y2,y1,y3,y4,y68],[y0,y5,y2,y1,y3,y11,y4],[yc,yo,y0,y5,y1,y3,y4],[yc,yv,y0,y5,y1,y3,y4],[yc,yb,y0,y5,y2,y1,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=552) (nx:=stop_x_7) (dH stop_P 2187 86 [0xefe0f310e0fd2672f8120e6b80fbb0e2c50fd28a0e2fd2880ecf5d0e1f5e0e6fbc0fd28e0e2fd28f0fd2900e8a0e090e83300330e23300330e4f590ef8045b3,0x5e20ef403e00e89090fd2910fd29200aafd2930fd2940e09090aed0d2e0fd268fd26bfb5fd275fd27b00fd2840d2e2f5dd2e0fd29500fd2965e20e03e00393ba,0x3fd297335050e4b700b705b303e0c53b83345b35e2bae1003fbd303300fd28600440f5e00300bae0fd2950e03e2baf320f5f0e033bae23b70ef011e20e5b80e2,0xc50ef50f5f0e9330ef80c5fd29a0e1b8fbe0e730ef314fb4fb6440efa0fbf0e71330e01f28133c5133b80033fd29dfd29e3e10d20e03e2f2af2a1e20e01e20e2,0xf20e0fd07205101e2003100500110440e2f20e0fd2963e2fbf34001e26eb0667e16efa01fd080bde117e01e2fd080fd25efd080e06e0bde3f83bde07f847e2f2,0x97e1f421fc0100f2c00fd0815f7155c3e35050e4c200c20552e2020200f310fd081e1fd2a4fd081e00e0b45c3c3f83c3e4fd2a5c3e3fd2a6c3e33fd2a700c3e2,0xf436006535fd2a900fc15fd2abfd2ac00fd2adfd2ae0b0b011f6211fd0821f9b11771cde011fd083fd08311401e2fd083141e2fd082cde111fd082e9fd260fd0,0x82e017e8f847e4f847e340861e141cde3fd2a6cde07e0434040434fd2af4e0fd2b01ef9061e001e301e031efa0bde11e3fd2611ef40bde21fd2b11e100f4900f,0xd0847f727e10e13e0036005050e37e000cfe1003a3a0039330fd084e23e1007edf297e4003636003e00cfe33fd2a73e413e0fd2b23e40ef107e20e810e0fd2b3,0xeff17e70eb5eac26560b9b9055ba025d305c25e1010e0675765675f4211025fd2b405b0500b95fd2a95e1375755fd2b555754fd2af151fd2b15e301e0001ec0,0xeb10e01e50e31e10e1fd0850fd2b60e370710e0110e97e00660e5770e1f15fd2b7050ef4010e0f15fc00100fc100411440e2106006011d3d311c261e22fd2b82,0x10b01e1771e15fd2b95015e8bbbb01e05e0010e01e1005e01fd2b01e230031e006ef2111c7e11ebfd2621efc0c7ea6e01fd2ba1e231e001ef81fc7e11ebfd263,0x1ec6e31e16e3101e271e2fc7e26e0131e001e0fd2bb1e30ef826ef400ef50fd2bc0e21e36ef0100f08e1003a3a00393301e103e1006e00e26e3fd2bd6e600370,0x33011440f08e13e01e03fd2be3e46e776e21e6fd2bd1ef80c7e11e7fd2641e501e1c7e16e01ef10561e0b3fd2bfb3b361331e0fd2ba1e0fd2bb10031e3b3fc6,0x61e0b9b901b3fc601e0b3e2061b3761e2020200b9b9001e101e101fd2c00e16e00e61770660e21eb01e20e9110110e11e16ef2112fd087cdfd231cde1112a112,0xa1e22fd2651fd087fd0876edfd2c16e78cde1fd2c2cdcdfd2c3cde627832080238181e00efa26ef000eefc20e270e21e36e31133aa3e1096e53e0fd2c53e003e,0x11376efd01fd088fd232fd088e63e16e3fd2c66e6411443e4fd2c736efe011fd2331eafb31e2fd2c11e6fd2c81e2fd2c61e54fd2c9846e01ef10b01721706e,0x41771e24e31e9cdcd4e01e02fd2c2210b01e00041e144114e1c4ea202cdcdfd267fd089e0fd2cad11fd089e0b4e12fd2c32cde02230036b4e000600b4fd2cbf,0xd2ccb4e0fd2c9b4e5fd2cd744cde04e08e0fd2cefd2cf141fd2d01cdcd6d1d1614d1e041136604034306e07764cd4e3fd042e6202cdcd4e0bdbd2205e000354e,0x2cdcd441e74d161e48e014d11e14e0118e261476001331e10fc20133614761e448e71e04e01e74470101e141771e048e31ea884e0118e40e013fd2c71e248e21,0xef31fd2351eafd2691e3fd2d1fd2d21ec71e201e15fd2d3fd08a51e801ea2271e02122bd5dc251e32e412e01e32e1101122c7114001e0fd08be11e12a2a1e17e,0x62b01e1c7c723f3b020f3b311f8a11fd08d1e222c71e2fd08b1fd08bfd08b1e12c7e11e22f7f1fd08dfd08d17eac7c71e02c7c7fd2d4c7e0fd2d51fd2d612fd0,0x8eca020122d82e4fd08ee02f301212e0c32e0fd2c92e1fd2d32e0171727c72e002e1fd2d4252e1bd2fd2d7fd2d8fd2d92fd2da2212123fd2db0200322fd2dc22,0x220121c7c715e22f30f305115517557152211fd2dd3530113110505e52e4552245e30552e15bd55fd2de553055031e15d81e7fd2371e05f301e55e01e4571e4,0x552c75fd08fe011fd2d5fd2d755155fd2df551e15e41e5f15e11e0c722c755fd2e01fd2e11e7fd2381e2fb41f151e54011fd2d6fd2d8fd2de1151e03001e0fca,0x11fd0901e2fd0911fd0921e330113e31e2fd090fd239fd090e83a11393e517ef304114403fd2e2303e1fd2db3e3130113313e30ef207e2010e81e0030eff11e2,0xe2770ec1e06ef01112bdbd1bdfd093edf80fd093e0116ef50bdbd1e02bdbdfd2e3bde21e12b0f12320f12023fd2e41fd2e51e00ef12fd095e70e11e30e4106e,0x40ef601030e21e36ef2039116eb1fd096fd23afd096e83a11393e413fd096fd09616ef304114403fd2e6303e1fd2e73e3130113313e31e0fd2c81eff07e1117e,0x11ef30fd23b1e6f5b1e1fd0971e14fd2e884e011fd2e9166716eb0167160106e07e9fd2ea7e5fd2eb771e06ed1fd098fd23cfd098e6f5cfd098e041144fd2ecf,0xd0994e21c7c71e82201e00041e94171e0bdbdb3dcfd2eddc11bdbdfd2701bdbd1e24bd1e0fd2eebd1fd2ef]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yc,y0,y5,y2,y1,y3,y4,y6],[yc,yC,y0,y5,y2,y1,y3,y4],[yc,y0,y5,y2,y1,y7,y3,y4],[yh,yc,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3u,y3,y4],[y0,y5,y2,y1,y3,y4,y69],[y0,y5,y2,y3t,y1,y3,y4],[yb,yo,y0,y5,y2,y1,y3,y4],[yo,y0,y5,y2,y1,y3,y4,y6],[yC,yo,y0,y5,y2,y1,y3,y4],[yo,y0,y5,y2,y1,y7,y3,y4],[yh,yo,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,yA,y3,y4],[y0,y5,y2,yA,y3,y4],[y0,y5,y2,y1,y3,y1N,y4],[y1t,y0,y5,y2,y1,y3,y4],[y0,y5,yL,y1,y3,y4,y13],[yb,y0,y5,yL,y2,y1,y3,y4],[y0,y5,yL,y2,y1,y3,y4,y6],[yh,y0,y5,yL,y2,y1,y3,y4],[y0,y5,y2,y1,y3,yH,y4,y13],[yb,y0,y5,y2,y1,y3,y4,y13],[y6a,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y7,y3,y4,y13],[yw,y0,y5,y2,y1,y3,y4,y13],[y0,y5,y2,y1,y2c,y3,y4],[y2I,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y6b,y3,y4],[y0,y5,y2,y1,y3,y2e,y4],[y0,y5,y2,y1,y2J,y3,y4],[y1v,yv,y0,y5,y1,y3,y4],[y1v,yb,y0,y5,y2,y1,y3,y4],[y1v,y0,y5,y2,y1,y7,y3,y4],[y16,y5,y2,y1,y3,y4],[y0,y5,y2,y1,yQ,y3,y4],[y0,y5,y2,y1,y3,y1u,y4],[y0,y5,yN,y2,y1,y3,y4],[yv,y0,y5,y2,y1,y3,yH,y4],[yb,yv,y0,y5,y2,y1,y3,y4],[yv,y0,y5,y2,y1,y3,y4,y6],[yv,y0,y5,y2,y1,y3,y4,yO],[yh,yv,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y3,yH,y4],[y0,y5,y2,y1,y7,y3,yH,y4],[yh,y0,y5,y2,y1,y3,yH,y4],[y0,y5,y2,y1,y3,y2d,yH,y4],[y0,y5,y2,y1,y3,y2d,y4],[y0,y5,y2,y1,y3,y4,y6c]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=552) (nx:=stop_x_7) (dH stop_P 1981 84 [0xca00ca0220b4e12fd2e32bde0223b40e0b43fd2e71b4e000100b4fd2f0fd2f1c4e3bdbdf81fd09ae0fd2f2f061fd09ae0b4bdf83bdbdb4e0fd2e8b4fd2ecb4e3,0xfd2f37bdfd2eebde0b3e0fd2f4fd2f5fd2f6fd2f7fd2f81fd2ed1fd2f91bdbd133fd05500100fd05533500502204402205e0fd0550e0fd055331f58f5811b3f0,0x6e0fd09be041174771b3bdb311fd2fabdbdfd042fd042bdbdb3b3bdbd4554e0bdb3bdbdb3fd2fbb3001e5fd2e4101b3fd2e1b3110031e1b3f581e1fd23e1e0b3,0xf061e1b3b3f42b3e01e1471e24bdfd2fcbdb3fb2fb2fd2f4b3b31e2b3b3fd2fd1fd2df1e6fd2fe1771e0bdfd2fffd2edbdb3b31eafd2e5101e000311fd23f1fb,0x61fc01e2fd2e9141fd2effd2f5fd2fbb31ef71fc7e11ebfd2741efa0771e382821e631e001ef810ef801ef400ea1eb001ef71a1e091e1fd2401e63e41ef70fd3,0xfd3011e10b01e771e13e5112271e30101e622771e22154e1001e401e02e01e02001e22e01e22e0124200ca02e402e0c302cd30037271007001212fd09df3e2,0x122c92e0fd09de02c91212e3fd2e82217172744252e18e02fd302221218837701131107715e22c9c951e0771522114e100552e74e25e12e05e14e025544001e4,0x1501331e1001e231e001e65c91e38e015c91e15e271e5528e61e0550101e33131e641771e04228e11e801401131e001e6884e111fd2e98e21e06ef41010fc8c,0xffafcf1fc8e5fd303a00fc8e7fd276fc8e00106e30cfe40e211fd2d116e60cfcf1e02fd304030f430cfcf3f12fd3051e12fd306330e13e0001e06ef801fc8fd3,0x7fc8e6fd277fc8e016e1cf11fd2d216e3fd30811fd3093f43cf331fd30a1ef51fd2431eefd2781efc001e2fd30b3fd30cfd09f3e31e231e001efa06101e0fd3,0x61e331e001ef01fd2441e6fd2791eb6e31e13fd30d83e01e30efa06e10ef406e70060fd30e0ef501ec44fd30f44fd306441141771e20030031e8dd01bc1cfcf,0x4e00012fd304210b01e22001e000101e0440eb3f450e8f1e0010e130f430e13fd30c3fd30d3e00fd31005500fd2d3b4b400310100707040030e13040fd311001,0x10e81fd312101770110e21ebfc50e810fd30a0e11e20e01e00010e11e90e91e4010e11010e31e10e110fd3130e31e30e41771e00e322fd314220e122fd31520,0xea10e02e20e44001e00ee10e030e3fd3140e010ef427e90ef30360e83fd0a00e5fd0a1e21713e0003e00ea1e30014001e7fd0a0fd0a00e01e30fd3160e31010f,0xd3170eb1e0010e41e001e5f8b11fd0a21e20e0110011001e20e11e10fd2460fd0a2edfd27cfd0a2e007ef30008fd318804fd31440110440e3430e111440e01ef,0xa0fd3191e00e11e00e013001ef80f791e6fb71ef007001e10e11e101e00efc210e16ed0ea1e00fd31a0eb1ef21f7a1eefb81ef80fd31b101e201e2fd31c0e41e,0x101130e11ef61fd2491eefb91ef8001e2fd31a101e10e4130e11e301003fd30e0ef00fd31b0e86003ec0ef02dcfd31d0e12fd31a0e6110e11e10e61e30eb1001,0xe00e8110e13fd31701e10e51e00e13fd0a30e31e40e81e101e06ef601ccfd24a1fd0a4e5fd280fd0a4e016e8fd0a511fd31e3fd31ffd0a5331fd320100f4a00f,0xd0a67f9c7e10e1c4c4002100c40c40e37e000f08e1002afd321a00fd0a6e7fbafd0a6e0007e50e07e7fd2ea7e50f08e1fd322f08e23f3bfd32321f3b12fd3243,0x30e13e00031ef21fd24b1eefd2821efc0fd325101e2fd3263fd327fd0a73e31e261e001e1f4b11fd0a811fd0a9fd0a911401f7311771fd0a91881e1fd0a91311,0xfd0a8e9fd24cfd0a8e6fd283fd0a8e0117e4fd2eb7408fd3288fd324803e211403317e5fd2eb7e341fd32914fd32a4fd32b83e01443120fc3fc31e122fd07efd,0x7e1e00e02e21e021fd3297171e322fd32c21e62e41101e161e17101101e02200300122722fd32d22fd324227100112e37722611003003120bcbc21fd31e122d,0xddd22bc0e022fd3222e0b0221fd325124fd32a442fd0aaf512e140024e0100101240e230fd31f030f45f450e63e003fd3273fd32b3e00cf0eccc00de002e002f,0xd2ec2e00106007070220e23040fd32e0010fd32f0e41e130fd0abfd0ab0e61e330fd3120ef001e00e01e00e110e110e0110e01e00e67e00160e230e430fd3200,0x30fc5fc50e63114e00e9fd0ac004e10e3101eab0e324e01ef21f821ef80fd3301e28fc31e58e018fd07e01e4fd2861e6020201e0448e301e10110131e001e901,0xfd3311e10e2101b90ef001e30e01010e3110e21ea8e018fd07e01e4fd2871e601e0020244221e30110e01e201e2f3511fd0ad1e20e01e300110e41e10b9e101e,0x23a3a00393e505101e337113e3001104403b9ec0e133101ef710ef801e860e21170e210e51e5fd332100]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y2N,y0,y5,y2,y1,y3,yH,y4],[y2N,y0,y5,y2,y1,y3,y4],[y6d,y0,y5,y2,y1,y3,y4],[y6e,yb,y0,y5,y2,y1,y3,y4],[yb,y3k,y0,y5,y2,y1,y3,y4],[y3y,yb,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y1V,y1,y3,y4],[y3z,yb,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y3A,y2,y1,y3,y4],[y1Q,yb,y0,y5,y2,y1,y3,y4],[y1Q,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y1,y3,y4,y1R],[y0,y5,y2,y1,y3,y4,y1R],[y2h,yb,y0,y5,y2,y1,y3,y4],[y2h,y0,y5,y2,y1,y3,y4],[yb,y0,y5,y2,y1,y1l,y3,y4],[y0,y5,y2,y1,y1l,y3,y4],[yb,y0,y5,y2,y3,y4,y6],[yb,y0,y5,y2,y1,y7,y3,y4],[yb,y0,y5,y2,y1,y3,y4,yO],[yh,yb,y0,y5,y2,y1,y3,y4],[yw,yb,y0,y5,y2,y1,y3,y4],[y0,y2,y1,y3,y4,y6,yi],[y0,y5,yu,y2,y1,y3,y4,y6],[y0,y5,yu,y1,y3,y4,y6],[y0,y5,yu,y1,y3,y4],[ye,y0,y5,y2,y1,y3,y4,y6],[ye,y0,y5,y1,y3,y4,y6],[ye,y0,y5,y1,y3,y4],[yC,y0,y5,y2,y3,y4,y6],[y0,y5,y2,y1,y7,y3,y4,y6],[y0,y5,y2,y1,y7,y3,y6],[yh,y0,y5,y2,y1,y3,y6],[yw,y0,y5,y2,y1,y3,y4,y6],[y0,y5,y2,y1,y8,y3,y4,y6],[y0,y5,y2,y1,y8,y3,y4],[y0,y5,y2,y1,y8,y4,y6],[y0,y5,y2,y1,y8,y4],[y9,y0,y5,y2,y1,y3,y4,y6],[y9,y0,y5,y2,y1,y3,y4],[y9,y0,y5,y2,y1,y4,y6],[y9,y0,y5,y2,y1,y4],[yC,y0,y6f,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y6g,y4],[y0,y5,y2,y2M,y1,y3,y4],[yC,y0,y5,y2,y1,y7,y3],[yh,yC,y0,y5,y2,y1,y3],[y5,y2,y1,y7,y3,y1n,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=552) (nx:=stop_x_7) (dH stop_P 2211 67 [0xe61e00e21e00130ed1e10e0101fd3300e210e11e20ee70e010e81e0030eff11e20e5fd3300e81eba1e291e7bbfd3330e0113001ef80bbe101e23e101e901e10,0xe11e4001e2dddd11bc1e22f78200100440bcbc1ea0020051e12e0101e0240e01e120bce21e30050051e2dddd11bc1e2220e01e000411f63112211bc1dd1dd101,0xe0d0f881271e82fd2c221fd334100441e422fd3352e01e02124e01e12e01e02e01241fd0aefd0ae112e2fd3352271e32c72dc252fd0af101002e3fd0af2e14e1,0x12241104002e112c71e100112e4124cd20044fd0b0fd0b0112e3722fd3362e04e22fd0b1d0e124e221241e52271e122fd3362e012dc2b31e72e01e12e001e10,0x2e01e02e112bd0e0120bcbc21fd337122dddd22bc12e2fd33820024400502e70020fd33902332fd0b22e04e004e1103090033160033aa3e1093e073e0133b90,0xe03e000f2d00fd0b25e20e05050e32e2b9e10202003e102e042b323e1002002003e50e54dc4dce30fd3390e14430eb1002040e1fd33a0e2100b004e50efc24dc,0xdc440e110e270ef10fd33b0e2b00e210e1230e72fd33c2e0fd33d22fd33e24b90e72e40e220fd33f0e4220ef50770e1160e2b9b90eff142fd2ed20ed50050fd0,0xb3e0455b34bb0e3233020fd33ff25e624dd04bc24e0212024fd34004b01040424fd3414e700f3700fd0b35e20e03e0031005050e355b300bbe1003a3a0039330,0xfd0b3e23e105b303e07313345b35e303bb3fd333303e000bbe43e503e0b03e4fd3423200d0e32c32c320e0230fd33a04fd3413230102fd340fd343fd33300f64,0xfd0b4f5302040fd2230e72e0020200fd2880fd0b4e1fd344fd0b4e042fd2ee240022fd3452e0fd3464fd34744fd34844fd349010fd34a1fd34b0b0b010011b,0xaba01551e023344b00e6344fd33b4e03f4cfd0b5104bc14fd34c48e024dd04bc24e0212024fd33804b02010184fd3474e80e41e30e344bb0ed1e301e00e21e10,0x10e0110e34b00e1230e72fd34d201fd34e0e0fd33e0e0b004e10e41f15f151e00e444fd3420e54fd2ef440e1fd3480e110e11e4dddd11bc1e32fd340210b0001,0x44001e80e0300311bbbb4e1014e30efe0fd2a40e0fd2ca2fd2f220e2f050fd34f0e2fd3500fd3510e8fd3440eaf5d0fd3520e2fd3530fd3540e2fd3550fd3560,0xe9f59e20ed2f450ecf050010e122f432e00b42b420e1227022fd2a52e00b42b420e722fd3570220e2fd3580fd3590fd35a001010ef01b5b50ef50fd34f0e0fd0,0xb8e000fd35b0e0b42b420e2fd357070e2fd3450e8fd35c0e2fd35d0fd35e0e210fd35f0e26ef8000cfe101e10fbb0fd0b8fd0b806ea011cfe2fd3600010e220f,0xd361022f45f450e622302fd3622fd36320e02210ef30fd35000fd0b9fd0b9022c30e1fd2cd2fd2f320e122fd357220e2220e2fd3640fd3650fd36600fd3670fd,0x3680e4fd36900b5e00e2c302fd36a2fd36b20e1fd357060efd1fd3510e0fd0b9e00e2fd3460e8fd36c0e2fd36d0fd36e0e2fd36f0fd3700e07ef6000f6500fd0,0xb90e1fd21c0fa80e4f08e10fd0b9e2fd28afd0b9e00f08e4fd37100fd3720eb3e40e460ef8142b320e83e00ef003fd373330e83f450e4f5e00fd0bae10ba00b7,0x5532b43300310fd3600050fd3710e3330e140030e03e103e00bb0e2340b90010fd3740e1f8c00fd0baf540fd2110e230fd375fd376fd377080fa90e3fd0bae2,0xb9e10fd0bafd378fd0bae6fd352fd0bae00b9fd2a9b9e03fd379fd37a38fd2d7fd2f48fd358fd35c00fd364fd36c0038803300b9e3fd347b9b930e0fd37bfd37,0xcbb8b9010fd37d1fd37efd37f0ef60b90e5b00efa1fc10e08fd2d8fd2f580e8fd3480e610e330f45f450e0322b4030fd3430e333b930b90eaf20001055101005,0xfd3720e140e3330040fd380001010e6fd381fd3820eab5e00e9fd35300f16f16fd2ab0b42b42fd2ce2fd2f72fd3590fd35d00fd3650fd36d0e3430e34fd3490,0xe580b9e20fd3830180b90e8fd3830fd3840e1f6600f16f3f0fd2120e24100fd3859fd3861fd3876004fa500faafd2280e4f16e2b9e100f16f16fd388a00f16eb,0xfbcf16e00b9e041fd3897fd38a1474fd2cffd2d9fd2dafd2f6fd2f84fd3024004408b9ee0e0430e1414b90e14fd3800ef00fd38b0ef70b5b50eafd3540e0f16e,0xfd2ac0e0fd38c2fd38d20e2fd35a0fd35e0e2fd3660fd36e0e2fd38e0e8b9e100fd3840bb0e2f8d00f16f400fd2130e2fd38f0fd390fd391fd3920e3f16e2,0xb9e10f16fd393f16e2fd28ef16e00b9e0fd394fd395fd396fd397fd31100fd32e0b9e7fd3800e2b5e10e0b422b40fd3980fd3430e8fd37d0b9fd383b9b90ef30,0xfd3550010fd2ad0fd2d02fd2f9210100fd3670fd36f0e3fd34afd34b0e3fd37d0fd37e0e2fd3830fd3840e51eaa1e291e9bbfd333bbe20e01e10b000113001ef,0xc0bbe1001e5fd28f1ef2001bbe410e111fd374fd37f1e10110e3b5e00fd39922fd39a00fd39b0e5fd37e0fd3840b90efd1fd3560e0fd0bce000fd2ae0e510fd3,0x5f0e2fd3680fd3700ea1e3fd39c11fd0bc1e2bbfd39dbbe4fd374fd37f00f4d00fd0bc1e20e51e10bbe100fd2900fd0bcfd0bc0bbe0100fd32f0ec903300330e,0x23300330ef0242b320ed3e00efe21ef300eb1e10e6b00ef2370701060e34fd2ddfd2fa440ea3e00efc03e7b9e33e413e100f3800fd0bd5e20e03e34050055b30,0xb9e103e20fd0bde005b9b93e145b35503e003300880440ef90330ef2010ef314fd2defd2fb440e155b7e0babab7e33a0039330b7e83e105b303e0fd39e3f273,0x345b355b7e23e4fd39f30330088040e3fd375003e0033b763e050050fd3a00e03e3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[ym,y0,y5,y2,y1,y7,y3,y4],[ym,y5,y2,y1,y7,y3,y4],[ym,y5,y2,y1,y3,y4],[y0,y2,y1,y7,y3,y1d,y4],[y0,y5,y2,y1,y7,y3,y17,y4],[y2f,y0,y5,y2,y1,y7,y3,y4],[y0,y5,y2,y1,y7,y3,yB,y4],[y0,y5,y2,y1,y3,yB,y4],[yh,y0,y5,y2,y1,y7,y3,y4],[yh,y0,y5,y2,y1,y7,y4],[yh,y0,y5,y2,y1,y3,y4],[yw,y0,y5,y2,y1,y7,y3],[yw,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y7,y3,y4,yO],[y0,y5,y2,y1,y7,y3,yO],[y0,y5,y2,y1,y7,y4,yO],[y3B,y0,y5,y2,y1,y3,y4],[yh,y0,y5,y2,y1,y3,yO],[yw,y0,y5,y2,y1,y4,yO],[yh,y0,y5,y2,yG,y1,y3,y4],[yh,y0,y5,yG,y1,y3,y4],[y0,y5,yG,y1,y3,y4],[yh,y0,y5,y1e,y2,y1,y3,y4],[yh,y0,y5,y1e,y1,y3,y4],[y0,y5,y1e,y1,y3,y4],[y0,y5,y2,y1,y1L,y3,y4],[yh,yw,y0,y5,y2,y1,y3,y4],[yh,yw,y0,y5,y2,y1,y3],[yh,yw,y0,y5,y2,y1,y4],[yw,y0,y2i,y2,y1,y3,y4],[yw,y0,y5,y2,y1,yk,y3,y4],[yw,y0,y5,y2,yk,y3,y4],[y0,y5,y2,y1,yk,y3,y4],[y0,y5,y2,yk,y3,y4],[yw,y0,y5,y2,y3C,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=552) (nx:=stop_x_7) (dH stop_P 1320 6 [0x33011baba11b71e2fd3a110e31e00031e0f671e0fd0be1e2b7181e13b7e11e23e0ba1e03baba1e03e01e00fd3a20300fd3763301e101e0fd3a311fd0be1e2fd3,0xa4183b7e01e23e01e2bafb11fd0bee33fd3a5313fd0bee63e11515513fd3a631331e23e3fd3a73f0d334f0d11f0d443fd3773e2fd3a83e113e2116ef601bafd2,0x511fd0bee5fd297fd0bee016e8f0d11fd34c3fd373f0d331fd3a815e2b758833a3a3ba3fd3a5335b7545b7b75b7b73e185b35533fd3a93f053345b35bae13e4f,0xd3aa3fd0c0334fd0c088fd0c048bae1fd3ab33fd3783e2b533b7b73e04bae03fd3ac3e85e2fd39e55fd3a65e2fd252fd0c1e03fd3a913fd0c1e3335b3e0313e0,0x4e332fd0c23fd0c2e055b3fd379b3b3fd3adb3b31e0410113e41e851013701e10031e13f271e1fd2531e03f051e13351e3331e033fd3aef7e3f7ef7efd37a331,0xe233fcdfd0c4303fd39ffd3a23fd3a7310108e023fd3aa03fd0c4e18ba08b78335532fd3ae2151503303e004b9b94e1883e00e13348b9b90e18003380b9b93e0,0xf6800fd0c4f74020e280fd22908100210e42e2b9e10202202afd3afa00fd0c4e3fbdfd0c4e002fd2b422b982fd2fc221272127300300b9e2fd338b9b93e00e,0x38b9e20e23003e00e1330e75fd3b0501fd3b10e310e43fd3a830e53b5b50e61fd3ad1345b350e71e1001030ef40360ef303e30e93e70e13eb0e2330ef20770e,0x1160e730eff11e20ef00101eefd3b2fd3b31e3361ef103e11e7f7b1e23e11ed3e11f861e231eba1e291e9bbfd333bbe30e0113001ef80bbe101e23e101e901e1,0xe11e30e51ec0e13fd0ab0e8f5f001ef400ef001130fd3b40e01e20e11ebfd3a01eef7c1e2fd3ac1ef9008e501e0fd3b51001fd3b61fd3b71e20ed3e30ed3e70,0xe513e40ef1011030fd3b80ef2010e070e3b00e010ef621e20e21e00e5fd3b50ef60110060efa11ee001ef60001160ef041fd3b91e00e250efc04f15fd2fef150,0xe5411330e410ef10fd3b960e7fd3b00eff14f15fd2fef150ef10fd3ba0e0f6900fd0c67e10e1fd21e0fd22a0e37e000fd2570fd0c6e5fd29afd0c6e007e80fd3,0x310fd34d0e1fd3b000fd3bb0e6170e11fd3b90e51ef300e71e20e41e20e41e10edfd3b970e7fd3b10eff11e20ef0010e06ef6000fd2580fd0c7e5fbefd0c7e00,0x6e8011fd34e0e1fd3b10010ef61fd2590efb07010082fd2ff20e9fd33e0e610e030ea1fd3b41e601fd3bb1e10e21e7fc5fc50e01e30fd3bc0e310ef20fbf001e,0x70e51030e01fd3bd1fd3b71e7fd3ba1e00e113e0001ebfd3befd3bf1efd0f5a1ef10003fd3b80efb03ee0efc11e891e9fd3c0fd3c11e1f2ffd3c21e231efa0f2,0xf201e53e11eaf2f1e13e6133001e1fd3c01e0f071e80bbe10013fd3b21e9bbfd25b1e3dcf2001e0331e701bb1e23e10e11e13e3101eafd3c11e2f071e7bbbb1,0xe23fd3b31efa0fd3c31e63e11eabb1e13e61300f8f00f071e30fd0ca010bb110011001e20e11e20f07bbf7dbb1bbf07e4fd3c4a00f07e7fd29df07e0012fd2b8,0x210bb112711271e2003e100bbe011012fd340030fd3430bbbb30e21bbe83e0fd3b200fd3be1e0f6a11f071e2fd0ca1fd0ca1e2fd0ca131e2f07fd3c5f07e6fd2,0x9ef07e01fd3c61fd3c71e2fd31613bbbb11fd39dfd3403fd343bb33fd3b31fd3bcfd3bf1ebfd3c21e2fd0cb1e7bbf070e0113001ef80bbe101e23e101e901e10,0xe11e30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 (LNa stop_l_8_1 stop_l_8_2)) (LNa stop_l_8_3 (LNa stop_l_8_4 stop_l_8_5)))
def stop_x_8:=t16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8:275=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[y0,ya,y2,y1,y3,y4],[yl,y0,y5,y2,y1,y3,y4],[yX,y0,y5,y2,y1,y3,y4],[y1o,y0,y5,y2,y1,y3,y4],[yY,y0,y5,y2,y1,y3,y4],[yr,y0,y5,y2,y1,y3,y4],[y3D,y0,y5,y2,y1,y3,y4],[y2O,y0,y5,y2,y1,y3,y4],[y0,y2,y1,yd,y3,y4],[y0,y2,y1,y3,y4,yg],[y0,y5,y2,y1,yf,y3,y4],[y1g,y0,y5,y2,y1,y3,y4],[y0,y5,yq,y2,y1,y3,y4],[y0,y5,y2,y1,y3,yj,y4],[yc,y0,y5,y2,y1,y3,y4],[yo,y0,y5,y2,y1,y3,y4],[y0,y5,yL,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y4,y13],[y1v,y0,y5,y2,y1,y3,y4],[yv,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,yH,y4],[yb,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y3,y4,y6],[yC,y0,y5,y2,y1,y3,y4],[y0,y5,y2,y1,y7,y3,y4],[y0,y5,y2,y1,y3,y4,yO],[yh,y0,y5,y2,y1,y3,y4],[yw,y0,y5,y2,y1,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=275) (nx:=stop_x_8) (dH stop_P 1822 55 [0xfd000e09d59e9df9eaf019e6f029d9da6d96f006f096f176f0ad9f03d9f04d9f18d9f19f1af0ef21f1b96e39fd0059e66e1f0ff466e1b0b06e0f226e0f336e0f,0x346e0f616e09d59e56e2996e5996e399aa9e5aa9966f2b6e5f106e2f1cf0cb1b1f1df0cf23f0cf47f48b1f2cb1b16e39ae19e36e0f626e0b06e0f496e0f8a6e0,0xfca6e0f8b6efb099aa9e5aa9966776e4776e17fd00ab1b1fcbfd00af4afd00af4bf35b1f63b1b16e39ae16996e796e0f2d6e0f376e0f646e0f4c6ef009e26e79,0x9aa9e5aa996e9b0e5f65b10b1b16e39ae16996e8f8c6e0b06696e0f666e0f8d6ed996e899aa9e5aa996e9f87b1b1f4df87fd1d2f87f38f67b1fccb1b16e39ae1,0x6996e8f396e0b06696e0fcd6e0f686e09df9e96e59e26e399aa9e5aa996e9f88b1b1f69f88f8ef88f8ff6ab1f90b1b16e39ae16996e8fd1de6e0b06e0f926e0f,0x93669ef506e499aa9e5aa996e90b1b1f4e0e13b10b1b16e39ae16996e8fce6e0b06e0f946e0f6c669e56e8996e59e4aa9e5aa996e90b1b1fcf0e1f6d00b1aef4,0xb0e1ae1f3af95f24f6ef4ff6ff96f97a99b0e5ae5f50af3cf3df98f70aef40d2fd1f4fd1f5d2f99f9af71f9bf72f3ef9cf73ae1d2f51d2f9dd2f53d2f9ed2ae,0x1f54f3ff40f55f74ae2996fd010dafd010e06f2b66776b0c26b0b0667e296c26c26c26c2c27e0b0e3797e2afd010e3fd1f4fd010e066b0b06b0e267e0f9f7e36,0x6b0e3f75b0e07f767e0fa07e0f567e0fd20c77f77fd20efd20ffd2106e8a6e096e2b06e0fd2116e0fd2126e0fd2136e0fd2146efa0b0e3fd012e3fd1f5fd012e,0x6e3b066fa36e4b0e5f78c8fa4c86ef11a696e3fd014fd014f3afd014e6f99fd014e06e3fd2186e0b06676e0fd2196e0fd21a6e3fd21b6e5cdc8c8fd21ccdfa5,0xcdfd21efa6c8fd220c86fd016f00fd016e06e2d86d86b1e167e296d86d8d87e0fd016fd016f95fd016eef9afd016e067e0fa37e0fd21b7e5fd2217e1c7b1b1fa,0x77b07e2fd223c7fd224c7fa86e0fa9b1faab17fd2287e0fd229776e8a6e096e3fd22a6e0b06676e0fd22b6e0fd22c6ef80fd019fd019f24fd019e6f71fd019e0,0x66f9f6e6fab6e2fd22ebdb1b1facbdfadbdfd231fd232b1fd233b166797e067e0a7e097e3fd2347e0b06e07e0fd2357e0fd2366fd01bf09fd01be06f1066776f,0x606f606c8c8f606f606f60f607e0fd01bfd01bf6efd01be6f9bfd01be067e6fab7e1fc7c8c8fd237fc7fd238fc7fd239fd23ac8fd23bc86ef11a6a69696e3fd0,0x1efd01ef4ffd01ee6f72fd01ee06e4fd23cfd23d6e1b0b06e0fd23e6e0fd23f6676e2cf66fd2216e2fd2406e1cfc8c8fae3fafcf33c8fd243c860f1700fd0206,0xe20e06060e367e2967e000f6f0fd020e5f3efd020e867e6fd2407e40fd2440fb00e2b07e2fd246f7900f7a7fd2497e2fd24a76eaa6e096e3fd24b6e0b06e0fd2,0x4c6e0fd24d6676ef8000f960fd021e5f9cfd021e06ebfd24e0c8c8fd24f0e1fb100c86677997e16fd2517e1aa7e1997e3fd2527e0b07e0fd2537e0fd2547766f,0xd022f0afd022e06f1c66776de6de6de6de6de6367e0fd022fd022f97fd022e6f73fd022e06f087e5fd22e7e4fd24ef08f7bf08f7cf08fd257f0833fd258fd259,0x3b1fd025f03fd025e0b1fc3b1c8b0e1b1e26b19b16b19b1fc3b1fc3fc3fd025e2b0e1fd025ebf51fd025e0b0e1c8e26b17b16c87c8fd244c8f7bb0e3f5ab0b0f,0x5ab0e4fd25bb1f7db1fd25dfd25eb1f31fd260fd261b1fd262fd2636bce1fd2646bcbcfd028e3fd2656fb37fd2677fd2686b0f5ab0e1fd269f7ffd26bfb4f80f,0x5bf5cfd270bcbcf04bcbcfd028f1dbcfcbbcb0e1f4dbcf69bcf4ebcfcfbcbcfd028e2b0e1bcfd028e2f9dfd028e0b0e1fd21cfa7facfd237faefb0fd24ff7cb0,0xe0f5ab0e2f81b0e0fb5fb6fd274fd27500f1800fd029f230f4a0e2fd1d20f8e0e360906090fd029e2b0e10fd029e2f53fd029e4fd276a09fd029e1b0b0f75b0e,0xfa5fd224fadfd238faf00fd257fd2776fd278fd2790706fd27a7fd27bfd27cb0e2f81b0e3fb7b0b0fb7fb8fb900fd280fbafd282fd283fd284f820f310f5bfd,0x286fd287fd288fbb0b0b006090906090fd28aaa0a0fd02ae036073706b0fb7b03f7f0f5d3fd2620f5e0b0b000f1900fd02af470f4b0e2f380f8f0e3fd02ae2b0,0xe10fd02ae2f9efd02ae0b0e1fd21efa8fd231fd2393003b0e4fb7b0e03fbc00fd28e3f2af2af1af2ae0f48b7f35b7b9b7f65b736b7b7fd28f9fd2906fd291fd2,0x9239f67b7f6ab73b7f6db7b7f2ae2f3cf2ae4fd293af2ae9f3ff2ae0b9f77f78b936fd2947fd295637fa6fa9fd232fd23a3f79fb133b0fd296fd297b9b93f7fb,0x9b9fd25bb9b9fb5b9fb8fb9b93fbcfbdf5ffd29a3fbefbffd29dfd29ef83fbdf5f3fbe00f0e00fd02eb10b10e2b1e20e160906090fd02ee2f3dfd02ee6f40fd0,0x2ee80fd20ec80c8e200fd258c860706c870b1b1fb60e2b00f310b00f84fd29dfd29ef830f29b1f42b1fbff420fd29af2906090906090a0a0906fc0fd2a47fd2a,0x507fd2a6fd2a76f430b00fd2a90f5b0b0fbdf5ff2a0f29fd02e00f2100fd02ff2c0f630e2fcc0f900e3fd02fe2f98fd02fe6f55fd02fe00fd20ffa40fd220faa,0xfd233fd23bfd24300fd2590f7d0fd27400fd28000fd28efbdf5f0f29fc1fd2abfd2acb16b19b19b16b19f32fd2adf32ab1af32e1b16c87b17c86b1b0fd2aefd2,0xaffd2b0fd2b1b1fd262bbfd2b2bbb0b1f42fd02e3fbef2ab1f32f1bf32e0b1fd032b1c8b1fd032b1bbb1e2fd032b13c8f32e2f70f32e6f74f32e0c8fd210c8bb,0xc8e2f7ac83bbbbb1b1bbfd275bbfbabb33fbeb1f42fc1fd2abfd2ac]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:28=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y0,y5,y2,y1,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=28) (nx:=stop_x_9) (dH stop_P 54 14 [0xfd000fd000d5fd000e0df9f019b09f029da9f009f099f1799fd000e2f0afd000e6f03fd000e0b0f04f18b0f19f1af0ef21f1bf0ff46f22b0f33b0f34b0f61b0f,0x2bf10f1cf1df23]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 18442345335709851409
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 13) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130720__k13

theorem PEqualNP.Outside.V_meta_130720__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442345335709851409 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442345335709851409 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130720__k13.upper, PEqualNP.Outside.V_meta_130720__k13.lower⟩
