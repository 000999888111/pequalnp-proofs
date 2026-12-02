import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130496__k13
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

def y0:=0xff00ff00ff00ff00
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xcccccccccccccccc
def y3:=0xffffffff00000000
def y4:=0xf0f0f0f0f0f0f0f0
def y5:=0xffff0000ffff0000
def y6:=0xcccc0000cccc0000
def y7:=0xcccccccc00000000
def y8:=0xf0f0f0f00000000
def y9:=0xaa00aa00aa00aa00
def ya:=0x2222aaaa2222aaaa
def yb:=0xff00ff0000000000
def yc:=0xf0f0f0f000000000
def yd:=0x55ff55ff00000000
def ye:=0x33003300ff00ff00
def yf:=0xffffffffcccc0000
def yg:=0xaa22aa22aa22aa22
def yh:=0xaaaaaaaa00000000
def yi:=0xf000f000f000f00
def yj:=0x3300ff003300ff00
def yk:=0xcc00cc0000000000
def yl:=0xff00ff00000000
def ym:=0xcc00cc00cc00cc00
def yn:=0x3333ffff00000000
def yo:=0xcc00cc00cc00cc
def yp:=0x44cc44cc44cc44cc
def yq:=0xf0fff0ff00000000
def yr:=0xcccc0000cccc
def yt:=0xaaa0aaa0aaa0aaa0
def yu:=0xaa00aa00aa00aa
def yv:=0xf0fcf0fcf0fcf0fc
def yw:=0xcc00cccccccccc
def yx:=0xcccccccccccc0000
def yy:=0xf0fcf0fc00000000
def yz:=0xf000f0000000000
def yA:=0xc0c0c0c00000000
def yB:=0xff33ff3300000000
def yC:=0xf3f0f3f0fff0fff0
def yD:=0xc0c0c0c0c0c0c0c
def yE:=0xfff0fff000000000
def yF:=0xfcfcfcfc00000000
def yG:=0xccffccff00000000
def yH:=0xc0ccc0ccc0ccc0cc
def yI:=0xfff0fff0fff0fff0
def yJ:=0x22222222aaaaaaaa
def yK:=0x2222222222222222
def yL:=0xffccffccff00ff00
def yM:=0xcc00cc00000000
def yN:=0xffff000000000000
def yO:=0xffff0000
def yP:=0xeecceeccaa00aa00
def yQ:=0xc0ccc0cccccccccc
def yR:=0xfcfcfcfcf0f0f0f0
def yS:=0xf0f0f0f0fffff0f0
def yT:=0xaa000000ffff0000
def yU:=0xddff55ffcccc0000
def yV:=0xff00ff00
def yW:=0xf030f0300000000
def yX:=0xff000000ff000000
def yY:=0x8888888888888888
def yZ:=0xeeccaa00eeccaa00
def y10:=0x44cc44cc00000000
def y11:=0xf0f0f0f0fff0fff0
def y12:=0xfcfcf0f0fcfcf0f0
def y13:=0xcccc44cccccc0000
def y14:=0xffffffffaa00aa00
def y15:=0xcccccccc00cc00cc
def y16:=0xa0a0a0a0aaaaaaaa
def y17:=0xaa00aa0000000000
def y18:=0xf0fcf0fcfcfcfcfc
def y19:=0x8888888800000000
def y1a:=0xddff55ff00000000
def y1b:=0xcccccccc
def y1c:=0xccccc0cccccc0000
def y1d:=0xf3f0f3f0ff00ff00
def y1e:=0x2200aa002200aa00
def y1f:=0xaa22aa22aaaaaaaa
def y1g:=0xdddd555500000000
def y1h:=0xf0fcf0fcf0f0f0f0
def y1i:=0x3f333f3300000000
def y1j:=0xaaaaaaaaaa00aa00
def y1k:=0xccff00ffcccc0000
def y1l:=0xf0f0f0f0fcfcfcfc
def y1m:=0xdd005500dd005500
def y1n:=0xccff00ff00000000
def y1o:=0xfcfcfcfcfcfcfcfc
def y1p:=0xaaaa0000aaaa0000
def y1q:=0xcccccccc0000cccc
def y1r:=0xfcfcf0f000000000
def y1s:=0x55dd55dd00000000
def y1t:=0xaaa0aaa0aaaaaaaa
def y1u:=0xffffff00000000
def y1v:=0xdddddddd00000000
def y1w:=0x77ff77ff00000000
def y1x:=0x8800880088008800
def y1y:=0x3300330033003300
def y1z:=0xeeeeaaaaeeeeaaaa
def y1A:=0x88008800cccccccc
def y1B:=0xffffffffff00ff00
def y1C:=0xaa00aa00aaaaaaaa
def y1D:=0xf0f00000f0f0000
def y1E:=0xc000c0000000000
def y1F:=0xccee00aaccee00aa
def y1G:=0xf300f300ff00ff00
def y1H:=0xaa00aaaaaaaaaa
def y1I:=0xff55ff5500000000
def y1J:=0xaaaaaaaa
def y1K:=0xccccccccc0c0c0c0
def y1L:=0x55ff000055ff0000
def y1M:=0xc0c0c0c0cccccccc
def y1N:=0xfff0fff0f0f0f0f0
def y1O:=0x3333333300000000
def y1P:=0xc0ccc0cc00000000
def y1Q:=0x33cc33ccff00ff00
def y1R:=0xfcfff0ffcccc0000
def y1S:=0xcc00cc00cccccccc
def y1T:=0xffccff00ffccff00
def y1U:=0xcccc000000000000
def y1V:=0x33330000ffff0000
def y1W:=0x5050505050505050
def y1X:=0xffff55ffffff0000
def y1Y:=0xf000f00000000
def y1Z:=0xffccff00cccc0000
def y20:=0x2222aaaa00000000
def y21:=0xfcfff0ff00000000
def y22:=0xff22ffaaff22ffaa
def y23:=0x2200aa002200aa
def y24:=0x88aa00aa88aa00aa
def y25:=0xff000000ffff0000
def y26:=0xf0f0f0f0fafafafa
def y27:=0xff000000ff0000
def y28:=0x3333000033330000
def y29:=0xf2f0faf0f2f0faf0
def y2a:=0x3000300ff00ff00
def y2b:=0x3300ff0000000000
def y2c:=0x555f555f00000000
def y2d:=0xffccffccffccffcc
def y2e:=0xc0f0c0f00000000
def y2f:=0xcccccc00cccccc
def y2g:=0xafaaafaaafaaafaa
def y2h:=0xf0ff0000f0ff0000
def y2i:=0xf0f0f0f0c0c0000
def y2j:=0x44cc44cccccccccc
def y2k:=0xeeeeaaaacccc0000
def y2l:=0xaa22aa2200000000
def y2m:=0xaa22aa2222222222
def y2n:=0xc0f0c0f000f000f0
def y2o:=0xff00ff000000ff00
def y2p:=0xc000c000c000c00
def y2q:=0x22eeaaee22eeaaee
def y2r:=0xf0f0f0f0a000a00
def y2s:=0xcfcccfcc0f000f00
def y2t:=0x33ff33ff00000000
def y2u:=0xf000f000ff00ff00
def y2v:=0xa0a0a0a00000000
def y2w:=0xff00ff0033003300
def y2x:=0xf0f00000ffff0000
def y2y:=0xf3f0f3f0f3f0f3f0
def y2z:=0xcfcf0f0fcccc0000
def y2A:=0xccc0ccc000000000
def y2B:=0xf0f0f0f0f000f00
def y2C:=0xf000f000f000f000
def y2D:=0xfafa0000fafa0000
def y2E:=0x5500550055005500
def y2F:=0xffcc3300ffccff00
def y2G:=0x33ff33ffff00ff00
def y2H:=0xbb330000ffff0000
def y2I:=0x88000000cccc0000
def y2J:=0xaa220000ffff0000
def y2K:=0xeeecaaa0eeecaaa0
def y2L:=0x444c444c444c444c
def y2M:=0xaaaaaa00aaaaaa
def y2N:=0x33303330fff0fff0
def y2O:=0xf0fff0fff0f0f0f0
def y2P:=0xf0f0ffff00000000
def y2Q:=0xfffffffff0f0f0f0
def y2R:=0xfafafafafafafafa
def y2S:=0xd0f050f00000000
def y2T:=0xf030000ffff0000
def y2U:=0xbb33bb3300000000
def y2V:=0x44cccccc0000cccc
def y2W:=0x113355ff00000000
def y2X:=0xcccccccc88008800
def y2Y:=0x3f003f0033003300
def y2Z:=0xdd00550000000000
def y30:=0x2200aa00ff00ff00
def y31:=0xa2a0aaa0a2a0aaa0
def y32:=0x44cc44cc44444444
def y33:=0xcc44cc44cc44cc44
def y34:=0x22aa22aa22aa22aa
def y35:=0xfcf0fcf000000000
def y36:=0x3000f0003000f00
def y37:=0xf3f0fff0f3f0fff0
def y38:=0x3030f0f00000000
def y39:=0x2222aaaaaaaaaaaa
def y3a:=0xccc0ccc0ccc0ccc0
def y3b:=0xff0000ffff0000
def y3c:=0xff00ffff00000000
def y3d:=0xaa00aaaaaa00aaaa
def y3e:=0xfff0f0f0fff0f0f0
def y3f:=0xffaa0000ffaa0000
def y3g:=0xffaaffaaffaaffaa
def y3h:=0x5555000055550000
def y3i:=0xee00ee002200aa00
def y3j:=0xf0f0f0f0cccc0000
def y3k:=0x88000000ffff0000
def y3l:=0x55ff55ffaa00aa00
def y3m:=0xcccccccc44cc44cc
def y3n:=0xf0f0f0f0faf0faf0
def y3o:=0x55ffddff0000cccc
def y3p:=0xf0f0f0f0a020a02
def y3q:=0x2222aa222222aa22
def y3r:=0xfdfdf5f500000000
def y3s:=0xf020f0a0f020f0a
def y3t:=0xff22ffaa00000000
def y3u:=0xeeeeeeee2222aaaa
def y3v:=0x2220aaa02220aaa0
def y3w:=0xddd05550ddd05550
def y3x:=0xff22ffaa2222aaaa
def y3y:=0xffccffcc3300ff00
def y3z:=0x330033003300ff00
def y3A:=0x2a222a22aaaaaaaa
def y3B:=0x444c444c44444444
def y3C:=0xcc00ff000000ff00
def y3D:=0xccc00cc0ccc00cc
def y3E:=0xccc0ccc0cccccccc
def y3F:=0xcc44cc4400000000
def y3G:=0xcceeccee00aa00aa
def y3H:=0x22aa22aaaaaaaaaa
def y3I:=0xa020a020a020a02
def y3J:=0x55dd000055dd0000
def y3K:=0xf0f000000000000
def y3L:=0xccff000000000000
def y3M:=0x33000000ffff0000
def y3N:=0xf2f2fafaf2f2fafa
def y3O:=0x2020a0a02020a0a
def y3P:=0xaa88aa00aa88aa00
def y3Q:=0x3330fff03330fff0
def y3R:=0xfc00fc00f000f000
def y3S:=0xfcf0fcf0f0f0f0f0
def y3T:=0x88aa88aa00aa00aa
def y3U:=0xcc00cc00c000c000
def y3V:=0x330033003f003f00
def y3W:=0xa0aaa0aaaaaaaaaa
def y3X:=0xccc0ccc00cc00cc
def y3Y:=0xfcfcfcfcf0fcf0fc
def y3Z:=0xc0c0c0c000c000c
def y40:=0x3300ff00ff00ff00
def y41:=0xccffcccc00ff0000
def y42:=0xcc00cccc00000000
def y43:=0xf000000ffff0000
def y44:=0xcccccc0000cccc
def y45:=0xccc0ccc0c0c0c0c0
def y46:=0xdd00dd00dd00dd00
def y47:=0xfc00fc00fc00fc00
def y48:=0xcc00cccccc00cccc
def y49:=0xeeeeeeeeeeeeeeee
def y4a:=0xa0a0a0a0a0a0a0a0
def y4b:=0xccc0ccc0ccc0ccc
def y4c:=0xaafaaafaaafaaafa
def y4d:=0xff0f0000ff0f0000
def y4e:=0xf000f000f000f0
def y4f:=0xcc00ff00cc00ff00
def y4g:=0x2222aa222222aaaa
def y4h:=0xfafcfafcaa00aa00
def y4i:=0x22222a222222aaaa
def y4j:=0x33003f003300ff00
def y4k:=0xccccc0cc00000000
def y4l:=0xf0fdf0f500000000
def y4m:=0xf020f0aff22ffaa
def y4n:=0x22eeaaee2222aaaa
def y4o:=0xc0f000f0c0c0000
def y4p:=0xcccc44cc00000000
def y4q:=0x55ff55ff44cc0000
def y4r:=0xf2f0f2f0faf0faf0
def y4s:=0xccee00aa00000000
def y4t:=0xc0e0c0e000a000a
def y4u:=0xf5fdf5fd00000000
def y4v:=0xffddff5500000000
def y4w:=0xff00ffcccc0000
def y4x:=0xcccc444400000000
def y4y:=0xfffcfff0cccc0000
def y4z:=0x557755ff00000000
def y4A:=0xf3f0fff000000000
def y4B:=0x3330fff000000000
def y4C:=0x3300ffcc3300ff00
def y4D:=0xeeccaa00eeeeaaaa
def y4E:=0xfff00000ffff0000
def y4F:=0xdd00dd0000000000
def y4G:=0xaa00aa00ffffaa00
def y4H:=0x8800cccc8800cccc
def y4I:=0xaa00aa00
def y4J:=0xa0a8a0a8a0a8a0a8
def y4K:=0xff00ff00cc000000
def y4L:=0x8800880000000000
def y4M:=0x22002200aa00aa00
def y4N:=0xaa00aa00eecceecc
def y4O:=0xf3f3f0f0fffff0f0
def y4P:=0xf3fff3ff00000000
def y4Q:=0xffffffffaaa0aaa0
def y4R:=0xffffffffaa22aa22
def y4S:=0x4c4c4c4c44444444
def y4T:=0xcccc4444cccc4444
def y4U:=0x77007700ff00ff00
def y4V:=0xdd00dd0055005500
def y4W:=0x30003000f000f00
def y4X:=0xaa88aa88aa00aa00
def y4Y:=0xcfcc0f00cfcc0f00
def y4Z:=0xffccffccffc0ffc0
def y50:=0xcc00cc00c000c0
def y51:=0x8888888800880088
def y52:=0x22222222aa22aa22
def y53:=0xc0ccc0ccc0c0c0c0
def y54:=0xc000c00cccccccc
def y55:=0xffccccccff000000
def y56:=0xcccccc00000000
def y57:=0x44cc444444cc4444
def y58:=0xaaa0aaa000000000
def y59:=0xfffff0ffffff0000
def y5a:=0xdddd0000dddd0000
def y5b:=0xaaaaaaaa0000aaaa
def y5c:=0xaaaaaaaa00aa00aa
def y5d:=0xcccccccc44444444
def y5e:=0xfcfc0000fcfc0000
def y5f:=0xfc00fc0000000000
def y5g:=0xccff0000ccff0000
def y5h:=0xff0fff0fff00ff00
def y5i:=0xf0fff0f0f0fff0f0
def y5j:=0xcc00cc00ff00ff00
def y5k:=0xcccc0000ffff0000
def y5l:=0xf000f00
def y5m:=0xffffffff0f000f00
def y5n:=0x303030300000000
def y5o:=0xaf00af00af00af00
def y5p:=0xc0c0c0c0c0c0c0c0
def y5q:=0xaeaeaeaeaeaeaeae
def y5r:=0xcc88cc88cc88cc88
def y5s:=0x8c888c888c888c88
def y5t:=0xa0aaa0aaa0aaa0aa
def y5u:=0x8c8c8c8c8c8c8c8c
def y5v:=0xd0f050f0c0c0000
def y5w:=0xeecceecceeccaa00
def y5x:=0xee00ee002200aa
def y5y:=0xfcfcf0fc00000000
def y5z:=0xffff77ffffff0000
def y5A:=0x2f222f2222222222
def y5B:=0xf0f0f0f0f4fcf4fc
def y5C:=0x5f575f5700000000
def y5D:=0xfffff0fcffff0000
def y5E:=0xf0fcf0fc0000f0fc
def y5F:=0xa0eca0ecaaeeaaee
def y5G:=0xeecceecc2200aa00
def y5H:=0xffddff55cccc0000
def y5I:=0xaa22ffff00000000
def y5J:=0xeeeeeeeeaa22aa22
def y5K:=0xff33ff33cc000000
def y5L:=0x2222aaaacccc0000
def y5M:=0x33003300ffccff00
def y5N:=0xfff0fff0ccc00000
def y5O:=0xcc00cc00cc000000
def y5P:=0xfff0fff0
def y5Q:=0xeeeceeecaaa0aaa0
def y5R:=0x444c444c00000000
def y5S:=0xcccf000fcccc0000
def y5T:=0xcccccccc88808880
def y5U:=0xcfcfcfcfc0ccc0cc
def y5V:=0xaa22aa22aa2aaa2a
def y5W:=0x3300ffccff00ff00
def y5X:=0x33ff00ccffff0000
def y5Y:=0x77ff000077ff0000
def y5Z:=0x8880888088888888
def y60:=0x8800888888008888
def y61:=0x8800880088888888
def y62:=0xf2f0f2f0fff0fff0
def y63:=0x22222222ffff2222
def y64:=0x44cc000044cc0000
def y65:=0x44cc44cc
def y66:=0xaa00ffff00000000
def y67:=0x55ff0000ffff0000
def y68:=0xeeccaa00cccc0000
def y69:=0xffff000055ff0000
def y6a:=0x55ff000000000000
def y6b:=0xf0fc0000f0fc0000
def y6c:=0xf0fcf0fc
def y6d:=0xcc00ccffff00cc
def y6e:=0xeeccaa0000000000
def y6f:=0xcc00cccccc00cc
def y6g:=0xdd55dd5500000000
def y6h:=0x22aaaaaa22aaaaaa
def y6i:=0x88008800aaaaaaaa
def y6j:=0xcccc00cccccc00cc
def y6k:=0xf00ff000000ff00
def y6l:=0xffff55ddffff0000
def y6m:=0xaa22aa22ffffaa22
def y6n:=0xfaf2faf2faf2faf2
def y6o:=0x50d050d00000000
def y6p:=0xaa220000aa220000
def y6q:=0xaf2faf2faa22aa22
def y6r:=0xccccccccc0ccc0cc
def y6s:=0xa0a8a0a8aaaaaaaa
def y6t:=0xfcf0fcf00cc00cc
def y6u:=0xf0fcf0fc00cc00cc
def y6v:=0xf3f0f0f0fffff0f0
def y6w:=0x2f22afaa2f22afaa
def y6x:=0x222222222222aaaa
def y6y:=0xf0c0f000f0c0f00
def y6z:=0xaaaaaaaa88880000
def y6A:=0xf0c0f0c0f000f00
def y6B:=0x33333333ff00ff00
def y6C:=0xffffffffc0ccc0cc
def y6D:=0x5f005f0055005500
def y6E:=0xff330000ffff0000
def y6F:=0x8880888088808880
def y6G:=0xaaa00000ffff0000
def y6H:=0xc0ccc0ccccccc0cc
def y6I:=0xa222aa22a222aa22
def y6J:=0xccccc0000cccc
def y6K:=0xfff0f0f000000000
def y6L:=0xf0fff0f000000000
def y6M:=0xc0cfc0cfcccccccc
def y6N:=0xcc444444cc444444
def y6O:=0xaa222222aa222222
def y6P:=0xcc44cc4444444444
def y6Q:=0xfcfcfcfc
def y6R:=0x8888888888008800
def y6S:=0x8888888800008888
def y6T:=0x22002200ff00ff00
def y6U:=0xaa000000aa000000
def y6V:=0xaaaaaaaa22222222
def y6W:=0x55005500ff00ff00
def y6X:=0xff00ff0055005500
def y6Y:=0xfcfc000000000000
def y6Z:=0x3030000ffff0000
def y70:=0xc0c0c0c0c000c00
def y71:=0xc0c0c0c00000c0c
def y72:=0xfcf0fcf0fcf0fcf0
def y73:=0xcc000000cc000000
def y74:=0xcc00cc000000cc00
def y75:=0xffcc0000ffcc0000
def y76:=0xffccffcc00000000
def y77:=0xfc00f000fc00f000
def y78:=0xff00ff00f000f000
def y79:=0xcccccccccc00cc00
def y7a:=0xf000f0003000300
def y7b:=0xf000f0000000f00
def y7c:=0xf0f0f00000000
def y7d:=0xf000f0f00000000
def y7e:=0xa2a2a2a2aaaaaaaa
def y7f:=0xcfcfcfcfcccccccc
def y7g:=0x55ff555500000000
def y7h:=0xffccffcccccccccc
def y7i:=0x3300330000000000
def y7j:=0xf2f2f2f2f2f2f2f2
def y7k:=0x8a8a8a8a8a8a8a8a
def y7l:=0xa0a0a0a0a0a0a0a
def y7m:=0xa0f0a0f0a0f0a0f0
def y7n:=0xcf00cf00cf00cf00
def y7o:=0xfaff0000faff0000
def y7p:=0x5050000050500000
def y7q:=0x8ccc8ccc8ccc8ccc
def y7r:=0x50ff000050ff0000
def y7s:=0xc080c080c080c08
def y7t:=0xf3a2f3a2f3a2f3a2
def y7u:=0xfcf8fcf8fcf8fcf8
def y7v:=0xc4c0c4c0c4c0c4c
def y7w:=0xfbfb0000fbfb0000
def y7x:=0xaeaaaeaaaeaaaeaa
def y7y:=0xf3ff0000f3ff0000
def y7z:=0x5504550455045504
def y7A:=0xff0c0000ff0c0000
def y7B:=0xfaaa0000faaa0000
def y7C:=0xff00ff00ff00ff0
def y7D:=0xa0aa0000a0aa0000
def y7E:=0x5055000050550000
def y7F:=0xfa00fa00fa00fa00
def y7G:=0x500050005000500
def y7H:=0x5000500050005000
def y7I:=0xf0a0f0a0f0a0f0a0
def y7J:=0xf0a0f0a0f0a0f0a
def y7K:=0x404040404040404
def y7L:=0xff0cff0cff0cff0c
def y7M:=0xc000c000c000c
def y7N:=0xf300f300f300f300
def y7O:=0xfaaafaaafaaafaaa
def y7P:=0xcc0ccc0ccc0ccc0c
def y7Q:=0x4444cccc4444cccc
def y7R:=0x5050f0f05050f0f0
def y7S:=0xaaaafafaaaaafafa
def y7T:=0xaaaa0a0aaaaa0a0a
def y7U:=0xffffaaaaffffaaaa
def y7V:=0xaaaa0000aaaa
def y7W:=0xf0f00000f0f00000
def y7X:=0xf0f00000f0f0
def y7Y:=0xf3fcfffc3300ff00
def y7Z:=0x22aaaaaa2222aaaa
def y80:=0xd0f050f0cccc0000
def y81:=0xeeeeeaeeeeeeaaaa
def y82:=0xe0e0e0e2222aaaa
def y83:=0xf3f0f3f03300ff00
def y84:=0xa2aaaaaa2222aaaa
def y85:=0xaa222222ffff2222
def y86:=0xaa00000055ff0000
def y87:=0xf0fcf0fca000a000
def y88:=0xeecc44ccffff0000
def y89:=0x44cc44cc44cc0000
def y8a:=0x2200eecc2200aa00
def y8b:=0xeecc2200eeccaa00
def y8c:=0xdddd55ddcccc0000
def y8d:=0x55dddddd0000cccc
def y8e:=0xe0e0e0e0a020a02
def y8f:=0xfaf20000ffff0000
def y8g:=0x4ccc4ccc44cc44cc
def y8h:=0x5fdf000055dd0000
def y8i:=0xc0f0c0fffff0000
def y8j:=0x3f0f0f0fffff0000
def y8k:=0x3f0f0c0fffff0000
def y8l:=0xee22aa22eeeeaaaa
def y8m:=0xe0e0e0e02020a0a
def y8n:=0xcfcccfcc03000f00
def y8o:=0x3c3030303c303030
def y8p:=0xf3f0f3f0fffcfff0
def y8q:=0xf3f0f3f0f3f0fff0
def y8r:=0x77777777cccc0000
def y8s:=0x33ff33ffcccc0000
def y8t:=0xff33ff33cccc0000
def y8u:=0x3f333f330c000000
def y8v:=0x33ccff00000000
def y8w:=0x300cfcc03000f00
def y8x:=0xccffccffcccc0000
def y8y:=0xdddf555fcccc0000
def y8z:=0x555fdddf0000cccc
def y8A:=0xf3ccf3ccff00ff00
def y8B:=0xf3fcf3fcfff0fff0
def y8C:=0xc030c03000f000f0
def y8D:=0xcccc444ccccc0000
def y8E:=0x444ccccc0000cccc
def y8F:=0xfcfcf0fcfcfcf0f0
def y8G:=0xc000000cccc0000
def y8H:=0x33cc33cc3fc03fc0
def y8I:=0x2a22aa222222aa22
def y8J:=0x88008800ffff8800
def y8K:=0x8088808888888888
def y8L:=0xf0f8f8f8f0f8f8f8
def y8M:=0x77ff777700000000
def y8N:=0xf0f8f0f8f8f8f8f8
def y8O:=0x2222ffff00000000
def y8P:=0xdddddddd88008800
def y8Q:=0xf020f0202020202
def y8R:=0xddff8800ddff8800
def y8S:=0xddffddff88008800
def y8T:=0xffff44ccffff0000
def y8U:=0x44cc44cc000044cc
def y8V:=0x88000000cccc
def y8W:=0x55ff55ffffff0000
def y8X:=0xaa000000eecc0000
def y8Y:=0xc4ccc4cccccccccc
def y8Z:=0xc8c0c8c0cccccccc
def y90:=0x88008800cccc8800
def y91:=0xf0f8f0f8fcfcfcfc
def y92:=0x3311ff5500000000
def y93:=0xff55ff55cc440000
def y94:=0xc0c8c0c8cccccccc
def y95:=0xcae0cae00aa00aa
def y96:=0xee00aa00cc000000
def y97:=0xf3f0f3f0fbf0fbf0
def y98:=0xf0fcf0fcfafefafe
def y99:=0xc0ccc0ccc8ccc8cc
def y9a:=0xf0fcf0fcf8fcf8fc
def y9b:=0xf0fcf0fc50545054
def y9c:=0xcfc0cfc00fc00fc
def y9d:=0x303ffff00000000
def y9e:=0xfcfcfcfcffff0000
def y9f:=0xfffcfcfcff000000
def y9g:=0xfcfcfc00000000
def y9h:=0xa2aaa2aaaaaaaaaa
def y9i:=0xa8a0a8a0aaaaaaaa
def y9j:=0xf0cffcc0000ffcc
def y9k:=0x55ddffff00000000
def y9l:=0xf5fdf0f0f5fdf0f0
def y9m:=0xf0f0f0f0faf2faf2
def y9n:=0xffff000055dd0000
def y9o:=0xf5fdf5fdf0f0f0f0
def y9p:=0xeeeeaa22eeeeaa22
def y9q:=0xaa22aa22eeeeeeee
def y9r:=0x55dd55dd50d050d0
def y9s:=0xa020a0200000000
def y9t:=0xa020a020aa22aa22
def y9u:=0xf0fcf0fc30303030
def y9v:=0xf03ffff00000000
def y9w:=0xa020a02aaaaaaaa
def y9x:=0xf000f00ff00ff00
def y9y:=0xf0fcf0fcfffff0fc
def y9z:=0xf0f8f0f8fafafafa
def y9A:=0x33cc33ccffccffcc
def y9B:=0xf0fc00ccffff00cc
def y9C:=0xf3f0f3f0fffff3f0
def y9D:=0x3300ffff00000000
def y9E:=0xccffccffffff0000
def y9F:=0xf3f00000ffff0000
def y9G:=0xffccff00000000
def y9H:=0xf3f03300ffff3300
def y9I:=0xdddd5555cccc0000
def y9J:=0xfcfcfcfcfcfcf0f0
def y9K:=0x3000f00ff00ff00
def y9L:=0x7755ff5500000000
def y9M:=0x33333333cccc0000
def y9N:=0x8888888888880000
def y9O:=0xc0c0c0c0c0c0000
def y9P:=0xccccc0ccccccc0cc
def y9Q:=0xccee00aaeeeeaaaa
def y9R:=0xfcfff0fffcfcf0f0
def y9S:=0xf0fffcff0000cccc
def y9T:=0xfcccf0000cccc
def y9U:=0xbb88bb88ff00ff00
def y9V:=0xf3c0f3c0ff00ff00
def y9W:=0xf3f3f3f3ff00ff00
def y9X:=0xa2a0a2a0aaa0aaa0
def y9Y:=0xc0c0c0c0ccc0ccc0
def y9Z:=0xeecceeeeaa00aaaa
def ya0:=0x44cc444400000000
def ya1:=0xaaa0aaa0aaa8aaa8
def ya2:=0xaaa0aaa0eeeceeec
def ya3:=0x777f777f00000000
def ya4:=0x555fffff00000000
def ya5:=0x8880cccc8880cccc
def ya6:=0xaaa0ffff00000000
def ya7:=0x88808880cccccccc
def ya8:=0xffff555fffff0000
def ya9:=0xaaa0aaa0ffffaaa0
def yaa:=0xccc0ccc00000ccc0
def yab:=0x3f303f3033303330
def yac:=0xf0f0f0f000c000c
def yad:=0xc0ccc0ccffffc0cc
def yae:=0xf0fff0ff0f000f00
def yaf:=0xfcfcf0fcfcfcf0fc
def yag:=0xf0fcf0fccccccccc
def yah:=0xafa0afa0aaaaaaaa
def yai:=0x80cc80cc88cc88cc
def yaj:=0x8aa08aa00aa00aa
def yak:=0xf303f303ff00ff00
def yal:=0x4c444c4444444444
def yam:=0x2a222a2222222222
def yan:=0xc0cc00cccccc00cc
def yao:=0x55dddddd00000000
def yap:=0x88008888cccccccc
def yaq:=0x33cc33cccccccccc
def yar:=0xccffcc00ffff0000
def yas:=0xa0a8a0a8a8a8a8a8
def yat:=0xaa22aa22aaaaaa22
def yau:=0xf0fcf0fcf0f0f0fc
def yav:=0xf3f0f3f0fff0f3f0
def yaw:=0xaaa0aaa0aaaaaaa0
def yax:=0xccc0ccc0ccccccc0
def yay:=0xaa22aa222222aa22
def yaz:=0xf0fcf0fcfcfcf0fc
def yaA:=0xccc0ccc0c0c0ccc0
def yaB:=0xffffffff88008800
def yaC:=0x77770000ffff0000
def yaD:=0x808080800000000
def yaE:=0x88888800888888
def yaF:=0x88008888888888
def yaG:=0xdddd000000000000
def yaH:=0x22220000ffff0000
def yaI:=0xd0d0d0d00000000
def yaJ:=0xff222222ff222222
def yaK:=0xff22ff2222222222
def yaL:=0x22222222ff22ff22
def yaM:=0x55ffffff00000000
def yaN:=0xaa00aa0022002200
def yaO:=0xa000a0000000000
def yaP:=0x50f050f00000000
def yaQ:=0xaa00aa000000aa00
def yaR:=0x880088cccccccc
def yaS:=0xaa00aacceeccee
def yaT:=0xf050f0500000000
def yaU:=0xaa00aaffff00aa
def yaV:=0xbb00bb0033003300
def yaW:=0xff550000ffff0000
def yaX:=0x88cc88cc00cc00cc
def yaY:=0xaaaaaa00000000
def yaZ:=0xaa00aaaa00000000
def yb0:=0xcc00cc0044004400
def yb1:=0x33003300bb00bb00
def yb2:=0xc0c0c0c04040404
def yb3:=0xfff0fff0fffafffa
def yb4:=0xf000f0005000500
def yb5:=0xcc00cc88cc88cc
def yb6:=0xcc00ccaaeeaaee
def yb7:=0xfcfcfc00fcfcfc
def yb8:=0xfc00fcfcfcfcfc
def yb9:=0xfcfcfcfc00fc00fc
def yba:=0xfcfcfcfc0000fcfc
def ybb:=0xc0c0c000c0c0c
def ybc:=0xc000c0c0c000c0c
def ybd:=0xc000c0c0c0c0c
def ybe:=0xc000c000c0c0c0c
def ybf:=0x33ffffff00000000
def ybg:=0x33ff0000ffff0000
def ybh:=0xf0f0f0f0fcf0fcf0
def ybi:=0xf3fff3fff0f0f0f0
def ybj:=0x30f030f00000000
def ybk:=0xf0c0f0c00000000
def ybl:=0xffccffcc0000ffcc
def ybm:=0xaa22aa22
def ybn:=0xf0300000f030000
def ybo:=0xfffffffff0fcf0fc
def ybp:=0x880088aaaaaaaa
def ybq:=0xf030f03000000000
def ybr:=0xfff3fff3f0f0f0f0
def ybs:=0xff33ff33f030f030
def ybt:=0x3f0f3f0f33003300
def ybu:=0x33003300ffff3300
def ybv:=0xffccff0000000000
def ybw:=0xffccff0000cccc
def ybx:=0xcc00ff0000000000
def yby:=0xc0c0f0f00000000
def ybz:=0xff33ff0033330000
def ybA:=0xdddd000055550000
def ybB:=0xccff000000ff0000
def ybC:=0xfcfcf0f0f0f0f0f0
def ybD:=0x8888aaaa0000aaaa
def ybE:=0xfff0fff0fffcfffc
def ybF:=0xaa00aa88aa88aa
def ybG:=0xfff0fff0f3f0f3f0
def ybH:=0xfff0fff033303330
def ybI:=0xf000f00cfcccfcc
def ybJ:=0xff333333ff000000
def ybK:=0xaaa00000aaa00000
def ybL:=0x555f0000555f0000
def ybM:=0xaaa0aaa0
def ybN:=0xc000ccccccccc
def ybO:=0xfff0fff00000fff0
def ybP:=0xf00ffff00000000
def ybQ:=0xf000f00ffff0f00
def ybR:=0x3f0033003f003300
def ybS:=0xcc00cc0ccc0ccc
def ybT:=0xcf00cf00cc00cc00
def ybU:=0xcfcf0000cccc0000
def ybV:=0xfc00fc00ff00ff00
def ybW:=0xfcfc0000ffff0000
def ybX:=0xcfcccfcccccccccc
def ybY:=0xcc0ccc0ccc00cc00
def ybZ:=0xc0ccccc0000cccc
def yc0:=0xff55555500000000
def yc1:=0xf0fcfcfcf0fcfcfc
def yc2:=0xff33333300000000
def yc3:=0xccc0c0c0ccc0c0c0
def yc4:=0xc0ccc0c0c0ccc0c0
def yc5:=0xffcc0000cccc0000
def yc6:=0xf030f03030303030
def yc7:=0xf3f0f3f0f0f0f0f0
def yc8:=0xccff0000ffff0000
def yc9:=0xaa00aaaa0000aaaa
def yca:=0xcc00cccc0000cccc
def ycb:=0xfcfcfcfcfffcfffc
def ycc:=0x55ff000055550000
def ycd:=0x22222222aaaa2222
def yce:=0xfcfcfcfcf0f0fcfc
def ycf:=0xcc00cc000000cc
def ycg:=0x33003300ff003300
def ych:=0xfcfcfcfcfffffcfc
def yci:=0xfff0fff0fffffff0
def ycj:=0xaa00aaaaaa00aa
def yck:=0xfff0fff0f0f0fff0
def ycl:=0x44444444cccccccc
def ycm:=0xaa00aa00000000
def ycn:=0xcc00cc00
def yco:=0xffffffff33003300
def ycp:=0xccccffff00000000
def ycq:=0xf0f0f0f0c0c0c0c
def ycr:=0xff00ff00cc00cc00
def ycs:=0xffff0000cccc0000
def yct:=0xf0000000f000000
def ycu:=0xc0c0ccccc0c0cccc
def ycv:=0xf000ff00f000ff00
def ycw:=0xff00000000000000
def ycx:=0xffffffffcccccccc
def s0_T:=0x7e7e7e7e7e7e7e7e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[],[0],[1],[0,1],[1,0],[1,0,1]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4,8,16,32,64]
def s0_QM:List Nat:=[1,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,7,11,1,8,6,2,17,9,10,5,14]]
def s0_d_2:List (List Nat):=[[yY,y49,y4],[y1,y2,y7j],[y7k,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:3=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[yY,y1,y2,y4],[y1,y2,y49,y4],[y7l,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=3) (nx:=s0_x_2) (dH s0_P 4 4 [0x12]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3:=t16 s0_d_3
theorem s0_n_3:3=s0_d_3.length:=rfl
def s0_d_4:List (List Nat):=[[y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4:LN true s0_T 4 s0_d_4:=lSF (nl:=3) (nx:=s0_x_3) (dH s0_P 12 13 [0x342516789ab0]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 5:=lSr s0_B s0_l_4 (by decide +kernel)

def s1_T:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[]
def s1_d_2:List (List Nat):=[[y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 3:=lSr s1_B s1_l_2 (by decide +kernel)

def s2_T:=0x6e6e6e6e6e6e6e6e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zC (mS (w:=4) s2_B s1_B s1_L (by decide +kernel)) zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,32,64]
def s2_QM:List Nat:=[1,16,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0]]
def s2_d_3:List (List Nat):=[[y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=0) (nx:=[]) (dH s2_P 2 3 [0xe1]) s2_cfg (LN0 true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x6eea6eea6eea6eea
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[(0xcccccccccccccccc,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f000,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zC (mS (w:=2) s3_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) s3_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s3_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=12) s3_B s1_B s1_L (by decide +kernel)) zN)))
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(3,0,2),(3,3,1)])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,8,32,64,128,512,1024,2048,8192,16384]
def s3_QM:List Nat:=[1,4,16,256,4096,32768]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 7 7 63 10 6 64 0x41041041041041 0xfffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[3,7,4,5,8,0,6,12,1,9,2,10]]
def s3_d_4:List (List Nat):=[[y1W,y4a,y1,y2,y0],[y1W,y1,y5o,y2,y4],[y7m,y1,y2,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4:LN true s3_T 4 s3_d_4:=lSF (nl:=0) (nx:=[]) (dH s3_P 4 6 [0xe06e1]) s3_cfg (LN0 true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4:=t16 s3_d_4
theorem s3_n_4:3=s3_d_4.length:=rfl
def s3_d_5:List (List Nat):=[[y4a,y1,y2,y4,y0],[y1W,y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5:LN true s3_T 5 s3_d_5:=lSF (nl:=3) (nx:=s3_x_4) (dH s3_P 27 35 [0x2e110e512e10e13e110e340710e03e100]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5:=t16 s3_d_5
theorem s3_n_5:2=s3_d_5.length:=rfl
def s3_d_6:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6:LN true s3_T 6 s3_d_6:=lSF (nl:=2) (nx:=s3_x_5) (dH s3_P 14 18 [0x5e118849aab05e90e1]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 7:=lSr s3_B s3_l_6 (by decide +kernel)

def s4_T:=0xbefcfeccbefcfecc
def s4_R:List Nat:=[0,1,2,3,4]
def s4_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[(0x5555555555555555,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zC (mS (w:=0) s4_B s3_B s3_L (by decide +kernel)) zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,28,29,31],[0,1,4,5,8,16,17,24,30])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[4,8,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000]
def s4_QM:List Nat:=[1,2,16,32,256,65536,131072,0x1000000,0x40000000]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 1 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0]]
def s4_d_7:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7:LN true s4_T 7 s4_d_7:=lSF (nl:=0) (nx:=[]) (dH s4_P 2 5 [0xefa1]) s4_cfg (LN0 true s4_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 8:=lSr s4_B s4_l_7 (by decide +kernel)

def s5_T:=0x2acceac02acceac0
def s5_R:List Nat:=[0,1,2,3,4]
def s5_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,7,[3,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=1) s5_B s3_B s3_L (by decide +kernel)) zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[6,7,9,11,13,14,15,18,19,22,23,25,27,29],[0,1,2,3,4,5,8,10,12,16,17,20,21,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[64,128,512,2048,8192,16384,32768,262144,524288,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def s5_QM:List Nat:=[1,2,4,8,16,32,256,1024,4096,65536,131072,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 1 1 262143 14 18 262144 (oL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0]]
def s5_d_7:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7:LN true s5_T 7 s5_d_7:=lSF (nl:=0) (nx:=[]) (dH s5_P 2 5 [0xefc1]) s5_cfg (LN0 true s5_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 8:=lSr s5_B s5_l_7 (by decide +kernel)

def s6_T:=0xbebebebebebebebe
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zC (mS (w:=0) s6_B s1_B s1_L (by decide +kernel)) zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,16,32,128]
def s6_QM:List Nat:=[1,64]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 1 1 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0]]
def s6_d_3:List (List Nat):=[[y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=0) (nx:=[]) (dH s6_P 2 3 [0xe1]) s6_cfg (LN0 true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0xbefcbefcbefcbefc
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s7_B s6_B s6_L (by decide +kernel)) zN)
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[],[1]],[2,3,4,5,6,7,9,10,11,12,13,15],[0,1,8,14])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s7_QM:List Nat:=[1,2,256,16384]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 2 2 15 12 4 16 0x111111111111 0xffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[1,2,3,0,7,4]]
def s7_d_3:List (List Nat):=[[y1,y5p,y1o,y0],[y5q,y2,y4,y0],[y1,y2,y7n,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3:=t16 s7_d_3
theorem s7_n_3:3=s7_d_3.length:=rfl
def s7_d_4:List (List Nat):=[[y1,y5p,y2,y4,y0],[y1,y2,y4,y1o,y0],[yD,y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4:LN true s7_T 4 s7_d_4:=lSF (nl:=3) (nx:=s7_x_3) (dH s7_P 6 6 [0x112304]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4:=t16 s7_d_4
theorem s7_n_4:3=s7_d_4.length:=rfl
def s7_d_5:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5:LN true s7_T 5 s7_d_5:=lSF (nl:=3) (nx:=s7_x_4) (dH s7_P 9 11 [0x3ea012540e5]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 6:=lSr s7_B s7_l_5 (by decide +kernel)

def s8_T:=0x2c2c2c2c2c2c2c2c
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mS (w:=1) s8_B s1_B s1_L (by decide +kernel)) zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[4,8,32]
def s8_QM:List Nat:=[1,2,16,64,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0]]
def s8_d_3:List (List Nat):=[[y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=0) (nx:=[]) (dH s8_P 2 3 [0xe1]) s8_cfg (LN0 true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0xacacacacacacacac
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[4,8,32,128]
def s9_QM:List Nat:=[1,2,16,64]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[]
def s9_d_2:List (List Nat):=[[y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 3:=lSr s9_B s9_l_2 (by decide +kernel)

def s10_T:=0xacf8acf8acf8acf8
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zC (mS (w:=0) s10_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) s10_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=8) s10_B s9_B s9_L (by decide +kernel)) zN))
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(2,0,1)])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[8,16,32,64,128,1024,2048,8192,32768]
def s10_QM:List Nat:=[1,2,4,256,512,4096,16384]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[1,4,5,3,0,2,6]]
def s10_d_3:List (List Nat):=[[y4b,y1,y4,y0],[y2g,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3:=t16 s10_d_3
theorem s10_n_3:2=s10_d_3.length:=rfl
def s10_d_4:List (List Nat):=[[yD,y1,y4,y0],[y1,y2,y2C,y4,y0],[yi,y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4:LN true s10_T 4 s10_d_4:=lSF (nl:=2) (nx:=s10_x_3) (dH s10_P 8 8 [0x330124]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4:=t16 s10_d_4
theorem s10_n_4:3=s10_d_4.length:=rfl
def s10_d_5:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5:LN true s10_T 5 s10_d_5:=lSF (nl:=3) (nx:=s10_x_4) (dH s10_P 11 14 [0x4eb0e110e22556]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 6:=lSr s10_B s10_l_5 (by decide +kernel)

def s11_T:=0x2cec2cec2cec2cec
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mS (w:=1) s11_B s2_B s2_L (by decide +kernel)) zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[4,8,32,64,128,1024,2048,8192]
def s11_QM:List Nat:=[1,2,16,256,512,4096,16384,32768]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0]]
def s11_d_4:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4:LN true s11_T 4 s11_d_4:=lSF (nl:=0) (nx:=[]) (dH s11_P 2 3 [0xe5]) s11_cfg (LN0 true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 5:=lSr s11_B s11_l_4 (by decide +kernel)

def s12_T:=0x2e2e2e2e2e2e2e2e
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[]
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zN
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,4,8,32]
def s12_QM:List Nat:=[1,16,64,128]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[]
def s12_d_2:List (List Nat):=[[y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2:LN true s12_T 2 s12_d_2:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 3:=lSr s12_B s12_l_2 (by decide +kernel)

def s13_T:=0xacfcacfcacfcacfc
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(0x5555555555555555,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=0) s13_B s12_B s12_L (by decide +kernel)) zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[4,8,16,32,64,128,1024,2048,8192,32768]
def s13_QM:List Nat:=[1,2,256,512,4096,16384]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0]]
def s13_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 1 1 [0x0]) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 4:=lSr s13_B s13_l_3 (by decide +kernel)

def s14_T:=0xacf8fcf0acf8fcf0
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,18,19),(1,8,10),(2,0,4),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(0xcccccccccccccccc,6,[0,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0x4444444444444444,4,[2,3,4],false),(0x5500550055005500,3,[1,2,4],false),(0xff000000ff000000,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=2) s14_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=16) s14_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s14_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=8) s14_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=2) s14_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s14_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=24) s14_B s9_B s9_L (by decide +kernel)) zN))))))
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(3,[]),(0,[(3,0,1)]),(1,[(3,0,2)]),(1,[(1,0,3)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(5,[]),(1,[(3,0,3)]),(2,[(2,0,1)]),(1,[(2,1,2)]),(1,[(0,2,3)]),(0,[(0,1,2)]),(1,[(1,2,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,3)]),(0,[(3,1,2)]),(1,[(3,2,3)]),(2,[(0,1,3)]),(0,[(1,0,1),(0,4,3)]),(1,[(3,0,2),(3,4,1)]),(4,[]),(1,[(1,0,3),(0,1,4)]),(6,[]),(0,[(1,0,2),(0,4,3)]),(1,[(0,2,3),(2,1,4)]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,4,0)]),(0,[(2,1,2),(3,4,3)]),(1,[(3,2,3),(1,4,0)]),(0,[(3,1,2),(1,4,0)]),(1,[(3,2,3),(3,4,0)]),(0,[(3,1,2),(3,4,3)])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[4,5,6,7,10,11,12,13,14,15,19,20,21,22,23,26,27,29,31],[0,1,2,3,8,9,16,17,18,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[16,32,64,128,1024,2048,4096,8192,16384,32768,524288,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def s14_QM:List Nat:=[1,2,4,8,256,512,65536,131072,262144,0x1000000,0x2000000,0x10000000,0x40000000]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 38 38 8191 19 13 8192 (oL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[5,1,14,0,11,13,38,8,22,41,16,39,40,42,47,72],[46,48,50,28,12,19,65,66,67,3,6,10,23,43,44,45],[49,51,52,53,18,57,58,21,59,60,61,62,64,68,35,70],[24,26,29,54,55,56,63,32,33,34,69,36,71,4,7,9],[15,73,74,17,20,78,2,25,27,30,31,37,75,76,77,79],[80,81,82,83,84]]
def s14_d_4:List (List Nat):=[[y1W,y2,y4,y2D,y0],[y2E,y2,y4,y2D,y0],[yD,y1,y4,y2D,y0],[y2g,y2,y4,y0,y5],[y1,y2,y4,y7o,y0],[y7p,y2,y4,y2D,y0],[y7q,y1,y4,y0,y5],[y7r,y1,y2,y4,y0],[y1W,y5r,y4,y0,y5],[y1W,y2,y4,y0,y3f],[y7s,y1,y4,y0,y5],[y1,y4,y7t,y0,y5],[yD,y1,y4,y0,y3f],[y1,y4,y7u,y0,y5],[yi,y1,y2,y4,y3f],[y7v,y1,y4,y0,y5],[yD,y1,y4,y7w,y0],[yD,y7x,y4,y0,y5],[yD,y1,y4,y7y,y0],[yD,y7z,y4,y0,y5],[yD,y1,y4,y0,y7A],[yD,y4c,y4,y0,y5],[yD,y1,y4,y0,y4d],[yD,y2g,y4,y0,y5],[yD,y1,y4,y2h,y0],[y1,y2,y4,y7B,y0],[y7C,y1,y2,y4,y5],[yi,y4c,y2,y4,y5],[yi,y1,y2,y4,y4d],[y2g,y2,y4,y2h,y0],[y5s,y1,y4,y0,y5],[y5s,y2g,y4,y0,y5],[y5t,y2,y4,y2h,y0],[y7D,y2,y4,y2h,y0],[y7E,y2,y4,y2h,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=0) (nx:=[]) (dH s14_P 1 1 [0x7]) s14_cfg (LN0 true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4:=t16 s14_d_4
theorem s14_n_4:35=s14_d_4.length:=rfl
def s14_d_5:List (List Nat):=[[y1W,y2,y4,y2R,y0,y5],[y2E,y2,y4,y2R,y0,y5],[yD,y1,y4,y2R,y0,y5],[y1,y2,y4,y7F,y0,y5],[y7G,y1,y2,y4,y0,y5],[y1,y2,y4,y2D,y2R,y0],[y1,y2,y4,y2D,y0],[y1W,y5u,y1,y4,y0,y5],[y5u,y1,y4,y0,y5],[y7H,y1,y2,y4,y0,y5],[y1,y5o,y2,y4,y0,y5],[y1W,y2,y4,y0,y3g,y5],[yD,y1W,y1,y4,y0,y5],[yD,y1,y4,y0,y3g,y5],[y1,y5r,y4,y0,y5],[yi,y1,y2,y4,y3g,y5],[y1,y2,y7I,y4,y0,y5],[y7J,y1,y2,y4,y0,y5],[y1,y2,y4,y0,y3f],[yD,y2E,y1,y4,y0,y5],[yi,y2E,y1,y2,y4,y5],[yD,y1,y5q,y4,y0,y5],[y7K,yD,y1,y4,y0,y5],[y2p,yD,y1,y4,y0,y5],[yD,y1,y4,y0,y7L,y5],[y7M,yD,y1,y4,y0,y5],[yD,y1,y4,y7N,y0,y5],[yD,y1,y2C,y4,y0,y5],[yD,y1,y4,y0,yI,y5],[y4e,yD,y1,y4,y0,y5],[yD,yi,y1,y4,y0,y5],[y1,y2,y4,y7O,y0,y5],[y4b,y1,y2C,y4,y0,y5],[y4b,y1,y4,y0,y5],[yi,y1,y2,y2C,y4,y5],[yi,y1,y2,y4,y0,y5],[y1,y2,y2C,y4,yI,y5],[y4c,y2,y4,y0,y5],[y1,y7P,y4,y0,y5],[y1,y2,y4,y0,y4d],[y4e,yi,y1,y2,y4,y5],[yi,y2g,y2,y4,y0,y5],[y1,y2g,y2,y4,y0,y5],[y2g,y2,y4,y0,y5],[yi,y5t,y2,y4,y0,y5],[yi,y1,y2,y4,y2h,y0],[y1,y2,y4,y2h,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5:LN true s14_T 5 s14_d_5:=lSF (nl:=35) (nx:=s14_x_4) (dH s14_P 145 118 [0x860b0b1292b262c16c1c2c1b0d5b1d5d535f0c3c392c49b5b3d6b6c5b724b54e0f0dc6b617c73c809b634b34e0b8d7b7d7d70c7071b9d62d8d95c92da5cacb2c,0xcbaacd52cecf52d0db23e0f0ee08e1f0fd14b8dccddcdc0bb4b8334b8ddcedddd0bcd1bbbc1debdd23dfd3deded3cfd3f00d4bdd4f00f01b4f10d0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5:=t16 s14_d_5
theorem s14_n_5:47=s14_d_5.length:=rfl
def s14_d_6:List (List Nat):=[[y1,y2,y4,y2R,y0,y5],[y1W,y1,y2,y4,y0,y5],[y1,y2,y4,y0,y3g,y5],[y2E,y1,y2,y4,y0,y5],[yD,y1,y4,y0,y5],[y1,y2,y2C,y4,y0,y5],[y1,y2,y4,y0,yI,y5],[y4e,y1,y2,y4,y0,y5],[yi,y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6:LN true s14_T 6 s14_d_6:=lSF (nl:=47) (nx:=s14_x_5) (dH s14_P 247 28 [0x1e06161b01bef02b1f02e111900b2c2bec3bee26bebfe2c4bfb511b300b6f03e11bf1611c511f03bfb71c51e001017f04c6f04e00c7003030c8d800d90e0707d,0xa7e200c0e1b34b24e0b9e11c0b01101e0b9c0cac0c04cb4b95cdce53e0cfd0dbd12e15b15b75c65ca52e2bbbcbdd22e51df1b3f05f05ae2d4f01aabbaa00b4f0,0x6f05e1f0700b404e3f08c9bcc9e1f070e0f060e0f08e3104f114e01003e00baf120a0e12e00f09f13f09f09babdbaba00f0a01f14f15f16b2f1711cce100b4a8,0xe2f188f19c8cb88ccd2b40f0a088]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6:=t16 s14_d_6
theorem s14_n_6:9=s14_d_6.length:=rfl
def s14_d_7:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7:LN true s14_T 7 s14_d_7:=lSF (nl:=9) (nx:=s14_x_6) (dH s14_P 24 40 [0x3e1161b01b1191f0be23e1b23e6c2c3c4b5f0be5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 8:=lSr s14_B s14_l_7 (by decide +kernel)

def s15_T:=0x2efc2efc2efc2efc
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mS (w:=1) s15_B s0_B s0_L (by decide +kernel)) zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,8192]
def s15_QM:List Nat:=[1,2,256,4096,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0]]
def s15_d_5:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5:LN true s15_T 5 s15_d_5:=lSF (nl:=0) (nx:=[]) (dH s15_P 2 5 [0xefa0]) s15_cfg (LN0 true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 6:=lSr s15_B s15_l_5 (by decide +kernel)

def s16_T:=0xaefcfff0aefcfff0
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,24,25),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(0x5555555555555555,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=0) s16_B s15_B s15_L (by decide +kernel)) zN
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,29,31],[0,1,2,3,16,17,24,28,30])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s16_QM:List Nat:=[1,2,4,8,65536,131072,0x1000000,0x10000000,0x40000000]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 1 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0]]
def s16_d_6:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6:LN true s16_T 6 s16_d_6:=lSF (nl:=0) (nx:=[]) (dH s16_P 2 5 [0xefe1]) s16_cfg (LN0 true s16_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 7:=lSr s16_B s16_l_6 (by decide +kernel)

def s17_T:=0xaefcaefcaefcaefc
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=0) s17_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s17_B s9_B s9_L (by decide +kernel)) zN)
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,8192,32768]
def s17_QM:List Nat:=[1,2,256,4096,16384]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[0,2,3,1]]
def s17_d_3:List (List Nat):=[[y2E,y2,y4,y0],[y1,y4,y1o,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 0 0 []) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3:=t16 s17_d_3
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=2) (nx:=s17_x_3) (dH s17_P 4 4 [0x123]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 5:=lSr s17_B s17_l_4 (by decide +kernel)

def s18_T:=0x2aea2aea2aea2aea
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=2) s18_B s12_B s12_L (by decide +kernel)) zN
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[],[1]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,8,32,64,128,512,2048,8192]
def s18_QM:List Nat:=[1,4,16,256,1024,4096,16384,32768]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[0]]
def s18_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 1 1 [0x0]) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 4:=lSr s18_B s18_l_3 (by decide +kernel)

def s19_T:=0x88a088a088a088a0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[]
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zN
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[32,128,2048,32768]
def s19_QM:List Nat:=[1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[]
def s19_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 4:=lSr s19_B s19_l_3 (by decide +kernel)

def s20_T:=0xacecacecacecacec
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[]
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zN
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[4,8,32,64,128,1024,2048,8192,32768]
def s20_QM:List Nat:=[1,2,16,256,512,4096,16384]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[]
def s20_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 4:=lSr s20_B s20_l_3 (by decide +kernel)

def s21_T:=0xacecfcccacecfccc
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,20,21),(1,0,2),(2,8,12),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x3333333333333333,4,[2,0,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x5500550055005500,3,[1,2,4],false),(0xff000000ff000000,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zC (mS (w:=4) s21_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) s21_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) s21_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=8) s21_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=16) s21_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=8) s21_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=24) s21_B s9_B s9_L (by decide +kernel)) zN))))))
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(1,[]),(2,[]),(0,[]),(3,[]),(5,[]),(4,[]),(6,[]),(0,[(0,0,3)]),(0,[(3,0,3)])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,4,5,8,9,16,17,20,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[4,8,64,128,1024,2048,4096,8192,16384,32768,262144,524288,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def s21_QM:List Nat:=[1,2,16,32,256,512,65536,131072,0x100000,0x1000000,0x2000000,0x10000000,0x40000000]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 9 9 8191 19 13 8192 (oL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[0,6,5,9,1,2,7,8,10,3,4,11,12,13,14]]
def s21_d_4:List (List Nat):=[[y28,y3h,y2,y4,y0],[y1,y4f,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4:LN true s21_T 4 s21_d_4:=lSF (nl:=0) (nx:=[]) (dH s21_P 1 1 [0x1]) s21_cfg (LN0 true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4:=t16 s21_d_4
theorem s21_n_4:2=s21_d_4.length:=rfl
def s21_d_5:List (List Nat):=[[y1,y2,y49,y4,y0,y5],[y1p,y2,y4,y0,y5],[y3h,y1,y2,y4,y0,y5],[y3h,y2,y4,y0,y5],[y1y,y1,y2,y4,y0,y5],[y28,y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5:LN true s21_T 5 s21_d_5:=lSF (nl:=2) (nx:=s21_x_4) (dH s21_P 22 26 [0x60e026e11107700137e11e083]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5:=t16 s21_d_5
theorem s21_n_5:6=s21_d_5.length:=rfl
def s21_d_6:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6:LN true s21_T 6 s21_d_6:=lSF (nl:=6) (nx:=s21_x_5) (dH s21_P 31 39 [0x30405e2099aa822b0b15e1499b2422b35e91e1]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 7:=lSr s21_B s21_l_6 (by decide +kernel)

def s22_T:=0xeaeceaeceaeceaec
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=0) s22_B s9_B s9_L (by decide +kernel)) zN
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[4,8,32,64,128,512,2048,8192,16384,32768]
def s22_QM:List Nat:=[1,2,16,256,1024,4096]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0]]
def s22_d_4:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=0) (nx:=[]) (dH s22_P 2 2 [0x0]) s22_cfg (LN0 true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 5:=lSr s22_B s22_l_4 (by decide +kernel)

def s23_T:=0xeacaeacaeacaeaca
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[]
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zN
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,8,64,128,512,2048,8192,16384,32768]
def s23_QM:List Nat:=[1,4,16,32,256,1024,4096]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[]
def s23_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=0) (nx:=[]) (dH s23_P 0 0 []) s23_cfg (LN0 true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 4:=lSr s23_B s23_l_3 (by decide +kernel)

def s24_T:=0xaac0aac0aac0aac0
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=2) s24_B s9_B s9_L (by decide +kernel)) zN
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[],[1]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[64,128,512,2048,8192,32768]
def s24_QM:List Nat:=[1,2,4,8,16,32,256,1024,4096,16384]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0]]
def s24_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=lSF (nl:=0) (nx:=[]) (dH s24_P 1 1 [0x0]) s24_cfg (LN0 true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 4:=lSr s24_B s24_l_3 (by decide +kernel)

def s25_T:=0xeac8eac8eac8eac8
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[]
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zN
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[8,64,128,512,2048,8192,16384,32768]
def s25_QM:List Nat:=[1,2,4,16,32,256,1024,4096]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[]
def s25_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=0) (nx:=[]) (dH s25_P 0 0 []) s25_cfg (LN0 true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 4:=lSr s25_B s25_l_3 (by decide +kernel)

def s26_T:=0xeaaac8c0eaaac8c0
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,4,3],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=2) s26_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=4) s26_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s26_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=8) s26_B s25_B s25_L (by decide +kernel)) zN)))
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[6,7,11,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,3,4,5,8,9,10,12,13,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[64,128,2048,16384,32768,131072,524288,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s26_QM:List Nat:=[1,2,4,8,16,32,256,512,1024,4096,8192,65536,262144,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 4 4 262143 14 18 262144 (oL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[3,2,1,0,4,5,6,7,8,9,10,11]]
def s26_d_4:List (List Nat):=[[y7Q,y1,y4,y0,y5],[y7R,y1,y2,y0,y5],[y7S,y2,y4,y0,y5],[y7T,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=0) (nx:=[]) (dH s26_P 0 0 []) s26_cfg (LN0 true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:4=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y4a,y1,y2,y4,y0,y5],[y1W,y1,y2,y4,y0,y5],[y1p,y1,y2,y4,y0,y5],[y1,y2,y4,y0,y5,y7U],[y7V,y1,y2,y4,y0,y5],[y3h,y1,y2,y4,y0,y5],[y1,y2,y7W,y4,y0,y5],[y7X,y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=4) (nx:=s26_x_4) (dH s26_P 14 14 [0x1342501106701]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=t16 s26_d_5
theorem s26_n_5:8=s26_d_5.length:=rfl
def s26_d_6:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6:LN true s26_T 6 s26_d_6:=lSF (nl:=8) (nx:=s26_x_5) (dH s26_P 28 31 [0x3e14225100167893ed1202a2b021010]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 7:=lSr s26_B s26_l_6 (by decide +kernel)

def s27_T:=0xacecf8f8acecf8f8
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,22,30),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=8) s27_B s10_B s10_L (by decide +kernel)) zN
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,8,9,10,16,17,20,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[8,16,32,64,128,2048,4096,8192,16384,32768,262144,524288,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def s27_QM:List Nat:=[1,2,4,256,512,1024,65536,131072,0x100000,0x1000000,0x2000000,0x10000000,0x40000000]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 9 9 8191 19 13 8192 (oL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8]]
def s27_d_6:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=0) (nx:=[]) (dH s27_P 11 15 [0x1234567e38ef31]) s27_cfg (LN0 true s27_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=lSr s27_B s27_l_6 (by decide +kernel)

def s28_T:=0xbffcbffcbffcbffc
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=0) s28_B s0_B s0_L (by decide +kernel)) zN
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[],[1],[2],[1,2],[2,1],[2,1,2]],[2,3,4,5,6,7,8,9,10,11,12,13,15],[0,1,14])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[4,8,16,32,64,128,256,512,1024,2048,4096,8192,32768]
def s28_QM:List Nat:=[1,2,16384]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0]]
def s28_d_5:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=0) (nx:=[]) (dH s28_P 2 5 [0xefc0]) s28_cfg (LN0 true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 6:=lSr s28_B s28_l_5 (by decide +kernel)

def s29_T:=0x88a0aaa088a0aaa0
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,4,5),(1,25,27),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zC (mS (w:=1) s29_B s13_B s13_L (by decide +kernel)) zN
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,3)])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[5,7,9,11,13,15,21,23,27,31],[0,1,2,3,4,6,8,10,12,14,16,17,18,19,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[32,128,512,2048,8192,32768,0x200000,0x800000,0x8000000,0x80000000]
def s29_QM:List Nat:=[1,2,4,8,16,64,256,1024,4096,16384,65536,131072,262144,524288,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 1 1 0x3fffff 10 22 0x400000 (oL [0x100000400001,0x4000010000040,0x100000400001000,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0]]
def s29_d_4:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4:LN true s29_T 4 s29_d_4:=lSF (nl:=0) (nx:=[]) (dH s29_P 1 1 [0x0]) s29_cfg (LN0 true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 5:=lSr s29_B s29_l_4 (by decide +kernel)

def s30_T:=0xeaaac888eaaac888
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=4) s30_B s25_B s25_L (by decide +kernel)) zN
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[],[2]],[3,7,11,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,4,5,6,8,9,10,12,13,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[8,128,2048,16384,32768,131072,524288,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s30_QM:List Nat:=[1,2,4,16,32,64,256,512,1024,4096,8192,65536,262144,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 1 1 262143 14 18 262144 (oL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0]]
def s30_d_4:List (List Nat):=[[y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=0) (nx:=[]) (dH s30_P 1 1 [0x0]) s30_cfg (LN0 true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 5:=lSr s30_B s30_l_4 (by decide +kernel)

def s31_T:=0xbefebefebefebefe
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s2_B s2_L (by decide +kernel)) zN
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s31_QM:List Nat:=[1,256,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0]]
def s31_d_4:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=0) (nx:=[]) (dH s31_P 2 3 [0xe7]) s31_cfg (LN0 true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 5:=lSr s31_B s31_l_4 (by decide +kernel)

def s32_T:=0x2acc2acc2acc2acc
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=1) s32_B s2_B s2_L (by decide +kernel)) zN
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[4,8,64,128,512,2048,8192]
def s32_QM:List Nat:=[1,2,16,32,256,1024,4096,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0]]
def s32_d_4:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=0) (nx:=[]) (dH s32_P 2 3 [0xe5]) s32_cfg (LN0 true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 5:=lSr s32_B s32_l_4 (by decide +kernel)

def s33_T:=0x8a808a808a808a8
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[]
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zN
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[8,32,128,2048]
def s33_QM:List Nat:=[1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[]
def s33_d_3:List (List Nat):=[[y1,y2,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3:LN true s33_T 3 s33_d_3:=lSF (nl:=0) (nx:=[]) (dH s33_P 0 0 []) s33_cfg (LN0 true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 4:=lSr s33_B s33_l_3 (by decide +kernel)

def stop_T:=0xe2eceaeceeccaa00
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,8,9),(1,16,18),(2,33,37),(3,1,9),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,8,[2,3,1,5,4],false),(0xf0f0f0f0f0f0f0f,8,[0,1,4,3,5],false),(0xffff0000ffff0000,8,[2,0,1,3,5],false),(0xcccccccccccccccc,7,[2,0,4,5,3],false),(0xff00ff00ff00ff00,7,[2,0,1,4,5],false),(0xffff0000ffff,7,[0,5,1,2,3],false),(0xffffffff00000000,7,[2,0,1,4,3],false),(0xa0a0a0a0a0a0a0a,7,[3,1,4,5],false),(0x8888888888888888,6,[2,3,4,5],false),(0xaaaa0000aaaa0000,6,[2,1,3,5],false),(0xc0c0c0c0c0c0c0c,6,[0,4,5,3],false),(0xffff000000000000,6,[2,0,1,3],false),(0x5555555555555555,5,[1,2,4,5,3],false),(0xff00ff00ff00ff,5,[1,5,0,2,4],false),(0xaaaaaaaa00000000,5,[2,1,3,4],false),(0xcc00cc00cc00cc00,5,[2,0,4,5],false),(0xf0f0f0f00000000,5,[0,1,4,3],false),(0xffff00000000,5,[0,1,2,3],false),(0x808080808080808,5,[3,4,5],false),(0x4444444444444444,4,[2,4,5,3],false),(0x505050505050505,4,[1,4,5,3],false),(0x5500550055005500,4,[1,2,4,5],false),(0xaa00aa00aa00aa,4,[1,5,2,4],false),(0xcccc0000cccc,4,[5,0,3,2],false),(0xf000f000f000f00,4,[0,1,4,5],false),(0xf000f000f000f0,4,[1,5,0,4],false),(0xf0f00000f0f,4,[0,1,5,3],false),(0xf0f00000f0f0,4,[0,5,1,3],false),(0xff00ff0000000000,4,[2,0,1,4],false),(0xa0a0a0a00000000,4,[1,3,4],false),(0xaaaa000000000000,4,[2,1,3],false),(0xf0f000000000000,4,[0,1,3],false),(0x404040404040404,3,[4,5,3],false),(0x4400440044004400,3,[2,4,5],false),(0xc000c000c000c00,3,[0,4,5],false),(0xc0c00000c0c,3,[0,5,3],false),(0xf0000000f000000,3,[0,1,5],false),(0xf0f00000000,3,[0,1,3],false),(0xff00000000000000,3,[2,0,1],false),(0xa0a000000000000,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=1) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=16) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=2) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=8) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) stop_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=32) stop_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=1) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=3) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=17) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=2) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=48) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) stop_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=0) stop_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=33) stop_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=10) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=32) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=32) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=3) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=8) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=1) stop_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=2) stop_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=8) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=4) stop_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=0) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=4) stop_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=40) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=33) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=49) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=48) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=10) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=10) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=2) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=24) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=32) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=56) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=49) stop_B s1_B s1_L (by decide +kernel)) zN)))))))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(7,[]),(2,[]),(3,[]),(8,[]),(4,[]),(5,[]),(6,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(15,[]),(2,[(0,1,3)]),(2,[(2,1,3)]),(9,[]),(11,[]),(14,[]),(30,[]),(2,[(1,2,0)]),(10,[]),(2,[(2,2,0)]),(7,[(0,1,0)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(7,[(2,1,0)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(7,[(0,1,2)]),(7,[(2,1,2)]),(7,[(0,1,3)]),(7,[(2,1,3)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(16,[]),(31,[]),(1,[(0,3,2)]),(7,[(0,0,2)]),(1,[(3,3,2)]),(7,[(3,0,2)]),(0,[(0,1,3)]),(1,[(0,3,4)]),(7,[(0,0,3)]),(7,[(1,0,3)]),(7,[(2,0,3)]),(0,[(3,1,3)]),(1,[(3,3,4)]),(7,[(3,0,3)]),(7,[(0,2,3)]),(7,[(2,2,3)]),(12,[]),(2,[(0,1,2),(0,5,3)]),(13,[]),(21,[]),(2,[(0,1,2),(0,5,4)]),(11,[(0,1,2)]),(8,[(3,0,3)]),(29,[]),(39,[]),(4,[(3,0,4)]),(5,[(3,3,1)]),(5,[(0,0,2)]),(8,[(0,1,2)]),(8,[(3,1,2)]),(8,[(0,1,3)]),(28,[]),(5,[(0,4,1)]),(8,[(2,1,3)]),(5,[(3,4,1)]),(8,[(3,1,3)]),(3,[(0,2,3)]),(4,[(0,3,4)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(3,[(2,2,3)]),(4,[(2,3,4)]),(2,[(2,1,2),(3,5,3)]),(17,[]),(15,[(3,0,3)]),(2,[(2,1,2),(3,0,4)]),(5,[(2,0,2)]),(2,[(2,1,2),(0,3,4)]),(11,[(2,1,2)]),(5,[(0,0,4)]),(25,[]),(19,[]),(2,[(0,1,3),(3,5,2)]),(33,[]),(4,[(3,1,3)]),(4,[(1,1,4)]),(8,[(1,1,3)]),(4,[(3,1,4)]),(5,[(0,2,4)]),(6,[(0,2,4)]),(2,[(0,1,3),(0,2,3)]),(2,[(0,1,3),(2,2,3)]),(5,[(0,2,1)]),(2,[(2,1,3),(3,5,2)]),(22,[]),(2,[(2,1,3),(0,2,3)]),(5,[(2,0,4)]),(9,[(0,1,2)]),(6,[(2,2,4)]),(9,[(2,1,2)]),(5,[(2,2,4)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(2,[(1,2,0),(3,0,3)]),(27,[]),(34,[]),(2,[(1,2,0),(0,5,3)]),(2,[(1,2,0),(0,5,4)]),(5,[(1,2,3)]),(2,[(2,2,0),(0,5,3)]),(2,[(2,2,0),(1,0,3)]),(10,[(0,3,1)]),(10,[(3,3,1)]),(10,[(0,3,2)]),(10,[(2,3,2)]),(10,[(3,3,2)]),(10,[(0,1,2)]),(10,[(2,1,2)]),(2,[(0,2,3),(2,1,5)]),(2,[(0,2,3),(1,5,0)]),(1,[(0,1,3),(0,5,4)]),(2,[(0,2,3),(0,5,4)]),(11,[(0,2,3)]),(1,[(0,1,3),(3,5,4)]),(2,[(0,2,3),(3,5,4)]),(4,[(0,0,4)]),(2,[(0,2,3),(0,0,4)]),(15,[(0,0,3)]),(2,[(1,2,3),(3,0,4)]),(11,[(1,2,3)]),(38,[]),(2,[(1,2,3),(0,5,4)]),(5,[(1,2,4)]),(2,[(2,2,3),(3,5,1)]),(10,[(0,3,0)]),(2,[(2,2,3),(1,5,0)]),(24,[]),(8,[(2,1,0)]),(1,[(2,1,3),(3,5,4)]),(7,[(2,1,0),(3,4,3)]),(2,[(2,2,3),(3,5,4)]),(11,[(2,2,3)]),(4,[(3,0,3)]),(36,[]),(2,[(2,2,3),(0,0,4)]),(4,[(1,0,4)]),(2,[(2,2,3),(3,0,4)]),(2,[(3,2,3),(1,5,0)]),(2,[(3,2,3),(3,5,4)]),(6,[(3,2,4)]),(11,[(3,2,3)]),(2,[(3,2,3),(3,0,4)]),(5,[(3,2,4)]),(10,[(2,0,1)]),(26,[]),(0,[(0,2,4),(3,5,1)]),(8,[(3,2,1)]),(1,[(0,1,2),(3,5,3)]),(8,[(3,2,3)]),(3,[(3,2,3)]),(10,[(3,1,2)]),(0,[(0,2,4),(1,5,1)]),(1,[(0,1,2),(1,5,3)]),(7,[(0,1,2),(3,4,0)]),(10,[(3,1,3)]),(8,[(1,2,3)]),(3,[(1,2,3)]),(10,[(1,1,2)]),(1,[(0,1,2),(3,5,4)]),(0,[(0,2,4),(3,5,3)]),(7,[(0,1,2),(3,4,3)]),(7,[(0,1,2),(0,1,3)]),(1,[(0,1,2),(0,3,4)]),(7,[(0,1,2),(0,0,3)]),(1,[(0,1,2),(3,3,4)]),(2,[(0,2,4),(2,1,5)]),(1,[(0,1,4),(0,5,3)]),(0,[(0,2,3),(1,5,1)]),(1,[(0,1,4),(1,5,3)]),(1,[(0,1,4),(2,5,3)]),(2,[(0,2,4),(2,5,3)]),(0,[(0,2,3),(3,5,1)]),(1,[(0,1,4),(3,5,3)]),(2,[(0,2,4),(3,5,3)]),(1,[(0,1,4),(0,5,2)]),(1,[(0,1,4),(3,5,2)]),(1,[(0,1,4),(0,3,2)]),(1,[(0,1,4),(3,3,2)]),(1,[(0,1,4),(0,3,4)]),(1,[(0,1,4),(3,3,4)]),(2,[(1,0,3),(0,1,5)]),(2,[(1,0,3),(0,2,5)]),(2,[(1,0,3),(0,5,4)]),(2,[(3,0,3),(3,5,2)]),(0,[(0,1,4),(2,2,5)]),(23,[]),(7,[(0,0,2),(2,1,4)]),(0,[(3,1,4),(3,5,2)]),(1,[(3,3,2),(3,5,4)]),(2,[(0,3,4),(2,2,5)]),(7,[(0,0,3),(2,1,4)]),(2,[(0,3,4),(3,2,5)]),(2,[(3,3,4),(3,5,2)]),(0,[(3,1,3),(3,5,4)]),(1,[(3,3,4),(3,5,2)]),(7,[(3,0,3),(3,4,2)]),(35,[]),(7,[(0,1,0),(3,4,1)]),(7,[(0,1,0),(0,4,3)]),(7,[(0,1,0),(3,4,3)]),(7,[(0,1,3),(3,4,0)]),(18,[]),(8,[(3,0,3),(3,1,3)]),(7,[(3,0,2),(3,4,1)]),(8,[(3,1,2),(3,4,3)]),(7,[(3,0,2),(3,4,3)]),(3,[(2,4,3),(1,5,0)]),(8,[(2,1,3),(1,4,0)]),(7,[(3,0,3),(3,4,1)]),(8,[(3,1,3),(3,4,2)]),(3,[(2,2,3),(1,5,0)]),(7,[(0,1,3),(0,4,2)]),(7,[(0,1,3),(3,4,2)]),(7,[(0,1,3),(0,0,2)]),(5,[(0,0,4),(3,5,2)]),(7,[(3,0,1),(0,1,2)]),(7,[(3,0,1),(0,1,3)]),(7,[(3,0,1),(0,4,3)]),(1,[(0,0,3),(3,5,1),(0,1,2)]),(1,[(0,0,3),(3,5,1),(0,1,4)]),(5,[(0,0,4),(3,5,1)]),(7,[(0,0,3),(3,0,3)]),(7,[(0,0,3),(0,1,3)]),(8,[(1,1,3),(3,0,3)]),(8,[(1,1,3),(3,0,4)]),(8,[(1,1,3),(0,1,3)]),(4,[(3,1,4),(3,5,3)]),(1,[(0,0,3),(3,5,4),(3,6,2)]),(4,[(3,1,4),(3,0,4)]),(8,[(3,1,3),(1,4,2)]),(7,[(3,0,3),(0,1,2)]),(7,[(3,0,3),(0,1,3)]),(2,[(0,1,3),(2,2,3),(1,6,0)]),(1,[(0,0,3),(2,1,3),(3,6,4)]),(2,[(0,1,3),(2,2,3),(3,6,4)]),(4,[(0,2,3),(1,1,5)]),(3,[(0,1,4),(1,5,2)]),(1,[(0,0,3),(0,1,2),(1,5,6)]),(8,[(1,1,2)]),(7,[(0,1,2),(1,0,4)]),(2,[(0,1,3),(1,5,2)]),(2,[(0,1,3),(2,5,2)]),(1,[(0,0,3),(0,1,2),(0,1,4)]),(4,[(0,2,3),(3,0,4)]),(1,[(0,0,3),(0,1,2),(0,3,4)]),(7,[(0,1,3),(0,0,4)]),(7,[(0,1,3),(1,0,4)]),(7,[(0,1,3),(3,0,4)]),(1,[(0,0,3),(0,3,4),(2,1,6)]),(3,[(2,2,3),(3,5,4)]),(2,[(2,1,3),(1,5,2)]),(4,[(0,2,4),(3,0,4)]),(4,[(3,0,4),(0,5,2)]),(8,[(3,0,3),(0,4,1)]),(5,[(2,2,4),(3,5,0)]),(9,[(2,1,2),(1,4,0)]),(9,[(2,1,2),(3,4,3)]),(2,[(1,2,0),(3,0,3),(0,5,4)]),(3,[(3,0,3),(3,5,4)]),(2,[(1,2,0),(0,5,4),(3,0,6)]),(2,[(2,2,0),(1,0,3),(0,1,6)]),(2,[(2,2,0),(1,0,3),(0,6,4)]),(2,[(0,2,3),(2,1,5),(3,0,4)]),(2,[(0,2,3),(1,5,0),(0,6,4)]),(2,[(0,2,3),(3,5,3)]),(2,[(0,2,3),(0,5,4),(0,0,4)]),(0,[(0,2,1),(3,5,3),(3,0,3)]),(2,[(0,2,3),(2,1,2)]),(8,[(2,2,3),(1,4,0)]),(8,[(2,2,3),(3,4,1)]),(20,[]),(0,[(2,2,1),(1,5,0),(0,6,3)]),(0,[(2,2,1),(1,5,0),(0,2,4)]),(0,[(2,2,1),(1,5,0),(2,2,4)]),(8,[(2,1,0),(3,4,3)]),(0,[(2,2,1),(1,5,0),(3,6,3)]),(2,[(2,2,3),(2,1,2)]),(2,[(2,2,3),(3,2,3)]),(1,[(2,1,3),(0,1,2),(2,0,6)]),(0,[(2,2,1),(0,2,4),(3,6,1)]),(1,[(2,1,3),(0,1,2),(3,6,3)]),(2,[(3,2,3),(1,5,0),(3,6,4)]),(6,[(3,2,4),(1,5,0)]),(2,[(3,2,3),(3,5,4),(2,6,0)]),(5,[(3,2,4),(3,5,1)]),(2,[(3,2,3),(3,5,4),(3,0,4)]),(7,[(0,1,2),(0,4,0)]),(5,[(3,0,4)]),(0,[(0,2,4),(0,5,3)]),(2,[(2,1,2),(1,5,0)]),(2,[(2,1,2),(2,5,0)]),(1,[(0,1,2),(2,0,5),(0,6,3)]),(2,[(2,1,2),(0,5,3)]),(2,[(2,1,2),(1,5,3)]),(5,[(1,0,4)]),(2,[(2,1,2),(2,5,3)]),(1,[(0,1,2),(2,0,5),(3,6,3)]),(2,[(2,1,2),(3,5,4)]),(2,[(2,1,2),(0,2,4)]),(1,[(0,1,2),(2,0,5),(0,1,4)]),(2,[(2,1,2),(1,0,3)]),(2,[(2,1,2),(3,0,3)]),(1,[(0,1,2),(0,5,3)]),(37,[]),(2,[(1,2,0),(3,5,3)]),(2,[(3,2,3),(3,5,1)]),(1,[(0,1,2),(3,5,3),(3,6,4)]),(2,[(3,2,3),(1,0,3)]),(2,[(3,2,3),(3,0,3)]),(2,[(3,2,3),(0,3,4)]),(8,[(3,2,3),(3,0,3)]),(3,[(3,2,3),(3,0,3)]),(2,[(1,0,3),(3,2,5)]),(0,[(0,2,4),(3,1,3),(1,6,5)]),(2,[(3,3,4),(1,5,2)]),(0,[(0,2,4),(0,5,1)]),(32,[]),(0,[(0,2,4),(2,5,1)]),(3,[(2,1,2),(1,2,3)]),(10,[(2,0,1),(1,1,2)]),(1,[(0,1,2),(2,0,5),(3,1,4)]),(17,[(1,2,3)]),(17,[(3,2,3)]),(2,[(2,1,2),(0,0,4)]),(26,[(0,1,2)]),(5,[(0,3,4)]),(1,[(0,1,2),(0,5,4)]),(0,[(0,2,4),(3,5,1),(1,6,0)]),(0,[(0,2,4),(3,5,1),(3,6,3)]),(1,[(0,1,2),(3,5,3),(0,1,4)]),(2,[(3,2,3),(0,0,4)]),(8,[(1,2,3),(3,0,3)]),(3,[(1,2,3),(3,0,3)]),(8,[(1,2,3),(3,0,4)]),(3,[(1,2,3),(3,0,5)]),(1,[(0,1,2),(3,5,4),(0,1,4)]),(0,[(0,2,4),(3,5,3),(0,2,3)]),(7,[(0,1,2),(3,4,3),(0,1,3)]),(0,[(0,2,4),(3,5,3),(3,0,3)]),(1,[(0,1,2),(0,1,4),(1,5,6)]),(0,[(0,2,4),(0,2,3),(1,6,1)]),(1,[(0,1,2),(0,1,4),(3,6,3)]),(0,[(0,2,4),(3,0,3),(3,1,3)]),(0,[(0,2,3),(2,5,1),(1,6,0)]),(0,[(0,2,3),(2,5,1),(3,6,4)]),(2,[(0,2,4),(3,5,3),(1,6,0)]),(2,[(0,2,4),(3,5,3),(0,0,4)]),(1,[(0,1,4),(0,5,2),(2,0,6)]),(7,[(0,1,3),(3,0,2)]),(10,[(3,2,0)]),(5,[(3,0,2)]),(7,[(3,0,2),(0,4,1)]),(0,[(0,1,3),(2,2,5),(1,6,0)]),(2,[(0,3,4),(3,2,5),(1,6,0)]),(0,[(3,1,3),(3,5,4),(2,2,6)]),(7,[(3,0,1),(0,4,3),(0,1,2)]),(7,[(3,0,1),(3,4,3),(0,1,2)]),(7,[(0,0,3),(3,4,1),(0,1,2)]),(7,[(0,0,3),(3,4,1),(0,1,3)]),(7,[(0,0,3),(0,1,2),(0,1,3)]),(0,[(3,1,3),(3,5,4),(3,0,3)]),(7,[(3,0,3),(3,4,1),(0,1,3)]),(8,[(3,1,3),(1,4,2),(3,0,3)]),(7,[(3,0,3),(0,1,2),(1,4,5)]),(7,[(3,0,3),(0,1,2),(0,1,3)]),(7,[(0,1,2),(1,0,4),(0,1,3)]),(2,[(0,1,3),(2,5,2),(1,6,0)]),(7,[(0,1,2),(2,0,4),(3,5,3)]),(2,[(0,1,3),(2,5,2),(3,6,4)]),(2,[(0,1,3),(1,5,2),(2,1,2)]),(7,[(0,1,2),(2,0,4),(0,1,3)]),(7,[(0,1,2),(0,1,3),(0,0,5)]),(7,[(0,1,2),(0,1,3),(1,0,5)]),(7,[(0,1,2),(0,1,3),(2,0,5)]),(7,[(0,1,2),(0,1,3),(3,0,5)]),(7,[(0,1,3),(1,0,4),(0,4,0)]),(7,[(0,1,3),(1,0,4),(0,0,3)]),(10,[(0,3,0),(2,4,1)]),(2,[(2,2,3),(1,5,0),(2,1,2)]),(2,[(2,2,3),(1,5,0),(3,2,3)]),(0,[(2,2,1),(1,5,0),(0,2,4),(3,7,1)]),(0,[(2,2,1),(1,5,0),(0,2,4),(3,6,3)]),(2,[(2,2,3),(3,5,4),(2,1,2)]),(2,[(2,2,3),(3,5,4),(3,2,3)]),(10,[(2,0,1),(2,3,4)]),(2,[(2,2,3),(2,1,2),(1,5,6)]),(5,[(2,2,4),(1,5,0)]),(2,[(2,1,2),(2,5,0),(3,6,4)]),(2,[(2,1,2),(0,5,3),(1,6,0)]),(2,[(2,1,2),(0,5,3),(3,6,4)]),(2,[(2,1,2),(1,5,3),(3,0,6)]),(2,[(2,1,2),(1,5,3),(0,6,4)]),(2,[(2,1,2),(1,0,3),(0,5,6)]),(2,[(2,1,2),(1,0,3),(3,5,6)]),(2,[(2,1,2),(1,0,3),(0,6,4)]),(2,[(1,2,0),(3,5,3),(3,6,4)]),(2,[(3,2,3),(1,5,0),(0,1,6)]),(2,[(3,2,3),(3,5,4),(0,0,4)]),(2,[(3,2,3),(1,0,3),(0,6,4)]),(2,[(1,0,3),(0,1,5),(1,6,2)]),(4,[(0,2,3),(1,1,5),(0,2,4)]),(7,[(0,1,2),(0,4,0),(0,1,3)]),(7,[(0,1,2),(0,1,3),(1,4,5)]),(3,[(2,1,2),(1,2,3),(3,0,3)]),(1,[(0,1,2),(2,0,5),(0,1,4),(1,5,7)]),(2,[(2,1,2),(0,2,4),(0,0,4)]),(10,[(3,1,3),(3,4,2)]),(9,[(1,1,2)]),(7,[(0,1,2),(1,4,0),(3,0,1)]),(9,[(3,1,2)]),(10,[(3,1,3),(1,4,2)]),(7,[(0,1,2),(3,4,0),(3,0,1)]),(8,[(3,3,1),(1,4,2)]),(0,[(0,2,4),(0,2,3),(2,6,1),(1,7,0)]),(10,[(0,0,3),(1,4,1)]),(0,[(0,2,4),(3,0,3),(3,1,3),(1,7,5)]),(0,[(0,2,4),(0,1,3),(2,2,6),(1,7,0)]),(2,[(0,2,4),(3,5,3),(0,0,4),(1,6,7)]),(2,[(0,2,4),(2,1,5),(0,0,4)]),(7,[(0,1,3),(3,0,2),(0,5,1)]),(7,[(0,1,2),(2,0,4),(0,1,3),(1,5,6)]),(7,[(0,1,2),(0,1,3),(1,0,5),(0,5,0)]),(7,[(0,1,2),(0,1,3),(1,0,5),(0,0,3)]),(7,[(0,1,2),(0,1,3),(2,0,5),(1,6,4)]),(10,[(1,0,1)]),(1,[(0,1,2),(2,0,5),(0,1,4),(0,6,3)]),(1,[(0,1,2),(2,0,5),(0,1,4),(3,6,3)]),(1,[(0,1,2),(0,1,4),(3,5,3),(1,7,6)]),(1,[(0,1,2),(0,1,4),(0,0,3),(1,7,5)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[9,11,13,15,18,19,22,23,25,26,27,29,30,31,34,35,37,38,39,41,43,45,46,47,50,51,53,54,55,57,61,62,63],[0,1,2,3,4,5,6,7,8,10,12,14,16,17,20,21,24,28,32,33,36,40,42,44,48,49,52,56,58,59,60])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[512,2048,8192,32768,262144,524288,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,128,256,1024,4096,16384,65536,131072,0x100000,0x200000,0x1000000,0x10000000,0x100000000,0x200000000,0x1000000000,0x10000000000,0x40000000000,0x100000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 442 442 0x7fffffff 33 31 0x80000000 (oL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[57,11,83,76,86,107,19,5,15,108,64,52,7,116,77,133],[58,6,55,2,27,146,41,68,24,63,14,46,174,97,51,316],[21,82,117,92,29,73,84,267,22,91,36,101,69,185,137,151],[128,25,103,3,233,99,156,160,198,38,74,152,136,935,70,16],[8,329,227,26,125,283,297,81,155,32,33,444,223,203,79,450],[455,459,460,158,949,456,167,138,176,114,10,461,85,140,150,889],[132,451,842,193,864,60,157,442,449,457,462,465,466,467,500,668],[211,90,120,104,448,452,458,469,476,491,494,501,215,228,566,678],[679,680,311,730,905,919,923,932,960,31,28,443,454,463,464,472],[477,479,482,484,492,493,503,504,505,569,166,656,682,686,731,745],[746,782,878,929,213,110,171,1608,139,242,447,453,387,470,473,474],[483,485,486,487,489,490,499,502,507,508,524,533,541,544,546,555],[266,565,567,568,577,385,598,599,620,627,634,635,640,650,659,669],[672,685,687,688,248,729,744,753,756,797,809,922,924,926,295,971],[164,119,153,163,287,468,475,478,480,481,331,488,495,498,506,509],[511,512,514,89,520,522,523,527,528,529,536,538,539,542,543,545],[230,284,561,563,570,578,612,613,614,623,625]]
def stop_d_3:List (List Nat):=[[y1,y1c,y7Y,y3],[ya,yx,y1d,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=0) (nx:=[]) (dH stop_P 0 0 []) stop_cfg (LN0 true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:2=stop_d_3.length:=rfl
def stop_d_4_0:List (List Nat):=[[y8,y1w,y1,y13,y0],[y8,yp,y1,yU,y0],[y8,y1,y2,yU,y0],[y5v,y1,y13,y0,y3],[y1,y13,y1a,y4,y0],[y8,y1,y13,yU,y0],[y7Z,y13,y4,y0,y3],[y8,y4g,yd,y13,y0],[y8,ya,y2,yU,y0],[y2S,y1,y2,yU,y0],[y8,y16,y2,yU,y0],[y1,y2,y80,yU,y0],[y1,y2,yU,y11,y0],[y8,yh,y6,yP,y0],[yh,y6,yP,y4,yb],[yh,yk,y6,yP,y4],[y2T,y1,y2,y4h,y3],[y9,y1,y1c,yy,y3],[ya,y5w,y4,y0,y3],[y1,y6,yP,y1h,y3],[y1,y6,yP,y4,yB],[yl,y8,y1,y6,yP],[y16,y9,yQ,y6,y3],[ya,y6,y7,yy,y0],[yj,y1,y6,y7,yy],[ye,y1,y6,y7,yy],[y1c,y81,yy,y0,y3],[y4i,y1c,yy,y0,y3],[y4j,y1,y1c,yy,y3],[y1,y4k,y1c,yy,y0],[y8,y2q,y2,y0,yf],[yl,y7,y1z,y4,y2F],[y2S,ya,y2,yU,y0],[ya,y6,y7,y4l,y0],[y4m,ya,y6,y7,y0],[y20,y6,y7,y3i,y4],[ya,y1i,y4,y0,yf],[ya,y6,y7,y3i,yc],[y5x,ya,y6,y7,yc],[y82,ya,y6,y7,y0],[ya,yk,yx,yc,y0],[y4n,yx,y4,y0,y3],[ya,yx,y1h,y0,y3],[ya,yx,y4,y0,yB],[ya,yx,yC,y0,y3],[ya,ye,yx,yc,y0],[y4n,y6,y7,yc,y0],[ya,y6,y7,y1d,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0:LN true stop_T 4 stop_d_4_0:=lSF (nl:=2) (nx:=stop_x_3) (dH stop_P 9 18 [0xb3b3f2c0e0f50f50]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1:List (List Nat):=[[yA,y1,yx,y1r,y0],[y1,y1P,y6,y1r,y0],[yj,y1i,y1,y4,yf],[y1,y6,y7,y83,y0],[yj,y1,yk,yx,yc],[yj,y1,yx,y1h,y3],[yj,y1,yx,y4,yB],[yn,y1,yx,yC,y0],[y1,y6,yx,y1d,y0],[yi,y1j,y6,y7,yR],[y1,yk,y6,y7,y1d],[y1Q,y1,y6,y7,yc],[y2G,y1,y6,y7,yC],[y1,y6,y7,y1d,yb],[y1E,y1,y6,y7,y1d],[y4o,y1,y1c,y0,y3],[y8,y1,y1c,y1R,y0],[y1,y1c,y4,y21,y0],[y1,y2,y3j,y1R,y0],[yw,y1,y7,y1d,y5],[y1,yQ,y7,y1d,y5],[y8,y4i,y1c,yq,y0],[y8,y4j,y1,y1c,yq],[y1,y1c,yq,y5y,y0],[y84,y1c,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1:LN true stop_T 4 stop_d_4_1:=lSF (nl:=2) (nx:=stop_x_3) (dH stop_P 4 8 [0xf50b30e0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4:List (List Nat):=(stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4:LN true stop_T 4 stop_d_4:=(LNa stop_l_4_0 stop_l_4_1)
def stop_x_4:=t16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4:73=stop_d_4.length:=by decide +kernel
def stop_d_5_0:List (List Nat):=[[yp,y3k,y1,y4,y0,y3],[y1w,y1,y13,y4,y0,y3],[y8,y1w,y1,y2,y0,y5z],[y8,y1w,y3k,y1,y2,y0],[y9,y85,y2,y4,y0,y3],[y8,y5A,y9,y2,y5,y3],[y8,yK,y9,yQ,y5,y3],[y1,y6,yP,y4,y0,y3],[y8,yp,y1,y6,y0,y14],[y2r,yp,y1,y6,y0,y3],[yp,y1,yU,y4,y0,y3],[y8,yp,yd,y1,y6,y0],[yg,y2H,y2,y4,y0,y3],[y10,yg,y6,y4,y0,y3],[y8,yp,yg,y6,y0,y3],[y1f,y2H,y2,y4,y0,y3],[y10,y1f,y6,y4,y0,y3],[y10,y2I,y1,y4,y0,y3],[y10,y1,y13,y4,y0,y3],[ya,y10,y6,y4,y0,y3],[y8,y10,y1,y6,y0,y3],[yp,y1,y6,y5B,y0,y3],[y8,y1,y2U,y6,y0,y3],[y8,yn,yp,y1,y0,y5],[y8,ya,yp,y6,y0,y3],[y8,yp,y1,y6,y0,yf],[y2i,yp,y1,y6,y0,y3],[y8,yn,yp,y1,y6,y0],[yp,y1,y6,y11,y0,y3],[y3l,y86,y1,y2,y4,y0],[yd,y17,y1,y13,y4,y0],[y8,y2j,y1,y6,y0,y3],[y8,yd,y1,y6,y2,y0],[y9,y1,y2,y87,y5,y3],[yd,yT,y1,y3m,y4,y0],[yd,yT,y1,y2,y3n,y0],[y3l,yT,y1,y2,y4,y0],[yd,y9,yh,y13,y4,y0],[y8,yd,y9,y1,y13,y0],[yd,y9,y1,y13,y4,yb],[yT,y9,y1,y2,yv,y3],[y8,y9,y1,y2,yU,y0],[y9,y1,y2,yU,y4,yb],[y8,yd,y1,y2H,y2,y0],[y1,y2,y88,y4,y0,y3],[y10,y1,yU,y4,y0,y3],[y8,y10,yd,y1,y6,y0],[y1A,y1,y13,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 21 44 [0xf2cf2cf50f50b4e00b40e1f1000b40b4fd177f500dd0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[y2V,y1A,y1,y4,y0,y3],[y1,y2,yU,y4,y0,y3],[yd,y2I,y1,y7,y4,y0],[y8,yd,y2I,y1,y2,y0],[y8,yd,yT,y1,y2,y0],[yd,y1,y13,y7,y4,y0],[y8,yd,y1,y13,y2,y0],[y1,y13,yU,y4,y0,y3],[y2I,y1,y13,y4,y0,y3],[y4g,yd,y13,y4,y0,y3],[yd,y1,y4p,y13,y4,y0],[y8,yd,y1,y13,y0],[yd,y1,y13,y4,yb,y0],[y8,y2V,yd,y1,y2,y0],[yd,yT,y1,y2,y1l,y0],[y8,yd,y16,yT,y2,y0],[yd,yT,y1,y2,y11,y0],[y8,y1,y2,yU,y0,y5],[y8,y2W,y1,y2,y0,y5],[y8,ya,yd,y2,y0,y5],[yd,y1,y7,yU,y4,y0],[y8,yd,y1,y2,yU,y0],[ya,y2,yU,y4,y0,y3],[y1,y6,y7,yU,y4,y0],[y8,y1,y6,y2,yU,y0],[y1,y7,yU,y4,y0,y3],[y5v,y1,y2,yU,y0,y3],[y1,y2,y1a,yU,y4,y0],[y8,y1,y2,yU,y0,y3],[y8,y1,y2,yU,y0],[y1,y2,yU,y4,yb,y0],[yV,y1,y2,yU,y4,y0],[y2W,y1,y6,y7,y4,y0],[y8,y2W,y1,y6,y2,y0],[ya,yd,y6,y7,y4,y0],[y8,ya,yd,y6,y2,y0],[y8,yd,y1,y6,y7,y0],[yJ,yd,y6,y7,y4,y0],[y8,yd,y16,y6,y2,y0],[yd,y1,y6,y15,y4,y0],[yd,y1,y6,y2,y11,y0],[y8,yd,y3o,y1,y2,y0],[y9,yh,y2,yy,y5,y3],[yW,y9,yh,y2,y5,y3],[yh,y7,yZ,y4,y0,y5],[yh,y6,y7,yZ,y4,y0],[y9,y6,y7,y2k,y4,y0],[yh,y6,yP,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 52 26 [0xf10f10f6efd177fd1770fd1bdfd1bef6f0f390f2dfd1be0e3f6ffd1770e0f2d0fd17700f140fd1acf14f26fd1bdfd1bef260fd177fd177f3af26f70f6ffd177,0xf51fd177f14f3af51400f15f1a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y8,y9,yh,y6,y7,y0],[y9,yh,y6,y7,y4,yb],[yh,y6,y7,yP,y4,y0],[y9,yh,yk,y6,y7,y4],[y8,yh,y2,yP,y0,y5],[yh,y2,yP,y4,yb,y5],[yw,y9,yh,y7,y4,y5],[yh,yk,y2,yP,y4,y5],[y9,yh,y2,y18,y5,y3],[y5C,y9,y2,yv,y5,y3],[y1,y2,yv,y4h,y5,y3],[y2T,y9,y1,y2,yv,y3],[y1,y2,yy,y4h,y5,y3],[y9,y1,y2,yy,y5D,y3],[y2T,y9,y1,y2,yy,y3],[y9,y1,y2,yy,yN,y5],[yO,y9,y1,y2,yy,y5],[y9,y1,y2,yy,y5,y3],[y9,y1,y2,y5E,y5,y3],[y1s,y9,y2,y4,yB,y5],[yW,y9,y2l,y2,y5,y3],[y9,y1,y2,yy,yB,y5],[y8,y5F,y9,y2,y5,y3],[yl,y1,y7,yZ,y4,y5],[y2,y1g,yZ,y4,y0,y3],[ya,y7,yZ,y4,y0,y3],[y8,ya,y2,yZ,y0,y3],[ya,y2,yZ,y4,yb,y3],[yn,y1,y7,yZ,y4,y0],[y8,yn,y1,y2,yZ,y0],[yn,y1,y2,yZ,y4,yb],[yl,y1,y6,y7,yZ,y4],[y1,y2,y29,y0,y3,yf],[y1,y6,y7,y29,y0,y3],[y1,y2,y1a,y4,y0,yf],[y1,y6,y7,y1a,y4,y0],[y8,y1,y6,y2,y1a,y0],[y1,y6,y4p,y1a,y4,y0],[y2S,y1,y6,y2,y1a,y0],[y8,y1e,y1,y2,y0,yf],[y1e,y1,y2,y4,yb,yf],[y1,y6,y5G,y4,y0,y3],[y9,y2,y1g,y4,y0,yf],[y8,ya,y9,y2,y0,yf],[ya,y9,y2,y4,yb,yf],[ya,y6,yP,y4,y0,y3],[y89,y1,y6,y4,y0,y3],[y4q,y1,y6,y7,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 49 115 [0xf15f1af2e00f2ef15f1af2e9929f3b2f16f3b044fd17efd17a4044fd17b5fd17bf06fd17d5fd17d0f10fd17d0f2650f10fd1b140fd1a00f170]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3:List (List Nat):=[[y8,y4q,y1,y6,y2,y0],[y1,yk,y6,yP,y4,y3],[yM,y1,y6,yP,y4,y3],[yl,y1,y6,y7,yP,y4],[y1,y6,y5w,y4,y0,y3],[y8a,y1,y6,y4,y0,y3],[y8,y1,y6,yP,y0,y3],[y1,y6,yP,y4,yb,y3],[yl,y1,y6,yP,y4,y3],[y1,y7,y8b,y4,y0,y3],[y1,y6,y7,y4r,y0,y3],[y9,y1,y6,y7,y1h,y3],[yl,y8,y9,y1,y6,y7],[yz,y16,y9,y6,y2,y3],[y8,y9,y1,yQ,y6,y3],[y8,y9,y1,y6,y2,yq],[y8,y9,y1,y6,y2,yE],[y1,y1S,yP,y4,y5,y3],[y1,y2,yP,y1h,y5,y3],[y1,y2,yP,y4,yB,y5],[yl,y8,y1,y2,yP,y5],[y16,y9,yQ,y2,y5,y3],[y9,y2m,y2,y18,y5,y3],[yw,y9,y1,y2,yy,y5],[ya,y2,y4,y0,y5H,y3],[ya,y2,y4,y0,y1I,yf],[ya,y7,y1F,y4,y0,y3],[y8,ya,y2,y1F,y0,y3],[ya,y2,y1F,y4,yb,y3],[y2,y1F,yZ,y4,y0,y3],[y8,y1,y2,y1F,y0,yf],[y1,y2,y1F,y4,yb,yf],[y1,y6,y7,y4s,y4,y0],[yu,y8,ya,y2,y0,yf],[yu,ya,y2,y4,yb,yf],[y4t,y1,y6,y7,y0,y3],[yu,y8,y1,yQ,y6,y3],[ya,y7,y2k,y4,y0],[yJ,y6,y7,y2k,y4,y0],[y20,y1,y7,yx,y4,y0],[ya,yh,y7,yx,y4,y0],[y8,yJ,yh,y6,y7,y0],[yh,y1,y6,y7,yC,y0],[y1J,y1,y6,y7,yC,y0],[y2a,y1,y2,yq,yF,y5],[y2a,y1,y2,yy,y5,y3],[y2a,y1,y2,yy,yF,y5],[y1,yk,y2,y1d,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3:LN true stop_T 5 stop_d_5_3:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 41 107 [0xf10f2efd1b2f20f2ff17f15f52f1afd1b3f524fd1b446f20fd1aa4f71f52f53b3f530f20f2ff52b3f530fd17f4360f0c00fd0d6b3b3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4:List (List Nat):=[[ya,yk,y2,y4,y0,yf],[yj,y1,yk,y2,y4,yf],[y8,ya,ym,y2,y0,yf],[y8,yj,y1,ym,y2,yf],[y1s,y1,y13,y4,y0,y3],[y8,y1w,yg,y2,y0,y5],[y8,yg,y2,y4u,y0,y5],[y8,yg,y5I,y2,y0,y5],[yg,y6,y2X,y4,y0,y3],[y3p,yg,y6,y2,y0,y3],[y1s,yg,y13,y4,y0,y3],[y2V,yg,y2,y4,y0,y3],[y2J,yg,y2,yc,y0,y3],[y8,y2J,yg,y2,y0,y3],[yg,y2,y8c,y4,y0,y3],[y8d,yg,y2,y4,y0,y3],[y8,yn,yg,y2,y0,y5],[y3q,y6,y7,y4,y0,y3],[y8,y3q,y6,y2,y0,y3],[yg,y6,y7,y4,y0,yf],[y8,yg,y6,y2,y0,yf],[y2i,yg,y6,y2,y0,y3],[yn,yg,y6,y7,y4,y0],[y8,yn,yg,y6,y2,y0],[yg,y6,y5J,y4,y0,y3],[y8,yg,y6,y7,y0,y3],[y8e,yg,y2,y0,y5,y3],[y8,yg,y2,y8f,y0,y3],[y8,y8g,yg,y0,y5,y3],[y8,y8h,yg,y2,y0,y3],[y8,y2Y,yg,y2,y5,y3],[y1i,y1,y6,yv,y0,y3],[ya,y2,yy,y0,y5,y3],[yj,y1,y2,yy,y5,y3],[y1,y6,y7,yy,y0,y5],[ya,y2,yv,y0,y3,yf],[ya,y6,y7,yv,y0,y3],[ya,y6,y2,yy,y0,y3],[yj,y1,y2,yv,y3,yf],[yj,y1,y6,y7,yv,y3],[yj,y1,y6,y2,yy,y3],[y1,y6,y7,yv,y0,yf],[yn,y1,y6,y7,yv,y0],[ye,y1,y6,y7,yv,y3],[y1,y6,y7,yy,y0,y3],[y1,y6,y7,yy,y0],[yW,y1,y6,y7,y0,y3],[ye,y1,y7,y2,yy,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4:LN true stop_T 5 stop_d_5_4:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 40 89 [0xb4b40fd186090019955fd1875fd187f305f30fd1885fd188f315f319f32fa9f30fa9fa99e0f319f329e0b3f32]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5:List (List Nat):=[[ye,y1,y2,yy,y5,y3],[y1,y1c,yy,y0,y3],[y1,y1q,y2,yy,y0,y5],[ya,y2,y4,y0,yB,yf],[ya,y6,y7,y4,y0,yB],[yj,y1,y2,y4,yB,yf],[yj,y1,y6,y7,y4,yB],[y8,y1,y6,y7,y0,yB],[ye,y1,y6,y7,y4,yB],[yW,y1,y6,y7,y0,yB],[y8,y2q,y2,y0,y5,y3],[y2q,y2,y4,y0,y3,yf],[y2q,y6,y7,y4,y0,y3],[y8,y2q,y6,y2,y0,y3],[yo,y8,ya,y2,y0,yf],[yo,y8,yj,y1,y2,yf],[y1,y6,y7,y4,y0,y5K],[y8i,y1,y2,yG,y0,y5],[y8j,y1,y2,yG,y0,y5],[y8k,y1,y2,yG,y0,y5],[y8,ya,y2,y1a,y0,y5],[y2S,ya,y2,y1a,y0,y5],[ya,y2,y4l,y0,y5,y3],[y4m,ya,y2,y0,y5,y3],[y1,y2,yq,y1r,y0,y5],[y1f,y6,y7,yc,y0,y5],[y1,y6,y7,y1d,y0,y5],[y6,y7,y8l,y4,y0,y3],[y6,y7,y1z,y1h,y0,y3],[y7,y1z,y4,y0,y2F,y3],[y6,y7,y1z,yC,y0,y3],[yl,ye,y6,y7,y1z,y4],[y1,y2,y2Z,y4,y0,yf],[y8,y1,y2,y1m,y0,yf],[y30,y1,y2,y4,y0,yf],[y5L,y1,y2,y1g,y4,y0],[ya,y19,yx,y4,y0,y3],[ya,y2,y4,y3r,y0,yf],[ya,y6,y7,y4,y3r,y0],[ya,y2,y29,y0,y3,yf],[ya,y6,y7,y29,y0,y3],[ya,y2,y1a,y4,y0,yf],[ya,y6,y7,y1a,y4,y0],[y8,ya,y6,y2,y1a,y0],[ya,y2,y1a,yU,y4,y0],[ya,y6,y4p,y1a,y4,y0],[y2S,ya,y6,y2,y1a,y0],[y1e,y2,y1g,y4,y0,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5:LN true stop_T 5 stop_d_5_5:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 63 54 [0xb3faaf3cf1699f72fd1d7b4b499b4e05fd18b5fd18bc1fd18c5fd18c00fd18ef54fd18efd18df5405f54050fd1aefd1aef71f71fd1b4f73fd1b5f7335fd190fd,0x1903fd1915fd191f06fd1925fd192c1f14fd192f74fd192f06f740]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6:List (List Nat):=[[y8,y1e,ya,y2,y0,yf],[y1e,ya,y2,y4,yb,yf],[ya,y6,y5G,y4,y0,y3],[y3s,ya,y2,y0,y3,yf],[y8,ya,y2,y0,y22,yf],[ya,y2,y4,y0,y3t,yf],[y3s,ya,y6,y7,y0,y3],[ya,y6,y7,yc,y0,y22],[ya,y6,y7,y4,y0,y3t],[ya,y6,y2,y4l,y0,y3],[y4m,ya,y6,y2,y0,y3],[ya,y2,y4,y0,y4v,yf],[y23,y8,ya,y2,y0,yf],[y23,ya,y2,y4,yb,yf],[y2,y1m,y1g,y4,y0,yf],[ya,y2,y2Z,y4,y0,yf],[y8,ya,y2,y1m,y0,yf],[ya,y6,y7,y1m,yc,y0],[y20,y6,y7,y3u,y4,y0],[y20,ya,y7,yx,y4,y0],[y30,ya,y2,y4,y0,yf],[ya,y5L,y2,y1g,y4,y0],[ya,ye,y2,y4,y0,yf],[y3v,y2,y4,y0,y3,yf],[y2,y3w,y4,y0,y3,yf],[ya,y2,y4,y0,yE,yf],[ya,yH,y4,y0,y3,yf],[y8,ya,y2,y3j,y0],[ya,y2,y4,y0,y3x,yf],[yw,ya,y2,y4,y0,yf],[y4w,ya,y2,y4,yb,y0],[ya,y6,y2,y3i,y4,y3],[y8m,ya,y6,y7,y0,y3],[ya,y6,y7,y3i,y4,y3],[y5x,ya,y6,y7,y4,y3],[ya,y6,y7,y3u,yc,y0],[ya,y6,y4x,y7,yc,y0],[ya,yx,y4,yR,y0,y3],[yA,ya,yx,y4,y0,y3],[ya,yk,yx,y4,y0,y3],[ya,yx,y4,y0,yL,y3],[yM,ya,yx,y4,y0,y3],[ya,ye,yx,y4,y0,y3],[ya,y7,yx,yc,y0],[yl,ya,y7,yx,y4,y0],[ya,yk,y6,y7,yc,y0],[ya,y6,y7,yc,y0,yL],[y4n,y6,y7,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6:LN true stop_T 5 stop_d_5_6:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 92 94 [0x5fd1a000f140f17f0645fd19350fd1945fabfd193c1f3dfd194c1fabf3d0f550e055fd1955fd1965fd197fac50e15005050c10f550f560fad0e0c1faef56fad,0xc10fd1a2fd1a1fd1a1f57f750f580f76f770faff780fd1a20c100fd1a1fd1a1f57f78fd1a1e1faffd1a23f57f75fb0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7:List (List Nat):=[[ya,y6,y7,y1h,y0,y3],[yM,ya,y6,y7,yc,y0],[ya,y6,y7,yC,y0,y3],[ya,ye,y6,y7,yc,y0],[yl,ya,ye,y6,y7,y4],[y3v,y6,y7,y4,y0,y3],[y6,y7,y3w,y4,y0,y3],[ya,y6,y7,y4,y0,yE],[ya,y6,y2s,y4,y0,y3],[ya,y1P,y6,y4,y0,y3],[ya,y6,y7,y4,yq,y0],[ya,y2,y4,y0,y4y,y3],[ya,y1i,y6,y4,y0,y3],[ya,y2,y4,y1R,y0,y3],[yA,y1,yx,y12,y0,y3],[y1,y7,yx,y4,y1r,y0],[yA,y1,y6,y7,y1r,y0],[y1,y1P,y6,y12,y0,y3],[y1,y6,y7,yq,y12,y0],[yi,y1,y6,y7,y1r,y0],[y1,y6,y8n,y4,y0,y3],[y1,y6,y7,y4,y21,y0],[y8o,y1,yH,y6,y0,y3],[y1i,y1,y6,y12,y0,y3],[y1,yH,y6,y1r,y0,y3],[y1,y6,y2,yq,y1r,y0],[y1,y2,y4,y21,y1R,y0],[y1,y6,y4k,y4,y21,y0],[y1,y2,y1k,y4,y1r,y0],[y4z,y1,y6,y7,y4,y0],[y8,y4z,y1,y6,y2,y0],[y1,yk,y6,y7,yc,y1T],[y1,y6,y7,y8p,y0,y3],[y5M,y1,y6,y7,yc,y0],[y1i,y1,y6,y4,y1T,y3],[y8,y24,y1,y2,y0,yf],[y24,y1,y2,y4,yb,yf],[y31,y2,y4,y0,y3,yf],[y31,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y4A,y0],[y1,y7,y1n,y1k,y4,y0],[y1,y2,y1n,y1k,yc,y0],[y1,y7,yx,y1n,y4,y0],[yj,y1,y2,y4,yE,yf],[yj,y1,yH,y4,y3,yf],[y8,yj,y1,y2,y3j,y0],[yw,yj,y1,y2,y4,yf],[y4w,yj,y1,y2,y4,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7:LN true stop_T 5 stop_d_5_7:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 58 30 [0xf58f30fb0fd1a2fd1a23f30c1f77dbf79dbf78fd195fd1b6fd196fd1b7fd19734035fac05f7af7a0f7af3e3f3e31fd1b8fd1b8f3e1f3efd1985fd1980f106b30,0xfd1995fd199fd1b6e0fd19bf595e0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8:List (List Nat):=[[y1,y6,y7,yc,y0,y3y],[yl,y1,y6,y7,y4,y3y],[y1,y6,y7,y8q,y0,y3],[y3z,y1,y6,y7,yc,y0],[yl,y3z,y1,y6,y7,y4],[yj,y1,yk,yx,y4,y3],[yM,yj,y1,yx,y4,y3],[yj,y1,y7,yx,yc,y0],[yl,yj,y1,y7,yx,y4],[yj,y1,yk,y6,y7,yc],[yj,y1,y6,y7,y1h,y3],[yM,yj,y1,y6,y7,yc],[yj,y1,y6,y7,y4,yE],[yj,y1,y1P,y6,y4,y3],[yj,y1,y6,y7,y4,yq],[yj,y1i,y1,y6,y4,y3],[y8r,y1,y6,y7,y4,y0],[y8s,y1,y6,y7,y4,y0],[y1f,y6,y7,y4,y0,yf],[y1,y6,y7,y1h,y0,yf],[y1,y6,y7,y4,y0,y8t],[y1,y6,y7,yC,y0,yf],[yt,y6,y7,y4,y0,yf],[y1,y6,y7,y4,y0,y5N],[y1i,y1,y6,y4,y0,yf],[y8u,y1,y6,y4,y0,y3],[yn,y1,yx,y4,yR,y0],[yA,yn,y1,yx,y4,y0],[yn,y1,yk,yx,y4,y0],[ye,yn,y1,yx,y4,y0],[yn,y1f,y6,y7,y4,y0],[yn,y1,y6,y7,y1h,y0],[yn,y1,y6,y7,yC,y0],[y4B,y1,y6,y7,y4,y0],[yn,yt,y6,y7,y4,y0],[yn,y1i,y1,y6,y4,y0],[y1,y6,y7,y18,y0,y3],[y1,y6,y15,yC,y0,y3],[y1,y6,y7,yC,y0,y3],[y1,yk,y6,yx,yc,y0],[y4C,y1,yx,y4,y0,y3],[y1f,y6,yx,y4,y0,y3],[y1,y6,yx,y1h,y0,y3],[y1,y6,yx,y4,y0,yB],[y1,y6,yx,yC,y0,y3],[ye,y1,y6,yx,yc,y0],[y1,y5O,y6,y7,yc,y0],[y1,y7,yx,y1k,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8:LN true stop_T 5 stop_d_5_8:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 41 110 [0x6f5a6f3ffb1fd1f00f3f0f3ffb1f313f310fd19bf599e0fd0d19e0facf59fd1f1fd1f19e0f57f3f0f58fb1f76fd1f0f77fd1f10fb2f78]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9:List (List Nat):=[[y1,y1P,y6,yR,y0,y3],[y1,y6,y7,yq,yR,y0],[yi,y1,y6,y7,yR,y1B],[y1j,y6,y7,y4,yR,y0],[yl,y1,y6,y7,y4,y1G],[yA,yt,y6,y7,y0,y3],[yA,y1,y6,y7,y0,yE],[yA,y1j,y6,y7,y4,y0],[ye,y1,yk,y6,y7,yc],[y1Q,y1,y6,y7,y4,y3],[y1,yk,y6,y7,yc,yL],[y4C,y1,y6,y7,yc,y0],[y1,y6,y7,yc,yb,yL],[y4g,y6,y7,y4,y0,y3],[y1f,y6,y7,yc,y0,y3],[y1f,y6,y7,yc,y0],[y8,y1f,y6,y7,y0,y3],[ye,y1,y6,y7,y1h,y3],[yM,ye,y1,y6,y7,yc],[y1,y6,y7,yc,y0,y2F],[yl,y1,y6,y7,y4,y2F],[y8v,y1,y6,y7,y4,y0],[y1,y6,y7,yG,yC,y0],[yl,ye,y1,y6,y7,yC],[y5P,y1,y6,y7,yC,y0],[yl,ye,y1,y2n,y6,y7],[ye,y1,y6,y7,y4,yE],[ye,y1,y6,y7,y4,yq],[y1,y6,y7,y1d,y0,y3],[ye,y1,y6,y7,yc,yb],[yl,ye,y1,y6,y7,yc],[ye,y1,y6,y7,y1d,y0],[y1,y6,y7,y1d,y0],[yl,y8,ye,y1,y6,y7],[ye,y2G,y1,y6,y7,y4],[y6,y7,y2K,y4,y0,y3],[yt,y6,y5Q,y4,y0,y3],[y5R,yt,y6,y4,y0,y3],[y8,yt,y6,y7,y0,y3],[y8,y1,y6,y7,y0,yE],[y1,y6,y7,y4,y0,y4y],[yz,y1,y6,y7,y0,yE],[y8w,y1,y6,y4,y0,y3],[y8,y1,y6,y2s,y0,y3],[y3A,y6,y7,y4,y0,y3],[y8,y1,y1P,y6,y0,y3],[y1,y7,y4,y1R,y0,y3],[y8,y1,y6,y7,yq,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9:LN true stop_T 5 stop_d_5_9:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 58 127 [0x99f7b6f7b996b30f33f40f400f060f06e3f32f40f32b3fd1b4f73fd1b4f7c6e0f5bb3f5b0b30f33fd182f79fb2fd1aef33b3b3f5c0f7cfd1b910990099b2900]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10:List (List Nat):=[[y1,y6,y7,y4,y1R,y0],[yi,y1j,y6,y7,y4],[y8,y1t,y6,y7,y0,y3],[y8,y1,y7,y5S,y0,y3],[y8,y1C,y1,y6,y7,y0],[y1,y6,y7,y4D,y4,y0],[y1,y6,y7,y8x,y4,y0],[y8,y1i,y1,y6,y0,y3],[y2L,y6,y2K,y4,y0,y3],[y8,y2L,yt,y6,y0,y3],[yt,y6,y5T,y4,y0,y3],[yt,y2,y8y,y4,y0,y3],[y1,yQ,y6,y0,yE,y3],[yW,y1i,y1,y6,y0,y3],[y1,yH,y6,y5U,y0,y3],[y1,y1c,y4,y1R,y0,y3],[y4o,y1,y2,y1R,y0,y3],[y8,y1,y2,y1R,y0,y3],[y8,y1,y2,y1R,y0],[y5V,y6,y1K,y4,y0,y3],[y16,y1,yQ,y6,y0,y3],[y8,y3B,y1,y6,y0,y3],[y8,y3B,y1t,y6,y0,y3],[y8,y32,y1,y6,y0,y3],[y8,y2b,y1,y2,y1k,y0],[y1,y2,y1k,y4,y21,y0],[y8z,yt,y2,y4,y0,y3],[yi,y1j,y7,y2,yR,y5],[y1,y2,y4,y8A,y5,y3],[yw,ye,y1,y7,yc,y5],[y1,yk,y7,y2,y1d,y5],[y1Q,y1,y7,y2,yc,y5],[y1Q,y1,y2,y8B,y5,y3],[y1Q,y1,y8C,y2,y5,y3],[y1Q,y1,y2,yc,y5,y3],[y8,y1Q,y1,y2,y5,y3],[y5W,y1,y2,yc,y0,y5],[y1,y3C,y2,yc,yL,y5],[ye,y1,y1S,y7,yc,y5],[y1Q,y1,y2,yC,y5,y3],[y1Q,y1,y2n,y2,y5,y3],[y5X,y1,y2,yc,y0,y5],[y2G,y1,y7,y2,yC,y5],[y1,y7,y2,y1d,yb,y5],[y1E,y1,y7,y2,y1d,y5],[y2G,y1,y2,yC,y5,y3],[y1E,y1,y2,y1d,y5,y3],[y1,yQ,y7,y0,yE,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10:LN true stop_T 5 stop_d_5_10:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 47 96 [0x110c4c40c4c4f7bc4940409b299f5dfb3f7d5f5d095f7efb39b2f53f7bfb4fb4f33b3f40b3b3f7cfb4f5bfd1fef5cb3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11:List (List Nat):=[[y8,y3A,y2,y0,y5,y3],[y2c,yt,y8D,y4,y0,y3],[y8E,yt,y2,y4,y0,y3],[y8,y1,y1c,yq,y0],[y4i,y1c,y4,yq,y0,y3],[y1,y1c,yq,y8F,y0,y3],[y8G,y1,y1c,y4,y0,y3],[y4j,y1,y1c,y4,yq,y3],[y1,y4k,y1c,y4,yq,y0],[y3D,y1,y2,y5y,y0,y5],[y1,y2,y1d,yb,y5,y3],[y8H,y1,y2,y4,y5,y3],[yz,y8,y1,y1c,yq,y0],[y8,y8I,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11:LN true stop_T 5 stop_d_5_11:=lSF (nl:=73) (nx:=stop_x_4) (dH stop_P 25 48 [0xe2fb50e1fb399fb69e10fb5090fd2010fb70e0fb6f7d0e2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11))))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa (LNa (LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2)) (LNa stop_l_5_3 (LNa stop_l_5_4 stop_l_5_5))) (LNa (LNa stop_l_5_6 (LNa stop_l_5_7 stop_l_5_8)) (LNa stop_l_5_9 (LNa stop_l_5_10 stop_l_5_11))))
def stop_x_5:=t16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5:542=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[yp,y5Y,y1,y4,y0,y5,y3],[yp,y1w,y1,y4,y0,y5,y3],[y3k,y1x,y1,y2,y4,y0,y3],[y1w,y1,y2,y4,y0,y5z,y3],[y1w,y3k,y1,y2,y4,y0,y3],[y8,y1w,y1,y2,y0,y5,y3],[y8,y1w,y1,y2,y0,y5],[y1w,y1,y2,y4,y0,yN,y5],[yO,y1w,y1,y2,y4,y0,y5],[y8J,y1,y2,y4,y0,y5,y3],[y8,yJ,y19,y2,y0,y5,y3],[y8,y8K,y1,y2,y0,y5,y3],[y8,yY,y1,yQ,y0,y5,y3],[y8,y5Z,y1,y2,y0,y5,y3],[y8,yY,y1t,y2,y0,y5,y3],[y8,yY,y1,y2,y0,y4E,y3],[y1u,y8,yY,y1,y2,y0,y5],[y8,y60,y1,y2,y0,y5,y3],[y8,y61,y1,y2,y0,y5,y3],[y8,yY,y1,y2,y25,y0,y3],[y1,y2,y8L,y0,y5,y3],[y8M,y1,y2,y4,y0,y5,y3],[y1,y2,y8N,y0,y5,y3],[yp,y9,y1v,y4,y0,y5,y3],[y1s,y9,y2,y4,y0,y5,y3],[y9,y2,y1v,y4,y0,y5,y14],[yd,y9,y2,y1v,y4,y0,y5],[y9,y2,y4F,y1v,y4,y5,y3],[y8,y9,y2,y1v,y0,y5,y3],[y9,y2,y1v,y4,yb,y5,y3],[y1,y2,y1v,y62,y0,y5,y3],[y1,y2,y62,y0,y5,y3],[y8O,y1,y2,y1v,y4,y0,y5],[y1u,y1,y2,y1v,y4,y0,y5],[y8,yK,yp,y9,y0,y5,y3],[yK,yp,y9,y4,yb,y5,y3],[y9,y2,y8P,y4,y0,y5,y3],[y8,yK,y9,y2,y0,y5,y14],[y2r,yK,y9,y2,y0,y5,y3],[yK,y9,y2,y4,yb,y5,y14],[yK,yT,y9,y2,y4,y0,y3],[y8,yK,yd,y9,y2,y0,y5],[yK,yd,y9,y2,y4,yb,y5],[yz,y8,yK,y9,y2,y5,y3],[y8,yK,y9,y2,yb,y5,y3],[y63,y9,y2,y4,y0,y5,y3],[yK,y4G,y2,y4,y0,y5,y3],[yK,y9,y2,yS,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 56 114 [0xf2c2f2c3f50f100fd1bd0300f10fd1bdf41f41020332e144b4e234492d319e1fd102fd102b3fd0eb165b36e1aafd1befd0effd0f1f6ff3990a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[yK,y9,y2,y4,y2o,y5,y3],[y8,y5A,y1,y2,y0,y5,y3],[y8,yK,y1,yQ,y0,y5,y3],[y2M,y8,yK,y2,y0,y5,y3],[y1u,y8,yK,y1,y2,y0,y5],[y8Q,y1,y2,y0,y5,y3],[y1,y2,y8R,y4,y0,y5,y3],[y1,y2,y8S,y4,y0,y5,y3],[y1x,yT,y1,y2,y4,y0,y3],[y1,y2,yP,y4,y0,y5,y3],[y10,y9,y1,y6,y4,y0,y3],[yp,y4H,y1,y4,y0,y5,y3],[yp,y1,y6,y4,y0,y3,y14],[yp,y1,y7,y4,y0,y5,y14],[yp,y1,y2X,y4,y0,y5,y3],[y8,yp,y1,y2,y0,y5,y14],[y2r,yp,y1,y2,y0,y5,y3],[yp,y1A,y1,y4,y0,y5,y3],[yp,yT,y1,y2,y4,y0,y3],[yp,yd,y1,y6,y4,y0,y3],[yp,yd,y1,y7,y4,y0,y5],[y8,yp,yd,y1,y2,y0,y5],[yp,y1,y6,yZ,y4,y0,y3],[y8,yp,y9,y1,y6,y0,y3],[yp,y9,y1,y6,y4,yb,y3],[y64,yg,y2,y4,y0,y5,y3],[y10,yg,y2,y4,y0,y5,y3],[yp,yg,y6,y4,y0,y5,y3],[yp,yg,y6,y4,y0,y3],[yp,yg,y7,y4,y0,y5,y3],[y8,yp,yg,y2,y0,y5,y3],[yp,y1,y2H,y2,y4,y0,y3],[y10,yp,y1,y6,y4,y0,y3],[y10,y1f,y2,y4,y0,y5,y3],[y10,y1A,y1,y4,y0,y5,y3],[y10,y1,y2,y4,y0,y8T,y3],[y10,y1,y2H,y2,y4,y0,y3],[y10,y1,y6,y4,y0,y5,y3],[y10,y1,y6,y4,y0,y3],[y8,y10,y1,y2,y0,y5,y3],[yp,y1,y2,y5B,y0,y5,y3],[y65,yp,y1,y6,y4,y0,y3],[y1,y2U,y6,y4,y0,y5,y3],[y1,y2U,y6,y4,y0,y3],[y8,y1,y2U,y2,y0,y5,y3],[yn,yp,y1,y4,y0,y5,y3],[y8,yp,y1,y6,y0,y5,y3],[ya,yp,y6,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 154 43 [0xaf6f5f395032e092a5b4102e0f2d2f2d04e0bcbc1f14d3f26701d3d3af14af26af07fd0eff07bcbc4f3af07f7001fd0f1f70440476f14f7070b4f51f15b4b411,0x4b4f154fd0664d3f1a4d3f1af51f0771f21f07f154b4f2ef3bb4f160b43f17f2e0f1600bcf3bf170e0f1644bcf20bcbcfd170f2fa03f2faf52bcbc1f52d3170b,0xe4004bcfd171f53f531f3000f304e0740f204f42f31]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[yj,yp,y1,y6,y4,y0,y3],[yp,y1,y6,y4,y0,y3,yf],[yn,yp,y1,y6,y4,y0,y3],[y8,yp,y1,y6,y0,y3],[yp,y1,y6,y4,yb,y0,y3],[yV,yp,y1,y6,y4,y0,y3],[yJ,yp,y7,y4,y0,y5,y3],[y8,yp,y1,y7,y0,y5,y3],[yp,y1,y15,y4,y0,y5,y3],[yp,y1,y2,y11,y0,y5,y3],[y8U,y1,y2,y4,y0,y5,y3],[yp,y1,y1q,y4,y0,y5,y3],[yp,y1,y2,yS,y0,y5,y3],[yd,y66,y1,y2,y4,y0,y5],[y8,y1L,yd,y1,y2,y0,y5],[y1L,y9,y1,y2,yv,y5,y3],[y3l,y1,y2,y4,y0,y5],[yT,y17,y1,y2,y4,y0,y3],[yd,y17,y1,y2,y4,y0,y1X],[yd,yT,y17,y1,y2,y4,y0],[y2j,y1,y6,y4,y0,y5,y3],[y2j,y1,y6,y4,y0,y3],[y2j,y1,y7,y4,y0,y5,y3],[y8,y2j,y1,y2,y0,y5,y3],[y67,yd,y1,y2,y4,y0,y5],[y1,y2,y68,y4,y0,y5,y3],[y1,y6,y2,y68,y4,y0,y3],[y17,y1,y6,y7,y4,y0,y3],[y8,y17,y1,y6,y2,y0,y3],[y9,y1,y2,yv,y5,y3,y14],[y9,y1,y2,y4,yB,y5,y14],[yo,y8,y9,y1,y2,y5,y14],[yo,y2r,y9,y1,y2,y5,y3],[y9,y1,y6,y7,y4,y0,y14],[y9,y1,y6,y2X,y4,y0,y3],[y8,y9,y1,y6,y2,y0,y14],[y2r,y9,y1,y6,y2,y0,y3],[y9,y1,y6,y2,y4,yb,y14],[yw,y9,y1,y2,y4,y5,y14],[yd,y1,y3m,y4,y0,y5],[yd,y1,y2,y3n,y0,y5],[yd,y1,y2,y4,y0,y69],[yd,y3l,y1,y2,y4,y0,y5],[y4I,yd,yT,y1,y2,y4,y0],[yd,y9,yh,y2,y4,y0,y1X],[yd,y9,y1,y13,y4,y0,y3],[y8,yd,y9,y1,y2,y0,y1X],[yd,y9,y1,y2,y4,yb,y1X]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 127 16 [0xf214f32d3faa00f3cd3e0f1a00f2ff53b7f31f32f3c47f72d3fd0e5fd0e500af72a3f07f07af07f070fd1d7440f540e2bc4be4fd172f73fd172fd173f73fd17,0x3140101bcbcfd1746f73f7444bd2fab2e0020bc1c11fb8bc4fd0ecf14f74fd0edf26fd0ee20f3d440f55440d9d900facd9facd9f3df550f560b40e0f540f56fa,0xdfae0b40fadb4fae]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[yd,yT,y9,yh,y2,y4,y0],[y8,yd,yT,y9,y1,y2,y0],[yd,yT,y9,y1,y2,y4,yb],[y2V,y9,y1,y2,y4,y0,y3],[yT,y9,yh,y2,y4,y0,y3],[yT,y9,y1,ym,y2,y4,y3],[yo,yT,y9,y1,y2,y4,y3],[y8,yT,y9,y1,y2,y0,y3],[yT,y9,y1,y2,y4,yb,y3],[y8,yd,y9,yh,y2,y0,y5],[yd,y9,yh,y2,y4,yb,y5],[yd,y9,y1,y2,yv,y5,y3],[yd,y9,y1,y2,y4,yB,y5],[yo,y8,yd,y9,y1,y2,y5],[y9,y1,y2,yU,y4,y0,y3],[yd,y9,y1,y6,y7,y4,y0],[y8,yd,y9,y1,y6,y2,y0],[yd,y9,y1,y6,y2,y4,yb],[y3o,y9,y1,y2,y4,y0,y3],[yr,y8,yd,y9,y1,y2,y0],[yr,yd,y9,y1,y2,y4,yb],[yw,yd,y9,y1,y2,y4,y5],[yd,y1,y2H,y2,y4,y0,y3],[y10,y1,y2,y4,y0,y1X,y3],[y10,yT,y1,y2,y4,y0,y3],[y10,yd,y1,y6,y4,y0,y3],[y8,y10,yd,y1,y2,y0,y5],[y1A,y1,y2,y4,y0,y1X,y3],[y1A,yT,y1,y2,y4,y0,y3],[yd,y2I,y1,y2,y4,y0,y3],[yd,y1A,y1,y7,y4,y0,y5],[y8,yd,y1A,y1,y2,y0,y5],[y2I,y1A,y1,y2,y4,y0,y3],[y8V,y1A,y1,y2,y4,y0,y3],[y1A,y1,y7,y4,y0,y5,y3],[y8,y1A,y1,y2,y0,y5,y3],[yd,yT,y1,y2,y4,y0,y3],[y8,y6a,yd,y1,y2,y0,y5],[yd,y1,y13,y2,y4,y0,y3],[yd,y1,y13,y4,y0,y3],[yd,y1,y7,y2,y4,y0,y1X],[y8,yd,y1,y2,y0,y1X],[yd,y1,y2,y4,yb,y0,y1X],[y8,yd,yT,y1,y2,y0,y5],[y2V,yd,y1,y2,y4,y0,y3],[yd,yT,y1,y7,y2,y4,y0],[y1b,yd,yT,y1,y2,y4,y0],[y8,yd,yT,y1,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 136 61 [0xe1f570fd175fd1750e21bdfd0f5f5742fd0f7220f6ef3a0f75f580110f75f41f70f580200f760b4ddf17f77fd0eff16104f78f16fb00fd0f10f76fb030f7930,0xf7af3ef16fd0def59f5af59f5a00f7af163f7933fd1763020f3ff3ff6e3f17f6ef6ef79fb10fd1f00e1f17fd1f1f6efb20e5f5400f7b00f330e2f40f7c0f6efb,0x10e5fd177fd17700f3f0fd1f00f400e0f7c0e0fd0def7af5bfd0def59f5c0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[y8,yd,yT,y1,y2,y0],[yd,yT,y1,y2,y4,yb,y0],[yV,yd,yT,y1,y2,y4,y0],[y1,y2,yU,y4,y0,y5,y3],[y2W,y1,y2,y4,y0,y5,y3],[ya,yd,y2,y4,y0,y5,y3],[yd,y1,y6,y7,y4,y0,y5],[y8,yd,y1,y6,y2,y0,y5],[yd,y1,y2,yU,y4,y0,y3],[y1,y6,y2,yU,y4,y0,y3],[y1,y2,yU,y4,y0,y3],[y2W,y1,y6,y2,y4,y0,y3],[ya,yd,y6,y2,y4,y0,y3],[yd,y1,y6,y7,y4,y0,y3],[yd,y1,y6,y7,y4,y0],[y8,yd,y1,y6,y2,y0,y3],[y8,yd,y1,y6,y2,y0],[yd,y1,y6,y2,y4,yb,y0],[yV,yd,y1,y6,y2,y4,y0],[yd,y3o,y1,y2,y4,y0,y3],[y3o,y1,y2,y4,y0,y3],[yr,y8,yd,y1,y2,y0],[yr,yd,y1,y2,y4,yb,y0],[yJ,yd,y2,y4,y0,y5,y3],[y8,yd,y1,y7,y2,y0,y5],[yJ,yd,y7,y2,y4,y0,y5],[yd,y1,y2,y1l,y0,y5],[y8,yd,y16,y2,y0,y5],[yw,yd,y1,y2,y4,y0,y5],[yd,y1,y15,y2,y4,y0,y5],[yd,y1,y2,y11,y0,y5],[yd,y8W,y1,y2,y4,y0,y5],[yd,y1,y1q,y2,y4,y0,y5],[yd,y1,y2,yS,y0,y5],[y9,yh,yk,y2,y4,y5,y3],[y8,y9,yh,ym,y2,y5,y3],[y9,yh,y2,yv,y5,y3],[y9,yh,y2,y4,yB,y5,y3],[yo,y8,y9,yh,y2,y5,y3],[yh,y2,yZ,y4,y0,y5,y3],[y9,yh,y6,y7,y4,y0,y5],[yh,y6,y2,yZ,y4,y0,y3],[y9,y6,y2,y2k,y4,y0,y3],[y9,yh,y6,y7,y4,y0,y3],[y9,yh,y6,y7,y4,y0],[y8,y9,yh,y6,y2,y0,y3],[y9,yh,y6,y2,y4,yb,y3],[yh,y2,yP,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 231 36 [0xfd175f5d00f5af5b0fb3002102f7dd901f7e03fb4f7df7e0fb40f78f6e30fd1fefb5fd146fb6d901fd201054fb70fd1f100f6ef6efd203f6ef6efd178fd204,0xfd205d9fd178e0fd206fd207fb9fd209fd17801fbafbbfb63f207f7ffd20dfd2033bcbcfd179fd20efd179fd179fd1fefd201fbaf59110e01bcf7fbcfbcfd206,0x3f2f6fd20ef4100fd163fbdfb5fb7fd207fbbf5afb0f41f41fd20d00fb90fbefd212fd2090fd21333fd0defd0de00fd21300f410e320fd20efbc0e0f5cf41e12,0x20f5dfbd02fbe0fb300fd2120d9d90d9d900114e294bd4e1fd214f800f80f8000fd2160fd21640fd21740fbf0fd2190c1fc0fc14e0101fd21744fd21c4e1fbf4,0x11490110f8144c10fc000fc1fd2190fc2fc3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[y8,y9,yh,y7,y2,y0,y5],[y9,yh,y7,y2,y4,yb,y5],[yh,y7,y2,yP,y4,y0,y5],[y9,yh,yk,y7,y2,y4,y5],[yw,y9,yh,y2,y4,y5,y3],[y8,y2t,y9,y1,y2,y5,y3],[y4J,y9,y2,yv,y5,y3],[y9,y1,y2,y6b,yv,y5,y3],[y9,y1,y2,yy,yv,y5,y3],[y9,y1,y2,yy,y5,y3],[y6c,y9,y1,y2,yv,y5,y3],[yW,y9,y1,y2,y5,y3],[y9,y1,y2,yv,yN,y5,y3],[yO,y9,y1,y2,yv,y5,y3],[y9,y2l,y2,y4,yB,y5,y3],[yW,y9,y1,y2,yB,y5,y3],[y8,y9,y1,y2,yB,y5,y3],[yo,y8,y16,y9,y2,y5,y3],[y6d,y9,y1,y2,y4,y5,y3],[yo,y9,y1,y2,yS,y5,y3],[y1,y7,yZ,y4,y0,y5,y3],[y1,y2,y6e,y4,y0,y5,y3],[y8,y1,y2,yZ,y0,y5,y3],[y1,y2,yZ,y4,yb,y5,y3],[yl,y1,y2,yZ,y4,y5,y3],[y1,y2,y29,y0,y5,y3],[y1,y2,y1a,y4,y0,y5,y3],[y1,y2,y1a,y4,y0,y5],[y9,y2,y1g,y4,y0,y5,y3],[y8,ya,y9,y2,y0,y5,y3],[ya,y9,y2,y4,yb,y5,y3],[y8,yn,y9,y1,y2,y0,y5],[yn,y9,y1,y2,y4,yb,y5],[y1,y6,yP,y4,y0,y5,y3],[yl,y9,y1,y6,y7,y4,y5],[ya,y2,yZ,y4,y0,y3],[yj,y1,y2,yZ,y4,y0,y3],[yn,y1,y2,yZ,y4,y0,y3],[y1,y6,y7,yZ,y4,y0,y3],[y1,y6,y2,y6e,y4,y0,y3],[y8,y1,y6,y2,yZ,y0,y3],[y1,y6,y2,yZ,y4,yb,y3],[yl,y1,y6,y2,yZ,y4,y3],[y1,y6,y2,y29,y0,y3],[y1,y6,y2,y1a,y4,y0,y3],[y1,y6,y2,y1a,y4,y0],[y1e,y1,y2,y4,y0,y3,yf],[y1e,y1,y6,y7,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 233 87 [0xfc20fc0fc30f82fc1fc4fd21c00fc41f82f810f83f82fd1171e1424fd2234e392fd224249e0fd0f5fd225299fd226fc5fc59e0fd214fc6fa9e1fd227fd22822,0xfd229fd22abd4f842e0f842a22b3b3f80fd120f85f85fd229bd42fd22cfd22a0fd22dfd22efd22ffd22efd120fd12002fd2300202fd2161fd17afc7fd17a033f,0x7efc72244f0a2fd17b5020fd17c2fd17dd9d94fd17c2fd17dd9043b700fb403f7efd144f30030fc7074e0fd2324e0fd17e44fc84004fd0fcfd0fcfd234f864e1,0xf43f87f88fc80fd217f43fd0fdfd0fd0fbafd17af5efd17a10fd2340f87600fbbf86f884f5e5e24fc95fd23b4f065f3efd23cd901fd23d405fd17cfd23efd17c,0x4fd17dfd17dfd205d9fd23f4fd17cfd2400fc9fd23cf3efd0fef89fcafd2430fd23b00fd23d4fd0fefd17f4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y8,y1e,y1,y6,y2,y0,y3],[y1e,y1,y6,y2,y4,yb,y3],[y9,y6,y2,y1g,y4,y0,y3],[ya,y9,y2,y4,y0,y3,yf],[ya,y9,y6,y7,y4,y0,y3],[y8,ya,y9,y6,y2,y0,y3],[ya,y9,y6,y2,y4,yb,y3],[y4q,y1,y6,y2,y4,y0,y3],[y9,y1,y6,y7,y4,y0,yf],[y8,y9,y1,y6,y2,y0,yf],[y2i,y9,y1,y6,y2,y0,y3],[y9,y1,y6,y2,y4,yb,yf],[y9,y1,y6,y2,y4,y4K,y3],[yn,y9,y1,y6,y7,y4,y0],[y8,yn,y9,y1,y6,y2,y0],[yn,y9,y1,y6,y2,y4,yb],[y4L,y1,y6,y7,y4,y0,y3],[y9,y1,y6,yP,y4,y0,y3],[y1,y6,y7,yP,y4,y0,y3],[y1,y6,yP,y4,y0,y3],[y4M,y1,y6,y7,y4,y0,y3],[y10,y1,y6,y7,y4,y0,y3],[yJ,y9,y6,y7,y4,y0,y3],[y9,y1,yk,y6,y7,y4,y3],[yM,y9,y1,y6,y7,y4,y3],[y8,y9,y1,y6,y7,y0,y3],[y9,y1,y6,y7,y4,yb,y3],[yl,y9,y1,y6,y7,y4,y3],[yl,y9,y1,y6,y7,y4],[y8,y16,y9,y6,y2,y0,y3],[yz,y8,y9,y1,y6,y2,y3],[y1Y,y8,y9,y1,y6,y2,y3],[y8,y9,y1,y6,y2,yb,y3],[yl,y8,y9,y1,y6,y2,y3],[y1H,y9,y6,y2,y4,yb,y3],[y9,y1,y6,y15,y4,y0,y3],[y9,y1,y6,y2,y11,y0,y3],[y1,yk,y2,yP,y4,y5,y3],[yM,y1,y2,yP,y4,y5,y3],[yl,y1,y7,y2,yP,y4,y5],[y8,y1,y2,yP,y0,y5,y3],[y1,y2,yP,y4,yb,y5,y3],[yl,y1,y2,yP,y4,y5,y3],[y1,y7,y2,y4r,y0,y5,y3],[y1,y2,y4r,y0,y5,y3],[yJ,y10,y2,y4,y0,y5,y3],[yJ,y9,yk,y2,y4,y5,y3],[y8,yJ,y9,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 225 114 [0x5600fd23ef890fcafd23237fd2444fd2447faf0bffd245fd24614fc8fd247f203f7fbfc143fd234b7f313fd20dfd245f863fd246f3efd2481fd249fd24a0fd2,0x494c113f89fd159f320fd24afd245fd15bfaafcafd24603fba4f4333fbbf873fd144f3cf88bcbcfd180bc4fd21cfd24bfd24c001f8afd24df8afd247f8afd219,0xf8af8afd24efd24ff8afd24c11f8ae0fd250fd251fd252fd2530f2dfd2540014fd18241034bcf7111fbcc140fd24bf811fd180fd180fd255befd24cbc4f71f71,0xfd250f2f0fd20efc0f8bfd2510fc1fd1741fd25204bcfd179f8b001e3f5e4fd24d4bc4bc449f8c5b7fbdb7fd258fd259f8c00fd25a0e1fd163f8b770fbeb3f72,0xfd212fc44fd24bfd184fd25bfd184fd25cfd25dfd24cfd24dfc2fd25000fd25efc3fd251fd185fd25bfd185fd252fd25efd25464466be0bca]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7:List (List Nat):=[[yJ,y9,y2,y4,yb,y5,y3],[yw,y9,y1,y7,y4,y5,y3],[y9,y1,y1S,y7,y4,y5,y3],[y9,y1,y7,y2,y1h,y5,y3],[yl,y8,y9,y1,y7,y2,y5],[y8X,y4N,y1,y2,y4,y0,y3],[y8,y1,y8Y,y2,y0,y5,y3],[y8,y1,y8Z,y2,y0,y5,y3],[yz,y16,y9,y2,y5,y3],[y8,y9,y1,yQ,y2,y5,y3],[y8,y9,y1,y3E,y2,y5,y3],[yw,y8,y9,y1,y2,y5,y3],[y8,y9,y1,y1S,y2,y5,y3],[y9,y2m,y2,y4,yb,y5,y3],[yw,y9,y2m,y2,y4,y5,y3],[yw,y9,y1,y2,y18,y5,y3],[y9,y1,y2,y18,y5,y3],[y90,y1,y2,y4,y0,y5,y3],[y6f,y9,y1,y2,y4,y5,y3],[y8,y1,y3F,y2,y0,y5,y3],[y1,y33,y2,yS,y0,y5,y3],[y1,y2,y91,y0,y5,y3],[ya,y2,y4,y0,y1I,y5,y3],[yn,y1,y2,y4,y0,y1I,y5],[ya,y6,y2,y4,y0,y1I,y3],[y1,y6,y2,y4,y0,y5H,y3],[y92,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,y0,y1I,yf],[yn,y1,y6,y2,y4,y0,y1I],[y1,y6,y7,y4,y0,y1I,y3],[y8,y1,y6,y2,y0,y1I,y3],[yu,y8,y1,yk,y2,y5,y3],[yu,y1E,y8,y1,y2,y5,y3],[yu,y1,ym,y2,yS,y5,y3],[y1,y2,y4s,y4,y0,y5,y3],[y8,y1,y2,y1F,y0,y5,y3],[yu,y8,ya,y2,y0,y5,y3],[yu,ya,y2,y4,yb,y5,y3],[yu,y8,yn,y1,y2,y0,y5],[yu,yn,y1,y2,y4,yb,y5],[ya,y2,y1F,y4,y0,y3],[y1e,y6,y2,y1F,y4,y0,y3],[y1,y2,y1F,y4,y0,y3,yf],[y1,y6,y7,y1F,y4,y0,y3],[y1,y6,y2,y4s,y4,y0,y3],[y8,y1,y6,y2,y1F,y0,y3],[y1,y6,y2,y1F,y4,yb,y3],[yu,ya,y2,y4,y0,y3,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7:LN true stop_T 6 stop_d_6_7:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 133 53 [0xf82fd173fd25b4fd176fd25c2fd16444fd255fd104fd25ef8b055020e02fd25f2022b3b30e02f8c0fd25f20f39fd25820a0fd260fd16dfd260fd2612a22b3b32,0x2f83fd16df85f852f8422003025b42922033fd2623fd263fd262fd2633fd174190e0330074e3fcb4004f5ff5ffccfcd4fd2670fd1071fd268fd269fcb0fd107f,0xd26a0fd17f101fd26afcc0fd268fcdfd26933fd2633bffd26bf8d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8:List (List Nat):=[[yu,ya,y6,y7,y4,y0,y3],[yu,y8,ya,y6,y2,y0,y3],[yu,ya,y6,y2,y4,yb,y3],[y1,y6,y2,y4,y0,y93,y3],[yu,y1,y6,y7,y4,y0,yf],[yu,y8,y1,y6,y2,y0,yf],[yu,y2i,y1,y6,y2,y0,y3],[yu,y1,y6,y2,y4,yb,yf],[yu,y1,y6,y2,y4,y4K,y3],[yu,yn,y1,y6,y7,y4,y0],[yu,y8,yn,y1,y6,y2,y0],[yu,yn,y1,y6,y2,y4,yb],[y1,y6,y7,y3G,y4,y0,y3],[y1,y3F,y6,y7,y4,y0,y3],[yu,y1,yk,y6,y7,y4,y3],[yu,y8,y1,y6,y7,y0,y3],[yu,y1,y6,y7,y4,yb,y3],[yu,yz,y8,y1,y6,y2,y3],[yu,y8,y1,y6,y2,yb,y3],[y4t,y1,y7,y2,y0,y5,y3],[y4t,y1,y2,y0,y5,y3],[y8,y1,y2,y3G,y0,y5,y3],[y8,y1,y94,y2,y0,y5,y3],[y95,y8,y1,y2,y0,y5,y3],[yu,y8,y1,yQ,y2,y5,y3],[yu,yz,y8,y1,y2,yq,y5],[yu,y1,y2,y18,y5,y3],[y8,yg,y1p,y2,y0,y5,y3],[y1p,y1,y2,yy,y0,y5,y3],[y8,y2l,y1,y2,y0,y5,y3],[y8,yg,yh,y2,y0,y5,y3],[yh,y1,y2,yy,y0,y5,y3],[yW,yh,y1,y2,y0,y5,y3],[yJ,yh,y6,y7,y4,y0,y5],[ya,y2,y2k,y4,y0,y3],[yj,y1,y2,y2k,y4,y0,y3],[y1,y6,y7,y2k,y4,y0],[y1,y6,y2,y96,y4,y0,y3],[y20,y1,y6,y7,y4,y0],[ya,yh,y6,y7,y4,y0],[yj,yh,y1,y6,y7,y4,y0],[yJ,yh,y6,y7,y4,y0,y3],[y8,yh,y1,y6,y7,y0],[yh,y1,y6,y7,y4,yb,y0],[yJ,yh,y6,y7,y4,y0],[yh,y1,y6,y7,yx,y4,y0],[yh,y1,yk,y6,y7,y4,y0],[ye,yh,y1,y6,y7,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8:LN true stop_T 6 stop_d_6_8:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 189 75 [0x3fcb44bfc143fccfd26bfcdf8d1199fd2683fd26bfd269f8d110fd26d011fd18211fd1801fd180b3b39b3fd1741fd26e99fd26d265b3b3006220afd26e022b3b,0x399ae050fd214f80074e40fce0e34e0003fce0fd2700e1fbf030e1ca0e0101b4330e01001133fd15d4e0fcf03e10e04e13fce33774c144fd27200440e0c1f8ec,0x1e00e13060b3030f8efc00e114fc144044044fd2704e0fcf001fd272040104f810740fd2740]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9:List (List Nat):=[[y8,yJ,yh,y7,y2,y0,y5],[yh,y1,y2,yC,y0,y5,y3],[yw,yh,y1,y7,y4,y0,y5],[yh,y1,y7,y2,yC,y0,y5],[yh,y1,y2,y18,y0,y5,y3],[y1,y2,y97,y0,y5,y3],[yg,y2,y26,y0,y5,y3],[y1,y2,y98,y0,y5,y3],[y1t,y2,y26,y0,y5,y3],[y1,y99,y2,y26,y0,y5,y3],[y1,y2,y9a,y0,y5,y3],[y1,y2,y9b,y0,y5,y3],[y1J,y1,yk,y6,y7,y4,y0],[y1J,ye,y1,y6,y7,y4,y0],[y1J,y1,y7,y2,yC,y0,y5],[y1,y2,y18,y0,y5,y3],[yz,y1,y2,yF,y0,y5,y3],[yz,y1,y2,yF,y0,y5],[y1,y2,yq,yF,y0,y5,y3],[y1,y2,yq,yF,y0,y5],[y1E,y1,y2,yF,y0,y5,y3],[y1,y2,yy,yF,y0,y5,y3],[y2a,yi,y1,y2,yF,y5,y3],[yV,yi,y1,y2,yF,y5],[y1E,y1,y2,yF,y0,y5],[y1,y2,yy,yF,y0,y5],[y2a,yi,y1,y2,yF,y5],[y9c,y1,y2,y0,y5,y3],[y1,y2,y2u,yF,y0,y5],[y1,y2,y1G,yF,y0,y5,y3],[y1,y2,yC,yF,y0,y5,y3],[y1,y2,yC,y0,y5,y3],[y9d,y1,y2,y4,yF,y0,y5],[y1,y2,y4O,yF,y0,y5,y3],[y1u,y1,y2,y4,yF,y0,y5],[y1,y2,y11,yF,y0,y5],[y1,y2,yS,yF,y0,y5],[y1,y2,y4,yF,y9e,y0,y5],[yA,y1,y1M,yF,y0,y5],[y1,y2,y1G,yF,y0,y5],[y1,y2,yC,yF,y0,y5],[y1,y2,y4O,yF,y0,y5],[y1,y2,y4,yF,y0,y9f,y5],[y9g,y1,y2,y4,yF,y0,y5],[y8,y1,y2,y4P,y0,y5,y3],[y8,y1,y2,y4P,y0,y5],[yl,y1,y2,y4,y1G,y5,y3],[yA,yt,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9:LN true stop_T 6 stop_d_6_9:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 233 89 [0xf8ef82b3fd274f834466449b724e092024e1002524e0924e4992bcb211c71fd2750fd0d6fd2752a5b4292299a02e0b2e029002b3e1290299fd0f4fd0f49e2220,0x9969e0fd27699b3029fd277011fd2772fd27622660e1122112b2292e0b3e12fd104e09e3229e069e1fd2789552266224e0112e0fd2781100b3e30602026b32b3,0x665b36e51025002e000225002e0002e00e1b3e2062e0b3e202e000225fd11002e10212003e029e2002e095b3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10:List (List Nat):=[[yA,y1,y2,y0,yE,y5,y3],[yA,y1,y2,y0,yE,y5],[yD,yt,y2,y0,y5,y3,y4Q],[yD,y2c,yt,y2,y0,y5,y3],[y1E,y1,y2,y0,yE,y5,y3],[y8,y1,y2,y6g,y0,y5,y3],[y34,y1,y2,yS,y0,y5,y3],[y8,y1,y2,y35,y0,y5,y3],[y8,y1,y2,y35,y0,y5],[y1E,y1,y2,y35,y0,y5,y3],[y2a,y1,y2,y4,y35,y5,y3],[y6h,ym,y2,yc,y0,y5,y3],[yj,y1,ym,y2,yc,y5,y3],[ye,y1,ym,y2,yc,y5,y3],[y8,y3H,y1,y2,y0,y5,y3],[yw,ye,y1,y2,y4,y5,y3],[yw,y1,yk,y6,y4,y0,y3],[ye,y1,yk,y6,y2,y4,y3],[yr,ye,y1,yk,y2,y4,y3],[ye,y1,yk,y2,yc,y5,y3],[ye,y1,y2,yc,y0,y5,y3],[ya,yk,y2,y4,y0,y5,y3],[yn,y1,yk,y2,y4,y0,y5],[ya,yk,y6,y2,y4,y0,y3],[yj,y1,yk,y6,y2,y4,y3],[y1,yk,y6,y2,y4,y0,yf],[yn,y1,yk,y6,y2,y4,y0],[y1,yk,y6,y7,y4,y0,y3],[y8,y1,yk,y6,y2,y0,y3],[y8,y6i,y1,y2,y0,y5,y3],[y8,ya,ym,y2,y0,y5,y3],[y8,yn,y1,ym,y2,y0,y5],[ya,ym,y2,y4,y0,y3,yf],[ya,ym,y6,y7,y4,y0,y3],[y8,ya,ym,y6,y2,y0,y3],[yj,y1,ym,y6,y6j,y4,y3],[yj,y1,ym,y2,y4,y3,yf],[yj,y1,ym,y6,y7,y4,y3],[y8,yj,y1,ym,y6,y2,y3],[y1,ym,y6,y7,y4,y0,yf],[y8,y1,ym,y6,y2,y0,yf],[y2i,y1,ym,y6,y2,y0,y3],[yn,y1,ym,y6,y7,y4,y0],[y8,yn,y1,ym,y6,y2,y0],[ye,y1,ym,y6,y7,y4,y3],[y8,y1,ym,y6,y7,y0,y3],[yr,y1E,y8,y1,y2,y0,y3],[y1E,y16,y1,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10:LN true stop_T 6 stop_d_6_10:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 88 44 [0x660e02e2b3e102921fd111569b2e42b3e1209b2b2200b320e1fd279b306033bf3f8f3f90f8ff9031b22f8f0fd118fd27c334fd118dbfd27c1f90fd115fd27d01,0xfd115f1bf1bfd27d016fd27c30fd27d1e1c7c700b392]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11:List (List Nat):=[[y8,y9h,y1,y2,y0,y5,y3],[y8,y1,yQ,y2,y0,y5,y3],[y8,y9i,y1,y2,y0,y5,y3],[y6k,y8,y1,y2,y2d,y5,y3],[y9j,y8,y1,y2,y0,y5,y3],[y3p,yg,y1,y2,y0,y5,y3],[y2J,yg,y1,y2,y4,y0,y3],[y1s,y1,y2,y4,y0,y6l,y3],[y1s,y2J,y1,y2,y4,y0,y3],[y8,y1s,y1,y2,y0,y5,y3],[y2v,y8,yg,y2,y0,y5,y3],[y8,y16,yg,y2,y0,y5,y3],[y6m,y1,y2,y4,y0,y5,y3],[yg,y1,y2,yS,y0,y5,y3],[y1w,yg,y2,y4,y0,y5,y3],[y8,y1x,yg,y2,y0,y5,y3],[y8,yg,y2,y6n,y0,y5,y3],[y6o,yg,y2,y4,y0,y5,y3],[yg,y2,y4,y4u,y0,y5,y3],[y3I,y8,yg,y2,y0,y5,y3],[y9k,yg,y2,y4,y0,y5,y3],[y8,y6p,yg,y2,y0,y5,y3],[y4H,yg,y2,y4,y0,y5,y3],[yg,y2,y4,y9l,y0,y5,y3],[yg,y5I,y2,y4,y0,y5,y3],[y3J,yg,y2,yc,y0,y5,y3],[y8,y3J,yg,y2,y0,y5,y3],[y1s,yg,y2,y4,y0,y5,y3],[y8,y2l,yg,y2,y0,y5,y3],[yg,y6,y2,y4,y0,y3,y4R],[yg,y2X,y2,y4,y0,y5,y3],[y3p,yg,y2,y4,y0,y5,y3],[y3p,yg,y2,y0,y5,y3],[yg,y3m,y4,y0,y5,y3],[yg,y2,y9m,y0,y5,y3],[yg,y2,y4,y0,y9n,y3],[y1A,yg,y2,y4,y0,y5,y3],[yg,y2,y4,y9o,y0,y5,y3],[y1s,yg,y2,y4,y0,y6l,y3],[y1s,y2J,yg,y2,y4,y0,y3],[y2J,yg,y2,y4,y0,y3],[y1s,yg,y6,y2,y4,y0,y3],[yr,y1s,yg,y2,y4,y0,y3],[y1s,yg,y2,yc,y0,y5,y3],[y8,y1s,yg,y2,y0,y5,y3],[yn,yg,y2,y4,y0,y5,y3],[yg,y6,y7,y4,y0,y5,y3],[y8,yg,y6,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11:LN true stop_T 6 stop_d_6_11:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 95 81 [0x2550b43fd27e0fd0efa030bd2b713b4ccfd27fb7afd27faf0ab4cc9f91b4ccaf91cc1ccfd281afd281b4ccfd28219fd28371fd282b79fd283b444aa449b744ae,0x7ccb4ccfd284b4ccfd285fd286fd287fd288ccf151fd289b4b4fd286b4fd2871f92ab4d300af92b4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12:List (List Nat):=[[yg,y6,y2,y9p,y4,y0,y3],[y3q,y6,y2,y4,y0,y3],[yg,y6,y2,y4,y0,y3,yf],[yn,yg,y6,y2,y4,y0,y3],[yg,y6,y7,y4,y0,y3],[y8,yg,y6,y2,y0,y3],[yr,y8,yg,y2,y0,y3],[yg,y2,y5J,y4,y0,y5,y3],[y8,yg,y7,y2,y0,y5,y3],[yg,y9q,y2,y4,y0,y5,y3],[yg,y2,y1l,y0,y5,y3],[yg,y2,y4,y2w,y5,y3],[y1D,y8,yg,y2,y0,y5,y3],[y9r,yg,y2,y4,y0,y5,y3],[yg,y6q,y2,y4,y0,y5,y3],[y9s,y8,yg,y2,y0,y5,y3],[y8,yg,y6q,y2,y0,y5,y3],[y6o,y8,yg,y2,y0,y5,y3],[y8,y9t,yg,y2,y0,y5,y3],[yA,y8,yg,y2,y0,y5,y3],[y8,yg,y1M,y2,y0,y5,y3],[y3K,y8,yg,y2,y0,y5,y3],[y8,yg,y2,y2x,y0,y5,y3],[yg,y6m,y2,y4,y0,y5,y3],[yg,y1q,y2,y4,y0,y5,y3],[yg,y2,y4,yS,y0,y5,y3],[yg,y2,yS,y0,y5,y3],[y8,y1,y2,yy,y0,y5,y3],[y8,y1,y2,yy,y0,y5],[y5C,y1,y2,yv,y0,y5,y3],[yW,y4J,y1,y2,y0,y5,y3],[y1,y2,yv,y4u,y0,y5,y3],[y3I,y1,y2,yy,y0,y5,y3],[y1i,y1,y2,yv,y0,y5,y3],[y1,yH,y6,yv,y0,y3],[yW,y1,yH,y2,y0,y5,y3],[ya,y2,yv,y0,y5,y3],[yj,y1,y2,yv,y5,y3],[yn,y1,y2,yv,y0,y5,y3],[y1,y6,y7,yv,y0,y5,y3],[y1,y6,y2,yy,y0,y5,y3],[ya,y6,y2,yv,y0,y3],[yj,y1,y6,y2,yv,y3],[y1,y6,y2,yv,y0,y3,yf],[yn,y1,y6,y2,yv,y0,y3],[y1,y6,y7,yv,y0,y3],[y1,y6,y2,yy,y0,y3],[yW,y1,y6,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12:LN true stop_T 6 stop_d_6_12:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 282 78 [0xfd066e340e1fd28b4fd186fd28c0fd28df011fd28e9fd28fb410f60fd2910fd28bfd292f1544f01f01fd28df60119d3e0f9311990fd28cb7f1ab4b4fd28efd,0x291f93b7b4b799fd2929fd2947119f93ccb4b4b7b799b7b711ae2baa71f91b7ab4fd295f0ab7fd296b4fd2979e0afd298bacc1ccccb4e20032909e22529e42fd,0x223929212b4522fd2999f22e0544f22f2255119fd2995e219554e5fd29a5fd18752441e022fd29b2fd1885e0ab4f34fc6fd29a9fd29b55b4f3455454e15445f9,0x45e0fd29e4fd29f54e1551fd1895155f955e0fd2a11fd2a25f94f95fd2a3f1c1595b41fd2a45f22fd29ef22e3f1cf1c1fd2a1fd2a3fd2a4991fd2a5119f44f45,0x9f4699fa9fd29ffa9e1b4b49e0fd2a2559e0f44f459e25995e0955b2fd18af85f855b45e1f46b2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13:List (List Nat):=[[yr,y1,y2,yy,y0,y3],[yr,yW,y1,y2,yv,y0,y3],[yr,yW,y1,y2,y0,y3],[ye,y1,y7,y2,yv,y5,y3],[ye,y1,y2,yv,y5,y3],[y1,y7,y2,yy,y0,y5,y3],[y1,y7,y2,yy,y0,y5],[yW,y1,y7,y2,y0,y5,y3],[y1,y2,y9u,y0,y5,y3],[y1b,y1,y2,yy,y0,y5],[y9v,y1,y2,yv,y0,y5,y3],[y2T,y1,y2,yv,y0,y3],[yW,y1,y2,yy,y0,y5,y3],[yW,y1,y2,yy,y0,y5],[y9w,y1,y2,yy,y0,y5,y3],[y9x,y1,y2,yy,y5,y3],[y1,y2,yy,y0,y5D,y3],[y2T,y1,y2,yy,y0,y3],[y1,y2,yy,y0,yN,y5],[yO,y1,y2,yy,y0,y5],[y1,y6r,y2,yv,y0,y5,y3],[y1,yQ,y2,yv,y0,y5,y3],[yW,y6s,y1,y2,y0,y5,y3],[yW,y1,yQ,y2,y0,y5,y3],[y1,y1q,y2,yv,y0,y5,y3],[y1,y2,y9y,y0,y5,y3],[y1,y2,y5E,y0,y5,y3],[y1s,y1,y2,y4,y0,yB,y5],[yW,y2l,y1,y2,y0,y5,y3],[y1,y2,y9z,y0,y5,y3],[ye,y1,y2,y4,yB,y5,y3],[y1,yk,y6,y4,y0,yB,y3],[ya,y2,y4,y0,yB,y5,y3],[yj,y1,y2,y4,yB,y5,y3],[yn,y1,y2,y4,y0,yB,y5],[y1,y6,y7,y4,y0,yB,y5],[ya,y6,y2,y4,y0,yB,y3],[yj,y1,y6,y2,y4,yB,y3],[y1,y6,y2,y4,y0,yB,yf],[yn,y1,y6,y2,y4,y0,yB],[y1,y6,y7,y4,y0,yB,y3],[y1,y6,y7,y4,y0,yB],[yW,y1,y6,y2,y0,yB,y3],[y8,y1,y6,y2,y0,yB,y3],[y8,y1,y7,y2,y0,yB,y5],[ye,y1,y7,y2,y4,yB,y5],[yW,y1,y7,y2,y0,yB,y5],[yW,y1,y2,yy,y0,yB,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13:LN true stop_T 6 stop_d_6_13:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 260 114 [0xb49e0b4b4fa9e19e0b4e095599f85f851fd2a5fd2a9242e1112f61229f61f44afa9fa9aa9e1fd2a99559e0f34f459e4a2f46fa9e19e02a9a9e055fa9e19e129e,0x55fd225995a2b455929e02529e4fc59fc5e09e2fc5e09e42babafd227ba9b4fd2abb4b49e2b49b4e299b4b455fd2289e3599fd229b45b45b4b4bae45e0fd2ac,0x5bae055fd22aa5b45b4b4bae25e0929515fd2ac2a5b42922fd22c9e32599b4fd22dfd22e44922010503fd18b2fd18cfd18c5ab4003f963f62b95f97f985f96f9,0x7fd08f5b41500f46b2fd2b1bef62bee1fd08ffd08f1f98081fd2b2110b2e0fd2b3b2e09b2fd2b3b2e0fd2b1b2b2fd2b1fd2b2b2b2fd2b3b2b4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14:List (List Nat):=[[y2q,y2,y4,y0,y5,y3],[yo,y8,ya,y2,y0,y5,y3],[yo,y8,yj,y1,y2,y5,y3],[yo,y8,yn,y1,y2,y0,y5],[y2q,y6,y2,y4,y0,y3],[yo,ya,y2,y4,y0,y3,yf],[yo,ya,y6,y7,y4,y0,y3],[yo,y8,ya,y6,y2,y0,y3],[yo,yj,y1,y2,y4,y3,yf],[yo,yj,y1,y6,y7,y4,y3],[yo,y8,yj,y1,y6,y2,y3],[y1,y6,y2,y4,y0,y5K,y3],[yo,y1,y6,y7,y4,y0,yf],[yo,y8,y1,y6,y2,y0,yf],[yo,y2i,y1,y6,y2,y0,y3],[yo,yn,y1,y6,y7,y4,y0],[yo,y8,yn,y1,y6,y2,y0],[yo,ye,y1,y6,y7,y4,y3],[yo,y8,y1,y6,y7,y0,y3],[y6t,y1,y6,y2,y0,y3],[yo,y8,y1,y1M,y6,y0,y3],[yr,yW,y8,y1,y2,y0,y3],[ye,y9A,y1,y2,y4,y5,y3],[yo,ye,y1,y2,yC,y5,y3],[yo,y8,ye,y1,y2,y5,y3],[yW,y1,y2,y6u,y0,y5,y3],[y8,y6s,y1,y2,y0,y5,y3],[yW,y16,y1,y2,y0,y5,y3],[yW,y1,y1M,y2,y0,y5,y3],[y8,y5F,y1,y2,y0,y5,y3],[yo,y8,y4S,y1,y0,y5,y3],[yo,y8,y1,y2,y1G,y5,y3],[yo,y8,y2Y,y1,y2,y5,y3],[y8,y1,y2,y9B,y0,y5,y3],[y1u,y1,y2,y2y,y0,y5,y3],[y1,y2,y9C,y0,y5,y3],[y2e,y1,y2,yG,y0,yN,y5],[yO,y2e,y1,y2,yG,y0,y5],[y1,y2,yG,yC,y0,y5,y3],[y9D,y1,y2,yG,y4,y0,y5],[y8,y1,y2,y3L,yG,y0,y5],[y1,y2,yG,y6v,y0,y5,y3],[y8,y3M,y1,y2,yG,y0,y5],[y8,y1,y2,yG,y2x,y0,y5],[y1u,y1,y2,yG,y4,y0,y5],[yw,y1,yG,y4,y0,y5],[y1,y2,yG,y11,y0,y5],[y1,y2,yG,y9E,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14:LN true stop_T 6 stop_d_6_14:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 152 127 [0x4e1fd18dfd2b4fd18efd18f05fd2b402050f920744fd18efd18e4fd18ffd2b5fd18ffd2b64fd18dfd2b7fd2b50f9400f96fd121fd2b8fd2b6f473fd29ec1f62f,0xd121dbc45fd2b7fd04efd2b8f95f97fd122fd2b9fd2a1f98fd122f1b5fd2b90fd2ba050fd28d00fd2a30fd2ba6050fd28e03fd2b8fd2b9050fd28f8fd15df603,0xfd2a4c4c45fd15ffd291fd2a5fd2b2c70f460f930fd2b16e00c4c400c4e05692e4920fd230020fd2982125fd1266e0fd2bb6e7fd2bc66122ab22b3b366d4622]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15:List (List Nat):=[[y1,y2,yG,yS,y0,y5],[y2e,y1,y2,yG,y9F,y0,y5],[y2e,y1,y2,y3L,yG,y0,y5],[y2e,y3M,y1,y2,yG,y0,y5],[y1,y2,yG,yC,y0,y5],[y1,y2,yG,y6v,y0,y5],[y9G,y1,y2,yG,y4,y0,y5],[y8,y1,y2,y9H,y0,y5,y3],[ya,y2,y4,y3r,y0,y5,y3],[ya,y2,y29,y0,y5,y3],[ya,y2,y1a,y4,y0,y5,y3],[ya,y2,y1a,y4,y0,y5],[y1e,y2,y1g,y4,y0,y5,y3],[y8,y1e,ya,y2,y0,y5,y3],[y1e,ya,y2,y4,yb,y5,y3],[y3s,ya,y2,y0,y5,y3],[ya,y2,yc,y0,y22,y5,y3],[y8,ya,y2,y0,y22,y5,y3],[ya,y2,y4,y0,y3t,y5,y3],[ya,y2,y4,y0,y4v,y5,y3],[y23,y8,ya,y2,y0,y5,y3],[y23,ya,y2,y4,yb,y5,y3],[y2,y1m,y1g,y4,y0,y5,y3],[ya,y2,y2Z,y4,y0,y5,y3],[ya,y2,y1m,yc,y0,y5,y3],[y8,ya,y2,y1m,y0,y5,y3],[y30,ya,y2,y4,y0,y5,y3],[ya,ye,y2,y4,y0,y5,y3],[y3v,y2,y4,y0,y5,y3],[y2,y3w,y4,y0,y5,y3],[ya,y2,y4,y0,yE,y5,y3],[ya,y6w,y2,y4,y0,y5,y3],[ya,y2,y4,yq,y0,y5,y3],[ya,y2,y4,y0,y3x,y5,y3],[yw,ya,y2,y4,y0,y5,y3],[y1,y2,yq,y12,y0,y5,y3],[yi,y1,y2,y1r,y0,y5,y3],[y8,y1,y2,y1r,y0,y5],[y1,y2,y4,y21,y0,y5,y3],[y1,y2,y4,y21,y0,y5],[yl,y1,y2,y4,y1r,y0,y5],[y8,y24,y1,y2,y0,y5,y3],[y31,y2,y4,y0,y5,y3],[y1,y2,y4,y4A,y0,y5,y3],[yj,y1,y2,y1n,yc,y0,y5],[y1,y7,y2,y1n,y4,y0,y5],[y1,y2,y1n,yc,y0,y5],[yj,y1,y2,y4,yE,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15:LN true stop_T 6 stop_d_6_15:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 172 73 [0xf11f1166fd2bdb3b366f11f116612e00503fd190454e1f0a5fd19150503f0afd2befd192d94e1f0afd2bffd192d90405b70033fd2be35fd2c04e3fd19350fd2c,0x1500503fd194fd1943033035045074e9fd1305fd195554e0fd1355fd196505003fd19740050035050035030303fd2c23fd2c2120e230033fd13f2055fd198fd1,0x3f2fd19855024e4fd1302fd19950203e013003fd19afd13ffd13ffd19a3fd13fe102fd19b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16:List (List Nat):=[[yj,y1,y2,y4,yq,y5,y3],[yw,yj,y1,y2,y4,y5,y3],[ye,yn,y1,y2,y4,y0,y5],[y4B,y1,y2,y4,y0,y5,y3],[yn,yt,y2,y4,y0,y5,y3],[yn,y1,y2,y4,y0,yE,y5],[yw,yn,y1,y2,y4,y0,y5],[y1,yk,y6,y7,yc,y0,y5],[y1,y6,y7,yc,y0,yL,y5],[y1f,y6,y7,y4,y0,y5,y3],[y1,y6,y7,y1h,y0,y5,y3],[yM,y1,y6,y7,yc,y0,y5],[y1,y6,y7,yC,y0,y5,y3],[ye,y1,y6,y7,yc,y0,y5],[yl,ye,y1,y6,y7,y4,y5],[yt,y6,y7,y4,y0,y5,y3],[y1,y6,y7,y4,y0,yE,y5],[y1,y6,y7,y4,yq,y0,y5],[y1C,y1,y6,y7,y4,y0,y5],[yt,y2,y2K,y4,y0,y5,y3],[y2,y2K,y4,y0,y5,y3],[y2L,yt,y6,y4,y0,y5,y3],[y1i,y1,y6,y4,y0,y5,y3],[y1,y2,y4,y1R,y0,y5,y3],[y1,y2,y4D,y4,y0,y5,y3],[y32,y1,y6,y4,y0,y5,y3],[yk,y6,y7,y1z,y4,y0,y3],[y6,y7,y1z,y4,y0,yL,y3],[yM,y6,y7,y1z,y4,y0,y3],[ye,y6,y7,y1z,y4,y0,y3],[yl,y6,y7,y1z,y4,y0],[y2,y1k,y1z,y4,y0,y3],[y1,y2,y1m,y4,y0,y3,yf],[y1,y6,y7,y1m,y4,y0,y3],[y1,y6,y2,y2Z,y4,y0,y3],[y8,y1,y6,y2,y1m,y0,y3],[ya,y1,y2,y1g,y4,y0,yf],[y1,y2,y1g,y4,y0,yf],[y30,y1,y6,y2,y4,y0,y3],[y8,ya,y1,y2,y0,yf],[ya,y1,y2,y4,yb,y0,yf],[y6x,y1,y6,y7,y4,y0,y3],[ya,y19,y6,y7,y4,y0,y3],[yJ,ya,y6,y7,y4,y0,y3],[ya,y1,y7,yx,y4,y0,y3],[y1,y6,y2,y4,y0,y3x,y3],[ya,y1,y2,y4,y0,y1Z,y3],[ya,y6,y4x,y2,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16:LN true stop_T 6 stop_d_6_16:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 215 89 [0x235e0015e2033003c8fd1163003ab4fd2c3b4b4f340fd2c303f3403003fd166fd1666fd2c463003fd167fd16700c10e244fd0fa55fd19c54fd0fa5fd0fa50e0,0xbae055025e100bcfd180f8afd19de0030fd2c5fd2c60bef71fd2c70fd2c8007fd182fd2c9fd19d3e077bcbc0e13433fd19dfd2c9bcbc00f6e3e0fd146e133f99,0xf993fd04bfd2cafd2cb34fd04b04fd19e30fd2ca3fd2cb33fd2440e6fd2cafd2ccfd2cd0e010504fd2cc0e53300f89fd2cb00fd158e1fd245fd158fd26bfd158,0xe3fd2cafcafd246f8d104fd19f0f4707fd2cec130774f0cc10e0fcffd2ce0f0c00fd2723fd19f3050e070f0c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17:List (List Nat):=[[ya,y6,y4T,y7,y4,y0,y3],[y8,ya,y6,y4T,y2,y0,y3],[ya,y2,y4,y3N,y0,y3,yf],[ya,y6,y7,y4,y3N,y0,y3],[ya,y6,y2,y4,y3r,y0,y3],[y3O,ya,y2,y4,y0,y3,yf],[y3O,ya,y6,y7,y4,y0,y3],[ya,y6,y2,y29,y0,y3],[ya,y6,y2,y1a,y4,y0,y3],[ya,y6,y2,y1a,y4,y0],[y1e,y6,y2,y1g,y4,y0,y3],[y1e,ya,y2,y4,y0,y3,yf],[y1e,ya,y6,y7,y4,y0,y3],[y8,y1e,ya,y6,y2,y0,y3],[y1e,ya,y6,y2,y4,yb,y3],[ya,y2,y4,y0,y22,y3,yf],[ya,y6,y7,y4,y0,y22,y3],[y3s,ya,y6,y2,y0,y3],[ya,y6,y2,yc,y0,y22,y3],[y8,ya,y6,y2,y0,y22,y3],[ya,y6,y2,y4,y0,y3t,y3],[ya,y6,y2,y4,y0,y4v,y3],[y23,ya,y2,y4,y0,y3,yf],[y23,ya,y6,y7,y4,y0,y3],[y23,y8,ya,y6,y2,y0,y3],[y23,ya,y6,y2,y4,yb,y3],[y6,y2,y1m,y1g,y4,y0,y3],[ya,y2,y1m,y4,y0,y3,yf],[ya,y6,y7,y1m,y4,y0,y3],[ya,y6,y2,y2Z,y4,y0,y3],[ya,y6,y2,y1m,yc,y0,y3],[y8,ya,y6,y2,y1m,y0,y3],[y20,ya,y6,y7,y4,y0],[ya,y2,y1g,y9I,y4,y0,y3],[ya,y2,y1g,y4,y0,yf],[y30,ya,y6,y2,y4,y0,y3],[ya,y7,y2,y4,y0,yf],[ya,y2,y4,y0,yI,y3,yf],[yi,ya,y2,y4,y0,y3,yf],[y8,ya,y2,y4,y0,yf],[y8,ya,y2,y0,yf],[ya,y2,y4,yb,y0,yf],[ya,y6,y2,y3u,y4,y0,y3],[ya,y7,yx,y2,y4,y0,y3],[ya,ye,y6,y2,y4,y0,y3],[ya,y6,y7,y3u,y4,y0,y3],[y6x,ya,y6,y7,y4,y0,y3],[ya,y6,y4x,y7,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17:LN true stop_T 6 stop_d_6_17:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 352 114 [0xbff0ce04c1e00f0cfd12e5e0fd12ec1f06f06b90fd2cffd2d0350fd2cf0b9fd12f503fd2d0fd12fc145e14fd2d15fd2d24f065fb65fd2d3d9f0c7fd2d44b95f,0x6fd2d5f06fd155fd192fd192fd2d6d9fd2d74f06fd2d8fd2323f18f9a4faf0fd2d100fd2d30fb6f9af18fd131f48f63fc8fd2dcf47fd2d2c13fd2d44fd131f0,0x64c45fd234b7fd04e3fd2d5f48f863f63fd1320fd2ddfd2defd2df0fd132c1fd2e0fd2e1fd2e235fd2e345445445fd2dd5fd2e04fd2e1b9fd2e45c4fd2de03fd,0x2dffd2e2b95fd2625fd2e50fd2e50fd262fd134fd2e6fd2e7fcb44fd134f064fccfd2e6fcdfd2e7fd148f9b3f9bfd148fd04bf640f654fd04b34fd2eb73f64fd,0x2ebf653343fce774c14e03fd2ec4e0fd2ed3e3f9af9b33f0ce155f64fd2eefd2ef3e07f0c5b94fd2ee0f0c0f0ce055f8ffd2f0dddd3e1f9cfd2f2fd13950fd2f,0x30faff9d55fd13a500550e050e15500550e15050e15050505050500fd2f5300fd1a0f0cf48fd2defd2e6f65f0ce1fd27cfd1a0fd2b8fd1a03e7fd2f6f64f63fd,0x2e7f8ffd2f733553e1fd2f83e00e03b95fd2f944003faffd14c35b97fd2f0fd2ec0e0c1fd2fafd2fbfd2fcc13fd2fd0734bff0670f474fd2fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18:List (List Nat):=[[ya,y7,yx,y4,y0,y3],[ya,y6,y7,y4,yR,y0,y3],[yA,ya,y6,y7,y4,y0,y3],[ya,yk,y6,y7,y4,y0,y3],[ya,y6,y7,y4,y0,yL,y3],[yM,ya,y6,y7,y4,y0,y3],[ya,ye,y6,y7,y4,y0,y3],[ya,y6,y7,y4,y0,yI,y3],[yi,ya,y6,y7,y4,y0,y3],[ya,y6,y7,yc,y0],[yl,ya,y6,y7,y4,y0],[y3v,y6,y2,y4,y0,y3],[y6,y2,y3w,y4,y0,y3],[ya,y6,y2,y4,y0,yE,y3],[ya,y6w,y6,y2,y4,y0,y3],[ya,yH,y6,y4,y0,y3],[ya,y6,y2,y4,yq,y0,y3],[ya,y2,y2z,y4,y0,y3],[y8,ya,y2,y2z,y0,y3],[ya,y6,y2,y4,y0,y3x,y3],[ya,y2,y4,yb,y0,y1Z,y3],[ya,y2,y4,y0,y1Z,y3],[yw,ya,y6,y2,y4,y0,y3],[ya,y2,y1k,y4,y0,y3],[yi,y1,y2,y12,y0,y3,yf],[y8,y1,y2,y12,y0,yf],[y36,y1,y2,y4,y0,y3,yf],[y1,y2,y4,y12,yb,y0,yf],[y1,y7,yx,y4,y12,y0,y3],[yA,y1,y6,y7,y12,y0,y3],[y1,y6,y7,y4,y9J,y0,y3],[yi,y1,y6,y7,y12,y0,y3],[y36,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y1r,y0],[yl,y1,y6,y7,y4,y12,y0],[y1,yH,y6,y12,y0,y3],[y1,y6,y2,yq,y12,y0,y3],[yi,y1,y6,y2,y1r,y0,y3],[y8,y1,y6,y2,y1r,y0],[y1,y6,y2,y4,y21,y0,y3],[y1,y6,y2,y4,y21,y0],[y9K,y1,y6,y2,y4,y0,y3],[yl,y1,y6,y2,y4,y1r,y0],[y1,y2,y4,y12,y0,y1Z,y3],[y1,y2,y1k,y4,y12,y0,y3],[y4z,y1,y6,y2,y4,y0,y3],[y3P,y1,y6,y7,y4,y0,y3],[y8,y3P,y1,y6,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18:LN true stop_T 6 stop_d_6_18:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 393 19 [0xbff4707fd2ed3e00fd2fffd3000fd301fd302fd303fd304faffaf3e0faffd1a13fd3053e0fd306fd2ffc1e0f470dbfd300dbf4734fd301fd307fd302fd3084,0xe0fd309f47f473fd30ac1f62fd303fd30bfd30cc137fd304fd30df66fd30ffd310fd139c14fd3113fd312fd3133fd314fd13ac1c43c1c1fd1a2fd2fdf06fd2fe,0xf06e2fd2e1f06fd2eb33fd3053e2c1e13e1c1e1fd307fd308fd30bfd30dc1e34e03e0774c1334344fd3063e04f66454e154f9c544fd30f4e0fd1305544045fd2,0xf25fd3104e0fd1355fd3155fd2f3fd3113544b9f22f2244f06f065e04fd313fd3165e1f9d554db5fd31755fd3137fd31435b9e05050050e450e0550e050e1550,0xe233003fd2f6b953e007bfbf3e405b9fd2f7b9b934e13e4445fd06a605003e050e6c455066009fd13d550fd3180e0fd160fd31906fd318fd31afd160fd1600fd,0x31b1fd31cfd06af9ec4fd31e00fd31ffd13dfd15633443fd3193e2c4e1fd31a1103e1c4f9e1161c45544f42f425fd320fd31bfd3215e21fd32255fd31bfd31c3,0x6fd323fd3223fd3236f9e1005c4e303c46009501fd31ffd1a3e05e1fd198fd3245fd325fd1a3fd1a351005fd326500fd3263f3e301fd327fd328fd1a4fd1a40f,0xd3274fd17a1600fd328]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19:List (List Nat):=[[y3P,y1,y6,y2,y4,yb,y3],[y1,yk,y6,y7,y4,y1T,y3],[y5M,y1,y6,y7,y4,y0,y3],[yi,y1,y6,y7,y4,y1T,y3],[y6y,y1,y6,y7,y4,y0,y3],[y1,y6,y7,yc,y0,y1T],[y1,yH,y6,y4,y1T,y3],[yj,y1,y6,y2,y29,y0,y3],[yj,y1,y6,y2,y1m,y4,y3],[yj,y1,y6,y2,y1a,y4,y0],[y9L,y1,y6,y2,y4,y0,y3],[y24,y1,y2,y4,y0,y3,yf],[y24,y1,y6,y7,y4,y0,y3],[y8,y24,y1,y6,y2,y0,y3],[y24,y1,y6,y2,y4,yb,y3],[y3q,yj,y6,y2,y4,y0,y3],[yj,y31,y6,y2,y4,y0,y3],[y31,y6,y2,y4,y0,y3],[y1,y2,y4,y37,y0,y3,yf],[y1,y6,y7,y4,y37,y0,y3],[y1,y6,y2,y4,y4A,y0,y3],[yj,y1,y6,y2,y4,y21,y0],[yj,y1,y2,y4,y0,y1Z,y3],[y2b,y1,y6,y2,y1n,y4,y0],[y2b,y1,y2,y4,y0,y1Z,y3],[yj,y1,y2,y1n,y4,y0,yf],[yj,y1,y6,y7,y1n,y4,y0],[yj,y1,y6,y2,y1n,yc,y0],[yj,y1,y6,y2,y1n,y4,yb],[y1,y2,y1n,y1k,y4,y0,y3],[y1,y6,y7,y2,y1n,y4,y0],[y1,y6,y7,y1n,y4,y0],[y1,y6,y2,y1n,yc,y0],[y1,y6,y2,y1n,y4,yb,y0],[yj,y1,y7,y2,y4,y0,yf],[yj,y1,y2,y4,yI,y3,yf],[yi,yj,y1,y2,y4,y3,yf],[y8,yj,y1,y2,y4,y0,yf],[y8,yj,y1,y2,y0,yf],[yj,y1,y2,y4,yb,y0,yf],[yj,y1,y2,y4,yb,yf],[y1,y6,y2,y4,y0,y3y,y3],[y1,y6,y7,y4,y0,y3y,y3],[y3z,y1,y6,y7,y4,y0,y3],[yj,y1,y7,yx,y4,y0,y3],[yj,y1,yk,y6,y7,y4,y3],[yM,yj,y1,y6,y7,y4,y3],[yj,y1,y6,y7,y4,yI,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19:LN true stop_T 6 stop_d_6_19:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 201 111 [0x1f9ffd32a0e01fd32b19e633fd17ae33e0939f9f9899fd32b9e55544fd1a5fd1a5119fd32c5e01e095e0fd13efd32dfd32e44fd13efd17f4fd32dfd32efd1a65,0xe04e154fd32f544fd3304e0fd1305fd32ff235fd3300f23fd156fd33100fd3310505fd13fe1d433d4101fd332fd3331e033443fd3343e0fd33233110e013e0fd,0x19afd3333fd13ffd13f88fd13fe11101f90fd1405fd335fd3365fd1415e7fd3373f89fd32d003e1fd27dfd2b93e111fcafd32e3e01f90fd338335533fd33933f,0xd1a70fd33a0fd33b01fd33c001fd33dfd33e0e0fd334fd33ffd340fd341fd34201fd33ffd3433fd344f98fd340fd3450fd140fd156fd346]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20:List (List Nat):=[[yi,yj,y1,y6,y7,y4,y3],[yj,y1,y6,y7,yc,y0],[yl,yj,y1,y6,y7,y4],[yj,y1,y6,y2,y4,yE,y3],[yj,y1,yH,y6,y4,y0,y3],[yj,y1,yH,y6,y4,y3],[yj,y1,y6,y2,y4,yq,y3],[yj,y1,y2,y2z,y4,y0,y3],[y8,yj,y1,y2,y2z,y0,y3],[yj,y1,y2,y4,yb,y1Z,y3],[yw,yj,y1,y6,y2,y4,y3],[y6z,y1,y6,y7,y4,y0],[ye,y1,y6,y2,y4,y0,yf],[y19,y1,y6,y7,y4,y0,yf],[yJ,y1,y6,y7,y4,y0,yf],[y1,y6,y7,y4,yR,y0,yf],[yA,y1,y6,y7,y4,y0,yf],[y1,yk,y6,y7,y4,y0,yf],[y1,y6,y7,y4,y0,yL,yf],[yM,y1,y6,y7,y4,y0,yf],[ye,y1,y6,y7,y4,y0,yf],[y9M,y1,y6,y7,y4,y0],[y1,y6,y7,y4,y0,yI,yf],[yi,y1,y6,y7,y4,y0,yf],[yt,y6,y2,y4,y0,y3,yf],[y3Q,y1,y2,y4,y0,y3,yf],[y1,y6,y2,y4,y0,yE,yf],[y1,y6,y2,y4,y0,y5N,y3],[y1,yH,y6,y4,y0,y3,yf],[y38,y8,y1,y2,y0,yf],[y8,y1,y6,y2,y3j,y0],[y2b,y1,y2,y4,yb,y0,yf],[yw,y1,y6,y2,y4,y0,yf],[y4w,y1,y6,y2,y4,yb,y0],[yn,y1,y7,yx,y2,y4,y0],[ye,yn,y1,y6,y2,y4,y0],[yn,y19,y1,y6,y7,y4,y0],[yJ,yn,y1,y6,y7,y4,y0],[yn,y1,y7,yx,y4,y0],[yn,y1,y6,y7,y4,yR,y0],[yA,yn,y1,y6,y7,y4,y0],[yn,y1,yk,y6,y7,y4,y0],[yn,y1,y6,y7,y4,y0,yL],[yM,yn,y1,y6,y7,y4,y0],[ye,yn,y1,y6,y7,y4,y0],[yn,y1,y6,y7,y4,y0,yI],[yi,yn,y1,y6,y7,y4,y0],[y4B,y1,y6,y2,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20:LN true stop_T 6 stop_d_6_20:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 269 93 [0xfd156fd347fd3480fd141fd156fd17fe1990fd33afd33d80fd156e03e1fd3413fd156fd1563933fd343fd345fd156fd15613114e1fd33bfd33e33fd34230fd33,0x5fd3465561e0fd1a8fd1a8115fd12555fd125551fd347fd34955fd3365fd1255035fd347fd3485e2335fd3380e030440010304e0051fd2f0f27c14e0c1e1fd0d,0x16fd34bb29e10fd34c03fd34d0fd34e9fd34f001c7144010e1113e1fd350060fd351009e0f9cfd350f281595f9c5fd1455fd2f3fd335fd0c35fd351050f9d0fd,0x3529fd353fd336565e10e05c4e065050e5350e15e003fd2f530306003fd33700315fd2f7fd3381fd2f8fd3390350780104fcf3e4fd354fd355fd356fd35703fd,0x35436806fd3551183fd3563138fd15dfd35883fd359c4c4fd0a2fd35ac4fd357c4fd35bc4fd35cfd15d39e1fd35b5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21:List (List Nat):=[[yn,yt,y6,y2,y4,y0,y3],[yn,y1,y6,y2,y4,y0,yE],[yn,y1,yH,y6,y4,y0,y3],[y8,yn,y1,y2,y2z,y0],[yn,y1,y2,y4,yb,y0,y1Z],[yw,yn,y1,y6,y2,y4,y0],[yw,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y2,yC,y0,y3],[y1,y6,y2,y4,y0,y2F,y3],[y3z,y1,y6,y2,y4,y0,y3],[ye,y1,y6,y15,y4,y0,y3],[ye,y1,y6,y2,yC,y0,y3],[y1,y6,y2,yC,y0,y3],[ye,y1,y6,y7,y4,y0,y3],[y8,ye,y1,y6,y2,y0,y3],[ye,y1,y6,y2,y4,yb,y3],[yA,y8,y1,y6,y7,y0,y3],[yJ,y19,y6,y7,y4,y0,y3],[y4U,y1,y6,y7,y4,y0,y3],[y19,y1,y6,yx,y4,y0,y3],[y8,y19,y1,y6,y7,y0,y3],[y1,y6,y7,y4V,y4,y0,y3],[yJ,y1,y6,yx,y4,y0,y3],[y8,yJ,y1,y6,y7,y0,y3],[y9N,y1,y6,y7,y4,y0,y3],[y1,y6,yx,y4,yR,y0,y3],[yA,y1,y6,yx,y4,y0,y3],[y1,yk,y6,yx,y4,y0,y3],[y1,y6,yx,y4,y0,yL,y3],[yM,y1,y6,yx,y4,y0,y3],[ye,y1,y6,yx,y4,y0,y3],[y9O,y1,y6,y7,y4,y0,y3],[y1,y5O,y6,y7,y4,y0,y3],[y1,y6,y7,yx,yc,y0],[yl,y1,y6,y7,yx,y4,y0],[yA,y1,y6,y7,yR,y0,y3],[yi,y1,y6,y7,yR,y0,y3],[y8,y1,y6,y7,yR,y0,y3],[y1,y6,y7,y4,y3R,y0,y3],[y4W,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,yR,y0,y1B],[yl,y1,y6,y7,y4,yR,y0],[y1E,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y1G,y0,y3],[yA,y1,y6,y7,y0,yI,y3],[yA,y1,y6,y7,y4,y0,y1B],[yl,yA,y1,y6,y7,y4,y0],[y3H,y1,y6,y7,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21:LN true stop_T 6 stop_d_6_21:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 222 18 [0x1fd35c5010065fd35d50350e050e138855fd35e01b2b36fd1a900501fd35f001fd35f0b35e0b355f29b366f29601c710606e27c107fd182400fd2cec1b74e0f,0xd1800e0f0cc160f8e007fd19ffd2ff00fd3540fd16000fd300fd318fd355fd160fd30130fd33ffd356fd361fd3020fd36200fd36303fd3640fd365fd303fd340,0xb400fd3660fd0a9fd304fd357fd367006fd160001fd36833fd19f3fd305fd19fe13e00e0fd160fd1603fd34133fd160fd160fd361fd367fd160e1fd36899fd33,0xdfd160fd160fd369fd0a9e0fd306fd3421fd33e166fd36a1fd36b1fd36c166b2b219f2991c7fd36dfd36cc7e11b299b2f29c706f67f296fd36fb3fd370c7fd37,0x1b36e11f67104fd180]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22:List (List Nat):=[[y1,y6,y7,y4,y3S,y0,y3],[ye,y1,yk,y6,y7,y4,y3],[y1,yk,y6,y7,y4,yL,y3],[y1,yk,y6,y7,yc,y0,y3],[y1,yk,y6,y7,yc,y0],[y8,y1,yk,y6,y7,y0,y3],[y4X,y1,y6,y7,y4,y0,y3],[y4C,y1,y6,y7,y4,y0,y3],[yi,y1,y6,y7,y4,yL,y3],[y6A,y1,y6,y7,y4,y0,y3],[y1,y6,y7,yc,y0,yL,y3],[y1,y6,y7,yc,y0,yL],[y8,y1,y6,y7,y0,yL,y3],[y1,y6,y7,y4,yb,yL,y3],[y1f,y1,y6,y7,y4,y0,y3],[y1f,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y1h,y0,y3],[y1,y6,y7,y1h,y0,y3],[yM,ye,y1,y6,y7,y4,y3],[yM,y1,y6,y7,yc,y0,y3],[yM,y1,y6,y7,yc,y0],[yM,y8,y1,y6,y7,y0,y3],[y3T,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y0,y2F,y3],[ye,y1,y6,y7,yC,y0,y3],[y1,y6,y7,y4,yC,y0,y3],[y1,y6,y7,yC,y0,y3],[ye,y1,y2n,y6,y7,y0,y3],[ye,y1,y6,y7,yG,y4,y0],[ye,y1,y6,y7,y4,yI,y3],[yi,ye,y1,y6,y7,y4,y3],[ye,y1,y6,y7,yc,y0,y3],[ye,y1,y6,y7,yc,y0],[y8,ye,y1,y6,y7,y0,y3],[ye,y1,y6,y7,y4,yb,y3],[yl,ye,y1,y6,y7,y4,y3],[yl,ye,y1,y6,y7,y4],[yt,y6,y7,y4,y0,y3],[y3Q,y1,y6,y7,y4,y0,y3],[y1,y2A,y6,y7,y4,y0,y3],[y2N,y1,y6,y7,y4,y0,y3],[y8,y1,y6,y7,y0,yI,y3],[y1,y6,y7,y4,y0,yE,y3],[y1,y6,y7,y4,y0,yE],[y1,y6,y7,y4Y,y4,y0,y3],[y1,y6,y7,y2s,y4,y0,y3],[y1,y6,y2s,y4,y0,y3],[y1,y1P,y6,y7,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22:LN true stop_T 6 stop_d_6_22:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 386 118 [0xfd180e11fd372fd3731fd3749fd180e2fd307fd180fd18038839e0b2e0fd372c7fd361fd116b2b2f9ffd343fd37499fd372b2e0b3fd161074f8a100d1fd362fd,0x37519e6fd37696006f8afd308f8ae3399fd375fd3749e0c79e7b3e0fd376b3bc44bc44f710fd377bcf3b44fd363b4fd34cfd358119fd378f249fd37a9e5fd2c6,0xfd30afd1aafd1aafd255144fd364b41fd344fd34dfd359991fd37b119f44f459f4699fd373fd37bfd2b2fd37c0fd37803f440b2990c1c19f71f24398e09339b2,0xb299f459e0699f71fd30bf71e19fd34599fd37c9e00f460fd37a03fd2b1970fd1824fd2c7b4b4fd37dfd37e0fd37f0b3fd380c7fd381c7e1fd2c8fd30cfd274f,0xd275fd366fd166fd34ffd35ab3b3c7e0fd3826b3b3f29996c7fd38311fd3806c7100c7fd384c7fd3850c7fd386c7c7006fd387fd388fd182e10fd37dfd33d39e,0xf49c7fd38ac7e1fd372b2fd182fd30dfd367fd167c7c7fd3729fd37c9c7c706c706fd38b6fd38711fd388fd38b1fd38c1144fd37efd33e44fd381fd383fd2c9,0xf66fd38dfd30ffd38efd38f44f28f28fd350fd35cc1fd36f1e19c1e0fd39011fd30f0fd35b0fd145fd156fd1561b2f29b20c706fd39000fd3910b2fd391b20fd,0x174fd311fd174e1fd0c3fd0c31fd346fd392fd35bb2fd3701fd3841e10b2e0fd393b2e0009e5f8afd3129fd394119fd3950fd3960310b2fd36a9e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23:List (List Nat):=[[y1,y1P,y6,y4,y0,y3],[yz,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,yq,y0,y3],[y1,y6,y7,y4,yq,y0],[yi,y8,y1,y6,y7,y0,y3],[yi,y1,y6,y7,y4,y1B],[y1,y6,y7,yc,yb,y0],[yl,y1,y6,y7,yc,y0],[yl,y8,y1,y6,y7,y4,y0],[yz,y8,y1,y6,y7,y0,y3],[y1Y,y8,y1,y6,y7,y0,y3],[yl,y8,y1,y6,y7,y0],[y1H,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y0,y1N,y3],[y1j,y1,y6,y7,y4,y0],[y1j,y6,y7,y4,y0],[y6B,y1,y6,y7,y4,y0],[y1C,y1,y6,y7,y4,y0,y3],[y1,y7,y1k,y4,y0,y3],[y1,y6,y7,y4,y2O,y0,y3],[y1C,y1,y6,y7,y4,y0],[y1,y6,y7,y1k,y4,y0],[yz,y8,y1O,y1,y6,y0,y3],[yt,y6,y2,y2K,y4,y0,y3],[y6,y2,y2K,y4,y0,y3],[y2L,yt,y6,y4,y0,y3],[yt,y6,y2,y4,y0,y3,y4Q],[y2c,yt,y6,y2,y4,y0,y3],[y8,yt,y6,y2,y0,y3],[y8,y1,y6,y2,y0,yE,y3],[y8,y1,y6,y2,y0,yE],[y1,y6,y2,y4,y0,y4y,y3],[yz,y1,y6,y2,y0,yE,y3],[yi,y1i,y1,y6,y4,y0,y3],[yV,yi,y1,yH,y6,y4,y3],[y1,yH,y6,y9P,y4,y0,y3],[y1,yH,y6,y4,y0,y3,y6C],[y1i,y1,yH,y6,y4,y0,y3],[y1i,y1,y6,y4,y0,y3],[y8,y1,yH,y6,y0,y3],[y1,yH,y6,y4,yb,y0,y3],[yV,y1,yH,y6,y4,y0,y3],[y1,yQ,y6,y4,y0,y3],[y1,y6,y2,y4,y1R,y0,y3],[y1,y2,y4,y1R,y0,y3],[y8,y1,y6,y2,yq,y0,y3],[y8,y1,y6,y2,yq,y0],[yi,y1j,y6,y2,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23:LN true stop_T 6 stop_d_6_23:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 491 93 [0x99f71fd313f71e190e09e3b2fd31b99fd3479e0f4a199b2fd39839909fd39900fd179fd314fd179e3fd31cfd179fa09e1fd348fd36b9119fd38599339e40fd39,0x5f4a0fd3996011990c4c40e0f4b00c4e1fd36cc4c70e066033fd174e333b2b23e3b2b299fd376fd3879b2e200900fd179393e2966b2b29e233fd179e1339fd38,0x8990e16f4afd399b200fa1fd39d3fd39190e0b3fa2b33e0660e133f8bb33e1b3fd38bb304fd174e10e030440013e14040e21e203e34040e21e13e90fd36dfd37,0x101e6f4b4403e000113e11e0c77bce04fd179fa211fd3323e119e5fd39f4770011bc4bc449e03344fd369331e0fd3a0ca0e01f68694fd1abfd3a2fd1ab05fd19,0xc44fd1abfd19cfd0fa5fd38dfd1abfd1ab5fd0fa51140fd38f4fd3a24e0d3fd3a3f4cd3d35b91fd3a55fd38f15b3e05955b3fd3a30055fd390b30fd391b2b200,0x5b20e155f1df1d005e1b20fd315fd39205fd3a609fd393b2e0b39e0150551b2b2515fd299b2900b2f0299fd171fd316fd171e1fd321fd171fd32cfd349fd352f,0xd35db3b3b2f6844fd3a85e0116655f42f4200f4af685e26b2b256155b25fd172fd172005b29b25e4b2b25fd178fd3175501fa00550fd3a90099fd3989e0fd3aa,0x9e0fd3abfd3acfd32459e0fd3ab3f4a6fd39990e455fd0f3fd0f30059fd3ac9e059e50e0c4c40e0c4c41e00f4b0e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24:List (List Nat):=[[yi,y1,y6,y15,y4,y0,y3],[y1,y2,y1k,yc,y0,y3],[y1,y3U,y6,y1K,y4,y0,y3],[y1,y6,y1K,y4,y0,y4Z,y3],[y50,y1,y6,y1K,y4,y0,y3],[y3V,y1,y6,y1K,y4,y0,y3],[y8,y1,y2,y1k,y4,y0,y3],[yz,y16,y1,y6,y2,y0,y3],[y8,y4S,y1,y6,y0,y3],[y8,y6D,y1,y6,y2,y0,y3],[y8,y1,y6,y2,y1G,y0,y3],[y8,y2Y,y1,y6,y2,y0,y3],[y8,y3W,y1,y6,y2,y0,y3],[y8,y1,yQ,y6,y2,y0,y3],[y8,y1,yQ,y6,y0,y3],[y8,y1t,y1,y6,y2,y0,y3],[y8,y1t,y6,y2,y0,y3],[y8,y1,y2,y5S,y0,y3],[y3X,y8,y1,y6,y2,y0,y3],[y1H,y8,y1,y6,y2,y0,y3],[yw,y8,y1,y6,y2,y0,y3],[y8,y1C,y1,y6,y2,y0,y3],[y8,y1,y2,y1k,y0,y3],[y2j,y1,y6,y4,yb,y0,y3],[y1,y6,y2,y9Q,y4,y0,y3],[y1,y6,y2,y18,yb,y0,y3],[yw,y1,y6,y2,y18,y0,y3],[y1,y6,y2,y18,y0,y3],[y1,yQ,y6,y4,yb,y0,y3],[y51,y1,y6,y15,y4,y0,y3],[y52,y1,y6,y15,y4,y0,y3],[y1,y6,y15,y4,y3Y,y0,y3],[y3Z,y1,y6,y15,y4,y0,y3],[y1,yk,y6,y15,y4,y0,y3],[y1,y6,y2,y4D,y4,y0,y3],[y32,y1,y6,y4,y0,y3],[y1,y2,y1k,y4,y9R,y0,y3],[y4o,y1,y2,y1k,y4,y0,y3],[y2b,y1,y2,y1k,y4,y0,y3],[y1,y53,y6,y4,y0,y3],[yr,y1,y7,y2,yC,y0,y3],[yr,ye,y1,y2,yC,y0,y3],[yr,y1,y2,yC,y0,y3],[yr,y2c,yt,y2,y4,y0,y3],[yr,y8,yt,y2,y0,y3],[yr,y8,y1,y2,y0,yE],[y1,y2,y4,y9S,y0,y3],[yr,y8,y1,y2,yq,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24:LN true stop_T 6 stop_d_6_24:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 205 113 [0x6609e23e099fd33339e03990fd3ad5050069fd3aeb2f8c0e4c4e06605095b2b25fd3aeb25e0b3b35b255fd258fd26e55f4af685e16fd3af5b3e05955b3fd3b00,0x55fa1b3e2595e00fd39db3550056fd3b1fd163fa2993fd1ac00b33e1fd3b2b3b3409e055b2fd1adf85f855b45e3fd35eb2595e0b2001014010fd39f1100bc4b,0xc4fd170fd3b1fd1471fd3b33fd14643fd3b25544fd170fd17000119b25e2195f2966b35566fd3b4005b3e10e05b2b20e5339e0b40e25990e5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25:List (List Nat):=[[yr,y8,y1,y2,y1G,y0,y3],[yr,y8,y1,yQ,y2,y0,y3],[yr,yz,y8,y1,y2,yq,y0],[y9T,y8,y1,y2,y0,y3],[yr,y8,y1t,y2,y0,y3],[yr,ye,y1,y2,y4,yb,y3],[yr,y1,y2,y18,y0,y3],[y28,y1,y7,yC,y0,y5,y3],[y1,y9U,y2,y4,y0,y5,y3],[y19,y1,y2,yC,y0,y5,y3],[yJ,y1,y2,yC,y0,y5,y3],[yi,y1,y2,yR,yL,y5,y3],[y1,y2,y4,y3R,yL,y5,y3],[y1f,y2,y4,yR,y0,y5,y3],[y1,y1P,y2,yR,y0,y5,y3],[y1,y7,y2,yq,yR,y0,y5],[yi,y1,y7,y2,yR,y5,y1B],[y1,y7,y2,yC,y0,y5,y3],[y1j,y7,y2,y4,yR,y0,y5],[y1,y2,yq,yR,y0,y5,y3],[y1,yQ,y7,y4,y0,y5,y3],[y1E,y1,y2,y4,yL,y5,y3],[yM,y1,y2,y4,y1G,y5,y3],[yl,y1,y7,y2,y4,y1G,y5],[y1,y2,y4,y9V,y0,y5,y3],[yA,y1f,y2,y4,y0,y5,y3],[yA,yt,y7,y2,y0,y5,y3],[yA,y2N,y1,y2,y0,y5,y3],[yA,y1,y7,y2,y0,yE,y5],[y1,y7,y2,y4,y9W,y0,y5],[yA,y1j,y7,y2,y4,y0,y5],[yw,ye,y1,y7,y4,y5,y3],[yw,y1,yk,y7,yc,y0,y5],[y1,y7,y2,y18,y0,y5,y3],[yw,y1,y7,yc,y0,y5],[y1,y2,y4,y3S,yL,y5,y3],[ye,y1,yk,y7,y2,yc,y5],[ye,y1,y7,y2,yc,y0,y5],[y1Q,y1,y7,y2,y4,y5,y3],[y1,yk,y7,y2,yc,yL,y5],[y4X,y1,yk,y2,y4,y5,y3],[y1Q,y1,yk,y2,y4,y5,y3],[y1Q,y1,y2,y4,y5,y3],[y1,yk,y2,yc,yL,y5,y3],[y8,y1,yk,y2,yL,y5,y3],[y39,yk,y2,y4,y0,y5,y3],[y5W,y1,y2,y4,y0,y5,y3],[y1,y1U,y2,yc,y0,yL,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25:LN true stop_T 6 stop_d_6_25:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 115 19 [0x65b4b4033b3e10e05b3e10e055f85f8599b4b4f2961e0b2b2fd36a9fd36b9f19fd36c6f296fd36df199099b2fd3b62fd3b6f672b3b39909fd36f906b322fd370,0x6c7e00fd371b3fd3b70fd3b7a2fd35e990ab2e033fd173fd173afd3b7ab2e1fd3b8fd3b7fd372b30c7fd373fd3b9afd3b9fd374fd3bafd3bb11fd3bcfd3bdfd3,0xbcfd3bd03fd3befd3be]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26:List (List Nat):=[[y1,y3C,y2,y4,yL,y5,y3],[y1V,y1,y2,yc,y0,yL,y5],[y1,y7,y2,yc,yb,yL,y5],[y1f,y1U,y2,y4,y0,y5,y3],[y1V,y1f,y2,y4,y0,y5,y3],[y1f,y7,y2,yc,y0,y5,y3],[y1f,y7,y2,yc,y0,y5],[y8,y1f,y7,y2,y0,y5,y3],[ye,y1,y1S,y7,y4,y5,y3],[y1,y1S,y7,yc,y0,y5],[ye,y1,y7,y2,y1h,y5,y3],[ye,y1,y2,y1h,y5,y3],[y1,y7,y2,yc,y0,y6E],[yM,ye,y1,y7,y2,yc,y5],[ye,y1Q,y1,y2,y4,y5,y3],[yM,ye,y1,y2,yC,y5,y3],[yM,ye,y1,y2n,y2,y5,y3],[yM,ye,y1,y2,yc,y5,y3],[yM,y8,ye,y1,y2,y5,y3],[yM,y40,y1,y2,y4,y5,y3],[yM,y1,y1U,y2,yc,y0,y5],[y5X,y1,y2,y4,y0,y5,y3],[yM,y1V,y1,y2,yc,y0,y5],[y1,y7,y2,yG,yC,y0,y5],[yl,ye,y1,y7,y2,yC,y5],[y2N,y1,y2,yC,y0,y5,y3],[y5P,y1,y7,y2,yC,y0,y5],[yl,ye,y1,y2n,y7,y2,y5],[y39,ye,y2,y4,y0,y5,y3],[ye,y1,y2A,y2,y4,y5,y3],[ye,y1,y7,y2,y4,yE,y5],[ye,y1,y1P,y2,y4,y5,y3],[ye,y1,y7,y2,y4,yq,y5],[y1,y7,y2,y1d,y0,y5,y3],[ye,y1,y7,y2,yc,yb,y5],[yl,ye,y1,y7,y2,yc,y5],[ye,y1,y7,y2,y1d,y0,y5],[y1,y7,y2,y1d,y0,y5],[yl,y8,ye,y1,y7,y2,y5],[ye,y2G,y1,y7,y2,y4,y5],[y8,y3T,y1,y2,y0,y5,y3],[y1,y15,y2,yC,y0,y5,y3],[yl,ye,y1,y2,yC,y5,y3],[y9X,y1,y2,yC,y0,y5,y3],[y1,y9Y,y2,yC,y0,y5,y3],[yl,ye,y1,y2n,y2,y5,y3],[ye,y1,y2,y4,yE,y5,y3],[ye,y1,y2,y4,yq,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26:LN true stop_T 6 stop_d_6_26:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 131 106 [0xfd3bffd3bf0afd37600fd378ae09e2fd2c3f249e4fd37af4dfd176e009e0339e0f4d9e2fd37bfd2a9242e111f612339e2339e3fd3b9f4dfd2a9b3fd37cfd3c1f,0xd3c212fd3c12fd3c22fd3bcf61b32fd3bd230500fd3c3fd3c350fd3800fd3c4fd3816fd382fd383504e02fd384fd3b62fd385fd279b3fd386fa36fd3c5b3fd3c,0x50fd3b7fd387f4db3fd3880fd3b8f49fa3fa3fd3b8b3fd1aefd1aeb3e0fd2c4fd38ab3e0fd3c60fd38bfd3c4fd38cfd35ffd3c7022]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27:List (List Nat):=[[ye,y1,y2,y1d,y0,y5,y3],[y1,y2,y1d,y0,y5,y3],[ye,y2G,y1,y2,y4,y5,y3],[y39,y7,y2,yc,y0,y5],[y40,y1,y7,y2,yc,y0,y5],[yl,y40,y1,y7,y2,y4,y5],[y1,y3C,y7,y2,yc,y0,y5],[yt,y2,y5Q,y4,y0,y5,y3],[y5R,yt,y2,y4,y0,y5,y3],[y8,yt,y7,y2,y0,y5,y3],[y8,y1,y2A,y2,y0,y5,y3],[y8,y2N,y1,y2,y0,y5,y3],[y8,y1,y7,y2,y0,yE,y5],[yz,y1,y7,y2,y0,yE,y5],[y8,y1,y2,y2s,y0,y5,y3],[y3A,y7,y2,y4,y0,y5,y3],[y54,y1,y7,y4,y0,y5,y3],[y3A,y2,y4,y0,y5,y3],[y8,y1,y1P,y2,y0,y5,y3],[y8,y1,y7,y2,yq,y0,y5],[yi,y1j,y7,y2,y4,y5],[y1,y7,y2,yc,y25,y0],[y1,y7,y2,yc,y0,y55,y5],[y56,y1,y7,y2,yc,y0,y5],[y1,y7,y2,y41,yc,y0,y5],[y1,y2,y41,yc,y0,y5],[y1,y42,y7,y2,yc,y0,y5],[y1,y42,y2,yc,y0,y5],[y8,y1,yQ,y7,y0,y5,y3],[y8,y1t,y7,y2,y0,y5,y3],[y8,y1,y3E,y7,y0,y5,y3],[y8,y1C,y1,y7,y2,y0,y5],[y1,y2,y9Z,y4,y0,y5,y3],[ya0,y1,y2,y4,y0,y5,y3],[y57,y1,y7,y4,y0,y5,y3],[yt,y2,y1l,y0,y5,y3],[y1,y2,y1l,y0,yE,y5],[y1,y2,y1l,yq,y0,y5],[ya1,y2,y1l,y0,y5,y3],[y1,yQ,y2,y1l,y0,y5,y3],[yt,ya2,y2,y4,y0,y5,y3],[y8,y1i,y1,y2,y0,y5,y3],[y8,y1O,y1,yQ,y0,y5,y3],[ya3,yt,y2,y4,y0,y5,y3],[y8,y6F,yt,y2,y0,y5,y3],[y8,y2L,yt,y2,y0,y5,y3],[ya4,yt,y2,y4,y0,y5,y3],[ya5,yt,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27:LN true stop_T 6 stop_d_6_27:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 173 59 [0xfd279b3e5fd3c866fa3e0fd1aefd3c7100fd168fd168fd1af3fd168fd1683e0fd1affd1affd168e103300afd3bf3fd38e0221105fd38f5009fd39002200a22f,0xd39109fd3c992fd393b2fd395fd3969939e1fd3ca20fd3ca003f4a00292fd3991e00e2f1901e00f4b0e19e2339e33e69e73e19e0339e3b2b22009fa19030fa20,0x1033fd1b002500220e3250e450e3502500220e0255002f68505fd3a3505]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28:List (List Nat):=[[yt,ya6,y2,y4,y0,y5,y3],[y8,y58,yt,y2,y0,y5,y3],[yt,y5T,y2,y4,y0,y5,y3],[y2r,yt,y2,y0,y5,y3],[yt,y2,y3n,y0,y5,y3],[ya7,yt,y2,y4,y0,y5,y3],[y2c,yt,y2,y4,y0,ya8,y3],[y2c,y6G,yt,y2,y4,y0,y3],[y6G,yt,y2,y4,y0,y3],[y8,y2c,yt,y2,y0,y5,y3],[yt,y1M,y2,y0,y5,y3],[yt,ya9,y2,y4,y0,y5,y3],[yt,y1q,y2,y4,y0,y5,y3],[yt,y2,yS,y0,y5,y3],[y1,yaa,y2,y4,y0,y5,y3],[y1,y3a,y2,yS,y0,y5,y3],[yab,y1,y2,y0,y5,y3],[y1,y1M,y2,y0,yE,y5],[y8,y1,y2A,y2,y0,yE,y5],[y1,yQ,y2,y0,yE,y5,y3],[yz,y1,y2,yq,y0,yE,y5],[y1,y2,yq,y0,yE,y5],[y1,yH,y2,y0,y1N,y5,y3],[y1,yH,y2,y11,y0,y5,y3],[yac,y1,yH,y2,y0,y5,y3],[yW,y1i,y1,y2,y0,y5,y3],[y1,yH,y2,y5U,y0,y5,y3],[y1,yad,y2,y4,y0,y5,y3],[y1,yH,y2,yS,y0,y5,y3],[y1,y2,y4,yae,y0,y5],[y1,yQ,y2,y0,y1N,y5,y3],[y1,yQ,y2,y18,y0,y5,y3],[y1,y2,y11,yq,y0,y5],[y54,y8,y1,y2,y0,y5,y3],[y43,y8,y1,y2,yq,y0,y3],[y8,y1,y2,yq,y0,y59],[y43,y8,y1,y2,yq,y0],[y1,y1c,y4,yq,y0,y3],[y1,y1q,y2,y4,yq,y0,y5],[y1,y2,yS,yq,y0,y5],[y1,y6H,y2,y4,y0,y5,y3],[y3D,y6I,y2,y4,y0,y5,y3],[y6I,y2,y4,y0,y5,y3],[y3D,y1,y2,yaf,y0,y5,y3],[yw,y1,y2,y4,y2P,y0,y5],[ye,y1,y2,yc,yb,y5,y3],[y1,y2,yag,y0,y5,y3],[y44,y1,y2,yc,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28:LN true stop_T 6 stop_d_6_28:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 177 59 [0x50e02f4c202e0050024e100505fa405fd3ccfd0f05fd0f05fd0f0505e00200b3b300502050250020e4b2b20e22b2e0002b2b29b2fd3a6fd3c9b20b49fd0eafd0,0xea9e6005e29f022fd3a825e100b2559e53020ec9e00fd3cd0e35e090e3fd0d0fd0d0090fd3ce0e5fd3cf09fd3a9fd3d099fd3d1fd3d20e49e30fd3cd0e4909e0,0x50050e15e00e24e00e2fd3d32fd3d40f12f12b2e0ae099ae0b4b439e43]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29:List (List Nat):=[[y1,y3U,y2,y4,y4Z,y5,y3],[y5V,y1K,y2,y4,y0,y5,y3],[y1,y1K,y2,y1h,y0,y5,y3],[y50,y3V,y1,y2,y4,y5,y3],[y1,y1K,y2,yC,y0,y5,y3],[y8,y1,y45,y2,y0,y5,y3],[y8,y1,y53,y2,y0,y5,y3],[y6J,y8,y1,y2,y4,y0,y3],[y3X,y1,y2,y3Y,y0,y5,y3],[y8,y1,y2,y0,y6K,y5],[y8,y1,y2,y6L,y0,y5],[y44,y8,y1,y2,y4,y0,y3],[y2v,y1,yQ,y2,y0,y5,y3],[y16,y1,y2,y1G,y0,y5,y3],[yz,y1,yah,y2,y0,y5,y3],[y16,y1,yQ,y2,y0,y5,y3],[yz,y16,y1,y2,yq,y0,y5],[y8,yai,y1,y2,y0,y5,y3],[yaj,y8,y1,y2,y0,y5,y3],[yl,y8,y1,y2,y1G,y5,y3],[y1,y2,yak,y0,y5,y3],[yA,y1t,y1,y2,y0,y5,y3],[yA,y1t,y2,y0,y5,y3],[yz,y1,y6M,y2,y0,y5,y3],[y1,y6M,y2,y0,y5,y3],[y1t,y1M,y2,y0,y5,y3],[y8,y3W,y1,y2,yq,y0,y5],[y8,yal,y1,y2,y0,y5,y3],[y8,y1,yQ,y2,yq,y0,y5],[y8,yam,y1,y2,y0,y5,y3],[yz,y8,y1,y2,yq,y0,y59],[y8,y3B,y1,y2,y0,y5,y3],[y8,y5Z,y1t,y2,y0,y5,y3],[y8,y3B,y1t,y2,y0,y5,y3],[y8,y58,y1t,y2,y0,y5,y3],[y8,y2c,y1t,y2,y0,y5,y3],[y6J,y8,y1,y2,y0,y3],[y8,y1,yan,y2,y0,y5,y3],[y8,y1,y6N,y2,y0,y5,y3],[y8,y6O,y1,y2,y0,y5,y3],[y8,y57,y1,y2,y0,y5,y3],[y8,y1,y6P,y2,y0,y5,y3],[y8,y2m,y1,y2,y0,y5,y3],[y8,y32,y1,y2,y0,y5,y3],[y44,y8,y1,y2,y0,y3],[yao,y1,y2,y4,y0,y5,y3],[yap,y1,y2,y4,y0,y5,y3],[y3b,yd,y1,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29:LN true stop_T 6 stop_d_6_29:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 88 24 [0xfd3d5fd3ad5fd3d55e099b320e230e13e10e1395b722b2fd25ffd3ae220b3b30e32e095b3090e1b2b20e22e000b3b30e12250e0fd3d602fd3affd3b00e05e099,0x20fd3d70303afd3b13399330]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30:List (List Nat):=[[yaq,y1,y4,y0,y5,y3],[y1,y2,yar,y4,y0,y5,y3],[y1,y2,yy,yb,y0,y5],[y2m,y1,y2,y18,y0,y5,y3],[yw,y1,y2,yy,y18,y0,y5],[yw,y1,y2,yy,y0,y5],[yas,y1,y2,y18,y0,y5,y3],[y1,y2,yy,y18,y0,y5,y3],[y1,y2,yy,y18,y0,y5],[y1,y2,yy,y0,y5,y3],[y6Q,y1,y2,y18,y0,y5],[y1,yQ,y2,y11,y0,y5,y3],[yat,y1q,y2,y4,y0,y5,y3],[y1,y1q,y2,yau,y0,y5,y3],[y1,y2,yav,y0,y5,y3],[yaw,y2,yS,y0,y5,y3],[y1,yax,y2,yS,y0,y5,y3],[y1,y6H,y2,yS,y0,y5,y3],[yay,y2,y4,y0,y5,y3],[y1,y2,yaz,y0,y5,y3],[y1,yaA,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30:LN true stop_T 6 stop_d_6_30:=lSF (nl:=542) (nx:=stop_x_5) (dH stop_P 83 117 [0x2b2b22e09e82e05fd260229e155fd2619e62a2b459929e329e355f849e72e055992a5b2b251cc15fd2ac5fd1666602500200302544aa2a5b42922]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ (((stop_d_6_7 ++ stop_d_6_8) ++ (stop_d_6_9 ++ stop_d_6_10)) ++ ((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ stop_d_6_14)))) ++ ((((stop_d_6_15 ++ stop_d_6_16) ++ (stop_d_6_17 ++ stop_d_6_18)) ++ ((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ stop_d_6_22))) ++ (((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26)) ++ ((stop_d_6_27 ++ stop_d_6_28) ++ (stop_d_6_29 ++ stop_d_6_30)))))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa (LNa (LNa stop_l_6_0 (LNa stop_l_6_1 stop_l_6_2)) (LNa (LNa stop_l_6_3 stop_l_6_4) (LNa stop_l_6_5 stop_l_6_6))) (LNa (LNa (LNa stop_l_6_7 stop_l_6_8) (LNa stop_l_6_9 stop_l_6_10)) (LNa (LNa stop_l_6_11 stop_l_6_12) (LNa stop_l_6_13 stop_l_6_14)))) (LNa (LNa (LNa (LNa stop_l_6_15 stop_l_6_16) (LNa stop_l_6_17 stop_l_6_18)) (LNa (LNa stop_l_6_19 stop_l_6_20) (LNa stop_l_6_21 stop_l_6_22))) (LNa (LNa (LNa stop_l_6_23 stop_l_6_24) (LNa stop_l_6_25 stop_l_6_26)) (LNa (LNa stop_l_6_27 stop_l_6_28) (LNa stop_l_6_29 stop_l_6_30)))))
def stop_x_6:=t16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6:1461=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[yp,y1x,y1,y4,y0,y5,y3],[y5Y,y1x,y1,y2,y4,y0,y5,y3],[y4L,y1,y2,y4,y0,y5,y3],[y1x,y1,y2,y4,y0,y5,y3,yaB],[y1w,y1x,y1,y2,y4,y0,y5,y3],[y1w,y1,y2,y4,y0,y5,y3],[y8,y1x,y1,y2,y0,y5,y3],[y1x,y1,y2,y4,y0,yN,y5,y3],[yO,y1x,y1,y2,y4,y0,y5,y3],[yJ,y19,y2,y4,y0,y5,y3],[y4U,y1,y2,y4,y0,y5,y3],[yaC,y19,y1,y2,y4,y0,y5,y3],[y8,y19,y1,y2,y0,y5,y3],[y19,y1,y2,y4,yX,y0,y5,y3],[y19,y1,y2,y4,yb,y0,y5,y3],[yaD,y8,y1,y2,y0,y5,y3],[yz,y8,yY,y1,y2,y0,y5,y3],[y1Y,y8,yY,y1,y2,y0,y5,y3],[y8,yY,y1,y2,yX,y0,y5,y3],[y27,y8,yY,y1,y2,y0,y5,y3],[y8,yY,y1,y2,yb,y0,y5,y3],[yl,y8,yY,y1,y2,y0,y5,y3],[yaE,y1,y2,y4,y0,y5,y3],[y1u,yY,y1,y2,y4,y0,y5,y3],[y60,y1,y2,y4,y0,y5,y3],[yY,y1,y2,y4,y0,y3c,y5,y3],[yaF,y1,y2,y4,y0,y5,y3],[y6R,y1,y2,y4,y0,y5,y3],[yY,y1j,y2,y4,y0,y5,y3],[y2B,yY,y1,y2,y0,y5,y3],[y51,y1,y2,y4,y0,y5,y3],[yY,y1,y2,y11,y0,y5,y3],[y61,y1,y2,y4,y0,y5,y3],[yY,y1,y2,y4,y25,y0,y3],[y6S,y1,y2,y4,y0,y5,y3],[yY,y1,y2,yS,y0,y5,y3],[yY,y1,y2,y4,y2o,y0,y5,y3],[y1,y2,y4F,y4,y0,y5,y3],[y8,y1,y2,y46,y0,y5,y3],[y1,y2,y46,y4,y0,yN,y5,y3],[yO,y1,y2,y46,y4,y0,y5,y3],[y8,y1,y2,y5a,y0,y3],[y1,y2,y5a,y4,yb,y0,y3],[y9,y2,y1v,y4,y0,y5,y3],[y1,y2,y4F,y1v,y4,y0,y5,y3],[y6T,y1,y2,y1v,y4,y0,y5,y3],[y6T,y1,y2,y4,y0,y5,y3],[y1,y2,yaG,y1v,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 630 90 [0x7e1b0e02e2f2c2f50fd0d220f2c2e0b0b0442e30032bc44f352e0bc2c520fd032f10f502e01001bce1022070073fd1bd0e0fd1be3322b0b0bce1fd0d4e0f6ff3,0x922f2df142e2c52c52bd2e0003220e02f6ff39c5b7e02003033f2d3f26322c5300f140e2c9c9b0b0007e1c9f3a200b0077002e300370072b02b04e02f6922b02,0xb0030e4f3a0e02b5b520e1b7e12baba21203271712e10e02e20e020fd0d6e22b7b7f70b7f51c0022b7b7f15b7f1a0f2ebb2b7b420f3b3b7b7f162b7a2b5b7b7f,0x170f200f41b0e04e02f2f2b00e07701001b000b44e1bab4e17731f3b11b01022070072003b000f521e1fd0d8f16b07370fd0d9fd0dab0e04e02f532b00e07703,0x3100144aa110e371e00e61e00e470e41e10e7701e20e811001e10e71011b0e00e227720e74400fd0dbfd0db0e32b5b520e7fd0db0fd0dcfd0dc0011b010220,0x70073003200bce2fd0ddf17110e05503baba31e1b000fd0dee4fd0d0f20b0e00e221120e6b04400f11f110e32aa20e7f110f2a0e027b07a220b0021e402e3003,0x11b22e5620c5e36e52003200b320017b001122630e26e13e1505006e33e3b9e80e06e53edb00b00bee53e505053e11e1011f30af3100f32faa7e500f3c1e3c9e,0x2f72fd1d71e1f3c1e02b21f5400721f691200b00770022f732e002e000371e82f692e110f0cf0cf74f0c3fd0e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[yaH,y1,y2,y1v,y4,y0,y5,y3],[y8,y1,y2,y1v,y0,y5,y3],[y1,y2,y1v,y4,yX,y0,y5,y3],[y1,y2,y1v,y4,yb,y0,y5,y3],[yK,yp,y9,y4,y0,y5,y3],[yK,y1L,y9,y2,y4,y0,y5,y3],[yK,y9,y2,y4,y0,y5,y3,y14],[yK,yd,y9,y2,y4,y0,y5,y3],[y8,yK,y9,y2,y0,y5,y3],[yK,y9,y2,y4,yb,y5,y3],[yK,y9,y2,y4,y0,yN,y5,y3],[yO,yK,y9,y2,y4,y0,y5,y3],[yaI,y8,y1,y2,y0,y5,y3],[yz,y8,yK,y1,y2,y0,y5,y3],[y8,yK,y1,y2,yX,y0,y5,y3],[y8,yK,y1,y2,yb,y0,y5,y3],[y1,y2,y4,y0,yaJ,y5,y3],[y2M,yK,y2,y4,y0,y5,y3],[y1u,yK,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y0,yaK,y5,y3],[yaL,y1,y2,y4,y0,y5,y3],[yK,y1,y2,y11,y0,y5,y3],[y63,y1,y2,y4,y0,y5,y3],[yK,y5b,y2,y4,y0,y5,y3],[yK,y1,y2,yS,y0,y5,y3],[yK,y1,y2,y4,y2o,y0,y5,y3],[y1w,y9,y1,y2,y4,y0,y5,y3],[y1L,y1x,y1,y2,y4,y0,y5,y3],[y1x,y1,y2,y4,y0,y5,y3,y14],[yd,y1x,y1,y2,y4,y0,y5,y3],[y10,y9,y1,y2,y4,y0,y5,y3],[yp,y1L,y1,y2,y4,y0,y5,y3],[yp,y1,y2,y4,y0,y5,y3,y14],[yp,yd,y1,y2,y4,y0,y5,y3],[yp,y9,y1,ym,y4,y5,y3],[yp,y9,y1,y6,y4,y0,y5,y3],[yp,y9,y1,y6,y4,y0,y3],[yp,y9,y1,y7,y4,y0,y5,y3],[y8,yp,y9,y1,y2,y0,y5,y3],[yp,y9,y1,y2,y4,yb,y5,y3],[yp,yg,y2,y4,y0,y5,y3],[y64,yp,y1,y2,y4,y0,y5,y3],[y10,yp,y1,y2,y4,y0,y5,y3],[y10,y1,y2,y4,y0,y5,y3],[y65,yp,y1,y2,y4,y0,y5,y3],[y1,y2U,y2,y4,y0,y5,y3],[yp,y1,ym,y4,y0,y5,y3],[yp,y1,y6,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 709 7 [0x30fd0e10e360e1f720e46e12b5b520e1660b32baba203fd0e20fabfd1d71e22b2114e5f304e4bdbdf3df551fd0570af327facf56b8fadfaeb811f36f36faa01,0xbff57f75f5800f76b3b8b8b7b5e0b7e1b5b5b7e1f72b7b7f3db7e000f56f75b7e1f77b3b6b60e11aa1e1fd1d71f5577faef581e1bbe0f7711f030e0f787fb0b0,0xf79b81f7aa0660e52e20e06e00e0602206e1f3e266f59c02005f765b4b42030f5a0f3f6aa203f7711b00b001e30202bab4e70011b4e33b03b0e24e00e1223b0b,0x344cff5abff1373ba71033fabf3fbe1e0b00b001e30a0202afb1ae530031e10e91e10e71e10e01fd0db0e42b5b520e2fd0db030e1fd0dbfd0db00b3b300fd0d,0xbfd0db0eb21120e2f13f130e1f780e0caca0e1f130e4b0b00b0e20e0b0e00b0b0004400f110e42aa20e2f11030e1f11f1100f790e0f11f11007aa22a03b00f7a,0x700710700c6bcf5022b022fd1f02e1bc12c522fd1f1fd032fb22e0f7b01010c64f333007fd057037f40f07aa4bcbc071f7cf5bf5c1f5dbdfb3bdbcbc07f36044,0xf7df21f7efb4fd1fefb57e04e77472e04fd0d22700224f21f21f07b07e144077f334e1fb64f074f42e24f7c4fb47447e017474f42f42fd201fb747022f5bfd1f,0xeb042fd0e5460b50b522f5dfb5f3d2fd2010b6077f552fb777b0b0bde27e0fd2034ba4fd2044a4e3bd1e0fd205fd20611fd2071bdfb9071f40fd20344f07071f,0x7df21fd209fd20444fba4bce0fbbbc1f7fbc022001103fd20d0e0fd20e334e1bcfbcfbdbcbcfc5fbefc5fc51f5cfd212bd17aa4fd2134e6220077030034bc4fd,0x214f804e1fd08efd21671e27e517712e1121fd0d227fd20540e02f0740f21e04fbcfd214477f07f077e02e177f07fd217f07f21f21f07f42fbff071f211f07f2,0x1f07f21]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[yp,y1,y6,y4,y0,y3],[yp,y1,y7,y4,y0,y5,y3],[y8,yp,y1,y2,y0,y5,y3],[yp,y1,y2,y4,yX,y0,y5,y3],[yp,y1,y2,y4,yb,y0,y5,y3],[yV,yp,y1,y2,y4,y0,y5,y3],[yp,y1,y2,y4,y0,yN,y5,y3],[yO,yp,y1,y2,y4,y0,y5,y3],[y2M,y9,y2,y4,y0,y5,y3],[yaM,y9,y1,y2,y4,y0,y5,y3],[yd,y6U,y1,y2,y4,y0,y5,y3],[y4H,y9,y1,y2,y4,y0,y5,y3],[y9,y66,y1,y2,y4,y0,y5,y3],[y1L,y17,y1,y2,y4,y0,y5,y3],[y1L,yd,y1,y2,y4,y0,y5,y3],[y1L,y9,yh,y2,y4,y0,y5,y3],[y1L,y9,y1,ym,y2,y4,y5,y3],[yo,y1L,y9,y1,y2,y4,y5,y3],[y8,y1L,y9,y1,y2,y0,y5,y3],[y1L,y9,y1,y2,y4,yb,y5,y3],[yl,y1L,y9,y1,y2,y4,y5,y3],[y1H,y9,y2,y4,y0,y5,y3],[y17,y1,y2,y4,y0,y5,y14],[yd,y17,y1,y2,y4,y0,y5,y3],[yd,y17,y1,y2,y4,y0,y5],[y1H,y17,y2,y4,y0,y5,y3],[y2j,y1,y2,y4,y0,y5,y3],[y67,y17,y1,y2,y4,y0,y5,y3],[y17,y1,y6,y2,y4,y0,y5,y3],[y17,y1,y6,y2,y4,y0,y3],[yr,y17,y1,y2,y4,y0,y3],[y17,y1,y7,y2,y4,y0,y5,y3],[y8,y17,y1,y2,y0,y5,y3],[y9,yh,y2,y4,y0,y5,y14],[y9,y1,ym,y2,y4,y5,y3,y14],[yo,y9,y1,y2,y4,y5,y3,y14],[y9,y1,y6,y2,y4,y0,y3,y14],[y9,y1,y7,y2,y4,y0,y5,y14],[y9,y1,y2X,y2,y4,y0,y5,y3],[y8,y9,y1,y2,y0,y5,y14],[y2r,y9,y1,y2,y0,y5,y3],[y9,y1,y2,y4,yb,y5,y14],[y9,y5c,y2,y4,y0,y5,y3],[y9,y1,y3m,y4,y0,y5,y3],[y9,y1,y2,y3n,y0,y5,y3],[y9,y1,y2,y4,y0,y69,y3],[y4I,yd,y1,y2,y4,y0,y5],[y1A,y9,y1,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 682 61 [0x7e2fd206f0748f21f214fd0e74f42e07e0fbafbd4fd2134f8047e0fd2197eafd0e7f42e0f0711fc0f07fc1f07fd21cfd0e711f42e3f81fc21fc311fd20740e02,0x334004477f82772e1f07f0777fd0e8fd0e5e0fc411202022bde3fb9bdb52e06603003fbe33fd216b7e122b7fbff81b7b7fc4b7104703022f0710470022fc2244,0x77f83fd223bd1fc3b4300330f07e144fd2244fd225fd226bda03f070e072770e172b0b44e432b04e02cf22b0bfb4e000b00e0c60322b0220032e0d97007711fd,0x3ef4034c60e2fd2270220e2fd22703fd228d90e0fd2290220fd2280e172770e17211002e0a2b04e02bb22b0e140e320fd22a004e00e3f84a0fd0ea20e0fd22c,0xfd22d2b0b042e2d94e10e02a44bb2b000b0e0022007703003bce04e12e04fd22efd22f44fd2304f12fc7022fd2322fc8237fd22e30030b004e0fd234434e0774,0x4fd22f4550e04bcbe400f864f1df430e24e50e240e0277bcbcfd230bc0b0f86fd0eb0e520266fc70e320c0f430e2b00e24e40e3fb84472212c520f87f8817b0b,0x7f5ebdfc9fb8f7c44bc447fd23bfd23c7fd23db9fd23efd23fb9122fb8f5bbcb012fd23bc911fb8fb8bcfb8f5cfb81471fd23c0e7202fd0ecfd0ecf5dfd0ecf,0xd0ec0e120c00f560022002f5efd23d0ea202fd0edfd0edfb3fd0edfd0ed0e6fad0022002fc9fd23e0e020fd0eefd0ee0e1200fae0e02002fd240fd23f0e220e2,0x70e22070e170e02b04e00e22024e10eb20f890b0b00e022002b04e00e22024e10eb20fca0b0b00e022002b04e00e22024e10eb20fd2430b0b00e022002b04e00,0xe3fd244fd22a0e24f8940fca0e02e10fd2430fd2454e00077117c60bcf7d4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[yd,y9,y1,y2,y4,y0,y1X,y3],[yd,yT,y9,y1,y2,y4,y0,y3],[yT,y9,y1,y2,y4,y0,y3],[yd,y9,yh,y2,y4,y0,y5,y3],[yd,y9,yh,y2,y4,y0,y5],[yd,y9,y1,ym,y2,y4,y5,y3],[yo,yd,y9,y1,y2,y4,y5,y3],[yd,y9,y1,y6,y2,y4,y0,y3],[yr,yd,y9,y1,y2,y4,y0,y3],[yd,y9,y1,y7,y2,y4,y0,y5],[y1b,yd,y9,y1,y2,y4,y0,y5],[y8,yd,y9,y1,y2,y0,y5,y3],[y8,yd,y9,y1,y2,y0,y5],[yd,y9,y1,y2,y4,yb,y5,y3],[yd,y9,y1,y2,y4,yb,y5],[yd,y9,y1,y2,y4,y0,yN,y5],[yO,yd,y9,y1,y2,y4,y0,y5],[y10,yd,y1,y2,y4,y0,y5,y3],[yd,y1A,y1,y2,y4,y0,y5,y3],[y1A,y1,y2,y4,y0,y5,y3],[y6a,yd,y1,y2,y4,y0,y5,y3],[yd,y1,y2,y4,y0,y1X,y3],[yd,yT,y1,y2,y4,y0,y5,y3],[yd,yT,y1,y2,y4,y0,y3],[yd,y1,ym,y2,y4,y0,y5,y3],[yd,y1,y6,y2,y4,y0,y5,y3],[yd,y1,y6,y2,y4,y0,y3],[yr,yd,y1,y2,y4,y0,y3],[yd,y1,y7,y2,y4,y0,y5,y3],[yd,y1,y7,y2,y4,y0,y5],[y1b,yd,y1,y2,y4,y0,y5],[y8,yd,y1,y2,y0,y5,y3],[y8,yd,y1,y2,y0,y5],[yd,y1,y2,y4,yX,y0,y5,y3],[yd,y1,y2,y4,yb,y0,y5,y3],[yd,y1,y2,y4,yb,y0,y5],[yV,yd,y1,y2,y4,y0,y5],[yd,y1,y2,y4,y0,yN,y5],[yO,yd,y1,y2,y4,y0,y5],[y9,yh,ym,y2,y4,y5,y3],[yo,y9,yh,y2,y4,y5,y3],[y9,yh,y6,y2,y4,y0,y5,y3],[y9,yh,y6,y2,y4,y0,y3],[yr,y9,yh,y2,y4,y0,y3],[y9,yh,y7,y2,y4,y0,y5,y3],[y9,yh,y7,y2,y4,y0,y5],[y1b,y9,yh,y2,y4,y0,y5],[y8,y9,yh,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 864 2 [0xba0e0c6fd22c0fd246fd247fd248fd24900fd0effd0cee0fd22dfd245fd24afd24bfd24c3c6e3fd24dc6c6fd0effd0effb2fd0defd0def7e0550e0f8400fd0c,0xefd0cef57fd0f0fd0f00fd0cefd0ef0fd24efd0cefd24ffd250fd0d0e0fd251fd252fd0d0010e1fd24e0e0c0fd253fd254c00e1440b0fd246fd24ab0e34e2c01,0x770fd05dfd24f0422170fd255f8b17fd05efd250b0f8c017fd258c6f33771bcfb44e0fd259fd25afd25bfd25c0010e04e0fd25dfd25e01e022bcfd1feb02fd25,0x922b0220110b50e1fd251200fd253c02c0e02e50e0fd0f1c0e0fd248fd24b2c02f41f41fb5f41f41200fd228c0f75c0c02e0f8cfd25afd25d010e1fd2520e0fd,0x254c2fd0ea200f36c2e0fd249fd24cc2e2f582e2fd25ffd25bfd25e2200220d9d92b02200d9070f360fd2604bcf7ffd261fd262fd263fcbbcf7fbcfccfcdfd26,0x7020fd268fd2691001f7fbc02207007fd26a330fd26b003200bce2f8dbcfd0ddfd26d0fd26efd22703fce0e1fd261f6ef6efcc0e5fd26e03fd22c0e0fd2700fc,0xf00fd2720e4f8efd2740e130020fd275d9d90e0fd0cee1fd262fd0defd0defcd0550e03fd0cefd22df84fd267fd276d9d9fd0cefd0cefd277fd278fd0d0e0fd2,0x79f8ff90fd27cfd0d01177cdce2e03fd27dfd27e3fbc730030fd27fd9d90f91fd281d9d910013fd282fd283fd284fd285fd26733fd263bcfbdbce20550e01744,0xbcfd286bcbc00d9d9bcfd287fd288bcbcfd0f3e0fd289f92fd28bfd28c00fd28dfd28e0e2bc0e3bce10e54e1bcbc0e1fd28ff600bce027f8d030fd291fd28700,0xfd0f4fd292fd0f4fd0f4bce12bce0fd2680e01fd272fd277b0bcbcf93002e1d9d9bcf91fd288bcbc04e00bc00fd2940e020e1770e2fd278bcbc0e9fbe66fd26d,0xe6fd27903220e1fd2890fd29200f41200c00e120020e1c0e0fd29520202e20e0c0e1fcbf41f41fd269f410c0c0fce0f8e0fd275f8fc0e92fd0f1fd0f12fd281,0xf9200fd28ff41200fd0f10e232e0d90e330afd0ea20e2120012fd274f9022b022c2c2fd296fd28bf602e2d90b0e00fd29700fd2980e0220e1fd27cfd28c0e220,0xe0d9d90d90d90e0220e0fd2990e0fd29a00fd29b0e020e3d9d90d90e0d90110074e7c5e0b0b04c5f344e2c5f9477b0b000b0b07b0bdfd29ebdbdb0fd29fb0e17,0x7b0bde07e1bdf950fd2a1b00b00fd2a210101fd2a34e3004fd2a44e1b9011077007e0fd2a5f44774b9b9f45f4640e070e110e24e10e010e07e10e4fd2a9b0007,0x7f34b0fd2a50c9f61fd2ab4e01014fd2ac4e47e404c90110e0f964e1fd2a2f444e0c9440e070e510e070e1107e10ebb50e2fd2530b700b50e0f94f95f450f610,0xe2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y9,yh,y2,y4,yX,y0,y5,y3],[y9,yh,y2,y4,yb,y0,y5,y3],[y9,yh,y2,y4,yb,y5,y3],[yl,y9,yh,y2,y4,y5,y3],[y9,y1,yk,y2,y4,y5,y3],[y2t,y9,y1,y2,y4,y5,y3],[y8,y9,y1,ym,y2,y5,y3],[y9,y1,ym,y2,y4,yN,y5,y3],[yO,y9,y1,ym,y2,y4,y5,y3],[y9,y1,y2,yv,y5,y3],[y9,y1,y2,y4,yB,y5,y3],[yo,y8,y9,y1,y2,y5,y3],[yo,y9,y1,y2,y4,yN,y5,y3],[yO,yo,y9,y1,y2,y4,y5,y3],[y9,y1,y2,yZ,y4,y0,y5,y3],[y1,y2,yZ,y4,y0,y5,y3],[y1e,y1,y2,y4,y0,y5,y3],[ya,y9,y2,y4,y0,y5,y3],[yn,y9,y1,y2,y4,y0,y5,y3],[y9,y1,y6,y7,y4,y0,y5,y3],[y8,y9,y1,y6,y2,y0,y5,y3],[y9,y1,y6,y2,y4,yb,y5,y3],[yl,y9,y1,y6,y2,y4,y5,y3],[y9,y1,y6,y2,yZ,y4,y0,y3],[y1,y6,y2,yZ,y4,y0,y3],[y1e,y1,y6,y2,y4,y0,y3],[ya,y9,y6,y2,y4,y0,y3],[yj,y9,y1,y6,y2,y4,y0,y3],[y9,y1,y6,y2,y4,y0,y3,yf],[yn,y9,y1,y6,y2,y4,y0,y3],[y9,y1,y6,y7,y4,y0,y3],[y8,y9,y1,y6,y2,y0,y3],[y9,y1,y6,y2,y4,yb,y0,y3],[y9,y1,y6,y2,y4,yb,y3],[yV,y9,y1,y6,y2,y4,y0,y3],[yl,y9,y1,y6,y2,y4,y3],[yr,y8,y9,y1,y2,y0,y3],[yr,y9,y1,y2,y4,yb,y0,y3],[yr,y9,y1,y2,y4,yb,y3],[yr,yl,y9,y1,y2,y4,y3],[y4L,y1,y7,y2,y4,y0,y5,y3],[y9,y1,y2,yP,y4,y0,y5,y3],[y1,y7,y2,yP,y4,y0,y5,y3],[y1,y2,yP,y4,y0,y5,y3],[y4M,y1,y7,y2,y4,y0,y5,y3],[y4M,y1,y2,y4,y0,y5,y3],[y10,y1,y7,y2,y4,y0,y5,y3],[yJ,y9,y7,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1068 54 [0xb00e21e0b00e110e5fd254010e110e0f34f62f460fd2ab0e2b0b00e110e0b040e0b0b00e210e0b0010e14e100110202e302e01122f34be2be2e01bebef3520,0x101e1221e021e04e1bc4bce2fd0d4f972e2c52b506e002662e002e0c5b7f94b72b52f97b7b7074422c501e0211442e1fd0f5fd0f5fd2292f872fd255b01e144,0xf9822bde4fd29ebde321f22e7fd2b12fd0f52fd2b2fd2b32fd2b42fd2b5fd2b6fd0f5fd2b7fd0f51177f88f8b11fd0f6fd0f6fd2b800bebefd29fbee4fd08ee0,0xfd2b9fd2b5fd08efd2ba11fd0f7fd0f72b5b52fd2b5b5b7e2b5b52b5fd2bab7fd2bbbdbdb5b566f5ef8cb7b7f95b7e00fd2b6fd2bc17b0fd2bdbd0fd2b7f9934,0x4011fa5fd0f910c6c61f990fd0fafd0fafa5f9944fd2a1fa50707fd0fbe1fd2befd0fb02200110c6e14e0fd2bf00fd27efd0fce2fd2c0c6fd0fdfd2c1fd2c2c6,0xfd0fd2b0e07720e022fd2c32e002e100277220e02fd2c4fd2c54e02e0b0c2c2b04e02f5f22b0fd0fec6e2b0e00700b0e4fd2c6b0b07e0b070b9e23b00bfbfb03,0xb000fd27f7e1b0b9b9fd2c7fd2c8b0bfc623fd27e3b007fd0a2fd21703fd2c9fd2cafd2be3fd2cbfbc30033f91fd2a200c1fd2cc2fd2c0236fbf30033fd2810f,0xd2c70fd2c90fd2c1200fd2c80fd2ca0fd2c2b00b00fd2ccf9944fd0fbfb63471104c64c6fd2cdfa5fd0f910c6c61f990fd0fafd0fafa5f99fd2a3fa5c6fd0fd4,0x4fd0fcfd0fcc6fd2cec6fd2cf87fd0fbe0fd0fdfd0fd7fd0fbfd0fbfd2d0fd0fb05507110fd2d100fd285fd0fce0fd2d2fd2d3fd2d44e0c604477448045fd2d5,0x54064e10884fd2d6fd2d7c6c64e0f18f1844f18c64fd2d8c644f9a44f5ff5ff48f634e114e17e04b94e2fd2dc44c6fd2cdc6e07e244fd2194b9e2433fd286bfb,0xffd2ddc677fd2de74b9b9fd2dffd2e04477374fd2ce31fc03fd2d8fd0a9fc1400fd2e1fd2dd47fd2e2bf7fd2e3b9fd2e4fd2e5fd2e6143fd28534707fd2cf3fd,0xa2fd21cfd2e7f9bf64113fd2d0f9a3f65fd2ebfd2ecfd2edfd2eef33fd2effbd0c1e2f86fd23b088fd259fd287fd2887fd2de7fd2f0fd0fffd0ff07107fd2a5,0xf4477bfbffd2e2fd2e7f9cfd2f277c1e3fd2f3f9d11fd2f5fd2f65050b9fd2f7fd2f8fd2f9b9b9fd100fd1003fd2d2f483b7e2fd201b7f81b7b7f43fd23d088f,0xd25afd289f92b9fd2dfb9b7e0fd1000f45b900fd2e3f9bb7b7fd2f3b7fd2fafd2fb1fc247008fd28b741e2fd2d3f63befb7bee000fd23f00fd25bbefd2e0bebe,0xfd101fd1010befd2fcbef46be00fd2e5f64bebef9dbef1de0fd2fa110774744fd2fdfd2feb9be1fc30fd28c00101e3fd0f3fd0f31be11fd2d44e000bc4e1bc4b,0xc001fd2f5fd2f611fd0f3fd2fb0e4b90e7b4b4b7e30e2fd25d0fd28f0b7e0b40e0b7b70e4f60040110e0be110e5fd25e010e1b40e0bebe0e11e10e011010e011,0x10110e010e11100bcfd230bcbe4f65fd102bcbc14fd2eb01fd2ac2fd2fffd30070fd2ec007fd103fd301fd103e2fd2a9fd103fd1030707fb8e0fd2cbfd2edf,0xb8fb80220fd0b4e1fd3001030037007fd103e0fd302fd303fd304fd10370fd30500337424fd2eef694e60022fd3062e002e10e023372002774c2c24e12f69224,0x12f8d034bcfd307fd2effd1041074fd307f82f93fd3084fd2f0c94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[yJ,y9,y2,y4,y0,y5,y3],[y9,y1,yk,y7,y2,y4,y5,y3],[yM,y9,y1,y7,y2,y4,y5,y3],[y8,y9,y1,y7,y2,y0,y5,y3],[y9,y1,y7,y2,y4,yb,y5,y3],[yl,y9,y1,y7,y2,y4,y5,y3],[yl,y9,y1,y7,y2,y4,y5],[y9,y4N,y1,y2,y4,y0,y5,y3],[y4N,y1,y2,y4,y0,y5,y3],[yaN,y1,y2,y4,y0,y5,y3],[y9,y6V,y2,y4,y0,y5,y3],[y9,y1,y2,y1l,y0,y5,y3],[y9,y1,y2,y4,y2w,y5,y3],[y1b,yl,y9,y1,y2,y4,y5],[yaO,y8,y1,y2,y0,y5,y3],[yaP,y8,y1,y2,y0,y5,y3],[y8,y16,y9,y2,y0,y5,y3],[yz,y8,y9,y1,y2,y5,y3],[y1Y,y8,y9,y1,y2,y5,y3],[y8,y9,y1,y2,yb,y5,y3],[yl,y8,y9,y1,y2,y5,y3],[y2f,y9,y1,y2,y4,y0,y5,y3],[y1u,y9,y1,y2,y4,y0,y5,y3],[yw,y9,y1,y2,y4,y0,y5,y3],[y1H,y9,y2,y4,yb,y5,y3],[yw,y9,y1,y2,y4,yb,y5,y3],[yw,y9,y1,y2,y4,y5,y3],[y3b,y9,y1,y2,y4,yb,y5,y3],[y9,y1,y15,y2,y4,y0,y5,y3],[y9,y1,y2,y11,y0,y5,y3],[y9,y1,y1S,y2,y4,y5,y3],[y9,y4G,y1,y2,y4,y0,y5,y3],[y4G,y1,y2,y4,y0,y5,y3],[yaQ,y1,y2,y4,y0,y5,y3],[y9,y5b,y2,y4,y0,y5,y3],[y9,y1,y1q,y2,y4,y0,y5,y3],[y9,y1,y2,yS,y0,y5,y3],[y9,y1,y2,y4,y2o,y5,y3],[y1,y3F,y2,y4,y0,y5,y3],[y8,y1,y33,y2,y0,y5,y3],[y1,y33,y2,y4,y0,yN,y5,y3],[yO,y1,y33,y2,y4,y0,y5,y3],[yaR,y1,y2,y4,y0,y5,y3],[y1,y6,y2,y4,y0,y1I,y5,y3],[y1,y6,y2,y4,y0,y1I,y3],[yr,y1,y2,y4,y0,y1I,y3],[y1,y7,y2,y4,y0,y1I,y5,y3],[y8,y1,y2,y0,y1I,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 837 58 [0x44114e104e27e044c9e1004e0fd2914e2c9c9fd309fd30a40fd2ff2befd308f961fd30b1f9cfd102e0fd30cfd30dbefd3004bc44fd2f2fd104fd1042fd3022fb,0xe6fc40fd2920fd309f612b5fd2f3f66fd303200fd30afd2ab21fd30bf9dfd0eb112fd30cfd30440044bcfd2f50fd0f4f66001e7fd3014e0bc4e1bc001fd2ccfd,0x2f61100110c60440e0bce10e5fd30f030e8bce10e120277440eb2024e00e317e10e24e10e010e07e10e320266b70ec20fd2940b70e122002b7e00e5112bee10e,0x52010e122002bee00e311010e010e11e500112e00266fd3100e320c00e1502e10020b5266fd3110e620320bb0e1202e00e050e322002fd3122e0002b5b50b7b7,0x2e00e320fd2952fd2bbfd2f70e02e10e322fd31320c0002e20fd312022020e220f7600fd2f802e20e022fd3142e00bb0e120e020e220b300fd2f90e620e720f,0x770022002fd315fd2fa020e2b50e0b5fd316b5e00e4b5b50e1c0c0b30e1c0fd2fb0f660e177004e0ba32c60e14001032e0770042070afd296a2101e00e11bbe0,0x2e0afd2fcb4b42bb2240fd31720bea2177bee1fd31822fd3192fd31a2f121b611fd240fd25f11fd105fd105f62bee0fd30bbef12fd315027271f830fd2970402,0x72fd2fd202fd0dbfd0dbfd2230ec20fd2980b30e122002b5fd2fe0e41e0014e5bc4bc1e021121e0fd30c1fd0ddfd3160c600110c6e10fd31b77fd2240e5c6e10,0xe5fb000c60e2c60e020277440eb2004e00e314e20e14e10e010e04e20e22ddddfd224ddfd225dd00fd29a04211c6202f11f11fd2260ec20fd29b0f790e122002,0xfd2bdc60e420fd106fd1060e720f7a0e122002fd31cc60e4204044aa02201e130031e1f35f9e112020c5e5b5e33003f9e33b3e23001011c2fd31ec5304004a10,0xa2fd31f2a0e077030031e14411ae30fd3203aac20fd32103003befd32211404044003fd3233fd324fd325fd3261e1fd32710505f1dfd328f1df1d001e1010e11,0x10e31e10e81e5afd327fd0eb10e3b5b50e3f9e6a6fd3280e3b50e1b5b5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[yu,y1,yk,y2,y4,y5,y3],[yu,y8,y1,ym,y2,y5,y3],[yu,y1,ym,y2,y4,yN,y5,y3],[yO,yu,y1,ym,y2,y4,y5,y3],[y1,y2,y1F,y4,y0,y5,y3],[yu,ya,y2,y4,y0,y5,y3],[yu,yn,y1,y2,y4,y0,y5,y3],[yu,y1,y6,y7,y4,y0,y5,y3],[yu,y8,y1,y6,y2,y0,y5,y3],[yu,y1,y6,y2,y4,yb,y5,y3],[y1,y6,y2,y1F,y4,y0,y3],[yu,ya,y6,y2,y4,y0,y3],[yu,y1,y6,y2,y4,y0,y3,yf],[yu,yn,y1,y6,y2,y4,y0,y3],[yu,y1,y6,y7,y4,y0,y3],[yu,y8,y1,y6,y2,y0,y3],[yu,y1,y6,y2,y4,yb,y3],[yr,yu,y8,y1,y2,y0,y3],[yr,yu,y1,y2,y4,yb,y3],[y1,y7,y2,y3G,y4,y0,y5,y3],[y1,y2,y3G,y4,y0,y5,y3],[y1,y3F,y7,y2,y4,y0,y5,y3],[yu,y1,yk,y7,y2,y4,y5,y3],[yu,y8,y1,y7,y2,y0,y5,y3],[yu,y1,y7,y2,y4,yb,y5,y3],[yaS,y1,y2,y4,y0,y5,y3],[yu,y1,y2,y1l,y0,y5,y3],[yu,y1,y2,y4,y2w,y5,y3],[yaT,y8,y1,y2,y0,y5,y3],[yu,yA,y8,y1,y2,y0,y5,y3],[yu,yz,y8,y1,y2,y5,y3],[yu,y8,y1,y2,yb,y5,y3],[yu,yw,y1,y2,y4,y5,y3],[yaU,y1,y2,y4,y0,y5,y3],[yu,y1,y1q,y2,y4,y0,y5,y3],[yu,y1,y2,yS,y0,y5,y3],[yu,y1,y2,y4,y2o,y5,y3],[y1p,y1,yk,y2,y4,y0,y5,y3],[y8,y1p,y1,ym,y2,y0,y5,y3],[yg,y1p,y2,y4,y0,y5,y3],[y1p,y1,y2,yv,y0,y5,y3],[y1p,y1,y2,y4,y0,yB,y5,y3],[yo,y8,y1p,y1,y2,y0,y5,y3],[ye,y1p,y1,y2,y4,y0,y5,y3],[yw,y1p,y1,y2,y4,y0,y5,y3],[yJ,yh,y2,y4,y0,y5,y3],[y1,yaV,y2,y4,y0,y5,y3],[y1H,yh,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 746 25 [0x121c2e11f35f351e1f35f9f22b5b7e0fd32ab3c5e1b5b5f9fb3e1c2fd32bc540c202c2e307071e102201e8fd32c00c21c2f5ffd32d11c21fd107dae324e3b9e2,0x340bfbf43400fd32024e7b9b9fd32efd32f4bfda133c20fd3211fd330fd33110031100c113fd32db5330030fd32e0fd3300c210fd32f0fd33104f18f18dafd33,0x2dae14fd333011fd107fd1071e1fd334da1e3fd335105501e1fd33600fd3241f5ff5ffd337fd33814e0334e1dafd332dae07e14b9e2433fd322774e1bfbffd33,0x9da77fd33a74b9b9fd33bfd33c4fd33433fd325100fd33dfd339fd33ebf1fd33fb9fd340fd341fd3421133fd3243fd32601fd343fd344fd345171fd335131fd3,0x461fd3471c1e21e001e0fd3277fd33a110177bfbffd33efd343fd3481e1c1e2fd349f271e15005fd100b93fd337fd1003b7e3fd10000fd328fd34bfd100b9e0f,0xd33bfd100fd1000b900fd33ffd344b7b7fd349b7fd34cfd1001befd338110e0befd33cbebe00fd341fd34511f271f1de0fd34c110e2b90e1b40b7e30e5b4b400,0xb7b70e0110e4110e11e0c21fd3460fd34d011f6914020114401e4c2002c22fd34e0c2e20130031e5c2f69fd34fc2e011a1fd347fd102c211a1fd348fd102b5fd,0x34fb5f9efd108fd108c9f9fb5fd349fd108c21e0af27fd0eb10e11e10e91e6001e10e0122b7e10eb20e0b7e10e5101e00e41e10e3112e00e0266fd3500e520c0,0xe02e10502fd351b5220fd32ab59fd109c900b50e02200b5b500fd32afd352fd3530c00e0f8500fd34b0e0220e7f9fafd34c0b5b5001bebe100a1af12fd354f1,0x2f121e1ae20e0a11c20edaa00da0e01c21c203c211da22af11f11fd31e0eb20e0fd32bada0e422c2ae10e2c2ada0e420300330304e004e1004e3bde04e274aaf,0xd06677bdfd355f01cc4e42255112455aafd10ce444fd3565f1c55030afd10d0503fd08f0550030fd355200350730035030e274e0007e00e1440e17e10e321144,0xeb2024e00e320e24e304e100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[y1C,yh,y2,y4,y0,y5,y3],[yh,y1,y2,y4,y0,yaW,y3],[yaX,y1,y2,y4,y0,y5,y3],[y6W,y1,y6,y2,y4,y0,y3],[yh,y1,yk,y2,y4,y0,y5,y3],[y8,yh,y1,ym,y2,y0,y5,y3],[y2l,y1,y2,y4,y0,y5,y3],[yg,yh,y2,y4,y0,y5,y3],[yh,y1,y2,yv,y0,y5,y3],[yh,y1,y2,y4,y0,yB,y5,y3],[yo,y8,yh,y1,y2,y0,y5,y3],[y20,y1,y2,y4,y0,y5,y3],[ya,yh,y2,y4,y0,y5,y3],[yj,yh,y1,y2,y4,y0,y5,y3],[yh,y1,y6,y7,y4,y0,y5],[y1,y6,y2,y2k,y4,y0,y3],[y20,y1,y6,y2,y4,y0,y3],[ya,yh,y6,y2,y4,y0,y3],[yj,yh,y1,y6,y2,y4,y0,y3],[yh,y1,y6,y7,y4,y0,y3],[yh,y1,y6,y7,y4,y0],[y8,yh,y1,y6,y2,y0,y3],[yh,y1,y6,y2,y4,yb,y0,y3],[yJ,yh,y7,y2,y4,y0,y5,y3],[ye,yh,y1,y2,y4,y0,y5,y3],[y8,yh,y1,y7,y2,y0,y5],[yh,y1,y7,y2,y4,yb,y0,y5],[yJ,yh,y7,y2,y4,y0,y5],[yh,y1,yk,y7,y2,y4,y0,y5],[ye,yh,y1,y7,y2,y4,y0,y5],[yh,y1,y1U,y7,y2,y4,y0,y5],[y1V,yh,y1,y7,y2,y4,y0,y5],[yh,y1,y7,y2,y4,yX,y0,y5],[yaY,y1,y2,y4,y0,y5,y3],[y2f,yh,y1,y2,y4,y0,y5,y3],[yaZ,y1,y2,y4,y0,y5,y3],[y3d,yh,y2,y4,y0,y5,y3],[yh,y1,y2,y4,y0,y3c,y5],[yw,yh,y1,y2,y4,y0,y5,y3],[yh,y1,y2,y4,y25,y0,y3],[y1,yb0,y2,y4,y0,y5,y3],[yb1,y1,y2,y4,y0,y5,y3],[yo,y1,y5d,y4,y0,y5,y3],[y1,y6,y5d,y4,y0,y3],[yb2,y1,y2,y26,y0,y5,y3],[y1,ym,y2,y26,y0,y5,y3],[yo,y1,y2,y26,y0,y5,y3],[y1,y6,y2,y26,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 826 2 [0xe110e24e10e010e04e10e14e20e04e2033004e00e034e00e44e20e021120e922440e440301140e240e24e00e7201004f3420b30f944e4220011030034bc44aa,0x4e1fd08efd3574e004e3004e3bde04e2babacc7e3bdfd3584e422ba21124baba54bdbd4fd29e4e0bd4e3fd359fd35a4010fd29f040fd35a0fd35ab500fd3570f,0xd358f95330e521120e13e040440030440e13e44e2004e30e04e30bfbf003007e10e12004407f083e00033010e010e230fd35bfd2a20e477300330e03003e003f,0xd35c3e4fd2a40e230e03fd35d338001fd0a80fd35e0e3fd35f010e4330e11805504e23e0443e00e043f293e8004e0004e03fd35c3e17e14b9e04e270e173fd36,0x13e1400440fd35d3fd3623e37e10e1f86010e130fd363fd2a50e280e03e17700c1e10fd364fd36500448830fd35e4f2907e3060e064414107e1fd3617e2fd366,0x7e3f447e13fd367300c1e0344fd3620c1e0fd36844fd369044c10e73e1b7e1f430fd1000e13f450e53b70fd364004010e14f46fd3650e0770fd3630c9fd36a10,0x740fd36b070ea60e0600fd10800fd36a0f610e2b70fd3640e114fd2ab4fd36cfd3654e004e3007fd35bfd3667e01104f96fd36cfd3680740fd36d01fd369040,0x403e0030043e04e20e83e0404e30e140044ba3e14e20e84030e410e24e10010e130440e210e010e010e04e00304e2004f6700f62fd36c004e20e03e14e204e0,0xe034e000204e302e300310012244c8c82004e40022fd36f2e002e10e02331200211224e22f00e1774e10024e23e07724e0aa7e1337ed8e303e804c1c14e17e3,0x44c1e38e20e32e40e7200b7b72200204e302e30032004e4664e00044fd3704e12fd37124004e0003400a4e5663e34e20e04e20e43e804b7e48e20445060e068,0xe1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[y1,y2,y26,y0,yb3,y5,y3],[yb4,y1,y2,y26,y0,y5,y3],[yb5,y1,y2,y4,y0,y5,y3],[y1,y6,y2,y4,y6X,y0,y3],[yb6,y1,y2,y4,y0,y5,y3],[y1J,yg,y2,y4,y0,y5,y3],[y1J,y1,y2,yv,y0,y5,y3],[y1J,y1,y6,y7,y4,y0],[y1J,y1,yk,y7,y2,y4,y0,y5],[y1J,ye,y1,y7,y2,y4,y0,y5],[yi,y1,yH,y1o,y0,y5,y3],[yz,y1,y2,y1o,y0,y5,y3],[y1,y2,yq,y1o,y0,y5,y3],[yi,y1,y2,yF,y0,y5,y3],[yi,y1,y2,yF,y0,y5],[yV,yi,y1,y2,y1o,y5,y3],[yA,y8,y1,y2,y0,y5,y3],[y1,y2,y2u,y1o,y0,y5,y3],[y8,y1,y2,y47,y0,y5,y3],[y8,y1,y2,y5e,y0,y3],[y8,y1,y2,yF,y0,y5,y3],[y8,y1,y2,yF,y0,y5],[y1,y2,y4,y5f,y0,y5,y3],[y1,y2,y4,y47,y0,yN,y5,y3],[yO,y1,y2,y4,y47,y0,y5,y3],[y1,y2,y4,y5e,yb,y0,y3],[yA,y1,y2,yF,y0,y5,y3],[y1,y2,y4,y5f,yF,y0,y5,y3],[y2a,y1,y2,y4,yF,y0,y5,y3],[y2a,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y6Y,yF,y0,y5,y3],[y6Z,y1,y2,y4,yF,y0,y5,y3],[y1,y2,y4,yF,yX,y0,y5,y3],[y1,y2,y4,yF,yb,y0,y5,y3],[y1,y2,y4,yF,yb,y0,y5],[yV,y1,y2,y4,yF,y0,y5],[y1,y2,y4,yF,y0,yN,y5],[yO,y1,y2,y4,yF,y0,y5],[yA,y1,y2,yF,y0,y5],[y1,y2,y4,y5f,yF,y0,y5],[y2a,y1,y2,y4,yF,y0,y5],[y1,y2,y4,y6Y,yF,y0,y5],[y6Z,y1,y2,y4,yF,y0,y5],[y1,y2,y4,yF,yX,y0,y5],[yb7,y1,y2,y4,y0,y5,y3],[y1u,y1,y2,y4,y1o,y0,y5,y3],[yb8,y1,y2,y4,y0,y5,y3],[y1,y2,y11,y1o,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 995 47 [0xe02fd372220e124e30e02e00ef00244fd373440eb205002e00e14e0004e32fd374240e0110300310014e3aa334e48e03e34e18804458e74e0004e52fd371240,0xe0110300310014e0a4e1ae11e04e2114e1bdfd370bde14e2babab4e24a7e1bdaa4e42fd37124bafd37521124baba54bde04e0bd4e1aa087083e370608e166081,0x187e1337e98e103e40c1e0fd37644fd377044c1bcb2afd37611d21fd3780fd3771e1662521ba1e52e1b2e022f242e0c0bbe35b2b22e1fd37afd37b2200c0e19,0xe7d5d59e269e02aa9e0fd37cfd37d9e205511fd37eabafd37fd5002fd37afd37b929fd37cfd37d44c9e51e7fd3801e30fd38115fd10e5fd10e2c9e01e32fd382,0x929fd38396625e01e14c9ec1eefd3845fd10efd10e551e006e00e31e12e30e21e20fd38100660e32e20e06e00e16002206e00e0fd10fe402fd3852e002e20fd3,0x860e12e2620b7eb2003200b30e16e120202e106e33e120b9e60e06e523e8660e06e2fd37a0e060e96e32b5b520e166200b30e56e306e62fd37b2e0fd38620e06,0xe1b7ef802b3b3250055005204021e402e0b22e10031e1200126011230204021e402e03e51e1010e2fd37efd3876e0b7ebb3e12b32b35fd1105fd1100fd37eb2b,0x221e02fd38801e2d2fd380d222121200401e0022f492e002e00031e92d22e110fd0bb50fd38a03f6a5fd38b0010010fd0bc5505f6a0fd0bd22baba203200fd38,0xcf6a500fd37ab2221e1210204021e6b22e062e1fd37b2e01e62e10050e21e00e0fd38d0e0601010e21e002e2fd381220e255001500505e30e210e0550010e411,0xca0e0fd38e0e060fd38f01120e25500505e200502b7e1fd390b76e02fd3822e0fd39125e06e1b7ef802b3b325fd110fd11055b325204021e60262e1fd382b22e,0x112e00051e02200401e0022fd3922e06112e00051e3d22e2fd38422114040d1e50202fd0bb5fd0bb550211255f6ae055004001ca055fd3935e060021125e0f6a,0xcae1fd0bc5fd0bc5e2f6af6a5f6a20401e5fd0bd2e5fd394fd3952f6a5501e10140021e102e51e3ba0021e3ba2e0ba5ba1131230fd38c040021e1022f242e430,0x221e321e4ae10e3220050e42e0002e2030e220fd38d0e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9:List (List Nat):=[[y1,y2,y4,yb9,y0,y5,y3],[y1,y2,yS,y1o,y0,y5,y3],[y1,y2,y4,yba,y0,y5,y3],[y2p,y1,yH,y4,y0,y5,y3],[y1E,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y4P,y0,y5,y3],[y2p,y8,y1,y2,y0,y5,y3],[yA,y1,y2,yR,y0,y5,y3],[y1,y2,y4,y1G,y0,y5,y3],[yA,y1,y2,y0,yI,y5,y3],[yl,yA,y1,y2,y4,y0,y5,y3],[yD,yt,y2,y0,y5,y3],[yV,yD,y1,y2,yI,y5,y3],[yD,y1,y2,y0,yE,y5,y3],[yl,yD,y8,y1,y2,y0,y5,y3],[ybb,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y0,y3e,y5,y3],[y1u,yD,y1,y2,y4,y0,y5,y3],[ybc,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y4,y0,y3c,y5,y3],[ybd,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y0,y1N,y5,y3],[y70,y1,y2,y4,y0,y5,y3],[yD,y1j,y2,y4,y0,y5,y3],[yD,y2B,y1,y2,y0,y5,y3],[y3Z,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y11,y0,y5,y3],[ybe,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y4,y25,y0,y3],[y71,y1,y2,y4,y0,y5,y3],[yD,y1,y2,yS,y0,y5,y3],[y1w,y1,ym,y2,y4,y0,y5,y3],[y1,y2,y6g,y4,y0,y5,y3],[y8,y34,y1,y2,y0,y5,y3],[y34,y1,y2,y4,y0,yN,y5,y3],[yO,y34,y1,y2,y4,y0,y5,y3],[y8,y1,y2,y72,y0,y5,y3],[y1,y2,y4,y35,y0,y5,y3],[y1,yH,ym,y4,y0,y5,y3],[y6h,ym,y2,y4,y0,y5,y3],[y2f,y1,ym,y4,y0,y5,y3],[yj,y1,ym,y2,y4,y5,y3],[ybf,y1,ym,y2,y4,y0,y5,y3],[y1,y73,ym,y2,yc,y0,y5,y3],[yw,y1,ym,y4,y0,y5,y3],[ye,y1,ym,y2,y4,y5,y3],[y1,yk,ym,y2,yc,y0,y5,y3],[y3H,y1,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9:LN true stop_T 7 stop_d_7_9:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 871 110 [0xe21e40e32e2001e10e11e60e3220050e42e0002e2030e220fd38e0e850e150e4505e00021125e2005010e150e21e266256229e3220042b22e200329c2e12b2e,0x22b229fd0d4e49e901019e3fd396f4a9e30e09332e15e20012200c526e0200322002fd396f4a24e2662c5660e22e06c9e1662e06e1c2e32b301012c7e22f492,0xe4d22e100360062fd398202e5f49262c9c92fd3992e06e2002fa0f4b2e066202051fd398929241b8b81e325e1fd399929d3e514fd111fd11154fa14fd39d4e11,0xef005fd1115fd11106e00e11e00011001e30e111fa266b2e0fa0f4bb2b2bbe11e6001101e0fd112fd1122662200509920042f1e2e4001200b45baba2ba5502e3,0x1232f1e4422125fd071fd0710fd0d12fd071556620212e100421e4200320099221e292262609920042b222f242e200310012a5b2b22202e312b22bbe022125b2,0xe000110e31e30e71e30e51e30ea1e80e7110e31e10e9100100110e32e40e62050220e610e22e20e7110501100200421e4200320099221e4924004001135e11e0,0x50099401e25e019550e22e40e62050220e610e22e20e711050110e117cdce2e104011441e302201e1300311f35fd39f112020c5c522b7e53003b300fd39fb7b7,0x22b7fd113b7b71003744c2c2174fd3a0c503fd079662e302e06c5e56e530022f68fd3a222024040f35e01e60b2e2fd3a3b21b2e0f68fd3a2b2e2f4c130031e1f,0xd114fd1146221e261e26116e121e06224e42e44232334e4fd3a52fd079cee1121e021121e02e01ba2e0bab4241e122112e1112e1121e0fd3a62fd115ce001212,0xe0c5fd3a50bafd3a6991e122ae221e02e01ae1241e122112e3112e11e0f0220af0299224e2220200230031001442e1be44bee0f35fd3a8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10:List (List Nat):=[[yw,y1,yk,y2,y4,y0,y5,y3],[yw,y1,yk,y4,y0,y5,y3],[yw,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y3S,y0,y5,y3],[ye,y1,yk,y2,y4,y5,y3],[ye,y1,y2,y4,y0,y5,y3],[ybg,y1,yk,y2,y4,y0,y5,y3],[y1,yk,y6,y2,y4,y0,y5,y3],[y1,yk,y6,y2,y4,y0,y3],[yr,y1,yk,y2,y4,y0,y3],[y1,yk,y7,y2,y4,y0,y5,y3],[y1,yk,y2,yc,y0,y5,y3],[y8,y1,yk,y2,y0,y5,y3],[y1,yk,y2,y4,y0,y5,y3],[y1,ym,y15,y4,y0,y5,y3],[y1,ym,y2,ybh,y0,y5,y3],[y1,ym,y2,y4,y2w,y5,y3],[y6i,y1,y2,y4,y0,y5,y3],[y1,y2,y4,ybi,y0,y5,y3],[y1D,y2t,y1,y2,y4,y0,y5,y3],[y2t,y1,y2,yc,y0,y5,y3],[y8,y2t,y1,y2,y4,y0,y5,y3],[y8,y2t,y1,y2,y0,y5,y3],[ya,ym,y2,y4,y0,y5,y3],[yn,y1,ym,y2,y4,y0,y5,y3],[y1,ym,y6,y7,y4,y0,y5,y3],[y8,y1,ym,y6,y2,y0,y5,y3],[ya,ym,y6,y2,y4,y0,y3],[yj,y1,ym,y6,y2,y4,y3],[y1,ym,y6,y2,y4,y0,y3,yf],[yn,y1,ym,y6,y2,y4,y0,y3],[y1,ym,y6,y7,y4,y0,y3],[y8,y1,ym,y6,y2,y0,y3],[yr,y8,y1,ym,y2,y0,y3],[ye,y1,ym,y7,y2,y4,y5,y3],[y8,y1,ym,y7,y2,y0,y5,y3],[y1,ym,y2,y1l,y0,y5,y3],[y1,ym,y2,y4,y2P,y0,y5,y3],[y8,y1,ym,y2,y0,y5,y3],[y1,ym,y2,yc,yX,y0,y5,y3],[y1,ym,y2,yc,yb,y0,y5,y3],[y1,y3U,y2,y4,y0,y5,y3],[y8,y16,y1,ym,y2,y0,y5,y3],[y1E,y8,y1,y2,y0,y5,y3],[ybj,y8,y1,y2,y0,y5,y3],[y8,y1,y1M,ym,y2,y0,y5,y3],[y8,y1,ym,y2,y2x,y0,y5,y3],[y1u,y1,ym,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10:LN true stop_T 7 stop_d_7_10:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 854 35 [0x2b2fd3a91fd3aab4b4112a2a2e01ae2004220a2f242a0e01e030031e1bebe1e1ae340202f35f352b2e42e0b22e2300210012c2e002e2fd3a92e01fd3abfd3acf,0xd3ad2200401e0022f492e002e00031e92fd3ae2e11022befd3af2003300312c8fd3b0fd07c4040befd3b1bebe3883fd3aa10550fd3ab1e0fd07cfd07c1fd3b2f,0xd3b3fd3b411f191b2fd3b6110b103fd07c14040bebeb4b40b2e0fd3ac1e0b2f09f0911a112f19b2f35e3aa0b2e0fd3adfd3ae300399b2e6299c8fd1162e2b220,0xfd3a802f9f2a2e00032c8fd3b6f09f0922040212102e30031e1b22e00021e101e021e001e12c8e0120c2e2a02e3003200c8b3e36621241e201101101e02211b2,0x2e01e302201e13003200bce04bce2fd0d4fd3b7fd0d4e51e992e230029002202003900fd0d4aa09e80e09339b2fd0d4fd0d49e6c899f09f09102002200392020,0x99b300fd3b7b500b560063b30e0b33322f97b3c8fd117b3e3c8f0904e60450773003fd3af334e4dbfd3b8fd118ce01121fd3b00fd3b9003001e0c8cd6b7fd3b8,0x20033003b52c8fd3b9f094e274434bf344b9454e0fd3b1434fd118fd1184cefd3bace7744fd3bb4dbfd3bc441e131e2fd3bdcee01e35fd3b21ce1fd3becefd3b,0xf1f1bf4dfd3ba30fd3b30cd001fd3befd3c1cd1fd3c26fd3c30113cd1fd3b48fd3c4fd3c57e2fd3bb7e13101f191e0011016e1f191e001e0cdcd1fd3bffd3c1f,0xd3c41e0fd3c6116e1fd3c711505066b7e2fd3bcb7b73883b3e1fd3b6b30b3f09f09b3f4dfd3c2fd3c5b3e1fd3c7b30b3b33f096b3f09fd3c80b3066b7e3b4b46,0x6f09e166b4661211fd3c6c7c7200b50b3b32fd3c720b7e12602e3003200c866226e30120226262e2620b7e126e02003200c86622663006036bab2b206099a204,0x2c2c2a02e30031001b2e02fd3c900b3b32e200fd3ca2fa42e00032fd396f4a2fd3c9b2b22e0b22fd32a5fd3c85e000fd3cc200b56006220e02332f68fd3a22b,0x3e0292b3e260b5b52b522b3202e011212e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11:List (List Nat):=[[y1,ym,y2,y11,y0,y5,y3],[y1,y74,y2,y4,y0,y5,y3],[y1,ym,y1q,y2,y4,y0,y5,y3],[y1,ym,y2,yS,y0,y5,y3],[ybk,y8,y1,y2,y0,y5,y3],[y3K,y8,y1,y2,y0,y2d,y5,y3],[y8,y1,y2,y2x,y0,y2d,y5,y3],[y8,y1,y2,y0,y75,y3],[y8,y1,y2,y0,y76,y5,y3],[y1,y2,yS,y0,y2d,y5,y3],[y1,y2,y4,y2o,y2d,y5,y3],[y1,y2,y4,y0,ybl,y5,y3],[y3J,yg,y1,y2,y4,y0,y5,y3],[yg,y1,y2,y4,y0,y5,y3,y4R],[y1s,yg,y1,y2,y4,y0,y5,y3],[y1s,y1,y2,y4,y0,y5,y3],[y8,yg,y1,y2,y0,y5,y3],[yg,y1,y2,y4,y0,yN,y5,y3],[yO,yg,y1,y2,y4,y0,y5,y3],[y1x,yg,y2,y4,y0,y5,y3],[yg,y2,y4,y6n,y0,y5,y3],[y3I,yg,y2,y4,y0,y5,y3],[y6p,yg,y2,y4,y0,y5,y3],[y3J,yg,y2,y4,y0,y5,y3],[y2l,yg,y2,y4,y0,y5,y3],[yg,y2,y4,y0,y5,y3,y4R],[ybm,yg,y2,y4,y0,y5,y3],[y1s,yg,y2,y4,y0,y5,y3],[yg,y6,y2,y4,y0,y5,y3],[yg,y6,y2,y4,y0,y3],[yr,yg,y2,y4,y0,y3],[yg,y7,y2,y4,y0,y5,y3],[y1b,yg,y2,y4,y0,y5,y3],[y1D,yg,y2,y4,y0,y5,y3],[yg,y2,yc,y0,y5,y3],[yg,y2,y4,y0,y5,y3,y2Q],[y8,yg,y2,y4,y0,y5,y3],[y8,yg,y2,y0,y5,y3],[yg,y2,y4,y0,yN,y5,y3],[yO,yg,y2,y4,y0,y5,y3],[y1D,y1,y2,yv,y0,y5,y3],[y1,y2,yv,y0,y5,y3,y2Q],[y8,y1,y2,yv,y0,y5,y3],[y1,y2,y4,yy,y0,y5,y3],[yW,y1,y2,y4,y0,y5,y3],[y4J,y1,y2,yv,y0,y5,y3],[y3I,y1,y2,yv,y0,y5,y3],[y1,yH,y2,yv,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11:LN true stop_T 7 stop_d_7_11:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1142 111 [0x20c2e2b502e3003200c8b5e02b3b36620402c2c2a02e30031001fd106fd106cef09e3130121ce20fd3a002fd32b2a02e3003200c8f112e0cef09e066200b7e20,0x2e10036e02b7e02e06e12060ba30b5fd3cd066fd3ce30b7e55b5e03e26e3b7ef803eb6e4b7eb0b5e2300366fd119e22aa22f11f11020266ae0330a003ae1fd11,0xae5ae233ae14040fd087b40101caca0202b4fd087ae630a0031001aa0177134e2bc4e0717bdfd3cfbd101771f01fd3d04e2aa0f36e0bce1022001103fd3d10e0,0xfd3d23344f36f364a4abcbcfc5fd3d32020fd3d4b7b7fd3d5bdbdb5b5200b7e23003fd35733fd3d3b7e1b5e1fd355b7b4b7fd358b7ab7e030030347470fd3d60,0x44774fd3d7bd30ccb4114e0d3e07e04babacc4aafd3d81e04e0d3fd3d9d3d34bde0d3e44bdfd3dabdbd17ccbabaccf0aaafd3db4e4bde0144babacc4aafd3dc4,0xe0bdbd4e2bdfd3dd4e4f0ae11144f014aafd3de4baba4e0f0afd3dff01ccccbacc11fd3e0bdfd3e1ccbdbd11744ccaafd3e24ba4baccf01f01ccfd3e3fd3e4cc,0xf01ccf014e4f0ae11144babacc4fd3e54e0aa4e2f0afd3e6f0aae0fd3e5afd3e7b4fd3e8b4b41aabdabdaafd3e9afd3eaaa7171a1b4e44e11144fd3eb44f0afd,0x3ecf0ae0bd4e3baf01f014b4fd3edb4e14a4e1ae1fd20411fd3eebdfd3effd3dbbdbd117ccfd3f0baf01f01fd3f1ccfd3f244f36f364a4afd3f3fd3f4fd3f5fd,0x3f64fd066e04bfbfcc1fd2054f01f01cccc1bdd3e01e3ccaafd3f71e0baf011fd3f819f01f01ccd3fd3f91e1ccf01ccf014fd3fabf4fd3fbcc1e2fd2064d3e31,0x4fd3e74fd3f31f01f019d3e01e1ccfd3fcccfd3fd1e6fd3fe1e59d3e1fd3ff1e14f01e219bae5b4e01e14d3e314b4b4fd3f41ed9d3e1fd4001e14fd4014fd204,0x1fd20744aabdd3e01e1ccbabacc1e0fd3f8fd3fe1e1a19d3e0fd402114fd403a4a1bdad3fd404d3e11e2aafd405ababab4e04411aa119ad3d3ae04bacc4d3e1b,0xae5ccaababaccccbae3fd406baccd3e8bdf0ababafd3e3f0aaafd3f5bde19e1d3ef80b5bae1ae1b4e14aafd407d3e6ab5ab5ae1b4e34fd408fd3db4d3e1aab5e,0x1ccbabaccbde0fd3dafd3ddbdbdb7d3e2b5e0bdb4b4fd406bde0abdbdfd409fd40afd40bfd40cfd40db7b7fd40eb5e1fd40fb4b4fd410bde0fd3d9bdb7fb9b5e,0x1fd3dfb4b4fd3e4fd3e6b4b4fd3f6b5e1fd3f9fd3ffb7b4fd400b7fd402b7ab7b5e5b4e14b4b4ccb4cccc1b41ccb4bdb4b4ccb4ecfd411b44a11fd412bdafd41,0x3fd414aabdbdae2b4e0ccb4ccb4b4ccae3baa2bde06e1102e102e262aaba2bd662e00ba2ba52bde26e32ae01212e1b52e15e1662bde06e12e3b5e525e16bde56,0xe530022fd415fd41622029fc6fc5e69ea01910ae09e2bae2aa2fd415fd41629e20390e09332e15e0004200b22e400329b222b22b5b2e42e05e1b22a2e04e2bdb,0xd1164bae1aafd4174224e0f984e59fd41899211442e35e1aafd419224224e4fd41a24bde4221e35bae1aafd41b1121e15fd41c1e19fd41d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12:List (List Nat):=[[y2p,y1,y2,yv,y0,y5,y3],[y1,y6,y2,yv,y0,y5,y3],[y1,y6,y2,yv,y0,y3],[yr,y1,y2,yv,y0,y3],[y1,y7,y2,yv,y0,y5,y3],[y1b,y1,y2,yv,y0,y5,y3],[y1,y2,y6b,yv,y0,y5,y3],[ybn,y1,y2,yv,y0,y5,y3],[y1,y2,yy,yv,y0,y5,y3],[y1,y2,yy,y0,y5,y3],[y1,y2,yv,y0,y5,y3,ybo],[y6c,y1,y2,yv,y0,y5,y3],[yW,y1,y2,yv,y0,y5,y3],[yW,y1,y2,y0,y5,y3],[y1,y2,yv,y0,yN,y5,y3],[yO,y1,y2,yv,y0,y5,y3],[y2l,y1,y2,y4,y0,yB,y5,y3],[ybp,y1,y2,y4,y0,y5,y3],[y1,yk,y2,y4,y0,yB,y5,y3],[y1,y6,y2,y4,y0,yB,y5,y3],[y1,y6,y2,y4,y0,yB,y3],[yr,y1,y2,y4,y0,yB,y3],[y1,y7,y2,y4,y0,yB,y5,y3],[y1,y7,y2,y4,y0,yB,y5],[y1b,y1,y2,y4,y0,yB,y5],[y1,y2,ybq,y0,yB,y5,y3],[y1,y2,y4,y0,ybr,y5,y3],[yW,y1,y2,y4,y0,yB,y5,y3],[yW,y1,y2,y0,yB,y5,y3],[y1D,y1,y2,y4,y0,yB,y5,y3],[y1,y2,yc,y0,yB,y5,y3],[y8,y1,y2,y4,y0,yB,y5,y3],[y8,y1,y2,y0,yB,y5,y3],[yo,ya,y2,y4,y0,y5,y3],[yo,yj,y1,y2,y4,y5,y3],[yo,yn,y1,y2,y4,y0,y5,y3],[yo,y1,y6,y7,y4,y0,y5,y3],[yo,y8,y1,y6,y2,y0,y5,y3],[yo,ya,y6,y2,y4,y0,y3],[yo,yj,y1,y6,y2,y4,y3],[yo,y1,y6,y2,y4,y0,y3,yf],[yo,yn,y1,y6,y2,y4,y0,y3],[yo,y1,y6,y7,y4,y0,y3],[yo,y8,y1,y6,y2,y0,y3],[yr,yo,y8,y1,y2,y0,y3],[yo,ye,y1,y7,y2,y4,y5,y3],[yo,ye,y1,y2,y4,y5,y3],[yo,y8,y1,y7,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12:LN true stop_T 7 stop_d_7_12:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1190 38 [0x2bdbd421e06e025e1aa99221221e3924bd5bd45fd41e51fd11df22e3515e31e051fd41f115aafd420551e05f1c1fd42115e1fd422551e05f1c5f1c4fd11df22f,0x22fd423f22ef40f1cf1c5e21e1fd4245fd4255fd4261fd41c1e6fd4271e59fd428595fd4291e14fd11efd11e41f1c19bae5b4e01e14fd11e491f22ef301e19fd,0x42ab4b4fd42bfd42cb4e14bd4bdf22e1aa92291e2fd42d1fd42e5baba51e0fd421fd4271e1a19fd42ffd4309fd431994bdbd4a1aa2f242a9fd4321e15baba511,0xf22e3aa119afd433ae14bd45fd2b19eb25aafd43425e095522bdbd4211bae62aaba2ba5bae32ba54bd4bd9fc6fd41afc6fd2b29ef001199659baf1cf1c95fd43,0x5559e2bae1aa2fd436fd4372255fa9e19fc6fd438fc6d5fd2b3d5e1fd356babafc6fd359fc6afc69e5fd422fd4289bafd42a9fd42ffd4309afd4339e0d5e0fd4,0x399bafd43ababafd43bfd436fd437b5bae1ad5e2b4fd43cb4b4fd43db42a422bd5b4fd43eb4b412ae022b52e15e1ae0bdbd4a119e0d561165bae12fd2b4a9e4a,0xe05e0bdbd4211fd43f2e45e19fd41822fd1202b5fd41d22b25fd42b2e15e2fd436fd43755a2fd120fd120fd4402b2b2fd4412e25e0fd436fd437d5f85e12fd2b,0x5b5e15b4b45fd35aaafd1202b5e05fd429b4b4fd42c5fd431aab22b5e45aab4fd2b6b44bd4551b415b45e2b4fd43cb4ecbdbd4511fd4425e0fd4435e0fd44451,0x125e0afd2b7a5b45b4b455afd43dae35a0fd445fd2b8aafd08efd4464e52fd447240e0110300310014a4e1aafd448012fd449b22befd44a1fd44b2030afd44c0,0xb4fd44d055003fd08ffd08fbefd44ebee5b4b41fd44f3038fd450fd451b2b21e0fd4491e3fd452fd453110b2e2fd454fd429b2fd455b2b201e2b41030b4e0bee,0x90b40b4b4b2b4fd42cb4e8fd4481e1afd452aa0fd431b2fd456bee1aa1e0fd4571e2baba01a11fd44dfd453110b2e0fd458b2b2a1ae3bababee50a00ae0fd08e,0xe3b2e8b5b5b4b2b2b5b50606aab4e52a4020b2e42b5ae33002100109b22ab2e0fd459ad5fd2b9b5fd446aafd1202aab2fd454b4fd458b4ec2020ababa203bafd,0x8ee3b2edb5b5b4b2b2b50606aa3003ae0ba20100202b22b5e10a0b2b2fd2bab5fd3570a020a0fd455b4fd456b4ec044fd45a4e0bf4e15fd41e540b977300340,0xfd44a74e8dbfd45bfd121d71dd1e22fd41f21e131fd44b4e21e0f1bfd45cfd122d703300fd3f7fd42000fd44c1fd45d0fd3f800fd42101003fd44d7aba6050f,0xd3f930023003b7fd45bb5fd45cafd45db44e0fd45e4e0f1f3f1ff1f34e15fd42354b9b977433fd44e7e04e0fd121fd1214d7fd45fd7fd123fd1234e1fd4604db,0xfd4611dd1e231e05fd424511fd44f4e1fd1221e0d7d71fd124fd122fd122fd462d7fd125fd125fd4631f1bfd4640fd3fc03fd42500fd450100fd465fd45ffd46,0x2fd466d61fd4676fd4680338fd0acfd3fdfd426f6b8fd451ba1fd469fd46a1107717fd3fe1883118e01f19116fd4276e311001fd452fd4537fd4607e3d6d61fd,0x463fd466fd4696611fd46b1e06e1fd46c115b30fd46d0b35fd429b7e2b3b7fd3ff3883b3e200fd4556fd46e66b7fd461b7e1b4b4b3fd464fd467fd46ab3e1fd4,0x6cb3b3b4e16b4e10e0b4fd46ffd42cb4b40e0b4b7fd400b46e0b4e166b7b7b4b46612fd42dfd4571fd46bc71fd4701e22fd42e211fd4484e1fd471c71e1c7fd4,0x720fd4310fd402b50020fd4566b5fd472fd46c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13:List (List Nat):=[[yo,y1,y2,y1l,y0,y5,y3],[yo,y1,y2,y4,y2w,y5,y3],[yo,y1D,y8,y1,y2,y0,y5,y3],[y1,y2,y6u,y0,y5,y3],[y1,y2,y4,y0,ybs,y5,y3],[y6t,y1,y2,y0,y5,y3],[yW,y8,y1,y2,y0,y5,y3],[yo,y2v,y8,y1,y2,y0,y5,y3],[yo,y8,y16,y1,y2,y0,y5,y3],[yo,yA,y8,y1,y2,y0,y5,y3],[yo,y8,y1,y1M,y2,y0,y5,y3],[yo,y3K,y8,y1,y2,y0,y5,y3],[yo,y8,y1,y2,y2x,y0,y5,y3],[y6d,y1,y2,y4,y0,y5,y3],[yo,y1,y1q,y2,y4,y0,y5,y3],[yo,y1,y2,y4,yS,y0,y5,y3],[yo,y1,y2,yS,y0,y5,y3],[y2e,y1,y2,y0,y5,y3],[y1,y2,y2y,yX,y0,y5,y3],[y1,y2,y2y,yb,y0,y5,y3],[yV,y1,y2,y2y,y0,y5,y3],[y1,y2,y2y,y0,yN,y5,y3],[yO,y1,y2,y2y,y0,y5,y3],[y8,y1,y2,y5g,y0,y3],[y1,y2,y5g,y4,yb,y0,y3],[y2e,y1,y2,yG,y0,y5,y3],[y1,yk,y2,yG,y4,y0,y5,y3],[ye,y1,y2,yG,y4,y0,y5,y3],[y1,y2,y3L,yG,y4,y0,y5,y3],[y3M,y1,y2,yG,y4,y0,y5,y3],[y8,y1,y2,yG,y0,y5,y3],[y8,y1,y2,yG,y0,y5],[y1,y2,yG,y4,yX,y0,y5,y3],[y1,y2,yG,y4,yb,y0,y5,y3],[y1,y2,yG,y4,yb,y0,y5],[yV,y1,y2,yG,y4,y0,y5],[y1,y2,yG,y4,y0,yN,y5],[yO,y1,y2,yG,y4,y0,y5],[y2e,y1,y2,yG,y0,y5],[y1,yk,y2,yG,y4,y0,y5],[ye,y1,y2,yG,y4,y0,y5],[y1,y2,y3L,yG,y4,y0,y5],[y3M,y1,y2,yG,y4,y0,y5],[y1,y2,yG,y4,yX,y0,y5],[ybt,y1,y2,y0,y5,y3],[y2e,y8,y1,y2,y0,y5,y3],[y8,y1y,y1,y2,y2x,y0,y5,y3],[y2f,y1y,y1,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13:LN true stop_T 7 stop_d_7_13:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 926 123 [0xb7e2ab7fd404220a2f242a00663003ae1b7b726e61e0befd4051e2a0e14e111ae2002020fd406aba6e1bdef206ef809b4b4babad5e0fd473b5b4e9fd08ee322a,0xb2e5ab5ae3300310010ef41b5e10fd46d0ef202e000fd474200fa4066020032fd415fd4162fd120fd120fd4752b2b2fd4762e25e1b22b55fd46f5002020fd3d,0x4bd0fd4750fd477b500fd3d56fd478fd2bb2002020fd40db5fd479660fd4760fd40e0fa4226b5fd47afd46eb5002020fd40fba050fd4100fd47bb50034004a00,0x20a2fd4432a0e011030031001fd2bcaafd106d7b4e20fd4121002fd4420031dd1d70fd41302200220aa0e0afd3d7fd414a20a2fd4432a00ae0003ae1fd2bdae0,0xf112d7b4e02b7e42e25e06e42b7ef702b3252b32b35fd1265fd12627471e362e0f1e2e112fa3fa3fd47c1122f235274721e462e0b22e1f23f2351e12e07741e1,0x622f492e062e0f23f2351e42fa3e111474751d1e16262fa6551215e0f23e05e0774511ca655fd47d5e0621125e0f235f235ca55fa3fa35f235e0f232b7e423e0,0x2e16e43e12b7ef3023e8274721e423e262e03e11e1226e3b7ef002b3b325fd126fd1265662b32b3fd47efd128fd47ffd128aa1b222b2211fd4806611c7221c72,0x210fd481fa65d43fa6fd482d4f0b0fd48366d4e0f3755d4f37fd484f0bd46e8b7ef0020023003662b32b3fa7e12b7e96e02e2fd12afd12afd4856e1b7ef802b3,0xb32fd482fd12afd12afd4842b32b302200203f1e22f00f00fd486d4f0b1a0220112b22112274721e22fd487211b2221e62e5d4d4f0b27741e3622fd4882e062e,0xd4d4f0b11c72e04747d1e3fa6fd47efa6e1d4d41d4e0f0bf0b2622121f0be0774cae1f0bfd489f0bf0b2fd48a2f0b662112f0be0d4cacaf37fd47ff0bf0bd4e,0xf0bf0bd42b7e46e02e2fd128fd128fd48b6e1b7ef802b3b32fd48cfd128fd128fd48d2b32b327472121fd4871162e3d4d4f0b11b221e0227741e3622fd48e2e,0x62e0d4d4f0b1e1c72e01e024747d1e3d4d462262112f0bf0bfa6fd48cd4e0f0bf0b774cae1d4d46f0b2fd48f2f0b662112f0be0d4cacaf37fd48df0bf0bd4e0,0xf0bf0bd427471e3f1e22fa7fd4902d4f0bf0b2e31e02e00ef516eb0e966200b7e22e20036e02b7e42e25e16e1055fd49160033fd485b52b41e93311b4e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14:List (List Nat):=[[y1u,y1y,y1,y2,y4,y0,y5,y3],[yw,y1y,y1,y4,y0,y5,y3],[y1y,y1,y15,y4,y0,y5,y3],[y1y,y1,y2,y11,y0,y5,y3],[ybu,y1,y2,y4,y0,y5,y3],[y1y,y1,y2,yS,y0,y5,y3],[y1y,y1,y2,y4,y2o,y5,y3],[y1,y2,y1m,y4,y0,y5,y3],[ya,y1,y2,y1g,y4,y0,y5,y3],[y1,y2,y1g,y4,y0,y5,y3],[y8,ya,y1,y2,y0,y5,y3],[ya,y1,y2,y4,yb,y0,y5,y3],[ya,y2,y4,y3N,y0,y5,y3],[y3O,ya,y2,y4,y0,y5,y3],[y1e,ya,y2,y4,y0,y5,y3],[ya,y2,y4,y0,y22,y5,y3],[y23,ya,y2,y4,y0,y5,y3],[ya,y2,y1m,y4,y0,y5,y3],[y20,ya,y2,y4,y0,y5,y3],[ya,y2,y1g,y4,y0,y5,y3],[ya,y7,y2,y4,y0,y5,y3],[ya,y2,y4,y0,yI,y5,y3],[yi,ya,y2,y4,y0,y5,y3],[ya,y2,yc,y0,y5,y3],[y8,ya,y2,y4,y0,y5,y3],[y8,ya,y2,y0,y5,y3],[ya,y2,y4,yb,y0,y5,y3],[yl,ya,y2,y4,y0,y5,y3],[yi,y1,y2,y12,y0,y5,y3],[y8,y1,y2,y12,y0,y5,y3],[y1,y2,y4,y77,y0,y5,y3],[y36,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y1r,y0,y5,y3],[y38,y1,y2,y4,y0,y5,y3],[yl,y1,y2,y4,y12,y0,y5,y3],[y24,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y37,y0,y5,y3],[y2b,y1,y2,y4,y0,y5,y3],[yj,y1,y2,y1n,y4,y0,y5,y3],[y1,y2,y1n,y4,y0,y5,y3],[yj,y1,y7,y2,y4,y0,y5,y3],[yj,y1,y2,y4,yI,y5,y3],[yi,yj,y1,y2,y4,y5,y3],[yj,y1,y2,yc,y0,y5,y3],[y8,yj,y1,y2,y0,y5,y3],[yj,y1,y2,y4,yb,y5,y3],[yl,yj,y1,y2,y4,y5,y3],[yn,y1,y7,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14:LN true stop_T 7 stop_d_7_14:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1258 63 [0xb43011fd47c0033fd4862a12ae01e6afd487ae1001a1e43310e01e0f00e01200c2c2b5022f492e002e10e0233220e02f00fd48822b5b5b3b366400401100dd2f,0xd47d2f37e020023cae1f0df0d1d4e3f0dd4cacad4f0df00f00f0dd4f0de0d4200fd119e22fd47d2e002e10e0233220e02f00fd48a22f112f11f11662c2c2a2e1,0x2e132002e0fd1062fd106fd106f00f004e4302e14e0c2c204e102e30012004fd12b2fd04bfd12c034e0033fd12d4403e5fd2c60e630e221120e233440e040e,0xb330e12b5b520e13e4b7e1fd2c7b7fd32eb70e0b70e430e02aa22114040fd2c8fd32fbe034040e0b9b94400575fd12e4e1b95f0a445e2f0a005fd12e550e0744,0x554e20b9e2400fd49204404e5b95fd12f54e27744bf045fd493540b94e10bfbf477440334fd494fd4954e0fd1304e4fd4964e2f0af0afd497fd4984fd131c64e,0xb04b94454fd499fd49afd49b443003fd49c334fd132fd1334e45504e10bfbf477400fd49d4e8f0af0afd49efd49f4fd134da4e2fd1354e4fd4a04e3045044300,0x4fd4a1404fd4a2fd4a3fd04bfd12c0e17445504e30bfbf477434e2004e23e3fd496fd4a0fd12d34040f0ce003fd1360550fd4a144fd4a43fd136e13e0443e043,0x3004f470f47f477440e0550fd3af44fd4a53f47e13e07e0337e107fd1383dbdb334334e3fd4a64e1fd4a74e704e055b950e13004fd4a8404fd13955fd4a95457,0x7db44003003500fd4aa44f0af0ab9b9445fd13a0404b9500fd13a500b9e3f0afd49af0afd4a2f0a0b9e13e10b9e0dbefc03ec40505070e05040e1bfbf0030e05,0x50030b750300505e30b90e2505050b705050e0fd04ee033b9b900b7fd04efd497fd49bfd49efd4a3fd04ee23e2fd3b8b7fd45bb73e1fd04efd04e3ef004fd4ab,0x4fd4a1fd498fd49fbe3fd3af7fd4ac73fd05005053e2fd050e13e04e0004334e6550e0440bfbf433434e7334e003366262e11002e032fd4ad442b9e162e3fd4a,0xe200fd06a55002e202e20e8662e206e220fd4af0e3204020b40fd13bfd06d02e2fd13b2e1001200c4e0200402112002e300211220e02fd4b0fd4b15fd13ddc2f,0xd13d50e2fa6ec30fd4ae0e3fd4af21120e233220fd4b20e92e500201200230020e320122f2b033fd4b23220110022020027007400c2e14e1c2f5ffd4b3c24fd1,0x3eda2c242fd4b422020dc201015f232e25dc2e26006fd4b5002f2352004011002e400211233fd0cc3e32e0113fd4b62d440403c201013d4fd4b73022020023d4,0xe13322fd13f3fd4b833223e10a20010fd4b721f0833f1b124002e1001e522dc233fd4b91fd14055202e2f1b112e032fd4ba2c2e101200c2c2115fd141dc2fd14,0x15f5fe106600dce03e09903e5fd4b63fd4b8f1be823993e22e63200fd4b306602e10026620032fd45c3fd09ae023e22c2e0002e10022fd4bb3fd142223e02231,0x13e111221e033124e01001e13e1440e018e2001183e055fd3b0fd4bc583e288]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15:List (List Nat):=[[yn,y1,y2,y4,y0,yI,y5,y3],[yi,yn,y1,y2,y4,y0,y5,y3],[y8,yn,y1,y2,y4,y0,y5],[y8,yn,y1,y2,y0,y5],[yn,y1,y2,y4,yb,y0,y5],[ye,y1,y6,y2,y4,y0,y5,y3],[y19,y1,y6,y7,y4,y0,y5,y3],[yJ,y1,y6,y7,y4,y0,y5,y3],[y1,y6,y7,y4,yR,y0,y5,y3],[yA,y1,y6,y7,y4,y0,y5,y3],[y1,yk,y6,y7,y4,y0,y5,y3],[y1,y6,y7,y4,y0,yL,y5,y3],[yM,y1,y6,y7,y4,y0,y5,y3],[ye,y1,y6,y7,y4,y0,y5,y3],[y1,y6,y7,y4,y0,yI,y5,y3],[yi,y1,y6,y7,y4,y0,y5,y3],[y1,y6,y7,yc,y0,y5],[yl,y1,y6,y7,y4,y0,y5],[yt,y6,y2,y4,y0,y5,y3],[y3Q,y1,y2,y4,y0,y5,y3],[y1,y6,y2,y4,y0,yE,y5,y3],[y1,y2,y4Y,y4,y0,y5,y3],[y1,yH,y6,y4,y0,y5,y3],[y1,y6,y2,y4,yq,y0,y5,y3],[y38,y8,y1,y2,y0,y5,y3],[y1H,y1,y6,y2,y4,y0,y5,y3],[y1,y2,y4,y0,y1Z,y5,y3],[yw,y1,y6,y2,y4,y0,y5,y3],[y1C,y1,y6,y2,y4,y0,y5,y3],[y1,y2,y1k,y4,y0,y5,y3],[y6,y7,y1z,y4,y0,y3],[y8,y6,y2,y1z,y0,y3],[y6,y2,y1z,y4,yb,y0,y3],[yl,y6,y2,y1z,y4,y0,y3],[y1,y6,y2,y1m,y4,y0,y3],[ya,y1,y6,y2,y1g,y4,y0,y3],[y1,y6,y2,y1g,y4,y0,y3],[ya,y1,y2,y4,y0,y3,yf],[ya,y1,y6,y7,y4,y0,y3],[y8,ya,y1,y6,y2,y0,y3],[ya,y1,y6,y2,y4,yb,y0,y3],[ya,y6,y4T,y2,y4,y0,y3],[ya,y6,y2,y4,y3N,y0,y3],[y3O,ya,y6,y2,y4,y0,y3],[y1e,ya,y6,y2,y4,y0,y3],[ya,y6,y2,y4,y0,y22,y3],[y23,ya,y6,y2,y4,y0,y3],[ya,y6,y2,y1m,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15:LN true stop_T 7 stop_d_7_15:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1174 28 [0x12fd4bd2231fd4be050fd4bf02339550212150e13050e050e53e30e2550300505e300330e250505050e08e03ef10fd143e1fd2c9fd143fd330fd1430e1fd3b9f,0xd144fd45dfd14483e08e33e013e013e0fd2cafd331fd3b0fd4c0385500883e0b42005030031c2fd4a5f00fd4bcfd0bafd0ba03003700c13003107fd0b2fd35bf,0xd0b2fd0b2c1006300370e0300360060330031c8f09fd4c1ab4fd4c213001e00fd4c303fd4c401003fd44dab4fd4c5fd4c60300337fd0bafd0bafd4c7fd4c8fd4,0xc90e0603001fd4ca0baba30033fd4cb00603e3c1ef208e306e23e406e0fd4c1fd4c2fd4c5fd4c78338e1306ea8338e131fd4cc13e0770e11e133fd2cc1388388,0x13e01fd4c83883388331e04fd4cd5fd4ce45fd4a651fd4cf4f28f2855002201e3500fd4be1e20f281fd4c91e05e1b9551e05f285f2854fd4a60500401e002201,0xe8fd4bd0051e355dc511fd14550fd4a81fd4b93aafd4bdafd4bf0fd4ca0503003fd0c3fd0c34040010159e71105e1009e15595565f42e3ba0e02515bae105baf,0xd4d05e421e16e2551baba5ba5ba0fd4aafd4ad03fd4d1399fd4ba55bae0fd4cb05030035e20e42e30020620fd4af202e20e030e03c243300304040403b401013,0xb4e00202b43e5aa110a0110013e0002503003befd4ac1fd4bbafd4c0b43fd4d2431fd4d33003040fd4cc40403fd1464301e53e002201eb3e2fd147fd1473e11e,0x23e9703ea7e10c1e0fd4d4fd4d5fd4d6fd4d77ee0c1e83e3fd4d83e15050e250500b9b90e033b73e7b7e63e2b7e53e203be3e5bee133bee305053e1f99e000f9,0x9e03fd4d93e1bce50550e0f993303433bc3fd4d833bcbc33f99e00fd1484e5304fd148e144fd148fd04bfd04b17104fd12cfd4dafd12c4e1fd4db4045044fd4d,0xc404fd12bfd4dd044fd12d3e14470fd4de3e6fd2dcfd12de133087fd12dfd12d0e033fd4df338100330550fd4dc11fd4e0443e04330e1fd2d8fd4da00fd4de0f,0xd4df00707fd0a8e10e1fd2dd0fd3390e570e0fd0a80e0bf0bfbf0e2fd4e100fd4e20e0330e1fd4e380c1e0f9a11fd4db43f293e307e1fd4e47fd4e57c1e1fd2d,0xec1fd33ac1c13fd3613e3fd4e6bf003e177c1e133450505b7b7c400b9b9330e168f48b3b3fd4dd3e203b7e4fd2dfb7fd33bb73e2033fd4e13e14fd4e74fd4dcf,0x631be4747fd2e0fd33cfd4e83fd4e27e24e17e0bfe0f0ce1b9e14e1fd4e94344b974fd4ea4b9fd4ebb9e145b9b95fd12e5e3fd4ec554dbe1fd4eddbdb4e0b95f,0x6445f063355445b94e2554e133fd4ee45e04554fd4ef544fd4f04e0b954e0c6fd2cd4e07744f1f445fd4f154b9b94e13e04fd4f2fd4f34c64e0fd1304e2fd4f,0x4c64fd4f5c644fd4f644f06f06fd4f7fd4f844fd14a4e3fd132fd1324fd133e2fd4f9fd1334e1fd4fa4b94b94454fd4fbfd4fcfd4fd44fd4fe434e1dafd3324e,0x255b94e033fd4ff4fa54e1fd134fd134fd500da44fd50144f06f06fd502fd50344fd148fd1484e1fd1354e2fd504fd04bfd04b37374fd12cfd505fd12c4e1fd5,0x64b9454e0fd507434fd508fd509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16:List (List Nat):=[[y20,ya,y6,y2,y4,y0,y3],[ya,y6,y2,y1g,y4,y0,y3],[ya,y2,y4,y0,y3,yf],[ya,y6,y7,y2,y4,y0,y3],[ya,y6,y7,y4,y0,y3],[ya,y1O,y6,y4,y0,y3],[ya,y6,y2,y4,y0,yI,y3],[yi,ya,y6,y2,y4,y0,y3],[ya,y6,y2,yc,y0,y3],[y8,ya,y6,y2,y4,y0,y3],[y8,ya,y6,y2,y0,y3],[ya,y6,y2,y4,yb,y0,y3],[yl,ya,y6,y2,y4,y0,y3],[y1,y2,y4,y12,y0,y3,yf],[y1,y6,y7,y4,y12,y0,y3],[yi,y1,y6,y2,y12,y0,y3],[y8,y1,y6,y2,y12,y0,y3],[y1,y6,y2,y4,y77,y0,y3],[y36,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,y1r,y0,y3],[y38,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,y12,yb,y0,y3],[yl,y1,y6,y2,y4,y12,y0,y3],[y3P,y1,y6,y2,y4,y0,y3],[y1,y6,y7,y4,y0,y1T,y3],[yi,y1,y6,y2,y4,y1T,y3],[y6y,y1,y6,y2,y4,y0,y3],[y1,y6,y2,yc,y0,y1T,y3],[y8,y1,y6,y2,y4,y0,y1T,y3],[y8,y1,y6,y2,y0,y1T,y3],[y1,y6,y2,y4,yb,y1T,y3],[y1,y6,y2,y4,y0,ybv,y3],[y1e,yj,y1,y6,y2,y4,y0,y3],[yj,y24,y1,y6,y2,y4,y0,y3],[y24,y1,y6,y2,y4,y0,y3],[yj,y1,y6,y6j,y2,y4,y0,y3],[yj,y1,y6,y2,y4,y37,y0,y3],[y1,y6,y2,y4,y37,y0,y3],[y36,yj,y1,y6,y2,y4,y0,y3],[y2b,yj,y1,y6,y2,y4,y0,y3],[y2b,y1,y6,y2,y4,y0,y3],[yj,y1,y6,y2,y1n,y4,y0,y3],[y1,y6,y2,y1n,y4,y0,y3],[yj,y1,y2,y4,y0,y3,yf],[yj,y1,y6,y7,y2,y4,y0,y3],[yj,y1,y6,y7,y4,y0,y3],[yj,y1O,y1,y6,y4,y0,y3],[yj,y1,y6,y2,y4,yI,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16:LN true stop_T 7 stop_d_7_16:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1378 103 [0x4e03fd35c4e255b94e23434e0334343343fd50a3e1fd12dfd12d33fd4f4fd50443e1fd13633fd50b73e3fd50c33fd4e97f0c733b955b9fd50744fd50d443e040,0xfaff0c0fd4ecfd4ef0fd4f5fd4f9fd500fd5053e2fd50c3e270faffd14cfd14cfd3bafd14cfd45ffd14c3fd50e3e4f1f3f1f003e00fd50f0fd51003e2fd5113,0xfd5123e4fd5133e8774fd5144fd4e9f4777fd4ea4433fd515f1f3e2733fd50e3e1b955b9fd3b144fd51644c17dbdbfd3bbdbfd460dbe037e0c13dbdb3347e0f4,0x7fd517fd518fd519c1fd4edfd4f0c1fd4f6fd4fafd501fd5063fd50a3e4fd51af1f3ef20c1fd51bfd51cc1fd51dfd51efd51ffd5207e0c1fd521c1fd522c1c13,0xfd5233e7fd5247e44dbe04e23e1737e73ecfd14d44dbe33e24554e2fd5254e1fd5265445e2fd50f54e3fd521454e055b954e0fd14efd527fd14efd14e44fd528,0x5435e27e05dbfd529445b9533fd52ab9e04f06f065fd13a5e1fd510554fd522dbdb454b95fd14ffd14f3b9b9fd150b9e4f06fd4fcf06fd508f063e2fd15033b9,0xe13e7b9e1dbe33fd5233e2b9e53e24c454303fd52b3e1577db33544c4e000b955b9003e3fd51133b955b733b95b9553b93e05c45c4e0fd52cc4c435b7b7c45c4,0x5c4c4b9e2fd04eb7b7fd4ebfd4f7fd4fdfd502fd5093e3fd04e3e5fd5123e1fd3bcb7fd461b73e7bebe4fd52d4fd507fd4f8fd5033fd05033fd52efd52f3e5fd,0x51333fd3b17fd530733b95b953e14e0334e43fd5313e14e255b93343434e13443e043fd5243e14e030e0fd0aae10e0fd0120fd012fd0120030fd5320e1fd5330,0xe1c4fd534c4e3660fd5350e033c1e33fd536fd012006630e03e16fd5378fd538806e036fd5396e13c411fd53afd1513fd53b3e3fd53c35e36fd53d31133665fd,0x53e5544b9b956e055fd532551fd53965e01fd53f5fd14fe0003663e45c4e3050e233fd533336e133c45b3553fd5403e1fd152fd1524040fd06dfd06d1610fd15,0x2fd152c4e01d60c4e85f2b00c440045e11e05885e0f2b550885fd541fd5425e0fd13dfd5345fd53af1bf1b5334040e03e1fd153fd1530e03e1fd153fa6e33fd5,0x3b3e6fd153fd53ffd153e03fd540f2b11fd543553fd54440040e11833511c4e303e1f6b533f6b533fd5453fd53565f2b5f2b5fd546556155f2bfd53cfd544811,0x7c6e01e244005501e1400fd547c6c61149e04fa5c61e0fd54811fd0fcfd0fcfd549fd54a133fd548010443e213133fd54b1811fd54c1e0fd54d011fd54e93fd5,0x4f3e31e03e21e0331151fd5501151595544fd0fcfd0fc515e01e0fd54d101e09500400465e21e05001e350095544515e01fd54e1e09533fd0fce139e03e0939e,0x53fd54f339e43e65e001055050595e00509933fd5490b303b43e0b33b333b3e33e9fd54a1313e01331133553e11e1013340403183e21e13305053e41e00fd2ce,0x1f08fd551dcfd5523fd553f18404f184e01104e25503013400fd554f184e0fd13efd13efd555da44fd55644f5ff5ffd557fd5584e001f18fd5591f0831fd3bdd,0xc50fd55af185e3fd15445fd55b550575f235e3fd55c5dc50151fd55df1bf1b5dc5dc53113fd55e335091f08f2b3fd55f5dc0fd56033fd5614004fd5623011805,0x5033fd5613e1fd0cc3e4fd561313fd563fd56433fd565fd5663340403fd1553d481fd567103e38101fd5683fd5693305503e1fd5613fd13f3fd56a33fd56b3fd,0x2d8fd55500fd55cfd5343e1fd5633e0131fd3befd462fd56c3e0f083f08f083fd56dfd56e33fd56f3fd57033fd5713fd5723e113e00fd573f08881188fd568f0,0x83fd56cfd3b21fd3bffd4631f1b1f9a00fd556110fd574fd57580fd55dfd53a03e4fd5643fd56933fd36233fd576f083e013e3fd577fd57811fd579fd57afd15,0x63fd57b3e113fd57c1e14004e00f1be03e3131e03e11e0331f1bf1b3e04e100f2bf2b005e2133fd56d51e1fd579155dc5fd57d5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17:List (List Nat):=[[yi,yj,y1,y6,y2,y4,y0,y3],[yi,yj,y1,y6,y2,y4,y3],[yj,y1,y6,y2,yc,y0,y3],[y8,yj,y1,y6,y2,y4,y0,y3],[y8,yj,y1,y6,y2,y0,y3],[yj,y1,y6,y2,y4,yb,y0,y3],[yj,y1,y6,y2,y4,yb,y3],[yl,yj,y1,y6,y2,y4,y3],[y6z,y1,y6,y2,y4,y0,y3],[y1,y6,y7,y2,y4,y0,yf],[y1,y6,y7,y4,y0,yf],[y1,y6,y2,y4,y0,yI,y3,yf],[yi,y1,y6,y2,y4,y0,y3,yf],[y8,y1,y6,y2,y4,y0,yf],[y8,y1,y6,y2,y0,yf],[y2i,y1,y6,y2,y4,y0,y3],[y2i,y1,y6,y2,y0,y3],[y1,y6,y2,y4,yb,y0,yf],[y1,y6,y2,y4,y4K,y0,y3],[yn,y1,y6,y7,y2,y4,y0],[yn,y1,y6,y7,y4,y0],[yn,y1,y6,y2,y4,y0,yI,y3],[yi,yn,y1,y6,y2,y4,y0,y3],[y8,yn,y1,y6,y2,y4,y0],[y8,yn,y1,y6,y2,y0],[yn,y1,y6,y2,y4,yb,y0],[y1,y6,y7,yx,y2,y4,y0,y3],[y1,yk,y6,y7,y2,y4,y0,y3],[ye,y1,y6,y7,y2,y4,y0,y3],[ye,y1,y6,y2,y4,y0,y3],[y8,y1,y6,y7,y2,y0,y3],[y1,y6,y7,y2,y4,yb,y0,y3],[y19,y1,y6,y7,y4,y0,y3],[yJ,y1,y6,y7,y4,y0,y3],[y1,y6,y7,yx,y4,y0,y3],[y1,y6,y7,y4,yR,y0,y3],[yA,y1,y6,y7,y4,y0,y3],[y1,yk,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y0,yL,y3],[yM,y1,y6,y7,y4,y0,y3],[ye,y1,y6,y7,y4,y0,y3],[y1,y6,y7,y4,y0,yI,y3],[yi,y1,y6,y7,y4,y0,y3],[y1,y6,y7,yc,y0,y3],[y1,y6,y7,yc,y0],[y8,y1,y6,y7,y4,y0,y3],[y8,y1,y6,y7,y0,y3],[y1,y6,y7,y4,yb,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17:LN true stop_T 7 stop_d_7_17:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1514 36 [0x5630991fd57e561e063e0035e3f1bfd57f115fd580f5ff5f1105dcdc0055dc55fd14155fd56e551fd57af1bf1b5f5fe19906680dce03e4fd5653fd56a3e0fd15,0x7dcdc393e1f1be03fd57b33dce03e05050fd5813550550fd56f55dc5050fd582355dcdcf4800fd557b3b306683e6fd09a3b33e1fd57033f4dfd4643e6fd56bfd,0x56031fd57111f63fd558113e5fd5663e0fd1423fd5833e1fd57233fd3b2fd5843355331e03311331155134e1003e013313fd57c3e74e20e04e20e13440e140fd,0x5850e133fd0a83fd50efd0a8e38e3fd0aafd0aa3fd56c3e155fd3b3fd586ca80fd0a9fd0aafd0aafd3c1fd0aafd466fd0aa8e118168668813e3fd5870fd5880e,0x2fd2e20fd33e00fd585008e303e70fd589fd58a0fd58bfd58cfd58dfd58e8fd58f80fd5900fd591068600608e31fd50ffd5920fd56d3fd593fd590f4e15650e0,0xfd5940fd5950013fd534fd0a9fd5965e0009fd510fd532fd56efd591f0e15650e130050e050e33fd5110e430fd5333e2fd56f330550e15055060e53e1fd59735,0x5050500fd59883e2fd4e13fd5123fd158e1fd2e3fd158fd33ffd1580e43e2fd5703e0fd3c2fd159fd467fd1598e70e160335010e05010e330e43e00550e1505,0xe53e150505050060e063e3fd15ae1fd2e4fd15afd340fd15a0e43e5fd3c3fd15bfd468fd15b8e733fd4e23fd513fd2e5fd34130fd5353e1fd5993e0fd571fd5,0x7233fd3b3fd59a33558e1fd59b8e11334040fd2e6fd3420013e2cd1d618805058e7448e213e2113661133fd0a1e13fd59c3e08e055fd3b4fd59dfd15cfd0a2fa,0x8fa8fd3c4fa8fd469fa83f293e813363e513e4fd59efd15dfd59ffd15dfd15cfd15dfd15efd15efd2e7fd15efd343fd15e33fd5a03e8fd15cfd5a1fd5a2fd15c,0xfd5a3fd5a4fd5a5fd5a6fd15cfd5a7fd15cfd5a8011fd14efd5a9fd14e13fd5aafd0acfd5a75fd14efd5abfd14e5339fd0a2fd5ac5501651fd14ffd5a85fd14f,0x3e0030035fa8885c4e463e3f6b55fd15f003e1f6b55f6bf6b5f6b553e165fd15ffd15fc4e0fd5adc4c435fd144fd144c45c45c43ef50fd143e1f9bfd143fd34,0x4fd1438e03e1fd3c5fd144fd46afd1448e03e113e013e0f64fd345383fd5ae3e1fd3b4fd5af5588fd5158e0fd59c8e11fd0a9fd0aa1fd5b011fd3ab1b210118f,0xd5b1611fd3ab1fd3c6fd46b1c7140040fd5b2fd5b3881e0fd5b4180fd5b55fd5b65c7e0fd3ab1e5fd042fd516fd0bafd0bafd586fd59d1e1fd5b711c7c7fd5b8,0xfd5b91e06e1fd5ba6606e033b7e78e43e0fd3b6b3b3fd5b8b3b3fd3c76fd46c6e006e08b31e2fd5b9f191fd5b011b21fd5bb73880e1c1e0f6511fd5bc7e1fd4e,0x477fd5bb7e0fd5bd0fd587fd59e77c1e1fd5be44fd5bb700fd4e380e0c1e0fd2ee11fd5bf7e6fd4e5fd5bb7e1c1fd2f0c1c1fd363fd366c1c1fd5c00fd588fd5,0x9f77c1e1fd5c14433fd4e63fd51afd5bd0fd5c00fd5c20fd4e30fd3678e7fd53633fd5763e1fd5a0330fd5c3fd5c40fd5c5fd5c6fd5c7fd5c8fd0a9fd0a90fd5,0x38fd5c90fd5ca11fd5758e1fd0a9e0fd1608fd5cb8e0fd5ccc1fd51bc1e5fd5c308fd53880fd589fd5a166fd5cd6e3fd5cd6fd5ce6e1fd5cffd5d011fd5d16e5,0xfd5d2fd5d3c1e13880e0fd5cd6fd5d411fd5d56e0c1fd51cc1e3fd5c40fd5376fd58afd5a26fd5cd6e1fd5d66e2fd5bafd5d7fd5d8f650fd5d90fd4d4fd51df9,0xcfd348fd368fd3763883110fd5dafd5d40fd5dbfd5b71e0fd5c5fd07cfd54bfd577fd58bfd5a3fd5dc11fd5db11b2fd5ddfd5deb2fd5df11fd4d5fd51efd161f,0xd161fd5e0fd1611044fd5c6b4811fd5e1fd58cfd5a499fd5dc1e0fd5b71e1fd5e2011fd5e39fd5e4fd5e59fd5e611fd5e71e171e001e20771fd5e8fd5e9118e0,0x1331f1911fd5eafd5eb11061e0fd452fd453fd4d6fd51fbcbcfd2f2144fd5c7b41fd578fd58dfd5a59911fd5ec1e09fd5edfd5ee9fd5ef99fd2ee00fd5f00fd5,0xf1fd5758110fd5f2fd5f3fd5f4fd5d1fd5f506fd5dbf1961e00fd5f677fd4d7fd520fd369fd377fd5c8fd0bafd58efd5a6fd5db1fd5ec1e0fd5f7fd5f8fd162f,0xd5f9fd5fafd162fd5fbfd5fc11fd5fdfd5fec1fd521c1e01fd5ff1101744f4ef4e1fd579311fd600fd590fd5a76fd5d61fd5f7fd60111fd6021101e0616e1fd6,0x3661e0011fd604fd60511081c1e13fd606fd53a3fd5d49fd607fd608fd5d19fd609fd60a1100fd60b90889fd60cfd60dc1fd522c1e3f0ef0efd5396fd54dfd5,0x7afd591fd5a8fd5ce6fd5e2fd5f86e01016e1fd60e10fd60f013e3c1ef208e306e23e906e0fd5ddfd5e4fd5edfd5f96e888fd6108e2fd6113c1e0fd523c1ea3f,0xd5cb386e33fd54f3fd57b6e1fd5defd5e5fd5eefd5fa6e30e13e16e100fd60b010e06030e63e20fd5cffd5ba06e0fd6036fd60e6e00e1fd6120e13e1fd5ba066,0xfd6130fd614006e03e3fd5be0fd5c10fd2f30fd34900fd364008e53e7fd5dffd5e6fd5effd5fb3668e2fd61533f860fd6160f9df27fd3658e03e5f19711fd5e7,0xfd5fc110fd6170fd60bb28fd6108e11e1001]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18:List (List Nat):=[[y1,y6,y7,y4,y0,y1B],[yl,y1,y6,y7,y4,y0,y3],[yl,y1,y6,y7,y4,y0],[y1,y6,y7,y4,y0,y3],[y1,y6,y2,y1l,y0,y3],[y1,y6,y2,y4,y2w,y0,y3],[y8,y1O,y1,y6,y0,y3],[y1O,y1,y6,y4,yb,y0,y3],[yt,y6,y2,y4,y0,y3],[y3Q,y1,y6,y2,y4,y0,y3],[y8,y1,y6,y2,y0,yI,y3],[yV,y1,y6,y2,y4,yI,y3],[y1,y6,y2,y4,y0,yE,y3],[y1,y6,y2,y4Y,y4,y0,y3],[yi,y1,yH,y6,y4,y0,y3],[y1,yH,y6,y4,y0,y3],[yz,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,yq,y0,y3],[yi,y8,y1,y6,y2,y0,y3],[yi,y1,y6,y2,y4,yb,y0,y3],[yi,y1,y6,y2,y4,y3,y1B],[yV,yi,y1,y6,y2,y4,y0,y3],[yV,yi,y1,y6,y2,y4,y3],[y8,y1,y6,y2,y0,y3],[y1,y6,y2,yc,yb,y0,y3],[yl,y1,y6,y2,yc,y0,y3],[y1,y6,y1K,y4,y0,y3],[y1,y6,y2,y4,y78,y0,y3],[y1,y6,y2,y2z,y4,y0,y3],[y1,y6,y2,y2u,y4,y0,y3],[y8,y1,y6,y2,y4,yb,y0,y3],[yl,y8,y1,y6,y2,y4,y0,y3],[y2v,y8,y1,y6,y2,y0,y3],[y8,y16,y1,y6,y2,y0,y3],[y8,y1,y6,y2,y2z,y0,y3],[y38,y8,y1,y6,y2,y0,y3],[yA,y8,y1,y6,y2,y0,y3],[y8,y1,y1M,y6,y2,y0,y3],[yz,y8,y1,y6,y2,y0,y3],[y8,y1,y6,y2,y0,y5h,y3],[y1Y,y8,y1,y6,y2,y0,y3],[y8,y1,y6,y2,y2u,y0,y3],[y8,y1,y6,y2,yb,y0,y3],[yl,y8,y1,y6,y2,y0,y3],[y17,y1,y6,y2,y4,yb,y0,y3],[y1H,y1,y6,y2,y4,yb,y0,y3],[y1H,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,yb,y0,y1Z,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18:LN true stop_T 7 stop_d_7_18:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1377 35 [0x3e34040e21e2fd6181fd6191e28e103ea0fd5d2fd5d701e2fd61a1e3fd60f1616001e400fd61b113fd61c3e1177f190fd61d10e01833fd2f51488bc8813e21fd,0x5fd1198fd61188fd6128fd6151e201e2fd61e1e0fd61f1e371e561e03bcfd4d84fd52434bc4bc4bc491fd2f61e13fd5cc383fd53c391e2fd57c9fd5d3fd5d891,0xe2fd5fe1e17e1337ef008e306e03e706e0f1911fd5b71e00116e68e313e36e10e1b7e60e03ea06e58e2050506e48e1334040bebe003e51e38805058e61e1016e,0x10e13e1fd6200b3006e506e383e3b7e53eb001e48334040bebe3e50b2e18e01e1014fd621fd6224fd52551e2fd623455b9e24fd6244fd6251f28f285e21e05fd,0x5925fd5aa1e8fd5ff1e7b9e2fd6261e154fd52505074e001e005e01e1fd5a9005e115511fd593511fd6001e0dc5565e0b35e336655b9e05fd6265505b7005e56,0xe1fd6036e0005fd627fd628550500fd14ee40601e00fd14e110e0fd14e010e010e1f1dfd527f1de3001fd57d3fd6293fd5a9fd594fd5ab1e4fd604fd6051e10b,0x2e2fd62ab2e0fd627fd628b2e10e01101e05e0040595e29e110501fd6069e65009955959e015e316659595565f42f425e019fd62b5e41659fd62c9f22f42e3fd,0x529f42ee5fd62d890566fd41c6e49fd60afd62e9fd62ffd63096fd53d6e051fd5501fd57efd57f5fd5965fd5ac661e06e3fd631fd6321fd6331400435e21e05b,0x2fd6345e005955b25f1df1d005e4b2fd60bb25b2b2500fd0f3fd52afd0f3e500fd53e99fd6359fd63639399fd580559e1fd60a9e119fd60cfd60d9e161019e3f,0xd637fd6389e36559e005e01015500b935e26e056fd6316655005fd637fd63854551101106655b9b9005e1fd60e6001fd63256003956019e000990fd14f0e1fd6,0x390e1fd14fe11e00fd60f0e5660e16651fd63a561fd633091106e00e0fd14fe40e0c7fd62c1100900fd14f0e1fd14fe1110e53e16e150500663e36e1b7e6003e,0x76e23e8f1de300b2b23e5b2e23fd610330b2e33e09e0009900fd0f3393fd63b3e19e83e0fd0f3fd0f3009e03e093fd611339e039e003e3c1ed3ef2006e0fd63c,0xfd63dfd63efd63f6ee3e44040f1df1d003e5b2e1330505e03e903fd52b0e330e03e0fd581338001050e4335010e350e0c4c40e5c4e51c7e10e2330e050e2b3b3,0xe25010e1505b21005fd64050550e0fd61290e1305e00605050e0b9e105050e1550050e5b7b7fd6410e3c4e26e00b7fd6420b3b3fd6430e2c4fd2f70e3c4e450,0xe050e33fd52c0e3303fd5823e1fd5ad8006005050e13300633500c4e000685b3b3c4e0fd540c4e15c45c4e3033fd5973e166500b73880e05b3b3fd6446e05b75,0xe0660b3b36e0550e155fd5ba60e2c4e160b30060e2c4e360b3b3fd6450e4c46fd46e005e000fd64635e26e05fd647f6c505fd637fd6385fd64155b2b20b3b305,0xb255fd2f8fd34b505e1fd613fd62000b3b30b3e00e2c40e3300c4e0b3e100550e35e10b7b75fd649fd64a5e0fd64b5e03566b3e1fd627fd628b3e10b35955fd2,0xf9b3005e1fd614b3b30e1c4c4b3e00e0b30e0c4c40e3c4e36fd64c60e050e35050e0b2b233f430fd64d0fd2fafd34c003e5fd3b66fd64e63e1b3e000b3b3005b,0x300fd64f3b33fd6503e1b3e43009933fd2fbb33fd163003e1b33fd61533b3e001fd65100fd28bbe40014befd2fc4e0fd652434e2550e0131001be4e1be00fd61,0x64f1dfd64dfd52e3fd562fd583fd5ae3e11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19:List (List Nat):=[[y1,y6,y2,y4,y0,y1Z,y3],[y2b,y1,y6,y2,y4,yb,y0,y3],[y1,yk,y6,y2,y4,yb,y0,y3],[yw,y1,y6,y2,y4,yb,y0,y3],[yw,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,yb,y0,y1N,y3],[y1,y6,y2,y4,y0,y1N,y3],[yz,y1,y6,y2,y4,yb,y0,y3],[y1j,y1,y6,y2,y4,y0,y3],[y1j,y6,y2,y4,y0,y3],[y1,y6,y79,y4,y0,y3],[y2B,y1,y6,y2,y4,y0,y3],[y2B,y1,y6,y2,y0,y3],[y5c,y1,y6,y2,y4,y0,y3],[y1,y6,y15,y2,y4,y0,y3],[y1,y6,y15,y4,y0,y3],[y1,y6,y2,y4,y11,y0,y3],[y1,y6,y2,y11,y0,y3],[y1,y6,y2,y4,yb,y0,y3],[y1C,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y1k,y4,y0,y3],[y1,y2,y1k,y4,y0,y3],[y1,y6,y2,y4,y2O,y0,y3],[yr,y1,yk,y7,y2,y4,y0,y3],[yr,ye,y1,y7,y2,y4,y0,y3],[yr,ye,y1,y2,y4,y0,y3],[yr,yt,y2,y4,y0,y3],[yr,y8,y1,y2,y0,yI,y3],[yr,y1,y2,y4,y0,yE,y3],[yr,yz,yi,y1,y2,y4,y0,y3],[yr,yz,y1,y2,y4,y0,y3],[yr,y1,y2,y4,yq,y0,y3],[yr,yi,y8,y1,y2,y0,y3],[yr,yi,y1,y2,y4,yb,y0,y3],[yr,yA,y8,y1,y2,y0,y3],[yr,yz,y8,y1,y2,y0,y3],[yr,y1Y,y8,y1,y2,y0,y3],[yr,y17,y1,y2,y4,yb,y0,y3],[yr,y1H,y1,y2,y4,y0,y3],[yr,y1,yk,y2,y4,yb,y0,y3],[yr,yw,y1,y2,y4,y0,y3],[yr,y1,y2,y4,y0,y1N,y3],[yr,yz,y1,y2,y4,yb,y0,y3],[ybw,y1,y2,y4,y0,y3],[yr,y1C,y1,y2,y4,y0,y3],[yr,y1,y2,y4,y2O,y0,y3],[y1,ybx,y2,y4,y0,y5,y3],[y8,y1,y4f,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19:LN true stop_T 7 stop_d_7_19:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 951 94 [0x33fd4e83fd52f40403b4fd54533fd5603fd5623381013305053e9fd56bfd5623fd5991fd5b911fd3aa1fd653b2b2fd3aab2140043883fd3aa10fd6545fd6555b,0x2e001e4befd530bee1b4b41fd584fd59afd5afb2b211fd5b01b2fd64e11b250055f1de3005e5b2e3fd617b2b25e0b25310e110011fd6560095b20e03e11e10e1,0x1e10e13e11e10e11e10e310fd6180e53e31e10e11e10e53e801e63fd6193e201e1fd63903ee1e10e11e10e11e2003e801e57001e303e60e13e11e70e230e43e0,0x1e00e01e00e53e11e5060e063e31e50e41e13e11e23ec4e20e04e20e13440e9334040fd042e13e203e105501e501c7c71e13e413e3fd6570fd6580e2fd2fd01,0xe23ef200fd659fd65a0fd65b11fd5b43e3011fd63a03e71030e83e605500150e35050e21150e13e3fd0dce10e1fd2fe0b30e63ea0550b3e13e30505060e063e,0x34040bebe003e51e13305053e11e101e03fd65c431e244fd65d45501e1400bcbc4e19e04bc001fd61bfd61e11fd0f3fd64f3fd1463fd4d943fd5313404031e03,0xfd546391e13e11e23fd61f3305501e13e31e34fd1464fd1464fd146491e1433fd1461edfd61c1e29fd65efd65f91e1fd56733fd6601e19fd63b33fd640fd6501,0xe3554e0040fd0f3fd0f3005e6115fd661551e0fd61d1e2950011900500f191b411fd3acb2fd5b71fd662001fd3ac1c710fd0bae11400401e00fd663c7fd664c7,0xe1fd3ac1e8c7c7fa7e0110f28e210e21e00e11e10d3e30400fd66501ef100d3e1fd6661e1060e166b4b40e0b4e00e5b4fd666b4b40e06e300b4b4fd667b4e210,0xea1e60e3b4e000fd6670e71e00b40b4090e250e3b2e1b4b400990e1b2b2b4b40e290e19fd6680eb9e70e19e30fd6690e4909e00e560e210e26e30e190fd6690e,0x10010e99b4b40e56e00e3fd3c8b4b4fd66a6e00e1600b30060e45b4b40e1fd3c866fd66b00fd66c0fd6690e0b200b40e6b4fd66db4b40e05b40e3b40fd66eb4,0x66b3e10fd667b3e10e7f600440e14e50e84e00e01fd66f11b410b103b414004b410b4b2fd670b2e101e4bebe11b4e450e8b2e3b40b4ea009b4b4040041e30bae,0x50081e10e11e10e21ee08e70e31e40ea10e0100110e010eb1e70e9204021e202e30031e13e012e2620b7e73e56e133]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20:List (List Nat):=[[y28,y1,yk,y7,y4,y0,y5,y3],[ye,y28,y1,y7,y4,y0,y5,y3],[yby,y8,y1,y2,y0,y5,y3],[y1,y2,y4,y0,ybz,y5,y3],[yJ,y19,y7,y2,y4,y0,y5,y3],[y4U,y1,y7,y2,y4,y0,y5,y3],[y19,y1,yk,y2,y4,y0,y5,y3],[ye,y19,y1,y2,y4,y0,y5,y3],[y19,y1,y1U,y2,y4,y0,y5,y3],[y1V,y19,y1,y2,y4,y0,y5,y3],[y8,y19,y1,y7,y2,y0,y5,y3],[y1,y7,y2,y4V,y4,y0,y5,y3],[yJ,y1,yk,y2,y4,y0,y5,y3],[yJ,ye,y1,y2,y4,y0,y5,y3],[yJ,y1,y1U,y2,y4,y0,y5,y3],[yJ,y1V,y1,y2,y4,y0,y5,y3],[y8,yJ,y1,y7,y2,y0,y5,y3],[y1,y2,y4V,y4,y0,y5,y3],[yJ,y1,y2,ybA,y4,y0,y5,y3],[y8,yJ,y1,y2,y0,y5,y3],[yJ,y1,y2,y4,yX,y0,y5,y3],[yJ,y1,y2,y4,yb,y0,y5,y3],[yA,y1,y7,y2,yR,y0,y5,y3],[y1,y2,y4,yR,y0,yL,y5,y3],[yM,y1,y2,y4,yR,y0,y5,y3],[yi,y1,y7,y2,yR,y0,y5,y3],[y8,y1,y7,y2,yR,y0,y5,y3],[y1,y7,y2,y4,y3R,y0,y5,y3],[y4W,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,yR,y0,y5,y1B],[yl,y1,y7,y2,y4,yR,y0,y5],[yi,y1,y2,yR,y0,y5,y3],[y8,y1,y2,yR,y0,y5,y3],[y1,y2,y4,y3R,y0,y5,y3],[y4W,y1,y2,y4,y0,y5,y3],[yl,y1,y2,y4,yR,y0,y5,y3],[y1E,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y1G,y0,y5,y3],[yA,y1,y2,y4,y0,yL,y5,y3],[yM,yA,y1,y2,y4,y0,y5,y3],[yA,y1,y7,y2,y0,yI,y5,y3],[yA,y8,y1,y7,y2,y0,y5,y3],[yA,y1,y7,y2,y4,y0,y5,y1B],[yl,yA,y1,y7,y2,y4,y0,y5],[y3H,y1,y7,y2,y4,y0,y5,y3],[yw,y1,yk,y7,y4,y0,y5,y3],[yw,y1,y7,y2,y4,y0,y5,y3],[yw,y1,y7,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20:LN true stop_T 7 stop_d_7_20:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 486 102 [0xb4f191b2fd671b201fd5b7c71660e52e20e06e00e060220e06e0bee93302023e413e60e07fd5bbc9c911007c2424fd5bcf69440101204fd672fd673070e23040,0x30c9c90b7b7f3afd5be4101042fd5bf01fd102bc2140fd30820101204fd6740700440e1304fd0b2c9c960f3a0fd36afd5c1204e2bee402e30031001f35203004,0x40e5f3a0e22b5b520e5b7b7fd309b7b70e0b7b73b4b43044aa12140fd30a0e066fd5cd6fd67562fd6761011210fd67720b20512fd6781fd6790fd6752fd5ce1f,0xd67a660066fd5cf61010fd6762fd5d0b2b219fd67b91fd5d1d2fd67cfd5d2fd67ad2e0661b2fd5d3662e11002e0fd67d442c9e0662e2116600660e06e32e00e6,0x662e10e16e420402c2c20a0b2e62e100310012004011022f492e000312002115c7c7220166b20519fd67e92b2fd67f2fd5d4b22d2d21012fd680fd5d5fd67bd2,0x6fd681fd67f1fd682b3e0990020fd68320051fd680990fd67b6fd684b322fd685fd5d6b3fd686006e2fd5ba0fd687fd688fd5d7b36e201fd681fd5d81001104,0xbe4fd5d9fd102e0fd6891a2fd68a1e0fd68b0011fd3a9fd5b0b4b41b2e102ae03110afd30bafd36cae0fd689a11b2afd68cae1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21:List (List Nat):=[[y1,y7,y2,y4,y3S,y0,y5,y3],[ye,y1,yk,y7,y2,y4,y5,y3],[ye,y1,y7,y2,y4,y0,y5,y3],[y1,yk,y7,y2,y4,yL,y5,y3],[y1,yk,y2,y4,yL,y5,y3],[y1,yk,y1U,y2,y4,y0,y5,y3],[y1V,y1,yk,y2,y4,y0,y5,y3],[y1,yk,y7,y2,yc,y0,y5,y3],[y1,yk,y7,y2,yc,y0,y5],[y8,y1,yk,y7,y2,y0,y5,y3],[y4X,y1,y7,y2,y4,y0,y5,y3],[y1,y1U,y2,y4,y0,yL,y5,y3],[y1V,y1,y2,y4,y0,yL,y5,y3],[yi,y1,y7,y2,y4,yL,y5,y3],[y6A,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,yc,y0,yL,y5,y3],[y1,y7,y2,yc,y0,yL,y5],[y8,y1,y7,y2,y0,yL,y5,y3],[y1,y7,y2,y4,yb,yL,y5,y3],[y1f,y1,y7,y2,y4,y0,y5,y3],[y1f,y7,y2,y4,y0,y5,y3],[y1,y1S,y7,y4,y0,y5,y3],[y1,y7,y2,y4,y1h,y0,y5,y3],[y1,y7,y2,y1h,y0,y5,y3],[y1,y7,y2,y4,y0,y6E,y3],[yM,ye,y1,y7,y2,y4,y5,y3],[yM,ye,y1,y2,y4,y5,y3],[yM,y1,y1U,y2,y4,y0,y5,y3],[yM,y1V,y1,y2,y4,y0,y5,y3],[yM,y1,y7,y2,yc,y0,y5,y3],[yM,y1,y7,y2,yc,y0,y5],[yM,y8,y1,y7,y2,y0,y5,y3],[y3T,y1,y7,y2,y4,y0,y5,y3],[ye,y1,y7,y2,yC,y0,y5,y3],[y1,y7,y2,y4,yC,y0,y5,y3],[y1,y7,y2,yC,y0,y5,y3],[ye,y1,y2n,y7,y2,y0,y5,y3],[ye,y1,y7,y2,yG,y4,y0,y5],[ye,y1,y1U,y2,y4,y0,y5,y3],[ye,y1V,y1,y2,y4,y0,y5,y3],[ye,y1,y7,y2,y4,yI,y5,y3],[yi,ye,y1,y7,y2,y4,y5,y3],[ye,y1,y7,y2,yc,y0,y5,y3],[ye,y1,y7,y2,yc,y0,y5],[y8,ye,y1,y7,y2,y0,y5,y3],[ye,y1,y7,y2,y4,yb,y5,y3],[yl,ye,y1,y7,y2,y4,y5,y3],[yl,ye,y1,y7,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21:LN true stop_T 7 stop_d_7_21:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 693 93 [0xb221010fd68d2fd5dab2e111fd6891fd5dbfd68e1fd67b00121fd5b7fd68f11afd69012fd5dcfd691fd6921aafd68dfd67ffd6931fd6941e1fd695fd696befd6,0x9730010312fd3b0b4309a9fd695fd3adfd5ddc8fd102e399fd68ab2fd68cb2e1fd68efd68f3003c8c8b2b2fd69199fd68efd116fd116b2e0fd4c1fd5deb2e4aa,0xb3fd6962fd5df0fd0b4201007fd0b444fd6924fd5e0fd1031fd0b44fd698fd6994fd69a3010fd69b30fd67f99fd67592fd5e29909200629fd5e39fd6959fd3ae,0xfd5e4afd69c96006fd103e1aa99fd6919e0fd68f9fd699fd69b9e6fd4c2fd5e59e930039fd696a2fd5e6b3e0112afd5e7fd69c1200bc4e0bc4bc44fd5e8fd104,0x4bc4fbb44aa9fd677fd68391e1fd69db4b4fd69e1e0fd4c3fd5e91e1a19fd69ffd6a09fd6a199fd30c14e00e011331e101e1fd6a2119c8fd6a3c8e0192299020,0x12fd5ea9e14fd1644fd164fd30d144aa92291e2fd6a41fd6a55b4b451e0fd4c4fd5eb1e1a19fd42ffd4309fd431994fd1654fd165443395591e13e11e0331e13,0x193fd6a63e01fd6902fd6a2fd6a4fd4571fd5ecfd6a71fd6a8fd6941e22fd6a521e1fd44844fd6a9fd6aa41e0fd6abfd6ac0fd69d10035003bc44fd6adfd6aef,0xd6af0fd69e5003fd6b00fd69fb2c8fd42f003b29fd6abfd5eda990c9c99fd104fd6a09b299fd6a39e0fd4309e069e108893fd6a6fd104fd104aa9e1fd6a79fd6,0xaefd6b09e0fd4c5fd5ee9e30fd4310fd6a12c803fd4569afd6acfd5ef011070c24c24fd5f0f694b30b3fd6b12fd6a9fd5f2c7fd6b2c722d2d2101fd5f3d2d260,0xfd673c2fd674c2fd36dfd378fa3fa3d222fd6b32b3b325fd166fd1665b3b3fd5b1fd4c6fd5f4fd662fd671b3fa3fa3b3c7e0fd6b46b3b3fd67b996d22fd6aafd,0x5f5fd6b511fd6b1621fd5f6d21b450d1c2fd6b6fd4bcc20015003ca12100d22fd6b72fd5f7d2fd6b8d22fd6b9fd6ba112d2fd5f8d29fd6bb06006fd3adfd6abf,0xd5f9f00fd6bcfd6bdf69e19906680fd6bed2fd6bfd2e1fd68eb23003f00f00d2d2fd68e9fd6a79fd167fd167d2d2c7e0fd4c7fd5fac7e306d2a062fd6acfd5fb,0xfd6c01121fd689fd5fcfd6bc112fd6a211fd5fdf00fd6bdfd6c01fd6c11e34e1fd6b2fd6b5f00f001fd4c8fd5fe11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22:List (List Nat):=[[y3T,y1,y2,y4,y0,y5,y3],[ye,y1,y15,y2,y4,y0,y5,y3],[ye,y1,y2,yC,y0,y5,y3],[y1,y2,y4,yC,y0,y5,y3],[y1,y2,yC,y0,y5,y3],[ye,y1,y2n,y2,y0,y5,y3],[ye,y1,y2,ybB,y4,y0,y5,y3],[ye,y1,y2,y4,yI,y5,y3],[yi,ye,y1,y2,y4,y5,y3],[ye,y1,y2,yc,y0,y5,y3],[y8,ye,y1,y2,y0,y5,y3],[ye,y1,y2,y4,yb,y5,y3],[yl,ye,y1,y2,y4,y5,y3],[y39,y1,y7,y2,y4,y0,y5,y3],[y39,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,ybC,y0,y5,y3],[y40,y1,y7,y2,y4,y0,y5,y3],[y1,y1U,y7,y2,yc,y0,y5],[yl,y1,y1U,y7,y2,y4,y0,y5],[ybD,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y4O,y0,y5,y3],[y1,y3C,y7,y2,y4,y0,y5,y3],[y1V,y1,y7,y2,yc,y0,y5],[yl,y1V,y1,y7,y2,y4,y0,y5],[yt,y7,y2,y4,y0,y5,y3],[y1,y2A,y7,y2,y4,y0,y5,y3],[y1,y2A,y2,y4,y0,y5,y3],[y2N,y1,y7,y2,y4,y0,y5,y3],[y2N,y1,y2,y4,y0,y5,y3],[y8,y1,y7,y2,y0,yI,y5,y3],[y1,y7,y2,y4,y0,yE,y5,y3],[y1,y7,y2,y4,y0,yE,y5],[y1,y7,y2,y2s,y4,y0,y5,y3],[y1,y2,y2s,y4,y0,y5,y3],[y1,y1P,y7,y2,y4,y0,y5,y3],[y1,y1P,y2,y4,y0,y5,y3],[yz,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,yq,y0,y5,y3],[y1,y7,y2,y4,yq,y0,y5],[yi,y8,y1,y7,y2,y0,y5,y3],[yi,y1,y7,y2,y4,y5,y1B],[y1,y7,y2,y4,y2P,y0,y5],[yl,y1D,y1,y7,y2,y4,y0,y5],[y1,y7,y2,yc,yb,y0,y5],[yl,y1,y7,y2,yc,y0,y5],[y1,y7,y2,yc,yX,y0,y5],[y27,y1,y7,y2,yc,y0,y5],[yl,y8,y1,y7,y2,y4,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22:LN true stop_T 7 stop_d_7_22:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 1034 42 [0x2201100220200230037007224e2c2f69fd6c2c24401fd6c3001212fd5b42c2e1b3b3fd6c32202e0fd166fd166522b322fd480fd48e2fd471fd5b5fd66322c72e,0x1fd6c4d222c24020d222b301015c7c72e25e1d22d22e230036006fd0dce1fd6c5fd0dc2c2e25c2fd1665fd36bc2fa3c2fd6c622b3e25fd5b6b3fd166fd6645fd,0x67bb3fa3b32e15e1c7c72fa3262b3252b32b35fd1665fd166200c2c22f4926602e000c4620026622d222c7e02e0fd6c705c4c42dd2402e002e0001e622d22fd6,0xc82e002e0c7112e0fd6c92c2e101102c2c211c7e02f69e106600fd6cac7fd6cbc7e1fd3adb230036990c7eb2f00f009f00f00fd167602062602e0c7200fd6c20,0x6602e000362002662fd472fd5b8fa7e02f002c2e20022002e0fd3a92fd5b9fa722f00f001e0fd6cc11221e0244fd6c4fd6c74401e2f00f000e14e004044033fd,0xe0004fd0b2440e0550fd69744fd6b63fd0b2e13e0443e0fd0b2fd0b23e04fd1683fd6cd3e0433020e233fd0bbe001100fd4b72fd6adfd0ba33fd6cefd6cf303,0xc9fd0e03fd6cd330e2fd0bbe0399fd6ce3e1fd0bbfd0bbfd699fd6ae8e03fd0bbfd0bb3e088fd0bbe1fd4b71d1bc401fd6cf30e443fd0e120e43fd0bc6010011,0xa01fd69a23fd6d0300fd0e10e33e080fd0bce0399fd6d03e08e0fd0bcfd0bcfd69bfd6b03388fd0bcfd0bc3e088fd0bce138ca0134fd6d14fd6d24400c9e1fd6,0x84c9fd399c91e150051e2fd4c9fd5ff1e101e09c9e0fd6d31e0a011fd6b7fd601b24040f35f35aa02201e2fd6b7130031e1b2fd6d41e0fd67b11c7fd685fd602,0xc7400401e00fd6b32f492c7e2130031e7c7fd6d51166006fd6d30a2fd6d422fd6d5fd6030fd6d60fa01fd6c81e2afd604a0b2fd6d6b20fd0ebe100b2b2fd686b,0x2f4b1e0fd6b81e2001e1a11fd4cafd6051e10b2e0fd6d7b2e0002fd607019404001019bafd608baeb10019fd6d80fd6d92fd6da1003b2fd67899fd6b9fd60999,0x9049fd6db99fd104e09e2119e50390e09339b29e0bafd60abae2fd6dc21191fd67e920b52fd60bb2fd67d091219fd6c91fd6dafd60c009fd6dd00309fd0f4e2,0xfd6792291912129fd6ba9559e4fd4cbfd60d9e1669e602fd6d82fd6dc0fd6dd0116b52fd60e0119e00e0fd6de0e1fd67a0c701e00fd60f0e1660e410100220,0x3e203e00e1660e0110e163fd0ebe300b2e39e0fd69c99fd6bc00b2e3afd68c6b23fd610880b2e4003003900fd0f4996e09b29e3fd6a39e508893fd6dffd0f4f,0xd0f4009e1fd6bd9339e03fd611889e130fd0e2fd0e200fd0bdfd0bd3fd6e0fd6e1383fd0bdfd0bd36f1ee033880fd0bde400338e03300fd16933fd6e2fd6e333,0xfd6e4fd6e53669e53e09e233889e40e0660e1fd612]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23:List (List Nat):=[[yz,y8,y1,y7,y2,y0,y5,y3],[y1Y,y8,y1,y7,y2,y0,y5,y3],[yl,y8,y1,y7,y2,y0,y5],[y2M,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,y55,y5,y3],[y1,y2,y4,y0,y55,y5,y3],[y56,y1,y7,y2,y4,y0,y5,y3],[y56,y1,y2,y4,y0,y5,y3],[y2f,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,y3e,y5,y3],[y1u,y1,y7,y2,y4,y0,y5],[y3d,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y41,y4,y0,y5,y3],[y1,y2,y41,y4,y0,y5,y3],[y1,y42,y7,y2,y4,y0,y5,y3],[y1,y42,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y5i,y0,y5,y3],[y1H,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,y1N,y5,y3],[y1j,y1,y7,y2,y4,y0,y5],[y1j,y7,y2,y4,y0,y5],[y6B,y1,y7,y2,y4,y0,y5],[y1C,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y2O,y0,y5,y3],[y1,y7,y2,y4,y25,y0,y3],[y1C,y1,y7,y2,y4,y0,y5],[y1,y2,y1l,y0,yI,y5,y3],[yi,y1,y2,y1l,y0,y5,y3],[y7a,y1,y2,y4,y0,y5,y3],[yA,y1,y2,y1l,y0,y5,y3],[y1,y2,y1l,y0,ybE,y5,y3],[y7a,y1,y2,y1l,y0,y5,y3],[ybF,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y0,ybG,y5,y3],[y1,y2,y4,y0,ybH,y5,y3],[y1b,yt,y2,y4,y0,y5,y3],[y1b,y1,y2,y4,y0,yE,y5],[ybI,y1,y2,y4,y0,y5,y3],[y1b,y1,y2,y4,yq,y0,y5],[y1b,y1C,y1,y2,y4,y0,y5],[y8,y1,y5j,y2,y0,y5,y3],[y1,y5j,y2,y4,yb,y5,y3],[y8,y1,y5k,y2,y0,y3],[y1,y5k,y2,y4,yb,y0,y3],[yz,y8,y1O,y1,y2,y0,y5,y3],[y1,y2,y4,y0,ybJ,y5,y3],[yw,y1O,y1,y4,y0,y5,y3],[y6F,yt,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23:LN true stop_T 7 stop_d_7_23:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 837 5 [0x266fd6dc6fd6e6fd6dd020b2b52fd61300fd6e7266fd6d46fd6e803fd6d62009a2fd6140e0b3fd6e9b36e02b3e60e4f66b3002b3fd6c0b300b33fd615884c24c,0x24404033fd0e233fd6e0314040010133b4b40202330101100110013e0ddb433fd6e1400433022001101b4e21b4b43e0b4e400300ddb433f1ef1e2c422c4033fd,0xbdfd0d1fd0d1443e013e0130e013e12e1383e2884fd6ea4fd6eb1fd6ec0443fd169113fd6e240404401e131e102201e13e593fd6e33e01e13113fd6e4404044,0x3302201e13e11e0331e193fd6e53e0120922939e1771104fd616fd0ebfd0eb2a21616fd617b2e00e04e300140401e10e11e10e310fd6180e140401e20e21e10e,0x5fd67cfd68801e1300301e63fd619001e5fd6de0e11e14e3001100110013fd61a1e0c7277bce144fd61b0fd0f4fd6e920962612fd61d9e14040440e05503e11e,0x4331e10193fd6df3e21e07e10011bc4e19e0001fd4ccfd61e110e02fd6ed220e16e40e02e00e1220e820fd6ee0e56e1010ec20fd6ef0e11166010e9211b22e20,0xe520e22050220e7662e20e06e00e06e22e006e00e02fd6f0220e12b3e30e02e10e42030e220fd6ee0e6266fd6f12e20e520fd6ef0e1205002e10e2224e20ec22,0x4e10e62b2e42e00ef501e60e3ae80e6fd6f204010e0fd6ed0e0b801e00e34401e0001e100d3d30010100fd6ee001e10e41e40e1ae00e49e70e29030ea9e40e19,0xfd6ef0e09e00e59e5009e60e21001e10e210e01e02e4620b7e73003200b3e22b3212440e01e001e0221122b22210e13e16e150500663e16e1b7eb3e76e53e1,0x4040bee13e31e105053e11e1016fd6f3266fd6f49200b5205fd62040401e2331e102023301e93e3a1ae03e01e2abebeaa114e02201e14005400fd6f51e04e4c5,0xfd6f6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24:List (List Nat):=[[y2L,yt,y2,y4,y0,y5,y3],[ybK,yt,y2,y4,y0,y5,y3],[ybL,yt,y2,y4,y0,y5,y3],[y58,yt,y2,y4,y0,y5,y3],[yt,y2,y4,y0,y5,y3,y4Q],[ybM,yt,y2,y4,y0,y5,y3],[y2c,yt,y2,y4,y0,y5,y3],[y8,yt,y2,y0,y5,y3],[yt,y2,y4,y0,yN,y5,y3],[yO,yt,y2,y4,y0,y5,y3],[y8,y1,y3a,y2,y0,y5,y3],[y1,y3a,y2,y4,y0,yN,y5,y3],[yO,y1,y3a,y2,y4,y0,y5,y3],[y1,y1M,y2,y0,yI,y5,y3],[yz,y8,y1,y2,y0,y5,y3],[y8,y1,y2,y0,yE,y5,y3],[y8,y1,y2,y0,yE,y5],[y1,y2A,y2,y4,y0,yE,y5,y3],[ybN,y1,y2,y4,y0,y5,y3],[yz,y1,y2,y0,yE,y5,y3],[y1,y1q,y2,y4,y0,yI,y5,y3],[y1,y2,yS,y0,yI,y5,y3],[y1,y2,y4,y0,ybO,y5,y3],[yz,y1,yH,y2,y4,y0,y5,y3],[y5l,y1,yH,y2,y4,y0,y5,y3],[yi,y1i,y1,y2,y4,y0,y5,y3],[yi,y8,y1,yH,y2,y0,y5,y3],[yV,yi,y1,yH,y2,y4,y5,y3],[y1,yH,y2,y4,y0,y5,y3,y6C],[y1i,y1,yH,y2,y4,y0,y5,y3],[y1i,y1,y2,y4,y0,y5,y3],[y8,y1,yH,y2,y0,y5,y3],[y1,yH,y2,y4,yb,y0,y5,y3],[yV,y1,yH,y2,y4,y0,y5,y3],[y1,yH,y2,y4,y0,yN,y5,y3],[yO,y1,yH,y2,y4,y0,y5,y3],[yi,y1,y2,y0,y3e,y5,y3],[yi,ybP,y1,y2,y4,y0,y5,y3],[yi,y1,yQ,y2,y4,y0,y5,y3],[yi,y1,y2,y0,y1N,y5,y3],[yz,y1,y2,y4,y0,y5,y5m],[yz,y1,y2,y4,yq,y0,y5,y3],[yz,y1,y2,y4,yq,y0,y5],[yz,y1,yQ,y2,y4,y0,y5,y3],[y1,yQ,y2,y4,y0,y5,y3],[yz,y1,y2,y0,y1N,y5,y3],[yi,y8,y1,y2,y0,y5,y5m],[yi,y1,y6r,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24:LN true stop_T 7 stop_d_7_24:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 916 103 [0x1144022001e05004fd6d2404e5fd4cffd6234e1bdfd6f7004e2220211045500fd6f84004e4cf5f28550511fd6f90220e01244500fd6fa4040de55f28de5de500,0x4e2220244110e040054c04e0004e6bbfd6fb40e0c000fa1fd6240fd6fc0010ae000b80e1fd6fd20b8001010e44e40fd6fe0e0b801120e54004e40e1fd6d211fd,0x6ff0220e0125fd7000f28f28fd7015fd70244c0c04040c0fd39dfd625fd665c0f36c0fd70320202fd399020fd7042b5e20e2b8b8fd6f6b3b3fd6f72b8e05005f,0xd6fb00fd7032aa25fd62600fd6665fd6d300b32005200a0e140050550015005e20020010e6fd70504011fd7060e0fd7070e0b801120e150055005e00050e2202,0x66c5e32e00063003fd6d433b3e23001011fd708fd709630e1b3fd704b3b306020e0b3fd70a006e10e3b30fd70b002e00e0266fa40e320c00e02e30e050e0fa0,0xbb0e1bb0edfd6d46a6fd6270fd6d600b20e420e3a0e1220e52f4b020fd70b22022020020e3bbef002aa2fd70caab25fd62800fd66752bbbb0e0200550050fa2,0xfd6c81e0ab2fd70cb24004a10a2f242a0e01e030031e1f12f1211ae3fa2fd70d0e2fd70eafd70fbbe1ab2fd62ab4fd6d7b4e0bb00ae4b4fd706002fd70822dd,0x530e12fd707220e12fd70922f1150e12e00e120e320ee5fd7085515005e00e15e00ef00c7fd710205b2fd711255101b39e0210fd62b11629902561202fd62ca,0x99b2fd62eb2fd71201fd41dfd41bb299fd62f4004200b2e1fd713b2b500110300399b2fd08ee0b2e0fd4d0fd630b2e1b3b3b2fd6f3baba4420fd7142fd41db50,0x1e166bde32e06e03003fd6dc33fd6f32265fd6316610aa0fd632fd71066b206fd711610fd63315500355fd71559fd716950355bae4032232b42b44e15b4e80e2,0x99099010122b39920255fd710502e102e0a2bbe0115b4e6292e2020fd71750e0a002920e0500292e00e1259229eb22fd718920254040f12e3220fd7192f242b2,0xb201103003990b2e222b25fd634b2b2fd67eb2b3b3b2fa42fd7182e102a2bbe02b25b4e40e129e1020c00e350e0212122092025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25:List (List Nat):=[[yi,y1,y2,y11,y0,y5,y3],[y5l,y1,y2,y4,yq,y0,y5],[yi,y8,y1,y2,yq,y0,y5,y3],[yi,y8,y1,y2,yq,y0,y5],[y43,yi,y1,y2,y4,y0,y3],[yV,yi,y1,y2,y4,yq,y5],[y54,y1,y2,y4,y0,y5,y3],[y8,y1,y2,yq,y0,y5,y3],[y8,y1,y2,yq,y0,y5],[y1,y2,y4,yq,y0,y59,y3],[y43,y1,y2,y4,yq,y0,y3],[y1,y2,y4,yq,yb,y0,y5,y3],[y1,y2,y4,yq,yb,y0,y5],[yV,y1,y2,y4,yq,y0,y5],[y1,y2,y4,yq,y0,yN,y5],[yO,y1,y2,y4,yq,y0,y5],[yw,yi,y1,y2,y4,y0,y5,y3],[yi,y1j,y2,y4,y5,y3],[yi,y1,y15,y2,y4,y0,y5,y3],[ybQ,y1,y2,y4,y0,y5,y3],[y7b,y1,y2,y4,y0,y5,y3],[yi,y1,y1q,y2,y4,y0,y5,y3],[yi,y1,y2,yS,y0,y5,y3],[ybR,y1,y2,y4,y0,y5,y3],[y3D,y1,y2,y4,y0,y5,y3],[y8,y1,y2,y2P,y0,y5],[y1,y2,y4,y2P,yb,y0,y5],[yw,y1D,y1,y2,y4,y0,y5,y3],[y1D,y1,y1S,y2,y4,y0,y5,y3],[y2f,y1,y2,yc,y0,y5,y3],[y1,y48,y2,yc,y0,y5,y3],[y1,y2,yc,y0,y3c,y5],[y1,yk,y2,yc,yb,y0,y5,y3],[yw,y1,y2,yc,y0,y5,y3],[y1,y1S,y2,yc,y0,y5,y3],[y1,y2,yc,y25,y0,y3],[y1,y3U,y1K,y2,y4,y0,y5,y3],[y1,y1K,y2,y4,y0,y4Z,y5,y3],[y50,y1,y1K,y2,y4,y0,y5,y3],[y3V,y1,y1K,y2,y4,y0,y5,y3],[y3V,y1,y2,y4,y0,y5,y3],[ybS,y1,y2,y4,y0,y5,y3],[y2Y,y1,y2,y4,y0,y5,y3],[y8,y1,yQ,y2,y4,y0,y5,y3],[y8,y1,y2,y0,y1N,y5,y3],[y8,y1t,y2,y4,y0,y5,y3],[y8,y1,y3E,y2,y4,y0,y5,y3],[y8,y1,y2,y2O,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25:LN true stop_T 7 stop_d_7_25:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 912 5 [0x50e02b3b3fd711010ec20fd71a0e11150010e4900fd71a09fd717022050e1509020010e15002e2009e62005e229e435e195e0009e6500995fd0d0fd0d059e350,0xe49e30209e340049e5060069330900320099fd0dde09e1fd6da9e1fd71b0e09090e390eafd6dc6fd71b6fd6370fd6dd0090e9fd71c032e00e390e52020200200,0x220220e2c0ef009e55fd63800fd66950e099c050fd71d05fd71e50050e59e40fd71f009e10e19e10e2fd71d0e4903909e00e099bae10559fd0d0e49e735059e3,0xfd71cfd71e9e3fd0cf559e000aa9220e230e09229e72e20e01200129900250900fd71a0e090220e0209eb0e15050500550e620e05e00e2fd72000fd7210e0bae,0xe550500550e6550066020990e19e2110efc010e1fd6390e2fd6de0ef00262609202fd63a0e25119e40e25530e9505050e250e4211fd7222e20e520e2205022,0xe12929300fd720200550e02f11f11fd716010ed20fd7210e11150010e7311302e20e520e22baf0d0e9fd7230fd7240e0fd7250e2311330e822d70eff12baba2,0x3e00ef002fd72630e51e000110e43e00032030afd726301030b400fd0c7330bae903e2b4b43e0b4b4f1ee439933fd0d8e13309e533900393fd6e53e29e0339e,0x6339fd0daef609e13fd6e53e58809fd0c9ed3e96fd7279aa9a00f12ab2b2ab2fd728b2e1066030039e0aa0af12f12aab2e0afd68cae0b2e1ae1b4fd0dde39e83,0x3090039b2b29009e3c8fd6a3c8c89e2b599f09f09fd0d0ef603e1fd72939e13fd6df3e3fd0cfe93ea1afd72a2fd63cfd72a12fd63d0fd72b22fd72c01fd72dfd,0x63e1fd72e0062fd72dfd63f20040110022f492e002e000312002112c7e124004220a2f242a0e011030031001f12f1222b2e0a0e1211b2b22e20e920e2202b2e0,0x220e31120220220225b2202e70e6fd72f62650e820bbe1020202010e02e20e322002205002e00e3c00e02010220220302290e01010e410e6fd73062650e620c0,0xe10e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26:List (List Nat):=[[y8,y1,y2,y4,y0,y4E,y3],[y3X,y1,y2,y4,y0,y5,y3],[y7c,y1,y2,y4,y0,y5,y3],[y2f,y8,y1,y2,y4,y0,y5,y3],[y8,y1,y2,y0,y3e,y5,y3],[y1u,y8,y1,y2,y4,y0,y5],[y7d,y1,y2,y4,y0,y5,y3],[y8,y1,y48,y2,y4,y0,y5,y3],[y8,y1,y2,y5i,y0,y5,y3],[yw,y8,y1,y2,y4,y0,y5,y3],[y8,y1,y1S,y2,y4,y0,y5,y3],[y8,y1,y2,y4,y25,y0,y3],[y2v,yA,y1,y2,y0,y5,y3],[y2v,yz,y1,y2,y0,y5,y3],[yA,y16,y1,y2,y0,y5,y3],[yz,y16,y1,y2,y0,y5,y3],[y8,y4S,y1,y2,y0,y5,y3],[y8,y6D,y1,y2,y0,y5,y3],[yA,y8,y7e,y1,y2,y0,y5,y3],[y8,y7e,y1,y2,y0,y5,y3],[y8,y1,y2,y1G,y0,y5,y3],[yA,y1,y2,y0,y5h,y5,y3],[y1Y,yA,y1,y2,y0,y5,y3],[yl,yA,y8,y1,y2,y0,y5,y3],[yz,y1,y2,y7f,y0,y5,y3],[y8,y1,y2,ybT,y0,y5,y3],[y8,y1,y2,ybU,y0,y3],[y8,y1,y2,ybV,y0,y5,y3],[y8,y1,y2,ybW,y0,y3],[y5n,yz,y1,y2,y0,y5,y3],[y5n,y1,y2,y2u,y0,y5,y3],[y1Y,y1,y1M,y2,y0,y5,y3],[y8,y2Y,y1,y2,y0,y5,y3],[yz,y8,y3W,y1,y2,y0,y5,y3],[y8,y3W,y1,y2,y0,y5,y3],[yz,y8,y1,y2,ybX,y0,y5,y3],[yz,y8,y1,yQ,y2,y0,y5,y3],[y8,y1,yQ,y2,y0,y5,y3],[yz,y8,y1,y2,yq,y0,y5,y3],[yz,y8,y1,y2,yq,y0,y5],[y8,y1,ybY,y2,y0,y5,y3],[y8,y1t,y1,y2,y0,y5,y3],[y8,y1t,y2,y0,y5,y3],[y8,y1,y3E,y2,y0,y5,y3],[y8,y1,y2,y0,y4E,y3],[y3X,y8,y1,y2,y0,y5,y3],[ybZ,y8,y1,y2,y0,y5,y3],[y6k,y8,y1,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26:LN true stop_T 7 stop_d_7_26:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 944 37 [0xe12010e02e20330e42203fd73102e003e000fd0cf0e7fd7320e221120e9b3b322c7c7b3b30e3211c4e00e53e0200230020e3200202200b433ba202e50e8c462,0x630e620fd7330e733003e320e02e20e32203002e00e5211c4e00e520e02030220e1fd0c9fd0c90201002200390e01010e310e5c462630e620fd7340e11002022,0xb2e01002203090e15010e03e15010e55503fd7353e1050550fd0cf0e130e060e2600220c9e12202e0050e12e0002e30e122fd7362e00e050e0b7e100fd3c9fd,0x737fd16afd16a0066b3b3002200b7b7fd738020e0fd3c9fd73900fd73a0e0b2b20a0e22fd3120e1fd6410ee2aa20e7b7fd478b70fd6420ed266fd73b0ebfd643,0xe122fd16afd16a02c90e5220e12aa20e5b7b7220e1b7b72fd737b3e262602e2c720fd73c006062fd479fd644fd66a2e000360062fd73d202e1fd73e20e16b3e,0x10e122662e1fd73ffd7402662e3fa0f4b202e292b3e1026622005afd73d909b2b2fd741b2fd74200990e122b2b20e0a0ef206e70efc13e0006e20ef102e4620b,0x7eb3003200b32b30e16e13e12e106e33e120b7ef203e922b5b522f85e12e3fd37afd37b2e0b200292b3e10e222fd73e2e20fd3860b3e00220e2b30fd743b30fd,0x742660e0b3b30fd70b0e02e000b3b30e62e0002e002e00e2266fa40e820c0002fd47afd6450e322fd74420220220e422f7066fd7450e92200fd646022fa49202,0x550b3b322fd7460225fd736fd73950b22fd441b502b22b2b3b3b2b2f700fd7470f51f59fd313fd3522e06603003fd6dc33fd6f322fd6475f6cfd66b5fd6e6fd6,0xf4902090e05002e000fd744299fd7460e320055fd73a9e000902e1fd3535fd66c02fd748550ea2e20e422b3b30e5fd73f0b5b50022f1566fd7490e9f1a0b3020,0xa0e6fd649020202fd740020fd7432b5e20e2c0c0fd74ab3b3fd74b2aa05005fd74c00fd74d2aa25fd64a00fd66e5fd6e700b32005200a0e120202299f150b30f,0xd314b5e4b3330b3003fd6d433b3e2fd6e8b30e120202e203e0fd0cffd0cff2e0b3020a03e52aa23e1fd74e3ee0e2b3b30e326620e9b300b30e122fd64c0e82aa,0x23e00ed3e00030e8266fd74f0edfd3cd230e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27:List (List Nat):=[[y7c,y8,y1,y2,y0,y5,y3],[y2M,y8,y1,y2,y0,y5,y3],[y2f,y8,y1,y2,y0,y5,y3],[y1u,y8,y1,y2,y0,y5],[y7d,y8,y1,y2,y0,y5,y3],[y8,y3d,y1,y2,y0,y5,y3],[y8,y1,y48,y2,y0,y5,y3],[y1H,y8,y1,y2,y0,y5,y3],[yw,y8,y1,y2,y0,y5,y3],[y8,y1C,y1,y2,y0,y5,y3],[y8,y1,y1S,y2,y0,y5,y3],[y8,y1,y2,y25,y0,y3],[y1,y6N,y2,y4,y0,y5,y3],[y1,y2,y4,y0,yc0,y5,y3],[y6O,y1,y2,y4,y0,y5,y3],[y1,y2,y4,yc1,y0,y5,y3],[y1,y2,y4,y0,yc2,y5,y3],[y1,yc3,y2,y4,y0,y5,y3],[y1,y2,y4,y0,y6K,y5,y3],[y1u,y1,y2,y4,yb,y0,y5],[y57,y1,y2,y4,y0,y5,y3],[y7g,y3d,y1,y2,y4,y0,y5,y3],[y7g,y1,y2,y4,y0,y5,y3],[y1,yc4,y2,y4,y0,y5,y3],[y1,y2,y4,y6L,y0,y5,y3],[y2j,y1,y2,y4,yb,y0,y5,y3],[yw,y17,y1,y2,y4,y0,y5,y3],[y3b,y17,y1,y2,y4,y0,y5,y3],[y1,y6P,y2,y4,y0,y5,y3],[y1,yk,y4,y0,y7h,y5,y3],[y3b,y1,yk,y2,y4,y0,y5,y3],[y1,y2,y4,yb,y0,yc5,y3],[y2m,y1,y2,y4,yb,y0,y5,y3],[y1,y2,y18,yb,y0,y5,y3],[yw,y7i,y1,y4,y0,y5,y3],[yw,yz,y1,y2,y4,y0,y5,y3],[yw,y2m,y1,y2,y4,y0,y5,y3],[y2m,y1,y2,y4,y0,y5,y3],[yw,y1,y2,y4,y18,y0,y5,y3],[yw,y1,y2,y18,y0,y5,y3],[y1,y2,y4,y18,y0,y5,y3],[y1,y2,y18,y0,y5,y3],[yw,y1,y2,yc6,y0,y5,y3],[y1,y2,yc7,yb,y0,y5,y3],[y1,y2,yc8,y4,yb,y0,y3],[y1,y45,y2,y4,yb,y0,y5,y3],[y1,y45,y2,y4,y0,y1N,y5,y3],[y1,y45,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27:LN true stop_T 7 stop_d_7_27:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 977 31 [0x2e00e0266c40e520320fd733202e20e030e422b466fd7500eef5a220030e02002b400fd7512e06603e0b4b403e2b43baba223e0b4e40e123ef000e120202e208,0xe03f3b0f3f020b40e22b4b423e18e32e00e0266c40e520fd7340e02e10e0fd0c930e633f1666fd7520eab3e00e130202099f160b303320023e0b3003e2aa3e0b,0x3e20e022a66fd7530eb2200fd64d02a0e0a2b5a00fd7542e06603003ae1b2b2fd315ae0fd64eb4e20e5aaf1766fd7550e9c0e1b3e00e1fd64f0fd6e90e020209,0x9f170b30fd316b5e4b3330b3003200b3e2c8c80e150503e150500fd0cffd0cff200b303e1b5e10e13e1fd7563b5e13ef1004e0304e3022020021001c2004e2fd,0x12bfd750fd060fd16bb4b40e3c21b4130e940e23344004e42200110340e043400fd7574e1b4b444fd0c7fd751f01f132baba020ba230205bae52e3302002ba00,0x2ba54040203e2b4b4dde02023301013b4b40033b4e3404022022020021001c4e3b4b4c4fd0c2c4e20e1fd0d1e7b40e33e200fd7330e5b4e10033220e41200123,0x32b42b4382e4331e344022001e03003fd6eb334e3fd16c11fd6ec1fd16cfd752010034e10e0fd6eb11fd7580ea3e04e130e04040442201e73003900c41121e29,0xc4c40e29e90e139e00e2fd7340e93e02e011022fd651720fd296022fd759204e302202002300310014e1f35fd7532e01fd75a11ae1fd75b224747bee53365653,0xe51e03e11330110aafd3172aa22a2aa2fd653b42e2afd75cae12a252ae31fd75a2a1e4afd487aa620904afd75df12fd3184e422001103003400bc4e1b4e144f1,0x2fd754f122b2b291afd16dfd16dfd75d22ab2b22ae1b4e4fd319b4e0fd654b4e0fd75eb4fd75fb4e1b222b240202f12f1222b2e52e25e1b22a2e230022992002,0xf85e1fd760f852fd16d2fd31aaafd35425b4b45f67aafd16dfd71922b22aa25fd655b4b4fd6705fd68baab22e15e1fd761fd762fd7635afd7642b52a252ae05a,0xab4b400f12ab2ab2f240660a00b4e2f12f12aab2b2aab4b2b2ae0274721e42e1b22e1fd16efd16e51e12e074721e423e02e13e11e12e0001aa0212e04040f35f,0x3522022020023003100122b2e0fd72f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28:List (List Nat):=[[y1,yQ,y2,y4,yb,y0,y5,y3],[yc9,y1,y2,y4,yb,y0,y5,y3],[y1,yca,y2,y4,yb,y0,y5,y3],[y6R,y1j,y2,y4,y0,y5,y3],[y70,y2B,y1,y2,y0,y5,y3],[y51,y1,y15,y2,y4,y0,y5,y3],[y52,y1,y15,y2,y4,y0,y5,y3],[y52,y1,y2,y4,y0,y5,y3],[y1,y15,y2,y4,y3Y,y0,y5,y3],[y1,y2,y4,y3Y,y0,y5,y3],[y3Z,y1,y15,y2,y4,y0,y5,y3],[y1,yk,y15,y2,y4,y0,y5,y3],[y1,y2,y11,ycb,y0,y5,y3],[y3Z,y1,y2,y11,y0,y5,y3],[yz,y1,y2,y11,y0,y5,y3],[y32,y1,y2,y4,y0,y5,y3],[ycc,y1C,y1,y2,y4,y0,y5,y3],[y1,y53,y2,y4,y0,y5,y3],[y44,y1,y2,y4,y0,y3],[y6S,y1,y1q,y2,y4,y0,y5,y3],[ycd,y1,y2,y4,y0,y5,y3],[y1,y2,y4,yce,y0,y5,y3],[y1,y74,y1q,y2,y4,y0,y5,y3],[ycf,y1,y1q,y2,y4,y0,y5,y3],[ycg,y1,y2,y4,y0,y5,y3],[y1,y2,yS,ych,y0,y5,y3],[y71,y1,y2,yS,y0,y5,y3],[y1,y2,yS,y0,yci,y5,y3],[y7b,y1,y2,yS,y0,y5,y3],[ycj,y1,y2,y4,y0,y5,y3],[y6f,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y0,yck,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28:LN true stop_T 7 stop_d_7_28:=lSF (nl:=1461) (nx:=stop_x_6) (dH stop_P 523 29 [0x2211022fd656fd718b20e2410011aa33fd07c110e31e10e7101e20e2110e31e10e9100100110e04fd6570e13400fd6584e50e221120e24030e14e100440e1440,0xe020fd65910e320e15002e0002e10e12010e320fd65a1a12fd65b0e322005002e0002e2030e220fd38d0e82e40e720050220e32b3b3fd765b3b30e320fd71a0e,0x1205002e00e11e444022001e03003bce04e3fd4d3fd65d44fc5fd755030404044fc5fc52201e73003900b2112115fd6611e19fd7304fd16ffd16f41339bae533,0xb41e14fd16f491e1433fd16f1ed9fd72933fd735fd7561e10030044f2a4e40e021120e240e24e100440e420e15002e0002e20e32010e11a30ddddfd07cce0fd7,0x662c8fd7670031dd1d720040110022fd7682e002e10e02312002112dde0f00f000e322005002e0002e2030e220fd38e0e82e40e720050220e22fd769220e12fd,0x76a22f1150e12e00e32030ea2f11f11fd76b2e20e520fd7210e1205002e00e1224e20ec2244004a0e0a4fd76c220a2fd76d2a0e0ae2030031001fd31cae0fd10,0x62d7b4e20e42fd76e2215002e00ed]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13)))) ++ (((stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16)) ++ ((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20))) ++ (((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24)) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ stop_d_7_28)))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa (LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2)) (LNa (LNa stop_l_7_3 stop_l_7_4) (LNa stop_l_7_5 stop_l_7_6))) (LNa (LNa stop_l_7_7 (LNa stop_l_7_8 stop_l_7_9)) (LNa (LNa stop_l_7_10 stop_l_7_11) (LNa stop_l_7_12 stop_l_7_13)))) (LNa (LNa (LNa stop_l_7_14 (LNa stop_l_7_15 stop_l_7_16)) (LNa (LNa stop_l_7_17 stop_l_7_18) (LNa stop_l_7_19 stop_l_7_20))) (LNa (LNa (LNa stop_l_7_21 stop_l_7_22) (LNa stop_l_7_23 stop_l_7_24)) (LNa (LNa stop_l_7_25 stop_l_7_26) (LNa stop_l_7_27 stop_l_7_28)))))
def stop_x_7:=t16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7:1376=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y1x,y1,y2,y4,y0,y5,y3],[y19,y1,y2,y4,y0,y5,y3],[y8,yY,y1,y2,y0,y5,y3],[yY,y1,y2,y4,yX,y0,y5,y3],[y27,yY,y1,y2,y4,y0,y5,y3],[yY,y1,y2,y4,yb,y0,y5,y3],[yY,y1,y2,y4,y0,y5,y3,y1B],[yV,yY,y1,y2,y4,y0,y5,y3],[yl,yY,y1,y2,y4,y0,y5,y3],[yY,y1,y2,y4,y0,yN,y5,y3],[yO,yY,y1,y2,y4,y0,y5,y3],[y1,y2,y46,y4,y0,y5,y3],[y1,y2,y5a,y4,y0,y3],[y1,y2,y1v,y4,y0,y5,y3],[yK,y9,y2,y4,y0,y5,y3],[y8,yK,y1,y2,y0,y5,y3],[yK,y1,y2,y4,yX,y0,y5,y3],[yK,y1,y2,y4,yb,y0,y5,y3],[yV,yK,y1,y2,y4,y0,y5,y3],[yK,y1,y2,y4,y0,yN,y5,y3],[yO,yK,y1,y2,y4,y0,y5,y3],[y1x,y9,y1,y2,y4,y0,y5,y3],[yp,y9,y1,y2,y4,y0,y5,y3],[yp,y1,y2,y4,y0,y5,y3],[y6U,y9,y1,y2,y4,y0,y5,y3],[y1L,y9,y1,y2,y4,y0,y5,y3],[y17,y9,y1,y2,y4,y0,y5,y3],[y17,y1,y2,y4,y0,y5,y3],[y9,y1,y2,y4,y0,y5,y3,y14],[y4I,y9,y1,y2,y4,y0,y5,y3],[yd,y9,y1,y2,y4,y0,y5,y3],[yd,y1,y2,y4,y0,y5,y3],[y9,yh,y2,y4,y0,y5,y3],[y9,y1,ym,y2,y4,y0,y5,y3],[y9,y1,ym,y2,y4,y5,y3],[yo,y9,y1,y2,y4,y5,y3],[y9,y1,y6,y2,y4,y0,y5,y3],[y9,y1,y6,y2,y4,y0,y3],[yr,y9,y1,y2,y4,y0,y3],[y9,y1,y7,y2,y4,y0,y5,y3],[y1b,y9,y1,y2,y4,y0,y5,y3],[y8,y9,y1,y2,y0,y5,y3],[y9,y1,y2,y4,yX,y0,y5,y3],[y9,y1,y2,y4,yb,y0,y5,y3],[y9,y1,y2,y4,yb,y5,y3],[yV,y9,y1,y2,y4,y0,y5,y3],[yl,y9,y1,y2,y4,y5,y3],[y9,y1,y2,y4,y0,yN,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2669 102 [0x7117f2c7c5e57e0fd031b1fd032e1f50b1fd031f10fd1bd8fd0318fd1bef6f7ef61c5eaf39c31fd0321c31c31f2dfd032f14fd0327f2677f04f04c9e5fd031f1,0xb0b6fd031b6b0f3ab0b1fd035e1f70b17ef71c9eaf51f15b0fd035b0f1ab0f04b0fd036e1b7f2eb7e2f0fb8e1b7e1f3bfd038f16fd0380e2b8e066b8e0b7f39,0xb7e0b5b7e0fd03bb7e08b7e0f51b7e08b7ef11f1700f20f2f00f520e111bfbffd022cfe0b0b1b17f2a7b0f2af53f2ae0c3b6b6c3b188b1f1588fd03decb8cfe1,0xf17bfbf11f2af04f04f30bfe01bff2ae277b6771b0f31b0e27711dee0bfbf1bf1f04f04f3211bfbfb0dee01e1b188b1b088fd03ee4def201e0bf11f04f04f0fb,0xbe0b0c3f107bee0afaa7c37c3b6b6c3fd04188fd041f1a88beeeb8bbe1f2ff04f04f2abfbff2a1e0f04f041e0f04f04f0f0e01e1b0880e2b0b0f3cb0b071e071,0x71e0f04e0f72f04e171e60e2b81100fd1d71f04e0110e777877f04b0f54b077f04f0477fd042b8f040f730e0b8f04bef04bfbf0e011f04f040e1c3b6b6c30e71,0xf04fd042fd0420e310b61e077b6771b0f74b0e27711c0e01e1bfe01f2afab1be110e0c0e01e1b088fd043b088bce8c0f521e00d1d1bfbf0e1f2df03f03fd047f,0xd047b1b17880e07b1e088b10e3d1bfe2f2a707f2abfb80e2f2a1010e9778770b0f3db077bf077fd048b800f550e0b8011fac0e1cacabfbf0e1f14dfdffd048fd,0x48b1b180e7ca0e0f2a0e2f2a0e27ef826e81b11e081e0f561e081e36e6fad1e5faefd04bf57fd04b7e5b1b17efc06e1b1e56e6f75f581317eef767ef816e5f7,0x7f561e1f78fb0f79b10e1f7ab17e06edf3ef59101f5a110110e17e0b6b67e9b87e0b67ecf767e3f3f7b8e4b0bfe1fb1b0fd1f0b0fd1f17ef20b8ecfb21e2f7b1,0xe1f33bff40bf6e006f7c66b8e16e1f5b0b30e3b8e06b8e16e0b56e0fad6e1886e1fd03bf756e086e0f3e6e2b8e0fb2b8e5fd04eb8e26ebf5c00b3f5db30b30e1,0x1bfe01cfe07b1b11f13fb371e0b1b11e38e01b1b1188f591101bfe2f13f7df1311bfbf1e3b8cfe1f5c0011f1300f7e1101bff131bee1bbe071e0afb471e0c3f5,0x6c3b6b61e08e01fd041f58188f5a1101b07b07be1f7b11befd0501e3b8bbe1f5d00f1300f131e101e101fd1fe8181e00e2771b800fb50e0b8010e310e41e38e0,0x1031880110011001e00e211d10e4d1f03f03fae7b1b10e3f13e10e1f13e00e1d1d100f330e1700f0c700f13707f130e4f131010e9cafb680e0770e07700fd201,0x77cab800fb70e0b8011fd2030e1ca0e4cadfdff570e2f13e00e1caca00f400e2f1ff130e2f130e27e01e0b07b8c5e07e0b000c6b000fd204117e1b07f2cb0c5,0xe2b0fd032fd032fd205b0fd206b0fd20777b07e017b07e2b0c5c522b07e5cbcbb6b0b0b8bde37e2c600c6fb900cbe2f2ccbe07bde3cbf21f21fd209cbfbacbfb,0xbcbe1f3fcb7e017cb77bd7c3f7f7e0fd20dfd20e77fbc7bde0fbdfbe447e4fd2127b67f2c7bde77e3fd213b1cb8f21f21cbb1fd214f80cb8fd2168cbfd217cb7,0xef90bdbd7fbf7e3fd219fc07e3fc17e1bdeafd21cf811f211fc21fc31f82f21fc4f21e1b0b0f83b077cbcbcfe00e0b0bfb000fd223b0e0cbe1cfe2bfe1b0b1b1,0xb000fd224bfb0b0bfe0b0e0bfcbe1b0cfcf22b0bfc6c600b677b6c677fd225b8dee1b6b67b0b0c600fd226fd057fd057fd205fd03efd03efd2090dee2b0b1b10,0xbfe0fd22700fd228bffb1dee1fd0570bfbffd229bffd22af84c6bfdee2fd22cc3c3fd22dfd22ec6bf0e0b0b0fd22fb077cbcbbbe00e0b000c6b0c0b0e0cbe1bb,0xe2b000fd227b00fd2300b0fc7fd232cbe0bbe0b0e0bbcbe1b0bbbb22b0b0fc8bbb0f10cb7b07cbfd234cbb8bbe30e0b0b10e1f86b1fc7fd232c0b00b00e2b0e2,0xe5cbbbbbc3b0b0cbf43f87cb0f88cbf5ecb0cb0b0b0bbe7fc9c300b0bb00b00e1fd058fd058fd206fb8fb8fba0e7b00fd2300e1c00c00fd1f00e1fd0580e0fd,0x23b0e1b670e07fd23cfd23dfd23e0fd23f0fd2400070e3f8900b80e1fcac30fd2430070700b60b60e6b0bb00fd244007e00cbfd245cbcb0fd2460e0b80b0bb0e,0xbfbf00fd24700b0e0cbe10eab00fd2480b0b00e0b0e00cbe10e6f36e07c0e1fb977fd249b8c0e30c0e1c6fd24a0bfbffd24bc6fd24cb0b0f36f36fd207bcbcf,0xbb0c0e2fd22400fd228b0fc7fd2320b00fd248c0fd1f1c0e1f360b0fd24dfd24eb0c0fd24ffd250fd251fd252fd253fd254c0e2fd255f8bc3f8cfd258c3c0fd2,0x59fd25ac0e5fd25bf80bce1fd25cfd25d00c0e500c0e1fd25eb10fd25f0800fd260fd261b1b1fc7fd232bbc0ef80fd262bcf36bcfd263fcbbc0fccbcfcdfd267,0xbc0fd268bc0c0ebfd269fd26afd26b00f36f8dfd26df360fd26ec00fce00fd2700b0b0b68800b0b6b077cbcbb8e3b000fd229b00fd23b0e0fd24dfd24eb07e10,0xb8e2b0b00b6b0b60e477b8e14fcf44fd2724f8efd27440fd2757fd276fd27770fd2787b8ecfd279f8f00b0f90fd27cb00b0fd27d0e1b6b67eec37fbf6c5e2c3,0xcdcdcec3c8c8fd2627e2117e0c5e2b6b6747b6b6b81c5c577c3001c3001e2b67e0c5e222b6c3b6c3b6c3b6e17edf7fcbc5e0cbfd05dfd05dfd22acbfd23ccbfd,0x24fcb7e117e6c5e7fcfc5e17b6b6c5e3c31c31c3fd27e1c31fd27f7ebc5e6f91fd281fd05dfd282fd05d7e8b6e07b6e0bdfd283bde1b6e6fd284b6e07e3b0bde,0xb0fd05efd05ef84b0fd23db0fd250b07e3bde7fd272bde57e7bde6fd285fd286fd05efd287fd05e11b0b1b1fd288c6fd289b0c6f92c6e07e2fd20d7fd2190b9,0xe2cbb1b1bfe3c6e0f4388fd2637e2c6fd28bc677b9e117e2f8e70e0b9e0c3b6b6c377c600fd28c7e20bf7fd28d7b9e4fd28ec61bf1fd28ff60c6bfc6bf711cbb,0x1fd291fd292cbf93c6c67e6fd20e7fc0cb6b9e6cbf87fd23e8cb8fd251fcb7e1fd2947e5b9e617e0fd2747e2bfbfc6b9e0c611fd295c6fd296c6fd2977e8fd29,0x87e1b9e8fd299fd29afd29b1f341f9400bfeb70e211bfe3117e500f4fe6cbf880e1fd252fcc7e4f4fe617e0fd2757ef0001f4fe6fd29efd29ff95001fd2a111b,0xfd2a2f10fd2a3fd2a4fd2a5b0f44f45fb9f46f807e2fbc7fc10c9e2fd05f88fd05ff5efd23f8e0fd253fcdfd2677e2fd2a9f617e0c9e1177fd276fd277770e0,0xc9e0fd2abc3fd27eb6fd2acb6b6c3c600c67e2fd28dfd2987e107c9e3f96f6211f97f9880e0fd2b1fd2b20e1b0fd2b3b07e100fd2b407b800fd2b50e0b800b6e,0xc3fd2b60e3117e10ecfd2540fd268070e11770fd278007e100770e1fd01efd01e0e010fd2b72fd2b8202fd2b920e0b8e0fd2ba20b702fd2bb22fd2bc220e1b,0x8e0b5b52f39b7e1fbdfd21cb7e02fd03b0e1fd22cfd03b2fc90f890800fd255f8bfd269fd26ab8e1fb2b8e2b5b8e4fd279b8e12f91b7b5fd285b7fd28efd299b,0x70fd29eb7f96b70b7200b52fd2bd00b5fd2be0e1b6b6c311f810cfe60e5b1bfe1c3b1b1c388fd26b11cfe4c3f83c30b6b60f8fbfc37fd2bf7c3b6c6bfb8cfe32,0xe1b6c300fd2c0b6b60b6c3b6bfc6b6b6c311fc20bbe60e5c388fd041bbc38e0c3f8dfd26d11bbe4c3fd22fc30b6e20f90bbc37fd2c17c3b6b6c3fd29afd29fc3,0xbbe52e100c6b6b6c300b6e00b6e3c3bebefbe0bbe50e1c300fd22dbb0fd2430e0f8cfd258bbe1f7bbbe9fd2c2bbe4fd27cbbe5c3fd27ebefd2c3fd2c4befd28f,0xfd29bbe0f95bef62be0be0bbebfd2bdc300fd2c5b6e00e5778770b0bb0e07700fd244077fd2c6b800fd2c70e0b80b6bb0e3b6b6c311fc30ecc30fd26e010e1b6,0xe0c3b6f340e4b6e10b6e070b6e5fd2c8b6b6c0e1b6e5bbb6e0b01144c0e0b000fd22eb00e1c0e2100c0e7fd27dc0e5f60f9400fd2a11f97f9810fd2b710e2c0,0xe1fd2be0e1f03f03f2dd1d1f820e3b00b10e3c6e10e1c6e00e2fd2590fce0f330e1f030e4fd281fd286c6707c60e6c300b60e7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yO,y9,y1,y2,y4,y0,y5,y3],[y1,y33,y2,y4,y0,y5,y3],[y1,y2,y4,y0,y1I,y5,y3],[yu,y1,ym,y2,y4,y5,y3],[yu,y1,y6,y2,y4,y0,y5,y3],[yu,y1,y6,y2,y4,y0,y3],[yr,yu,y1,y2,y4,y0,y3],[yu,y1,y7,y2,y4,y0,y5,y3],[y1b,yu,y1,y2,y4,y0,y5,y3],[yu,y8,y1,y2,y0,y5,y3],[yu,y1,y2,y4,yb,y5,y3],[yu,y1,y2,y4,y0,yN,y5,y3],[yO,yu,y1,y2,y4,y0,y5,y3],[y1p,y1,ym,y2,y4,y0,y5,y3],[yo,y1p,y1,y2,y4,y0,y5,y3],[y1p,y1,y7,y2,y4,y0,y5,y3],[y8,y1p,y1,y2,y0,y5,y3],[y1p,y1,y2,y4,yb,y0,y5,y3],[yl,y1p,y1,y2,y4,y0,y5,y3],[y19,yh,y1,y2,y4,y0,y5,y3],[ycl,y1,y2,y4,y0,y5,y3],[y17,yh,y1,y2,y4,y0,y5,y3],[ycm,yh,y1,y2,y4,y0,y5,y3],[y6W,y1,y2,y4,y0,y5,y3],[yh,y1,ym,y2,y4,y0,y5,y3],[yo,yh,y1,y2,y4,y0,y5,y3],[yh,y1,y6,y2,y4,y0,y5,y3],[yh,y1,y6,y2,y4,y0,y3],[yr,yh,y1,y2,y4,y0,y3],[yh,y1,y7,y2,y4,y0,y5,y3],[yh,y1,y7,y2,y4,y0,y5],[y1b,yh,y1,y2,y4,y0,y5],[y8,yh,y1,y2,y0,y5,y3],[yh,y1,y2,y4,yX,y0,y5,y3],[y27,yh,y1,y2,y4,y0,y5,y3],[yh,y1,y2,y4,yb,y0,y5,y3],[yl,yh,y1,y2,y4,y0,y5,y3],[y1,y5d,y2,y4,y0,y5,y3],[y1,y2,y26,y0,y5,y3],[y1,y2,y4,y6X,y0,y5,y3],[y1J,y1,ym,y2,y4,y0,y5,y3],[y1J,yo,y1,y2,y4,y0,y5,y3],[y1J,y1,y6,y2,y4,y0,y3],[y1J,y1,y7,y2,y4,y0,y5],[yi,y1,y2,y1o,y0,y5,y3],[y8,y1,y2,y1o,y0,y5,y3],[y1,y2,y4,y47,y0,y5,y3],[y1,y2,y4,y5e,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2054 24 [0xe1fd2c9fd2ca0e1b0fd2cbb0007700fd2cc077fd2cdb800fd2ce0e0b800b6e00c3fd2cf0e1dfdff14cacafc40e3c6e10e6fd25a0fd2700f400e1df0e2fd282f,0xd287c60e4c60e47efd0b6b6101e0c5e6771b11e001e0fd2d01e001ef80c5e6fd2d1b6e5fd2d2fd060fd2d3fd060bbe6b6e2bbef40b6e1c2fd2d011afd2d411fd,0x2d5fd2d610fd2d71fd2d81010b6e000bbecf9abbe10e1b6e7c2b10e1ab1b6e00e17b67e7b6e97ef50b6b61e1c5c51e2f481ef00c5e6f63fd2dcfd062fd2ddfd0,0x6217b61e0dafd2deb61e0b1b17e10b9e21e1081e1b1b1100fd2d57e2dafd2dfda117e30e0b9e01e3da00fd2e07e20bf7fd2e171b9e3fd2e21e1fd2e31dabfdab,0xf7171e0fd2e41e0b17e51e0b9e51e081e0fd2d67e1fd2e57e71e17e4bfbfb9e11e1dafd2e6dafd2e77e8f9b7e11e2b9e3f641f651e4bfe870e21e00e1717e600,0x1f4fe51e00e01fd2d71e17e21e17ef2001e1f4fe3fd2eb1fd2ec1e27b61e0fd2edfd2ee1e1fd2effd2d01e2c9e2100fd05f1e001e0fd2d87e1117e10e0c9e0fd,0x2f01f481e2da00da7e2fd2e1f9b7e1071c9e2f9cfd2f21e401fd2f30e1b6b67e1070e0f9d0e0b800b6e001fd2f50e317e20e71e00e2117e500770e1fd01efd01,0xe0e01e0b5e00e0b5fd2f6b5b5b8b5e06b7b7b5fd2d1b5e30e0b5fd03bb5e00e0b5f9a0e1fd2f70b70b5fd2f8b5e10e2b8e4b5e10b8e6b5f63b5e1fd2e2f6400f,0xd2ebb7f9cb70b7b5e2fd2f9b5e10e1b6b6bb1e2b6e20100b6e00e0b6bbef80c2f481afd2fa1fd2e3f6510fd2ec1fd2f21010bbebfd2f9c200aa110e1f030f03d,0x1d1fd2d20e31010e3dae40e1f03f030e3fd2dcf03da707da0e6da0010ebdffd2fb0e1110e277fd2fc0e0fd2fd0e0b8001e00dffd2fe0e1df0dfcacafd2d30e8d,0xae00e1dfdf0e1fd2dddfda0e4da0e4cdcdb1c3b1011b1110c307e16c5e0c311c3774c8c8fd064e8b0b00c5e077b100b1fd2ff004e4c5fd300cdce1b1b1b0b001,0xb0b0b17e2b0b0fd301b070b0bdfd302bde177b100b1b000fd303b0e07e06bde0b0e27b0d0d0fd066e4b0b07e1bdfd304d6d70e0fd05fe00e0fd05fe0007e10,0xe1fd05f010ef50fd2ffb0b0fd3050e2fd05fe07e00fd05f7e10700c9c90040ef11fd03bfd03b0060e0fd03bfd03b00b50efe0fd300b7fd304b70fd03be00ef40,0xfd041010e3c3b10e1fd041e000c3010eefd2ff7fd3067fd0410ebfd041e0b0e000b0001010e3b0b0b10e1b077440e7b00b1b00e0b0010e2b0e20e84e100b0e00,0xe07e0b0b0fd307b070e1b0e20e07e00e270e4b0e20e2b0e07007e10e970e810e0fd3080efa17e80efd0b0b01b0b0fd309b077cbcb0e6b00c000b00b00e5b0e00,0xe4b0e00e0cbe100b0b0bbb0b0fd30ab077cbcb0e7b00fd30bb00bb00b0010e2b0e00e7b0e00e0cbe10ea70e0fd30c0e7bb0ef81c3b0b0c30fd30d0ef414e1f10,0x440b0110c307e16c5e0c311c34cdcdce7e44fcf4e074e10c5e077f38004f66404e6c5fd30f1b01b0b00100b0b0fd310b0e077b0b0fd311b070b0bdfd312bde17,0x7b000f38b000fd313b0e07e06bde0b0e2d6d6d77e0b0fd272b0e07b0e17e3bdfd3140e0b1b10e1f38fd315f38e07e10e1f43010e0b1008e100b17e4f38fd316f,0x38f8e7e40e5f38b0b0fd317770e6770fd3180e5f380040e288cbb10fd319cbfd31a0b17e5060b9e2cbf8701cb10fd30d07e3fd31b7e7fd2747e587e00e0b9e0f,0x3844fd31cf380037e7f9efd31e7e20b9e5fd31ffd32000440ea70ed7e40e6f880e010ebfd2750ec7e70ee7ed0e4f5e010e9fd321fd3070fd2760e2870e3f66b0,0xb0fd3220e17e00f9e0e4700c9e10fd323fd3240040e2887ed0060e06cb01cb10e27e2fd3257e8fd2777e60e0c9e0fd32644fd327fd32800f9f07e6fd318fd31e,0x7e20c9e4fd32a0047e7070ef30770e710ebfd2780e97e70efb1f510e060e0fc90e0b50ef00fd2790ecfd30fb7fd314b70fd31f0e2fd3230ef20f15010e3b1b10,0xe1f38fd32bf38e0c3010e18800b10e3f8f0e2f387fd32c7f380fd32a0e6b0b00e4b0001010e3b0b0fd32db0e077b0b0fd32eb077440e2b00e3b00fd32f00b001,0xe2b0e20e2b0e00e04e100b0e00e0f1a010e3bbe2011700bb0e010ebafd30900f90fd27c0e3f667fd3307fd3200fd3240eab0e000b0001010e3b0b0bb0e2b0b0,0xfd30ab077440e7b00fd331b00e0b0010e2b0e0010e7b0fd27db0e00e04e100b0e007efd00e1cbc9e24fd3324141cbfd3338ed07e4fd3347e08fd3358e80c9e98,0xeab8ef200b7fd336b7fd337b7fd338b78fd3398e50fd33a0fd33b0e2b8e28e9b00b00e2b0bbef008e20bbe0c3fd332b07b0fd33cc37c3b0b0c38fd33d8e500b0,0xbbef008ef014e1044101144fd3324e3c5fd337c5e1c311c34cdcdce7e54e07b0b00c5e077fd069004c8e177b07e2c5c8c811b0b0fd33eb0b00b0b01b0e17e0b0,0x7fd3346b0bdfd338bde1b0e2d6d6d77e4b0b0fd33fb070b0bdfd340bde177b000fd069b000d077b0e07b0b07e3bdd00870883e67e287fd33508e0b9fd339b9e3,0x881088fd33d8e07e1337ea8e17e00e0b9e03e507e68fd3418e20b9e58e47e708e36608108e37ef500e0c9e0fd34244fd3438e107e68fd3418e2044c9e28e1b8,0xe11e3fd3441e4b61b6b8e02fd06afd06a55fd345929fd346b8ef901efc0fd347fd3481eafd34915fd06a5fd06a0e16e3066f276e30682fd3452e0fd34b20e1b8,0xefb06ecfd34c6e0b56e13fd34d0e06086e1fd34efd34f6e1066200b3200b30e17ef82101e26edfd34c6e01b11e001e0fd3501e001e7fd351fd06dfd352fd06d7,0xef416eafd34db1e5fd353131]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y1,y2,y4,yF,y0,y5,y3],[y1,y2,y4,yF,y0,y5],[y6Q,y1,y2,y4,y0,y5],[y1,y2,y4,y1o,yX,y0,y5,y3],[y1,y2,y4,y1o,yb,y0,y5,y3],[yV,y1,y2,y4,y1o,y0,y5,y3],[y1,y2,y4,y1o,y0,yN,y5,y3],[yO,y1,y2,y4,y1o,y0,y5,y3],[y2p,y1,y2,y4,y0,y5,y3],[yA,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y0,yI,y5,y3],[yD,y8,y1,y2,y0,y5,y3],[yD,y1,y2,y4,yX,y0,y5,y3],[y27,yD,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y4,yb,y0,y5,y3],[yD,y1,y2,y4,y0,y5,y3,y1B],[yV,yD,y1,y2,y4,y0,y5,y3],[yl,yD,y1,y2,y4,y0,y5,y3],[yD,y1,y2,y4,y0,yN,y5,y3],[yO,yD,y1,y2,y4,y0,y5,y3],[y1x,y1,ym,y2,y4,y0,y5,y3],[y34,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y72,y0,y5,y3],[y2p,y1,ym,y2,y4,y0,y5,y3],[y1,y73,ym,y2,y4,y0,y5,y3],[y1,yk,ym,y2,y4,y0,y5,y3],[y1,yk,y2,y4,y0,y5,y3],[ycn,y1,ym,y2,y4,y0,y5,y3],[y2t,y1,y2,y4,y0,y5,y3],[y1,ym,y6,y2,y4,y0,y5,y3],[y1,ym,y6,y2,y4,y0,y3],[yr,y1,ym,y2,y4,y0,y3],[y1,ym,y7,y2,y4,y0,y5,y3],[y1b,y1,ym,y2,y4,y0,y5,y3],[yi,y1,ym,y2,y4,y0,y5,y3],[y1D,y1,ym,y2,y4,y0,y5,y3],[y1,ym,y2,yc,y0,y5,y3],[y1,ym,y2,y4,y0,y5,y3,y2Q],[y8,y1,ym,y2,y4,y0,y5,y3],[y8,y1,ym,y2,y0,y5,y3],[y1,ym,y2,y4,yX,y0,y5,y3],[y1,ym,y2,y4,yb,y0,y5,y3],[yV,y1,ym,y2,y4,y0,y5,y3],[y1,ym,y2,y4,y0,yN,y5,y3],[yO,y1,ym,y2,y4,y0,y5,y3],[y8,y1,y2,y0,y2d,y5,y3],[y1,y2,y4,y0,y75,y3],[y1,y2,y4,y0,y76,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2292 98 [0x7efe2006e5fd3546e2fd3476ebfd34efd34ffd355fd3501e1fd356fd357fd358b10e1fd359b17e0fd35a001fd35bfd35c110fd35d110fd35e0f6a0fd35f0f6a7,0xef616e2f296e2fd3486e1fd36111fd362fd363f6af6afd364fd365f6af6a10e27e0008e97efc00116e28e1cfe71e7cf10cfe11cf2e0b171e02fd3662271e2b1b,0x1010811fd35afd365110810011200fd3671101fd012fd06fbbe91e7bb10bbe22fd34522bb2e0fd35022712fd3682271e23fd353010811fd35bfd35c110810020,0xfd06f1e1010e27710e0fd3690e0b80e1770e11fd36a010e91e301e001fd349001e2030e210fd35d0e4110e7d1e70d105e200fd351d1f03d1d10b10e3707d10b,0x10e2d10fd35e0e220010ea77ca0e0fd36b0e0b80e1770e1cafd36c01120e9cae30ca05e000fd352cadfcaca0b10e2ca0fd35f0e250e2c5e56fd36d66116e0c3b,0x150c305b1c3f6790c309fd36f6e5c5ef0016ef101e06e7fd370c31c31c31c315fd0705fd070c9e50e06fd37162f6721212fd3722b10e15b16e8c9ed6ef20fd37,0x36ecf272005200fd3740e1b8e41e36e01e27176e2fd3736e5b8e51fd3751e2b8e51eff0fd3761e3fd3771e15fd0715fd0716f276e206e1b8e76fd3706e0b56e0,0x30e16e0f276e106e10b8e26e40221210e3b8ef006eb2005200fd3780e1200cfe01122b162622f24226c311c3b100b1200f1ef1e220cfe011027f1ee32fd37a22,0xb82e0cf2e11200fd37b1001fd0145e011661e12fd37c100de1e2220e012100fd37db000b0001e3b100b1500fd073fd073401e4de5e010bbe31122f6722622fd3,0x7e2262e2003200b2b2bbe511027b2e32fd37f22b8bb11bb2e10051e00010e31e30e520fd3800e36060e1fd3810e1701ec0e2b80e1fd38210e0110e7660e12fd3,0x8320e177c7c700fd3840e0b80bb0e9112e20e7110c7e01fd37610e2101e1661e12fd385100c01e4c01e00e0110fd014fd01415fd3861bbb000b0001e33003fd3,0x7433fd076fd076c0e11e6c0fd3781e00e45e0f03f03fa6fa60b10e36060ec50050075050e420010e9660e12fd3870e277f37f3700fd3880e0b801120e75e0dfd,0xff37f370b10eb5005050e250e2117e027fbf6c5e07e02cdcdce2c8c8f497e1117e211c5e17721212121e4c52717e61e0c5e27e51e001e0b11e001e0fd38a1e37,0xe21e27e1fd0797ef501e1c5e6fd38b1e5fd38cfd079fd38dfd0791e16e11c5ef701ef7061e46e6fd38e6e51b11e001e0fd38f1e001e75fd07a5fd07ac5e421fd,0x390116e02cdcdce2c8c89c5e51161e521212121e862272742fd391221122122021fd39262e2fd393212c8c8fd394112e41122112121e4fd3952e0cdce2747211,0x22122021fd39662e2f4a2cdcdce1e12e4121e1221e5fd3982e1f10bebec2fd399c20bee1fd07b22be2fd27e11f482fd2ffbefd07cbef66bec8befa0f4bfa1202,0xfd39d2f67202fa2fd39f2b1fd07ce1fd3a0b11e0fd07b121e2f68fd3a21fd07cfd3a31f4c1c812e1fd07b2fd07b2fd07bfd3a52c82fd3a62121211211f09e277,0x422f0221fd3a8622fd3a92e0622fd3aa2cdcdce11201021e0012e200122001e6c8e01e101e0fd3ab1e8fd3ac1e001e9081e1b1b111f021e14bc4bc1fd27f1e14,0xbc4bc4bc4bc1ef60fd07efd07ffd07ffd3adfd07efd3aec8c8fd3affd3b01e7f09e17e6cefd3b1ce7e31b1b11e1001e2016e11b1b11e1081e0f68101cdcd6e11,0xe2ce1fd39311cec8c8fd3b2771e2cdcd7fd3b376e2fd3b41e1cecdcecd7e9f197ef101b11e081e36e71fd3a21e081e0cdcd6e11e2fd3b6cefd3b7cefd3b87e51,0xe1fd3b91e56e2fd3ba1e17e1101e2b17cd76e11e2cde27ef901e001e06e31fd3a31e001ef306e2fd3bb1e17e91f4cf021e1001e2016e13001f4c1e001e0c8c86,0xe11e2fd3bc1f4acecdcdce7e11e0fd3b3fd3b91e1c876e1fd3bd117e10101e3c81f02c876c86fd3be6e11e2c81fd3aac8cdcdce7e711016e13001c8e21e6c8c8,0x776e1c8c81277c5e41e00101e221fd39011662cdcdce2c8c8920106221e001e06e320012001e661e06212277c5b12b1011b1110206e12e462c8c8fd3bf20c5e1,0x26e4b100b1200fd3ad66226e022662cdcec5efc06d5d56e8fd3953fd081e1fd0823fd398fd3a5c8e1fd082fd3ae6e5d56efa0f4dfd3c1fd081fd081d5fd3c2d5,0xc8d5f09e120c5e526e42005200c822fd3c322022012166226e62e0f4d2e1ce22cd66277c522f672202210206e12e4cdcdce6620c5e526e122fd38e22fd370220,0x662005200fd3af6e3226e02e062622662262c5c5fd3c42fd3c5202fd3c620266fd3c72e2f09f09fd3c86e02f39c5c5b3fd38b20b7e12f91c5b5f632fd300c5f0,0x9c5fd30fc5c8c5b5e06e023f09e1b332fd3a6c8e1b3fd3b0b36b5e066fd3b4fd3ba6f09fd3bb6fd3bd6c862b52b52b52b5f09e12010274721e0012e1b171e000,0x71e1220101e02001e32fd39221e362e0fd3c12e112c8c8fd3c91122cdce2010274721e0012e1f0222710071e12001220101e52fd39621e362e0fd3c22e1cdcdc,0xe1e12e07740101e322f02227e021fd3a8622fd3ca2e062e0cdcdce11201021e0012e2001220e01e72c8e111f2d0fd38c0fd281fd2dc4747f03f030550d1d12b1,0xb11002001b1e000b1f09e1d1f03f03d1ce7f097cecd6262f09f092121c8c8cde1c8cd4774020c811011c82fa4c877fd3cc6c82fd3cd2c8662112c8cde0f140fd,0x38d0fd282fd2ddcecddfdf0550cacacee1cde1c8e1cadfdfcacecdcdcec8c8cecdc8c8cdcdb7e5b5e2fd3ceb5e20fd3cffd083fd083fd3d06e4b7ef40b5e36ea,0xb5e93fd3d16e1086e0fd3d26e0066f25e17ef416eafd3d1b6e5b1e17ef826ef60fd3d2b6ef00b4b1fd086e1ab17e0f25e1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[y1,y2,y4,y0,y2d,yN,y5,y3],[yO,y1,y2,y4,y0,y2d,y5,y3],[yg,y1,y2,y4,y0,y5,y3],[yg,y2,y4,y0,y5,y3],[y1,ym,y2,y4,y0,y5,y3],[y1,y2,y4,yv,y0,y5,y3],[y1,y2,yv,y0,y5,y3],[y1,y2,y4,y0,yB,y5,y3],[yo,y1,y6,y2,y4,y0,y5,y3],[yo,y1,y6,y2,y4,y0,y3],[yr,yo,y1,y2,y4,y0,y3],[yo,y1,y7,y2,y4,y0,y5,y3],[y1b,yo,y1,y2,y4,y0,y5,y3],[yo,y1D,y1,y2,y4,y0,y5,y3],[yo,y1,y2,yc,y0,y5,y3],[yo,y1,y2,y4,y0,y5,y3,y2Q],[yo,y8,y1,y2,y4,y0,y5,y3],[yo,y8,y1,y2,y0,y5,y3],[yo,y1,y2,y4,y0,yN,y5,y3],[yO,yo,y1,y2,y4,y0,y5,y3],[y1,y2,y2y,y0,y5,y3],[y1,y2,y5g,y4,y0,y3],[y1,y2,y4,y0,y5,yco],[y1,y2,yG,y4,y0,y5,y3],[y1,y2,yG,y4,y0,y5],[y8,y1y,y1,y2,y0,y5,y3],[y1y,y1,y2,y4,yX,y0,y5,y3],[y1y,y1,y2,y4,yb,y0,y5,y3],[yV,y1y,y1,y2,y4,y0,y5,y3],[y1y,y1,y2,y4,y0,yN,y5,y3],[yO,y1y,y1,y2,y4,y0,y5,y3],[ya,y1,y2,y4,y0,y5,y3],[ya,y2,y4,y0,y5,y3],[y1,y2,y4,y12,y0,y5,y3],[yj,y1,y2,y4,y0,y5,y3],[yn,y1,y2,y4,y0,y5,y3],[y1,y6,y7,y2,y4,y0,y5,y3],[y1,y6,y7,y4,y0,y5,y3],[y1O,y1,y6,y4,y0,y5,y3],[y1,y6,y2,y4,y0,yI,y5,y3],[yi,y1,y6,y2,y4,y0,y5,y3],[y1,y6,y2,yc,y0,y5,y3],[y8,y1,y6,y2,y4,y0,y5,y3],[y8,y1,y6,y2,y0,y5,y3],[y1,y6,y2,y4,yb,y0,y5,y3],[yl,y1,y6,y2,y4,y0,y5,y3],[y6,y2,y1z,y4,y0,y3],[ya,y1,y6,y2,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2798 50 [0xfd047e6f03e0d1e505056fa6e1f25f03e4b1b1700d1007b1b1d1b1b10d100b1f25ea77b0cae16f25f37fd3d3f37e1f25f251e0f25dffd3d40ca0cae3f25cafd3,0xd5f25e1fd048e4dfe0cae10505f25fd087f25f25dfe2b1b10ca00b1f25e57117e5b00bde77e1b0b1f01e1fd3d6b1b0fd310fd3d70b00fd3d8fd3d97e6bde5b6e,0x47fd3017e0f017e0fd3117e0fd33f7ef20b6e1bde6fd3dab6e5fd3dbf01fd3dcf01fd3dd77fd212bdfd3defd3dfbdb6e1fd3e0f01f01fd3e1fd3e2fd3e3fd3e4,0xfd3e5bd7d3d31e1fd3e6fd3e71f01fd3e87fd3e97fd3ea7b6e1bdf01f01fd3ebbdfd3ecfd3edbdfd3eefd3efb6e5fd3f0f01fd3f1f017efd01e001e06e31b11e,0x1e0f021e001ef906e6f4d1e5cde16e4bdefc016efa016e01e06b66e0f1ce06fd3f26e0fd3f36e0fd3f46e55b120502b1f6dfd3f520f6d02fd3f621b6e35f1c,0x5f1cf22e1fd3f7f22fd3f8f22b6fd283b6e1fd302bdf1cbdfd312bdfd340bdfd3f91fd3fa1e2fd3fbfd3fc1f1cfd3fd1fd3fe1fd3ff1661b6fd400f1cf1cfd40,0x1fd402fd403fd404fd405fd406fd407b6e5fd408f1cfd409f1cbee1fd08dbefd08efd08eb6fd284b6e1fd40afd310bebeafd40bbebefd303befd08fbefd313be,0xd0befd08d1b2b21e1fd40cf0211afa111fd40dfd40e1fd08ffd40f1fd410fd4111d0fd4121b6e1fd08dfd08dfd4136afd414a0fd415fd3f6fd416fd407fd08df,0xd08ffd08ffd417fd08dfd418d0d0fd419fd41ab6ef00b4b1fd08fe1ab11e0fd090fd090fd08fd0fd08ffd08f7e217fd3e61e1881e1b1b11e16fd3fb6e31e1081,0xe1b1b1100fd40d7e2d7fd41bd77e5d6d66e11e2d71fd41c11d7d0d0fd41d661e4d6d67fd41e76e2fd41f1e1d7d6d7d67e617fd3e71e0d81e0b171e36fd3fc6e6,0x1e081e0fd40e7e1fd4207ef40d6d66e11e2fd421d7fd422d7fd42376e31e4fd4241e56e2fd4251e4d6e876e11e2d6e27e617fd3e871e36fd3fd6e61e001e0fd4,0xf1e17ef101eb6e2fd4261e307717fd3e91e1881e1f4cf021e16fd3fe6e31003110881fd410fd4117e7d0d06e11e2fd4271fd428d7d6d6d7771e2fd41efd4241,0xe1d076e1fd4291e2d01fa10101e07e1d076d06fd42a6e11e2d01fd42bd0d6d6d77e417fd3ea1e16fd3ff6e31003110e01d0fd4127e11e3d0d0776e1d0d01121f,0xd09100100fd0912b1bde2fd091bdfd3eb220fd0916fd3f26e3b100b1fd09100fd417b077b06e1d6d6fd091e166d7d0d0babdbd26e3d6e06fd42cd6d7bde6d5bd,0xfd3ec6d56e1d56fd42d6e6d5e00fd093fd093d53d5e00d0d0d5fd4186e5bdef006d5e16efa0b5d5e5fd090e1bde2fd094bdfd3ed220fd0946fd3f36e35005d0e,0x11d01d0e3fd094d0fd42ebde326e9d06d0b5fd094e1d7d6d0d666121b500100b52fd3f6bde2b5bdfd3ee226e0b56fd3f4b5e10066b5005b500fd419b077b06e1,0xd0d0b5e1d7d6d6d76e0bde36e026e3b5e06fd095fd095fd42c6e0d066b5e10fd42fb5e1fd430fd407b5e10b8bdbdb5b5fd3dafd3efb5b5f4db5e30b5e03b5e00,0xb5e0fd41afd431bdbdfd432fd43366fd434b5e1fd435fd095fd095fd4366e0b7e1b5fd285b5e1fd304bdfd095bdfd314bdd0bdb5e26b5fd41ffd4256fd095fd4,0x266fd4296d06b5e5fd090e1f03f030e0f03fd3dbfd3f0f03cd0f035fd4085f0300d1d11b1b1f0300100f03b1e000b1f0300fd090fd286f03b07b07f03f03d1f0,0x3d77fd0907d7d66fd090fd090d7fd090fd090f03e1d0d0d6e1d0d6011d0dffd4370d0e011b077b0d077fd4386d0fd439fd43ad0d066d011dfd0d6e0dfdf0e0df,0xfd3dcfd3f1dfc80df5fd4095df00cacab1d6e1dfb1b1d0e1fd287dfd7d6dfdfcadfd7d6d6d7d0d0dfdfd0d0d6d67ef416eafd43bfd43c1f231fd43d1fd43e1fd,0x43ff23fd440f237ef416e1b1e56e6fd441fd4421317ef410116e78ea7efc26e4fd4436fd43b66fd444f021e1fd445fd39ffd446b1d4e1fd447b17e06ef00fd44,0x8fd449fd44a1d41fd44bfd44c11f00fd44d11fa7fd44efa7d4f00fd44fd4d47ef416e1fd4506fd45111fd452fd453d4d4fd4546e5fd4551d416e006fd4566fd4,0x576fd43b662b7e42e2fd09afd09afd4586e306e0b7e3f4db7e1086e13fd4416e1086e1fd448fd4496e12b5b52b7ebb56e72b52b52b52b5fa7e1100fd03de22fd,0x43c2e0cf71e08870012b11e10881b1b1110881fd44afd45527471e22fd4592e01e162e0f1e2e112f00f00fd45a1122f08f0d100bee22fd43d2e0bb71e0887001,0x2f022e108813fd442110881fd44bfd44c274721e32fd45b2e01e162e0b22e1f08f08f0d1e02212e1722fd39f2201e027741e221fd45c622fd45d2e062e0f08f0,0x8f0d1e000fd042e22fd43e2e001e10e0133110e01f00fd44d1e42f00e111d100fd047e25fd43f5d100d1cd7b1b1d100700d1b1e0d10e0d1b1b1d1d10e0d1fa7f,0xd44e4747d1e0f03d1e36262fa6fa72121f0de0f08e0f0de3cafd45e0ca0cae04774cae16f0d2fd45f2f0d662f0d1e0f0d2fd460f0de0f08ca00fd048e25fd440,0x5ca00cac8b1ca0e0cab1b1caca0e0caf00fd44ff0df08cae0dfcacaf08f0df00f00f0df08f0de0f087b1b17e500b9e3b0f92b01b01b0fd461b07e7b0fd3150e1,0xfd462fd4637e6b9e5fd28bb9e0fd2dfb9e0b1b17e1b1e17fd3167e037ef200b0b0b9e7fd464b1e1fd46500b000bfbfb1b1bfbf7f1fb9fd466fd467b9fd468fd4,0x69fd46afd46b7e0b1e0fd46c33fd46db97dbdbfd3b1dbfd41bdbb1e1f1ff1ffd46e737b9fd46fb9fd470b9b1e0b9fd47133fd472fd4733b1e0fd47433fd47533,0xf1ff1fb1b16e5b9ef606ef80b106e1fd4766e4b106e1fd4772fd47821212fd4796e8f2bfd47a0e12fd47b200b1200fd47c00fd012fd012b1b12f92f18e1c2fd4,0x7dc201e1f08f08202fd47e2fd479202b1e21120b1e12fd47f3e1fd480fd481fd09fe1dc22f182112b1e1fd31733f18dc1211fd39311fd41c1b1e1f08f08fd482,0x13122fd48322fd484b1e1dcfd485232fd4862b1b11211b12fd487121fd488b1b1f08f08b1b13fd3153e073e00e08e1003e0fd47b3e0fd47f3e013e978b1b1fd0,0xa1e10e1fd28c0fd2e00e7fd0a2fa8fa8fd3b2fa8fd41dfa88b1e08e0fd4898e10fd48a0fd48b0e28e2fd48c8fd48d8e2fd48e8e97e23fd46e37eb8eb06e0311f,0xd482118e233fd4893306e0f6811fd48f3e08e33e0770766fd3b36fd41e6e2087e207e06e583181e08e13e3fd4907fd49170e1fd28d0fd2e10033708870fd3180,0x8e803ef000fd492fd4930fd494fd495fd496fd4978338e433770fd4980fd4990608e13368fd49a8e3338e13e3fd49b3e57e3007e808e27e087e1337ef2006e0,0x3ea0116eb8833108818e9b00b9e05fd46f5b9e01fd49c11717b9e10e06e01e251fd483b11b11e355fd49d5e000fd48a1e60f4e1fd498101e0616e25001e201b1,0xb11e1081e0fd49e1015f4e5f4eb9e12b1b155fd49f55fd47955b16e256fd4a0110055b155855855b1500fd4a1b9e25fd47056b9e40e055fd4765e06251b6b652,0xfd48411500fd48b1e0060f0e1fd499661016e2551f0e1005f0e5f0eb9e53fd471336e5b9ed0e26e33e0d53e0fd4853e806e90886e08fd49a8e206ec88338e13e,0xa0e2b1b10e13fd47b3e06e1005010e0b1008e100b10e43fd47230ea30fd4773e1002b5b52660e233fd48c06e30060e0505e06608e10030060e03003e20e13e00,0x3fd4a233506050500338e133663e003b83fd4643fd47333b7e1fd28eb7fd2e2b70338e1b90e43e0b53e0fd4863e58e133fd48dfd3b46fd41f6e0008e168e4338,0xe13eb03bbfd4653fd4743f437fd4a37fd28ffd2e33883300220b12b13afd4a4b13e02fd47f231b6b632fd487118e233fd48ef687fd4a57108e018805053883e5,0x8e33e011318110018e1100fd4a61e13fd4a71e1b1b11e2550e01e108e118b118b003c0b03fd4753f6013883300fd47c301e231fd488118e6118fd49b883883e1,0x1e308e17b177b17b1e97eafd4a87edb9e6fd4a9fd4aa33fd4ab3e07e8b9e54f9341414fd4ac4fd31a3e1fd4adfd4ae337edb9e5fd294b9e0fd2e5b9e0fd31bb9,0xe037e0b17b1e7fd4afb1e07e6fd4b07e1b9e6fd4b1fd4b2334]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[ya,y6,y2,y4,y0,y3],[y1,y6,y2,y4,y12,y0,y3],[y1,y6,y2,y4,y0,y1T,y3],[yj,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,y0,y3,yf],[yn,y1,y6,y2,y4,y0,y3],[y1,y6,y7,y2,y4,y0,y3],[y1,y6,y7,y4,y0,y3],[y1b,y1,y6,y2,y4,y0,y3],[y1O,y1,y6,y4,y0,y3],[y1,y6,y2,y4,y0,yI,y3],[yi,y1,y6,y2,y4,y0,y3],[y1,y6,y2,yc,y0,y3],[y1,y6,y2,y4,y0,y3,y2Q],[y8,y1,y6,y2,y4,y0,y3],[y8,y1,y6,y2,y0,y3],[y1,y6,y2,y4,yb,y0,y3],[y1,y6,y2,y4,y0,y3,y1B],[yV,y1,y6,y2,y4,y0,y3],[yl,y1,y6,y2,y4,y0,y3],[y1,y6,y2,y4,y0,y3],[yr,y1,y7,y2,y4,y0,y3],[yr,y1,y2,y4,y0,yI,y3],[yr,yi,y1,y2,y4,y0,y3],[yr,y1,y2,yc,y0,y3],[yr,y8,y1,y2,y4,y0,y3],[yr,y8,y1,y2,y0,y3],[yr,y1,y2,y4,yb,y0,y3],[yr,yl,y1,y2,y4,y0,y3],[y1,y4f,y2,y4,y0,y5,y3],[y1,y2,ycp,y4,y0,y5,y3],[y28,y1,y7,y4,y0,y5,y3],[y8,y28,y1,y2,y0,y5,y3],[y28,y1,y2,y4,yb,y0,y5,y3],[y19,y1,y7,y2,y4,y0,y5,y3],[yJ,y1,y7,y2,y4,y0,y5,y3],[yJ,y1,y2,y4,y0,y5,y3],[y1,y7,y2,y4,yR,y0,y5,y3],[y1,y2,y4,yR,y0,y5,y3],[yA,y1,y7,y2,y4,y0,y5,y3],[y1,yk,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,yL,y5,y3],[yM,y1,y7,y2,y4,y0,y5,y3],[ye,y1,y7,y2,y4,y0,y5,y3],[ye,y1,y2,y4,y0,y5,y3],[y1,y1U,y7,y2,y4,y0,y5,y3],[y1V,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,yI,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2608 14 [0x7e0f1f77fd4b3b9fd4b4fd4b5b9fd4b6fd4b7fd4b8fd4b9fd4ba33fd4bbb1b1f1fb1e7fd4bcb1e0b97dbdbf19dbfd420dbfd4bdfd4bedb37fd4bfb9fd4c0b9fd,0x4c1b9fd4c233fd4c3fd4c4fd4c533fd4c63b1e26e5b9ed6b16e2b1b16e1b1e3fd4c7b1e06ef10fd4c86e3b16e2fd4c96e2fd4caf2bfd4cb51f2b15fd4ccf2bfd,0x4cd3e15fd4cefd4cf33fd4d03b1e21e14fa54fa51e2fd4d11e27433fa51b11b1e711b11b1e11ef10fd4d21e6fd4d3161e2fd4d4fd0a5fd4d533fd4d6fd4d73e0,0x1fd4d81e2fd4d91e0811fd4daf93f18e1fd4dbfd4dc1e0f08f081e1fd4ddd8dcdcfd4defd4dffd4e0fd4ccdcdcb1e0fd4e1fd4e23e1fd4e3fd4e43b1e2fd09fe,0x1dcf18f5ff5ffd295f5f1f18fd31cf183f18b1b1f08b1e411b1e1fd4e5b1e0dc1f1bf1b1fd3b611fd4211fd4e6fd4e7131fd4e8dc1fd4e91fd4eafd4ebdcfd4e,0xc33fd4edfd4eefd4effd4f0331fd4f1b1e2fd4afb1fd4bcb1fd0a8e10e1fd2960fd2e60e3fd4f20708870e1b1fd4c7b1e5fd4e5b1e388b180fd0a9fd0aafd0aa,0xfd3b7fd0aafd422fd0aa8fd4f38fd4f48e3d88d8070887870fd4f50fd4f608e2fd4f78fd4f8868608e1fd4f98fd4fa8fd4fb8e2fd4fc8e210883fd31a3e073e4,0x8e133773e063e0fd4ce3e0fd4e23e013e8fd0a1e1f6bfd0acfd0adfd0adfd297fd0adfd2e7fd0ad3e38b1e888b1b1f6bfd0a2fa8fa8fd3b8fa8fd423fa83fd4f,0xd3fd4fe3e2f6bfd4fff6bfd500f6b3e2fd5013fd5023fd5033e27e0fd4bd7efd033fd504d88e46e1311fd4e633fd4f333fd4fd3e06e5fd505fd3a21e1fd506fd,0x5071e076e5fd3b96e0fd4246e387e16e9fd508fd5091181137fd4a8fd4b0fd4be7fd50a7fd50b767c1c1fd298c1f9bc1f9efd31ec18fd34173fd50cd88e06fd4,0xc8363fd4d23fd4e733fd4f433fd4fe6fd50dfd50e6fd50ffd510fd511fd5126e1fd5136fd51466fd515fd516886fd517fd518fd5198fd51a8fd51bfd51c8e07e,0x20883e47fd51d06686fd51e6e30881e08fd51f8e07e1337ef100e06e03e77e68e1770116e68e3117e287e7fd51d7e1fd4bf7ea6e1311fd4e83e16e6fd520fd52,0x1181b9e1fd4c0b9ee1fd5221e2717b9e11f4ef4e6e11e2fd4e91b11e2fd5235fd4f55fd4ff1ef10fd5131e26e211616e2fd5246e01e1fd52511fd5261e0811b9,0xe55b15fd5275fd4cc5b16e6fd5286fd5296116e05fd52a98589fd52bb9e1fd4c1b9ef306f0ef0e66fd4c96e051fd4d31fd4eafd4eb5fd4f65fd5006e8fd5146e,0x4116e4fd52cfd52d1fd52efd52ffd53013b9e0fd4c2b9ee6886e33fd4d53fd4ec3e16e7fd515fd5166eafd531fd53288fd5333e36e5b9ed0e16e03ef0006e58e,0x368fd5348e276e98868fd5318e2fd5358e210660b9e4330fd5365fd4ce5b16e6885fd52a01510fd53706630b9b9fd4c3b9ef300e166fd4ca63063fd4d63fd4ed,0x33fd4f733fd50106e9fd5176e4fd5246e0fd52c6e28866fd53800fd539fd53ab9b9fd53b3fd53cfd53d3fd53e66fd53ffd540fd541fd542fd5436e03b9fd4a9f,0xd4b1fd4c4b9b7e1fd299b7f64b7fd31fb78b98e03fd4d73fd4ee33fd4f833fd502fd3ba6fd4256fd508fd518686fd520fd54488fd5453befd4aafd4b2fd4c5be,0xe2fd0afbef1df1dfd546f87f1df1dfd547fd548f1df1dfd29afd29bf1d1f65befd320be8be8e03fd4cf3fd0af33fd549fd54a33fd54bfd4e231fd4d81fd4effd,0x4f033fd4fb33fd503fd0af1b2b2fd54cfd3a2b2b2fd54dfd54eb2b21e1fd509fd519181fd521fd0affd0affd54ffd550fd0affd0affd551fd52afd0af11fd52d,0xfd0affd53288fd538fd5448e01e28e0113e31e10e11e10e2fd5521fd5531e27170e13ef1001e68fd51a8e311fd5541e4701e1fd52e08e361601e1fd5551fd556,0x118e31e08e27070fd5570883e6770788fd558fd5598e1fd55afd55b8e16688fd55c8e03e3fd042e10e1f34010e63ea01c7c71e18e301fd5251fd52ffd53008e7,0x181e071e0fd55d1e1fd55efd55f1e1b1b11e8fd5601e061e2fd55c3bcfd4ab4fd4c631e14bc4bc1f941e1488bc1883fd4d03fd0b11e2fd4f13e11e7fd51bfd51,0xc1e6fd0b1fd53388fd539fd5451e387e1b1b17ee886e1b1e57e6fd51d7e16e6fd531fd55c1817e1008e57fd51d0e2118e47ef900e16e3fd561fd3a31e1fd562f,0xd5631e07e90770116e68e310e11f4e10e21e101e2f4ee21e10e11f4fe41fd5641e27170e21ef4001e36106e1fd5656e01e1011fd5661e001100f0ee96e0f0ee9,0xf4fe56e6110e0fd567fd5680e19fd5696e5f4feb16eb110106e1fd56afd56b0e110e1686e408e46e5f4fe96ef008ef106e10ef406e50e0fd5680e010efa06edf,0xd5656e0fd56a6e20ed88fd5318e50e1fd56c060fd56d0fd56e0066b7e1fd29eb7fd2ebb70e1fd3bb6fd42668ebfd55c8ef20bee10e1fd56ff8800b4fd57000fd,0x29ff9501fd2ec0e31b2b2fd571fd3a3b2b2b4fd5721e38e100b4fd573b40fd574fd568011fd56b08e61e10e01e281fd5751018e610e21e00e11e07001fd5761e,0x8fd5771e00e11181e10e11fd2a11e10e21ee08e31e207ef41101e06e31b1e41fd5781e001ef806e6fd5791b1e21e1b1e17ef82006e33fd5783e013ea0116ea8e,0x7108e27e3007e68fd51d8e37ef4006e0fd57a11fd57b8e4770116ea8e710e16e006fd57c660e16e15050e36e20e06b7e4b56e0fd579668fd5318e56e1b7ef400,0x68ee100bee122071e0afd57d71e02fd57821e18fd55c8e14747bee608805058e51e101fd57e7e10e1c9e0fd2a211fd57f30037e4fd57ef267e00e0c9e0fd580b,0xb0fd581fd58200fd5837e0fd490fd50a7e107c9e1fd58444fd57e7e50c9e0f4411fd58530037e6fd57ef267e4c9fd2a9c9c9fd0b27fd321fd325770e0c9e0fd,0x586b0b0fd587fd58800fd5897e0fd491fd50b7e107c9e1fd58a4e0f267e600c9e3b0f45b01b01b0fd58bb0b10e1fd58cb17ef00c9e0f61c9e5fd0b277fd3077e,0xf400b0b0c9e7fd58dfd58e00b0fd58fb00b00e1c9e7006e0fd5906fd3716e12fd591fd592250056e6fd492fd50d6e1066fd5906fd5936e1fd594fd59511fd596,0x30036e5fd597fd5986e5c9ef606ef80fd3716e2fd5996e8fd59a2fd59b21212fd59c5b10e12b16e82005200fd59d0e1c9e40e0fd5906fd59e11fd59f30036e0c,0x9e50e0fd5906fd3716e02fd5a0fd5a1250056e2fd493fd50e6e106fd5a26e2fd5a3fd5a4fd5a5fd2a27fd5a67fd580befd586befd2abfd2f0fd326fd3421e0fd,0x5a7fd5a8fd5a90fd5aafd59e0fd5abfd5ac30031e0c8c8fd07b22fd07bfd5ad1fd5ae1fd5ab2fa2fd5aff09f09fd5b011fd505fd494fd50ffd561fd57a1c8c81,0xfd0b3fd5b1fd5b2fd0b3fd5b311b0fd0b4b0fd0b4fd5b4fd0b41744f25f25fd0b5fd591fd5a0fd0b5fd5ad1fd5ae1e1fd5ac1fd39ffd5b5f25f25fd5b61e6fd4,0x95fd5101e1f2511fd5b7011fd5b8fd0b5fd5b9fd5bafd0b5fd5bb11fd5bc1e1300171e001e27e01fd5bdfd5be1f4cf0211fd5bf11fd5c0fd5c111061e108813f,0xd5c21fd410fd411b0bcb0bcfd2ac144d0d0fd0b6fd592fd5a1fd0b61e1fd5c31fd5c4fd5c5fd0b7fd0b7fd5c61e0fd496fd5111e1d01fd0b6fd5c7fd5c8fd0b6,0xfd5c911f4477fd5ca1e007780fd5cbfd5ccfd5cdfd596fd5ce06fd5abf4c300371e00fd5cf77fd581fd0b8fd587fd0b8fd327fd343f00f00d222d2fd5ab2fa21,0xfd5c31fd5c4fd5d0fd0bafd0bafd5d111fd3bcfd427fd506fd497fd512fd562fd57b1f00f001fd5d2fd5d3d2fd5d4fd5d5d2fd5d6fd5d711fd5d8fd5d92f45fd,0xb8e1c2fd5dac201e1fd5db8202fd5dcfd5ddfd5de2fd59c2fd5df062fa2f022b1fd0bae1fd5e0b11e220fd445fd45277fd042e1d222fd0b82112fd305fd0b8f,0xd0bafd0b8fd322fd0b8f00fd0b8d21211f4a11fd4281fd48ffd5071fd0bafd5631fd5ac1f00122fd5e122fd5e2d22d22d2fd5e32d22fd5e421212fd5e511211f,0xd5e6fa7e13737fd5e73fd5e83fd5820fd5880fd3288e40fd5e930311fd5ea3e1fd489330550fd5affd5b5fd5c5fd5d08e13e0d1d13e08e2d1fd0bb8fd5eb8e0f,0xd5ec88377fd5ed0e48e10fd5ee30311fd5ef3e3fd5830fd589038f9f8e00550fd5b0fd5b6fd5c6fd5d13e18e0caca3e08e2ca83fd0bc8fd5f088388fd5f188b0,0xb00c9e01fd5f211717c9c9006e1fd5a26fd37361e2fd5d21fd5e1fd5f31fd5f41e3fd5f51fd5f650051e6fd498fd5131e10101e0616e1fd5f7661e00130011f,0xd5f8fd5f911081]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[yi,y1,y7,y2,y4,y0,y5,y3],[y1D,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,yc,y0,y5,y3],[y1,y7,y2,yc,y0,y5],[y8,y1,y7,y2,y4,y0,y5,y3],[y8,y1,y7,y2,y0,y5,y3],[y1,y7,y2,y4,yX,y0,y5,y3],[y27,y1,y7,y2,y4,y0,y5,y3],[y1,y7,y2,y4,yb,y0,y5,y3],[y1,y7,y2,y4,y0,y5,y1B],[yl,y1,y7,y2,y4,y0,y5,y3],[yl,y1,y7,y2,y4,y0,y5],[ycq,y1,y2,y0,y5,y3],[y1,y2,y4,ycr,y0,y5,y3],[y1,y2,y4,y0,ycs,y3],[y6V,y1,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,y5,y3],[y1,y2,y4,y1l,y0,y5,y3],[y1,y2,y1l,y0,y5,y3],[y1,y2,y4,y2w,y0,y5,y3],[y1b,y1,y2,y4,y0,yI,y5,y3],[y1b,yi,y1,y2,y4,y0,y5,y3],[y1b,y1,y2,yc,y0,y5],[y1b,yl,y1,y2,y4,y0,y5],[y1,y5j,y2,y4,y0,y5,y3],[y1,y5k,y2,y4,y0,y3],[y8,y1O,y1,y2,y0,y5,y3],[y1O,y1,y2,y4,yX,y0,y5,y3],[y1O,y1,y2,y4,yb,y0,y5,y3],[yt,y2,y4,y0,y5,y3],[y1,y3a,y2,y4,y0,y5,y3],[y8,y1,y2,y0,yI,y5,y3],[yV,y1,y2,y4,yI,y5,y3],[y1,y2,y4,y0,yE,y5,y3],[y1,y2,y4,y0,yI,yN,y5,y3],[yO,y1,y2,y4,y0,yI,y5,y3],[y2p,yi,y1,y2,y4,y0,y5,y3],[yi,y1,yH,y2,y4,y0,y5,y3],[y1,yH,y2,y4,y0,y5,y3],[yct,yi,y1,y2,y4,y0,y5,y3],[yi,y1,y2,y4,y2h,y0,y5,y3],[yz,yi,y1,y2,y4,y0,y5,y3],[yz,y1,y2,y4,y0,y5,y3],[yi,y1,y2,y4,y0,y5,y3,y5m],[y5l,yi,y1,y2,y4,y0,y5,y3],[yi,y1,y2,y4,yq,y0,y5,y3],[y1,y2,y4,yq,y0,y5,y3],[yi,y8,y1,y2,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2234 91 [0xc9e12fd59ef67f6dfd5fafd5fb2fd596fd59cf6dfd5fcfd5fd6e111003003fd5fe90889fd5fffd600c9e70e0fd5936fd5996e12fd5b71b6b6fd5d32fd5e25005,0x1e16fd499fd5146e10101016e1fd60110fd602010e23e00e03e0006e1003010e38800fd6030e92fd091fd09120e23e06e0030e2660e26600fd60400c9efe00e2,0x6e3fd5b1fd3a5fd5b9d5fd5c7d5fd5d4fd5e38e66eb8fd5158ea6ec8e3fd6058e2fd6068e5c9ef206886e3fd5b2fd5bafd5c8fd5d5fd5eb88fd5f06e9fd49afd,0x5166eefd60788fd6080e26ed0e2fd5fe010e460ecfd5940fd59afd5a30f270e02b5b520e16e40fd5170e266fd5f76fd60160e260e1fd6090e1fd5a3f27006e1f,0xd5a360600fd60a0fd60b0e36e0fd584f5100fd58afd58d00b7e1f96b7f9cb70e2fd323008e2fd5b3fd3a6fd5bbb5fd5c9b5fd5d6fd5e48e666fd3bd6fd42968f,0xd5088fd5188e868e6fd60c8e1f150fd58e037fd60d7fd32a8e002203e0fd60e3fd60ffd6103fd6113e021128e23e01137fd61273e08e210fd61303fd0bd8fd60,0x78e1118e233fd6141001e088100fd6151e1fd616fd6171e1fd618fd6191e2fd61a10e018e2b00b00440e05501e18e11e0831e101fd0be8fd608881e0011f1a0f,0xd58f0f5e0fd61b0f62fd2f2fd3248e00220f4c2f027b6b61e32fd5bc1b6b6fd5d72fd5e58e111f4c1a7fd5a8afd5a97fd5098fd5198e210fd61c0fd5fefd0bf8,0xfd6058e51e100140401e10e11e10e2fd61d1fd61e1e30e0fd597fd5a401e38e2fd61f801e68fd51a8e7701e1fd6020e2616001ec00fd6201e1771e1f4cf021e0,0x7711fd5bf1fd62110e01108818fd62218b00b00f971488bc0e0fd59dfd37401e2fd5d81fd5e68e11e08fd51b8e41fd0c08fd60688fd6098fd60c1e208e11e2fd,0x6231e0771ee61e64bc4bce24bc4bc1f981e1488bc188fd0c0fd598fd5a5fd0c01e3fd5d91fd5ec88fd5f11e7fd49bfd51c1e6fd0c088fd6041e10e17e16e68e2,0x7efc08e97ef82001e26eb8ef017ef118e20116e78ed07e40e6fd2b30e010ef107e7fd2b47e50e97eb0ef807efd00e16e3f4cf021e1fd5acfd39f8e67e98fd51d,0x8e870116ea8e710ef516efb00e1fd6240e0fd6250e8660e610e0fd6260ed70ebb7e10e1fd2b50f9d0e76fd6276fd3be6fd42a68fd51e8e50fd6280fd6290e26e,0x8ecbee10e12fd2b300c2fd62ac202fd2b601fd2f50e71202f0211afa11e0fd3aa11fd42b18fd51f8e5002fd62b202fd6262e10e28ef70118ea10e610e0fd62,0x40e0601e00e11e201fd62c0e61fd62d110e31e400110e010100660e410e110fd62e0e6f6dfd62f0e12fd6260e26600fd6250e0601120e76e1110e890fd6300e3,0x11660010010e1660e210e168668608e46e5fd01ee96ef408e310e1181008e610e11e2fd6311e80e11e70e11fd2b71e10e21ee0e11e27ef31101e06e3131e001e,0xf021e001ef906e7fd6321e2fd6331e1f09e17ef806e1311b1e27e96e6fd634fd6351816e006f27660e16e20fd6360b30e36e20e06b7e4b56e0fd6326e108e16,0x8fd6348686e1b7ef008fd5208e36e208eb100fd03de122071e03fd63771e0331e30881831830401e2831e200f1ee18e0118e4188100bee122071e0b6b671e02f,0x2211b6b611fd6331108818fd635184040bee4afd638718fd521881e000b2e18e41e10188fd63911fd63ab8e5fd63bf28f28fd63cfd63dfd63efd63ffd640b8e,0x1fd375b81e1fd49cfd5221f28fd5641fd5f21fd62d1b8e2b6b8e6fd641b6e5fd642f28fd643f281c5efb01e101e06e8131e001e0fd5f41e001e36e31ed6e6fd6,0x441e5fd645fd0c2fd646fd0c20e12fd373060fd6472b5e20b5b5f6cb5e30b580e266b8e9b5fd641b5e20b8e726b5e0fd644b5e265fd52400fd5656fd5f7606e1,0x200b5e20b5b530e123b5b5fd649fd64ab5e102b50ef40600b60edb6e20e9fd37601e10fd5250e7b60ef60bbef01fd377bb1e1fd64bfd5f411afd64c11fd49efd,0x52610fd5661fd5f8fd5f910fd62e10b6e200bbe5fd64dbbe8fd649fd64abbe30e2b6e6011b430e1a31e000fd0c300fd0c30e05fd642550e55fd64555d1500150,0xe15e40e120e31005530e31010ef3011fd64e0e0fd64f0e0601120e1110e15fd6505e00e15fd643550e35fd64655ca50e15e20e150e05530ea1e0200c5261e06e,0x200550092c5e06e126fd36d1e06625e1929922c5116e016e0292bde11e026fd36d6e11e066bae1fd651bafd652baba0bde3220f6df6db6b61e001165005f6d0,0xfd65316fd344662265fd5286e016e0fd654f6dfd655f6dbdefd06fd36d6e1fd3f96b61e26e5f6d3fd0c4e1ba3f6dfd5fdfd6560f6d0fd657fd6586e6fd3906e,0x3fd4a0fd5296e81e06e7fd659bae1fd65abafd65bbafd65cbafd65dbae00200cf211bae0fd65ebaba025500ba200cf2f1ef1ebae4f0ef0e233200baba22cf2cf,0x5f0e02e0cf200f0e5500de5ba5bae20e0233020f0e500baba550dee15de519ec5501622500fd65f220e2200bb211fd66022fd66122020055c0200bb2b2b2fd65,0x122b500200550fd66202fd663fd664bbe12bb5fd5675e02bb2002bbe42f67b2e1fd665fd6662fd667bb0e0230e153fd663fd664c0bbef80fd345bbe02b5b525f,0xd52a00fd5685fd5fe00b2b22b5e020e2bbe1f6c200520e1b50e59e50e120fd6620e1c00c00e59ee0fd6680060e1b620e160e310e62bb0e211fd66900fd66a02b,0xb0e72c7c7fd6522e20e420fd66b0e1205002e00e1c0e19e3d50e2bae2fd663fd664baba0fd66bc0e59e962019109e3fd66cfd66d9e001c0e0590f0ef0e95fd66,0xe552020fd66f55c0ef01fd346c0e09fd5fd979fd670979e1fd4a1fd52b90fd5699fd5fffd60090fd630990c0e5d50c0d5e0c0e9fd671fd672c0c00e0c0e3930f,0xd6730800bafd6743b1fd663fd664bbbae1fd675fd676ba00fd6770c00fd67800fd67902f6c2b6080021b5b8e52fd3706e1fd654fd6596e0230e1532f6c0fd668,0xe0fd66cfd66dfd671fd6720b8e22016602201210e466b8ef0026b565fd52c00fd56a6fd601606200520e1b50e1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6:List (List Nat):=[[yi,y1,y2,y4,yX,y0,y5,y3],[yi,y1,y2,y4,yb,y0,y5,y3],[yi,y1,y2,y4,y5,y3,y1B],[yV,yi,y1,y2,y4,y0,y5,y3],[yV,yi,y1,y2,y4,y5,y3],[yi,y1,y2,y4,y0,yN,y5,y3],[yO,yi,y1,y2,y4,y0,y5,y3],[y1,ycu,y2,y4,y0,y5,y3],[y1,y2,ycv,y4,y0,y5,y3],[y1,y2,y4,y2P,y0,y5,y3],[y1D,y8,y1,y2,y0,y5,y3],[y1D,y1,y2,y4,yb,y0,y5,y3],[yl,y1D,y1,y2,y4,y0,y5,y3],[y8,y1,y2,y0,y5,y3],[y1,y2,yc,yX,y0,y5,y3],[y27,y1,y2,yc,y0,y5,y3],[y1,y2,yc,yb,y0,y5,y3],[yl,y1,y2,yc,y0,y5,y3],[y1,y1K,y2,y4,y0,y5,y3],[y1,y2,y4,y78,y0,y5,y3],[yA,y8,y1,y2,y4,y0,y5,y3],[y1,y1M,y2,y4,y0,y5,y3],[yz,y8,y1,y2,y4,y0,y5,y3],[y1Y,y8,y1,y2,y4,y0,y5,y3],[y1,y2,y2u,y4,y0,y5,y3],[y8,y1,y2,y4,yX,y0,y5,y3],[y27,y8,y1,y2,y4,y0,y5,y3],[y8,y1,y2,y4,yb,y0,y5,y3],[yl,y8,y1,y2,y4,y0,y5,y3],[y2v,y8,y1,y2,y0,y5,y3],[y8,y16,y1,y2,y0,y5,y3],[yA,y8,y1,y2,y0,y5,y3],[y8,y1,y2,y7f,y0,y5,y3],[y5n,y8,y1,y2,y0,y5,y3],[y8,y1,y1M,y2,y0,y5,y3],[yz,y8,y1,y2,y0,y5,y3],[y8,y1,y2,y0,y5h,y5,y3],[y1Y,y8,y1,y2,y0,y5,y3],[y8,y1,y2,y2u,y0,y5,y3],[y3K,y8,y1,y2,y0,y5,y3],[y8,y1,y2,y2x,y0,y5,y3],[y8,y1,y2,yX,y0,y5,y3],[y27,y8,y1,y2,y0,y5,y3],[y8,y1,y2,yb,y0,y5,y3],[yl,y8,y1,y2,y0,y5,y3],[y2M,y1,y2,y4,y0,y5,y3],[y2f,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y0,y3e,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6:LN true stop_T 8 stop_d_8_6:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 2130 2 [0x200cf211bae236880e522088233200baba220cfe11121ba15bae1fd65ebaba62e2cf2e11200bae30ba5200bb211fd65a1122bbe10e52003220882fd675fd676b,0xbe51121fd67a1fd52dfd56b022fd6612262e2bb2e0020051e00010e19e2110e8c00ef40fd67b0e410e1fd52e0e2fd6020ef3060ef20660e12bb0e211fd67c0e0,0xfd66a0e060220e6211fd65b110e820fd6770e3112b6b62fd52f0e01b6e00e710e1660eff02c7c7fd6550b6b60e7fd66f0ef30fd3490e1fd5300ef805d1d1fd65,0xc5e002030e355330e550fd6780e5505001500550e420e310eb5fd67d55002fd67e0e211fd67f0e0fd6800e0601120e55cacafd65d5e005530e750fd6790e3505,0x550e250ef316e60e010e0fd6810e570ed6e30b1e00ef2370fd6820e32baba20b1e00ed3e00eff370330fd3bfbabafa803e00e0fd6030e460ef70fd6830e010,0xe03e860e5fd6840ee8e30e6330060e03300330ebfd6830ef5126fd42c603e00ef602010e12330e0233002e20e18800fd6840e326fd685630ef0020320e120010,0x10e33e00e1ba66fd68660e73e0220e13010e03010e630fd6040e420e6f27060f6c0b50e366b8edf4d6b568fd5318ef20cfefe03e063fd68733fd3c1babaf1e83,0xe08e0fd6078e1003cfef108e23e88e23eb0e03de3e063e0fd6883e0dee20e083e48e133fd689deef609e183e08e0fd6088e109d5e0dee6883e18e7bbef01fd68,0xafd3a5b2b2afd68bb2b2fd3c2b2d5b28fd5328e2fd6058e100bbef208ead5d58e7d5008e1c0e59d5d56969fd68c90c0e30e08e6d58fd68d8d58c0ef809e18fd5,0x338e2fd6068e10c0ea8e3d5e2008e2c9efa00e26e3fd68efd3c3fd68f1fd6901fd691fd6928ed06e88fd5348e806eb8eabbef012fd3c3b2b2afd693272b2fd09,0x428fd5358e5002bbef208ef016e00e322fd59a2e20e06e00e460e22e20e2660e16e32e00e360ef116e10080e510e0fd6940ef006ee0e4fd6470e76e20ea2210e,0x1266fd69522fd6962e00e020c00e12020e32e00eb2205002e00e3bb0e222bb0e220fd697266fd69822fd6992e10e020fd69a20bb0e12010e02e00ee2205002e0,0xe3c00ef4170fd69b0e1fd34b0e02b5b520fd5370ea80e4bb0ef10b5e00efc02010e1230e12fd69c2202e30880030e822026fd69d630e22fd69e22002302e00e,0x3cf0e220e320fd69f0e02001010e330fd6a00e1366fd6a10e030fd6a23e10e1220e55010e05010e9550300505e30de0e020e42010e12bbe10110e02e0010ef20,0x22026fd6a36fd5380e22fd69622002f6c2e10e3bb0e620e121010e3b50bb0e1b566fd6a40e0b50fd699b5e10e6b50fd6a5220e1fd374010e0b5e20ef00b3fd37,0x8b3fd5390fd60900b5e00e3c00e020e9f2e0e060e0fd2b80e0b50eab8e400fd6a60e2fd6a70ef902b7fd431b70fd53a0efd0fd6a80e2fd6a90ee60e0fd6aa0e0,0xb50e0fd6ab0ef30fd2ba0ebfd3c4b7fd432b70fd53b0ef206e02f2e0e1fd6acfd6ad0e02fd3c52b52b52fd6ae230e1536e10fd6a60e0fd6a8006e00022fd6af2,0xfd6b0220e16e0b7e120fd2f70e626fd43365fd53e00fd56c6fd5a36062005200fd6b10e76e30e0fd6b20ef216ea0e3fd6b30e0b50e2fd6b40e280ef4066f276e,0xe06b7e4b56e0fd6b56e10800663fd6b666fd34efd34f0e16e2062fd6b72e0fd6b820e16e320b7ef602005200b30ef1060e1fd6b90e560ef80f270e0b50e0fd,0x6ba0edfd3c76fd43460fd53f0ef402b5b52fd2b80e1fd6bbfd6bc2fd3c5fd6bd626fd6befd6bf0e0230e153fd6c0fd6c1fd671fd6720fd6a70e0fd6a920fd6b2,0x2fd6b70e0b5e00e4bbbbf3bbbf5bbb2fd2bb0b5fd2f80e62b5b525fd54000fd56d5fd60a00fd636200520e1b50e6fd6af0e3b5e30eff02b5e1fd6c2b5e260fd5,0x410e6b5e40ef702b5f6cb5e10b800b5b5fd6c3fd6c4b5e0626b5fd6c5b5e408005b53fd6c6b5b5fd649fd64a0e12fd6b0020fd6b92b5e10b50e2c0c0f16c0b30,0x2fd2bc0b5e00e52b5e05fd54200fd56e5fd60b00b3200b5e20b50ebfd6b80e7b50ef0160fd6c7002b5b520fd5430e7f6c0ef81330060e03300330e4fd6830ef4,0x12fd3cffd435203e00ef8360fd6c800fd3c8fd3d0fd436fd45803e00e6b50e0fd6c90e93e00ed202023302fd6ca202e208e033cfcff17cff5ccf23303fd6cb33,0x20b50e623363fd6cc332b5b5283e08e73e48e133fd6cd38e23eb0e03fd6ce3e00e03fd6cf3e063e0fd6d033083e70e15050b5e10e2dedef20deb30b5e10e5b5e,0x183e08e43e18e70e120202f6c202b500220220e3bbbbf2fbbf5dbb2fc900afd6d1002fd2bd0b5fd2f90e62fd3a6a6afd6d2262b5b528fd5448ef20b5b58e7b50,0xe1b5e00e0b5f6cb5e00e0b5fd6d3b5e06b5e0fd6d4b5e408e1b58fd6d58b580e1fd6b10b30b5e20e3c0c0f52c0b30b5fd2beb5e10e38e0c0b5e18fd5458e2fd6,0xc8e6b5e20e08e13e0b0f5347b074fd6d640cfe30e1b07b08330e133b0fd32b0e1c2fd6d7b00bfbff7dbfe3f83bfeb04cfcf4e13b1e0bfbffd60d0040b0b0cfe,0x7fd6cbcf003c200b000bfbfb1b1baf53fd0c5e1ddfd6d8dd33ba0bafd6d9baf24ba0ba01e1ba81e2b1d6e2bafd6113e1ddfd6dafd03de1bafd0c5fd0c7fd0c7f,0xd2bffd0c71fd0c53b1e0fd32c33fd0c5ba1f1ef1e1fd3921e0fd4593b1e2d6e0fd612131bae6fd68733fd69dfd6cc311b1e0b4e3d6d6b1b1cfefe0fd37acf2ba,0xba2f2bfd6db272f24f1ef1e3b1e0f4ef4efd61300f1ef1ecfe1fd65ecfcf3e00e030cfe1fd69ecfe10e12003200baba30e121f2bfd6dc0e12fd69c00f4ef4eb1,0xb1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7:List (List Nat):=[[y1u,y1,y2,y4,y0,y5,y3],[y1,y2,y4,yX,yb,y0,y5,y3],[y3d,y1,y2,y4,y0,y5,y3],[y1,y48,y2,y4,y0,y5,y3],[y1,y2,y4,y5i,y0,y5,y3],[y1,y2,y4,y0,y3c,y5,y3],[y17,y1,y2,y4,yb,y0,y5,y3],[y1H,y1,y2,y4,yb,y0,y5,y3],[y1H,y1,y2,y4,y0,y5,y3],[y1,yk,y2,y4,yb,y0,y5,y3],[y1,y2,y4,yb,y0,y7h,y5,y3],[yw,y1,y2,y4,yb,y0,y5,y3],[yw,y1,y2,y4,y0,y5,y3],[y7i,y1,y2,y4,yb,y0,y5,y3],[y1,y2,y4,yb,y0,y1N,y5,y3],[y1,y2,y4,y0,y1N,y5,y3],[yz,y1,y2,y4,yb,y0,y5,y3],[y1,y2,y4,ycw,yb,y0,y5,y3],[y3b,y1,y2,y4,yb,y0,y5,y3],[y1j,y1,y2,y4,y0,y5,y3],[y1j,y2,y4,y0,y5,y3],[y1,y79,y2,y4,y0,y5,y3],[y2B,y1,y2,y4,y0,y5,y3],[y2B,y1,y2,y0,y5,y3],[y5c,y1,y2,y4,y0,y5,y3],[y1,y15,y2,y4,y0,y5,y3],[y1,y2,y4,y11,y0,y5,y3],[y1,y2,y11,y0,y5,y3],[y1,y2,y4,yb,y0,y5,y3],[y1C,y1,y2,y4,y0,y5,y3],[y1,y1S,y2,y4,y0,y5,y3],[y1,y2,y4,y2O,y0,y5,y3],[y1,y2,y4,y25,y0,y3],[y5b,y1,y2,y4,y0,y5,y3],[y1,y1q,y2,y4,y0,y5,y3],[y1,y2,y4,yS,y0,y5,y3],[y1,y2,yS,y0,y5,y3],[y1,y2,y4,y2o,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7:LN true stop_T 8 stop_d_8_7:=lSF (nl:=1376) (nx:=stop_x_7) (dH stop_P 1837 46 [0x3fd32b3e003e0fd6113e073e003e0fd69c3e00e08e933b6833f300f7e0e2fd2c00ba0e7fd367fd37b0fd3c9babafd45a83e08e0fd6148e10bae58e2fd69f8fd6,0xcd8e2fd6dd8e920c2e61b4121b413802e48ed118e228fd6dd8e42831e00011001881e0b0f311e14fd6de40dee70e1330e133b0fd32d0e1fd6dffd6e0b001e000,0xdee610030e030fd32e0e0bf01dede1e13b1e0bfbffd615001011b60e2dee1fd6cf3001b6e10e11f311e201e14fd0c8491e13b1e0433fd0c81e101e0fd37c1e93,0x1e1071e0fd6191e001eb3b1e01e83b1e09fd68833fd6a1fd6d031e63e1deefe012019fd6e1972fd37c1e33b1e0f0ef0efd61a001e101e12030e030dee1fd6a2d,0xede001126330e1239fd6e20e12fd6a0200120010e1f32010e2b6e13fd32d3e20e3fd32f008801fd37d1e23fd6193e2783e08e41011b6003e2fd6a03e2fd0c98f,0xd6898ef4018e61108e22bb211fd6e302e20e120032f8dfd26d02bbbb2fc822bb24fd6e44fd546fd56f02e0bb2e100fd6e52b0b0002e0a11c20220e5bbe130031,0xb6bb2fc8002bbbb2fd2c2bbbbaac24a4fd547b40bbe1ae0c200ae4bbfc8bbb0faa47b074fd6e640bbe30e1bbe1b030e1c23b010e1bbe8fd22fbbe6fd309bbe,0x54e1fd4a3fd54840fd5704fd61b4040bbe9fd6d1c200b0bb00b00e120c2e6a02e2722fd5e520031e12fd6e7fa02f4b2fd54cfd5712e1fd68a2e1fd07cfd07cfd,0x6e81e1c8c814747bee42fd6e71e7aa6aab2e3ae2fa1ddaf25ae93fd6e901081b6001a00fd6ea220a2fd6eb2a0bb1e001183003110b6fd6e4beabefd2c3afa0af,0x4ba12fd6ec22fd54db4e0b2aafd6edae1b4e311ae1faabee1fd6eefd6effa0f4bf02a0fd6f0fd6f1fd6f2fd6f3afd37eb2fd6f4b26a01e1a8a3fd0cae1b431e1,0xa0ab6bee1b2bef12f12fd2c1fd2c4f121fd2fabefd306befd0cabefd330beabeb2e11fd3961e0fd45bfd4a5fd54e1fd0cafd5721fd5a8fd5a91a1fd638b211fd,0x67ab2fd0cafd0cafd685b2fd68baafd6a3fd6d2b4e31aa1fd090e1100bee22fd6f52e0bb12f0222fd6332208813fd6f61fd44bfd44c274721e32fd6ec1162e0b,0x22e1fd0ccfd0ccdd1e12e00bbe622aa2fd6f7221fd54fb402bbe02fd6672e1bb2e00e120052ae63002b6001bbef01fd37fbb2aa2fd6f8fd6f9272fd37eb2b25f,0xd55000fd5735fd61c00b2b2bbe1fd661bbbbfd667bbe6fd696bbe10e1200520e1a530e123bbe3210e1200bb211fd6fa2e10e120032fd675fd676bbe52bb2b2fd,0x6edb2fd551fd574b222fd66722bb22bb2e0020052b5b500220c2e61b412ddb423802e48e52828fd6dd8e328328e1288300fd6fb311fd6fc0220e318221008fd6,0xe50a0fd2c5a38fd6e8aadd380505828e128338e0ae70e1f3c0e070e870e010ef10f720e010e8b6e40ef201e10fd5520e2fd61d0ef01fd6fd010e2b6e10e61fd3,0x811e28fd5538e2fd61e8e101b6e0fd67b0e28ef101f3c1e201e10e11e10ea1e0fd3801e88ec01e88fd5548e801e00e28ee0e6fd3800e070e360e010efb110fd3,0x82001e10fd5550e81e00b60efe0fd6fe010b6e10e28e2fd1d7010b6e10e51e18fd5568ef500f540e070e8bb0e070ef90fd2440ef004e10fd5570ef41fd6fff54,0xfd700fd70100fd042fd042010e3fd2c6010ebfd702fd703fd704fd38300fd705f021e1fd5dbfd39f8ed01c7c71fd3a81e0fd45c8fd5588fd5598e8011fd67c,0xe28eb10ef51fd3690fd3840e270fd383002b5b520fd55a0ebb5e00fd66a0ef1010e0bb0efa0f730fb50e2fd2c70b50e7fd706fd7070fd3cab5b5fd45d8fd55b,0x8e50b5b5fd7080e260e08eabbef012f0211afa11e38fd55c8e5002bbef008ea118e710e11e0b0f741e14fd70940c0e70e1b030e1fd70a3b0bb0e1c0e3100c0e6,0x10e3fd30a0e0c0e21e1fd4a6fd55d10fd5761fd620fd62310fd6311011b60e2c0e1fd6d3b6e50e11f741e201e14bc491fd2c81e14bc4bc4c8c8bc1e101e0fd38,0x51e93b11e1081e0f021e001ef10fd5bf1e59fd0cdfd0cdfd6869fd68cc8c8fd6a4fd6d41e5f09e1c0ef0112019fd70b972fd3851e35fd56000fd5771fd621101,0xe101e120e2c0e1fd699c0c0001126530e123c0e32bb200120e110e1fab11fd0cefd0cffd0cefd0d0fd0d03b1e0b6e1fd33188fd0cefd0cf1fd38613b1e0fd70c,0xb11e1fd6221813b1e0b6e1fd0cffd68d88fd6a5fd6d531183e1b6e10e1f3d0e070e8fd2cb0e010ef40fd2010e3fd2cc0ef204e10b1e00efe0fd70df3d00ddfd7,0xe00fd048e10e1fd2cd0fd2fc00b1e08e600ddfd70ffd0d1fd387fd0d10fd710fa4dd1fd7111ddfd712ddb1e28ea0caf37f37fd3ccf37fd438f378b1e28e60fd,0x64e0fd67f008e0b108e3b1e08e90ef11fd36b0fd3880e270fd387002f37fd439f370b1e00e9fd64f0e0fd6800ef1010e0fd67e0efa0f550fb70e2fd2ce0fd2fd,0xe7fd713fd7140fd3cdfd3d3fd43afd45f8b1e08e30fd7150fd7160e260e08eafac0fd2030e22fd2cb00afd717002fd2cf0afd2fe0e72202fa4a7afd718272af,0xd3d4a2fd4608b1e08e3002fd719202fd67e2e10e28ef61]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=(((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa (LNa stop_l_8_0 stop_l_8_1) (LNa stop_l_8_2 stop_l_8_3)) (LNa (LNa stop_l_8_4 stop_l_8_5) (LNa stop_l_8_6 stop_l_8_7)))
def stop_x_8:=t16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8:374=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[yY,y1,y2,y4,y0,y5,y3],[yK,y1,y2,y4,y0,y5,y3],[y9,y1,y2,y4,y0,y5,y3],[yu,y1,y2,y4,y0,y5,y3],[y1p,y1,y2,y4,y0,y5,y3],[yh,y1,y2,y4,y0,y5,y3],[y1J,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y1o,y0,y5,y3],[yD,y1,y2,y4,y0,y5,y3],[y1,ym,y2,y4,y0,y5,y3],[y1,y2,y4,y0,y2d,y5,y3],[yo,y1,y2,y4,y0,y5,y3],[y1y,y1,y2,y4,y0,y5,y3],[y1,y6,y2,y4,y0,y5,y3],[y1,y6,y2,y4,y0,y3],[yr,y1,y2,y4,y0,y3],[y28,y1,y2,y4,y0,y5,y3],[y1,y7,y2,y4,y0,y5,y3],[y1,y2,y4,y0,y5,y3,ycx],[y1b,y1,y2,y4,y0,y5,y3],[y1O,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y0,yI,y5,y3],[yi,y1,y2,y4,y0,y5,y3],[y1D,y1,y2,y4,y0,y5,y3],[y1,y2,yc,y0,y5,y3],[y1,y2,y4,y0,y5,y3,y2Q],[y8,y1,y2,y4,y0,y5,y3],[y8,y1,y2,y0,y5,y3],[y1,y2,y4,yX,y0,y5,y3],[y27,y1,y2,y4,y0,y5,y3],[y1,y2,y4,yb,y0,y5,y3],[y1,y2,y4,y0,y5,y3,y1B],[yV,y1,y2,y4,y0,y5,y3],[yl,y1,y2,y4,y0,y5,y3],[y1,y2,y4,y0,yN,y5,y3],[yO,y1,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=374) (nx:=stop_x_8) (dH stop_P 2199 29 [0xb8fd004fd004b8e87f2c7e0b67e0b17e0d87e0f507e0f057ef91b8eaf10fd1bdfd009fd009fd1bef6ff39f2df14f26fd009f3afd0097e6b8e27e0b67e0f707e1,0xd8d87e1b1f517e0f057e0f157e9f1a7e5f1f7ef50b8eaf2ef3bf1ff1f1f161f171f20f1ff2ff1fb8b6b6f52f2c7e1f53f30b8e8f31b1fd00ce1f32b1faaf3cf7,0x2f05fd1d7f05f54f7377b8b8f1ab8e8b677b8e2f74b8e5fabf3d7b6f557facf567fd00cfad7fae7f577b8ecf75f58b6fd00cb6f76f77b6f78b6fb0f79fd00cf7,0xafd00cb8b6b8b6e07e0b6f3eb6e0b8e5b6e0d8b6e0b1b6e0f05b6e0f597e1b8e2b6e17b8eab6f5ab6e1f3ffb17fd00dfd1f07fd1f17fb27b8ecf7bb6e2f33b6e,0x1f40fd00df7cfd00de1b1e07e0b1bfbfb8e4b1e0b6b1e0bfe2b1b1f05b1e0bfef60b8e1f5b7f5c7d8b1e0d8d8f5d787b8eafb3bfe1f7d88f7e88bfbfb1b1b8f0,0x5f05fb4f507e1f04fd1feb8e5fb5f3cf04b6fb6b6f04fd201fd011b1bfe1f04b1b8e9f74b8e9f05b8e3fb77fd2037fd204fd2057bffd2067fd207fb97f05fd20,0x97b8eafbafbbbfbff7ffd20df05f05fd20e8e3b8f05e07e0f05fbcf05e1b8fbdb8e3f05e0b6f05e0fbef05e0bfe0f05b1b8ef20f05e1b8e3fd2127fd21378fd2,0x148e2f808e1b8eaf058e9b8efe07ef30b87b8e2fd216b8e6fd2177fbf7e0b67e1b1fd2197e1bfd87e1fc0fc17e1f05fd21c77f811fd0121fc21fc31f82fd012f,0xc4fd012b8e9776f836e0b66e0b16e0bf6e0fd2236e0f056e7b8ee7e0b86edfd2246e9fd225fd226fd014fd014fd227fd228fd229fd22af84fd22cfd014fd22df,0xd014fd22ef2c771fd22f7e367c5c5fabf3dc5b6f5a7f5b7cd7fb77fd2127b6e0661fd230fc7f831b87e0fd232b11bfcdcd1b1fc8fd2341f05f86f051f436e3b6,0xe077f87f887cdf5e7fc97fd23b76b6b6fd23c6cdcdfd23d6fd23efd23f6fd240f89fcab6cdb6fd243b6fd244b6fd245cdfd246cd7ef01b6e37e9b6e2b87e26e7,0xfd2476b6e9b1fd2487e1bfd87e0fd2497e0f0577fd24afd017fd24bfd017b6e1b8b877b6b6fd24cfd24db6b6fd24eb6e1fd24ffd250b6e1b8b87e0b6e0bfb6e0,0xb1b6e0f05b6e0fd2517e167bdbdb6f55b6e1f5c7d67fd2037fd21376e1b6e27b6fd252fd2537d6fd2547fd2557f8b7b6e16d6d6f8c6fd258fd2596fd25afd25b,0xb6e5fd25cd6fd25dd67ec6fd25e6e2b877fd24e7e1bfd87e1b1fd25f7e1f05fd2607e1fd261fd2627efc0b67e76eafd263fcbb6f08b6fccb6fcdb6fd267f08fd,0x268f08b1e07b1b8b1fd269b1fd26ab1b17e167b9b9facb9f3fb9bfb1b17bfd8d87fd204787bfe066b1fd26bb1e0b8b1e0b6b1e0f8db1e3f05b1e0fd26d6e1f87,0x6fd2526e0bfbfd8e17fd26efce787fd2706fcf6fd27266bfd8e1b16f8e88fd274fd275b1e0d8e1b1fd27688fd2778b1b1d8d8b1b1d8b17fd278fd279f8f7e267,0xb9b9f56b9fb1b9fd205b9fd214b9d8e06f90b16b1fd27cb1fd27db1fd27eb1fd27f6e1f886fd2536f91fd2816fd2826fd2836fd2846fd2856fd286fd2876fd28,0x8fd289f92fd28bfd28cfd28dbfe1d8d8fd28ed8e97e167f4ff4ffadf4ffd1f0f4ffd206f4f876e1f5e6fd2546fd28f6876f606fd2916fd29288f93fd294fd295,0x88fd2967eb6e5b67e0fd29777b1fd28eb1e0f057e0fd2987ef01b17fd2997e16eafd29ab1e1fd29b881b1e1f34f5077f94fd29e7e367c9c9faec9fd1f1c9f5dc,0x987fd207fb978f8078e066fd29ff95fd2a1fd22366fd2a2fd234fd2a3b6fd2a4b6fd2a5f44f45b18e1f46b17e06e1fc96fd2556fd26ef91fcefd28168fd28f7f,0xd299778e0776fd2a96f61688fd2ab66fd2acf96886f62f97f9888fd2b1fd2b28fd2b38fd2b4fd2b58e17efa18e3776ea88b87b87e266fd2b68e6fd2b78e2b68e,0x4fd2b88e4d878e27e08fd2b988fd2ba8e1fd2bbfd2bc8e1b8b88e0b68e0fd2bd8e87e167fd01efd01ef57fd01efb2fd01e8e2fd2098e16e1fd23b6f8b68fd282,0x8e6786fd2be6fd2bf68e168fd2c08ebfd2c18e17eb6e5b67e0fd2c27e18d87e1b1fd2c377fd2ba7efc0fd270fd2837e886eafd2c4fd2c5881fd2c61818e1b8ed,0xb6fd2c7b6e27b8ebfd224b8b6e2fd2c8b6e27fcffd2846f4ef606fd2a96fd2be6e0b8e1b6b6b8b6b8e6fd2c9b8e0b6e5fd2cab6b6b1b6e08b6e0fd2cbb6e08b6,0xb6fd2ccf4efd2cdf4eb8e5fd2cef836e1fd2cffd2d0b8b6b6b8e0fd2d1b1f0ee1fd2d2b1fd2d3fd2d4fd2d58fd2d68fd2d7fd2d8b8ef80fd216b8e0fd23c6b66,0xfd272fd2856f0efd2916f616fd2bf6e0b8b6b6b8e8f9af48b6f0eb6f63b6fd2dcfd2ddfd2deb6fd2dff0efd2e0f0eb8e5b1e0766b1fd2e1b1b1b8b1e0b6b1e0f,0xd2e2b1e38e0b1fd2e3b8ef60fd23d6f8c6b1e1d8d8fd2ab6866b8e388b8e4fd2e4b1e1fd2e588fd2e688d8d8b1b1b8ef60fd23e6fd2586f8efd28668fd2926fd,0x2acf9668fd2c066b8eafd2e7f9b88f64f6588fd2eb8e1b8efe0fd23f6fd25968fd2878e6fd2ec8e27b8eb88b88fd2e78e6fd2ed8e2b68ecb8e5fd2eefd2236e1,0xf0ffd2eff0f88fd2f0fd2d4f0fb6f9cb6f0ffd2f2fd022b18e1f0fb1b8efc0fd217b8fd225b8b8fd2406fd25a6fd274fd28868f936f626866b8b8fd2c9b8e0f9,0xab8e08e0b8fd2e4b8e288b8b8fd2f388f9dfd2f588fd2f68e1fd2f7b8b8fd2f8fd2f9fd2fafd2fbfd2fcfd2fdfd2fefd2fffd300fd30188fd302b8e0f10b8f2e,0xb8f75b8f7bb8fb3b88b8fbab88b8f89fd247fd25bfd263fd275fd28988fd294fd29af9788fd2c4fd30388fd304fd30588fd3068e1fd1bdbff3bbffd023bfcfcf,0xb1e0b8b1fd307b1b1f58b6b6bfe2fbbbf8bffd023f81fd226fd023b1e07b1fd308b1b1fcab6b6fcbb1e1d8d8f9888fd2c5b1e0fd309b1b8b1b1fd023b6b6f48b,0x1e1fd023f9b88fd2f3fd3038e0b6e0b1e08e0b1fd30ab1b68e0b6b6fd30bb68b688d8d8b1e2b8b6e0fd30cb6e07b6e0fd30db6e0f66b6e0b88e0b6b6b1e18e0b,0x6fd30ffd1bebf1bffd025bfdedeb6e1b1e1f7f88bffd0251fd2271e2b1e1d8d8fd2b1881b6e1b1e1fd025f6488f9dfd304b6e38b6e18e1f6ffd027f16fd027fd,0x28fd027bbbbfd310f3cbbbbfd311fd312bbbbf76f77bbb6f33fd027f7dfd0278fd027fd20dfd0278fd027fd028fc2fd228fd028fd313fd234fd3147fd315fd3,0x16fd3177fd243b6b6fccfd276f9288fd295fd29bfd2b288fd2c6fd028fd028fd318fd319fd028fd028fd31afd2d4fd028b6b6f63fd02888fd2e5fd028f6588fd,0x2f5fd3058e0fd31bb18e1fd31cb1b6e0fd30bb68b6e08e0b6b68e1f3911f04f0ff04fd02afd02ab6e18e6f9e8fd31e8e2b88b8f0f1fd2291e28fd28b8e2fd2b3,0x8e2fd31f8e27b6e2fd2dc8e8b88b88e2fd3208fd3218e2b68e3b6b68ef00b88e0fd3228e078e0fd3238e1fd324fd3258e1b8b888fd3268e8f2df04f17f04f0ff,0x4fd02bfd02bf78fd02bb6f048e5f0ffc3fd22af0ffd244b6b6fcd8fd28c8e5f0fb6fd2cab6fd2ddfd2de8ef10b68e2b6e0b8b6e0fd327b6e07b6e0fd328b6e0,0xf9fb6e0b88e0b6e18d888b6b6b1fd32ab6b6fd326f1411fd02cfd02dfd02cc0c0b6fb0b6e1f7e88fd02cfd20efd02c8fd02cfd02d1f841e2fd277fd28d18fd29,0x61fd2b4fd2b518fd2c11b6e1fd02d88fd2e6fd02dfd2eb88fd2f6fd306b6e78e2f26bff20bffd022bffd02ffd02ff79fd02ff40fd02f8b1b1b88e0b88e5fd022,0xf82fd22cfd022fd245fd24afd25cfd2678b1b178e078b1e08e3fd022fd2ccfd022fd2dffd022b88e2b1e28e4b1b18e1b68ef60b88e0fd32b8e078e0fd32c8e1f,0xd32dfd32e8e1b8b88e0b68e0fd32f8e3f3abff2fbff0fbffd030fd030f7afd030f7cfd0308b1e08e3f0ffc4fd22df0ffd246fd24bfd25dfd2688b1e08e3f0ffd,0x2cdf0ffd2e0f0f8e1b18e4b1e08ea]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:36=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y1,y2,y4,y0,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=36) (nx:=stop_x_9) (dH stop_P 64 54 [0xf2cfd000f50fd000fd001fd000b8b8f10b8fd1bdb8fd1beb8d8b8f6fb8f39b8b8f2df14b8f26f3af70f51f15f1ad8d8f2ef3bf16f17f20f2fb8f52b8f53b8d8d,0x8f30b8f31f32b8faaf3cf72d8d8fd1d7f54f73f74fabf3dd8f55d8]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 16351702650415000064
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [12, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 34) (p1 := 42) (p2 := 43) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130496__k13

theorem PEqualNP.Outside.V_meta_130496__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16351702650415000064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16351702650415000064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130496__k13.upper, PEqualNP.Outside.V_meta_130496__k13.lower⟩
