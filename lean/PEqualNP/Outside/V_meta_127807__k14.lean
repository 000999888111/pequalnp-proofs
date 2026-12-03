import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127807__k14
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
def y1:=0xf0f0f0f0f0f0f0f0
def y2:=0xff00ff00ff00ff00
def y3:=0xcccccccccccccccc
def y4:=0xffff0000ffff0000
def y5:=0xff000000ff000000
def y6:=0x8888888888888888
def y7:=0xc0c0c0c0c0c0c0c0
def y8:=0xf0f00000f0f00000
def y9:=0xcccccc00cccccc
def ya:=0xffaaaaaaffaaaaaa
def yb:=0xaaaa0000aaaa
def yc:=0xaa00aa00aa00aa00
def yd:=0xcc00cc00cc00cc
def ye:=0x4444444444444444
def yf:=0xaaaaaa00aaaaaa
def yg:=0xf000f000f000f000
def yh:=0x5050505050505050
def yi:=0xaa00aa00aa00aa
def yj:=0xc8c8c8c8c8c8c8c8
def yk:=0xaaaa0000aaaa0000
def yl:=0xcccc0000cccc
def ym:=0xf0f00000f0f0000
def yn:=0xff000000ff00
def yo:=0xcccc0000cccc0000
def yp:=0xcc00cc00cc00cc00
def yq:=0xfafafafafafafafa
def yr:=0xf0f05050f0f05050
def yt:=0xf0f0f000f0f0f0
def yu:=0xf000f000f000f00
def yv:=0xf0000000f0000000
def yw:=0xa0a0a0a0a0a0a0a0
def yx:=0x5500550055005500
def yy:=0xeaeaeaeaeaeaeaea
def yz:=0xc0c0c0c0c0c0c0c
def yA:=0xff000000ff0000
def yB:=0xaa22aa22aa22aa22
def yC:=0xccc0ccc0ccc0ccc
def yD:=0xfff0f0f0fff0f0f0
def yE:=0xff00aa00ff00aa00
def yF:=0x5555000055550000
def yG:=0xf0000000f000000
def yH:=0xfff00000fff0000
def yI:=0xc0ccccc0c0ccccc
def yJ:=0xa0a0a0a0a0a0a0a
def yK:=0xcccc4444cccc4444
def yL:=0xffaa0000ffaa0000
def yM:=0x2222aaaa2222aaaa
def yN:=0xffffaaaaffffaaaa
def yO:=0xfaaafaaafaaafaaa
def yP:=0xccccccc0ccccccc
def yQ:=0xf0f00000f0f0
def yR:=0x44cc44cc44cc44cc
def yS:=0xffaaffaaffaaffaa
def yT:=0xf000ff00f000ff00
def yU:=0xff505050ff505050
def yV:=0xa0aaaaa0a0aaaaa
def yW:=0xaaa0aaa0aaa0aaa
def yX:=0x4444cccc4444cccc
def yY:=0xafaf0000afaf0000
def yZ:=0xfff00000fff00000
def y10:=0xcccc00cccccc00cc
def y11:=0xfafaaaaafafaaaaa
def y12:=0xcc000000cc000000
def y13:=0xfaaaaaaafaaaaaaa
def y14:=0xcc888888cc888888
def y15:=0x7070707070707070
def y16:=0xf00ff000f00ff00
def y17:=0x88cc88cc88cc88cc
def y18:=0x8c8c8c8c8c8c8c8c
def y19:=0xf000f000f000f0
def y1a:=0xffc0c0c0ffc0c0c0
def y1b:=0x22aa22aa22aa22aa
def y1c:=0xaf00af00af00af00
def y1d:=0xfff0fff0fff0fff0
def y1e:=0x8800880088008800
def y1f:=0xaa000000aa000000
def y1g:=0x2a2a2a2a2a2a2a2a
def y1h:=0xf0303030f0303030
def y1i:=0xc0c0ccccc0c0cccc
def y1j:=0x5500ff005500ff00
def y1k:=0x8888cccc8888cccc
def y1l:=0xfa00fa00fa00fa00
def y1m:=0xccc0c0c0ccc0c0c0
def y1n:=0xf0f03030f0f03030
def y1o:=0x88cccccc88cccccc
def y1p:=0xaaaa2222aaaa2222
def y1q:=0x8888000088880000
def y1r:=0xeeeeaaaaeeeeaaaa
def y1s:=0x50f050f050f050f0
def y1t:=0xc0c0c000c0c0c0
def y1u:=0xffaa00aaffaa00aa
def y1v:=0xffffff00ffffff00
def y1w:=0xaaaa00aaaaaa00aa
def y1x:=0xf050f050f050f050
def y1y:=0xc0ccc0ccc0ccc0cc
def y1z:=0xf5f50000f5f50000
def y1A:=0x88888800888888
def y1B:=0xcc44cc00cc44cc
def y1C:=0xf8f8f8f8f8f8f8f8
def y1D:=0x5500000055000000
def y1E:=0xaa00aaaaaa00aaaa
def y1F:=0x55ff000055ff0000
def y1G:=0xff50ff50ff50ff50
def y1H:=0xeaeaea00eaeaea
def y1I:=0xff888888ff888888
def y1J:=0xcc444444cc444444
def y1K:=0xaa222222aa222222
def y1L:=0xff0f0000ff0f0000
def y1M:=0xaaeeeeeeaaeeeeee
def y1N:=0xccc00cc0ccc00cc
def y1O:=0x5050f0f05050f0f0
def y1P:=0xeeaaeeaaeeaaeeaa
def y1Q:=0x4c4c4c4c4c4c4c4c
def y1R:=0xafafaaaaafafaaaa
def y1S:=0xf500f500f500f500
def y1T:=0xf0aaaaa0f0aaaaa
def y1U:=0x5550505055505050
def y1V:=0xf888f888f888f888
def y1W:=0x44cccc0044cccc
def y1X:=0xff444444ff444444
def y1Y:=0xff00aaaaff00aaaa
def y1Z:=0xfafa0000fafa0000
def y20:=0xffff5050ffff5050
def y21:=0xf0f0fafaf0f0fafa
def y22:=0xff550000ff550000
def y23:=0xff330000ff330000
def y24:=0xff00f000ff00f000
def y25:=0xfffff0f0fffff0f0
def y26:=0xaaeeaaeeaaeeaaee
def y27:=0xfaaaaaa0faaaaaa
def y28:=0xfaa00aa0faa00aa
def y29:=0x4040cccc4040cccc
def y2a:=0xf0ff0000f0ff0000
def y2b:=0x44444400444444
def y2c:=0xcc44cc44cc44cc44
def y2d:=0xff22aa22ff22aa22
def y2e:=0x5a5a5a5a5a5a5a5a
def y2f:=0xfa50fa50fa50fa50
def y2g:=0xf000f0f0f000f0f0
def y2h:=0xf0f000f0f0f000f0
def y2i:=0xcc00cccccc00cccc
def y2j:=0xf000faaaf000faaa
def y2k:=0xaaaaaaa0aaaaaaa
def y2l:=0xc000ccccc000cccc
def y2m:=0xf0505050f0505050
def y2n:=0x5f5f00005f5f0000
def y2o:=0x3300ff003300ff00
def y2p:=0xaaff0000aaff0000
def y2q:=0xaa00ff00aa00ff00
def y2r:=0xc0c00000c0c00000
def y2s:=0x33ff000033ff0000
def y2t:=0x5f005f005f005f00
def y2u:=0xf0a0f0a0f0a0f0a0
def y2v:=0xccc0ccc0ccc0ccc0
def y2w:=0xafaaafaaafaaafaa
def y2x:=0xafaaaaaaafaaaaaa
def y2y:=0x55aa55aa55aa55aa
def y2z:=0x5555aaaa5555aaaa
def y2A:=0xaaaaeeeeaaaaeeee
def y2B:=0x55aaaaaa55aaaaaa
def y2C:=0x88008800880088
def y2D:=0x888800008888
def y2E:=0xf8f0f8f0f8f0f8f0
def y2F:=0x30f030f030f030f0
def y2G:=0xf0f0f000f0f0f000
def y2H:=0xffaa0000ffaa
def y2I:=0xff00aa00ff00aa
def y2J:=0xcccc8888cccc8888
def y2K:=0xfff0aaa0fff0aaa
def y2L:=0xf030f030f030f030
def y2M:=0xff000f00ff000f00
def y2N:=0xff003300ff003300
def y2O:=0xff005500ff005500
def y2P:=0xf00aaaa0f00aaaa
def y2Q:=0x8f8f00008f8f0000
def y2R:=0xc0ccccccc0cccccc
def y2S:=0xff880000ff880000
def y2T:=0xff008800ff008800
def y2U:=0xfffff000fffff000
def y2V:=0x4040404040404040
def y2W:=0xc0c8c8c0c0c8c8c
def y2X:=0xffa0a0a0ffa0a0a0
def y2Y:=0x4cc04cc04cc04cc
def y2Z:=0x2a2aaaaa2a2aaaaa
def y30:=0x70f070f070f070f0
def y31:=0x7700770077007700
def y32:=0x7777000077770000
def y33:=0xa0a00000a0a00000
def y34:=0x3030f0f03030f0f0
def y35:=0xa0f0a0f0a0f0a0f0
def y36:=0xf8888888f8888888
def y37:=0x5500aaaa5500aaaa
def y38:=0xf000aaaaf000aaaa
def y39:=0x8f008f008f008f00
def y3a:=0xc800c800c800c8
def y3b:=0xfa32fa32fa32fa32
def y3c:=0xf00af000f00af00
def y3d:=0xaf000000af000000
def y3e:=0x5000ff005000ff00
def y3f:=0xff00f0f0ff00f0f0
def y3g:=0x4c4ccccc4c4ccccc
def y3h:=0xf0a0a0a0f0a0a0a0
def y3i:=0xa2a2a2a2a2a2a2a2
def y3j:=0xf000fcccf000fccc
def y3k:=0xc888c888c888c888
def y3l:=0xccccc0c0ccccc0c0
def y3m:=0xa0a0aaaaa0a0aaaa
def y3n:=0xaeaeaeaeaeaeaeae
def y3o:=0xc000c000c000c000
def y3p:=0xf300f300f300f300
def y3q:=0x3f003f003f003f00
def y3r:=0xf3f30000f3f30000
def y3s:=0xeeeeeeeeeeeeeeee
def y3t:=0xfa00fa00fa00fa
def y3u:=0x5550555055505550
def y3v:=0xfcf0fcf0fcf0fcf0
def y3w:=0xfa22aa22fa22aa22
def y3x:=0xc0eaeaeac0eaeaea
def y3y:=0xfc0c0c00fc0c0c0
def y3z:=0xfaf0fa50faf0fa50
def y3A:=0xf800f800f800f800
def y3B:=0xf8f80000f8f80000
def y3C:=0xff707070ff707070
def y3D:=0xff2a2a2aff2a2a2a
def y3E:=0xf8f88888f8f88888
def y3F:=0x7770707077707070
def y3G:=0x808cccc0808cccc
def y3H:=0xcc404040cc404040
def y3I:=0xfff05050fff05050
def y3J:=0x55aa00aa55aa00aa
def y3K:=0x88cc00cc88cc00cc
def y3L:=0x44cccccc44cccccc
def y3M:=0x888888808888888
def y3N:=0x444444404444444
def y3O:=0xc8888888c8888888
def y3P:=0x888088808880888
def y3Q:=0xc0cccc00c0cccc
def y3R:=0xf0fcfcfcf0fcfcfc
def y3S:=0xfafa5050fafa5050
def y3T:=0x404cccc0404cccc
def y3U:=0x5050ff505050ff50
def y3V:=0xeac0eac0eac0eac0
def y3W:=0xfaf00aa0faf00aa
def y3X:=0xaaa00aa0aaa00aa
def y3Y:=0xeaaaeaaaeaaaeaaa
def y3Z:=0x22aaaaaa22aaaaaa
def y40:=0xeaeaaaaaeaeaaaaa
def y41:=0xa000aaaaa000aaaa
def y42:=0xc444c444c444c444
def y43:=0xc8c88888c8c88888
def y44:=0xfff0ff00fff0ff00
def y45:=0xb0b0b0b0b0b0b0b0
def y46:=0x8080808080808080
def y47:=0xbb00bb00bb00bb00
def y48:=0xbbbb0000bbbb0000
def y49:=0xa0aaa0aaa0aaa0aa
def y4a:=0xaaaaffaaaaaaffaa
def y4b:=0xcc88cc88cc88cc88
def y4c:=0x3f3f00003f3f0000
def y4d:=0xaaffaaaaaaffaaaa
def y4e:=0xeeaaaaaaeeaaaaaa
def y4f:=0xf0a0f0a0f0a0f0a
def y4g:=0xf5f0f5f0f5f0f5f0
def y4h:=0x88cc444488cc4444
def y4i:=0xf0cc00ccf0cc00cc
def y4j:=0xfcc00cc0fcc00cc
def y4k:=0xfaf2aa22faf2aa22
def y4l:=0xd8d8d8d8d8d8d8d8
def y4m:=0x8888008888880088
def y4n:=0xff0f0f00ff0f0f0
def y4o:=0xff404040ff404040
def y4p:=0xffaa2222ffaa2222
def y4q:=0xccc4ccc0ccc4ccc
def y4r:=0xa222aa22a222aa22
def y4s:=0xffcc00ccffcc00cc
def y4t:=0x8800cccc8800cccc
def y4u:=0xfaaa3222faaa3222
def y4v:=0x888c8c8c888c8c8c
def y4w:=0x8844444488444444
def y4x:=0xf0f07070f0f07070
def y4y:=0x40cc40cc40cc40cc
def y4z:=0x8f8f88888f8f8888
def y4A:=0x7700000077000000
def y4B:=0xc8c0c8c0c8c0c8c
def y4C:=0xf0f04040f0f04040
def y4D:=0xf444f444f444f444
def y4E:=0x444044404440444
def y4F:=0xc840c840c840c840
def y4G:=0xc8c84040c8c84040
def y4H:=0xc8c80000c8c8
def y4I:=0x8cc08cc08cc08cc
def y4J:=0xf5000000f5000000
def y4K:=0xff0a0a0aff0a0a0a
def y4L:=0x8c8c8c008c8c8c
def y4M:=0xdcdc5050dcdc5050
def y4N:=0x5050dcdc5050dcdc
def y4O:=0xc8c0c8c0c8c0c8c0
def y4P:=0xc8c8c0c0c8c8c0c0
def y4Q:=0xeaeac0c0eaeac0c0
def y4R:=0xccc08880ccc0888
def y4S:=0xf030b030f030b030
def y4T:=0xccc04440ccc0444
def y4U:=0xfcf00cc0fcf00cc
def y4V:=0xafffaaaaafffaaaa
def y4W:=0xc4c44444c4c44444
def y4X:=0xc0c0c000c0c0c
def y4Y:=0xc4c4c4c4c4c4c4c4
def y4Z:=0xfff00000fff0
def y50:=0x808888808088888
def y51:=0x4ccc4ccc4ccc4ccc
def y52:=0xc800c800c800c800
def y53:=0xc8c80000c8c80000
def y54:=0x8c8c00008c8c0000
def y55:=0xaaaaaa00aaaaaa00
def y56:=0xfaf0faf0faf0faf0
def y57:=0xa000a000a000a000
def y58:=0xffffaa00ffffaa00
def y59:=0xf0f0a0a0f0f0a0a0
def y5a:=0xcc880000cc880000
def y5b:=0xfafaf0f0fafaf0f0
def y5c:=0xffaaff00ffaaff00
def y5d:=0xcc008800cc008800
def y5e:=0xa0a0f0f0a0a0f0f0
def y5f:=0x2aaa2aaa2aaa2aaa
def y5g:=0xcc000000cc00
def y5h:=0x4400440044004400
def y5i:=0xffffcc00ffffcc00
def y5j:=0x5555505055555050
def y5k:=0xcc000000cc0000
def y5l:=0x4444000044440000
def y5m:=0xc0c00000c0c0000
def y5n:=0xffccff00ffccff00
def y5o:=0xccc00000ccc00000
def y5p:=0xaaaaa000aaaaa
def y5q:=0xccccc000ccccc
def y5r:=0xe0e0e0e0e0e0e0e0
def y5s:=0xfc00fc00fc00fc00
def y5t:=0xf0c0f0c0f0c0f0c0
def y5u:=0x2222222222222222
def y5v:=0x3030303030303030
def y5w:=0xff0cff0cff0cff0c
def y5x:=0xffc0ffc0ffc0ffc0
def y5y:=0xf8880088f8880088
def y5z:=0xf8000000f8000000
def y5A:=0x7ff000007ff0000
def y5B:=0x700ff000700ff00
def y5C:=0x8f0000008f000000
def y5D:=0x7000ff007000ff00
def y5E:=0xfa323232fa323232
def y5F:=0x888008808880088
def y5G:=0x8f8888888f888888
def y5H:=0xfffffa32fffffa32
def y5I:=0x40c44cc040c44cc
def y5J:=0xfaf0ba30faf0ba30
def y5K:=0xf0aa00aaf0aa00aa
def y5L:=0xf0a00aa0f0a00aa
def y5M:=0xa222a222a222a222
def y5N:=0xfa32aa22fa32aa22
def y5O:=0xcc00c0c0cc00c0c0
def y5P:=0xaf23aa22af23aa22
def y5Q:=0xaaaceee0aaaceee
def y5R:=0x4488888844888888
def y5S:=0xd8d85050d8d85050
def y5T:=0xfa000000fa000000
def y5U:=0x5ff000005ff0000
def y5V:=0x500ff000500ff00
def y5W:=0xfafafa00fafafa
def y5X:=0xccc0cc00ccc0cc
def y5Y:=0xc0c0ccc0c0c0ccc
def y5Z:=0x48c048c048c048c
def y60:=0x4040c8c84040c8c8
def y61:=0xc8c8c800c8c8c8
def y62:=0xc8c800c8c8c800c8
def y63:=0xc800c8c8c800c8c8
def y64:=0xffc8ffc8ffc8ffc8
def y65:=0xfafa3232fafa3232
def y66:=0xfa505050fa505050
def y67:=0x8cccccc08cccccc
def y68:=0xa0acece0a0acece
def y69:=0xcccc4040cccc4040
def y6a:=0x8c8c008c8c8c008c
def y6b:=0x8ccc8ccc8ccc8ccc
def y6c:=0xafff0000afff0000
def y6d:=0xff005000ff005000
def y6e:=0xff500000ff500000
def y6f:=0xdc50dc50dc50dc50
def y6g:=0x50dc50dc50dc50dc
def y6h:=0x50ff505050ff5050
def y6i:=0xaf0f0000af0f0000
def y6j:=0xaa00eeccaa00eecc
def y6k:=0xfaf0aa00faf0aa00
def y6l:=0xc4c0c4c0c4c0c4c
def y6m:=0xf0fa00aaf0fa00aa
def y6n:=0xc8c00880c8c0088
def y6o:=0xcc880088cc880088
def y6p:=0xaaee00ccaaee00cc
def y6q:=0xf000a000f000a000
def y6r:=0xff33aa22ff33aa22
def y6s:=0xcc444400cc4444
def y6t:=0xfff0ff50fff0ff50
def y6u:=0xc0c0eaeac0c0eaea
def y6v:=0xeaea00eaeaea00ea
def y6w:=0xc0c0ffc0c0c0ffc0
def y6x:=0x2222aa222222aa22
def y6y:=0xfcf0cc00fcf0cc00
def y6z:=0xf0fc00ccf0fc00cc
def y6A:=0x8888c8c88888c8c8
def y6B:=0xaf00aa00af00aa00
def y6C:=0xfaaaf222faaaf222
def y6D:=0x88c888c888c888c8
def y6E:=0xafaa0000afaa0000
def y6F:=0xfaaa0000faaa
def y6G:=0xffff0aaaffff0aaa
def y6H:=0xc0cc00ccc0cc00cc
def y6I:=0x8c8c88888c8c8888
def y6J:=0x808080808080808
def y6K:=0xff88ff88ff88ff88
def y6L:=0xffff8888ffff8888
def y6M:=0xf4f44444f4f44444
def y6N:=0x404444404044444
def y6O:=0xffa00000ffa00000
def y6P:=0x3700370037003700
def y6Q:=0x3737000037370000
def y6R:=0x5000500050005000
def y6S:=0x40c040c040c040c0
def y6T:=0xa000a000a000a00
def y6U:=0xaa000000aa00
def y6V:=0x4040c0c04040c0c0
def y6W:=0xa0a00000a0a0000
def y6X:=0xaa000000aa0000
def y6Y:=0xaaa00000aaa00000
def y6Z:=0xcc0ccc0ccc0ccc0c
def y70:=0xea00ea00ea00ea00
def y71:=0xeaea0000eaea0000
def y72:=0xd500d500d500d500
def y73:=0xd5d50000d5d50000
def y74:=0xffc00000ffc00000
def y75:=0xc000ff00c000ff00
def y76:=0x8aa08aa08aa08aa
def y77:=0x808aaaa0808aaaa
def y78:=0xc000c000c000c00
def y79:=0xcc00c000cc00c000
def y7a:=0xc000cc00c000cc00
def y7b:=0x88aaaa0088aaaa
def y7c:=0xaaaafafaaaaafafa
def y7d:=0xd0d05050d0d05050
def y7e:=0xfcfcf0f0fcfcf0f0
def y7f:=0xaaeeaaaaaaeeaaaa
def y7g:=0xccc00000ccc0000
def y7h:=0xaa88aa00aa88aa
def y7i:=0xaafaaafaaafaaafa
def y7j:=0xfffaaaaafffaaaaa
def y7k:=0xa0aaaa00a0aaaa
def y7l:=0xa00aaaa0a00aaaa
def y7m:=0xaa0aaa00aa0aaa
def y7n:=0xcc0ccc00cc0ccc
def y7o:=0xaaaa0a0aaaaa0a0a
def y7p:=0xcccc0c0ccccc0c0c
def y7q:=0x10f010f010f010f0
def y7r:=0xeee0eee0eee0eee
def y7s:=0xee00ee00ee00ee00
def y7t:=0xdd00dd00dd00dd00
def y7u:=0xecececececececec
def y7v:=0x3232323232323232
def y7w:=0xeecceecceecceecc
def y7x:=0xfc00fc00fc00fc
def y7y:=0xf0c0f0c0f0c0f0c
def y7z:=0xfcccfcccfcccfccc
def y7A:=0xcfcccfcccfcccfcc
def y7B:=0xfcfcfcfcfcfcfcfc
def y7C:=0xffccffccffccffcc
def y7D:=0x3300330033003300
def y7E:=0xfffafffafffafffa
def y7F:=0x500050005000500
def y7G:=0xf0fcf0fcf0fcf0fc
def y7H:=0xcf00cf00cf00cf00
def y7I:=0xff0a00aaff0a00aa
def y7J:=0xf8303030f8303030
def y7K:=0xea62ea62ea62ea62
def y7L:=0x6262eaea6262eaea
def y7M:=0xeaea6262eaea6262
def y7N:=0xd8d8d800d8d8d8
def y7O:=0xf0888880f088888
def y7P:=0xf8888880f888888
def y7Q:=0xf8b8b8b8f8b8b8b8
def y7R:=0xf0f44444f0f44444
def y7S:=0xf0444444f0444444
def y7T:=0x48cc48cc48cc48cc
def y7U:=0x4848cccc4848cccc
def y7V:=0xff5a5a5aff5a5a5a
def y7W:=0xf08ffc80f08ffc8
def y7X:=0xc8eaeaeac8eaeaea
def y7Y:=0xc8404040c8404040
def y7Z:=0x4488008844880088
def y80:=0x50a55aa050a55aa
def y81:=0x8844cc448844cc44
def y82:=0x88cc44cc88cc44cc
def y83:=0xf0ff5000f0ff50
def y84:=0xf5f05050f5f05050
def y85:=0xf030babaf030baba
def y86:=0xf00c0c00f00c0c0
def y87:=0x5588008855880088
def y88:=0xaf22aa22af22aa22
def y89:=0xf0c00cc0f0c00cc
def y8a:=0x5550d0d05550d0d0
def y8b:=0xf0a8a8a0f0a8a8a
def y8c:=0xa00aa000a00aa
def y8d:=0x5588888855888888
def y8e:=0xf8a8a8a0f8a8a8a
def y8f:=0x55d0d0d055d0d0d0
def y8g:=0xaa666666aa666666
def y8h:=0xf0747474f0747474
def y8i:=0xaa2e2e2eaa2e2e2e
def y8j:=0xf03c3c3cf03c3c3c
def y8k:=0x7878787878787878
def y8l:=0xff808080ff808080
def y8m:=0xf870f870f870f870
def y8n:=0xf8f87070f8f87070
def y8o:=0xf8f8f800f8f8f8
def y8p:=0x7070ff707070ff70
def y8q:=0x7788778877887788
def y8r:=0xd850d850d850d850
def y8s:=0x7777888877778888
def y8t:=0xf8f8d8d8f8f8d8d8
def y8u:=0xdd888888dd888888
def y8v:=0x4040ff404040ff40
def y8w:=0xffb0b0b0ffb0b0b0
def y8x:=0xf444ff44f444ff44
def y8y:=0x4c4c4c004c4c4c
def y8z:=0x5a5afafa5a5afafa
def y8A:=0xa500a500a500a500
def y8B:=0xa5a50000a5a50000
def y8C:=0xcc808080cc808080
def y8D:=0x40c840c840c840c8
def y8E:=0x4048c8c04048c8c
def y8F:=0xffc80000ffc80000
def y8G:=0xffc80000ffc8
def y8H:=0xff00c800ff00c800
def y8I:=0xff00c800ff00c8
def y8J:=0xf8f8c8c8f8f8c8c8
def y8K:=0x808c8c80808c8c8
def y8L:=0xfa320000fa32
def y8M:=0xfafe00ccfafe00cc
def y8N:=0xfa00feccfa00fecc
def y8O:=0x4cccccc04cccccc
def y8P:=0xc800ccccc800cccc
def y8Q:=0xc8cc00ccc8cc00cc
def y8R:=0x40404cc040404cc
def y8S:=0xc4c4c400c4c4c4
def y8T:=0xacecece0acecece
def y8U:=0x4000cccc4000cccc
def y8V:=0x5000dccc5000dccc
def y8W:=0x40cccccc40cccccc
def y8X:=0x8ccc00cc8ccc00cc
def y8Y:=0xafef00ccafef00cc
def y8Z:=0xdc505050dc505050
def y90:=0xff735050ff735050
def y91:=0x7350ff507350ff50
def y92:=0xff507350ff507350
def y93:=0x50dcdcdc50dcdcdc
def y94:=0x4040cc404040cc40
def y95:=0x40c044cc40c044cc
def y96:=0x5af05af05af05af0
def y97:=0x40c0cccc40c0cccc
def y98:=0x55ffaa0055ffaa00
def y99:=0x50a050a050a050a0
def y9a:=0x55aa000055aa0000
def y9b:=0x4ccc44cc4ccc44cc
def y9c:=0xc4ccccc0c4ccccc
def y9d:=0xc040cc44c040cc44
def y9e:=0x44cc440044cc44
def y9f:=0xf050fcdcf050fcdc
def y9g:=0xc040ccccc040cccc
def y9h:=0x3fbf00aa3fbf00aa
def y9i:=0xf0a000a0f0a000a0
def y9j:=0xccaa00aaccaa00aa
def y9k:=0x4440ccc04440ccc
def y9l:=0x5a5af0f05a5af0f0
def y9m:=0x55aaff0055aaff00
def y9n:=0x5050a0a05050a0a0
def y9o:=0x5500aa005500aa00
def y9p:=0xfabaf030fabaf030
def y9q:=0x3fff2aaa3fff2aaa
def y9r:=0xc040c000c040c0
def y9s:=0xcff08aa0cff08aa
def y9t:=0xfcf0a8a0fcf0a8a
def y9u:=0xf030a020f030a020
def y9v:=0xc000c444c000c444
def y9w:=0xc044c400c044c4
def y9x:=0xc000eaaac000eaaa
def y9y:=0xf300fbaaf300fbaa
def y9z:=0xf030fabaf030faba
def y9A:=0xc000c888c000c888
def y9B:=0xcc008888cc008888
def y9C:=0xf0505000f05050
def y9D:=0xcc00aaaacc00aaaa
def y9E:=0xea00eaeaea00eaea
def y9F:=0xcfc00000cfc00000
def y9G:=0xcf00c000cf00c000
def y9H:=0x3f2a2a2a3f2a2a2a
def y9I:=0xcfc0c0c0cfc0c0c0
def y9J:=0xaeaeae00aeaeae
def y9K:=0xaeae00aeaeae00ae
def y9L:=0x8aaaaaa08aaaaaa
def y9M:=0x66aa66aa66aa66aa
def y9N:=0xeeaa22aaeeaa22aa
def y9O:=0xeeaa00aaeeaa00aa
def y9P:=0x2faf22aa2faf22aa
def y9Q:=0x3cf03cf03cf03cf0
def y9R:=0x33ffcc0033ffcc00
def y9S:=0xaf2faa22af2faa22
def y9T:=0xa8a00880a8a0088
def y9U:=0xaacc00ccaacc00cc
def y9V:=0x6666aaaa6666aaaa
def y9W:=0x2e2eaaaa2e2eaaaa
def y9X:=0xee22aaaaee22aaaa
def y9Y:=0xeee0aaa0eee0aaa
def y9Z:=0xee00aaaaee00aaaa
def ya0:=0xc0c0c8c8c0c0c8c8
def ya1:=0xf222faaaf222faaa
def ya2:=0x2f2faaaa2f2faaaa
def ya3:=0x3c3cf0f03c3cf0f0
def ya4:=0x33ccff0033ccff00
def ya5:=0x2a22aaaa2a22aaaa
def ya6:=0xaaa0eee0aaa0eee
def ya7:=0xfff03030fff03030
def ya8:=0xafaa2322afaa2322
def ya9:=0xaa00ccccaa00cccc
def yaa:=0xf000ccccf000cccc
def yab:=0x444cccc0444cccc
def yac:=0xfaaa00aafaaa00aa
def yad:=0x8ccc88888ccc8888
def yae:=0x4ccc44444ccc4444
def yaf:=0xcc8c8888cc8c8888
def yag:=0x4044cccc4044cccc
def yah:=0xafaa00aaafaa00aa
def yai:=0x4cc44cc04cc44cc
def yaj:=0xfa00aaaafa00aaaa
def yak:=0x40cc44cc40cc44cc
def yal:=0xaf00aaaaaf00aaaa
def yam:=0xc444cc44c444cc44
def yan:=0xfafaaaa0fafaaaa
def yao:=0xaf0faaaaaf0faaaa
def yap:=0xf0aaaaaaf0aaaaaa
def yaq:=0xaaeaeaeaaaeaeaea
def yar:=0x5054545450545454
def yas:=0xaaaeaeaeaaaeaeae
def yat:=0xfabababafabababa
def yau:=0x8c8888888c888888
def yav:=0xc8c8c0c8c8c8c0c8
def yaw:=0x7f007f007f007f00
def yax:=0x7f7f00007f7f0000
def yay:=0x8800000088000000
def yaz:=0x77ff000077ff0000
def yaA:=0xff880000ff88
def yaB:=0xf070f070f070f070
def yaC:=0x88ff000088ff0000
def yaD:=0x7070f0f07070f0f0
def yaE:=0x7700ff007700ff00
def yaF:=0xff008800ff0088
def yaG:=0xf0f0f8f8f0f0f8f8
def yaH:=0x8800ff008800ff00
def yaI:=0x8880888088808880
def yaJ:=0x7770777077707770
def yaK:=0x88f888f888f888f8
def yaL:=0x8808880888088808
def yaM:=0x8f888f888f888f88
def yaN:=0x8088808880888088
def yaO:=0x8888808088888080
def yaP:=0x7777707077777070
def yaQ:=0x8888f8f88888f8f8
def yaR:=0x8888080888880808
def yaS:=0x8080888880808888
def yaT:=0x8888880088888800
def yaU:=0x7777770077777700
def yaV:=0x8888ff888888ff88
def yaW:=0x88ff888888ff8888
def yaX:=0x8800888888008888
def yaY:=0xbf00bf00bf00bf00
def yaZ:=0xbfbf0000bfbf0000
def yb0:=0x4f004f004f004f00
def yb1:=0x4f4f00004f4f0000
def yb2:=0xbbff0000bbff0000
def yb3:=0xf040f040f040f040
def yb4:=0x40f040f040f040f0
def yb5:=0xbb000000bb000000
def yb6:=0x44ff000044ff0000
def yb7:=0xbb00ff00bb00ff00
def yb8:=0xf0f04040f0f0404
def yb9:=0x4040f0f04040f0f0
def yba:=0x4400ff004400ff00
def ybb:=0xbbb0bbb0bbb0bbb0
def ybc:=0x44f444f444f444f4
def ybd:=0x4f444f444f444f44
def ybe:=0xbbbbb0b0bbbbb0b0
def ybf:=0x4444f4f44444f4f4
def ybg:=0x4f4f44444f4f4444
def ybh:=0xbbbbbb00bbbbbb00
def ybi:=0x4444ff444444ff44
def ybj:=0x44ff444444ff4444
def ybk:=0x4c004c004c004c00
def ybl:=0xb300b300b300b300
def ybm:=0x4c4c00004c4c0000
def ybn:=0xb3b30000b3b30000
def ybo:=0x5fff00005fff0000
def ybp:=0xffa00000ffa0
def ybq:=0x80cc80cc80cc80cc
def ybr:=0x5f0000005f000000
def ybs:=0xa0ff0000a0ff0000
def ybt:=0x5f00ff005f00ff00
def ybu:=0xff00a000ff00a000
def ybv:=0x8080cccc8080cccc
def ybw:=0xa000ff00a000ff00
def ybx:=0x5f0a5f0a5f0a5f0a
def yby:=0xf5a0f5a0f5a0f5a0
def ybz:=0x5f5f0a0a5f5f0a0a
def ybA:=0xf5f5a0a0f5f5a0a0
def ybB:=0xeca0eca0eca0eca0
def ybC:=0xa0eca0eca0eca0ec
def ybD:=0xececa0a0ececa0a0
def ybE:=0xa0a0ececa0a0ecec
def ybF:=0xa0a0a000a0a0a0
def ybG:=0x5f5f5f005f5f5f00
def ybH:=0xa0a0ffa0a0a0ffa0
def ybI:=0xa0ffa0a0a0ffa0a0
def ybJ:=0x50fa50fa50fa50fa
def ybK:=0x5050fafa5050fafa
def ybL:=0xffffc8c8ffffc8c8
def ybM:=0x32fa32fa32fa32fa
def ybN:=0x3232fafa3232fafa
def ybO:=0xa0afafa0a0afafa
def ybP:=0xfafafa00fafafa00
def ybQ:=0xfafa00fafafa00fa
def ybR:=0xfa00fafafa00fafa
def ybS:=0xc400c400c400c400
def ybT:=0x3b003b003b003b00
def ybU:=0xc4c40000c4c40000
def ybV:=0x3b3b00003b3b0000
def ybW:=0xaff00000aff0000
def ybX:=0xa00ff000a00ff00
def ybY:=0xce0ace0ace0ace0a
def ybZ:=0xace0ace0ace0ace
def yc0:=0xcece0a0acece0a0a
def yc1:=0xf5f5f500f5f5f500
def yc2:=0xa0aff0a0a0aff0a
def yc3:=0xaff0a0a0aff0a0a
def yc4:=0x8c008c008c008c00
def yc5:=0x7300730073007300
def yc6:=0x8c8c00008c8c
def yc7:=0x7373000073730000
def yc8:=0x50ff000050ff0000
def yc9:=0x8c8ccccc8c8ccccc
def yca:=0xaf00ff00af00ff00
def ycb:=0x5f5f50505f5f5050
def ycc:=0x50505000505050
def ycd:=0xafafaf00afafaf00
def yce:=0x40c040c040c040c
def ycf:=0x44cc000044cc0000
def ycg:=0xbb330000bb330000
def ych:=0x8c0c8c0c8c0c8c0c
def yci:=0xcccc44cccccc44cc
def ycj:=0xf0f0faf0f0f0faf0
def yck:=0xf0f050f0f0f050f0
def ycl:=0x55ff00aa55ff00aa
def ycm:=0xff55aa00ff55aa00
def ycn:=0x2a002a002a002a00
def yco:=0xae0cae0cae0cae0c
def ycp:=0xa200a200a200a200
def ycq:=0xeeccaa00eeccaa00
def ycr:=0x2200aa002200aa00
def ycs:=0xaa002200aa002200
def yct:=0xa00aa000a00aa00
def ycu:=0xaa00a000aa00a000
def ycv:=0x55ff50f055ff50f0
def ycw:=0xaa00faf0aa00faf0
def ycx:=0xaa000a00aa000a00
def ycy:=0xaf0faa00af0faa00
def ycz:=0xa000aa00a000aa00
def ycA:=0xaaffaa00aaffaa00
def ycB:=0x5500ffaa5500ffaa
def ycC:=0xffaa5500ffaa5500
def ycD:=0x3f2a3f2a3f2a3f2a
def ycE:=0xf3a2f3a2f3a2f3a2
def ycF:=0xcc880000cc88
def ycG:=0x3377000033770000
def ycH:=0x3322ffaa3322ffaa
def ycI:=0xffaa3322ffaa3322
def ycJ:=0xf5f00000f5f0000
def ycK:=0xf0affaa0f0affaa
def ycL:=0xffaaf0a0ffaaf0a0
def ycM:=0xffaa0f0affaa0f0a
def ycN:=0xf0a0ffaaf0a0ffaa
def ycO:=0xf0a00000f0a00000
def ycP:=0xfffaf0f0fffaf0f0
def ycQ:=0x50f0f00050f0f0
def ycR:=0xf0a00000f0a0000
def ycS:=0xcc440000cc440000
def ycT:=0x33bb000033bb0000
def ycU:=0xfaf00000faf0000
def ycV:=0x88cccc0088cccc
def ycW:=0xc0eac0eac0eac0ea
def ycX:=0xcae0cae0cae0cae
def ycY:=0xccee00aaccee00aa
def ycZ:=0xaaccee00aaccee
def yd0:=0xff55f050ff55f050
def yd1:=0xaaf0fa00aaf0fa
def yd2:=0x88cc000088cc0000
def yd3:=0x7733000077330000
def yd4:=0x4c0c4c0c4c0c4c0c
def yd5:=0x5f0f00005f0f0000
def yd6:=0x4400cccc4400cccc
def yd7:=0xd5c0d5c0d5c0d5c0
def yd8:=0x5d0c5d0c5d0c5d0c
def yd9:=0xddcc5500ddcc5500
def yda:=0x5500ddcc5500ddcc
def ydb:=0xf5f05500f5f05500
def ydc:=0xaaffa0f0aaffa0f0
def ydd:=0x5500f5f05500f5f0
def yde:=0x5f0f55005f0f5500
def ydf:=0x4040c0c04040c0c
def ydg:=0x4400cc004400cc00
def ydh:=0xbb003300bb003300
def ydi:=0xff0aff00ff0aff00
def ydj:=0xf500ff00f500ff00
def ydk:=0x8c8c0c0c8c8c0c0c
def ydl:=0xaf000f00af000f00
def ydm:=0x2a2a00002a2a0000
def ydn:=0xaeae0c0caeae0c0c
def ydo:=0xa2a20000a2a20000
def ydp:=0xeeaacc00eeaacc00
def ydq:=0x22aa000022aa0000
def ydr:=0xaa220000aa220000
def yds:=0xfaaaf000faaaf000
def ydt:=0xaaa00000aaa0000
def ydu:=0x5550fff05550fff0
def ydv:=0xaafa00f0aafa00f0
def ydw:=0xaa0a0000aa0a0000
def ydx:=0xafaa0f00afaa0f00
def ydy:=0xa0aa0000a0aa0000
def ydz:=0xaaaaff00aaaaff00
def ydA:=0x3f3f2a2a3f3f2a2a
def ydB:=0xf3f3a2a2f3f3a2a2
def ydC:=0x33ff22aa33ff22aa
def ydD:=0xcc008800cc0088
def ydE:=0x3300770033007700
def ydF:=0xfff0aaa0fff0aaa0
def ydG:=0xff0faa0aff0faa0a
def ydH:=0xf0ffa0aaf0ffa0aa
def ydI:=0xc0c4c4c0c0c4c4c
def ydJ:=0xf005f000f005f00
def ydK:=0xfff0faf0fff0faf0
def ydL:=0xf050f000f050f0
def ydM:=0xf000a000f000a00
def ydN:=0xc0c04040c0c04040
def ydO:=0xc0c04040c0c0404
def ydP:=0xcc004400cc004400
def ydQ:=0x3300bb003300bb00
def ydR:=0xcc88cc00cc88cc
def ydS:=0xc0caeae0c0caeae
def ydT:=0xcc00eeaacc00eeaa
def ydU:=0xccaaee00ccaaee
def ydV:=0xfff05550fff05550
def ydW:=0xf0aafa00f0aafa
def ydX:=0xf00afaa0f00afaa
def ydY:=0x8800cc008800cc00
def ydZ:=0x7700330077003300
def ye0:=0x4c4c0c0c4c4c0c0c
def ye1:=0x5f000f005f000f00
def ye2:=0x44cc00cc44cc00cc
def ye3:=0xd5d5c0c0d5d5c0c0
def ye4:=0x5d5d0c0c5d5d0c0c
def ye5:=0xdd55cc00dd55cc00
def ye6:=0x55dd00cc55dd00cc
def ye7:=0xf555f000f555f000
def ye8:=0xaaa0fff0aaa0fff0
def ye9:=0x55f500f055f500f0
def yea:=0x5f550f005f550f00
def yeb:=0x3fff00003fff0000
def yec:=0xffc00000ffc0
def yed:=0x80aa80aa80aa80aa
def yee:=0x3f0000003f000000
def yef:=0xc0ff0000c0ff0000
def yeg:=0x3f00ff003f00ff00
def yeh:=0xff00c000ff00c000
def yei:=0x8080aaaa8080aaaa
def yej:=0xcfc0cfc0cfc0cfc0
def yek:=0xcfcfc0c0cfcfc0c0
def yel:=0x3f3f3f003f3f3f00
def yem:=0xc0ffc0c0c0ffc0c0
def yen:=0xae00ae00ae00ae00
def yeo:=0xaeae0000aeae0000
def yep:=0x5d005d005d005d00
def yeq:=0x5d5d00005d5d0000
def yer:=0xfbaafbaafbaafbaa
def yes:=0xf3000000f3000000
def yet:=0xcff00000cff0000
def yeu:=0xfbfbaaaafbfbaaaa
def yev:=0xc00ff000c00ff00
def yew:=0xfc0cfc0cfc0cfc0c
def yex:=0xfcfc0c0cfcfc0c0c
def yey:=0xff0c0c0cff0c0c0c
def yez:=0xf3f3f300f3f3f300
def yeA:=0xc0cff0c0c0cff0c
def yeB:=0xcff0c0c0cff0c0c
def yeC:=0xeeaa0000eeaa0000
def yeD:=0xdd550000dd550000
def yeE:=0x8a0a8a0a8a0a8a0a
def yeF:=0xcf0f0000cf0f0000
def yeG:=0xaaaaeeaaaaaaeeaa
def yeH:=0x8800aaaa8800aaaa
def yeI:=0xc00cc000c00cc00
def yeJ:=0x33ff30f033ff30f0
def yeK:=0xcc00fcf0cc00fcf0
def yeL:=0xcc000c00cc000c00
def yeM:=0xcf0fcc00cf0fcc00
def yeN:=0xccffcc00ccffcc00
def yeO:=0xaaee0000aaee0000
def yeP:=0xfaf2faf2faf2faf2
def yeQ:=0x50d050d050d050d0
def yeR:=0x55dd000055dd0000
def yeS:=0xa8a0a8a0a8a0a8a
def yeT:=0xfcf00000fcf0000
def yeU:=0xffbbaaaaffbbaaaa
def yeV:=0xff33f030ff33f030
def yeW:=0xccf0fc00ccf0fc
def yeX:=0xe0e0a0a0e0e0a0a0
def yeY:=0xee00aa00ee00aa00
def yeZ:=0xf2f2fafaf2f2fafa
def yf0:=0xdd005500dd005500
def yf1:=0xaeaeaaaaaeaeaaaa
def yf2:=0x8a8a0a0a8a8a0a0a
def yf3:=0xcf000f00cf000f00
def yf4:=0xaa22aaaaaa22aaaa
def yf5:=0x88aa00aa88aa00aa
def yf6:=0xfcccf000fcccf000
def yf7:=0x3330fff03330fff0
def yf8:=0xccfc00f0ccfc00f0
def yf9:=0xcc0c0000cc0c0000
def yfa:=0xcfcc0f00cfcc0f00
def yfb:=0xc0cc0000c0cc0000
def yfc:=0xccccff00ccccff00
def yfd:=0xaa00ee00aa00ee00
def yfe:=0xfafaf2f2fafaf2f2
def yff:=0x5050d0d05050d0d0
def yfg:=0x5500dd005500dd00
def yfh:=0xa0a8a8a0a0a8a8a
def yfi:=0xf00cf000f00cf00
def yfj:=0xffaabbaaffaabbaa
def yfk:=0xfff03330fff03330
def yfl:=0xf0ccfc00f0ccfc
def yfm:=0xf00cfcc0f00cfcc
def yfn:=0xff00ccccff00cccc
def yfo:=0xfaaa0000faaa0000
def yfp:=0xf5550000f5550000
def yfq:=0xccc00000ccc
def yfr:=0xf3330000f3330000
def yfs:=0x444c444c444c444c
def yft:=0x555f0000555f0000
def yfu:=0x888c888c888c888c
def yfv:=0xaaaf0000aaaf0000
def yfw:=0x222a222a222a222a
def yfx:=0xccc00000ccc0
def yfy:=0x333f0000333f0000
def yfz:=0x5550000055500000
def yfA:=0xaafa0000aafa0000
def yfB:=0x44c444c444c444c4
def yfC:=0x55f5000055f50000
def yfD:=0x22a222a222a222a2
def yfE:=0x33f3000033f30000
def yfF:=0xffafaaaaffafaaaa
def yfG:=0x8c888c888c888c88
def yfH:=0x4c444c444c444c44
def yfI:=0x5f5500005f550000
def yfJ:=0x2a222a222a222a22
def yfK:=0x3f3300003f330000
def yfL:=0xfaffaaaafaffaaaa
def yfM:=0xc00cccc0c00cccc
def yfN:=0xfa00aa00fa00aa00
def yfO:=0xf5005500f5005500
def yfP:=0xa2a22222a2a22222
def yfQ:=0xf3003300f3003300
def yfR:=0xa0aa00aaa0aa00aa
def yfS:=0xf0f0ff00f0f0ff00
def yfT:=0x44444c4c44444c4c
def yfU:=0x55005f0055005f00
def yfV:=0x88888c8c88888c8c
def yfW:=0xaa00af00aa00af00
def yfX:=0x22222a2a22222a2a
def yfY:=0xcc00c000cc00c0
def yfZ:=0x33003f0033003f00
def yg0:=0xffaafaaaffaafaaa
def yg1:=0xaa00fa00aa00fa00
def yg2:=0x4444c4c44444c4c4
def yg3:=0x5500f5005500f500
def yg4:=0x2222a2a22222a2a2
def yg5:=0x3300f3003300f300
def yg6:=0xaaa0aa00aaa0aa
def yg7:=0x4c4c44444c4c4444
def yg8:=0x5f0055005f005500
def yg9:=0x2a2a22222a2a2222
def yga:=0xc000cc00c000cc
def ygb:=0x3f0033003f003300
def ygc:=0xfaaaffaafaaaffaa
def ygd:=0xf0fafafaf0fafafa
def yge:=0xaaa0a0a0aaa0a0a0
def ygf:=0xaa0a0a0aaa0a0a0a
def ygg:=0xcc0c0c0ccc0c0c0c
def ygh:=0xa0aaaaaaa0aaaaaa
def ygi:=0x444444cc444444cc
def ygj:=0x888888cc888888cc
def ygk:=0x222222aa222222aa
def ygl:=0xa0a0aaa0a0a0aaa
def ygm:=0x8888cc888888cc88
def ygn:=0x4444cc444444cc44
def ygo:=0xfafaf0fafafaf0fa
def ygp:=0x5050f0505050f050
def ygq:=0xc0c000c0c0c000c0
def ygr:=0xc0c000c0c0c000c
def ygs:=0xa0aaa0a0a0aaa0a
def ygt:=0xc0ccc0c0c0ccc0c
def ygu:=0x88cc888888cc8888
def ygv:=0x44cc444444cc4444
def ygw:=0xfaf0fafafaf0fafa
def ygx:=0x50f0505050f05050
def ygy:=0x22aa222222aa2222
def ygz:=0xaaa0a0a0aaa0a0a
def ygA:=0xccc0c0c0ccc0c0c
def ygB:=0xf4f4f4f4f4f4f4f4
def ygC:=0xff44ff44ff44ff44
def ygD:=0xffff4444ffff4444
def ygE:=0xffa0ffa0ffa0ffa0
def ygF:=0xffffa0a0ffffa0a0
def ygG:=0x5050000050500000
def ygH:=0xffff5500ffff5500
def ygI:=0xf5f5f0f0f5f5f0f0
def ygJ:=0xff55ff00ff55ff00
def ygK:=0xffffc0c0ffffc0c0
def ygL:=0xaaa0aaa0aaa0aaa0
def ygM:=0xaa0aaa0aaa0aaa0a
def ygN:=0xaaaaa0a0aaaaa0a0
def ygO:=0x5555550055555500
def ygP:=0xcccccc00cccccc00
def ygQ:=0xffffffff00000000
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
def s0_d_2:List (List Nat):=[[y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 3:=lSr s0_B s0_l_2 (by decide +kernel)

def s1_T:=0x2828282828282828
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zC (mS (w:=1) s1_B s0_B s0_L (by decide +kernel)) zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[8,32]
def s1_QM:List Nat:=[1,2,4,16,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 1 1 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0]]
def s1_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=0) (nx:=[]) (dH s1_P 2 3 [0xe1]) s1_cfg (LN0 true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x9898989898989898
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zC (mS (w:=4) s2_B s0_B s0_L (by decide +kernel)) zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[8,16,128]
def s2_QM:List Nat:=[1,2,4,32,64]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0]]
def s2_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=0) (nx:=[]) (dH s2_P 2 3 [0xe1]) s2_cfg (LN0 true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x6a6a6a6a6a6a6a6a
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[(0xcccccccccccccccc,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zC (mS (w:=2) s3_B s0_B s0_L (by decide +kernel)) zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,8,32,64]
def s3_QM:List Nat:=[1,4,16,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0]]
def s3_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=0) (nx:=[]) (dH s3_P 2 3 [0xe2]) s3_cfg (LN0 true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0x1e1e1e1e1e1e1e1e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zC (mS (w:=0) s4_B s0_B s0_L (by decide +kernel)) zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,16]
def s4_QM:List Nat:=[1,32,64,128]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0]]
def s4_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=0) (nx:=[]) (dH s4_P 2 3 [0xe2]) s4_cfg (LN0 true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=lSr s4_B s4_l_3 (by decide +kernel)

def s5_T:=0x1a1a1a1a1a1a1a1a
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=0) s5_B s0_B s0_L (by decide +kernel)) zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,8,16]
def s5_QM:List Nat:=[1,4,32,64,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0]]
def s5_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=0) (nx:=[]) (dH s5_P 2 3 [0xe1]) s5_cfg (LN0 true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=lSr s5_B s5_l_3 (by decide +kernel)

def s6_T:=0xacacacacacacacac
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[4,8,32,128]
def s6_QM:List Nat:=[1,2,16,64]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[]
def s6_d_2:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 3:=lSr s6_B s6_l_2 (by decide +kernel)

def s7_T:=0x1ae21ae21ae21ae2
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(0x5555555555555555,4,[2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,1],true),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xff00ff00ff00ff,3,[2,0,1],false),(0x8888888888888888,3,[2,3],false),(0x5050505050505050,3,[1,3],false),(0x3030303030303030,3,[0,3],false),(0x3300330033003300,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) s7_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s7_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) s7_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=8) s7_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s7_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=3) s7_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) s7_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) s7_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s7_B s0_B s0_L (by decide +kernel)) zN)))))))))
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(3,[]),(6,[]),(2,[]),(7,[]),(8,[]),(4,[]),(9,[]),(5,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,5,6,7,9,11,12],[0,2,3,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,32,64,128,512,2048,4096]
def s7_QM:List Nat:=[1,4,8,16,256,1024,8192,16384,32768]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[3,5,6,7,0,8,9,4,10,11,12,14,13,15,16,17],[18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33],[41,1,2,34,35,36,37,38,39,40,42,43]]
def s7_d_4:List (List Nat):=[[y0,y3,y5r,yg,y2],[y7q,y0,y3,y1,y2],[y7r,y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4:LN true s7_T 4 s7_d_4:=lSF (nl:=0) (nx:=[]) (dH s7_P 3 3 [0x20]) s7_cfg (LN0 true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4:=t16 s7_d_4
theorem s7_n_4:3=s7_d_4.length:=rfl
def s7_d_5:List (List Nat):=[[yc,y3,y3s,y1,y2],[yd,y0,y3s,y1,y2],[y0,y3,y5r,y1,y2],[y0,y3,y7s,y1,y2],[y0,y3,y3s,yg,y1,y2],[y0,y3,y7t,y1,y2],[y0,y7u,y1,y2],[y1Q,y0,y1,y2],[y2t,y0,y3,y1,y2],[y0,yj,y1,y2],[y7v,y0,y1,y2],[y0,y3,y1,y1l,y2],[y0,y3,y1,y1l],[y3t,y0,y3,y1],[y0,y3,y1,y1S,y2],[y0,y7w,y1,y2],[yR,y0,y1,y2],[y0,y3,y2u,y1,y2],[y35,y0,y3,y1,y2],[y3,yy,y1,y2],[y1g,y3,y1,y2],[y0,y3,y1,y5s,y2],[y0,y3,y1,y5s],[y7x,y0,y3,y1],[y0,y3,y5t,y1,y2],[y0,y3,y5t,y2],[y7y,y0,y3,y2],[y26,y3,y1,y2],[yB,y3,y1,y2],[y0,y3,yg,y1,yO,y2],[y0,y3,yg,y1,y7z,y2],[y0,y3,yg,y1,y2],[y0,y7A,y1,y2],[y0,y1y,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5:LN true s7_T 5 s7_d_5:=lSF (nl:=3) (nx:=s7_x_4) (dH s7_P 231 72 [0x102101e00e1105e01e0020120110e225522552e00e31ed0020063368110e75e105561190065011021260a081630e91ef800e11e92e51e9200201e80ef201e9,0xe91e10ef001e90ef201e50e11ed221e32eb0ef201e32ed1ef000e51e230e71e60660e710e22e30e12e91e52e50ef001ef500e61e50e11ef300ef1012e03e10e,0xf403e10e61ec0ef602e31ef002e7101e12052231121e32e5331e131eb0e61e32e51e52e7]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5:=t16 s7_d_5
theorem s7_n_5:34=s7_d_5.length:=rfl
def s7_d_6:List (List Nat):=[[y6,y0,y3,y1,y2],[y0,y3,y3s,y1,y2],[y5u,y0,y3,y1,y2],[ye,y0,y3,y1,y2],[yw,y0,y3,y1,y2],[y0,y3,y1,yq,y2],[yJ,y0,y3,y1,y2],[yh,y0,y3,y1,y2],[yc,y0,y3,y1,y2],[y0,y3,y1,y2,yS],[yi,y0,y3,y1,y2],[yx,y0,y3,y1,y2],[y0,y7,y3,y1,y2],[y0,y3,y1,y7B,y2],[yz,y0,y3,y1,y2],[y5v,y0,y3,y1,y2],[y0,yp,y3,y1,y2],[y0,y3,y1,y2,y7C],[yd,y0,y3,y1,y2],[y7D,y0,y3,y1,y2],[y0,y3,yg,y1,y2],[y0,y3,y1,y2,y1d],[y19,y0,y3,y1,y2],[yu,y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6:LN true s7_T 6 s7_d_6:=lSF (nl:=34) (nx:=s7_x_5) (dH s7_P 533 97 [0x4e2c64e0c74e0004400440ee7e10e21e30e920080e810e2900a0e010e0b10e0300b0151e30e11e530e0b20e84e4001e20e11e10e61e002e130e05e30eb10e277,0x2e6040b300447b40e04e034e0b54e31ea20201e30e31ee00b60e4b70e2441e3b8b91e13ba004e30e0470e04e034e0bb442e601e62ea0e540e011001ef200e11e,0x80bc00447bd4e01e40e0804e53e0001e15e11e40e63e30ef003e2be3e21e70e0474e01e40e24e731e13e21e20eb1e00bf00440ec30e56131e0002c0212c12e31,0x1e20101e00e02e032e05e01e000225e80ef501e30e41e5c2c31e13c4001e72e431e05e01ee012e25e20ea220022002e20ed10e12e60210e32e15e712e302e33,0xe0002e40ef405e10e03e3003e2c83c93e210ca02e30cb00221cc2ea0e09002e23e12e9332e20eb10e05e50ef0035e2b01211cd011601e3331662ce0226025115,0x2e03325e11e23e01ef802eb3e31e03e203e0122303e0233c53e015e01e33e12e33e6131e90cf1e12d02e2c52e51e22ec3]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6:=t16 s7_d_6
theorem s7_n_6:24=s7_d_6.length:=rfl
def s7_d_7:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7:LN true s7_T 7 s7_d_7:=lSF (nl:=24) (nx:=s7_x_6) (dH s7_P 24 45 [0x89ab1b0b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 8:=lSr s7_B s7_l_7 (by decide +kernel)

def s8_T:=0xbcbcbcbcbcbcbcbc
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mS (w:=0) s8_B s0_B s0_L (by decide +kernel)) zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[4,8,16,32,128]
def s8_QM:List Nat:=[1,2,64]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 1 1 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0]]
def s8_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=0) (nx:=[]) (dH s8_P 2 3 [0xe1]) s8_cfg (LN0 true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0xee60ee60ee60ee6
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0xff00ff00ff00ff,4,[2,0,1],false),(0x8888888888888888,3,[2,3],false),(0xf000f000f000f,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zC (mS (w:=0) s9_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s9_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=3) s9_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s9_B s0_B s0_L (by decide +kernel)) zN)))
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(2,[]),(0,[]),(1,[]),(3,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[],[0],[2],[0,2]],[1,2,5,6,7,9,10,11],[0,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,4,32,64,128,512,1024,2048]
def s9_QM:List Nat:=[1,8,16,256,4096,8192,16384,32768]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,3,1,2,6,4,7,5]]
def s9_d_5:List (List Nat):=[[yi,y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5:LN true s9_T 5 s9_d_5:=lSF (nl:=0) (nx:=[]) (dH s9_P 15 19 [0x110e121e00e2110e231]) s9_cfg (LN0 true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5:=t16 s9_d_5
theorem s9_n_5:1=s9_d_5.length:=rfl
def s9_d_6:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6:LN true s9_T 6 s9_d_6:=lSF (nl:=1) (nx:=s9_x_5) (dH s9_P 21 23 [0xe1204030502060307021e0]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 7:=lSr s9_B s9_l_6 (by decide +kernel)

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
def s10_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=0) (nx:=[]) (dH s10_P 2 3 [0xe1]) s10_cfg (LN0 true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x6e6e6e6e6e6e6e6e
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mS (w:=4) s11_B s0_B s0_L (by decide +kernel)) zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,4,8,32,64]
def s11_QM:List Nat:=[1,16,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0]]
def s11_d_3:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=0) (nx:=[]) (dH s11_P 2 3 [0xe1]) s11_cfg (LN0 true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=lSr s11_B s11_l_3 (by decide +kernel)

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
def s12_d_2:List (List Nat):=[[y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2:LN true s12_T 2 s12_d_2:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 3:=lSr s12_B s12_l_2 (by decide +kernel)

def s13_T:=0x7ea07ea07ea07ea
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(0x5555555555555555,4,[1,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,3,1],false),(0x3333333333333333,3,[0,3,2],false),(0x4444444444444444,3,[2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=0) s13_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s13_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s13_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s13_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=2) s13_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) s13_B s0_B s0_L (by decide +kernel)) zN)))))
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(4,[]),(2,[]),(5,[]),(3,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[2,8,32,64,128,256,512,1024]
def s13_QM:List Nat:=[1,4,16,2048,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 6 6 255 8 8 256 0x101010101010101 0xffffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[2,4,3,5,11,6,9,7,8,10,14,22,13,12,15,16],[17,18,19,20,21,23,0,1]]
def s13_d_3:List (List Nat):=[[yj,y1,y2,yS],[y3,y1,y1l,yS],[yu,y0,yj,y2],[y3t,yu,y0,y3],[y17,y1,y2,yS],[yu,y0,y2v,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3:=t16 s13_d_3
theorem s13_n_3:6=s13_d_3.length:=rfl
def s13_d_4:List (List Nat):=[[y3,y1,yq,y2,yS],[y0,yj,y1,yq,y2],[y0,yj,y1,y2],[yu,y0,y3,yq,y2],[y0,y3,y1,y1l,y2],[y0,y3,y1,y2,y7E],[y3t,y0,y3,y1,y2],[y7F,y0,y3,y1,y2],[yx,y3,y1,y2,yS],[y4f,y0,y3,y1,y2],[yx,y17,y0,y1,y2],[y17,y0,y1,y2],[y0,y3,y1,y4g,y2],[y3u,y0,y3,y1,y2],[y0,y2v,y1,y2,y1d],[y0,y2v,y1,y2],[yu,y0,y3,y2,y1d],[y0,y2w,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=6) (nx:=s13_x_3) (dH s13_P 32 34 [0x571e150e01808627300603930990041414]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4:=t16 s13_d_4
theorem s13_n_4:18=s13_d_4.length:=rfl
def s13_d_5:List (List Nat):=[[y0,y3,y1,yq,y2],[y0,y3,y1,y2,yS],[yx,y0,y3,y1,y2],[y0,yp,y3,y1,y2],[yd,y0,y3,y1,y2],[y0,y3,y1,y2,y1d],[yu,y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5:LN true s13_T 5 s13_d_5:=lSF (nl:=18) (nx:=s13_x_4) (dH s13_P 96 5 [0x1e102e050e1780e42694b2b10050e1a0a0e1242b300a0e3b40b52b6b120e0a0e53e01e63e00e03e01e20e013e00040b71b8b91e5b01b0110bab101e1b01e061e,0x1b011]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5:=t16 s13_d_5
theorem s13_n_5:7=s13_d_5.length:=rfl
def s13_d_6:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6:LN true s13_T 6 s13_d_6:=lSF (nl:=7) (nx:=s13_x_5) (dH s13_P 24 28 [0xbbbcbc00502070820116191141b2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 7:=lSr s13_B s13_l_6 (by decide +kernel)

def s14_T:=0x7e207e207e207e2
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(0x5555555555555555,4,[1,3,2],false),(0xcccccccccccccccc,4,[2,0,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true),(0x3333333333333333,3,[0,3,2],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0xff00ff00ff00ff,3,[2,0,1],false),(0x4444444444444444,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=0) s14_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s14_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=1) s14_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s14_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s14_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s14_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=2) s14_B s0_B s0_L (by decide +kernel)) zN))))))
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(6,[]),(2,[]),(5,[]),(4,[]),(3,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,5,6,7,8,9,10],[0,2,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,32,64,128,256,512,1024]
def s14_QM:List Nat:=[1,4,8,16,2048,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[2,3,5,4,6,7,8,10,11,15,18,9,12,13,14,16],[17,20,21,27,19,22,23,24,25,26,0,1]]
def s14_d_3:List (List Nat):=[[y19,y4f,y0,y3],[yu,y0,y3,y5w]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3:=t16 s14_d_3
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:List (List Nat):=[[y0,yj,y1,y2],[y3t,y0,y3,y1,y2],[y0,y3,y1,y2,y1G],[y0,y3,yg,y1,yS],[y19,y0,y3,y1,yS],[y4f,y0,y3,y1,y2],[y17,y0,y1,y2],[y0,y3,y1,y4g,y2],[y19,yx,y0,y3,y1],[y3,yy,y1,y2],[y0,y3,y1,y2,y5x],[yu,y0,y7,y3,y2],[y0,y3,y1,y2,y5w],[yz,y0,y3,yg,y2],[yz,yu,y0,y3,y2],[y0,y3,y1,y3v,y2],[y26,y3,y1,y2],[y0,y3,y1,y7G,y2],[y3,y1,yO,y2],[yC,y0,y1,y2],[y0,y3,y1,y2,y1d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=2) (nx:=s14_x_3) (dH s14_P 26 28 [0x1010e0505101001102260e061104]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4:=t16 s14_d_4
theorem s14_n_4:21=s14_d_4.length:=rfl
def s14_d_5:List (List Nat):=[[y0,y3,y1,yq,y2],[yh,y0,y3,y1,y2],[y0,y3,y1,y2,yS],[yx,y0,y3,y1,y2],[y0,y7,y3,y1,y2],[yz,y0,y3,y1,y2],[y0,yp,y3,y1,y2],[yd,y0,y3,y1,y2],[y0,y3,yg,y1,y2],[y0,y3,y1,y2,y1d],[y19,y0,y3,y1,y2],[yu,y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5:LN true s14_T 5 s14_d_5:=lSF (nl:=21) (nx:=s14_x_4) (dH s14_P 201 119 [0xe21e10015110e23161e10e21b0130110e010e11e00e178211b1001e10e010b21b3120e211039002b40e320e03b523002e0a0e122003b9430020e14b6b740e03,0x2ba320e133040bb0e1332bc420e24e10012bd020173302042be22b62e0323e0010140402323e02e011020042e0b8892e03311030043b833ab73323]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5:=t16 s14_d_5
theorem s14_n_5:12=s14_d_5.length:=rfl
def s14_d_6:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6:LN true s14_T 6 s14_d_6:=lSF (nl:=12) (nx:=s14_x_5) (dH s14_P 24 33 [0xbfc0c0005060b00780b10b20b309b4b5a]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 7:=lSr s14_B s14_l_6 (by decide +kernel)

def s15_T:=0x98b098b098b098b0
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mS (w:=4) s15_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s15_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s15_B s6_B s6_L (by decide +kernel)) zN))
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(2,[]),(0,[]),(1,[]),(0,[(0,2,0)])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[16,32,128,2048,4096,32768]
def s15_QM:List Nat:=[1,2,4,8,64,256,512,1024,8192,16384]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[2,4,0,3,5,1,6]]
def s15_d_3:List (List Nat):=[[y6,yc,y3,y1],[y1s,yc,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3:=t16 s15_d_3
theorem s15_n_3:2=s15_d_3.length:=rfl
def s15_d_4:List (List Nat):=[[y6,y0,y3,y1,y2],[y5u,y0,y3,y1,y2],[yc,y0,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4:LN true s15_T 4 s15_d_4:=lSF (nl:=2) (nx:=s15_x_3) (dH s15_P 9 9 [0x100341233]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4:=t16 s15_d_4
theorem s15_n_4:3=s15_d_4.length:=rfl
def s15_d_5:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5:LN true s15_T 5 s15_d_5:=lSF (nl:=3) (nx:=s15_x_4) (dH s15_P 14 18 [0x12425e1060e15e10e5]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 6:=lSr s15_B s15_l_5 (by decide +kernel)

def s16_T:=0x28ec28ec28ec28ec
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=1) s16_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=8) s16_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=4) s16_B s12_B s12_L (by decide +kernel)) zN))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(1,[]),(0,[(0,0,2)])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[4,8,32,64,128,2048,8192]
def s16_QM:List Nat:=[1,2,16,256,512,1024,4096,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[2,0,4,5,3,1,6]]
def s16_d_3:List (List Nat):=[[y1g,y3,y1,y2],[y0,y3,y7H,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3:=t16 s16_d_3
theorem s16_n_3:2=s16_d_3.length:=rfl
def s16_d_4:List (List Nat):=[[y0,y7,y3,y1,y2],[y5v,y0,y3,y1,y2],[y0,yp,y3,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=lSF (nl:=2) (nx:=s16_x_3) (dH s16_P 8 8 [0x12034400]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4:=t16 s16_d_4
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=3) (nx:=s16_x_4) (dH s16_P 10 12 [0x1eb2553060e5]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 6:=lSr s16_B s16_l_5 (by decide +kernel)

def s17_T:=0x2ac02ac02ac02ac0
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=1) s17_B s3_B s3_L (by decide +kernel)) zN
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[],[1]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[64,128,512,2048,8192]
def s17_QM:List Nat:=[1,2,4,8,16,32,256,1024,4096,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[0]]
def s17_d_4:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=0) (nx:=[]) (dH s17_P 2 3 [0xe4]) s17_cfg (LN0 true s17_T 3) rfl rfl (by decide +kernel)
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
def s18_d_3:List (List Nat):=[[y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 1 1 [0x0]) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 4:=lSr s18_B s18_l_3 (by decide +kernel)

def s19_T:=0x7e2ea6207e2ea62
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,3,11),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(0xcccccccccccccccc,8,[2,0,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xff00ff00ff00ff00,7,[0,1,2,4],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[4,3,1,2],true),(0xf0f0f0f0f0f0f0f,6,[3,0,4,1],false),(0x5555555555555555,5,[1,3,4,2],false),(0x3333333333333333,4,[0,3,4,2],false),(0x4444444444444444,4,[2,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[3,4,1],true),(0x5500550055005500,4,[1,4,2],false),(0x5555000055550000,4,[1,3,2],false),(0xf000f000f000f00,4,[0,4,1],false),(0xf000f000f000f0,4,[4,0,1],false),(0xf0f00000f0f0,4,[3,0,1],false),(0xff000000ff,4,[2,0,1],false),(0xaaaa0000aaaa0000,3,[3,1,2],true),(0x3300330033003300,3,[0,4,2],false),(0x3333000033330000,3,[0,3,2],false),(0xcccc0000cccc,3,[3,2,0],false),(0xf0f00000f0f0000,3,[3,0,1],false),(0xff000000ff0000,3,[2,0,1],false),(0x8080808080808080,3,[3,4],false),(0x4400440044004400,3,[2,4],false),(0x4444000044440000,3,[2,3],false),(0xc000c000c000c00,3,[0,4],false),(0xf0000000f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=2) s19_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=4) s19_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=8) s19_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=16) s19_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=1) s19_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s19_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s19_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) s19_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=2) s19_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=3) s19_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=5) s19_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s19_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=16) s19_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s19_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=4) s19_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s19_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s19_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=17) s19_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=8) s19_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=16) s19_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=2) s19_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=16) s19_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=16) s19_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=7) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=10) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=18) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=10) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) s19_B s0_B s0_L (by decide +kernel)) zN)))))))))))))))))))))))))))
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,1,0)]),(0,[(1,1,0)]),(0,[(2,1,0)]),(0,[(3,1,0)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(6,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(0,0,1)]),(5,[(0,1,3)]),(14,[]),(15,[]),(13,[]),(23,[]),(16,[]),(27,[]),(2,[(1,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(1,[(2,0,2)]),(1,[(2,0,3)]),(3,[(0,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(26,[]),(2,[(3,2,3)]),(8,[]),(24,[]),(25,[]),(4,[(0,3,0)]),(4,[(0,1,0)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(1,[(2,1,3)]),(0,[(1,1,0),(2,1,3)]),(1,[(2,1,2)]),(0,[(1,1,0),(0,0,3)]),(0,[(1,1,0),(0,4,2)]),(0,[(1,1,0),(0,4,3)]),(0,[(1,1,0),(0,2,3)]),(3,[(1,0,3)]),(2,[(1,0,3)]),(0,[(3,1,0),(3,4,3)]),(17,[]),(5,[(2,1,2)]),(0,[(0,1,2),(3,4,0)]),(2,[(3,0,3)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(2,[(1,2,3)]),(0,[(1,1,2),(0,4,3)]),(0,[(1,1,2),(2,4,3)]),(3,[(3,0,3)]),(5,[(0,1,2)]),(3,[(1,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(2,1,3),(1,4,0)]),(0,[(2,1,3),(3,4,0)]),(0,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(0,0,2),(3,4,3)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,0,2),(0,4,3)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,0,2),(3,4,3)]),(0,[(0,0,3),(1,1,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(3,0,3),(3,4,2)]),(0,[(3,0,3),(0,2,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(3,1,4)]),(20,[]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(3,0,4)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,2,3),(3,4,1)]),(19,[]),(21,[]),(18,[]),(7,[]),(3,[(0,2,3),(2,1,4)]),(4,[(2,1,0)]),(4,[(0,3,0),(2,2,4)]),(4,[(0,3,0),(0,1,0)]),(4,[(3,1,0)]),(2,[(1,0,2),(0,1,4)]),(3,[(1,0,2),(0,1,4)]),(4,[(1,1,0)]),(2,[(1,0,2),(0,4,3)]),(3,[(1,0,2),(0,4,3)]),(0,[(1,1,0),(0,4,2),(0,5,3)]),(0,[(1,1,0),(0,4,2),(3,5,3)]),(0,[(1,1,0),(0,4,2),(0,2,3)]),(0,[(1,1,0),(0,4,3),(3,5,2)]),(0,[(1,1,0),(0,4,3),(0,2,3)]),(0,[(1,1,0),(0,2,3),(2,4,5)]),(3,[(3,0,2),(0,4,3)]),(3,[(3,0,2),(1,4,3)]),(3,[(3,0,2),(2,3,4)]),(0,[(0,1,2),(1,4,0)]),(2,[(3,0,3),(3,4,1)]),(3,[(1,0,3),(3,2,4)]),(3,[(0,1,2),(1,0,4)]),(3,[(3,0,3),(3,4,1)]),(3,[(2,1,3),(1,4,0)]),(5,[(1,1,2)]),(3,[(0,1,2),(0,2,3)]),(3,[(0,2,3),(2,0,4)]),(2,[(1,0,3),(3,2,4)]),(3,[(0,1,2),(3,2,3)]),(3,[(0,2,3),(1,0,4)]),(22,[]),(5,[(3,1,2)]),(3,[(2,1,3),(1,4,2)]),(3,[(2,1,3),(2,1,2)]),(3,[(2,1,3),(3,4,2)]),(2,[(3,2,3),(1,4,0)]),(3,[(3,2,3),(1,4,0)]),(3,[(0,2,3),(0,4,1)]),(3,[(3,2,3),(0,1,4)]),(3,[(3,2,3),(3,4,1)]),(0,[(3,0,3),(3,4,2),(0,2,3)]),(2,[(1,2,3),(0,1,4)]),(3,[(0,2,3),(1,2,3)]),(3,[(2,2,3),(3,2,3)]),(7,[(0,1,2)]),(4,[(0,3,0),(2,1,0)]),(4,[(2,1,0),(3,4,2)]),(2,[(1,0,3),(3,0,4)]),(3,[(0,2,3),(1,2,3),(3,4,5)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,5,6,9,11,13,14,15,17,21,22,23,24,25,26],[0,2,3,4,7,8,10,12,16,18,19,20,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,32,64,512,2048,8192,16384,32768,131072,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def s19_QM:List Nat:=[1,4,8,16,128,256,1024,4096,65536,262144,524288,0x100000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 162 162 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[42,40,54,51,34,33,55,4,5,1,3,2,57,0,111,31],[26,103,36,48,45,61,59,108,70,76,109,101,47,10,14,69],[44,62,30,110,50,18,118,22,43,46,52,115,56,90,112,58],[49,16,64,83,60,13,17,142,117,72,6,28,9,7,855,25],[162,39,77,12,163,164,129,134,73,165,170,113,71,65,75,81],[102,35,29,166,167,178,179,211,68,84,99,116,335,423,78,79],[8,37,11,21,184,223,362,172,174,183,185,186,187,266,309,104],[169,180,189,190,194,203,206,143,227,235,256,262,263,264,267,280],[132,135,336,15,171,176,177,188,196,198,204,207,226,232,233,237],[248,250,257,261,273,278,282,287,289,292,294,320,321,345,346,387],[408,66,473,477,847,20,173,175,181,182,192,197,201,215,219,225],[230,231,236,241,249,252,255,259,265,272,275,279,288,293,295,297],[299,302,318,319,322,323,324,325,348,355,358,363,373,383,384,388],[393,399,409,415,417,418,426,455,456,523,100,168,191,193,195,199],[200,202,210,213,214,220,221,229,234,244,253,254,260,269,274,281],[283,284,291,298,305,307,308,312,315,326,330,339,340,342,344,350],[351,353,366,369,371,374,377,385,389,391,392]]
def s19_d_3:List (List Nat):=[[y4h,y1,y5,y2d],[yK,y1,y3w,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3:=t16 s19_d_3
theorem s19_n_3:2=s19_d_3.length:=rfl
def s19_d_4:List (List Nat):=[[y1H,y6,y8,y2,y4],[y1H,y6,y8,y5,y2],[y1H,ym,y6,y2,y4],[y0,y7,y5y,y2,y4],[y6,y3x,y8,y5,y2],[yf,y6,y8,y2,y1a],[y27,y6,y7,y2,y4],[yf,y7,y36,y2,y4],[y3y,y6,y0,y2,y4],[y3,yr,y3z,y5,ya],[yb,yt,y28,y0,y3],[y37,y3,y1,y5,y2d],[yd,y4h,y1,y5,ya],[yB,yK,yv,y1,y5],[yB,yK,y1,y5,yD],[yt,yB,yK,y1,y5],[yG,yB,yK,y1,y5],[y0,yK,y4i,y1,y5],[yd,yK,y1,y13,y5],[y4j,y0,yK,y1,y5],[yb,y3y,y0,y3,y2],[yB,y3,y38,y1,y5],[yb,y3,y1,y3w,y5],[y2P,yB,y3,y1,y5],[y3,y1,y4k,y5,ya],[y1T,yB,y3,y1,y5],[y1U,yB,y3,y8,y5],[yB,y0,y1m,y8,y5],[y1T,y0,y3,y1,y7I]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=2) (nx:=s19_x_3) (dH s19_P 14 28 [0xf05f05f0922bcbc22f09bcf093e1]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4:=t16 s19_d_4
theorem s19_n_4:29=s19_d_4.length:=rfl
def s19_d_5_0:List (List Nat):=[[y6,y0,y7,y5z,y2,y4],[y5A,y6,y0,y7,y2,y4],[y6,y0,y7,y3A,y5,y4],[y5B,y6,y0,y7,y2,y4],[y6,y0,y7,y3B,y5,y2],[y6,y0,yj,y8,y5,y2],[y6,y0,y1,y7J,y2,y4],[y6,y5C,y0,y7,y2,y4],[y6,y39,y0,y7,y5,y4],[y5D,y6,y0,y7,y2,y4],[y6,y2Q,y0,y7,y5,y2],[ym,y0,y3,y2,y3C,y4],[y6,y7K,y1,y2,y4],[y7L,y6,y1,y2,y4],[y6,y7M,y1,y2,y4],[y6,y0,y1,y5E,y2,y4],[y9,y6,y0,y1c,y1,y4],[y9,y6,y0,yY,y1,y2],[y9,y0,y4l,y1,y2,y4],[y7N,y0,y3,y1,y2,y4],[y1H,y6,y7,y1,y2,y4],[y6,yy,y8,y5,y2,y4],[y6,yy,y8,y5,y2],[yn,y6,yy,y8,y2],[ym,y6,yy,y5,y2,y4],[yA,ym,y6,yy,y2,y4],[y1H,y6,y1,y5,y2,y4],[y1H,y6,y1,y2,y4],[y4m,yy,y1,y2,y4],[y6,y7,y1,y2,y3D,y4],[y0,y7,y1V,y5,y2,y4],[yn,y0,y7,y1V,y2,y4],[yH,y6,y0,y7,y5,y2],[yn,yH,y6,y0,y7,y2],[y16,y6,y0,y7,y5,y4],[y6,y7,y8,y5,y2,ya],[yf,y6,y7,y8,y5,y2],[y6,y0,y8,y5,y2,y1a],[y5F,y0,y7,yT,y2,y4],[y6,y0,y7,yT,y5,y4],[yA,y6,y0,y7,yT,y4],[y1t,y6,y1,y2,ya,y4],[y6,y7,yv,y2,ya,y4],[y6,y3x,y1,y5,y2,y4],[yf,y6,y1,y2,y1a,y4],[yf,y1t,y6,y1,y2,y4],[yf,y6,y7,yv,y2,y4],[yf,yG,y6,y7,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0:LN true s19_T 5 s19_d_5_0:=lSF (nl:=29) (nx:=s19_x_4) (dH s19_P 88 13 [0x1e26110331e221316e52e366220e011f0563e166d0f09d0d011336e2363e31f0a61f0911f05f0a2fd09f6e1112131f0e0d0f180f19f19d01e3fa01b1f18b12f1,0x9b1b11f352fa0]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1:List (List Nat):=[[y6,y0,yv,y2,y1a,y4],[y1t,yG,y6,y0,y2,y4],[y0,y7,y36,y5,y2,y4],[y9,y0,y1,y1V,y2,y4],[y0,y3,y1,y5y,y2,y4],[y9,y0,y1,y3E,y2,y4],[y7O,y0,y3,y1,y5,y2],[y9,y6,y8,y1,y2,ya],[y3F,y0,y3,y8,y5,y2],[y6,y0,y1m,y8,y5,y2],[yQ,y9,y6,y1,y2,ya],[yP,y0,y1,y2,y1I,y4],[y7P,y0,y3,y1,y2,y4],[y1A,y3,y1,y13,y2,y4],[y6,y1h,y1,y2,ya,y4],[y9,y6,y1,yE,ya,y4],[y9,y6,y1,y2,yL,ya],[yP,y6,y1,y2,ya,y4],[y27,y6,y3,y1,y2,y4],[y1B,y6,y1,y5,ya,y4],[y1W,y6,y1,y5,y2,ya],[yf,y6,y1h,y1,y2,y4],[yf,y3,y1,y36,y2,y4],[yf,yP,y6,y1,y2,y4],[yf,y3F,y3,y1,y2,y4],[yf,y6,y1m,y1,y2,y4],[yf,y6,y2R,y1,y2,y4],[y6,y0,y1h,y2,yD,y4],[y9,y0,y1,y36,y2,y4],[y9,y6,y1,y13,y2,y4],[y9,y3F,y0,y1,y2,y4],[y9,y6,y2x,y1,y2,y4],[y9,y0,y1,y7Q,y2,y4],[y6,y0,y1m,yv,y2,y4],[y4n,y6,y0,y3,y2,y4],[yt,y5G,y0,y3,y2,y4],[ym,y0,y3,y2,y4o,y4],[yI,y0,y1,y5,y2,y1X],[yI,ye,y1,y5,y2,ya],[yf,yI,ye,y1,y5,y2],[y0,y3,y8,y2,y1X,yD],[y0,y3,y1,y7R,y5,y2],[yP,y0,y1,y2,y1X,y4],[y0,y3,y7S,y1,y2,y4],[yP,ye,y1,y2,ya,y4],[y27,ye,y3,y1,y2,y4],[yf,yP,ye,y1,y2,y4],[y4n,ye,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1:LN true s19_T 5 s19_d_5_1:=lSF (nl:=29) (nx:=s19_x_4) (dH s19_P 34 58 [0x1f0ff0f1f3513e0f0e3e003d00e1fa000f350110f0f30e013e70fd0a10]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_2:List (List Nat):=[[y7T,y2e,y0,y2,y4],[y7U,y2e,y0,y2,y4],[y2e,y0,y3,y2,y7V,y4],[y0,y3,y8,y2f,y5],[yb,yi,yj,y1,y5],[yi,y0,yj,y8,y5],[y0,yj,yr,y5,y2],[y0,y3,yr,y1l,y5],[yd,y0,yj,y8,y5],[y0,yj,y1n,y5,y2],[y7W,y0,yj,y2,y4],[y3a,y0,yj,y8,y5],[yf,yj,y7X,y1,y2,y4],[yf,y7Y,yj,y1,y2,y4],[y0,y3,y1,y3b,y5,y5H],[yd,y3G,y0,y1,y5],[y0,y3,y1,y1Y,y2,yU],[yB,y3,y1,y5,yU,y4],[yd,ym,y0,y3,yU,y4],[yd,y0,y3H,y1,yU,y4],[y5I,y0,y3,y1,y5],[yI,yR,y0,y1,y5],[y7Z,y3,y1,y5,ya,y4],[yR,y14,y1,y5,ya,y4],[y80,y2y,y0,y3,y1,y4],[y0,y3,y1,y3z,y5],[y0,y3,yr,y3z,y5],[yc,y3,yr,y5,ya],[yc,y0,y3,yr,y5,y3I],[yb,y3J,y3,y1,y5],[y0,y3,y1,y5J,y5],[yc,y3,y1,y5,y4p,ya],[yl,y3J,y3,y1,y5,ya],[y81,y3,y1,y5,ya,y4],[yi,y37,y3,y1,y5],[yb,yi,y1o,y1,y5],[yi,y0,y3,y38,y1,y5],[yb,y0,y3,y5K,y1,y5],[yb,y0,y3,yv,y1,y1u],[yb,yi,yP,y0,y1,y5],[yb,yt,y0,y3,y1,y1u],[yb,yi,yt,yG,y0,y3],[yi,y2P,y0,y3,y1,y5],[yb,y28,y0,y3,y1,y5],[y28,y0,y7,y3,y5,y4],[yl,y28,y0,y3,y1,y5],[yV,y3,y1,y5,y1u],[y5L,y0,y3,y1,y5,y1u]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_2:LN true s19_T 5 s19_d_5_2:=lSF (nl:=29) (nx:=s19_x_4) (dH s19_P 153 73 [0x3e120e03e10e022020e03bc00303e100330e020220e02e00220e02e000360e130e5303e00e11100360e130e22e0020e03e10e3220e22e30e02e20e12e3f492,0xe400d8bf02f4922d0d02e01d8d80220220e322002202033233f2c3e00f2c302e00e022303]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_3:List (List Nat):=[[y5L,y0,y3,y1,y5],[yi,y1T,y0,y3,y1,y5],[y28,y0,y3,y1,y1u,y4],[yi,yP,y0,y1,ya,y4],[y9,y28,y0,y3,y1,y4],[yt,y28,y0,y3,y4],[yX,y14,y1,y5,y2,ya],[y2z,y82,y0,y1,y2],[yk,y3,y1,y5,y2d,ya],[yd,y37,y3,y1,y5,ya],[y4h,y3,y1,y5,y2,ya],[y4q,y5M,y0,y1,yE,y4],[yB,yK,y1,y5],[yd,y0,yK,yv,y1,y5],[yd,y0,yK,y1,y5,yD],[yd,yt,y0,yK,y1,y5],[yd,yG,y0,yK,y1,y5],[yK,y3,y1,y13,y5,y2],[y16,y0,yK,y3,y1,y5],[y9,y0,yp,yr,y5],[yB,y3,yr,y5],[y83,y0,y3,yr,y5],[y3c,y0,y3,yr,y5,ya],[y3c,y0,y3,y5,y3I],[y1T,y0,y3,yr,y5,y2],[y1o,y0,yr,y5,y2],[y0,y3,yr,y84,y5,y2],[y3,yy,y1,y5,y1Y,y2],[yb,y0,y3,yv,y2,y1a],[yb,y1t,yG,y0,y3,y2],[y0,y7,y3,y38,y5,y2],[yb,y16,y0,y7,y3,y5],[y2P,y0,y7,y3,y5,y2],[yb,yB,y3,yv,y1,y5],[yb,yB,y3,y1,y5,yD],[yb,yt,yB,y3,y1,y5],[yb,yG,yB,y3,y1,y5],[yd,y0,y3,y38,y1,y5],[yb,y0,y3,y4i,y1,y5],[yb,yd,y3,y1,y13,y5],[yd,y2P,y0,y3,y1,y5],[yb,y4j,y0,y3,y1,y5],[yb,yP,y0,y1,y2,ya],[y0,y3,y85,y1,y5,y2],[yb,y0,y3,y1h,y2,yD],[y9,y2P,y0,y3,y1,y2],[y1H,y0,y3,y8,y2,y4],[yf,y3,yy,y8,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_3:LN true s19_T 5 s19_d_5_3:=lSF (nl:=29) (nx:=s19_x_4) (dH s19_P 128 93 [0x3303e203e10e220e130330f2cf6b2f6bf2d2f2d2ef20f6cf4af4bf1af6cf1bf3622bcf4abc2f4bf6df1af36bc3e20220e02ef203e102e03e12233003e60202,0xe021120e1203f6ef6e3f6cf2e3f2922bcf4a3e0bc223f4b3f2ff1a3f2ebcf1b32f363f29f2f3f6d3303f6e0f0530]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_4:List (List Nat):=[[y1H,y0,y3,y8,y5,y2],[y1H,ym,y0,y3,y2,y4],[y0,y7,y14,y8,y5,y2],[y1T,y0,y7,y3,y5,y2],[y0,y3x,y3,y8,y5,y2],[yf,y0,y3,y8,y2,y1a],[y86,y0,y3,y5,y2,y1a],[y4r,y0,y7,yT,y2,y4],[y0,y7,y14,yv,y2,y4],[y27,y0,y7,y3,y2,y4],[y3y,y0,y3,y2,y1a,y4],[y3y,y0,y3,y2,y4],[y0,y3,y1,y4k,y5],[y0,y3,y8,y1,y5,y2d],[yB,y3,y8,y1,y5,ya],[yB,y0,y3,y8,y5,yD],[y0,y3,yv,y1,y2d,y4],[yt,y0,y3,y1,y2d,y4],[y87,y3,y1,y5,ya,y4],[y0,y3,y1,y3w,y5,y4],[yB,y3,y1,y13,y5,y4],[yP,yB,y0,y1,y5,y4],[yH,yB,y0,y3,y1,y5],[y1U,yB,y3,y1,y5,y4],[yB,y0,y1m,y1,y5,y4],[y0,y88,y3,y1,y5,y4],[yB,y2x,y3,y1,y5,y4],[y0,y3,y1,y5N,y5,y4],[yI,y0,y1,y5,y4s],[yd,yI,y0,y1,y5,ya],[yf,yd,yI,y0,y1,y5],[y89,y0,y3,y1,y5],[yd,y1T,y0,y3,y1,y5],[yd,y0,y1J,y8,y1,y5],[yd,y1U,y0,y3,y8,y5],[yd,y0,y1m,y8,y5],[yd,y0,y5O,y1,y5],[y0,y5P,y3,y1,y5,y4],[yd,y4t,y0,y1,y5],[yd,y27,y0,y3,y1,y4],[y3,y1,y3w,y13,y5,y4],[yW,yC,y2A,y1,y2,y4],[yt,y1p,y3,y1,y2,ya],[y8a,y0,y3,y1,y5,y2],[y8b,y0,y3,y1,y5,y2],[yf,y0,y3,y1n,y2,yD],[y1U,y0,y3,y1n,y5,y2],[yC,y0,y1,y4u,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_4:LN true s19_T 5 s19_d_5_4:=lSF (nl:=29) (nx:=s19_x_4) (dH s19_P 73 125 [0xf09f0ad0e0f18d0f191fa00f0f3030f6e3e1f304002e1f30f313f4cf3722f292bc23f4cbcf37bce003220e23e0002f31202f4c3f373e00e03020e0f292233]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_5:List (List Nat):=[[y5Q,yC,y0,y1,y2,y4],[yl,y3K,y0,y1,y5],[yl,y27,y0,y3,y1,y2],[y9,y1T,y0,y3,y1,y2],[y8c,y1T,y0,y3,y1,y5],[y4v,y0,y3,y8,y5,y2],[y5R,y3,y1,y2,ya,y4],[y3L,y14,y1,y2,ya,y4],[y4w,y3,y1,y2,ya,y4],[y2B,y14,y3,y1,y2,y4],[y5R,y2B,y3,y1,y2,y4],[y2B,y4w,y3,y1,y2,y4],[y8d,y3,y1,y2,ya,y4],[y0,y14,y1h,y1,y2,y4],[y8e,y0,y3,y1,y2,y4],[y3M,yP,y1,y2,ya,y4],[y3N,yP,y1,y2,ya,y4],[y1J,y3,y1,y13,y2,y4],[yf,y4w,y1o,y1,y2,y4],[yf,y3O,y3,y1,y2,y4],[yf,y3M,yP,y1,y2,y4],[yf,y3N,yP,y1,y2,y4],[yf,y4v,y3,y1,y2,y4],[y8f,y0,y3,y1,y2,y4],[y1K,y0,y1m,y1,y2,y4],[y9,y3O,y1,y13,y2,y4],[y8g,y3,y1,y2,y4],[y0,y3,y8h,y1,y2,y4],[y8i,y0,y3,y1,y2,y4],[y0,y3,y8j,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_5:LN true s19_T 5 s19_d_5_5:=lSF (nl:=29) (nx:=s19_x_4) (dH s19_P 11 15 [0x220e1f38220e2]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5:List (List Nat):=((s19_d_5_0 ++ (s19_d_5_1 ++ s19_d_5_2)) ++ (s19_d_5_3 ++ (s19_d_5_4 ++ s19_d_5_5)))
theorem s19_l_5:LN true s19_T 5 s19_d_5:=(LNa (LNa s19_l_5_0 (LNa s19_l_5_1 s19_l_5_2)) (LNa s19_l_5_3 (LNa s19_l_5_4 s19_l_5_5)))
def s19_x_5:=t16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5:270=s19_d_5.length:=by decide +kernel
def s19_d_6_0:List (List Nat):=[[ye,y6,y0,yv,y1,y2,y4],[yH,ye,y6,y0,y1,y2,y4],[y16,ye,y6,y0,y1,y2,y4],[ye,y6,y0,y8,y1,y5,y2],[yt,ye,y6,y0,y1,y2,y4],[y8k,y0,y3,y2,y4],[y0,y3,y1,y5,y2,y8l,y4],[y0,y3,y1,y8m,y2,y4],[y2C,y0,y7,y1C,y2,y4],[y2C,y0,yj,y1,y2,y4],[y0,y3,y4x,y1C,y2,y4],[y0,y3,y1,y8n,y2,y4],[y2D,y0,yj,y1,y2,y4],[y6,y0,y7,y3A,y2,y4],[y6,y0,y7,y3B,y2,y4],[y6,y0,y7,y1C,y5,y2,y4],[y6,y0,yj,y8,y2,y4],[y6,y0,yj,y1,y5,y2,y4],[y6,y0,y3,y8,y1C,y5,y2],[y6,y0,y3,y1,y5z,y2,y4],[y5A,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y3A,y5,y4],[y5B,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y3B,y5,y2],[y9,y6,y0,y1,y1C,y2,y4],[yt,y6,y0,y3,y1C,y2,y4],[y8o,y6,y0,y3,y1,y2,y4],[y4y,y6,y0,y1,y2,y4],[y6,y5C,y0,y3,y1,y2,y4],[y6,y39,y0,y7,y2,y4],[y6,y39,y0,y3,y1,y5,y4],[y29,y6,y2Q,y0,y1,y2,y4],[y29,y6,y0,y1,y2,y4],[y5D,y6,y0,y3,y1,y2,y4],[y6,y2Q,y0,y7,y2,y4],[y6,y2Q,y0,y3,y1,y5,y2],[y15,y6,y0,y7,y5,y2,y4],[y6,y0,y3,y1,y2,y3C,y4],[y9,y15,y6,y0,y1,y2,y4],[y15,y0,y3,y2,yZ,y4],[y15,y0,y3,y2,yZ],[ym,y15,y0,y3,y5,y2,y4],[y0,y3,y1,y5,y2,y3C,y4],[y0,y3,y1,y2,y3C,y4],[y15,y0,y3,y5,y2,yD,y4],[y8p,y0,y3,y1,y2,y4],[y8q,y0,y3,y1,y4],[y1e,y0,y3,y1,y2S]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0:LN true s19_T 6 s19_d_6_0:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 366 28 [0x2112120e032e01201ef212efc031e204e2220021e4226e41e406e011316ea3e11b7b71e02e1002e14e12ef504402e001e02e21e321b702e11e0662e1001e02e,0x31e7f05f09f0a21e46e01e5f05f0e11f186126121b7f051f0af181e101600130016e01b71e1f19661200602b1b121b3f1902303f1912212012f052b3e0112f09,0x2211021f0a10112f0e2211041f1811b7b3fa0b3e232010b31e201e02e20e01e000bce0120122b3b3f351e8211f353e0f0f3021102bcbcf0f010e11e001e06e20,0xe01e0c8e0112f491e7f35f491e1f2c6e01103c8c8f2c1f35f0ff2c12130021b31e1301ef002ef201ef602e43f6b3443e003320203e8f6b3e60e03320023ef204,0xe31e52ef601e201101e30e21ef60]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1:List (List Nat):=[[y1e,y6,yy,y1,y2,y4],[y1b,y3,y2E,y2,y4],[yR,y0,y2E,y2,y4],[y0,y3,y8r,y1,y2,y4],[y1W,y6,y0,y1,y2,y2S,y4],[y1W,y6,y0,y1,y2,y4],[y1W,y6,y0,y1,y2,y2S],[y2C,y6,yy,y1,y2,y4],[y8s,y0,y3,y1,y2],[y1q,y0,y3,y1,y2T],[y1q,y6,yy,y1,y2,y4],[y0,y3,y5S,y1,y2,y4],[y1B,y6,y0,y1,y2T,y2,y4],[y1B,y6,y0,y1,y2,y4],[y1B,y6,y0,y1,y2T,y4],[y2D,y6,yy,y1,y2,y4],[y6,y0,y3,y8,yq,y5,y2],[y6,y0,y3,y1,y5T,y2,y4],[y5U,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y1l,y5,y4],[y5V,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y1Z,y5,y2],[y9,y6,y0,y1,yq,y2,y4],[y5W,y6,y0,y3,y1,y2,y4],[y6,y0,y3d,y3,y1,y2,y4],[y6,y0,y1c,y3,y1,y5,y4],[y3e,y6,y0,y3,y1,y2,y4],[y6,y0,yY,y3,y1,y5,y2],[y0,y3,y4l,y8,y2,y4],[y0,y3,y4l,y1,y5,y2,y4],[y6,y0,y3,y1,y2,yU,y4],[y9,yh,y6,y0,y1,y2,y4],[y1W,y6,y0,y1,y2,yL],[y1B,y6,y0,y1,yE,y2,y4],[y1B,y6,y0,y1,yE,y4],[y0,y3,yr,y8t,y2,y4],[y6,y7,yy,y1,y5,y2,y4],[y6,yy,y8,y2,y4],[ym,y6,yy,y2,y4],[y6,yy,y1,y5,y2,y4],[y6,yy,y1,y2,y4,y1v],[yn,y6,yy,y1,y2,y4],[yA,y6,yy,y1,y2,y4],[y1g,y6,y7,y1,y5,y2,y4],[y0,y7,y1V,y2,y4],[yH,y6,y0,y7,y2,y4],[y6,y0,y7,yg,y5,y2,y4],[yn,y6,y0,y7,yg,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1:LN true s19_T 6 s19_d_6_1:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 557 10 [0x2e01331e121b71126e11e0226efe00eb2efe00e71e3001ea2e30e610e01201e001e021e501e02201e001e021e601101e32e31f2d1e326e11e02e21316ef411e2,0x1101e20e11ef602e01f6c1e12e21e122122662e10e11e90ea10e11201e001e021e501e0006601e001e061e501e101e06e51f4a1e221b72e21e22e0166223033,0xf190120122b3b3112e01102110112e011041e1b3f4b320102b31b10120122b3021102bcbcf1abc112e01103c8c8f1b1e4331001131411331201f3601f6d10204,0x301202b31e1f362f1a6f1b01e001e021e501e32e0010e11601e001e061e501e00016ed3e11b7b70112e11101220144223131331f6e313e21b7e161316e13166d,0x1e53e11e0f2ef2936f2f31ebb71ef30f3066f313321216622b1e2f4cf37b1e231313f2ef293f30662e0662232e1fd077e13633b71212126e0226e21166f38611,0xf10361e063b76b1223322f10f1036f2f6e1266112211f202113e1b12322f20f203f313e06b1fa111331331ef51f6f2fa221e33e100b7b7f39fa3f6f121331f39,0x1213fa2fa3]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2:List (List Nat):=[[y6,y0,y7,y2a,y2,y4],[yu,y6,y0,y7,y5,y2,y4],[yn,yu,y6,y0,y7,y2,y4],[y16,y6,y0,y7,y2,y4],[y6,y0,y7,y8,y5,y2,y4],[y6,y0,y7,y8,y5,y2],[yn,y6,y0,y7,y8,y2],[y6,y0,y7,yT,y2,y4],[ym,y6,y0,y7,y5,y2,y4],[yA,ym,y6,y0,y7,y2,y4],[y6,y7,y1,y5,y2,ya,y4],[yf,y6,y7,y1,y5,y2,y4],[yf,y6,y7,y1,y2,y4],[y6,y0,y1,y5,y2,y1a,y4],[y1t,y6,y0,y1,y5,y2,y4],[y6,y0,y7,yv,y5,y2,y4],[yG,y6,y0,y7,y5,y2,y4],[y4m,y0,y7,y1,y2,y4],[y0,y3,y1,y1V,y2,y4,y2U],[yH,y0,y3,y1,y1V,y2,y4],[y0,y3,y1,y1V,y5,y2,y4],[yn,y0,y3,y1,y1V,y2,y4],[y3P,yH,y0,y3,y1,y2,y4],[yP,y6,y0,y1,y2,y4],[yH,y6,y0,y3,y1,y2,y4],[yH,y6,y0,y3,y1,y5,y2],[yn,yH,y6,y0,y3,y1,y2],[y9,y6,y0,yg,y1,y2,y4],[y3Q,y6,y0,y1,y2,y1L,y4],[y3Q,y6,y0,y1,y2,y4],[y6,y0,y1y,y1,y5,y2,y4],[y9,yu,y6,y0,y1,y2,y4],[y0,y3,y1,y3E,y5,y2,y4],[y16,y6,y0,y3,y1,y5,y4],[y9,y6,y0,y8,y1,y2,y4],[y0,y3,y8,y1,y5,y2,y1I],[y1A,y0,y3,y8,y1,y5,y2],[y6,y3,y8,y1,y5,y2,ya],[yf,y6,y3,y8,y1,y5,y2],[y9,y6,y0,y8,y1,y5,y2],[y6,y0,y3,y8,y5,y2,yD],[y5X,y6,y0,y1,y2,y4],[y6,y0,y3,y1,y5,y3f,y2],[yQ,y0,y3,y1,y5,y2,y1I],[yQ,y6,y3,y1,y5,y2,ya],[yQ,y9,y6,y0,y1,y5,y2],[y4z,y0,y3,y1,y5,y2,y4],[yA,y4z,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2:LN true s19_T 6 s19_d_6_2:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 407 98 [0x3e11e53e01331331213e0112331e033113e3f4d30f2e161331f4d633f193003e066d03f2933f70f4e661fa43e36e1116363e060e03e063f2f3e1001e0fa51ea3,0xb7f71fa613f7130f30161b76b71fa60f3101f3ab1f4f1f702fd0cd10f3bf50fd0d0fd0d1f4e1121e02e10e022002e2661f3bb1fa712fa430b11f3af503f1c3fd,0xd4f4ffd0d02fa731f4df393f7131fd0d11f1c2e00e0220022b3f38b3e02e06e1b70401200112b70b812f6f2fa8130140020413011fa9fa2044120b80b7e2310,0x3313ea0bfbf00112b702203f390230fa303fa82010e21e00b61123e1200220e31213e10300141f721301200202e10c9f4d03f7220120fd0d803033203032e00e,0xf70fd0d912020e0f4e2203200fd0d922030fd0daf7301e003113e600220330030e0faa0e0faa012002021bf011f3cf3c2]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_3:List (List Nat):=[[y6,y0,y1i,y1,y5,y2,y4],[y5F,y0,y3,yT,y1,y2,y4],[y6,y0,y3,yT,y1,y5,y4],[yA,y6,y0,y3,yT,y1,y4],[y9,ym,y6,y0,y1,y2,y4],[yt,ym,y6,y0,y3,y2,y4],[ym,y6,y0,y3,y2g,y2,y4],[y9,y6,y0,y1,y2,y1I,y4],[y0,y3,yv,y1,y2,y1I,y4],[yt,y0,y3,y1,y2,y1I,y4],[y0,y3,y1,y5,y2T,y1I,y4],[y0,y3,y1,y5,y2,y2S,y1I],[y0,y3,y1,y5,y2,y1I,y4],[y1A,y0,y3,yv,y1,y2,y4],[y1A,y0,y3,y1,y2,yD,y4],[y1A,yt,y0,y3,y1,y2,y4],[y1A,yG,y0,y3,y1,y2,y4],[y6,y3,y1,y5,y2,ya,y4],[y6,y1o,y0,y1,y5,y2,y4],[y9,y4A,y6,y0,y1,y2,y4],[y9,y6,y0,y1,y2,ya,y4],[y9,y6,y1,y5,y2,ya,y4],[y9,y6,y1,y2,ya,y4],[y6,y3,yv,y1,y2,ya,y4],[yt,y6,y3,y1,y2,ya,y4],[y6,y3,y1,y5,yE,ya,y4],[y6,y3,y1,y5,y2,yL,ya],[yf,y9,y6,y1,y5,y2,y4],[yf,y9,y6,y1,y2,y4],[yf,y6,y3,yv,y1,y2,y4],[yf,y6,y3,y1,y2,yD,y4],[yf,yt,y6,y3,y1,y2,y4],[yf,yG,y6,y3,y1,y2,y4],[y0,y3,y8u,y1,y5,y2,y4],[y9,y1D,y6,y0,y1,y2,y4],[y6,y0,y1h,y1,y5,y2,y4],[y9,y6,y0,yv,y1,y2,y4],[y9,y6,y0,y1,y2,yD,y4],[y9,yt,y6,y0,y1,y2,y4],[y9,yG,y6,y0,y1,y2,y4],[y9,y1o,y0,y1,y2,y4],[y9,y6,y0,y1M,y1,y2,y4],[y9,y6,y1M,y1,y2,y4],[y9,y6,y1K,y1,y2,y4],[y9,y6,y0,y1,y3R,y2,y4],[y9,y6,y0,y1h,y1,y2,y4],[y0,y3,y1,y36,y5,y2,y4],[y6,y3,y1,y13,y5,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_3:LN true s19_T 6 s19_d_6_3:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 326 4 [0x161261e0fa502110b81f711e002fa6320b70e11b7bf0c801e1602c0c062122fabfd0de00201030e02202202e002e01f2a22b3033003b32e000103fd0de0e11,0xc0c001200602e01220c0c00e01e1b66262010e1201e00f3afd0e0221b50e1b6e1fd0d9faaf746f5121201f3df4ffd0e410f3a10e31f74fac220e01f51f7520c0,0x220e02b5b52e002202022f50f760e41f5222f53fd0d0002fadf3e220e0f5020fd0e40e02f77fd0d122c0e620c0c0fd0e0f76c0c0f543013fd0ee2fd0ef20f54,0x3202fd0f0233030e030f1c00f782e11120e9220e3112c0112211c0b6b62b6b6b3b62201b330e0b63fd0f2201f52fd0d401fd0ee130120020201f2a1030dc1fd0,0xef12]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_4:List (List Nat):=[[yP,y6,y0,y1,y5,y2,y4],[y6,y0,y3,yv,y2,yD,y4],[y3F,y0,y3,y1,y5,y2,y4],[y6,y0,y1m,y1,y5,y2,y4],[yt,yG,y6,y0,y3,y2,y4],[y5G,y0,y3,y1,y5,y2,y4],[y6,y2x,y3,y1,y5,y2,y4],[y6,y0,y2R,y1,y5,y2,y4],[ym,y2V,y0,y3,y5,y2,y4],[y0,y3,y1,y5,y2,y4o,y4],[y0,y3,y1,y2,y4o,y4],[y8v,y0,y3,y1,y2,y4],[y2V,y0,y10,y1,y2,y4],[y0,y3,y1,y5,y2,y8w,y4],[y4B,ye,y0,y1,y2,y4],[y2W,ye,y0,y1,y2,y4],[y2W,ye,y0,y4C,y2,y4],[y2W,ye,y0,yr,y2,y4],[yH,y0,y3,y1,y4D,y2,y4],[y4E,yH,y0,y3,y1,y2,y4],[yC,yH,ye,y0,y1,y2,y4],[yC,ye,y0,y1,y5,y2,y4],[yP,ye,y0,y1,y2,y4],[yH,ye,y0,y3,y1,y2,y4],[yH,ye,y0,y3,y1,y5,y2],[yn,yH,ye,y0,y3,y1,y2],[ye,y0,y10,yg,y1,y2,y4],[yu,ye,y0,y10,y1,y2,y4],[yI,ye,y0,y1,y5,y2,y4],[yI,ye,y0,y1,y5,y2],[yn,yI,ye,y0,y1,y2],[y16,ye,y0,y3,y1,y5,y4],[y0,y3,y8,y1,y5,y2,y1X],[y2b,y0,y3,y8,y1,y5,y2],[ye,y3,y8,y1,y5,y2,ya],[yf,ye,y3,y8,y1,y5,y2],[ye,y0,y3,y8,y5,y2,yD],[ye,y0,y3,y1,y5,y3f,y2],[yQ,y2b,y0,y3,y1,y5,y2],[yQ,ye,y3,y1,y5,y2,ya],[y0,y3,yT,y1,y8x,y2,y4],[y1N,ye,y0,yT,y1,y2,y4],[y1N,ye,y0,y1,y2,y4],[ye,y0,y3,yT,y1,y5,y4],[yA,ye,y0,y3,yT,y1,y4],[yt,ym,ye,y0,y3,y2,y4],[ym,ye,y0,y3,y2g,y2,y4],[y0,y3,yv,y1,y2,y1X,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_4:LN true s19_T 6 s19_d_6_4:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 318 85 [0x120fabb30030d3f3df5311fd0f3fae133020301fad1fd0f0fd0da01b3fd09ab11f3e13fd0f31f73faef1cfd0f50012002021fd0f50e1121f780e21f77123fd0,0xf6343e1033b1e33edfd0f63e501103ef206636e23e34432236e102e21e02e11e1312e11e02e31e122312e3323e52e26622312e3323e52e2312202210b80210b8,0x210212123e22023ea0bfbf002212e0302e000112300613016602e0023e6fd0f7c8e2f55f796e63e12023e701c90fd0f72e1f563030fd0fb03030c8e020e1f5,0x512200f7922f56030d0d002300230e2101100101e1b31e30bfbfbcbc22b801bcbc22c811bf011b122f7a1]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_5:List (List Nat):=[[y0,y3,y1,y2,y1X,yD,y4],[yt,y0,y3,y1,y2,y1X,y4],[yG,y0,y3,y1,y2,y1X,y4],[y2b,y0,y3,yv,y1,y2,y4],[y2b,yt,y0,y3,y1,y2,y4],[ye,y3,yv,y1,y2,ya,y4],[yt,ye,y3,y1,y2,ya,y4],[yf,ye,y3,yv,y1,y2,y4],[yf,ye,y3,y1,y2,yD,y4],[yf,yt,ye,y3,y1,y2,y4],[yf,yG,ye,y3,y1,y2,y4],[yP,ye,y0,y1,y5,y2,y4],[ye,y0,y3,yv,y2,yD,y4],[yt,yG,ye,y0,y3,y2,y4],[y5Y,ye,y0,y1,y2,y4],[yd,y1Q,y0,y1,y5,y4],[yl,y1Q,y0,y1,y5,y2],[y8y,y0,y3,y1,y5,y2,y4],[y9,y1Q,y0,y1,y5,y2,y4],[y9,y1Q,y0,y1,y2,y4],[y29,y0,y3,y1,y2,y4],[y0,y3,y1,y2,yU,y4],[y3g,y0,y1,y5,y2],[yn,y3g,y0,y1,y2],[y8z,y0,y3,y2,y4],[y2e,y8A,y0,y3,y2,y4],[y2e,y8B,y0,y3,y2,y4],[y2e,y0,y3,y5,y2,y4],[yd,y0,y3,y1,y5,y2X,y4],[yl,y0,y3,y1,y5,y2,y2X],[y9,y0,y3,y1,y2,y2X,y4],[y0,y8C,y3,y1,y5,y2,y4],[yR,y0,yj,y1,y2,y4],[y8D,y0,yj,y1,y2,y4],[y0,y4F,y3,y1,y2,y4],[y0,yj,y2c,y1,y2,y4],[y0,y4F,y3,y1,y2f,y2,y4],[y5Z,y0,y3,y1,y2f,y2,y4],[y5Z,y0,y3,y1,y2,y4],[y0,y3,y8,y2f,y2,y4],[y0,y3,y1,y2f,y5,y4],[yb,yi,yj,y1,y2,y4],[yb,yi,y3,y1,yq,y5],[y0,y4F,yj,y1,y2,y4],[yi,y0,yj,y8,y2,y4],[yi,y0,yj,y1,y5,y4],[yi,y0,y3,y8,yq,y5],[yi,y0,y3,y1,y1Z,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_5:LN true s19_T 6 s19_d_6_5:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 446 117 [0x30f5630022112030faffaf00122b3b3002030021001fb0f7b0e112b12f3fb12e00f7b0e1f7ab3030d30fb0f3f30fd09b0f57f5730fd09c002e0023eb226242e5,0x3e50223e142e4442e40e12e00223e30e42e11e00eb1e10e83eb0e62efe00ef802efb00ea1e10ef40101e001e801fd102110e2110e01e001e801f7c0e410e0fb1,0x1040012eb0e5402e4b32e6b3b31e50eb1e10e51e10eb1e10e61e02e3b3e10e02e3044012316e01e4201e320121e12e4026e310302e0b3022b31e222b3e0001e2,0x44011316e2020e0113e20e2f5800332e110e126e100f580e14e00e51102e301e10220e2f400e12032020202020f400e41e03e01e1221e22e001e0066012bce1,0x311bc0e111030cbcb0e03e30e5f410e16bc60e020b131010e120f400600f410e33e20f58303e1202330030f410e546602040e0201010e06e000]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_6:List (List Nat):=[[y60,y0,y3,y1,y2,y4],[yX,y0,yj,y1,y2,y4],[y60,y0,yj,y1,y2,y4],[y0,y4G,y3,y1,y2,y4],[y0,yj,yK,y1,y2,y4],[y0,yj,y3,yr,y2,y4],[y0,yj,yr,y2,y4],[y0,y3,yr,y1l,y2,y4],[y0,y3,yr,yq,y5,y2],[y0,y4G,y3,y1,y3S,y2,y4],[y8E,y0,y3,y1,y2,y4],[y0,y3,y1,y3S,y5,y2],[y0,y4G,yj,y1,y2,y4],[yb,y0,yj,y1,y5,y2],[yb,y0,y3,y1,y1l,y5],[y2Y,y0,yj,y1,y2,y4],[yM,yj,y3,y1,y2,y4],[y0,yj,y3,y1n,y2,y4],[y1b,y0,yj,y1,y2,y4],[y1b,yj,y1,y2,y4],[y2F,y0,yj,y2,y4],[yB,y0,yj,y1,y2,y4],[yd,y0,yj,y8,y2,y4],[yd,y0,yj,y1,y5,y4],[yM,y0,yj,y1,y2,y4],[yM,yj,y1,y2,y4],[y1p,y0,yj,y1,y2,y4],[y0,yj,y1n,y2,y4],[yl,y0,yj,y1,y5,y2],[yI,y0,yj,y8,y2,y4],[y0,yj,y3,y8,y5,y2],[yn,y0,yj,y3,y8,y2],[yf,yj,y3,y1,y2,y4],[y61,y0,y3,y1,y2,y4],[y9,y0,yj,y1,y2,y4],[y0,yj,y3,y2G,y2,y4],[y0,y62,y3,y1,y2,y4],[y0,yj,y10,y1,y2,y4],[y0,yj,y3,y2h,y2,y4],[y0,y63,y3,y1,y2,y4],[y0,yj,y2i,y1,y2,y4],[y0,yj,y8,y2,y64,y4],[y0,yj,y1,y2,y8F],[y8G,y0,yj,y1,y2],[y3a,y0,yj,y8,y2,y4],[y3a,y0,yj,y1,y5,y4],[y0,yj,y1,y8H,y4],[y8I,y0,yj,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_6:LN true s19_T 6 s19_d_6_6:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 681 66 [0x1e10e42e30e11e10e31e60e32e40e11e10e31e10e42e00e51e10e41e02e1b3e000102e001e1226e02e01e4201e32012141e102e001e0662e113e11e231e02e50,0x1403e5016e12e01b713e0021012e01203122012001600220e0660e0f4200cbcb2e103e40012e40e6f7d002e2020e222330f42002e50e4f7d0e022001011b32e2,0xb3e1002e401e0662e4010e02e7002e00e11e0b301e2221e1022001e1216cbcbc8c8002c80020f4220e022b122010e122f40020e12e20f7d002e002e002e00e12,0x1e60ec1e00e112e20ef601e6314003e3016e13e001e90e11e50e92113ef300ef411e10ef202e01e806e11e12126e21160e511030cbcb0e21e100f3200660e1,0x660020e12110fd09d00f320e31e50e51e50e9211b30ef612e01e402e11e521266221e131610130016600660130016003e10660e0f4300cbe020e3cb0f4322006,0xe16110fd09d0061130e1110e533110e333f1933d00e030e43e20e533f323e20e7336e10e92e30ef4021120ebb3fd07ffd07f0e421120ef10220e52e30ef6021,0x21660ef406e30efb0336e10ef402e10e42e30e92e10ec2e40e51e20e01e10e31fd10c11010e310cb01ed0e71e80e61eacbe21ef6031160e311030cbcb0e3110e,0x2fb2006600dd0e020e12110fd09d00fb20e11e90ef001e40e61e906601ef30cbe2]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_7:List (List Nat):=[[y4H,y0,yj,y1,y5,y2],[yV,y0,yj,y8,y2,y4],[y0,yj,y8,y8J,y2,y4],[y8K,y0,yj,y8,y2,y4],[y0,yj,y8,y5,y2],[yn,y0,yj,y8,y2],[yf,y0,yj,y1,y2,y4],[yf,yj,y1,y2,y4],[y61,y0,yj,y1,y2,y4],[y0,yj,y2G,y2,y4],[y1w,y0,yj,y1,y2,y4],[y0,y62,yj,y1,y2,y4],[y0,yj,y2h,y2,y4],[y1E,y0,yj,y1,y2,y4],[y0,y63,yj,y1,y2,y4],[y0,y3,y1,y3b,y2,y4,y5H],[y8L,y0,y3,y1,y3b,y2,y4],[y0,y3,y1,y3b,y5,y4],[yd,y0,y3,y8,yq,y5],[y0,y3,y1,y8M,y2,y4],[yd,y0,y3,y1,y1Z,y5],[yM,y3,y5S,y1,y2,y4],[y0,y3,y1n,yq,y5,y2],[y0,y3,y1,y65,y5,y2],[y0,y3,y1,y8N,y2,y4],[yl,y0,y3,y1,y1l,y5],[y2Y,y0,y3,y1,y5,y4],[yA,y2Y,y0,y3,y1,y4],[y8O,y0,y3,y1,y2,y4],[y0,y8P,y3,y1,y2,y4],[y3T,y0,y3,y1,y5,y2],[yn,y3T,y0,y3,y1,y2],[y0,y8Q,y3,y1,y2,y4],[y0,y3,y1,y66,y2,y4],[yf,y3,y1,y66,y2,y4],[y0,y3,y1,y5E,y2,y4],[y8R,y0,y3,y1,y2,y4],[y8S,y0,y3,y1,y2,y4],[yl,y4I,y0,y1,y2,y4],[yd,y0,y3,y1,y4J,y4],[yl,y0,y3,y1,y4J,y2],[y67,y0,y3,y1,y2,y4],[y67,y0,y1,y2,y4],[yh,y0,y3,y1z,y5,y2],[yd,y3G,y0,y1,y2,y4],[y3G,y0,y3,y1,y5,y2],[yd,y0,y3,y1,y1z,y5],[yM,y3,y1,y1z,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_7:LN true s19_T 6 s19_d_6_7:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 483 98 [0xcb20e1cb0f43cb0e060e16110fd09d0e16113110e5b733110e2110e31e601e20e110eb6e20110e56e30e7f19d03e00eaf410eafb20efc06fd09e3e00ef30211b,0x30e92b12b10eb2fd10e2fd10f20ef3121120ebb3fd07f0e52b72330ef71211b30e9f102e00e32121fd09ffd09f0ef606b73e00ef51211330e8f202e10e221210,0xe42e00ef2040f7e0223010040e0220e020e2fd07c0e1f7e0e2340e33002330e130f320e321210ef00440e1206e10e0b6b60e42e30e322330e0330f430e033033,0xe3220e040e2b6b60e0b60e221210ef00220e3402e10e0fd07c00220e3fd09d0e120fd07c0e7220e121120ebb3b6b60e221210ef20220e5b60e160b6b60e4220,0xe32121fd07db3e10ef1020e62e50eb2e10e3f4bb6b61210ef702e10ef002e10eb2e00e3110e1110220e02e20e32e10e02e20022020e02e10e02002e10eb2e10e,0x92b6b320ef4140d0e702e30e51100110220020e1f5900220e52e20e020e322f59002e202e1002e00e120f590e12efc00eb]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_8:List (List Nat):=[[y9,y0,y3,y1,y1z,y2],[yd,y0,y3,y1,y4K,y4],[y68,y0,y3,y1,y5,y2],[yl,y0,y3,y1,y2,y4K],[y8T,y0,y3,y1,y2,y4],[y18,y0,y69,y1,y2,y4],[y29,y18,y0,y1,y2,y4],[yR,y18,y0,y1,y2,y4],[yX,y18,y0,y1,y2,y4],[y18,y0,yK,y1,y2,y4],[ym,y18,y0,y3,y5,y2,y4],[y4L,y0,y3,y1,y5,y2,y4],[y4L,y0,y3,y1,y2,y4],[y9,y18,y0,y1,y5,y2,y4],[y9,y18,y0,y1,y2,y4],[y6a,y0,y3,y1,y2,y4],[yl,y6b,y0,y1,y2,y4],[y8U,y0,y3,y1,y2,y4],[yl,y0,y6c,y3,y1,y2],[y8V,y0,y3,y1,y2,y4],[y0,y3,y1,y5,y1G,y20],[y0,y3,y1,y6d,y1G,y4],[y0,y3,y1,y2,y6e,y20],[y3e,y0,y3,y1,y1G,y4],[y0,yY,y3,y1,y5,y1G],[ym,yh,y0,y3,y5,y1G,y4],[y0,y3,y1,y5,yU,y1G,y4],[y0,y1c,y3,y1,y5,y20],[yb,y0,y1c,y3,y1,y5],[y4y,y0,y3,y1,y5,y4],[y8W,y0,y3,y1,y2,y4],[yd,y0,y3d,y3,y1,y4],[yl,y0,y3d,y3,y1,y2],[yl,y0,y1c,y3,y1,y5],[y9,y0,y1c,y3,y1,y4],[y0,y3,y1,y5,y2,yU,y20],[yi,y0,yY,y3,y1,y5],[y29,y0,y3,y1,y5,y2],[yn,y29,y0,y3,y1,y2],[y8X,y0,y3,y1,y2,y4],[yl,y3e,y0,y3,y1,y2],[y0,y8Y,y3,y1,y2,y4],[yd,y0,yY,y3,y1,y5],[y9,y0,yY,y3,y1,y2],[y0,yY,y10,y3,y1,y2],[yh,yc,y0,y3,y8,y5],[ym,y0,y3,y2f,y2,y4],[yi,y0,y3,y1,y5,yU,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_8:LN true s19_T 6 s19_d_6_8:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 487 124 [0x220e52e20e22e30e02e80e32e20e02e000220e02ec0ef102e001e24113e041e2313e301e1331e101e0313e301e021e50e1316e2101e12e300662e5112141e166,0x2233bc41bcbc1022332002b3e0002011001103bc010e13e2011332e00e23bcbc002b3e0002011002203633660e21e1001101e0001e10ef001e10e41e0001e90e,0x91103023e9f0bbfbf3e100110e03e603e10110e03e80e331103e003e40e02110e03e8003e203e0f0bf0b33bfbf3303110e03e10e030e03e60030e12e4032002e,0x200220e333bc3020e43e321120ebb33e20030e0110e03e20e1110e032200330e12e103301e10e3f1a3e2003e10e3203e00021103e2220e533c8303e20e5220e3,0x6e0021120eb3b3b30e4110e1300110e021210e83e900340020e0300203e21e10e3f1b30e3113660ea30f58003e120e23e2003e120e11e101e50e1dede3e0]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_9:List (List Nat):=[[yh,y0,y3,y1,y5,y1Y,y2],[yb,y0,y3,y1,y5,y2,yU],[y0,y3,y6f,y1,y5,y4],[y0,y3,y8Z,y1,y2,y4],[y0,yp,y3,y1,yU,y4],[y6g,y0,y3,y1,y5,y4],[ym,yh,yB,y3,y2,y4],[yh,yB,y3,y1,y5,y4],[y0,y3,y1,y2,y90,y4],[yd,ym,yh,y0,y3,y5,y4],[yd,y0,y3,y1,y5,yU,y4],[yd,y0,y3,y1,yU,y4],[y0,y3,y4M,y1,y5,y2],[y91,y0,y3,y1,y2,y4],[y0,yo,y3,y1,y2,yU],[y3U,y0,yo,y3,y1,y2],[y4N,y0,y3,y1,y5,y2],[y0,y3,y1,y2,y92,y4],[yl,y0,y3,y1,y5,y2,yU],[yl,y0,y3,y1,y2,yU],[y0,y3,y8,y2,yU,y4],[y0,y3,y8,y5,y2,yU],[yf,yh,y0,y3,y8,y5,y2],[ym,yh,y0,y3,y2,yU,y4],[ym,y0,y3,y2,yU,y4],[y9,ym,yh,y0,y3,y2,y4],[ym,y6h,y0,y3,y2,y4],[yf,y0,y3,y1,y2,yU,y4],[y9,y0,y3,y1,y2,yU,y4],[y0,y3H,y3,y1,y5,y2,y4],[y0,y3H,y3,y1,y2,yU,y4],[y0,y3H,y3,y1,y2,y4],[y4L,y0,y3,y1,y2,yU,y4],[y93,y0,y3,y1,y2,y4],[y94,y0,y3,y1,y2,y4],[y3U,y6a,y0,y3,y1,y2,y4],[yR,y0,y4O,y1,y2,y4],[yR,y0,yo,y1,y5],[y2Y,y0,y3,y1,y2,y4],[yC,yR,y0,y1,y2,y4],[y5I,y0,y3,y1,y2,y4],[yI,yR,y0,y1,y2,y4],[yR,y0,y3,y8,y1,y5],[y95,y0,y3,y1,y2,y4],[yR,y3,y1,y2,ya,y4],[yR,y3,y1,y5,ya,y4],[y96,y0,y3,y2,y4],[y1s,y2y,y0,y3,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_9:LN true s19_T 6 s19_d_6_9:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 404 68 [0xfb30e0203fb3020e32e100220220e93ee0e13e70e02200663433223e31e0334114e1343e1f7f334e03443e342e00e03ea0e6443fd1146f7f62bc23e8fd1153e5,0xfd114330e23e1003e50e43ef000e23ee03e022002e1b6e0244334e00e13e70e63e10e03f0bf0b3eb00f0b003e50e23e1d0d003003e90e0330e0302030e7fd114,0xbcbc0f0be01bce00e5330e03e00e03e30b32023e303e0b3bc33fd1153b3b3101b33b3e0002011001103e0bc1b33200201102002011001100110b3e0002011002,0x206e2b3331e20e12e90e52e10ef3020ef601e10ef502e300110e521120ef00f5a0e42e10e1110e5f8000330e160f5a30e04e1030e133f803e10e61e10eb1e10e,0x7110e3110e010e0100f446e10e0fb46e00660e02e002ea0e11e10ef201e90e42e200]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_10:List (List Nat):=[[y97,y0,y3,y1,y2,y4],[yl,y0,y6i,y3,y1,y2],[y98,y0,y3,y1,y2],[y4t,y0,y3,y1,y5,y2],[y99,y2y,y0,y3,y1,y4],[y9a,y2y,y0,y3,y1,y4],[y2y,y0,y3,y8,y1,y4],[y1W,yc,y0,y3,y1,yL],[yc,y0,y3,yr,y1,y5],[y0,y3,yr,y3z,y2,y4],[yc,y0,y3,yr,y5],[yc,y0,y3,y1,y5,y1Y],[yb,yc,y3,y1,y5,ya],[y0,y3,y3V,yg,y2,y4],[y0,y3,y3V,y8,y2,y4],[yc,y0,y7,y3,y8,y5],[yM,yc,y3,y1,y5],[y6j,y0,y3,y1,y5,y2],[y0,y3,y1,y5J,y2,y4],[yc,y0,y3,y1n,y1,y5],[yl,yc,y3,y1,y5,ya],[y0,y3,y1,y6k,y5],[yI,yc,y0,y3,y1,y5],[y9b,y0,y1,y2,y4],[y3J,y0,y3,y1,y5,y4],[y3J,y3,y1,y5,ya,y4],[yc,y14,y3,y1,y5,ya,y4],[y0,y3,y21,y2,yL],[y0,y3,yr,y2,yL],[y2H,y1g,y3,y1,y2],[yl,y6l,y0,y1,y2,y4],[yV,y3,y1,y2,yL],[y28,y0,y3,yT,y1,y4],[y0,y3,yT,y1,yL],[y9c,y0,y1,y2,yL],[y0,y9d,y3,y1,y2,y4],[y9e,y0,y3,y1,y5,y4],[y9,y0,y2c,y1,y5,y4],[y0,y2c,y3,y1,y5,yD,y4],[yG,y0,y2c,y3,y1,y5,y4],[y1j,y0,y3,y1x,y1,y4],[y0,y3,y1x,y1,yE,y4],[y4B,ym,y0,y3,y2,y4],[y0,y3,y9f,y1,y2,y4],[y0,y9g,y3,y1,y2,y4],[y0,y1i,y3,y1x,y2,y4],[y0,y3,yr,y2,y22],[yk,y0,y3,y1,y5,y1u]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_10:LN true s19_T 6 s19_d_6_10:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 459 59 [0x21120eb6e00e0330e1110ef002ef800e5220e0220e022f450e11e52204401e0202e60e52e10e0202f5b221e80e91e10e31101e201e002e13fb53e00e22e5002e,0x50e32ef200e02e004e024fb64e72e0fb62e2a02ebfd11d2e80fd11e3002e10e1f3c2e002e10e0220e02e50fd11d20e12e1b1f5cb12e20e3110e71e20e0110ea3,0xe03e0006e10ed2e70e82ee0e32e10e3220e02e00021210ef00f810e03e003f81330e122030e13e10e72e0f5d066fd1226e40e420ecf5a0ef3030f5a220e43e0,0x3f8000360e32efe00eb6e5002e01020e120f5c016e10e5f44fb7010e0fd0a00fd1220e040e1b10f5c0f44fb402efe00ea1e10e02efb003e61e92efa00101e60,0x3e50e02ef700e71e1001e50e11ef210e53ef300e0330ef101e2b3e0001e202206e1de6e3ba6e33e12e46e63e5bc2bc30e32e30e81e9220e91e13e041e0331202,0x1013ed2121660ef201e43e4002efe003e602e10e3dee10220e0220e02]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_11:List (List Nat):=[[yi,yk,y3,y1,y5,ya],[yi,y0,y3,yr,y5],[yb,yi,y1D,y3,y1,y5],[yb,yi,y0,y3,yv,y1,y5],[yb,yi,y0,y3,y1,y5,yD],[yb,yi,yt,y0,y3,y1,y5],[yb,yi,yG,y0,y3,y1,y5],[yi,ym,y3,yy,y2,y4],[yi,y3,yy,y1,y5,y4],[y9h,y0,y3,y1,y2,y4],[y3W,y0,y7,y3,y2,y4],[y0,y7,y3,y1,y5,y1u,y4],[yi,y0,y3,y1,y5,y1a,y4],[yi,yG,y0,y7,y3,y5,y4],[y0,yo,y3,y1,y5,y1u],[yi,y9,y0,yo,y1,y5],[yl,yi,y0,y3,y1,y5,yD],[yl,yi,yG,y0,y3,y1,y5],[y0,y3,y1,y6m,y5,y4],[yi,y3,y1,y11,y5,y4],[yi,yV,y3,y1,y5],[y0,y3,y8,y1,y5,y1u],[yi,y0,y3,y8,y1,y5,ya],[yi,y0,y3,y8,y5,yD],[yi,y0,y3,y1,y5,y3f],[y6n,y3W,y0,y3,y1,y2,y4],[y6n,y0,y3,y1,y2,y4],[y3W,y0,y3,y1,y5,y4],[y9,y0,y3,y1,y5,y1u,y4],[y0,y6o,y3,y1,y5,y1u,y4],[y0,y6o,y3,y1,y5,y4],[y0,y3,yv,y1,y1u,y4],[yt,y0,y3,y1,y1u,y4],[y0,y3,y9i,y1,y5,y1u,y4],[yi,y0,y3,yv,y1,ya,y4],[yi,yt,y0,y3,y1,ya,y4],[yi,y1o,y0,y1,y5,y4],[y0,y9j,y3,y1,y5,y4],[yi,y9,y0,y3,y1,yD,y4],[yi,y9,yG,y0,y3,y1,y4],[y0,y3,y5K,y1,y5,y4],[yi,y3,y1,y13,y5,y4],[yi,yP,y0,y1,y5,y4],[yi,yH,y0,y3,y1,y5],[yi,y0,y1m,y3,y1,y5,y4],[yi,yt,yG,y0,y3,y4],[y28,y0,y3,y1,y5,y4],[yi,y0,y2R,y3,y1,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_11:LN true s19_T 6 s19_d_6_11:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 471 75 [0x2e20e12e1b1f5e0e02e93e3c42e33e12e93e120f5e022020f5c20e12f820e1f5f3f83fd128b122f843e02b1233fb800f85fd12c3fd12d00f851e131e066131e1,0x6e2b13de26e0b1b133b1b13e162e00e01e90e21e00011bfe01e0001e566de403bc3e4f863302e2040e4200660e026fd09d0e160e02e1003e1fd12f30043e30e5,0x3e2030e14002edfd1302ef400e320fd1300304e003e50e3fb9fd1320e1303e002020010fba03303e2003e00d03e00e23e002e13e7b3bf1e1b3e0001e202201e1,0x6e30e13311046e10e32604bc0026ded9d9226e1dede44d9e1bc66bce03e32040fd128003e4fbb30e1330e020e3fb80330e0330030e0202301201f330e56bc006,0xe02011066010e120f820e626e100220e060e13e0fd13630e3f833e30e1330e33e0030e03e5110b1003e0030e03e1f3300f840e520e03e000203e400fd09a03e,0xfd1370e13e10f8500bcbccfe00e033110fd12df8600fd1360fd12f0e1fd1370e12bcbc020]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_12:List (List Nat):=[[y17,y0,y7,yg,y2,y4],[y17,y0,y7,y8,y2,y4],[y17,y0,y1n,y1,y2,y4],[yl,y17,y0,y1,y5,y2],[yI,y17,y0,y1,y2,y4],[y9,y17,y0,y1,y2,y4],[yX,y0,y4P,y1,y2,y4],[y9k,y0,y3,y1,y2,y4],[yC,yX,y0,y1,y2,y4],[yI,yX,y0,y1,y2,y4],[yX,y3,y1,y2,ya,y4],[yX,y3,y1,y5,y2,ya],[y9l,y0,y3,y2,y4],[y1O,y2z,y0,y3,y1,y2],[y9m,y0,y3,y1,y4],[y3K,y0,y7,y1,y2,y4],[y3K,y0,y3,y1,y5,y4],[y1j,y0,y7,y3,yg,y4],[y9n,y2z,y0,y3,y1,y2],[y9o,y2z,y0,y3,y1,y2],[y2z,y0,y3,yg,y1,y2],[y1B,yk,y0,y3,y1,yE],[y0,y3,y4Q,y8,y2,y4],[y0,y6p,y3,y1,y5,y4],[y0,y3,y1,y9p,y2,y4],[yd,yk,y3,y1,y5,ya],[y37,y0,y3,y1,y5,y2],[y37,y3,y1,y5,y2,ya],[yk,y14,y3,y1,y5,y2,ya],[y2I,y1g,y3,y1,y4],[y9q,y0,y3,y1,y2,y4],[y0,y7,y2J,yg,y2,y4],[y2K,y0,y7,y3,y2,y4],[y0,y7,y3,yg,yE,y4],[y9r,y0,y3,y1,yE,y4],[y0,y7,y3,y6q,yE,y4],[y9s,y0,y3,y1,y2,y4],[yz,y2K,y0,y3,y2,y4],[y9t,y0,y3,y1,y2,y4],[y0,y3,y2L,y1,yE,y4],[y0,y3,y9u,y1,y2,y6r,y4],[y4R,y0,y3,yg,y1,y2,y4],[y4R,y0,y3,y1,y2,y4],[yW,y2K,y0,y3,y1,y2,y4],[yW,yC,y3,y1,y2,y4,yN],[yW,y3,y1,yE,y4],[yC,y2K,y0,y3,y1,y2,y4],[yC,y0,y3,y1,yE,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_12:LN true s19_T 6 s19_d_6_12:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 416 84 [0x1e4001e3001e3001e200110e71e13e10e72202e20e020e41e10e11e20e7110e3220e31e30e12e101e10e32e10ef302e100110ea2e100110eb1e50e210e010e02,0xf3c22002fbc20e2202ea0e11e10ef201e90e4400110ed2ef200e12e00e42e40e52e10e12e10e020e320f460e2110e2220e71e54402201e040e02e702fd1390e5,0x22002e00020e04de002ea0e71e10e31101001e101e50ec220e12e20e12e10e12ed0e7202fd13a2e0fbd0e0220e0220e02e2002e302e4f5e2e30e3f3cfd13cf3c,0xe200fbd220e220e0b1f5e0f3cfbc02ef311e10e41ec0e31e9bfe01bfe41e2001e8001e3001100110e51e100bfe00e21e30e11e0001e3001100110e71ec0e21ea,0x1ed02201eb220e71bc01311bf1e1b3e0001e202201e2b30e0113302e20ef111e3b31bf1e10eb1e40e0]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_13:List (List Nat):=[[y4R,y2K,y0,y3,y1,y2,y4],[y0,y9v,y3,y1,y2,y4],[y0,y3,y1,yE,yZ],[y9w,y0,y3,y1,y2,y4],[y1B,y0,y3,y4S,y1,y2,y4],[y1B,y0,y3,y4S,y1,yE,y4],[y0,y3,y4S,y1,yE,y4],[y4q,y0,y3,y1,yE,y4],[y4q,y0,y1,yE,y4],[yK,y3,yy,y1,y2,y4],[y2W,y0,yK,y1,y2,y4],[yB,yK,y1,y2,y4],[yd,y0,yK,y1,y5],[y4T,y0,y3,yg,y1,y2,y4],[y4T,y0,y3,y1,y2,y4],[yC,y0,yK,yg,y1,y2,y4],[yC,y0,yK,y1,y2,y4],[y0,y1y,yK,y1,y2,y4],[y6s,y0,y3,y1,y5,y2],[y9,y0,yK,y1,y5,y2],[y0,yK,y3,yv,y1,y5,y2],[y0,yK,y3,y1,y5,y2,yD],[yt,y0,yK,y3,y1,y5,y2],[yG,y0,yK,y3,y1,y5,y2],[y0,y3,yr,y2,yZ],[y0,y3,yr,y1,y5,y2,ya],[y0,y3,y1,y5,y2,y3I],[y0,y3,yr,y5,y2,yD],[yG,y0,y3,yr,y5,y2],[y0,yp,y3,yr,y5],[y26,y3,yr,y2,y4],[yB,y3,yr,y2,y4],[y0,y3,yr,y2,y23],[yd,y0,y3,yr,y5],[y0,y3,yr,y5,y6t],[y3c,y0,y3,yr,y5],[y0,y3,yr,y5,y2,ya],[y1D,y0,y3,yr,y5,y2],[y0,y12,y3,yr,y5,y2],[y9,y0,y3,yr,y5,y2],[y0,y3,yr,y5,y2,y3I],[y0,y6u,y3,yg,y2,y4],[yb,y7,y3,yy,y1,y5,y2],[yb,y3,yy,y1,y5,y2],[y0,y9x,y3,y1,y2,y4],[y0,y7,y3,y2j,y2,y4],[y0,y7,y3,y1,y5,y1Y,y2],[yb,y0,y3,y1,y5,y2,y1a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_13:LN true s19_T 6 s19_d_6_13:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 521 29 [0x11b31bfbf1e0b301b3e0001e502201ef410e11e10e41e30e11e230e3bf0e11e90e01e1bfe00e61e10eb1e70e5bc11fd13d0ef60d3e00e8221e12e01e1226e02e,0x532e1141132e2662ef014e224f874e22e5f872e96e32ecf88f60f61f892e4b3e0002e201102b32e10032e301244113300212e01e52012140e32e0b62e0c8e032,0xe2bb2e36e0b6b62e2662e866f8a66c832c8f88f8bc82f6033f612c82c8b83f893e9012ef0003e60e21200130300211030e03e50e13e00e13e10e03200d003e70,0xe7d0d02022303e000b81103e503e10e02ef603e3402e5f8c203ec2ef203ef402ef203e34fbe4e22efe003ed2fbe2e23e36e32ec3e92ef603e5fd1473323ee402,0xe20230fd148203e9fd1493e02202e2022fd11d2e002e5112fd148003fbf4e10c4e12e002e302fd14b0fd14c030e14402e51120e12e40203e200660e123e1002e,0x1003e36e12e8302e2f8c223e16611fd11e3002d03e8003e0fd14930d8d83e4d8d82e012e9bfe01bfbf2332e1b12e0332fd14d2e1b1b122b1b16e00e52ec0e3bf,0xbf220012e70022fd14d23e3fd14e2]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_14:List (List Nat):=[[yb,y1t,y0,y3,y1,y5,y2],[yb,y0,y7,y3,yv,y5,y2],[yb,yG,y0,y7,y3,y5,y2],[y0,y3,y1,y9y,y2,y4],[yz,y0,y3,y2j,y2,y4],[y0,yp,y3,y1,y5,y1Y],[yb,y9,y0,yp,y1,y5],[yb,yB,y3,y1,y5],[y0,y3,y9z,y1,y2,y4],[yb,yd,y0,y3,yv,y1,y5],[yb,yd,y0,y3,y1,y5,yD],[yb,yd,yt,y0,y3,y1,y5],[yb,yd,yG,y0,y3,y1,y5],[y0,y3,y2j,y1,yO,y2,y4],[yC,y0,y3,y2j,y1,y2,y4],[y0,y9A,y3,y1,y2,y4],[y4T,y0,y3,y2j,y1,y2,y4],[y0,y3,y2j,y1,y5,y2],[yb,yC,y3,y1,yO,y2,y4],[yb,y3,y1,yO,y5,y2],[y9,y0,y3,y1,y5,y1Y,y2],[y0,y9B,y3,y1,y5,y2],[y6s,y0,y3,y1,y5,y1Y,y2],[y9C,y0,y3,y1,y5,y1Y,y2],[yb,y0,y3,yv,y1,y2,ya],[yb,yt,y0,y3,y1,y2,ya],[yb,y0,y3,y3h,y1,y5,y2],[yb,y1o,y0,y1,y5,y2],[y0,y9D,y3,y1,y5,y2],[yb,y1M,y3,y1,y5,y2],[yb,y0,y3,y1h,y1,y5,y2],[yb,y9,y0,y3,y1,y2,yD],[yb,y9,yG,y0,y3,y1,y2],[y0,y3,y38,y1,y5,y2],[yb,y3,y1,y13,y5,y2],[yb,yP,y0,y3,y1,y5,y2],[yb,yP,y0,y1,y5,y2],[yb,y16,y0,y3,y1,y5],[yb,y0,y1m,y3,y1,y5,y2],[yb,yt,yG,y0,y3,y2],[y2P,y0,y3,y1,y5,y2],[yb,y0,y2R,y3,y1,y5,y2],[y1k,y0,y7,yg,y2,y4],[y1k,y0,y7,y8,y2,y4],[y1k,y0,y2L,y1,y2,y4],[yd,y1k,y0,y1,y5,y4],[yC,y1k,y0,y1,y2,y4],[y9,y1k,y0,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_14:LN true s19_T 6 s19_d_6_14:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 427 51 [0x233b12f213f472fd14efd151fd1523bff210e12eb0e42e80e22e50e1220220e022bcbc0e220f8c20b6b6002ef20f872e43fbe22bd2ef20fc0fc1fd155fc22ef3,0x1102e1f88fd1573fc0fc3f6222bcf603e0fc1bc223f613fd155f63f893fd15bfc20e12e3b31bf022b302e0b3e10e02e301102e2b32ed0e1220e33e20203002,0x200b6b62202c802e1c8e0322d4e12c8e066b60220c8bbbbd8e030e1122f8d0e73012c80e120fd14b20e022b12e0022010e122f820e42e00e32e0002002b12e,0x2b622b1e12266fd15d630220fc433fc42fc53f210e3f5fc8c8f4700fd15700f3c0e2b8b80e1dcf8adce00300dc0e0bf00f6200110b1002c8e03020bcd3c80e1d,0x303d30e0bf00bcf8d00f840e320e0c9ef2033bc0fd09cfd09c0e2f210e1f8500c8c800c9e60fd12cfd15200fc50f630e12c8c83b120201e4001e000110e31e30,0x1e30e5112e10e3660220060e020e61e3001e10e6110e3220e3]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_15:List (List Nat):=[[yf,y7,y3,yy,y1,y2,y4],[y1H,y0,y7,y3,y1,y2,y4],[y1w,y7,y3,yy,y1,y2,y4],[y0,y7,y10,yy,y1,y2,y4],[y0,y7,y3,y6v,y1,y2,y4],[y0,y3,yy,y8,y5,y2,y4],[y0,y3,yy,y8,y5,y2],[yn,y0,y3,yy,y8,y2],[ym,y0,y3,yy,y5,y2,y4],[yA,ym,y0,y3,yy,y2,y4],[yf,y3,yy,y1,y5,y2,y4],[yf,y3,yy,y1,y2,y4],[y1H,y0,y3,y1,y5,y2,y4],[y1H,y0,y3,y1,y2,y4],[y1w,y3,yy,y1,y2,y4],[y0,y10,yy,y1,y2,y4],[y0,y3,y6v,y1,y2,y4],[y1E,y3,yy,y1,y2,y4],[y0,y3,y9E,y1,y2,y4],[y4I,y0,y7,y1,y2,y4],[y0,y7,y3,y1,y2,y3D,y4],[y0,y3,y1,y5,y2,y3D,y4],[y0,y3,y1,y2,y3D,y4],[y1g,y3,y1,y5,y2,ya,y4],[y2Z,y3,y1,y5,y2],[yn,y2Z,y3,y1,y2],[y1N,y0,y7,y1,y2,y4],[yH,y0,y7,y3,y5,y2],[yn,yH,y0,y7,y3,y2],[y0,y3,yg,y2,y1a,y4],[y0,y6w,y3,yg,y2,y4],[y0,y7,y10,yg,y2,y4],[y0,y7,y3,y9F,y2,y4],[yu,y0,y7,y10,y2,y4],[y16,y0,y7,y3,y5,y4],[y0,y3,y8,y2,y1a,y4],[y0,y7,y3,y8,y5,y2,ya],[yf,y0,y7,y3,y8,y5,y2],[y0,y3,y8,y5,y2,y1a],[y0,y7,y3,y9G,y2,y4],[y3X,y0,y7,y3,yT,y2,y4],[y1N,y0,y7,yT,y2,y4],[y0,y7,y3,yT,y5,y4],[yA,y0,y7,y3,yT,y4],[y1t,y0,y3,y1,y2,ya,y4],[y9H,y0,y3,y1,y5,y2,y4],[y0,y7,y14,y1,y5,y2,y4],[y0,y7,y3,yv,y2,ya,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_15:LN true s19_T 6 s19_d_6_15:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 447 71 [0x23320011003f6e33b3233b3106e201f2e166f0c01fd16046d03f293e3d0fc6d0e03e0d0003e4d0fd162d0d011336e436366f2f6e03e3fd09e003e3f30166f0c0,0x1f8e6161f3cf313041320e2fc62e0b123e0110b1002e2006610224f4cfd16241100110300301100110b1fd07ff37fd07ffd07ffd160f8e22f382e0bfe01133f1,0xf1000446e3f386e03e266fd09ffd09f46e000446ef00011002206e23e211f20f202e100362ef2001103f3ce01e30e12e40e5fa10101013012ed303001010110,0xe12ef110ef802ef800e531e101e10e8f39303e00e030e5fa33e01e2001e6010e21e10e11e22230e03e160e61ed0e4230e2220e5f4d30fd08d0e23e21e4001e20,0xe21e00e110d0f7000d0d0fd16433fd16503f8f303fc6f4e0fd167fa430fd16703d0d00e03e9fd1680e031eb00fa51e1fa5fd1691e90e1f71b6110bfbf010e130,0xe0b60e31e10e1fa63e10122112f3ab3330e122020b1b11b3f2b1fd164f4f01f2b3f9000]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_16:List (List Nat):=[[y0,y3x,y3,y1,y5,y2,y4],[yf,y0,y3,y1,y2,y1a,y4],[yf,y1t,y0,y3,y1,y2,y4],[yf,y0,y7,y3,yv,y2,y4],[yf,yG,y0,y7,y3,y2,y4],[y0,y3,yv,y2,y1a,y4],[y1t,yG,y0,y3,y2,y4],[y0,y7,y3,y9I,y5,y2,y4],[y6x,y0,y7,y1,y2,y4],[y9J,y0,y3,y1,y2,y4],[y0,y9K,y3,y1,y2,y4],[y9,y3i,y0,y1,y2,y4],[y9L,y3,y1,y2,y4],[y9,yP,y0,y1,y2,y4],[y9,yz,y0,y1M,y1,y2,y4],[y9,yz,y1K,y0,y1,y2,y4],[y9,yz,y0,y1h,y2,y4],[y3,y1P,y2E,y2,y4],[y9M,y3,y1,y2,y4],[y0,y10,y1P,y1,y2,y4],[y0,y3,y9N,y1,y2,y4],[y0,y3,y9O,y1,y2,y4],[y9,y1b,y0,y1,y2,y4],[y9P,y0,y3,y1,y2,y4],[y9,y1b,y0,y1,y5,y4],[y3,y3Y,y3v,y2,y4],[y9Q,y0,y3,y2,y4],[y9,y0,y1M,yp,y1,y2,y4],[y9R,y0,y3,y1,y2],[y9,y3Z,y0,y1,y2,y4],[y0,y3,y1,y6y,y5],[yI,y0,y26,y1,y2,y4],[yB,y0,y4O,y1,y2,y4],[y0,y3,y1,y4k,y2,y4],[yB,y3,y1,y11,y2,y4],[yB,y0,y3,y8,y1,y5],[y0,y9S,y3,y1,y2,y4],[yB,y1R,y3,y1,y2,y4],[y0,y3,y1,y5,y2d,y4],[yB,y3,y1,y5,ya,y4],[yB,y0,y3,yv,y1,y5,y4],[yB,y0,y3,y1,y5,yD,y4],[yt,yB,y0,y3,y1,y5,y4],[yG,yB,y0,y3,y1,y5,y4],[y0,y3,y1,y6z,y5,y4],[y0,y3,y1,y5N,y2,y4],[yd,y0,y3,y1,y11,y5,y4],[yd,yI,y0,y1,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_16:LN true s19_T 6 s19_d_6_16:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 366 120 [0xfd0cd01b100204f8f033113f3b2b12fd16722b11103b12f501fd0d02f90fd0d1fa73e0030fd14e0e03e5fd16cfd16d300330fd16d0e3f1c3030f210e32e01120,0x2e36e20e03ef500e43ed00b6b60eb2efe00e7b3b6b3b60e92e00e2b6b3b33b6e10e13e301ef210e12efe00eb240e52e30e12e10ef202e10ebb5b520ef101e90,0xe72e06e20e020e11ef210ef201e10ef20102e60e52ef60b5b5b6e10e92ef210ed3e71bc1e03003e11e8212e26e23ef10022034fc7441e13e1001e22e04e2043f,0xc73344fd16f443e023234433fd17043e322fc83301eb02204e01e0001e22e04e06eafd172fc9fd16f6e0224e02004fd174446e133fd1704e022bdbd2e0f912fd,0x172fca2fc02fd177fd1782fcbfc1fd17a2fc823e2fc9fd1553fd17b2fd17c23fc2320fd0913e30e53ef600220fd17d342fd17d02003003e60bcbc0e4]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_17:List (List Nat):=[[yd,yI,y0,y1,y5],[y0,y3,y8,y1,y5,y4s],[yd,y0,y3,y8,y1,y5,ya],[yf,yd,y0,y3,y8,y1,y5],[yd,y0,y3,y8,y5,yD],[yd,y6A,y0,y1,y2,y4],[yd,y0,y3,y1,y5,y3f],[yQ,yd,y0,y3,y1,y5,ya],[y9T,y4U,y0,y3,y1,y2,y4],[y4U,y0,y3,y1,y5,y4],[y0,y5P,y3,y1,y2,y4],[yd,y0,y6B,y3,y1,y4],[yd,y0,y1R,y3,y1,y5,y4],[y0,y9U,y3,y1,y5,y4],[yd,y1F,y0,y3,y1,y5],[y0,y3,y1,y5,y2d,ya,y4],[yd,y0,y3,yv,y1,ya,y4],[yd,yt,y0,y3,y1,ya,y4],[yd,y0,y1J,y1,y5,y4],[yf,yd,y0,y3,y1,yD,y4],[yf,yd,yG,y0,y3,y1,y4],[yd,y1o,y0,y1,y5,y4],[y0,y3,y4i,y1,y5,y4],[yd,y0,y3,y1,y13,y5,y4],[yd,y3,y1,y13,y5,y4],[yd,y2k,y3,y1,y5,y4],[yd,yP,y0,y1,y5,y4],[yd,yH,y0,y3,y1,y5],[yd,y1U,y0,y3,y1,y5,y4],[yd,y0,y1m,y1,y5,y4],[y4j,y0,y3,y1,y5,y4],[yd,y0,y2x,y3,y1,y5,y4],[y9V,y3,y1,y2,y4],[yI,y0,y1r,y1,y2,y4],[y9W,y0,y3,y1,y2,y4],[y0,y3,y9X,y1,y2,y4],[y9Y,y0,y3,y1,y2,y4],[y0,y3,y9Z,y1,y2,y4],[yM,y3,y40,y1,y2,y4],[yM,y0,y1i,y1,y2,y4],[y9,yM,y0,y1,y2,y4],[yM,y0,ya0,y1,y2,y4],[y0,y3,y1,ya1,y2,y4],[yM,y3,y1,yO,y2,y4],[yM,y0,y1y,y1,y2,y4],[yM,y3,y1,y11,y2,y4],[ya2,y0,y3,y1,y2,y4],[y9,yM,y0,y1,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_17:LN true s19_T 6 s19_d_6_17:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 416 16 [0x3ebfd17e3ed0f92f930e3203440033fd17e3e50e26fcc0e03fd17023fd16f20f920fd18203343f6432034220f9323fc83e200f940030fcd0e81e30e01e00e134,0x302e130fd1860e6224e01e12e00e3330bfbf00b6e10e01ed0220fcefd0941e10e3110042fce0202e00e02e00e12e10e32e4002e002fcf0e34fd13a44bd2fd1,0x72201f950fc90e12e302e062e5f64622332f95006e10020110b6e120e1220fc30e13e10e1330e33fca3f910f6202003fd18a30e03e50f62002e20e02e70e53fd,0x17730e03e30bc0e3203fd1783e000203e40062fcb330f94bcfd17abce20030bce20e1fcd0e1220e3330fd15bb6e40e0fd17c2fd17b0e126efa00e961130ef501,0xe50e51e10e32e50e42e10ef001e90eb2e10eb1e10eb1e00e81e70e3b5b5b6b62e10ed1e70e210e92e90e31e10e31e10e51e10e11e10e31e10e31e10ea1e50ebb,0x6b62202e20e42200]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_18:List (List Nat):=[[ya3,y0,y3,y2,y4],[ya4,y0,y3,y1,y4],[ya5,y3,y1,y2,y4],[yW,y2A,y3,yg,y1,y2,y4],[ya6,y0,y3,yg,y1,y2,y4],[yC,y0,y2A,yg,y1,y2,y4],[yC,y0,y2A,y1,y2,y4],[y1p,y0,y4P,y1,y2,y4],[y0,y3,yg,y1,y6C,y2,y4],[y0,y3,y1,y6C,y2,y4],[y1p,y3,yg,y1,yO,y2,y4],[y1p,y3,y1,yO,y2,y4],[y0,y3,y1,y5,y2,y4p],[y1p,y3,y1,y5,y2,ya],[y1p,y0,y3,y1,y5,y2,yD],[yt,y1p,y0,y3,y1,y5,y2],[y0,y3,y1n,y1,y5,y2,ya],[yf,y0,y3,y1n,y1,y5,y2],[y0,y3,y1,y5,y2,ya7],[y0,y3,y1n,y5,y2,yD],[y0,y3,y3j,y1,yO,y2,y4],[yW,y0,y3,y3j,y1,y2,y4],[y0,y3,y3j,y1,y5,y2],[y0,y3,yg,y1,y4u,y2,y4],[yl,yC,y0,y1,yO,y2,y4],[y0,y3,y1,y4u,y2,y4],[yl,y0,y3,y1,yO,y5,y2],[y5Q,y0,y3,yg,y1,y2,y4],[yl,yW,yC,y0,y1,y2,y4],[yl,yC,y0,y1,y5,y2],[yl,y6D,y0,y1,y2,y4],[y0,ya8,y3,y1,y2,y4],[yl,y0,y6E,y3,y1,y2],[ya9,y0,y3,y1,y5,y2],[yl,y1j,y0,y3,y1,y5],[y0,y3,y1,y5,y2,y4p,ya],[yl,y0,y3,yv,y1,y2,ya],[yl,yt,y0,y3,y1,y2,ya],[yl,yf,y0,y3,y1,y2,yD],[yl,yf,yG,y0,y3,y1,y2],[yl,y1o,y0,y1,y5,y2],[y0,y3,yaa,y1,y5,y2],[yl,y0,y3,y1,y13,y5,y2],[yl,y3,y1,y13,y5,y2],[yl,y2k,y3,y1,y5,y2],[yl,yP,y0,y1,y5,y2],[yl,y1U,y0,y3,y1,y5,y2],[yl,y0,y2x,y3,y1,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_18:LN true s19_T 6 s19_d_6_18:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 394 61 [0xed1e10ef212e20ef102efe00e71001fd18b1e0fd18b00b3b3131e0bfe00013221e1221e02662e102e1bfbf01012e503302e0002e1121001e242ed3e14e12244,0x2e0f3c2e1b6fd18cb62e0c422fd18d233fd18c20023fd18e030332030320022f962e90e42e10e0f96030fd19003e30e22121122121b80212203e800330e11f,0xd19102022001b3fd1911e2b6e3011022001e0b6dc24b60201102fd192fd192b30fd18bbf0e22203e203e00e41e1001101e0001e9022001e0331e10e311002e10,0xe3220e02e00e12e10e12e5fd19320e0f5d22c422b6b622fd1940fd18c30e0f96233fd194002200220060110b6e006e203e103e500330e1dcb62b603020e1dcb6,0xe3011030300220e122002e70e3d3b60033003e3030023fd190330b6230e12]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_19:List (List Nat):=[[yC,y0,y3k,y1,y2,y4],[yH,y0,y3k,y3,y1,y2,y4],[y41,y3,y1,yO,y2,y4],[y0,y2l,y3,y1,yO,y2,y4],[y6F,yH,y0,y3,y1,yO,y2],[y0,y3k,y3,y1,y5,y2,y4],[yab,y0,y3,y1,y2,y4],[yf,y3,y1,yO,y2,y4],[y9,y0,y3,y1,yO,y2,y4],[y0,y10,y3,y1,yO,y2,y4],[y0,y3,y1,yac,y2,y4],[yC,y0,y42,y1,y2,y4],[yH,y0,y42,y3,y1,y2,y4],[yW,yH,y0,y3,y1,y2,y6G],[yW,y4V,y3,y1,y2,y4],[yW,y0,y2l,y3,y1,y2,y4],[yW,y3,y1,y2,ya,y4],[yC,y0,y2l,y1,y2,y4],[y9,yC,y0,y1,y2,y4],[y3M,yP,y0,y1,y2,y4],[y3N,yP,y0,y1,y2,y4],[yH,yad,y0,y3,y1,y2,y4],[yH,yae,y0,y3,y1,y2,y4],[y0,y2l,y3,y1,y5,y2],[yn,y0,y2l,y3,y1,y2],[y1N,y0,y3,y1,y2,y4],[y0,yaf,y3,y1,y2,y1L,y4],[yag,y0,y3,y1,y2,y4],[y0,yah,y3,y1,y2,y4],[y0,y1y,y10,y1,y2,y4],[yV,y0,y3,y1,y11,y5,y2],[yI,y0,y43,y1,y2,y4],[y0,y3,y1,y11,y5,y44],[y0,y43,y3,y1,y5,y2,y4],[yai,y0,y3,y1,y2,y4],[yf,y3,y1,y11,y2,y4],[y9,y0,y3,y1,y11,y2,y4],[y0,y3,y1,yaj,y2,y4],[yI,y0,y4W,y1,y2,y4],[yV,y16,y0,y3,y1,y5],[yV,y3,y1,y2,ya,y4],[yV,y3,y1,y5,y2,ya],[y9,yI,y0,y1,y2,y4],[yI,y0,y3,y1,y5,y2,ya],[yf,yI,y0,y3,y1,y5,y2],[y9,yI,y0,y1,y5,y2],[y0,y6H,y3,y1,y5,y4],[yf,y0,y3,y8,y1,y2,ya]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_19:LN true s19_T 6 s19_d_6_19:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 471 119 [0x1e03e1101e301e1001b3b31120b7110020e8122112301e0012014002041b3bcbc1e00eb1e10e1110e52e30012411b63b32123b3116b3220e7b31b310eb23e320,0x12e03e12b3b3221002020e21e201e002121bf012e00e1110e21e40e110e110e43e0110ea110e32e00e2b3e03e60bfbf033b3e03b3e03e60bfbf0b3e0331121b3,0xbf02212b33022030e53e10e5220e31e10eb1e10e412e2b3b31e00eb1e10e73ef4000fd09ffd09f220ef103e20021e03e1101e301e43003e50e13e90e53e10e01,0x6012002021b3cb1e10eb1e10e3110e56e10e114211b6b6b323e8003e90e323e32013e4003300202003e003e00e22203303e00330033001e22e10e01e9010e211,0x2e6002e20e420e0220e2110e23e02e00e13e222c83f550f923c803223c8030322f790f9300b6c8c8033003e0223e10300220bce00e13e5011020020]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_20:List (List Nat):=[[y9,y0,y3,y8,y1,y2,ya],[y0,y14,y3,y8,y1,y5,y2],[y1T,y0,y3,y1,y5,y2,ya],[y1T,y0,y3,y1,y5,y2],[y0,y1J,y3,y8,y1,y5,y2],[yf,y0,y3,y2m,y8,y5,y2],[y1U,y0,y3,y8,y5,y2],[y0,y1m,y3,y8,y5,y2],[y0,y5O,y3,y1,y5,y2],[yQ,y9,y0,y3,y1,y2,ya],[yQ,y0,y14,y3,y1,y5,y2],[yQ,y0,y1M,y3,y1,y5,y2],[y6I,y0,y3,y1,y5,y2,y4],[yak,y0,y3,y1,y2,y4],[y9,y0,y1R,y3,y1,y2,y4],[y0,yal,y3,y1,y2,y4],[y0,y1R,y2i,y3,y1,y2,y4],[y1N,y0,y1i,y1,y2,y4],[y2Z,y1i,y3,y1,y2,y4],[y0,y1i,y3,y2g,y2,y4],[y0,yam,y3,yT,y1,y2,y4],[y3X,y1N,y0,y3,y1,y2,y4],[y4r,y0,y3,yT,y1,y2,y4],[y1N,y4r,y0,y3,y1,y2,y4],[y1N,y0,y3,y1,y5,y4],[yA,y1N,y0,y3,y1,y4],[yan,y0,y3,y1,y2,y4],[y0,yao,y3,y1,y2,y4],[y3L,y3,y1,y2,ya,y4],[y2B,y0,y3,y1,y2,y4],[y2B,y3,y1,y2,ya,y4],[y2B,y3,y1,y2,y4],[y1f,y14,y3,y1,y2,ya,y4],[y0,y3,y2m,y1,y2,ya,y4],[yf,y0,y3,y3h,y1,y2,y4],[y9,y0,y14,y1,y5,y2,y4],[y1K,y3,y1,y2,ya,y4],[y0,y3,y1h,y1,y2,ya,y4],[y9,y0,y14,y1,y2,ya,y4],[y9,y0,y14,y1,y2,y4],[y9,y0,y3,y1,yE,ya,y4],[y9,y0,y3,y1,y2,yL,ya],[y0,y14,y3,y1,y5,yE,y4],[y0,y14,y3,y1,y5,y2,yL],[y0,y14,y3,yv,y1,y2,y4],[yt,y0,y14,y3,y1,y2,y4],[y2k,y3,y1,y2,ya,y4],[yP,y0,y3,y1,y2,ya,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_20:LN true s19_T 6 s19_d_6_20:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 458 76 [0xb6b6fd0d9200fd19500c80303fd16412e20e2d00fba00c8c800fbf02e000fd196020d00fbafd16500fd1950fd1820e1223030c8f64c8c8002030202e000d0fd1,0x970e1d0e00e1d00f940e3d0d0f733030e933fcd3e10022030e933fd1860e044faa0220330e03312002021b3b31e00eb1e10e3142113b32020e4b311b30eafd09,0x4e0b3121021e30e21e101e10e02116e00ef20c830ea1e1b3b31e1b3012001e133012fd16912110b3220e333b6bc0bcbc0e2b6b6d30e7220e13bcbc0e76e50e96,0xef000edf6520e3f9720e22e20e32e10e42eb0e32e2022002e00e3f65fd19a0e14e10022fd19b2b120e940e12e0fd19c22fd19d0ef31f65f97fd19b0e110e1130,0xe530e110e72fd19e2022b64e02e1fd0e0120f983311fd1a0001e1c0c0bcc8c811b6b61e00b3f98b320e3144114f74bc60212e2f51c8202012202021bcbc01220,0x2e1c8c81201b301b3f2bb3010b31220e12e00e02002e40e7220e22e11b3113f3dfb0b33b3300]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_21:List (List Nat):=[[yP,y0,y1,y2,ya,y4],[y27,y0,y3,y1,y2,ya,y4],[y27,y0,y3,y1,y2,y4],[yt,y0,y3,y3h,y2,ya,y4],[y1B,y0,y3,y1,y5,ya,y4],[y1W,y0,y3,y1,y5,y2,ya],[y9,y0,y1J,y1,y5,y2,y4],[y9,y0,y1J,y1,y2,y4],[y0,y1J,y3,yv,y1,y2,y4],[y0,y1J,y3,y1,y2,yD,y4],[yt,y0,y1J,y3,y1,y2,y4],[yG,y0,y1J,y3,y1,y2,y4],[yf,y0,y3,y2m,y2,yD,y4],[yf,yt,y0,y3,y2m,y2,y4],[y0,y3,y2m,y2,yD,y4],[yf,y1o,y0,y1,y2,y4],[yf,y2B,y3,y1,y2,y4],[yf,y1o,y3,y1,y2,y4],[yf,y1o,y1,y2,y4],[yf,y1M,y3,y1,y2,y4],[yf,y0,y3,y1h,y1,y2,y4],[yf,y0,y3,yap,y1,y2,y4],[yf,y3,y1,y13,y2,y4],[yf,yP,y0,y3,y1,y2,y4],[yf,yP,y0,y1,y2,y4],[yf,y1U,y3,y1,y2,y4],[yf,y0,y1m,y3,y1,y2,y4],[yf,y27,y0,y3,y1,y2,y4],[yf,y0,y2R,y3,y1,y2,y4],[yt,y0,y1M,y3,y1,y2,y4],[y1K,y0,y3,y1,y2,yD,y4],[yt,y1K,y0,y3,y1,y2,y4],[y9,y0,y3,y1,y2,y1a,y4],[y0,y3,y1h,y2,yD,y4],[y9,y0,y3,y1,y13,y2,y4],[y9,y3,y1,y13,y2,y4],[y9,y2k,y3,y1,y2,y4],[y9,y1U,y0,y3,y1,y2,y4],[y9,y0,y1m,y1,y2,y4],[y9,y0,y2x,y3,y1,y2,y4],[y1A,y1M,y3,y1,y2,y4],[y1A,y0,y3,y1,y3R,y2,y4],[y1A,y0,y3,y1h,y1,y2,y4],[y1t,y0,y1M,y3,y1,y2,y4],[y2b,y1K,y3,y1,y2,y4],[y2b,y0,y3,y1h,y1,y2,y4],[y1t,y1K,y0,y3,y1,y2,y4],[y4X,y1K,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_21:LN true s19_T 6 s19_d_6_21:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 374 101 [0xf99f9ab33b330e1f330e2f8d0e8f330e1f8d0e11010e8b311b30e9fd0e4f7b0e3f9000f950fd1940e010e14e0fac0bc6002e1f750c8202e10e12b6b62e202e20,0x2e002e0fd1a3202112b3b300221120022b32b302e30e42203e50e4200211b30eb2b1b1220ea2e20e8220e32e30ef202b6b6fd1a40ef212b12211b100220e311,0x23f76b120220e1f2a11fd1a30ebfd1a5b1b10e22331b333b32b1f53f3fb333b30ebfd1a6f220e7b1fd1a80e52113b31132b1f3e0e1211b31b3b12f7730100200,0xfd1a9f9b2e003030303e40e1233f543030fc4003e20fd16d0e1f2a11b6211b6fd0efb6b320e3f2a11b60e7fd1ab3e0002e10eb2e00e212312b323b3f9bb3b30e,0x3b600220e71b62113f7800b32002b6fd1ac2211b6e0b3fd1ad1b3fd1aeb33b32fd1acb3e22e0f98fd1ad00b313b3fd1aef9b2]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_22:List (List Nat):=[[y9,y0,yaq,y3,y1,y2,y4],[y1t,y0,y3,y3R,y2,y4],[y9,yar,y0,y3,y1,y2,y4],[y9,y0,yas,y3,y1,y2,y4],[y4X,y0,y3,y1h,y2,y4],[y9,y0,y3,y1,yat,y2,y4],[y0,y3O,y3,y1,y5,y2,y4],[y3O,y3,y1,y13,y5,y2,y4],[y3M,yP,y0,y1,y5,y2,y4],[y3N,yP,y0,y1,y5,y2,y4],[y0,y1m,y3,yv,y2,y4],[y4n,y0,y3,y2,y4],[y4v,y0,y3,y1,y5,y2,y4],[yau,y0,y3,y1,y5,y2,y4],[y1w,y0,yav,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_22:LN true s19_T 6 s19_d_6_22:=lSF (nl:=270) (nx:=s19_x_5) (dH s19_P 146 107 [0xb3e0112b3b320030fd1afb33e213211b6b6b32020b3e0112b3b320303fd1af3e401b620103b3001fd1a5012002021b301f2a1030dc1fd1ab1fd1a50fabb30030,0xd322f99fd1a60f7ab3030d30f9af22fd0f33e00efa0fae33f570ef3013002231fd1a81b3fd197b312002021b300211b30e9de2e00e3]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6:List (List Nat):=((((s19_d_6_0 ++ s19_d_6_1) ++ (s19_d_6_2 ++ (s19_d_6_3 ++ s19_d_6_4))) ++ ((s19_d_6_5 ++ (s19_d_6_6 ++ s19_d_6_7)) ++ (s19_d_6_8 ++ (s19_d_6_9 ++ s19_d_6_10)))) ++ (((s19_d_6_11 ++ (s19_d_6_12 ++ s19_d_6_13)) ++ (s19_d_6_14 ++ (s19_d_6_15 ++ s19_d_6_16))) ++ ((s19_d_6_17 ++ (s19_d_6_18 ++ s19_d_6_19)) ++ (s19_d_6_20 ++ (s19_d_6_21 ++ s19_d_6_22)))))
theorem s19_l_6:LN true s19_T 6 s19_d_6:=(LNa (LNa (LNa (LNa s19_l_6_0 s19_l_6_1) (LNa s19_l_6_2 (LNa s19_l_6_3 s19_l_6_4))) (LNa (LNa s19_l_6_5 (LNa s19_l_6_6 s19_l_6_7)) (LNa s19_l_6_8 (LNa s19_l_6_9 s19_l_6_10)))) (LNa (LNa (LNa s19_l_6_11 (LNa s19_l_6_12 s19_l_6_13)) (LNa s19_l_6_14 (LNa s19_l_6_15 s19_l_6_16))) (LNa (LNa s19_l_6_17 (LNa s19_l_6_18 s19_l_6_19)) (LNa s19_l_6_20 (LNa s19_l_6_21 s19_l_6_22)))))
def s19_x_6:=t16 s19_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_6:1071=s19_d_6.length:=by decide +kernel
def s19_d_7_0:List (List Nat):=[[y6,y0,y45,y1,y2,y4],[ye,y6,y0,yg,y1,y2,y4],[ye,y6,y0,y8,y1,y2,y4],[ye,y6,y0,y1,y5,y2,y4],[y1Q,y6,y0,y1,y2,y4],[y46,y0,y3,y1C,y2,y4],[yaw,y0,y3,y1,y2,y4],[yax,y0,y3,y1,y2,y4],[y46,y0,y3,y1,y5,y2,y4],[y2C,y0,y3,y1,y1C,y2,y4],[y2D,y0,y3,y1,y1C,y2,y4],[y6,y0,y7,y1C,y2,y4],[y6,y0,yj,y1,y2,y4],[y6,y0,y3,y8,y1C,y2,y4],[y6,y0,y3,y1,y3A,y2,y4],[y6,y0,y3,y1,y3B,y2,y4],[y6,y0,y3,y1,y1C,y5,y2,y4],[y6,y0,y4Y,y1,y2,y4],[y6J,y15,y0,y3,y2,y4],[y6,y39,y0,y3,y1,y2,y4],[y6,y2Q,y0,y3,y1,y2,y4],[y15,y1e,y0,y3,y1,y2,y4],[y15,y1q,y0,y3,y1,y2,y4],[y2D,y15,y0,y3,y1,y2,y4],[y15,y6,y0,y7,y2,y4],[y15,y6,y0,y3,y8,y2,y4],[y15,y6,y0,y3,y1,y5,y2,y4],[y39,y0,y3,y1,y2,y4],[y2Q,y0,y3,y1,y2,y4],[yJ,y15,y0,y3,y2,y4],[y15,yc,y0,y3,y1,y2,y4],[y15,yk,y0,y3,y1,y2,y4],[yb,y15,y0,y3,y1,y2,y4],[y15,y0,y3,y2,y1d,y4],[ym,y15,y0,y3,y2,y4],[y15,y0,y3,y1,y5,y2,y4],[yn,y15,y0,y3,y1,y2,y4],[yR,y6,y0,y1,y2,y4],[y6,y0,y3,y2E,y2,y4],[y30,y6,y0,y3,y1,y2,y4],[y30,y6,y0,y3,y2,y4],[y1e,y0,y3,y1,y6K,y4],[y31,y1e,y0,y3,y1,y4],[y1e,y6,y0,y7,y1,y2,y4],[y1b,y1e,y3,y1,y2,y4],[yR,y1e,y0,y1,y2,y4],[y1e,y0,y3,y2E,y2,y4],[y30,y1e,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0:LN true s19_T 7 s19_d_7_0:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1112 120 [0x1efc22e301ec5e611f0544f091151e001e5d1d11e54eaf0555f0a1e141f0e422022b12e3b1e45e9b1e05e4f051f181f0e4e05e145e01171ef715e1115ef001e1,0x5e61e1f191e15e401ef415ea001ec0e61ef810e41ef600e51ef810e15e0223e2fa015e10e05e34e0505e52e53e3445e145e115e001e151f351104e11e8f0f1e1,0xf491e45315e14e61e351f2c51f6b05e11eef2d1e45445e14e1551edf0f1ef11f6c1e2f4a1e1f4b26221eb01e0f491e001e0f2d1e2771ef01f1a1e1f1b2621e20,0x114401130130014e01e8f1a1144551e04f3641e6001e15e00e01e05e0001501e9f6c1e85e21e0f6d44f6ef2e51e6001e14e00e014001e04e001e9f4a1e9f6d5,0x5f2911f2f4e030150040515f4bf1b22f301f31f36f6d1f4c1f2e5f2f4e4171efc25e31f191e55e64e21efe05e51e05e0001e501e05e0001501e633f373e3511f,0x38343e11e0fa11e25f6f55001e14e0001e5013001e04e001e6fa21f391e1f3855fa31e5f4d1e1f70415f355e11e45e004e31e35131154e01e45314415f6b5e11,0xe45e004e315e01e25e21e35445e0105e01e35135e21e95e014e21e0544551ef00fa11e2f4d1ef51f4e2621101e1d11e0351e0441e33e013513e14e21e4551133,0xb121fa41f385f6f4f704e0151445515f4e1fa513e0001e0050e01e003e88e10e51e50e63ef800e51e0050e01e00f110ef101e50e68e00ef801eb5e64e41efe0,0x5e415cd1e1001e85e004e31e55131154e01e3551e05314e215c51e1001e85e004e31e05e01e25e21e2551e05445e3105e1115e01e55135e21e95e004e61e0544,0x5e31e601ef615e5f71fa65e21ee51e2331ee4e01ef30f3a34330053e7f4ffd0cd3e10e033b0b0330034aa3005e015144553e9f3b13e7f3a445e034501143f500,0x303e051153e241e03e043e10053e94e03005e13e74e05355227115e12e4b7112ec01015ea01e15e94ec1e701e05e3115501ef715e401e20101e133b71e25e334,0xe31e05500110113e201501e7b71e12e231315e00135e32b7112e334e52e94e42ef61fd0d02ef211e30fd0d11e4070ef201101e30e21ef602e1331e121b7b71e1,0x21b71126e30e01e42e01fa71e1226e475ef002e10f1c0ef412275e10eb5e10fd0d40ef715f1c552fd0d422080e81e50ef3190ef005e02e40e25ed0e7]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1:List (List Nat):=[[y30,y0,y3,y2,y4],[yay,y0,y3,y1,y2,y4],[yaz,y0,y3,y1,y2,y4],[yh,y1e,y0,y3,y1,y2,y4],[y1e,y0,y3,y1,y5,y4],[yA,y1e,y0,y3,y1,y4],[y6,y0,y3,y1,y2,y2S,y4],[y6,y0,y3,y1,y2,y2S],[yaA,y6,y0,y3,y1,y2],[y6,y0,y2c,y1,y2,y4],[y6,y0,y3,yaB,y1,y2,y4],[y2C,y31,y0,y3,y1,y4],[y2C,y6,y0,y7,y1,y2,y4],[y4A,y0,y3,y1,y2,y4],[yaC,y0,y3,y1,y2,y4],[y31,yc,y0,y3,y1,y4],[yi,y31,y0,y3,y1,y4],[yX,y6,y0,y1,y2,y4],[yaD,y6,y0,y3,y1,y2,y4],[y1q,y0,y3,y1,y2,y6L],[y32,y1q,y0,y3,y1,y2],[y1q,y6,y0,y7,y1,y2,y4],[yM,y1q,y3,y1,y2,y4],[yX,y1q,y0,y1,y2,y4],[yaE,y0,y3,y1,y2,y4],[yh,y1q,y0,y3,y1,y2,y4],[y1q,y0,y3,y1,y5,y2],[yn,y1q,y0,y3,y1,y2],[y6,y0,y3,y1,y2T,y2,y4],[y6,y0,y3,y1,y2T,y4],[yaF,y6,y0,y3,y1,y4],[y6,y0,yK,y1,y2,y4],[y6,y0,y3,yaG,y2,y4],[y6,y0,y3,y4x,y1,y2,y4],[y6,y0,y3,y4x,y2,y4],[y2D,y32,y0,y3,y1,y2],[y2D,y6,y0,y7,y1,y2,y4],[yaH,y0,y3,y1,y2,y4],[y32,yk,y0,y3,y1,y2],[yb,y32,y0,y3,y1,y2],[y6,y0,y3,y8,yq,y2,y4],[y6,y0,y3,y1,y1l,y2,y4],[y6,y0,y3,y1,y1Z,y2,y4],[y6,y0,y3,y1,yq,y5,y2,y4],[y6,y0,y1c,y3,y1,y2,y4],[y6,y0,yY,y3,y1,y2,y4],[yh,y6,y0,y3,y8,y2,y4],[yh,y6,y0,y3,y1,y5,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1:LN true s19_T 7 s19_d_7_1:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1128 10 [0x50303e60e052e54e005500240e45e02e2090e280e35ed0ef9010e050e010e0440ef0052e10e850ea440eb10fa8001e40e5101e30030e31e30e34e06e70a0e952,0xe10ea50ec440eff05e02e60e15e90e91e600115401001e15e0001001e15e0001e85e41e6fa9f721ea5ec1e80fd0d11e15b01e001e05501ef30551edfd0d81e65,0xe41e15e21e55e61e75e61efa05e2275ef502ef00b7112eb313154e5115e01e05e01e151e0515e2151e93b71e4b7115e334e01531155fd0d05e21e25ee1e15ea1,0xe92e1c21e221b7b71e121b71126e31f491e1f0f112e21e0fd0d91e122316e1001e3b50e11e370eb1efa10e41e005e11e002e10ed1e50e15e30e5550ef4070e41,0xef000e01e401e20e11ef705e71e205ef001e15ea1e955227115e12e4b7112ec01015e801e15e94e25e501e20101e133b71e25e31e7501101015e01501e5b71e0,0x5315e41e25e31fd0da1ef3101f731e4070ef201101e20e11ef602e1d61e221b7b71e121b72e21e2001e32212e01faa1e122662e275ef002e00ef612275e10eb5,0xe00ef6110e0550010e0550ef005ef000e5550ef2010fab001e40e5101e20e31e10e35e02e30e2b00e95e70e5550eb550efd05e02e30e45e90e91e6001e15e000,0x1001e154400100115501e65e61e4fd0def2a1ee5e14e61e701e0440110f731e14a1ee4e51e7fd0e01ec4e41e15ef401e75511551efd05e2275ee4e52ef00b711,0x2eb4e25e71e701e05e3115501ef715e4115e01e05e01e1551f2c115513e25151eb3b71e4b71e12e41e15e131315e42e1f2c2e035e84e42ef00b712ec34e15e41,0xfd0da15e11e35e61ea5ea1e92e1c31e221b7b71e121b72e21e2f2d1e32e01e0f741e122662e101e0050e01e006e10ed1e50e550ea440ef0070e41ef000e01e40,0x1e20e11ef70511001e85e801e95ea1ed01401130130014e01f12f121e4f1a11441e04f5141e6001e15e00e01e05e0001501ef60f3d44fd0e4fac51e6001e14e0,0xe014001e04e001ef40f3d55f7511f764301500405f1d15f1b22f52f51f3d1f531fac5f7641e0001e15e0001e301e05e0001501ec33f373e3fad343e4f3e3e01,0x1e14e0001e3013001e04e001ecde1f391e1fad55f771e5f54411fd0ee1e1b7b711351e0441e2013e3014e01e333133fd0efb1e0fd0f0b1fad5f3e4f5441500,0x305151f783]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_2:List (List Nat):=[[y1s,y6,y0,y3,y1,y2,y4],[y6,yc,y0,y7,y1,y2,y4],[y6,y0,y3,y1,y2,yL,y4],[y6,y0,y3,y1,y2,yL],[y2H,y6,y0,y3,y1,y2],[y6,y0,y3,y1x,y1,y2,y4],[yi,y6,y0,y7,y1,y2,y4],[y1O,y6,y0,y3,y1,y2,y4],[y6,yk,y0,y7,y1,y2,y4],[y6,y0,y3,y1,yE,y2,y4],[y6,y0,y3,y1,yE,y4],[y2I,y6,y0,y3,y1,y4],[y6,y0,y3,y21,y2,y4],[y6,y0,y3,yr,y1,y2,y4],[y6,y0,y3,yr,y2,y4],[yb,y6,y0,y7,y1,y2,y4],[y6,y7,yy,y1,y2,y4],[y6,yy,y1,y2,y4],[y1g,y6,y7,y1,y2,y4],[y6,y0,y7,yg,y2,y4],[yu,y6,y0,y7,y2,y4],[y6,y0,y7,y8,y2,y4],[ym,y6,y0,y7,y2,y4],[y6,y0,y7,y1,y5,y2,y4],[y6,y0,y7,y1,y2,y4,y1v],[yn,y6,y0,y7,y1,y2,y4],[yA,y6,y0,y7,y1,y2,y4],[y0,y3,yg,y1,y1V,y2,y4],[y0,y3,y1,y1V,y2,y4],[y3P,y0,y3,yg,y1,y2,y4],[y3P,y0,y3,y1,y2,y4],[y6,y0,y3,yv,y1,y2,y4],[y6,y0,y3,yg,y1,y2,y4,y2U],[yH,y6,y0,y3,yg,y1,y2,y4],[yH,y6,y0,y3,y1,y2,y4],[y6,y0,y3,yg,y1,y5,y2,y4],[yn,y6,y0,y3,yg,y1,y2,y4],[yaI,y0,y3,y1,y2,y4],[yaJ,y0,y3,y1,y2,y4],[y6,y0,y2v,y1,y2,y4],[y6,y0,y3,y1,y2,yZ,y4],[y6,y0,y3,y1,y2,yZ],[y4Z,y6,y0,y3,y1,y2],[yaK,y0,y3,y1,y2,y4],[yaL,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y2,y1L,y4],[yaM,y0,y3,y1,y2,y4],[yaN,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_2:LN true s19_T 7 s19_d_7_2:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1353 100 [0x3e11e20101e133b71e25e334e31e100113e201501e72e031e6001e42e11e021b7b71e226e1171e12e36e6001015e31e05e0001001e15e0001e85e1115e01e4de,0xf721ea5ec1e701e05e3115501ef30551ebfd0f21e65e41e15e21e55e61e75e61efe0001e15e01e1501151015e01501e83b71e4b7115e334e01531e22e11e021b,0x7b71e121b71126e31701e67112e112e2316e201e20101e133b71e25e31e9015e01501e531551e5001e42e11e021b7b71e02e21e071e12e3662e40011001e15e0,0x1001e15440e01501e65e44e11e4fd0f3f2a1ec5e14e61e701e0440101e04e21ea4e51e7fae1ea4e41e15ef401e75511551efb101e05e3115501ef715e41100,0x1e15e01e1550c1115513e201501ea3b71e4b71e12e41e15e131315e42e1fd0f52e035e84e42ef00b712ec34e15e21e12e11e021b7b71e121b72e21e2701e671e,0x2e11e02266221efe0b7b711b7b711b7b711b7b71ebb7e111b7e11fd0f63bc31f0171e1fa71fd0d91faa1f741e27e5b71b71b7fd0f71b71f55f79f56fd0fbf7a,0x1e671efa1b7e111b7e11faf26223e019101211b7fb0b7e12e2121e0b7e52e21213312e03312113131e13b7e1f7bf3f2f57221ebca1e2fd1021ef51f7c2fb1213,0xe01f1a99101b7e01b7e261316e21d1b7fd0f7b7e561316e13313313e2113113b7e1f58b7b71f40f4136f4231ef00f7d11cc1e491edf551ef20f3266f4333f1b0,0xe0b1f4b00f4e21216622b1fd0f6f79fafb121fd10c12fb2fd10e1662e131fd10f13f7eb713e0f59b7131fb31f3ff7c3f40f413f32662e0662e10e022002e33f5,0x6332e33e4633b71212126e0226e21166f7f6e2113361e063b76b5223360e066006e1bcfd0fbbcbc2e133f57fb136f426e1266112e3113e11123b72e0b52e00e0,0x22002e13f7a332e33f433e061ef00b71e35e3113fd1143fd1153e901b801efd0fb01eff051e301e051e001e0411f5a5f805e122115003e20b8b8052e93b72e11,0x1344f4415515e22e1011531e15e44e52ef00b71e02ea31315e133f053e11315351003e50b8b803e0f05313153513e0133fb43e0b73e4f5b3fd114400150b7e0f,0x5b011540fd115f440b7e0055bf11011bf5e0115d2e1511515513e1f09d2300303300b8b80d2e0f09d2b7f7bd2d233fb5fb63f5a500150030515f3f1fd11d3131,0x4fb51301153113133f80503005f574fb64e21e391e301e05e3115501ef415ea1ef005e301551101ef415e7171ed5e61efe05e21e15e41e10011f71015e31e05e,0x1001e15e0001efc05ec1e391e2fa6101e05e3115501ef715e401e001e95e61e701e05e21ef220ec1ef410e35e02e20e380ed1e50ef015e02e00e053805e4b,0xf15e1005e0d55e0052e6b7b72e2fd11ef5c2e03131335e71ef5001e051e001e041ef2151e23e31ea01e05e3115501ef215e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_3:List (List Nat):=[[y6,y0,y1y,y1,y2,y4],[y6,y0,y3,y1,y2a,y2,y4],[yu,y6,y0,y3,y1,y5,y2,y4],[yn,yu,y6,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y3E,y2,y4],[y0,y3,y1,y3E,y2,y4],[y50,y0,y3,y8,y1,y2,y4],[y50,y0,y3,y1,y2,y4],[y16,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y8,y1,y5,y2,y4],[y6,y0,y3,y8,y1,y5,y2],[yn,y6,y0,y3,y8,y1,y2],[yaO,y0,y3,y1,y2,y4],[yaP,y0,y3,y1,y2,y4],[y6,y0,y3l,y1,y2,y4],[y6,y0,y3,y1,y24,y2,y4],[yaQ,y0,y3,y1,y2,y4],[yaR,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y2M,y2,y4],[yQ,y6,y0,y3,y1,y5,y2],[y4z,y0,y3,y1,y2,y4],[yaS,y0,y3,y1,y2,y4],[y6,y0,y1i,y1,y2,y4],[y6,y0,y3,yT,y1,y2,y4],[ym,y6,y0,y3,y1,y5,y2,y4],[yA,ym,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y5,y2,y1I,y4],[y0,y3,y1,y5,y2,y1I,y4],[y0,y3,y1,y2,y1I,y4],[y1A,y0,y3,y1,y5,y2,y4],[y1A,y0,y3,y1,y2,y4],[y4A,y6,y0,y3,y1,y5,y2,y4],[y6,y0,y3,y1,y5,y2,ya,y4],[y6,y3,y1,y5,y2,ya,y4],[y6,y3,y1,y2,ya,y4],[yf,y6,y3,y1,y5,y2,y4],[yf,y6,y3,y1,y2,y4],[y1D,y6,y0,y3,y1,y5,y2,y4],[y9,y6,y0,y1,y5,y2,y4],[y9,y6,y0,y1,y2,y4],[y6,y0,y3,yv,y1,y5,y2,y4],[y6,y0,y3,y1,y5,y2,yD,y4],[yt,y6,y0,y3,y1,y5,y2,y4],[yt,y6,y0,y3,y1,y2,y4],[yG,y6,y0,y3,y1,y5,y2,y4],[yaT,y0,y3,y1,y2,y4],[yaU,y0,y3,y1,y2,y4],[y6,y0,y3,y2G,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_3:LN true s19_T 7 s19_d_7_3:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1314 25 [0x1e471e801e201efc1f812bc21e6001e1351e0013301c901e7fd1021e93e213303052f811313e00150030515f7c1f5d133133101151303052bcbc305fb11ef20b,0x71e33e0153e21e10113e013e30140331ef3301e051e001e0511fd122343e0431e0340e03e4014e0334e43e3b73e6114413e2552e201155385e815e001152ef00,0xb71e02ea31315e30553e1113e051153e7155133f0a3e60c9c903e0f0a33f583e1fb733fd12250030140030aa014f401f5e31515fb7133433f0e3e253503f3630,0x3e00f82f5f04003e5f0e35f513f83fd128443e1f413e0f843e25e01335533fb8334e43e043e043e25350340e03e74e23e1f423e31ec01e05e3115501ef215e1,0x1ef9051e001e04ef301ee4ec171eb4e81ef214e91e3001e14e00010011340014e01ef9054ed001e90ec1ef110e85e02e10ef301e50ef213343e250013e21004e,0x3e204e1334e43e2133f853e8511534e050335e13e2fd12c3e143e20fd12d404e03e54f864e03e0fd12f3e14e11ef5001e051e001e051ef61fd13044fb94e21e,0x3a1e301e05e3115501ef215e11e471ee01efc1fd13266c81e2001e1fba51e401e031e001b801edf7d1e5335f5b1e1fbbf330fd130052fd13215535fbb30f3a01,0x40040a14f321fd1361fd13741f5b5101141fbc0fb9052c8c8f330303f435514405515c0e0fd139c0b15445e01514e005055c0e9fd13a1fbd13030f82fd12d4e2,0x550fd13c0505445445fd13d0045e21ef2301a1e251c0545110b01e15e3220035f8715505e0405e04e0505e52e5f88f60f61f89f5f4e05e145e32e105e035e815,0xe005ed2ed4e5f87f8a42f8b2455150405151f8c015004b605b1b155144551fbe2b154455b1b1005001510040040b6b650050fd10cc0e3fd147fd148c0e2b12c0,0xc0fd1491fbf1f83f864e255fd14b45445fd14c51e701e501efa1c05451e30505e02e1f8a15e22005e3005505e30fb22e3fd14dfd14e2e2f21f47fd151fd152fd,0x1284e05e145e2b55e415ef002e005eb02fd10e2ed4e5fc0f8a2f8b24551500405151fc10f8b0b10b6b1b1b6f7efd1552e06b52b5e000200fd1392f8c00600602,0x202fbefd147fd1482fd14dfd14efc16622fc2fd157fc3f62f84fd12f662e06622b3f6317b31202fd15bf8d1b312fd15db3b7fc4b3fc5b7662b5226b5e12f30,0x20fa5202e00206e002f522f782e26e0fd11d22f5df5e66fd136b52622fd160200fd13af880030b8fc65fd149f212fd162f593fc21fb7fb5f8e30f3b01f6010f,0x23500fd1640d81f471fd157fd1652f8e1fb83533030f7e2153030fbdf610030d5fbffd1513fc33f8f3e2113e15e011533b713313e511533f1833f313003e40d5,0xd503e0f183e2fd1370fd16705fd16852fd1693fbb301f8910cf0c91fd152fb31f621f8f005e02e10ef305ed0efd01ef600ea1ef210e15e02e2315e100550e053,0xe304e12eb3b72e514e0554455]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_4:List (List Nat):=[[yaV,y0,y3,y1,y2,y4],[y4m,y0,y3,y1,y2,y4],[y6,y0,y3,y2h,y1,y2,y4],[yaW,y0,y3,y1,y2,y4],[yaX,y0,y3,y1,y2,y4],[y6,y0,y3,y2g,y1,y2,y4],[y0,yaY,y3,y1,y2,y4],[y0,yaZ,y3,y1,y2,y4],[ym,y2V,y0,y3,y2,y4],[y2V,y0,y3,y1,y5,y2,y4],[yn,y2V,y0,y3,y1,y2,y4],[yb0,y0,y3,y1,y2,y4],[yb1,y0,y3,y1,y2,y4],[y0,y45,y3,y1,y5,y2,y4],[y0,yb2,y3,y1,y2,y4],[ye,y0,y3,yb3,y1,y2,y4],[yb4,ye,y0,y3,y1,y2,y4],[y0,yb5,y3,y1,y2,y4],[yb6,y0,y3,y1,y2,y4],[y0,y47,y3,y1,y5,y4],[yA,y0,y47,y3,y1,y4],[y0,yb7,y3,y1,y2,y4],[ye,y0,y3,y4C,y1,y2,y4],[ye,y0,y3,y4C,y2,y4],[yb8,ye,y0,y3,y2,y4],[yb9,ye,y0,y3,y1,y2,y4],[yba,y0,y3,y1,y2,y4],[y0,y48,y3,y1,y5,y2],[yn,y0,y48,y3,y1,y2],[ye,y1s,y0,y3,y1,y2,y4],[ye,y0,y3,y1x,y1,y2,y4],[ye,y1O,y0,y3,y1,y2,y4],[ye,y0,y3,y21,y2,y4],[ye,y0,y3,yr,y1,y2,y4],[ye,y0,y3,yr,y2,y4],[y0,y3,yg,y1,y4D,y2,y4],[y0,y3,y1,y4D,y2,y4],[y4E,y0,y3,yg,y1,y2,y4],[yC,ye,y0,yg,y1,y2,y4],[yC,ye,y0,y1,y2,y4],[ye,y0,y3,yv,y1,y2,y4],[ye,y0,y3,yg,y1,y2,y4,y2U],[yH,ye,y0,y3,yg,y1,y2,y4],[yH,ye,y0,y3,y1,y2,y4],[ye,y0,y3,yg,y1,y5,y2,y4],[yn,ye,y0,y3,yg,y1,y2,y4],[y0,ybb,y3,y1,y2,y4],[ye,y0,y3,y1,y2,yZ,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_4:LN true s19_T 7 s19_d_7_4:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1177 24 [0x551ef5001e051e101e14a1efc14e62e105e035e84ef502f7f2ed4ea3e110050013e040e03e404e1334e43e3b73e6551334e11ef6001e15a1e001e05501ef815e,0x62e2095e1385e815e00552efe034e15e52e2005e13e70b8b8052e93b72e5311f5b553fbc3e000105001e50010e71e003ea0ec3ee0e5105001e50e310e31e00f1,0x10efd0f11f110ed1ee31e941ef70f2b3633b1b13e4f90fd16c3e10e033b0b0330034aa300b1e73edf2b662e036201163fd16d0303e021123e266fc7661e03e06,0x3e163e74e03006e33e16e0233001ef500e61ef810e41ef600e51efa10e22ef203e2fd16f12e10e05502e042e002e73e3662e162ef410efa02e30e71e52e01e02,0x21e021e02e21212ed3fd1703e74461531e10102e001e72e33446e21e000112e202101e322310e0107050e02ef900ef102e90e810e050e010e040ef102e20ef10,0x6e30ef00402e20e210e620e36e5070ef206e50ec10e82e40e25052ef500ef10105001e50010e71e006e10ef606e30eb1e52e01e02e01311221d1d112e21212ef,0x3fc83e91e02e131312e632e0d1d12e76efc0fd1726e62e134412e401efd02e301221101ef502e11e00102e001e72e31e800112e202101e1312ef100ef002ef,0x10eb502e80e62ea0e270ef202e50ea10e820e8502ef500ef101e1001e12e31e000112e202101e5551e13446e62231e62e0001221e020112e202101ec3fd1703,0xe74461531e2001e12e31e000112e202101e5552e11e7312e61e75e0101e0221101ef512e61e02e00012e01311220c1112e202101ee3fc83e91e02e131312e632,0xe0c12e86efc0fc96e62e134412efa01e2366fd1743e902b80112efd13112e002e131312e602e042e31e22e10115500b8b801e922113dedef9111210205053e21,0x23e3212003e1d3d3212122113bcbcfca1221123282210221312352213e2b33b33e31e03102e0012d31d3221e02e21213e2131fd1772bc233f053e12321312003,0xe50b8b80f053e113153213e0133fd1783e5fcb36de002106bc33fcb022140fd174f910d2fca33011bf22022bf115115d2e1511215513e1f09d2300303300b8b8,0xf093d2e133fd17afd17b32b1002103022122fd17731316fd17a1302211fd17c31131332f1002e0bcbcfd17b1efb101e051e001e02201ef202e51e25501e12e0,0x1e0001e12e01e0001efa02e7]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_5:List (List Nat):=[[ye,y0,y3,y1,y2,yZ],[y4Z,ye,y0,y3,y1,y2],[ybc,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y2,y1L,y4],[ybd,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y2a,y2,y4],[yu,ye,y0,y3,y1,y5,y2,y4],[yn,yu,ye,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y6M,y2,y4],[y0,y3,y1,y6M,y2,y4],[y6N,y0,y3,y8,y1,y2,y4],[yI,ye,y0,y8,y1,y2,y4],[yI,ye,y0,y1,y2,y4],[y16,ye,y0,y3,y1,y2,y4],[ye,y0,y3,y8,y1,y5,y2,y4],[ye,y0,y3,y8,y1,y5,y2],[yn,ye,y0,y3,y8,y1,y2],[y0,ybe,y3,y1,y2,y4],[ye,y0,y3,y1,y24,y2,y4],[ybf,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y2M,y2,y4],[yQ,ye,y0,y3,y1,y5,y2],[ybg,y0,y3,y1,y2,y4],[ye,y0,y3,yT,y1,y2,y4],[ym,ye,y0,y3,y1,y5,y2,y4],[yA,ym,ye,y0,y3,y1,y2,y4],[y0,y3,y1,y5,y2,y1X,y4],[y0,y3,y1,y2,y1X,y4],[y2b,y0,y3,y1,y5,y2,y4],[ye,y3,y1,y5,y2,ya,y4],[yf,ye,y3,y1,y5,y2,y4],[yf,ye,y3,y1,y2,y4],[ye,y0,y3,yv,y1,y5,y2,y4],[ye,y0,y3,y1,y5,y2,yD,y4],[yt,ye,y0,y3,y1,y5,y2,y4],[yt,ye,y0,y3,y1,y2,y4],[yG,ye,y0,y3,y1,y5,y2,y4],[y0,ybh,y3,y1,y2,y4],[ye,y0,y3,y2G,y1,y2,y4],[ybi,y0,y3,y1,y2,y4],[ye,y0,y10,y1,y2,y4],[ye,y0,y3,y2h,y1,y2,y4],[ybj,y0,y3,y1,y2,y4],[ye,y0,y3,y2g,y1,y2,y4],[ybk,y0,y3,y1,y2,y4],[y0,ybl,y3,y1,y2,y4],[ybm,y0,y3,y1,y2,y4],[y0,ybn,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_5:LN true s19_T 7 s19_d_7_5:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1171 120 [0x2e41e75e0101e0221101ef512e211012201e92e81e75e0101ef90050e010e02e50ef501e50efe02e13002e3002e1bf12e002e0d52ef103131332ef701e751e00,0x1e0221101ef612e11e9321e10e03e00c9c901ef203e213302231313e00210302212133133112211fd17d130223e0223e01216ef001e03e213e360166103e0044,0x33112eff1328112e002e231312e602e01e02e31e2321133110113e004401eb3e41e03e44043e213e4613e3fd0723e0003161fd072fd0723e411661331332866,0x10661313353e51163e31e0313e16606e001e161316e13e2131fd17ef9236f9333113e1223e051153e7152133f0a3e60c9c90f0a3e4fcc332b10300610300aa01,0x66fd17e31512fcc133633f0e332323e5d00030fd182f64003e1600f0e3e15d0d0f94fcd663e1f923e42e01332233fd186336e63e063e04402323e56003e243e1,0x56e23f933e31ef9101e051e001e02201ef202e11e96e01e00e0136110e04401ef8024454e10e010e02e50ef501e50ef0133443e110023e220e03e16ef503e521,0x153440223e253e2fce3e1443e106fcf603e16e4f956e211441ef60a1e251e001e0221101ef812e11e5fd18a21e1001e23300b8b801ecfd18bfd18c1e6332fcb1,0xe1fd18dfd18e022b112232fd18d3f2b0061066a0161f9661fcb5116611fd190022f205fd18e30302ef80fd191fd192fd193fd1943020fd1826e0b1e02e26e152,0x26202e042ef8232e206e202e802e0122b1e0c030032e006e05b10e02e04b100b1e7c0e5fd1951fd1961f64fcf662e0662b1c0001002120e0660e0220e02200c0,0xe3b1b12b1c0c0fd1971f651f94f956e222b1b12662b1b12e2b1b12e402002e6002e9f97fd19afd19bfd19cfcd6e05e02452efa002e502ef206e502b100fd191f,0xd195030b80b12fd197f972fd19d1fccfd17afd19e30fd19210f230b1002d801fd19afd19e1fd18632330201230fd193fd196030d50f65fd19b3f983e2223e111,0x21123e811233f183e60d5d50f183e3f96022b1b123fd18d30fd19410cf0c901fd19c1f980e0102efc00eff12e2002e1312e13e02002e202402ec3fd1a03e7441,0x22442ef1032e002e802e042ef216eea4e16fc76e202e006ef61fd17c22fd17d6ec3320010023e36003e2044043e11216e73e222133442ee32e002e802e012ef4,0x136e12e7332e1002e03e502b802ef20311fcb223fd1903e0001ef000e61ef600ef30102efb080efa02e80e81ef100e51efa00ee102efb080efe020ed]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_6:List (List Nat):=[[yd,y1Q,y0,y1,y2,y4],[yl,y1Q,y0,y1,y2,y4],[y1Q,y0,y3,y1,y5,y2,y4],[yh,y2n,y0,y3,y2,y4],[yh,yw,y0,y3,y5,y2,y4],[y0,y1c,y3,y1,y2,y4],[y0,yY,y3,y1,y2,y4],[yh,y0,y3,y1,y5,y2,y4],[yn,yh,y0,y3,y1,y2,y4],[yW,y0,y3,y1,y2,y4],[y51,y0,y3,y1,y2,y4],[y51,y0,y1,y2,y4],[y2t,y0,y3,y1,y2,y4],[ybo,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,y6O,y4],[yw,y0,y3,y1,y2,y6O],[ybp,yw,y0,y3,y1,y2],[ybq,y0,y3,y1,y2,y4],[ybr,y0,y3,y1,y2,y4],[ybs,y0,y3,y1,y2,y4],[y2t,yc,y0,y3,y1,y4],[yi,y2t,y0,y3,y1,y4],[yl,y2t,y0,y3,y1,y2,y4],[yV,y0,y3,y1,y2,y4],[y3g,y0,y3,y1,y2,y4],[y3g,y0,y1,y2,y4],[ybt,y0,y3,y1,y2,y4],[y2n,y0,y3,y1,y2,y4],[y33,y0,y3,yq,y2,y4],[y33,y0,y3,y1,y5,y2],[yn,y33,y0,y3,y1,y2],[yw,y0,y3,y1,ybu,y2,y4],[ybv,y0,y3,y1,y2,y4],[ybw,y0,y3,y1,y2,y4],[y2n,y0,y3,yq,y2,y4],[y2n,yk,y0,y3,y1,y2],[yb,y2n,y0,y3,y1,y2],[yd,y2n,y0,y3,y1,y2,y4],[y2e,yw,y0,y3,y2,y4],[y2e,y0,y3,y2,y4],[yw,y0,y3,yq,y5,y2,y4],[ybx,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,yL,y4],[yw,y0,y3,y1,y2,yL],[y2H,yw,y0,y3,y1,y2],[y0,y3,y1,yby,y2,y4],[ybz,y0,y3,y1,y2,y4],[yw,y0,y3,y1,yE,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_6:LN true s19_T 7 s19_d_7_6:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 888 58 [0x12e082ee3e342ef513e2f993e1124282210221122331133442e04e51e22e0102212201e12e21213e21314f9a4e22e23e2002e1fd1a312e402e042ea3e4fd1a4f,0xd1a53e2f993e04f9a3e3442e14201ef412e81e90e613e502e502ed442e142e00102001e50010e71e003ea0ec3ee0e5102001e50e310e31e00fd1a60efd0b9b90,0xef003e70f221010e133b0b00e130aa0e020e11200302013eb0ea3b9efe20e02e80e02300112e44e42e630012e24e11e1012e70e52e93ed02e040012ef203ed01,0x2240eb2e13e50240200302e14e00ec1ef500e61ef610e410e020e010e0440ef002e20e820efd01e30e41e10220e21e10220e21ef900ea1e901e02e3112201ef7,0x10e11221e12e61e12ee112ea1ef7101e02e3112201ef3001ed0e41ef500e11ef810e41e002e90ed1e50e12ef400eb70e41ef000e01e80e31ef702eb102ef001e,0x12ef300e42e30e01e10e71ec0e3101e20e22e90e02238002e612e00112e83012e601e1012e70e22ee3ed011240012ef203ed012240e82e63e50240200302e14e,0xe6fd1a800fd1a90e110e02e70ef002efd00ef001ef600e51ef810e32e60f9b0e41e220ef512e6fd1a8220e2b00e5b00e12ef010efd02e6fd1a9220e42eff00,0xe11e10220e01e00e51020e11ef700e31ef2001e020e11e04ef101e601e90e41e0020e01e006e10ed1e50010e420ef011ee01ef710e570e41ef000e01e80e31ef,0x90211001e721802ea0e21e12efd0042e1001e10e3110e21e90e31e001e2001ef012e711221ef302e21e522fd1ab144fd1ac41e02e21212e16e1fd1ad662e10fd,0x1ad012e3020012e30e012e30ef101ef600ea1ef610e31e30e41e10220e21e10220e21ef900ea1e901e02e3112201ef710e11221e12e61e12ee112ea1ef6401e0,0x2e101e040e61ef600ea1ef610e31e4001e10220e21e10440e61efb00e5]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_7:List (List Nat):=[[yw,y0,y3,y1,yE,y4],[y2I,yw,y0,y3,y1,y4],[y0,y3,y1,ybA,y2,y4],[y0,y3,ybB,y1,y2,y4],[yw,y0,y12,y3,y1,y2,y4],[yw,y0,yp,y3,y1,y5,y4],[ybC,y0,y3,y1,y2,y4],[yw,y26,y3,y1,y2,y4],[yw,yB,y3,y1,y2,y4],[yw,y0,y3,y1,y2,y23,y4],[yd,yw,y0,y3,y1,y5,y4],[y0,y3,ybD,y1,y2,y4],[yw,y0,yo,y3,y1,y5,y2],[ybE,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2N,y2,y4],[yl,yw,y0,y3,y1,y5,y2],[yw,y0,y3,y1,y5,y2,y2X,y4],[y0,y3,y1,y5,y2,y2X,y4],[y0,y3,y1,y2,y2X,y4],[ybF,y0,y3,y1,y5,y2,y4],[yw,y0,y3,y1,y5,y2,ya,y4],[y9,yw,y0,y3,y1,y5,y2,y4],[y9,yw,y0,y3,y1,y2,y4],[ybG,y0,y3,y1,y2,y4],[ybH,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y5,y2,y4],[ybI,y0,y3,y1,y2,y4],[yR,y0,y3,y1,yq,y2,y4],[ybJ,y0,y3,y1,y2,y4],[yc,y0,yj,y3,y1,y2,y4],[yc,y0,yj,y1,y2,y4],[y0,y2c,y3,y1,yq,y2,y4],[y0,y3,y1,y2f,y2,y4],[yb,yi,y3,y1,yq,y2,y4],[yi,y0,yj,y3,y1,y2,y4],[yi,y0,yj,y1,y2,y4],[yi,y0,y3,y8,yq,y2,y4],[yi,y0,y3,y1,y1Z,y2,y4],[yi,y0,y3,y1,yq,y5,y4],[yX,y0,y3,y1,yq,y2,y4],[ybK,y0,y3,y1,y2,y4],[yk,y0,yj,y3,y1,y2,y4],[yk,y0,yj,y1,y2,y4],[y0,yK,y3,y1,yq,y2,y4],[y0,y3,yr,yq,y2,y4],[y0,y3,y1,y3S,y2,y4],[yb,y0,yj,y3,y1,y2,y4],[yb,y0,yj,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_7:LN true s19_T 7 s19_d_7_7:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1342 8 [0xe01e901e0440e01e04e60e01efe00e112ef21112211221efb401e020e11e02e00e11efa12e41e501e02e101e040ef101012e1002e20e712e0002020eb2e20e6,0x2e00022002e50e310e120e11ef7001e02e3112201ef212ec1e22e1112e501efd02e592eb3e64e80112ef803e24e2002e20e51012e10e32e00e12ea0eb2e54002,0x6242e4b5b522f99233fd1ae302e06e0202002e43e11efc1401e601e020e11e02e00ef002e002e20e722002e0020e110e310e12001ef7001e021e001e04ef301e,0xf204e42e10e11012e10ea2ea0e92e04e12e0003e142e5b5b522f9a233fd1af3002e1002e4440020e02e10e01200440e1201fd1b010fd1aefd1b12fd1a320fd1a,0xf0ea2e10e92e60e11efa201e220e210b01e12e702010e52e00e12ec0ed120e0220e0202e1b6fd1a3b6102e0b5fd1a40fd1b020020e12e0b611b3112e4003ea02,0xe0b5b522fd1a523e36e300220e51ef600ea1ef410e11ef7001e020e0101e14a001ef810e32e20e11012e10e72e00e12ee0eb1ef7001e02e3112201ef410e11e1,0xe3203e10e02e40e11e9fd1b21e12e00ee20e010e03ef800e21e220e310ef2110e11e20130e11e201fd1b21e30e11e70ef0170e01e00fd1b30ef101e70ef411e,0x201e8221e22e11fd1b41e32e4024011fd1b51e12e2312e16e53e011200210e1221101122101201e1fd1b6fd1b411fd1b7fd1b8110122014033002e10e2fd1b9,0xe0cee21e1004e10e0fd1ba0e0cd0e211002032002e1011002011022020fd1bb0e9fd1bc0e12e11e221fd1b422dddd1e222fd1b52001e006e213e11e23101e12,0x1e1012201401e10122016e4002dddd1e0ddfd1bddde00e03b71e0006cb2dddd011773e0001001e100177fd1bb71e101200160e3fd1be0e0ce0fd1bf0e0dd00,0x3e60fd1b911030c5c50e03e12023e10e130fd1be0e7fd1c00e1411660e340c52020e011044c5c50e110320e01101070e016e40e6fd1c10e14660fd1ba40e0203,0x320e0331010e120fd1bc60fd1bf00206e200fd1c00e5fd1c10e044001e10e42e10fd1c20e32e40e11e9fd1c31e120ee20e010e0fd1c20e010e4a0ef301e220e7,0x10efe010e11e201fd1c20e11e201fd1c31e10e31e70ef0170e01e00fd1c40ef101e50e210ef011e0201e8221e121fd1c51e32e401e2fd1c61e12e14e0662e16e,0x12e13e010e02213e1013e00e012003e11f9cc1f9dc1e22c1fd057012201402e00220e0440e0fd1c902e00c1c1c5e5fd1cac5e11e2200210e12211012e011201e,0x2fd1cbfd1c511defd1cc1101220140c1c1c5e30020e2c5e2002e10e14e10e0fd1cd00c5c5002e11e221fd1c522cbcb1e222fd1c62201121f9c02e11e1771e4fd,0x3f112e10e01e1012201401e10122016e12e0002cbcb1e0cbfd1cecbe10900c1cbb7f9d002dd2dd001e277fd03f1e20177fd1bb7701e101e101200160e3cbe3f,0xd1cfcbe1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_8:List (List Nat):=[[yb,y0,y3,y1,y1l,y2,y4],[yb,y0,y3,y1,yq,y5,y2],[y0,y52,yj,y3,y1,y2,y4],[y0,y52,y3,y1,y2,y4],[y3a,y0,yj,y3,y1,y2,y4],[y6P,y0,y3,y1,y2,y4],[y0,y53,yj,y3,y1,y2,y4],[y0,y53,y3,y1,y2,y4],[y4H,y0,yj,y3,y1,y2,y4],[y6Q,y0,y3,y1,y2,y4],[y0,yj,yp,y1,y2,y4],[yd,y0,yj,y1,y2,y4],[y0,yj,yo,y1,y2,y4],[yl,y0,yj,y1,y2,y4],[y0,yj,y3,y8,y2,y4],[y0,yj,y3,y1,y5,y2,y4],[y0,yj,y3,y1,y2,y4,y1v],[yn,y0,yj,y3,y1,y2,y4],[yA,y0,yj,y3,y1,y2,y4],[y0,y52,yj,y1,y2,y4],[y0,yj,y1,y2,y64,y4],[y3a,y0,yj,y1,y2,y4],[y6P,y0,yj,y1,y2,y4],[y0,y53,yj,y1,y2,y4],[y0,yj,y1,y2,y4,ybL],[y4H,y0,yj,y1,y2,y4],[y6Q,y0,yj,y1,y2,y4],[y0,yj,y8,y2,y4],[y0,yj,y1,y5,y2,y4],[y0,yj,y1,y2,y4,y1v],[yn,y0,yj,y1,y2,y4],[yA,y0,yj,y1,y2,y4],[y1b,y0,y3,y1,yq,y2,y4],[y1b,y3,y1,yq,y2,y4],[y2F,y0,y3,yq,y2,y4],[ybM,y0,y3,y1,y2,y4],[yB,y0,y3,y1,yq,y2,y4],[y0,y3,y1,y3b,y2,y4],[yd,y0,y3,y8,yq,y2,y4],[yd,y0,y3,y1,y1Z,y2,y4],[yd,y0,y3,y1,yq,y5,y4],[yM,y0,y3,y1,yq,y2,y4],[yM,y3,y1,yq,y2,y4],[ybN,y0,y3,y1,y2,y4],[y1p,y0,y3,y1,yq,y2,y4],[y0,y3,y1n,yq,y2,y4],[y0,y3,y1,y65,y2,y4],[yl,y0,y3,y1,y1l,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_8:LN true s19_T 7 s19_d_7_8:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1540 3 [0x2e30e020fd1c90e020cd2e10e022cdcd0e0112e10770010e1110012e40e6fd1d00e12e20fd1ca20fd1cd20e02e40201010e122fd1bc20fd1cf002e40e3fd1d,0xe0220e01e10331e501201fd1d11e20020e91e00ef90107020e01e50e7f660e290efa11e10e31e306601eb01e301b301e1012201b3031bcbc0e01ec70ef101e,0xf800ef101e10fd1d201e501401c60ef201e00ef50107020e01e50e7c60efd11e10e31e261fd1d302201ed01b3001e701b30016e1c8c80e01ec70ef101efc00eb,0x1e10e0100fd1d40fd1d50ee1070dddd0e510ef10fd1d60ef902dddd1e02fd1d72d7e40e02b70e13b71e000ddcb2dddd01e5012e01201e10011201001b30e3fd1,0xd80e0d70f670e0dd1e10e0100fd1da0fd1db0ee1070c60ea10ef616cbcb1e06fd1dc6c6e40e06b70c6e3cbb7f6800cbdd6dd001e8016001661e101b30e011601,0xe3cbe3fd1decbe11181131f1a1f12e1d10160013001660e11f126e00130014660e01f12f12fd1dff12e001f12f12fd1d8f12e001f12f12cb0e4110fd1e000fd,0x1e102b123f1bb1f1db1010120fd1e2006020e6101b30fd1e30e4bc0b00e2c80a0e5101f1d0fd1e40e4f1d0f670e2f1d0fd1de0e4fd1e00e72e90ee1012e00ef0,0x10122dd0e4fd1e50e110e61120e1110e1b3fd1e60e1110e16fd1e76601100fd1e80e126e60eb6e10e966cbcb00fd1e10e4112e2110e1b3fd1e90e1110e12fd1,0xea20e42e70e72e10e922dddd0ea1070fd1d40fd1d5001e50e7dd0e290e2fd1d60ed10ef701efc001ef00f02001e290fd1eb0e011dde50fd1ec1e1cbfd1ed002d,0xddd1e02fd1d70e02b70e13b71e000ddcb2dddd01e5012e01201e1001e1001b30e3fd1ee0e0d70fd1ef0e0dd0e01ef000e61ef800ef401070fd1da0fd1db001e5,0xe7c60efa010ef301ef0101e9cbe311f02001e290e31fd1f01e2dd1fd1f11c616cbcb1e06fd1dc0e06b70c6e3cbb7f6800cbdd6cbcb01e8016001661e101b30e,0x1e10e3cbe3fd1f2cbe10e01ef100e51efc00ecf1ad1f12b7b7d1fd1f3d10d1fd1bed10cbcb00fd1f4fd1f500fd1ebfd1ee00cbcb0e3990fd1f600fd1f70f1bb,0x1f1db10e41070fd1f80fd1f90e3fd1bf0e2fd1cf0e510fd1fa0e3fd1ef0e2fd1f20edfd1f60ef002fd0772330eb10cbcb0ed10cbcb0ebfd1fb0e490ed10e0fd1,0xfc0e010e0fd1fd0e290e2fd1fe0e36f106f100e9cbcb0e9cbcb0e4fd1f70ec10e0fd1ff0e010e0fd2000eb2f202330e4dddd0e9dddd0ef501e12e00e220fa80e,0x51e32e10110e511fd1d41e12e00e92e30e430eb30fd1d50efa12e90e81e220e720fd1d60efa02ec70ef801e50ef212e400121301e004e11e43e01221fd1d71e1,0x2e0442e14e31e23001322112211012e01201e10e2f66e40122001f66f6633002e10e72e10e1fd2014fd20240e0fd2030e0cd31140e711030c5c50e123e20fd1d,0x80e0110e6fd2040041140e6fd0780fd2052020e0110fd0780c5c50e11201101fd043fd0430110ecfd20600440020b000cd0fd20366002020e0330e02f1d0f670,0x20b5110f1d0e1fd2040e5fd2060e0bb0e21e520fab0e51e500110e511fd1da1e12e00e92e20e3fd2070ebfd03f0fd1db0efb120e010e140e1170ef801e50ef4,0x12e601e121b902e11e921221fd1dc1e12e0442e14e1221e13214411330130014400331f12c6f68c6e2013301404e003e10440e54e000fd20800c5c51e5441144,0x11014001441e10e2c6e301fd043e001400c5e30e9de2b620e14e10e0fd20900c5c521120e6fd0790fd20a4040e1fd0790cdcd0e01101201101f66f660110ecf9,0xe00]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_9:List (List Nat):=[[yl,y0,y3,y1,yq,y5,y2],[yV,y0,y3,y8,yq,y2,y4],[yV,y0,y3,yq,y2,y4],[yI,y0,y3,y8,yq,y2,y4],[ybO,y0,y3,y8,y2,y4],[y0,y3,y8,yq,y5,y2],[yn,y0,y3,y8,yq,y2],[y2Y,y0,y3,y1,y1l,y2,y4],[y2Y,y0,y3,y1,y2,y4],[y0,y3,y1,y5T,y2,y4],[y5U,y0,y3,y1,y2,y4],[y0,y3,y1,y1l,y5,y4],[yA,y0,y3,y1,y1l,y4],[y3T,y0,y3,y1,y1Z,y2,y4],[y3T,y0,y3,y1,y2,y4],[y5V,y0,y3,y1,y2,y4],[y0,y3,y1,y1Z,y5,y2],[yn,y0,y3,y1,y1Z,y2],[yf,y0,y3,y1,yq,y2,y4],[yf,y3,y1,yq,y2,y4],[y9,y0,y3,y1,yq,y2,y4],[y5W,y0,y3,y1,y2,y4],[y0,y3,y2G,yq,y2,y4],[y0,y3,y1,ybP,y2,y4],[y1w,y0,y3,y1,yq,y2,y4],[y0,y10,y3,y1,yq,y2,y4],[y0,y3,y2h,yq,y2,y4],[y0,y3,y1,ybQ,y2,y4],[y1E,y0,y3,y1,yq,y2,y4],[y0,y2i,y3,y1,yq,y2,y4],[y0,y3,y1,ybR,y2,y4],[y0,ybS,y3,y1,y2,y4],[ybT,y0,y3,y1,y2,y4],[y0,ybU,y3,y1,y2,y4],[ybV,y0,y3,y1,y2,y4],[y0,y4Y,y3,y1,y5,y2,y4],[yc,y0,y3,y1,y1S,y4],[yi,y0,y3,y1,y1S,y4],[y0,y3,y1,y1S,y2,y4,yN],[y4I,y0,y3,y1,y2,y4],[y0,yp,y3,y1,y1S,y4],[yd,y0,y3,y1,y1S,y4],[yl,y0,y3,y1,y1S,y2,y4],[y0,y3,y1,y4J,y2,y4],[ybW,y0,y3,y1,y2,y4],[y0,y3,y1,y1S,y4,y1v],[yn,y0,y3,y1,y1S,y4],[yh,y0,y3,y1z,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_9:LN true s19_T 7 s19_d_7_9:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1041 73 [0x220e1c50fd20840a00c50fd20922004020e0330e04f1d0fd1de0020b5110f1d0e5f9e0e0ba0e24116603e00e5330e011003e20e016e00fd1f30ee2e38802e501,0x12e38012e601c1e2012e70e22e24113e3040ea3fd072063e40fd1df0ef203304e10eb4ef000ef70f5133d00e1200330e7fd1c00e3fd1e00fd1f60eafd2040eff,0x14336e000200330e6fd1e10fd1f70ef2021120e31e20e4120110e0110ef00221e1220e02e100330011220e1bc4b34001e5012e01201e100122001f66f660e6fd,0x20c0e0fd20df3db1fd07ab10e4107020ef0010fd20e0ef5110e020e010e0fd20f0ef10fd0e4fd07bfd07bf200ef41facb1fd07cb10e540e010e6fd1d00e6fd20,0xc0e6f9e0ef3070ee10ef102e20e420eafd20d0ef1041140e31e00e6160110e0110ef00661e1660e06e100c6c600c82b320e11166001e5016001661e101fd043e,0x1660e7fd21000fd2110e110e020e010e0fd2120ef10f75fd07dfd07df100ef61f76b1fd07eb10e520e01070e5fd1c10e6fd2100e6fd2060ef3070ee10ef104,0x6e10e420eafd2110ef502e20e020fd2130e52e6020e620fd1f8002e20e72e20e3fd2140ebfd1e20fd1f90ef8121120e3b30fd1e30e3b60fd2150e5f52f1d20e0,0x3300f1d0fd1e40020b50ee20e010e0fd1e30e010ef80f53b1fd07fb10ef412e300200330eafd1e50fd1fb0efa12e20e31020ee10fd2160ef222e40e220b90e52,0xe2020e220fd1fc002e20e921216e20330e360fd1e60e36e00e760fd1e7002060ef004336e00e2330eafd1e80fd1fe0ef8146e10e120e210eafd1e60e210efe12,0xe20e02030e52e2020e220fd1ff002e20e92e4020e52e10fd1e90e32e40e120fd1ea002e20ed2e20e120e210eafd1e90e210ef12100228001e50e7220efb11ef5,0xe61ef410e4100208001e50e740efe11ef600e51ef410e12e5012e70e410120fd2170e820a0e112e30ed2e70e670e71e50010ef412e50e02e34ef401e1012e7,0xe24e21e304e0010e01ef800e51e201220e412ee0e02300112e442e00112eed7e20012e4fd2182e20ea2ef800e390ed10ef502e80e02e342ef310e2fd2190e02,0xe20e62e30e42ec660fd2180020110e8fd21a0e0440e1442e10e31002080e340e220e510b50fd21b0fd21c0e3fd2190e2fd21a0efe010e02e90ec90e02ef210e9,0x2efa10ef9020e26e00e590e42e20e820ea440ef301e24e1d1efd00144012206eafd21d6e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_10:List (List Nat):=[[y0,y3,y1,y1z,y2,yS,y4],[yk,y0,y3,y1,y1z,y2],[yb,y0,y3,y1,y1z,y2],[y3G,y0,y3,y1,y2,y4],[yd,y0,y3,y1,y1z,y2,y4],[y0,yo,y3,y1,y1z,y2],[yl,y0,y3,y1,y1z,y2],[ybX,y0,y3,y1,y2,y4],[y0,y3,y1,y1z,y5,y2],[yn,y0,y3,y1,y1z,y2],[yJ,yh,y0,y3,y5,y2,y4],[yJ,y1s,y0,y3,y2,y4],[yJ,y0,y3,y1,y2,yL],[y2H,yJ,y0,y3,y1,y2],[yJ,y0,y3,y1x,y2,y4],[yJ,y1O,y0,y3,y2,y4],[yJ,y0,y3,y1,yE,y4],[y2I,yJ,y0,y3,y1,y4],[yJ,y0,y3,yr,y2,y4],[y0,y3,ybY,y1,y2,y4],[yJ,y3,y1P,y1,y2,y4],[yJ,y1b,y3,y1,y2,y4],[ybZ,y0,y3,y1,y2,y4],[yd,yJ,y0,y3,y1,y5,y4],[y0,y3,yc0,y1,y2,y4],[yJ,y3,y1r,y1,y2,y4],[yJ,yM,y3,y1,y2,y4],[y68,y0,y3,y1,y2,y4],[yl,yJ,y0,y3,y1,y5,y2],[y0,y3,y1,y2,y4K,y4],[yJ,y3,y1,y2,ya,y4],[yf,yJ,y3,y1,y2,y4],[y9,yJ,y0,y3,y1,y2,y4],[y0,y3,y1,yc1,y2,y4],[yc2,y0,y3,y1,y2,y4],[yc3,y0,y3,y1,y2,y4],[y18,y0,y3,y1,y2,y4,y20],[y18,y0,yY,y3,y1,y2,y4],[yh,y54,y0,y3,y1,y2,y4],[yc4,y0,y3,y1,y2,y4],[yc5,y0,y3,y1,y2,y4],[y54,y18,y0,y3,y1,y2,y4],[y54,y0,y3,y1,y2,y4],[yc6,y18,y0,y3,y1,y2,y4],[yc7,y0,y3,y1,y2,y4],[y18,yc,y0,y3,y1,y2,y4],[y18,yk,y0,y3,y1,y2,y4],[yb,y18,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_10:LN true s19_T 7 s19_d_7_10:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1000 24 [0x6e42e601001ef100e51e2014e20e3104e72e10e670e71e30e02e10ef412e609002e11002ef410e62e41e1220e04e00e043002e10e1114ef401c6e20166fd21e6,0xe40e6fd21f004e0112e10e32042e10011020440e12e90fd21e00110020e5fd2190e02e20fd2200e420fd22101e30e06ed0e390ed10ef502211220e0440e04e60,0x1e34e91e101144101220e6fd21a0e04e910e06e10ed2e20e820ea440eb2e20e1fd21d0e120e320e340e6fd21f0e2fd2220e2fd2200ef3090e5b00e920e26e00e,0x72e20e14e80e5440ef50b1fd1ad02e50fd21d0e0b1ec012e30ea2ef000e210ea1e10ef401ec0ea1ef300ef90114ef901e82ee1ef002e78002e64ef102ed04e60,0xf9b002eb0e210ea1e10ef601ec0ea1ec0e31ef400e2112ef011e14e41efa02e9802e74ef502ed04e12ef220ef611e90e21ef410e4280e62e00ea2e80ef112ef1,0xe02300112e442e001e22e13012ef400e62e50e02e60e1fd2230e0fd2190e0bbbb00fd2200020e12e20e11e10e01020ee104e00ef521e90e41ef410e4280e62,0xe00ecfd2212e80ef11221e1224e01e0004e00e043002e10e1114ef401e1012201440e6fd224004e2fd22444a0220e122002e60e1fd2250e0fd21a0e320e12e20,0x2e20e440e11020e320e6fd2230e110fd2170e3fd2250efa11e60e01e30e61efa00e511002280e12e80eb2e00ef81b60fd226b30fd2170e02e10ec2e002e0022,0xe5bbbb00fd2222e20e42efd10ef6110e020e010e06e10ef302e20e14e80e9440ec10e02e90ef302ef210e91e7013301e041e1001e1441ed6fd2276e11133113,0xe2113e51e2001e1441e6013301e041ef00de1fd2283e01e13eb13e006001e40e51e001e20e31e10e41e002003e880e81e50ef311ef500e61ef410e16e11e0b3b,0x3fd228b31e03e31e7013e261e431330e01e00200f110ef101e50ef016101e166fd227661e03e61e73e16e11e4313e21ef600e51ef410e11001e12fd1b82e1110,0x1e5012201402e21122fd22921e226e2331e02211316e21e12fd1cc2e41e3012201402e21122fd22a21e02e21e22211662e31e20102e21122fd22b221e02132e,0x21e801220140112e01e06622]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_11:List (List Nat):=[[y18,y0,y3,y8,y2,y4],[ym,y18,y0,y3,y2,y4],[y18,y0,y3,y1,y5,y2,y4],[yn,y18,y0,y3,y1,y2,y4],[y6b,y0,y3,y1,y2,y4],[y0,y6c,y3,y1,y2,y4],[yl,y6R,y0,y3,y1,y2,y4],[y0,y3,y1,y2,y1G,y4,y20],[y0,yY,y3,y1,y2,y1G,y4],[ym,yh,y0,y3,y2,y1G,y4],[yh,y0,y3,y1,y5,y1G,y4],[yh,y0,y3,y1,y2,y6e,y4],[y0,y1c,y3,y1,y2,y4,y20],[yh,y0,y3d,y3,y1,y2,y4],[ym,yh,y0,y1c,y3,y2,y4],[yh,y0,y1c,y3,y1,y5,y4],[yb,y0,y1c,y3,y1,y2,y4],[y4y,y0,y3,y1,y2,y4],[y0,y3d,y3,y1,y2,y4],[yc8,y0,y3,y1,y2,y4],[y0,y1c,yp,y3,y1,y4],[yd,y0,y1c,y3,y1,y4],[yl,y0,y1c,y3,y1,y2,y4],[y0,y1c,y3,y1,y5,y4],[yA,y0,y1c,y3,y1,y4],[yc9,y0,y3,y1,y2,y4],[y0,yca,y3,y1,y2,y4],[yh,y0,yo,y3,y1,y2,y20],[yh,y0,y69,y3,y1,y2,y4],[yh,y0,y3,y1,y5,y2,y20],[yh,y0,y3,y1,y6d,y2,y4],[y29,yh,y0,y3,y1,y2,y4],[ym,yh,y0,yY,y3,y2,y4],[y3e,yh,y0,y3,y1,y2,y4],[yh,y0,yY,yo,y3,y1,y2],[yl,yh,y0,yY,y3,y1,y2],[yh,y0,yY,y3,y1,y5,y2],[yn,yh,y0,yY,y3,y1,y2],[yi,y0,yY,y3,y1,y2,y4],[y29,y0,yY,y3,y1,y2,y4],[y29,y0,y3,y1,y2,y4],[y3e,y0,y3,y1,y2,y4],[yd,y0,yY,y3,y1,y2,y4],[y0,yY,yo,y3,y1,y2],[yl,y0,yY,y3,y1,y2],[y0,yY,y3,y1,y5,y2],[yn,y0,yY,y3,y1,y2],[yc,y0,y3,y1,y2f,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_11:LN true s19_T 7 s19_d_7_11:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1457 15 [0x11330113ed41e03e0d13e56e13ef0013e31ef4031ee41ef50fd22c36320023e40013e0fd22dfd22e3e20233b00300334a03b1212166223e4fd22ffd2303eafd2,0x2c662e03620303e363fd23121123e261e03e063e020023e8003344036e03e56e02331ef1001e020e11e04001ef7001e5fd2321e60e4102001e50e310e31e00fd,0x2330efd0fd2340ef20fd0800fd2354040e01e10e71e46601fd2321e00e14400fd23401e00e1110031e000213ef30f0b23e2f0b113f0bfd236f0bf0b0f0bfd237,0xf0bf0b23e00fd238334403f0bf22f0be30e0110120110e1110113e700fd2390e1220e13b90e03ef000fd23a0e330b901e83301e20e0f0bf0b1ebfd23b30340e0,0x3e6fd23c3e00e23f0bfd236f0b30fd23a20201103223e9fd23bdede2e0342003eb0f221010e130fd2380e120e11200203ec0e71301e10e2113e40e030e0330e0,0x3e00e03ec003e20e0fd23d0e53e2030f223e80e1120330e0113e20e23e4001e70e0101e00110e01e80e210e133b03e601010030fd23d0e23e000110b103e10e4,0x3e60e52032e1002e30e0203022330e011012e400112e20e420e1fd23e00221e1220e03ef1043e001f37113e70120110e01001220e013e9fd23f3e10e010200fa,0xd33b10ec10e0fd2400ef40fd2410e2fd2420ef0010e020e010e03ef1003e90e93efb001e50e570e41e00eb3e70ee221e021e00e023e7001201e5012001e13e3f,0xd2413ed21120e03e30e73e10e0110120110113e50fd2420e040030110e2fd2430e340f3e33b10e310e4fd23e0e3fd23f0e570ef20fd2440e2fd2430ef0010e83,0xe60e2202e20e93e60eb1ef2001e020e11e04001efa03e001e90e4102001e50010e71e003ea0ec3ee0e41e06e803e1001e344113e41001e36e20601e06611fd22,0x71e03e1446e51e0441e1022001e1334313e003e6fd2453e00033fd2363e0fd23d30033401144023e9b9e03e142003e70f221010e133fd2373e00e2330e012003,0xee0e61e0f11e06e41e0001e23e901e0f11f1111fd2281e03e16601e5003133014e3003001041e001e90e410e33b90e11101120113300110020e53e6fd2393e00,0xe2330e03e20e21060e11e001e40e01eb0e31e0001e0b9e01e300113e301441e43e21e1313e0030a3e601010033fd23a3e000233001103e30e110e43e20e51e10,0xe0330e030e13043e702330e03e10e630b92020e03e90b9b90e11200110110113ed0fd2460041141e00ebf11e10160dee20010ef00f11f110e1661e1660e0330e,0x133003e10e11166001f3911f11f111e101300166110e010133001660e7fd24700fd2480e110e020e010e0fd2490ef10f7733f100ef60fd24a0ee31140e030fd2,0x4b2020e611030b9b90e1120110113e200fd2410e020e111003e10fd24c0e510e01e50e570e41e00ebb90ef60441e041e00e033003300330e01401e5013001e1f,0x110e2fd2420e0fd24a1e1013e30e120f5433b10e310e4fd2460e3fd2470e770ef20fd24d0e2fd24c0ed10e8fd24e0ea20433660e9fd2480ef702e30e11e20e12,0xe00e610e02e50e9]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_12:List (List Nat):=[[yR,yh,y0,y3,y1,y2,y4],[yh,y1f,y0,y3,y1,y2,y4],[yh,y1F,y0,y3,y1,y2,y4],[yh,yc,y0,y3,y8,y2,y4],[ym,yh,yc,y0,y3,y2,y4],[yh,yc,y0,y3,y1,y5,y4],[yA,yh,yc,y0,y3,y1,y4],[yh,y0,y3,y1,y2,y22,y4],[yi,ym,yh,y0,y3,y2,y4],[yi,yh,y0,y3,y1,y5,y4],[yk,y0,y3,y1,y3S,y2,y4],[yX,yh,y0,y3,y1,y2,y4],[yh,y1j,y0,y3,y1,y2,y4],[yh,yk,y0,y3,y8,y2,y4],[ym,yh,yk,y0,y3,y2,y4],[yh,yk,y0,y3,y1,y5,y2],[yn,yh,yk,y0,y3,y1,y2],[yh,y0,yK,y3,y1,y2,y4],[yh,y0,y3,y1,y2O,y2,y4],[yb,yh,y0,y3,y1,y5,y2],[y0,y3,y6f,y1,y2,y4],[yh,y0,y12,y3,y1,y2,y4],[ym,yh,y0,yp,y3,y2,y4],[yh,y0,yp,y3,y1,y5,y4],[y6g,y0,y3,y1,y2,y4],[yh,yB,y0,y3,y1,y2,y4],[yh,yB,y3,y1,y2,y4],[yh,y0,y3,y1,y2,y23,y4],[yd,ym,yh,y0,y3,y2,y4],[yd,yh,y0,y3,y1,y5,y4],[yh,y0,y3,y4M,y1,y2,y4],[y0,y3,y4M,y1,y2,y4],[yM,yh,y0,y3,y1,y2,y4],[y2o,yh,y0,y3,y1,y2,y4],[yh,y0,yo,y3,y8,y2,y4],[ym,yh,y0,yo,y3,y2,y4],[yh,y0,yo,y3,y1,y5,y2],[yn,yh,y0,yo,y3,y1,y2],[yh,y4N,y0,y3,y1,y2,y4],[y4N,y0,y3,y1,y2,y4],[yh,y1p,y0,y3,y1,y2,y4],[yh,y0,y3,y1,y2N,y2,y4],[yl,yh,y0,y3,y1,y5,y2],[yV,yh,y0,y3,y2,y4],[yh,y0,y3,y8,y5,y2,y4],[yh,y0,y3,y8,y5,y2],[yn,yh,y0,y3,y8,y2],[yh,ycb,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_12:LN true s19_T 7 s19_d_7_12:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1388 94 [0x1e02e11fd1b81e4223001e50240e01e02211fd2291e02e004401e70e13166b10fd213002e70e22e30e420e54e30e26e30e24e10e111201140e720e120e130fd1,0xb9003e120030e13e60e33e12010e4fd24f0e01e5010fd25000110e01e40e11e10e1b10fd1ba006e30e24e10e13066010e33320e010e120400fd24f0e7110030c,0xd002e30e22e0002e00e43eb04e10e130440e020e112002013e90e71e00e21e304e41330114e204e00e13e0de24e0003e4fd25130034e030fd246202011223e34,0x2e80e0200110e3120e610e02e80e91e02e11fd1cc1e4001e22e401e52211fd22a1e02e004401e50066220e02e30e22e80e5112e20e011002e00e120e120e3d10,0xc5006e70044116e10e0110e520210e51e402200120010c5001e001101e20e31e00e0100b10fd1cd002e30e22e10e12e40e010e320e01010e02e00e5110e1f100,0xc5002ef000e020e01e32e20201e02211fd22b1e02e01446e51e0221e102e001e12246622002e30e02e30e12e10e420e112e70ef102e2332fd2522e1002e30fd2,0x53b1002e1b10fd23e202e5441e10e12e30e01012ef903ed02e040e8fd2540e020e230fd2551010e03e6d9d90e130d4d40e112020e13300110030e41e202001e0,0xe11e40e01e001e00e1110e433fd2543e003e50fd2560e230d4d40e13e00e0203e30e310e13e20e0221e1223ef9043e001e52e2121e22e13eafd2573e22cd1e6,0x2e014e31e804e11e221e02e2121314433cd13ed4e03ec24e01e12e13eafd2583fd2593e203e6b0b00e330fd25a1010e130bbbb0e020e112002013e90e71e931f,0xd258001104401e23301e16601e0fd25b3e1fd25733b03e14fd25900362423303e5fd25cfd25d330fd241036bbbb30fd24c20202e13e3fd25b3e0001e2001e03e,0x16e501e7022001e031331e10e16e30e010130016ef5030e133003e10e16e30e26e3fd25e6e20e11e502e11e201e42e004e11e20e144220e13fd25f0e11101120,0x113e20e53e90660e020e1330e3306e103e16e300140e0201103ec0e41e70e1106e101e0066001e2010e3110e430fd25e0e13e50fd2600e233d9d90e1220e1303,0xe8010e130e13fd2610e3110e430660e03e70220e13e3441e63e144b9b901e83ea113133441e144f11e5331e133de03e1b601e144b9b91e541314e11e13e16e13,0xe2131b9fd262b9e112c51e62e014e31e02e001e102e11e622124422003e70fd2631010e133baba0e130aa0e020e112003e90e63b93fd26243a322003b9b93e14,0x23e003e5fd264fd265330fd242033baba33fd24333204411334e18f9b8e02ea4482e614ee2eb003e1aa0030fd266103e303e3200140030b9b90013ec0e6b90e1,0x3e7a3e4fd2673ef102330d0fd268d00fd24f3efd0b9e13e104e13e1b933b93e003e7a3ee23ef001ef104eff01e54e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_13:List (List Nat):=[[yh,y3m,y0,y3,y2,y4],[ym,yh,y0,y3,y5,y2,y4],[yA,ym,yh,y0,y3,y2,y4],[yh,y0,y3,y1,y5,y2,yU,y4],[yh,y0,y3,y1,y2,yU,y4],[y0,y3,y1,y5,y2,yU,y4],[y0,y3,y1,y2,yU,y4],[ycc,y0,y3,y1,y5,y2,y4],[yf,yh,y0,y3,y1,y5,y2,y4],[yf,yh,y0,y3,y1,y2,y4],[y9,yh,y0,y3,y1,y5,y2,y4],[y9,yh,y0,y3,y1,y2,y4],[y0,ycd,y3,y1,y2,y4],[yh,y55,y0,y3,y1,y2,y4],[yh,y3U,y0,y3,y1,y2,y4],[y3U,y0,y3,y1,y2,y4],[yh,y1w,y0,y3,y1,y2,y4],[yh,y0,y10,y3,y1,y2,y4],[y6h,y0,y3,y1,y2,y4],[yh,y1E,y0,y3,y1,y2,y4],[y1b,yc,y3,y1,y2,y4],[yc,y0,y3,y2E,y2,y4],[y30,yc,y0,y3,y2,y4],[y6S,yc,y0,y3,y1,y2,y4],[yR,y0,y3,y1,y56,y2,y4],[yR,y1s,y0,y3,y1,y2,y4],[y6S,yR,y0,y3,y1,y2,y4],[yce,yR,y0,y3,y1,y2,y4],[ycf,y0,y3,y1,y2,y4],[y0,ycg,y3,y1,y2,y4],[yz,yR,y0,y1,y2,y4],[yR,y0,yp,y1,y2,y4],[yR,y0,yo,y1,y2,y4],[yR,y0,y3,yg,y1,y2,y4],[yu,yR,y0,y3,y1,y2,y4],[yR,y0,y3,y8,y1,y2,y4],[ym,yR,y0,y3,y1,y2,y4],[yR,y0,y3,y1,y5,y2,y4],[yR,y0,y3,y1,y5,y4],[yA,yR,y0,y3,y1,y4],[yW,yc,y3,y1,y2,y4],[y51,yc,y0,y1,y2,y4],[y57,y0,y3,y56,y2,y4],[yc,y0,y4O,y3,y1,y2,y4],[y49,yc,y3,y1,y2,y4],[y6T,y1s,y0,y3,y2,y4],[y1s,yc,y0,y3,y1,yS,y4],[ych,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_13:LN true s19_T 7 s19_d_7_13:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1190 124 [0x411a1ef902e11e72e11e62e104e00e5300f2bfd22c0fd2690fd26a1010fd23b0b9e100140040b901fd26b10fd25b0b9e00e1b9b90e43fd26c3e0101140113e10,0x3020e33e10e03e30e030fd23c00fd24503e003e0003e80e0f0bf0b033b10e0213edfd2693e50e0b1fd26db10fd2510e2fd25303fd26e30fd25cfd26f2fd22d2,0xfd2640e7fd2670e23e100fd23cb00e6fd2450aa0e0fd0f033b130e130330e2fd26d2b1b10b1f0b03e2fd25633fd25d3fd270fd27133fd272fd22e330fd2603f,0xbfd2650e23300330e03fd2660030fd26a003300330e3f0be10e13e40f22033b0b00e130aa0e31b1e3013eb0e71033200fd26db102040e2fd2680e22e2003011,0x110e12e704e12202e20443b6fd22db6103e0b5fd22f0fd26e30ba0bb0e23e1b63fd273b33fd22e3e02112003ea03e0b5b533fd2303e2baba33fd244336bbbb,0x30fd24df783e020e43fd26b300102002e20eb10e03ef000ef1130c5002e70e22e50e010e62e00ef003e8440e0123e2b9e13ea403e3b9e200b9e1defd2743e1fd,0x275fd231330e133003e10e133440043366003033004e03e50fd26134b9b90e2300300b9e20e22e704e3112e102e0301100330202e14e30013e06e236fd23133f,0xc73e06e102200346630fd24e2121366020e03ee436e00e13e023ef9043e002e2003e20fd082fd08203ef50fd26c3e40e12e704e31122003e201102e002e20342,0xe370e12efc00ef512e3fd083e102fd0d42e00ed1e70efb22ec0e22ef600e21e02e1002e30e22e30e62e502e00e11e10e42e103e10e02e40e11e7001e0fd2761e,0x12e00ef002030e31e02e30e22e40e12e60ea2e602e00e82e10e02e304402e602e4026e402e0002236e0023e2001201fd2761e00e41e10e32e40e11e10010eb10,0xe12b00040ef102e20ef61102efc00efa02e30e8280e82e10e92e10e320ef512e570e72ef010ef702e10020a0eb20e720ef61fd2770e22e4001e020fd2780e020,0x330e92ea0fd27902e00ef602e202301e201e001e10e21e10020330e91e30e83e10e220260fd27a0e03e10e94e012003e1233fd27b3e20ef10fd27c0e3220e16f,0xd27d6e10e01e001e10e21e1006080ea1e50e82e30e42e10bb0e22e1b00e420a02e10fd27e2e80e112e302e10e1220ed20e02242e04e16e5bb006ef10fd27f6ea,0x20026e3fd2776e20e2fd27c006e02ef606ef4102202e10e32270e12eff00ef512ef900ef302eb0e92e2fd0830e4fd2800e61e50eff010e11e2013001e001fd2,0x761e30e11e50e6110e8110e61070e11e50010ef72fd280002ec0ee1e10ef401e5001e10e21e00e21fd281001e50e2110e01e002003e880ed1e50eb20ef70]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_14:List (List Nat):=[[y0,y6i,y3,y1,y2,y4],[y1s,y0,y3,y1,y2,y4,yN],[yb,y1s,y0,y3,y1,y2,y4],[yl,y1s,y0,y3,y1,y2,y4],[yu,y1s,y0,y3,y2,y4],[ym,y1s,y0,y3,y2,y4],[yc,y0,y2p,y3,y1,y4],[y0,y2p,y3,y1,y2,y4],[yf,yc,y3,y1,y2,y4],[y1j,yc,y0,y3,y1,y4],[y1f,y0,y3,y1,y2,y58],[y1F,y1f,y0,y3,y1,y2],[yf,y1f,y3,y1,y2,y4],[yf,y0,y3,y1,y2,y4],[y3L,y0,y3,y1,y2,y4],[y1j,y1f,y0,y3,y1,y4],[y1j,y0,y3,y1,y2,y4],[y1F,y0,y3,y1,y2,y4],[y1f,y0,y7,y3,y1,y2,y4],[yc,y0,y3,y1,y5,y58],[yc,y0,y3,y1,yE,y4],[y1f,y0,y3,y1,y2,y4],[yc,y1w,y3,y1,y2,y4],[yc,y0,yci,y1,y2,y4],[yc,y0,y3,ycj,y2,y4],[yc,y0,y3,yck,y2,y4],[yc,y0,y3,y1,y2O,y4],[y6U,y1F,y0,y3,y1,y2],[y1F,yc,y0,y3,y1,y5],[y4t,y0,y3,y1,y2,y4],[y2q,y0,y3,y1,y2,y4],[y1F,yk,y0,y3,y1,y2],[yb,y1F,y0,y3,y1,y2],[y1F,y0,y7,y3,y1,y2,y4],[y1F,y0,y3,y1,y5,y2],[yn,y1F,y0,y3,y1,y2],[y2y,yc,y0,y3,y1,y4],[y2y,y0,y3,y1,y4],[yc,y0,y3,y8,y1,yS,y4],[yc,y0,y3,y1,yL,y4],[yc,y0,y3,y1,yL],[yc,yk,y0,y3,y1,y5],[ycl,y0,y3,y1,y2,y4],[yc,y0,y3,y59,y1,y2,y4],[yc,y0,y3,y21,y2,y4],[yc,y0,y3,yr,y1,y2,y4],[yc,y0,y3,yr,y2,y4],[yb,yc,y0,y3,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_14:LN true s19_T 7 s19_d_7_14:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 818 119 [0xe010200433660eb10e0fd2820efd0fd2830ec1e50e8130e1110e01e001e70e2130e813012e10e2203002e30e02030e1112eb0e12e2002e00e13e00e33e02112,0xe43e70103e904400fd2832e10110ec2002e00ec3ef500ef6020020ed1008e10e81e10ef402ef120ed102ef010efa12270e12efa00efb170e410ef202e70e62e,0xf200e32eb0fd2842efe00ea70ef002ef5172ef600ef312e80e023002e612e002e50e02e902ed0e52e930e12e802e04002ef4002e502e50e870ef002e70e12ef2,0xe410e02e70ef002efd00ef0010e020e010e0440ef002e20e820efa02e2110e133011220e42e3002e30e42e00e14e36e00ea2e20ea20ea440ec4e11e006e10e,0xd1e70e620efb02e90e82efe00e8270ef502ef210e92e90ed2ef110e92e90ed1e70ef312e90ed2ef110e92ec70e92ef210eafd284002ef600e52ef600e520e244,0xea4e36e40e12e20ef30224e504e00e043002e10e1224ef206e5f450e024e00e6fd285004ea1e006e10ed1e50010e420efd070e410ef202ef914ef10002e60e2,0x10e02ef801120e1110e13301160e726e400220e820e820e2fd2850e770e92e20e520e340eaf13f130ef1020ed20e2440e82e20ef101e02ed02ef001e00fd2810,0x224ee1e101220e12e5fd286212fd287242e31e02121e26e1fd288661010e41fd2881eb0e01e40e211004efb10e810440ed2b0b0011220e41e501201e101fd289,0x10eb2eb070e32e90e270e12e80ee221e10046e530e14e10112427e0004ef801e1012201440e64e51e00e11e2013300110030e31e7001e50eb2e90ed1e70ef212,0xe63cd0e13e200c10022030e32efa00ebfd28a002ebfd28b2e0302e24e42ef1104e124fd28c4ef302e5fd28afd28c22fd28d2edaa02edfd28e2e90e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_15:List (List Nat):=[[y0,y3,y1,y2,ycm,y4],[yc,y0,y3,y3V,y1,y2,y4],[y0,y3,y3V,y1,y2,y4],[ycn,y0,y3,y1,y2,y4],[yc,y0,y7,y3,yg,y2,y4],[yu,yc,y0,y7,y3,y2,y4],[yc,y0,y7,y3,y8,y2,y4],[ym,yc,y0,y7,y3,y2,y4],[yc,y0,y7,y3,y1,y5,y4],[yA,yc,y0,y7,y3,y1,y4],[y0,yco,y3,y1,y2,y4],[ycp,y0,y3,y1,y2,y4],[yc,y3n,y3,y1,y2,y4],[y3i,yc,y3,y1,y2,y4],[yc,y3,y1P,y1,y2,y4],[y0,y3,ycq,y1,y2,y4],[ycr,y0,y3,y1,y2,y4],[yc,y3,y1r,y1,y2,y4],[yM,yc,y3,y1,y2,y4],[yc,y0,yo,y3,y1,y5],[y6j,y0,y3,y1,y2,y4],[ycs,y0,y3,y1,y2,y4],[yc,y0,y3,y1n,y1,y2,y4],[yc,y0,y3,y1,y2N,y4],[yl,yc,y0,y3,y1,y5,y2],[yl,yc,y0,y3,y1,y5],[yc,y3,y1,yO,y2,y4],[yC,yc,y0,y3,y1,y2,y4],[yc,y2w,y3,y1,y2,y4],[yc,y0,y1y,y3,y1,y2,y4],[y0,y3,y1,y6k,y2,y4],[yct,y0,y3,y1,y2,y4],[yI,yc,y0,y3,y1,y2,y4],[yc,y0,y3,y8,y1,y5],[ycu,y0,y3,y1,y2,y4],[ycv,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y24,y4],[ycw,y0,y3,y1,y2,y4],[ycx,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y2M,y4],[yQ,yc,y0,y3,y1,y5],[y0,ycy,y3,y1,y2,y4],[ycz,y0,y3,y1,y2,y4],[yc,y0,y1i,y3,y1,y2,y4],[yc,y3,y1,y2,ya,y4],[y9,yc,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y5,ya,y4],[yc,y3,y1,y5,ya,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_15:LN true s19_T 7 s19_d_7_15:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 909 38 [0x1e50010e31020e320e910440ef607e50ec1301e001330e61e50e61e20eb1ef403001ef2101e020e11e040e0fd28f0e011fd2901e10e31ef100e61e90efd02e01,0xfd28f103e70e3220010e2102e3010ed1e10e11e3013e20e31e10e310010e03301fd290103e70e36e20e21020010e010e6fd2910e41e10e11e301801e20e11e30,0xe630e266010e326e30e1200220e53040e12060e1fd2910e3110e62e4002e300220e420e2102001e50e81e003ef000e92e20ef402e880ef101e50ef013eb0e31e,0x50ef611090e11e50010ed2e00efa12e30e81e50ef012e301020ee104e00ef422e8a0ef102efe00ec6e30ea1e50ef4122b00e12efc00ef21fd2920e46eefd2776,0xe30e620fd29202e20e840ef80224e610e14e00e043002e10e1224ef206eb0e6fd293004e510e02e10ed2efe00e63e503fd2940e13e000c6c60030e3212103e10,0xe23e60e4fd2950e14e36e5070e72e20e210ef2144fd29344a0220e12202e3002e30e82e1441102e00e44ec04e2fd29544224e46e4a04e9fd2964e06e50e31e00,0xe630ea1e10ef311e030d70e02e10ec2e13302fd27920e62e30e93e90e31e50ef1110e11e20130e01e80e11e50ef60433660e31020ef1010fd27a0efb1fd2970e,0x42ea0e380e82ef010ea3e10fd27a0e021120ec3e303fd27b3e10e33660e8fd2980e130e2fd27c0e1fd2970ed4336e00020e3fd24f0e7fd29800fd2910ef702e9,0xed1e50eff020e010e06e50ef501e50ef214e36e00e570e71e50010ef4120e010e0440010ef804ed0efc02e90ed2efe00e730e26e30e270e74e80ef8120e24e1,0xe630e26e40e14e70ef10102001e50010e71e00fd27d0ef222e3b50e12fd2992e10a0ed1e50010ef0110e11e201fd27d1e70e11e50ef90fd27e0e870eb1e10ef,0x5040e72e2b601bb0bb0e02e10e42e00e52e002e00220e62e4002e00e4446e0010e1b1fd29a0e146e10e220440e520fd28e0016e50e82e00e12e10e2fd27f0e9f,0xd29b0ebfd29c6b1660e0fd2960ee40e4fd28e0]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_16:List (List Nat):=[[yf,yc,y3,y1,y5,y4],[y9,yc,y0,y3,y1,y5,y4],[yc,y4a,y3,y1,y2,y4],[yc,y0,y3,y1,y5,y4],[yc,y0,ycA,y3,y1,y4],[ycB,y0,y3,y1,y2,y4],[yk,y0,y3,y2u,y1,y2,y4],[yk,y0,y3,y1,y2,yL],[y0,y3,y21,y2,yS,y4],[y0,y3,yr,y2,yS,y4],[y0,y3,y1,y2,ycC,y4],[yb,y0,y3,y2u,y1,y2,y4],[yb,y0,y3,y1,y2,yL],[y1g,y3,y1,y2,yS,y4],[ycD,y0,y3,y1,y2,y4],[y0,y7,y4b,y1,y2,y4],[y0,y7,y3,y1,y2,yL,y4],[y0,y7,y3,y1,y2,yL],[y2H,y0,y7,y3,y1,y2],[y0,y3,y1,ycE,y2,y4],[yz,y0,y3,y2u,y2,y4],[yz,y0,y3,y1,y2,yL],[y2H,yz,y0,y3,y1,y2],[y0,y5a,y4b,y3,y1,y2,y4],[y0,y5a,y3,y1,y2,y4],[ycF,y0,y4b,y3,y1,y2,y4],[ycG,y0,y3,y1,y2,y4],[ycH,y0,y3,y1,y2,y4],[y0,yo,y3,y2u,y1,y2,y4],[y0,yo,y3,y1,y2,yL],[y0,y3,y1,y2,ycI,y4],[yl,y0,y3,y2u,y1,y2,y4],[yl,y0,y3,y1,y2,yL],[y6l,y0,y3,y1,y2,y4],[ycJ,y0,y3,y1,y2,y4],[yV,y3,y1,y2,yS,y4],[ycK,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y2,yL],[y0,y3,y1,y2,yL,y25],[y0,y3,y1,y2,ycL,y4],[y0,y3,y1,y2,ycM,y4],[yQ,y0,y3,y1,y2,yL],[y0,y3,yT,y1,yS,y4],[y0,y3,ycN,y1,y2,y4],[ym,y0,y3,y1,y2,yL],[y1W,y0,y3,y1,y2,yL,y4],[y1W,y0,y3,y1,y2,y4],[y0,y5a,y3,y1,y2,yL]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_16:LN true s19_T 7 s19_d_7_16:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1023 108 [0xe32e20e140e220e36efd00eebb0bb026e00e32e36e500660bbbb0e26e00e120e0220e1660e54e80e41e50e7440ef804e36e5070e92e20e210e620ea440ec2ea,0xe610e02ef700ea2ee30e12e90112247ef501e1012e70e22ec1e2013300110030e81e0001e50eb2e90ed1e50e12e10efd01e701ef022e50fd29d1e14a001e122,0x3e22ef413ef40c4fd29ec4e51e50e12ef710efa07e5001e12e11e20e01e221302e11e177001e101e80122014012ef000fd29d00223fd29e002e5112e40e0102e,0xa01e1012e70e22eff11e72e94fd29f1efa02e0101e0331101ef213e31171ef8071e821ef403e713e21ef100e41e10330e21e10330e21e60e13e101103e1010e7,0x1ef1101e020e11e033001ec3e710e11e2331e13e41e03e51171e0fd29f1ef503ef111e301efd101e020e11e0330e31ea2e00e21efd001e201e10e41eb0ea1eff,0xef10113e11eb3e31ed2e003efc01e76e0b3b3ba1e12e51e1012e261e32e40102001e50e7ba0efb010ee1e161066d91e12eb1e12e16e11e32ef600ed1ef410e,0x1221e1006e80e033002e10e01e16e07001e500122001201e101220116e00e6d9e201e6010e11e2013ef1000110ec102001e50e160e4ba0ef3070ec10ef101e52,0x41241221122112121e22e1f24eb3e31133113131baef201e6003e01e33eb1e5611fd2a01e001e2012001301233221e1220e0330e133002e1001e804124001201,0xe10122011ba010e6a00441ef402e0101e0331101efc0fd2a01e63e10e01ef600e51ef810e12efc13ef200fd2a112e1321e1003ef800113347001e3d1013e201f,0xd085013ef2110020fd2a10e4330e0330e4103efe0070ef501ef920ec1eff201e220e21071e13e90e03e0001020ee103ef71070e520e010e03ef2001e50e1330e,0xfe01efa1fd2a210e11eb0fd2a31efc201e020e0101e1470e41e20e41ef200b00e2fd2a30e270e21efa10e321120e71e6bae3dee90e2110e21ba0ef30221e1220,0xe0330e133002e10e11e0660bae01f7211f24f241e1012e0120110e01012200116610e7bae20e0102001e50e1d9d90e3ba0efa010ef10]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_17:List (List Nat):=[[y1W,y0,y3,y1,y2,yL],[y0,y3,ycO,y1,y2,yL],[y0,y3,y1,y2,yL,ycP],[ycQ,y0,y3,y1,y2,yL],[ycR,y0,y3,y1,y2,yL],[y0,ycS,y3,y1,y2,y4],[ycT,y0,y3,y1,y2,y4],[ym,y0,y2c,y3,y1,y2,y4],[y0,y2c,y3,y1,y5,y4],[yk,y0,y3,y1x,y1,y2,y4],[y0,y3,y1x,y1,y2,y4,yN],[yb,y0,y3,y1x,y1,y2,y4],[yF,y0,y3,y1x,y1,y2,y4],[y4B,y0,y3,y1,y2,y4],[yz,y0,y3,y1x,y2,y4],[y0,yo,y3,y1x,y1,y2,y4],[yl,y0,y3,y1x,y1,y2,y4],[ycU,y0,y3,y1,y2,y4],[ym,y0,y3,y1x,y2,y4],[yk,y0,y3,y1,y2,y22],[yb,y0,y3,y1,y2,y22],[y0,y7,y3,y1,y2,y22,y4],[ycV,y0,y3,y1,y2,y4],[y0,yo,y3,y1,y2,y22],[yl,y0,y3,y1,y2,y22],[y0,y3,y8,y1,y2,y22],[yQ,y0,y3,y1,y2,y22],[yi,y0,y2p,y3,y1,y4],[yi,yx,y0,y3,y8,y1,y4],[yi,y1j,y0,y3,y1,y4],[yi,yk,y0,y3,y1,y5],[yi,y0,y3,y1,yE,y4],[yi,y0,y3,y21,y2,y4],[yi,y0,y3,yr,y2,y4],[yi,y0,y3,y1,y2O,y4],[yb,yi,y0,y3,y1,y5],[y0,ycW,y3,y1,y2,y4],[yi,y3,yy,y1,y2,y4],[yi,y1g,y3,y1,y2,y4],[yi,y4c,y0,y3,y1,y2,y4],[yi,ym,y0,y7,y3,y2,y4],[yi,y0,y7,y3,y1,y5,y4],[ycX,y0,y3,y1,y2,y4],[yi,yz,y0,y3,y1,y5,y4],[y0,y3,ycY,y1,y2,y4],[yi,y0,yo,y3,y1,y5],[ycZ,y0,y3,y1,y2,y4],[yi,y0,y3,y1,y2N,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_17:LN true s19_T 7 s19_d_7_17:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1229 52 [0x221e1220e0330e133002e1001e1fd0f211f24f241e10fd28912baba0120110e010122001e10e7bae21e10e0107020fd2a10e4330e0330e410f24033fd2a43efb,0xef001ef220ef6020e010e03ef2001e50e1330ef211ef200b00e2fd2a30e01efa10e5102002e20ea40efc110e02e90ed2ef010e71e52201e03fd2a53e11e022,0x3e001e43e1801e503401e0331136ef51fd2a66eefd2a76e43fd2a83fd2a933443662e9fd052c50e1330020e020e13300fd2aa0e32e00e02e90ea14e101e001eb,0x2201e004e00e31e0ce1ce124411301e0ce01fd2ab112132e9002e13e020cece23302e110e02e202e202e904e022442201e64e00e03e00040e030e71e201e3220,0xe9221e1223ef2003e043e4fd1703e5212113ef40fd2ac3e221e0213e9cee13ea01203ef700e3120e22203e103660e03e300ce0e43e500220eb2112003e043fd2,0xad4e13e040cece3e7021223e3011022022004e02234330e010e020e010e0fd2ae0ef10433660e98e00ef9021e020cee1fd2afcece40020200331e10e04110130,0x14438e0fd2ac80133014003e14e10e42e90ea70e12ec0ef012ea3fd2b002e44ef102ed0e22e36e800220e41013e10e33e00e12013e90100330e6224e50330e1,0x33002e10e1224ef203e50024e00ed202e20ea40edb00eb10ef10224e3033003302e102e500302e14e03e50224410e6a004e03e520e43e20e53efa0090ef5020e,0x23ed03e90ef212eff11e201220e130fd2880e03e70e31e80e52ecfd2aa2e2002eb10e02ef300e22ef40fd2b12eb3002b0b002ebfd2b22e90e42441e026e10e04,0xfd2ab441004e86e00e01001e10020122001e1016e30e64e81e02e20e02ce1e00024ef100012ef000e24e82e53e94a2e14fd2b04e33e62ef403e34fd2b34ea2e7,0x4ef402ed0e24ef302e53fd2b322bd2ecc42e5fd1bc2e7fd2b42e5fd2b5fd2b6fd2b7fd2b8221ef7101e021e001e03301ee3e113e9723e7f0c23e07e21e12e13e,0xb7e13e6fd2b93fd2ba3e4282ee3e34ef10012ef103e24e30030fd2bb2020e21e6338110e21e90e31e40e031fd2bc1e1001e23381e306e413e011fd2b91e101e3,0x36eafd2bd6e33fd2ba23436e300220fd2be303e043e0020023e0fd2bf3e162e11e1003ef7003e04001e500122001201e10122013e8ce0e23e103e20e02003020,0x3e00e430e0311020020e1330e0330e02e36ec004e06ef3030e133002e10e14e10e86efa0fd2c06ef4030e030066223e10266fd2c160e1224e61224033404e034,0xe0122402e14ef203e54e13e24ec6e4c404ef503e1026e30e64e2]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_18:List (List Nat):=[[yl,yi,y0,y3,y1,y5],[y0,y3,y1,y6m,y2,y4],[yi,y3,y1,y11,y2,y4],[yi,yV,y3,y1,y2,y4],[yi,y0,y3,y8,y1,y5,y4],[yi,y0,y3,y8,y1,y5],[y0,y3,y1,y2,yd0,y4],[yi,y0,y3,y1,y24,y4],[yd1,y0,y3,y1,y2,y4],[yi,y0,y3,y1,y2M,y4],[yQ,yi,y0,y3,y1,y5],[y3W,y0,y3,y1,y2,y4],[yi,y0,y1i,y3,y1,y2,y4],[yi,ym,y0,y3,y1,y5,y4],[y0,y3,y1,y5,y1u,y4],[yi,y0,y3,y1,y5,ya,y4],[yi,y1D,y0,y3,y1,y5,y4],[yi,y0,y12,y3,y1,y5,y4],[yi,y9,y0,y3,y1,y5,y4],[yi,y0,y3,yv,y1,y5,y4],[yi,y0,y3,y1,y5,yD,y4],[yi,yt,y0,y3,y1,y5,y4],[yi,yG,y0,y3,y1,y5,y4],[yl,yx,y17,y0,y1,y2,y4],[yd2,y0,y3,y1,y2,y4],[yd3,y0,y3,y1,y2,y4],[y17,y0,y7,y1,y2,y4],[y17,y0,yp,y1,y2,y4],[yl,y17,y0,y1,y2,y4],[y17,y0,y3,yg,y1,y2,y4],[y17,y0,y3,y8,y1,y2,y4],[yQ,y17,y0,y3,y1,y2,y4],[y17,y0,y3,y1,y5,y2,y4],[yn,y17,y0,y3,y1,y2,y4],[yd4,y0,y3,y1,y2,y4],[yd5,y0,y3,y1,y2,y4],[yl,y35,y0,y3,y1,y2,y4],[yu,y35,y0,y3,y2,y4],[y1o,y0,y3,y1,y2,y4],[y1o,y0,y1,y2,y4],[yd6,y0,y3,y1,y2,y4],[y0,y2p,y7,y3,y1,y2,y4],[y0,y2p,y3,y1,y5,y2],[yn,y0,y2p,y3,y1,y2],[yx,y0,y3,y21,y2,y4],[yx,y0,y3,yr,y1,y2,y4],[yx,y0,y3,yr,y2,y4],[y0,y3,yd7,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_18:LN true s19_T 7 s19_d_7_18:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1252 100 [0x4ed6e33e124e46e4c42e24e43e16e13fd2c23fd2c33e810e23e004e03eff14e00e0fd2c40e03ec01e0003e001e5013ef6001400fd2c50e03e1280e12ea3e802e,0xf410e224fd2c64e53e1fd2c4334e20030a3e140fd2c5204e7023e80e83e303eab003e5fd2c73e623fd2c63e0fd1c03e00fd2c84003ef20b0020e0fd2c90331e5,0x130e24e51e1013346e80e13300330e034e403300110e34eb6e00e031e004ef501e1016e30e23003004ed0010ef803e90eff03ee4ef403ef304ef403e3fd2ca3,0x303e9c43e504e03e9441e100fd2cbfd2cc1e1bffd2a5bf20e1330011330e14e1001e501130101441fd2bc11cece01330140e3300300fd2cd0e0cf002121e331f,0xd2a51e633fd2af3e06e90e01e101200120e26e10fd2cd204e26e10e030a04e00226e00e3304e26e10e546e100de04c444044c4e000fd2b144c4c4fd2bd00606f,0xd2ce6fd2cffd2d06defd2a666fd2c066c4c40fd2d100fd2d20fd2d30de00fd2c700c4c44e00b0e70e0466c40e024e1600204e0010020fd2b2206e7fd2d41fd2d,0x513030fd2c84e022b10b04e30fd29a004660e020040026606fd2d60e52210120e020fd2b4016e10e760fd2d76e00e02006e4060e5220e160e326e2bcfd2a6006,0xe1fd2a76fd2ce6e5003003e46e80022066fd2c166fd2d8fd2d93e203e1fd2da30fd2d1003e0b10fd2db2040fd2d400fd2b5020633fd2dc3e50e0fd2dd0e7f23f,0xd2a8f23e00200f23f2303011200b10fd2b60fd2d8fd2de0020fd2c20e5fd2c90e5b00e03e403e20fd2d2003e00303e40e020e030fd2d500fd2b703e10fd2df00,0x330e0cf0fd2e000cffd2a9cf0e0300b1b12022fd2e10e33110fd2b8fd2bf00fd2d90fd2c30e1fd2df0e4220e51e1001e1601e30e31e30e4170e12e40ed1e50ef,0x511ec70ef101efe00eb1e770e11ef4101e5f4600fd2e20e011fd2e31e10e11e1001070e710e810efc121f46170e121e126f46e1fd2e4f46e201e8012e0011201,0x1e1012e0120e7fd2e500f46f461e4001e1022001120ea1e4001e4fd2e2110ed1e4001e1020ec1ea0fd2e6011fd2e3110ef10120e1110e01e101f46001e00e51,0xe70e51e10e72e40e31012e10e322b00e22e002e1012e50e010120fd2e70e12e20fd2e50ef00110e12e30e010e020e52e40e82e002e10e320f460e61ef100ea1e,0xf800ef501ef600e51ef810e12e00e32e40e71e90e6101e00e61e70e71e60e31ef200e11ef2001e020e11e04001efb001e0f450e11e0f460eb1e501f45001f460,0x1e1017e30e92e930e12e801124001e5012ec012e40e22ef501e201301e40e5110e810e72ea0e62ea0e270ef60220ea10ef302ef700ef301ef100e61eb0efe01e,0x62e00e02e00300220c1002e00e11ea01e52e30eb12e832e0c12e3d1d122402ef41044002ef221e501e02e101e040e02e20e5]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_19:List (List Nat):=[[yx,y0,y7,y3,yg,y2,y4],[yx,y0,y7,y3,y8,y2,y4],[yd8,y0,y3,y1,y2,y4],[yx,y3i,y3,y1,y2,y4],[y1b,yx,y3,y1,y2,y4],[y0,y3,yd9,y1,y2,y4],[yM,yx,y3,y1,y2,y4],[yda,y0,y3,y1,y2,y4],[yx,y0,y3,y1n,y1,y2,y4],[yl,yx,y0,y3,y1,y5,y2],[yW,yx,y3,y1,y2,y4],[yC,yx,y0,y3,y1,y2,y4],[yx,y49,y3,y1,y2,y4],[y0,y3,y1,ydb,y2,y4],[yI,yx,y0,y3,y1,y2,y4],[y0,ydc,y3,y1,y2,y4],[ydd,y0,y3,y1,y2,y4],[yde,y0,y3,y1,y2,y4],[yx,y0,y3,yT,y1,y4],[yf,yx,y3,y1,y2,y4],[y9,yx,y0,y3,y1,y2,y4],[yx,y1w,y3,y1,y2,y4],[yx,y0,y10,y3,y1,y2,y4],[yM,yk,y3,y1,y2,y4],[y6V,yk,y0,y3,y1,y2,y4],[yX,y0,y3,y1,y5b,y2,y4],[yX,y1O,y0,y3,y1,y2,y4],[y6V,yX,y0,y3,y1,y2,y4],[ydf,yX,y0,y3,y1,y2,y4],[ydg,y0,y3,y1,y2,y4],[y0,ydh,y3,y1,y2,y4],[yz,yX,y0,y1,y2,y4],[yX,y0,yo,y1,y2,y4],[yX,y0,y3,yg,y1,y2,y4],[yu,yX,y0,y3,y1,y2,y4],[yX,y0,y3,y8,y1,y2,y4],[ym,yX,y0,y3,y1,y2,y4],[yX,y0,y3,y1,y5,y2,y4],[yX,y0,y3,y1,y5,y2],[yn,yX,y0,y3,y1,y2],[yV,yk,y3,y1,y2,y4],[y3g,yk,y0,y1,y2,y4],[y33,y0,y3,y5b,y2,y4],[yk,y0,y4P,y3,y1,y2,y4],[y3m,yk,y3,y1,y2,y4],[yk,y0,y3,y1,ydi,y4],[yk,y0,y3,y1,ydj,y4],[y6W,y1O,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_19:LN true s19_T 7 s19_d_7_19:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 794 97 [0x1e120012e13301fd2e210e61e00e010e01e0001100110e01e00e21e53301fd2e310e61e40e01e0001100110e81ef600ea1efd00ec1ec0e21e90eff02efc00ef,0xf01e10e0102ef110ef712efc00ef312ee30e12e801124001e502ef700e22e201e13301fd2e41e1320e13e30e31e60e2113e40e52e30220e122002e4b5b502fd2,0xe50e740e12e30e02ef900ef712e30e01e10ec1e001e001e30e21e20e61ea0e21e90efc01e30e02ef610ef613e1020e01e10ec1e13301fd2e61e20e21e20e71ef,0x810ef612ed0ef501e50e12ef400ea1ef600ea1ef410e31e5090ed1e70ec1ea0e82efc00ef412e30e02e10ec2e1b5b502fd2e70e72e40e42ed002ef010e6220e0,0x2e00e02e102e0020e72e70ef802270e12ec0e92e00ef511e02e1002e30e22e30e62e00e61e10e42e1030e32e40e11e9fd2e81e120ed2030e31e02e30e22e40e1,0x2e60ea2e40e72e10e02e301402e602e401302e00e0662202301e2fd2e81e00e41e10e32e40e11e10e610e02e20ef002efe00ea102efc00ef602e70e8280e62e1,0xe72e10e320ef512e1002070eb20e720ef712e4002e10fd2e90ec2e80fd2ea02e00ef402e202301e70e21e10eb1e30e64114e00e01e060c60e06030ea4e01200,0x6e50fd2eb06e00ef40220e16fd1a66e10e01e001e10e21e1006080ea1e50e62e30e42e10ba0e422b00e02e00a0e02e10fd2ec2e80012e2002e10eb220602e730,0x2e3ba002ef10fd2ed2ea02e80e66ef602e83002ef8002ea70e12ee0e42e80ef512ef900ef7020ef302e60fd2ee0e41e30e02ef700e810e11e2013001e001fd2,0xe81e10e31e50efa01070e11e30e02e50ef222e90ed1e50e210eff02e90ed1e50e210ef01fd2ee002ea0e210ea1e10ef20]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_20:List (List Nat):=[[y1O,yk,y0,y3,y1,y2,yN],[ydk,y0,y3,y1,y2,y4],[y0,ydl,y3,y1,y2,y4],[ym,y1O,y0,y3,y2,y4],[y1O,y0,y3,y1,y5,y2],[yn,y1O,y0,y3,y1,y2],[yf,yk,y3,y1,y2,y4],[y1f,y0,y3,y1,y5c,y4],[yk,y0,y3,y1,y5,y5c],[y1E,yk,y3,y1,y2,y4],[y6X,y1j,y0,y3,y1,y4],[y1j,yk,y0,y3,y1,y5],[y3K,y0,y3,y1,y2,y4],[y1j,y0,y7,y3,y1,y2,y4],[y1j,y0,y3,yg,y1,y4],[y19,y1j,y0,y3,y1,y4],[y1j,y0,y3,y1,y5,y4],[yA,y1j,y0,y3,y1,y4],[y2q,yk,y0,y3,y1,y2],[y2z,yk,y0,y3,y1,y2],[y2z,y0,y3,y1,y2],[yk,y0,y3,yg,y1,y2,yN],[yk,y0,y3,y1,yE,y2],[yk,y0,y3,y1,yE],[yk,y0,y3,y4Q,y1,y2,y4],[y0,y3,y4Q,y1,y2,y4],[ydm,y0,y3,y1,y2,y4],[yk,y0,y7,y3,yg,y2,y4],[yu,yk,y0,y7,y3,y2,y4],[yk,y0,y7,y3,y8,y2,y4],[ym,yk,y0,y7,y3,y2,y4],[yk,y0,y7,y3,y1,y5,y2],[yn,yk,y0,y7,y3,y1,y2],[y0,ydn,y3,y1,y2,y4],[ydo,y0,y3,y1,y2,y4],[y0,y3,ydp,y1,y2,y4],[ydq,y0,y3,y1,y2,y4],[yk,y0,yp,y3,y1,y5],[y0,y6p,y3,y1,y2,y4],[ydr,y0,y3,y1,y2,y4],[yk,y0,y3,y2L,y1,y2,y4],[yk,y0,y3,y1,y2,y23],[yd,yk,y0,y3,y1,y5,y4],[yd,yk,y0,y3,y1,y5],[yk,y3,y1r,y1,y2,y4],[y0,y3,y1,yds,y2,y4],[ydt,y0,y3,y1,y2,y4],[yC,yk,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_20:LN true s19_T 7 s19_d_7_20:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 781 103 [0x1e50e31e101e00e41fd2ef1e30e110e01e002003ef000e41e50ef71102002e20eb10e03ea0ec3ef200e520ec1008e10e81e10ef3020e23e70e72e30e93ef70,0xef8020e23ef400ef202270e12ec0e72e00ef912e70e1fd2f00e02efe00e92e60ea2e70e52ed0ea2270e12ec0e42ef000efc0fd2f0002e70ef202ef200e92ec0,0xe12e90e42e70ed2eb0e023002e642e002ef10fd2f12ebf460e7fd2f20e02e30e0110e12e21102fd2f10e72e5002e30e4200fd2f30ef0090ed2e30020ebfd2f30,0xef702e80ef702ef200e640e2fd2f20e570e92e20e520e320eaf14f140ef502e70e62ec002ef200e91e00eb2ef81112e2002e14e202ef001e00fd2ef02efe0112,0x6e1fd2f4614fd2f542441e42e11e12e1fd2f6221010e41fd2f61e90e21e20e31002efb20ec2aa011220e41e501201e101fd2f710e21f0c01e00130e71e50ef60,0x1ef80f0c01efd001e020e11e030e4fd2f80e010e31ef200e51ed0ef9022113011220e33300fd2f3002e00e2102e3010eb1e10e11e60e31e10e66e01fd2f81033,0x11660e66e10010e21020010e010ed1e10e11e301801e00e31e30e310010e02e4330220e010e32e40e1200220e82e00e5110e82e4330220e02e3002e502e2010,0x2001e50e81e003ef000ef312e880ef101e50ef012efb10ef712e90ed2efe00e92ef200e82e90e32e60ed2ef40fd088e002e80e023002e642e002ed0e2fd2f90e,0x2ec0ed2eb0efb02e6fd052fd2fa0e13e00e62e20e42e50e72e90e870e12ec0efe022fd2f922b002e2002042e80e8202e70e42ef40662ea300b002e9fd2fb2e8,0xe66e30ea1e50ef012e20e31020ef1010fd2e90ef022e90ec90e02eb0eff0303b30fd2e90e02e10ec2e13302fd2ea20e62e00e8]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_21:List (List Nat):=[[y6Y,y0,y3,y1,y2,y4],[ydu,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y2,yZ],[y0,ydv,y3,y1,y2,y4],[ydw,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y2,y1L],[y0,ydx,y3,y1,y2,y4],[ydy,y0,y3,y1,y2,y4],[yk,y0,y1y,y3,y1,y2,y4],[yk,y3,y1,y11,y2,y4],[yI,yk,y0,y3,y1,y2,y4],[yk,y1R,y3,y1,y2,y4],[yk,y0,y1i,y3,y1,y2,y4],[yk,y3,y1,y2,ya,y4],[y9,yk,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y5,y2,ya],[yk,y3,y1,y5,y2,ya],[yf,yk,y3,y1,y5,y2],[y9,yk,y0,y3,y1,y5,y2],[yk,y0,ydz,y3,y1,y2],[yk,y0,y3,y1,y5,y2],[yk,y4d,y3,y1,y2,y4],[y1g,y3,y1,y2,y4,yN],[y0,y3o,y3,y1,y2,y4,yN],[ydA,y0,y3,y1,y2,y4],[y0,y7,y2J,y1,y2,y4],[y0,y7,y3,yg,y2,y4,yN],[y0,y7,y3,y1,yE,y2,y4],[y0,y7,y3,y1,yE,y4],[y2I,y0,y7,y3,y1,y4],[y0,y3,y1,y3p,y2,y4,yN],[y0,y3,y1,ydB,y2,y4],[yz,y0,y3,yg,y2,y4,yN],[yz,y0,y3,y59,y2,y4],[yz,y0,y3,y1,yE,y4],[y2I,yz,y0,y3,y1,y4],[y2F,y0,y3,y1,y2,y4,yN],[y0,y5d,y3,y1,y2,y4],[ydC,y0,y3,y1,y2,y4],[y0,yp,y3,y1,yE,y4],[yB,y3,y1,y2,y4,yN],[y0,y3,y2L,y1,y2,y4,yN],[y0,y3,y1,y2,y6r,y4],[yd,y0,y3,y1,yE,y4],[y0,y5d,y2J,y3,y1,y2,y4],[ydD,y0,y2J,y3,y1,y2,y4],[ydE,y0,y3,y1,y2,y4],[y0,y2J,y3,yg,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_21:LN true s19_T 7 s19_d_7_21:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 982 23 [0x2e90ed1e50e310efc02ed0ef50a001e50e310eff02e90ef0070e21e50e310efe02ef010efd12e90e790e52efe00e72e90e2b00e570e12ec0ef01102001e50e,0x81e003ef000ef312e90ed1e50ef1110e11e20130e01e60e31e50ef801e00e670ea1e10ef311e0c60c60e021120ec6e13306fd2eb60e66e30e970ee1e50ef1110,0xe11e201fd1a60e01e60e31e50ef90fd2ec0eb7e10e51e10ef5040e82e3b6b61ba0ba0e02e10e82e702e00220e62e00e52e00e22e10e110e5b1fd2fc2e20e22e1,0xe322fd2b2220012e50e8220e22e00e1fd2ed0ef00fd2fd0e9fd2fb0fd2fe2b120ef1020e2fd2b20e32e70e22ef410ecba0ba02e10e3220e12e500220e0baba0,0xe22e00e122002e20220e32e00ee10e02ed0ef602e90e270e92e80e62ed0ea2ef1001e50e12e10efa01ee01ef114e721fd2ff12e01e1040e01e1010e91e201fd3,0x1e50e31301efa021e001e041e001ef21bee11e171ef8071ec41ef00fd3011e2bee61e2fd089101e6221121e4fd089fd08911fd3011e1311fd08afd08a01311,0xfd0891fd30201fd303112132e01ef20001e1030e31e10bd0e71e7030e1110fd3030e110e91ef1101e0fd3041e001e040e01ecfd3051e2bee61e221e23ef00117,0x1e0fd2ff1ef503311331ea3e11e3040e01ef800e51e201fd3060e31301efe201e020e11e020e4110e81e90e51fd3070e31301ef10331eff001e201e10e41eb0e,0xa1efb00ef50113ef601ed33113e601ec3e11e60e81220e0110e11101e70e912e20102001e50e7bb0ef7010ef302ef100e023e670e1242e001e5012ef600e2d4e,0x20e0104001e50e520e0bb0ea70ef1010ef502e2114eb1e12e14e26e2bde14e2311314e924b02e11e101eb2201e004403131e3fd0891fd308121e101fd3091121,0x32e41e02e3112211221221e2221221f1ee9bde1fd30a311bc311bbe91e0bbeb241e1240e02bdbd0e0bdfd309bdbd1006e1001e501200212201e1011bb0101660,0xe6b00e0221e62e0b3b3bb1e36e31e421e001221e26e11e122621022d41e32446e61e12e11e02e11e26ef400ed1ef410e11ea001e1fd30bfd30c1e4012001221e,0x3fd3011e0b82211b8e11121]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_22:List (List Nat):=[[y19,y0,y2J,y3,y1,y2,y4],[y3,yg,y1,yO,y2,y4,yN],[yW,y0,y3,yg,y1,y2,y4,yN],[yW,y3,yg,y1,y2,y4,yN],[yW,y3,y1,y2,y4,yN],[yC,y0,y3,yg,y1,y2,y4,yN],[yC,y0,y3,y1,y2,y4,yN],[y2K,y0,y3,yg,y1,y2,y4],[y2K,y0,y3,y1,y2,y4],[y0,y3,yg,y1,yE,y4],[y0,y3,y1,yE,y1d,y4],[y0,y3,y1,y2,yZ,yN],[y0,y3,y1,y2,ydF,y4],[y0,y6Z,y3,y1,y2,y4,yN],[y0,y3,y1,y2,ydG,y4],[y19,y0,y3,y1,yE,y4],[y0,y3,y1,ydH,y2,y4],[yu,y0,y3,y1,yE,y4],[ydI,y0,y3,y1,y2,y4],[ydJ,y0,y3,y1,y2,y4],[y1B,y0,y3,y1,yE,y2,y4],[y1B,y0,y3,y1,y2,y4],[y0,y5d,y3,y1,yE,y4],[y1B,y0,y3,y1,yE,y4],[y0,y3,y6q,y1,yE,y4],[y0,y3,y1,yE,ydK,y4],[ydL,y0,y3,y1,yE,y4],[ydM,y0,y3,y1,yE,y4],[y0,ydN,yK,y3,y1,y2,y4],[ydO,y0,yK,y3,y1,y2,y4],[y0,ydP,y3,y1,y2,y4],[ydQ,y0,y3,y1,y2,y4],[yd,y0,yK,y1,y2,y4],[y0,yK,y3,yg,y1,y2,y4],[yu,y0,yK,y3,y1,y2,y4],[y0,yK,y3,y1,y5,y2],[y0,yp,y3,y21,y2,y4],[yd,y0,y3,y21,y2,y4],[y2W,y0,y3,y1,y2,y4],[yz,y0,y3,yr,y2,y4],[y3c,y0,y3,y1,y2,y4],[y0,y3,yr,y2,y1d,y4],[yu,y0,y3,yr,y2,y4],[y0,y3,yr,y1,y5,y2],[yV,y0,y3,yr,y2,y4],[y2W,y0,y3,yr,y2,y4],[y0,yp,y3,yr,y2,y4],[yd,y0,y3,yr,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_22:LN true s19_T 7 s19_d_7_22:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1152 115 [0x1e12e11e20101e121e0244d51e9012e31e0d5221e70e0140e61e40e31e10e4101100112011fd30d021e00e21fd30e1fd08902e10e610e0fd08b0e7fd08be02e2,0x4eb1e10122014e420e5130130e44fd30f4e5120fd30b1131fd30e00fd0893d3011fd310031e1001e50440b31fd30c1e33131e001e3001d31e0311d31e201fd,0x311112132e00e0fd30b11bfe010e5b8e501fd30d101fd3101fd0890e210e5fd30d21e100fd312fd30c1e1bffd313bf20e1b8b801e1b8eb1e501fd08c001b8b81,0xfd30211fd307101fd08c001b8e0010010e51e10e010040fd30f0ebb8b80e010fd3110e0fd3030ef2070efb01efa20e6fd3140e2a001ef720e31fd3141e221b01,0x2e4001ef820171e2210e21091e12e70e11e60e51e20120e11e10e912e50e71020e320e910fd3150ef9070ef2040e010e0bdbd0010ed1e50e520ef901ef0301e1,0x270e11e020e61ef20070ea1ef410e71ef4021e001e021e001ef803ef10001ef500e61ef610e121120e31e6bbe7fd0f3f1e01200160020e2110e21bb0ef50221e,0x1220e0b330e1fd3163001e0220bbe81f2a11f1ef1e1e1012e0120110e0100112210e01660e7bbe20e0104001e50e5d4d400bb0ef6010ef50661e1660e0bcfd30,0x40e1fd317fd3181e0006e1001fae11f1ef1e1e101600fd2f716bbbb110e01001e10e01660e7bbe21e10e0107040fd30f0ebb8b80e010f1e0fd3190fd31a0e0fd,0x3050ef711efe10ef60fd3140e2a0e040e010e0fd3040e010ed1e50e5d5d50efe01ef000e61ef410e622b3fd31b2e71e0b3b3fd31cb32e26e612e432112e26226,0x62e312311be1e02e01446e61e12e401e322622662efc00efd110e02e8a0ef102ef210e72e5fd31d2e1a2eb42ef61bbe22bbfd31ebbe201012e6002e1fd31ffd3,0x202e13302002e202112e2fd321fd3222e3b82211b8e112212e301e02e21231e02211fd3231e02144c901e22e01301e102e001e322c91e02eff032e5fd3242eef,0xd3252e5fd31e2fd326fd327fd328fd3292e26e10102ef500ef5010ef502eb0e02d71e000242e001e5012ef700e2bbe2221e1223ea83e6011343e4fc83e521211,0x3ef80f07f073e32133c1c1213ebc1c133403ea01203ef70003e30010e020e010e03e88e10e52e20e93ef800e21e1002efb13eed8fd32ad8e502133c1c1203ebc,0x1c133403ea01203ef4123e1fd1ca32330fd32b200fd28a223efd0fd32c3e4b02203e1fd32d3e0fd32e3e6aa2ea82e84e42e732e842ed34e12e43e0c1223ecc13,0xe043e4fc93e526e03ef80f07f073e32ef903e8d4e42ef1003e2d4fd32fd4e22e2fd3302e2fd3312e33e94a2e1bbfd3322ef113e3bbfd333bbe2]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_23:List (List Nat):=[[y0,y3,yr,y2,y6t,y4],[y3c,y0,y3,yr,y2,y4],[y0,y3,yr,y5,y2],[y0,y7,y3,y1,y2O,y2,y4],[ydR,y0,y3,y1,y2,y4],[y0,yp,y3,y1,y2O,y4],[yd,y0,y3,y1,y2O,y4],[yb,y2q,y0,y3,y1,y2],[yb,yF,y0,y3,yg,y1,y2],[y0,y6u,y3,y1,y2,y4],[yb,y7,y3,yy,y1,y2,y4],[yb,y3,yy,y1,y2,y4],[yb,y1g,y7,y3,y1,y2,y4],[yb,y1g,y3,y1,y2,y4],[yb,y0,y3o,y3,y1,y2,y4],[yb,y3q,y0,y3,y1,y2,y4],[yb,y0,y7,y3,yg,y2,y4],[yb,yu,y0,y7,y3,y2,y4],[yb,y0,y7,y3,y1,y5,y2],[ydS,y0,y3,y1,y2,y4],[yb,y0,y3,y1,y3p,y2,y4],[yb,yz,y0,y3,yg,y2,y4],[yb,yz,y0,y3,y1,y5,y2],[y0,ydT,y3,y1,y2,y4],[yb,y0,yp,y3,y1,y5],[ydU,y0,y3,y1,y2,y4],[yb,y26,y3,y1,y2,y4],[yb,yB,y3,y1,y2,y4],[yb,y0,y3,y2L,y1,y2,y4],[yb,y0,y3,y1,y2,y23],[yb,yd,y0,y3,y1,y5],[y0,y3,yg,y2j,y1,y2,y4],[y0,y3,y2j,y1,y2,y4],[yb,y0,y3,yg,y1,yO,y2,y4],[yb,y3,yg,y1,yO,y2,y4],[yb,y3,y1,yO,y2,y4],[yb,yW,y3,yg,y1,y2,y4],[yb,yW,y3,y1,y2,y4],[yb,yC,y0,y3,yg,y1,y2,y4],[yb,yC,y0,y3,y1,y2,y4],[yb,y0,y3,yg,y1,y5,y2],[y0,y3,y1,y2,ydV,y4],[yb,y0,y3,y1,y2,yZ],[ydW,y0,y3,y1,y2,y4],[yb,y0,y3,y1,y2,y1L],[ydX,y0,y3,y1,y2,y4],[yb,y0,y1y,y3,y1,y2,y4],[yb,yu,y0,y3,y1,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_23:LN true s19_T 7 s19_d_7_23:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1234 71 [0x2efb13ef00d8fd334d8e32d8fd32ad8e5023e0c12203ebc1033403ea0c9e03ef90c9fd335c9e22e2fd1ca232fd3362fd3372fd28c22fd2b323e1fd3383fd3393,0x3fd32f33fd33333fd33a3fd32e33fd33433fd335ae02e900220e01012e00eb2e40030e110e92eb0e023002e612e002ef010e92efb0a0ed10ef502ef0042ef510,0xe2b00e02ef210e21e70112ed0fd2f60e02e201e3001e60e51ef51a1e301e021e001e041eefd33b1e2bee621311f0c1311f0c1e0f0c13e01e32e0f0d121f0ce11,0xe300f0d1f0cf0cfd33cf0ce3fd03f7f0c7231f0ce1382232321e17e21e12e16e11e17e201610f0d121f0ce4fd33df0ce1223302e3131e1213e01e171e201e12e,0x16e31122662e382ee32e51e72e701e12e94e22e80fd33e2e1002e30e02030e11101072e4002e00e82032e10e11e62030e11ec0e31e40e1221fd33b12332e3f0d,0xfd33ff0de102e11f0df0d22f0df0d0110e012e4112f0de01fd08afd08a2e11331e0001e22131e102e11e321fd08d1e101e32e8332e2332fd3402e3fd33cfd33d,0x2e700220fd341fd342002e202e0fd343fd344226e11e1003ef008002e10e11134001e5012e0120112012e2013eac103e2002e30e02030e020fd3452e10e31101,0x72e40012e60e720330e22e30fd3460e51102e20e01101e10e22032e80320e02e302e00e51102002e00020e32eff03ed02e04002ef000e22efb03fd32f22fd34,0x72efb0402e5fd34820e12ef1002e032e812e002efe0bbe52ed3fd3302e51e62e801e12e9fd088e22e6b02e9fd31d2e43fd3312e74ef302ed4e224fd3494e2002,0xe5f0dfd34a2e13e020d7d723302e112e40e02e704402ef203fd33202e4bd2ef1002ed0e22ef60fd31e2e43fd33322bd2e5fd3492e66e32ecfd34bfd34cfd34df,0xd34e2f6920e32fd3502bf1fd31f1f0d002e20e82e00eb2e3f6910e1200f0d02e1b8e0bffd35122fd352fd32022f0dfd33f00fd3462e202b8e72e0002e10e1b8e,0x402e00e3fd35300b8b80f692003002012110e0dce00e1dc030e11101fd3541f0d0e1220eb221e02230dce1380e22e001e8012201dcdc1e10e6120e017e00fd35,0x500dcdc0e22e50e12030020207022002e40e92e180e12ea3002e34ef302ed0e22e333fd31f3fd3213fd3502003122fd354200f0d2e1332e1b3fd320002e03322,0xfd322220d7d723302e112e1002e504402e20f0df0d002d32e50fd3532e40320e02e10fd3552ef000eb1e5012ef91328002e0020e32eb092e11e00e02e9090022,0x3fd32a002e51e6012ef600e22ef700a0ef302ef010e82ea3802e4bd2ef010e22e41e1003ef008002e10e11134001e5012e012013efb0002e11e22131e222fd32,0x32201121302e11e17112e40e01e101220140e42e1032e80320e022302e60e31102e20e5]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_24:List (List Nat):=[[y0,y3,y1,y5,y1Y,y2],[yb,y0,y3,y1,y5,y2,ya],[yb,y1D,y0,y3,y1,y5,y2],[yb,y0,y12,y3,y1,y5,y2],[yb,y9,y0,y3,y1,y5,y2],[yb,y0,y3,yv,y1,y5,y2],[yb,y0,y3,y1,y5,y2,yD],[yb,yt,y0,y3,y1,y5,y2],[yb,yG,y0,y3,y1,y5,y2],[yd,yF,y1k,y0,y1,y2,y4],[ydY,y0,y3,y1,y2,y4],[ydZ,y0,y3,y1,y2,y4],[y1k,y0,y7,y1,y2,y4],[yd,y1k,y0,y1,y2,y4],[y1k,y0,yo,y1,y2,y4],[y1k,y0,y3,yg,y1,y2,y4],[y19,y1k,y0,y3,y1,y2,y4],[y1k,y0,y3,y8,y1,y2,y4],[y1k,y0,y3,y1,y5,y2,y4],[yA,y1k,y0,y3,y1,y2,y4],[ye0,y0,y3,y1,y2,y4],[ye1,y0,y3,y1,y2,y4],[ym,y5e,y0,y3,y2,y4],[ye2,y0,y3,y1,y2,y4],[y2q,y0,y7,y3,y1,y2,y4],[y2q,y0,y3,y1,y5,y4],[yA,y2q,y0,y3,y1,y4],[y0,y3,ye3,y1,y2,y4],[yF,y0,y7,y3,yg,y2,y4],[yF,y0,y7,y3,y8,y2,y4],[ye4,y0,y3,y1,y2,y4],[y0,y3,ye5,y1,y2,y4],[ye6,y0,y3,y1,y2,y4],[yF,y0,y3,y2L,y1,y2,y4],[yd,yF,y0,y3,y1,y5,y4],[yM,yF,y3,y1,y2,y4],[y0,y3,y1,ye7,y2,y4],[yC,yF,y0,y3,y1,y2,y4],[ye8,y0,y3,y1,y2,y4],[yF,y0,y3,y1,y2,yZ],[ye9,y0,y3,y1,y2,y4],[yea,y0,y3,y1,y2,y4],[yV,yF,y3,y1,y2,y4],[yI,yF,y0,y3,y1,y2,y4],[yF,y3m,y3,y1,y2,y4],[yf,yF,y3,y1,y2,y4],[y9,yF,y0,y3,y1,y2,y4],[yF,y1E,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_24:LN true s19_T 7 s19_d_7_24:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1132 89 [0x2e200fd25202bd22022bde000fd28d22bdbdfd34000202fd3562f3cf032fd358fd32422fd34722bdbd0e1f3c30fd35930e22e00ae70e02e2fd32bfd3362bd2e2,0x22002e20122fd28e2e002e7fd35a1fd35b1fd35c0b104e10b1a2e30fd2fc002e20fd33720e02202e302fd35d0e542e1012e3fd2b42e30e520fd35e2e20fd33,0x820e02e7020e5660e120e12e3c8fd324002e1fd3252e03fd3392fd3562e2b62fd35f2e100fd34200fd360226e12e8002e2fd34822fd361fd3626600b8fd326b8,0xfd36300b803b80e0b8b80b10fd3642020fd35a00fd2b50202fd3650fd3660fd34300fd34b0e3fd3670e5d8fd327d8e00fd32dd80e0d8e50fd32c110fd2b6200,0xb10fd3610fd34cfd3680020ed20200d50300d5fd328d5e003d50e0d5d520b10fd342020e6fd35b00fd2b70fd34d0e1fd3690e1c90fd36a00c9fd329c9e00fd32,0xec90e0c9c90b1b12022fd36b0e3b8110fd2b8fd34400fd3620fd34e0e1fd3690e2660e51e30e01201e30e31e30e31e002006e10ed1e50ef511ec70ef101efa00,0xef001e770e11ef71f450e01e2fd36c1e2fd36d1e10e121f45170e1221e022f45e1fd36ef45e501e500112010016e0001012e0120e7fd36f0e0f451e1001070eb,0x10e410efc11e4001e1040ec1e80fd370011fd36c1e00ed1220e0110e01e101f45001e00e51e70e51e20e41e4001e1044001130ea1e6001e4fd36d1e00ee24e10,0xe51014e10e34e00e244a04e101204e30e010160fd3710e060fd36f0e0440ef00110e14e30e010e0220e42e10e72e90e122f450e61ef100ea1efc00ef101ef500,0xe61ef610e61eb0e21ed001ef200e1221e1220e0630e16e0011220e14e1001e5012e01201e10012200140e76ea1e201301e60e11eb0e810e84e36e5070e94e80e,0x6440e9440ef0010ef1020e26ef041e501e020e11e030e44e601e53301fd36c10e61e20e01e0001100110e41e1400130013301fd36d10e61e20e010e01e000110,0x110e010e61ef600ea1ef110e61e10e0102ef410ef31221e12246e530e14e0011220e14ef801e1012201440e64e201e13301fd36e1e1fd09040e13e00e61e40e,0x211220e86e30440066002006e1b5b506fd36f0e720e12011060e24ef300e14e20ef511e50e01020ef1010440efe1303b3040e01e10ec1e13301fd3701e20e21e,0x20e51ef600eca001ef410e31ef200e790e21ef000ef9020e010e06e50ef501e50e520efa01ef600ea1ef210e24ef800efa13026e00e01e10ec1e001e001e30e2,0x1e20e81ee01ef000ef904ef300e14e20ef412e06e00e021120ec6e1b5b506fd3710e76e40e64e20ec2e20ef31]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_25:List (List Nat):=[[yF,y0,y2i,y3,y1,y2,y4],[y1g,y0,y3,y1,y2,y4],[y0,y7,y3,y70,y1,y2,y4],[y0,y7,y3,y71,y1,y2,y4],[y0,y7,y3,yy,y1,y5,y2,y4],[yn,y0,y7,y3,yy,y1,y2,y4],[y0,y3,y70,y1,y2,y4],[y0,y3,y71,y1,y2,y4],[y0,y3,yy,y8,y2,y4],[ym,y0,y3,yy,y2,y4],[y0,y3,yy,y1,y5,y2,y4],[y0,y3,yy,y1,y2,y4,y1v],[yn,y0,y3,yy,y1,y2,y4],[yA,y0,y3,yy,y1,y2,y4],[y0,y7,y3,y72,y1,y2,y4],[y0,y7,y3,y73,y1,y2,y4],[y1g,y0,y7,y3,y1,y5,y2,y4],[y0,y3,y72,y1,y2,y4],[y0,y3,y73,y1,y2,y4],[y1g,y0,y3,y1,y5,y2,y4],[y3,y3Y,y1,y2,y4],[y5f,y0,y3,y1,y2,y4],[y5f,y3,y1,y2,y4],[y3q,y0,y3,y1,y2,y4],[yeb,y0,y3,y1,y2,y4],[y0,y7,y3,y1,y2,y74,y4],[y0,y7,y3,y1,y2,y74],[yec,y0,y7,y3,y1,y2],[yed,y0,y3,y1,y2,y4],[yee,y0,y3,y1,y2,y4],[y0,yef,y3,y1,y2,y4],[y3,y40,y1,y2,y4],[y2Z,y0,y3,y1,y2,y4],[y2Z,y3,y1,y2,y4],[yeg,y0,y3,y1,y2,y4],[y4c,y0,y3,y1,y2,y4],[y0,y2r,y3,y1,y5,y2],[yn,y0,y2r,y3,y1,y2],[y0,y7,y3,y1,yeh,y2,y4],[y0,y75,y7,y3,y1,y2,y4],[yei,y0,y3,y1,y2,y4],[y0,y75,y3,y1,y2,y4],[yH,y0,y7,y3,y2,y4],[y0,y7,y3,yg,y5,y2,y4],[yn,y0,y7,y3,yg,y2,y4],[y0,y7,y3,yej,y2,y4],[y0,y7,y3,y2a,y2,y4],[yu,y0,y7,y3,y5,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_25:LN true s19_T 7 s19_d_7_25:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1347 26 [0x20e12e202402e00e72e202e10ef001ef402e54e71e82e1112ef001e12e21e700110e41e102e301e00e61ea0e510e11e800110e41e1030e0110e21e00e21e80e,0x910033fd0f61fd3723fd33c23131330301fd3731030be3131fd37431133fd375011fd37613e0bcbc233030631e10e0107e00e610e910f66ec0ef111e10e0107e,0xea10e510c60eff11d1f12fd0f7f12e213e018e1613e0166d1d1f0c119d191101d1338e13e16e1318e1d1e5413e11e0fd377fd37836fd37931ef4081e0f551e,0x9fd2b91e2f0c1e191ef5041fd37a66fd37bb1f1df79f1df1d3e121b1e0fd37cfd37db1e13fd2ba2b1b1f0cfd33d0b10202b1f1de702b1001b1e0fd37efd37fb1,0xe1002b12b00b1004b14a031313fd377fd3783fd37a662e0662e0f562e03e26e2122310fd07702ed0440fd0770012e2100363381212126e0226e21166fd3806e0,0x1166fd3816e1110116f10fd382361e06386b12266fd0fb6e03e226e0f0c0f1002026e40220f100046e136fd3796e1266221122fd3832e5110112f20fd3842113,0xe1b122f7a2e03e02e13f0cf0c0f2002e7f20002e204403fd37b3e0661e60330010e31e1020e01101e00e61e10fd3850e11e40e51e7030e010e31e1030e0110e2,0x1e00e21e10c60e11e20e9b1030fd38610be023faf123231313e0131e10e01002280e82efa00efc01e10e01002080ec20e210440efc12e40031002fd387fd3882,0xe10e02e24aa2002e0322fd38912e54e22e6313133442e1421e5013301fd058fd0581e1013001770ec2e80e02300112e44e52e50e0130012e54e21e1012e70e52,0xe200302e14e03e50240ed1ef500e61ef610e410e020e010e0d20ef10d2e10ef60d2e00ec1ef000e41e10330e21e10330e21e80e13e101103e1010e71eff001e0,0x20e11e033001ee3e710e11e2331e13e3bee81efb03ef8001ee01e02e3112201e601efa00e41ef500e11ef810e4102001e50e81e003ef100e63ef201e5013301f,0xd060fd0601e1013001770ec2e80e023002e612e0012e70e0130012e54e21e1012e70e22e700302e14e03e50240e7fd38a00fd38b0e110e020e010e03ea0e43e9,0xe93ee0e51ef600e51ef610e620fd38a03e50e53e80b00e5b00ed3e80ef7020fd38b03ef311ed001e1020e11e00e51030e11e703e1010e1110330e71e60e11e2,0x12001e001fd38c1e20020e51101e00e51030e11e00e1330e31eaa001e101e02e3112201ea01ef600e4102001e50e81e00f1f0efd0f1ff1f0eebf0bfe0101303,0xe1d2010e0903e08e0d2f7bd2e103300fd08afd08a0e23e18e003e003d2d20fd38d00fd38e0f3f3012003020033b0b00010fd38f3efa0010e3fd38d0e6112001f,0xd390103e403fd391300990030e1f573300200336003ee0fd38e0e11efd02e21ef102e3fd3922e51e2fd102113e701fd08d0e2113ef11103e7010e13e00e13f7c,0x3012003020e01013ef000e3300]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_26:List (List Nat):=[[yn,yu,y0,y7,y3,y2,y4],[y16,y0,y7,y3,y2,y4],[y0,y7,y3,y8,y5,y2,y4],[y0,y7,y3,y8,y5,y2],[yn,y0,y7,y3,y8,y2],[y0,y7,y3,yek,y2,y4],[y0,y7,y3,yT,y2,y4],[ym,y0,y7,y3,y5,y2,y4],[yA,ym,y0,y7,y3,y2,y4],[y0,y7,y3,y1,y5,y2,ya,y4],[yf,y0,y7,y3,y1,y5,y2,y4],[yf,y0,y7,y3,y1,y2,y4],[y0,y7,y3,y1,y5,y2,y1a,y4],[y0,y3,y1,y5,y2,y1a,y4],[y0,y3,y1,y2,y1a,y4],[y1t,y0,y3,y1,y5,y2,y4],[y0,y7,y3,yv,y5,y2,y4],[yG,y0,y7,y3,y5,y2,y4],[y55,y0,y7,y3,y1,y2,y4],[yel,y0,y3,y1,y2,y4],[y1w,y0,y7,y3,y1,y2,y4],[y0,y6w,y3,y1,y2,y4],[y0,y7,y10,y1,y2,y4],[y1E,y0,y7,y3,y1,y2,y4],[y0,yem,y3,y1,y2,y4],[y0,yen,y3,y1,y2,y4],[y0,yeo,y3,y1,y2,y4],[y0,y3n,y3,y8,y2,y4],[y0,y3n,y3,y1,y5,y2,y4],[yn,y0,y3n,y3,y1,y2,y4],[yep,y0,y3,y1,y2,y4],[yeq,y0,y3,y1,y2,y4],[y3i,y0,y3,y1,y5,y2,y4],[y0,y3,y1,y3p,yer,y2,y4],[y76,y0,y3,y1,y3p,y2,y4],[y76,y0,y3,y1,y2,y4],[y0,y3,y1,yes,y2,y4],[yet,y0,y3,y1,y2,y4],[y0,y3,y1,y3r,yeu,y2,y4],[y77,y0,y3,y1,y3r,y2,y4],[y77,y0,y3,y1,y2,y4],[yev,y0,y3,y1,y2,y4],[y0,y3,y1,y3r,y5,y2],[yn,y0,y3,y1,y3r,y2],[y0,y3,yg,yew,y2,y4],[yz,y0,y3,yg,yO,y2,y4],[yW,yz,y0,y3,yg,y2,y4],[yz,y0,y3,yv,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_26:LN true s19_T 7 s19_d_7_26:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1261 100 [0xe0330010112001e003e403fd3930e22e00e33fb13020e23e00e23ef1010e03e3f583e50fd08dfd08d0e23edfd3943e1fd3773f4030160030bebe0e033aa0010,0xfd3953e303ef60010e1fd3940e7be033fd3783e1f413e50fd396fd39700fd2913edfd3983ef31bee51013e3bee033be3e0fd3793e1f423ef611efe06ef20fd39,0x96eb1e2f7d11f1ff1f01fd39a101130101fd08a0e2113010113310130011f1ff1ffd39bf1fe70110330080fd39c0e0fd39d06e00010e130e1fd39c003fd37af2,0xbf32f9f0160060be0e01013080e03001f9fe30e3bebe0e1880010116001e00380113e1003e200fd39d00fd37b3f43303e00e03e10b1fd389fd10c0e21fd39e13,0xb1b1fd39f0c4fd3a03fd3a1130fd396203322fd3a2230310332fd37c2fb220e1fd3a3fd3a4004fd3a5fd3a6fd397002e1112e1332e30112330110011022fd372,0xfd37d2e3fd10e220e52e304402202e0660030e0331303e1fd10ff3401fd3a310fd2be2b12b10fd3410e01f34e700fd3a70e110e0f34e10e1fd3980e23e10e93e,0x11ef32fd38f1e48001e4fd3951e301e220e210b01e13e1b1b12003e0010e53e00f7e30fd39efd3a40030fd3420e03ea0fd3a80e1330e6f593e00fd3a1fd3a500,0x30fd3430033b50e030fd3a73ef100100fd39400fd38d0e6fd3a92200300fd39c003fb3fd06901fd3a610fd2bf0fd3440e010130fd3a800301fd069e30e62e211,0xe13eb0e12e50e12e30e42e00e61ef600ea1ef210e32e1112e13322f7f2e01220030110033022fd374fd3802e566002e304402202e06e31ef5101e020e0101e1,0x4a001ecfd3901e70e13fd375fd38163fc76f7f66fd3aa66003033006e03616a0e1366003e0006e103060e036033006e00fd3910e0fd3930bee8002e1112e13eb,0x110223fd3832e53e00e12e304402202e0362e11ef5101e020e11e03301ef103e110e4102001e50010e71e003ea0ef21102001e50e310e31e00f110efe113ee0,0x16613ef1040013ed103e2003e10120e133023e60010130fd3ab0e433b00e230a0013eb0e71120e1110e13fd3ac3e200110030e33e3023ea0e0304003e20e51ef,0x500e61ef610e41ef600e51ef610e32e20e31012e10e72e00220e012e102e10e010120fd3ad002e00eb1e0001e30e21ef100120ed2e20e01e20e32e40e412e60e,0x72e80e02300112e44e42ed4e11e1012e70e53e8107020fd3ae0ee1003380e33efb00e510e020e010e0d20ef10d2e10ef20d2e40ea1e0001e40e11ef100120ef0,0x3e20e13e01e00e53e2110e413ec0e32e90e02238002e612e00112ef1001e1012e70e22e20e010e020e010e03ea0e43e90ed3e80e23e920e63ef000e33ef3009,0xe5b00ed3e50e23e920ea3efa02ef310ef801102e00e11e001e10e11e301e00ed2e20e92e70e21e10e53ef800e310b50ef40]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_27:List (List Nat):=[[yz,yH,y0,y3,y2,y4],[y0,y3,y8,yex,y2,y4],[yz,y0,y3,y8,y11,y2,y4],[yV,yz,y0,y3,y8,y2,y4],[yz,y16,y0,y3,y2,y4],[yz,y0,y3,y8,y5,y2],[yn,yz,y0,y3,y8,y2],[y0,y3,y1,y2,yey,y4],[yf,yz,y0,y3,y1,y2,y4],[y9,yz,y0,y1,y2,y4],[y0,y3,y1,yez,y2,y4],[yz,y0,y3,y2G,y2,y4],[yeA,y0,y3,y1,y2,y4],[yz,y1w,y0,y3,y1,y2,y4],[yz,y0,y3,y2h,y2,y4],[yeB,y0,y3,y1,y2,y4],[yz,y1E,y0,y3,y1,y2,y4],[yz,y0,y3,y2g,y2,y4],[y0,yp,y3,y2E,y2,y4],[y30,y0,yp,y3,y2,y4],[y1e,y3,y1P,y1,y2,y4],[y0,y12,y3,y1P,y1,y2,y4],[y5g,y0,y3,y1P,y1,y2,y4],[y0,yp,y3,y1P,y1,y5,y4],[y0,y3,yeC,y1,y2,y4],[y0,y3,y1P,y1,y5,y2,y4],[yn,y0,y3,y1P,y1,y2,y4],[y1b,y5h,y3,y1,y2,y4],[y1b,y0,y12,y3,y1,y2,y4],[y1b,y0,yp,y3,y1,y5,y4],[y0,y3,yeD,y1,y2,y4],[ym,y1b,y0,y3,y1,y2,y4],[y1b,y0,y3,y1,y5,y2,y4],[y1b,y0,y3,y1,y5,y4],[yA,y1b,y0,y3,y1,y4],[y0,yp,y3,y3Y,y1,y2,y4],[yp,y3,y3Y,y1,y2,y4],[y5f,yp,y3,y1,y2,y4],[yC,y0,yp,y1,y2,y4],[y3q,y0,yp,y3,y1,y4],[y0,y3o,y3,y3v,y2,y4],[y0,y1y,yp,y1,y2,y4],[y78,y2F,y0,y3,y2,y4],[yeE,y0,y3,y1,y2,y4],[y0,y3,yeF,y1,y2,y4],[yu,y2F,y0,y3,y2,y4],[y0,yp,y3,y4e,y1,y2,y4],[y9,y0,yp,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_27:LN true s19_T 7 s19_d_7_27:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 892 114 [0xe980ed10e9d2e10ef403ea0ea3ef700ef00130e0110e01330e21e001e20e01e3010ec3e10e23e1110e6330e03e103e0110e2110ef003ef700e23e50ef20330e,0x13e50e33e50e53e70e33ec0ef40330e13efb1001020eb3efe090efb02032e10e12e30e02030e820e0202e40e1220e52e10e1fd3af080e1b3fd3b0b3fd3b1b30e,0x2fd3b20ebfd3ad0efb12e20e31020ee103ef410ea330e13eb002e20ea10efe010e020e010e03ef000e43e90ef003ed0e1230e12e302e40e32e20ee2e10e3330e,0x13eb003e90e610ef9010e020e010e03ef000e42e20ef103ec0e82330e02e0023002202e40e32e20e82e20e02e10e73e80e22e20ed10efb010fd3b3022f1c2ef4,0xef5010ef022ef600e52e80e42e1fd3b42e00fd3b30e81e50eff012e30e220240e52e30ea11202fd3b502fd3b60e52e10e12e10ed2e30e02e240010e32e30e0,0x20e920d40e21e10e01020e910e310ba0e910ef412e10e012ef200e41012040e42240e220a0ed112e302fd3b50e1110e12fd3b70e52e10e22e40e92040e522fd3,0xb42ef500ef1120fd3b62e20e912e10e22fd3b80e5220e12e40e82e00e12e20e02e00e420e320e02e00e020e12e301020eb20e110440ef023fd3b90e12e01e70e,0x41e63380e51e1001001e20e22e20e320c42e10e12e1440e32e00220e012e102e80fd3b8002e20ed20e0220024e16e4c424ec6e00e0304e63e10266fd3ba6e40e,0x23003002ef604e62e44e62e00e02ea0e41e1030e01e70e610e11e20120e011002e00e11e30ef0033001e003e3fd3bb3e280e81e70ef412ef700ef502eb0e723e,0x470e73ec0ef2270e41eb0e21ea01e40ef2010fd3bb0e11e50e72200fd3bc0efd01e10e13e70e31070e710ef91fd3bc002e20220ef401e10ef402ea0e380ed1e2,0xe220eff02e301020e480e520e110ba0e08e00efe12e80e82ef7101e80e210e11e20120e71e30ed2fd3bdb3200b5e40e3b5e30e5fd3b80efa1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_28:List (List Nat):=[[y0,y12,y3,y1,y2,y5i],[y2s,y0,y12,y3,y1,y2],[y0,y12,y3,y4e,y1,y2,y4],[y3Z,y0,y12,y3,y1,y2,y4],[y3Z,y0,y3,y1,y2,y4],[y9,y0,y12,y1,y2,y4],[y2o,y0,y12,y3,y1,y4],[y2s,y0,y3,y1,y2,y4],[y0,yp,y3,y1,y5,y5i],[y0,yeG,yp,y3,y1,y2,y4],[y0,yp,y10,y1,y2,y4],[y5g,y2s,y0,y3,y1,y2],[y2s,y0,yp,y3,y1,y5],[yeH,y0,y3,y1,y2,y4],[y2s,y0,y3,y1,y5,y2],[yn,y2s,y0,y3,y1,y2],[y0,yp,y3,y1,yO,y2,y4],[y0,yp,y3,y1,y11,y2,y4],[y0,y3,y1,y6y,y2,y4],[yeI,y0,y3,y1,y2,y4],[y0,yp,y3,y8,y1,y5],[y5j,y0,yp,y3,y1,y2,y4],[y0,y79,y3,y1,y2,y4],[yeJ,y0,y3,y1,y2,y4],[y0,yp,y3,y1,y24,y4],[y0,yeK,y3,y1,y2,y4],[y0,yeL,y3,y1,y2,y4],[y0,yp,y3,y1,y2M,y4],[yQ,y0,yp,y3,y1,y5],[y0,y1R,yp,y3,y1,y2,y4],[y0,y3,yeM,y1,y2,y4],[y0,y7a,y3,y1,y2,y4],[y0,yp,y3,y1,y2,ya,y4],[y0,yp,y3,y1,y5,ya,y4],[yf,y0,yp,y3,y1,y5,y4],[y9,y0,yp,y1,y5,y4],[y0,y4a,yp,y3,y1,y2,y4],[y0,yp,y3,yeN,y1,y4],[y0,yeO,y3,y1,y2,y4],[y0,y26,y3,y8,y1,y2,y4],[yQ,y0,y26,y3,y1,y2,y4],[yB,y0,y3,y1,yeP,y2,y4],[yeQ,yB,y0,y3,y1,y2,y4],[yeR,y0,y3,y1,y2,y4],[yB,y0,y3,y8,y1,y2,y4],[ym,yB,y0,y3,y1,y2,y4],[yB,y0,y3,y1,y5,y4],[yeS,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_28:LN true s19_T 7 s19_d_7_28:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 946 65 [0xe12ee020e7fd3be0eff070ed2ea020ef4020e0c0c00e6c00220e5c0e10eb2012e20eb2200220e42fd3bf0e82e80e023002e612e002e50e02e902ed0e5b3b6b3,0xb6b6b5e00edfd3bf0efa170ed6ea060ef4010e02e90ed2ef010eb2ef900ef70220ef001e60e41e1020e01e50e61e40e1110e3fd3b50e026e10eb670ef9060ef8,0xfd3be0e320ef502efa10e82ef700ef102e909002238002e612e002ef3002ed0e22ef400e270e92efa00e3220ef5020e92e90e42ef90110301e30e21e300220e,0x1e2012e00e11e30ee1e10301e40e11e20e11e20120e31e30ed2ef120ef01fd3c00e510e02003ea0e43e90ef213e720e330e33e2fd3c03e90e33e90ef401021e,0x1001e60e51e3001e40e1110e6102001e50e7bb0efc12ef000ef301e50ef41401e50e7bb0e7a0ed10ef802efe00ef22102003e90e33ea0ef113eb0e33e880ed10,0xef6020e83e70e23e70e33e60ef101e20e21e1020e01e60e01020e31e40e1110e11e10e0102ef610ef61102001e50e7f1f0efe11e701e201101e40e11e20120e1,0x11001e70e310e310e240c0c00e120e3200bd0010e5660e110e0c0e30e62e00e12e50022402e20e020e22e00e12e10e0220e12002e10e3220e020e3bcb6bcb60e,0x8b5b50e1b5b50e1fd3ba0eafd3480eff01e00e110e11e1020e01e50e4102e10e7110e52ef900e410efa0107e00e01e50e310e51e002e10ef811e6321e23e01fd,0x8801e1001e1321e4013301401e23fd3c13e71e03e41e23e11e20101e13e41e5316e21e1013301403e013e101e02e3121301e004e11e0221e02e113e012e11fd,0x3c21e12e2442e14e31e02e13e02e834e3112e112e54e12e23e0442e134eab00e010e0440ef002e20e920efa03e643fd3c32323e140e03e404e13313fd3c42321,0x3443e1443ea1144134fd3c54e214fd3c601e02e011fd3c71e021e422cf13e001e541801e004e11e2fd25813141e24e86e4fd3c86ef40fd25966fd3c96e7fd349,0x6ecfd3cafd3cbfd3ccfd3cd6fd3c56e22ed011231e12e44e42e632ef6031312e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_29:List (List Nat):=[[yeT,y0,y3,y1,y2,y4],[y0,y3,y1,y2,y23,yeU,y4],[y7b,y0,y3,y1,y2,y23,y4],[y7b,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y2,y23],[yQ,y0,y3,y1,y2,y23],[y0,y3,y1,y6z,y2,y4],[yd,y0,y3,y1,y11,y2,y4],[yd,yI,y0,y1,y2,y4],[yd,y0,y3,y8,y1,y5,y4],[yd,y0,y3,y8,y1,y5],[y0,y3,y1,y2,yeV,y4],[yd,y5j,y0,y3,y1,y2,y4],[yd,y0,y3l,y1,y2,y4],[yd,y0,y3,y1,y24,y4],[yeW,y0,y3,y1,y2,y4],[yd,y0,y7c,y3,y1,y2,y4],[yd,y0,y3,y1,y2M,y4],[yQ,yd,y0,y3,y1,y5],[y4U,y0,y3,y1,y2,y4],[yd,y0,y1R,y3,y1,y2,y4],[yd,ym,y0,y3,y1,y5,y4],[y0,y3,y1,y5,y4s,y4],[yd,y1f,y0,y3,y1,y5,y4],[yd,y0,y3,y1,y5,ya,y4],[yf,yd,y0,y3,y1,y5,y4],[yd,y1D,y0,y3,y1,y5,y4],[yd,y0,y3,yv,y1,y5,y4],[yd,y0,y3,y1,y5,yD,y4],[yd,yt,y0,y3,y1,y5,y4],[yd,yG,y0,y3,y1,y5,y4],[y1q,y3,y1r,y1,y2,y4],[y0,y2r,y3,y1r,y1,y2,y4],[y0,y12,y3,y1r,y1,y2,y4],[y5k,y0,y3,y1r,y1,y2,y4],[y0,yo,y3,yeX,y1,y2,y4],[y0,yo,y3,y1r,y1,y5,y2],[y0,y3,yeY,y1,y2,y4],[y0,y3,y1r,yg,y1,y2,y4],[y19,y0,y3,y1r,y1,y2,y4],[y0,y3,y1r,y8,y1,y2,y4],[y0,y3,y1r,y1,y5,y2,y4],[yA,y0,y3,y1r,y1,y2,y4],[y0,yo,y3,y7d,y1,y2,y4],[yM,y5l,y3,y1,y2,y4],[yM,y0,y2r,y3,y1,y2,y4],[y5m,yM,y0,y3,y1,y2,y4],[yM,y0,y12,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_29:LN true s19_T 7 s19_d_7_29:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1377 7 [0xe010e020e010e0d20ef10d2e10ea8e00efb020e52001c0e50ef20660e02e10e12e80e42010e12e00e1220e22002e20ee2e80e023002e612e002ee02ed0e53e5,0x20e33e20e63efb0090ef5020e23ed03e90efe03e81323e30fd091fd09103eff143e000fd3ce0e03e01e031fd3c4001e12121e331fd3cf1104401e43001e101e4,0x1200120fd3d03e280e133fd3c13ef1003efa00fd092fd0920e73fd3d1fd3d23e340e033fd3ce33b0030030a3e1fd3d020030bbbb0020b533fd3d13e90e83e6f,0xd3c53e7b003e3fd3d33e52033fd2043e00fd3d4fd3d5003e3fd3d23edb0020e0fd3d60331e501306611661101661e101330e1bbe50e13300330e030030e03300,0x110e36e1001e06e31e56e0001e30440e01e62200330e01601e06e3116631bbe200330e0331106e101e5013001661e100113010013e4bbe83411660e0330e031e,0x6e101e5016001661e10011bb01001660e2300300b00e02020e010e03ef800e23e90efa01e12020e33040e3110e11e2001fd3d71e020eb1e00e13e240e03e84,0x3ec06e03ef50b00e023e823e8fd3d83e240e03e36e30030fd3d9603e9fd3da21e1bf2f1fe5330e1330011330e1cfe1001e5013001fd09301f1fea0e2300300fd,0x3db0e0cf1e2fd0941fd3c72121e3fd0941fd3dc001e30440e41e60fd3dd11220012001e0fd3defd094fd094cf0fd3db20b004400660030a0fd3de02022f9f0e5,0x30fd25b0bbf9fe30e56efc10e16e2fd3d36e2b0ea22fd3df2e20e02e60e4fd3e020e12e20e34bdbd4fd3c9006e32bdfd3e1fd3c8bd424c0c0002020e020fd2fb,0x2011c0e3fd3e2fd3e33030fd3d4fd3d92e1bde12e342e042e3b5b522fd3e420032bd2e06e0202e140026242e10e02202e102e1fd3e5fd3e6fd3d56226e200660,0x200bd002b5b50f15fd3e70e52202002e00f150e33fd3ca3e1fd3e830e03e0fd3e93fd3ea20fd3eb0fd3e200fd34b020b533fd3ec3e70e0fd3ed0e5f23fd3cbf,0x2300f23f230200f23f230300fd3e5200fd3ee0fd34c11f340fd3ef0020b50f340e5fd3d60e5b00e03e4fd3cc3e20e03e00303e40e020e030fd3e300fd34d3e40,0xe0330e0cf0fd3f0cffd3cdcf0cf0e0300fd3f102022fd0690e330fd3e60fd34efd069e30e76e1fd3f2660ea1e50eff01e106e30e41fd3f301fd3f40e51e50ea1,0x20e06e10e460220e56e10eb1e00260226fd3f50e52e00e42e10ec1e30e41010e11e20120e011003ea00110e9206e10e46006e020e110e36e30e060e960d90e01,0xe10e01020e510e710bb0e510ef811e6060e41e8001e10fd3f60ef901e20e01e101220e0110e81e30e11e50e91e606e00e010e11e60fd3f301e0001e10c10e511,0x30ef406e10e2120e340e0206e90e41012e30e160b00e22e10ed1e0026e20e1110e16fd3f70e52e00e32e002e30e52e800120e520e13e103660e0110e060e03ec,0x220e230660e766fd3f26ef500ef511e06e20e910fd3f82020660e46e00e86fd3f46e10e01e0fd3f91e00e41e50e51e10e520fd3f52e20eb12200220e42fd3f,0xa0e52e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_30:List (List Nat):=[[yM,y0,yo,y3,y1,y5,y2],[yM,y0,y3,y1,yeZ,y2,y4],[yM,y0,y3,y7d,y1,y2,y4],[y0,y3,yf0,y1,y2,y4],[yM,y0,y3,yg,y1,y2,y4],[yu,yM,y0,y3,y1,y2,y4],[yM,y0,y3,y8,y1,y2,y4],[ym,yM,y0,y3,y1,y2,y4],[yM,y0,y3,y1,y5,y2,y4],[yM,y0,y3,y1,y5,y2],[yn,yM,y0,y3,y1,y2],[y0,yo,y3,y40,y1,y2,y4],[yo,y3,y40,y1,y2,y4],[y2Z,yo,y3,y1,y2,y4],[yI,y0,yo,y1,y2,y4],[y0,y2r,y3,y7e,y2,y4],[y0,yf1,yo,y3,y1,y2,y4],[y0,y1i,yo,y1,y2,y4],[y5m,y34,y0,y3,y2,y4],[yf2,y0,y3,y1,y2,y4],[y0,y3,yf3,y1,y2,y4],[ym,y34,y0,y3,y2,y4],[y34,y0,y3,y1,y5,y2],[yn,y34,y0,y3,y1,y2],[y0,yo,y3,y4e,y1,y2,y4],[y9,y0,yo,y1,y2,y4],[y0,y12,y3,y1,y5n,y4],[y0,yo,y3,y1,y5,y5n],[y0,y7f,yo,y3,y1,y2,y4],[y7f,yo,y3,y1,y2,y4],[yf4,yo,y3,y1,y2,y4],[y0,y2i,yo,y1,y2,y4],[y5k,y2o,y0,y3,y1,y4],[y2o,y0,yo,y3,y1,y5],[yf5,y0,y3,y1,y2,y4],[y2o,y0,y3,y1,y5,y4],[yA,y2o,y0,y3,y1,y4],[y0,yo,y3,y1,yO,y2,y4],[y0,y3,y1,yf6,y2,y4],[y7g,y0,y3,y1,y2,y4],[y3u,y0,yo,y3,y1,y2,y4],[y0,y5o,y3,y1,y2,y4],[yf7,y0,y3,y1,y2,y4],[y0,yo,y3,y1,y2,yZ],[y0,y3,yf8,y1,y2,y4],[y0,yf9,y3,y1,y2,y4],[y0,yo,y3,y1,y2,y1L],[y0,y2w,yo,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_30:LN true s19_T 7 s19_d_7_30:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 901 123 [0x2e002e20e82260e12200220e422020e42e6006e00e020e11e12e302030e51e301e00e110e21e0fd3fb1e12e20eb2e2002e002e51202e1002e202e302e904e022,0x442eff10efe02e50fd3fc2e10e42030e52e10fd3fd2e10e412e30ed230e12e30e01e12201fd3fe1e00e41e62030e51e10e11e20e24116e2012020e54030e2110,0xe146e00fd3ff2020e24400110e016e30ed4fd4000e1220e01e001e12201fd3f91e00e41e64080e51e10010e11e20e22e20e320bd2e10e32240e0202e100220e2,0x1220e22e50e010220fd3fa002e20eb22040e12e8302bd2ef100e02e30022fd2922eafd4012e40e64ef602ec302ea0e02ef100e01e10fd3f80e01e70e610e11e2,0x120e71e30ef00fd0600e01e00fd3f80ef101e50e210ef016ef700ef9020ef1063b33003070eb30e4fd3f30ef221e50e76600fd4020ef211e60e41e1020e01e5,0xe61e20e3110e11e10e1fd3f90ec1070eb10ef31fd4020e360ef501e10ef402e90ef301e20ef513e2001020e7330e4103efb00eff060e810040eb1e10ef3020e,0x23e70e73e50e53ef900ef8020e23ef610e01e80e210e11e20120e71e30ed6b6b3600b5e40e7b5e30e1fd3fa0efe12e20ea60e4fd4030eff0202e20e86e60ef70,0x660ed1e1022001e50e81e1022001e50e61e20e3110e4102001e50e7ba0efa010ef406ef700ef9020ef102e20ee2070eb20ef31fd4030e560ef502e20ef606ed0,0xe56ef000efa02e80e023002e64ef000024e12ed0e24e20e240e26e5070e96efa00e3660ef7060e920e26ef1101e10fd3fd01e30e21e20e11e20160e31e30ed6e,0xff10ef6110e0200d20ef10d2e10efb11022011001e60e51e102e10e21e20e3110e4102001e50e7ba0efb010ef0020e010e040e010ef80a001e50ef0010ef2010,0x2001e50e7ba0ef3090ec10ef102e30e210ea6ef200ef41102002e20eaba0efd1202e20eaba0ed80eb10ef401e20e21e1060e01e50e5106001e20e3110e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_31:List (List Nat):=[[y0,y3,yfa,y1,y2,y4],[y0,yfb,y3,y1,y2,y4],[y0,y1y,yo,y1,y2,y4],[y0,yo,y3,y1,y11,y2,y4],[y0,y1R,yo,y3,y1,y2,y4],[y0,yo,y3,y1,y2,ya,y4],[y0,yo,y3,y1,y5,y2,ya],[yf,y0,yo,y3,y1,y5,y2],[y9,y0,yo,y1,y5,y2],[y0,yo,y3,yfc,y1,y2],[y0,y4d,yo,y3,y1,y2,y4],[yfd,y0,y3,y1,y2,y4],[y0,y2A,y3,yg,y1,y2,y4],[y19,y0,y2A,y3,y1,y2,y4],[y1p,y0,y3,y1,yfe,y2,y4],[yff,y1p,y0,y3,y1,y2,y4],[yfg,y0,y3,y1,y2,y4],[y1p,y0,y3,yg,y1,y2,y4],[yu,y1p,y0,y3,y1,y2,y4],[y1p,y0,y3,y1,y5,y2],[yfh,y0,y3,y1,y2,y4],[yfi,y0,y3,y1,y2,y4],[y0,y3,y1n,y1,y5,y2],[y0,y3,y1,y2N,y2,yfj,y4],[y7h,y0,y3,y1,y2N,y2,y4],[y7h,y0,y3,y1,y2,y4],[y0,y3,yg,y3j,y1,y2,y4],[y0,y3,y3j,y1,y2,y4],[yl,y0,y3,yg,y1,yO,y2,y4],[yl,y0,y3,y1,yO,y2,y4],[yl,yW,y0,y3,yg,y1,y2,y4],[yl,yC,y0,yg,y1,y2,y4],[yl,yC,y0,y1,y2,y4],[yl,y0,y3,yg,y1,y5,y2],[y0,y3,y1,y2,yfk,y4],[yl,y3u,y0,y3,y1,y2,y4],[yl,y0,y3,y1,y2,yZ],[yfl,y0,y3,y1,y2,y4],[yl,y0,y7i,y3,y1,y2,y4],[yl,y0,y3,y1,y2,y1L],[yfm,y0,y3,y1,y2,y4],[yl,y0,y2w,y3,y1,y2,y4],[yl,yu,y0,y3,y1,y5,y2],[y0,y3,y1,y5,yfn,y2],[yl,y1f,y0,y3,y1,y5,y2],[yl,y0,y3,y1,y5,y2,ya],[yl,yf,y0,y3,y1,y5,y2],[yl,y1D,y0,y3,y1,y5,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_31:LN true s19_T 7 s19_d_7_31:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1356 14 [0x1e10e01020ee103ef010ef60107020fd404001e50e73ef100ef901e10e1fd3fe0ec10a0eb10ef111e10fd3ff01e40e11e20e11e20120e31e30ef101e301e0001,0xe1020e01e50e510e01e20e3110e61e701e201101e20e51e2012e01e30eb10e310e220c0c00e120e160e1c40e110e92e00e1c0e20e620e36e3002e002e20e020e,0x22260e120220e0220e122020e12e30220e020e1c8b6c8b6e00e6b5b50e1b5b50e1fd4010eafd2c10efe02ee0220eb10efa01e102e60e11e1022001e600106e50,0xe7110e41e0020e01e006e10ed1e50010eff01e6fd405411b801e1001e1fd40641e4012001301e2fd407fd4081e02211b8e11121e22e11e20101e121e0244d5e0,0x1e02e21e1012e5112e9121302e11e9221fd4091e12e0442e14e1221e02eb114e2112e112e53312e14e12ef100ef002efd00ec2e7fd40afd40b2e100200302233,0x22003302e1fd40cfd40d2e1b8b82e511b8e112212e212301e02e912144c9e001e402e11e32e01e02ee322fd40e2ef50fd40f2ef50b6fd410fd411b62e24e51e0,0x2e301122382e812e00112e832ef6031312e30e010e020e010e03ea0e43e90e23ef600e23e523e0fd2083e00fd412fd41300fd2953efd0fd4143e4b03e3fd4153,0xe5aa0e020e340e11c0e50e8220e74e10e12e80e02010e12240e5220e22e50ec2e80e023002e612e002ef010e6fd416fd4170212103e7b8b80ef80d2e1bf2b61b,0x62bf1300303300b8e0d2ef40330e133003e10e133b8e20e5fd41800b8b81fd40c0fd416dc0b811fd419001fd41a221e1dc1fd40d001e14141e3dc1fd41b02201,0xe5001dc1e101e401200140fd41cdcdcfd41ddc2fd40520fd417401b80e02fd41e0e2fd407d3e40e33e163303e1fd41afd41e3e30e6d3e0380e1d3d3fd408d3e5,0x30033003e0b33b33e60033d3d330300303300d3e10e5fd41f00d3d3220e0b80fd41840a0e022003e0fd41c2003e1b533fd41f3e70ea1e5012e111221101201e1,0x1220e1bae1011ba010e13300330e52200220bae81e52e31e52e0001e102e81e22e002101e2201e02e11e1220e0330e133002e1001e8012e01201e10122011ba,0x10e6a0040020e010e0bae20ef802e20ef111e12e00e32e00e71e4001fd4201e060eb1e00022d5e020e033003302e102e500302e1bfbf03e5022ba010e6a0040,0x321e13ef9001134001e5013301c9c913e7013ee1e14141e3fd0951fd421001e102201e3001e5012010fd4221144001e03303e30220e122003e003020223e00e4,0x3e40e52efc10e123e7aea44fd4234e00e022002e60e4fd42420e12e20e12c4c42fd40f00c4fd412c424242e24c4fd425fd40ec0c000202040fd29640e011c0e3,0xfd426fd42730304e10c4e124e124e1224e02004fd4134242e70032c02242e040220e0220224402e1fd428fd429442e20e12200400c0002b5b50f15fd42a0e544,0x2004110f150e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_32:List (List Nat):=[[yl,y0,y3,yv,y1,y5,y2],[yl,y0,y3,y1,y5,y2,yD],[yl,yt,y0,y3,y1,y5,y2],[yl,yG,y0,y3,y1,y5,y2],[yW,y0,y3,y1,yO,y2,y4],[yC,y0,y3,y1,yO,y2,y4],[y0,y3k,y3,yg,y1,y2,y4],[y0,y3,y1,yO,y2,y4,y2U],[yH,y0,y3,y1,yO,y2,y4],[y6F,y0,y3,yg,y1,yO,y2,y4],[y0,y3k,y3,y1,y2,y4],[y0,y3,y1,yfo,y2,y4],[y0,y3,y1,yO,y5,y2,y4],[yn,y0,y3,y1,yO,y2,y4],[y0,y42,y3,yg,y1,y2,y4],[yW,y0,y3,yg,y1,y2,y4,y6G],[yW,yC,y0,y3,y1,y2,y4],[yW,yH,y0,y3,y1,y2,y4],[y0,y42,y3,y1,y2,y4],[y0,y3,y1,yfp,y2,y4],[yW,y0,y3,y1,y5,y2,y4],[yC,y0,y3,y1,y2,y4,y2U],[yC,yH,y0,y3,y1,y2,y4],[y3P,yC,y0,y3,y1,y2,y4],[y4E,yC,y0,y3,y1,y2,y4],[y5M,y0,y3,y1,y2,y4],[y7g,yC,y0,y3,y1,y2,y4],[yfq,yC,y0,y3,y1,y2,y4],[y0,y3,y1,yfr,y2,y4],[yC,y0,y3,y1,y5,y2,y4],[yn,yC,y0,y3,y1,y2,y4],[y3,y1,y13,y2,y4],[y2k,y0,y3,y1,y2,y4],[y2k,y3,y1,y2,y4],[yP,y0,y3,y1,y2,y4],[yP,y0,y1,y2,y4],[y16,y0,y3,y1,y2,y4],[yH,y0,y3,y1,y2,y4],[y0,y4V,y3,yg,y1,y2,y4],[y41,y0,y3,yg,y1,y2,y4],[y0,y2l,y3,yg,y1,y2,y4],[yH,y0,y4V,y3,y1,y2,y4],[yH,y41,y0,y3,y1,y2,y4],[y41,y0,y3,y1,y2,y4],[yH,y0,y2l,y3,y1,y2,y4],[y0,y2l,y3,y1,y2,y4],[yH,y0,y3,y1,y5,y2],[yn,yH,y0,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_32:LN true s19_T 7 s19_d_7_32:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1407 54 [0xb8b6e2fd42b0033003e0fd42c3fd42d20fd42e0fd426003e1b533fd42f3e70e0c90e3d8fd410d80e0d80fd4153300d8e50fd4140fd4280fd2c2200fd430110f3,0x4e20ed3e000202d5fd411d50e03e2003e00303e40e2fd427003e50e23e0c9b6e0003300c9c90fd43102022fd0690e3b80fd4290fd2c3fd069e30e61e50e11e00,0xdcdc01e30e012eb1012201401e23e712e11e03e403dc011331e2001fd3541e1fd4321e13e1fd41a3e501d301e001eb001e12e21e1012001b801e23fd4323e0b7,0x1e03e3bcbcfd43311213e30e4120e0bc3de301dc0ef10dce10e01012020ea1e002fd434011fd4350e5110e1f69b80e33e30e180fd4333f91330ecfd4360b80e3,0xf6920030e014dcfd436dc01e27e01ef1101e021e001e041e9dd1eafd4372bc21e50e0107e00e610e910fd4380efb13e3010120fd4390e0b1e20fd355fd4372b1,0x201fd43a10cd0fd41c0ea101b1040e4b1040e2b10a0e910e02011fd43b0e0110080e1110e1f10fd43c0e13e30e120dcbc2f1020dc0ebdce30e012e0012e8002e,0x11e23e502b802e23fd43d3e544fd43e1221de020e02004fd43f010fd30d02e23e21e0002e03322fd43d2003e20d3d3023e012e0002e503402233223e0fd30e23,0xe2fd41e330e0fd30d0b82020e2f4433fd43e30e5fd43f0b8b80e21fd4401022011fd4410e73e10e180e42e581e02ef5031e12e802e042ef0031312e60e310020,0x80e820e610440e64e00efe02e20e320c42e10e22240e22e002e00010fd4422e302e002e80ed43de3e803e00e41013040e03bc0120e713ef10003e1040e0f443f,0x913e50e43e00e21120013303fd4433e8fca3380eb1e02e1fd43d2003e20d3d303e012e03e7b3343e223e2b3e021e1fd4321e22200d3d301e13eab33b33e21e03,0xe0b32ea82e001123e94e92eb3ef70034011203fd4433e7b33b33eb0e13b3b30e721120e02003e443b33e803e4b3b33e1d33ea1020ee1003380e830eff023b120,0xe63e10bb0e333b00e230a03fd177012003020e010330fd4440e13e20fd41f0ef203e203d701120e010e03300d7d70030e123f1020eb30403bc020e330d30e31e,0x5013301dc01e10e613001770e42e80e023002e612e002e80e023002e64e22ed0e52e200302e14e03e50240ea323e013ef4003e04003fb43e2fd1783e50d3d303,0xee03e0d30ebfd4453fd4463e603d30300303300d3d30ed10e020e010e03ea0e43e90e23ef600e510e020e010e0d20ef10d2e10ea8e00efb01e10fd4400e01e20,0x1e10b80e81030e31e20eb2e50b82e10e42030e620fd4342e2002e40e921210fd435fd4410e3d2e0fd096e00ed33d2d20fd4430330ef40bfe02011bfe20e7fd4,0x4733bfe30e0bf0b80e2bf0e3bf10e0bfbf0e022bfe20e5bf33fd44830e1bfbf80e7bf0e52e90a00223002e612e002ee02ed0e22e20bf0bfe010e030eabfb6b6b,0xfbf0ead2d20e3b32b61b62b31d2e1300303300fd096fd0960e1330e133003e10e133d2ea03d2e10e5fd44900fd44a0e320e2fd4490e770e9fb533fd17a30e8cf,0xcf0fd38d0e9cfcf0ef6120e2fd44a0e9fb633fd17b30e5fd38e0e9]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_33:List (List Nat):=[[y0,y3,yg,y1,y2,ya,y4],[yf,y0,y3,yg,y1,y2,y4],[y9,y0,y3,yg,y1,y2,y4],[y0,y4a,y3,yg,y1,y2,y4],[y1w,y0,y3,yg,y1,y2,y4],[y0,y10,y3,yg,y1,y2,y4],[yfs,y0,y3,y1,y2,y4],[yft,y0,y3,y1,y2,y4],[yfu,y0,y3,y1,y2,y4],[y0,yfv,y3,y1,y2,y4],[yfw,y0,y3,y1,y2,y4],[y0,y5o,y2v,y3,y1,y2,y4],[yfx,y0,y2v,y3,y1,y2,y4],[yfy,y0,y3,y1,y2,y4],[y0,y3,y1,y2,yZ,y7j,y4],[y5p,y0,y3,y1,y2,yZ,y4],[y5p,y0,y3,y1,y2,y4],[y5q,y0,y3,y1,y2,yZ,y4],[y5q,y0,y3,y1,y2,y4],[y6Y,y0,y3,y1,y2,yZ],[y0,y3,y1,y2,yZ,y7j],[y5p,y0,y3,y1,y2,yZ],[yfz,y0,y3,y1,y2,yZ],[y0,y5o,y3,y1,y2,yZ],[y5q,y0,y3,y1,y2,yZ],[y6D,y0,y3,y1,y2,y4],[y0,yfA,y3,y1,y2,y4],[yfB,y0,y3,y1,y2,y4],[yfC,y0,y3,y1,y2,y4],[yfD,y0,y3,y1,y2,y4],[yfE,y0,y3,y1,y2,y4],[y0,y3,y1,y2,y1L,yfF,y4],[y7k,y0,y3,y1,y2,y1L,y4],[y7k,y0,y3,y1,y2,y4],[y3Q,y0,y3,y1,y2,y1L,y4],[y3Q,y0,y3,y1,y2,y4],[yfG,y0,y3,y1,y2,y4],[y0,y6E,y3,y1,y2,y4],[y0,y2w,y3,y1,y5,y2,y4],[yn,y0,y2w,y3,y1,y2,y4],[yfH,y0,y3,y1,y2,y4],[yfI,y0,y3,y1,y2,y4],[y49,y0,y3,y1,y5,y2,y4],[yfJ,y0,y3,y1,y2,y4],[yfK,y0,y3,y1,y2,y4],[y0,y1y,y3,y1,y5,y2,y4],[yn,y0,y1y,y3,y1,y2,y4],[y0,y3,y1,y2a,yfL,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_33:LN true s19_T 7 s19_d_7_33:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1124 127 [0x1e40fd4420e21e201eb0e51e201ce0ef0010e310e12e5012e10eb2e10fd4392e10e42e40e721120e2b601bb0bb0e03e10e9fd11d33fd43a20020b533fd4443e2,0xef201e00e1101e2001e1040eb103001e20eb2e5012e10e42e20e32e40e02e40e921213fd17c3fd43b2030e3601b30fd44b0e03e10ec23e0033fd3913e20ec1e,0x791eb2e301221101ef612e301ef600e51ef410e11e27e11eb01e02e3112201ef812ef710ef811ef402e54e71eff02eb01401ba0ef201e00e5110e11e10e31e10,0x2ea1e1012201e62ef800ed1ef410e41e4001efb00e71b00e212e00e01e102e90e020d8d80e01e62e10e2110e21220e012e30ef302e90e02238002e712e1091e5,0x12e601e1012e70e22e31120e71e6bae301200120e1110e21ba0ef30221e1220e0330e133002e10e11e0bae31e5012e01201e101220011ba010e7bae2002e90e,0xd1e50e210efd01eb01ef910e31fd3141e221b012ee0900223fd32a002e51e6012e501e1012e70e22e2001ef200e51ef000efa0102001e50e7ba0efa010ef1022,0x1e1220e0330e133002e1001e8012e01201e10122001e10e7bae21ef2001e02e3112201ef7001e5fd4201e60e4102efe00ef812e930e12e802e040012ef300101,0x2e70e810e020e010e0440ef002e20e820efc02e80e023e94e72e00e010012e53efa010e02e90ed2ef010ec20e52001bf0fd44c2bf20bfe80e7bde102e10e12e9,0xe02080e12010e12e00e3220e22002e20ee2e90a00223002e612e002e30e02e702ed0e52b6bf20e72e4bae1fd11efd05f0bfbf0020e2220e2ba0ec22b61bf122,0xe0330e133002e10e122bae12f5c22fd05ffd05f200302e1bfbf0330e02e2002ba0eb1ef2001e021e001e041ef813e10e0102001e50e310e31e00fd44d0efd0f,0xd4220ef40120e033023e6001013040e43340e230a0013e90e61120e1110e13fd44e3e200110030e823ea0e0304003e20e11ef402e301221101ef802e71e12e30,0x1ef600e51ef610e32e20e31012e10e22240e22e00e112e102e90eb2001ef402e54e71e82e1112ef001e12e10e01ef600e51ef610e12b123f813012003020e610,0x13e10e233b00e23e00e313e303e0003e70e330e01120e1110e13e403fd44f300110030e12f1023bc3020eb3e00e53e10e11e0001e40e01ef200120e710330e3]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_34:List (List Nat):=[[y7l,y0,y3,y1,y2a,y2,y4],[y7l,y0,y3,y1,y2,y4],[yfM,y0,y3,y1,y2,y4],[y0,y3,y1,y2a,y5,y2],[yn,y0,y3,y1,y2a,y2],[yf,yu,y0,y3,y1,y2,y4],[y9,yu,y0,y3,y1,y2,y4],[yt,yu,y0,y3,y2,y4],[yu,y1w,y0,y3,y1,y2,y4],[yu,y0,y10,y3,y1,y2,y4],[yu,y0,y3,y2h,y2,y4],[yV,y0,y3,y1,y11,y2,y4],[yI,y0,y3,y1,y11,y2,y4],[y0,y43,y3,y8,y1,y2,y4],[y0,y3,y1,y11,y2,y44,y4],[y16,y0,y3,y1,y11,y2,y4],[y0,y3,y8,y1,y11,y5,y2],[yn,y0,y3,y8,y1,y11,y2],[y0,y43,y3,y1,y2,y4],[y0,y3,y1,yfN,y2,y4],[y0,y3,y1,y11,y5,y2,y4],[yA,y0,y3,y1,y11,y2,y4],[y0,y4W,y3,y8,y1,y2,y4],[yV,yI,y0,y3,y1,y2,y4],[yV,y16,y0,y3,y1,y2,y4],[yV,y0,y3,y8,y1,y5,y2],[yn,yV,y0,y3,y8,y1,y2],[y0,y4W,y3,y1,y2,y4],[y0,y3,y1,yfO,y2,y4],[yV,y0,y3,y1,y5,y2,y4],[yV,y0,y3,y1,y5,y2],[yn,yV,y0,y3,y1,y2],[y50,yI,y0,y3,y1,y2,y4],[y6N,yI,y0,y3,y1,y2,y4],[yfP,y0,y3,y1,y2,y4],[y0,y3,y1,yfQ,y2,y4],[yI,y0,y3,y1,y5,y2,y4],[yI,y0,y3,y1,y5,y2],[yn,yI,y0,y3,y1,y2],[y0,y3,y8,y1,y5,y44],[y16,y0,y3,y8,y1,y5],[yfR,y0,y3,y1,y2,y4],[y0,y6H,y3,y1,y2,y4],[y16,y0,y3,y1,y5,y4],[yA,y16,y0,y3,y1,y4],[y0,y3,y8,y1,y2,ya,y4],[yf,y0,y3,y8,y1,y2,y4],[y9,y0,y3,y8,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_34:LN true s19_T 7 s19_d_7_34:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1318 85 [0x3e20e13e01e00e53e2110e33ee0e32e90e02238002e612e00112ef1001e1012e70e22e2321e13ef4001134001e5013301fd09701e1013e2013efb020e63eff,0xea70ef113e920e33efd00e02032e10e12e20eb20e02e40e3220e32e10e43e30e02112003e10ea3020e020e03e20e1f5d303e20ee3ef900e23e20e0330ef202,0x30e12e90e52e20ec220e43020e13e00e03e26603fd44f3e10e121213fd17d003e10e933fd3933e20e6330e43e8003e90e23efc01e5418e1033001e68e113001e,0x621e24101200120fd450441e13e7121e33e401e2331e33001e1fd4511e13e0001e1013301603e91e7001e1321e300113e201401e23fd4513e0b71e0cbe03e21e,0x3e90e0130e23ef000e13e10e01013e00e8fd4520e110e31e003e80e0110e13e10e13e5003e90e13e10e33e1fd4503303e20e13edfd45020010e1fd4520e43e1,0xe83e10eb3e140e03ef00440e43e41e27e01ef1101e021e001e021edcb1e6fd4533631e50e0107e00e210ed10fd4540efb13e3010140fd4550e040fd2c500b1b,0x1fd453b1b1201fd45610fd3d00c5e10e7101b1020e4b10b00e2b1020e910e040113e6110e1f20fd4570e13e3003e0003e70e13e10e613e243e11216e2002321e,0x33e16003e204403e0233fd4583e711441332323e31e0003e266fd45866003e4016e03e013ea01203e16e13e0003e10011330e03e30e23e20e03e50e613002201,0x13e50e1203e003e1003e40fd4590e13e1fd450330e13e00e53e6fd4503e003e00e13ec0220e22200fd4590ef203e140e33e50e03e2440e03ef402e081e02ef50,0x31e12e802e01e42e931312ef4080e42efc00ef012e30020a0e020bd2e10e32240e0202e1002e20010fd45a2e54e002e00012e50ed40e12ea3a02bd2e7b002ea3,0x2fd45b2e7fd2c62ec0e64ef602ee3a02ef20302ee1e03366fd458660c6c63e401663e013ea1123e263e166331321e1fd4511e23e006601e13ea1e3331e13b31,0x3e12e882e001123e94e92eb3ef411020ee1003380e43efb00e623b120e63e10ba0e433b00e03e00a0e03fd17e0160030f07f070e110330fd45c0e033fd3d1300,0x3e90e5f070323eeba003e3b003e2f923e10fd45dfd45e00fd2983ebfd45f3e5fd3d23e7f07ef603323ef60f933efd0fd452320e430e53efe00ef803e7b00e73e,0x5fd4593e00e030e53ee0ea2e80e023e94ef00002ef100e24e23e01323eb0fd098fd0980e13ef1043e003ef50fd4603e10e240e2fd4600e570e9fb733fcc30e8c,0x9c90fd3940e9c9c90ef8120e23e6003e50e23ea1e40fd45a0e21101e2001eb0e71e201c10e4130e810e310e14116e2012020e54030e24e2046e00fd4552020e2,0x44004e0026e30e941140e2b6b61ba0ba0e03e10e63e3f5e33fd4562003bb0020b533fd45c3e20e13e70e4]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_35:List (List Nat):=[[y0,y3,y8,y1,y5,y2,ya],[yf,y0,y3,y8,y1,y5,y2],[y9,y0,y3,y8,y1,y5,y2],[y0,y3,y8,y5,y2,yD],[yt,y0,y3,y8,y5,y2],[y0,y3,y8,y1,yfS,y2],[y0,y3,y8,y1,y5,y2],[y0,y4d,y3,y8,y1,y2,y4],[y1E,y0,y3,y8,y1,y2,y4],[yfT,y0,y3,y1,y2,y4],[yfU,y0,y3,y1,y2,y4],[yfV,y0,y3,y1,y2,y4],[yfW,y0,y3,y1,y2,y4],[yfX,y0,y3,y1,y2,y4],[y0,y79,y3l,y3,y1,y2,y4],[yfY,y0,y3l,y3,y1,y2,y4],[yfZ,y0,y3,y1,y2,y4],[y0,y3,y1,y24,y2,yg0,y4],[y7m,y0,y3,y1,y24,y2,y4],[y7m,y0,y3,y1,y2,y4],[y7n,y0,y3,y1,y24,y2,y4],[y7n,y0,y3,y1,y2,y4],[y6A,y0,y3,y1,y2,y4],[yg1,y0,y3,y1,y2,y4],[yg2,y0,y3,y1,y2,y4],[yg3,y0,y3,y1,y2,y4],[y7o,y0,y3,y1,y5,y2],[yg4,y0,y3,y1,y2,y4],[yg5,y0,y3,y1,y2,y4],[y0,y7p,y3,y1,y5,y2],[yg6,y0,y3,y1,y2,y4],[y5X,y0,y3,y1,y2,y4],[y0,y3,y1,y5,y3f,y2],[yQ,y0,y3,y1,y5,y2,ya],[yQ,yf,y0,y3,y1,y5,y2],[yQ,y9,y0,y3,y1,y5,y2],[y6I,y0,y3,y1,y2,y4],[y0,y6B,y3,y1,y2,y4],[y0,y1R,y3,y1,y5,y2,y4],[yA,y0,y1R,y3,y1,y2,y4],[yg7,y0,y3,y1,y2,y4],[yg8,y0,y3,y1,y2,y4],[y3m,y0,y3,y1,y5,y2,y4],[yg9,y0,y3,y1,y2,y4],[y0,y7a,y1i,y3,y1,y2,y4],[yga,y0,y1i,y3,y1,y2,y4],[ygb,y0,y3,y1,y2,y4],[y0,y2r,y1i,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_35:LN true s19_T 7 s19_d_7_35:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1094 113 [0xf83f940020fd45b0e1d00e0fd4610e1fd2c80e1fd45dfd39600fd4620fd3d4fd4633f6430e110e1bdbd0e4fd464fd4650e6d030e1fd4610e3fd2c8300f5f33fd,0x4660e12020e3fd46703fd4610e24030fd128fcd002020e1fd2680fd4610e2400fd45efd39700fd3d50e1220e0220e4f5fb6f64b6e200ba0ba03e10e1330e13e1,0xf8433203fd462003e2fd45f3e1003e203e20baba0e0baba0e4fb833fd18630e8fd2c90e3fd4680e9fd3d600fd4690eff03ed0e23e50e53efb0003e70e030ea3e,0xf000ef503e520e330e53efc0090e5b00ef301e80e01e2001e1020e51130e010330e21e20ed3e44012020e53e40e13e04e20e223e80e41ef402e301221101ef41,0x2ef300ef001ef610e11ef2001e021e001e04ef301ef104ef201e006e10ed1e50010eff01ef402e54e71eff02e101e601201bb0ed1e00ed1e10e31e304401e901,0xe3013e46ef30a0ef101ef800ef301e2001efa00120e714e00e110a0e0411660e01e44e00e5110e240016e10ef102e80e02300112e44ef000012ef000e541140e,0x31e4bbe50160060e0110e2bb0ee661e1660e0330e1330011330e13366001e5013001661e100133001660e91ef2001e020e11e04ef301e7fd3d71101e64ef201e,0x6e10ed1e50010eff02e930e12e8011240012ef3001012e70e22ef400ef002ef010e72e90ea2e60e82ed0eb2e80e023e912e0012e40e010012e53efc010e020,0xe010e03ec0e23e90e93ef100e0203e50e53ec0ef603e80e22e80e023e912e002e30e02ef900e53e013e020e03ef1013e003f853e906e03ea03edfd12c33fce30,0xe520e5fd2ca0e7fd46a0e5fd3d80efb020e1c40e5220e2f86f950e240e140e1fd46b0fd3d9fd46c3fcf30e640e34e120e220e140e6433660e040e24e00460e04,0x40e140060e23e200223e10e44fd46dfcf40e3330e13e1fd12f3fd46b003e003e203e1001ef2001e021e001e021ef81fd46e66c80e0102001e50010e71e00fd46,0xf0ef90fd3dd0ef801400400b9b9fd46e22b10e4101b1020e4b10b00e2b9e101fd47010fd3de0b90ec1140e1110e1f20fd471011fd4720ea400c822f200e5fd09,0x4e10e2fd094e101ef402e301221101ef802e341e62ef300ef001ef410e32e30e020e11012e10e32240e22e00e12e80012e30e92001ef402e54e71ea2ef001e12,0xe101e601201fd4731e30e71e00eb1e10e31e306601e901e30120e2bfbf0e01ef500e61ef410e21e10fd47401e301401c60060ed110e41e000]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_36:List (List Nat):=[[y0,y1i,y3,y1,y5,y2,y4],[yA,y0,y1i,y3,y1,y2,y4],[y0,y3,yT,y1,ygc,y2,y4],[y3X,y0,y3,yT,y1,y2,y4],[y3X,y0,y3,y1,y2,y4],[y1N,y0,y3,yT,y1,y2,y4],[y1N,y0,y3,y1,y2,y4],[y0,y3,yT,y1,y5,y4],[yA,y0,y3,yT,y1,y4],[yf,ym,y0,y3,y1,y2,y4],[y9,ym,y0,y3,y1,y2,y4],[yt,ym,y0,y3,y2,y4],[ym,y1E,y0,y3,y1,y2,y4],[ym,y0,y2i,y3,y1,y2,y4],[ym,y0,y3,y2g,y2,y4],[yf,y0,y3,y1,y5,y2,y4],[y3L,y0,y3,y1,y5,y2,y4],[y1f,y0,y3,y1,y2,ya,y4],[y1f,y3,y1,y2,ya,y4],[y9,y1f,y0,y3,y1,y2,y4],[yf,y0,y3,y1,y5,y2,ya,y4],[yf,y0,y3,y1,y2,ya,y4],[y0,y12,y3,y1,y2,ya,y4],[y9,y0,y3,y1,y5,y2,ya,y4],[y9,y0,y3,y1,y2,ya,y4],[y0,y14,y3,y1,y5,y2,ya,y4],[y0,y14,y3,y1,y5,y2,y4],[y0,y3,yv,y1,y2,ya,y4],[yt,y0,y3,y1,y2,ya,y4],[y0,y3,y3h,y1,y5,y2,ya,y4],[y0,y3,y3h,y1,y5,y2,y4],[y0,y3,y1,y5,yE,ya,y4],[y0,y3,y1,y5,y2,yL,ya],[y0,y14,y3,y1,y2,y4],[y0,y3,y1,y5,y2,ya,y4],[y0,y1J,y3,y1,y5,y2,y4],[yf,y0,y3,y2m,y1,y5,y2,y4],[y0,y3,y2m,y1,y5,y2,y4],[yf,y1D,y0,y3,y1,y2,y4],[yf,y1D,y3,y1,y2,y4],[yf,y0,y12,y3,y1,y2,y4],[yf,y9,y0,y3,y1,y5,y2,y4],[yf,y9,y0,y3,y1,y2,y4],[yf,y0,y3,yv,y1,y2,y4],[yf,y0,y3,y1,y2,yD,y4],[yf,yt,y0,y3,y1,y2,y4],[yf,yG,y0,y3,y1,y2,y4],[y0,y1J,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_36:LN true s19_T 7 s19_d_7_36:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1542 23 [0x2b12b1fd132f9f0160060be0e6101bf0ba0e4bf0b00e2bee10e01f9fe200bebe0e9bebe001160e1110e1bfd20113e11100fd4750e12f202f20c83030e73e90e6,0x1e301e2001ea0120ec1e00e510b80e2fba11fd4761e00e21e00e8110e0110e21fd4771fd39a0ef202e80e023001e02e290024ef200014e11e1012e70e24e2fba,0x11fd478001e00e9f1ffd18b01fd4771e00e01100f1f0fd39b0ef40b321e1fd47920e0330e1330011330e1d3e10011f1fe0fd18c1e1013001d301d7e200133001,0xf1ff1fd30e7fd47a0e0fd47bfbbfd099fd099fd18d0e140e410e4b8b80e1fd47a00fd39c0e9b8e20e270efd010ef10f3333fd18e0e120eafd47b00fd39d0ef70,0x40fd47c2020e24116e00e04080e840e020226e00e34660e0440e06e10e43e0ba0ba0e0411400bc080ebfd470020e020e0f9f0e5fd136f9f0fd26b0bbf9fe00ee,0x1008e10efa0fd13733f960e5d5d50ed4fd47d0e12e04e00226e00e54116e00e04080e533040e1660e4fd472020e1220e13d202230e5413103e280ea3e10eefd4,0x750e9fbc33fd19030e110e68e00ef802e20e02010e12240e22e00220e2220e22e3002e40eb2e30e42e10b50e422b00e220a02e10fd47e2e60e12e402e000220e,0xc2e30e3b1fd47f002e20e32240e32e0002e40e92e00e32e10e1fd47e0e8fd480fd4810e8fd4822b120ef5040e522b6b612e10ec2e002e00220e42e00e440220e,0x14202e202e200fd4832e210e12212e00220022440e12e102e5fd4840b10fd4614e82e600120e0c0c00e160e2200c00e42e1c0e10e960e12e0b1b610bd22b1b50,0xc0fd1470e4fd485b50206022b61e0b62fd48600fd39e00fd48701102e3c0e30110fbec0fd148c0c0006060e02020e2c0fd488fd489c0e2003030fd462fd46b0f,0xd48abb2026fd48b0ba62e0c00b1fd482b1fd29cfd2fe0122042021fd488b1b12fd48c6fd48d22020b1b121216622b1b13003c0e32e3bc0026e1c80042e1fd3a0,0xc0e3fd485fd489c0e2fd48e1fd48f1fd463fd46c662e0662fd149fd197210120fd4900e2fd2d40e3fd35a00101fd4910fd4920fd3a100fd3e2fd48e3fd19530f,0xd4260e2fd493fd4940e9fd2d40e3fd35a0020e010e0fd39e010e5220e1110e4fbff650e1fd2d50e3fd35b00fd3e3fd48f3fd19630fd4270e0fd49530eafd2d50,0xe3fd35b0e7120e021fd49503fd484033fd35c30e6301fd4841030fd35c3ef20013e10e73e00e11003e10e5fd14bb1b10e140e340e3b1b101fd48a10fd496fd48,0xc6b160c40ea440e0440e5b10a0fd14cb1b10e120e3b1e00020e11fd48b10bd0fd497fd48d2b120ec2e00e6b1b002e11ef2101e021e001e02e01ef40c0262c0c0,0xe220e340e32001c0e70ea2e10e3440e52ef2030022002e1b1b12e362e0002e042e5fd498fd4992e2fd3e422fd49afd49bfd49cfd49dfd4666e02e142022fd48,0x303320e5fd26db102040fd49efd49ffd4670e420e1fd4832003023ef200f223e10e033b0b00e130aa0e3fd4a0003e50e620fd47f002e20e32210e12e0002e302,0xfd4a10e52e20e42e3022002e00e4fd4a20fd4812e20ef00fd4a3fd4a40ef412012e20eb2e000220e420e52b5b5b1b5fd498c00602b6b6202e0fd14d20e42e1b5,0xb52e1c0c0002e0b5b522fd499200302e16e1b62fd4a52e100fd3a400fd4a602e6fd14e220ebf8833fd49afd4a7010e9f21f970b10fd4a82020e5202fd4a90fd4,0xaa0fd3a50e6f6011fd49b0e2fd49e0fd4a00e12020e3fd26d0f220e1f47fd19a0e120200b10fd4ab0e0fd3e5fd4ac0020fd4280eb20e12020e3b10100f6133fd,0x49c30e1fd49f030e520e0b10e0fd3a4020e8fd151fd19b0e7fd4ad0fd49400f8911fd49d0ecb10e02022fd4ae0e3fd152fd19c0e3fd3a600fd3e60fd429002ef,0xc032e002e802e012ef206e5]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_37:List (List Nat):=[[yf,y0,y3,y1,ygd,y2,y4],[yf,y0,y3,y2m,y1,y2,y4],[y1o,y0,y3,y1,y5,y2,y4],[y1o,y0,y1,y5,y2,y4],[y9,y1D,y0,y3,y1,y2,y4],[y0,y3,y4e,y1,y5,y2,y4],[y3Z,y0,y3,y1,y5,y2,y4],[y1A,y9,y0,y3,y1,y5,y2,y4],[y0,y1M,y3,y1,y5,y2,y4],[y2b,y9,y0,y3,y1,y5,y2,y4],[y1K,y0,y3,y1,y5,y2,y4],[y1t,y9,y0,y3,y1,y5,y2,y4],[y0,y3,y1h,y1,y5,y2,y4],[y9,y0,y3,yv,y1,y2,y4],[y9,y0,y3,y1,y2,yD,y4],[y9,yt,y0,y3,y1,y2,y4],[y9,yG,y0,y3,y1,y2,y4],[y1A,y9,y0,y3,y1,y2,y4],[y9,y0,y1M,y3,y1,y2,y4],[y2b,y9,y0,y3,y1,y2,y4],[y9,y1K,y0,y3,y1,y2,y4],[y1K,y0,y3,y1,y2,y4],[y1t,y9,y0,y3,y1,y2,y4],[y9,y0,y3,y1,y3R,y2,y4],[y4X,y9,y0,y3,y1,y2,y4],[y9,y0,y3,y1h,y1,y2,y4],[y0,y3,y1,y13,y5,y2,y4],[y3,y1,y13,y5,y2,y4],[y2k,y0,y3,y1,y5,y2,y4],[y2k,y3,y1,y5,y2,y4],[yP,y0,y3,y1,y5,y2,y4],[yP,y0,y1,y5,y2,y4],[y0,y3,yv,y2,yD,y4],[yge,y0,y3,y1,y5,y2,y4],[y1U,y0,y3,y1,y5,y2,y4],[y0,y1m,y3,y1,y5,y2,y4],[yt,yG,y0,y3,y2,y4],[ygf,y0,y3,y1,y2,y4],[y0,ygg,y3,y1,y2,y4],[y0,y2x,y3,y1,y5,y2,y4],[ygh,y0,y3,y1,y5,y2,y4],[y0,y2R,y3,y1,y5,y2,y4],[ygi,y0,y3,y1,y2,y4],[ygj,y0,y3,y1,y2,y4],[ygk,y0,y3,y1,y2,y4],[ygl,y0,y3,y1,y2,y4],[y5Y,y0,y3,y1,y2,y4],[ygm,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_37:LN true s19_T 7 s19_d_7_37:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 1582 13 [0x6e902030e52e00e1220e22e102e70e92e2002e002e54e12e0002e202e302e904e0224e0b1b120e6101f15e30e1f15e10e1f15e1f8bf15f15b1010120fd4a3006,0x20e4101f150f630e4f150fd3e70e2f150fd42a0ecf8bb1b1f150e410f630e3fd3e70e2fd42a0e51070fd4a10fd4a40e3fd2d60e2fd35d0efe02e11120ecc000,0x2b5b50f15f630e5fc1f1506020e5c0c00e4120e360e120c0e90e41012e30e16e10e12e10ed2e20e32012e10e32240e22e00220e22e00e22e3002e10fd3bf002e,0xebb1fd498c00602b6b6242e0b32bcc8b1e0f15e021b1e0b6fd4a5b6662b1b1fd088fd35fb1002b12030032e3b1b5b51006e1b12b002e1b14a0f15e5b61fd4a,0xf1b6fd46db662e06622fd48526020b1b616c02c0b3c0bcc82e40032e1b5b52e10e022b0b0220024aa2002e1b6fd4862e44e02e6b6fd4b0fd4b1b6b64e02e1420,0xfd4b20303303e00e13b6b6fd155b6b6b1230fd487fd4a60030fd3600e43ef000b53e10e033b0b00e130aa0e3fd4b3003e10e5f88b6fd195b6e213e10e9fc233,0xfd4b43fd4b520fd4b60020b533fd3af3e20e8f6011fd4b00e4b60fd4b30e13e30e0b50b50e1fd157f340fd2d8200fd4b70fd3610e1f340fd4b80020b50edba0e,0x13e00e3201f61fd4affd196fd4b10e43e90303e0020eafc33e20e33e0f8911b6e10fd3a80ebfd4b9020e020e0b6b60e2f62b60fd2d90fd362b6e00e52c0c02e1,0xfd499200302e16e0b62fd4ba2e1b3e0fd4bbb3fd4bcb32e7b3b3266b62fd4bab6112e1b6b6fd4bdb61b6661b6e2c0b6fd15bb6f8db6e3f63b6e0b50300302200,0x260b6fd3b0fd3bdb6e02e0b6b6b3b3fd489b300306e02b30bb02e06b30ba2b611b62fd4beb3e011fd4bf661c0221c0b3c0c0b3b3c0b3c0b6b612e1b62fd4beb6,0xb6fd4c0b6fd4c1b62e902e0b52200302e16e2fd15d6e2fd3b1226ed02e032e84e72e84e12ed4e50e02fd4c2320e03e4660b3fd4bdb3fd4c0b3e00fd4c303e8b3,0x3e2003e0b6fd4bbb61b6e10fd4c30e13e00e5fc4b6200fd4c4b6e000b6e00e120ec330fd4c5020b3fd4b8b30e530e0bab311fd4c10e3b60fd4c60e5b3f34f340,0xe6fd4bcb6fd4bfb6e203e1b60fd4c603e4fc533fd4c723e1033fd3af3e2fd3b233003e4660fc633b10e6101b10fd4a80e4b10fd2db0e2b10fd3640fd4c82b120,0x1fd4b410fd3e90fd42c0ea101b1020e4b1040e2b1020eafd4c93b130e010fd4b50e3fd3ea0e2fd42d0ef8010fd4a80e3fd2db0e2fd3640ed2e20e32012e10e32,0x240e22e002e20e320fd4902e10e32240e22e0002e40eb2e20e3fd490020e340e220e520fd4b60e3fd3eb0e2fd42e0efe023b120e63e10b50e433b00e230a0fd1,0x6233fd19d0fd491fd4a90030fd3650e43e10fd3af0e433fd3ec330e030fd42f0ecfd4ca3fd4cb3e20e030fd3af0e3fd3ec0e2fd42f0e5fd4920fd4aa0e3fd2dc,0xe2fd3660efe0f8e33fd19e30efa0fd4cc0ebfd4cd0ef102e20e31012e10e72e00e11012ed0edb122fd4ce0e4b10f221010e1b10b0b00e1b10aa0e3101b10fd4,0xab00b1e001fd4b710fd3ee0fd4300e3fd4680e72b12b1fd165f3401fd4ac10fd2de0fd3680e61013e30e53e10e0101b30fd4b80e0f340fd3ef0f3400fd4cc0e1,0x10e1fd4690eafd4cd0e2fd3a80ef80f8f33f980e1fd2df0e2fd3690ec2e90ef302e60ef21102003e90e33ef000ef51fd168b1b10e11b1e200b1e000b1b1fd4cf,0xb12b10e4101b1020e4b1040e2b102001fd4b910fd3f10fd4310ed2e20e31012e10e32240e22e00220e21220e22e30012e30eb2b12b1fd169b6b61fd4ae10fd2e,0x10fd36b0e6101b6b6b50e4b60b00e2b6b6a0e31b6e00e1b6e10b6e00ea2e930e12e802e04002ef4002e302e50e226ef200e01e001e02e3112201ef610e42e80e,0x23e94e72e00e02ef900e224e912e50e02238002e64e42e8302ef500e22e43e01220e02e1003e803e0400223e0fd1a03e506e03efa01ef2001e021e001e04ef3,0x1e7f451ea4e1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_38:List (List Nat):=[[ygn,y0,y3,y1,y2,y4],[y1w,y0,y3,y1,ygo,y2,y4],[ygp,y1w,y0,y3,y1,y2,y4],[y6x,y0,y3,y1,y2,y4],[y0,ygq,y10,y3,y1,y2,y4],[ygr,y0,y10,y3,y1,y2,y4],[y0,y12,y10,y3,y1,y2,y4],[ygs,y0,y3,y1,y2,y4],[ygt,y0,y3,y1,y2,y4],[ygu,y0,y3,y1,y2,y4],[ygv,y0,y3,y1,y2,y4],[y1E,y0,y3,y1,ygw,y2,y4],[ygx,y1E,y0,y3,y1,y2,y4],[ygy,y0,y3,y1,y2,y4],[y0,y12,y2i,y3,y1,y2,y4],[ygz,y0,y3,y1,y2,y4],[ygA,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_38:LN true s19_T 7 s19_d_7_38:=lSF (nl:=1071) (nx:=s19_x_6) (dH s19_P 289 43 [0x442e732e002e802e042ef216ef4002030e52e50020fd4d0002e20ee2e904e32e302e53302e14ea12e2a2e002e032e84e92ebfd3aa2ed4e86e60e33e4440e06e0,0x3ed6336e303306be0e6660036e50e16e00ef106e602206bb0e520e3660e86ef400e380ed2e80ef4110e02003ef000e43e90ef011e27e11eb01e02e3112201ef,0x1f461e62ebb02e132e002e802e012ef41344662ee02030e52e8002e60ee2e904e32e302e54e02e402e1342ed02e03e94e72efb03e702e402402ba0e360e9220,0xe42ef100ef302e60ef6110e02003ef000e42e20ef91]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7:List (List Nat):=(((((s19_d_7_0 ++ s19_d_7_1) ++ (s19_d_7_2 ++ s19_d_7_3)) ++ ((s19_d_7_4 ++ s19_d_7_5) ++ (s19_d_7_6 ++ (s19_d_7_7 ++ s19_d_7_8)))) ++ (((s19_d_7_9 ++ s19_d_7_10) ++ (s19_d_7_11 ++ (s19_d_7_12 ++ s19_d_7_13))) ++ ((s19_d_7_14 ++ s19_d_7_15) ++ (s19_d_7_16 ++ (s19_d_7_17 ++ s19_d_7_18))))) ++ ((((s19_d_7_19 ++ s19_d_7_20) ++ (s19_d_7_21 ++ (s19_d_7_22 ++ s19_d_7_23))) ++ ((s19_d_7_24 ++ s19_d_7_25) ++ (s19_d_7_26 ++ (s19_d_7_27 ++ s19_d_7_28)))) ++ (((s19_d_7_29 ++ s19_d_7_30) ++ (s19_d_7_31 ++ (s19_d_7_32 ++ s19_d_7_33))) ++ ((s19_d_7_34 ++ s19_d_7_35) ++ (s19_d_7_36 ++ (s19_d_7_37 ++ s19_d_7_38))))))
theorem s19_l_7:LN true s19_T 7 s19_d_7:=(LNa (LNa (LNa (LNa (LNa s19_l_7_0 s19_l_7_1) (LNa s19_l_7_2 s19_l_7_3)) (LNa (LNa s19_l_7_4 s19_l_7_5) (LNa s19_l_7_6 (LNa s19_l_7_7 s19_l_7_8)))) (LNa (LNa (LNa s19_l_7_9 s19_l_7_10) (LNa s19_l_7_11 (LNa s19_l_7_12 s19_l_7_13))) (LNa (LNa s19_l_7_14 s19_l_7_15) (LNa s19_l_7_16 (LNa s19_l_7_17 s19_l_7_18))))) (LNa (LNa (LNa (LNa s19_l_7_19 s19_l_7_20) (LNa s19_l_7_21 (LNa s19_l_7_22 s19_l_7_23))) (LNa (LNa s19_l_7_24 s19_l_7_25) (LNa s19_l_7_26 (LNa s19_l_7_27 s19_l_7_28)))) (LNa (LNa (LNa s19_l_7_29 s19_l_7_30) (LNa s19_l_7_31 (LNa s19_l_7_32 s19_l_7_33))) (LNa (LNa s19_l_7_34 s19_l_7_35) (LNa s19_l_7_36 (LNa s19_l_7_37 s19_l_7_38))))))
def s19_x_7:=t16 s19_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_7:1841=s19_d_7.length:=by decide +kernel
def s19_d_8_0:List (List Nat):=[[ye,y6,y0,y1,y2,y4],[y46,y6,y0,y3,y1,y2,y4],[y46,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y1C,y2,y4],[y6J,y6,y0,y3,y1,y2,y4],[y15,y6,y0,y3,y1,y2,y4],[y15,y0,y3,y1,y2,y4],[y1e,y6,y0,y3,y1,y2,y4],[y1e,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y2,y6K,y4],[y2C,y6,y0,y3,y1,y2,y4],[y31,y6,y0,y3,y1,y2,y4],[y31,y0,y3,y1,y2,y4],[y1q,y6,y0,y3,y1,y2,y4],[y1q,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y2,y4,y6L],[y2D,y6,y0,y3,y1,y2,y4],[y32,y6,y0,y3,y1,y2,y4],[y32,y0,y3,y1,y2,y4],[y6,yw,y0,y3,y1,y2,y4],[y6,y0,y3,y1,yq,y2,y4],[yJ,y6,y0,y3,y1,y2,y4],[yh,y6,y0,y3,y1,y2,y4],[y6,yc,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y2,yS,y4],[yi,y6,y0,y3,y1,y2,y4],[yx,y6,y0,y3,y1,y2,y4],[y6,yk,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y2,y4,yN],[yb,y6,y0,y3,y1,y2,y4],[yF,y6,y0,y3,y1,y2,y4],[y6,y0,y7,y1,y2,y4],[y6,y0,y3,yg,y1,y2,y4],[y6,y0,y3,y1,y2,y1d,y4],[y19,y6,y0,y3,y1,y2,y4],[yu,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y8,y1,y2,y4],[y6,y0,y3,y1,y2,y4,y25],[yQ,y6,y0,y3,y1,y2,y4],[ym,y6,y0,y3,y1,y2,y4],[y6,y0,y3,y1,y5,y2,y4],[y6,y0,y3,y1,y2,y4,y1v],[yn,y6,y0,y3,y1,y2,y4],[yA,y6,y0,y3,y1,y2,y4],[y2V,y0,y3,y1,y2,y4],[ye,y0,y3,y1,ygB,y2,y4],[ye,y0,y45,y3,y1,y2,y4],[y0,y45,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_0:LN true s19_T 8 s19_d_8_0:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2668 35 [0xb2e47e2f057e6b2b2c7b4c7b4c7b4c7b4c7b4c7b47e9f09fd0205fd020f0afd0204fd020f0e545e19c7e0f25dfc7dff18c7c7f01c7e05e54e7dfc7c7f16f19f1,0x6f16c7c788c7e05e54e4dfe1c7eadfb7dfe95e14e68f2588df8e3b08e0fa08e0a8e0f35c7dfe18e0c75e14e08e1dfe58e5f0f5455b4e4f16f19f16e4f01b48c7,0xf265b4b4f49b4e0fd0264b4b4f2cb4eff0f16f6bf16e3b4b4f2db4e4b2b4e6c7c7f16e15f16f16f6cf16e2f4af16e05b4e0f4bb4e04b4b4f1a545e18c7e0dfc7,0xc7f25f1bc7c7b4c7e05e54e7f25c7e199c7c7f16f36c7e05e54e4f25e1c7eaf16e35e14e15e14e5b4e09c7c7b4e67b4e2b2b4e1dfb4e05e0b4f6db4e04e0b4f6,0xeb4e588b4e1f16f36c7f2e5b4b4f06b4e0f29b4e0f2fb4ef70b7f30b4eab75e1f16b7f3144f161f4c545b4b2b49b49b4b2b4889b49b4f018e3b0b4b08f378e0a,0xb4a8f38b4e18e1fa18f6fb4f06b4fa2b4f39b48e1f01e788fa38e5f4df70f06f4ef06c7e0b0c7e0f08c7c7c2fa4c7e1f16fa5c7e1f71fa6c7c7b4c7e04e7c2c7,0xe0f26c7e0f2ec7c75f3a5e2f4f5e04e4c2e1c7eac2fd0cdc2e95e14e8f3bf08c2f50c2c78f26fd0d099c79f26fd0d18fa75f4fdac7f1c4ac7a4fd0d44c2e0c7f,0x26f26fa8f265e14e0c2e9f26e1fd02944f26f26fa9445f725e2b4b455b4b455b4e05f3a5e0b0b4e2dab455b4b455b4efd01ef61c7c75e3fd0d8fd0d95e14fd0d,0xab4b4c7e0c2c7e0c2c7c7f08f73c7e0f16c7e0faac7c7b4c7e04e7f08c7e0f49c7e0f06c7e1b0b0b4b45fab5e04e4f08e1c7eaf08fd0def08e95e14e7b4e0b0b,0x4ef1055b4b45e2b4b44e0b45e3b4b455b4b455b4e05f4f5e2fab5e0b4b455b4ef501ef505e2b2b4b0b4b0b4b2b47b4b0b4b0b4dab4859b49585f4fc2b4f2a5ab,0x4a5fd0e05b4e05b45b45f7455f5155b45b4daebf26e1fd029f260e35e0a5e0d655c3f3d5e01e05fd0e45e7b4b45e1c35e0fd0265e0f295e74fac4e2f7544c3e1,0x5ea1f761e0c3e65e14e25e3f52d6c3f53c358fd026959fd02685f1c5b05b05fad4f75db5c3e05fd026fd026f3e5e24e0c3e9fd02955fd029fd02944fd029fd02,0x9f77fd029fd029f54fd029b4e444b4b444b4b444b4b444b4e04fac4e0ab4e2dbb4efc01ef514e2fd0ee4fd0ef4e25b4fd0f0b45e2c35e0c355d6f785e11fd0f2,0x1155fd0f3fae5e7b4b45e1d65e0f2c5e0f2f5e9aab4b44fd0f544d6e15ea1fd0f61e0d6e65e14e25e2b4e0ab4ef1044b4b444b4b45e0b44e6b4b444b4b444b4b,0x444b4b444b4e04f754e2fd0f544b4ef201ef504e2b2b4ab4ab4b2b47b4ab4ab4dbb4849b4948b4f2a4b0b4b04fd0f74f75c3b4e14b44b44b44b44f5544f7941e,0x1dbe7fd02910e75e08b4b4995e09b4b45b2b45e175e1995e1885e84e9b4b2b4b4551f181e15e74e41ef815e2b4e38b4e09b4e2f01b4f26b4e0cdb4e00b4e0c5b,0x4e277b4e21ef70f2d1e4b2b4e6551e2f561e2fd0fb1e05b4e0f7ab4e04b4b4faf545e19b455b2b45595e085e4b4b2b4b4551f1b1e35e54e71e395e11fa115e74,0xe41f25e15e41efd05e1b4e0f02b4e377b4e1b2b4e15b4e05e0b4fb0b4e04e0b4f7bb4e41e5fa81e0f06b4e0f3eb4e0b9b4ec1efa0f3f1e1f57545e1c2e25e0b0,0xb4b45b2b45e175e0f265e0f6f5e2b05e2f745e04e9b4b2b4b455c2fa45e01e05fd1025e34e4c2e15ed1f7c1e0c2e65e14e8b4e355b4b455b4b45e7dab455b4b4,0x55b4eb5e7b4b455b41ef415e5fb1f585e14f40b4b45e0b0b455b2b455b05e0c25e4b4b2b4b455f08f735e01e05f415e34e775e0ce5e0f065e2b05e2f515e04e4,0xf08e15eb4e11f421e0f08e65e14e7b4e0f27b4eb55b4b45e2b4b455b4b45e3b4b455b4b455b4b45e7b4b455b4ef005e2b41ef305e4c3e25e0ab4b45b2b45e175,0xe005e0fa25e9aa5e14f554e4b4b2b4b455c3f3d5e01e05f7d5e7b4b45c3e15e84e21f321e0c3e65e14e25e3b4e31e544b4b444b4b44e7dbb4ec4e9b41ef314e2,0xf434fd10c4e25b4fb2b45e2ab455b2b455a5e0c35e4b4b2b4b455d6f785e11fd10e1155fd10ff7e5e7b4b45e175e0c15e0f395e9aa5e14f7944d6e15ee41f591,0xe0d6e65e14e25e2b4e0f48b4eb1e55e0b44e6b4b41e544b4b444b4b44e6b4ef104b41ef304e11b2b211f2d99191711f6b9191f30fd0cd1fd0de1f761fd0f61e0,0x7fb3f7f1fd114171e1f7c1f421f321f5911b2b2b71b71b71b71b7fd1151b71f5ab7f801b71f44fb4f5bfb5fb61cae0f09ca558811fd11dfd11e55f5cf8111885,0x81959185f265b05b05f26501b85b8101cae2f095511551e35e2151cae7b7fd11511cae85e01e0b7f5dfd1224b74fb7f5e515e011b71b71f825f5f5e31e395e11,0xfa315e7f835e095e095e0fd1285e011551ef71f841e4b21e35e31e45e5fb8f855e14fd12c5e2b05e0fd12d5e0b05e0f865e8b45e0f6a55ca5e345e0fd12f5e2f,0x6a5e1995e1885e8d55e0055f6ae15ea1b71e0b75e1f6ae15e215b71b715e21191e0fd1301e09511fb91eab21e2fd1321e2ca1e041e0fba1ecf26511b051101e0,0xc91ef60f5a1ef1051e1fbb5f3351cce0f0acc448811fd136fd13744fbcfd1391188181f6c99191f3188401f064f0610401a4a101cce2f0a4411441e1f5611f3f,0x41414e1b7cce6b7f8011cce84e0b7f5d35b753fd13a1e0b71b71e04e011fbdfd13c44fd13d31ec441144114e7f874e0a1e0a1e0f881efa1f601e4b21e34e3114,0xe2f614e2514e2a144f894e0a4e0f8a4e81e04fd01844cc4e054e0f8b4e5fd018144914484e0f064e004e7fd018e14ea1b71e0b7fd018e5b71b714e2144f8c4e2,0x1191e0fbe1e091e0fd1471eab21e2fd1481e351e0fd14911cc1e891e2f4d101e0cf1e001e0a1ef80f441ef504fbf44fd14b4b5e0f0eb55f0ff1a050f4cf70550,0xf1cfd14c1fd14dfd14e55f21f47fd15110f2a540fa95b054b0b050550f774a55aa40b5e3f0e5faf5f5755fd1521fc0fc155fd155fc2fd1571545545e04454b5f,0xb4b5e9fc3f62b5ebf63f5dfd15b1f8dfd15dfc41f8255fbbfbdfd13c44f8cfbf4e05e24e05e4fd01b5e005e0f065e84e5fc54e0a5e0a5e0fd16055fd01be15ef,0x30fd01bf5bfd01bef205e14e2fc64e21554e35e04e2a4e0fd1624e0a544f8e4e814e0f004e014e0fd16444b55e14e1f005440544f4e4e0b05440554f544e2a4e,0x1f00e14ecf00fb5f00ebf5f55f334fd13d4e654455b05e0fd1655e0b05e0f8f5e815e0f175e015e0fd1675e2b55e2f175e005e0f065e0f725e2b05e2a5e0055f,0x17e15ecf17fb6f17eb5e1344fd14b5e34187e0f0118e2b01b08fd1688e0a1a8fd16917ee1e1f01e58e6f2bf90f06fd16cf061e67e31e181e0fd035fd0351101e,0xfd035fd0351101efd22e56ee91e0f051e081e27e1f061e0221122112ef61112e711221ef502e291b2191b21f0511dfe0171182e21211889191df18e2b08e0fd,0x16d8e0a8e0fc78e1dfe78e5fd16ff066f06]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_1:List (List Nat):=[[y5h,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y2,ygC,y4],[ye,y0,y47,y3,y1,y2,y4],[y0,y47,y3,y1,y2,y4],[y5l,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y2,y4,ygD],[ye,y0,y48,y3,y1,y2,y4],[y0,y48,y3,y1,y2,y4],[ye,yw,y0,y3,y1,y2,y4],[yJ,ye,y0,y3,y1,y2,y4],[ye,yc,y0,y3,y1,y2,y4],[yi,ye,y0,y3,y1,y2,y4],[ye,yk,y0,y3,y1,y2,y4],[yb,ye,y0,y3,y1,y2,y4],[ye,y0,y3,yg,y1,y2,y4],[ye,y0,y3,y1,y2,y1d,y4],[y19,ye,y0,y3,y1,y2,y4],[yu,ye,y0,y3,y1,y2,y4],[ye,y0,y3,y8,y1,y2,y4],[ye,y0,y3,y1,y2,y4,y25],[yQ,ye,y0,y3,y1,y2,y4],[ym,ye,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y5,y2,y4],[ye,y0,y3,y1,y2,y4,y1v],[yn,ye,y0,y3,y1,y2,y4],[yA,ye,y0,y3,y1,y2,y4],[y1Q,yw,y0,y3,y1,y2,y4],[y1Q,y0,y3,y1,y2,y4],[yh,yw,y0,y3,y2,y4],[yh,y0,y3,y1,y2,y4],[y57,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,ygE,y4],[y2t,yw,y0,y3,y1,y2,y4],[y2t,y0,y3,y1,y2,y4],[y33,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,y4,ygF],[y2n,yw,y0,y3,y1,y2,y4],[y2n,y0,y3,y1,y2,y4],[yw,y0,y3,yq,y2,y4],[yw,yc,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,yS,y4],[yi,yw,y0,y3,y1,y2,y4],[yx,yw,y0,y3,y1,y2,y4],[yw,yk,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,y4,yN],[yb,yw,y0,y3,y1,y2,y4],[yF,yw,y0,y3,y1,y2,y4],[yw,y0,yp,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_1:LN true s19_T 8 s19_d_8_1:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2345 97 [0x17e1da1819191877c2177a1a7fd1707ed1e101dae30e917e151772277f06117e42e1c217722772ef72fc82e213131e126ef10b017c217701772e1772e17e1227,0x707ebc21e17e7c2e52e01e02fd1722e36ef102e16e8b0772b077c2e12707c2772270727c2e5080909087e00fc90a0a0fd174c2eb0e6f910e0fca17e1db181919,0x18177b01b07fd17777c31e57e51e101dbe30e917e1417722772e87e42e1c31417e0d61e1414144144147e41e1d6ef002e16e2fd1786fcb6e212fd17a2ec1e07e,0x12a17c317701772e87e02e07edc31e17e7c3e52e01e02fd17b2e71e2c3e72e16e22e3a772a77c3e12707072e077277c3e5080909080fc90b00b00fd17c077c3e,0xb0e6fd17d00fd17e01e0f251ee5e0122114e012eb112e711221ef912e4df51ed2e56e91e75e0101e04e010551ef612e4f0817e1517701772e7774e07052ea1e0,0x2f922e36ef00772ef506eac252ea1e02f932e36e9772277f061775e0722774e072ef30772ef00314126e5d617e1517701772e7774e07c352ea1e02fcc2e71151,0x7e0c351e05e111772ef106e22e5c352eb1fd1821122f64f942e7117e1517722772e7774e072ef6071e1d6e52e16e22e3cae0f09ca118822fcdfd18611fce7228,0x818191918102b01b020102b81b8201f091cae12211221e32e2121cae5fcff95caed2e01e03fd18afd18b636fd18cfd18d112e0113131fd18e2f962e51e75e010,0x1e07511951191e0fd1901e022110551efd12e31e4f6a12e3fd191fd1922e16fd19351151b02e0fd1942e0b0101752eeca5115226522fd1952e48191918105e12,0xe002e0d52ef411231312e11e091e0fd1961e091e071ef30ca1e061e0fd1971eeb01e001e0c91e001ef5121e1f652f9721cce0f0acc118866fd19afd19b11fd19,0xc766881d188191d19918106f061f0660106a1a601f0a1cce16611661e1d111d161616e1cce5fd19dfd19ecced6e03fd18a32323f981e03e1116e011fd1a0f996,0x6f9a31ee66116e971e0a1e0a1e0fd1a31ef326e3116e2fd1a46e2216e2a6e0fd1a56e0a1667421e14246e6cc4662426fd1a66e78191918106e0f066ef713e26e,0x1166f226e11e091e0fd1a81e091e071ef4021e0fd1a911cc1e6f2b1e291e2cf1e001e0a1e001efb16f9b66fd1ab6b5e0f0eb5b1f9020b102fd16fb1b10722fd1,0xacfd1adb1b1fd1ae7220fc92026b0b02b0260f916022aa6a220fd17d2f0e2b5e12b12b122b1b1fd1af722fd1b0fd1b1b1b1262262e06626b5ef60fd1b2fd18af,0xd1b31fd1b4fd1b5fd1b61fd18e22f65fd1a0f9966f22f9b6e02e26e02e632e002e86e77522a515a2e0fd1b72ef126e2fd1b86e21226e32e06e2a266fd1b96e0a,0x6e074241414246e1b2416e0fd1ba6e01416fd1bb66b542e06e3fd16c6e0026602b02b026e3a44226fd17e6ef11f9622f976f9a6e626551b02e0fd1bc2e0b02e0,0x752ef001512fd1bd2e2b52e432e002e4b0552e0fca202e0a2ef71366fd1ab2e36e1b21ef405e0122114e012e4881e18e4112e311221efe051e241e62e2917171,0x918e11919181fd1be2b01b02fd1bf1fd1c02a1a2fd1c12f1822dfe01e02e2121181e0822dfdffd1c2dfe2fd1c3df81218161fd1c426219e31e2557e3991e15e2,0x8e1fd1c51e15e21512e16e1fd1c6665199177b2177f01179177b01b07f9c7e0a1a7f9d7e797e51e1f01e59e28e19fd1c93fd1ca358fd1cb8e1b2b258e0fd1ccf,0xd1cd8e2fd1ce8e0a5a4fd1cf42e18e05e24e08e12e16e18e50e11ed58e31e1fd1ce15511551ef335e5fd1d0fd1d15e14fd1d21e2b01ef80551155115e41e7588,0x1e058e111551efa15e291b01b0191fd1be1b21b21fd1d317191918e11fd1d45a1a5fd1d551e45fd1d655fd1d755151e22e101fd1d8188158181810e158f678e1,0xb2b258e0fd1dafd1db8e3b05b05fd1dc48f6852e18fd1de8e05e24e08e12e16e18e50fd1df00fd1e001ec4411441e048e31e1f681ef134e2fd1e14e25e11e0a1,0xef905e014e71e5fd1c514411441e04881e0481ef914e291a1a191fd1c01b21b21fd1e2171a1a181fd1d44b01b04fd1e34881e3fd1e411fd1c541414fd1e544fd,0x1e641e101fd1e716e181818814810e11991e2fd1e89fd1e95e2fd1de151fd1e41e27ed2e16e19e5fd1ea545e1811595e0b0115915e22e475e2b05e2fd1d65e04,0xe81e052e2191155881e05e04e42e30e015e91e15e14e15e14e81eb5e7fd1eb5e011551eb5e91ef315e5fd1ecfd1ed5e14fd1ee115e0b0155915595e085e31e05,0x2e2191155881e05e04e82e475e2b05e2fd1d75e04e83e715e21e15e14e15e14e71e0fd1ef1ef30551155115e41e65e711551ef205e21ef205e48115a5e0a1159,0x15e22e475e94a5e14fd1e54e31e052e2191155885e71e350e015e44e21e15e14e15e14e25e31eb441144114e7fd1f04e31e84e51ef214e2fd1f14fd1f24e251f,0xd1f315e2a1559155a5e085e31e052e2191155885e7115e22e475e94a5e14fd1e64e3c1e015e841e15e12e54e25e21e0fd1f41ef405e014e71e6441144114ea1e,0xc41ef204e112e28112fd1f52e08112fd1be2e73e9d452200511551e420e012ea81e12e3fd1f62e042ef300e2fd1f70e02]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_2:List (List Nat):=[[yd,yw,y0,y3,y1,y2,y4],[yw,y0,yo,y3,y1,y2,y4],[yl,yw,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y5,y2,y4],[yw,y0,y3,y1,y2,y4,y1v],[yn,yw,y0,y3,y1,y2,y4],[yA,yw,y0,y3,y1,y2,y4],[yc,y0,y3,y1,yq,y2,y4],[yi,y0,y3,y1,yq,y2,y4],[yk,y0,y3,y1,yq,y2,y4],[yb,y0,y3,y1,yq,y2,y4],[y0,yj,y3,y1,y2,y4],[y0,yj,y1,y2,y4],[y0,yp,y3,y1,yq,y2,y4],[yd,y0,y3,y1,yq,y2,y4],[y0,yo,y3,y1,yq,y2,y4],[yl,y0,y3,y1,yq,y2,y4],[y0,y3,y8,yq,y2,y4],[y0,y3,y1,y1l,y2,y4],[y0,y3,y1,y1Z,y2,y4],[y0,y3,y1,yq,y5,y2,y4],[y0,y3,y1,yq,y2,y4,y1v],[yn,y0,y3,y1,yq,y2,y4],[yA,y0,y3,y1,yq,y2,y4],[yw,y0,y3,y1,y2,y4],[y0,y4Y,y3,y1,y2,y4],[y0,y3,y1,y1S,y2,y4],[y0,y3,y1,y1z,y2,y4],[yJ,yh,y0,y3,y2,y4],[yJ,yc,y0,y3,y1,y2,y4],[yJ,y0,y3,y1,y2,yS,y4],[yi,yJ,y0,y3,y1,y2,y4],[yJ,yx,y0,y3,y1,y2,y4],[yJ,yk,y0,y3,y1,y2,y4],[yJ,y0,y3,y1,y2,y4,yN],[yb,yJ,y0,y3,y1,y2,y4],[yJ,yF,y0,y3,y1,y2,y4],[yJ,y0,yp,y3,y1,y2,y4],[yd,yJ,y0,y3,y1,y2,y4],[yJ,y0,yo,y3,y1,y2,y4],[yl,yJ,y0,y3,y1,y2,y4],[yJ,y0,y3,y1,y5,y2,y4],[yJ,y0,y3,y1,y2,y4,y1v],[yn,yJ,y0,y3,y1,y2,y4],[yA,yJ,y0,y3,y1,y2,y4],[yh,y18,y0,y3,y1,y2,y4],[y18,y0,y3,y1,y2,y4],[y6R,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_2:LN true s19_T 8 s19_d_8_2:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2782 82 [0x2e0b0155fd1f85e0b05e085e2fd1f95e2fd1fa552e11e0581e05e045e0fd1fb5e42b215e02fd1c2223e9bb5e0fd1e75e33e65e11e15e2152e53e2fd1fc3e116e,0x28116fd1fd6e08116fd1c06e7f01266d92660e016ef100e016ea81e16e0fd1f66e056ef200e6fd1fe006e2a144fd1ff4e0a2448221e122446e11e0484e05224f,0xd2004e76b214e06fd1c366f01244ba244fd1d84ebc6e014e61e12e14e2143e214e0fd2014e2005f0f2b55b52fd1c43fd1c6fd1c93308fd2021fd203fd20455fd,0x2058010fd1d4005b05b050050fd1df4a55aa4052e00fd1ea0e03fd1c655fd20615501545545e044543e10fd1f622fd207fd2082e0fd1f722fd1fc26fd1fe66fd,0x2016080108010e2344300445e24e05e52e43e94e585e0a5e0a5e0fd2095e30e05ef002ef604e285e21554e35e04e2a4e0fd20a4e0a5448554e612246e114e084,0x4f9e4e66e4fd1ca6e0b05440054fd1e04e2a4e50e04e96eb0e234e654455b05e0fd20c5e0b05e085e815e02e115e085e2f9e5e32e43e9a5e005e30e05e92ef00,0xe25e244075001e02fd20d281e10e2fd20e0e81e250e37e30e9fd20f0fd2100e227c22e16e40ef115cdcd1e02fd211281e1387cd7fd2127e0504c55cdcd01177,0x311531517e201e17e2fd21371e2fd2147fd2157e227f082e16e40e2fd2160e0cececde47fd2177e04170fd2180e0cd5075001e02fd219228fd1de1e05190e2fd,0x21a0e81e250e37e70e5fd21b0fd21c0e227c32e16e40ef115c5c51e02fd21d281c1e3c58fd21e7c57fd21f505cd5cd501e277fd03f115c1e37e3fd2137701e17,0x1e2fd2207fd2217e227d62e16e40e2c5e27fd2227e05177c5e5fd223c5e11b2171b2171f2d171f02f0271e1fd20f1fd2141fd21b1fd220117719e4fd224fd225,0x1b0fd226b01fd227fd228fd2291afd22aa1fd22b19e4f02fd22cf02e0fd22df02e0fd22ef02e0fd22ff02f029e2fd2309e1fd231fd232fd233fd234f2d7f0279,0xe1fd2107fd2157fd21c7fd22179e1fd235fd236fd237fd238fd239fd23afd23bfd23c9e2fd23d9e1fd23efd23ffd240fd2412001072fd2420fd243001e220e33,0x32e212120cd0e2911220fd2440e0fd2250e071007220fd2450edf020fd22c0e220b2110efa15cdcd1e05fd246200581e13855cde1171517cdcdd7fd2471e050c,0xdc55cdcd01e2531513e15e2151e3f02d7fd22dd7e22f02e001e1001f02f021550e2fd2480e0d7d7cde40fd2490d7d7bb1d70fd24a0e0cd6001076fd24b0fd24c,0x1e260e3f010e8f020e8fd2290e071007660fd24d0edf020fd22e0e260b20e210ef614c5c51e04fd24e600481c51911c5c58fd24f44c5e1171417c5c5c6fd25,0x40c5cd4cd001e54c6e3f01c641414e11e2f02c6fd22fc6e26f02e401e100440e2c5e20fd2510c6c6ba1c6c6c5e5fd252c5e1f56f12f12d10fd1ded1fd253fd2,0x54d1d1880d1fd216d10c5c500f12fd255f129fd2309fd23d9e20f12fd248f120c5c500fd25690e29e7a00fd25700fd2580fd0fb7f6679e10b077cdcd07077cd0,0x707fd22279e10fd225f66f66fd259fd25af66f660cdcd00f66fd251f6609ef200fd25b0a0a0fd25c0fd25d0e0fd25ef7a7fd04379e10a77c5c50707fd2177077,0xc5079e10fd229fd043fd043fd25ffd260fd043fd0430fd043fd249fd0430c5c5009ee0fd25b0b00b00fd2610990fd26200fd2630fafb1f1db10fd1ea0e3fd1c9,0xe11070fd2640fd2650e3fd2180e2fd2230e3fd2310fd23e0e2b50b50e010fd2660e3fd24a0e2fd2520ef10fd2570e5fd25b0e090e0fd2670e090e0fd25d0e2b,0xe2fd2620e2a0ec52e20e3335e24e10015c5c510e2fd2320fd23f0e220fd01b2e10e415c5c515e00eafd2680e490ef10fd2690e09500a0e090ed1414fd26a40,0x1410fd26b0e29410e0fd26c0e0a0e0944190e0fd26d0e346e20e3fd1ca0e6c5c50e2fd2330fd2400e260f000e5c5c54e00e4fd2580edfd2630e2a0e91515fd2,0x6e5001512fd26f20e7b00e0955190e0fd2700e352e20e33350e0cdcd50e5fd2340fd2410e220f1720e0cdcd0ef20fd25e0e2b00ee199188b2188df177588b05b,0x1fd1ce588a5a1f681e29e275e2151e22e16e19e5f9e54518171f25e1f1bf25e11e12e212119e72fd2712b02b01fd2726fd2736a6a1fd274119e12e16e19e5fd,0x275262e300958575fd1cb575fd27655fd27755fd278509e12fd2712b25fd2792b22fd27a22fd27b202fd27c209ef200fd27d0a0a5fd27e00fd27f0fd280046e1,0x9e0fd28148474f67474fd282400fd28344fd28449e10fd2734b24fd2850b206fd28666fd28766fd288609ee0fd27d0b00b04fd2894990fd28a00fd28b0197fd,0x1e97971e25e19e1fd2819e01e2557ee2e16e1fd28c665e195e0b011595e0815e22e40e3b015e1fd2765e04e81e052e21911550fd28d0e81e25e20015e61e15e1,0x2e54e81ed5e5fd1ef5e0c41e0fd2821ec5e711551ef315e50fd28e1e14fd28f1e05595e0fd1cb5e0b015595e31e052e21911558fd2901e05e04e82e4715e1b01,0x5e1fd2775e04e42e735e64e11e15e12e54e71e0fd1eb1ee5e50e41ef10551155115e81e45e21ef205e495e0a11595e0815e22e40eba15e04fd2834e31e052e21,0x911550fd2910e81e25e20e314e21e15e12e54e25e31edbd1e0fd2781e04e5fd1f4441ec4e91ef214e201fd2921e251fd29315e295e0f675e0a15595e31e052e2,0x1911558fd2945e7115e22e4715e84a15e04fd284442e7c15e941e15e12e54e25e21e0fd1f01ee0ec1ef205e014eb1e841ef204e112e292e0fd2952e092e0fd27,0x12e70e3b012e1fd27a2e00e512fd2962e0fd2972e90e8520ef5015e0112e50e85595e0fd2985e0b015595e72e11e0581e05e045e0015e22e4cd15e1b015e1fd2,0x7b5e0bb155fd2865e735e51e15e2152e50e2fd2990e05106e190e0fd29a0e090e0fd2730e06e40eba10e1fd2870e010fd29b050fd29c001e20e160e840efa014,0xe0110ec4494e0fd29d4e0a1449221e1224404e01e0484e0522401e14e26e4c5144ba144fd27c4e2a14e1fd2884e7c62e2121e22e1001e10e7fd29e004e00f9e0,0xe0b5500fd2750e390e0fd29f0e090e0fd27d0eaa50e1fd28a52e10e1fd28c0e110fd2a0050fd2a10e345e00050e510fd2a20e3fd2990e2fd29e0ef015e12e40e,0x3b05e2fd27f5e00e595e0a5e095e0fd2a35e70e915e12ef600efa090e0fd2a40e0a500955010e050e012206e110e94e16e40e3b050e1fd2800e2a50e1fd28b52,0xe10e140e650ea440ef2095e0fd2a55e0b05e095e815e02e115e00e65e12e40ee5e70e25e32ef000e81e0b21e3771e17e01e13e5fd2a63e0fd2a731ef103e5fd2,0xa83e0b91ef818e113e11b219191b2177181919183fd2a93b03b01fd2aafd2abfd2ac1afd2ada1fd2ae1171171e1fd2af131fd2b01fd2b11181e083e1f01e1818,0x18fd2b2181fd2b3fd2b43fd2b5317e2b2177fd2b6778e0f9c8e0a177fd2b77ed1e1013301fd2b810e9]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_3:List (List Nat):=[[yh,y0,y3,y1,y2,y1G,y4],[yh,y0,y1c,y3,y1,y2,y4],[y0,y1c,y3,y1,y2,y4],[ygG,y0,y3,y1,y2,y4],[yh,y0,y3,y1,y2,y4,y20],[yh,y0,yY,y3,y1,y2,y4],[y0,yY,y3,y1,y2,y4],[yh,yc,y0,y3,y1,y2,y4],[yi,yh,y0,y3,y1,y2,y4],[yh,yk,y0,y3,y1,y2,y4],[yb,yh,y0,y3,y1,y2,y4],[yh,y0,yp,y3,y1,y2,y4],[yd,yh,y0,y3,y1,y2,y4],[yh,y0,yo,y3,y1,y2,y4],[yl,yh,y0,y3,y1,y2,y4],[yh,y0,y3,y8,y2,y4],[ym,yh,y0,y3,y2,y4],[yh,y0,y3,y1,y5,y2,y4],[yh,y0,y3,y1,y2,y4,y1v],[yn,yh,y0,y3,y1,y2,y4],[yA,yh,y0,y3,y1,y2,y4],[y1e,yc,y0,y3,y1,y2,y4],[yR,yc,y0,y3,y1,y2,y4],[yR,y0,y3,y1,y2,y4],[y57,yc,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y56,y2,y4],[y6T,yc,y0,y3,y1,y2,y4],[y1s,yc,y0,y3,y1,y2,y4],[y1s,y0,y3,y1,y2,y4],[yx,yc,y0,y3,y1,y2,y4],[yx,yc,y0,y3,y1,y4],[yx,y0,y3,y1,y2,y4],[y1f,yc,y0,y3,y1,y2,y4],[y1f,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y2,y4,y58],[y6U,yc,y0,y3,y1,y2,y4],[y1F,yc,y0,y3,y1,y2,y4],[y1F,y0,y3,y1,y2,y4],[yc,y0,y3,y1,yS,y4],[yc,yk,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y2,y4,yN],[yb,yc,y0,y3,y1,y2,y4],[yF,yc,y0,y3,y1,y2,y4],[yc,y0,y7,y3,y1,y2,y4],[yz,yc,y0,y3,y1,y2,y4],[yc,y0,yp,y3,y1,y2,y4],[yc,y0,yo,y3,y1,y2,y4],[yl,yc,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_3:LN true s19_T 8 s19_d_8_3:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2893 120 [0x17e22e013e47e33e1f9c3e0fd2b93e0fd2ba3e65855155157e81e123ef21fd2bb3e1fd2bc3e2fd2bd3e0b953e00773b01773e8773e17e1fd2be7e0007ee00117,0xe403ef10fd2bf3e0b903ef80fd2c03fd2c13e10b0773b009fb0737800707730707fd2c270fd2a93b20b23fd2c338090908e10fd2c40a0a0fd2c580080fd2c633,0xfd2c7303fd2c83380080e3fd2c90e0fd2ca17e2b2177fd2cb778e1b0177fd2cc77f9d7ed1e1013301b910e917e26e01fd2a6144177fd2b97e0fd2be7e6b9b97b,0x9f9d1e2417e08414144144147e41e13e16fd2cd66b9e0fd2ceb9e218e9b9b98e6b99b9fd2cfb9e2fd2d0b9e23e110077b9b9177f11e01fd2a7178e1fd2ba8e00,0x1077b9b917ef200017e50fd2a81e1defd2d108e3fd2d289080fd2bf03e00fd2d301e301330fd2d41b9fd2d510e28e4fd2d20fd2d600fd2d700a77b9b907f7b7,0xf117800707fd2d87077b9070fd2acf11e1fd2d9fd2da080909080fd2c40b00b00fd2db07780080f11fd2dcf110fd2ddb9b9fd2de0e3800800fd2df00fd2e0077,0xfd2e1fd2127e32e01fd2af155105e10e14e1005335fa81e12fd2e2281e1081e05fd2e30b95b90fd2e4117731151005011773115151e2015101410e2fd2e50e0f,0xd2e60fd2e70e0fd2e8733fd20e33753ef30b9533fd2e9337e12e013ec4e07fd2d87e73e317e21e12e16e13e6fd2ea3fd2eb3e177fd2ecfd21f7e32e01fd2b015,0x5105e10e14e1005b9b95f3e1e12fd2ed22881e0519085fd2e353535fd2ee1e551005001551177b91e3015101410e2fd2ef0e0fd2f00fd2f100fd2f207b97fd21,0xa7b975b9b91e02fd2f3281b91911b9b9885b9b93535fd2f41e17e22e01fd2b11551775e07fd2c27e04e07b91e2517e0c15e2b9e1171e12e16e1f0d151b9e4fd2,0xf5b9e110e0107233fd2f63e07033fd2a93edb012033fd2c63e0d413300fa8112331e3210020012e012123e491102881e00fd2f7033b903ef70fd2f83fd2f93e4,0x73e0fd2fa3e0b0133753e0171153fd2fbfd2fc3eeb9533fd2fd33cd13ecb0153e0fd2c73e0bb133fd2dc3e653e25151e223ef10fd2fe3fd2ff3e110e01076fd3,0x6fd30161670fd2a80fd2ac1f01e4166103d91d90e16fd2cd6a160fd2d40fd2dd0f3e116fd30261e36100600161016e0b9b9031e1030fd2f703e00fd30301e3,0x13e1b9e0110e2fd3040e0fd3050fd30600fd30701417b9b9fd308fd309b9e3174b9b91e04fd30a6b9f01431b919113b9384b9b93e0b9fd30bb9e01c6c61f01e,0x41441fd2b83ba1ba3fd2c83b9e5fd2d5b9fd2de1e241c6c64c641414e11e13e16b9e11b93e2b9e3fd30cb9e19e038e1fd2b28e1a38e7a38e0f3f33d138e1fd30,0xd88fd2e533d1fd2efd1b9d13e5fd3043b93e29e0fd30efd30f3b9fd310319fd3119e2fd3129e781991f2b1e0fd2b31fd2bb1fd2c01b9e1fd2d21e1fd2e61fd2e,0xa1fd2f01b91fd2f81fd2fe1fd3051b91fd313b9b9fd3140e03f903b53b53fd2b43fd1c6f9e3307fd315fd316fd317fd31833fd31970fd2bf0fd2c4003fd2bcb0,0xb03b00fd2c10fd2c900b9fd2cfb9a3a0fd2d60fd2dff5733b13fd1c60e0fd28c00fd2e3b1b1fd31afd31bb1b10fd2e733fd2eb00fd2f1b9b9fd2f503e10fd2f7,0x33fd31cfd31d3e0fd2f933fd2ff30fd3063b9fd30c0030103010e23fd30efd30f0030fd3130b9b903e1b9e003e003ef404e00e0107533a5157033fd31e3e6500,0x5e14e1fd31f4153313efb0b9b93385153e1903b9e33e0b9e5fd320fd321b9e3170b9b91014fd3224b9b91016fd323630b919010b9380b9fd1c9b9e00e03fd16c,0x36e03fd2b5344003b03b00e14b9e3fd2d7b9fd2e046e20e04003300fd2f244b9b93e50fd30744b9b90e23b9fd310b9e73b955173e0fd3243e0b03e075331515f,0xd32553ef20fd1c93303edb055033fd2ca3e0a3e0052e20e0500fd2e855335b9b903ef50fd3143e3b95e0b25e0fd326552e20fd3270e2fd3280e0f740e75e02c2,0xe152f502e00ed5ef100ef802e0b2552e7fd3292e002e802e040052e2f502e2c2522fd32a2e0fd32b2e36ee2ea02e502e50e26e3b027272b02f50c2fd32c829fd,0x32d928272b02b02c26fd32e6a6a2fd32f2fa422c2c22fd20d2fd2e22e26e0c2e1fd330c2c2fd331c2e2fd332c2e1fd33322fd334fd33566fd336fd337fd33866,0x2fd3392e095e0fd33a5e12c25e12fd33b220e1fd1d60e75e12e40fd33c0e285e30e25ef100efa0cd5001e00fd32a0e0fd33c0e090e281e050e41e2511511510e,0x17110eb21fd33d10e12e20efa18155fd33e5e02e40e1fd2760e75e11e052e219550fd33f0e81e75e61e15e10ef309550e07550fd3290e020ef5035003e00fd32,0xb0e080e2fd33f0e852e20e2fd3400eb2e20ef403887370b0388b2388fd3418e39090f9c088a088fd342fd10233f9238e0fd28d803300fd343fd344033fd04a03,0x803e003fd345338e1fd3468e2fd3470e35b01005500550ee5b05e01e052e11e050e61e757e05b05e11e150015e010ef707b0e21e67e1fd3487b0b051122110e2,0x1e55151e201410e117e2b2177da1779177857b0177a177fd3497ebb05151e2015101dada0eca5e0fd34a5e02e50e5fd34b0e25e12e50e8fd34c0e2fd34d5ef10,0xef805fd34ef695f1c2b25b22fd350280959085fd351fd3520fd34dfd35352e100fd2e305e14e0fd354002e20240ec4e16e50e8fd34c0e0a0e2fd35352e10e14,0xe650e14e20ec20440ef20fd3550e5fd3560e4b05e3f035e0fd3585e12c25e12fd3592e10fd35a0e2fd35b0e0fd35c0e25e12e50eaa550fd35d5ef100efb0a55,0x4e3002e00440e775e000b00e44e16e50e8fd34d0e2fd35d52e10e140e650ef60fd35e0e3b047074b00fd32e4b20b24fd35f08090908070a0a0fd3600fd34df0,0x346e100fd2e40f13f1300fd36144fd3624fd36300606f1300440e7fd36400fd36505b0b05112211fd3405fd3667fd36754e11e57e31e56e11e1fd36814177fd3,0x69fd36a7e20e0f030e0a0e0a0e0b0005e12e50eaa0e2fd361005e12e50e7b00e2fd34b0e05ee0efa0fd36b0e254e21e026e11e00fd34301104e7fd36c44774e5,0x774ea1e10151014e06e40e51fd36d10144004e304fd3564e254b05e3a5e0b05e0a055f035e32e60fd36e0055fd36ffd3705e2b05e2fd35c554e42e5c1055fd34,0x45e44a05e04fd362442ef3002ed0e254fd3714e5fd3724e1002e01440e7770e1770e34e11e006e11e00ea1e70e750ef9023e00381fd3731fd374101fd3753fd3,0x29380c2e4031e1031e00fd3540be0be0fd363151715171f7c11c2c21e33e011012110012200152210e0143410020e012e201660fd3760e0fd3770fd3780e0fd3,0x790fd37a0e0fd37b0e090e0fd37c0e090e0fd37d0e17fd37e10e05fd37f10c2e110ee30e11b21100c2fd3300ef101e70eb20efb02e1c2e60e070e12b20e12fd3,0x312e00ef1022fd3802e0fd3262ef700ef502ec0ea6e1f1c6e0fd3816e0fd3826e0fd32e6e2b20e16fd3326e00ef1070fd383050fd384002e20e160e840efa020,0xedfd3850e344a4e0fd3864e0a044fd3874e704e00e04fd3884e15b022040fd3892e14e26e5c6044fd34544da04eebae004e26ec0e6fd38a4fd38b4e2]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_4:List (List Nat):=[[yc,y0,y3,yg,y1,y2,y4],[yu,yc,y0,y3,y1,y2,y4],[yc,y0,y3,y8,y1,y2,y4],[yc,y0,y3,y1,y2,y4,y25],[yQ,yc,y0,y3,y1,y2,y4],[ym,yc,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y5,y2,y4],[yc,y0,y3,y1,y5,y4],[yn,yc,y0,y3,y1,y2,y4],[yA,yc,y0,y3,y1,y4],[yk,y0,y3,y1,y2,yS,y4],[yb,y0,y3,y1,y2,yS,y4],[y0,y7,y3,y1,y2,yS,y4],[yz,y0,y3,y1,y2,yS,y4],[y0,y4b,y3,y1,y2,y4],[y0,yo,y3,y1,y2,yS,y4],[yl,y0,y3,y1,y2,yS,y4],[y0,y3,y2u,y1,y2,y4],[y0,y3,y8,y1,y2,yS,y4],[y0,y3,y1,y2,yS,y4,y25],[yQ,y0,y3,y1,y2,yS,y4],[ym,y0,y3,y1,y2,yS,y4],[y0,y3,y1,y2,yL,y4],[y0,y3,y1,y2,yL],[y2H,y0,y3,y1,y2],[yc,y0,y3,y1,y2,y4],[y0,y2c,y3,y1,y2,y4],[y0,y3,y1x,y1,y2,y4],[y0,y3,y1,y2,y22,y4],[yi,yx,y0,y3,y1,y4],[yi,yk,y0,y3,y1,y2,y4],[yi,y0,y3,y1,y2,y4,yN],[yb,yi,y0,y3,y1,y2,y4],[yi,yF,y0,y3,y1,y2,y4],[yi,y0,y7,y3,y1,y2,y4],[yi,yz,y0,y3,y1,y2,y4],[yi,y0,yo,y3,y1,y2,y4],[yl,yi,y0,y3,y1,y2,y4],[yi,y0,y3,y8,y1,y2,y4],[yi,y0,y3,y1,y2,y4,y25],[yQ,yi,y0,y3,y1,y2,y4],[yi,ym,y0,y3,y1,y2,y4],[yi,y0,y3,y1,y5,y4],[yx,y17,y0,y3,y1,y2,y4],[y17,y0,y3,y1,y2,y4],[yx,y0,y3,y1,y4g,y2,y4],[yx,y35,y0,y3,y1,y2,y4],[y35,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_4:LN true s19_T 8 s19_d_8_4:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2704 103 [0x30e03e00fd3330e080e090e090e070e290e280e852e2070fd38c050fd33a0e4b0e20e520fd38d0e0fd3760efc190e0f9c0e070e0810e07fd38e10e05fd33e1,0x2e01fd38f10ec30e01e00fd3340e29110e0fd3460e81e70e7fd3770e5b0b00ef5030e03e00fd3350e080e0fd3900e0fd3910e080e290e280e84336e007050e,0x4fd2e50fd3680e920fd3920e0fd3780ef61fd3930e44e11e006e11e00edfd3940e0910090e0fd3951e70e7510e141e10e66e40ef50fd3960e4b00e380e0fd397,0xe080e0fd398050e04e30020e7b00e2fd3990e24e13e006e10ed4e70ef11fd39a0e590e0fd39b0e090e0fd39c0e0710051002100fd39d0edcf0e01e00fd3360e,0x29110e0fd3470e81e30e0fd2e6010e7fd3790efd0b00e0b50e0fd3370e8f030e0a0e0a0e070e5a0e2fd36452e10e370fd39e050fd34a0e0b0e40e250e520fd39,0xf0e260b0b00e2fd38a0efe0b0b00e1b0e10fa96e0fd33860e2fd356aa0a0700fd355a0a0fd35e46e100fd2e70fd3a07fd3a14fd3a2070fd36b44fd3714fd37a0,0x606fd3a366fd38566fd38b60e2fd39300fd39a00b0b00e0a0e0fd3600e070e0f030e14fd3a44e2fd3584e02e006e10e5fd3a50e24e16e50eaa0e2fd36552e10,0xe140e650ea440ef00b0fd3a6b0b0707552e10e1b0fd3a5b0e00f722e0fd33920e2a0a052e100fd2e804e0fd37b0020240e25e31e052e11e00305e7fd3a7551e6,0x5e8775e01e1015e02edfd3a82e20e25e80fd3a915e04a105e31e052e21fd3aa11553fd3ab5e8fd3ac55115e12e0775ef0071e15e22edfd3ad2e2c1c4e15e8c4,0xfd3aec4e51e271e0fd3af1eb3e31ea3e781e071e071e0fd3b013311331ecfd3b11e4b21e23e581e4913e1113e5fd3b2fd3b33e1befd3b41ef1051e03e191e071,0xe071e0fd3b51e033113e7101ef113e5fd3b63e4913e1113e50fd3b71e1f07fd3b81e0b2171b2171171171e12e2121177181919182b0e4fd3b9fd3ba1afd3bba1,0xfd3bc1fd3b11e0f27e2b0b0f27e13e2131b0e10511221e70602610e21216c4c4031e1030d9e50d9fd3bad9e66d9fd3bd1e4012e0f27e8c4110e11fd3be101d9d,0x90e22660d9e40fd3bf166d96a10221e1226c4f27431e1334c4c4522c4baba4c4e1171417c4c4bafd3c01e824bae3daba2121e22e2f27e5c4e11f273e2fd3c13c,0x61babac63141244c4bae4c4fd3c2c4e51e29171917117117b0e1fd3a81fd3ad1188b21fd3c318e2fd3b683e1fd3be3fd3c13377391b0e2388a388fd3c488b0e1,0x3131b0e11e1051137353fd3c53e1d11133fd3683e30e01c4103ef918133710173e0fd3c63310e113e6c4e0113e80fd3c713e0aa101e701efb2c4e31e0440e2f2,0x3e60fd3c81e14a1e2fd3c91e071e091e0713e21e00543ef30810171417003fd3ca331e60404410e21441e1013efe0c44e003e40fd3cb14434a1001ef405b01e1,0xcffd3cccf1191e071e071e0fd3cd1131e901ef12c41cfe50fd3ce1e1aa11fb17f247fd1ec7070fd3697b0e00a77c4c4070fd3a977c4fd3ae07fd3b200f240b0e,0xfd3baf24f24fd3cffd3d0f24f240fd3bfc4f24c4fd3c20f240e280908090fd3c70fd3c80fd3cb0fd3ce0b0ef00f587f247fd1ed7fd28e7b0fd36ab0e1fd3a9,0x7fd3ae7fd3b3f24fd3b7f24b0e1fd3d1f24fd3d2f24b0e1fd3d3fd3d4fd3d5fd3d6b0e1aedf407fd0507fd1ee7fd28f7b0e1fd3b4fd050fd3b8fd050b0e80c2e,0x4080909080770f030a0a0fd35352e1007e0b0e1704e0c2e90e6fd3a50e0b02c2272f08e1f73f08e12fd211232e26e1b0b0382939282b0e46fd3d76a6a2fd3d83,0xe3b0e16e13e266fd3d9b0fd3dab0e1f4133f9338878fd1cb8e3fd2908b0e1fd3dbfd3dcfd3ddfd3de388b23fd3df38e2fd3e083e1fd3e13fd3e2338e2b0e2388,0xa388fd3e388b0e138e1fd3e4b0e146e100fd2e90b0e00f03474f69470fd3e544fd3e64fd3e700606b0b00fd3d74b24fd3e80b20fd3e944fd3ea0e380908090fd,0x3eb00fd3ec00b0ef007fd3677b075112211b0e51e67e1fd3ed7e91e16e1fd3ee661055b05e0a5e0b0055f035e32e50e05fd3db5e44a5e10fd3e55e32e5ce0553,0x5e1b005e1fd3ef554ec0554e22ed0e254fd3f04e81e026e11e04fd3dc44154e7fd3724e27e24e57e04e51e12e14e26e4bde14e2314e1ce4e4bd4fd3f14e254b,0x5e3b05e0f695e0a5e0b05e32e6cefd3f25e13fd3f35e2b05e2fd3f4554e42e5c15e0fd3dd5e44a5e14fd3e64e22e0fd2132ed42ed4e254fd3f54e5fd36c4e31,0xe026e11e04fd3de441004e7772e01443144774e07e05515774ef0000514e11e1015101440e64e223c2223b0133fd3f63e0b03e0823e99113e081e0233be233fd,0x3e73e073fd3f7353fd3f83e0f423ea13212113ed43e0fd3f93ef80fd3fa3fd3fb3e493e0fd3fc3e0b013390e023e99113e0fd3e03e3f0723300513371513ebce,0xce41403eb10012113ef70ce0fd3fd0e030e150b06e0fd3fe6e0b0066fd3d76e80e03fd3e136f2700466a26e1fd3e96ef40004e303066ce030d9e40223e74e002,0xe6d96fd3ff6e5b04e0fd4004e0a244b0224e56e1ce4e034e15b02244bafd4012e14e26e5c6244fd3e244c424e1a24e1fd3ea4ebba24e03e54e2243e24e1ba4f,0xd4024e30043e7b03e0fd4033e0b0033843e19003e083e4aa43e00fd3eb43e373fd404353fd4053e1fd2163e5fd3ee304e003ef01ce0e234e003e0fd406fd4073,0xe20e04e01e046e11e0481e0004e6b0144915194e0fd4084eb0014e71e10133014e06e40e234e3cece04e3f234fd4094e254b004e2b0004fd40a4e08005b04e82,0x4e03e6b005043fd40b334e43ef204a4e2fd3ec4eb004e03ef404434fd40c4e419cecfcefd40dce5ceb01cee00e04cfcf1e03fd3d9381cee3cf8fd3e41e0004a4,0xa0e051717151cece2121fd40e1441cece5150cf0331e3cee0fd2ea001e1001441fd3fa11cece013301410e23144340fd40f0e0cf4b0fd3a5b0e2fd3dab0e3fd4,0x10b0e0a4b0e046e1fd2186fd2eb6fd41174fd41274fd3f044fd3f54fd3fb6fd3fd6fd4136fd41466fd3ff66fd4026fd415fd416fd417fd418fd406fd40766fd4,0xcfd40fb0e01e0b21e3771e17e11e4551155115e81e701e05e311551ee5e21e401e5fd4191e60e11b217e01b2177181919185c21b05b01da5fd41a1a5a1fd41b,0x1171171e15e21511fd41c1e0dadafd41ddae5fd41edafd41f151fd4201fd4211fd4225fd4235e21e77e31e18110e61ef600e71ef100efe091eb771e17e00e71e,0xf100ec1ed0efd01917e019188b2188fd4248e39091fd1ce088a088fd4251e37117015e0151e2015101fd426108e1fd4278e10e1]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_5:List (List Nat):=[[y1D,y0,y3,y1,y2,y4],[yx,y0,y3,y1,y2,y4,ygH],[yx,y0,y2p,y3,y1,y2,y4],[y0,y2p,y3,y1,y2,y4],[yx,yk,y0,y3,y1,y2,y4],[yb,yx,y0,y3,y1,y2,y4],[yx,y0,y7,y3,y1,y2,y4],[yz,yx,y0,y3,y1,y2,y4],[yx,y0,yp,y3,y1,y2,y4],[yx,y0,yo,y3,y1,y2,y4],[yl,yx,y0,y3,y1,y2,y4],[yx,y0,y3,yg,y1,y2,y4],[yu,yx,y0,y3,y1,y2,y4],[yx,y0,y3,y8,y1,y2,y4],[yx,y0,y3,y1,y2,y4,y25],[yQ,yx,y0,y3,y1,y2,y4],[ym,yx,y0,y3,y1,y2,y4],[yx,y0,y3,y1,y5,y2,y4],[yn,yx,y0,y3,y1,y2,y4],[y1q,yk,y0,y3,y1,y2,y4],[yX,yk,y0,y3,y1,y2,y4],[yX,y0,y3,y1,y2,y4],[y33,yk,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y5b,y2,y4],[y6W,yk,y0,y3,y1,y2,y4],[y1O,yk,y0,y3,y1,y2,y4],[y1O,y0,y3,y1,y2,y4],[y1f,yk,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y2,y5c,y4],[y6X,yk,y0,y3,y1,y2,y4],[y1j,yk,y0,y3,y1,y2,y4],[y1j,y0,y3,y1,y2,y4],[yF,yk,y0,y3,y1,y2,y4],[yF,yk,y0,y3,y1,y2],[yF,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y2,yN],[yk,y0,y7,y3,y1,y2,y4],[yz,yk,y0,y3,y1,y2,y4],[yk,y0,yp,y3,y1,y2,y4],[yd,yk,y0,y3,y1,y2,y4],[yk,y0,yo,y3,y1,y2,y4],[yk,y0,y3,yg,y1,y2,y4],[yk,y0,y3,y1,y2,y1d,y4],[y19,yk,y0,y3,y1,y2,y4],[yu,yk,y0,y3,y1,y2,y4],[yk,y0,y3,y8,y1,y2,y4],[ym,yk,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y5,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_5:LN true s19_T 8 s19_d_8_5:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2267 126 [0x17e3b2b217e0fd428fd4297e09177807fd36077fd3497ef201e101f13101f1410eb55005500550ea7e30e1fd3491e50e25ed1e10e8105510ef115e1a10055005,0x50e7fd3480e0770e17ef500e010e31e002e11e00ef61a575a0752e10070fd34855fd3ed55775070fd41a2b20b22fd42a280909080f030b00b00fd352077fd42b,0x2e202f140e7fd42c00fd42d0e1fd3ac0055005500550ea770e1770e05e11e002e11e00ea1e50e25e10efd05e0fd3a75e31e052e21fd42e1155fd42ffd4305e,0x7115e02e57755775e37e05e04775e02ef3001e10155012e30e25e21e371e0fd4311e071e081e2b21e2fd41c1e7c21e0be1e0fd42b1ef6031e801e051e001e0f1,0x41ef00fd4321e2fd4331e10e471e0fd4341e091e071e271e2fd4351e60ec1ef100e61eb0e71e80ee2e170e0b211070e0c210e02b210e02fd41d20ef30107050f,0xd436001e50e22e70ef5010ef90d911070e0fd4370e070e0fd41a0e06e01da10ef30107050fd438001e50e260e4da0efa010ef204172f145fd439245a1f141722,0x1e1220e04f14f141e0f14fd43af14e0522001e1baba1dae5fd419dafd41e1fd2b81c61c61fd4260441f14e41e5041baba4ba0121e20122001e10e7fd43b00f14,0xf141031003e01fd41f11070e0911070e0810e1910e180e81e10e0107050fd43c0e8b0b00e410fd43d0e0fd4320e5b0b00ef4171e0fd1ce1e091e071e271e2fd4,0x3e1ea0e81eb91e2fd427110e61eb0e31ef100e831003e01fd42011070e0fd43f0e070e0810ef001e10e01051e10e0d10e2fd3ee0e510fd4400e0fd4330efb11e,0xf100e971e091e071e0fd4411eb0e31eff00ef8070e0fd4420e081007051e10e0f14f141e00ef0031003e01fd42110ef001e50e240ef3171e0fd4431e091e071e,0xf500b01e10fd4440e21ef100e61ed0e31ef500e4b00e0b50e0fd4220e870e0a0e070e0f030e0fd3a50e2a0e2fd42c52e10e3107050fd4450e4b0b00e150e510f,0xd4460e3b0b00e1fd43b0ef1170e0fd3520e0a0e070e1170e15fd4470e010e0fd4480edb00e06e00fd4230eda0e2fd42d52e10e540e250eaf14f140ef40b2005f,0xd449552e10edf55005e02c3e102f532e00ed5eb0efd02e0b2552e7fd44a2e002e802e040052e2f532e2c3022fd44b2e0fd44c2e76ef8002e302e50e22e3a2727,0x2a2f53c3fd44d829fd44e9282fd44f2b02b02fd450672a6a2c3c3f3dc3e12fd2192fd2ed2e26e0c3e1fd451c3e3fd452c3e1fd45322fd454fd45566fd456fd45,0x7fd45866fd4592e19005fd45a5e12c30e12fd45b220e9fd1e5005e12e40fd45c0e280e85ed0eff0c50e01e00fd44b0e0fd45c0e090e280e81e25110e0510e170,0xe210e7fd45d0e22e20ef818105fd45e5e02e40e3fd45f0e2fd4600e0fd283005e11e002e2190e0fd4610e81e30e05e40ef019050e070e0fd44a0e020ef50b90e,0x30e0fd44c0e080e2fd4610e852e20e6fd4620eff03887370a388b2388fd4638e3b00b00fd4640709090f9df7d33fcc38e0fd291803300b9b903e503b90e38e1,0xfd4650fd46600fd4670e1b0005fd4685e02e50e8fd361005e12e50e5fd4690e2fd3510e05eb0eff05e12e50e5fd4690e0b00e2fd3520e05ef600ed5e10efb0fd,0x46a0e5fd3a90e2a0e2f03005fd46b5e02e50e8fd3e5005e12e50e7b00e0fd46c0e05eb0ef01b00e05e3005500550ea70e2a0e15e12e50e5fd3510e2fd46c0e05,0xed0efc0fd46d0e3a57075a0fd44f5b20b25fd46e080909080fd351f03070b00b00fd34952e100fd2ee0fd34b55fd3ef55f14f140fd46f002e202f1400fd47000,0xfd4710e3fd4720e0fd473004a1002e01440ee4a0e01e006e11e00e71e50e2107e00a1e10e4104410ef307ae21e67e1fd4747aa01122110e21e501551e101510e,0x117e2b2177db17791778177b0177fd36077a1e5014107e2a1e101dbe30e95aa5112211fd4625e14fd4757fd4767ec1e12e11e1fd477151e27fd4787fd4797e22,0xbebe00381fd47a1fd47b101fd47cfd052fd44afd05280c3e40301e0030fd35403030fd46f01e051715171f3211c3c31e1012211bee0011001220015220e11466,0xe020e012e201660fd47d0e0fd47e0fd47f0e0fd4800fd48100fd4820e190e0fd4830e090e0fd4840e070e0500c3e10ef00d60e11b20e1c3fd4510ef101e50e2,0x10e720efb02e1f1c2e0fd4852e0fd4862e0fd44f2e80ef102ef100e450ef602eb0e4fd4870e355b05e0fd4885e0b0055fd4895e705e00e05fd48a5e44a5e10fd,0x48b5e32e5d7055305e6db5ebbbe0052ef100e25fd48cfd48d5e2006e1c3e60e070e16b20e16fd4526e00ef1070fd48e050fd449002e20e56e70ef9020ef50b80,0xe030e0fd4530e080e0fd48f0e0fd4900e080eab00e2fd4700e052e207050e8fd4770e520fd4910e0fd47d0efb15e11e002e10edfd4920e090e090e0fd4930e01,0xe50e25e60eb2e90ef70fd4940e2a0e2b00e0fd4950e0b00e0fd49605e700550e9a0e2fd497005e12e50e7b00e2fd4710e05eb0ef3190e0fd4980e090e0fd4990,0xe070e050e02e00fd49a0edc10e01e00fd4540ef101e50e210e3fd47e0efd0a0e030e0fd4550e080e090e090e070e290e280e846e2070fd49b050fd45a0e4fd2e,0xf0e2ae20e120fd49c0e0fd47f0efc190e0f9d0e070e080e17fd49d0e15fd45e0e020e0fd49e0eda0e01e00fd4560e290e2fd4650e81e30e0fd2f00e210e3fd48,0xe9aa0ef10a0e0b50e0fd4570e8f030e0b00e0b00e070e2b00e2fd4720e052e10e370fd49f050fd4680e3400ae40e520fd4a00e3fd48c0e120aa0efc0ae30]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_6:List (List Nat):=[[yk,y0,y3,y1,y5,y2],[yn,yk,y0,y3,y1,y2],[yA,yk,y0,y3,y1,y2,y4],[y0,y7,y3,y1,y2,y4,yN],[yz,y0,y3,y1,y2,y4,yN],[y0,yp,y3,y1,y2,y4,yN],[yd,y0,y3,y1,y2,y4,yN],[y0,y2J,y3,y1,y2,y4],[y0,y3,yg,y1,y2,y4,yN],[y0,y3,y1,y2,y1d,y4,yN],[y19,y0,y3,y1,y2,y4,yN],[yu,y0,y3,y1,y2,y4,yN],[y0,y3,y59,y1,y2,y4],[y0,y3,y1,yE,y2,y4],[y0,y3,y1,yE,y4],[y2I,y0,y3,y1,y4],[yk,y0,y3,y1,y2,y4],[y0,yK,y3,y1,y2,y4],[y0,y3,y21,y2,y4],[y0,y3,yr,y1,y2,y4],[y0,y3,yr,y2,y4],[y0,y3,y1,y2O,y2,y4],[yb,yF,y0,y3,y1,y2],[yb,y0,y7,y3,y1,y2,y4],[yb,yz,y0,y3,y1,y2,y4],[yb,y0,yp,y3,y1,y2,y4],[yb,yd,y0,y3,y1,y2,y4],[yb,y0,y3,yg,y1,y2,y4],[yb,y0,y3,y1,y2,y1d,y4],[yb,y19,y0,y3,y1,y2,y4],[yb,yu,y0,y3,y1,y2,y4],[yb,y0,y3,y1,y5,y2],[yF,y1k,y0,y3,y1,y2,y4],[y1k,y0,y3,y1,y2,y4],[yF,y0,y3,y1,ygI,y2,y4],[yF,y5e,y0,y3,y1,y2,y4],[y5e,y0,y3,y1,y2,y4],[yF,y0,y3,y1,y2,ygJ,y4],[yF,y2q,y0,y3,y1,y2,y4],[y2q,y0,y3,y1,y2,y4],[yF,y0,y7,y3,y1,y2,y4],[yz,yF,y0,y3,y1,y2,y4],[yF,y0,yp,y3,y1,y2,y4],[yd,yF,y0,y3,y1,y2,y4],[yF,y0,yo,y3,y1,y2,y4],[yF,y0,y3,yg,y1,y2,y4],[yF,y0,y3,y1,y2,y1d,y4],[y19,yF,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_6:LN true s19_T 8 s19_d_8_6:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2727 98 [0x5aa0f772e0fd4582fd1df0e0fd46600fd3a9b0b00b00700fd46ab00b00fd46d52e100fd2f10fd4a17fd4a25fd4a3070fd36b55fd3f05fd48100202fd4a422fd4,0x8722fd48d20e6ae1fd4a5aa7075022660e1afd4a6ae00f542e0fd4592fd1e00e0fd46700b00b0052e100fd2f205e0fd482002e20e4b00e0fd3490e070e0f030e,0x15fd4a75e2fd46b5e02e50e8fd4a6005e12e50e7b00e2fd4730e05ed0ea550ef101e271e0fd4a81ef00bee31e6fd4a91e0bd1e0bee51181e071e071e0fd4aa1e,0xf00fd4ab1e4b21fd4ac1e2bee31181e49bee2fd4adbefd4aebee231fd4af1d61ef00bd011fd4b01e04011f07f070191e0700171e0fd4b11eb01efd0fd4b21e2f,0x7e311fd4b31e490e31fd4b41e231fd4b51d6104112401e6012e10220e22bdbd0fd4a901e00fd4b60110d4e50d4fd4b7d4e62d4fd4b81e3f48f48bd01016e0f4,0x8e40e51300130e0d4e30d4fd4b9d4e22d4b02e141bd17115bd4fd4ba2bdd45bdbd1e0bdfd4bbbde3454bdbbbb5bde1171517bdbdbbfd4bc1e55e3bbe3dbbb1e1,0x2bde11bd6e2f48e4bde1bbe231d7131d7bdbbe3bdbbfd4bdbbe25bdbd5e01b2171b2171171171e161616e27718191918fd4befd4b71b0fd4bfb01fd4c06ae41f,0xd4ab1e0f48e6aafd4c11fd4c21ae51e10411fd4c37fd4c44fd4c5fd4c601e201bd00fd4770b8e20e0fd4a911fd4c7fd4c81e0fd4ac11fd4b2101bd001b8e0fd4,0xc1b8e230bdbd0110b8e50b881b8e5fd4c9b8fd4ca01bde0010e11300130e5b8fd4cbb8e23b8b0b8e01ef4001ef31bde31ecbde51fd4cc1e251b001d8fd4cdd8e,0x611fd4ce1e071e07001915e0401e0045bdbd1e00fd4cf0bdb80110bdbd4040d5d55bde117151700d5fd4d01e5015e10550e21e1015001d5e0fd4c2d5e220bde1,0x1bd0e11300130e5d5fd4d1d5e25bdbd5e001ef20b80114011c9c90191e0700171e0fd4d21eb01ef11bd0e11e50e31fd4d31e231b01c9c91e29171917117117fd,0x36d731ae1188b21fd4d418e2fd4b383e1ae4388b03b01fd4d5391ae23e21ae5f437f1e7fd1f17070b077bdbd070fd35677bdfd3f1070fd4787ae0fd4ad00f1e0,0xfd4b7f1ef1efd4d6fd4d7f1ef1e0fd4b9bdf1ebdfd4bd0f1e0ae0080908090fd4cb0fd4cc0fd4d10fd4d30e2770b00aeafd10c7f1e7fd1f27fd2927fd3567fd3,0xf17afd479ae1fd4aef1efd4b4f1efd4d8f1efd4d9f1eae1fd4dafd4dbfd4dcfd4ddae5b0edfb27fd0557fd1f37fd2937ae1fd4affd055fd4b5fd055ae80c3e40,0x80909080f030b00b00fd35207752e100705e047ae17c3e90e6fd4a600aa2c3272d6e1f78d6e12fd21d2fd2f32e26e1aafd4de829fd4df9282fd4e02b02b02fd4,0xe16ae4d6e5fd4e2d6e2aafd4e322fd4e4ae2fd4e5ae1fd10efd056fd056fd1829e1fd36efd3aafd3f2fd42eae19e1fd4e6fd056fd4e7fd056ae19e5ae1fd10f3,0x3f6438878f678e2fd21e8fd29488fd36f33fd42fae1388b23fd4e838e1fd0573fd4e9383e1ae4388b03b03fd4ea39ae3388fd4eb8e0fd4ec8e0ae3fd4edae1f7,0xefd057fd057f948fd21efd4ee8fd370fd3abfd3f3fd430ae18fd057fd4effd057fd4f0fd057fd4f1fd057ae18fd4f28fd4f38ae1fd4f4ae152e100fd2f40f035,0x75f69570fd35c55fd3f455ae0fd4f50022fd4e02b25fd4f60b20fd4f755fd4f8002aa080908090e6aef007fd4767a7511221ae81e67e1fd4f97e91e12e1fd4fa,0x2212bec3223a1be1fd4fb151abebe382d6e4231be1911bebe382bebe3232fd4f51e1517fd4fcfd4fd15fd4fefd4ff171f5911d6d61e12e2bee11be1c1c1122f0,0xdfd50015221fd501bee512d6d6c112e26e1f0dfd502121fd503bee4fd504bee10509c1f073fd505223a0c1e00e02d6e4230c1e3f073fd4e9002323001e151707,0x151c1d6e10c1c15050fd5060c1c14040f071e5012e001e101c1e12d6e60fd5070e0c1c1f07e3fd508f07e10e150a2e0fd5092e0a022fd4e02e90fd4e600223fd,0x4f000522b052e1fd4f722d4052ef6005e00fd500022c102e2d4e42ef100e22d4fd50ad4e25e0a5e0fd50b5e0a5e0b05e42b25e12fd4e22e1d7fd4e75e13fd4f1,0x5e2b05e2fd4f855bd5e2fd50c5e2fd50d552e1c15e0fd50e5e44a5e1bbfd50f5ef00bb2ef10bbe25bbfd510bbe20e05b8b83532fd4e3220ab8b8fd511fd512b8,0xe308530b80900b8b83800535300b8e052e2fd5137fd514fd51555fd516fd51707500f0d05e10b8e0fd4fab80fd50022fd518fd51922f0dfd50200fd5072e202b,0x8b80550c1c10b8e40c15e00c10e2fd51a00b8b80e05e01e052e20900553fd4eb005e6a055905595e0fd51b551e6015ed01e1015e02e9c15e3c1e45e7d8fd51cd,0x8e55e0a055fd51d5e0a5e0b00e05e02e609005538005e5bd5e82e4b805e34a05e0d5fd51e5ef0002eec150e25e409c1c93fd51f553a0c1e00e05c9c91e02fd4e,0x4230c1e3c93fd4ec005353001e151707150c1c12e01fd5201550c1b80c1c14040c91e5015e001e101fd50311c1c1015001c9c90c1e250e2fd52100c9c95afd4a,0x6ae2fd4e5ae4fd4edfd4f4aafd522ae0b05ae052e1fd2232fd2f52fd52375fd52475fd37155fd3f55fd5042fd5082fd5252fd52622fd50a22fd5102fd527fd52,0x8fd529fd52afd51a22fd521ae01e0b21e3771e17e11e544114eb01e601e0440e01e04ef601e7fd52b1101e90e11b217e01b2177181919184fd52c1b04b01fd52,0xd4c31a4a1dbe371e141414e11fd52e1e0dbe2fd52fdbdbfd530dbe1fd5311fd5321fd533141fd53444fd5354e1001e57e30e180e81efa00e31ef500efa09001e,0x9770e17e10e61ef100ec1ef200ef901907e009188b2188fd5368e3b00b00fd5370889090f681e37017014001441e101330140e38e1fd5380e344002e00440e77,0xe30e1fd3600e01e50010e3104e70e810440ef71b00044004400440e7770e17e00fd4740e01e004e11e006e10ed1e50010e5440ef90b047e04b00fd52c6b20b26,0xfd539680909080770f030a0a0fd353474740070774070fd47444fd4f94fd53a00606f1300440e7fd53b0e0fd53c1e371e0fd53d1e071e0801e1b201e1fd52e1e,0x83011fd53a11c31efa0be0e01e101e0f130e11e040e01ecfd53e1e2fd53f1e10e470e0fd5400e090e070e01eb0ec1ef200e51ef000e31e80eed40e070e0fd541,0xe070e0fd52c0e02e00db0ef40104001e50e620e0db0ef6010ef605076f134fd542554b00f1307541e1540e05f13f130e0f13fd543f13e3454001bbbb0dbe5fd,0x52bdbfd52f030d70d7030f13e405e01e4015e11bbbb5bb1e1001e1001660e6fd5440e0f13006e170e0b20e070e0c30e16b20e16fd53060ef30107040fd545001,0xe50e66e30ef9010ef50b80e030e0fd5310e070e0fd5460e070e080ef101e10e01040ecfd4fa0e110fd5470e0fd53e0ef911ef200e570e090e070e0fd5480e01e,0xf800e71ea0ef40fd5490e2a0e270e0fd54a0e0b00e07040e010e0f13f130010ef00bd0e02e00fd5320ef101e50e650efa0]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_7:List (List Nat):=[[yu,yF,y0,y3,y1,y2,y4],[yF,y0,y3,y8,y1,y2,y4],[ym,yF,y0,y3,y1,y2,y4],[yF,y0,y3,y1,y5,y2,y4],[yA,yF,y0,y3,y1,y2,y4],[y0,y7,y3,yy,y1,y2,y4],[y0,y3,yy,y1,y2,y4],[y1g,y0,y7,y3,y1,y2,y4],[y1g,y0,y3,y1,y2,y4],[y0,y3o,y3,y1,y2,y4],[y0,y7,y3,y1,y2,y5x,y4],[y3q,y0,y7,y3,y1,y2,y4],[y3q,y0,y3,y1,y2,y4],[y0,y2r,y3,y1,y2,y4],[y0,y7,y3,y1,y2,y4,ygK],[y4c,y0,y7,y3,y1,y2,y4],[y4c,y0,y3,y1,y2,y4],[y0,y7,y3,yg,y2,y4],[yu,y0,y7,y3,y2,y4],[y0,y7,y3,y8,y2,y4],[ym,y0,y7,y3,y2,y4],[y0,y7,y3,y1,y5,y2,y4],[y0,y7,y3,y1,y2,y4,y1v],[yn,y0,y7,y3,y1,y2,y4],[yA,y0,y7,y3,y1,y2,y4],[y0,y3n,y3,y1,y2,y4],[y3i,y0,y3,y1,y2,y4],[y0,y3,y1,y3p,y2,y4],[y0,y3,y1,y3r,y2,y4],[yz,y0,y3,yg,y2,y4],[yz,y0,y3,y8,y2,y4],[yz,y0,y3,y1,y5,y2,y4],[yz,y0,y3,y1,y2,y4,y1v],[yn,yz,y0,y3,y1,y2,y4],[yA,yz,y0,y3,y1,y2,y4],[y1e,y0,yp,y3,y1,y2,y4],[y0,yp,y3,y1P,y1,y2,y4],[y0,y3,y1P,y1,y2,y4],[y1b,y0,yp,y3,y1,y2,y4],[y1b,y0,y3,y1,y2,y4],[y5h,y0,yp,y3,y1,y2,y4],[y0,y3o,yp,y3,y1,y2,y4],[y0,yp,y3,y1,y3v,y2,y4],[y78,y0,yp,y3,y1,y2,y4],[y2F,y0,yp,y3,y1,y2,y4],[y2F,y0,y3,y1,y2,y4],[y0,y12,yp,y3,y1,y2,y4],[y0,y12,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_7:LN true s19_T 8 s19_d_8_7:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2573 56 [0xe070e0fd54b0e090e070e01ef000e81ef200e51ef00001ef100e8a0e030e0fd5330e070e090e070e080e290e280e81e10e0107040fd54c0e4d10e6aa0e010fd,0x54d0e0fd53f0e9ae20efd070e0f680e090e070e1170e11fd54e1eb0e71eb90e2fd5380e81ef20001ef500e4a0e0b50e0fd5340e870e0b00e070e0f030e2b00e2,0xfd53b0e0fd4a646e10e3107040fd54f0e340e3aa0e410fd5500e3fd5440e2aa0ef0170e0fd3530e0b00e070e1170e14fd5510e010e0fd5520eda0e02e00fd535,0xeab00e2fd53c0e052e10e440e350e6f13f130ef101e0881e171e0fb31ef0031e2fd4fc1e4fd5531e1881188118811881e191e4b21ef60fd5541e031e0fd5551,0xe0be1e08e1118e11fd5563fd557317f02f7ff02e217e081e07e2fd3f77e2fd4fd7797917e1b271e1f02e919177fd5587e0b0177fd5597e0a1781818fd55a181f,0xd55bfd55cfd55dfd55efd55f1e371e091e2b21ea3e01fd5601e0be1e0fd5611e0881e181e0fd1141ec31e2fd4fe1e5881151e0881141ef008e1118e11fd56226,0x228819171b219181719181fd3755b01b05fd5635fd47c4a1a4fd5644f25e2181e0855fd3af5fd3f8551fd4a85fd4ff1e22e16e181518141fd56554508878fd56,0x68fd5678fd56888cae1300303300fd4a9fd500038ca08e1fd5698e0a0a0fd56a3e503cae00e81ef8138e31e1fd56913311331efa038e21e18e41913e1113e5fd,0x56bfd56c3e1befd56d1eab001e78e111901e0331133113e11efd00881e038e11133001ef0038e2113e110e2fd37517071fd56e191b00b01908090908e10fd56f,0xa0a0fd5701e5013001fd5011e20f28e6080080e78878fd5718fd5728fd57388cce1300303300bebe038cc08e2b0088fd57488fd5758e103e003be0e7fd57600,0xfd57701ef718811881e08e41e1fd5751ef808e11e08e31e18e419bee2fd578bee23e101e7a01e78e111901e13e00fd57901331efe001e0880010881e08e01ee8,0xe11e08e310e2fd47c17071fd57a191a0a19080a0a080fd56f0b00b00fd57b0881e501fd3f9101be01e101f04e50e280080e238e0cafd115cae138e0fd37633fd,0x432fd47dfd4acfd502fd53e3893388b038e3b038e6b28e23e1cae138938e1fd57cfd57d3fd57e31e29fd57f99b219e1819e1fd5801e2f5a11f28f28fd377131f,0xd47e1fd503119933b03b0131313e1f28e1fd5813fd582338fd55a8e0ccf80cce138e0fd37833fd433fd47fbebefd53f3893388a38e7a38e2b28e23e1cce138e1,0xfd583889fd584fd5853befd58631e29fd58799b219e4fd58899881fd55b11f2b1f4411f04f04fd3791fd3fa1fd4801be1199818181a8a1f04e5fd589bebefd58,0xa3f0ffd556fd55cfd562fd5653f90b5fb4b5e130030fd354fd58b1fd58cfd58d010fd37a33fd3fb00fd481bebefd5040e13b5b50308fd58e1fd58ffd59033fd5,0x918010fd56f003b03b00e030fd576bee03aa0e0b5e003b5ef3003fd5928010301fd59390fd57d0e0fd58103fd584fd5850030fd5890bebe03e1bee003e1fd55d,0x353e0f5b3e906e1fd5946123310e02e0002e10e1343e000338215a2338010fd595020e02e3023ef30bebe3380103e1903bee33e0bee21016fd5966638bebe1fd,0x597001a3be380bee01b2016bef00fd598030be19010be380beb503e04fd557fd55e663fd16c6fb566f00f00300303300fd48266bebe0e0366003b03b00e030fd,0x5776e034a0e060e03603e00f00e20fd57e0e0fd58203befd586bee73be0331012fd59922383e0fd59a3e0b03e0803e9901033803e1b5223fd55f353e0fb63e6f,0xd37b3e10bebe0e12e0002e10e13a3e00020e02e03ef20fd58a3e3be17e0f01e21177997fd37e7e6f01e4181779e03fd59b377b0177fd59c7e0a171e13e1f01e1,0x3e2fd59d1319fd59e3fd59f319918171b21dfe4175fd37d5b05b01fd5a05fd4841a5a1fd5a11dfe319e15fd37f5e0fd435515119e22e16e13e2141fd5a2545ca,0xe130033fd37dfd5a37fd5a4fd5a50703300fd4b0fd50603e283b03caee0809eb0fd5a60a0a0fd5a70e1cce130033fd484fd5a87fd5a9fd5aa0703300f07f0703,0xe283a3ccee0809e80fd5a60b00b00fd5ab0990fd5ac00fd5ad0030338809fd5ae99b009e3cae10fd5affd5b0003300fd4b2fd507003b233b203e003caca0990f,0xd5b10e0fd5b20e23fd59d09e1809fd5b39e3a099cce10fd5b4fd5b5003300f07f07003b233b203e003cccc0fd5b10e0fd5b60990fd5b700fd5b80e1fd59e0e0f,0xd5a200b5e10e090e0fd5b90e090e0fd5a60eaa0e2fd5acb5e10e410fd5ba0e3fd3fd0e2fd5080e3b5e70fd5bb0e3b5e50e0fd5b10e490e6fd5b70ef303300500,0x3ea0e790e0a0e090e0fd5bc2e20eb10330e320e9103eb0e1fd5bd0e490ed90e0fd5be0e0a0e090e010e0fd5bf0e010e0f000e290e2fd5c00e6fd59f0e0400be0,0xeda0e2fd5ad6e20e8f07f070e260e6f00f000e6fd5b80ec90e0fd5c10e0b00e090e010e0fd5c20e010e03e390e2fd5c30e633005003ea0e42e20e4330e620e23,0xee0e72e17002fd3312e10fd5c40e2fd5c50e0da0e622fd5c62e0f3b2ef400ef502eb0e822fd5c62e2712e70e010012eaf0803e8fd5c73e0fd5c83ef810122d40,0xe8fd5c90e022f27e217e3fd29677fd3807e6b017e1b21e12e1f27e1181779177b2177b0177fd5ca7e0a173e2131fd5cb2fd5cc2e4752e70e023e9d45220050f3,0xb2e2fd5cd2e50e02ec3e8fd5ce3e0402ef200e2fd5cf0e022f3bc25b0275b22b0583959385b2575b05b25fd4864a5a4fd5d04f08e25fd242fd2435fd29735fd3,0x265e0fd43654e03e56e13e244fd5d1fd5d2fd5d3445fd5d4002e1c2002fd41d20e7c20e8107022fd5cd2ef200ef5010ef80fd5d50fd5d6020fd5d70e23e102e2,0xeb9003fd5d83e3fd5d93e00e43e1fd5da3e280ed3ef100e5102ef010fd5da0e090e280e92ef700ef31330020e08003fd5db3e3ca0e8103301e50e73e390e0fd,0x5dc0ed10ef602e7902e60ef202efa0080e2fd5dc0e92ef400e72887270fd5dd2889288b008e29088b2088a088fd5de2e20fd24403802e1fd4b62038e0f6ae708,0xe1fd5df8e10e4fd5e0020e2fd5c70fd5ce002e20eba00b5fd5e10e8f000e2b50ebfd5e20e2fd5e30e2b5e00ef40f1cfd5e47fd5e5fd5e607b5e1fd1f600fd2f7,0xd9d900d4d40b5fd5e7b5080909080fd5e8f000fd5e3fd5e9b5e90e9]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_8:List (List Nat):=[[y0,yp,y3,y1,y2,y4,y5i],[y5g,y0,yp,y3,y1,y2,y4],[y2s,y0,yp,y3,y1,y2,y4],[y2s,y0,y3,y1,y2,y4],[y0,yp,y3,yg,y1,y2,y4],[yu,y0,yp,y3,y1,y2,y4],[y0,yp,y3,y8,y1,y2,y4],[y0,yp,y3,y1,y2,y4,y25],[yQ,y0,yp,y3,y1,y2,y4],[ym,y0,yp,y3,y1,y2,y4],[y0,yp,y3,y1,y5,y2,y4],[y0,yp,y3,y1,y5,y4],[yn,y0,yp,y3,y1,y2,y4],[yA,y0,yp,y3,y1,y4],[y0,y26,y3,y1,y2,y4],[yB,y0,y3,y1,y2,y4],[y0,y3,y2L,y1,y2,y4],[y0,y3,y1,y2,y23,y4],[yd,y0,y3,y8,y1,y2,y4],[yd,y0,y3,y1,y2,y4,y25],[yQ,yd,y0,y3,y1,y2,y4],[yd,ym,y0,y3,y1,y2,y4],[yd,y0,y3,y1,y5,y4],[y1q,y0,yo,y3,y1,y2,y4],[y0,yo,y3,y1r,y1,y2,y4],[y0,y3,y1r,y1,y2,y4],[yM,y0,yo,y3,y1,y2,y4],[yM,y0,y3,y1,y2,y4],[y5l,y0,yo,y3,y1,y2,y4],[y0,y2r,yo,y3,y1,y2,y4],[y0,yo,y3,y1,y7e,y2,y4],[y5m,y0,yo,y3,y1,y2,y4],[y34,y0,yo,y3,y1,y2,y4],[y34,y0,y3,y1,y2,y4],[y0,y12,yo,y3,y1,y2,y4],[y0,yo,y3,y1,y2,y5n,y4],[y5k,y0,yo,y3,y1,y2,y4],[y2o,y0,yo,y3,y1,y2,y4],[y2o,y0,y3,y1,y2,y4],[y0,yo,y3,yg,y1,y2,y4],[y0,yo,y3,y1,y2,y1d,y4],[y19,y0,yo,y3,y1,y2,y4],[yu,y0,yo,y3,y1,y2,y4],[y0,yo,y3,y8,y1,y2,y4],[ym,y0,yo,y3,y1,y2,y4],[y0,yo,y3,y1,y5,y2,y4],[y0,yo,y3,y1,y5,y2],[yn,y0,yo,y3,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_8:LN true s19_T 8 s19_d_8_8:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2284 1 [0xe02eff00eafd5e20e0a0e2fd5e90e22ef600ecfd5ea0e5b20e4b00e3fd5eb0e020e0b500f00fd5ec0e8b50e3fd5c804002e20eabb0eda0e0fd5ed0e260ef802,0xe5a0e02e50e5b20e2b00e52ef700eafd5e30e2fd5ed0e22ed0e4fd5ee0e3fd48627072fd5ef2b02a0a2b0080909080b20a0a0b20fd5e3b52e200302e1d4d403e,0x50f17e20e6fd5f000fd5f10e13e102e30fd5f2020e53e00e43e180e090e090e080e290e280eb20b2033fd5d83efa00ef70330020e090e0b20e090e080e12b20e,0x13fd5db3e40e7103301e50e1330e33e390e2fd5df0e93efa00e53e103e4fd5f3320e43e20e33e180e0fd5f40e0fd5f50e080ef40203eff00ecfd5f60e5104001,0xe50e620e2fd5f700bb0ef40fd5f80e090e090e0fd5f90e210e7fd017e40ef50fd5fa0e4b00e120e0330e180e0fd5fb0e080e0fd5fc03ecb00e2fd5fd0e33e103,0xe90e33ea0e93ef200e1fd5fe0e5fd5ff0e020e090e0fd6000e090e0fd6010e020e0f040ee10fd5d1001e30e0fd2f80e7f040ef20f04e60ef90fd5cb0fd5d2002,0xe20e3fd602020e2b0e10e220e0b00e8b5e20e0a0e0b20e5a0e2fd5f00e420b20b50fd5e10e0b0e40e2b5b50efd0b0b00e1b00fa9fd5c9fd5cffd5d30b5e1fd1f,0x700fd2f90fd603fd60400fd487d4d4fd50a0b0e00e3b2aa0a0b200fd5eaa0a0fd5eeb5e6fd605b5e50e2fd5f600fd5fe00b0b00e0fd6060e020e0a0e0b20e0a0,0xe0b50e12b20e1f00fd5ec0e8b50e3fd5cc04002e20e820e0b00eda0e2fd5f10e260e6d4d40ef002e1b0fd607b0b0b20b0e5b50f7222fd5d42e30030d4d402b0b,0xe3a0a03e102d40e217e0dae21fd1f91e07e2b0b05177fd50c77dae4181779177b0e45fd608177a171e12e1dae1b0e1fd6091fd60a1b0e45c2e458fd60b959f,0xd60c85b0e45fd4894a5a4fd60d4c2e25fd1fafd2465fd2fbfd2fc55b0e154fd4ba4fd50d4c2e9b0e1fd60e44fd60fb0fd610b0e1cae138878fd6118e3b0e1fd4,0x8afd4bbfd50efd54338893caee38e2b0e2388a388fd61288b0e138e0b0e1b5e1fd1fb00fd2fd0b0e00fd489fd6137fd614fd615070fd48bbbbbfd50f0b5ef400,0xe280908090fd61600fd61700a0b0eb3e0fd6093e0fd60e3e383e0fd6183e0b003383ecaa3e10fd6163e4fd6193503e0fd2483e40bbbb003e1b23e0fd61a3efe0,0xf040e23bbe003e0fd61bfd61c3e341e1660e0380e1381e0006e10033bbb00bbe5f23bbfd61d1e50130016e050bbe1fd61e1e1001e10016e0fd017bbfd61fbbe2,0x2bbb20e23bbe3f04bbe5f23bbfd620bbe25bbb003e28003fd6213e08005b03e0fd6223e053edb005033fd62333bb3e0fd60a3e040e03ec4a3e10fd6173e906e0,0x3ef70bbbb3bbfd624bbe20509d7cfd7fd625d75d7b00d7e03cfcf1e0cffd60fcfcf0380e1381e000bbe10e051fd6261d7d750f04e40bbbb0d7d75050cf0331e3,0xd7e0fd2fe013001bb01f04e301e1001bb0e330bbbb3bb0fd6270e0cfcfb0e1fd610b0b0b5b0e3fd628b0e0ab0e1b5e1fd1fcfd24afd299fd2fffd629fd62afd6,0x2bfd62cfd48cfd48dbbbbfd510fd544b5edfd62dfd62efd62ffd630fd61bfd61cbbbbfd624fd627b0e0006e17006fd4526e00eddb066fd6316e0f526ef400ef9,0x20ef2066fd6316e2716e70e01001660e016e6d60fd63201e0066fd6336e0fd6346efb0fd6356e001660166d90e116e20e6fd636006e0f48e217e3fd29b77fd3,0x837e2fd48e7e2a17e1b21e1f48e5181779177fd6377e0b0177b2177a17fd6381fd6391fd63a161fd63b66fd63c6e3726e70e06fd63d6e0d92660e046e5f526e2,0xfd63e6e50e06e30e04e004e00fd63f066fd6406e0fd6416e0506ef100e6fd642006e0f52c35a275b22a58fd643959fd64485fd3825b05b05fd6455b2475a4b25,0xd6e25fd24bfd24c5fd29cfd3025fd3845e0fd4385fd4494e0fd545d6e9fd64655fd647fd64844fd649fd64afd64b44fd64c5006e1c3006fd53060ef00c30e010,0x7066fd63e6ef200ef9010ef40fd64d0fd64e060fd64f0e2fd6320fd63f006e20eb900ccfd6500ebf0400be0e0fd6510e280ef2030ef40106efe00fd6510e090e,0x280e96ef700ef31fd6520e060e0800f04fd6530ebcc0e010fd640001e50e7f040e290e0fd6540ef2010ef206e7906e60ef206ef80080e2fd6540e96ed0ed3887,0x370fd6553889388a08e2b0088fd6568e09088b26e2003033006e038e0fd018e70e28e1fd6570fd65800fd6590e1fd65a060e2fd6330fd641006e20ebb000b5fd,0x65b0ebf1700b50e8fd65c0e2fd5e80e9b5e00ef206eff00e7fd65c0e0b00e2f000e86ee0ef40fd65d0e5b20e2a0e3fd65efd65f0e16fd6600e0b500f17fd6610,0xebb50e0fd63405002e20eabb0eab00e0fd6620e920ef406e5b00e06e50e8b20e2a0e26ef700e7fd5e80e2fd6620e86e60e8fd6630e3fd38267076fd6646a6b00,0xb06a080909080fd5e8b50b20b00b00b26e200fd3030d9d9006e0f00eb0e6fd6650e0fd6660e0fd6380fd64600cae10e0fd667060edca0e080e0fd6680e0fd669,0xe080ef4060caee0ef31105001e50e260e2fd66a0e3ba0ef10fd66b0e090e090e0fd66c0e9fd013e80efb0fd66d0e2a0e060e0d9d90e180e0fd66e0e080e0fd6,0x6f0d9d90060eaa0e2fd6700e0fd63905002e20eaba0efa020ef70fd6710e060e090e0fd6720e090e0fd6730e16b20e1f28fd6740ee10fd647001e50e7c60ef20,0xf28ea0ef50fd63a0fd648006e30fd675060e4fd3040e3ae00e0a0e080e090e090e080e290e280eb60b20cc0fd6500e0ccea0ef31fd6760e060e090e0b20e090e,0x80e16b20e1f04fd6530ee10fd649001e30e0fd3050e5ae20e290e2fd6570e9f04ea0ef50fd63b0fd64a006e20e3fd677060e360e1ae10e0a0e8b5e20e0b00e0,0xb20e2b00e2fd6650e760b20b50fd65b0e3b5e40aa0efc0ae300f77fd636fd642fd64b0b5e1fd1fe00fd3060fd678fd67900fd385d9d9fd3ff0ae00fd5760e0fd,0x65800b2b0b00b00b200fd65db00b00fd663b5e6fd67ab5e50e6ae5fd67baab20ae5b50f5466fd64c6e300fd3070d9d906aa0fd5770e0fd65900b00b00f00e50e,0x1]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_9:List (List Nat):=[[yA,y0,yo,y3,y1,y2,y4],[y0,y2A,y3,y1,y2,y4],[y1p,y0,y3,y1,y2,y4],[y0,y3,y1n,y1,y2,y4],[y0,y3,y1,y2N,y2,y4],[yl,y0,y3,yg,y1,y2,y4],[yl,y0,y3,y1,y2,y1d,y4],[yl,y19,y0,y3,y1,y2,y4],[yl,yu,y0,y3,y1,y2,y4],[yl,y0,y3,y1,y5,y2],[y0,y3,yg,y1,yO,y2,y4],[y0,y3,y1,yO,y2,y4],[yW,y0,y3,yg,y1,y2,y4],[yW,y0,y3,y1,y2,y4],[yC,y0,y3,yg,y1,y2,y4],[yC,y0,y3,y1,y2,y4],[y0,y3,yv,y1,y2,y4],[y0,y3,yg,y1,y2,y4,y2U],[yH,y0,y3,yg,y1,y2,y4],[yH,y0,y3,y1,y2,y4],[y0,y3,yg,y1,y5,y2,y4],[yn,y0,y3,yg,y1,y2,y4],[ygL,y0,y3,y1,y2,y4],[y3u,y0,y3,y1,y2,y4],[y0,y2v,y3,y1,y2,y4],[y0,y3,y1,y2,yZ,y4],[y0,y3,y1,y2,yZ],[y4Z,y0,y3,y1,y2],[y0,y7i,y3,y1,y2,y4],[ygM,y0,y3,y1,y2,y4],[y0,y6Z,y3,y1,y2,y4],[y0,y3,yg,y1,y2,y4],[y0,y3,y1,y2,y1L,y4],[y0,y2w,y3,y1,y2,y4],[y49,y0,y3,y1,y2,y4],[y0,y1y,y3,y1,y2,y4],[y0,y3,y1,y2a,y2,y4],[yu,y0,y3,y1,y5,y2,y4],[yn,yu,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y11,y2,y4],[y0,y3,y1,y11,y2,y4],[yV,y0,y3,y8,y1,y2,y4],[yV,y0,y3,y1,y2,y4],[yI,y0,y3,y8,y1,y2,y4],[yI,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y2,y44,y4],[y16,y0,y3,y8,y1,y2,y4],[y16,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_9:LN true s19_T 8 s19_d_8_9:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2964 6 [0xe0fd67c0e060e0b00e0b20e0b00e0b50e16b20e1f17fd6610ebb50e0fd63c05002e20e460e4a0eab00e2fd6660e8d9d9020ef2017e0dbe21e141414477aa1db,0xe4181779177fd67d7e0b0177ae41e1dbe5fd67e1fd67f1ae85c3e458fd680959fd68185fd3875b05b05fd6825ae45c3e25fd24e5fd30a5e24ae1c3e9fd68355f,0xd684ae2fd685ae1cce138878fd6868e1fd24f8e0fd38833fd43aae138893ccee38e2b0388fd6878e0ae23e28ae2fd688ae1b5e1fd20000fd30b0fd387fd6897f,0xd68afd68b070fd389babafd40100ae0b5ef40080908090e6aedb8e0fd67eb8e0fd683b8b800408b8b8fd68cfd68db8e308330e133003e1003e0cae104fd68efd,0x68ffd69040fd2b8300303300b8e00cae4fd691fd692caea03e100baba0c6c60b8e40c6bae00c60e2fd69300b8b8221e1220e0330e133002e100ba4baa0bae5d8,0xbafd6941e8012e040bae1fd69501201e1012e0fd013e501e100c6bae3c6e4bae7d8fd696d8e524580d50fd697040a2bae022d5fd67fd5e050e0330e133002e10,0x2e140fd6982baba42baba6260f6a0baca0bae34a040bad5fd6992e200302e1d5e03e5002e100bae1c6ba0e2bae2040a3c93fd69a343a0c6e0c9e01e0c9fd684,0xc9c90330e133003e1001e141fd69b1c6c640c6c66061f280baba0c6ca0c6c64040c91e5013001c9c91f28e701e100c6e2ba0e2fd69c00c9e0ae1fd685aab5ae2,0xfd688aafd69dae0b0ae1b5e1fd201fd252fd29efd30cfd69efd69ffd6a0fd6a1fd38afd38bbabafd402fd43bb5edfd6a2fd6a3fd6a4fd6a5fd693babafd69cae,0x113e0108e1fd6a68ea00130e01fd4c3fd513fd514108813fd6a73118e0fd5af81fd6a8131fce13e201fd68e108e1fd6a6fd1cb881088fd6a98e0fd6aa8e7cde,0x10e313e00e11b8fd6abb80e31177fd0581181e07e2fd38c7e5fd51571e2fd6ac17e1b2fd5f21cd1fd6671fd68f11817e198181818179177b0177fd6ad7e0a1,0x7fd6aecdfd6afcd0e05f5c23e02fd6b08fd6a687530e1330053e00e1fd6b1b85b800523e02e0088fd6a68e7005e000fd4c4fd4c55fd516008823fd6b23238e0f,0xd5b08055002fd6902e108ce0884040fd6b3085e008e20e15885f812b25b22fd6b428cee18859575b0595fd4904a5a4fd6b542fd059e0228cece885fd33a5e0fd,0x43c54fd4c64fd517482ce2e26e1855ce844cefd6b65453f5c3e0fce3e5b23e08e13393e803e0b8003e2fcf3e0fd6a73fd6b23e70fd4c7fd5180033883e18e43e,0xafd6913e7fd6b73e0fd6b83ecfd6b9f8137fd6ba73fd6bb38e1393938393b03b039fd6bcfd6693afd6bda3fd6becae2f953d7d73fd38d33fd43dfd491fd4c8fd,0x519fd547383e083fd5d83e0cae2fd692caca3e1d73d7fd6bf3fd6c03f5d33fd18a38878fd6c18fd6c28fd6c38e303300b8b80088b28b23fd6c48fd6c58e3fd5b,0x1803e003b8008e1fd6c688fd6c78e50e1fd12233fd18b300fd6a9040eeb8e10e160fd6b70e08e00ea30b8b80e78e30e1fd6c70ef71fd6c80e0fd6c90e03e00fd,0x6ca0e0a0ef10fb733fd18c300fd6aa0fd6b30eed20fd6b80e08e00ef10880e18e00ef00fd490fd6cb707fd6ccfd6cd0fd669d2e1fd6cefd6cf080a0a08090a0a,0x9088f5ed2d2fd18d80080cfcf00b8b808fd57c00fd5b280d2cf00b8b80e3800800fd6d000fd6d10f8233fd18e300fd6ae0fd6b60e6fd6d20fd6d30e3b0b00e1,0xfd51a0e1b50fd6bf0e0fd57d0e430fd6d40e3b0b00e1fd6930e480e0a0e080e090e5a0e2fd6d00e290e080efd0fd6d50e0fd6d60e03e00fd6d70e080e090e0a0,0xe080e290e280e3f5f33f96300fd6af040e5b0e00e2b8b80e060fd6c00e0fd57e0e9b8b80e8a0e2fd6d10ef201991f831b21b21fd6d81819e25b0e45fd4921a5a,0x1fd6d911fd05be01e09e155b0e15151e22e16e19e5b0e4177b2177fd6da7e09e2177b0e2177a177fd6db7e1fd05c1e077995577b0b05151e22e1fd66a2fd6952,0x9e5b0e11f83171fd6dc171f8411fd013fd0131e12e212119e72b0e4fd6ddfd66b1afd6dea1fd6df119e122b0e1fd013e13b0e23131b0e1fb8fd05dfd05dfd191,0x9e10b0e00fd492fd6e07fd6e1fd6e2070fd494d8fd4cdd8fd51c0fd5499e10b0e00fd66bfd05dfd05dfd6e3fd6e4fd05dfd05d0fd66dfd05dfd05dd8fd6960fd,0x5d0e2809ea0a0b0edf85fd05dfd05dfd1929e1b0e1fd6e5fd6e6fd6e7fd6e89e1b0e1fd6e9fd05dfd6eafd05d9e5b0e1aedfd12cfd05efd05efd1939e1b0e19,0xe1b0e81e280017e2b0b001501fd6eb177b207780779077b0e40fd6ec077a071e1015001fd69810e95880f862b20b22fd6ed280709080b0e40fd4960a0a0fd6ee,0x52e18008805b0e104e08002e20240ebf86272fd6ef272e200302e1fd4cf2028e10909080b0e40fd66f0a0a0fd6f038002802b0e102f6af6a0b0e20e5cae10887,0x8fd1cb8e303300b8b80088b23caee08e19088a088fd6c788998e40e1fd12ffd05ffd05ffd19580080b0e00fd496fd6f17fd6f2fd6f3070fd497d5d5fd51e0800,0x80b0e00fd66ffd05ffd05ffd6f4fd6f5fd05ffd05f0fd670fd05fd5fd6990e380908090800800a090a0900b0e417e7997fd38e7e6fd6f67e0b217781779e03f9,0xc377b0177fd6f77e0a171e13e1fd6713fd69b3e3131fd6f83fd6f931991fb91b21b21fd6fa1819e258175b01fd1ce5fd4991a5a1fd6fb1e39e15fd33e5e0fd43,0xe5151e22e16e13e2131fd6fc5451fb9171fd6fd171fd13211f28f281e1fd38f131fd49a1fd520119e7381b03b01f283fd6731a3a1fd6fe119e13fd5db3e0f28f,0x28fd674f28e13e2131fd6ff3fd7003fba33fd19730033fd499fd7017fd702fd7030703300c9c903fd58033990fd6733b23fd7043b203e003c900809ec080a0a0,0xfd6c60990fd70500fd7060e1fd6f80e0fd6fc0e0b50e0fd6ff0e390e0a0e090e080e5a0e2fd705fbb33f6530e310fd7070e3b0b00e1fd52100fd5810e410fd70,0x80e3b0b00e1fd69c0e390e0fd7090ef60b0b00e390e0fd6c60e080e090e010e0fd70a0e010e0fd70b0e290e2fd70c0e6fd6f90e040e060e0fd7000e8a0e2fd70,0x6f3333f9730e8c9c90fd5820e9c9c90ef20113e0108e1fd70d8e4d1018e3013e00e01c50e08813fd70e3118e0fd5b481fd70f131fd19c13e201c5008e1fd70df,0x678e0fd7108e0fd7118811300d19138e7c5e0010013e00e11ac5c50e0fd71200fd71301177fd0601181e07e5fd40477fd49b7e11e2fd71417e1b2fd5f31fd619,0x1fd6751c511817e19818181817fd7157e0b01779177a17fd716c5c5fd7170e04fbc3e16fd7188fd70d87330fd253090038e0003e10e14a4a0043e16e0088fd70,0xd8e4fd2538e203e10e04e0008823fd7193238e0fd5b5803e003400440885050fd71a08c10e284e0080fd71b00fd71c05885fd1392b25b22fd71d28c1fd254c1e,0x8fd4ee8a5fd3915b05b05fd71e59475a4952fd061e0228c1fd254c18fd30d855fd3c55fd40555fd45a4e0fd54c82c12e26e1855c1844c1fd71ffd72054fd721,0x53fbc3e0fd19c3e5b23e08e13393e803e0a003e2fd19d3e0fd70e3fd7193e1fd2553e40f07f070033883e18e43e703eec60e23f07e003e4fd722fd13937fd723,0x73fd72438e13939383fd5f53b03b03fd725c6c63acce6fd19e3c6c63fd39233fd440fd49cf07f07fd54d383e0833ccccfd61accccfd650cce13e2c63c6fd726f,0xd7273f07fd7283e5fd710350e43e3003e10e5203efd08e30e1fd6c60efc0fd7290e590e2a0e233003e9b00eb90e2a003e4fd7113fd71a3e10e03e20e43ef7088,0xe18e00eefd72a0e3fd39137073fd72b3fd5f53b20b23fd72c38090908e1090a0a09fd13a33f98300303300c9c903fd58333fd5b63e203c90080080e3fd72d0e,0xfd72e]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_10:List (List Nat):=[[y0,y3,y8,y1,y5,y2,y4],[y0,y3,y8,y1,y5,y2],[yn,y0,y3,y8,y1,y2],[yA,y0,y3,y8,y1,y2,y4],[ygN,y0,y3,y1,y2,y4],[y5j,y0,y3,y1,y2,y4],[y0,y3l,y3,y1,y2,y4],[y0,y3,y1,y24,y2,y4],[y0,y7c,y3,y1,y2,y4],[y7o,y0,y3,y1,y2,y4],[y0,y7p,y3,y1,y2,y4],[y0,y3,y8,y1,y2,y4],[y0,y3,y1,y2M,y2,y4],[yQ,y0,y3,y1,y5,y2],[y0,y1R,y3,y1,y2,y4],[y3m,y0,y3,y1,y2,y4],[y0,y1i,y3,y1,y2,y4],[y0,y3,yT,y1,y2,y4],[ym,y0,y3,y1,y5,y2,y4],[yA,ym,y0,y3,y1,y2,y4],[y1f,y0,y3,y1,y5,y2,y4],[y0,y3,y1,y5,y2,ya,y4],[y0,y3,y1,y2,ya,y4],[yf,y0,y3,y1,y5,y2,y4],[yf,y0,y3,y1,y2,y4],[y1D,y0,y3,y1,y5,y2,y4],[y0,y12,y3,y1,y5,y2,y4],[y9,y0,y3,y1,y5,y2,y4],[y9,y0,y3,y1,y2,y4],[y0,y3,yv,y1,y5,y2,y4],[y0,y3,y1,y5,y2,yD,y4],[yt,y0,y3,y1,y5,y2,y4],[yt,y0,y3,y1,y2,y4],[yG,y0,y3,y1,y5,y2,y4],[y55,y0,y3,y1,y2,y4],[ygO,y0,y3,y1,y2,y4],[y0,ygP,y3,y1,y2,y4],[y0,y3,y2G,y1,y2,y4],[y0,y4a,y3,y1,y2,y4],[y1w,y0,y3,y1,y2,y4],[y0,y10,y3,y1,y2,y4],[y0,y3,y2h,y1,y2,y4],[y0,y3,y1,y5,y2,y4],[y0,y4d,y3,y1,y2,y4],[y1E,y0,y3,y1,y2,y4],[y0,y2i,y3,y1,y2,y4],[y0,y3,y2g,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_10:LN true s19_T 8 s19_d_8_10:=lSF (nl:=1841) (nx:=s19_x_7) (dH s19_P 2901 127 [0xfbd33fd1a0300fd7160fd71f0e4fd30e0e0fd72f0fd7300e3fd4060e1ae10e1b50fd7260e0fd5840e430fd7310e3fd61b0e130aa0e480e090e080e090e2b00e2,0xfd72d0e590e080e9aa0eaaa0fd13c33f993fd1dffd712fd71bfd720330fd25703fd30f0fd732fd73300fd39333fd40700fd57633fd72733fd58533fd5b7303fd,0x73433fd5f633fd61c33aa009b0b00b00900fd729b0b00b00fd72a009fd7350fd736090e2ae9fd737aa90900afd738fd13d33f9a3fd1e0fd713fd71cfd721330f,0xd25803fd31003300fd57733fd72833fd58633fd5b83e3aa00b00b00e5fd7390e0fd73a0e03e580e090e090e080e290e280e3fd7383e4fd717350e4330e0330e4,0x203ef90b00e2fd72e0ef301991f871b21b21fd73b1819e25fd3945b05b01fd73c5ae41e39e15e21ae11e12e16e19e5ae4177b2177fd73d7e09e2177b0177fd73,0xe7e0ae21e3779941414477aa1e1fd5f71fd61e16e19e2ae61f87171fd73f171f6011fd017fd0171e161616e29e7fd740fd5f81b0fd741b01fd7426ae4119e1fd,0x17e1fd61ffd017e2aa9e2ae6f61fd062fd062fd1a49e10fd394fd7437fd744fd745070fd396f23f23fd40900ae09e10fd5f8fd062fd062fd746fd747fd062fd,0x620fd5fafd062f23fd62000ae00809ef200aed1e280017e6aa1fd748177b207780779077fd7497e0b0077ae41e101fd62210140e3ae90f8a2b20b22fd74a280,0x709080fd3980b00b00fd74b0ae452e18008805e14ae18002e20240e7fd74c00aa0f8a373fd74d076e2003033006e18e10909080fd5fc0b00b00fd74e0ae43800,0x3803e003ae10e2ae3fd74fae1cce108878f678e19e0803300ae0088b23ccee08e2b0088fd6c6889e68e00fd73800aaf8b33fd1a630030fd398373fd750070fd3,0x9933fd40b00ae03e2fd5fc3b23fd7513b20fd5fd33fd623303aa08090809080080e3880aef00fd74cae2fd74faafd738aafd752aab00aaf8c33f2230030fd753,0xfd75400fd39a33fd40c03e103fd75533fd5fe33fd62433090090e2aa17e7997e2fd49d7e2fd7567e0b217781779e07fd7577e0b0177f9d7e0a171e1fd5ff1fd6,0x261fd6761b919e5fd758b9b9fd7591991fd1471b21b21fd75a1819e3fd31295fd39c5b05b01fd75b58175a1f681e39e2fd3125e2fd45e151fd54e1e12e16e19e,0x5fd75c5451fd147171fd75d171fd14811f04f041e1fd39d1fd40e1fd49e1be119e7fd75efd6011b0fd75fb01fd760fd76181abebe1f04e299f04e2fd653f04e1,0x9e5fd762bebefd763fd149f1ff1ffd1a90fd39cfd7647fd765fd766079e10cffd3cccf0fd4440b8b800fd601f1ff1ffd767fd768f1ff1f9fd5889e10f1fcf00b,0x8b800809e5080a0a0fd6c7009e70fd7690e0fd76a0e0fd7580e0fd75c0e0b50e0fd7620e390e0b00e090e080e2b00e2fd7690e0fd738fbff9ff9ff9b0e2fd313,0xe010fd76b0e3fd40f0e2aa0fd5890e410fd76c0e3fd6270e2aa0e290e0fd76d0ef40ae10e190e0fd6c70e080e090e010e0fd76e0e010e0fd76f0e290e2fd770,0xe6fd7590e050e020e0fd7630e5b00e2fd76a0e0fd14b33fd1ab30e1fd3140e1cfcf0e2fd58a0e5cfcf0ef60fd7710e0b50e0fd7720e870e0fd4720e0fd36452,0xe10e1fd7730fd774050fd34e0e340e250e520fd7750e3fd6290e2fd69e0efe0fd152fc0c0c0b1fd1affd206b10e0b10fd7730fd774fd776fd77701070fd3a00f,0xd3a1bdbdfd4110e3fd4a10fd4a2c4c4fd52300fd58b00c00fd778c0c0fd779fd77ac0c00fd603bdbdfd62a0fd77bfd77cc0c0b1fd1aec0c00fd678c4c4fd69f0,0xfd77d010fd77e010e1fd77ffd78000b1fd3190e0fd73200fd75300c4c4fd776fd771fd777f690bdbd00fd781abdbd00bdbdfd411b00bdc4e00bd0fd7820b0c4,0xe0fd523c4a001fc11e07e2fd2a07e0fd39e7e7fd49f7e21e1fd6021bd11fd78317e1b2fd6771c41fd6d21bd11817e19fd72f1c417a7a17e1b07fd784bdc4bd77,0xb0b017e0a170e05f212b55b52fd7852fd2050e1fd786fd787fd776fd777fd7847040a5b054b0b00e050b04a55aa005fd1552e0fd1b020e1fd31a050fd34efd77,0x6fd7770fd7880fd789040fd3a25540e050fd4a344500fd58c0020fd78a22fd78bfd78c2e0fd60422fd62b20fd67924fd6a000fd78d0fd78e0fd78f0fd7900e2f,0xd73300fd754004405e14e0055fd34ef035f472b25b22fd79128fd792959fd79385a575b05a5b0475a4b05fc22e0fd1b12fd264fd2652fd2a1fd31b2fd34a2e0f,0xd4452fd4684e0fd54ffd58d2fd5ba2e26e1fd6d355fd707fd73044fd76bfd77144500fd7840e1b5b50e1fd794fd7950e8f030e0fd53b0e0fd42cfd157f15f15b,0x10e41070fd7880fd7890e1fd4120e2fd5240e510fd7960e3fd62c0e2fd6a10ef11fd7970fd79800b5e10e4fd7780fd78a0e3fd4130e2fd5250e0b50e8b20e0fd,0x6650e0fd5f00e2b5e20fd5e70e3b5e50efd0fd799f21b6fd79afd79bfd1aeb6fd79cb600fd79dfd5910e1b6fd79eb6b5e00bbe0b5e50bae0b5e6fc3b5e1fd207,0xfd31c0fd775fd779fd77afd78bfd78c0fd7960fd3a3babafd41400fd4a4bbbbfd5260b5e10b5e00fd5e7b5e50fd605b5e40fd67ab5e20fd79f0fd7a00fd7a1,0xfd7a20e2fd73400fd75500bbbb0bae1bbe00bafd7a3f47fd7a47fd7a57fd7a6fd7a7b5fd5e7b5fd7a88fd7a99fd7aa9fd7ab8bbbbb5e3babab5e4f62b5e1fd2,0x8fd266fd2a2fd31dfd39fbabafd446fd4a0bbbbfd550b5e1fd5bbb5b5fd5e1b5e2fd65bb5e1fd6d4babafd708fd731bbbbfd76cb5bbbbbaf6333fd1b2300fd7,0xac0fd7ad0fd7ae0fd7af0e6fd77d0fd78d0e3fd4150e2fd5270e1b50b50fd7b00fd7b10e0fd5920e430fd79f0e3fd62d0e2fd6a20e490e0fd72d0e0fd6d00e0f,0xd7b20e080ef70fd15bf34f34fd1b30e410fd78e0e3fd41600fd7b30e2fd7b40e1fd5280e510fd7a00e3fd62e00fd7b50e2b50e1fd6a30e1fd7b20e290e9fd735,0xe880ef30b00e2a0e0fd2050e0fd3190e0fd5910e0b50e590e8b00e2a00f8d33fd1b430e3fd77e0fd78f0e3fd4170e2fd5290e530fd7a10e3fd62f0e2fd6a40e,0x180e2fd7b60e6fd7360ef003887370fd7b7388b5388fd7b88e39088a0889088b0fd15d33fd1b5300303300d5d503e503d5008e1fd7098e2fd76d0e4fd7b90e0f,0xd7ba0e0b50e0fd7bb0e380e0fd7690e0fd705fc4fd069fd069fd1b60e410fd7900e3fd4180e2fd52a00fd5930e410fd7a20e3fd6300e2fd6a50e390e0fd7b60e,0xf505aa0fc52b50b52fd7bc280909080b0e40ae452e100fd31f05b0e104ae1fd594002e20240e7b0ae6077b5077fd7bd7e090778077b0e2077ae21e50177b0b00,0x177aa1e101500140ebfc5272fd7be272e200302e16e1aa080909080b0e40ae43e3b0e102ae10e6b0ae3fc633fd1b838878fd7bf8e1fd2688e003300ae0088b53,0xfd7c038e2fd5bd803e003ae2088b0e2088ae200b0e100ae2b0e217e8fd3a47e7aa1fd7c1177b517781779177fd3607e0b017e0ae61e1fd6061f1316e1fd6d51f,0x131ae85f8e2b55b52fd7c228fd7c3959fd7c485f03575b05fd3525ae452e1fd26a2fd3222fd3582e0fd44724ae1fd5962fd5bf2e26e1fd6d655fd70aae76f8e6,0x76fd7c56766f00e0fd1ba6fd26b6fd3236d9d9fd4486e2aafd7c6869fd7c7968fd7c8b56b0f00e56ae0f00fd598f00e2fd5ecf00e5aafd6d7d9d9fd70bae7fd1,0x6433fd1bb38870fd7c93730fd26c03803300ae0388b50fd7ca38e2fd5c0803e003ae20889088fd6c68e0ae208e1fd70c88ae5b5e1f9e00fd1c90f03fd7847fd7,0x71f69070fd3a5b0e10fd4a6ae1b5ef60080908090e2fd73800ae3b0e3aab0e11177fd06a1e257e2b0b05fd4a715177fd7cb7e0b51778177917e0b0e65fd34917,0x7a171e12e1fd67c2f141b0e1fd7391f141b0e45f8f2b55b52fd7cc28fd7cd959fd7ce85b0e45f03475a4fd35342fd06be022fd26e2fd32522b0e15fd46b4e0fd,0x551fd5992fd5c22e26e1b0e1fd73a44fd76eb0e32f8f272fd7cf272e2fd26f232e2d4d4fd5522b0b0382939282b0e4fd7d0b52ad4d42f17e6b0b0f17fd661f17,0xe13e2d4d4fd76fb0e3fd16733fd1bd38870fd7d137300303300b8b80388b50fd7d238e2fd5c3803e003b8008e2a0889088a088fd6c788b0e108e1fd7700b0e2]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8:List (List Nat):=(((s19_d_8_0 ++ s19_d_8_1) ++ (s19_d_8_2 ++ (s19_d_8_3 ++ s19_d_8_4))) ++ ((s19_d_8_5 ++ (s19_d_8_6 ++ s19_d_8_7)) ++ (s19_d_8_8 ++ (s19_d_8_9 ++ s19_d_8_10))))
theorem s19_l_8:LN true s19_T 8 s19_d_8:=(LNa (LNa (LNa s19_l_8_0 s19_l_8_1) (LNa s19_l_8_2 (LNa s19_l_8_3 s19_l_8_4))) (LNa (LNa s19_l_8_5 (LNa s19_l_8_6 s19_l_8_7)) (LNa s19_l_8_8 (LNa s19_l_8_9 s19_l_8_10))))
def s19_x_8:=t16 s19_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_8:527=s19_d_8.length:=by decide +kernel
def s19_d_9:List (List Nat):=[[y6,y0,y3,y1,y2,y4],[ye,y0,y3,y1,y2,y4],[yw,y0,y3,y1,y2,y4],[y0,y3,y1,yq,y2,y4],[yJ,y0,y3,y1,y2,y4],[yh,y0,y3,y1,y2,y4],[yc,y0,y3,y1,y2,y4],[y0,y3,y1,y2,yS,y4],[yi,y0,y3,y1,y2,y4],[yx,y0,y3,y1,y2,y4],[yk,y0,y3,y1,y2,y4],[y0,y3,y1,y2,y4,yN],[yb,y0,y3,y1,y2,y4],[yF,y0,y3,y1,y2,y4],[y0,y7,y3,y1,y2,y4],[yz,y0,y3,y1,y2,y4],[y0,yp,y3,y1,y2,y4],[yd,y0,y3,y1,y2,y4],[y0,yo,y3,y1,y2,y4],[yl,y0,y3,y1,y2,y4],[y0,y3,yg,y1,y2,y4],[y0,y3,y1,y2,y1d,y4],[y19,y0,y3,y1,y2,y4],[yu,y0,y3,y1,y2,y4],[y0,y3,y8,y1,y2,y4],[y0,y3,y1,y2,y4,y25],[yQ,y0,y3,y1,y2,y4],[ym,y0,y3,y1,y2,y4],[y0,y3,y1,y5,y2,y4],[y0,y3,y1,y2,y4,y1v],[yn,y0,y3,y1,y2,y4],[yA,y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9:LN true s19_T 9 s19_d_9:=lSF (nl:=527) (nx:=s19_x_8) (dH s19_P 1895 106 [0xb2e1f05b2f09f0af0e9f189f19fa0f35f0ff49b0f2cb0f6bf2df6cf4af4baf1aaf1bf36b2e3f05f6df6ef2ef29f2ff30f31f4cf37f38fa1f6fb2fa2b2e9f39fa,0x3f4df70f4efa4fa5f71fa6f3af4ffd0cdb2e1f05b27f3bf50979fd0d0fd0d17fa7f1cb07b0fd0d4fa87fa9f72a7afd0d8fd0d9b2f05b2e2fd0da7f737faa7fab,0x7fd0de7f2a7b2e9fd0e0f74f51f3dfd0e4facf75f76f52f53fadf3e9e08f0adfe1f77f548fd0eefd0ef8fd0f0f78b08b0fd0f2fd0f38faefd0f5a8afd0f6fd0f,0x7f6ddfdffd0da9f559e08fd0eef79f56fd0fbf7afaffb0f7bf3f8998f57dffd102dff7cdffb1df89898989f58f40f41f42f6e7f0279f559e3fd0ef9f7d7f327f,0x437fd10c79e2fb29fd10e9e2b29b2fd10ff02f7ef02f59f02fb3f029e5f7f9e2fd1149e0b09e0fd1159e0a99f5af80f44fb499f5b9e0b29e0fb59e3b09e0fb69,0xe0a9e0fd11df2ef25f25f739e2fd11e9f5cf81f5dfd122fb7f5ef82f5f9e1f83f25fd128f25f84f25fb8f259e5f85fd12cfd12df869e07f3bf01e1fd12ffd130,0x8fd0eef5b8fb9fd132b07b0fbafbb7f33fd136a7afd137fbcf297f0178fd0ee9e0fd11e9fd1397fd13a7fbd7fd13c78998fd13df01f87f01f88f01f60f018989,0x8f61989f89f8af8bf8cfbeb0e0fd147f0fc2e1fd148fd149fbffd0f0fd14b9fd14c9fd14dfd14ef21f47fd151fd152fc0fc1afd155afc2fd157f2fc2c2faaf79,0xf7df5cfd139b0fc3b0e0f21f47f62f63fd15bf8dfd15dc2fc4c2fc5c2b0c2fd160c2fc6c2fd162b0b0f8efd164fd165f8ffd167fd168fd169b0f2bb0f90f307f,0x277f567f817b0fc3b0e3fd151b0fd16c7fd16d7fc7f27fd16ff27b0e2fd170b0e2b2fc8f27fd172f27b0e2fc9b0e29fd174f91fcafd177b0e6fd178fcbb0e1af,0xd17a7b0e0fd17bb0e0b2b0e0fd17cb0e09b0e0fd17db0e3ab0e0fd17ef31f08f08fabfd0fbf32f5dfd13ab0e2f92b0f93fccfd182f64f94f08fcdf08b0e1fd18,0x6f08fcef08b0e1fcff95fd18afd18bb0fd18cb0e47fa7dae1fd18dfd18e7fb9f96979fd190fd191f21f47fd17b7fd192fd193a7afd194fd195f4c7da7f7a7fd1,0x227f21f477b0b0f92b0fd1967fd1977f65daf97dafd19adab0dafd19bdafd19cdafd19db0b0fd19ef98fd1a0f99f9afd1a3b0fd1a4b0ae0fd1a5f4ac3e1fd1a6,0xf22fd1a8faefd1a99f9b9fd1abfd1acfd1adfc0fd1aeb0fd1afb0fd1b0fd1b1fd1b2fd1b3fd1b4f37c3c3fd0defaff43fb7fbdf62fd16cf93fd196afd1b5ae0f,0xd1b2fd1b3fd1b6c3fd1b7c3fd1b8c3fd1b9c3fd1bac3ac3fd1bbfd1bcfd1bdfd1befd1bfaafd1c0fd1c1fd1c2aafd1c3fd1c4f387f487fb07f5e7f637fcc7afd,0x1b5ae3fd1b4afd1c5f48fd1c6f48f9cf48f9df48ae2fd1c9ae2b2fd1cafd1cbfd1ccfd1cdae2fd1ceae29ae2fd1cfafd1d0ae2b0afd1d1ae2fd1d2ae0b2ae0fd,0x1d3ae19fd1d4ae1fd1d5fd1d6ae0b0ae0fd1d7ae0fa1d6d6f2af7bfd10cf82fd13cfd15bfd16dfd182fd197ae2fd1d8af67d6fd1dad6fd1dbd6fd1dcd6ae1f68,0xfd1defd1dffd1e0ae2fd1e1ae47fa9dbe1fd1e2fd1e37f33fd1e4979fd1e5fd1e67fd192fd1e7b07b0fd1e8fd1e9fd1b2fd1b3fd1d2f6f7db7f3f7f5f7f8d7f6,0x47fd1b2fd1b37aafd1d8afd1eadbfd1ebdbfd1ecdbfd1eddbfd1eedbadbfd1effd1f0fd1f1fd1f2fd1f3aafd1f4fd1f5aafd1f68f0afd1f7fd1f8fd1f9fd1fa8,0xf3bb2fa2b2e18998fd15dfc7f94f65fd1b6fd1c5f67fd1ea9e0b2e08fd1fbfd1fcb08b0fd1fdfd1fe8fd1fffd200a8afd201fd2029b2e09b2e78fd203989fd20,0x48fd205989fd206fd207fd208fd209fd20a9e0f9e9e0fd20c99b2e19e0b09e0fd20d9e0a9e0fd20eb2e19e1fc4fd16ffcdf97fd1b7fd1c6fd1dafd1eb9e2b2e7,0x9fd20f9e2fd2109e1fd211fd212fd213fd214fd215f0ffd216fd217fd218fd219fd21afa7b2e1f57fd10ff83fd13dfc5b0b0fd19afd1b8f9cfd1dbfd1ecb0e0f,0xd21bfd1fbfd21c9fd21d9fd21efd21fb2e0fd220fd221fd222afd223afd224fd225b2e5b0b2e3fd226b0b0fd227fd228fd229fd22afd22bfd22cfd22db0fd22e,0xb0fd22fb0e0fd230b0e0fd231b0b0b2b0e09b0e0fd232b0e3ab0e0fd233b2e1fd102f7efd128f87b0e1fd1b9f9dfd1dcfd1edb2e2b0e1b2e3b0e1fd234fd235f,0xd236fd237b0fd238b0e1fd239f4afd23afd23bfd23cfd23dfd23efa9b2e1f7cf59f84f88fd160fc8fd186fd19bfd1baaafd1eeae0fd23ffd1fffd2409fd2419f,0xd242fd243fd244fd221fd245b0fd246b0fd247fd248b2ecab2b2fd249fd24afd24bfd24cfd24daafd24efd24ffd250aafd251fd252ae0fd253ae0fd254aab2ae,0x9ae0fd255ae0b0ae0fd256ae0b2e1fb1fb3fb8f60fc6fd172fcefd19cae1b2e6ae1b2b2fd257fd258fd259fd25aae2fd25bae1f39cacafd0e08fd0f0fd25cfd,0x25dfd25efd25f8fb98998fd162b0b0fd19dfd1bbfd1caf68fd1ef8fd1fbcacafd260fd261caca8fd20399fd20f8fd226b0b0cafd249cafd257cab0e09e08fd26,0x2fd263a8afd264fd26599b0e0998989fd266b0fd267b0fa3fd013fd013f749e1b0e2fd268b0e2fd269fd1bcfd1cbfd1defd1f09e1b0e2fd26ab0e2b2fd24afd0,0x13fd258fd01399b0e39e4b0e5fd26bfd26cb0e1afd26d99b0e0fd26eb0e0fd26fb0e0b2b0e0fd270b0b0fd271b0e3ab0e0fd272f4df6af6af518998b0e1fd1bd,0xfd1ccfd1dffd1f18998b0e1fd24bf6afd259f6ab0e29b08989b0e19e0fd2739e0fd2749e0b29e0fd2759e2fd2719e0a9e0fd276f70f28f28f3d9e1f8eb0b0fd1,0x9efd1befd1cdfd1e0fd1f29fd2049e1fd227b0b0f28fd24cf28fd25af289e3b09e1fd277b0fd278b0f4eccccfd0e48faefd279fd27afd27bfd27c8f3389f7f98,0xf61fd164fd174fcff98fd1bfaafd1f38fd1ffccccfd27dfd27ecccc8fd20599fd2108fd228ccfd234ccfd24dccaccae08fd262fd27fb08b0fd280fd2819e0898,0x9e0ae099fd282fd283aafd284fd285fa4fd017fd017fac9e1fd165f91f95fd1a0ae2fd286ae2fd2879e1fd229fd017fd235fd017ae2fd288ae2b29e3ae399ae2,0xfd289ae2b09ae2fd28aae0fd28bae0b2ae0fd28caafd28dae0b0ae0fd28eae0fa5fd018fd018f758998f8ffcafd18af99ae18998fd22afd018fd236fd018ae18,0x989ae29aafd28fae19e0fd2909e0fd2919e0b29e0fd2929e3b09e0fd29399fd28df71f04f04f769e2f89fd167fd177fd18bf9afd1c0aafd1f49fd2069e1fd22b,0xf04fd237f04fd24ef04af049e7afd294aafd295fa6b5b5f52f58f5af85f8afd296fc0fd297fd298fd299fd29afd29bfd192fd168fd169b0b0fd18cfd1a3fd1c1,0xfd1c2aafd1e1fd1f5fd207b5fd211b5fd29cfd221b5b5fd29dfd29eb5b5fd22cfd22db5b0fd238b5fd24ffd250b5afd25bb5fd29ffd262fd2a09fd2a1fd2a2fd,0x2a39fd266b0b0fd277fd282fd283aafd28ffd294ae0b0e2ae0b0b0f3afd01bfd01bf53f40f80fd12cf8bb0e1ae2fd2a4ae2fd2a5fd208fd01bfd212fd01bb0e1,0xae2fd2a6ae2b2b0e1ae2fd2a7ae29ab0ae3b0e0ae2fd2a8ae0fd2a9ae0b2ae0fd2aaae09ae0fd2abaafd2acae0f4ff00f00fadf41f44fd12df8cf2bb0b0fd1a4,0xafd1c3ae1fd209f00fd213f00fd22ef00b0f00afd251ae1fd267b0b0fd278afd284ae6b0ab0e0fd2adb0e0fd2aeb0e0b2b0e0fd2afb0e09b0e0fd2b0b0e2fd2a,0xcfd0cdf17f17f3ef42fb4f86fbeb0f90b0e1fd1c4aafd1f6fd20af17fd214f17b0fd22fb0e1fd252aaf17b0e1fd285aafd295b0e3a]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_x_9:=t16 s19_d_9
theorem s19_n_9:32=s19_d_9.length:=rfl
def s19_d_10:List (List Nat):=[[y0,y3,y1,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_10:LN true s19_T 10 s19_d_10:=lSF (nl:=32) (nx:=s19_x_9) (dH s19_P 40 112 [0xf05b2b2f09f0af0ef18f19fa0f35f0ff49f2cf6bf2df6cf4ab2f4bb2f1ab2f1bb2f36b2f6db2f6ef2ef29f2ff30f31f4cf37f38fa1f6ffa2]) s19_cfg s19_l_9 s19_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 11:=lSr s19_B s19_l_10 (by decide +kernel)

def stop_T:=0x1abff0305888808
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,7,15),(4,7,23),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xf0f0f0f0f0f0f0f,11,[5,1,0,3,4],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=0) stop_B s19_B s19_L (by decide +kernel)) zN
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,2,1)]),(0,[(1,2,1)]),(0,[(2,2,1)]),(0,[(3,2,1)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,2,0)]),(0,[(1,2,0)]),(0,[(2,2,0)]),(0,[(3,2,0)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,1,0)]),(0,[(1,1,0)]),(0,[(2,1,0)]),(0,[(3,1,0)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(0,[(0,3,0)]),(0,[(1,3,0)]),(0,[(2,3,0)]),(0,[(3,3,0)]),(0,[(0,4,0)]),(0,[(1,4,0)]),(0,[(2,4,0)]),(0,[(3,4,0)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[3,11,15,19,23,24,26,32,33,40,41,42,43,44,45,46,47,48,49,51,53,55,56],[0,1,2,4,5,6,7,8,9,10,12,13,14,16,17,18,20,21,22,25,27,28,29,30,31,34,35,36,37,38,39,50,52,54,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[8,2048,32768,524288,0x800000,0x1000000,0x4000000,0x100000000,0x200000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x100000000000000]
def stop_QM:List Nat:=[1,2,4,16,32,64,128,256,512,1024,4096,8192,16384,65536,131072,262144,0x100000,0x200000,0x400000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 40 40 0x1ffffffffff 23 41 0x20000000000 (oL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39]]
def stop_d_11:List (List Nat):=[[y0,y3,y1,y2,y4,ygQ]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_11:LN true stop_T 11 stop_d_11:=lSF (nl:=0) (nx:=[]) (dH stop_P 43 75 [0x123e2456789ab0b1b2b3b4e2b5b6b7b8b9babbbcbdbebfc0eac1c2c3c4c5c6c7c8c9cacbcc]) stop_cfg (LN0 true stop_T 10) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 12:=lSr stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 120470203498268680
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [13, 7]⟩, ⟨.not, [16]⟩, ⟨.and, [18, 17]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 3) (p1 := 7) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127807__k14

theorem PEqualNP.Outside.V_meta_127807__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (120470203498268680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (120470203498268680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127807__k14.upper, PEqualNP.Outside.V_meta_127807__k14.lower⟩
