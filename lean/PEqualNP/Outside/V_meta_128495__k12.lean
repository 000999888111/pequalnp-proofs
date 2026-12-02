import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128495__k12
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
private lemma fq (gs:List Gate) :
    gs.countP el + gs.countP (fun q => !el q)=gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases el g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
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
theorem zN {P:SD→Prop}:∀ s∈([] : List SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:List SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:List SD} {C:List (Nat×List (Nat×Nat×Nat))} {mts xts:List Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (C16:List (List fB)) (K16:List (List KwM)) (h1:C16=t16 t.cuts:=by rfl) (h2:K16=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K16:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:List (List Nat)) (nl:Nat) (nx:List (List (List Nat))) (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by rfl) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def y0:=0xaaaaaaaaaaaaaaaa
def y1:=0xff00ff00ff00ff00
def y2:=0xcccccccccccccccc
def y3:=0xf0f0f0f0f0f0f0f0
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0x3333333300000000
def y7:=0xfafafafafafafafa
def y8:=0x8888888888888888
def y9:=0x4444444444444444
def ya:=0xeeeeeeeeeeeeeeee
def yb:=0x3300330033003300
def yc:=0xff000000ff000000
def yd:=0xc0c0c0c0c0c0c0c0
def ye:=0xfffff0f0fffff0f0
def yf:=0xaaaa0000aaaa0000
def yg:=4042322160
def yh:=2863311530
def yi:=0xffffffffcccccccc
def yj:=0xfff0fff0fff0fff0
def yk:=0xaa00aa00aa00aa00
def yl:=0x2222222222222222
def ym:=0x5500550055005500
def yn:=0xcccccccc00000000
def yo:=0xf000f000f000f00
def yp:=0xa0a0a0a0a0a0a0a0
def yq:=0xff000000ff00
def yr:=0x3333000033330000
def yt:=0xffaaffaaffaaffaa
def yu:=0xcccc0000cccc0000
def yv:=3435973836
def yw:=0xffff000000000000
def yx:=0x5050505050505050
def yy:=0xf0f00000f0f00000
def yz:=2290649224
def yA:=3233857728
def yB:=0xfa00fa00fa00fa
def yC:=0xf000f000f000f000
def yD:=0x3030303030303030
def yE:=0xf000f000f000f0
def yF:=0x7700770077007700
def yG:=0xffffffff88888888
def yH:=0xffffffffc0c0c0c0
def yI:=0xff88ff88ff88ff88
def yJ:=0xffc0ffc0ffc0ffc0
def yK:=0x33330000ffff0000
def yL:=0xff00ff00ffaaffaa
def yM:=0xff00ff00fff0fff0
def yN:=0x88aa88aa88aa88aa
def yO:=0x3300ff003300ff00
def yP:=0xcccccccc0c0c0c0c
def yQ:=0xcccccccc44444444
def yR:=0xfff0f0f0fff0f0f0
def yS:=0x7777000077770000
def yT:=0xcc00cc00cc00cc00
def yU:=4294901760
def yV:=0xee00ee00ee00ee00
def yW:=0xc0f0c0f0c0f0c0f0
def yX:=0xeecceecceecceecc
def yY:=0x5500ff005500ff00
def yZ:=0xffccccccffcccccc
def y00:=0xf3f0f3f0f3f0f3f0
def y01:=0x50505050f0f0f0f0
def y02:=0xa0a0a0aaaaaaaaa
def y03:=0x7070707070707070
def y04:=0xbbaabbaabbaabbaa
def y05:=0x3333333388888888
def y06:=0x33333333c0c0c0c0
def y07:=0xa0a0a0a0a0a0a0a
def y08:=0x2a2a2a2a2a2a2a2a
def y09:=0x33330000bbbb0000
def y0a:=0x33330000f3f30000
def y0b:=0xbb00bb00bb00bb00
def y0c:=0xffff000088880000
def y0d:=0xffff0000c0c00000
def y0e:=0x22222222aaaaaaaa
def y0f:=0x30303030f0f0f0f0
def y0g:=0xaaaaaaaa00000000
def y0h:=0xf0f0f0f000000000
def y0i:=0x50f050f050f050f0
def y0j:=0x3f003f003f003f00
def y0k:=0xff505050ff505050
def y0l:=0xaaaaaaaa0a0a0a0a
def y0m:=0xf0f0f0f050505050
def y0n:=0xfaf0faf0faf0faf0
def y0o:=0xeeee0000eeee0000
def y0p:=0x3300000033000000
def y0q:=0xcc00cc00cc00cc
def y0r:=0x2200220022002200
def y0s:=0xccff0000ccff0000
def y0t:=0x33333333f0f0f0f0
def y0u:=0x33333333aaaaaaaa
def y0v:=0xdd00dd00dd00dd00
def y0w:=0xffccffccffccffcc
def y0x:=0xcceeeeeecceeeeee
def y0y:=0xcc00ff00cc00ff00
def y0z:=0xaa000000aa000000
def y0A:=0x8080808080808080
def y0B:=0xaaa0aaa0aaa0aaa
def y0C:=0x5f005f005f005f00
def y0D:=0xc0c0c0c0c0c0c0c
def y0E:=0xfcfcfcfcfcfcfcfc
def y0F:=0xeeeecccceeeecccc
def y0G:=0x8888000088880000
def y0H:=0x55ff000055ff0000
def y0I:=0xffffff00ffffff00
def y0J:=0x5555000055550000
def y0K:=0xaaaaaaaaaaaa
def y0L:=0xffff0000cccc0000
def y0M:=0xf0f0f0f0f0f0
def y0N:=2694881440
def y0O:=0xa0f0a0f0a0f0a0f0
def y0P:=0xeeeeee00eeeeee
def y0Q:=0xaaaaaa00aaaaaa
def y0R:=0x3333303033333030
def y0S:=0xff00ff0055005500
def y0T:=0xff00ff000f000f00
def y0U:=0xc0c00000c0c00000
def y0V:=0xf0f0f000f0f0f0
def y0W:=0xcccccc00cccccc
def y0X:=0x3f3f00003f3f0000
def y0Y:=0xffff00000f0f0000
def y0Z:=0xffff000055550000
def y10:=2863267840
def y11:=4042260480
def y12:=0x2222000022220000
def y13:=0xddccddccddccddcc
def y14:=0xaa00aa00aa00aa
def y15:=0x5050f0f05050f0f0
def y16:=0x5f5f00005f5f0000
def y17:=0xbbbbbbbb88888888
def y18:=0xf3f3f3f3c0c0c0c0
def y19:=4210752250
def y1a:=0xff00ff00000000
def y1b:=0xffffffffaaaaaaaa
def y1c:=0xfffffffff0f0f0f0
def y1d:=0xcf00cf00cf00cf00
def y1e:=0xeeee00eeeeee00ee
def y1f:=0xccc0ccc0ccc0ccc
def y1g:=0xcfcf0000cfcf0000
def y1h:=0xa0a00000a0a00000
def y1i:=0xfafafafafafa
def y1j:=0xc0c0c0c0f0f0f0f0
def y1k:=0x88888888aaaaaaaa
def y1l:=0xaaaaaaaa88888888
def y1m:=0xf0f0f0f0c0c0c0c0
def y1n:=0xffaaff00ffaaff00
def y1o:=0xfff0ff00fff0ff00
def y1p:=0xd0d0d0d0d0d0d0d0
def y1q:=0x30f030f030f030f0
def y1r:=0x6666666666666666
def y1s:=0xeeee0000eeee
def y1t:=0xccc0ccc0ccc0ccc0
def y1u:=0xaaa0aaa0aaa0aaa0
def y1v:=0xaa00af00aa00af00
def y1w:=0x5150515051505150
def y1x:=0xc8fac8fac8fac8fa
def y1y:=0x33333333cccccccc
def y1z:=0xffffccccffff0000
def y1A:=0xffff0000cccc
def y1B:=0x7777777700000000
def y1C:=0x3f3f3f3f00000000
def y1D:=0x3232323232323232
def y1E:=0x7755000077550000
def y1F:=0xffaaaaaaffaaaaaa
def y1G:=0x1100110011001100
def y1H:=0xecececececececec
def y1I:=0xf2f2f2f2f2f2f2f2
def y1J:=0x3310101033101010
def y1K:=0x5555505055555050
def y1L:=0x32323232fafafafa
def y1M:=0xfafafafac8c8c8c8
def y1N:=0xffff000033330000
def y1O:=0x4c4c4c4c4c4c4c4c
def y1P:=0xdd00ff00dd00ff00
def y1Q:=0xff444444ff444444
def y1R:=0x44cc44cc44cc44cc
def y1S:=0x8a8a8a8a8a8a8a8a
def y1T:=0x3330333033303330
def y1U:=0xa000a000a000a000
def y1V:=0x7350735073507350
def y1W:=0xffffccccffffcccc
def y1X:=0xccccc0c0ccccc0c0
def y1Y:=0xaaaaa0a0aaaaa0a0
def y1Z:=0xff00ff00fffafffa
def y20:=0xb0b0b0b0b0b0b0b0
def y21:=0x7700000077000000
def y22:=0xfbf0fbf0fbf0fbf0
def y23:=0xeecc0000eecc0000
def y24:=0xaa888888aa888888
def y25:=0x5544444455444444
def y26:=0x8888aaaa8888aaaa
def y27:=0xfaaafaaafaaafaaa
def y28:=0x3000300030003000
def y29:=0x3333330033333300
def y2a:=0xbbbbb0b0bbbbb0b0
def y2b:=0x33003f0033003f00
def y2c:=2155905152
def y2d:=0x88ff88ff88888888
def y2e:=0xffccffcc55445544
def y2f:=0xc0ffc0ffc0c0c0c0
def y2g:=0xffccffcc0f0c0f0c
def y2h:=0x70707070f0f0f0f0
def y2i:=0x2a2a2a2aaaaaaaaa
def y2j:=0xe0e0e0e0e0e0e0e0
def y2k:=0xaf00af00af00af00
def y2l:=0xa2a2a2a2a2a2a2a2
def y2m:=0xcc444444cc444444
def y2n:=0xcc44cc44cc44cc44
def y2o:=0xfcccfcccfcccfccc
def y2p:=0x5550505055505050
def y2q:=0x1100ff001100ff00
def y2r:=0x7272727272727272
def y2s:=0xfafaf0f0fafaf0f0
def y2t:=0x55ff50f055ff50f0
def y2u:=0xff00ff00ff88ff88
def y2v:=0xff00ff00ffc0ffc0
def y2w:=0x77770000ffff0000
def y2x:=0xc8c8c8c8fafafafa
def y2y:=0x3f3f0000ffff0000
def y2z:=0x8888888800000000
def y2A:=0xa0aaaaa0a0aaaaa
def y2B:=0xcccccccceeeeeeee
def y2C:=0xccccccccfcfcfcfc
def y2D:=0xc0c0c0c000000000
def y2E:=0xffffffffff00ff00
def y2F:=0xdcdcdcdcdcdcdcdc
def y2G:=0x5550555055505550
def y2H:=0xc4c4c4c4c4c4c4c4
def y2I:=0x8800ff008800ff00
def y2J:=0x40f040f040f040f0
def y2K:=0xf8f8f8f8f8f8f8f8
def y2L:=0xe0e0e0e0e0e0e0e
def y2M:=0x22aa22aa22aa22aa
def y2N:=0x2222aaaa2222aaaa
def y2O:=0xee00cc00ee00cc00
def y2P:=0xcc000000cc000000
def y2Q:=0xcececececececece
def y2R:=0x88cc88cc88cc88cc
def y2S:=0xaeaeaeaeaeaeaeae
def y2T:=0xeeaaeeaaeeaaeeaa
def y2U:=0x33ff000033ff0000
def y2V:=0xaa22aa22aa22aa22
def y2W:=0xff00ff00ff00ff0
def y2X:=0x2020202020202020
def y2Y:=0xcc404040cc404040
def y2Z:=0x3700370037003700
def y30:=0xfafafa00fafafa
def y31:=0xeafaeafaeafaeafa
def y32:=0xeecccccceecccccc
def y33:=0x3030f0f03030f0f0
def y34:=0xccffc0f0ccffc0f0
def y35:=0xccccffccccccffcc
def y36:=0xff88ff8800000000
def y37:=0xff00ff00880088
def y38:=0xfafafafa50505050
def y39:=0xaaaa8888aaaa
def y3a:=0xf0f0c0c0f0f0
def y3b:=0xfafafafa0a0a0a0a
def y3c:=0xffccffccff44ff44
def y3d:=0x3300330033223322
def y3e:=0xffc0ffc000000000
def y3f:=0xff00ff00c000c0
def y3g:=0xffccffccff0cff0c
def y3h:=0x3300330033303330
def y3i:=0x808080888888888
def y3j:=3435921408
def y3k:=0xcccccccccccc
def y3l:=0xffffffff4444cccc
def y3m:=0x5050f0f0f0f0f0f0
def y3n:=0xcccccccc88880000
def y3o:=0x40404040c0c0c0c0
def y3p:=0x33330000aaaa0000
def y3q:=0x33330000f0f00000
def y3r:=0x50505050d0d0d0d0
def y3s:=0xa0a0a0a8a8a8a8a
def y3t:=0xffffffff0c0ccccc
def y3u:=0xa0aaaaaaaaaaaaa
def y3v:=0xccccccccc0c00000
def y3w:=0xcccccccc0000cccc
def y3x:=0xffffffffcccc0000
def y3y:=0x3333ffff00000000
def y3z:=4289396650
def y3A:=0xaaaa000000000000
def y3B:=0xf0f0000000000000
def y3C:=4293984240
def y3D:=0x20f020f020f020f0
def y3E:=0x5454545454545454
def y3F:=0xff888888ff888888
def y3G:=0x2200ff002200ff00
def y3H:=0x8888ff888888ff88
def y3I:=0xee000000ee000000
def y3J:=0xdddd0000dddd0000
def y3K:=0xf4f4f4f4f4f4f4f4
def y3L:=0x7700550077005500
def y3M:=0xc8c8c8c8c8c8c8c8
def y3N:=0x4444cccc4444cccc
def y3O:=0xbabababababababa
def y3P:=0x88aaffaa88aaffaa
def y3Q:=0x88888a8a88888a8a
def y3R:=0x22000f0022000f00
def y3S:=0xff5fff00ff5fff00
def y3T:=0xa000ff00a000ff00
def y3U:=0xf5fff0f0f5fff0f0
def y3V:=0xa000f0f0a000f0f0
def y3W:=0xffcfff00ffcfff00
def y3X:=0x3000ff003000ff00
def y3Y:=0xfcfff0f0fcfff0f0
def y3Z:=0x3000f0f03000f0f0
def y40:=56294136383624
def y41:=0xf0f0f0f080808080
def y42:=0x88ff000088880000
def y43:=0x30303030b0b0b0b0
def y44:=0x3a3a3a3a3a3a3a3a
def y45:=0xaaaaaaaa80808080
def y46:=0xffc8ffc8fffafffa
def y47:=0x22222222a2a2a2a2
def y48:=0x330000aabb0000
def y49:=56294136398016
def y4a:=0xc0ff0000c0c00000
def y4b:=0x330000f0f30000
def y4c:=0xffffffff70707070
def y4d:=0xff00ff0005000500
def y4e:=0xcccccccc04040404
def y4f:=0xc0c0c0c8c8c8c8c
def y4g:=0xffffffff2a2a2a2a
def y4h:=0x44444444c4c4c4c4
def y4i:=0xcccccccccc00cc00
def y4j:=0x3333333333003300
def y4k:=0xffccffcc00000000
def y4l:=0xccffccffcccccccc
def y4m:=0xffffffff00cc00cc
def y4n:=0xff33ff3300000000
def y4o:=0x5555555544444444
def y4p:=0xf0f0f0f0c0c0c0c
def y4q:=0xffff8888ffff8888
def y4r:=0xee000000ee00
def y4s:=0xee44ee44ee44ee44
def y4t:=0x7744774477447744
def y4u:=0x8800880088008800
def y4v:=0x8c8c8c8c8c8c8c8c
def y4w:=0xeaeaeaeaeaeaeaea
def y4x:=0x4c444c444c444c44
def y4y:=0x2a222a222a222a22
def y4z:=0xa000a000a000a00
def y4A:=0xf0faf0faf0faf0fa
def y4B:=0xc000c000c000c00
def y4C:=0xf0fcf0fcf0fcf0fc
def y4D:=0xa0aaa0aaa0aaa0aa
def y4E:=0xc0ccc0ccc0ccc0cc
def y4F:=0xceeeceeeceeeceee
def y4G:=0xa888a888a888a888
def y4H:=0xcceecceecceeccee
def y4I:=0xaa88aa88aa88aa88
def y4J:=0x5544554455445544
def y4K:=0xff001100ff001100
def y4L:=0xf1f0f1f0f1f0f1f0
def y4M:=0xff005500ff005500
def y4N:=0xaafafafaaafafafa
def y4O:=0xfefefefefefefefe
def y4P:=0xddccffccddccffcc
def y4Q:=0x888888aa888888aa
def y4R:=0xffffaaaaffffaaaa
def y4S:=0xaaaa0000aaaa
def y4T:=0x7777707077777070
def y4U:=0xeeeee0e0eeeee0e0
def y4V:=0x4444ff444444ff44
def y4W:=0xff00cc00ff00cc00
def y4X:=0xf3f3f0f0f3f3f0f0
def y4Y:=0xaf000f00af000f00
def y4Z:=0xa0f000f0a0f000f0
def y50:=0x3f000f003f000f00
def y51:=0x30f000f030f000f0
def y52:=0x3030000030300000
def y53:=0xc0c0f0f0c0c0f0f0
def y54:=0x3333333380808080
def y55:=0xffffff00ff88ff00
def y56:=0xfafac8c8fafa
def y57:=0xff33ff00ffbbff00
def y58:=0xffffff00ffc0ff00
def y59:=0xff33ff00fff3ff00
def y5a:=0x77007700ff88ff88
def y5b:=2290614272
def y5c:=0x8080f0f08080f0f0
def y5d:=0xffffffff77770000
def y5e:=0xf0f0f0f070707070
def y5f:=0xff00ff0077007700
def y5g:=0xffff000077770000
def y5h:=0x8080000080800000
def y5i:=0x888888888888
def y5j:=2694840320
def y5k:=0xf0f0a0a0f0f0
def y5l:=0x8080aaaa8080aaaa
def y5m:=0x2222aaaaaaaaaaaa
def y5n:=0x3030f0f0f0f0f0f0
def y5o:=0xaaaaaaaa88880000
def y5p:=0xf0f0f0f0c0c00000
def y5q:=0x32320000fafa0000
def y5r:=0xfafa0000c8c80000
def y5s:=0xaaaaa0a0aaaa
def y5t:=0xccccccccfefefefe
def y5u:=0x22222222aaaa2222
def y5v:=0x30303030f0f03030
def y5w:=0x8c8c0c0c8c8c0c0c
def y5x:=0xffffffff5050f0f0
def y5y:=0x55550000ffff0000
def y5z:=0xfafafafaf0f0f0f0
def y5A:=0x73730000f3f30000
def y5B:=0xcccc8888cccc
def y5C:=0x3f003f00ffc0ffc0
def y5D:=3233808384
def y5E:=0xffffffff3f3f0000
def y5F:=0xaaaaaaaa2a2a2a2a
def y5G:=0xff00ff003f003f00
def y5H:=0xffff00003f3f0000
def y5I:=0xc0c0c0c0c0c0
def y5J:=0xc4c44444c4c44444
def y5K:=0xffffffff0a0aaaaa
def y5L:=0xccccc0c0cccc
def y5M:=0xf0f0000ffff0000
def y5N:=0x3b3b0000bbbb0000
def y5O:=0xfafafafaaaaaaaaa
def y5P:=0xcccc000000000000
def y5Q:=0xffffffffaaaa0000
def y5R:=0x5555ffff00000000
def y5S:=0x22220000aaaa0000
def y5T:=0xf0fffff00000000
def y5U:=0xa0a0000aaaa0000
def y5V:=0x44444444cccccccc
def y5W:=0x8c8c8c8c0c0c0c0c
def y5X:=0x50500000f0f00000
def y5Y:=0xafaf00000f0f0000
def y5Z:=0xd0d05050d0d05050
def y60:=0x8a8a0a0a8a8a0a0a
def y61:=0xeeeeeeeeaaaaaaaa
def y62:=0xd0d0d0d050505050
def y63:=0xfcfcfcfcf0f0f0f0
def y64:=0x8a8a8a8a0a0a0a0a
def y65:=0x30300000f0f00000
def y66:=0xaaaaaaaa22222222
def y67:=0xf0f0f0f030303030
def y68:=0xbbbbbbbbaaaaaaaa
def y69:=0xf3f3f3f3f0f0f0f0
def y6a:=0xc0c0c0ccccccccc
def y6b:=0xc0ccccc0c0ccccc
def y6c:=0xfffffffff0f00000
def y6d:=0xc4c4c4c444444444
def y6e:=0xf5f5000055550000
def y6f:=0xf0f0505050505050
def y6g:=0xaaaa0a0a0a0a0a0a
def y6h:=0x50505050f0f05050
def y6i:=0xa0a0a0aaaaa0a0a
def y6j:=0x3333333322222222
def y6k:=0x5555555500000000
def y6l:=0x3333333330303030
def y6m:=0xf0f0f0f00000000
def y6n:=0x4f004f004f004f00
def y6o:=0x6666000066660000
def y6p:=0x6644664466446644
def y6q:=0x6600660066006600
def y6r:=0x77ff000077ff0000
def y6s:=0x770000007700
def y6t:=0x7700ff007700ff00
def y6u:=0x7474747474747474
def y6v:=0x4e4e4e4e4e4e4e4e
def y6w:=0xe4e4e4e4e4e4e4e4
def y6x:=0x44444400444444
def y6y:=0x4400440044004400
def y6z:=0xa8a8a8a8a8a8a8a8
def y6A:=0xaa00aa00aa00aa0
def y6B:=0xcc00cc00cc00cc0
def y6C:=0xf800f800f800f800
def y6D:=0xf800f800f800f8
def y6E:=0xf7f0f7f0f7f0f7f0
def y6F:=0x80f080f080f080f0
def y6G:=0x4ccc4ccc4ccc4ccc
def y6H:=0x8cc08cc08cc08cc
def y6I:=0xc8c0c8c0c8c0c8c0
def y6J:=0x2aaa2aaa2aaa2aaa
def y6K:=0x8aa08aa08aa08aa
def y6L:=0xa8a0a8a0a8a0a8a0
def y6M:=0x808080808080808
def y6N:=0xffa0ffa0ffa0ffa0
def y6O:=0xff0aff0aff0aff0a
def y6P:=0xf500f500f500f500
def y6Q:=0xf050f050f050f050
def y6R:=0xc000c000c000c000
def y6S:=0xff0cff0cff0cff0c
def y6T:=0xf300f300f300f300
def y6U:=0xfcf0fcf0fcf0fcf0
def y6V:=0xf030f030f030f030
def y6W:=0xaa0aaa0aaa0aaa0a
def y6X:=0xcc0ccc0ccc0ccc0c
def y6Y:=0x2f002f002f002f00
def y6Z:=0xa0f00000a0f00000
def y70:=0x30f0000030f00000
def y71:=0xcf8acf8acf8acf8a
def y72:=0x7530753075307530
def y73:=0xe0f0e0f0e0f0e0f0
def y74:=0x7050705070507050
def y75:=0xcc00ef00cc00ef00
def y76:=0xfefef0fefefef0fe
def y77:=0x1010f0101010f010
def y78:=0xd1d0d1d0d1d0d1d0
def y79:=0x3700000037000000
def y7a:=0xffffc8faffffc8fa
def y7b:=0x3705000037050000
def y7c:=0xff000500ff000500
def y7d:=0xffdcdcdcffdcdcdc
def y7e:=0xffcc88ccffcc88cc
def y7f:=0xae00ae00ae00ae00
def y7g:=0xaeaf0000aeaf0000
def y7h:=0x5500050055000500
def y7i:=0x22ee22ee22ee22ee
def y7j:=0x2222eeee2222eeee
def y7k:=0xfefef0f0fefef0f0
def y7l:=0x1010f0f01010f0f0
def y7m:=0xffeeeeeeffeeeeee
def y7n:=0x3737000037370000
def y7o:=0x3232fafa3232fafa
def y7p:=0xeecc0000eecc
def y7q:=0xddffccccddffcccc
def y7r:=0x7733000077330000
def y7s:=0xddcc5500ddcc5500
def y7t:=0xbbaa3300bbaa3300
def y7u:=0xaeae0000aeae0000
def y7v:=0xeeaa0000eeaa0000
def y7w:=0xfbfafbfafbfafbfa
def y7x:=0x4050405040504050
def y7y:=0xdd005500dd005500
def y7z:=0xbbaaffaabbaaffaa
def y7A:=0x1100550011005500
def y7B:=0xaaeeeeeeaaeeeeee
def y7C:=0xaaff0000aaff0000
def y7D:=0x7770777077707770
def y7E:=0xeee0eee0eee0eee0
def y7F:=0xbbb0bbb0bbb0bbb0
def y7G:=0xcf000f00cf000f00
def y7H:=0xc0f000f0c0f000f0
def y7I:=0xffffa0a0ffffa0a0
def y7J:=0xffffaa00ffffaa00
def y7K:=0x3333222233332222
def y7L:=0xffff3030ffff3030
def y7M:=0xffff3300ffff3300
def y7N:=0x5555550055555500
def y7O:=0xddddf0f0ddddf0f0
def y7P:=0x44ff40f044ff40f0
def y7Q:=0x55ff44cc55ff44cc
def y7R:=0xeeeeececeeeeecec
def y7S:=0x44444c4c44444c4c
def y7T:=0xbbbbbababbbbbaba
def y7U:=0xff00aa00ff00aa00
def y7V:=0x5555444455554444
def y7W:=0xff003300ff003300
def y7X:=0xcccc0000cccc
def y7Y:=0x5fff00005fff0000
def y7Z:=0xa0ff0000a0ff0000
def y80:=0xaf0f0000af0f0000
def y81:=0xececccccececcccc
def y82:=0xdcdcfcfcdcdcfcfc
def y83:=0xbbbb0000bbbb0000
def y84:=0xcfff0000cfff0000
def y85:=0x30ff000030ff0000
def y86:=0x3f0f00003f0f0000
def y87:=0x8a8aaaaa8a8aaaaa
def y88:=0x2a2a0a0a2a2a0a0a
def y89:=0x88aaaaaa88aaaaaa
def y8a:=0x22aa00aa22aa00aa
def y8b:=0xcccceeeecccceeee
def y8c:=0xaaaa8888aaaa8888
def y8d:=0xf0000000f0000000
def y8e:=0x3333000088880000
def y8f:=0x32323232c8c8c8c8
def y8g:=0x33333333c8c8c8c8
def y8h:=0x33330000c0c00000
def y8i:=0xffff000080800000
def y8j:=0xb3b3b3b380808080
def y8k:=0xffff00008f8f0000
def y8l:=0x7777777788888888
def y8m:=0xbbbb000088880000
def y8n:=0x77770000f7f70000
def y8o:=0xffffffff4c4ccccc
def y8p:=0xcccccccc80800000
def y8q:=0xb3b33333a0a00000
def y8r:=0x33330000b3b30000
def y8s:=0x33333333a0a0a0a0
def y8t:=0x3232fafafafafafa
def y8u:=0xfafafafac8c80000
def y8v:=55190329817850
def y8w:=0xfafa0000c8c8
def y8x:=3368601800
def y8y:=0x3700370005000500
def y8z:=0x33333333fafafafa
def y8A:=4210688000
def y8B:=0x32323232fafa3232
def y8C:=3431517320
def y8D:=0xffff000044440000
def y8E:=0xffffcccc4444cccc
def y8F:=0x7373f3f35050f0f0
def y8G:=0x3333000077770000
def y8H:=0x3f3f0000bfbf0000
def y8I:=0xffffffff44444444
def y8J:=0xffff0000d5d50000
def y8K:=56294136392362
def y8L:=0x3f3f3f3fc0c0c0c0
def y8M:=0xf3f30000c0c00000
def y8N:=3435187392
def y8O:=0x3b3bbbbb0a0aaaaa
def y8P:=56294136410352
def y8Q:=0xffff00000c0c0000
def y8R:=0xffffcccc0c0ccccc
def y8S:=0x333300003f3f0000
def y8T:=0xffffffff0c0c0c0c
def y8U:=0xff80ff80ff80ff80
def y8V:=0x7f007f007f007f00
def y8W:=0x7f7f00007f7f0000
def y8X:=0xffffffff80808080
def y8Y:=0x7070000070700000
def y8Z:=0x8f8f00008f8f0000
def y90:=1886417008
def y91:=0x7070f0f07070f0f0
def y92:=0xff88ff00ff88ff00
def y93:=0xffffffff88880000
def y94:=2004287488
def y95:=0xffff00008888
def y96:=0x80808080f0f0f0f0
def y97:=0xf8f8f8f888888888
def y98:=0x88888888f8f8f8f8
def y99:=0x8888888808080808
def y9a:=0xffff888888888888
def y9b:=0x4c4ccccc4c4ccccc
def y9c:=0xffa0ff00ffa0ff00
def y9d:=0xffffffffa0a00000
def y9e:=0xcccccccc4c4c4c4c
def y9f:=0xff00ff00ffa0ffa0
def y9g:=0xff00ff005f005f00
def y9h:=0xffff00005f5f0000
def y9i:=0x20202020a0a0a0a0
def y9j:=0x80808080a0a0a0a0
def y9k:=0xa0a0a0a0a0a0
def y9l:=0x33223322ffaaffaa
def y9m:=0xffaaffaacc88cc88
def y9n:=0xcc88cc88ffaaffaa
def y9o:=0xcccccccc00440044
def y9p:=0xb0b03030b0b03030
def y9q:=0xbbbb333300000000
def y9r:=0xf0f0f0f0a0a00000
def y9s:=0xcccccccc4444cccc
def y9t:=0xf0f0f0f05050f0f0
def y9u:=0xff00ff00ffaaff00
def y9v:=0xa0a00000f0f0f0f0
def y9w:=0x2a2a00002a2a0000
def y9x:=0xaaaa00000a0a0000
def y9y:=0xff50ff50fff0fff0
def y9z:=0x55555555aaaaaaaa
def y9A:=0xeaeaeaeac0c0c0c0
def y9B:=0xc0c0c0c040404040
def y9C:=0xcccc000044440000
def y9D:=0xffffccccffff4444
def y9E:=0xf0f0000050500000
def y9F:=0xf0f0000afaf0000
def y9G:=0xc0c0c0c0eaeaeaea
def y9H:=707406378
def y9I:=0xd5d50000d5d50000
def y9J:=0x2a2aaaaa2a2aaaaa
def y9K:=0xffc0ff00ffc0ff00
def y9L:=0xffffffffc0c00000
def y9M:=1061093376
def y9N:=0xffff0000c0c0
def y9O:=0x80808080aaaaaaaa
def y9P:=0xffffc0c0c0c0c0c0
def y9Q:=0x88880000aaaaaaaa
def y9R:=0xc0c00000f0f0f0f0
def y9S:=0xcccc00000c0c0000
def y9T:=0xff22ff22ffaaffaa
def y9U:=0xdddd000055550000
def y9V:=0xff30ff30fff0fff0
def y9W:=0xcfcf00000f0f0000
def y9X:=0x33303330fff0fff0
def y9Y:=0xfff0fff0ccc0ccc0
def y9Z:=0x7070707050505050
def ya0:=0xff88ff88ffaaffaa
def ya1:=0x2a2a2a2a0a0a0a0a
def ya2:=0xffc0ffc0fff0fff0
def ya3:=0xccc0ccc0fff0fff0
def ya4:=0xcccccccc000c000c
def ya5:=0xa2a22222a2a22222
def ya6:=0xf3f3333300000000
def ya7:=0xaaaaaaaaa0a00000
def ya8:=0xaaaaaaaa0a0aaaaa
def ya9:=0xcccccccc0c0ccccc
def yaa:=0xff00ff00fff0ff00
def yab:=0xa0a00000aaaaaaaa
def yac:=0xff0aff0affaaffaa
def yad:=0xf0f0f0ff0f0f0f0
def yae:=0x55550000f5f50000
def yaf:=0xffffccccffff0c0c
def yag:=0xcccc444444444444
def yah:=0xcccc0c0c0c0c0c0c
def yai:=0xee00ee00ee00ee
def yaj:=0xeeeeeeee00000000
def yak:=4008636142
def yal:=0xa0a0a0a000000000
def yam:=0xfafafafa00000000
def yan:=0x3322332233223322
def yao:=0xffaaffaa00000000
def yap:=0xff00ff00aa00aa
def yaq:=0xddddddddcccccccc
def yar:=0xff55ff55ff00ff00
def yas:=0xfc00fc00fc00fc
def yat:=0xfcfcfcfc00000000
def yau:=4244438268
def yav:=0xffffffffffccffcc
def yaw:=4291624908
def yax:=0xffccffccff00ff00
def yay:=0xff00ff00cc00cc
def yaz:=0xff00ff00ffccffcc
def yaA:=0xff33ff33ff00ff00
def yaB:=0xfff0fff000000000
def yaC:=0xff00ff00f000f0
def yaD:=0xcfcfcfcfcccccccc
def yaE:=0xff0fff0fff00ff00
def yaF:=0xcc00cc00cccccccc
def yaG:=0xffffaaaaaaaaaaaa
def yaH:=0xfffff0f0f0f0f0f0
def yaI:=0xaaaaaaaa0000aaaa
def yaJ:=0xf0f0f0f00000f0f0
def q9:=[y3,y1]
def qu:=[y1,y4]
def q0o:=[y0,y2]
def q0u:=[y2,y3]
def q1V:=[y0,y3]
def q1:=y3::qu
def q4:=[y1,y4,y5]
def qc:=y7::qu
def qf:=y0::q0u
def ql:=y2::q9
def qo:=[y2,y1,ye]
def qr:=[y0,y2,y1]
def qy:=y0::q9
def qM:=[y3,y1,y5]
def qS:=[y3,yc,y1]
def qU:=[y1,yj,y4]
def qX:=[y1,y4,ye]
def q0y:=[y2,y3,y4]
def q18:=[yJ,y4,y5]
def q1p:=[yj,y4,y5]
def q1q:=[y2,y1,yj]
def q1A:=y2::qu
def q3:=y0::ql
def q7:=y3::q4
def q8:=y0::q1
def qa:=y2::q1
def qd:=y0::q1A
def qh:=y2::qX
def qi:=y0::q0y
def qn:=[y0,y2,y3,yc]
def qH:=[y3,y1,y4,yi]
def qK:=y1::q1p
def qQ:=[y1,y4,y5,yi]
def qW:=y7::q4
def q0a:=[y3,y1,yt,y4]
def q0l:=[y0,y2,y1,yR]
def q0r:=[y3,yI,y4,y5]
def q0t:=y0::qo
def q0w:=[y3,y1o,y4,y5]
def q0A:=ya::q1
def q0C:=[y0,y2,yC,y3]
def q0D:=[y0,y2,yc,y1]
def q0E:=[y1,y4,y5,yH]
def q0F:=[y3,y1,y0d,y5]
def q0G:=y9::q1
def q0K:=y0::ya::q9
def q0Y:=[y2,y3,y1,yj]
def q14:=[y0,y2,y7,y1]
def q16:=[y3,y1,yw,y5]
def q1a:=y0::yd::q9
def q1b:=[y0,ya,y3,y4]
def q1K:=y2::qM
def q1Q:=[y0,y2,y7,y4]
def q1R:=[y3,yL,y4,y5]
def q29:=y2::qc
def q0:=y2::q7
def q2:=y0::qa
def q6:=y0::q1K
def qg:=y0::y2::qS
def qk:=y2::qW
def qq:=y0::y2::q4
def qs:=y0::q0A
def qt:=y0::q29
def qz:=y0::y2::y00::qu
def qA:=[y2,y3,y1,y4,yH]
def qB:=y6::q8
def qC:=y2::y3::q18
def qG:=[y0,y2,y3,y4,y5]
def qI:=y0::y2::yC::q9
def qJ:=y0::y2::y0n::qu
def qZ:=y0::y2::ya::q9
def q02:=y2::y3::qc
def q05:=[y0,y2,y3,y4,y0I]
def q06:=y0::yW::q1A
def q0c:=y0::yd::q1
def q0f:=y0::qh
def q0h:=[y2,y3,y7,y1,y5]
def q0j:=[y3,y1,y4,y5,yG]
def q0m:=[y0,y2,yc,y1,yR]
def q0n:=[y2,y3,y1Z,y4,y5]
def q0p:=[y0,y2,y3,yj,y4]
def q0q:=y0::q7
def q0s:=[y0,y2,y3,y1,yi]
def q0v:=[y2,y3,yt,y4,y5]
def q0x:=y0::y2::yV::q9
def q0B:=yf::qa
def q0L:=y0::yu::q1
def q0M:=y0::y2::y1p::q9
def q0S:=y0::y2::y2s::qu
def q10:=[y2,y3,y1,yt,y5]
def q1e:=y0::y2::qU
def q1j:=[y3,y1,yI,y4,y5]
def q1r:=[y0,y2,y7,yc,y1]
def q1u:=y0::y2::y0v::q9
def q1v:=y0::y2::y1d::q9
def q1w:=y0::y2::y0o::q9
def q1x:=[y0,y2,yV,y3,y4]
def q1y:=[y0,y2,ya,y3,yc]
def q1B:=y9::q8
def q1C:=y0::y2::y23::q9
def q1D:=[y0,y2,yX,y3,y4]
def q1F:=[y0,y2,y3,yc,yZ]
def q1J:=y0::y2::y1H::q9
def q1N:=[y2,y3,y1,y0Z,y5]
def q1P:=y0::yu::ql
def q23:=[y0,y2,y1,y4,yi]
def q24:=yk::q3
def q25:=y0::y2::yX::qu
def q27:=y0::y2::yc::qu
def q28:=y0::y2::yX::q9
def q2c:=[y3,y1,yt,y4,y5]
def q2e:=[y0,y2,y3,yM,y4]
def q5:=y0::q0
def qb:=y2::y3::qW
def qe:=y0::y2::qH
def qj:=y0::y2::q0A
def qp:=y2::q2c
def qv:=y0::y2::q16
def qw:=y0::y2::q0r
def qD:=[y0,y2,y3,y1,y4,yG]
def qF:=[y0,y2,y3,yM,y4,y5]
def qL:=[y2,y3,y1,y4,y5,y1b]
def qN:=y0::y2::y3::yc::qu
def qO:=y2::yy::q7
def qP:=y0::y2::q1R
def qR:=y0::y2::yX::q1
def qT:=y0::y2::y3::y0E::qu
def qV:=[y0,y2,y3,y1n,y4,y5]
def qY:=[y2,y3,y1,y4,y5,y1c]
def q00:=y0::y2::yC::q1
def q01:=[y2,y3,y7,y1,y4,yi]
def q07:=y0::y2::yy::qM
def q0b:=y0::y2::y0s::q1
def q0d:=y0::yn::q7
def q0e:=[y0,y2,y3,y1,y4,y1W]
def q0g:=[y0,y2,y3,y1,y0c,y5]
def q0i:=y6::q2
def q0k:=[y0,y2,y3,y0T,y4,y5]
def q0z:=y0::y2::y3::qU
def q0H:=y0::y0b::y2::y22::qu
def q0I:=[y0,y2,y3,y1,y0w,y4]
def q0J:=[y0,y2,y3,y1,y4,y0I]
def q0N:=yb::y9::y0::y00::qu
def q0O:=y0::y2::yX::y0n::qu
def q0P:=y0::y2::y0F::q1
def q0Q:=[y0,y2,y3,y1,yZ,y4]
def q0R:=[y0,y2,yc,y1,yR,y4]
def q0T:=[y0,y2,y3,y1,y1z,y5]
def q0U:=y6::y0::y3::y18::qu
def q0V:=[y0,y2,y3,y1,y0Y,y5]
def q0W:=[y0,y2,y3,y0S,y4,y5]
def q0X:=[y0,y2,y3,y1,y0L,y5]
def q0Z:=[y0,y2,y7,y1,y4,yi]
def q12:=y0::y2::yV::q1
def q13:=y0::y2::yy::q1
def q15:=y6::y0::y3::qc
def q17:=y0::yd::y2::q4
def q19:=[y2,y3,y7,y1,yw,y5]
def q1c:=y0::yT::qa
def q1d:=y0::yu::qa
def q1f:=[y2,y3,y1,yL,y4,y5]
def q1g:=[y2,y3,y1,yM,y4,y5]
def q1i:=y0::y0b::qa
def q1k:=y8::q2
def q1z:=y0::y2::y1P::q1
def q1E:=y0::y2::y2O::q1
def q1G:=y0::y2::y0v::q1
def q1H:=yk::q2
def q1I:=y0::y2::y13::q1
def q1L:=y6::y0::y17::q1
def q1S:=y6::y8::q8
def q1T:=y3::y7::qQ
def q1U:=y0::yd::q7
def q1W:=[y0,y2,y3,y1,y1Q,y4]
def q1X:=[y0,y2,y3,yc,y1,y1Q]
def q1Y:=y0::y04::y2::y00::qu
def q1Z:=[yo,y0,y2,y3,yc,y1F]
def q20:=[y0,y2,y3,y1,y1F,yZ]
def q21:=[y0,y2,y3,yc,y1,y1F]
def q22:=[y0,y2,y3,y1,y4,y4R]
def q26:=y9::q2
def q2a:=y0::y2::y3::qX
def q2b:=[y2,y3,y1,yt,y0c,y5]
def q2d:=[y2,y3,yt,y2e,y4,y5]
def q2f:=[y0a,y0,y2,y1,yj,y5]
def q2h:=y0::y2::ya::y0n::qu
def q2i:=y0::y2::yV::y0o::q9
def q2j:=y0::y2::y3I::yV::q9
def q2k:=y9::yk::y2::y0n::qu
def q2l:=y0::y2::y0o::ya::q9
def q2m:=y0::y04::qa
def q2n:=y0::y0y::qa
def q2o:=[y0,y2,y3,yc,y1,yZ]
def qm:=y0::y2::y3::qQ
def qx:=[y0,y2,y3,y1,yw,y4,y5]
def qE:=y0::yd::q0
def q03:=y0::yn::q0
def q04:=y0::y2::y0h::q7
def q08:=[y0,y2,y3,y1,y0w,y4,y5]
def q09:=[y0,y2,y3,y1,y4,y5,y2E]
def q11:=y8::q5
def q1h:=y0::yu::q0
def q1l:=[y0,y2,y3,y1,y2e,y4,y5]
def q1m:=[y0,y2,y3,y1,y2g,y4,y5]
def q1n:=[y0,y2,y3,y1,y0Z,y4,y5]
def q1o:=[y0,y2,y3,y1,y0Y,y4,y5]
def q1s:=[y2,y3,y7,y1,y4,y5,yG]
def q1t:=[y2,y3,y1,yt,y4,y5,yG]
def q1M:=[y2,y3,y7,y1,yw,y4,y5]
def q1O:=y0::y2::y0m::q7
def q2g:=y0::y2::y3::qK
def s0_T:=0x2e2e2e2e2e2e2e2e
def s0_R:=[0,1,2]
def s0_E:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s0_PM:=[2,4,8,32]
def s0_QM:=[1,16,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
def s0_P:List (List Nat):=[]
def s0_d_2:=[qf]
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 3:=by
  have z:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
  have tp:TP true s0_R s0_T s0_t:=mTP2 z
  have c:=mDC2 s0_B tp 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16
  have l2:=lSF2 s0_d_2 0 [] (dH s0_P 0 0 []) c (LN0 true s0_T 1)
  exact lSr2 s0_B l2

def s1_T:=0x2c2c2c2c2c2c2c2c
def s1_R:=[0,1,2]
def s1_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s1_PM:=[4,8,32]
def s1_QM:=[1,2,16,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
def s1_P:=[[0,1,2,3]]
def s1_d_1:=[[y2,y2j],[y2F,y3]]
def s1_x_1:=t16 s1_d_1
def s1_d_2:=[[y2,ya,y3],yl::q0u,yp::q0u,yx::q0u]
def s1_x_2:=t16 s1_d_2
def s1_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=by
  have z:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
  have tp:TP true s1_R s1_T s1_t:=mTP2 z
  have c:=mDC2 s1_B tp 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16
  have l1:=lSF2 s1_d_1 0 [] (dH s1_P 0 0 []) c (LN0 true s1_T 0)
  have n1:2=s1_d_1.length:=rfl
  have l2:=lSF2 s1_d_2 2 s1_x_1 (dH s1_P 2 2 [1]) c l1 n1
  have n2:4=s1_d_2.length:=rfl
  have l3:=lSF2 s1_d_3 4 s1_x_2 (dH s1_P 4 4 [291]) c l2 n2
  exact lSr2 s1_B l3

def s2_T:=0xacacacacacacacac
def s2_R:=[0,1,2]
def s2_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s2_PM:=[4,8,32,128]
def s2_QM:=[1,2,16,64]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
def s2_P:List (List Nat):=[]
def s2_d_2:=[qf]
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 3:=by
  have z:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
  have tp:TP true s2_R s2_T s2_t:=mTP2 z
  have c:=mDC2 s2_B tp 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16
  have l2:=lSF2 s2_d_2 0 [] (dH s2_P 0 0 []) c (LN0 true s2_T 1)
  exact lSr2 s2_B l2

def s3_T:=0x2828282828282828
def s3_R:=[0,1,2]
def s3_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s3_PM:=[8,32]
def s3_QM:=[1,2,4,16,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
def s3_P:=[[0,1,2,3]]
def s3_d_1:=[[y8,yp],[y07,yl]]
def s3_x_1:=t16 s3_d_1
def s3_d_2:=[y8::q1V,yl::q1V,yp::q0o,y07::q0o]
def s3_x_2:=t16 s3_d_2
def s3_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=by
  have z:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
  have tp:TP true s3_R s3_T s3_t:=mTP2 z
  have c:=mDC2 s3_B tp 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16
  have l1:=lSF2 s3_d_1 0 [] (dH s3_P 0 0 []) c (LN0 true s3_T 0)
  have n1:2=s3_d_1.length:=rfl
  have l2:=lSF2 s3_d_2 2 s3_x_1 (dH s3_P 4 4 [257]) c l1 n1
  have n2:4=s3_d_2.length:=rfl
  have l3:=lSF2 s3_d_3 4 s3_x_2 (dH s3_P 4 4 [291]) c l2 n2
  exact lSr2 s3_B l3

def s4_T:=0xae00ae00ae00ae0
def s4_R:=[0,1,2,3]
def s4_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:=[(39321,4,[0,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(43605,4,[1,0,2],false)]
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,1)]),(2,[(1,0,1)]),(3,[]),(2,[(2,0,1)]),(1,[(2,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(2,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
def s4_PM:=[32,64,128,512,2048]
def s4_QM:=[1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
def s4_P:=[[1,0,3,4,13,9,10,11,12,2,5,6,7,8,14,15],[16,17,18,19]]
def s4_d_3:=[yB::qf,y0B::ql,y2G::ql,yE::yo::q0o]
def s4_x_3:=t16 s4_d_3
def s4_d_4:=[yp::q3,[y0,y2,y3,y7,y1],y07::q3,yx::q3,q24,[y0,y2,y3,y1,yt],qI,y0::q0Y,yE::q3,yo::q3]
def s4_x_4:=t16 s4_d_4
def s4_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 6:=by
  have z:∀ s∈s4_Z,SP true s4_R s4_T s:=zE 0 1 s4_B s3_B s3_L (zS 0 s4_B s3_B s3_L (zS 2 s4_B s1_B s1_L (zE 0 3 s4_B s1_B s1_L (zN))))
  have tp:TP true s4_R s4_T s4_t:=mTP2 z
  have c:=mDC2 s4_B tp 10 2047 5 11 2048 17600780175361 0x7fffffffffffff s4_PM s4_QM s4_C16 s4_K16
  have l3:=lSF2 s4_d_3 0 [] (dH s4_P 0 0 []) c (LN0 true s4_T 2)
  have n3:4=s4_d_3.length:=rfl
  have l4:=lSF2 s4_d_4 4 s4_x_3 (dH s4_P 34 37 [0x1092123610ab01210b1b22137203802024204]) c l3 n3
  have n4:10=s4_d_4.length:=rfl
  have l5:=lSF2 s4_d_5 10 s4_x_4 (dH s4_P 25 34 [0x51e06784b3b4330e250050e0b5b6b7b8]) c l4 n4
  exact lSr2 s4_B l5

def s5_T:=0x8282828282828282
def s5_R:=[0,1,2]
def s5_E:=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s5_PM:=[2,128]
def s5_QM:=[1,4,8,16,32,64]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
def s5_P:=[[0,1,2,3]]
def s5_d_1:=[[y07,y8],[yl,yp]]
def s5_x_1:=t16 s5_d_1
def s5_d_2:=[y8::q1V,yl::q1V,yp::q0o,y07::q0o]
def s5_x_2:=t16 s5_d_2
def s5_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=by
  have z:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
  have tp:TP true s5_R s5_T s5_t:=mTP2 z
  have c:=mDC2 s5_B tp 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16
  have l1:=lSF2 s5_d_1 0 [] (dH s5_P 0 0 []) c (LN0 true s5_T 0)
  have n1:2=s5_d_1.length:=rfl
  have l2:=lSF2 s5_d_2 2 s5_x_1 (dH s5_P 4 4 [272]) c l1 n1
  have n2:4=s5_d_2.length:=rfl
  have l3:=lSF2 s5_d_3 4 s5_x_2 (dH s5_P 4 4 [291]) c l2 n2
  exact lSr2 s5_B l3

def s6_T:=0x9bd09bd09bd09bd0
def s6_R:=[0,1,2,3]
def s6_E:=[(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:=[(61680,4,[3,0,1],true),(21845,3,[2,3,1],false),(43690,3,[1,3,2],false),(65280,4,[2,1,0],true),(13107,3,[3,2,0],false),(52428,3,[0,2,3],false)]
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,2,0)]),(3,[(3,1,0)]),(0,[(0,2,0)]),(4,[]),(5,[]),(0,[(3,1,0)])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[4,6,7,8,9,11,12,15],[0,1,2,3,5,10,13,14])
def s6_PM:=[16,64,128,256,512,2048,4096,32768]
def s6_QM:=[1,2,4,8,32,1024,8192,16384]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
def s6_P:=[[1,0,2,3,7,8,5,4,12,14,15,10,13,11,20,21],[22,6,16,17,18,19,25,26,29,31,36,39,23,24,27,28],[30,32,33,34,9,35,37,38,40,41,42]]
def s6_d_3:=[y9::y1p::q9,y3D::qr,yl::y0b::q9,y6n::qf,y0C::y0O::q0o,[y1q,y0,y2,y1d]]
def s6_x_3:=t16 s6_d_3
def s6_d_4:=[y03::q3,yF::q3,yx::y8::ql,yb::y8::qy,yk::y2::ya::q9,y0::yd::ya::q9,y0::y2::y2j::q9,q0x,q0M,q1u,yl::y9::q9,yl::ym::ql,yl::y0::yT::q9,y0::y20::ql,y0::y0b::ql,y9::yp::ql,yD::y9::qy,y0C::q3,y0C::qf,ym::yp::ql,y0::y2k::ql,yx::yk::ql,y0i::q3,y0O::q3,y0O::qr,y0j::q3,yb::q1a,q1v,[y0,y2,y1d,y3],yD::y0::yT::q9,y1q::q3,y1q::qr,y0::yW::ql]
def s6_x_4:=t16 s6_d_4
def s6_d_5:=[y8::q3,qZ,yl::q3,y9::q3,yp::q3,yx::q3,q24,ym::q3,y0::yd::ql,yD::q3,y0::yT::ql,yb::q3,qI]
def s6_x_5:=t16 s6_d_5
def s6_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 7:=by
  have z:∀ s∈s6_Z,SP true s6_R s6_T s:=zS 4 s6_B s1_B s1_L (zS 0 s6_B s0_B s0_L (zS 1 s6_B s2_B s2_L (zS 8 s6_B s1_B s1_L (zS 0 s6_B s0_B s0_L (zS 2 s6_B s2_B s2_L (zN))))))
  have tp:TP true s6_R s6_T s6_t:=mTP2 z
  have c:=mDC2 s6_B tp 10 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s6_PM s6_QM s6_C16 s6_K16
  have l3:=lSF2 s6_d_3 0 [] (dH s6_P 0 0 []) c (LN0 true s6_T 2)
  have n3:6=s6_d_3.length:=rfl
  have l4:=lSF2 s6_d_4 6 s6_x_3 (dH s6_P 37 43 [0xb01b2020b028223b1800277913707796e0a316b666a]) c l3 n3
  have n4:33=s6_d_4.length:=rfl
  have l5:=lSF2 s6_d_5 33 s6_x_4 (dH s6_P 263 66 [0xe02011b0030b2040e084b10402e09200a5b7112b82320e02011b9030ba0e04b30b4b552200211c1232c20204b3bb24bc11050401003300c3c40bb1e000bd171,0x1252401232c58201e0be20e0504011c602900be03002e0524221e02c7c8002b4bd202033c90202a41141433ca1e044bf02201141553e05cbcc5bc41e0c051602,0x24b533441e04cdce434c03e043b6022033511cf43b15bf543e00202454531e231]) c l4 n4
  have n5:13=s6_d_5.length:=rfl
  have l6:=lSF2 s6_d_6 13 s6_x_5 (dH s6_P 24 34 [0xb0b28b1911ab733b8b911bab333b4b5131]) c l5 n5
  exact lSr2 s6_B l6

def s7_T:=0x6e6e6e6e6e6e6e6e
def s7_R:=[0,1,2]
def s7_E:=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s7_PM:=[2,4,8,32,64]
def s7_QM:=[1,16,128]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
def s7_P:=[[0,1,2,3]]
def s7_d_1:=[[y0,y2H],[y2l,y2]]
def s7_x_1:=t16 s7_d_1
def s7_d_2:=[yp::q0o,y07::q0o,[y0,yd,y2],y0D::q0o]
def s7_x_2:=t16 s7_d_2
def s7_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=by
  have z:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
  have tp:TP true s7_R s7_T s7_t:=mTP2 z
  have c:=mDC2 s7_B tp 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16
  have l1:=lSF2 s7_d_1 0 [] (dH s7_P 0 0 []) c (LN0 true s7_T 0)
  have n1:2=s7_d_1.length:=rfl
  have l2:=lSF2 s7_d_2 2 s7_x_1 (dH s7_P 2 2 [1]) c l1 n1
  have n2:4=s7_d_2.length:=rfl
  have l3:=lSF2 s7_d_3 4 s7_x_2 (dH s7_P 4 4 [291]) c l2 n2
  exact lSr2 s7_B l3

def s8_T:=0x9a9a9a9a9a9a9a9a
def s8_R:=[0,1,2]
def s8_E:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s8_PM:=[2,8,16,128]
def s8_QM:=[1,4,32,64]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
def s8_P:=[[0,1,2,3,4]]
def s8_d_1:=[[yD,y0]]
def s8_x_1:=t16 s8_d_1
def s8_d_2:=[[y0,yd,y3],[y0,y2,y0E],yD::q0o,yD::q1V,[yD,y0]]
def s8_x_2:=t16 s8_d_2
def s8_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=by
  have z:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
  have tp:TP true s8_R s8_T s8_t:=mTP2 z
  have c:=mDC2 s8_B tp 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16
  have l1:=lSF2 s8_d_1 0 [] (dH s8_P 0 0 []) c (LN0 true s8_T 0)
  have n1:1=s8_d_1.length:=rfl
  have l2:=lSF2 s8_d_2 1 s8_x_1 (dH s8_P 2 2 [0]) c l1 n1
  have n2:5=s8_d_2.length:=rfl
  have l3:=lSF2 s8_d_3 5 s8_x_2 (dH s8_P 5 5 [4660]) c l2 n2
  exact lSr2 s8_B l3

def s9_T:=0x9afa9afa9afa9afa
def s9_R:=[0,1,2,3]
def s9_E:=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:=[(13107,4,[0,2,3],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false)]
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,3,4,5,6,7,9,11,12,15],[0,2,8,10,13,14])
def s9_PM:=[2,8,16,32,64,128,512,2048,4096,32768]
def s9_QM:=[1,4,256,1024,8192,16384]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
def s9_P:=[[0,1,2]]
def s9_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=by
  have z:∀ s∈s9_Z,SP true s9_R s9_T s:=zS 0 s9_B s7_B s7_L (zS 4 s9_B s3_B s3_L (zS 8 s9_B s8_B s8_L (zN)))
  have tp:TP true s9_R s9_T s9_t:=mTP2 z
  have c:=mDC2 s9_B tp 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s9_PM s9_QM s9_C16 s9_K16
  have l5:=lSF2 s9_d_5 0 [] (dH s9_P 14 20 [0xe11e12e10e210e221e3]) c (LN0 true s9_T 4)
  exact lSr2 s9_B l5

def s10_T:=0x9898989898989898
def s10_R:=[0,1,2]
def s10_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s10_PM:=[8,16,128]
def s10_QM:=[1,2,4,32,64]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
def s10_P:=[[0,1,2,3]]
def s10_d_1:=[[y1D,y0],[y3E,y2]]
def s10_x_1:=t16 s10_d_1
def s10_d_2:=[[y0,y2,y7],yx::q0o,[y0,y2,y0E],yD::q0o]
def s10_x_2:=t16 s10_d_2
def s10_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=by
  have z:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
  have tp:TP true s10_R s10_T s10_t:=mTP2 z
  have c:=mDC2 s10_B tp 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16
  have l1:=lSF2 s10_d_1 0 [] (dH s10_P 0 0 []) c (LN0 true s10_T 0)
  have n1:2=s10_d_1.length:=rfl
  have l2:=lSF2 s10_d_2 2 s10_x_1 (dH s10_P 2 2 [1]) c l1 n1
  have n2:4=s10_d_2.length:=rfl
  have l3:=lSF2 s10_d_3 4 s10_x_2 (dH s10_P 4 4 [291]) c l2 n2
  exact lSr2 s10_B l3

def s11_T:=0x99b099b099b099b0
def s11_R:=[0,1,2,3]
def s11_E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:=[(13107,3,[2,3,0],false),(61680,4,[3,1,0],true),(3855,4,[3,0,1],false),(43605,4,[0,1,2],false),(43690,3,[1,2,3],false)]
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(0,2,0)]),(3,[]),(4,[]),(1,[(1,1,0)]),(1,[(3,1,0)])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
def s11_PM:=[16,32,128,256,2048,4096,32768]
def s11_QM:=[1,2,4,8,64,512,1024,8192,16384]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
def s11_P:=[[1,0,2,4,5,3,6,7,8,9,10,11]]
def s11_d_4:=[yl::q3,q24,[y0,y2,y3,y1,y0w],yb::q3]
def s11_x_4:=t16 s11_d_4
def s11_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 6:=by
  have z:∀ s∈s11_Z,SP true s11_R s11_T s:=zS 0 s11_B s0_B s0_L (zS 4 s11_B s1_B s1_L (zS 0 s11_B s5_B s5_L (zE 0 3 s11_B s10_B s10_L (zS 1 s11_B s2_B s2_L (zN)))))
  have tp:TP true s11_R s11_T s11_t:=mTP2 z
  have c:=mDC2 s11_B tp 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s11_PM s11_QM s11_C16 s11_K16
  have l4:=lSF2 s11_d_4 0 [] (dH s11_P 10 10 [69343666215]) c (LN0 true s11_T 3)
  have n4:4=s11_d_4.length:=rfl
  have l5:=lSF2 s11_d_5 4 s11_x_4 (dH s11_P 22 25 [0x14810e1943310101a1b00e120]) c l4 n4
  exact lSr2 s11_B l5

def s12_T:=0xbcbcbcbcbcbcbcbc
def s12_R:=[0,1,2]
def s12_E:=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[]
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s12_PM:=[4,8,16,32,128]
def s12_QM:=[1,2,64]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
def s12_P:=[[0,1,2,3]]
def s12_d_1:=[[y03,y2],[y1O,y3]]
def s12_x_1:=t16 s12_d_1
def s12_d_2:=[y8::q0u,y9::q0u,yp::q0u,yx::q0u]
def s12_x_2:=t16 s12_d_2
def s12_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 4:=by
  have z:∀ s∈s12_Z,SP true s12_R s12_T s:=zN
  have tp:TP true s12_R s12_T s12_t:=mTP2 z
  have c:=mDC2 s12_B tp 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16
  have l1:=lSF2 s12_d_1 0 [] (dH s12_P 0 0 []) c (LN0 true s12_T 0)
  have n1:2=s12_d_1.length:=rfl
  have l2:=lSF2 s12_d_2 2 s12_x_1 (dH s12_P 2 2 [1]) c l1 n1
  have n2:4=s12_d_2.length:=rfl
  have l3:=lSF2 s12_d_3 4 s12_x_2 (dH s12_P 4 4 [291]) c l2 n2
  exact lSr2 s12_B l3

def s13_T:=0x9bf09bf09bf09bf0
def s13_R:=[0,1,2,3]
def s13_E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:=[(43690,4,[1,2,3],false),(21845,3,[2,3,1],false),(52428,3,[0,2,3],false),(61680,4,[3,0,1],true),(65280,4,[2,1,0],true),(13107,4,[2,3,0],false)]
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2),(3,3,1)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(3,1,0)]),(0,[]),(5,[]),(4,[(0,2,0)]),(5,[(0,2,1)]),(3,[(0,1,0)]),(5,[(3,2,1)]),(3,[(3,1,0)]),(3,[(0,2,0)]),(0,[(3,0,2)]),(3,[(3,2,0)])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[4,5,6,7,8,9,11,12,15],[0,1,2,3,10,13,14])
def s13_PM:=[16,32,64,128,256,512,2048,4096,32768]
def s13_QM:=[1,2,4,8,1024,8192,16384]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
def s13_P:=[[6,3,4,1,9,5,8,2,19,20,18,21,22,11,26,27],[16,7,23,24,12,25,13,17,0,10,14,28,15,29,30,31]]
def s13_d_3:=[y3D::qr,yb::y0C::q1V,[yk,y2,y1d,y3]]
def s13_x_3:=t16 s13_d_3
def s13_d_4:=[q0M,q1u,y0C::q3,yp::y0::yT::q9,yb::yp::qy,y0i::q3,yk::y2::yX::q9,y0i::yk::ql,yD::yk::ql,yD::ym::ql,q1v,y0::yW::ql,yb::yN::qy,yb::y0::yW::q9]
def s13_x_4:=t16 s13_d_4
def s13_d_5:=[yl::q3,yp::q3,q24,yk::ql,ym::ql,yD::q3,y0::yT::q9,yb::q3,yb::qy,qI]
def s13_x_5:=t16 s13_d_5
def s13_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 7:=by
  have z:∀ s∈s13_Z,SP true s13_R s13_T s:=zS 1 s13_B s12_B s12_L (zS 0 s13_B s0_B s0_L (zS 2 s13_B s2_B s2_L (zS 4 s13_B s3_B s3_L (zS 8 s13_B s1_B s1_L (zS 0 s13_B s7_B s7_L (zN))))))
  have tp:TP true s13_R s13_T s13_t:=mTP2 z
  have c:=mDC2 s13_B tp 18 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s13_PM s13_QM s13_C16 s13_K16
  have l3:=lSF2 s13_d_3 0 [] (dH s13_P 1 2 [189]) c (LN0 true s13_T 2)
  have n3:3=s13_d_3.length:=rfl
  have l4:=lSF2 s13_d_4 3 s13_x_3 (dH s13_P 22 23 [0x3731725a331808109972b62]) c l3 n3
  have n4:14=s13_d_4.length:=rfl
  have l5:=lSF2 s13_d_5 14 s13_x_4 (dH s13_P 209 124 [0x1133151a10181332616421e021433101916351316b0b15be1e0214151b73316161616301306001b81b21b91ba060b2b9b2b30e73636366366060bbbfbbb40e71,0x3312e05202c024b3b42e05425b64747b07c170070704e3040e213312e052c22042240042422042202b52c32bc2c4040b1b5bcb50e713130042420e05e205]) c l4 n4
  have n5:10=s13_d_5.length:=rfl
  have l6:=lSF2 s13_d_6 10 s13_x_5 (dH s13_P 28 35 [0x46a685569b0006b1455b74b800bab3b4505]) c l5 n5
  exact lSr2 s13_B l6

def s14_T:=0x98b898b898b898b8
def s14_R:=[0,1,2,3]
def s14_E:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:=[(61680,4,[3,1,0],true)]
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
def s14_PM:=[8,16,32,128,2048,4096,32768]
def s14_QM:=[1,2,4,64,256,512,1024,8192,16384]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
def s14_P:=[[0]]
def s14_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 5:=by
  have z:∀ s∈s14_Z,SP true s14_R s14_T s:=zS 4 s14_B s1_B s1_L (zN)
  have tp:TP true s14_R s14_T s14_t:=mTP2 z
  have c:=mDC2 s14_B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s14_PM s14_QM s14_C16 s14_K16
  have l4:=lSF2 s14_d_4 0 [] (dH s14_P 2 3 [229]) c (LN0 true s14_T 3)
  exact lSr2 s14_B l4

def s15_T:=0x99b0bfb099b0bfb0
def s15_R:=[0,1,2,3,4]
def s15_E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:=[(21845,3,[3,2,1],false),(4042260480,4,[3,1,0],true),(4026593280,4,[4,1,0],true),(572662306,3,[2,3,4],false),(2863267840,3,[1,2,3],false),(858980352,3,[2,3,0],false),(4278255360,6,[4,2,1,0],true),(52428,3,[0,3,2],false),(252641280,4,[3,0,1],false),(2863289685,7,[0,1,3,2],false),(2779096485,6,[0,1,3,4],false),(251662080,4,[4,0,1],true),(4294901760,6,[0,1,2,3],false),(4042264335,7,[0,1,3,2],false),(3284386755,5,[0,1,3,4],false)]
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,2,0),(1,3,1)]),(1,[(1,1,0),(0,2,3)]),(2,[(2,2,0),(1,3,1)]),(2,[(1,1,0),(0,2,3)]),(3,[]),(4,[]),(5,[]),(6,[(0,3,2),(3,4,0)]),(7,[]),(1,[]),(8,[]),(6,[(0,3,2),(1,4,0)]),(9,[(3,3,2),(0,2,0)]),(6,[(1,3,2),(2,4,0)]),(6,[(1,3,2),(0,4,0)]),(6,[(2,3,2),(3,3,2)]),(9,[(3,0,1),(3,1,0)]),(8,[(0,1,0)]),(8,[(3,2,0)]),(1,[(0,2,0)]),(1,[(2,2,0)]),(1,[(1,1,0)]),(1,[(3,1,0)]),(6,[(2,3,0),(1,4,2)]),(6,[(1,2,0),(0,3,4)]),(2,[(0,2,0)]),(6,[(2,3,0),(3,4,2)]),(2,[(2,2,0)]),(6,[(1,2,0),(3,3,4)]),(2,[(1,1,0)]),(2,[(3,1,0)]),(6,[(2,3,2)]),(6,[(3,3,2)]),(6,[(0,3,2)]),(9,[(3,1,0)]),(9,[(0,0,1)]),(8,[(3,1,0)]),(10,[]),(9,[(3,1,2)]),(11,[]),(9,[(3,0,1)]),(12,[(0,0,3)]),(6,[(1,3,2)]),(9,[(0,2,0)]),(9,[(0,3,2)]),(9,[(3,3,2)]),(12,[(2,0,1)]),(13,[(3,0,1)]),(2,[]),(6,[(0,3,0)]),(13,[(0,0,3)]),(14,[]),(12,[(3,1,3)]),(6,[(0,2,0)]),(9,[(3,1,0),(3,4,2)]),(8,[(0,2,0)]),(6,[(3,2,0)]),(13,[(3,1,3)]),(6,[(2,3,0)]),(12,[(2,0,3)]),(12,[(1,1,3)]),(6,[(1,2,0)]),(11,[(0,1,0)]),(6,[(1,3,0)]),(11,[(0,2,0)]),(6,[(2,2,0)]),(11,[(3,2,0)]),(12,[]),(9,[]),(6,[]),(13,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[4,5,7,8,9,10,11,12,13,15,20,21,23,24,27,28,31],[0,1,2,3,6,14,16,17,18,19,22,25,26,29,30])
def s15_PM:=[16,32,128,256,512,1024,2048,4096,8192,32768,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s15_QM:=[1,2,4,8,64,16384,65536,131072,262144,524288,4194304,33554432,67108864,536870912,1073741824]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
def s15_P:=[[0,5,10,9,11,6,40,7,32,49,8,33,70,26,68,34],[43,35,23,20,72,19,16,53,74,81,18,98,42,47,69,73],[77,78,86,89,93,1,2,75,87,88,90,91,92,94,95,96],[28,30,31,120,79,83,84,21,22,97,44,119,133,173,199,3],[4,76,80,85,38,99,101,106,111,116,123,147,149,50,176,184],[54,57,59,200,210,15,82,41,102,103,104,105,115,122,124,128],[129,130,131,132,134,135,140,141,142,143,145,146,148,150,151,152],[154,156,157,159,163,174,179,183,186,188,190,62,216,12,13,14],[24,25,36,37,39,100,107,108,109,110,112,114,117,118,121,125],[126,127,136,137,138,139,144,153,155,158,161,164,165,166,167,169],[170,171,172,175,177,52,178,180,181,185,189,191,192,193,194,195],[61,204,205,209,17,27,29,113,160,48,162,168,51,182,187,58],[196,197,198,64,201,202,203,206,207,208,66,212,217,220,221,71],[45,46,55,56,60,63,65,67,211,213,214,215,218,219,222,223],[224,225,226,227,228,229,230,231,232,233,234,235,236]]
def s15_d_3:=[y6o::y20::q9]
def s15_x_3:=t16 s15_d_3
def s15_d_4:=[yo::y21::qf,y2I::q0K,[yo,y0,y2,y3,y3F],y0P::yo::qf,y9::y6p::q1,[yo,y0r,y9,y3,y4],y9::y1P::q1,y3G::q0G,yq::yl::y1r::q9,y1r::y20::q1,y9::y6q::q1,y9::y1r::qS,yl::y9::y22::qu,yl::y2J::y9::qu,[yo,yl,y9,y3,yc],[yq,y0,y0b,y2,y22],[yq,y2J,y0,y0b,y2],yO::y9::yf::q9,[y0,y2,y1,y1Q,yR],[yo,y0,y2,y23,y3],yo::y1E::qf,[yo,y0,y0x,y3,yc],[yo,y0,y2m,y3,yc],[yo,y24,y2,y3,yc],[yo,y25,y2,y3,yc],[y0,y0x,y1,yR],[y24,y2,y1,yR]]
def s15_x_4:=t16 s15_d_4
def s15_d_5_0:=[yl::q0G,y9::yF::q8,y9::yS::qy,[yS,y0,y2,y3,y2K,y1],y03::yS::q3,y6r::q3,[yF,y0,y2,y3,y1,y4q],yF::yS::q3,y21::yF::q3,y21::q3,y6s::yF::q3,yF::qs,yo::yF::qi,y6t::q2,y2I::q3,yS::q0K,yS::qI,yo::yS::q3,y1r::q8,y1r::qa,y8::y2::yV::q1,yo::y8::yk::q0y,yY::y8::qa,y6u::q2,y8::qz,y8::q06,yo::y8::qn,[y0,y2,y3,y1,y3F],y3H::q3,y9::y2::yV::q1,y6v::q2,y0::y2::y6w::q1,q2h,y0i::y0::y2::ya::qu,yo::yb::q1b,yO::qs,y0::y0y::q0A,y0::y2::y2j::y0o::q9,y2L::q1w,q2i,y1s::q0x,q2j,y4r::q0x,yo::q1x,yo::q1y,y0P::q3,y0::y2::y1e::q9,y0r::q0G,yo::y0r::qi,y9::y0v::q1,q1z,y12::q0G,y9::y3J::q1,y3G::q2,yl::y1r::q1,y9::y1r::q1,yl::y9::y3::y3K::qu,yl::y9::y20::q1,yl::y9::y0b::q1,yl::y9::yC::q1,yo::yl::q0G,yl::y9::qS,yq::yl::y9::q9,yo::yl::qn]
def s15_d_5_1:=[y9::y0::y2::y22::qu,y2J::y9::qd,q0H,y2J::y0::y0b::q1A,yo::y0::y0b::q0y,yq::y0::y0b::q0u,y9::qJ,y9::y0i::qd,y9::y2::y4s::q1,q2k,y9::y0i::yk::q1A,yo::y9::yk::q0y,y9::y13::q1,y9::yf::yu::q9,y2M::q0G,y9::qz,y9::q06,y9::y4t::q8,q0N,yb::y9::y0::yW::qu,[yo,yb,y9,y0,y3,y4],y2N::q0G,yO::q1B,yo::y9::qn,q1W,y0V::y9::qd,q1X,y6x::qg,y9::q0m,y0V::y9::q0D,q0O,y0i::q25,q1C,yo::q1D,y1R::qJ,y1R::y0i::qd,ym::y26::qa,y0::yT::y0F::q1,q1E,yY::q1P,yY::qn,yO::yf::q3,q1Y,y0::y04::yW::q1A,yN::qz,yN::q06,y1E::q3,yo::yN::qi,yO::yr::q3,y0p::yO::q3,yO::qn,y3L::q2,[y0,y0y,y2,y3,yc],yo::y0z::qn,q1Z,y0Q::yo::qn,[yo,y0,y2P,y2,y3,yc],yo::q1F,y0W::yo::qn,yo::y0p::qn,y0::y0x::q1,y0::y2m::q1,y24::qa,y0z::q0l]
def s15_d_5_2:=[q20,y0::y0x::qS,y0::y2m::y2::qS,y0::y2m::qS,y0Q::y0W::q3,y0Q::q0l,y24::y2::qS,y25::qg,y25::y2::qS,[y0,y2,y1,yZ,yR],y0p::q0l]
def s15_d_5:=(s15_d_5_0++(s15_d_5_1++s15_d_5_2))
def s15_x_5:=t16 s15_d_5
def s15_d_6_0:=[yl::y8::qa,yl::q2,y9::y8::q8,q26,y8::y0::y2::y3::y2K::qu,y03::q1k,y4u::q2,yF::q1k,yF::q2,y0G::q2,[y8,y0,y2,y3,y1,y4q],yS::y8::q3,yS::q2,yS::q3,y8::qs,y8::y2::q0A,y8::yk::qa,ym::y8::qa,y8::q0B,y8::qT,yD::q1k,yb::q1k,y8::q00,yo::q1k,y8::qg,yq::y8::q3,yl::qs,y9::y2::q0A,yp::qj,y07::qj,yk::qj,y0::yT::q0A,yb::qs,y0::yu::q0A,yr::qs,y0::y2::y2j::q0A,y2L::qj,y0::y2::yV::q0A,q12,y1G::q2,q2l,y1s::qZ,y0::y2::ya::yC::q1,yo::qj,y0::y2::ya::qS,yq::qZ,q1k,qj,y0r::q2,q1G,y12::q2,y0::y2::y3J::q1,yl::q1B,yl::y9::qa,yl::q0G,yl::q00,yo::yl::q2,yl::qg,yq::yl::q3,y9::y0::y2::y3::y3K::qu,y9::y0::y20::qa,y6y::q2,y9::q1i,q1i]
def s15_d_6_1:=[y9::yp::q2,y07::q26,y9::q1H,y9::yk::qa,y9::ym::qa,y9::q0B,y9::qT,yD::q26,y9::y0::yT::q1,yb::q26,yb::q1B,y9::q0L,yr::q1B,y9::q00,yo::q26,y9::q13,y9::qN,y9::qg,yq::y9::q3,y0::y2::y1H::q1,y1O::q2,yp::qt,y0::y3M::qa,y1D::q2,y0::y2::y2Q::q1,y0::y2H::qa,y0::y2::y2F::q1,y4v::q2,y0::y2k::q0y,yk::qR,qR,y1R::q1H,y1R::q2,yk::qJ,qJ,y0i::yk::qd,y0i::qd,ym::yk::qi,y0z::q2,y0H::q2,yo::yk::qi,q1I,y2R::q2,yr::ym::q2,q0P,y3N::q2,yY::q2,yf::q1c,yf::q1P,yf::qg,y0::y2::y4w::q1,y08::q2,y0j::qi,y0X::q3,y0::yd::y2::y0E::qu,y6z::q2,y3E::q2,y0::y2S::qa,y2l::q2,y0::y3O::qa,y1S::q2,y0::y2::y2T::q1,y2M::q2,yb::y0::yT::q0y]
def s15_d_6_2:=[y0::y2P::qa,y2U::q2,yb::q2m,q2m,yb::yN::q2,yN::q2,yb::qz,qz,yb::q06,q06,y0p::q2,q0b,yo::yb::qi,y2N::q2,yO::q1d,yO::q2,yr::q1P,y0::yu::y2::qS,y26::q2,q2n,yr::qg,yo::qn,y0Q::q2,q0Q,y0W::q2,q0R,y0V::q27,y0V::qd,y0z::qg,q21,y0Q::qg,y0::y2P::y2::qS,q2o,y0W::qg,y0p::qg,q0m,y0V::q0D]
def s15_d_6:=(s15_d_6_0++(s15_d_6_1++s15_d_6_2))
def s15_x_6:=t16 s15_d_6
def s15_d_7:=[q1k,qj,yl::q2,q26,yp::q2,y0::q02,y07::q2,yx::q2,q1H,ym::q2,yf::q2,y0::yd::qa,qT,y0D::q2,yD::q2,q1c,yb::q2,q1d,yr::q2,q00,yo::q2,q13,qN,qg,yq::q3]
def s15_x_7:=t16 s15_d_7
def s15_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 9:=by
  have z:∀ s∈s15_Z,SP true s15_R s15_T s:=zS 0 s15_B s0_B s0_L (zS 20 s15_B s1_B s1_L (zS 12 s15_B s1_B s1_L (zS 1 s15_B s0_B s0_L (zS 17 s15_B s2_B s2_L (zS 16 s15_B s0_B s0_L (zS 8 s15_B s4_B s4_L (zS 2 s15_B s2_B s2_L (zS 16 s15_B s5_B s5_L (zE 0 4 s15_B s6_B s6_L (zE 0 2 s15_B s9_B s9_L (zS 8 s15_B s3_B s3_L (zS 16 s15_B s11_B s11_L (zE 2 4 s15_B s13_B s13_L (zE 1 2 s15_B s14_B s14_L (zN)))))))))))))))
  have tp:TP true s15_R s15_T s15_t:=mTP2 z
  have c:=mDC2 s15_B tp 72 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s15_PM s15_QM s15_C16 s15_K16
  have l3:=lSF2 s15_d_3 0 [] (dH s15_P 0 0 []) c (LN0 true s15_T 2)
  have n3:1=s15_d_3.length:=rfl
  have l4:=lSF2 s15_d_4 1 s15_x_3 (dH s15_P 17 32 [0xe0b90e0cacb0f04e0caca0f05e0cbcb]) c l3 n3
  have n4:27=s15_d_4.length:=rfl
  have l5_0:=lSF2 s15_d_5_0 27 s15_x_4 (dH s15_P 222 47 [0x1010e050e010e1701070e050057570e0700ab90e1b9050e0c47e0010c40101b901010105101e03370cb02343bdb90f4200f42bd057055aa0330204ca0e05e00,0x355031f43f43cc3053f443f44cc75f1af1a050f060e0100bbc50bb1c51e10e1bbbbc650050c60e01500510100d90e055d900101010f07001bef1b110f7910da5,0xbe011dbf085c5c70da0e0bb00bbc705e000f075bbbb55c7]) c l4 n4
  have l5_1:=lSF2 s15_d_5_1 27 s15_x_4 (dH s15_P 202 16 [0xdbf084cd2ce15e0055cdce0e0300bfc51e00e03510e0140e050c801010e07330033c5ba01010e0500c8024c71050030cf5cf0030e120e040305f1ad0cbd00552,0x50e05050e150c832334330700ad1cad15757220e3ba30e42700730e14524b8c9d2dc4224d3d4dd4724b70e03cacaf0400f45010e070e03cbcbf0500f4600300b,0x20b2030b2b23b8b8]) c l4 n4
  have l5_2:=lSF2 s15_d_5_2 27 s15_x_4 (dH s15_P 92 18 [0xe23f040de00f45c90f450e0f7a00f7ad207330e03de0e020d50d50d5e0dcdc0e03f050c000f46d30f4600f7b3e0f7bd45503c003d6e0300d6323ddddd630e03,0xd70d70e0d7d73b7b7]) c l4 n4
  have l5:=(LNa l5_0 (LNa l5_1 l5_2))
  have n5:139=s15_d_5.length:=by decide +kernel
  have l6_0:=lSF2 s15_d_6_0 139 s15_x_5 (dH s15_P 1127 85 [0x201010e01b90e070e01010101010e41b90810210e0b90c40e1bd010e05110012141a1b005100101b9b01511b000b050042cc2004f060e01002200440b40e02,0xe0c50e07a0107c400c6d9001101a31422400f070be5f1b520dac40011b4dbb4b40e0102040a0f0800b60e070e0102040f420c600b6010e010e070020e070e01,0xbd0cc0f060a0d9010e010e2501070707070e671007700770e370107070be707c701cd01bd0101010113131a13ceaac80e01cf0da0e1cd010101051e1d0110013,0xd1110f4710370080e0b00bf0a0e230e2100b4c90b41e10e11e0f48a1e0b4b40020e05040e270e0d20e017007d323f09233b001d4deb0f4930b2042ce0620b2db,0x2c8c9c00e0b002040e0f0a0e0be0a0b4030e2b400b4c007577f4a5727e000785572747a7b45775b4b40e012010e01b901051e1211b91315f0b115f1c1135f1d0,0x2f1e0200b0f1ff20b00c1001e2300611a11b5b503300a338331100b03ba33a3a33b5f0c3b50e010e010f4b004100102050e4520f4c0e05004500505005211f4,0xd4411f4e2f0b103a3511f0df4fd1f0b0101e131033422411f7c0df5f50520b5f21b5b51e32211441b50152110b611350101e0f1c0e11351235f4d1f4e1f0d1f1,0xa15151b6531e634121f4f1f44141b21f9522116f0cf21b2f962f0e0303b030e1b53432330df3e0f510b5aa3e0b5f0e5e325e1f5253575e185b5b54525b55a50e,0x102040a0b40e020e0b6010e010e070101e00013004121b51a110b611520350e0300220044010e43f008d8081e1f530101001e42140e0510880e0502040a0f22,0xe27f0f0e01c200c20e01f230e41101002040a0f540e0c201cf0e010010010101010e2511d011317100131313130510371f55f5601010f00101f530f0f0e0f23,0x1f241f251bb1f260510f27bbbbf2805500f0155f2900101f270110d8b2f28f2a0e0302040e2a080e03f01008f2a085c25c200775542248aa87557f29114f2421,0x1f251e22141b00510b05a11b01f2610b0f57f58150101e00a314f592e0f5a4411055011b0f2bb05b05f2c]) c l5 n5
  have l6_1:=lSF2 s15_d_6_1 139 s15_x_5 (dH s15_P 1439 121 [0xf1e0f1d0b500f2df2e001f5bb500bfbfaa0303f00f2ff301133b0b000b0f10b0b01181e2f481a1e1f311e0b0151b015b05e0005415150507f0f35117310f1110,0x5335f093d331e1810161a110101f32b01711b000b07b431f33f34331b4f5c30f0030f35f5d110033babaaab0b033b0f36b0b010102001410e4f370100f110e0f,0x5e0e050500f0f0e070050540010050e1f7950051b21424f27162124b2f2bf28f10f36f380210e0f7d100220031330e1f7ef5f5330042240f7ff390b0aab00303,0xf0133b0b000b0b0f60f61b0f385e8b05e07525455a855b0f2c5e07f29b057b00e01010043630043116aa30550340110e013141a160510e06171141600670e01f,0x9b2001050101e32031a190152110b62119172997011011310131a1015011311313320e01010032930011239aa305503201010e112131a190510211900971101,0x1e1313101a1305103401101103141a1605101161711464676161e24141515116614464e165544141415144554001f62f6300b00c10303038101300b53004323,0xb5a1130f8053520b5f643b530b000f65f6600110e012141a1b00510e01b000b070e0f620f65064090e2f2f060b200b8b8090f1f0f2d0220220b2090e12e19b2b,0x2902202e10220092e006020bf6e00e1f630f66060e2f30060e0604404e704e0040f200f2e06060e16e10440064e0010210b810e21010e030100220044050e030,0xbf0e03b8b8b200c10e23010204050b60e030bf0030b8b80c146414b811b8e0b2dcf64d84b864b8b8c9f10bfbf1e1f3101101181e0313131a1005103801101e02,0x140a1b40152110b61e0b4b4707011f67015070505210151100f02310104525f3a5a550b6511053350110e013131a130510e013003501101351525400505e020d,0x25f4850055f6855b2f120f13500501f0217010e1b60e010e0f680e41f110101200f69130e030302040e080e2a00f12f1303040e2120f810022051e141e101615,0x410161a1015064650e0101010101010e210104611616614464e1677441e1414141711414171747740e270107070670740101010101011313131342421e03f6a1,0xe2336370e030102010a090e13020090e021e2012101a1905101e029151951e229151e001012191a110b61152029950e0101010101010e2110010e021e1416151,0x1e0410161a101501615650e030101040a060e13004060e041e1b51e104121b510110b611520b550e110018010101010e41f32010831231331e1b7113]) c l5 n5
  have l6_2:=lSF2 s15_d_6_2 139 s15_x_5 (dH s15_P 1018 124 [0xe61002200440bc001310070e2501070705070e373017007310f6bf3b3ab01e1b015101e04121b01010150b05103f6cf6d3b0f49330e1380010204010b40e020,0xe0f82030e0b400b4f3c0b43f6b3f6c3e064393e2f3563e1b2b7b739d433f332e19b2b29322322323293b23e22e13223392e033f3b3f6d3623e063e2f5dba36e0,0x3e16364e1de33f346e134434334e434e0346363e364e030e2300220044070e3ba303b7b7d700bc0e6310ba3300204050bc00b7b70bc464141b7b71b7b7d8f3cb,0x2dd4b764b7b7f0cf36baba0e110012010101010e41f370e0c2a0700f14001101a31422400f6e05bc520f4bf5e00f69bcbaba11bcf14b7b7f150f3dbc0e220107,0xe21200f14130e6302040e080e2a00f15f3d4330e222070e17200102040a0f830e3b6070e0f670e2170070101f4c77f97175172740070575207f987e2d7f160f,0x3e70e3302040e080e2a00f16f3e0e143001020f840022072ea62e0c0f0ef2af382e1f6ff3ff70f432e1f71f72f73f742e1620e13f85001f86020401020e380f1,0x70e2f99dcdcd500f1703f871013f1cf753f403003030dddd4332d632a513f7530853100110e013131a1301511081e030110370e220e233023033002024002e00,0x20200220202240440e733003300200404040044043342e04e0024204030f5f06060e163630330062240e1303002900460e0f12f13030f9a0e23b20f0300f12f6,0xf0c10e2f8800f18003f390e0f88f3f0240050e0a20e23f8900f8af8b02040e0a0df0e2f170f76d50f7700f17f700f170e63002900460e0f15f3df9b330e2f15f,0x7107f18303f8c30f8d3f8e3030f40300d63f7833f40f7243323f7533f40a3a03f390e04323e02aa33f760330f8f3e0f8ff73770e23002900460e0f16f3e0e1f9,0xc30030d70f1900f16f740bc030f600f0300f7700b20909209903f7830f1993b239932392e06e0b22e1b206404336e09466466030f610e2606033063634e0]) c l5 n5
  have l6:=(LNa l6_0 (LNa l6_1 l6_2))
  have n6:165=s15_d_6.length:=by decide +kernel
  have l7:=lSF2 s15_d_7 165 s15_x_6 (dH s15_P 1816 98 [0xb9c41bdcc04f06202c540c6b4808d9f070be0f1b2b3020dadbf081c7cd0b91bd01010ce101c80cf0e0f471d01d11b41c90710d2b4b4d307700d477de01c7cd1,0xc01f0a1ccf0af4a1f0b1f1d1b5151511c4c013131f1e313f1f1f20513f0cf4b412f4c214f4df4e18b581f0d5f4fc3c3125f7c2b31b6f50b5b5f2135533f0e55f,0x5130b9f521c0f00041202140d818081f530f2202020f0f0b91c01f23f54f55010101010e1131313130310f5688f240c2c200f258c2f2601f0af001bdf5214f27,0x212f2841f01b0818f29f2a1b652125c31bd1f0a1f23f54f55f571f581f59f5a1b01f2b5f2c151f1c1f2d1f2e1f5bb01f2ff301f10517f31f11b0b0f32f3355f7,0xef34f5c55f35b0022044f5d044f364e004480446040202040f4a0f572f3720244066066040e0442246e10220424202200622401e12f372e01214291b21515112,0x121f5e12121f381b2191512e59225522912281252125212295522024022f7d022f5f2e002280229020202020f0b0f5802e1f0920b2090e12e19b2b2902202e10,0x220092e00122141f7f141f394e014e08b114e06f6014542b312544c31e144122f09266161654151412141616151442644225524655440880c6f61f620d8f63f8,0x49f642f65026f664f67b1f02b10f3a02020f680cef1d0f59f5a0690668b1808b1f020e16996b188b10c1c1068b186f130c1600b18c1b101881f011f691f0d1,0xf6b14921264b1f02b11b652125c31c81e0f2b661916b1f02188b1851511916181b1151f3b68866559b1b155b180220be5f6c0f225f6d045202540f3a58085f82,0xb6b60cf505f2c04505405050b32020b64323f3c3f1230f1455b30424205b350f810f6e55b30141f3d1f83141e14121616141711224e014e08b114e06f3e1474,0x2b312744f6f2f3f212441661661471744264422772467744d033f2d2e2f7032322f719b2b2932232f3f2e03234293b23e22e432232932283232323232392e031,0x21f72121f731242e012281229127212721e1212191b21217112e1f6a21b21917172e1922772297722344f74344f853224e03448344634323234d133f2e42246e,0x1322344322f6a2663636343e04424232233622431c61f861f871f0111f1e11f5b6191b1181f3c17118814921264b1f03b11f1872127f891691668b1818b1f031,0x71768866779b1b177b183d8f8af8b3f0df76f77388349f8c2f8d326f8e4f78b1f03b13f1932323f9dc93f1f3f2ff306996b188b13bcf493663936b1f03388b18,0x3e168b186f9039633b18bcb130be0c30f9e0b601f2001f10010101010f1400f470122042202440f18f15808f9ffa00f41b314313413137b32120f41424207700,0xf9177b300f220c30b60fa1722047202740f1978087fa20f41b303f0c07f3102040f160f3b00b300b674373473730f41727b32424207b370f840f9277b30d2f50,0xf56f114e09494e02246b2b264224e19494e02246b2b264224e12e0442e144228442e34622442e062e062e062e062e242e5d3f21f24f322e16f13b2b2662e56b2,0x6b26f902e782e262f932e2030f3304020204020206060e243232042323636303302e00422042202e802062e00030f3402040f3a0c30fa30b6080b10f6e0b30df,0xdf43230f183fa43fa50f19b13830f913b33b30f920422fa6f9444fa7fa802422422062926092e00882822b32b308d4f0ef25f5c6996fa9faafabdfb188b1699,0x6facfadfaefafb188b169fb06fb1968b186f93b3e02b32b32b32b32e1b3b3b1def51f26f354224b188b14224b188b14242]) c l6 n6
  have n7:25=s15_d_7.length:=rfl
  have l8:=lSF2 s15_d_8 25 s15_x_7 (dH s15_P 42 89 [0xb9c4bdccf06c5c6d9f07b1b1bef1bb3b3c3dadbf08c7cdb1b1cec8b3b3cfd0b1b1d1c9b3b3f94d2d3b3b3d4b1]) c l7 n7
  exact lSr2 s15_B l8

def s16_T:=0x3e3e3e3e3e3e3e3e
def s16_R:=[0,1,2]
def s16_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[]
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s16_PM:=[2,4,8,16,32]
def s16_QM:=[1,64,128]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
def s16_P:=[[0,1,2,3]]
def s16_d_1:=[[y2,y1I],[y2Q,y3]]
def s16_x_1:=t16 s16_d_1
def s16_d_2:=[[y2,ya,y3],yl::q0u,[y2,y3,y7],y07::q0u]
def s16_x_2:=t16 s16_d_2
def s16_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 4:=by
  have z:∀ s∈s16_Z,SP true s16_R s16_T s:=zN
  have tp:TP true s16_R s16_T s16_t:=mTP2 z
  have c:=mDC2 s16_B tp 0 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16
  have l1:=lSF2 s16_d_1 0 [] (dH s16_P 0 0 []) c (LN0 true s16_T 0)
  have n1:2=s16_d_1.length:=rfl
  have l2:=lSF2 s16_d_2 2 s16_x_1 (dH s16_P 2 2 [1]) c l1 n1
  have n2:4=s16_d_2.length:=rfl
  have l3:=lSF2 s16_d_3 4 s16_x_2 (dH s16_P 4 4 [291]) c l2 n2
  exact lSr2 s16_B l3

def s17_T:=0x8e008e008e008e0
def s17_R:=[0,1,2,3]
def s17_E:=[(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:=[(43690,4,[1,2,3],false),(52428,4,[0,2,3],false),(43605,4,[1,0,2],false),(52275,4,[0,1,2],false)]
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(0,3,2)]),(0,[(3,0,2),(1,3,1)]),(0,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(0,[(3,0,2)]),(2,[]),(0,[(0,0,2)]),(3,[]),(1,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[5,6,7,11],[0,1,2,3,4,8,9,10,12,13,14,15])
def s17_PM:=[32,64,128,2048]
def s17_QM:=[1,2,4,8,16,256,512,1024,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
def s17_P:=[[2,3,11,8,10,4,20,23,14,16,38,60,12,6,42,64],[15,17,19,22,25,28,40,44,56,58,65,70,13,18,21,24],[27,31,32,33,9,34,35,37,41,48,49,50,51,57,59,67],[68,69,72,97,99,111,112,30,36,39,43,45,47,52,53,54],[55,61,62,63,66,73,74,75,76,26,29,46,71,77,81,82],[87,88,98,100,101,102,115,116,117,118,119,0,1,5,7,78],[79,80,83,84,85,86,89,90,91,92,93,94,95,96,103,104],[105,106,107,108,109,110,113,114,120,121]]
def s17_d_2:=[[yE,y6A,y2],[yE,y6B,y0],[yE,y4x,y0],[yE,y4y,y2]]
def s17_x_2:=t16 s17_d_2
def s17_d_3_0:=[[y0,y2,y3,y6C],y6D::qf,[y0,y2,y6E,y1],y6F::qr,[y8,yp,yd,y1],[y14,y0q,y8,y3],[y1O,y0,y1,yj],[yE,y1O,y0,y1],y0B::ql,y6G::qy,yE::y0C::q0o,[yE,yp,yk,y2],[yp,y0,y1t,y1],yE::y4z::q0o,y6H::qy,[y14,yE,y07,y2],[y07,y0,y1t,y1],y0::y6I::q9,y1f::yk::q1V,[y0,y2n,yC,y3],[yE,y0,y2n,y3],[yE,y0,y2,y4A],y14::y1f::q1V,y08::q1q,[yE,y08,y2,y1],y6J::ql,y1f::qy,yE::y0j::q0o,[yE,y0,yd,yT],[y1u,yd,y2,y1],yE::y4B::q0o,y6K::ql,[y0q,yE,y0D,y0],[y0D,y1u,y2,y1],y6L::ql,y0B::yT::q0u,[y2V,y2,yC,y3],yE::y2V::q0u,[yE,y0,y2,y4C],y0q::y0B::q0u,[y3,y27,y2o,y1],[y1f,y3,y27,y1],[y0B,y3,y2o,y1],y0B::y1f::q9,[yE,y0B,y2,y1],y0B::q1q,[yE,y1f,y0,y1],[y1f,y0,y1,yj],yE::yo::q0o,[y1u,y2,yC,y3],[y0,y1t,yC,y3],y2W::qf,y2W::qr,y1u::y1t::q9,y1T::y1u::q9,yE::y1u::q0u,y2G::y1t::q9,y1T::y2G::q9,[yE,y0,y1t,y3],yE::y2W::q0o,yo::y2W::q0o,yE::y4D::q0o,[yE,y0,y4E,y2],y4x::qy]
def s17_d_3_1:=[y4y::ql]
def s17_d_3:=(s17_d_3_0++s17_d_3_1)
def s17_x_3:=t16 s17_d_3
def s17_d_4_0:=[y0A::q3,[y0,y2,y3,y2K,y1],y6M::q3,y03::q3,y4u::q3,[y0,y2,y3,y1,yI],yF::q3,y8::yp::ql,y14::y8::ql,y8::q1a,y0q::y8::qy,y07::yp::ql,yp::y0::y1H::q9,y1O::yp::qy,y1O::q3,y1O::qy,y1U::q3,[y0,y2,y3,y1,y6N],y0C::q3,yp::yk::ql,[yp,y0,yd,y2,y1],y0D::yp::qr,yp::y0::q1q,yE::yp::qr,y0::y2H::ql,y4z::q3,[y0,y2,y3,y1,y6O],[y0,y2,y3,y6P,y1],y14::y07::ql,[y07,y0,yd,y2,y1],y07::y0D::qr,y07::y0::q1q,yE::y07::qr,y1R::q3,[y0,y2,y3,y0n,y1],y0i::q3,yk::y0::yT::q0u,y0q::yk::qf,yk::q0C,yE::yk::qf,y0::y2n::ql,y0::y2n::q9,[y0,y2,y3,y4A,y1],y0::y2::y6Q::q9,y14::y0::yT::q0u,y14::y0q::qf,y14::q0C,y14::yE::qf,yd::y2::y4w::q9,y08::q3,y08::yd::ql,y08::ql,y0D::q1a,y0::y6R::ql,[y0,y2,y3,y1,yJ],y0j::q3,y0::yd::yT::q9,y0::yd::q1q,[yE,y0,yd,y2,y1],y2l::q3,y4B::q3,[y0,y2,y3,y1,y6S],[y0,y2,y3,y6T,y1],y0q::y0D::qy]
def s17_d_4_1:=[y0D::y0::q1q,yE::y0D::qr,y2M::q3,[y0,y2,y3,y6U,y1],y1q::q3,[y0,yT,y2,yC,y3],yE::y0::yT::q0u,y2V::q3,y2V::ql,[y0,y2,y3,y4C,y1],y0::y2::y6V::q9,y0q::q0C,y0q::yE::qf,[y2,yC,y3,y27,y1],y0B::q3,y0B::y2::yC::q9,y0B::ql,[y0,yC,y3,y2o,y1],y1f::q3,y1f::y0::yC::q9,y1f::qy,[yE,y0,y2,yC,y1],yE::q3,yo::q0C,yo::q3,[y0,y2,yC,y3,yj],[y0,y2,yC,y1,yj],y1u::q3,y1u::q0Y,y1u::ql,y2G::q0Y,y0::y1t::ql,[y0,y1t,y3,y1,yj],y0::y1t::q9,[y1T,y0,y3,y1,yj],[yE,y0,y2,y3,yj],yo::y0::q1q,y6W::q3,y0::y6X::ql,qI,y0::q0Y,yE::yo::qf,yE::yo::qr,yE::yo::q0o,y4D::q3,y0::y4E::ql]
def s17_d_4:=(s17_d_4_0++s17_d_4_1)
def s17_x_4:=t16 s17_d_4
def s17_d_5:=[y8::q3,yp::q3,y07::q3,q24,y14::q3,y0::yd::ql,y0D::q3,y0::yT::ql,y0q::q3,qI,y0::q0Y,yE::q3,yo::q3]
def s17_x_5:=t16 s17_d_5
def s17_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 7:=by
  have z:∀ s∈s17_Z,SP true s17_R s17_T s:=zS 1 s17_B s1_B s1_L (zS 2 s17_B s1_B s1_L (zE 0 3 s17_B s3_B s3_L (zE 1 3 s17_B s3_B s3_L (zN))))
  have tp:TP true s17_R s17_T s17_t:=mTP2 z
  have c:=mDC2 s17_B tp 12 4095 4 12 4096 68736258049 0xffffffffffff s17_PM s17_QM s17_C16 s17_K16
  have l2:=lSF2 s17_d_2 0 [] (dH s17_P 0 0 []) c (LN0 true s17_T 1)
  have n2:4=s17_d_2.length:=rfl
  have l3_0:=lSF2 s17_d_3_0 4 s17_x_2 (dH s17_P 9 16 [0xf20f2100b1c18b58]) c l2 n2
  have l3_1:=lSF2 s17_d_3_1 4 s17_x_2 (dH s17_P 1 2 [181]) c l2 n2
  have l3:=(LNa l3_0 l3_1)
  have n3:65=s17_d_3.length:=by decide +kernel
  have l4_0:=lSF2 s17_d_4_0 65 s17_x_3 (dH s17_P 131 60 [0x15f2210b1c11b2108b5f2311911b600900b601151c2b761c330b83b270915c20c40b7b871b961f0e061c501010bab9c5b23f0f100b20b20dcb97c6c7c8061c90,0xb6c60ca0c7c8c5510cbdd050cca41dec94bbcbcd11dddebb5b30dfa1a5bc]) c l3 n3
  have l4_1:=lSF2 s17_d_4_1 65 s17_x_3 (dH s17_P 111 90 [0x1f00b3bc3f10041f011b3bbcecfd01aced111cfd0bcf02f0360f04f05bdf01d1d2bdf02f04a1f03f05bedccad3be0bdbeb0b00b0b0f06f07f08d2d3b40bff09d,0x4cdf00f06d43d5d6bfd51c0c4baf07c04f09d60d4c0b00b0061a3041f08b4f11d7b9f0ab3f0b1f0cf0a0f0df0b]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:110=s17_d_4.length:=by decide +kernel
  have l5:=lSF2 s17_d_5 110 s17_x_4 (dH s17_P 322 66 [0x10e0b1c18b59b63c20e010b7006c322b870b1c4121b9f0ec500baf0f3dcb70e070c60c7c8cacb70811dd00cca3de0170e1bbcdb3dfbc30911f00baf10ccf010e,0xb2c60e030cecfd0d130331213f02f033f043f0500600bb30e0bdd2bed3b10b00f06f07f080c32c7cdb4211bff094d412b41d52d6c0800f11b4211d7f0a4f0b5,0x5c8b3b41122f0cf0df1290f240c9c9cebd44bff25d7f2611d521241f13f14340e04f27f28424f294f2a11b82cfd22f0c4114f15f16ba0f2b0f2cf2df2e0d0beb,0xf1f2f2f30f31f321f13f15d8f17d9f18f19f1ad8d9cadff33f34f35030f360d6f0df37f38f39141f3a2f19f1adadbf18dbf17da300f3b411f3cd8f1bdaf1ccbb,0xcd1d3c0f12f14f16d8daf1df1ef1fcc00f3dd711f3edbf1cd9f1bd9dbf1df1ef1f]) c l4 n4
  have n5:13=s17_d_5.length:=rfl
  have l6:=lSF2 s17_d_6 13 s17_x_5 (dH s17_P 24 33 [0xb1020c1080b5090b62c22b7262c3b87c4]) c l5 n5
  exact lSr2 s17_B l6

def s18_T:=0x9bb09bb09bb09bb0
def s18_R:=[0,1,2,3]
def s18_E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:=[(43690,4,[1,2,3],false),(61680,4,[3,1,0],true),(65280,4,[2,1,0],true),(13107,4,[2,3,0],false)]
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(1,[(2,2,0),(1,3,1)]),(1,[(1,1,0),(0,2,3)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,2)]),(0,[(0,0,2)]),(1,[]),(2,[(0,2,0)]),(2,[(3,1,0)]),(1,[(3,1,0)]),(3,[]),(1,[(2,2,0)]),(1,[(1,1,0)]),(3,[(0,2,0)]),(0,[]),(3,[(0,2,1)]),(1,[(0,2,0)])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[4,5,7,8,9,11,12,15],[0,1,2,3,6,10,13,14])
def s18_PM:=[16,32,128,256,512,2048,4096,32768]
def s18_QM:=[1,2,4,8,64,1024,8192,16384]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
def s18_P:=[[6,9,4,13,17,20,22,7,11,25,21,10,23,33,12,24],[16,27,28,31,35,0,1,2,3,5,8,14,15,26,29,30],[18,19,32,34,36,37,38,39]]
def s18_d_3:=[y6Y::qf,y3D::qr,y0::y4F::q9,y4G::ql]
def s18_x_3:=t16 s18_d_3
def s18_d_4:=[y2X::q3,q0M,y0r::q3,q1u,q1J,y1U::q3,y0C::q3,yp::yk::ql,yD::yp::qr,q28,y0i::q3,yb::yk::qf,y1S::q3,y28::q3,q1v,yD::yb::qy,yN::q3,y0::yW::ql,y0B::q3,[y0,y2,y3,y2o,y1]]
def s18_x_4:=t16 s18_d_4
def s18_d_5:=[yl::q3,yp::q3,q24,yD::q3,yb::q3,qI]
def s18_x_5:=t16 s18_d_5
def s18_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 7:=by
  have z:∀ s∈s18_Z,SP true s18_R s18_T s:=zS 1 s18_B s12_B s12_L (zS 4 s18_B s1_B s1_L (zS 8 s18_B s1_B s1_L (zS 0 s18_B s7_B s7_L (zN))))
  have tp:TP true s18_R s18_T s18_t:=mTP2 z
  have c:=mDC2 s18_B tp 20 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s18_PM s18_QM s18_C16 s18_K16
  have l3:=lSF2 s18_d_3 0 [] (dH s18_P 4 8 [3132865725]) c (LN0 true s18_T 2)
  have n3:4=s18_d_3.length:=rfl
  have l4:=lSF2 s18_d_4 4 s18_x_3 (dH s18_P 32 40 [0x2be057bf1a1b020b0220227288080b363c0b12c1]) c l3 n3
  have n4:20=s18_d_4.length:=rfl
  have l5:=lSF2 s18_d_5 20 s18_x_4 (dH s18_P 124 27 [0x3322511a600b132233113b45322900c2b5b52112b641b71b0003c363911c422c54b6420020b80c6522c71131b200c822b7131e03b918622c900b211ca3077b80,0x3b930e1b392cb23cc3b20010e21]) c l4 n4
  have n5:6=s18_d_5.length:=rfl
  have l6:=lSF2 s18_d_6 6 s18_x_5 (dH s18_P 24 26 [0x3453a1146004311b1300b49001]) c l5 n5
  exact lSr2 s18_B l6

def s19_T:=0x9bb0bbf09bb0bbf0
def s19_R:=[0,1,2,3,4]
def s19_E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:=[(21845,3,[2,3,1],false),(4042322160,7,[3,4,1,0],true),(572662306,4,[2,3,4],false),(52428,3,[0,2,3],false),(2857740885,6,[0,1,2,4],false),(4294901760,7,[0,1,2,3],false),(4026593280,4,[4,1,0],true),(858980352,4,[2,3,0],false),(2863289685,7,[0,1,2,3],false),(4278190335,7,[0,1,2,3],false)]
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,3,2),(3,4,1),(0,3,0)]),(2,[]),(1,[(2,3,2),(0,4,0),(3,3,2)]),(3,[]),(2,[(0,1,2)]),(1,[(0,3,0),(1,4,2),(0,5,1)]),(4,[(2,0,2)]),(5,[(3,0,3),(3,4,2)]),(1,[(3,3,0),(3,4,1)]),(2,[(0,0,2)]),(6,[]),(5,[(0,1,3),(3,4,2)]),(1,[(0,2,0),(3,4,1)]),(1,[(3,2,0),(3,4,3),(3,5,1)]),(1,[(0,3,2),(3,4,0)]),(5,[(0,0,1),(3,4,3)]),(1,[(0,3,2),(3,4,1)]),(7,[]),(1,[(0,3,2),(0,3,0)]),(1,[(1,3,2),(3,2,0)]),(8,[(3,1,3)]),(1,[(1,3,2),(0,4,0)]),(5,[(1,0,1),(0,4,3)]),(1,[(2,3,2),(0,4,0)]),(1,[(2,3,2),(3,3,2)]),(1,[(3,3,2),(3,4,0)]),(1,[(3,3,2),(0,3,0)]),(1,[(3,3,2),(3,2,0)]),(5,[(0,0,3)]),(1,[(0,3,0),(1,4,2)]),(1,[(3,3,0)]),(1,[(0,2,0)]),(1,[(3,2,0),(3,4,3)]),(1,[(0,3,2)]),(1,[(1,3,2)]),(5,[(1,0,1)]),(8,[]),(1,[(3,2,3)]),(5,[(2,0,1)]),(1,[(3,3,2)]),(1,[(0,3,0)]),(5,[(2,0,3)]),(9,[]),(5,[(3,0,3)]),(1,[(2,0,2)]),(5,[(3,1,3)]),(1,[]),(5,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[4,5,6,7,8,9,11,12,13,15,20,21,23,24,25,27,28,31],[0,1,2,3,10,14,16,17,18,19,22,26,29,30])
def s19_PM:=[16,32,64,128,256,512,2048,4096,8192,32768,1048576,2097152,8388608,16777216,33554432,134217728,268435456,2147483648]
def s19_QM:=[1,2,4,8,1024,16384,65536,131072,262144,524288,4194304,67108864,536870912,1073741824]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
def s19_P:=[[2,0,11,4,18,8,29,9,1,31,12,13,15,45,47,22],[26,41,50,25,27,52,35,40,3,17,20,28,54,34,37,38],[10,16,49,24,51,55,57,32,58,43,46,48,7,19,53,56],[59,5,30,33,36,60,61,42,44,6,14,21,23,39,62,63],[64,65,66,67,68,69,70,71,72]]
def s19_d_5:=[yS::yk::ql,y0r::q0G,yk::y2::y4s::q1,yb::y9::yk::q1,yb::y4t::q8,q1C,y1U::y0O::qd,y6Z::y0O::qr,y28::y1q::qd,y70::y1q::qr,y1E::q3]
def s19_x_5:=t16 s19_d_5
def s19_d_6:=[yF::q2,yS::q3,y8::yk::qa,yb::qs,q12,y0r::q2,yl::q0G,q1i,y9::yk::qa,yb::q1B,yk::qR,qR,yb::q1H,y0::y2::y4H::q1,y0::y4H::q1,y0::y2n::q1,y0O::qd,y1q::qd,y2U::q3,y4I::q2,y4I::qa,y4J::qa,yb::yN::q2,yN::q2]
def s19_x_6:=t16 s19_d_6
def s19_d_7:=[q1k,qj,yl::q2,q26,q1H,y0::y2::q0a,y14::q2,ym::q2,q1c,q0I,y0q::q2,yb::q2]
def s19_x_7:=t16 s19_d_7
def s19_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 9:=by
  have z:∀ s∈s19_Z,SP true s19_R s19_T s:=zS 0 s19_B s0_B s0_L (zS 4 s19_B s17_B s17_L (zS 1 s19_B s7_B s7_L (zS 2 s19_B s2_B s2_L (zE 0 3 s19_B s9_B s9_L (zS 16 s19_B s18_B s18_L (zS 12 s19_B s1_B s1_L (zS 16 s19_B s7_B s7_L (zE 0 4 s19_B s13_B s13_L (zE 3 4 s19_B s13_B s13_L (zN))))))))))
  have tp:TP true s19_R s19_T s19_t:=mTP2 z
  have c:=mDC2 s19_B tp 49 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s19_PM s19_QM s19_C16 s19_K16
  have l5:=lSF2 s19_d_5 0 [] (dH s19_P 43 60 [0x181e00101bd101e0bd1e00313d631ded15577c5c52aab0b0c5c51df1e0d6]) c (LN0 true s19_T 4)
  have n5:11=s19_d_5.length:=rfl
  have l6:=lSF2 s19_d_6 11 s19_x_5 (dH s19_P 615 119 [0x10010e1b188b11e055100b1011c60e0b1e11e20101be81bebe141410010018101c7010e0880e2be8be81121e001d2121e3c7101e0d2101e0d21031103023bf00,0x1100bf0e1203f00003bf001010e310b40e0f01b488b4001551b4e11e00181c8101e40b71c80e01b801001b70100141e00e61001b8bdb8bd1b8bd44114411010b,0x50e04010e0b588b50015510b50e04b5e04e00c9110b9201e0010b7b9b900330b90ba11b9b9d3031b701c0c000110e0c02003c00ba030c0411011016101013201,0x11030311d78830e131c13e0513d710010130ba101010101103030303130128830e11331321010101010101e12323002313312e112e11122110101010120100,0x1e10e510012e112e1112210e5ca7295d45e10ef405e10e5cb22ccacdae10ef40a2a21e20101b0b01b0b01a1410010010101010e6b0e11e0010181210101e2010,0x101010101e221310121212101e10303030313012e112e1112210ef7020e12e132e133223010304331e102110181d810101e051e0d5101e00101e0d8]) c l5 n5
  have n6:24=s19_d_6.length:=rfl
  have l7:=lSF2 s19_d_7 24 s19_x_6 (dH s19_P 655 86 [0x10e21007100c21002100c710105610104b70e010e01c201001c90100141e00e61001c2b1c2b11c2b1c6411c6c610efc0bb0e2ba0e2d90bb0e070e0d30e020e1d,0x9c30e15600bbbfbbbf3bb44bb3344310e21c40017001c10012001f0210151010e3ca101010101e10e51001c4c8c4c81c444c4114410e670e0bc0e020e0d40e05,0xe040e4ca0bc0e2cb0e240e6bc0e2cd0e24bcb8bcb84bc4e512210d5da1c1001b62717b6b60e0161515161c9010cb1b6010b60021200161e06020b6020db1601,0x2e11b6266112610e720efd02e1020e272e30202e10c30e05001261022f03f0412020f05122717220e01212561512dcce10101010120e1d11e1020202021dc012,0xe112e1112210ec790e19f060060e1560e1c3c30e490e7d10dd0ed2727995597dd5520eff0790e1ccf0700b20e1560e14f080e2cc0020e642e14cc2a4242a20e1,0x202020202f092f0a0032002f0b3040030300200323b2203032e337322732e130e0322332cece353256320eb70e020020e050e040ef8020e12eb3c10e1f0cf0d3,0x223b22737b2b20e03cf35353cf00ba00cdb2020db02030400b2303b200320020cf303cf2e13b224b233243]) c l6 n6
  have n7:12=s19_d_7.length:=rfl
  have l8:=lSF2 s19_d_8 12 s19_x_7 (dH s19_P 42 69 [0xc7b7c9bab399b3d3c1cad4d066c3b399b3cbcdd5dad066d0b39b39b3b366b39d066ce]) c l7 n7
  exact lSr2 s19_B l8

def s20_T:=0xbebebebebebebebe
def s20_R:=[0,1,2]
def s20_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[]
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s20_PM:=[2,4,8,16,32,128]
def s20_QM:=[1,64]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
def s20_P:=[[0,1,2,3]]
def s20_d_1:=[[yx,ya],[y9,y7]]
def s20_x_1:=t16 s20_d_1
def s20_d_2:=[[y0,ya,y3],y9::q1V,[y0,y2,y7],yx::q0o]
def s20_x_2:=t16 s20_d_2
def s20_d_3:=[qf]
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 4:=by
  have z:∀ s∈s20_Z,SP true s20_R s20_T s:=zN
  have tp:TP true s20_R s20_T s20_t:=mTP2 z
  have c:=mDC2 s20_B tp 0 3 6 2 4 1365 4095 s20_PM s20_QM s20_C16 s20_K16
  have l1:=lSF2 s20_d_1 0 [] (dH s20_P 0 0 []) c (LN0 true s20_T 0)
  have n1:2=s20_d_1.length:=rfl
  have l2:=lSF2 s20_d_2 2 s20_x_1 (dH s20_P 4 4 [272]) c l1 n1
  have n2:4=s20_d_2.length:=rfl
  have l3:=lSF2 s20_d_3 4 s20_x_2 (dH s20_P 4 4 [291]) c l2 n2
  exact lSr2 s20_B l3

def s21_T:=0x9bda9bda9bda9bda
def s21_R:=[0,1,2,3]
def s21_E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:=[(61680,4,[3,0,1],true),(13107,4,[3,0,2],false),(65280,4,[2,1,0],true),(255,4,[1,0,2],false),(21845,3,[2,3,1],false),(42405,4,[0,1,3],false),(50115,4,[0,1,3],false)]
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(2,1,0)]),(2,[(0,2,0)]),(1,[(1,1,0)]),(0,[(1,1,0)]),(1,[(3,1,0)]),(0,[(3,1,0)]),(6,[]),(3,[(3,0,2)]),(2,[(3,1,0)])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,3,4,6,7,8,9,11,12,15],[0,2,5,10,13,14])
def s21_PM:=[2,8,16,64,128,256,512,2048,4096,32768]
def s21_QM:=[1,4,32,1024,8192,16384]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
def s21_P:=[[2,0,3,1,4,15,16,17,5,8,10,18,19,20,21,22],[23,24,9,25,11,26,12,6,7,27,13,14]]
def s21_d_3:=[[y0,y2,y71,y3],y72::qf]
def s21_x_3:=t16 s21_d_3
def s21_d_4:=[[y0,y2,ya,y3,yt],[ym,y0,y2,ya,y3],yD::q0K,y0::y2::y2j::q9,q0M,q1J,y0::y2::y2F::q9,[yx,y0,y2,y3,yt],yx::ym::qf,yD::yx::qr,[yD,y0,y2,y3,yt],yD::ym::qf,y0::y3O::ql]
def s21_x_4:=t16 s21_d_4
def s21_d_5:=[qZ,yl::q3,yp::q3,yx::q3,[y0,y2,y3,yt],ym::qf,yD::q3]
def s21_x_5:=t16 s21_d_5
def s21_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 7:=by
  have z:∀ s∈s21_Z,SP true s21_R s21_T s:=zS 4 s21_B s1_B s1_L (zS 0 s21_B s16_B s16_L (zS 8 s21_B s1_B s1_L (zS 0 s21_B s12_B s12_L (zS 0 s21_B s0_B s0_L (zE 0 2 s21_B s10_B s10_L (zE 1 2 s21_B s20_B s20_L (zN)))))))
  have tp:TP true s21_R s21_T s21_t:=mTP2 z
  have c:=mDC2 s21_B tp 15 63 10 6 64 0x41041041041041 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16
  have l3:=lSF2 s21_d_3 0 [] (dH s21_P 0 0 []) c (LN0 true s21_T 2)
  have n3:2=s21_d_3.length:=rfl
  have l4:=lSF2 s21_d_4 2 s21_x_3 (dH s21_P 8 8 [319119874]) c l3 n3
  have n4:13=s21_d_4.length:=rfl
  have l5:=lSF2 s21_d_5 13 s21_x_4 (dH s21_P 141 48 [0x3343e0563437b011820023343411b1240e04223433443bc113b24341240e04221e04e01bd113b38341200241e0b4b51b645494b74b40209b79b80ea2e7464a4b,0x94b5ab9aba4be8411312bb0e0bb22731b6b8ba31e03bf1c0]) c l4 n4
  have n5:7=s21_d_5.length:=rfl
  have l6:=lSF2 s21_d_6 7 s21_x_5 (dH s21_P 26 30 [0x3563711b020b102b2311b330322101]) c l5 n5
  exact lSr2 s21_B l6

def s22_T:=0x7e7e7e7e7e7e7e7e
def s22_R:=[0,1,2]
def s22_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[]
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s22_PM:=[2,4,8,16,32,64]
def s22_QM:=[1,128]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
def s22_P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s22_d_2:=[[y8,ya,y3],[y0,y2,y1I],[y0,y2,y1p],[y0,y2,y3K],[y0,y20,y2],[yp,y2,y7],[y0,y2Q,y3],[y0,y2H,y3],[y0,y2F,y3],y4v::q1V,[y0,yd,y0E],y2S::q0u,y2l::q0u,y3O::q0u,y1S::q0u]
def s22_x_2:=t16 s22_d_2
def s22_d_3:=[y8::qf,[y0,y2,ya,y3],yl::qf,y9::qf,yp::qf,[y0,y2,y3,y7],y07::qf,yx::qf,y0::yd::q0u,[y0,y2,y3,y0E],y0D::qf,yD::qf]
def s22_x_3:=t16 s22_d_3
def s22_d_4:=[qf]
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 5:=by
  have z:∀ s∈s22_Z,SP true s22_R s22_T s:=zN
  have tp:TP true s22_R s22_T s22_t:=mTP2 z
  have c:=mDC2 s22_B tp 0 3 6 2 4 1365 4095 s22_PM s22_QM s22_C16 s22_K16
  have l2:=lSF2 s22_d_2 0 [] (dH s22_P 0 0 []) c (LN0 true s22_T 1)
  have n2:15=s22_d_2.length:=rfl
  have l3:=lSF2 s22_d_3 15 s22_x_2 (dH s22_P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s22_d_3.length:=rfl
  have l4:=lSF2 s22_d_4 12 s22_x_3 (dH s22_P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s22_B l4

def s23_T:=0x9bfa9bfa9bfa9bfa
def s23_R:=[0,1,2,3]
def s23_E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:=[(42405,4,[0,1,3],false),(43605,4,[1,0,2],false),(61680,4,[3,0,1],true),(65280,4,[2,1,0],true),(13107,5,[0,2,3],false),(21845,3,[2,3,1],false)]
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(1,[(3,0,1)]),(2,[(3,1,0),(3,2,0)]),(0,[]),(3,[]),(3,[(0,2,0)]),(4,[(3,0,1),(3,3,2)]),(4,[(3,0,2),(3,3,1)]),(4,[]),(2,[(3,1,0)]),(4,[(3,0,2)]),(2,[(3,2,0)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(3,[(3,1,0)]),(4,[(0,0,1)]),(5,[]),(4,[(3,0,1)]),(2,[]),(2,[(0,1,0)]),(1,[]),(4,[(0,1,2)])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12,15],[0,2,10,13,14])
def s23_PM:=[2,8,16,32,64,128,256,512,2048,4096,32768]
def s23_QM:=[1,4,1024,8192,16384]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
def s23_P:=[[4,3,8,0,6,1,9,16,11,22,5,23,18,25,26,24],[10,27,30,31,15,17,2,12,21,28,29,20,38,7,13,14],[19,32,33,34,35,36,37,39]]
def s23_d_2:=[[yb,yN,y0O]]
def s23_x_2:=t16 s23_d_2
def s23_d_3:=[yb::y0C::q1V,[yb,yx,y0,yC],yb::y0O::q1V,[yb,y0O,y0],[yb,ym,yN,y3],y0r::y04::q9,[yb,y0,y73,y1],[yb,y74,y0,y1],[yb,y0,yW,yC],[yb,y0,y3,y27]]
def s23_x_3:=t16 s23_d_3
def s23_d_4:=[y0C::q3,yb::yp::qy,y0::y2k::ql,yb::yx::qy,[yx,y0,y2,yC,y1],y0i::q3,y0O::q3,y0O::qr,yb::ym::q1V,ym::q0C,y0r::yb::qy,yb::y0::y04::q9,y1G::yb::qy,yb::yN::qy,y28::yb::qy,yb::y0::yW::q9,[yb,y0,yC,y3],[y0,y2,y3,y27,y1]]
def s23_x_4:=t16 s23_d_4
def s23_d_5:=[yp::q3,yx::q3,q24,ym::q3,yb::qy,qI]
def s23_x_5:=t16 s23_d_5
def s23_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 7:=by
  have z:∀ s∈s23_Z,SP true s23_R s23_T s:=zE 0 2 s23_B s8_B s8_L (zE 0 3 s23_B s12_B s12_L (zS 4 s23_B s3_B s3_L (zS 8 s23_B s1_B s1_L (zS 0 s23_B s22_B s22_L (zS 0 s23_B s0_B s0_L (zN))))))
  have tp:TP true s23_R s23_T s23_t:=mTP2 z
  have c:=mDC2 s23_B tp 22 31 11 5 32 0x4210842108421 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16
  have l2:=lSF2 s23_d_2 0 [] (dH s23_P 1 1 [3]) c (LN0 true s23_T 1)
  have n2:1=s23_d_2.length:=rfl
  have l3:=lSF2 s23_d_3 1 s23_x_2 (dH s23_P 8 10 [266381507003]) c l2 n2
  have n3:10=s23_d_3.length:=rfl
  have l4:=lSF2 s23_d_4 10 s23_x_3 (dH s23_P 67 91 [0x1909a433b00b0013b413aac2ab2255b350355b4b2bbbb16b5b6b65058bebc8bf02b3c3c440b7248b7b838b000b8]) c l3 n3
  have n4:18=s23_d_4.length:=rfl
  have l5:=lSF2 s23_d_5 18 s23_x_4 (dH s23_P 132 53 [0x114b9b941170097611b9b0aa161ba141b9101b41133bae0b2b3b1004bcbc4761b670c570e070e14b5b541c06b16c0bebf7066705500b50b7b80c6c7c8c9ca88c,0xb020b088b20e2b70c10e17cc71b1b30b84bd4bd00bd0c10060e16]) c l4 n4
  have n5:6=s23_d_5.length:=rfl
  have l6:=lSF2 s23_d_6 6 s23_x_5 (dH s23_P 20 30 [0x2e19b1b1b0b400b22e3002b3b600b1]) c l5 n5
  exact lSr2 s23_B l6

def s24_T:=0x98ba98ba98ba98ba
def s24_R:=[0,1,2,3]
def s24_E:=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:=[(61680,4,[3,1,0],true)]
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[1,3,4,5,7,11,12,15],[0,2,6,8,9,10,13,14])
def s24_PM:=[2,8,16,32,128,2048,4096,32768]
def s24_QM:=[1,4,64,256,512,1024,8192,16384]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
def s24_P:=[[0]]
def s24_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 5:=by
  have z:∀ s∈s24_Z,SP true s24_R s24_T s:=zS 4 s24_B s1_B s1_L (zN)
  have tp:TP true s24_R s24_T s24_t:=mTP2 z
  have c:=mDC2 s24_B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s24_PM s24_QM s24_C16 s24_K16
  have l4:=lSF2 s24_d_4 0 [] (dH s24_P 2 3 [229]) c (LN0 true s24_T 3)
  exact lSr2 s24_B l4

def s25_T:=0xabeeabeeabeeabee
def s25_R:=[0,1,2,3]
def s25_E:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:=[(3855,4,[0,1,3],false)]
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
def s25_PM:=[2,4,8,32,64,128,256,512,2048,8192,32768]
def s25_QM:=[1,16,1024,4096,16384]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
def s25_P:=[[0]]
def s25_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 5:=by
  have z:∀ s∈s25_Z,SP true s25_R s25_T s:=zS 0 s25_B s20_B s20_L (zN)
  have tp:TP true s25_R s25_T s25_t:=mTP2 z
  have c:=mDC2 s25_B tp 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16
  have l4:=lSF2 s25_d_4 0 [] (dH s25_P 2 3 [231]) c (LN0 true s25_T 3)
  exact lSr2 s25_B l4

def s26_T:=0x99ba99ba99ba99ba
def s26_R:=[0,1,2,3]
def s26_E:=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:=[(61680,4,[3,1,0],true),(3855,4,[0,1,3],false),(13107,4,[2,0,3],false),(43605,4,[0,1,2],false)]
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,2,0)]),(2,[]),(3,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[1,3,4,5,7,8,11,12,15],[0,2,6,9,10,13,14])
def s26_PM:=[2,8,16,32,128,256,2048,4096,32768]
def s26_QM:=[1,4,64,512,1024,8192,16384]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
def s26_P:=[[0,3,1,4,2,5,6]]
def s26_d_4:=[q24,[y0,y2,y3,y1,yt]]
def s26_x_4:=t16 s26_d_4
def s26_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 6:=by
  have z:∀ s∈s26_Z,SP true s26_R s26_T s:=zS 4 s26_B s1_B s1_L (zS 0 s26_B s8_B s8_L (zS 0 s26_B s16_B s16_L (zE 0 3 s26_B s10_B s10_L (zN))))
  have tp:TP true s26_R s26_T s26_t:=mTP2 z
  have c:=mDC2 s26_B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s26_PM s26_QM s26_C16 s26_K16
  have l4:=lSF2 s26_d_4 0 [] (dH s26_P 5 5 [9218]) c (LN0 true s26_T 3)
  have n4:2=s26_d_4.length:=rfl
  have l5:=lSF2 s26_d_5 2 s26_x_4 (dH s26_P 18 23 [0x1e10e2256330e221e30e120]) c l4 n4
  exact lSr2 s26_B l5

def s27_T:=0x99babfba99babfba
def s27_R:=[0,1,2,3,4]
def s27_E:=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:=[(4042260480,4,[3,1,0],true),(858980352,4,[2,0,3],false),(4026593280,4,[4,1,0],true),(21845,3,[3,2,1],false),(252641280,4,[0,1,3],false),(50529027,4,[0,3,4],false),(4278255360,6,[4,2,1,0],true),(251662080,4,[4,0,1],true),(2863289685,7,[0,1,3,2],false),(4042264335,7,[0,1,3,2],false),(2857740885,5,[0,1,2,4],false),(3425946675,5,[0,2,4,1],false),(4294901760,6,[0,1,2,3],false),(252645135,6,[0,1,3,4],false)]
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,2,0),(1,3,1)]),(1,[(3,1,0),(1,3,2)]),(2,[(2,2,0),(1,3,1)]),(0,[]),(3,[]),(1,[(3,1,0)]),(2,[(2,2,0)]),(4,[]),(4,[(3,1,2)]),(5,[(0,1,2)]),(6,[(3,3,1),(1,4,0),(0,2,5)]),(6,[(3,3,1),(1,4,0),(3,2,5)]),(5,[(2,1,2)]),(2,[(1,1,0)]),(7,[]),(1,[]),(1,[(1,1,0)]),(8,[(1,0,3),(3,1,4)]),(8,[(1,0,3),(0,1,4)]),(9,[(1,0,1)]),(10,[]),(8,[(3,1,2),(1,4,0)]),(11,[]),(8,[(3,1,2),(1,4,3)]),(6,[(1,3,2),(2,4,0)]),(8,[(3,3,2),(0,2,0)]),(5,[(0,0,2)]),(6,[(1,3,2),(0,4,0)]),(1,[(1,0,2)]),(2,[]),(0,[(3,1,0)]),(5,[]),(8,[(3,0,2)]),(6,[(0,3,0)]),(9,[(0,0,3),(1,4,1)]),(9,[(0,0,3),(3,4,2)]),(11,[(2,3,2)]),(6,[(0,3,2),(3,4,0)]),(7,[(0,1,0)]),(0,[(0,2,0)]),(7,[(3,2,0)]),(12,[(2,0,3),(1,4,1)]),(12,[(1,1,3),(2,2,3)]),(8,[(0,2,0),(1,1,4)]),(2,[(0,2,0)]),(6,[(2,3,0),(1,4,2)]),(6,[(1,2,0),(3,3,4)]),(2,[(3,1,0)]),(6,[(2,3,2)]),(6,[(0,3,2)]),(8,[(1,0,3)]),(13,[]),(8,[(3,0,3)]),(6,[(3,3,2)]),(12,[(0,0,3)]),(12,[(3,0,3)]),(6,[(1,3,2)]),(8,[(3,1,2)]),(8,[(0,2,0)]),(8,[(1,0,1)]),(8,[(3,3,2)]),(6,[(2,3,2),(3,3,2)]),(8,[(1,0,2)]),(10,[(0,0,3)]),(9,[(0,0,3)]),(6,[(0,2,0)]),(9,[(3,1,3)]),(6,[(2,3,0)]),(12,[(2,0,3)]),(0,[(2,2,0)]),(6,[(1,2,0)]),(8,[(3,0,1)]),(0,[(1,1,0)]),(6,[(1,3,0)]),(12,[]),(6,[(2,2,0)]),(6,[(3,2,0)]),(6,[]),(8,[]),(9,[]),(8,[(3,1,0)])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[1,3,4,5,7,8,9,10,11,12,13,15,17,19,20,21,23,24,27,28,31],[0,2,6,14,16,18,22,25,26,29,30])
def s27_PM:=[2,8,16,32,128,256,512,1024,2048,4096,8192,32768,131072,524288,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s27_QM:=[1,4,64,16384,65536,262144,4194304,33554432,67108864,536870912,1073741824]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
def s27_P:=[[4,3,15,14,5,7,29,6,9,31,16,8,56,77,20,51],[22,32,74,1,48,28,13,53,24,30,0,55,33,81,2,82],[85,87,70,83,27,114,49,59,88,90,91,99,100,102,84,86],[92,94,96,97,101,109,112,125,39,54,58,89,93,95,103,111],[113,115,117,122,128,143,144,145,160,172,11,19,98,108,110,116],[123,127,131,134,138,139,147,148,150,151,152,153,158,44,164,171],[67,78,104,105,106,107,118,120,121,124,129,130,132,133,135,137],[140,141,142,149,156,159,161,162,163,165,179,180,181,184,191,65],[12,21,119,126,136,146,36,154,155,157,41,174,182,183,187,188],[190,192,193,194,195,201,202,205,208,211,213,214,215,222,223,229],[79,17,25,26,35,40,43,47,166,167,50,168,169,170,173,175],[176,185,189,196,198,199,200,203,204,207,209,217,218,220,221,224],[225,228,237,274,64,301,34,37,38,42,52,57,177,178,186,197],[206,210,212,216,219,226,227,231,234,235,236,241,242,245,246,248],[249,62,250,251,252,253,255,256,63,258,259,260,261,262,263,264],[265,266,268,269,270,272,273,276,277,278,281,282,283,286,287,289],[291,292,294,296,298,66,305,306,307,308,309]]
def s27_d_2:=[[y1J,y1v,y0],[y1w,y3P,y2]]
def s27_x_2:=t16 s27_d_2
def s27_d_3:=[[yq,y1V,y0,ya],[ym,y0,y2Y,y0k],[y1J,ym,y0,y0k],[y1v,y0,y2,y0k],[y1J,y2p,y0,y1],[y1J,y0,y75,y0k],[yq,y1w,yN,y2],[y3P,y0,y2,y00]]
def s27_x_3:=t16 s27_d_3
def s27_d_4_0:=[[y2Z,y0,ya,y7,y4],y0::y1x::ya::qu,[yq,yb,y0,ya,y7],y0P::q14,[y0,y2,y1e,y7,y1],y1V::y0::ya::qu,[yq,yb,yx,y0,ya],[y0,y2,ya,y1,y0k],y0P::yx::qr,[yx,y0,y2,y1e,y1],y0P::ym::qf,[yq,yb,y04,ya,y3],yN::yW::ya::qu,[yq,yb,yN,ya,y3],[yq,yb,y0,ya,y00],[yq,yb,y0,yW,ya],[y2q,yb,y0,ya,y3],[yb,y0,y1e,ya,y3],[y2q,y0,y2,yV,y3],[y0,y2,yV,y3,y4K],[y0,y2,y0o,y4L,y1],y0P::yo::qf,y0P::q0l,y0P::y0V::qr,y0P::y0::y0x::q9,[y0,y2,y1e,y76,y1],[y77,y0,y2,y1e,y1],y9::y0v::qc,y0::y2::y78::qu,y9::y13::qc,[yb,y9,ym,y7,y4],[y9,ym,y2,y7,yc],y9::y0::y1x::qu,[y0,y2,y1,y1Q,yR],[ym,y0,y1x,y2,y4],[y2Z,y0,y1x,y2,y4],[y79,y2Z,y0,y2,y7],[yq,yb,y0,y1x,y2],[y0,y1x,y2,y1,y7a],[y7b,y0,y1x,y2,y1],y25::q29,[y25,y2,y7,yc,y1],y0W::y30::qr,[y30,y0,y2,yc,y7c],[ym,y1V,y0,y2,y4],[ym,y0,y2,y0k],yq::yb::y1V::q0o,yq::y1V::q0o,[y0,y2Y,y1,y0k,y4],[y1J,y0,y1,y0k,y4],[y0,y2,y1,y0k,yZ],[y0,y2Y,yc,y1,y0k],[y1J,y0,yc,y1,y0k],[y2p,y0,y2,y1,y0k],[y0,y2Y,y1,y0k],[y0,y2,y1,y0k,y7d],[y1J,y0,y2,y1,y0k],[y1J,y0,y1,y0k],[y2q,y0,y2,yX,y3],[yo,y0,y2,y23,y3],[ym,y0,y2,y3,y7e],[ym,y0,y2,y4M,yR],[ym,y2,y3,y1F,yZ],[ym,y0,y2,yZ,yR]]
def s27_d_4_1:=[yO::yY::qf,y2q::yO::qf,y1w::y04::q1A,y04::y2::y31::qu,[y1E,y0,y2,y00,y1],y1w::yN::q1A,[yq,yN,y0,y2,y00],[y1E,y0,yW,y2,y1],yN::y2::y31::qu,yb::y3P::qf,yo::y1E::qf,yq::yb::y1w::q0o,[y1w,y0,y7f,y2,y4],[y1w,y0,y7g,y2,y1],[yq,yb,y0,y2,y31],[yo,y0,y0x,y3,yc],[y0,y2,y32,y1,yR],y0W::y0::y0x::q9,[y0,y2,y0x,y1,yR],[y0,y0x,y1,yR],[y2p,y0,y2,y1,yZ],[y2p,y1v,y0,y2,yc],[y7h,y0,y4N,y2,yc]]
def s27_d_4:=(s27_d_4_0++s27_d_4_1)
def s27_x_4:=t16 s27_d_4
def s27_d_5_0:=[y21::yF::q3,y21::q3,yF::qs,yF::qt,ym::yF::qi,yF::qn,y21::yF::qf,yF::q1b,yF::q1Q,yS::q0K,yS::q14,ym::yS::q3,y1r::qs,y1r::q8,y2r::qt,y2r::qd,ym::y8::q29,[y0,y2,y3,y1,y3F],y0::y2::ya::y1I::qu,y0::y0v::q0A,y1s::yl::q0K,yq::yl::q0K,y1D::qs,y0::y3M::ya::qc,y1D::y0::ya::qc,y0::yT::ya::qc,yb::y0::ya::qc,y0::y2::yV::qc,y1G::qt,[y0,y2,y0o,ya,y7,y1],[y1s,y0,y2,ya,y7,y1],[y0,y2,ya,y7,yc,y1],[yq,y0,y2,ya,y7,y1],y0::y2::ya::qc,yb::yx::y0::ya::qu,yx::y0::y2::yV::qu,y1G::yx::qd,[yx,y0,y2,y0o,ya,y1],[y1s,yx,y0,y2,ya,y1],[yx,y0,y2,ya,yc,y1],[yq,yx,y0,y2,ya,y1],q2h,y0::y13::q0A,yb::ym::q1b,ym::q1y,y7i::qs,y0::yT::y0o::ya::q9,y04::y2::q0A,yN::y2::q0A,y0::y2::ya::y00::qu,yb::y04::q0A,yb::yN::q0A,yb::y0::ya::y00::qu,yb::y0::yW::ya::qu,[yb,y0,yV,ya,y3,y4],yb::y0::y0o::ya::q9,y1s::yb::q0K,yo::yb::q1b,[yq,yb,y0,ya,y3],y7j::qs,yO::qs,yO::q1b,[y0,y2,y0o,y3,y4O,y1],y2L::q1w]
def s27_d_5_1:=[y0::y2::y3I::ya::q9,q2i,y1s::q0x,q2j,y4r::q0x,yo::q1x,y0::y2::ya::y4L::qu,y1G::q1w,y1s::y1G::q3,[y0,y2,y0o,ya,y7k,y1],[y7l,y0,y2,y0o,ya,y1],y2q::qZ,[y0,y2,ya,y3,y4K,y1],yo::q1y,y0P::q2,[y0,y2,y3,yc,y1,y7m],y0P::qZ,y0P::qg,y0P::q3,[y0,y2,ya,yc,y1,yR],[y0V,y0,y2,ya,yc,y1],y0::y2::y1e::ya::q9,y0::y2::y1e::q9,y0::y2::y0v::y1I::qu,[yq,yl,y0,y2,y1I,y1],y0::y2::y1p::y0v::qu,[yq,yl,y0,y2,y1p,y1],yo::y0r::qi,y9::y0::y0v::q1,y0::y2::y0v::qc,yx::y0::y2::y0v::qu,[y0,y2,y0v,y3,yc],q1z,y3G::q2,yl::y9::qc,yq::yl::q14,yq::yl::yx::qr,yl::y04::qa,yl::qz,yo::yl::qn,y0::y0b::q29,q0H,y9::yk::q29,y9::ym::q29,y1D::y9::y0::qc,yb::y9::y0::qc,y9::q1r,y9::qJ,y9::y0::y13::q1,[yb,y9,ym,y0,y3,y4],y9::ym::qn,q0N,q1X,y9::q0m,y0::y2::yX::qc,y0::y2::y13::qc,yb::ym::q1Q,[ym,y0,y2,y7,yc],y0::y2::y0F::qc,yY::qt,y2Z::q1Q,y7n::q14,y0::y2::y2T::qc,y0::y04::q29]
def s27_d_5_2:=[yb::y0::y1x::q1A,y0::y1x::q1A,[yq,yb,y0,y2,y7],y7o::qd,yO::qt,yO::q1Q,[y0,y2,y7,y1,yZ,y4],y30::qd,[y0,y2,y7,yc,y1,yZ],y0W::q1r,y30::q0D,yx::q25,yx::y0::y2::y13::qu,[yb,yx,ym,y0,y2,y4],[yx,ym,y0,y2,yc],yx::y0::y2::y0F::qu,yx::yY::qd,yb::y1V::qd,y1V::qd,yx::y0::y04::q1A,yq::yb::yx::q0o,[y0,y2,y1,y0k,y4],[yx,y0,y2,y1,yZ,y4],[y0,y2,yc,y1,y0k],[y0,y2,y1,y0k],[yx,y0,y2,yc,y1,yZ],q0O,y0i::q25,ym::q1D,y0::y2::y23::yX::q9,q1C,y7p::q28,yo::q1D,y1R::qJ,y0::y2::y32::q1,y0::y2::y7q::q1,[yb,ym,y0,y13,y3,y4],[ym,y0,y2,y13,y3,yc],ym::y7r::q3,[yb,ym,y2R,y0,y3,y4],ym::y2R::qn,yb::ym::y04::q0y,yb::ym::yN::q0y,[yb,ym,y0,y2,y00,y4],[yb,ym,y0,yW,y2,y4],y0::y2::y7s::q1,yO::ym::qi,[ym,y0,y2,y3,yZ,y4],[ym,y0,y2,y3,yc,y4M],[ym,y2,y3,yc,y1F],[y0Q,ym,y2,y3,yc],ym::q1F,y0W::ym::qn,[ym,y0,y2,yc,yR],[y0V,ym,y0,y2,yc],y0::y2::y0F::y2s::qu,y15::y0::y2::y0F::qu,yb::y0::y0F::q1,q1E,y0::y2::y0F::qS,yY::q0S,y15::yY::qd,y0::y2::y4P::q1,yb::yY::qi]
def s27_d_5_3:=[yY::q1P,yY::qn,y0::y7t::qa,yf::y04::qa,yO::yf::q3,yO::yf::qf,y0::y7u::y2S::ql,y0::y2::y7v::y2T::q9,q1Y,y0::y04::yW::q1A,yq::yb::y0::y04::q0u,y0::y04::y2::y7w::qu,y7x::y0::y04::q1A,yN::qz,yN::q06,yb::y1E::q3,yq::yb::yN::qf,y1E::q3,yo::yN::qi,y0::y2::y0s::y00::qu,yb::y1w::qd,[yq,yb,y0,y2,y00],y1w::qd,y0::yW::y2::y0s::qu,yb::y0::y2::y31::qu,[yq,yb,y0,yW,y2],y0::y2::y7y::q1,y0p::yO::q3,yO::qn,yO::y0::y7z::q0y,y7A::yO::qi,y0p::yO::qf,yo::y0z::qn,q1Z,y0Q::yo::qn,yo::q1F,yo::y0p::qn,y0::y2::y0x::q1,y0::y0x::q1,[y0,y2,y1,yZ,yR,y4],[y0V,y0,y2,y1,yZ,y4],y0::y2::y32::qS,y0W::y0z::q3,y0z::q0l,q20,y0::y2::y0x::qS,y0::y0x::qS,y0::y2m::qS,y0Q::y0W::q3,y0Q::q0l,y25::qg,[y0,y2,yc,y1,yZ,yR],[y0,y2,y1,yZ,yR],[y0V,y0,y2,yc,y1,yZ],y0::y7B::y2::qS,y0W::q0m,y0p::q0l,y2p::q0D,[y0,y4N,y2,yc,y1]]
def s27_d_5:=((s27_d_5_0++s27_d_5_1)++(s27_d_5_2++s27_d_5_3))
def s27_x_5:=t16 s27_d_5
def s27_d_6_0:=[yl::q2,y0::y2::y2K::qu,yF::q2,yF::qi,yS::q3,y8::qs,y8::qt,ym::q1k,y8::qg,yl::qj,yl::qs,y0::y2::ya::y3::qc,y0::y2::ya::qc,y07::qj,yx::y0::y2::ya::qu,yk::qj,ym::qj,yf::qj,y0::yT::q0A,yb::qj,yb::qs,y0::yu::q0A,yr::qs,y0::y2::ya::y3::y4O::qu,y2L::qj,y0::y2::yV::q0A,q12,y1G::qj,y1G::q2,y0::y2::y0o::q0A,q2l,y1s::qZ,yo::qj,y0::y2::ya::y3::yc::qu,y0::y2::ya::qS,yq::qZ,qj,yl::y0::y2::y3::y1I::qu,yl::y0::y2::y1I::qu,y0::y2::y1I::qu,yl::y0::y2::y1p::qu,y0r::q2,yl::q1G,q1G,y12::q2,y0::y2::y3J::q1,yl::q1B,yl::y0::q02,yl::qt,yl::yx::qd,yl::ym::q2,yl::yb::q2,yo::yl::q2,yl::qg,yq::yl::q3,q1i,y9::qt,y9::q1H,y9::ym::q2,yb::q1B,y9::qg,y1D::q2,yk::qt,ym::qt]
def s27_d_6_1:=[yf::qt,y0::y3M::q29,y1D::qt,y0::yT::q29,yb::qt,y0::yu::q29,yr::qt,y0::y2::y7::yc::qu,q1r,yq::q14,y0::y2::y2Q::q1,qt,yx::yk::qd,yx::ym::qd,yx::yf::qd,yb::yx::qd,yr::yx::qd,yx::q27,yx::q0D,yq::yx::qr,yk::qR,qR,y1R::q1H,yk::qJ,qJ,y0i::yk::qd,ym::yk::qi,y0z::q2,y0H::q2,yo::yk::qi,ym::q1I,q1I,ym::y2R::q2,ym::y0::y7C::qa,ym::yf::q2,yb::ym::qi,ym::q1d,yr::ym::q2,[ym,y0,y2,y3,yc,y4],ym::qn,yf::q0P,q0P,yf::q0S,y15::yf::qd,yY::yf::q2,yY::q2,yb::yf::q2,yf::q1P,yf::qg,y0::y2S::qa,y2l::q2,y0::y2::y2T::q1,y2M::q2,yb::q2m,q2m,yb::yN::q2,yN::q2,yb::qz,qz,yb::q06,y0p::q2,yb::q0b,q0b,yo::yb::qi]
def s27_d_6_2:=[yq::yb::qf,y2N::q2,yO::q2,yO::qi,y0::yu::y2::qS,yr::qg,yo::qn,y0Q::q2,[y0,y2,y3,yc,y1,yZ,y4],q0Q,q0R,y0V::q27,y0z::qg,q21,y0Q::qg,y0::y2P::y2::qS,q2o,y0W::qg,y0p::qg,q0m,y0V::q0D]
def s27_d_6:=(s27_d_6_0++(s27_d_6_1++s27_d_6_2))
def s27_x_6:=t16 s27_d_6
def s27_d_7:=[q1k,qj,yl::q2,q26,y0::q02,qt,y07::q2,yx::qd,q1H,ym::q2,yf::q2,qT,y0D::q2,q1c,yb::q2,q1d,yr::q2,yo::q2,qN,qg,yq::q3]
def s27_x_7:=t16 s27_d_7
def s27_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 9:=by
  have z:∀ s∈s27_Z,SP true s27_R s27_T s:=zS 20 s27_B s1_B s1_L (zS 16 s27_B s16_B s16_L (zS 12 s27_B s1_B s1_L (zS 0 s27_B s0_B s0_L (zS 16 s27_B s8_B s8_L (zS 0 s27_B s7_B s7_L (zS 8 s27_B s4_B s4_L (zS 8 s27_B s3_B s3_L (zE 0 4 s27_B s21_B s21_L (zE 2 4 s27_B s23_B s23_L (zE 0 3 s27_B s24_B s24_L (zE 1 3 s27_B s25_B s25_L (zS 16 s27_B s26_B s26_L (zS 0 s27_B s9_B s9_L (zN))))))))))))))
  have tp:TP true s27_R s27_T s27_t:=mTP2 z
  have c:=mDC2 s27_B tp 81 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s27_PM s27_QM s27_C16 s27_K16
  have l2:=lSF2 s27_d_2 0 [] (dH s27_P 1 2 [191]) c (LN0 true s27_T 1)
  have n2:2=s27_d_2.length:=rfl
  have l3:=lSF2 s27_d_3 2 s27_x_2 (dH s27_P 9 18 [0xb8bfb8c2c2c3bfc4c4]) c l2 n2
  have n3:8=s27_d_3.length:=rfl
  have l4_0:=lSF2 s27_d_4_0 8 s27_x_3 (dH s27_P 57 106 [0xc2c21bf0c3401705b8c4c8b8e0b0c2b8e0bfb0b0b88b0b07d37c5fd00ac48e0f0f8b8f0fb87b88b8f0fd488f0fc8c3c5f0ff0fb0e0]) c l3 n3
  have l4_1:=lSF2 s27_d_4_1 8 s27_x_3 (dH s27_P 22 41 [0xc6cdbfb8c6cdb8c6f45bfc30c30c3c3bfbfbbd313]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:87=s27_d_4.length:=by decide +kernel
  have l5_0:=lSF2 s27_d_5_0 87 s27_x_4 (dH s27_P 191 14 [0x140e040e388002010a0e01101410e440e1880e22040e020a0e080202040e0a0e080e02020e021e00e0a70e2880010100101e0f66c20fd0121f660c4c8011510a,0x100d31c5c801d400c6011510f1010cd0f001cec60110e0cf41b3f460b57fd0171d5f01d67f02f013d720d82bdbfb0202e0f11d5d673f02d744c8c6b0b0002020,0x40e1b0b002f665]) c l4 n4
  have l5_1:=lSF2 s27_d_5_1 87 s27_x_4 (dH s27_P 184 30 [0xbd01d010d11d00d15f67b37d91f46f46d9f68c91501412d8d0c920bdd1bd15f67d20100bd0e0f03f27f28011d3f00bdcfbde0d200f030f274f11144c5ce2e0c9,0xf29f2a0c9040150f120f120e51e10010100a080f120e0a4aa1da311513a5ba07f13f04db00f05f04a0dbf130f04dbba0ca4ca0e11f1370f06f04701e10db030e,0x110106f14f07ac2a48aa0a0e010115]) c l4 n4
  have l5_2:=lSF2 s27_d_5_2 87 s27_x_4 (dH s27_P 301 48 [0x1f2b55c4f056f066f14f47f2c66a0aa776f2bc8a4b0a60e2110a0a0e0b000abea00a0f2da0e01e00e01001010f08bbaf15001e0f2e0e2f151101dc0313030f48,0x30010e01105b8f1611b033b8d493dcb8b83b83b8f091540b04e2f16b0f09b0b034b0a4b0c6400110e1f2ff3005505b807b85b850055040e4100f1780f31f32,0x5505350cd0807303f48070f1887738f33f498f34f19373557f174010501f1a0e6c9c9f350f3500363f360ba800404001b670f37b6070f0a0e5c10e54f0af0b4,0x70f371e00110e3f0b06603e0003030010e3200f8b1010104]) c l4 n4
  have l5_3:=lSF2 s27_d_5_3 87 s27_x_4 (dH s27_P 344 67 [0xc9f69f0c001e10e315c90f0c0f4a0e020e5b0b01101f1b15f1c15f4bd5746b0f1b5f1c1713ba1f38f1df1e65385f1ff20f01f38f1f4f4c4f1e346b0d6040e3f8,0xcf4dbf5f4dba35f1bf1df39bae1f4bf1e77b0b0f02ba6f39b06116f4e1f2161b0f1cf20169f3ab0e3bab03f45f3ab0d7f45b0b0014001101410e3b0b080e4440,0xe040e080e1880e1b0b051f8d15dd311531f0d81574bb1551415f6abe0f4f10e4f4fbfbfc3c30f4f0ba01f8e00f3bf6b00f3b00f690f220e1f22f22ddddf0a0bb,0x400f3cbdf3d0e4f28c30f230c3fd02df0d0f4f0e38804bdf3c40e0f3df2300100110e0730e070e07e2f08fd02e0babbf0b00bbf3ebbbb00bbbb11bbe05bbf8eb,0xdbb0e0bb0ba080e3f6cf6cbeba11f1803006f6d0e27600f3e01105080e1103f6e05]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:251=s27_d_5.length:=by decide +kernel
  have l6_0:=lSF2 s27_d_6_0 251 s27_x_5 (dH s27_P 1342 35 [0xe02001e0055070b90110e140e0202041e2507061e547421ea61e107304734511500c20c412110c82d390cb0c542428989cb0d4424200cbc50422489980c6442,0x2cd04209f000890e1484804400440e340404040c4404202ce04209cf0890f8c0d54848424289890e0f01d60e2c8cd0e1ce040e02020e0a0f02d7007600d3f0,0x1e000cf0a0e080d80e0ab9633c5b6d5d80e18001610530e0f110e0c4007300cbd4080e588044d09024020e0210e0d10e020e0d90d292f0351155115f6f10a,0xae09900f27f28f29f2a00b4115f1277daf130f6f1f04110dbf058ca019ca994159e20404e0009f0600f1433f07f2b0f8f1f47150f2cf2d00bcf0890def15247,0xb33f2eb33b6c0dc004f1090010044f2992f482b1008877f162b12f09f2f07b33f3092e0b53f90220f17f310073b13f32f18220022f2af06b1f2eb0b0f337b17f,0x49f34b1f19b12b12f1a0e040e2f350e2f36f37005501211020e21121020e040e155012120028f03915f0a1f102519f0b120f337f0c2b1b3f4af1b0204f12f14b,0x1b34b140b1b55115b3b3f1c0df1f38110b1f1db1b1f09f157f1e92ccb3b1f1ff20b3bcb3b95b31e0b355b3b10b31e0b30b6daf07b1b10e11f1092200202e0f13,0xf2b0e1f16f49221f4cf4df0cf39f68f0af0bf68f4ac9c9f1f2e0ccb62f4e24d94e0f04f472d92f345115f1bbdbdf201313f1915f1d7fd03c1f210e2ccf3a0011,0xf10920808e0dbf2cb1dc0e1b1b15115f0c0dff0df3bf3cf3d0b177b1f23f3eb1f212e1121212f6df6e2b124d24e0f05f2d2d22e0b1f1a5115b177b10404e0ca,0x9002b1005115b177b3cc0b612110b1201950e0d0095070f700110e1a0e0f710d00a1e2507061e5a7761ea61e10e09091030f720e44009e000f240e0b1001e005,0x50b90110e4b9f0e0b9d17f70f720e0d1f730703f50f74004b94b3b9b551150e0110b90f75b90e12001e0055070f910e6220020e01010e11210200115070f920e,0x202d60e2f73002009f3f00fd03d00201158990e0ca099070f500110e1af3f090f4009d70e09030f740110909e00e140f41cb630e130b3b1633b5f510f529213,0x1015f0e7f420e0b1001610530e37300b9f750e080e3b9f420212120044d225f711e0f2455b977b94d224f40f41220bc0b3f769bcb307345f931e095544011044,0x99bc4242aca00511b4a77f7601100a0af3f48f53f54ae0f77af5500f43ab100f568f53bc434b33b3f574f54f58f59cb200f78944002b1b0b04747f559bcf5899,0xbc42428b10051150f9480877bc0808f438bcf59008bcf798e04405501e4a1b57761e1f03919a1e0661161e0610e0f7a0a0330601100f53030700660677af7bda,0xa51160e0110d8f543307076f5a6e00f5b60]) c l5 n5
  have l6_1:=lSF2 s27_d_6_1 251 s27_x_5 (dH s27_P 1575 80 [0x110f7c0a015070f7d010a01e1001e0010b405f27a41e0a1aa767a6f5c1e2a1f951e0aa61e06610b45011a167761e1f28f7791a1e0661161e0610f7e0af29a487,0x7a116a60110a6a77a6a0f5dda077661e0f7f6f96aa0110f2af55336f5a66a7a76e0a6af5e0e4101e501f97007600f5ff6001e3011010e11e3070a010e0110110,0x1e201010e41100f61a001101e20f981e601e300db0f433e00e27606f5b61160f80f81067760166f99171171ef106af05f40a15167761e1a7676f5e1e10e02041,0x91e1661e3677b51e1610ca0a15107061e5a7761ea61e1306303e00e1f8204030110030e035351363e34f83f0740e011003033f6230f63301e25e00110f840403,0xf8500f8d0011005055f9a3f9b33550f86f0703344011036b0b03e1f0693f6243433434f6404040e1110404001145e040e31410411050fd0e65050550550e9f9,0xc40055011005151503365858033fd0e8fd0e953035335330f2c080e23303f630f9d8083835e015515515515514145531e045545e34f2df4143e143343f64004f,0x9ef9ff870de0e0204f7af82b1f8700b1b5005115b174b3fd0ee0fd0ef1fd0f0110b1fa0b1e000fa180e0f9e0fa1035060110e170066060f080f561e2507061e5,0x67761ea61e1301003e00e1f9f08030e230e03301306b300f870e7fd0f304001e00550b60e6dec1ddf2200c101100fd0f4040115011b60e5de0dddd0de535b353,0x3b33e077fa0f0e5635dddd6363b3b34fa230fa3f15f570703f7bf83b3b3b9b55115b97400110b9e04b3633c5c0fd0f7fa4fa510b30e0fa601630e02c52040fa7,0xfa8033fa9faa00334fa2fa446644f2ef58f5af62330fd0feb3010633fab004040e0103011b61e000c01c0110e8fac00c0c00e1630e03e0fadfa3fadfa5361613,0xfd101dfc0100dc0f5906f5b03f6300fae0faf036630fb0fb1006fb23fb30e04fb4fb5cc001001214f7cf842cc002fb620205115fd10b77b5cc0b612102f8bfb,0x72110fb40a015070fb801101e0001e001e205e00110fb504030fb90e01100505701fb8fb900b6017314fd10fb54511500b601b6110f7df8500b6b6c1fbafbbc0,0xf22f69c10f88b600fd113b50fbc01510fb62633fba21100b60e020e2fbb0e51101f8910e1fbdfbe55110fb708001610530e030e27300c1f880e6210f8901e444,0x1e1942041e1915677b3fd1171b61e321661e002041e201507061e1041e00014e1f7e9b1b34240225115b170b3fd1180b612110b120e120043001e0055070b901,0x10e1420e0b902b5b30fbffc0f17fa7726334fc1b3b3f09f51f5df86bcb3fbcf4607345fd11c1e0fd11d5527040110bce00b5fc2fc33263322fd120f31fa8fc40,0xe133004001e00550070022001e000fd1220f2f0e4cb00cbfc50cbb5fbfb5fc277335b5bab511fc6f32f786fd1256fa936b57b576ba6ba6bafc7baf30f52ba1e2,0xfd12767761e7ba77b51ea61e1b5fc0b5fc3b5313388b555fc8fd1293f1893faab0b03e183833b03b0fc90e22001e0055040e7b0b008bebe20e02021fc6fc8024,0x220e91310b0b0200115001102200bebe0020535453643343344f0efc5775635bebef19963b063b03]) c l5 n5
  have l6_2:=lSF2 s27_d_6_2 251 s27_x_5 (dH s27_P 730 12 [0x42242242424424424b04b0f4bfc1f4bfc43e0b06fc76b0fc942f1a242b06f5e6b0f644b0f454b0b0001020011001e0055070fd12b0110e140e220fa6b3017315,0x11500fd12c012110f362f5f90f440fabfbd2b0b04242e0b0beb0bef440f8a424200fd12efd12f04224b0bebeb00fd130442002f370420bef600b090fbe00204b,0x84b0b00424020440ea11001610530e030e2700f44f8a5580e21e10e11101150e030e2700220e555004010fca01e431e931e08f21f4281e23fcbfccfcdf671e2,0x38fce8fcf1e1310e1fd136fd1370042001e0055107001100110030e2f250e2fd044f25fd045700f250e1fd138fd1394420110f61f9cc7fac0cc0fd0472f6b2b5,0x8080c7fd0485151bbbb1714c74242c7031810e41001100fd138ba01101101101501e501e1001e150550e9fd1398005501100515150e1fd13a08001610530e0,0xc1f880e6fd13bf220fd13c00c1fcb0c10e6fd049fae00fd13d00f0d80e0fd049fcc010650310b60e07031010e2fd13efd13f008fd1400016105300107300dfdf,0xe6f25faf0fd14170fd14200f25fcd0f250ea8001610530e0f44f8a8e00e28804f80f9dfd13df6bc7fb00f0d0fd1438080c7c700bbfd144fd145fd146bbc7fce,0x51512e088c77170fd14780e051158c7177b7f818fd13bfd141fd04bfb108808fd04bfd1488e0440e2c7001610530e0220e5f6af6a0080f6c0fd14900fd04cfcf,0x220f230f790fd13c00fd142007606fb201616fd14a0fd144fd145fd1480fd1496776e011661e03e071e1703fd14b53058583365335330f3e080e23303fb30fd,22437047055840]) c l5 n5
  have l6:=(LNa l6_0 (LNa l6_1 l6_2))
  have n6:149=s27_d_6.length:=by decide +kernel
  have l7:=lSF2 s27_d_7 149 s27_x_6 (dH s27_P 1383 17 [0x2c242205821c401825b402e03b20322c8d302021b701022c52d42024209c60890cb0cd0e1484842420440898904400f0044202d42cecf2e29d5f01d69f02d7b,0x1b1d8f1122cccec2cf29292d0b12d1d92d22e0f0395f271f28195f29f2ab13b13f12daf13f04f26f26212db1b7ccb69b19f05922f10caf0622f14b1022cecff0,0x705f2bf471f2c019f2d5b40f08b9303f15f2e0dc01010f4802cecf2f1620f09f2f09f300b90f170e129292b92f3102209b99f3202200f1822f33022f07422458,0x141854223432f494241414242e1f16289f34989f19bcbcf1a2442484842242f35424e02898984422f3644229d5f0991b41e1b41b415167761e2b41e2b4121e2f,0x3767761e561e061e861e031e861e1c6f01f2ff34b4e0f0a66f0bf0c11f6ff4a11f1bf1c66f38f1d11f1e6161e2f1ff2011f4c61151e0f4d1e021e0f391e031e0,0x61e50d6091e2b4107061e567761ea61e1b4b4f39595953b453b455b455b49f02f309f4e33f21f3a55f8f933f0d955f3bf3cf3d55f23303302f3ef6d0f08f6e20,0x56f701f71013f725b4b2f24b20f0e01010f730d70f1906f0a03f4e3b2303b2f240e13663b233b20dede033b233f5006300b23deb203e0b32f74f75b3daf91235,0x61b3135b2f24b2b3b6c01b31f92f26cdd8f17f1a36f0b63f21b2f243e0b33f3fc0b6b63663b23b23b2f40f41c0c0f513e2636b2b2f52f423c0b23b21e002f76f,0x930dc22051f531f65115f545b40f0ec1303f77f550b6b60f110201f0c15f3a0c10f3f1b71e00b651152c12f430f5611b705151e0b711f890f5711b7089981e29,0x191e2967761e221e35187761e561e861e031e861e4f581e0f591151e331e061e542241e2967761e62147421e561e361e1422f782f944242d024286f1c689b233,0xb224424334581418522b24241414243848332343224e1838384422b24423b5f08f79f7ab5daf7bf5a3e156f5b1f7cb513f7d5b42e0b5f5c2121f95f7e2d1d9f3,0x12f3536f3863f0db23b23b2f40f4322f90336233223e0232e133b233f5d3236b2b2322b22f7f3020f260f960202d204201f1d1590f440f410f5611201e005121,0xf6511525b402e03b20322f5ef970224511554242121e0025151e20f5f11200dc020b6021e0051e1450f5c43034202202f0304201f1e15f3b0fd04c0f5101210f,0xd0504511554242021e0215151e0211fca0f6011201e031e031e031e031e251e59f05f3291e233f5077331e6337373f5d1e731e231f611e20ca0201f1f15f3c0f,0xe0f260f980b603b20b2f520f571b71df0df511502f80f81220f5c233b20f5f1b71b70f600511f99f6555f82b41151151e031613161e00331311b71b703f00f0,0x6f18f3636f2063f3df83f62f63dfb23b23b2f423663f84f85f9af9bb233b236f863f64633b233f61b7e01b71b712121e1b7b7b22f14f33251f4c15f23b233b25,0x11523b23b2f7f5151]) c l6 n6
  have n7:21=s27_d_7.length:=rfl
  have l8:=lSF2 s27_d_8 21 s27_x_7 (dH s27_P 44 94 [0xc2c4c8d3b4c5d4c6b4cdf00b2b2cecfb7b7f26b4d5f01b4d6b2b2f02d7b7b7d8b4b2b4f11b4b7b4f65d0d1b7b7d9b2]) c l7 n7
  exact lSr2 s27_B l8

def s28_T:=0x9bb89bb89bb89bb8
def s28_R:=[0,1,2,3]
def s28_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:=[(61680,4,[3,1,0],true),(3855,3,[0,3,1],false),(13107,4,[2,3,0],false),(255,3,[0,2,1],false),(43690,4,[1,2,3],false),(65280,4,[2,1,0],true)]
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0),(0,2,3)]),(0,[]),(1,[]),(2,[]),(2,[(0,2,1)]),(3,[]),(0,[(2,2,0)]),(4,[]),(0,[(1,1,0)]),(5,[]),(2,[(0,2,0)]),(5,[(1,1,0)]),(4,[(1,0,1)]),(4,[(3,0,1)]),(5,[(3,1,0)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(0,[(3,1,0)])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[3,4,5,7,8,9,11,12,15],[0,1,2,6,10,13,14])
def s28_PM:=[8,16,32,128,256,512,2048,4096,32768]
def s28_QM:=[1,2,4,64,1024,8192,16384]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
def s28_P:=[[3,1,2,5,9,7,19,8,18,20,4,22,23,13,16,21],[11,24,25,14,26,27,17,0,6,10,12,15,28,29,30,31]]
def s28_d_3:=[[yb,y0,y1H,y3],[yD,y0,yX,y1],y4G::ql]
def s28_x_3:=t16 s28_d_3
def s28_d_4:=[q1J,[yp,y0,y2,y3,y0w],yb::yp::qf,q28,[yk,y0,y2,y0E,y1],yD::yk::qr,y1S::q3,yD::y1S::qr,[yD,y0,y2,y1d,y1],yN::q3,yb::yN::qf,yb::y0::yW::q0u,y0B::q3,[y0,y2,y3,y2o,y1]]
def s28_x_4:=t16 s28_d_4
def s28_d_5:=[yl::q3,yp::q3,q24,[y0,y2,y0E,y1],yD::q3,yD::qr,[y0,y2,y3,y0w],yb::q3,yb::qf,qI]
def s28_x_5:=t16 s28_d_5
def s28_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 7:=by
  have z:∀ s∈s28_Z,SP true s28_R s28_T s:=zS 4 s28_B s1_B s1_L (zS 0 s28_B s2_B s2_L (zS 0 s28_B s7_B s7_L (zS 0 s28_B s2_B s2_L (zS 1 s28_B s20_B s20_L (zS 8 s28_B s1_B s1_L (zN))))))
  have tp:TP true s28_R s28_T s28_t:=mTP2 z
  have c:=mDC2 s28_B tp 18 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s28_PM s28_QM s28_C16 s28_K16
  have l3:=lSF2 s28_d_3 0 [] (dH s28_P 1 2 [188]) c (LN0 true s28_T 2)
  have n3:3=s28_d_3.length:=rfl
  have l4:=lSF2 s28_d_4 3 s28_x_3 (dH s28_P 22 23 [0x128180a6306020bd9523170]) c l3 n3
  have n4:14=s28_d_4.length:=rfl
  have l5:=lSF2 s28_d_5 14 s28_x_4 (dH s28_P 195 112 [0x5021123443050e3112820212423be51e02126912350b430211233aa53e0b0b143430e11e3b0b5b5bf1010e31e1252b611212423211221e20021212b22b71e0,0x2b82b90e1b1b2b8b20e7677c04e30e544747353ba3021120034430e1340034433b33c10403bb3c20e19b3bbb30e325c322c402124321e321]) c l4 n4
  have n5:10=s28_d_5.length:=rfl
  have l6:=lSF2 s28_d_6 10 s28_x_5 (dH s28_P 28 35 [0x5806115954501b41b0b104b60b7b9ba141]) c l5 n5
  exact lSr2 s28_B l6

def s29_T:=0x9bbbdff09bbbdff0
def s29_R:=[0,1,2,3,4]
def s29_E:=[(0,12,13),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:=[(5570645,3,[2,4,1],false),(572662306,4,[4,2,3],false),(13107,4,[2,3,0],false),(202116108,3,[0,3,4],false),(13369548,3,[0,2,4],false),(4042260480,4,[3,1,0],true),(4026593280,4,[4,0,1],true),(84215045,3,[3,4,1],false),(43690,4,[1,2,3],false),(2779096485,7,[0,1,3,4],false),(2857740885,7,[0,1,2,4],false),(4027576335,7,[0,1,2,4],false),(4042264335,7,[0,1,3,2],false),(4278190080,4,[2,1,0],true),(4278190335,7,[0,1,2,3],false),(3435934515,7,[0,1,2,3],false)]
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,2,0)]),(1,[(1,1,0)]),(3,[]),(2,[(0,2,1)]),(1,[(1,2,0)]),(4,[]),(5,[]),(5,[(0,2,0)]),(6,[(3,1,0)]),(1,[(2,0,1)]),(6,[(1,0,1)]),(1,[(2,0,2)]),(5,[(3,1,0)]),(6,[(0,2,0)]),(6,[(3,0,2)]),(2,[]),(6,[]),(7,[]),(8,[(3,0,1)]),(8,[(3,0,2)]),(9,[(1,0,2)]),(10,[(1,2,0)]),(11,[(3,0,1)]),(10,[(3,0,1)]),(11,[(0,0,2)]),(12,[(0,0,3),(3,4,2)]),(8,[]),(11,[(0,0,2),(3,0,3)]),(13,[]),(12,[(0,0,3)]),(9,[(3,0,3)]),(10,[(1,0,3)]),(10,[(3,0,3)]),(11,[(3,1,2)]),(12,[(3,1,3),(3,4,2)]),(11,[(3,1,2),(0,1,3)]),(12,[(3,1,3)]),(13,[(3,1,0)]),(14,[(3,1,3)]),(15,[(3,1,2)]),(15,[(3,1,3)]),(9,[]),(10,[]),(12,[]),(14,[]),(14,[(0,0,3)]),(15,[]),(11,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[4,5,6,7,8,9,10,11,12,14,15,16,17,19,20,21,23,24,25,27,28,31],[0,1,2,3,13,18,22,26,29,30])
def s29_PM:=[16,32,64,128,256,512,1024,2048,4096,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,268435456,2147483648]
def s29_QM:=[1,2,4,8,8192,262144,4194304,67108864,536870912,1073741824]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
def s29_P:=[[1,0,8,4,2,17,7,18,10,3,6,14,5,9,19,28],[30,15,43,44,20,54,55,56,57,58,59,66,71,48,60,61],[62,68,73,45,46,49,64,65,26,67,69,35,75,76,77,78],[50,51,52,21,53,24,63,70,72,74,38,40,41,42,13,79],[100,11,22,23,31,80,81,82,85,86,87,88,92,93,94,95],[104,105,106,109,115,116,117,122,123,124,12,16,25,27,29,32],[33,34,36,37,39,83,84,47,89,90,91,96,97,98,99,101],[102,103,107,108,110,111,112,113,114,118,119,120,121,125,126,127],[128,129,130,131]]
def s29_d_5:=[y03::q1e,yF::q0p,y7D::q2,y0::y2::y7E::q1,y2X::q0G,y2X::q0f,y0r::q0G,y0r::q05,yl::y9::y3::qU,y9::yp::y2::qU,[y9,yk,y2,y3,yj,y4],yD::y9::y0::qU,[yb,y9,y0,y3,yj,y4],y0::y7F::qa,y1T::q1B,y0::y2::y1H::qX,y0J::y1U::qa,y0J::y0C::qa,y0J::yp::qo,[y0,y2,yX,y3,y4,y0I],y0i::y0J::qa,[y0J,yk,y2,y3,y0I],y1S::q0f,y28::q0L,y0::yu::y1d::q1,[yD,y0,yu,y1,ye],yN::q05,y0::yW::yu::q1,[yb,y0,yu,y3,y0I],y33::y0::y2::y7G::qu,yO::y0::y7H::q0y,y0R::y3Q::q8,y29::y4Q::q8]
def s29_x_5:=t16 s29_d_5
def s29_d_6_0:=[y03::q2,yF::q2,y8::yp::qa,y8::yk::qa,y8::q0z,yD::qs,yb::qs,y0::y2::ya::y3::qU,y2X::q2,y0r::q2,yl::q0G,yl::q0z,yl::q2a,yl::q0J,y9::yp::qa,y9::yk::qa,yD::q1B,yb::q1B,y9::q00,y9::q0z,y0::y2::y1H::q1,y1U::q2,y0C::q2,[yp,y0,y2,y3,y1,y7I],y16::yp::q3,y16::q3,yp::q0B,y0J::yp::qa,yp::q1e,yp::q0f,qR,y0i::q2,[yk,y0,y2,y3,y1,y7J],y0H::q24,y0H::q3,yk::q0B,y0J::yk::qa,yk::q0p,yk::q05,y15::q2,yY::q2,y7K::q8,y0J::q00,[y0J,y0,y2,y3,y1,ye],[y0J,y0,y2,y3,y1,y0I],yD::q2,y0j::q2,y0j::qi,y3E::qa,y1S::q2,y28::q2,y0::y2::y1d::q1,[yD,y0,y2,y3,y1,y7L],yD::y0::y2::y1g::q9,yD::q0L,yD::q1e,yD::q0f,y1q::q2,y1q::qd,yb::q2,y4J::qa,yN::q2,y0::yW::qa,[yb,y0,y2,y3,y1,y7M]]
def s29_d_6_1:=[yb::y0::y2::y0s::q9,yb::q0L,yb::q0p,yb::q05,y33::q2,y33::qd,yO::q2,yO::qi,y0::yu::y2::yC::q1,[y0,yu,y2,y3,y1,ye],[y0,yu,y2,y3,y1,y0I],y1T::q2,y1K::qa,y0R::q2,y0R::q8,y7N::qa,y29::q2,y29::q8]
def s29_d_6:=(s29_d_6_0++s29_d_6_1)
def s29_x_6:=t16 s29_d_6
def s29_d_7:=[q1k,qj,yl::q2,q26,yp::q2,y0::q02,q1H,y0::y2::q0a,yf::q2,q22,y4S::q2,y0J::q2,y0::yd::qa,qT,y0D::q2,yD::q2,q1c,q0I,y0q::q2,yb::q2,q1d,q0e,q00,q0z,q13,q2a,qN,q0J]
def s29_x_7:=t16 s29_d_7
def s29_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 9:=by
  have z:∀ s∈s29_Z,SP true s29_R s29_T s:=zS 0 s29_B s0_B s0_L (zS 1 s29_B s16_B s16_L (zS 0 s29_B s7_B s7_L (zS 2 s29_B s2_B s2_L (zS 2 s29_B s2_B s2_L (zS 20 s29_B s1_B s1_L (zS 12 s29_B s1_B s1_L (zS 0 s29_B s0_B s0_L (zS 1 s29_B s12_B s12_L (zE 0 2 s29_B s21_B s21_L (zE 0 3 s29_B s21_B s21_L (zE 2 3 s29_B s6_B s6_L (zE 2 4 s29_B s13_B s13_L (zS 24 s29_B s1_B s1_L (zE 3 4 s29_B s13_B s13_L (zE 1 4 s29_B s28_B s28_L (zN))))))))))))))))
  have tp:TP true s29_R s29_T s29_t:=mTP2 z
  have c:=mDC2 s29_B tp 50 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s29_PM s29_QM s29_C16 s29_K16
  have l5:=lSF2 s29_d_5 0 [] (dH s29_P 136 56 [0x1e00101e104114e2910131e10b131b114b1b1a13101131336116311241442b28b208424e224488f0624228b1b10b2b1f1fb1e111b1b1b2b2f03b2b1b2e0292b0,0xb6b00b69929b6b6449929e132b68a0b0aaf20ab0b044aab0ae16b0b0]) c (LN0 true s29_T 4)
  have n5:33=s29_d_5.length:=rfl
  have l6_0:=lSF2 s29_d_6_0 33 s29_x_5 (dH s29_P 1625 44 [0x10010e11e0831423400110e03d53531e201012131e02141e2006d6151e021e00131e04101e001e10411441171e001e2b1101e031e10b1b31b112d58d6121d71b,0x31011031103020011330050e135063b931e407131e201011015031d816303f072f088d902031e00101e32211451e00ba100311bb31e0013131e12211451e00bc,0x100331bd10e01ba01001bc1e001010e210010e251be314534151411331010be1bb29910105910903bd8aa10105a10a03031130041010ba0036340311bf344061,0x1600b11010bc33006b10611c36b1b1b3031ba010011b350020053060c4b3551011bc1e0b31e101e0051011c5151180113011da2f078f08020dbbebfc3f210c4c,0x50cbda10101320100401103110e11361432463cc31e0310131e1221145131c031cd1173b21e331011211001e0214161e0ce31e0317f221e0319191e22513131e,0x223112921214b43b41e1314131e24131e22414e225435185415131412131e1434313411231e021141101e041e00121e001144020e0220e1110e1c0ce242442f,0x2324c644241161e0cd1e021e0bf1e2231132e1ccbb7742b445b924e0994c620020992e073310101370100b101103113e11001432433cf6100103301e03233104,0x2343311b3dc331331b2b21e061a121b31e0b45161e2b5b56b21b21b4121b1b4b3b41e1614181b31e0b11e1b311f03414e2854551854151614181f031e1464616,0x411881e0211b111b31e0b11e001e20b21b110b50e287001100c0dc00b5b12b1b1b2b28b18b1c1b1b1883313cd13b3b2b2b3b3c31100b2b26611b2b288cfbdb2b,0x24b2b445b9b2b1e0aab1c1b200b20aab2e11e000103301e08310230113311441e231012131e021011611b3140ef7020e132363232626218012381c00242829e4,0x3f099e029e02c6998912f2419e12824428ae31aa1f2511aa2aa8c1aa12f261ae12e244100130e01631432233450e030e0363231e201012131e02141e4001061b,0x311b0141e20101b0131b01410010010101010e754b0340ef3020e53236323262621e10211010101e2214101e00110b911ddb31e23131e122114511c7331d011,0x73b01e730131de611211001e021411317f27399b3339936363253b32293932363293f063b33e022443636355343435356630020e0c7de2e150e0220e232f2822,0xd12e0b6116631d031626e0c4673300263322bbdd22774254544b95992292d19202002273310010e11e02314234001010e331731453410010e117314534100100,0x1e201010010e2515141e2013131e12211451e1010331b010ef7070e13836383868681e10711012131e2214101e00110d8b31d2110103b31103301e0323310423,0x433d331331b0b01e2313131e0551e0b51131b5331b01]) c l5 n5
  have l6_1:=lSF2 s29_d_6_1 33 s29_x_5 (dH s29_P 470 84 [0x1e2315213131e153114153513100b50c7d300b52e050e2870e03b0b0b6e0b0d4b0b63b33313d0133b03e0c5113300b0311b0b0bdd288b0b04b054544d85aab0b,0xab0d4ab00b000b0e01e00010e3183143233450e53232432df3340e53f293f0442df3450ef2042241e201012131e1211451e20011b0b51e0b0f001141e20101b,0x1f0a1b0f00145101010101010e64b0b04180123810c7242b629e329e33df9e039e02d19b69e02f01b62442b6ae32ae21aa1f00a6a2ae0b6d4a332f022e14410,0x13303101631432233453cb3e06230efe02e910013303401631032239053353e1636392f0139233b93f0b3e263632232f01322368862e13236323262620efe02,0xe910013e31641032213053353e1636332f0233233d83f0c3e263632232f02322368862e1323632326262]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:82=s29_d_6.length:=by decide +kernel
  have l7:=lSF2 s29_d_7 82 s29_x_6 (dH s29_P 1641 42 [0x10e21002100d51017101d6100210050e010e01d701001d91e001010e210010e251bab31455415140ef1050e9bb0e2bc0e2b70e020e0b80e070e050e02003bd36,0x3b4356b46510e21be0012001bf1017101500120010e3c310101e25010e310010e2b41c4313c5351db150e620e0b70e070e0b80e020e050e4c30cb0e2cc0eac00,0xe2ce0e1c6cfdada45544554122103dc1be0e21c117171dd152c72c812b4de5d11d7010cb00212001e2d2010d303031301030312d43cd132f043f09212170e320,0xef21202e5070e070e020e02002e1177106f0a1bf001c17212b3f0b10015b5f0c2c912b4f2a5f2b1d9010cc101010717101f0d010f0e06061601060617f0f71cd,0xb37b3717f101f2c71010101010710101001010e2100110e210e21881170e1127878170181815001200122104515001522125f2d1517151f2e0e01051501d2010,0xb41f0d1e0b4002120e02051501040412b31422412140eb20ef40c20e4f2f2e7020e22e3b40b50e27020125102b4120012e012e01217121b40e0101010101e220,0xe1202021b501020212212e112120ec2c80e1b7b70e17c90e1b8b80050e4d30e2f0e0e720e9f112b5242f1224542f132450efd0f140e17ca0e1f30f310e020e05,0x20ea53232423442240e130202b72b70032002f3260802020e0200323f142030303030e032237632232267326732e032e03262620ea20e070e070e020e020ef,0x4020e53232423442243be0e1b3f333220e03f0567376f34352f352c8325f365c200bb00c0302060705020e03200203030f15303f0132f163d0632f173df26265,0x1010101010010010101e2010e110e02ca10e0f37f3810f18100210050e370010e351771455415140e1308060807b87b80037007f3950b50030300700373f1870,0x3033873673732373238380e06876b58553272350eb20e070070e020e050ef8070e16886485448641bf10101f3a3771f0532123f3b10015b5f3c2c9125f3d5c21,0xbc10ce10101e2010030310370070f19303f0217f1a31d0373517f1b1f0050eff02c80e1f3ef3f0e17c90e1f40f410050e2f150e2f190020e1f1c2b5242f1d24,0x542f1e2450e1302060b5040204500320e03030303002004245232364234423232424264453232450e0131c61c110171012131e221f111037301f053e11361f1c,0x32337712215221285227ca37123273b52122128babdc4cf2d42e17f0f88772b7202e002e6f1678787f1a202e002f422e37ca2e972ea4334452022403223b377b,0x9422440424045434343434e1322452245224223232e1324242245b4c552f042e178872e2f122b72b7202e002f432e2f1758872f1d2e202c22e002f442f45272e,0xf1072e272e01614121b915101b4101e221446461045401516414e115225b5121271422412245527212455b4db52e17f1088772e2f132b82b8202e002f462e158,0x787f1b2f1e2e202c22e002f472f482ef1072e352e1]) c l6 n6
  have n7:28=s29_d_7.length:=rfl
  have l8:=lSF2 s29_d_8 28 s29_x_7 (dH s29_P 40 80 [0xd5d6d7d9babbb7b7bcbdb8b8bebfc3c4c5dbcbccc0cec6cfdcc1c2c2ddc7cacaded1c8c8d2d3c9c9]) c l7 n7
  exact lSr2 s29_B l8

def s30_T:=0x99bbbfb099bbbfb0
def s30_R:=[0,1,2,3,4]
def s30_E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:=[(168430090,4,[1,3,4],false),(572662306,4,[2,3,4],false),(21845,3,[3,2,1],false),(52428,3,[0,3,2],false),(252645135,7,[0,1,3,4],false),(4026593280,4,[4,1,0],true),(252641280,4,[3,1,0],true),(50529027,4,[3,4,0],false),(2863289685,7,[0,1,3,2],false),(4278255360,6,[4,2,1,0],true),(4042264335,7,[0,1,3,2],false),(4027576335,7,[0,1,2,4],false),(3284386755,7,[0,1,3,4],false)]
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(1,[(1,0,2)]),(2,[]),(3,[]),(4,[(0,1,3),(3,4,2)]),(5,[(2,2,0)]),(5,[(0,2,0)]),(5,[(1,1,0)]),(5,[(3,1,0)]),(5,[(2,2,0),(1,3,1)]),(5,[(1,1,0),(0,2,3)]),(6,[]),(7,[]),(0,[]),(1,[]),(4,[(2,0,1),(0,4,2),(3,0,1)]),(4,[(2,0,1),(0,4,3),(3,0,1)]),(8,[(3,0,1),(1,3,0)]),(5,[]),(4,[(0,0,2),(3,4,3)]),(8,[(1,3,0),(2,2,0)]),(6,[(0,2,0)]),(4,[(0,0,3),(1,4,1)]),(8,[(3,1,2),(1,3,0),(3,4,5)]),(4,[(3,1,2),(3,4,3)]),(6,[(3,1,0)]),(4,[(3,1,3),(3,4,0)]),(1,[(2,0,2)]),(4,[(0,2,3),(2,0,4),(1,5,1)]),(4,[(0,2,3),(1,1,4),(0,0,5)]),(9,[(0,3,2)]),(9,[(0,3,2),(3,4,0)]),(4,[(0,0,1),(0,0,2)]),(4,[(0,0,1),(0,0,3)]),(9,[(1,3,2)]),(4,[(1,0,1),(3,1,2)]),(4,[(1,0,1),(3,1,3)]),(8,[(1,3,0)]),(9,[(2,3,2)]),(4,[(2,0,1),(0,4,2)]),(4,[(2,0,1),(0,4,3)]),(9,[(2,3,2),(3,3,2)]),(9,[(3,3,2)]),(10,[(3,0,1)]),(8,[(3,0,1)]),(8,[(2,2,0)]),(4,[(0,0,2),(1,4,1)]),(1,[(1,1,0)]),(9,[(0,3,0)]),(4,[(0,0,2),(0,4,3)]),(9,[(3,3,0)]),(11,[(1,1,3)]),(4,[(0,0,3),(3,4,2)]),(9,[(3,2,0)]),(4,[(3,1,2),(3,4,0)]),(4,[(3,1,2),(0,4,3)]),(9,[(0,2,0)]),(8,[(3,1,2),(1,3,0)]),(4,[(3,1,3)]),(4,[(3,1,3),(3,4,2)]),(8,[(3,0,3)]),(12,[(3,1,3)]),(10,[(3,2,3)]),(9,[(3,0,1)]),(9,[(2,3,0)]),(4,[(0,2,3),(2,0,4)]),(9,[(1,2,0)]),(4,[(0,2,3),(1,1,4)]),(8,[]),(4,[(2,0,1)]),(11,[]),(4,[(0,0,2)]),(9,[]),(4,[(0,0,3)]),(10,[]),(4,[(3,1,2)]),(8,[(3,1,2)]),(4,[(0,2,3)]),(4,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[4,5,7,8,9,10,11,12,13,15,16,17,19,20,21,23,24,27,28,31],[0,1,2,3,6,14,18,22,25,26,29,30])
def s30_PM:=[16,32,128,256,512,1024,2048,4096,8192,32768,65536,131072,524288,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s30_QM:=[1,2,4,8,64,16384,262144,4194304,33554432,67108864,536870912,1073741824]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
def s30_P:=[[2,1,3,11,0,18,12,5,13,4,14,8,6,58,7,72],[37,79,90,25,80,97,84,93,101,81,86,95,99,100,102,106],[53,68,82,83,87,89,91,92,108,109,111,42,85,88,98,103],[110,116,126,73,9,10,94,96,105,107,21,113,114,118,119,30],[34,120,124,130,142,71,74,78,104,112,115,117,121,128,132,137],[139,140,144,149,150,151,60,61,70,19,24,38,43,125,48,127],[133,134,135,136,138,141,145,146,147,152,153,154,155,156,66,69],[75,77,15,22,26,28,29,122,123,45,46,47,129,131,52,54],[143,148,59,165,166,167,64,16,17,20,23,27,31,32,33,35],[36,39,40,41,44,49,50,51,55,56,57,157,158,159,160,161],[162,163,164,62,63,168,65,169,67,76]]
def s30_d_1:=[[y3R,y2a]]
def s30_x_1:=t16 s30_d_1
def s30_d_2:=[[y3R,y9,ye]]
def s30_x_2:=t16 s30_d_2
def s30_d_3:=[[y9,y1P,y1,ye],[y12,y2a,y1,ye],[y3R,y0,y2,ye]]
def s30_x_3:=t16 s30_d_3
def s30_d_4:=[[yq,yF,y0,y2,ye],y2I::q0t,yY::y8::qo,y4T::yf::qo,y3H::q0t,[y0,y0y,ya,y1,ye],[yr,y0,y4U,y1,ye],[yq,y0,y2,yV,ye],[y0,y2,y1e,y1,ye],y9::y1P::q1,[y0,y2,y1P,y1,ye],[y12,y9,y1,ye],[y0,y2,y7O,y1,ye],yl::y2a::qX,[yq,yl,y9,y1,ye],y7P::qd,[yq,y0,y0b,y2,ye],y9::y2t::q1A,[yq,y9,yk,y2,ye],y9::yY::qo,yf::y2a::qo,y9::y0::y34::qu,[yq,yb,y9,y0,ye],[y9,y0,y0y,y1,ye],[yr,y0,y2a,y1,ye],[y0,y2,y1,y1Q,ye],y4V::q0t,[y9,y0,y35,y1,ye],[y2t,y0,y2,y1,y1W],[y2t,y1v,y0,y2,y4],[y0,y2,y2O,y1,ye],[y2b,y0,y2,y34,y4],y3L::q0t,[y0z,y1v,y0,y2,ye],[y1K,y0z,y1v,y2,ye],[y1K,y2t,y1v,y2,y4],[y0p,y2b,y0,y2,ye],[y0p,y2b,y0,y1X,ye],[y2b,y0,y1X,y34,y4],[y0,y0x,y1,ye],y24::qo]
def s30_x_4:=t16 s30_d_4
def s30_d_5_0:=[yF::q0f,yq::yF::qi,y2I::q2,yS::q0t,yY::y8::qa,y8::yf::qo,y4T::q0f,y0R::y8::y0::qX,yq::y8::q0t,y3H::q2,y0::y0y::q0A,[yr,y0,ya,y1,ye],y0::y2::yV::qX,yq::q1x,y1Y::y2::ya::qX,y0::y2::y4U::qX,[yq,y0,y2,ya,y1,ye],y0::y2::y1e::q1,y0r::q0G,q1z,y12::q0G,y12::q0t,yl::y9::qX,yq::yl::q0G,yq::yl::q0t,q0H,y0::y0b::qh,yq::y0::y0b::q0y,q2k,y9::yk::qh,yq::y9::yk::q0y,y9::yY::qa,y9::yf::qo,q0N,yb::y9::y0::qX,[yq,yb,y9,y0,y3,y4],y9::y0::y0y::q1,[yr,y9,y0,y1,ye],y0::y2a::qh,y9::y1Y::qh,y0R::y9::y0::qX,[y9,y0,y2,yc,y1,ye],yq::y9::q0t,q1W,y4V::q2,y9::y0::y35::q1,q0O,y0z::q0t,y7Q::q2,[yk,y0,y2,y1,y1W,ye],y2t::qd,[yq,yk,y0,y2,ye],q1E,[y0,y2,y0F,y1,ye],yY::q0S,yY::yf::q0t,yY::q0f,yY::q0t,y1K::yf::qo,[yf,y0,y1X,y1,ye],[y0R,yf,y0,y1,ye],y2U::q0t,yN::qz,y0p::q0t]
def s30_d_5_1:=[y0::y2::y34::qu,[yq,yb,y0,y2,ye],yO::q0f,[yO,y0,y2,y4,ye],[y0,y2,y4W,y1,ye],y3L::q2,y26::q0t,y0::y0y::y2::y4X::qu,yr::y0::y0y::qo,y0::y0y::qh,y0::y0y::qo,yr::y1Y::qo,yr::y1K::qo,[yr,y0,y1X,y1,ye],y1Y::y2::y7R::qX,y7S::y1Y::qh,[y1v,y0,y2,y4,ye],[y1K,y1v,y2,y4,ye],[y2b,y0,y2,y4,ye],[y2b,y0,y1X,y4,ye],y0R::y0::y7T::qX,y0R::y3Q::y0::qX,y0Q::q0t,[y0,y2,y1,yZ,ye],[y0,y2,y35,y1,ye],y0::y0x::q1,y24::qa]
def s30_d_5:=(s30_d_5_0++s30_d_5_1)
def s30_x_5:=t16 s30_d_5
def s30_d_6_0:=[yF::q2,yS::q2,y8::yk::qa,y8::q0B,y8::q0f,yq::q1k,yb::qs,yr::qs,q12,y0::y2::ya::qX,yq::qj,y0r::q2,y12::q2,yl::q0G,yl::q0f,yq::yl::q2,q1i,y9::yk::qa,y9::q0B,yb::q1B,yr::q1B,y9::q0f,y9::qN,yq::q26,yk::qR,qR,yk::qJ,y0z::q2,y0H::q2,yk::q0e,yk::q0f,yq::yk::qi,ym::q0f,q0P,yf::q0S,yY::yf::q2,yY::q2,yf::q0f,yf::q0t,y0::y2::y3::y7U::qu,y2U::q2,y0::yT::qh,yb::yN::q2,yN::q2,yb::qz,y0p::q2,q0b,yb::q0f,yq::yb::qi,yO::q2,yO::qi,y0::yu::qh,y7V::qa,[y0,y2,y1,y1W,ye],y0::y2::y3::y4W::qu,y0::y2::y3::y7W::qu,y26::q2,yr::y0::y2::y4X::qu,yr::q2n,q2n,yr::q0f,yr::q0t,y1Y::q0f,y1Y::qh]
def s30_d_6_1:=[y1K::q0f,y1K::qh,y0::y1X::qh,y0::y1X::qX,y0R::q0f,y0R::y0::qX,y0::y2::yc::qX,[y0,y2,yc,y1,ye],yq::q0t,y0Q::q2,q0Q,q0R,y0::y2::y35::q1]
def s30_d_6:=(s30_d_6_0++s30_d_6_1)
def s30_x_6:=t16 s30_d_6
def s30_d_7:=[q1k,qj,yl::q2,q26,q1H,ym::q2,yf::q2,q22,q1c,yb::q2,q1d,q0e,y7X::q2,yr::q2,q0f,qN,yq::q2]
def s30_x_7:=t16 s30_d_7
def s30_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 9:=by
  have z:∀ s∈s30_Z,SP true s30_R s30_T s:=zS 1 s30_B s12_B s12_L (zS 1 s30_B s16_B s16_L (zS 0 s30_B s0_B s0_L (zS 2 s30_B s2_B s2_L (zS 0 s30_B s13_B s13_L (zS 12 s30_B s1_B s1_L (zS 16 s30_B s1_B s1_L (zS 0 s30_B s7_B s7_L (zE 0 4 s30_B s21_B s21_L (zS 8 s30_B s4_B s4_L (zE 2 4 s30_B s13_B s13_L (zE 2 3 s30_B s18_B s18_L (zE 1 2 s30_B s28_B s28_L (zN)))))))))))))
  have tp:TP true s30_R s30_T s30_t:=mTP2 z
  have c:=mDC2 s30_B tp 79 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s30_PM s30_QM s30_C16 s30_K16
  have l1:=lSF2 s30_d_1 0 [] (dH s30_P 0 0 []) c (LN0 true s30_T 0)
  have n1:1=s30_d_1.length:=rfl
  have l2:=lSF2 s30_d_2 1 s30_x_1 (dH s30_P 1 2 [182]) c l1 n1
  have n2:1=s30_d_2.length:=rfl
  have l3:=lSF2 s30_d_3 1 s30_x_2 (dH s30_P 2 3 [1206]) c l2 n2
  have n3:3=s30_d_3.length:=rfl
  have l4:=lSF2 s30_d_4 3 s30_x_3 (dH s30_P 62 83 [0x4141b6b6010b6041b9402beb910040022b94120e0b941004977b174b3b3b0790d9d92d9d90dada2dada]) c l3 n3
  have n4:41=s30_d_4.length:=rfl
  have l5_0:=lSF2 s30_d_5_0 41 s30_x_4 (dH s30_P 427 63 [0x3b61b61b91e10b906110112be1031e2c701e00be08121214c701322c8307b60c8bb1101e00130bb041101d1103bf4bf003011d121423c92bf7c90a001100f37,0xf370e1d2ca0a0e0d214f4c0b70e01010ca0cb1e1b70112110110b71101e1cc0bc44100bc0e1bc4037dbc04c0002dc0ba40ba22d3121e0c11101b72d344121220,0xc22bd10bd00c30101b7110c3041e0d401010ccc11214d413001001322f0d0020dd3f4dc47c0bcbabd41f0ddd0c40e0200b10b1020b1b12b1b1400b3de0055cd,0xf1e09400dc70e0de0e050f4e0df0e020e150ba05e0ce1e22311f381101212ce214b10710e022004b1bed300b1b122b1e1131e2011b1b1441b1e031e0b1b14411,0xb11e12b1b12e111272b12b1e01e10b00b011011220e020b00b00e0b0b02b0b0]) c l4 n4
  have l5_1:=lSF2 s30_d_5_1 41 s30_x_4 (dH s30_P 279 12 [0x2c22f4f5227225d5f1f2942e052b802b8002e252bd5e02070b80b81e101e120900b3b32022b3b322b3e1cf01013110cf01e201011f39b00710e0bbc300b0b022,0xb0b022b0e10e0b30b00b00011b0b01131b0b0f50b01e201b0e01131b0b06911b01e12b0b00033001017f0edf5cd1e151e1544171e25f00df5f011e054471f0,0xfb85d51e151e159971d6b85f101e151e1599212233220e02f020e07070707e202f0302b3e0200b32b32b3e022c400b0b022b02b02b0092f3af3ad90f020e1f3b,0xf3bda0f030e1]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:91=s30_d_5.length:=by decide +kernel
  have l6_0:=lSF2 s30_d_6_0 91 s30_x_5 (dH s30_P 1776 83 [0x44042214774110330a6001166b66f04b90440420140750049070be110e11160c700f510e050e08070e020e11100f04f520e330e02030e220e2c811f530bb001,0xe271b61103110c7171d11e10110bb1101e1bf0c9061d231105b90c9022002e0522110062e17f05f542e10e4230e0ca1402320020f550b700a80404e012102247,0x74e0033088cb8f05cc1e5bc1e121e00b712cb17110b511231db1712c04421344dc2cc5c00e0240750049110e42baf20f560e4240750049070d3110e02c1f570c,0x2001a641040ba101a0c1101a4e26464640464646bd4600f58c301e1010110c2110310101e2bd1101e120d4060110e0c3d40404e012214f0d7576494403301166,0xdd6d0c48f0500770202bade84422ad00088cd8d0ce820033220202c12e0d544a20082cf22f04620ba20f0e611002277d0a2266f006d0f010600c10e2f0f14203,0x30e0a0060d6001e271dd1133110b5171f101e1bdcd112cf11f0211f001e00d61f03f06f114e0f3c403002410f214f064f3d344f59f0715c43f3ec3cef01f1100,0x1f22f3f0080202025404200a200427482140220f05f3f2e10e0f220f40089080e2de0700580e31201407500490f3e0e02f23f5ab10d70e244012014075004940,0x700880e020020f1ef1e0e1f5b0f5c332020f2408f12001201e000d70e030e073005f410cd17010e05f120550050f085508df0840df4405e00e020e5ce50f0800,0x1e401133110b517151e271151e15e0440202023404200a2004274f422720214f382f1322001201039070f251102031001b10b5017f25f4300f26044012214774,0x4730c8d50022b1f27f28f43b10e11201070f27110380210e031031210320b1300303312f130c210d7b10f26f288e01bb1e0cf01010b5101f1412121f29212f,0x15b1e10404e01210470540903300440e4440120140750049070c511001e1b00f160e0c51e551e121133110f161715171e25e066402f2af442620010250044704,0x14060e220e0a00f04f440e12f402f2a2e069262e2f0e2e07562e1044002407500490c50e1c5f5db00f090e44040012102040750049107009900f1ff1f0e1f5e0,0x110221120f092e0302273225f452f002f5f5512172252e052f175526b8291012b815e02002e102202f0152f1722044012214994110730a6010112129e1f2b90,0xb8b80011012219e10b8b8011a116010101011212121009f2c9901e501e27511f2bf2c10b213b2101e02030941414e28484342421412121321234343433432233,0x21e1f121b313b53b512313e01b31312122b231321233f2d223b3e23321290404121022474733b33f2d3b32203103304041212114725429233221102202200102,0x30044704070f46140e020e0a00f390f180e011002039070f191100321010b00b2017f19f4700f1a0404caf0f001221477400173022b0f2ef2ff47b00e0110020,0x70f2e110360e010103120310320b030030c2110f182330f09b00f1af2f6e011b711d601010f30101f3112121f32212b2b0e1001201070500b50e091e00bc0f02,0x70500b50e03017013f1b303303030f600f6107050b500303f1b3577503e00f303377330573307e13e0]) c l5 n5
  have l6_1:=lSF2 s30_d_6_1 91 s30_x_5 (dH s30_P 511 3 [0x1e575115f621133110b5101e1517113f141133113f1b1171e035335441e27515f6313313f143f1b3171513313f3113713e057337e037753e01e731e275115f64,0x1133110b21217151133113f3217113f1c5335991e151713f29133133171317515f6513313f323f1c3357337e037759e001102e072520b22e091e0bf22f0323e0,0x5272e132e0b213f1c21723232f662f6727252b222323f1c357752f153e023377332573327e13e001010e231210022032030e03f6870330303303020f060d700f,0x480070505705502f4920f0952725527253e05f6957737373e2b533f4a3e25397733c9c0d4f115f08775533773357575f17337733737e0300102f6a0016470404,0x3040e0f4b00f4bf6b70f480e22f6c40428f3320e1f33f6d4247b32f49223221220210e322003039005370e0705002f0704042232c52e04274c52101220b02f4,2594]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:77=s30_d_6.length:=by decide +kernel
  have l7:=lSF2 s30_d_7 77 s30_x_6 (dH s30_P 1266 57 [0x16a166196616691665166b61603130b9186161601010be101a0c7101a1616161616106e106c86600f04bb018618464664e1848424841a842141a212d11a212bf,0x494848498c94885482c6432348484848d24822f05ca2166188091a05190b71a051a0cb13031a1618186cc0101010101011212121212106f206f340f34bc6f340,0xf20db0468166494646494665466c04663436c61646186cc4e18dc48488ba4848461416616d316616c1464646c2466bdd0c3d005506d4f0d0b7a6095dd5f1d05,0x8f0a9b28e00c403030de0be808dc0808e0505880e185a8a5ab40cda085f0a85f0a05ce8f0a005b4b4d50488461a48164948484988f0a4883438c61a41484e188,0x48e05848448141a1a1a1a484848cf488b45b45033062f0e0cb2609d8f005f0b053d89b20c4f23505f01f0f0880c7208ba0380330808083030832a2a2a202203f,0x233d803d8d6f103d80d803301414e20404083034348343141a1a13101643431a43434334304943494303300f0243430503316181a1611a1166161a1a1a1a1166,0x1966166966b41663136f031616e0516e01616e4f066e0b45b452b7a828f11f3c255295f3d5f1d256f359b26e02f0723232f2262d126d36a56b4a5a2af6e26262,0x66256652e165b465f3525d76f35225b4b4f24216181a1611a116010101010101133196e0f0b16969b216e05b416e0f12f4106b219212912122631306969603f0,0x8960033062263e1cdaf33a23323c63c62323383f423232626226323232b23e223e0f1333233923293323323f252323352331318131a136192313291325132f26,0x2331e13131a1a12131121212121323263e223e1223320cb08080f2723309b2f285f0b053b29b20f07c5505f14f2906602bf06c10a030a0a0e133262362620623,0x2633c53b203b2f15f163b20b20330c8d2bcc2ce55cfd6f1033b5b5f2af0933f45f17f0655d7f083f133f15f16f2bf2c33f2df46f18f1933f1a553353f21f2102,0xbd05030c4080f2e08050b40e13252062f2f260f07b425202200955f30f1d39f36b20535b435f36035f18f193f36053e0055353e0053e083e0c63e0f313e0639,0x3e2933b43e0bbcadbc33e1b4d555b4b43e5b45b45b4f243e9f1a3e653]) c l6 n6
  have n7:17=s30_d_7.length:=rfl
  have l8:=lSF2 s30_d_8 17 s30_x_7 (dH s30_P 42 92 [0xb6b9bec7b2f0cf0cb2c8b4b4bbd1bfc6c6b2f0cf0cb2c9b4b4d2cab7cbccb2b4b2f1db2f0cbcb2f0bf0bdbb4c0b4]) c l7 n7
  exact lSr2 s30_B l8

def s31_T:=0x9bbbfff09bbbfff0
def s31_R:=[0,1,2,3,4]
def s31_E:=[(0,18,19),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:=[(4278190080,4,[2,1,0],true),(5570645,3,[2,4,1],false),(13369548,3,[0,2,4],false),(572662306,5,[2,3,4],false),(202116108,3,[0,3,4],false),(4042260480,4,[3,1,0],true),(84215045,3,[3,4,1],false),(4027576335,7,[0,1,2,4],false),(4026593280,4,[4,0,1],true),(4042264335,7,[0,1,3,2],false),(4278190335,7,[0,1,2,3],false),(2779096485,7,[0,1,3,4],false),(2857740885,7,[0,1,2,4],false)]
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(2,2,0)]),(0,[(1,1,0)]),(0,[(0,2,0)]),(1,[]),(2,[]),(3,[(3,0,1),(3,3,2)]),(3,[(3,0,2),(3,3,1)]),(3,[(3,0,2)]),(4,[]),(5,[]),(3,[(3,1,0),(3,3,2)]),(5,[(0,2,0)]),(3,[(3,1,2),(3,3,0)]),(6,[]),(3,[]),(3,[(3,2,0)]),(3,[(3,2,0),(3,3,1)]),(3,[(3,2,1)]),(3,[(3,2,1),(3,3,0)]),(5,[(3,1,0)]),(0,[(3,1,0)]),(3,[(0,0,1)]),(7,[(0,0,2)]),(3,[(3,0,1)]),(8,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[(3,1,0)]),(3,[(3,1,2)]),(3,[(1,1,2)]),(3,[(0,2,0)]),(3,[(0,2,1)]),(8,[(0,1,0)]),(7,[(3,1,2)]),(8,[(3,2,0)]),(9,[(0,0,3)]),(10,[(0,0,3)]),(11,[]),(9,[(3,1,3)]),(12,[]),(10,[(3,1,3)]),(7,[]),(9,[]),(10,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,24,25,27,28,31],[0,1,2,3,18,22,26,29,30])
def s31_PM:=[16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,268435456,2147483648]
def s31_QM:=[1,2,4,8,262144,4194304,67108864,536870912,1073741824]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
def s31_P:=[[0,4,5,10,8,9,15,3,6,14,25,22,20,27,30,12],[21,26,7,50,29,60,45,47,51,55,56,13,52,53,1,2],[46,48,49,17,19,54,23,61,31,32,34,74,79,38,11,16],[18,24,28,57,58,59,62,64,81,83,90,40,42,63,69,70],[71,72,73,75,76,77,80,86,87,88,108,65,66,67,68,78],[82,84,85,89,91,92,93,94,95,96,97,107,43,44,33,35],[36,37,39,41,98,99,100,101,102,103,104,105,106,109,110,111],[112,113]]
def s31_d_4:=[[y16,yf,y2,y3,y3S],[yr,y16,y0,y3,y3S],yr::y16::y3T::q1V,[y0H,yf,y2,y3U,y1],[yr,y0H,y0,y3U,y1],[yr,y0H,y3V,y0,y1],[yf,y2,y1g,y3,y3W],[y3X,yf,y2,y1g,y3],[yf,y2,y0s,y3Y,y1],[y3Z,yf,y2,y0s,y1],[yr,y0,y1g,y3,y3W],[yr,y0,y0s,y3Y,y1]]
def s31_x_4:=t16 s31_d_4
def s31_d_5:=[y7Y::q2,y7Z::q2,[y16,y0,y2,y3,y3S,y4],y16::y3T::qi,y3T::qi,y16::yf::ql,yr::y16::qy,y0::y80::qa,y0H::y0::y2::y3U::qu,y0H::y3V::qd,y3V::qd,y0H::yf::ql,yr::y0H::qy,y0::y4Y::q0y,y4Z::qd,y12::yr::yf::q1,yr::y26::yf::q1,yr::yf::y0F::q1,yf::y2::y81::q1,yf::y2::y82::q1,yf::y4Y::q0y,yf::y2::y32::q1,yf::y2::y4P::q1,y4Z::yf::q1A,yf::y2::y1g::q9,yf::y2::y0s::q9,yr::yf::y83::q1,y0::y2::y84::q1,y85::q2,yr::y0::y1g::q9,[y0,y2,y1g,y3,y3W,y4],[y3X,y0,y2,y1g,y3,y4],y3X::qi,y86::q2,yr::y0::y0s::q9,y0::y2::y0s::y3Y::qu,y3Z::y0::y2::y0s::qu,y3Z::qd,y50::qi,y51::qd,yr::y87::q8,y88::yr::q8,[yr,y50,y0,y3,y4],yr::y89::q8,y8a::yr::q8,y51::yr::y0::qu,y0R::y3Q::q8,y29::y4Q::q8]
def s31_x_5:=t16 s31_d_5
def s31_d_6_0:=[y1U::q2,y0C::q2,y1h::q2,y16::yp::q2,y16::q2,yp::q0B,yr::yp::q8,yp::q1e,yp::q0f,y0i::q2,y0z::q2,y0H::q1H,y0H::q2,yk::q0B,yr::yk::q8,yk::q0p,yk::q05,y15::q2,yY::q2,yr::yf::q8,yf::y2::y0F::q1,y12::q0B,y1h::q0B,y15::q0B,y0z::q0B,yY::q0B,yD::q0B,yb::q0B,yf::yu::q1,yr::q0B,yr::yf::q1,yf::y2::yC::q1,q0B,y0::y8b::q1,yr::y0J::q1,y0J::y2::yC::q1,y28::q2,y0::y2::y1d::q1,y52::q2,yD::y0::y2::y1g::q1,y0::y2::y1g::q1,yD::yr::q8,yD::q1e,yD::q0f,y0::yW::qa,y0p::q2,yb::q0b,q0b,yb::yr::q8,yb::q0p,yb::q05,yr::q8,y0::yu::yC::q1,y8c::qa,y0::y53::qa,q2n,y12::yr::q8,yr::y26::q8,y52::yr::q8,yr::y0::y53::q1,y0p::yr::q8,yr::y0::y0y::q1,yr::y0::yC::q1,y0::y2::y8d::q1]
def s31_d_6_1:=[y1T::q2,y0R::q2,y0R::q8,y29::q2,y29::q8]
def s31_d_6:=(s31_d_6_0++s31_d_6_1)
def s31_x_6:=t16 s31_d_6
def s31_d_7:=[yp::q2,q1H,yf::q2,q0B,y4S::q2,y0J::qa,qT,yD::q2,q0I,yb::q2,q0L,q0e,yr::q2,yr::q8,q00,q0z,q13,q2a,qN,q0J]
def s31_x_7:=t16 s31_d_7
def s31_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 9:=by
  have z:∀ s∈s31_Z,SP true s31_R s31_T s:=zS 24 s31_B s1_B s1_L (zS 0 s31_B s0_B s0_L (zS 2 s31_B s2_B s2_L (zS 1 s31_B s22_B s22_L (zS 2 s31_B s2_B s2_L (zS 20 s31_B s1_B s1_L (zS 0 s31_B s0_B s0_L (zE 2 3 s31_B s13_B s13_L (zS 12 s31_B s3_B s3_L (zE 2 4 s31_B s13_B s13_L (zE 3 4 s31_B s13_B s13_L (zE 0 2 s31_B s23_B s23_L (zE 0 3 s31_B s23_B s23_L (zN)))))))))))))
  have tp:TP true s31_R s31_T s31_t:=mTP2 z
  have c:=mDC2 s31_B tp 45 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s31_PM s31_QM s31_C16 s31_K16
  have l4:=lSF2 s31_d_4 0 [] (dH s31_P 4 6 [798916]) c (LN0 true s31_T 3)
  have n4:12=s31_d_4.length:=rfl
  have l5:=lSF2 s31_d_5 12 s31_x_4 (dH s31_P 256 96 [0x71127088071bbc50b77b71bc1e221b7b72770074bb1e0774845e03474c5bc4577d30d3c37b4c6c7c377c09b87575e07e300c690101012e10200c7b8020e0212,0x1b4b42127e14606061d431c81b4e00d501c917e0944839433434bdc1391e1010e1c2ca010164e010251b1088002234be2e0bd0beb510c1b72b1b71e4b7b72b1b,0x10d3d30e02bf50202c2c4bf5b1c4cac05b1c05e2c09c0c05b1b11e0c8c821e0c9c9223d4c822c8b1b100d5c922c9b5b5]) c l4 n4
  have n5:48=s31_d_5.length:=rfl
  have l6_0:=lSF2 s31_d_6_0 48 s31_x_5 (dH s31_P 1635 88 [0x1e0212151e000bb121b0b0257cb7177b411001121217001441e000c5121e0d621d621757e01a1e021815100114155113357e101474a131e05531040018228870,0x4e01bc0e0c61c7114e0313b814e13bd7757571e10e01e0614141001e00013b814131e04337e12525e24453442002550e053bd4554337e11c32117cb7717e01b,0x617717e017e53c3b2b27e147b2b27e18747e5088082281e0500514500c155119d722d7515515ab4b400121213151010120e410e2a9010101210e482285c23e0c,0xa5be0e1b90410b9b90010bf0e120d80b490e91614131910e210bf140e0110e11002e30220e0232520e320d80e020e020e15515cb1590e09b6110800220010e4b,0x3b3b4b400b90b3b30e18040e2b40e058850082281e050e051d9800455151533553511530e412121133115da10e21210e310010e02624ba66cc40e053350e1403,0xe10e44061414e21199116db9339100160041e06131910011441e046146ba1e0f021413100113b81cd131e03e07e1334dc941e090e091f1040039d41313933933,0x1133001f111413191010bf1ce0e0110e110e11f12141133119f1310e21d510e010010010e0199133441001330e093f0399394e0343e19331e100131910e310f0,0x411011010e310046643e10e2404334360e26060e730e31641003e10e1406dbba6403e10e14060e0baf05663e10e2603e10e260ea1e301101f23410e110e610e1,0x161413130e24043430ef40121414140e752520ef4046643e10e2404334360e26060e730e38b08b03b00b0108b08b00e130e630e11e22151e000f061e0b0b0251,0xcf11b55b11e7d6020121d6211001441e000f071151b5b51a18212e0510012429332532e0353022942234a2544181843f03440402023344223d083004e01f080e,0xf091f0a223b553532e10e02e0426242002e00023d042252e04332235112c421cf2123232b629332e1322523e0b2b23c4b5b53343b2b23e3834833b555181859,0x119d780081e0500514500f1422d7515515ab1b11e10015151010110e410e1101002a5011b9b9181810f040ea20d15f0b3e0dd5f150e1b904100b150e92426252,0x520e220d1420e0220e1200590015cf1550e05b611002280e010e2b3b300b1b100b90b3b30e38040e0b100242625250e24054340ef40b08b08008b08b03b00b02,0xe030e630e1121413150e742420ef4018185953e0850e05822150e051de800425523522531e40e71133115f1610e510010e02e06252520022442462e04ba6442,0x424e0225335200240065522cc62e042f1725200223d0cd2252e03e02235d45e025255354f0c453e02e050e052f0d4003225300242f0e25252020d1ce20e0220e,0x1200d520020e02024f18220e02233225df20e220e02e3022024f2420e120e620e11e10012210e11010e210e1]) c l5 n5
  have l6_1:=lSF2 s31_d_6_1 48 s31_x_5 (dH s31_P 100 125 [0x18210025180e52b600250e118210025280e5b222b20052520e52b22f1925250e753350ef4018210025250e5b322b30052520e52b32f1a25250e753350ef40]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:69=s31_d_6.length:=by decide +kernel
  have l7:=lSF2 s31_d_7 69 s31_x_6 (dH s31_P 1112 26 [0x1331456164e21bb10101c51bc3010c6c716414644313441e2b841464545154146545bd13c15cb153c25f253131a0e0142616241bb93139ca1441be0e1bfd8162,0x1461414040e0141d900464242100146002da10ba01cb900a00cc0f260e1146616441bc33139db1be0e11f024e0164616461b84313461d90e116040e044664349,0x100146006dc100130030e16f10f116f1233f13f0300f046e133f05600f066f0700d0f08f0900330030e36f0a0e16f140e1460e030e030e8141414140e6404343,0xef404e23646640606e1f0a4346400646006d1f0b00330030e142245434363d224234436246233434344344232632e14324234e02335a25335332a202023e020,0x30232323264424962334e02dd20202f152de3020f16f17426246543424929f05434644234432e146242f0c23f0d5cf253f0e5f273232a422454640e260f000e2,0x4060e34242040e360e9a0a0e230ef30161414160e01dd53135f181441df0e1f19f1a126146141410011f0600464242140e04046002f1b10f1c01cf500a00f1d0,0xf2804e1643460046f07004643646640606e1f1ef1f00330030e1422454340e860f290e240642420e240e360f1e0e630e230ec264424660e02de53235f2a2df0e,0x12f2b4e16262646543420026d000464623432f0c260e12f1b44660e040200250030e1f2c66f2df2e33f2ff3000f316e0bd336da006dcf08006d1f2000330030e,0x1121b01bb141a14131510011f0900b0f0b142a241dd52521001b0f1f002f200e01331f0f0e1aa030f01001350e13003030b6e13c13e10ba0e2d20e240e33e2f0,0xd0e2f1c040e2f320e430f010e230ef60955cd5bc3433545335900cd3300335453545de5e1cd0053300530e05f0f0e13e250e13030e0330e1b2e13c23e10e8d20,0xd20e24063e2f0e0e84060e2f330f340e430e330ed121ce131ce0be0e240e7ce232040e2df0e8f0f0e230e230eeb3e13e10cc0e8f000f000e24063e10e2f1d0e4,0x4060e2f350f36030e630e230ea]) c l6 n6
  have n7:20=s31_d_7.length:=rfl
  have l8:=lSF2 s31_d_8 20 s31_x_7 (dH s31_P 42 79 [0x6e1bb6d26c56f006bcc66c76b86bd6c16c26ca6bebf6d8d9dabaf01f01ccdbf21f21f02dcf22f22]) c l7 n7
  exact lSr2 s31_B l8

def s32_T:=0x9bb8bbb89bb8bbb8
def s32_R:=[0,1,2,3,4]
def s32_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:=[(4294901760,7,[0,1,2,3],false)]
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,19,20,21,23,24,25,27,28,31],[0,1,2,6,10,14,16,17,18,22,26,29,30])
def s32_PM:=[8,16,32,128,256,512,2048,4096,8192,32768,524288,1048576,2097152,8388608,16777216,33554432,134217728,268435456,2147483648]
def s32_QM:=[1,2,4,64,1024,16384,65536,131072,262144,4194304,67108864,536870912,1073741824]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
def s32_P:=[[0]]
def s32_d_7:=[q2]
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 8:=by
  have z:∀ s∈s32_Z,SP true s32_R s32_T s:=zS 16 s32_B s28_B s28_L (zN)
  have tp:TP true s32_R s32_T s32_t:=mTP2 z
  have c:=mDC2 s32_B tp 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s32_PM s32_QM s32_C16 s32_K16
  have l7:=lSF2 s32_d_7 0 [] (dH s32_P 2 5 [61218]) c (LN0 true s32_T 6)
  exact lSr2 s32_B l7

def s33_T:=0x3ee03ee03ee03ee
def s33_R:=[0,1,2,3]
def s33_E:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:=[(3855,4,[0,1,3],false)]
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
def s33_PM:=[2,4,8,32,64,128,256,512]
def s33_QM:=[1,16,1024,2048,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
def s33_P:=[[0]]
def s33_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 5:=by
  have z:∀ s∈s33_Z,SP true s33_R s33_T s:=zS 0 s33_B s16_B s16_L (zN)
  have tp:TP true s33_R s33_T s33_t:=mTP2 z
  have c:=mDC2 s33_B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s33_PM s33_QM s33_C16 s33_K16
  have l4:=lSF2 s33_d_4 0 [] (dH s33_P 2 3 [229]) c (LN0 true s33_T 3)
  exact lSr2 s33_B l4

def s34_T:=0xaaaffcfcaaaffcfc
def s34_R:=[0,1,2,3,4]
def s34_E:=[(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:=[(1431655765,5,[1,2,3,4],false)]
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,8,9,20,22,24,26,28,30])
def s34_PM:=[4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s34_QM:=[1,2,256,512,1048576,4194304,16777216,67108864,268435456,1073741824]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
def s34_P:=[[0]]
def s34_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 6:=by
  have z:∀ s∈s34_Z,SP true s34_R s34_T s:=zS 0 s34_B s33_B s33_L (zN)
  have tp:TP true s34_R s34_T s34_t:=mTP2 z
  have c:=mDC2 s34_B tp 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s34_PM s34_QM s34_C16 s34_K16
  have l5:=lSF2 s34_d_5 0 [] (dH s34_P 2 3 [233]) c (LN0 true s34_T 4)
  exact lSr2 s34_B l5

def s35_T:=0x9bba9bba9bba9bba
def s35_R:=[0,1,2,3]
def s35_E:=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:=[(61680,4,[3,1,0],true),(42405,4,[0,1,3],false),(13107,5,[0,2,3],false),(65280,4,[2,1,0],true),(43605,4,[0,1,2],false)]
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,2,0),(1,3,1)]),(0,[(0,2,0)]),(1,[]),(2,[(3,0,1),(3,3,2)]),(3,[]),(2,[(3,0,2),(3,3,1)]),(0,[(2,2,0)]),(2,[(0,0,1)]),(0,[]),(3,[(0,2,0)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[1,3,4,5,7,8,9,11,12,15],[0,2,6,10,13,14])
def s35_PM:=[2,8,16,32,128,256,512,2048,4096,32768]
def s35_QM:=[1,4,64,1024,8192,16384]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
def s35_P:=[[4,1,2,3,7,8,15,12,16,11,5,10,13,14,20,17],[18,19,24,0,6,9,21,22,23,25,26]]
def s35_d_3:=[y0::y4F::q9]
def s35_x_3:=t16 s35_d_3
def s35_d_4:=[y1U::q3,y0C::q3,y0::y2k::ql,y0::y2k::q0u,[yx,y0,y2,yC,y1],y0i::q3,y0O::q3,y0O::qr,ym::q0C,[y0,y2,y3,y27,y1],y0B::q3]
def s35_x_4:=t16 s35_d_4
def s35_d_5:=[yp::q3,yx::q3,q24,ym::q3,qI]
def s35_x_5:=t16 s35_d_5
def s35_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 7:=by
  have z:∀ s∈s35_Z,SP true s35_R s35_T s:=zS 4 s35_B s1_B s1_L (zE 0 2 s35_B s8_B s8_L (zS 0 s35_B s22_B s22_L (zS 8 s35_B s1_B s1_L (zE 0 3 s35_B s8_B s8_L (zN)))))
  have tp:TP true s35_R s35_T s35_t:=mTP2 z
  have c:=mDC2 s35_B tp 16 63 10 6 64 0x41041041041041 0xfffffffffffffff s35_PM s35_QM s35_C16 s35_K16
  have l3:=lSF2 s35_d_3 0 [] (dH s35_P 1 2 [184]) c (LN0 true s35_T 2)
  have n3:1=s35_d_3.length:=rfl
  have l4:=lSF2 s35_d_4 1 s35_x_3 (dH s35_P 18 20 [0x123313001ae1118301b9]) c l3 n3
  have n4:11=s35_d_4.length:=rfl
  have l5:=lSF2 s35_d_5 11 s35_x_4 (dH s35_P 113 14 [0x11344322800b451124e15ba112b02324220022b5b621215b0e0b35003993811bb70e17990911003b173271517bcbd7070e0b1b10b1b708bebf25b30b73b23b25,0xb20b2001e00e01]) c l4 n4
  have n5:5=s35_d_5.length:=rfl
  have l6:=lSF2 s35_d_6 5 s35_x_5 (dH s35_P 28 32 [0x4664855b4b500b6456466406066b3005]) c l5 n5
  exact lSr2 s35_B l6

def s36_T:=0x9bbafffa9bbafffa
def s36_R:=[0,1,2,3,4]
def s36_E:=[(0,0,1),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:=[(858980352,5,[0,2,3],false),(4294901760,7,[0,1,2,3],false)]
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,23,24,25,27,28,31],[0,2,16,18,22,26,29,30])
def s36_PM:=[2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,268435456,2147483648]
def s36_QM:=[1,4,65536,262144,4194304,67108864,536870912,1073741824]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
def s36_P:=[[0,1]]
def s36_d_7:=[q2]
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 8:=by
  have z:∀ s∈s36_Z,SP true s36_R s36_T s:=zS 16 s36_B s22_B s22_L (zS 16 s36_B s35_B s35_L (zN))
  have tp:TP true s36_R s36_T s36_t:=mTP2 z
  have c:=mDC2 s36_B tp 2 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s36_PM s36_QM s36_C16 s36_K16
  have l7:=lSF2 s36_d_7 0 [] (dH s36_P 10 17 [0xe11e50ef001e10e5]) c (LN0 true s36_T 6)
  exact lSr2 s36_B l7

def r_T:=0xccc8ccfa7f7afffa
def r_R:=[0,1,2,3,4,5]
def r_E:=[(0,0,1),(1,21,23),(2,0,4),(3,0,8),(4,7,23),(5,8,40)]
set_option maxHeartbeats 0 in
theorem r_B:bOK r_T r_R r_E=true:=by decide +kernel
def r_Z:=[(3311419785987,3,[0,3,5],false),(0xa5a5a5a5a5a5a5a5,9,[1,5,3,0,4],false),(3435921408,4,[3,0,2],false),(0xf0f00000000,3,[1,0,3],false),(93823560581120,3,[1,2,3],false),(0xa0a0a0a0a0a0a0a0,6,[4,3,5,1],true),(0xaa55aa55aa55aa55,9,[1,5,2,0,4],false),(13369548,4,[0,2,4],false),(0x9999999999999999,9,[0,5,3,2,4],false),(0xff000000ff0000,7,[1,5,0,2],false),(0xcccc3333cccc3333,9,[1,5,0,2,3],false),(0xa000a000a000a000,4,[4,5,1],true),(18764712120593,3,[2,3,5],false),(0xc3c3c3c3c3c3c3c3,9,[1,5,3,0,4],false),(0xf0f00f0ff0f00f0f,9,[1,5,3,0,2],false),(0xf00ff00ff00ff00f,9,[1,5,0,2,4],false),(0xff0000ffff0000ff,9,[1,5,0,2,3],false),(0xaa000000aa000000,4,[2,5,1],true),(0xf0000000f00000,4,[0,5,1],true),(16711680,4,[0,2,1],false),(0xaaaa5555aaaa5555,9,[1,5,3,2,0],false),(0xff00ff0000ff00ff,8,[1,3,0,2,4],false),(0xaaaaaaaa55555555,6,[1,2,3,4,0],false),(0xa000a000a000a0,4,[4,1,5],true),(0xf0f0f0f00f0f0f0f,6,[1,0,3,4,2],false),(0xcc33cc33cc33cc33,8,[1,5,0,2,4],false)]
def r_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,3,0),(2,5,1),(3,0,1),(1,6,7)]),(2,[(1,1,0)]),(1,[(0,3,0),(2,5,1),(3,0,1),(2,3,2)]),(1,[(0,3,0),(2,5,1),(3,0,1)]),(3,[]),(4,[]),(2,[(1,2,0)]),(1,[(0,3,0),(1,5,1),(0,4,6)]),(5,[(1,3,2),(0,0,4)]),(5,[(2,3,2),(3,3,2)]),(1,[(0,3,0),(3,0,1),(1,6,5)]),(5,[(3,3,2)]),(6,[(0,3,0),(1,5,1),(0,4,6)]),(2,[]),(6,[(0,3,0),(2,5,1),(3,0,1)]),(7,[]),(1,[(0,3,0),(1,5,2),(3,5,3)]),(8,[(3,0,3),(1,0,2)]),(7,[(0,2,0)]),(9,[(0,2,0),(2,4,1),(3,0,1)]),(5,[(3,3,0)]),(9,[(0,2,0),(0,4,3),(1,2,3)]),(9,[(0,2,0),(1,2,3)]),(9,[(0,2,0),(3,0,1)]),(5,[(1,3,2)]),(1,[(1,0,1),(0,3,5)]),(5,[(1,3,2),(3,1,4)]),(6,[(0,3,0),(2,5,1),(3,6,2),(3,0,1)]),(1,[(0,3,0),(2,5,1),(2,3,2)]),(10,[(0,2,0),(2,5,1),(3,0,1)]),(1,[(0,3,0),(0,0,1),(2,3,2)]),(8,[(3,0,3),(3,0,1)]),(1,[(0,3,0),(3,0,1),(2,3,2)]),(5,[(0,3,0)]),(5,[(2,3,2)]),(5,[(0,3,2)]),(5,[(3,1,2),(1,4,3)]),(5,[(0,3,2),(3,4,0)]),(1,[(0,3,4),(3,5,0),(1,6,1)]),(5,[(3,0,3),(1,4,2)]),(9,[(0,2,3),(3,4,0),(1,5,1)]),(1,[(0,3,4),(1,5,1),(0,0,6)]),(5,[(1,0,2),(0,3,4)]),(9,[(0,2,3),(1,4,1),(0,0,5)]),(1,[(0,3,4),(3,0,1),(1,6,5)]),(1,[(2,3,1),(3,5,0),(3,6,4)]),(1,[(2,3,1),(3,0,1),(1,5,6)]),(1,[(2,0,1),(3,0,1),(1,5,6)]),(9,[(1,2,3),(0,0,3)]),(5,[(2,0,2)]),(1,[(0,3,4),(2,5,1)]),(5,[(0,0,2)]),(9,[(1,2,3),(2,3,1)]),(9,[(1,2,3),(2,4,1)]),(1,[(0,0,1),(2,3,5)]),(1,[(0,0,1),(2,3,5),(2,3,2)]),(5,[(2,2,1)]),(1,[(2,3,1),(1,5,2),(3,0,1)]),(1,[(2,3,1),(3,5,2),(3,0,1)]),(1,[(0,4,1),(2,3,5)]),(9,[(1,2,3),(2,2,1)]),(1,[(2,3,1),(1,0,1),(2,3,2)]),(1,[(2,3,1),(3,0,1),(2,3,2)]),(11,[]),(12,[]),(13,[(2,3,0),(1,0,2)]),(13,[(2,3,0),(3,0,1)]),(1,[(0,0,1),(3,5,4),(2,3,2)]),(8,[(1,0,3),(2,0,1),(3,0,1)]),(13,[(1,3,0),(2,0,1),(3,0,1)]),(10,[(1,2,3),(3,0,1),(2,0,1)]),(14,[(2,0,1),(3,0,1),(1,5,6)]),(8,[(2,0,1),(3,0,1)]),(1,[(2,0,1),(3,0,1),(2,3,2)]),(6,[(2,3,1),(3,5,0),(3,6,4)]),(9,[(3,2,0),(1,4,1)]),(9,[(1,2,1),(0,0,4)]),(7,[(0,2,1)]),(9,[(2,2,1),(3,0,1)]),(13,[(1,0,2),(1,0,1),(0,4,6)]),(13,[(1,0,2),(2,0,1),(3,0,1)]),(9,[(0,0,3),(2,4,1),(3,0,1)]),(9,[(0,0,3),(3,0,1)]),(15,[(0,0,3),(2,5,1),(3,6,2),(3,0,1)]),(15,[(0,0,3),(2,5,1),(3,0,1)]),(10,[(3,0,1),(0,3,0),(2,6,1)]),(9,[(3,0,1),(2,3,1)]),(15,[(2,3,1),(3,5,0),(3,6,4)]),(9,[(2,0,3),(1,4,1)]),(9,[(1,3,1),(0,0,4)]),(5,[]),(5,[(3,3,1)]),(1,[(0,3,0),(1,5,2)]),(9,[(0,2,0),(0,4,3)]),(1,[(0,3,0),(3,5,2)]),(1,[(0,3,0),(0,5,4)]),(1,[(0,3,0),(3,5,4)]),(1,[(0,3,0),(1,5,1)]),(1,[(0,3,0),(2,5,1)]),(1,[(0,3,0),(0,0,1)]),(6,[(3,0,1)]),(1,[(0,3,0),(3,0,1)]),(8,[(3,0,3),(3,0,2)]),(9,[(0,2,0),(3,4,3)]),(6,[(0,3,0),(3,5,2),(0,0,1)]),(6,[(0,3,0),(3,5,2),(3,0,1)]),(6,[(0,3,0),(1,5,1)]),(6,[(0,3,0),(2,5,1)]),(6,[(0,3,0),(0,0,1)]),(6,[(0,3,0),(3,0,1)]),(9,[(0,2,0)]),(6,[(0,0,1),(2,3,5)]),(8,[(1,0,2),(1,0,1)]),(9,[(0,2,0),(1,4,1)]),(8,[(1,0,1),(0,4,5)]),(9,[(0,2,0),(2,4,1)]),(9,[(0,2,0),(0,0,1)]),(6,[(0,3,0),(1,5,1),(0,2,6)]),(6,[(0,3,0),(2,5,1),(3,6,2)]),(1,[(0,3,0),(2,3,2)]),(6,[(0,3,1),(3,5,2)]),(6,[(0,0,2),(3,0,1)]),(15,[(0,2,0),(3,0,1)]),(6,[(0,0,1),(3,5,4)]),(8,[(0,0,1),(3,5,4)]),(6,[(2,0,1),(3,0,1)]),(10,[(0,2,0),(3,0,1)]),(6,[(0,2,1),(2,3,5)]),(16,[(0,2,0),(0,5,4)]),(6,[(0,4,1),(2,3,5)]),(1,[(0,3,4),(3,5,0)]),(5,[(3,0,3)]),(9,[(0,2,3),(3,4,0)]),(1,[(0,3,4),(1,5,2)]),(1,[(0,3,4),(1,5,1)]),(5,[(1,0,2)]),(9,[(0,2,3),(1,4,1)]),(9,[(0,2,3),(2,4,1)]),(1,[(0,3,4),(3,0,1)]),(1,[(0,3,4),(0,4,1)]),(1,[(2,3,1),(3,5,0)]),(1,[(2,3,1),(1,5,2)]),(1,[(2,3,1),(3,5,2)]),(1,[(2,3,1),(3,5,4)]),(1,[(2,3,1),(1,0,1)]),(1,[(2,3,1),(3,0,1)]),(1,[(0,0,1),(3,5,4)]),(1,[(2,0,1),(3,0,1)]),(1,[(3,0,1),(3,5,3)]),(17,[]),(5,[(0,2,1)]),(1,[(2,3,1),(2,3,2)]),(14,[(0,0,1),(3,5,4)]),(5,[(0,2,3),(1,4,0)]),(8,[(1,0,3),(0,0,1)]),(13,[(1,3,0),(0,0,1)]),(10,[(1,2,3),(0,0,1)]),(18,[]),(1,[(0,0,1),(2,3,2)]),(8,[(1,0,3),(3,0,1)]),(13,[(1,3,0),(3,0,1)]),(10,[(1,2,3),(3,0,1)]),(1,[(1,0,1),(2,3,2)]),(8,[(1,0,3),(2,5,2)]),(13,[(1,3,0),(2,5,2)]),(10,[(1,2,3),(2,5,4)]),(14,[(2,0,1),(3,0,1)]),(1,[(2,0,1),(2,3,2)]),(1,[(3,0,1),(2,3,2)]),(14,[(0,4,1),(2,3,5)]),(14,[(2,4,1)]),(6,[(2,3,1),(3,5,0)]),(9,[(2,2,1),(3,4,0)]),(6,[(2,3,1),(1,0,1)]),(9,[(2,2,1),(1,0,1)]),(6,[(2,3,1),(3,0,1)]),(9,[(0,0,1),(2,2,4)]),(19,[]),(10,[(1,2,4),(2,5,1)]),(9,[(1,0,1),(0,2,4)]),(6,[(3,0,1),(3,5,3)]),(10,[(0,2,0),(3,5,0),(1,6,1)]),(10,[(2,2,1),(3,5,0)]),(16,[(0,2,1),(3,5,4)]),(10,[(0,2,0),(1,5,1),(0,0,6)]),(9,[(2,2,1)]),(9,[(2,2,1),(3,4,3)]),(16,[(3,0,1),(0,3,4)]),(16,[(0,2,4),(3,0,1)]),(9,[(2,3,1)]),(15,[(0,2,1),(3,5,3)]),(10,[(0,2,0),(2,5,1)]),(20,[(2,0,1),(3,0,1)]),(8,[(2,0,1),(1,5,2)]),(6,[(2,3,1),(3,5,0),(3,6,2)]),(6,[(2,3,1),(3,5,2),(1,0,1)]),(6,[(2,3,1),(3,5,2),(3,0,1)]),(10,[(2,2,1),(3,0,1)]),(6,[(3,0,1),(2,2,1)]),(15,[(2,2,1),(3,0,1)]),(9,[(0,0,3),(2,2,4)]),(15,[(0,0,3),(2,2,5),(0,0,1)]),(15,[(0,0,3),(2,2,5),(3,0,1)]),(15,[(0,0,3),(1,5,1)]),(15,[(0,0,3),(2,5,1)]),(15,[(0,0,3),(0,0,1)]),(15,[(0,0,3),(3,0,1)]),(17,[(0,2,0)]),(9,[(0,0,3)]),(15,[(0,0,1),(3,5,3)]),(13,[(1,0,2),(1,0,1)]),(9,[(0,0,3),(1,4,1)]),(13,[(1,0,1),(0,4,5)]),(9,[(0,0,3),(2,4,1)]),(9,[(0,0,3),(0,0,1)]),(13,[(2,0,1),(3,0,1)]),(15,[(0,0,3),(1,5,1),(0,2,6)]),(15,[(0,0,3),(1,5,1),(0,4,6)]),(15,[(0,0,3),(2,5,1),(3,6,2)]),(15,[(0,0,1),(3,5,4)]),(13,[(0,0,1),(3,5,4)]),(15,[(2,0,1),(3,0,1)]),(10,[(3,0,1),(0,3,0)]),(15,[(0,3,1),(2,2,5)]),(16,[(0,0,3),(0,5,4)]),(15,[(0,4,1),(2,3,5)]),(15,[(2,3,1)]),(10,[(0,3,0),(2,5,1)]),(9,[(2,2,0),(3,4,3)]),(9,[(3,0,3),(3,4,2)]),(9,[(1,0,1),(2,3,1)]),(9,[(1,0,1),(0,3,4)]),(9,[(2,3,1),(3,4,0)]),(6,[(0,0,1),(2,3,5),(3,6,2)]),(15,[(0,0,1),(3,5,3),(3,6,2)]),(10,[(3,0,1),(2,3,1)]),(15,[(1,0,1),(2,3,1)]),(10,[(1,3,4),(2,5,1)]),(10,[(2,3,1),(3,5,0)]),(15,[(1,0,1),(2,3,1),(3,6,2)]),(10,[(3,0,1),(2,0,1)]),(6,[(3,0,1),(3,5,2)]),(15,[(3,0,1),(3,5,2)]),(15,[(3,0,1),(3,5,3)]),(15,[(3,0,1),(2,3,1)]),(15,[(3,0,1),(2,3,1),(3,6,2)]),(15,[(2,3,1),(3,5,0)]),(5,[(3,0,1)]),(10,[(0,3,0),(2,0,5),(1,6,1)]),(14,[(1,4,2),(2,4,1)]),(10,[(0,3,0),(1,5,1),(0,0,6)]),(17,[(2,0,1)]),(9,[(2,3,1),(3,4,2)]),(13,[(2,0,1),(1,5,2)]),(15,[(2,3,1),(3,5,0),(2,2,6)]),(8,[(2,0,3)]),(6,[(0,3,0)]),(1,[(0,3,0)]),(6,[(0,3,0),(0,5,2)]),(15,[(0,2,0),(0,5,3)]),(1,[(0,3,0),(3,5,3)]),(6,[(0,3,0),(3,5,2)]),(8,[(3,0,3)]),(13,[(2,0,3)]),(8,[(1,0,2)]),(20,[(3,0,4)]),(10,[(2,0,2)]),(8,[(2,0,1)]),(8,[(3,0,1)]),(8,[(1,0,1)]),(8,[(0,0,1)]),(6,[(0,3,1)]),(6,[(2,3,1)]),(6,[(0,0,2)]),(15,[(0,2,0)]),(9,[(0,2,0),(0,0,3)]),(8,[(3,0,2)]),(6,[(0,0,4)]),(6,[(0,0,1)]),(6,[(1,0,1)]),(10,[(0,2,0)]),(6,[(2,0,1)]),(6,[(0,2,4)]),(6,[(0,2,1)]),(13,[(0,3,0)]),(6,[(2,2,1)]),(6,[(0,4,1)]),(6,[(2,4,1)]),(9,[(0,2,3)]),(1,[(0,3,4)]),(10,[(0,2,0),(0,5,3)]),(1,[(2,3,1)]),(6,[(0,3,2),(2,5,1)]),(15,[(0,2,3),(2,5,1)]),(1,[(0,0,4)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(10,[(0,2,3)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(6,[(0,3,2),(3,0,1)]),(15,[(0,2,3),(3,0,1)]),(1,[(0,4,1)]),(1,[(2,4,1)]),(10,[(0,2,0),(1,2,3)]),(13,[(3,0,3)]),(8,[(0,0,4)]),(14,[(0,0,4)]),(20,[(0,0,1)]),(8,[(1,0,3)]),(13,[(1,3,0)]),(20,[(1,0,1)]),(10,[(1,2,3)]),(20,[(2,0,1)]),(20,[(3,0,1)]),(10,[(1,2,3),(0,0,3)]),(1,[(2,3,2)]),(14,[(0,1,4)]),(10,[(1,2,3),(2,0,1)]),(9,[(1,0,1)]),(10,[(1,2,4)]),(9,[(2,0,1)]),(21,[(3,1,2)]),(10,[(0,2,0),(3,5,3)]),(10,[(0,2,0),(1,5,4)]),(20,[(2,4,1)]),(10,[(0,2,0),(1,5,1)]),(20,[(0,1,4)]),(10,[(0,2,0),(0,0,1)]),(10,[(0,0,3)]),(9,[]),(15,[(0,2,4)]),(15,[(0,2,1)]),(20,[(0,0,4)]),(10,[(1,2,1)]),(8,[(0,0,2)]),(8,[(0,4,1)]),(8,[(2,4,1)]),(13,[(2,3,1),(3,5,0)]),(1,[(2,3,1),(3,5,3)]),(6,[(2,3,1),(3,5,2)]),(22,[]),(8,[(0,0,3)]),(15,[(2,2,1)]),(10,[(2,2,1)]),(13,[(2,3,1),(3,0,1)]),(9,[(2,2,1),(2,3,1)]),(23,[]),(15,[(0,0,3),(2,2,5)]),(15,[(0,0,3)]),(13,[(1,0,2)]),(10,[(2,0,3)]),(14,[(3,0,4)]),(13,[(2,0,1)]),(13,[(3,0,1)]),(13,[(1,0,1)]),(13,[(0,0,1)]),(15,[(0,0,4)]),(15,[(0,0,1)]),(15,[(1,0,1)]),(15,[(2,0,1)]),(15,[(3,0,1)]),(15,[(0,3,4)]),(15,[(0,3,1)]),(15,[(0,4,1)]),(15,[(2,4,1)]),(10,[(2,0,1)]),(16,[(0,0,4),(2,2,5)]),(9,[(3,0,3)]),(13,[(0,0,4)]),(15,[(0,0,1),(2,2,5)]),(6,[(0,0,1),(3,5,2)]),(20,[(0,0,1),(2,4,5)]),(10,[(0,0,1)]),(10,[(0,0,1),(0,3,0)]),(14,[(0,0,1)]),(10,[(3,0,1)]),(10,[(1,3,4)]),(10,[(1,3,1)]),(14,[(1,0,1)]),(10,[(2,3,1)]),(14,[(2,0,1)]),(14,[(3,0,1)]),(8,[(3,0,1),(2,3,1)]),(21,[(3,1,3)]),(10,[(0,0,3),(2,2,5)]),(10,[(0,0,3),(1,5,4)]),(10,[(0,3,0),(1,5,1)]),(13,[(0,4,1)]),(13,[(2,4,1)]),(15,[(2,3,1),(3,5,2)]),(8,[(2,3,1),(3,5,0)]),(24,[]),(6,[(3,0,3)]),(15,[(3,0,3)]),(8,[(0,4,1),(2,0,5)]),(13,[(0,4,1),(2,0,5)]),(6,[]),(8,[]),(20,[]),(1,[]),(6,[(0,3,2)]),(15,[(0,2,3)]),(13,[(0,3,4)]),(6,[(1,3,1)]),(13,[(2,3,1)]),(15,[]),(13,[]),(10,[]),(25,[]),(21,[]),(8,[(0,3,4)]),(15,[(1,3,1)]),(14,[]),(8,[(2,3,1)])]
def r_t:Tb:=(r_C.map (mC true r_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,24,25,26,27,28,29,30,33,35,36,37,38,39,42,43,46,47,51,54,55,58,59,62,63],[0,2,16,18,23,31,32,34,40,41,44,45,48,49,50,52,53,56,57,60,61])
def r_PM:=[2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,4398046511104,8796093022208,70368744177664,0x800000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def r_QM:=[1,4,65536,262144,8388608,2147483648,4294967296,17179869184,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,0x4000000000000,4503599627370496,9007199254740992,72057594037927936,0x200000000000000,0x1000000000000000,0x2000000000000000]
def r_C16:=t16 r_t.cuts
def r_K16:=t16 (r_t.kws.map mK)
def r_P:=[[0,5,14,2,6,16,12,64,91,65,111,7,9,36,150,10],[23,57,158,25,331,52,190,178,186,209,37,4,35,19,50,49],[38,34,61,53,78,21,54,227,73,268,292,216,101,18,92,354],[256,171,151,264,77,90,271,133,76,89,357,289,51,132,136,138],[267,320,269,417,20,55,273,60,446,257,355,43,466,258,270,350],[399,425,102,146,751,779,356,408,422,426,428,437,40,447,462,489],[94,125,318,1,15,419,444,454,486,491,114,518,143,585,187,752],[753,281,322,330,398,407,432,435,439,441,443,449,66,467,468,469],[477,108,520,142,545,576,153,201,205,328,1056,410,26,424,430,440],[448,455,459,461,470,473,474,478,490,104,519,560,579,630,634,643],[651,172,173,701,212,762,770,233,253,650,416,421,427,431,433,434],[450,451,452,453,456,465,475,476,480,482,483,115,460,510,512,139],[149,530,532,533,543,562,574,577,578,586,593,595,596,157,605,606],[608,609,627,660,661,663,665,714,213,768,521,290,418,420,24,423],[29,445,471,79,83,85,484,485,87,487,488,93,95,96,99,112],[442,497,499,124,126,127,513,517,128,134,528,531,535,536,537,538],[541,544,549,553,554,555,559,561,563,566,575]]
def r_d_4:=[y6::y54::qc,y2c::yB::y6::qu]
def r_x_4:=t16 r_d_4
def r_d_5_0:=[y6::y54::q8,y6::y0t::y03::y0::qu,[y0,y2,y3,y36,yI,y0c],[y6,y05,y0,y3,yI,y4],y6::y2r::q0r,y05::y8::q0a,y40::y05::y8::qy,[yg,yB,y2,y1,y4,yG],yB::y2::y41::q4,[yB,y2,y3,y1,y0c,y5],[y37,y2,y3,yt,y0c,y5],[y2,y3,yt,y0c,y55,y5],[y6,y05,y0,y3,y2u,y4],y6::y05::y3::qc,yz::yB::y6::q1,yz::y05::q0a,yz::y40::y05::qy,y8e::y6::y05::qy,yg::y6::y17::qc,y6::y0t::y8::qc,y2c::y6::qc,yg::yB::y6::y8::qu,y2c::yB::y2::q4,yB::y8::yP::q4,[y42,y2d,y2,y3,yt,y5],y6::y0l::y17::q1,yB::y43::y2::q4,yB::y09::q1K,yB::yd::yQ::q4,[y6,y2,y3,y38,yL,y4],[yh,yB,y2,y1,y4,yH],y6::y0u::yd::qc,yh::y6::y18::qc,yh::yB::y6::yd::qu,y6::y44::y0::q18,yB::y45::y2::q4,[yB,y0,y2,y1,y0d,y5],y6::y06::y0::qc,yA::yB::y6::y0::qu,y1i::y6::y0::yu::q9,y39::y6::y3::qc,y3a::y6::y0::qc,y56::qB,y8f::qB,y6::y8g::q8,[yv,y6,y0,y3,y46,y4],[y6,y0,y2,y3b,yM,y4],yB::y47::y2::q4,[yB,y0a,y0,y2,y1,y5],yh::y05::q0a,[y09,y2,y3,yt,y3c,y5],[y09,y2,y3,y57,yt,y5],[y48,y2,y3,yt,y2e,y5],[y6,y05,y0,y3,yL,y4],yh::y40::y05::qy,[y3d,y09,y0,y3,yL,y5],y6::y0::y0m::y18::qu,y08::y6::y0u::q1,[y0,y2,y3,y3e,yJ,y0d],[y6,y06,y0,y3,yJ,y4],y49::y06::q1a,y06::y0::yd::qU,[y3f,y0,y2,yj,y0d,y5],[y0,y2,yj,y0d,y58,y5]]
def r_d_5_1:=[[y6,y06,y0,y3,y2v,y4],yA::y49::y06::qy,yA::y06::y0::qU,y8h::y6::y06::qy,[y0,y4a,y2f,y2,yj,y5],[y4b,y0,y2,y2g,yj,y5],yg::y06::y0::qU,yg::y49::y06::qy,[y6,y06,y0,y3,yM,y4],[y0a,y0,y2,y3g,yj,y5],[y0a,y0,y2,y59,yj,y5],[y3h,y0a,y0,y3,yM,y5]]
def r_d_5:=(r_d_5_0++r_d_5_1)
def r_x_5:=t16 r_d_5
def r_d_6_0:=[[y0,y2,y3,y1,y8i,y5],y2c::qB,y6::y0::y8j::q7,y6::y03::y0::q0r,[y6,y03,yF,y0,y3,y4,y5],[y6,y0,y2,y3,y1,y4,y4c],[y6,y0,y3,y1,y4,y4c],[y0,y2,y3,y1,y8k,y5],yg::y6::y03::y0::qu,[y0,y2,y3,y1,yI,y0c,y5],[yz,y6,y0,y3,y1,yI,y4],y0e::y2::q0r,[y2h,y0,y2,yI,y4,y5],y5a::qw,y5a::qG,[y2w,y0,y2,y3,yI,y5],[y2,y3,y7,yI,y4,y5,yG],[y0,y2,y3,y36,yI,y4,yG],[y0,y2,y3,yI,y0c,y5],[yz,y6,y0,y3,yI,y4],y2r::y2::q0r,[y6,y8,y3,y7,yI,y4,y5],y0::y17::y2::q0r,y6::y0::y17::q0r,[y6,y8,y0,y3,y36,yI,y4],[yF,y2,y3,y7,y4,y5,yG],[yF,y0,y2,y3,y0c,y5],[yz,y6,yF,y0,y3,y4],[y6,yF,y8,y3,y7,y4,y5],q0g,y5b::qB,[y6,y0G,y0,y3,y1,yw],y5c::qk,[y6,y0,y3,y1,y4,y5d],[yS,y2,yy,y7,y1,y5],yU::y6::yS::qy,[y2h,y0,y2,y1,y4,yG],y6::y2h::y8::y0::qu,[y2w,y0,y2,y3,y1,yG],y6::y2w::y8::qy,y8l::q2,yz::qB,y0e::y6::y8::q1,[yz,y2,y3,y1,yt,y4,yG],[y8,yn,y3,y1,yt,y4,yG],y8::q2b,y05::y8::q8,[yg,y2,y7,y1,y4,yG],y2::y41::qW,yB::y2::q0j,[y2,y3,y7,y1,y0c,y5],[y37,y2,y3,yt,y4,y5,yG],[y2,y3,y1,yt,y0c,y5,yG],q2b,[y01,y0,y2,y1,y4,yG],[yK,y0,y2,y3,y1,yG],y05::qD,y05::q2,y05::q0q,[y0,yn,y3,y1,y0c,y5],[y6,y0,y3,y1,y0c,y5],[y02,y2,y3,y1,y4,yG],y37::q0g,[y0,y2,y3,y1,y0c,y55,y5]]
def r_d_6_1:=[yz::y6::y8::q0a,y6::y05::y8::q8,yz::q1L,yz::yQ::q2c,y6::y0::y5e::q1,[yz,y6,y0,y3,y1,y2u,y4],[yz,y6,y0,y3,y2u,y4],[yz,y6,y0,y3,y5f,y4],[y6,y0,y3,y1,y5g,y4],yz::y6::y3::qc,yz::yB::q0,yz::y6::q0a,yz::y6::y05::q8,yz::y05::q8,y6::y05::q8,yB::y8::yn::q7,y6::y17::y3::qW,y6::y8::y1j::qW,y6::y2r::y8::q7,yg::y6::y8::qc,yB::y6::y8::q7,y5h::qk,y2c::qk,y8::yP::qW,yg::yB::y8::y2::q4,y8::y2d::q0v,y2d::q0v,y6::y01::y8::y0::qu,y6::y0u::y8::q8,yh::q1L,yK::y6::y8::qy,y6::y0::y8m::y17::qM,yg::q1L,y3i::qB,y02::y6::y8::q1,y6::y0t::y8::q8,y6::y8::y0l::q1,y5i::qB,y0K::y6::y8::q1,y8n::q6,y42::y2d::q6,y42::q6,[y0,y2,y3,y1,y4,y8o],y0::y8p::q7,y0::y8q::q0,y8r::q6,y6::y8s::q2,y6::y1y::yp::q8,[y0X,yf,y2,y7,y1,y5],y5j::qk,[yf,y2,y7,y1,y0Y,y5],y1i::yf::q1K,[yQ,y2,y3,y7,yL,y4,y5],[yQ,y2,y3,y7,y0S,y4,y5],y43::qk,y09::q0h,yd::yQ::qW,yB::yQ::q0,[y2,y3,y38,yL,y4,y5],yh::y6::y2::y3::y38::qu,[yh,y6,y2,y3,y7,yL,y4],[yh,y6,y2,y3,y7,y0S,y4],y5k::qk,[y2,yy,y7,y1,y0Z,y5]]
def r_d_6_2:=[[yh,y2,y7,y1,y4,yH],yh::y6::yd::qc,yh::yB::yd::y2::q4,yh::yB::y2::qH,y6::y0u::q02,yh::y6::y1j::q29,yh::yB::y6::qa,y44::y0::y2::q18,[y0,y2,y7,yJ,y4,y5,yH],y6::y0::yd::y7::q18,[y0j,y0,y2,y7,y4,y5,yH],[y6,y0j,y0,yd,y7,y4,y5],y5l::qk,y45::qk,yB::y0::y2::q0E,[y0,y2,y7,y1,y0d,y5],yA::y6::y0::qc,yA::yB::qq,yB::y0::yd::yn::q4,y6::y1k::yd::qW,y6::y0::y18::qW,y6::y44::y0::yd::q4,yB::y6::y0::yd::q4,y5m::qb,y5n::y0::qk,y8t::q5,yK::y0::q0h,y5o::qb,y0::y2::y5p::qW,y0::y2::y3::y8u::q4,y3j::q15,[y6,y0,yu,y3,y7,y1,yw],y1i::y0::yu::q1K,[y0e,y2,y3,y7,y1,y1z,y5],y0e::yK::q0h,y0e::y6::q02,y0e::q01,yB::y0e::q0,yv::q15,[y0f,y0,y2,y7,y1,y1z,y5],[y0f,yK,y0,y2,y7,y1,y5],y0f::y6::qt,y0f::q0Z,yB::y0f::qq,y1L::q0T,y1L::yK::q6,y1L::q0i,y5q::y1L::q6,y5q::q6,y8v::y1L::q6,y1L::qe,[yK,y6,y0,y2,y3,y7,y1],[yK,y0,y2,y3,y7,y1,yi],yB::yK::q6,y1y::y0::q02,y1y::y0::y3::qW,y0::yn::y3::y1M::q4,y0::yn::q0n,y6::y1l::y3::qW,[y1l,y2,y3,y7,y1,y0L,y5],y1A::y1l::q0h,y6::y0::y3::y1M::q4,yg::yB::q23,y6::y0::y1m::qW]
def r_d_6_3:=[[y0,y2,y1m,y7,y1,y0L,y5],[y1A,y0,y2,y1m,y7,y1,y5],[y0,y2,y3,y1M,y1,y0L,y5],[y1A,y0,y2,y3,y1M,y1,y5],[y0,y2,y3,y5r,y1M,y1,y5],[y0,y2,y3,y5r,y1,y5],[y8w,y0,y2,y3,y1M,y1,y5],y0K::q01,y0M::q0Z,y1i::qe,[y6,y0,y3,y7,y1,y0L,y5],y39::qb,[y6,y0,y3,y7,y1,y1N,y4],y3a::y0::qk,y56::q5,yv::y1y::y0::y3::qc,y6::y1y::y0::y3::qc,y8x::qB,yv::y6::y1k::y3::qc,yv::y6::y0::y1j::qc,yv::y6::y0::y2x::q1,yv::yB::qB,yg::y6::y1k::q29,[y6,y0,y2,y3,y46,y4,y5],[y0,y2x,y2,y3,y46,y4,y5],[y8y,y0,y2x,y2,y3,y4,y5],y6::y0t::qt,yg::y6::y0::y2::y3b::qu,[yg,y6,y0,y2,y7,yM,y4],[yg,y6,y0,y2,y7,y0T,y4],yg::yB::y6::qd,y6::y0::q0n,y6::y8z::q2,[y19,y6,y0,y2,y3,y1Z,y4],[y19,y6,y0,y2,y3,y4d,y4],y0K::y6::q02,y3k::q15,y0M::y6::qt,y1i::q0i,[y1i,y0,y2,yy,y1,y5],[y0,yP,y2,y7,yM,y4,y5],[y0,yP,y2,y7,y0T,y4,y5],y47::qk,[y0a,y0,y2,y7,y1,y5],yB::y0::yP::y2::q4,[y0,y2,y3b,yM,y4,y5],y5s::qk,[y0,y2,y5t,y3,y1Z,y4,y5],y0::y4e::q0n,[y0,y4e,y2,y3,y4d,y4,y5],yU::y1i::q6,y8A::y1i::q6,y5u::qb,y5v::y0::qk,y8B::q5,yz::yh::y6::q0a,yh::y09::q10,[yh,yQ,y3,y1,yt,y4,yi],[yQ,y2,y3,yt,y3c,y4,y5],y09::yQ::q10,y09::q10,yh::q2d,q2d,y8C::qB]
def r_d_6_4:=[[y0,y2,y3,y1,yw,y3l],[y0,y2,y3,y1,y8D,y3l],[y0,y2,y3,y1,y8E,y5],y6::y5w::q0q,[y6,y0,y2,y3,y1,y4,y5x],y8F::q5,[y3m,y0,y2,y1n,y4,y5],[y5y,y0,y2,y3,y1n,y5],y8G::y0::y3n::qM,y0::y3n::q16,[y6,yf,y0,y3,y1,y1N],[yh,y2,y5z,yL,y4,y5],y6::y3o::q8,y5A::q6,[y01,y0,y2,y1,y4,yH],y6::y01::y0::yd::qu,y6::y3o::y01::y0::qu,[y01,y5A,y0,y2,y1,y5],y3p::q6,y3p::y0u::q6,[yz,y6,y0,y3,y1,yL,y4],[yz,y6,y0,y3,yL,y4],[yz,y6,y0,y3,y0S,y4],yh::y6::y05::q8,yh::y05::q8,yz::y6::y0u::q8,[y09,y0,y2,y3,y1,yL,y5],[y09,y0,y2,y3,yL,y5],y3d::y0::yQ::q1R,[y09,y0,y2,y3,y0S,y5],y8H::q6,[y09,y0,y2,y3,y1,y3c,y5],y09::q6,[y09,y0,y2,y3,y1,y8I],y09::y6::q3,[y09,y0,y2,y3,y1,y57,y5],y09::q0s,y05::y0::yQ::q7,[y6,y0,y2,y0m,y3,yL,y4],[y6,y0,y2,y0m,y3,y0S,y4],y4f::y6::q0q,y4f::qB,y6::y0::yd::y0m::qu,[yh,y3d,y6,y0,y3,yL,y4],y0u::qP,[y6,y0u,y0,y2,y3,yL,y4],y5B::qB,[y6,y0,yu,y3,y1,y0Z],[y0,y2,y3,y1,y8J,y5],yh::y08::y6::q1,y6::y0u::q0c,yh::q0U,[y48,y0,y2,y3,y1,y2e,y5],y48::q6,yh::y6::y1l::q1,[yh,y6,y0,y3,y1,y0L],yh::y8K::y0u::q3,y3p::y6::y0u::q3,y3p::y6::q3,y08::y6::y0::y3::q18,[y08,y6,y0j,y0,y3,y4,y5],[y6,y0,y2,y3,y1,y4,y4g],[y6,y0,y3,y1,y4,y4g],[y0,y2,y3,y1,yJ,y0d,y5]]
def r_d_6_5:=[[yA,y6,y0,y3,y1,yJ,y4],y2i::qC,y0f::y0::y2::q18,y5C::y0::qC,y5C::qG,[y2y,y0,y2,y3,yJ,y5],[y0,y2,y3,y3e,yJ,y4,yH],[y0,y2,y3,yJ,y0d,y5],[yA,y6,y0,y3,yJ,y4],y0::y2::y3::y18::q18,y6::y0::y3::y18::q18,[y6,y0,yd,y3,y3e,yJ,y4],[y0j,y0,y2,y3,y0d,y5],[yA,y6,y0j,y0,y3,y4],y0::y2::q0F,y5D::qB,[y6,y0,y0U,y3,y1,yw],[y6,y0,y3,y1,y4,y5E],yU::y6::y0X::qy,y2i::qA,y2i::y6::yd::q1,[y2y,y0,y2,y3,y1,yH],y6::y2y::q1a,y8L::q2,yA::qB,y0f::y6::y0::yd::qu,[yA,y0,y2,y1,yj,y4,yH],y06::q0c,[y0,yd,yn,y1,yj,y4,yH],[y0,yd,y2,y1,yj,y0d,y5],[yK,y0,y2,y3,y1,yH],y06::y0::qA,y06::q2,y06::q0q,y0::yn::q0F,y6::y0::q0F,[y3f,y0,y2,yj,y4,y5,yH],[y0,y2,y1,yj,y0d,y5,yH],[y0,y2,y1,yj,y0d,y5],y02::qA,y3f::y0::y2::q0F,[y0,y2,y3,y1,y0d,y58,y5],y6::y06::q0c,yA::q0U,yA::y6::y0::yd::qU,y6::y5F::q8,yA::y0::yP::qK,[yA,y6,y0,y3,y1,y2v,y4],[yA,y6,y0,y3,y2v,y4],[yA,y6,y0,y3,y5G,y4],[y6,y0,y3,y1,y5H,y4],yA::y6::y06::q8,yA::y06::q8,y6::y06::q8,yA::y6::y0::qU,yK::y6::q1a,yg::q0U,[y6,y0,y3,y8M,y18,y1,y5],y02::y6::yd::q1,y6::y0t::q0c,y5I::qB,y0M::y6::y0::yd::qu,y0::yd::y2f::y2::q1p,y0::y2f::y2::q1p]
def r_d_6_6:=[y0::y4a::y2f::q1K,y0::y4a::q1K,yg::y0::y2::y2g::q1p,y0::y2::y2g::q1p,[y4b,y0,y2,y3,y1,y2g,y5],y4b::q6,[y6,y0,yu,y3,y1,y0Y],y0a::q6,y3q::y0t::q6,y3q::q6,[yg,y0,yP,y1,yj,y4,yi],y06::y0::yP::q7,yg::y06::q8,y0a::q0s,yg::y6::y0::y1m::qu,[yg,y6,y0,y3,y1,y0L],yv::y05::q8,y6::y3r::q8,y6::y3r::y0::qu,yv::y06::q8,y3s::qB,y3s::y6::q1,y39::qB,y3a::qB,[y6,y0,yy,y3,y1,y1N],yA::yg::y6::y0::qU,y8N::qB,y8O::q5,y6::y0::y5J::q7,[y6,y0,y2,y3,y1,y4,y5K],y3i::y02::y6::q1,y0t::qF,y6::y4h::q0q,yA::y6::y0t::q8,y6::y0t::q2e,yg::y8P::y0t::q3,y3q::y6::y0t::q3,y3q::y6::q3,y6::y0l::q2e,[y6,y0l,y0,y2,y3,y0T,y4],y6::y4h::q8,yg::y6::y06::q8,[yA,y6,y0,y3,y1,yM,y4],[yA,y6,y0,y3,yM,y4],[yA,y6,y0,y3,y0T,y4],y0a::y6::q3,[yg,y3h,y6,y0,y3,yM,y4],y5L::qB,yg::q2f,y0::yP::y2::y3g::q1p,[y0a,y0,yP,y2,y1,yj,y5],q2f,[y0,y2,y3,y1,yw,y3t],[y0,y2,y3,y1,y8Q,y3t],[y0,y2,y3,y1,y8R,y5],y3u::y2::q0w,[y5M,y0,y2,y3,y1o,y5],y8S::y0::y3v::qM,y0::y3v::q16,y5N::q6,y02::y5N::q1K,[yg,y2,y5O,yM,y4,y5],[y0a,y0,y2,y3,y1,yM,y5],[y0a,y0,y2,y3,yM,y5]]
def r_d_6_7:=[[y3h,y0,yP,y3,yM,y4,y5],[y0a,y0,y2,y3,y0T,y5],[y0a,y0,y2,y3,y1,y3g,y5],[y0a,y0,y2,y3,y1,y8T],[y0a,y0,y2,y3,y1,y59,y5]]
def r_d_6:=(((r_d_6_0++r_d_6_1)++(r_d_6_2++r_d_6_3))++((r_d_6_4++r_d_6_5)++(r_d_6_6++r_d_6_7)))
def r_x_6:=t16 r_d_6
def r_d_7_0:=[y03::y0A::qq,y0A::qw,yF::y0A::qG,y08::y0A::q0,[y0A,y0,y2,y3,y8U,y4,y5],y8V::y0A::qG,y5h::q5,y8W::q5,[y0,y2,y3,y1,y4,y5,y8X],y2c::q5,y0A::q0d,y6::y0A::q5,y6::y0A::q0q,y03::qw,y03::yF::qG,y03::y1B::q5,y6::y03::y8::q0q,y8Y::q5,y8Z::q5,[y0,y2,y3,y1,y4,y5,y4c],y90::q5,y03::q0d,y6::y03::q5,y6::y03::q0q,y03::y0::y2::yy::q4,yg::y03::qq,[y0,y2,y3,y1,yI,y4,y5,yG],yz::y0::y2::q1j,y8::y0::yn::q1j,y6::y8::y0::q1j,y0G::qw,yS::qw,y2z::qw,[y0,y2,y3,yI,y4,y5,yG],yz::qw,y1B::qw,[y8,y2,y3,y7,yI,y4,y5],y8::y0::yn::q0r,y6::y8::qw,y6::y8::y0::q0r,[y8,y0,y2,y3,y36,yI,y4,y5],[yF,y0,y2,y3,y4,y5,yG],yz::yF::qG,[yF,y8,y2,y3,y7,y4,y5],[yF,y8,y0,yn,y3,y4,y5],[y6,yF,y8,y0,y3,y4,y5],yS::y0G::q6,y91::q5,[y0G,y0,y2,y3,y92,y4,y5],[y0,y2,y3,y1,y4,y5,y93],y5b::q5,y0G::qb,y0G::q0d,y6::y0G::q0q,y0G::qv,y5c::q5,[y0,y2,y3,y1,y4,y5,y5d],y94::q5,yS::qb,yS::q0d,y6::yS::q0q,yS::q07,yU::yS::q6,y2h::y8::qq]
def r_d_7_1:=[y2w::y8::q6,y2z::qD,y6::y2z::y8::q8,y2h::q5,y2h::qq,y2w::q6,yz::qD,y8::q1s,y8::q1t,[y8,y0,yn,y3,y1,y4,yG],y8::q0g,q1s,q1t,y0g::qD,yh::qD,[y0,yn,y2,y3,y1,y4,yG],y0::yn::q0j,yv::qD,y6::y0::q0j,[y0,y2,y0h,y3,y1,y4,yG],yg::qD,y0::y2::y41::q7,y37::y0::y2::q0j,[y0,y2,y3,y1,yw,y4,yG],yU::qD,[y0,y2,y3,y1,y0c,y4,y5],[y0,y2,y3,y1,y0c,y5,yG],q0g,[y95,y0,y2,y3,y1,y5,yG],yz::y1B::q2,yz::y8::qp,yz::q1S,yz::y0::yQ::q7,y0::y2::y5e::q7,[yz,y0,y2,y3,y1,y2u,y4,y5],[yz,y0,y2,y3,y2u,y4,y5],[yz,y0,y2,y3,y5f,y4,y5],[y0,y2,y3,y1,y5g,y4,y5],yz::qb,yz::qp,yz::q0d,yz::qe,yz::q0i,yz::y6::q0q,yz::qB,y1B::y8::qb,y1B::y8::y0::yn::q1,y96::q5,yh::y1B::q2,yg::y1B::q2,y8::yn::y3::qW,y8::y2::q1T,y6::y8::qb,y6::y8::y3::qW,y8::y2::yy::qW,yg::y8::qk,yB::y8::q0,y8::yn::q2c,y6::y8::q2c,y1a::y8::q0v,y01::y8::qq,y6::y8::y0g::q8,yh::q1S,y6::y8::q1U]
def r_d_7_2:=[yK::y8::q6,y6::y8::y0::yn::q1,y0e::y8::yn::q7,[y8,y0,yn,y3,y1,y1z,y5],yK::y8::y0::yn::qM,yv::q1S,y6::y8::y0::y17::q7,y6::y0::y17::q7,y6::y8::y0::y1j::q7,y6::y8::y0::y0h::q1,yg::q1S,[y6,y8,y0,y3,y1,yw,y4],yU::q1S,y2A::y8::q0,y0::y2::y3::y97::q4,y3i::q5,y02::y8::q0,y98::q5,y99::q5,y8::y0l::q0,y8::y0::yP::q7,y8::y0::y4i::q7,y4j::y8::q0q,y8::y2d::q5,y2d::q5,[y0,y2,y3,y1,y4,y9a,y5],y5i::q5,y0K::y8::q0,y8::y0::y3w::q7,y9b::q5,[y1h,y0,y2,y3,y9c,y4,y5],[y0,y2,y3,y1,y4,y5,y9d],y5j::q5,y6::y1h::q5,y1h::qv,y0N::y0l::q0,y0::y9e::q0,y0N::y0::y2::y0m::q4,[y0N,y0,y2,y3,y9f,y4,y5],[y0N,y0,y2,y3,y9g,y4,y5],[y0,y2,y3,y1,y9h,y4,y5],y0N::qe,y0N::y6::q5,y0N::q0i,y9i::q5,yK::yp::q6,yv::y6::yp::q8,y6::y9j::q5,y9k::q5,y10::qb,yf::yd::qk,y6::yf::qb,yg::yf::qk,yf::q19,yh::y2::y2B::y3::qW,yh::yQ::qb,yQ::qb,yh::y2::y3::y38::q4,[yh,y2,y3,y7,yL,y4,y5],[yh,y2,y3,y7,y0S,y4,y5],[y2,y3,y7,y1,y0Z,y4,y5],yh::yd::qk,yh::yn::qb,yh::q01]
def r_d_7_3:=[yh::y6::qb,yh::y6::q02,yh::y2::yy::qW,yh::yB::q0,y0::yd::y2::y7::q18,[y0j,y0,yd,y2,y7,y4,y5],y0::y0U::qk,y0X::y0::qk,y0::yd::y2::y7::q0E,y0::y2::y7::q0E,yA::y0::qk,y1C::y0::yd::qk,y0::yd::yn::qW,y0::yd::y2::y7::qQ,y6::y0::yd::qk,y6::y0::yd::qW,yB::q17,y0::y5P::qb,[y0,y2,y3,y7,y1,y4,y5,y3x],y3j::y0::qb,y3y::y0::qb,y0::yu::yn::y3::qW,y6::y0::yu::y3::qW,y0::yu::q19,y0e::yn::qb,y0e::qb,yv::y0::yn::y3::qW,y0f::y0::yn::qk,y0f::y0::qk,y1L::q03,y1L::q5,[y0,yn,y2,y3,y7,y1,y1z,y5],yK::y0::yn::q0h,yK::y0::qb,yK::y0::q0h,y6::y0::yn::q02,y0::yn::q01,y0::yn::q1T,yg::y0::yn::qk,yB::q03,y19::q03,y1l::y2::q1T,yv::y0::q01,y6::y0::q1T,yg::q0Z,y0::y2::y1m::y7::qQ,yB::qm,y19::qe,y0::y2::y3::y1M::qQ,y0::y2::y3::y1M::q4,[y0,y2,y3,y7,y1,yw,y4,yi],yU::y0::q01,[y0,y2,y3,y7,y1,y0L,y5,yi],[y1A,y0,y2,y3,y7,y1,y5,yi],[y0,y2,y3,y7,y1,y1N,y4,y5],yv::y6::y0::q02,yv::y6::y0::y3::qW,yv::q15,yv::yB::q5,y6::y1k::qb,y6::y0::y1j::qk,y6::y0::y2x::q0,y0::y2x::q0,y6::y0::y2::yy::qW]
def r_d_7_4:=[yg::y6::y0::qk,yg::y6::qt,yB::y6::q5,y19::y6::q5,y19::q0i,[y6,y0,y2,y3,y7,y1,yw,y4],yU::y6::y0::q02,y11::y0::qk,[y0,y2,yy,y7,y1,yw,y5],yg::y0::y2::y2C::qW,yg::y0::yP::qk,y0::yP::qk,yg::y0::y2::y3b::q4,[yg,y0,y2,y7,yM,y4,y5],[yg,y0,y2,y7,y0T,y4,y5],[y0,y2,y7,y1,y0Y,y4,y5],yg::yB::qq,y19::y0::y2::y5t::q7,y19::y0::y4e::q0,y19::y0::q0n,y0::q0n,[y19,y0,y2,y3,y4d,y4,y5],y0K::q1M,y0K::qb,y3k::y0::qb,[y0M,y0,y2,y7,y1,yw,y4,y5],y0M::y0::qk,y1i::qx,y1i::q5,yU::y0::q19,y0::y3w::qb,yz::yh::qp,yh::yQ::qp,yQ::qp,[yh,y2,y3,yt,y0w,y4,y5],[yh,y2,y3,y1,yt,y4,yi],yh::y6::y2::q0a,yh::y1a::q0v,[y0,y2,y3,yt,y4k,y4,y5],y0e::qp,y9l::q5,yK::y0::q10,y3z::qe,[y0,y2,y3,y1,y9m,y4,y5],yv::y6::y0::q0a,y0::y9n::q0,y3z::q0i,[y0,y2,y4l,y3,yt,y4,y5],y3z::y0::y9o::q0,y0G::qV,y0::y9p::q0,[y0,y2,y3,y1,y4,y5,y3l],[y0,y2,y3,y1,y4,y3l],y0::y9q::qa,y3N::qv,y1h::qV,y5w::q5,[y0,y2,y3,y1,y4,y5,y5x],y15::q17,y6::y15::q5,yg::y15::qq,y15::qv,y3A::qV,y10::qV]
def r_d_7_5:=[y6::yf::qV,[yf,y0,y2,yy,y3,y1n,y5],[yf,y0,y2,y3,y1n,yw,y5],y3m::yf::qq,y3m::q5,y3m::qq,y3A::q07,y0::y3n::q0,y0::y3n::q7,y0::y2::y9r::q7,[y0,y2,y3,y1,yw,y5,y5Q],y0::y9s::q0,y0::y2::y9t::q7,[y10,y0,y2,y3,y9u,y4,y5],y10::y0::q1N,y10::qe,y10::q0i,y10::qv,y9v::q5,y5R::q07,y01::yf::qq,y9w::q5,y08::yf::q0,y0X::yf::q6,y5S::q5,yK::yf::q6,[yf,y0,y2,y3,y1,yw,yi],[yf,y0,y2,y3,y1,y1N,y5],yv::y6::yf::q8,y6::yf::q07,[y6,yf,y0,y2,y3,y1,yw],[yf,y0,y2,yy,y3,y1o,y5],yf::y0::y2::y3B::qM,y5T::yf::q6,y5U::q5,y02::yf::q0,y9x::q5,yf::y0l::q0,yf::q0V,y0K::yf::y2::q16,y0M::yf::q6,yh::y0g::y2::q1R,yh::qe,yh::q0i,y3o::q5,y6::y5V::q8,y5W::q5,y5X::q5,y0::y5Y::q0,y01::q17,y01::qe,y6::y01::q2,y01::y0::y2::yy::q4,y01::y0l::qq,y3o::y01::qq,y01::y5W::qq,[y01,y0,y2,y1,y9y,y4,y5],y5X::y01::qq,y01::y0::y5Y::y2::q4,y01::q23,y6::y01::qd,y9z::q0,y0::y2::y9A::q7,y0g::y0::qA]
def r_d_7_6:=[y6::y0g::q0c,[yK,y0,y2,y3,y1,y5,y1b],y0u::q5,[yv,y6,y0,y3,y1,y4,y1b],yz::y0::q1f,yz::qP,yz::q0W,yz::yh::qB,y0::y2::y2B::y0m::q7,y0::y2::y2B::q1R,yh::y0::y2B::qH,y0::yQ::q1f,y0::yQ::y2::q1R,[y0,yQ,y2,y3,y0S,y4,y5],yh::y09::q6,yh::y0::yQ::qH,y0::y9B::q0,y43::q5,[y0,yQ,y2,y3,y1,y3c,y4,y5],y0::y9C::q0,[y0,yQ,y2,y3,y1,y9D,y5],y09::y0::yQ::q1K,y09::q5,y09::q6,y6::y0::yQ::qa,y0::yd::yQ::q7,y0::yu::yQ::q7,y0::yQ::y2::qH,y0::yQ::y3::qQ,yv::y0::yQ::q7,yh::y0l::q0,y0N::qP,y0N::q0W,y0::y2::y0m::q1R,[y0,y2,y0m,y3,y0S,y4,y5],yh::y6::y0::y2::y0m::q1,y02::y2::y0m::q7,y4f::q5,y0::yd::y2::y0m::q4,y0::y2::y0m::qH,y6::q1O,y6::y0::y2::y0m::q1,y0::y2::y9E::q7,y9F::q5,y0::y2::yy::y0m::q4,yg::y0::y2::y0m::q4,[yh,y0,y2,y3,y1,yL,y4,yi],[yh,y6,y0,y2,y3,y1,yL,y4],y10::qP,[y0,y2,y3,yL,y0Z,y4,y5],yh::y3d::qP,[yh,y0,y2,y3,yL,y4,yi],yh::y6::qP,[yh,y6,y0,y2,y3,yL,y4],[yh,y0,y2,y3,y0S,y4,yi],[yh,y6,y0,y2,y3,y0S,y4],y5B::q5,y0::yu::q1N,[y0,y2,y3,y1,y0Z,y4,yi],[y6,y0,y2,y3,y1,y0Z,y4],y5k::q5,[y0,y2,yy,y3,y1,y0Z,y5],yU::y0::q1N,y0::y9G::q0]
def r_d_7_7:=[y9H::q5,yh::y08::q0,yh::y0::qA,yh::y1C::q2,yh::y6::q0c,yh::q1l,q1l,[yh,y0,y2,y3,y1,y4,y4m],[yh,y0,y2,y3,y1,y4n,y4],[yh,y0,y2,y3,y1,y4,y3x],yh::y3y::q2,yh::y6::q0L,yh::yK::q6,yh::y6::y0::qH,yh::y1l::y2::qH,yh::y4o::y2::qH,[yh,y0,y2,y3,y1,y0L,yi],yh::y1A::q0s,yh::yv::qB,yh::y0u::q5,yh::yg::q0i,yh::y6::y0u::q2,yh::y0u::q2,y6::y0u::q2,yh::y6::y0::y1j::qa,yh::y2A::q0,y0A::y0::qC,y0j::y0A::qG,y08::y0::qC,y08::y0j::qG,y08::y1C::q5,y08::y6::q1U,y0::y2::y9I::q7,[y0,y2,y3,y1,y4,y5,y4g],y08::q0d,y08::y6::q5,y08::y6::q0q,[y0,y2,y3,y1,yJ,y4,y5,yH],yA::y0::y2::y3::y1::q18,y0::yd::yn::y3::y1::q18,y6::y0::yd::y3::y1::q18,y0::y0U::qC,y0X::y0::qC,y0::y2D::qC,[y0,y2,y3,yJ,y4,y5,yH],yA::y0::qC,y1C::y0::qC,y0::yd::yn::y3::q18,y6::y0::yd::qC,y6::y0::yd::y3::q18,y0::yd::y2::y3::y3e::q18,[y0j,y0,y2,y3,y4,y5,yH],yA::y0j::qG,[y0j,y0,yd,yn,y3,y4,y5],[y6,y0j,y0,yd,y3,y4,y5],y0X::y0::y0U::q1K,y9J::q5,[y0,y0U,y2,y3,y9K,y4,y5],[y0,y2,y3,y1,y4,y5,y9L],y5D::q5,y0::y0U::yn::q7,y6::y0::y0U::q7,y0::y0U::y2::q16,y5l::q5]
def r_d_7_8:=[[y0,y2,y3,y1,y4,y5,y5E],y9M::q5,y0X::q0d,y6::y0X::q0q,yU::y0X::q6,y2i::yd::q0,y2y::y0::yd::q1K,y0::y2D::qA,y6::y0::y2D::yd::q1,y2i::q5,y2i::q0,y2y::q6,yA::y0::qA,[y0,yd,yn,y3,y1,y4,yH],[y0,yd,y2,y1,yj,y4,y5,yH],y0::yd::y2::q0F,y45::q5,y0::yn::qA,y0::yn::y3::q0E,yv::y0::qA,y6::y0::y3::q0E,[y0,y2,y1,yj,y4,y5,yH],[y0,y2,y0h,y3,y1,y4,yH],yg::y0::qA,y3f::y0::y2::y3::q0E,[y0,y2,y3,y1,yw,y4,yH],yU::y0::qA,[y0,y2,y3,y1,y0d,y4,y5],[y0,y2,y3,y1,y0d,y5,yH],y0::y2::q0F,[y9N,y0,y2,y3,y1,y5,yH],yA::y1C::q2,yA::y6::q0c,yA::y0::yd::y2::qK,y5F::q5,yA::y0::yP::q7,[yA,y0,y2,y3,y1,y2v,y4,y5],[yA,y0,y2,y3,y2v,y4,y5],[yA,y0,y2,y3,y5G,y4,y5],[y0,y2,y3,y1,y5H,y4,y5],yA::q0d,yA::qe,yA::q0i,yA::y6::q0q,yA::qB,yA::y0::y2::qK,y1C::y0::yd::yn::q1,y9O::q5,yg::y1C::q2,yK::y0::yd::q1K,y6::y0::yd::yn::q1,y0f::y0::yd::yn::q4,[y0,yd,yn,y3,y1,y1z,y5],yK::y0::yd::yn::qM,y0::yd::yn::qK,yv::y6::q0c,y6::y1k::q1U,y6::y0::yd::y3::y18::q4,y6::y0::y3::y18::q4,y6::y0::yd::qK,y6::y0::yd::y0h::q1,yg::y6::q0c,[y6,y0,yd,y3,y1,yw,y4],yU::y6::q0c]
def r_d_7_9:=[y1a::y0::yd::y2::q1p,y02::yd::q0,y0::yd::y4i::q7,y4j::q1U,y0::yd::y2f::q0,y0::y2f::q0,[y0,y2,y3,y1,y4,y9P,y5],y5I::q5,y0M::q17,y0::yd::y3w::q7,yg::y0::y2::y0w::q1p,y0::y2::y3::y4k::q1p,yg::q1m,q1m,[yg,y0,y2,y3,y1,y4,y4m],[yg,y0,y2,y3,y1,y4n,y4],y0::y2::y5Z::q7,y0::y2::y5Z::q4,y60::q5,y60::q0,y5m::q5,y5n::q5,y5o::q5,[yg,y0,y2,y3,y1,y4,y3x],y0::y2::y5p::q7,y3j::qB,y9Q::q5,y0::y9R::q0,yg::y3y::q2,yg::y6::q0L,[y6,y0,yu,y3,y1,yw],y0::y9S::q0,y0::yu::yP::q7,[y0,yu,y2,y3,y1,y0Y,y5],yK::y0::y2::y61::qM,y0e::y0f::q5,y0e::q0T,y0e::yK::q6,y0e::q0i,y0e::y0::y2::y62::q7,y0::y2::y62::q7,[y0e,y0,y2,y3,y1,y9T,y4,y5],y0::y2::y9U::q7,y0e::qe,yv::qB,[yK,y0,y2,y3,y63,y1,y5],y0f::q0T,y0f::yK::q6,y0f::q0i,y0f::y64::q5,y64::q5,[y0f,y0,y2,y3,y1,y9V,y4,y5],y65::q5,y0::y2::y9W::q7,y0f::qe,y0f::y0::y2::qK,yK::y6::q3,yK::q07,y5S::yK::q6,y65::yK::q6,yK::q0s,[yK,y0,y2,y3,y1,yj,y5],[yK,y0,y2,y3,y1,y5,y1c],yg::yK::q6]
def r_d_7_10:=[yg::q0i,y1y::q2,y1y::q0q,y9X::q5,y0t::q5,y1l::y0::y2::y1m::q7,y1l::q0X,y1A::y1l::q6,y4o::q0X,yg::y6::y0::qH,[yg,y0,y2,y1,yj,y4,yi],y3C::qe,[y0,y2,y3,y1,y9Y,y4,y5],y11::qe,[y0,y2,yy,y3,y1,yw,yi],y02::qe,y02::y2::qH,yg::qe,y0::yP::y3::qQ,y0l::qe,yg::y0::y2C::qH,yg::y0::yP::qH,y0::yP::y2::qH,[yg,y0,y2,y3,y1,yM,y4,yi],[yg,y0,y2,y3,yM,y4,yi],[yg,y0,y2,y3,y0T,y4,yi],[y0,y2,y3,y1,y0Y,y4,yi],[yg,y0,y2,y1m,y1,y4,yi],yg::y4p::q23,[yg,y0,y2,y3,y1,y0L,yi],yg::y1A::q0s,[y0,y2,y1m,y3,y1,y0L,y5],y1A::y0::y2::y1m::qM,y4p::q0X,y0K::qe,y0M::qe,yz::yv::qB,y3r::q5,y3r::qq,y6::y66::q8,yv::y0::yP::q7,yA::yv::qB,y3s::q5,y3s::q0,y6::y0::y67::q1,y39::q5,[y6,y0,y3,y1,y1N,y4],y3a::q5,[y0,y2,yy,y3,y1,y1N,y5],[yv,y6,y0,y3,y1,y4,y1c],yv::yg::qB,yv::y1y::q8,y6::y1y::q8,yv::y6::y0::y68::q1,yv::y6::y1k::q8,yv::y6::y0::y3::y69::qu,yv::y6::y0::y1j::q1,yv::y6::y0::y3::qU,yv::y6::y0::yy::q1,y1k::y0::y1j::q0,y6::y9Z::q5,[y6,y1k,y0,y2,y3,ya0,y4,y5],yg::y6::y1k::q2,ya1::y6::q5]
def r_d_7_11:=[[y6,y0,y1j,y2,y3,ya2,y4,y5],y0::ya3::q0,yg::y6::q1e,y3C::q0i,y2A::y6::q5,y6::y0::y2::yy::q0w,y11::q0i,[y6,y0,y2,yy,y3,y1,yw],y02::q0i,y02::y6::qa,y6a::qB,yg::y0t::q5,y6::y0l::q5,yg::y6::qF,yg::y6::y0t::q2,yg::y0t::q2,y6::y0t::q2,yg::y6::y0l::q2,y6::y0l::q2,yA::yg::qB,y6::y0::yP::qa,[yg,y6,y0,y2,y3,y1,yM,y4],yg::y6::q2e,[yg,y6,y0,y2,y3,y0T,y4],[y6,y0,y2,y3,y1,y0Y,y4],y0K::q0i,y3k::qB,y0M::q0i,yA::yg::y0::y2::qK,yg::y0::yP::y2::qK,y0::yP::y2::qK,yg::y1a::y0::y2::q1p,y0::y2::y4l::y3::q1p,y3C::y0::ya4::q0,y1h::y0::y2::q0w,y0::y5J::q0,[y0,y2,y3,y1,y4,y5,y5K],y2A::qv,y0::y0U::y2::q0w,ya5::q5,[y0,y2,y3,y1,y4,y5,y3t],[y0,y2,y3,y1,y4,y3t],y0::y2::y3::ya6::qu,y6b::qv,y0::y2::y3B::q0w,y11::y0::y2::q0w,[y0,y2,yy,y3,y1o,yw,y5],y3u::qO,y3u::q5,y3u::q0,ya7::q5,y0::y3v::q0,y0::y3v::q7,[y0,y2,y3,y1,yw,y5,y6c],ya8::q5,y0::ya9::q0,[y11,y0,y2,y3,yaa,y4,y5],y11::q0V,y11::qv,yab::q5,y02::qO,y0K::q07,[y0M,y0,y2,yy,y1,yw,y5],y0::y6d::q0]
def r_d_7_12:=[y0::y2::y3::y6e::q4,y3i::y02::q0,y02::y6d::q0,[y02,y2,y3,y1,yac,y4,y5],y5U::y02::q0,y02::y2::y3::y6e::q4,[yg,y0,y2,y0h,yM,y4,y5],yad::qq,y0N::qF,y0N::q0k,y0l::y0::y2::y2C::q7,y0l::qF,y0l::q0k,y4h::q5,yae::q5,yA::y0::q1g,yA::qF,yA::q0k,[y0,y2,y2C,y3,yM,y4,y5],y0::yP::q1g,[y0,yP,y2,y3,yM,y4,y5],[y0,yP,y2,y3,y0T,y4,y5],yg::y0a::q6,y47::q5,[y0,yP,y2,y3,y1,y3g,y4,y5],[y0,yP,y2,y3,y1,yaf,y5],y0a::y0::yP::q1K,y0a::q5,y0a::q6,y11::qF,[y0,y2,y3,yM,y0Y,y4,y5],yg::y3h::qF,y5s::q5,y5L::q5,yU::q0V,y0K::y0M::q5,y0::yag::q0,y0K::y0::y2::y6f::q7,y0::y2::y6f::q7,y0M::y6g::q5,y6g::q5,y0::yah::q0,y6h::q5,y6h::qq,y5u::q5,y5v::q5,y6i::q5,y6i::q0]
def r_d_7:=(((r_d_7_0++(r_d_7_1++r_d_7_2))++(r_d_7_3++(r_d_7_4++r_d_7_5)))++((r_d_7_6++(r_d_7_7++r_d_7_8))++((r_d_7_9++r_d_7_10)++(r_d_7_11++r_d_7_12))))
def r_x_7:=t16 r_d_7
def r_d_8_0:=[y0A::q11,y0A::q5,y03::q11,y03::q5,y8::y0::y2::q1j,y8::qw,yF::y8::qG,y0G::q11,y0G::q5,yS::q11,yS::q5,y2z::q11,y2z::q5,y8::y0::y2::q0j,y0::y2::q0j,yz::q11,yz::q5,y1B::q11,y1B::q5,y8::qb,y8::qp,y8::yf::q5,y8::y0g::q5,yh::q11,y8::qE,y8::q08,y0q::q11,y8::q1h,y8::q03,y8::q0d,y8::qm,yv::q11,y6::q11,y6::y8::q0q,y8::y0::qO,y8::q04,yg::q11,y8::q09,y1a::q11,y8::qx,yU::q11,yai::q5,y0::y2::yaj::q7,yak::q5,y1h::q5,yal::q5,y0N::q5,yp::q1h,yp::q03,yp::qm,yv::yp::q5,y6::yp::q5,yp::qx,yU::yp::q5,yf::qb,yh::qb,y0::yd::qk,y1D::q5,y0::yu::qb,y0::yn::qb,y0::y2::q1T,yv::y0::qb,y6::y0::qb,y0::y2::yy::qW]
def r_d_8_1:=[yg::y0::qk,yB::q5,y0::y2::y3::yam::q4,y19::q5,y0::q1M,yU::y0::qb,yh::qp,[y0,y2,y3,yt,y0w,y4,y5],yan::q5,y0::yn::qp,[y0,y2,y3,y1,yt,y4,y5,yi],yv::y0::qp,y6::y0::qp,y1a::y0::q0v,[y0,y2,y3,y1,yao,y4,y5],y3z::q5,y0G::yf::q5,y3N::q5,y1h::yf::q5,y15::q5,yf::qV,y3A::yf::q5,y3A::q5,[y0,y2,y3,y1,y4,y5,y5Q],y10::yf::q5,y10::q5,y5R::q5,yf::y0g::q5,yh::yf::q5,yf::qE,yf::q03,yf::qm,yv::yf::q5,y6::yf::q5,yf::q07,yf::q04,yg::yf::q5,yf::qv,yh::y0g::q5,yh::y0g::q0,yh::q5,y5V::q5,y0g::y0::y2::y5z::q4,y01::y0g::q5,y01::y0g::qq,y01::q5,y01::qq,y5y::q5,y0g::qL,y0g::qE,y0g::qe,y6::y0g::q2,y0g::y0::qO,yg::y0g::q5,y0::yu::qL,y0::yn::qL,[y0,y2,y3,y1,y4,y5,y1b,yi],yv::y0::qL,y6::y0::qL,y6j::q5,y6j::q0q,yap::q5,[y0,y2,y3,y1,yw,y4,y5,y1b],yU::y0::qL]
def r_d_8_2:=[y0g::q5,yz::yh::q5,yh::y0::y2::y2B::q7,yh::y0::yQ::q0,y0::yQ::q0,y0N::yh::q5,yh::q1O,q1O,yh::y0::q1f,yh::qP,yh::q0W,y10::yh::q5,yh::q1n,q1n,yh::y6k::q0,yh::qE,yh::q08,yh::y0q::q5,yh::q1h,yh::q03,yh::qm,yh::qe,yh::yv::q5,yh::y6::q5,yh::q0i,yh::y0::qO,yh::q04,yh::yg::q5,yh::q09,yh::y1a::q5,yh::qx,yh::yU::q5,y0::y2::yaq::q7,[y0,y2,y3,y1,yar,y4,y5],y0A::qE,y08::qE,y08::q5,y0::yd::y2::y3::y1::q18,y0::yd::qC,[y0j,y0,yd,y2,y3,y4,y5],y0::y0U::yd::q0,y0::y0U::q0,y0X::qE,y0X::q5,y0::y2D::yd::q0,y0::y2D::q0,y0::yd::y2::y3::q0E,y0::y2::y3::q0E,yA::qE,yA::q5,y1C::qE,y1C::q5,[y0,yd,y2,y3,y1,y0w,y4,y5],y0q::qE,y0::yd::yu::q0,y0::yd::yn::q0,y0::yd::yn::q7,y0::yd::y2::y3::qQ,yv::qE,y6::qE,y6::q1U,y0::yd::y2::qK,y0::yd::qO,y0::yd::y2::y0h::q7]
def r_d_8_3:=[yg::qE,[y0,yd,y2,y3,y1,y4,y5,y2E],y1a::qE,[y0,yd,y2,y3,y1,yw,y4,y5],yU::qE,yas::q5,y0::y2::y3::yat::q4,yau::q5,y0::y2::y3::y0w::q1p,yg::q08,[y0,y2,y3,y1,y4k,y4,y5],[y0,y2,y3,y1,y4,y5,yav],yaw::q5,[y0,y2,y3,y1,y4,y5,y4m],[y0,y2,y3,y1,y4n,y4,y5],yg::y0q::q5,y0G::q1h,y2N::q5,y0::y0U::yu::q0,y33::q5,y0::y5P::q0,[y0,y2,y3,y1,y4,y5,y3x],y3j::q5,y3y::q5,y0::yu::yn::q7,y6::y0::yu::q7,y0::yu::qY,yg::q1h,y0::yu::y2::q16,y0::yn::y2::y61::q7,y0e::q03,y0e::q5,yv::q0d,yv::q5,y0::yn::y2::y3::y63::q4,y0f::q03,y0f::q5,[y0,y2,y3,y1,yax,y4,y5],[y0,yn,y2,y3,y1,y1z,y5],yK::y0::yn::q1K,yK::q5,yK::q6,y6::y0::yn::qa,y6::q5,y0::yn::y2::qH,y0::yn::y3::qQ,y0::yn::y2::y3::qK,y0::yn::qO,y0::yn::qY,yg::q03,y1l::qm,y4o::qm,yv::qe,y6::y0::y3::qQ,[y0,y2,y3,y1,yj,y4,y5,yi],y0::y2::yy::y3::qQ,y0::y2::y0h::qH,[y0,y2,y3,y1,y4,y5,yi,y1c],yg::qm,yg::qe,y0::y2::y1m::y3::qQ,y4p::qm,yay::q5,[y0,y2,y3,y1,yw,y4,yi]]
def r_d_8_4:=[yU::qe,[y0,y2,y3,y1,y0L,y5,yi],[y1A,y0,y2,y3,y1,y5,yi],yz::yv::q5,y66::q5,q03,yA::yv::q5,y0::y2::y67::q7,[y0,y2,y3,y1,yaz,y4,y5],[y0,y2,y3,y1,y1N,y4,y5],qm,yv::q0i,yv::y6::q0q,yv::qB,yv::q2g,yv::y0::qO,yv::y0::qY,yv::yg::q5,y6::y0::y68::q0,y6::y1k::q5,y6::y0::y2::y3::y69::q4,y6::y0::y1j::q0,[y0,y2,y3,y1,yaA,y4,y5],y6::q2g,y6::y0::qO,y6::y0::y2::y0h::q1,y6::y0::qY,yg::y6::q5,yg::q0i,[y6,y0,y2,y3,y1,yw,y4],yU::q0i,y1T::q5,yg::y0::y2::qK,y1a::y0::y2::y3::q1p,[y0,y2,y3,y1,yaB,y4,y5],y3C::q5,y1h::y0::qO,y2A::q5,y0::y0U::qO,y6b::q5,y0::y2::yy::q0w,y0::y2::y3B::yy::q7,y0::y2::y3B::q7,[y0,y2,y3,y1,y4,y5,y6c],y11::y0::qO,y11::q5,y5T::q5,y0::y2::yy::y0h::q7,yg::y0::qO,y0::y2::yy::q16,y2::y0h::y3::y5O::q4,y02::q04,y02::q5,y02::y2::y0h::q7,y02::q0,y6a::q5,yg::q04,yg::y0::y2::y0h::q4,yg::q5,y5M::q5,[y0,y2,y0h,y1,y4,y5,y1c],y6l::q5,y6l::q0q,yaC::q5]
def r_d_8_5:=[[y0,y2,y3,y1,yw,y4,y5,y1c],yU::y0::qY,y0N::yg::q5,yg::y0l::q5,y0l::q5,yA::yg::q5,yg::y0::y2::y2C::q7,yg::y0::yP::q0,y0::yP::q0,q04,yg::y0::q1g,yg::qF,yg::q0k,y11::yg::q5,yg::q1o,q1o,yg::y6m::qq,yg::q09,yg::y1a::q5,yg::qx,yg::yU::q5,y0::y2::yaD::q7,[y0,y2,y3,y1,yaE,y4,y5],y0::y4i::q0,y4j::q5,y0::y2::y4l::q7,y0::yaF::q0,[y0,y2,y3,y1,yw,y4,yaG,y5],y0K::qx,y0K::q5,y3k::q5,[y0,y2,y3,y1,yw,y4,yaH,y5],y0M::qx,y0M::q5,yU::qv,y10::yU::q5,yaI::q5,y0::y3w::q0,y11::yU::q5,y0::y2::yaJ::q7]
def r_d_8:=((r_d_8_0++(r_d_8_1++r_d_8_2))++(r_d_8_3++(r_d_8_4++r_d_8_5)))
def r_x_8:=t16 r_d_8
def r_d_9:=[q11,y0::y2::ya::q7,yp::q5,y0::qb,y0::qp,yf::q5,y0g::q5,y0::qL,yh::q5,y6k::q5,qE,y0::y2::y3::y0E::q4,q08,y0q::q5,q1h,q03,qm,yv::q5,y6::q5,q2g,y0::qO,q04,y0::qY,yg::q5,y6m::q5,q09,y1a::q5,qx,yU::q5]
def r_x_9:=t16 r_d_9
def r_d_10:=[q5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r_L:Lw true r_R r_T 11:=by
  have z:∀ s∈r_Z,SP true r_R r_T s:=zS 0 r_B s0_B s0_L (zE 0 2 r_B s15_B s15_L (zS 18 r_B s16_B s16_L (zS 32 r_B s2_B s2_L (zS 32 r_B s2_B s2_L (zS 5 r_B s4_B s4_L (zE 0 3 r_B s19_B s19_L (zS 2 r_B s7_B s7_L (zE 0 1 r_B s27_B s27_L (zS 16 r_B s18_B s18_L (zE 1 4 r_B s29_B s29_L (zS 13 r_B s1_B s1_L (zS 0 r_B s0_B s0_L (zE 1 2 r_B s27_B s27_L (zE 2 4 r_B s30_B s30_L (zE 2 3 r_B s19_B s19_L (zE 3 4 r_B s31_B s31_L (zS 25 r_B s1_B s1_L (zS 20 r_B s1_B s1_L (zS 16 r_B s7_B s7_L (zE 0 4 r_B s30_B s30_L (zE 3 5 r_B s32_B s32_L (zE 0 5 r_B s34_B s34_L (zS 5 r_B s3_B s3_L (zE 2 5 r_B s34_B s34_L (zE 1 3 r_B s36_B s36_L (zN))))))))))))))))))))))))))
  have tp:TP true r_R r_T r_t:=mTP2 z
  have c:=mDC2 r_B tp 416 2097151 43 21 2097152 (oL [4398048608257,35184388866056,281475110928448,0x8000040000200,0x40000200001000,0x200001000008000,549756076032,4398048608257,35184388866056,281475110928448,0x8000040000200,0x40000200001000,0x200001000008000,549756076032,4398048608257]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) r_PM r_QM r_C16 r_K16
  have l4:=lSF2 r_d_4 0 [] (dH r_P 1 1 [0]) c (LN0 true r_T 3)
  have n4:2=r_d_4.length:=rfl
  have l5_0:=lSF2 r_d_5_0 2 r_x_4 (dH r_P 51 91 [0xf280300330e0fd0030e2f280c00e1c0fd0030c0fd003fd003010e01fd003144fd003040e240e0331300b00b0b0]) c l4 n4
  have l5_1:=lSF2 r_d_5_1 2 r_x_4 (dH r_P 4 6 [45280]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:76=r_d_5.length:=by decide +kernel
  have l6_0:=lSF2 r_d_6_0 76 r_x_5 (dH r_P 394 53 [0x40fd00800b1401b100f6f040e3c00c000b44b40fd00b10340440e111b443c00e3b14010f080e240e364fd00d4b121f294b40e94300fa10e1fd00d30e04fa140f,0x2a030e050e1f293fd0110e1d20d200404fa20e030400430e3c24c20c20e140505040e1545050e040e1b140102030e4200f0942020030e5c240e24001001cafd0,0x160ca0011f094310e4ca0e010ca0010cab5020e040e1fa340e010120e330e154010e0120e130e354040402030e5b4420e0b4f70fd00dc2020f1d040e1f7040e2,0xb80e2101b8fa40b8010e01040010b8f510b86fa4f52f160e01040010b1f160b1fd01bf1eb1c2c2f1e33c2c2b1b144f71c233b1b10e01010100540e0100202020,0x204005512201f28544100c240e010011c24410e4101f1ef710221]) c l5 n5
  have l6_1:=lSF2 r_d_6_1 76 r_x_5 (dH r_P 493 49 [0xf705f29500f2a5302b4b40b40e0c00c00040b4fd01c0e35f294b430f1f030e050e1f29305040e050e15450502020e0f09404040e4fd1ad00c00e0b40e1b400f2,0x800b4f530b4fa5f53f725b4b4f2955b4f09f0933b4b4443e0f1f50202040e0f3b00f724004e0300f730fd01e20fd1adf28556fd01f110f74c0003fd02000f3c0,0xc00e060e1f740060e16f2006fd021f53f200e0c60e110e11fd016fd0160fd016fd0160010e0c10e210e0c0c0c1fa50c10e0b20e210e3b2f3d0b2fa5f3dfa4f2,0x335f543e0bfbf3bf20e330e1640e1110020030e35420f3e0f74002030e5b440320e6f08f3cf3e040e6406002030e55420e440e0c5030f540e1c240140fd0270,0xf21400f210fd02900140fd02a00f10400f100fd02c001fd02d30040fd02e00c5400c50e0fd02f0e0fd0300e0ca0e0ca001001cac40e0c30e210e1c3f010c3f0,0x10010e0ba0e110e0bac80ba00cbcb0e7cb1e60e0b20010e0b2f0a0b20e0c50e2410c5f3f0e0b20e210e3b2f2b0b2fd038f3f6f2b1b61fa6b611b61e1fa6131fd,0x3afa611fd03b10e040010e0baf0c0ba0e2ba0e110bac70ba]) c l5 n5
  have l6_2:=lSF2 r_d_6_2 76 r_x_5 (dH r_P 249 3 [0x1101b8110e01e0b8f0d1b81e0f2210c010161100f551161e16f4016fa5f2bf0df40fd03e60e0f22001f53fd03ff40fd0110e07700119f41197911f759197911,0x90e31144cafd0164ca0011001044b8f514b8f0df766f770e31144b1f774b14f780c0c0044b44e1b440e1b4f2c4b4fa5f2cfd01f6c0144f554c031fd043fd021f,0x40f2c0e23030e2403003004030f56304f560e0300900fd0380c0030030e030c00e0fd03803030e0930e4300903030fd0440031130cb11041031e0410fd03e611,3073]) c l5 n5
  have l6_3:=lSF2 r_d_6_3 76 r_x_5 (dH r_P 238 7 [0x31103303010e5411413310f7900f790fd1c940fd1ca030fd1c9030fd1ca4003fd045fd046f573fd047fd030fd04830cd030e443030c030303f585f53f2cfd04,0xa040f58579c09f3cf230e04f230040fd03ff2cf20100110090e0903003090e39f56944cbcb0049494e1cb4404e00440e3114f0ab2f0a4b2004c50e11149c5fd1,0xd0fd038f3dfd1d0600b604b600114f230e3114f0cbaf0c4bacb11f0911330e0f7a5f295fd04bc2f7af117f11c2c5c2f42c233c5c2e0c5c5443e073e077533f43,5255395]) c l5 n5
  have l6_4:=lSF2 r_d_6_4 76 r_x_5 (dH r_P 387 2 [0xc2400c200100dd400dd00100c2c2002c20e11030e7d900100d9400c2400c200120030e5c240e1331b6153313e01320040e3c00b4040e0c50e110120e140e12,0xe140e1c005040c90e6c2400310f294b41f44331e051e1f29315141e051e15451510f445102141e0f5911f7a4302fd04b4c2021311fd04b3e09fa7194113fa7c,0x21e0c241c2c2100c5400f1100c240e1c540e1100400c2c200f4202210100c240102112391591001030e3b49fd1d80e040e0690e3141133131901030e3f09f092,0x400fa840e14001b10401f5a01101100416100f5af22fd1d80f5513f4310e1c2400121e023300110011542020e3100400c2c2001e30914140b410e1fd0500b1,33]) c l5 n5
  have l6_5:=lSF2 r_d_6_5 76 r_x_5 (dH r_P 420 110 [0xfd0510b40e590b00f5b90e11fd0500e0f5b10f7b090e050090fd05100b0010900b00c99c90c9090010505090e15e0050904001b1002040e4240fd05202020044,0xe4c90e24141fd05210e220e040040fa90e1101049020e450010e0120e1490e250010102040e3c00b4020e0b4020f7c90e2f450f45fd050c90140e1150e02020,0x20290e05012204f28510040e11c90e04141c910e1fd01bf5cb1c9c9f5cb1b1b0b0c9c900fd1dfc9b0b0b1b10e0101f5c02fd1df2100f7b5302f455fd0515b44b,0x440e0440c00e0440e0b4fd054b45faa0b400f7d040e050040faa005040e0500405450502020400404fd0520e43f7d502020e2fd1e140f7e0e24400f7f0fd0562,0xf78f2855f7e5b4b4faa55b4fd052fd052b0b0b4b400b0b000200490e250e120046020e460e22040e3905020020e1b0bfbf05fabb0e1bf]) c l5 n5
  have l6_6:=lSF2 r_d_6_6 76 r_x_5 (dH r_P 488 24 [0x30fab40e11c90b07e0b0e050b0fac3fac0e040e0c90200440e2fad040e0c50310e240e0c50f2d02112020e2fae40f2d0014001c90020e02040e34050e120e040,0x20054200b430040e2c0f2800b40b40e22303b434323203300c00405050e14b44b403300330e120e2240502c00e33b4340c0f2804b44b40330f282c030c0f2804,0x54503300b430323203300b40b40e2330240e324f79454004220040e120fd1c900250e0200440040e3c90e0f2d5faa505040e33001003020e55410b0030200202,0xe3100490e0c90e440040e1b40b400faf50faa0b40faf040e050040faa005040e050040545050e0100490e0c900400b001040e190fd0520fd058c9f247f24c9c,0x5c9f5dc9c5c5b0b0c5c5c9c900b0b040e0c90c900140e0de0de00190e0c902c90e040e040e1da00140da040e0c90c900100c240e1c240e2b6050e010e0b002fd,0x580c500400f2e00fd058001]) c l5 n5
  have l6_7:=lSF2 r_d_6_7 76 r_x_5 (dH r_P 26 38 [0x400f2eb0c9040c9400c90f2440e0c5002f5d21]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3)) (LNa (LNa l6_4 l6_5) (LNa l6_6 l6_7)))
  have n6:453=r_d_6.length:=by decide +kernel
  have l7_0:=lSF2 r_d_7_0 453 r_x_6 (dH r_P 1543 109 [0x60480070040e3108401040e27d30e24030040fb000740470707d34d30f250040e640440fb10e0440640800740e5100180040e2750e210140fb000740170707,0xd34d30f250040e610140fb10e01040e37700550e010340fb200c640e01c60f2500103040e67050e010340fd06100ca4040e01ca0e01041fd06211b8441411301,0x10163031b810e010351170e01f6f303120e040e37700550e2140fb300c140e01f08c10040060e610040fd06400b240e01b20b8d1500f1700fa1100141e30101,0xf0841f17c0c06441610e37004d20e47070e24030e140d2d20e0f2a0700400d30500b500450e8405d3fd067d30f5e0e040e1fa200400403343140e064421f2afa,0x20040e0400420e57700550e010300ca4040104030e67050e010300c640e0100f5e001e0c14311411f701f1d01303160e0103511703030e1400420e360e177005,0x50e020e0fa40100b84010e0420e310e040b2fd0690e210010063060336f70310e0616100311421e3f1d1e1416fd06a61e00101f520e040e120070e44084040e2,0x10e11070010020e240e61040070e13840e01f52fd06b45d25447212113f16b507055f4645f1ed25fd06d4535f1efd06e46324030e4b5b50e04030e1a30e04a00,0x403040e630a0e04030e1a3040e040e0a4004fb40e270e0f1f0fb4fb40e0a0e0f72030033f3b4fd06b34e133040404d230340e0407f734a4430e04f743034a0e0,0x30e4550e240e1f4630e04f3c34340330043034340330e0340e1340e3fb00e07d20b500f3b0e3f200407004077070300d20e250e040040e2fd06d30e04fd07150,0x300f3d4e000334f2a45440404f3cf204fd06e34400f5440e0a035f733743f5470a0545e04455445f3e4e4040404d940540e04070e04fb54044b50e05fb4040e,0x84545050e34f3fb50b50b5e00e2fb10e0d300f3e0e3f2b0400400b5505450500400d90e440040e5454e00054545e04454e0fa2440404f3ff2b4e00e3600a0010,0x40e310e0a40100b100420e47050e21030040c6f5e0e210010f5e001030e4b550e010300a30e01a001e0f2f441413321010101d930310e0101215117010101f80,0x30310e030e57700550e0100fd07440e21f0d20010e1fb20e0c60e110e31040010b5b50b5b50010300d90e610e1fd07540e012001211200331e30101f0d11fa34,0x41002101f2201030e5f800e010e1c240e41f22c20210100b160040e47050e2103ca0f5500caf250ca01ca0e011fd074433141121f400130312010151170e0303,0xe03040e360e270500f800100f2f4010e3f550ca0010e310400f750010cab50ca10040e310e0fd0754040e010010212100341e3f401e1fa341441e00e0101f76,0x40e160e37001004040f7500ca40e010e110ca0e020e040e4100a0e1300a40e01f76210e430e15f1f00550e31f77003240e0540e04f78]) c l6 n6
  have l7_1:=lSF2 r_d_7_1 453 r_x_6 (dH r_P 1505 1 [0xe230e55f720055001f2c003240e2540e04f56040e3f770e3f2c04f790e040460620e0cd04cd0e1f780e3f56030e5540b1040e45050e21030b240e55050e2103,0xb2040e25050e2103033045450330311303030e23203203303113030303030e6303030303300c540454531130e2303032032050501033113040e61600f5740e0,0x1cd0114f3bf3e0e060060b5fd06b5f57f816657f58b5040e240e1f8140e04f2304040e5f16f7400c2fb50e210440e2f5840e041b801010160114110101fd1cf0,0x1f5101b8f7a1b8b81b810e01f110100335e16b86b15b8b85b8e0443e15e0f425b85e0f2ff2ff43f44f2ff2f5f57110e0440f59004e034334e0140110e0110e01,0xe0611b841141e061e0040400550e5fa70fd1d8f5a0e020211544143212121f5b0e01f7b010e240e61600540e0120121616115441431e5f7c1e1cd0040f450055,0xe210e210e010e040ea1640fd1cf00b840e01b80e11010b106400b80f5100b8fd0760e210e07050e2103b80105f42711f5cf2f005404040e410e1510e010e012,0x40e81200f2f40e2120510e0100f2f404300440e710e67500220e11030101e0f434414114010101f801021f7c0e0101c211f5c001120e0b1400b1f114fd00804,0xb1f444fd00db1044041140e22020e2f7b102f7c0b10b10e21010fd1dfc2021120101e2f8011f2f441413321e021d93131e4f0911f2f1104f79030e740cd40e05,0x4b2755f465f575f7d0fd1e1f230e0420e3f7e0040e3f1ef3c005f3f0e3f7d4040060e4100f7f40e21cd0b104020e040c1fd0770e61fab0e07050e21030010e05,0x5f46453fac030e4550e2100f4630e01f2d040e4570e2100540e01fae5050e0fd07440340040e61faf0e4750e110310e2fb30e0c10e210e21f240c00010c1f5d0,0xc1f7f5c1c15f465e2fd074fd074f575335e1f2ec1c1443e1030060e4100540e01cd030e616005401cd0102f5a030e5100b440e05f290e22020e112f5b331e500,0x1c0544114010121120101fd1ecfd1edfd1ee4220f080e0fab0facf2d05fae0f0d0e0faf4b4b440b4b40252502200b4f24c0c004b4f2e4f29b404400b40b40e22,0x201064040e040e130e9540e04040e55700550e210340600344330e144001416646404040e9304060e060e1fd0640e0b20e210e66040040b2fd1ef0b210660060,0xb5b860f170f17630e0fd1f0b86fb60041f17c01fd0206f20f2b110101f24c0c0440404fb76fd1f46e10e3fb20e080e3f7510e34080e140b5b50b5b500400fb30,0xe3fd1f7080e240e080e21fd1cf0e24fb78fd1f808b57336c06e1fd0787fd078fa577b5e0f7af5dfd0787fd1effd1f466b5b57fd1f86565b1b2b2fd06d5e0fd07,0x5fd075f815e76b2b2443e15b8335566fd06e556fa3fa355f7d5f2e6e1443e1665fa33fd1f9fd1fa3e2b63e1bf3b6b6553e3b6b63b60e430e15fd07900550e31f,0x59003240e0540e04fd1fb246464064e00404cd33464e30440fd1fb0064644fd1fc10cd1044004400fd1fd4e064e01144116464e01661fd07a50064f17fd07b50,0]) c l6 n6
  have l7_2:=lSF2 r_d_7_2 453 r_x_6 (dH r_P 1501 35 [0xe430e55fb80055001fa7003240e254020e04f822040030e1cd0e540cd00550e3f820040e0540e64cd0300d90e620090e2550e020e2300f260e410040e254050,0x4f820200cd0e4420e120030e35fb900550e35403f3d52f7e42604e12243fd1f0fd00b552fd1fd11fd1ff1fba2121f7e1cd2f83221e0064fb6fd07b50e0206060,0x30e1fbb0e540fd20200650e2fd20300f080e24fd2040e3f830040e1f520e140fb7006460202020030e5fbc00f220e1540040f30040e4200f0d0e040e1200203,0xe5f7600fa34204020040e040e0740e910e148070040e2b106300550e220e14005050e2103030e55700550e3100360e1540e04fbb040230040e2540e55fbd005,0x50e31f4500320e04fd20204030e77700550e2103040e52007700550e020e0f5f001600340e0b200420ea10040e040e0740e04fd20480040060e810040e040fd1,0xf700b240e24b20040060e250e11040e2540424e103311457441e17454375002fd1f94b13303300b1b100415e1f470fd08132320310377bf5fd1fa5522bf54400,0x54040430e540e4550e0f800e1400103030e55700550e31003200540e04fbc4020040e2540e25fd0820e430e04f300e030060e810040e2fd07540e24200403040,0xe47050e36001fd20a00320490fd08300f0290e3f020dc00dc040e4750e010140fbe00740070700141fd08711f034414113fd089101fd20b30312f0310e0103fd,0x8915117010101630310e040e57700550e0140f0100c340e1c30f040010fd20c300dc13d1500f8410e040e560e010040fd08c00ba40e1ba070dc1010460e6140,0x800740080034004b20fd08d00b290e47050e020e0fd20d00160030e2100b20040e160e2140800840070040e4750e2140f4800b6400b60040e47b60e2140f3100,0xf04400f040f04040fd09000ba40340040e5ba0e5750e110310040ea1640fd09100b8401b8001b213d15f18100fd20e0600f080e5100460f1800690e160040e47,0x50e210340f0a00b2400b20e340e4c505010340fd09300c5400c500fd20f00f080e12040e2b430040e0b40b40e140fd09400b44b40b113d1500f850040e47050,0xe210340f0c00ba400ba0e2f010e0c30e210e440010c3c70c3c700100fb20e280e110e180e3fbf10e11c4c40c4c4001b30600b51f840110f84030e0f010e280e3,0xf86010e080e110e2c8c80c8c80010e1fd08c0e0ba0e160e010e640e110bab300ba0fc070b51011091e061600b2f87f8861c7116110e3f0a0b20e1fc10160e1fc,0x20e0b20e010e0b200b20b2fc30b21e2617fc41e291fd21b182131e177331f8711f481e0b6fc41c71e2b61fd21c141b61e1b671b6331f8811f311e0d71c71e291,0xfc514c71e2c7c71c711c710e640e1f0c00f890010bac70ba0ba00101010fb3100110fc21811001e06181e3fc61e191f498fd2221860061c7161011010fd09110,0x1b8110e01e061b861141e1b8fd2231b81e1]) c l6 n6
  have l7_3:=lSF2 r_d_7_3 453 r_x_6 (dH r_P 1157 90 [0xb21f1861e16f183b2fd22410f241090f1860fd21b6fd21cfc500116fc791f4961661166966fd226660010f011018110110f891e09c7119181e3c7c71c7c71e0c,0x77f5dfc3fd0987fd098fd03e77c7e06e046633fd2227fd223fd22666c7c77fd09870fb070e27700117797f41c4c499fd2289b0b09fc87e1c4e07c4e190fb190e,0x411779d3c4c4fc99559fca9c440fb240e411494c64e3c44e0c6c44c6c44e4fd22c464ca4e10e140fbf40114c444cac44ca441e096fd228fc949669c44b81e141,0x41fc644f514494e064644b8fd22e4b8b84b84e2fcb4e104fb3044b24c14e30e3114494f60c1fcc4c1114b16119940fd06440b290e1116b264b19b299449449b2,0x9e16b2f8ab2b211964669c469b8f17f176993996fcdfd234b89b241f174c0e0116161f49fd0436fc8fca449494f606fce6e19960c4733667fd078fd0787fa5fd,0x78766c4c47fd222667c4e0fd22efccf8afceb1fd2370b1fd2380b10fd239c50311fd23bb1b54fd23cb11331fd23d33b1b1004403030f8b0311443131e041331,0xb5403031e0413f8b41331fcf00403b1fcf0f4ab100b2f0a00f8cf8df6190e040f0a40e2119b200fd244f614e3b2fd245b2b2330b14030b4030b14b2f0a0e0f,0xd247fd248f32004f0a044b29b24e10e31100f8ef32b2fd24bb2b233b103030fd24cfd24dfd24e94b10e03300b1c005775fd24f0f4b3f8f3203113009b2fd252f,0xd24eb3f8c00fd09afd2470b30fd24cc590303b503c5f8d00c5fd2480c50fd24df90903004403030e0440330e0440c5f4b303c520040fd09340e0119c50303f91,0xf904e15c5fd25553113b1f6100b4f320fd24ef9090303fd2440f8e0fd252f91fd256031fd09bfd257fd09c13fd2583f92064640c8460b7706fd245fd1effd09f,0x6fd24bb5fd255f8a603fd2595cb1610b1fd0a04f51b8133fd25bfd25c0403b10b403b111fd0a04fd0a11331f933fd0a2b404fd09104e194b84e560e34464b8f9,0x44b84e111f51b8fd0a14b1133f95f96733b7fd0a3fd223fd0a46f94fd0a56fd0a6b5130110e0110e01e06114161e2cb1e1f9341330b1fd262fd2634b13011030,0x3fd258f930b10c0445775fd2640fd2653fd26632031030fd2670fd26840fd26903b50403b500311fd25bb1fd0a24f95b11331fd26233b1b531b111fd25cb34f9,0x6b731fd26333b30b1fd26b0fd26cb1fd26d40b1fd26e003fd25609030e09b4030303fd25714131e044133113fd26ffd2700b4f240b44b4f604b40b4cd303b42f,0x8bfd26cb4fd272b4f973b43fd27440fd09440e24e15b4fd275b4b40fd0a73b43200303f5d6fcc6fd0a8fd275b16f85336f856fcd3fd272f62336f85b133f85fb,0x6fc7663f9733b163fd277506fd2744b13003300b1c005fd2787e0fd279550330011364b744b54f84f8494e0939]) c l6 n6
  have l7_4:=lSF2 r_d_7_4 453 r_x_6 (dH r_P 1623 52 [0xb2f1846446f18443b2f6306f180649f6049fd27b6fd27cfd27d996f624e00fb740e266446fd27e663b7736fd0a46fd0a57b5fd1f4fd0a9fd226fcefd275fd27e,0xb213fd27f511b2fd2806310cd10e0fd281fd28200b1b111b1b1cbcb441e1b500f640903fd284fcffd28590fd286030f8b90300903fd0470304f0104494c34e30,0xe311c8449c3c84c3c84e00040fd08c40e04e1114994494ba4e164e3bab344ba4fd28774b54e004b20e0446004fd288fd289640c844644b249f0a40fd1f740e2b,0x2944b2b24994f65b24649b2b2449449b2fd28cb2b204044647fd28d4e1004820e1114fd27b773304f48044fd2884b6fd28d4c84e10e14b600114fd27cb674b64,0x404f31044fd2894d74c84e10e1c8400114fd27dc8c84c844c840e14e1f0c40f864011494c849bac84ba4ba4e3c87fd0987fd098fd03e7fccfd28c7c8e06e0066,0x33fd1f8766c8c87fd098f94fd27e130fd28f5116301fd290fd291cb116114141fd28f1fd2901e2cb51e441fd28111cb14bf4bf1bf414bf4bf144141141bfbf17,0xe11cbcb1fd25911fd27f1bf1bf1e6cbcb1cbcb11b6b61e2414151fd2911e2cbb61e3cb4141fd282cb1e0cb1cb10b10baf0c40e240f0c40e2119ba00fd267f644,0x4ba4ba4e0bac7ba0fd0aaba033009b10303b50fd284030b14baf0c0e24f0c04994e30e1ba0ba01100fd268fd285bac8ba0d6ba033b10304fd2924b10e03300b1,0xc005cbcb5fd29303ba360311300ba0fc0ba09baf4acbfd269fd286ba4fd287ba4cbe0fd2920403b100fd292b1f9800b1f990b10fd296c5b590303755b85f7ff4,0x65f9af7ff66575c7fd29866f9bf7f5b2b25fd29a5e1f67f67fd29bf67fd29cb266b15b2533b25f675e2b2b25b23e3775533fd29d3fd29e337373e27e03e255f9,0xb5b8b8fd0ae5e0fd0affd0af5b16563365b8b844335e3b25f9a5f2e5566fd0b0556fa8fa85533663366fa85665633d73d733b6b65533bf3e1b63e3b6b63b6337,0x7553343f663e173e2773433a3e355b2b24545e0fd0b1fd0b1b16330055b2b2443e34b1b1003300b1b1025400330311355b25fd0b15e033bcc533030355c5c545,0x45e2330c5f2630352550c50c5443e0113130110e0130e01e06114161e251e0fd0b3114b13b155330303550b10b15b82534033031035fd0b45e0b4f2eb4e1330b,0x4cd303b42bc5b453e0b435b4b4454b4e0bcb40b40b4443303304b13b103300b1b102fd0b55d2433033001136633bc5663e15bcb256310cd10e0fd0b0300b1b11,0xe15511441e13343d233bfbf553e7d23e2a33bfbf3bf3019c71161030e4b350e010300a340e3100a0010b106400f020b300f02b30e47050e21030e1f020b3001e,0xdd441143314210102030301010101212112511701fd2a01011dd01303120e02400f21b34fd02704f21dd4ddf21044041140e220200dd00fd0b601020f210f21,0xe210102dd20dddd11dd0fd2a1101dd32230b333200b3905e103300330023032320330e3303020e0205050e2330040e3fd0b70e01fd2a00e0400c2c20e3c202c,0x202040e47b70e010340fbe007440e270e070010b1030e47050e060e110300c690e2fd2a3b300b311c343114b311fd2a403030e0103b3151171101303160e060e,0x120e370e040890e510e1170010fd2a530600b333fd2a3fd2a43110e220e240e61040070e13840e170010e0420e310e040bab30e51070b310104fd0820e470e0f,0xd2a60fd082fd08200fd0b8030e230e6b350e0100b3340e6b3001]) c l6 n6
  have l7_5:=lSF2 r_d_7_5 453 r_x_6 (dH r_P 1814 7 [0xb3300a1350010e040e470e370e0b307010140e040fbe00740e2770e0170030e2c20070e010e1b3340e670b31010e630e3bcfd2a600550e0103bc440e420010b,0x1040e45050e21030ba40e55050e21030ba040e25050e2103033045450330311303030e232032033031130303040e160e4770e0140e4ba00b1300240e0d990e47,0x50e020e11030e22020e0d90e0fd0b9010220020f10400f10b34fd02a04f10d94d9f10044041140e2d90d900d900fd2a801020f100f100e210102d920d921120,0xfd2a9101d90b106400f030b300f03b30e67050e2103f03010b3001e0c2441432101fd2a90100c21e2bd0e03400400f6790e47050e3f26001dd0030e410020020,0xb104020e040c3f330ea7050e21030010f33001030e6c750e0100b330e1b3001040e560100bd40e1b3001030ea1dd00fd0af40e012001020300f0d0e510020400,0xfa890e3fd01e20030e560100c240e1c20210104040e55700550e210340500341121e220041413311c910e630e37fd07900550e01038440e42001040e72007700,0x550e01034001ca0e04020040e07440ea10e1180e070010060e040e37001040e51040fbf00ca401ca0030e77700550e010300fd0b1440e420010e060e140e3200,0x1030e7fb8fb80055010300bc40e030e81b300c240e0100c2101030e560010e0c2440e51fd2aa00c20010200f0d0e12040e3fd2aa023002030e3fb9fb900550e1,0xbc440e220020216fd0bc0f8410fd0bd020e0102c20e0300f220e6400c2c20e640e270e5770e01040740b7040fbe00740e47010170030060e140e2c240e4c270e,0x1e1412001200331e1c240e030e77700550e010300c340e52001040230e17440ea7fbd00550e01030e32001040e72007700550e010340e0ba0e1420e91040e07,0x440e480e07001040e76001040f8600ba440e4ba0e070010e1c2440ecc2021010e0b160e37001020e1ba0e0babb0e1ba00113b6331e05331331f4833b63e40110,0xe0110e01e061154114161e0b223310cd10e09500b1b111446e051e10b1040e35700550e310036c10e31fd2ac503223b4320b430323203300cd30320fd2ac0e02,0x303020e020b4b405b45b403300b40b40e23300b1040e5205050e020e0fd2ad0016003b20e45004040e57700550e010340040e1c30e02001044040e8207050e0,0x10300ba0e260e120e4500640e25fd0bf00550e31fd2ae00320e01fd2af040e410b840e3105050e230101201006300600fd2ac0e460660e0fd2af0e120e06060e,0x140e120e070e3440040e77fd0bf00550e01032001640404770e03304745033031130e111490e06040e15fd0bf00550e31fd2ae0032c10e250e11fd2b000b20e2,0x5006040e05050e020e0fd2b1001800320077550505e0bcbc55b654646b0b003035500b0e1033031130e04040e37fd0bf00550e010340bc0e340e1200140e0bc0,0xe3440e37050e01030e0b8040e25050e2301033045450330433403030e132203302332023032023036323223232033006090fd2b0002005050e2fd1fb33205656,0x3300303020e0203302334146154541331311313632323e616161331311313313113e24b110b8b8110303e02202b163305e10330310355110e0440fd2ae004e4,53761348]) c l6 n6
  have l7_6:=lSF2 r_d_7_6 453 r_x_6 (dH r_P 1566 7 [0x60622b8110220fd2ac0620fd2af004466339544653301fd0c03031211544313e01201f263031201015115114b13010323600b1b105e1fd2b30fd0c032320231b,0x21044b2b25523b231e121121213341e101cd3031221e0b44330101511501fd0c13031217155f4645fd2b433191e2551331e2f463e01191fd2b514151e25fd0c2,0x1e5541151fd2b65151e1fd2b7fd2b81421e4fd2b91401c0011fd2b4fd2b5115fd2b6011011f9a433911036006043433bf331393e213bf39373e8121e7541e3f6,0x69557750302c7fd2bab602334bf44f879f663e01e0bfbf1537fb4193b3391fd2bb391b6193119fd2bc119119454544f889551e07715e119f09b5f0991f68591d,0xd1551155115115e20110140210011011fd2bafd2bb11c2f681e3fd298411411914121101e0f9b4119191fd2b8110b104020e0b290e37700550e020e0fd2be001,0x60030e1b160040e47050e2103b20f0a00b2fd0c30e1b20fd29a005b3fd2bf70340e0f6740e470500f2600160030e03200200f6790e4b30f0900f26002dd0030e,0x220e120e02400400fd29b90e4fd2bf0c2001f26002fd2c20e010e04030e67050e010300f6740440e9220010104040e6fd2c30c2010102400c5fc14fd02e04c5f,0xd29c4fd04bc241140e220201fd2c402fd2c20c50c201012112606200202005500cd0e3fd2c20e340b20fc200b290060e610e81b200400f6740020e410e050e43,0x2001040400550e5fd2c402f5a020211544141213123fd2c51f5b0e01fd0b7010e240060e4100540e232146030e011011001141e074314319811413391e07f311,0x331e041f4811b641e09b611415191e07b61e341f3111f04419f041f0413bf141fbd1e041b671e03931b61fd2c61e0bf1b6133131131b61e2b514151e041d7f33,0x1591191fd2c71e0d7151e5d71e2f331010fd2c6fd2c762929160e040770e87050e210300100b1030e47050e31003600c190e2fd2c8fd2c9004060e0890e120e4,0x10e61f9c70e04020040b8fd0c40e210e210e010106306033fd2c8110060106060060060200606fd0c50e1fd2c900f9c0e8404020e0ba4040e77700550e010304,0x30e67050e010300c340e3f33001004040e084040e520e31070e270010e040e160e4140e0840070e135b6fd0ae453fd2b45fd0b0963923313391e2c7b51e3b33,0xe09119b31e2b33e0411433139319191e43fd08211b3113113113fb4133fd2bc5b64b61b313fd2cb331e091e051e3b611fd0ae3114191e0fd2cc1353119fd2cd3,0x319fd2b5199fd2c65599bfbf1144fd21cfd03afd0b03119fd2cb1e041e051e051e3dd11541141515151e095e015fd2b6159fd2c79599751144fc5fd03b551155,0x115e10b1030e47050e31003200fd07490e22fd2ce0400bd40e320e010e020e41fd2cfb300300fd0af404040e210e41011020200400fa8902020e3fd2ce00fd2c,0xf0e7b160040e47050e2103ba0f0c00baf040ba00ba0e24040f8900ba4040e960010ba0e270010e040e360e0100bc40e1b30210e031b130033001c00117711550,53477651]) c l6 n6
  have l7_7:=lSF2 r_d_7_7 453 r_x_6 (dH r_P 1567 105 [0x140133106011c0102117711550132310fd2d01141e0b81142030110011011001141e07431431191fd2d1811401100110110e01e0641fc611b841141e061b81e2,0x330e11100313b11611651fd2d21610f08100110f9c1100fd2d31e041fd2d161f4911691e361753fd29d1217e05fd29e55334b122030322750b10b15e11070232,0x3fd2d40fd0c03113140e115110e01e061154114116330e17575572007755b1b116330110e011011001e0611fd0af4114121e06121e2330e11100141611541233,0x10f0d10e0110110fd2cf21121411fa841e12103303303300110115fb811551133115431431212331e5cd1161e05441cd1e3fd0c61e031e5544121cd11331e545,0x4161e0330110e0110e01e0f801154114121fd0c651e2331e021e5dd1e15411412110cd313012330110115fb91155033012133421e3543311fd2cc51126121106,0x160fd0c756911fd0c85f183fd2b92fd2cd51169262e0121299b1b111b2669fd2d844b2e091e16b2292e00fd2b90cd20e0fd2d90fd2da20fd1fc2fd224fd02f5,0x5fd2d22e00e169fc711fd0c851142030e01101101101141e074314391198171e0070e27d30e210170fb000770e0170707d39d30f250090e610190fb10e010e0b,0xb00077fd01190f4157e00b0b00b011b00e07fd0110770011799fd2db775d3750e055009b579050f09f0905115d39d3f4cf4c90e0990e0119fd2dc3113313114,0x1961121e0fd2dbfd2dc94034040040e410e27050e0103c60f4c0014141410311fd2dd1fd2de0130316c11010151170303110094044020011b240440e0119494b,0x2fd0ca3643363fd2dd36449946411344121141fd2de1464941441e04141fd2d16fd0cb64e07fd0cc155117212113fd2dfc407055fd2e0f4d0575fd0ce0505fd2,0xe0fd0cf16321079090e3c4b50e01010e21fd0d00be00107090e6b00be0e010190090e21fd0d00e1be10070790fd2e10e2fd0d20fd0d2fd0d20e0b30e0fd2e501,0xfd2281919117b01010101710b01fd0cc10e0101fd2e61be11b00e01fd2e71011b30e07090e2550e2190e31fd2e8f4d0b01b0101b000110b01b010110e0b010,0xe1b010e0990e070e250e010e61fd0ce0fd0d3500100fd2ea1e0001fd2dbfc8191e15110101fd2e8fd0cf100fd2eb100790be0b05fd2e6b0fd2eb70b0be05e015,0x1155115fc91519117010101da10510e01010e01fd2ec1011b50e05fd0d207090e615e005090e11fd2ed5e0050500990e0da0e410e6151e0005e015151151fd2d,0xcfca151e20101fd2ed0e3600be0010440e41001be0e133004b1c04024745033031130e0440e01194e0c6f4cf4c4e0044040e3c450e01010e01fd0d00be001414,0x1411421010101da3031f6910e0103215117010101f9d30310e04040e37700550e0140e31f19fd0d6020010440e0da0e610e21fd0d702001211200144141331e1,0x101f19fa91002101f34010440e6f9d0e010e41f34c90e0c9021010e033004b163404745033031134cafd22c44ca40044caf254ca]) c l6 n6
  have l7_8:=lSF2 r_d_7_8 453 r_x_6 (dH r_P 1520 78 [0x4141141121f350130312fd0d61030151170e03030e04040e360e270500f9d014001f690040e31040040e01fd0d70e0102121001431e2f3511411441fa91e00e0,0x101fd2f20020e040e4100b30e1340e11fd2f2be0210b24090e45fd2e100550e31fd2f300320e41fd2f450e3c54090e45fd2e50055001fd2f500320e41fd2f650,0xe040fd2f30e7fd2f501fd2f70e010160620e090fd2f40990e0d000d00e3fd2f60e350e13300b1c0045450330311303300b2404545033031134203300b2404545,0x33031130e23030e23203205050e210303303113030303030e6303030303300c540454531130e2303032032050501033113040e61640e11d0f6a00190e510e21,0xfd2fbfd2fc001fd0cc5f6afd2fc6657fd2fdc40b14090e4fd2dffd2e700c9fd2ec0e21010e21fd2fd0e011033004b163404745033031034b8f5144b841144b8f,0xd0d90490e6fd2fe0fd2fff9e0e2250024141212121fd301510e21f6b010e040e81640e11250012161641414151e131e1fd3031e1d0b8b85b8e0b0b05e16b86b1,0x511b0e15e0fd3045b85e0f69f69fd305fd306f69f695f6a0040fd3070e210e210e01040ea1640e11b80e110157fd30411fd308b34004040e4150e2510e010e01,0x2040e81240e31f69020510e014004400440e71f690e77500220e1103010141414114010101f9d1021fd303fd30510e0101c911fd308001120e0b1400b1fcb40f,0xd0084b14b1044041140e22020e2f6b102fd3030b1fd3060fd0dab10e21010fd309c9021120101e2f9d4141411421e021da3131f691e233f0911b31101fd2f709,0xe710d090e0500fd30afd2fb090e120e1f1a00b44090e2fd2e0fd2e8005fd2ed0e1fd30c0b2755f4d5f6a5fd30c0e033004b1c04024745033031130e0440e011,0x4494fd30dc1fd0db040060e4140e31d0fd30e0e055fd30ff4d05004040e2550e2140e11fd310f4d004040e2570e2140540e01fd3115050400440040e61fd312f,0xd0d60e5750e110310040060e4140e11d050040e6164001d0500102f9e090e5100b44090e32020e15012fd30114331e3004c0411451010121120101fd313fd314,0xfd3150f08404fd30d0220fd30ffd31005fd3110f190e0fd3124b4b440b4b40252502200b4f60c00c04b44b404400b4fd3160faab40e2220c1c1fd30e55f4d5e2,0xfd0d6fd0d6f6a5c1c1b0b05e1fd31600b0e110e1990ea5033033001c00115711550330011311643301060e96060e5c54090e45fd0dc0055001fd2fe00320e220,0xe01fd317502010090990e2d00e7d00e1fd31750b20e250e71d00990e0da0e620e6250e3490e0fd0dd0e410e4501fd31750b2e16565b1fd0ce5e0fd0d7fd0d7fd,0x2fc5e7600b0e1020200d00e5200200b44090e25fd0de00550e1501461fd07a5014fcd2403fd2ea52f1a12601e122fd234fd00b442fd2d313552fd318fd3191fd,0xdf2121f1a1d0225b8b0b0556e3fd0cf556fa9fa955fd30c5fd31611b0e1665fa9206060060e160060fd31a60e2d00e7600fd31b0600d00e5fd3180e0600460e,0x460e0202020049009020e5fd31c00f340050e2fd31d0e220200f190e320020490e6fd2f2fa9020]) c l6 n6
  have l7_9:=lSF2 r_d_7_9 453 r_x_6 (dH r_P 1746 108 [0xb0fd31efd31fb0e10b6b0e1b6e1bfb055b0e4b6094090e45fd0e000550e31fd30700320e41fd31a500470e060e250e110e315021e101471331571e351375002f,0xd31e4b14b177bf503300b1300115e1fd3200fd0e132320310322bf5fd31f551190020b140e5150e5550e0f9d0e11001030b1040e35700550e31003290e11fd31,0xc5060e020e350ba0020e05fd0e20e430e01fd31d0490e060e810e81fd0d70200177b0e1fd322b0fd32355b0b07b077b0b07b0e070b0e17e1b0e17b0e00b00b0c,0xc55b0e21b0b0ab0e3753fd3220207e054b14b10e03032275fd32355030b15e10e12323fd3240fd0e43113040e250e41640e050e11070e2570e020070e050e1b1,0x400c640e910e07050e21030c60c60e2103200103300c6404c64c6033031130e23030020020230320fd0d00fd0e50e210303230fd0e531130230320e03300b1c0,0x47450330311303300c6404c64c60330311324e024e003300c6404fd0e64fd0e6033031130e23030020020230320c60c60e210303230fd0e631130230320e033,0xb1c0045450330311300fd2374540033420b1040e45050e2103fd2380e250e13e003300b1c00474503303103fd23b4fd0b441124e024e0040ec1640e31fd0e7,0xe1120010b140fd23c0e510e07050e2103fd0e801020013220f0d30320f190e0203030223234023032320233200f8b404bc4503300bc050e23230bc33033001c,0x115711550330011311543e1044040e65700550e210350e1301040e94050020400f190e7fd32620020440e2fad020323432202303223250323200f2233200fc,0xf40454504400f340e02030300202005050e2220044040e570500f4b001600300f6c00440e020e410e050e43f6c020010440e420e010e020e41fd326bb0b3003e,0x3034040e0c5c555330c5f263034220c5c505e131130b2c00b20b24f0a0e03300fd09a905e10330322300f8c955003324220330e13300c54045453113e000f8,0xd4543342260040cd40e2224e00cd40f619559244b104b2440b104020e040b2fd0ea0e87050e210300104454500340e0fd0b14040e87050e01030e54400fd2444,0x54e024e03220cd30320d00e020303020e023b4340b430323203300b4404b44b403300b40b40e2330e4c500c540e4fd0dd0e55003050501030b3090e45050e220,0x3fd2470e450e130e2c5040e4505010300fd2480e25003200900d00e3102002f320e0d00e150b100b20e233004b1c04024745033031c030e0440e01149b2fd0eb,0x505004040e57700550e010340040e1bc0e02001044040e97050e0103bc0e140e41f8e0e11500101b2b2550505e0bcbcb16b2b2b0b0005500b0e13303030303,0x20020e33033232322023032320f8233200f90905e10fd3170e0203030505040e260e42001044040e8bcfd0dc00550103bc0e130e7fb8fb800550103040e3200,0x100bc40e24040e5bcfd0dc00550103040e3200140e0bc003030e630302303203300f9140454543340e2303322050503012332bcc5b0b00303c5c54c54c555b0b,0xc5fd0dd30352550505e200b0b03113e001f4b303124141141201fd0dd30312510303e051150e44040e55fd0dc0055010040e050e13]) c l6 n6
  have l7_10:=lSF2 r_d_7_10 453 r_x_6 (dH r_P 1995 31 [0x20600d00e510e1460e26023230233200320232302332003300fd256fd03005e10330e33030e25050e23304323132323233233233233231fd257414545133131,0x1315151331311313313113e24b1b1403300b1b10250e03303113b25e0bc5e0b0b04b1b1410323600b1305e1fd3280f4b323202310e044b2b21e121125503030b,0x8c00b80b84f513303300b140454503303103e0fd25b4543311443131e0443343321b74145453113e0fd25c454114433033004b10b14b140330341f80043e0b14,0xb14334141441214331e101d0010041415101d00101fd0ec01b8b855fd32a5fd0ed5e0fd0e7fd0e75b1656b8b8b0b06500b0b05e3140110e0110e01e064161e45,0x1e0fd0ee114b14b15b8b0b00303550b10b1552530033031035fd0e8040ea1de40e11fd0e7020010440040e010e61b7c90e0b51010e54403300b8404545033043,0x3464e003300b8404545033043340e23030e132205050e230103302332023032040ea16400150e11014141213123fd32b1fd301510e21fd0ef010e4440200440e,0x440e04464b8fd0f044040e6140015001010e4140e11fd32cfd32a001010490e6fd32d02f9e0e0250025b6fd0ed050040e450e21b64001fd0ed0e1101040e450,0xe21de40540150e1150014004040e21fd0e70e51010e54001d0500101331e44150061e0040ea1f9d4001fd0ec50e115101e141e02331e3de00412151e20b140f9,0x50e510e05050e210350e0103131e101b341f9611323e011331515311351e041b11033033b11b110330311f9d0e0b113311b113301010e54400fd267454004424,0x4244040e41fd2680020e0150e11010e02fd330030e35fb900550e220400420e22020e3540b1040e45050e21030c1c00e51fd33105050e21030c1040e25050e21,0x3033045450330311303030e22320322fd332033031130303e023323b423423b43232323e142cd32b42322fd331fd3323232323e024b44b44b44b443345b45b4,0x43344334040060e6140e33250e12fd33304040e15fd0de00550e2204040e2202020e14050e13300b1c0045450330311303300c1c004545033031134424fd3340,0x3300c1c004545033031130e23030e22320322fd33505050e21030330311303033b4320323020b423023232033002b422fd3342fd33500b4b405b45b4033002d0,0x202020e020b40b40e2330e13300b1c00454503303113fd26b454004424fd336423234023032320323020323020fd26c4045450244fd33600fd2aa3320050502,0xfd33700fd3380020022003300220b1040e45050e2103fd26d0020e01fd33750e1440040e41fd3380e360010c90e2700112141331e001d03031200414114b41,0x33511501fd0a73031200d00e22040e120e0204040e15fd0de00550e1405032203030e23030e14323032023230233200fd26f404545033005050e233032232323,0x23232323e12cd32322d032322323322fd0f133232fd20ffd270fd030fd0305e123325e123322332e0b433b420b4cd303b42b4b4223434e033b4e05330b4b405b,0x45b4b40fd0c13b43204204cd30342433424244b443434330b440445fb944550330fd2724543322b4e033b420b4d0303b42e03030e0b4b44b44b433b45335b45b,0x4b40fd0a73b4320020200d00e120e1200b40e0300b440f970e25fd0de00550e150e055b4b45b4fd316b4b4b0b00b4d0303b42bc5b45b0b03b435b4b44b44b405,0xb4e0bcb400b0b00330020400f190e120e3fd338023002044040040e1bcfd0de005500bc0e22006c0060fd0f2564f85fd0f35063060336631007334353933409,0x940160fd0c754f6236c033636364494]) c l6 n6
  have l7_11:=lSF2 r_d_7_11 453 r_x_6 (dH r_P 1849 25 [0x70b0115001004b14b16e103300b1b102fd0f4570b0303300113b0b0bc5b0e15bcb2566fd3395fd31655fd0f5556fadfad55b0b06e1b0b066fad500b0b0b25661,0xd010e0fd0f5b0004411b1b15511441e13fd33b433fd33c3fd33d3644b3494490b7b000a1e0050e120900f190e510020490e4fd056fad0201020e02b50e04099,0x900f340e9c90e0260040fbb40e236324e00fd20234320066056560330664432230fd33e332006605e103303220630323203300fd31a0e020303020e0206060,0xe23303220fbb30320d00e020303020e023b4320b430323203300b4b405b45b403300b40b40e23303113fd33f5102001003634643fd3403364944fd33f115100f,0xd34123fd342510602020e7b2060e0fd34304b20e2b20e0220099fd3410d020e0fd3440fd34520fd2032f63fd02ffd31b2e055044fd346fd3472060e06969440e,0x990fd348069020040fd204400660e066446fd0f60e0fd349fd32c040020e2fd34104040e1fd34afd34b005fd34c0e140fd339060620090290e0d00e3fd34d0e,0x150fd34a502fd0f50600fd3420fd34600fd34b0e250010e14fd27c0e1fd34e00fd0f50050fd34700fd34c0e250010e14fd27d0550050e0505010202004900902,0xe3fd34f00fd32600fad0e4220040fbc40e2224e00f3040f64955009244923220fbc30320fd31c0e020303020e0232320230323203300fd284905e1033005050,0xe2330200900fd31c0e3102002fd28500200fd31d0e150e0755b85fd30ef4d5fd339fd30efd0f7575c8fd35066fd32ab2e05b2b2fd30e55fd3515e1f6cf6cfd35,0x2f6cfd353b266b15b0b0b25f6c5e200b0e1d7b0d7b6b6b0b055b0b0bfb0e00b6b0e1b6b6b0e0b6bfe1b0e60f41b000b0e2ab0b055b0e2bf3010c81161040e47f,0xd0f80e010140fbe0074040070e27001034004c60e57050e060e11030e0fd33cc60b700b741414103b711fd33d0303c310101b715117110130316110e24402441,0x10e044044119449bab374b74e0044040040e2b750e01010e01b70e2b70010e033004b16340474503303113004f02b744f02494f02b7b74e11411441142101020,0x303de101010301212112511701fd3541011de01303120e02400f21b740fd0274f214f21044041140e220200de00fd0f901020f21de0def210e210102de20dede,0x11de0fd355101de03300b79032235e103300b70e0203030303020e02020305050e1323203300330040e3fd0ef0e01fd3540090e4c90e0c902c902040740fd357,0x40e5bb0b7bb00fd0fa0104040e4b750e0140040e1b70e2b70010440040e6c90070e0100b30e270b7101044040040e9bcfd35700550e0103bc0e220010e0330,0xb1c0045450330311303300ba404545033031134203300ba404545033031130e23030e23203205050e210303303113030311033004b163404745033031034f03,0xb744f0341194f03b7b74e00b140024090e57050e020e11030e22020e0da0e0fd0fb0102da020020f10400f10b740fd02a4f104f10044041140e2da0da00da00f,0xd35901020f10da0daf100e210102da20da21120fd35a101da41412101fd35a01c910e1c91e2bb0e233004b1c04024745033031130e0440e0119449c3fd0fcf6d,0x4e00b1400490e57050e3f4b001de0030e4100f6c0200204040e4c850e0140e2bb0bb001040e560140e2bb0bb001040e560140e2c90c90210133033001c001157,0x115503300113115433044040040e97fd0e000550e010380e220010024e1b164474e0004e0ba44ba4e194244bab340e0c90e140e9c9021010304020e040e0550e,0x45050e020e0fd35b001600300]) c l6 n6
  have l7_12:=lSF2 r_d_7_12 453 r_x_6 (dH r_P 1345 13 [0xe0304020ba40040e97050e0103030e55fbd00550e31f45003240e2540e04fd33e30e040e0550e45050e020e0fd35c001800320055774545e0bcbc5533030355,0xb650606443e103303113030e77fbd00550e010300bc440e620010030bc40040e97050e0103040e1b6050e0140f480e1b60014161233151511331311343364646,0x133131132323e613313113e2040e47f310e2140f4800b6400b6001040e47b60e2140f3100f04400f040f040300330e2460e0b04004bf440f484bf4b604404114,0xe04404b600114fd346b67440e054004b544054d745044041140e0440d7400114fd347d7f6df6d403040e47050e31003604c10e1fd340fd348c1003040e67050,0xe010340040e1c30f6d00107055fd34af4d0504040e2550e2140e11fd34bf4d00104040e25fd0fe0e2140540e01fd34c5050040b040e3b00010e3b00b00e210b0,0x7050302c8fd35eb602fd0f7050bf4004fd2880e5b00bb0e0b30e0fd35f001b600b00e0fd3600e0100fd0f700b0074004fd2890550e45050e0b50e0fd361001d,0xe0050050e11005050e34040e5fd35efd35f00c9fd361010040e0fd3500e110e033004b16340474503303113004b2f0a44b2449b2fd0ff005b3fd3627fd351099,0x290e5b30f0900f4b002de0030e2200f6c0e020e0c5400490e5fd3620c9001fd0dd002fd34d0e0100fd352004040e67050e0103400440e4f6c0e32200101040,0x40e6fd3640c9010102400c5f6540fd02e4c54c541140e220201fd32d02fd34d0c5fd3530fd058c50101211204040e4c8b50e0140e2bb001bb001400440040e5b,0xb0e510b0bb00bb0e0101100bb0b0b0fd3605b64b60bb0fd34eb00e033004b163404745033031134baf0c44ba40049baf044ba0b1040e47050e31003290e32fd3,0x4ffd0d60040e560e0140e2bc0b30210e030bac00ba02ba42f0c0403400400550e45050e060e0f26001600300b104ba4e00b104020e040baf330e87050e210300,0x10b100ba0e333004b1c04024745033031c030e0440e01149bafd0fc0b14090e55050e060e0f4b00160030e1500b1040e47050e21030c340e7c30c30e21032001,0xc3040e2bc0bc0e210303304c34c303303113030300200203203203230bc31130230320e03300b1c0047450330311300f984fd0b14244224e00b1040e47050e2,0x103f990e4bc020010e03300b1c0047450330311303300c3404c34c303303113244224e003300c3404bc4bc033031130e23030020020320320c30c30e21030323,0xbc3113023032]) c l6 n6
  have l7:=(LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa (LNa l7_9 l7_10) (LNa l7_11 l7_12))))
  have n7:816=r_d_7.length:=by decide +kernel
  have l8_0:=lSF2 r_d_8_0 816 r_x_7 (dH r_P 5217 95 [0x604d50060e17f0e005a0e2404040e180e0f6f007f0800f25fa10e210440e040f12008404804f2a80660f6f8057fa27d107f25f705a0f1d02020fa4021f520f,0x161206400688f1248084684fd1036044041140e270f250e2f1e10f71f1f0680fd10460e210107f250f2511701010060068004d50e47050e24020d20e1f6f0e08,0x7fd1ad00f5ef530e210f7260e240fd1058fd1060e0f3b004002686068fd1078d5060602080f6f8057707f5e50f7302020f74021f3c0fd1b41206d200868688,0x7687fd1066068081160d80080070f5e0e2f2010fd1b6f3d06060f540e080180f3e107f5e0f5e117010155d2d27e105a077a5a5e0ab5b5a5fb5f3f5755d27747,0x7f0e47fd06b746784526070a0202f2bfa6070706060e07a0a447022024424d2d20d2d20f0807070fd1adae10f0d0a0a0f220f554f400f754f7677fd1094d20d2,0x7f774fb0047f0e4d2704404e10e270a0e2f7840f2cf5607070e240707a0f794470404aaf0ed14d3a54a05500d3a50a0b5a50a54454550d3d30fa10d30d30f53,0xa0b50b50a054fd1c90fd1ca455d35450d30d3f574fb1004404e10e6f81405f580e2405040400204200b30e37f0e005a0e0404040e5af0d00b5a00a0e0f23010,0x440e2a40e04a0044220b3b30f1d06060fd1cf05afd1d07d107b5a5a0f23a021f7a0f111202400c6f424fb204c6a4ab5044041140e220200a00fba0f43102f440,0xc60b50e210102a20a21120f59101a00204040e67050e0404040e5af2200b5a00f230e0a010440e2a4040e0400400246064a060202080f7306060fa705a707b55,0xf23a021fd1d80f5a1202400caf5b4fd06104caa4aca0fd10a44a041140e22020f0500a00f7b102f7c0ca0ca0f4500a001010220211201a0f5c100ce04ce00ce,0xe080e0fd1df005f0e005a0e0a0e0f7d04030e55f5500550e24fd1e1003240e2540e04f7e42ce0220202680602f7ffab02e05d102e05a02022a02022fac32203,0x300b2404545033034430e23030e23203205050e24030330344303034e0b81b84144fb5f40445fd1c9144104fd1e101f2d4e024244fae4faf4e404f2404048402,0x4f070e040654470e04f5d4044a00424b81b8f2e4fd06214b8fd1ec4fd06b514414fd1ed11fd1ee44d516124612b81525212212fd1effd1f011fb62fd1f2f138f,0x138121622fd1f21b8151e2fb711fd1f411fd1f5161fd1b41612212112551715fd1f671fd1f711fd1f811fd1f9fd1fafd1fb121f5a12fd1fca1cef2d00204200d,0xb0e37f0e005a0e24040e5f3ff75005fd1ca0e31f2d04fd1fd40e2f8240e04fd1ff4220f83db0f1606060fbb05fd202fd2037d1075fd2045a0f1102020fbc1f2d,0xf1302400c1f304fb304c1f5f4f465044041140e22020e2f471f9f02fd20afd20bfd20c0c1050e210102202112010144f134e206442f070046024240440e03346,0x464f72445f7644554334032404fd1fd4334fd20d454e004fd20e040e13246364d5363232323246364fd20f324532453232323232243364646464643343244fbf,0x323632323e323323565643343244fd2113433434433233230660f128f12008088fd107807f770b5f570f420e0f5b0faef2e0f30fd20d0f120080062082070b50,0xe2f86fc00f87f8868806060fd2160e080680fc16b5687fc26086b58086860b5b50b57b570b50b56e0886688557f0e75a5a5e0aab5b5aa5faffd1ecf82f5f5866,0x5e0fd10955a862652a5b555fc35e0fc45676e0866886b5656867fd06b85b5a5ab55a5e0fd21b86b5656865b5a500a00a002002040e57b300b5a0e0a0e0fd10a0,0x104040e0b30e0b30e37f0e005a0e040440e28440e3400700403244d504ce43233464648445fd11044554334344fd1ed443244042d5440ce0468440fd21c45450,0x4404e03348454e424fc510ce44d514240244042d5440db0640447f0e445a04404e261641447f0b445bd1441441fd1ee144fbf42448484e694fd21e0200800800,0x60060e280e0d8007fd112005be0e2102060840d5060e090f1200890e37fd113005a0e24020e2fd1140f898033d227e157575e1fd1152fd11523323223233d27e,0x5fd10955463243260502e27506060e02202442007005006005006500450e420e2402020e55700550e250250e2550e05050300a0020020060e5afd116005a0e0,0x20e0f0501030402402040e2a40e42020e0404020e2420040300200800ce0060e55fd11700550e32fd1ef0032060840ce0204020e0550e45050e0a0e0fc6020e2,0x2020e24002f49422008db80f47060f1e0e0f200f2bf7805f810f430e0f7b04f24fd1f00f474fd20e0b26db4fd222060b2f864fd06404b2fc34fd06d504404e10,0xe250500fd22300fd2242f49f070b2050e240202202442040433421b841445fd11844551331032101f9f344f074334fc0454e4040424f070e040654450e04f364,0x44a0e1ce0020060020042004200db0e22020e24030e55fd11a00550e31fb6003240e2540e04fc72f13f134664e0066025250220e03366f7166fd1b65f2c5d15,0xe12332032202fd20a3634326f87f175529f896625252422402f49404fc70e1fd226fd227f1346e14266fd228252542242f49db4224f1f64f3bf3d4fa6f5645f5,0x84f444e0f7c4f7e4fd1f24fd1fffd20bfd20c446f884f17646fc44fd06e64e2fc544fd21e456fd07b646242fc844fc96422424424fca44fd22c4040e1f1d00b7,0xb700f730e080e0f54007fd11b00b5a0e0a0e0f45010440e140840fd22d040fd2160084040e440e17fd113005a0e040480e27004030e1200fd22e00fcb0020e,0x35fd11c00550e31fb7003260e160840f600e0550e42fc80e05050e26040e1f1600fcc00fd1b400f8a0048004fcd0e0fd11d0e0fd2340e17fd113005a0e24040e,0x280e0f3e007fd11e005bb0e31fd1f4004fd21140e040fc100840e04fc980e14e151741445744551441411404541701744542447454e404fd2354024fce040654,0xe0240404e03022fd237fd23832e00f0e4664022006604402202233b627b6b6757575e123323223233b677b65fd21b5522b652454030e55fd11f005500200fd23,0x900fd23a00200f590e020e01fd1f7003240e254040840fd23b0040e64fca0e4550240e04040e1f1100200f5a00204040e0f360e0fd23c0e22020e04030e5afd1,0x20005a0e020e0f5c001fd1f8003240e2a40e24fd22c20240e04576e15e12e15e076e1556e0572e155225e1225562656e156656676262656566252252e7565676,0x26265652252552e38332632662836e2565623363662363232323223632323e4233232663628322532253232323236656562336362323323223e2183616323232,0x3232183616321532153232323232366433616414646133131613613632323e4233216161331311313313113e24b780f1d02020fd23d0b38057f8b7d107dcf005,0xa066021fcf0f4a1206400688fa04f010f014684f006044041140e270dc00f0000fd123010f8c0680b360e2101077dc07dc1170f8d101f00428cf02020202028c,0xf0225022502020202366033006404646033031130e23030e23203206060e21030330311303034f6180f1602020fd2440fd2458057fd2467d107f04fd2475a0f4,0xa02020fd24816606400688cf48084684fd1256044041140e270f040e21f320f8efd24b0680fd12660e210107f040f0411701010400f1d0060020060e4c6050e2,0x103044040fd12700c640e470dc0e01010dc0e21c60f000010b200200600fd24c00600f1e0e020e1b2050e2b2030b14004b20fd12800b290e470dc0e0f000e0fd,0x24d060e2100b2014133b81e0b8151331032101f32301fd11d13603211641fd12911b84414114010161b810e0101dc1170e01fd12a1011f000e1f160060060020,0x4040e470dc0e21040e4c1050e210340fd12b00c140e01fd24ec103026b163b16fd24f0fd11d4b1b14110b1b10dc77dc0dcdc0e0661f71f1f31326e056d16f8c3,0x3603260f8efd24b34466fd12c6e0fd12d661e10101fd24e6fd12e0e240e4ba0500200600fd25000600f8d0e020010340fd12f00ba40440040e5ba0e57dc0dc10,0xe01010e1f4a00600600204040e670dc0e01040e4c3050e210340fd13000c340e1c30f000dc10e010f420e0b30b38fa000f01088b3807b30b5b306601b30f8f10,0xfd25200800608070b500b300fd131010f906f01f01060608b3fa0008080180f911b5687b360862b582a081160b57b507b51170fd255101b31f30fd2561fd257f,0xd2581cf8cf118188fd259817fd25a1c7fd25b1f8f1e0fd25c1661f9366818668c777c71c7c71f941fd25f1f95f9668816161fd2621e081181cf1c7687fd26361,0x86c7818211621c7c71c71171e198f12f12698689f126968688c46769fd2526c4689689f936e18fd1328c47fd2647c4fd2659fd266c4c49fd2679fd268fd2699f,0xd26afd26b962682c477c49c4c499fd26cfd26d9fd26efd26fc4687fd2706986c4868686c4e27c479c49c43262683622836632626836228322532253232323232,0x323232e03636626e1565623363623223662632532323e223e0256562336362323323223e2c60f42b1c6b1060040fd12740e211b5b54c6fd266b14b16c60c6fd1,0x333b160b163c62b577b5f92cafd271fd272f97fd2749c60303b5b5b3b5b5f92fd275f624e35c6b35c60fd1343c63203113b3b3fd277b3b2b1b26b2fd278fd279,0xb1b20f86b20b20fd128b20e2b2f94f63c1b2b2b16b1fd27bb2fd27c0b22b2b160b16fd27db2fd27eb577b5fd271fd27fb5b3b5fd280fd281fd282f6469b2fd26,0xcb2b20b2db303b22fd275f92fd284fd285f63f64b2b29b2b2fd2865b2fd2875b20fd1353b23203b2fd2883fc0b841fd12941e2b81b81fd25fb8fd289fd136b1b,0x8b1b86fd26db8f133b83fd284fd285f6ef656f654e1b84b84fd28cb8fd28dfd137b1b8b1b865b8fd28e5b81fd1383b8321b8321b81fd28f3b8fd290fd291b136,0xb832b1b86b57b57fd292fd293fd139f98fd139b5f92b5f99b3c1f6e0c1f30b10b16c1f63b24c1fd26ab14b16c10c1ce3b160b163c12b577b5f97b5b5fd296f6e,0xb80040fd12b40e2119c10303f63f6ef9afd298f9b4e35c1fd29a5c10fd13a3c1320311366b16b1fd29b6fd136f65b866b16b1fd29c6fd1373626b163b16fd29d,0x6fd29eb577b5f92b5b5fd139f64b26f87f886e1fd12c6e1f906e1f95f96fd26e6fd26f66f076f0736362f62fd0a2f64f65f9afd298f9b66fd29f6e1fd2a0fd2a,0x156fd2a266fd13bfd13b3632663266fd2a3fd2a43fd2a5fd2a64fd216646848b7fa04484f016f01f01464648b3fa0448484484fd26244fd26699b749668b577b,0x54b5b3b54fd13c944fd29f8b7847b34b5b746644b74fd2a74b5687b364862b582a484464b57b547b54474fd2a84e0b3]) c l7 n7
  have l8_1:=lSF2 r_d_8_1 816 r_x_7 (dH r_P 5550 91 [0x4cf8cf448484fd26afd2a94fd2aafd2ab8fd2ac847fd2ad4c8fd2ae4fd2a74e0fd2af4664fc1646868846464f914e084484cf48668c877c84c8c84fd2864fd28,0xc4fd2a0fd2a1c8687fd2b06486c8848244624c8c84c84474e1776e1b557e02727b7776e1b556e077b52b527b3727b77e027fc26767677fd13d66767b5667667b,0x36b5677677fd26367fd2706677b577b5b3b5b5b3fd287fd28efd29afd2a2b5667667b36b5677677fd2b06b5e27b57b3b5b3b52336e2326628282365656233636,0x62e0362363323232322323e4233232662828236565623363662e0363225322532323232366233232e053e2184616421cefd2b1212fd2b2db18161612157fd2b3,0x7fd2b417cbfd2b55a1d612121f2716646461641464614414161461661cb77cb1cbcb1fd2881fd28f1fd2a3fd2a416161e361161cbcb1cbcb11cb71e10040fd12,0xf40e0bab1ba6bafd2b6fd2b7b1ba0fd255ba0119ba0303fd271fd139fd2b8f92fd277b3fd292fd2a544bab1ba6bafd2b9fd2bab1ba4fd2a8ba4e05bab35ba02b,0x1ba6bafd2bbfd2bcb106ba0f273ba3203113b57b57b5b5f68c3b5e0b3f68b50c3f8fb10b16c3f97fd139f92fd2be4c3fd2a7b14b16c30c3d63b160b163c32b57,0x7b5f68bab5b50040fd13040e2119c30303b3fd13ffd293fd2a64e35c3b35c30d63c33203113b3b3b5b5f68b5b5b3fd2bff5f55fd2c0fd2c1886688557f0b75bd,0x5a5e0bdbdc7c7bdbd6e08665e0fd2c255bd8665bd5c75e0fd2c355fd2c45676e0866886c7656867f6685c7bd5bdc75bd5e0fd2c586c765268625c7bc57fd1093,0x3d2d27e35e07e033d27e0b3337737e0fd2c2373737fd10973d2d2373d373e57e4337733737737e0d133d2e073373773e073a33fd2c63e073e226268362283663,0x2626836228f12322532253232323232323232e03636626e1565623363623283632232253323e02323e0256562336362323323223e25b156b25fd2c7b1b25fc35,0x5b2b255b25e0bcb25e2b1b1b25e075e0a0525b160b165b2fd2c855b5a55bcfd2c956b25330b2db30352bc5e20b20b25b23e10330355355b8b84545e0f06b855b,0x85fd2c3b85fd109b15b1563353535e1651b81b85b8b8b15b1443e155a5e1713315321b81f9c3b85fd2cbb136532b1565f06f065fd14155b55a5e0c1f5fb15b16,0x5e0c1b1b155357535a0c1ce3b160b16352f375b55e2c1c14545e0f37c1553303035e1fd2cc0c10c1443e10330311366b16b156fd109556b1b1635a535753626b,0x163b1656fd2cd5b55bc5565fc46e256e1bc6e15fd2c4663356f0736362bc5e2fd2cc6e3563e1bc336632665fd2ce35bc3b6bfb63b67b633fd2cf3733bf3b63b6,0xbfb63b67b6d133a37337ab6fd21b33bfb6bfb6bfe0b65e0b6b333bfb63bfb6b6fd2c53b63bf3b63bf3e6bfbfb6bfbfb6b633bf3bfb63b633bf3b6bfb6e0fd143,0x3e22336e256563266282823623363662e03623632323323232323e323325656326628282cc362336326283322525322332325232323232323663233231846164,0x21ce5212fd2d0db18161618157f0b7d1175bd21bd12121bd166464616414646144141614616615e115c7151f9c15fd2ce16161e2811811c7515bd17157fd1431,0xbd11bd10020420e57b300b5a00fd10a01010400b30e0b30e3afd2d100b5a0e010100a440e3100a0010226069a0b3a0b306060fd2d205b3707dd5060b32020b38,0x802b3b3fd2d3fd2d40b32b32fd2d50b322b300f02b39fd08309f02b39b3dd02202f02920e22020b30b300f05b302020f020dd0e2f020202b320b32b3dd20fd2d,0x6202b300604b70e57b300b5a0060101040e380e0b3007fd2d700dcf000e010140b3008440e280e0700102686068b38a0b302020fd2d80b38057707b350606020,0x8021fd2d90b3120680086868807687b36068081160fd2da0080070b300b300fd144010fd2db06060b30e080180fd2dc1077b307b31170fd2dd101b34aa0fd2d1,0xb30fd1450b30fd2d707070b3ae10770fd2de1b30fd2df1b3074007b34fbe047b34a747a4a0741140e270b300b300fd145010fd2e007070fd2e100b300101077,0xa07b31170fd2e2101b300bd04bd0e480e0fd2e3007b300b5a00fd14601030e7b3fd2de00550e01b3003200b3440e6200142bd020202020202680602fd2e4fd2e,0x502e05d102e05a02232203300ba404545033031130e23030e23203205050fd2e600200103033031130303424f031f03b34fd08714f03b34b3d914414b311b344,0xa16124612f031d92b3212b321fd1472112b3fd2e7b3fd2e8121b322b3f071f031d91e6fd2e9161b31612b321b32112d951715b371b3fd2ea11b31b318b381216,0x12b31bdb30020420e77b300b5a00f4e01040e7b3fd2df00c7bd0e11b301b300b3440e6b30014220f1102020fd2eb0f4a06060fd2ec05b3fd2ed7d107c7bd5a0f,0xd2eebd1b3b302400c3f8f4f0104c3bd4bdc3044041140e220200bd00fd0c001f1902f340c30c30e210102bd20bd21120f35101bd3216361a323232323216361f,0xd2f2321532153632323232243321b341454513313211b3313232323e615151fd2f3332131131331311332332303244a04bd4323343324648447fd11044554434,0x4b344321102400468440fd2f4474b5044a440fd1464484844334411424424224e010bd11a1121021402100110117b311b5a011a110f4e1e0412191e37f0b115b,0xd1e2b31e0b3118441e24191191171e00200f1d00b300fd2f500b30e480e0fd2da007fd112005be0e0101060840fd2f6090fd252008960e67b300b5a0e0a0e0fd,0x2f701010e4180e070010300200b300fd2f800200f430e020e4bcfd11700550e020306400400bc920e770b50e0a0e0fd2f9020e3fd149010e120023313321e3fd,0x118fd118115511032101f19301f3613203211b311f064433141411421010121e00e010121b511701f6a0101f361011a0e1f1100200b300204040e42020e0a0e0,0xfd2fb01030e7fd11afd11a00550e010300f37440e51fd2fc0020013022b3b332e00f364664110660272b520fba2e0a0e03312f4431322f8c66fd2db5fd2e0d1e,0xbc5566032202f34344f90f84bcbc6336291e0221fba0101fd2fcfd2fd2002bc02fd2fe024a800f380fd0df0e08e006060086060b307fd2e17fd11b07ab90fd2,0xe6101fd2f3064004684b7060688fa04f010f014684b96411400f3600fba0e270a010fd2fd0a807fd2ff7fd14c07ab90f9e101fd3010680b360101a117030e320,0xb300f6b0020e37fd11c00550e0103060840fd3030e08bc60eb70b500f9e0e0a0010e0100200100f4a00b300b300fd3040048004fd3050e57b300b5a0e0a0e0f,0xd30601040e480e0fd2dc007fd11e005bb0e010140f91008440e480e3170014220f590e0fd2d60f8d0e0fd2dd0b3fd2e20c2b9008f4e80f350601b3fd2ea0f351,0xb302400bafd2554fd08c04bab94b9c2046f4e4fd3070641140e220200f3600fba01f6a02fd2fe0ba0c20f9e00fd308001010c27c2072a11a21aa43324648445f,0xd11044554334e0642421468441cf45451441446433218414545133141843242482813321e25fd30915513311823e2228cf32123253223e22213232323e423321,0x5151331311313313113e24221ce22129db18161618157f0b7d1175bd5a1bd12121bd16646461684814684f6661441421646216615252122121fd30a12f1a1616,0x1e622121121e10ce3606320220fd30c0606020532053202020202063220232280ce33200c1c105e1033032230e23030e22320322fd30d05050e2203033032230,0x303428cf32323232e08cf32253225323232323664336464646464334462423623632323e423325656483324344343343443e26e046642332335e143343443110,0x2203022683622525022066484861162323225e1433434432828488423325e14334344342cf32323232322532253232323232243324545433448242322323e423,0x3243343443e2086606880fd30c02020fd30e022057707550fd30f02020fd310061608120620086868085676062021160fd31102080202020e21fd31202fd3130,0x5680fd0bf650fd31402020802180cf12022021120101cf88fd315fd31622fd3175fd318fd0bf5fd31922fd31a28cf2fd21c22858fd0795fd2f422828cf25252e,0x4fd31b22fd31c522bc2552e20bd360632020202020fd30f060602053207320220632023203300c3404c3450fd146332031130e23030020020320320c3050e210,0x303230bc31130230323e2626836123253223e266428fd31d13632323e62831321616133131131e2331311351153e11831321281130229fd31e32e00fd30c0220,0x268620fd31125250220664646996116e033595fd14d5e14334394fd31f423236632e1fd3205542fd30a323e0232e0322fd312fd31b3232323e0232243324b84,0xb84545433443634623232323e3225e14334233243342332323e0233228363236263622322363232323e122f1a32323322fd30d3262322fd313fd31c3232323e0,0x22fc53326e2565623362fd32036322323323e0256562336233211024030244b734240fd30f0468440fd314474b540fd2e64e0a04e81144323244233447fd14d4,0x4554434438b3633424e264e233233445fd14d44554334e01102400468440cf454504404e211442553463241441e0c644313e0121e22121e301fd133316016312,0xd9221e201fd13330312010121511b31101fd14e30312114b14b144b2b25523b23e01e0b1b112525122b3221fd321262b2fd3221e121120b2db303220b20b25e1,0xb2fd1353032e0b211544313e041f131141621e021f133131261e8511551151e1fd1383131211fd14f1e1b311fd30a1e1f1313613211613461342121e22121e3,0x1ce31601631211544313e01121fd32301ce303120101511501fd13a30312114b1b141e0b1b11252512212e06d5446e056363e01e12121fd32326f07363626e3,0x56652e06fd13b3636226f1a32663628366326636283225322532323232323232322836326e3565623363262832836e0322532253232323232323232325656233,0x6362323323223e22668266825252e56e15676862628688656768626268652272552e2776e1557752527fd150776e1776e07e02727b3527d177527656e2566766,0x767656767665e2b35d95e3667667676567657575575fd14355d9b3511541441144313e01221121201fd151303121e3010115512151151e3bd1e101f4e303121e,0x346134212121e22121e101bd31601631211c344313e0211201fd1523031201012121511b31e101fd1463031211]) c l7 n7
  have l8_2:=lSF2 r_d_8_2 816 r_x_7 (dH r_P 5095 71 [0x4283232323232626836228cf32253225323232323664336464646464334462423623632323e4233256564334344343343443e2112142191e37f0b115bd1e3fd1,0xee1412ce110f83011011fd324fd325115fd32601101e1fd2bf41141e091fd3273312ce132292db966fd328595fd3295e12332664e0646fd25695536631e321fd,0x32a121661525212212616122f1a2e210f83212f260b2b2059fd32bfd32c995fd32d0220b2b2464644fd2579fd2c092b2b221e06615775192bd291fd32e291819,0x2f1a1e191fd32f1902269ce060db22f2600b2fd258b2fd08d05b2fd2c19f66502202b2920f83ce0fd33006060fd33105fd332707550fd3330fd3342a020fd335,0xfd336fd33702dbdb88062fd33820fd3390e0fd15302020fd33a0e0fd0b702fd33bfd33c0fd33d2fd3380b2050e2b20202202552020211614fd33e12191e17f0b,0x115bd1e36140910118110fd245117fd33f11f04fd34001101141cf118411411981180fd3281011610fd2451e08117fd34111f33fd34201101e061841cf1e041f,0xd1548fd15511611291191fd3431e07151e9068002668e0fd344cf06086868807687fd1556068081160fd330020fd345020fd3460080070f330e21fd3470fd348,0xfd3490fd2458057707f3350fd34a02020fd34b0218061606060fd34c0e080180fd34d107f330f33117010155fd32455fd32b7b6b6715bd177bd5bd5e0b3c7c7b,0x3b6b6774b67f0b47f66b6467845265b6b65977bd9272fd34efd34f1b61b616161e07b31bd117122121124fd309fd1101fd3259fd3291fd0c29fd32c1fd33f1b6,0x1b61fd341bde0a1fd3501b31b31fd3511b6b64b64b61b6fd25a4f4814b6f0b4f66b614414fd3091b64b6fd1561b6b61977fd352199191fd3531fd354fd3551b6,0x1b61e67b31bd1171e14551fd32655159fd32d1fd3401d71f311fd342bdf0bbdd11bd1b51b51bd1d7d745491d7fd25b4f3114d7bd4bd51441451d74d7515915e1,0x15c7151fd35615fd3571d7bd1bd51e6c7bd51bd51151e3214212191e37f0b115bd1e1b3140210011011b3fd35011c7bd11bd110fd2ee1e1bd411419119bd1e14,0x210011011b3fd35111c7bd11210fd2ee1e0bd1e1bd41441141141129119191e4751e602400bafd25c4fd09004babd4bdba02464bd060f4e44bd041140e22020,0xfd333020fd358020fd35900fd0b7001fd35a02fd35b0ba0ba0fd34a060fd35c060fd35d00bd0010105b37c7507022021120fd2eebd0218061201bd0fd35e14fd,0x1562fd31d13321e25fd15615513311663e2483213453243e22213632323e616161331311313313113e21210f1611fd35f11fd36010fd330012fd157110fd3390,0x118110fd346117fd112115be01101e061841fd361191f9311891161161e17fd158115bd1e4fd3621e0fd36321e291fd364813323327e157575e112ce232132fd,0x3652fd3662332727e05fd2c25546463723252e375161652122121121075e0155707220220077057575e10220754664551661221221251fd367152fd368775527,0x525225e03310f1113213210fd3330132310fd33a011011b3fd116115a0132310fd3591e0441e0bd43143121e22121e2fd3691e0fd36ac7221e221fd36b21e033,0x92d510f47313200b2b20595fd1175e10330b22464644f949553b2231e06612525122bd221fd36c22f1a1e12112331132312fd33c1e35fd11811551331e2ce136,0x132118115443214341ce1141821121fd36d21e6211251151e3fd1591e1bd114221f9f2fd32a19fd32ffd33b1f321e0fd3471fd34efd35315fd3561f191e0fd35,0xa1f9f16118f138424b81b8fd25f4fd09114b8fd2c34fd0ae514414fd36e16146fd36f12b81525212212f1afd36d1b8151e622151151fd3701e0fd37110ce1321,0x32106330132310fd33d0110115fd11a115503301e03421342121e22121e3fd30a115431431121fd372fd3732fd3223312fd20b31322f8e66fd3485fd3545d15e,0x123326646641e0661252512212244f95f18552326631e1221fd36d21fd37226fd37462552e2fd375fd376fd3772e09fd327fd20afd20c22cd9fd3389fd24b66f,0xd343fd3495fd34ffd35595fd3579f34229fd35b26e192fd36dfd30a266fd37825252e19fd21e62cd6e0f966f18656fd2c49fd0b0696269fd364662fd15a52522,0xfd36b2e0fd0c656fd0c869626522914021010f4a11b711b710fd34a0118110fd34c117fd11b11b5a011a110fd35d1e041841fd379141fd262118414114112919,0x1191e17fd158115bd1e381e271e03303301160110115fd11c115503301e061841cf1e05531631221121e05151e7211081181161061402100118110fd34d117fd,0x11e115bb01101e148114fd33e12191e17fd158115bd1e341cf118411411fd37481e2fd15b11412151e35711551e5511611711511541141415114151551121e15,0x1e021e4fd15c2fd15c3323327b6b6757575e12332b62342636242e11661e12212277b65fd2c5553b62322b6521513303300110115fd11f115511b310f3531320,0x1e1541441143143122112121e455121e70bd132132106330330011011b3fd120115a0132310fd35e1e0342134212121e22121e3bc4314321122121e243636648,0x36324646464646433432448336623632323e323e022836e03225322532323232323232323256564334344343343443e246464646466466454647464e35454566,0x25252554245224224244256565546476646242446e1422422442245424247424545424e10900600600d8007fd112005be0e210160840f2a090f1200890e37fd3,0x7a00f25fd37b0e21010e2180e06e006200968690f1257750220211240f2a66080e0990fd1050011669f41997fd37c79f4cfd37d4994944fd37e96699fd37f8fd,0x15d4f2a846e0429842686468d58d5457747f4c54fd2f542424fd380424fd3814fd360424d564684868468846464fd2f64e084484fd3614966f41977f4c49949f,0xd38244fd383fd3847687fd15d64684844647f4c4f4c4474e17e8676775505be077be5be5e0bec4c4be5fd385fd38655775070be0202fd387fd388077f1407fd0,0xcc7067805260e07be0be117022021120fd37a779fd37c07079007fd26470fb07e1079091170770f41f41bee0a0fd3890b30b30fd38a0fd38b1fd38c0fd38d1fd,0x38e0fd15f7070f41070be0e2fd38f10fd390fd39107f140f4170e210107be0fd39211701015d3be59bee0f14cc05500d3be50be0c4be50be51150fd37b9d39fd,0x37d0d305500d3fd26590fb10c4c4051150d3d30550be0b50b50be051fd3930fd3941505d30d3050e2fd395105fd3960e2101010106900c64090e0200b7002007,0xf14005be0e01010e3befd38900c4be00be0e0fd39701010e41be0be0010f1d464fd3980602400c6fd26640fb24c64c6044041140b7b702205befd3997cc07c4b,0xe5a0fd397be021fd39a0fd39b120e220200be00fd0df0fd39c102fd39d0c6be0bec60e210102be20be21120fd39e101be06090020e67050e01010ca4090090e3,0xbefd38a00c4be00fd3970e0be01010e41be0e0100fd2f546064fd39f060202080206060be05be707c450fd397be021fd3a00fd3a11202400cafd26740fd0614c,0xa4ca0fd2f744be041140e22020fd16000be00fd3a2102fd3a30cabe0beca0fd16100be001010220211201be0fd3a41060890fd3a500b29090e0d400d400d4005,0xf14005be0e0be0e0fd3a6010e35fd38b00550e21fd3a700320e41fd3a8500226282fd3a92fd3aa0603300b2b205e10330311302202d402e05cc02e05a02022a0,0x2022fd3ab3220e23030e23203205050e21030330311303031b841fd26819191161b81e1fd385fd38c115fd3931e101fd3a701fd3ac1e0221e001fd3ad0101810,0x21f0ffd3ae10e010151170e01fd3af1011be00424b81b8fd26941fd0624b84514414fd31f11fd36244fd3b0161fd3604612b81525212212fd3b1fd3b211fd3b3,0x2fd3b4f1b8f1b8121622fd3b41b8fd3b51fd0cc51e2fd3b611fd3b711d816121612212112551715fd3b871fd3b911fd3ba11fd3bbfd3bcfd3bd121fd3a112fd3,0xbea1d4fd3ac060900200df002007f14005be0e210c14090e4fd386fd38d005fd3940e31fd3ac01fd3bf0e41fd3c0fd3c100f1646064fd3c20fd3c3df02205fd3,0xc4fd3c57cc075fd3c65a0fd39b02020fd3c71fd3acf1b02400c1fd26a40fb34c145044041140e22020e2fd3c81fd3c902fd3cafd3cbfd3cc0c1fd3cd0f4d50e2,0x1010220211201012161e0f1b106112f0f0011021210110e016fd37e1fd26b1211633115fd38e11551331032101fd3bf311301fd3ce01510e13216361fd3cf363,0x232323216361d8321532153232323232e03361661565613313211fd363313632323e323323161613313211fd3d03133131133233237e0d27e057626723357575,0xe1b72b72332322332730502e275fd15f55063203260e0220211206050070050060050e250e05020e2102077070e45700550e25020e4505500c640062090e0be0,0x20020060e3b3fd166005a0e020e0fd16001030e220e0202020e01010e220e21be020010b2900690022090e0200800d40060e35fd16700550e32fd3b100320e2,0x80e0d405050e0be0e0fd3d1020e2202020e21002fd3d2500f1eb29fd38200b2900b2fd26cb20fd0645b29502202112008df80fd3c8060220fd387fd38f05fd39,0x50fd39c0e0fd3a201fd3adfd3b20fd3c81fd3ce00df6060fd3d3050500fd3d400fd3d52fd3d2f0f0b2fd3d60fd0ce50e21010220211201011b841fd26d121911,0x61233115fd16811551331032101fd3c9311f0f3113010121f0f510e010151150e01f381011be0e060200d400200600200df0e020e0202020e210c14090e45fd1,0x6900550e31fd3b300320e41fd3d75026692f1bf1b11066025250220e0f716fd3836f89626fd26ef172966335fd3905fd16a5e12332032202fd3ca33663125252,0x122102fd3d2101fd3d7550e1266fd3d8fd3d9fd3daf1b16e11252512212fd3d2df1f1f6fd37ffd384116fd26f61f1756fd07a616212fd32011fd36461221fd38,0x8fd39115fd3961fd39d1e0fd3a31fd3a81fd3b41fd3c0fd3cbfd3cc116fd3db1fd0cf61e2fd3dc11fd3dd1122121121fd3de11fd3df188688686565676e08668,0x86c465686e1557f1475be5a5e0bebec4c4bebe5fd3aefd3b5fd3c1fd3cd5e0fd15f55be862652be5c455fd3d65e0fd3db7fd0cc85c4be5bec45be5e0fd3e086c,0x4656865c4be50640069090090e1be00a0020020e17fd16b00b5a0e0a0e0fd16101010e0b700b70e510e17f14005be0e010180e270010680060890fd3e1080e22,0xd800d40020e15fd16c00550e31fd3b600320e0d800d40e51fd3dc0e05050e21500100]) c l7 n7
  have l8_3:=lSF2 r_d_8_3 816 r_x_7 (dH r_P 5456 112 [0x60900d400d80020020e0d80e0df0e17f14005be0e21064080e47cc005bb0e31fd3b7001fd3d00e41fd3dd80e311741715116151e15711551e50151170171152,0x1e201fd3e21021fd3e351010151e0210101e026673022fd3e4fd3e532e00f1402200660110220227b67b677b65b623357575e12332322332b6322b65fd3e0552,0x1510ba40900690020e35fd16d005500200fd3e600fd3e700200fd39e0e020e01fd3b900320ea1fd3de50e1800fd3e80e1550210e01010e060200fd39b00200fd,0x3a10020e0f380e0fd3e90e22020e010c34090e4b3fd16e005a0e020e0fd3a4001fd3ba00320e61fd3dfbe020210e010766065505020205070606056e00702020,0x502550522062006605656062026560500500220220e22020660660e26060220255202020330066002662806565603303623080e020202020203030e232032020,0x6080606060e26603602250225020202023660330322303030836063202020202080606020532053202020202366033006404646033031130e23030e232032060,0x60e2160360330311303037b0b07e5b0b07e5b0b07b077b07fd15fb077b0b0d377fd15f7b077b07b0e57e0b0b07e05e07b3b0b077b07e0fd3eab07e0ccb077b07,0xb0b07b0ab0b0fd3ebb0e077b0b07b077b0e27e123323357575e102cc232032fd3ec2fd3ed2332727e0546460502e275fd3ea55060637230e0220211223327e15,0x5fd2c65e032262ce362332322323232323323232323e3233255fd3eb5e032262cc362332322332252532233232523232322a32322fd16f322323323433217414,0x545133131134736324613232323e72215151331311317363216133131132523e222f053232322a3221ce361632323232321cc361632153215323232323232243,0x32174145451331311313232323e42332151513313113133131513232332342451741454514414511fd36744fd110161546125152521221251152551215221515,0x1e2511fd3ee11fd16c1615161221215125221215e01511f0611f0612151215523327e15e132262f0b36233232e0fd368323232323323232323e2233235e13226,0x2cc36233232e0fd3ef33225253223323252323232323232232332300700500500707070e55700550e2506040e420e31fd3ee002fd3ef70e150050e120300600b,0x30e3afd116005a00f0501034024020e0a40e420200fba0101020e21200142a3236323232e0683622fd3f0fd3f13227322532363232323232324233224c64c64c,0x64c6423342344323232323e02332323e02fd0e5c6b3c64334344343234fd1703443323e020440044040e0600b70e1b3fd166005a00fd16001030e120e0202020,0xfd0df0101020e21be0200102e0680622fd3f2fd3f30206020202be02270225020602020232023203300c6c60b7c6fd171c60330311302002003030020020230,0x320c60c6020e02010303230fd171311302303202464fd3f40603300fd271404545033031130220206060fd3f502250225022fd16f3220e23030e23203205050e,0x210303303113030343321fd272414f064513313211fd36934fd3f636324613232323e0233232233232322a32323221f061513313211fd3f731fd3f8363216132,0x31f0631132532322732233232322f0532323223220f113606320220fd39b0606020532073202232203300f97404f3745033031130e230300200202320322fd3f,0x90f37050e210303230f3731130230323216361fd3fa323232323216361fd3fb321532153232323232243321fd27441454513313211fd36a313232323e3233231,0x51513313211fd3fc3133131133233230f43332002400fd275404bc45033031130022a02020fd39c0e020303022032202320e22202b5002202023220bc050e210,0x303230bc31130230323234322323132232b5323232233221f4433211f62414bc4513313211fd36b31fd39d313213133223232322fd3f931bc1513313211fd3fd,0x313231bc3113322fd3fe332321441414114121e22121e301fd134316016312da221e201fd17230312c610303e021511b31101fd134303120e040400fd39b0020,0x200fd3ff0e020e0fd4000e1b3fd166005a0e020e0fd40101044040e52020e11fd3f7001fd3fc020e41fd3fdbb0e1320010f59332003300fd277404545044031,0x130220fd39e0e0203030022f050202032202320e2530320022020202320322fd3fe05050e210302520232115332e002b2b106b20db20e0b2b255332e0b2ce2b1,0xb1b225252e0b32e0fd402260b2db30322b22e40b2b205e10330322300b22640f47343200b2b205e103303223402b220240fd22240fd278f0a5533442b22fd403,0x2525422fd404224fd40522fd406924424424224ce26429db4fd24cb2646fd407fd40845fd409747554fd2f842424fd40a424648424ce24b2cd4b2fd2794f0ab2,0x4b2fd2c74fb454e224e0292b225252422424fd40b42fd4065b2fd173542242442422424424e10f47303202280fd3c80e020303020e0232202400f63404545033,0x31130e2202002002322fd40c05050e21030330311303030ce3606320220d4060602053205320202020232203300c1404545033031130e23030e2232322fd40c,0x5050e21030330311303030b1b2002b200b2b20e220060e0d405050e0b70e0fd40d0600df0e1df0e120e020e1500305050e22030b20900600fd3c80e020e1505,0xe22030b2fd403002fd27b0e220e0205050e0fd40e0e0fd40f02fd41000fd3d30e210050030fd24cb2606fd411fd4120d406020df02205fd413707550fd41402,0x20fd4150216081202200b2fd27cb20f0a5b2fd1745022021120d400d0002020e21fd41602fd4100b2fd4170fd0d250e22101202202112010152257e15575e36,0x57567227255252525525525522552e75575e36575672272552e15225225522552e157225e12e3022b32fd404020fd22333200fd27f905e103303223022020b70,0x20fd40e02250225022fd16f3220fd3d40e020303020e02322023205050e22030330322303030303022a020020e33030303022fd4022fd405020fd22433200fd2,0x80905e13223022020fd40d020fd40f02250225322fd4180fd3d50e02030332202320505020332230fd2f8360632020202020fd41406060205320732022023202,0x3203300fd281404bc450fd2f932320fd17531130e2303020202020320320bc050fd41902020f4b01030532320bc311302320232fd41a2fd1752e2fd41b2f4b25,0x2bc2e2fc622f26fd24dfd282fd093fd0935fd2c9fb852fd321fd36c2fd3d12fd0dd25252e0fd41c22fd4185fd41dfd0dc52fd41efd41f2255232323228322023,0x3232033002e0fd40600f4933200f64905e10330022fd40c020e0fd410020202020022fd4180fd3d20e020303020e0205050e23303266362d53223266362d832,0x2532253232323232e0f073326e2565623363262f1a32f0f36322323323e023232322fd40c565623363262f4f32332322332332302e0fd40b003300fd284905e1,0x3302332022020e0fd416020202020022fd41c322fd4210e23030e132205050e23020330233202303232431fd285414545133131134db3324323132323323323,0x22322fd4221515133131131df33211331311323323e222fd176332323225b1b2b1b25b2e35e1b16b15b2fd4175e075e0a0525b160b165b2fd42355b5a55bcfd4,0x1d565b2fd3d655b0b00b2df30352bc5e20505e0bcb25500b0e1033035530640040b29090020e1200b700200fd4140e270b50e0a0e0fd4190200fd39c0e120e3f,0xd177010e3bcfd16700550e0203bc0e220024b14b144b2e31e0b1b112525122b7221fd41e262b2fd4241e121120b2df30322550303e05e10b2fd178303220e0b2,0x900d800fd3c80e020e25fd16700550e22064004fd2860e55050e0bb0e0fd41f02f4f0e210050e13e043321b84145451331432141f9f344633fd2894544141fd,0x36e432432424e024f0724fd42544b854454e1fd4264e1fd4274433233414b8154541331341f13143244d533b84544141fd36f443643224e06424b844b154454e,0x1fd4284e1b3440f9f30320220fd3c90e020303020e02322803300f6e404545033043340e23030e1322fd40c05050e2301033023320230323234323132323e222,0x32281f6541454513313211fd36d34f073324151513313211fd42931f0f3321133131132332323323322fd17933232322fd40cb8b84b84b85b8b8b15b155b0b05,0x3535e1651515e0f06b855b85fd42ab85fd15fb15b15611b0e155a5e1713315321b81fd42b3b85fd42cb136532b1565f06f065fd17a55b55a5514414114414114,0x1323210101213311f06fd168115511032101fd42d301f3813203211b7f06113310e010121b511701fd42e0101f381011a0e033002e1fd42f2fd43000b8b805e1,0x3302332020020e33030e132202fd4310202020e0232205050e2360160330233202303241414114411421e06121f1b3131251131311f1b1e1633511551151e1f,0xd17b1e1b711fd17c313121e1fd43111f1b31611631214141132312fd43233115fd16811551331e001d4136032118414114411401021fd429215103211301d410,0x11821125115010101fd17d1011bb0e0f32404fd4330fd3c90fd43400fd435fd4360220fd437fd43805fd4390fd42d0e0fd43a0fd3c916018f1b802400b8fd28c,0x40fd0914b845044041140e22020e12f4ffd4290b8fd42a0fd0ed50e2fd43b16016fd43c022051150fd43d101fd43e1b841fd28d121fd42511b81323e0010121f,0xf3315151331032101fd3c93116510101fd43b132032151150e01fd43f1011fd4400041b8123313351511331311f1b113211d8b8121b811b13321e06151e2fd4,0x3c113613251151e1fd4411e1b7115756565e12e15e075656552e0572e155225e12252257e15575e072272552525252252e75575e072272552522525e12e20330,0xfd2924045450244fd44200f6a332043340e230302002002002032205050200fd44300fd42e002003010220033025332202232202320322a]) c l7 n7
  have l8_4:=lSF2 r_d_8_4 816 r_x_7 (dH r_P 5672 53 [0xf193032020200220fd42d0e02030302202320322a03300fd293404f0645033043340e23030020023220f06050e230103230f062b533220232032243321f9841,0x454513313211fd37034fd42632324fd42813232323e3223232322fd179151513313211fd43d31fd43f32321fd4411331311325323225323323322a32231313e2,0x1313131332332322f0543321f994145453211fd37134fd42732324b313232323322323232215153211fd43e31fd44032321b73113253232253220060300fd33d,0xe35fd11a00550e21fb6042004200f470e22020e21f9f00540e01fd44442ce3236323232e0683622fd445fd4463225322532323232323232364233224c14c145,0x45433434242323232323e32323322fd4475e14334344343343443e202262ce060db33200b2b205e1033032230220206060d40225022502022a02022fd16f3220,0xdf0e020303020e02322023205050e2203033032230303006040400fd4480e15fd16900550e21fd3b3040400fd3c80020e0202020e21fd3c940e11fd449500330,0x226282fd44a2fd44b060c1c105e1033031130206020202002003030e22320322fd44c02d402250225020202020232023605050e21202303303113030323327e,0x15575e027363226233232232323223223323232323e55575e02736322623323223252233232e1332323232323232323e103300fd29640454502464fd44d060fd,0x2fb332031130e23030202020202002002320322fd44e050502060fd44f060fd4500020010302252502033031130220232023203202343321b841454513313211,0xfd30a34d536324613232323e3223232322151513313211fd43131d83632161331311325323225323323322f053232322a322322fd4210fd20a30320220fd3ca0,0xe020303020e0232323220230323203300fc732320cd0f9a905e103300fd3d7020d002053205320202020205050e2330322fd4221fd20b31321fd3cb313213133,0x23e023223234323132323e2221fd2984145451331321fd3231fd3723215151331321fd4511fd45232133132151532323232322fd453fd454fd444fd20c2cd2fd,0x447fd449fd3cc2d02fd44c52522fd3f92e0fd44e2fd4552fd4562fd4572fd45825252e1fd24ef9bfd094fd0945fd2ccfb95fd2fc22fd0c15fd459fd0de5fd45a,0x22fd0a7522bcc1b1b15e1c1fd3cdb15b1655b0575b05a0c1d43b160b16352f375b55e0c1c14c14c155b0b003035e1fd4590505e0f37c15500b0e103303113040,0x40e1fd39b00200b70020e22020e0a0e0fd45001044040040e61fd45a0e1f37fd16900550e0103f370e220011414121316131212121e301d43160163124141141,0x121fd45101d430312510303e0511501fd17e303120e1d400200600204040e220e0202020e21fd43104040e020e0fd4480e15fd16900550e2140e11fd45250e13,0x3623b16626d5226b1b1625252e333636326e05336326362f0736326e2565662fd13b36326632662f1a3662e3fd45566226e0342636244266fd45b25254224223,0x342f0734326fd24f66fd45c5fd45d5d15e12332232692f1a343432fd29bf85553323293fd3d82442424fd4562fd45e226b1b16223623b16626d825252e36e833,0x6226f0f36362e4fd45733653363263565662fd17f36326632662f4f32e066fd45b6e011302636225250220e0fd24f6fd45f6fd2282fd29cf852fd37812f0f313,0x26335fd4605fd16a5e12332032602f4f313312110101fd4585533032030052257e15e4657567227255252525225225522552e75e46575672272552e152e15225,0x522552e157225e12e36b1b165566b16b156fd15fb05a5b05753626b163b1656fd4615b55bc556e756fd3db66b0b056f0f36362bc5e2fd459656e1bc6e15fd462,0x56b0e1bc336632665fd46335bc4664113022b7b732e00f380660272b520fd0df2e0a0e044f8c6fd4646fd29ff84fd2fd22921fd39d323121e0221fd0df0101fd,0x45a335fd465bcfd16afd07bbc5566032202fd4663bcbc6336002bc02fd46702363232203228360206263602323203300fc8332002622fd4682fd469006605656,0x3300202022fd46a00fd3dc0e020303020e0202f4f0202020e0206060e23304b1b141e0b1b11252512212e06d8446e51e12121fd45126f0f36362656363e0566,0x52e06fd17f3636226f4ffd46b2fd424f8e66fd46c12fd3cb31322335fd46d5fd16a5e1233266466411066025250220e044fd2a0f1826fd37461e1021fd42901f,0xd4525503266325520202fd46efd46ffd4700fd24b60fd471fd4720fd473fd3cafd3cc00d00fd4740220fd475fd47605fd4770fd4660e0fd478266fd45e2fd429,0xfd43106e10252502200fc962fd180006fd2a160f1856fd0c7606200fd3dd0e0d002020fd3fd0e0fd0ec06fd4620fd0f560e2220323232202303223250322a320,0x2032232020fca33200fd2a5905e102e0fd47900fd2fe33200fd3de0e0203030202022fd47a0022fd3fe0020205050200fd47b00fd4670020022003300223220f,0x343032022fd3f9002020fd4660e0203030223232322023032232b5023232200fd22c33200fd2a6905bc9503300fd3df0e02030302020022fd0f10bc050e23230,0xbc32626836228d536632626836228322532253232323232323232283326e256562336362322366263232253323e02323e0256562336362323323223e2886688f,0xd47cfd3cd55fd47dfd47e557cc75bb5a5e0bbbbc8c8bbbb6e086565676e0866886c86568655fd3ea55bb8665bb5c85e0fd42a55fd4627bb85c8bb5bbc85bb5e0,0xfd47f86c865268625c8bc5b0bfb0b6b0b0fd480b07b0b0b6bfb6b0b67b6b0b6bfb6b0b67b6ccb0b0ab07b0b07ab6b0b0bfbfb6bfbfb6bfe0b6bfbfb6b6b0b0bf,0xb0bfb6b0b6fd3e0b0bfb6b0b6b0bfb0e65e0b6b3b0b0bfb6b0bfb6b6fd47fb0b6b0b0bfb0b6bfb6e0fd181b0e22336e25656326628282f0b3623363262832363,0x2323323232323e3233256563266282823623363662e03632252532233232523232323232366323323184616481d45212fd481df18161612157cc7cc175bb21d6,0x12121bb166464616414646144148118416615e115c8151fd42b15fd46316161e361161c8515bb17157fd1811bb11bb1040e3600b3007fd11b00b5a0060101408,0x40b7040b70084040e77fd48200dcf000e010180e270014b784b792429fd48342686468b78a457747b7546464248424fd4844b7424fd22d64684868468846464b,0x74e084484fd37949668977b749b794fd182944fd4647687b3646848446477b347b74474fd4854e0b70440044040040e12002007fd16b00b5a00fd161010100b7,0xb70e110e1b7fd48600c4be0e0101b70e2b70010b796069fd4870b7be0206060a05b7707de5060b72020b78802b7b7fd488fd4890b72b72fd48a02200f02b79,0xfd0839f029de02202f02920b70e0b702020b70b700fd160b702020f02b70b7de0e2f020202b720b72b7de20fd48b202b707400fd482474b70707b340fbe4747,0xfd2ff44b7041140fd4860b70b70fd1830e270b700b700fd183010fd4650ae30770fd48c1b70fd48d1b707b30a707a0a070101077a07b71170fd48e101b70408,0x40fd48f0044040040ebd600d6007fd16b00b5a00d6010e1b7fd48c00550e01b70032b70e2200103300246284fd4902fd491060ba4045450f9e33203113020202,0x20e23030e23203202d602e05cc02e05a02232205050e2103033031130303424f031f03b741fd0874f034da144141144fd492161b74612f031da2b7212b721fd,0x1842112b7fd493b7fd494121b722b7f0f1f03b71b7da1e2b711b711a16121612b721b72112da51715b771b7fd49511b71b718b78121612b71d6b704040e32002,0x7fd16b00b5a00f2701044040040e9b7fd48d00c8bb0e11b701b7b70e2b70010f4a46064fd4960fd39b02020fd49702205bbfd4987cc07c8bb5a0fd499bb1b7,0xb702400c3fd2a740f014c34c3044041140e220200bb00fd0e401fd42d02fd4660c3bb0bbc30e210102bb20bb21120fd49a101bb3216361fd49b3232323232163,0x61a321532153632323232243321b74145451fd3013321311313232323e6151513313211b73133131133233230680060840fd49c080020eb200a00d60020e17fd,0x16c00550e11b700320e070b50e0a0e0d60180e3100200104040e3d600a0020020e17fd16b00b5a0e0a0e0f2701044040040e97cc005bb0e11b7001b780e51700,0x102400f8d44fd48500bafd2a840fd08c4ba4ba0fd2e644fd49d041140fd39e00fd48b0e320200f3800fd0df01fd42e02fd4670220b7fd48e0c9b9008f2780fd4,0x9a0601b7fd4950fd49a1b70bab90b9ba006f270fd49e0601010c97c9072a11a21aa020202020e230303030e232032028cf228cf0225022502020202366060606,0x60e11620236565608332031130330311303030e03306e006605e103303113033040262860208805e1033031132e344252542246e04464224fcb22429fd49f48,0x664688457747554f6b42424fd4a0464648424f606242684868486845684fbd654fd30342424842484cf4296625252422424fd42f42fd46856764624244642242,0x4424e10330282808805e103303113020202020e23030e23203202cf022502250202020232205050e11820232033031130303fd4a122fd4a2cf88fd3445fd4a3f,0xbd5fd4a422fd4a528cf2fd3e12825252e4fd43022fd46958fd0e05fd49c22828cf2522bc2552e20fcb3606320220d40606020532053202020202063220232280,0x3300c1c105e1033032230d40e0203030e22320322fd46a05050e220303303223030306080e35fd16c00550e216060840cf00840e95050e21605050e218032040,0x40e282805fd4a60550e118203300282cf42024545033031130e23030e2320320250220e1322033031130303084606480d402020df022057cc7cc075bb5a0d602,0x20bb16606400684084646044041140e22020e21fd43102f4f0680bb60e22161620220211201010f6b360632020202020d606060205320732022063202320330,0xc3404c345033031130e23030020020320320c3050d60020010303230bc3113023032433636628423646461331311341143e12323e62831323253223e266128f,0xd4a71331311351153e118313212832663628366326636283225322532323232323232322836326e35656233636232836e0322532253232323232323232325656,0x233632628323323223e22668266825252e56e15676862626865676862628688652272552e2776e17e152527b7776e1556e07e02727b3527b777527656e256676,0x6767656767665e2b35da5e3667667676567657575575b755dab35]) c l7 n7
  have l8_5:=lSF2 r_d_8_5 816 r_x_7 (dH r_P 3299 94 [0x4114411441141221121201fd1853031251e40303e015512151151e3bb1e101f273031200141412121316131212121e101d6316016312414114211201fd186303,0x12c310303e02121511b31e101d6303120e16040e3fd34d007cc005bb0e216048004f610e57fd4a800f04fd4a90e2140cf00840080e1144604f6140484fd4aa49,0x48447fd4ab44f6dfd4ac4e30e02400468440cf4745044041140e0440fd15400114fd4718fd18744644f6184f8a92429fd4ad42686468fd3158cf457747f6d54f,0xd30442424fd4ae424846464fcd64684868468846464fd3054e084484fd33e49668977f6d499494fd4334fd46cfd4727687fd18764684844647f6d4f6d4474e10,0x204040e12007cc005bb0e21fd3b7040400d40e0fd3c30e1fd4affd4b0005fd4b10e2140e11fd473fd47c0e11060fd4aa00d40020e0df0e15fd4b200550e2604,0x640fd2a90e51fd4340e42020e316002f4f50e130b20900200fd3c30e0fd09c0e1fd4b3fd4b4005fd4b50e2b2064004fd2aa0e57050e0bb0e0fd4b60018002f4,0xf0e21fd43500fd47d0e120f8ab269fd4b7060fd23422fd18800b2fd2abb20fd08d5b29502202b2920fd3c3d40206060d405fd4b8707550fd3ff0fd4b92a020fd,0x4bafd4bbfd4bc02dfdf88062fd47420df0e0fd09c02020fd4000e0fd0ef02fd436fd4320fd4482fd4740b2fd47e0fd0f750e2b20202202552020203300266282,0x82cf060660565603303113020202020e23030e232032028022502250202020236606060e116202360330311303037b6b67fd4af55fd4b35505bb077bb5bb5e0b,0xbc8c8bbb6b6774b64b64646070bb0202fd437fd4750b67cc07ccb6067805265b6b650e07bb0bb117022021120fd4a84b60b64fd4ab0fd4b00fd4b20fd0fe0fd4,0xb40fd4a6fd16cbbe0a0fd4bd0b30b30fd4be1b6b60b6400b6fd2ad40f484b64b6044041140e270fd4bf0e21fd4380fd46dfd4760b6cc0ccb60e2fd4a61b61b6f,0xd18907bb0bb11701010fd4a94d70f314fd4ac0fd4b105050fd4b5055bbccbbcc0bb0b50b50bb1d7d705400d7fd2ae40f314d7bb4bb5044041140e25050e21fd4,0x3905fd4770d7bb0bb50e251d71d750c8bb50bb5115010100204040e32007cc005bb0e01b704040e5bbfd4bd00c8bb00d60e0fd4990140e2bb0e11bb00104040e,0x5bbfd4be00c8bb00200fd4990e0fd0aa01400440040e5bb0e710750e11011002400bafd2af40fd0904ba4ba0fd304464fd4c0060fd30644bb041140e22020fd3,0xff020fd4c1020fd40100bb001fd43a02fd4780babb0bbba02060d6060f2700fd0aa0010105bb7c8507022021120fd499d60218061201bb0fd4c211fd1892fd4a,0x71414133215fd18915513311663183213e2153213e22243364646133131132323e613313113e2141412151e15711551e301511601711541411415010251e2015,0x1011551e0210101e0b72b77b6b6723323357575e12332b6246640220302636201102202277b6522b65fd47f553b623215104040e55fd16d005500b700fd49a0e,0x2001400440040e550e730550210e01010e1d600200200604040e5b3fd16e005a0e020e0fd4c20104040e420e0202020e0140e2bc0e1320210e0123362836326,0x61661565613313113366136e032323e323e02183616322532253232323232323232321616133132118313313113e256261661565655161766162121161661525,0x25512152212212112166166151617161e351516e0122122112215121217121515121e105565fd18a060fd235225007705e1022025520550506060fd18b05e002,0xe00502020bc025505220fd3e20e050250520bc0e0502505205050e25020220255202023226362d53223226362d83225322532323232323232322fce33227e15e,0x1233232232fd3e33232232253323e023323235e12332322323323223e223322d53632267e155fd2cf5e02332322332e0323232253323e02323e022d836263225,0x322532322f0532322a323232323255fd4805e02332322323323223e20f0e363206033007705e1033032230220f140606020532053202020202023202320e2320,0x53020e0202303205050e220303303223030300ba454402440640f4e40e0334224420303424b1ba4420ba044554455424e2bd4404f4e303424e131130e03300ba,0x40454544640f3534320311300fd2b6454402440240fd3074033422442424bafd4c3442455424e7224fd23a22429fd4c44fd250ba646fd4c5fd4c645b3747554b,0xd46424bd424648424fd23b24bafd18c4bafd2b74f0cba4babd4fd08254bd4e0bd424e0292ba25252422424fd44242fd4795bab354fd49d22fd0aa42442422424,0x424e10fd23a3606320220fd3e706060205320532020202020232202322a03300fd2b8905e1033032230e2303020e0202320322fd47a05050e220303303223030,0x3ba00b1ba0020ba40ec50e020e0600f270e2305500550210e1d60100f270e12010e01030ba040e450500600fd49a0e0200103fd2b900bafd4c30020e750e020e,0x200fd49e0e030550210e01010e0fd250ba606fd4c7fd4c80fd3e702020fd4c902205bb707550d606020bb0216081202200bafd2baba0f0c5babb50fd30822bb,0x21120fd3e800fd18d002020e21fd44302fd47b0babb0bb50d60e0d60210120220211201010f353032020e020fd49a0e020303022832203300f6840454504403,0x1130e230300200203203205050e2103025202321153322006030e7b3fd120005a00fd35e01b304200420e620200f350100bc40e120210e0142bd3232323232e0,0x683622fd4cafd4cb32273225323632323232323643324c34c34c34c342334234242323232323e02332332332bcc3b3c34334344343234bc3443323e0202262fd,0x4cc060fd23c33200fd2be905bc95033032230220206060fd4cd022702250202202022fd16f02322a023220fd3e90e02030302020022032202320bc050e220303,0x230bc322302303200604040e5b3fd16e005a00fd4c201b704040e320e02020200fd49a0140e2bc020210e0103300226282fd4ce2fd4cf060c3c30b7c3bcc3033,0x3113020202020e230300200203203202d60227022502060202023202360c30c3020e0201202303230bc3113023032]) c l7 n7
  have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa l8_3 (LNa l8_4 l8_5)))
  have n8:360=r_d_8.length:=by decide +kernel
  have l9:=lSF2 r_d_9 360 r_x_8 (dH r_P 2949 37 [0xd5e08e0f6ff088e1fa1f2aaafa2f70f39f39f0ed1af1dab9fa4f52ae1f16f1ef71f1ffd1adf53f72f3bf73f7488f15d5d58e1f3c8f128a8fd1b4f0ef0e8f208a,0x8fd1b68f3d8f5488fd11daf3efb5af3faaf36f2bfa6f0df22f55f40a8fd1138f758a8f768f778ae2f78af2cf56af79a88f1528686886e15676862626862d5886,0x625252e6686868685a685fd1c9682fd190682a682fd1ca682f576856768626268652272552e268e0f08688d5686887a687d1688f81688a688f58688f23688686,0x688fd19168687687fd1926868686868668f0077f00fd1cff00f00fd12afd1d0f7af11f427687fd193686868686f007f007f007f007f43f00f44f008f3c686868,0x8fd191686868876768f5968688688fa768fd1d8668e0f1568688f5ab777b7f5bb3b3fd139f7bf7cf45f5c68876768fd1df68688688f7d67a687fd1e168e0fd19,0xfd19068e0ab9688f7e688f7f68b37b37b77b77fabb3facb38fd1b46868686e0878a786868e0b968688688f2d68668a7fae7ab98f1568688fafb9aafd141f24f,0x5df2efd1ec767668686868868686867d18a7b9ab97ab97a7fd1ed8b9688a688fd1ee688fd1ef68b9ab9ae1fd1f0f52b3f15f36d5b3fb6fd1f2f818e1b3fb7aab,0x3fd1f4b9f39b3d1ab9ab98e0fd1f5fd1f6b3fd1f7fd1f8fd1f9b3fd1faf208fd1338e0f598fa08a8b9b3b98e0ae088fd1fb8fd1fc8fd1fd88fd194ab3b3ab9ab,0x9af36f36f82fd1fff83fbba8b38b9fd2028ab98fd2038fd2048aab9aab9ab3ab3b9fbcab9ab9f30f5ff472f1f2f152d52f9f2f588fd20a8fd19128fd20bfd20c,0xfd20dfd20e2a5f392d15a2fd1f62a2a2fd20f288fd1b6228e258fd1105fd1fb228e0fbff30f5f28fd2112825252e4f8622fc058fd14d5f8722828f882522bc25,0x52e28686e086867687fd1956868688fbf886868e0668fd15c77fd15cfd216b3b3fd14ffc1fc2fc3fc48f158f1568688fd21b8fd21c76768686868668686868b3,0x7b37fd15c7fd15c77a68687fc5fd21eb3f89b38fd1908fd19068688a8b98f478f30f5ffc6f49f3bfd222f15ced5fd223fd224fc7f238e1fd226fd227bdafd228,0xfc8f39f39f0bd1bdfc9ab9fcafd1f9bdabdafd22cfd22d8e0f3d8ce8e0fa78cf8bd8f2df0bf0b8fd1fc8bd8f30f5f8e1fd22efcb88fd196bdf60fccbdf8abdbd,0xfd159fcdfd234fd235fcefd237fd238bd8fd1588fd2398bd8fd23a8fd23b8bde2fd23cbdfd23df8bbdfcfbd688682f4a682f1568686868685f8c685a682a682f,0xd19028fc68626e2567686262868e0fd22e86625252e656768626268652272552e2f8df0888f61fd24488f548fd1578e0fd1d888f12be8fd1128fd1fd8be8fd21,0x18fcb8e1d8e0beafd245fd246f3af3af14ccbefd247ab9fd248f32beabeaf8efd24bfd24cfd24dfd24efd24ffd250f8ffd252f908f1c8e0d8d8bef91fd255bef,0xd256bebef38fd257fd258fd259fd25afd25bfd25cbe8f93f14f148f948be8fd25f8f958bee2f96befd262fd263befd264be8626e386868685676862626868f1c,0x868282d885252e66885676862626865a685fd265682fd199682a682fd266682fd2676852272552e2f3e227e257fae75b97f39282d178b322727f602f912725b9,0xa5f502a2aa2e557fd26875b97f3a282cc78b922727fd26925b9f50522725522b92a2a2f052fd26a2fd26b2fd26c2fd19b2e17d158785f395aa7cc58785f3a5f5,0xb97b95a7a5b95f505fd26d5f505fd26efb5557e25775b37a757fcc5fd2555755a5f505b9ab95a5e3775b97a757fd26f557575e2ab95fd270f52282fd271fd13,0x38f3f22fd133fd1cff5bfd127fd127ab9fd116ab922b92fd216f8a22aafd272f3228fd13482f97aa2b9e02a2f05f052fd2742fd2752f622fd277fd2562fd1722,0xaa2b92a2b9a2a2f052fd2782e0fd279ab9b9ab922fd1342f63fd27b2a2b92ab92b9a22fd27c2e0b92f1ffd27d8fd27efd27f28f2bfa622dbdbfd1d0f7bfd128f,0xd1285f24fd1175f8222fd1352fc1fcd22fd280fd2812fd24dfd282828f64fd2842a5fd2852f505a2fd2742fd286ab92a2fd287fd288fd2892f6ef65fd257fd25,0x82df2df52522fd2782e0fd1762fd28cfd28d2fd2802f6e5fd28efd1675fd28f22fd1782fd290fd2912522bc2552e2f0d22f13f7af7cfd129fd1295f5dfd1185f,0xd1ff22fd1382f86fc2fd234fd2352fd292f15282d5fd2938fd2592f1b25252e3fd28cfd28d2f982f992f65f995fd296fd1685f9a22fd17c2fd298f9bfd29afd2,0x9b2fd29cf1c282d8fd29d8522f0625525a2fd26b2a5fd29e2fd29f22fd2a022fd199fd2a1fd1992a2f052afd2a2b92fd281f98fd2a3f3b28ce82fd2a42fd280f,0xd2a5fd2a6f8f28d482fd2a75a2fd2a85f502a2f622a2a2fd2a92f98fd2aaf2222cef11f45fd12bfd12b5f2efd11a5f8322fd13a2fc3fce2fd25a2d425252e3fd,0x2802f982fd2abfd2acfd2ad5fd2aefd1695fd2af22fd17e2fd2b0fd2b12522f372552e3d5fd2b2828fd2b3f152f99fd2aa2d8fd2b4828fd2b5f1c2a5fd2b62fd,0x19b5a2f052a2a2fd1992f6efd2a5f55f4022f07f07f42f5cfd12cfd12c5fd1ecd15fbb22fd13b2fc0fc4fd237fd2382fd25bfd25c2f0f2f0f52522fd2792e0fd,0x1792f6e2f992fd2abfd2acfd2ad5fd2b7fd16a5fd2b822fd17f2fd2b9fd2bafd2bbfd2bc2522bc25522f6822fd2be28686686686767668686868868686868f93,0x6688a7fd2687ab98f1c68688fd2bfb9aab9fd28efd296fd2aefd2b778a786868e0b968688688fd2c067cc8a7b9ab97ab97a7fd2c18b9688a688fd2c2688fd2c3,0x68b9ab9af758fd19c8fd2c4f8188b7fd2c58e1fd1df88fa0a8fd11b8b9fd2028ab98f878fd2398fd2c6f32b7f1cb7fd2c7f38d8f9488fd172ab9b9ab9ab9af38,0xf38fd28ff9afd2affd2b8ae2b7fd2c8b9f3ab7ccab9ab98e0fd2c9f9cb7fd2cbfd2ccfd2cdb7fd2cea8b9b7b98e0ae088fd2cf8fd2d08aab9aab9ab9ab9b9fd2,0xd1ab9ab9f762282f5888fd2d2fd191fd2d3fd2d4fd2d5fd2d628e258fd11c5fd20322828fd23a22fd24d2f1c2fd2d72d8fd25f2825252e4fd29822fd2b9fd2d8,0xfd2d9fd2da2a5f3a2cc5a2f9c2a2a2fd2db28858fd16c5fd2cf228e0fd2dcfd2d8fd2d928522bc2552e28686e08668767686868686686868688668b777b7f63b,0x7b7fd17bfd290f9bfd2b0fd2ba8f1c8f1c68688fd2dd8fd2de7687fd19d6868688fd2dc8868688b77b77b77b777a68687fd2dffd2e0b7fd2e1b78fd19e8fd19e,0x68688a8b98fd2da8fd2e2f238e1fd2e3fd2e4fd2e5f8ffd2e6f1cd4d8fd2e7fd2e8fd2d8fd2d9fd2e9bbafd2eafd2ebf3af3accccbbfd2ecab9fd2edfd2cdbba,0xd6afd2eef198e0f778fd19f8e0f7d88cfbb8fd11e8fd2048bb8f888fd23b8f9588d4bbfd269fd26fbbfd27bbbbbfd17dfd291fd29afd29bfd2b1fd2bbfd2bcbb,0x8fd2c0cccc8fd2d08d68fd2d8fd2d98e1f34bbe2f35bbfd2f2fd2f3bbfd2f4bb68686868682fd2f5682f1c688685fd2f6685a682a682fd19e28fd2e98626e256,0x768626268686625252e6567686262868e0f3452272552e2f78557e25775b37a757fd23c55f39787d158f96575e2b95a5e3fd2f75fd26b5f505fd2f85775b97a7,0x57f3555f3a787cc5857575ab95a5fd19b5b9fd19b5abc55b97a7b95a5aa2d178287f392f502fd2f92fd19b2f6a2cc78287f3a5fd19bb92b92a2a2b92aaf2c227,0xe257fd1ed75b9b322727fd23d2fd2622725252e657fd2c175b9b922727fd2f2252272a5fd19b5afd1432e1f5622fd151f43fabfd12ffd12f5b9fd11f52fd1f6f,0xd2fb8fd2fcfd2fd28b9fbc22f4ef4e2fd21ef8b2fd2632fd185252522fd2742fd1992fd2fe2f052fd27c22b92e0fd29f22f685b9b952f9cfd2ff8f9efd30128b,0x9fd2d122f27f272fd2e0fd2f322a5b95a2b9522a2a55a22f6bb92aa2ab92f6b2afd303fd1f928fd14682fd3042f622fd1992f052fd305fd306fd2cd28d682fd3,0x7aa2b9bcb92a2f6bb92aaf7922fd152f44facfd130fd130ab9fd120ab922fd1462f89fcf2fd2642fd1862a2b92e0b922fd16f22fd2a022fd2beab9b9ab922d6,0x2fd2e1fd2f42a2b92ab92abcaa22f6b2a2ab9]) c l8 n8
  have n9:29=r_d_9.length:=rfl
  have l10:=lSF2 r_d_10 29 r_x_9 (dH r_P 57 42 [0xf6ff08f15f15fa1f2afd191fd191b9fa2f39b9f70b9b9fd190f1dfa4f52f16f1ef71f1cf1cb9f1ffd1adb9f53b9b9fd199f72f3bf73f74b9f3cf3ab9fd1b4b9b,0x9fd19ef20fd1b6f3df54b9e2f3eb9fb5f3fb9f2bb9]) c l9 n9
  exact lSr2 r_B l10

def T_raw:=14756269555332087802
def wit:Circuit:=⟨[⟨.or,[3,4]⟩,⟨.and,[6,5]⟩,⟨.or,[0,2]⟩,⟨.or,[8,3]⟩,⟨.and,[0,1]⟩,⟨.and,[10,2]⟩,⟨.and,[11,4]⟩,⟨.or,[12,7]⟩,⟨.not,[13]⟩,⟨.and,[1,7]⟩,⟨.or,[15,14]⟩,⟨.and,[16,9]⟩],17⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 12:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):12 ≤ t:=by
  by_contra! hlt;exact tS1 (T:=T_raw) (Tp:=r_T) (V:=12) (p0:=8) (p1:=40) (by decide +kernel) (by decide +kernel) r_B (by change Lw true r_R r_T 11;exact r_L) h hlt
end PEqualNP.Outside.V_meta_128495__k12
theorem PEqualNP.Outside.V_meta_128495__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269555332087802 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269555332087802 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128495__k12.upper, PEqualNP.Outside.V_meta_128495__k12.lower⟩
