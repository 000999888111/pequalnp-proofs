import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129489__k13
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
theorem zN {P:SD→Prop}:∀ s∈([] : List SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:List SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)
def mDGo (W:List (List Nat)) (p c:List Nat) (a:List (List Nat)):List Nat→List (List Nat)
| []=>a.reverse
| x::r=>if Nat.blt x 16 then let s:=c.reverse++(if Nat.beq x 0 then [] else p.drop (x-1));mDGo W s [] (s::a) r else mDGo W p (jl W (x-16)::c) a r
def mD (W P:List (List Nat)) (t k:Nat) (ws:List Nat):List (List Nat):=mDGo W [] [] [] (dH P t k ws)
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:List SD} {C:List (Nat×List (Nat×Nat×Nat))} {mts xts:List Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (C16:List (List fB)) (K16:List (List KwM)) (h1:C16=t16 t.cuts:=by rfl) (h2:K16=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K16:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:List (List Nat)) (nl:Nat) (nx:List (List (List Nat))) (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by rfl) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def WD:=[[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0xaaaa0000aaaa0000,0xfffffffff0f0f0f0,0xaaaa0000aaaa,0xf0f0f0f00000000,0xaa00aa00aa00aa00,0xff000000ff000000,0x5555000055550000,0x3300330033003300,0xcc00cc00cc00cc00,0x5500550055005500],[0xf0f00000f0f00000,0xffffaaaaffffaaaa,0xfafafafafafafafa,0x5500ff005500ff00,0xcccc0000cccc0000,0xa0a0a0a0a0a0a0a,0xf0f00000f0f0,0x8888888888888888,0xff000000ff00,0xfafa0000fafa0000,0xfff0fff0fff0fff0,0xfcfcccccfcfccccc,0xa0a0a0a0a0a0a0a0,0x3333000033330000,0xf0f00000f0f0000,0xf000f000f000f0],[0xfffff0f0fffff0f0,0x4444444444444444,0xfafaf0f0fafaf0f0,0xfc00fc00fc00fc00,0x5050505050505050,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0x5555aaaa5555aaaa,0xfaf0faf0faf0faf0,0xfafaaaaafafaaaaa,0xaa000000aa000000,0x2222222222222222,0x3300ff003300ff00,0x3030303030303030,0xffccffccffccffcc,0x5050f0f05050f0f0],[0xfcfcfcfcfcfcfcfc,0xfafa0000fafa,0xffffccccffffcccc,0xf000f000f000f00,0x55ff000055ff0000,0xcccceeeecccceeee,0xaa00ff00aa00ff00,0xffff5555f0f05050,0xa0aaaaa0a0aaaaa,0x50f050f050f050f0,0xaaaaaa00aaaaaa,0xfc00cc00fc00cc00,0xffff555500000000,0xaaff0000aaff0000,0xeeee0000eeee0000,0xcc00eeaacc00eeaa],[0xcccc4444cccc4444,0xffffffff0000aaaa,0xff005500ff005500,0xcc00ff00cc00ff00,0xfff0f0f0fff0f0f0,0xff00aa00ff00aa00,0xffffaa00ffffaa00,0xffffa0a0ffffa0a0,0xaaaaa0a0aaaaa0a0,0xf0f0f000f0f0f0,0xa0a0aaaaa0a0aaaa,0xaaaa0a0aaaaa0a0a,0xaaaa00aaaaaa00aa,0x5f5f00005f5f0000,0xee00ee00ee00ee00,0xaa00aa00aa00aa],[0xff00cc00ff00cc00,0xf0ff0f00f0ff0f0,0xfffffffff0f00000,0x5500000055000000,0xeecceecceecceecc,0xf00ff000f00ff00,0xf0fafaf0000aaaa,0xf5f50000f5f50000,0xff000000ff0000,0xfafa5050fafa5050,0x5a5a5a5a5a5a5a5a,0xf0f000f0f0f000f0,0xafaf0000afaf0000,0xffffff00ffffff00,0xaa88aa88aa88aa88,0xffccff00ffccff00],[0xffcc0000ffcc0000,0xffaaaaaaffaaaaaa,0xfffff5f5f0f0f0f0,0xfa00fa00fa00fa00,0xf0f05050f0f05050,0xffff0a0affff0a0a,0xffff5500ffff5500,0xf0f0a0a0f0f0a0a0,0xf0fffff00000000,0xccfc00f0ccfc00f0,0xfc00ec00fc00ec00,0xaaaaf0f0aaaaf0f0,0xaaaafafaaaaafafa,0x5454545454545454,0xfcf0cc00fcf0cc00,0xf500f500f500f500],[0xfcfc0000fcfc0000,0xbbbbaaaabbbbaaaa,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xeeeecccceeeecccc,0xcc00ee00cc00ee00,0xa0a00000a0a0000,0xc0ccccc0c0ccccc,0xffff5050ffff5050,0xc0c0c0c0c0c0c0c0,0xeecc0000eecc0000,0x88aa88aa88aa88aa,0xcccccc00cccccc,0xaa000000aa00,0xfcfc0000fcfc,0xf0f0fafaf0f0fafa],[0xafafaaaaafafaaaa,0xa0a0f0f0a0a0f0f0,0x5555505055555050,0xfcfcf0f0fcfcf0f0,0x7777000077770000,0xffccccccffcccccc,0xfcf0fcf0fcf0fcf0,0xff000f00ff000f00,0xfaf0aa00faf0aa00,0x5f5f5f5f00000000,0xf0f0fff0f0f0fff0,0x5555444455554444,0xffaaffaaffaaffaa,0x3300000033000000,0x44cc44cc44cc44cc,0x4444cccc4444cccc],[0x5f005f005f005f00,0xcf00cf00cf00cf00,0xa800a800a800a800,0xfafaa0a0fafaa0a0,0xfafa0a0afafa0a0a,0x5a5af0f05a5af0f0,0xfffffffffc00fc00,0xffffffffa0a0a0a0,0xf0f0aaaaf0f0aaaa,0xa0a00000a0a00000,0xf0f0a0a0f0f0a0a,0xfc000000fc000000,0xfffffffff000f000,0xfff0fff00000000,0xff00f000ff00f000,0xf5f5f0f0f5f5f0f0],[0xd0d0d0d0d0d0d0d0,0xc0c0c0c0c0c0c0c,0xe0e0e0e0e0e0e0e0,0x5544554455445544,0xbbb0bbb0bbb0bbb0,0x3330fff03330fff0,0xaa888888aa888888,0x7700770077007700,0xdddd0000dddd0000,0xbbbb0000bbbb0000,0xffaa0000ffaa0000,0xcc00cc00cc00cc,0xbabababababababa,0xfffffffffc00cc00,0xf0f0f0f00000a0a,0x500ff000500ff00],[0xfaf00000faf00000,0xcfcf0000cfcf0000,0xf0000000f0000000,0xf000ff00f000ff00,0xaaaaffaaaaaaffaa,0xb0b0b0b0b0b0b0b0,0xeeeeee00eeeeee,0x1100ff001100ff00,0x5544444455444444,0x8888000088880000,0xddccddccddccddcc,0x8888aaaa8888aaaa,0xffaaff00ffaaff00,0xddddccccddddcccc,0x8888cccc8888cccc,0xc0f0c0f0c0f0c0f0],[0x2222aaaa2222aaaa,0x3030f0f03030f0f0,0xf0f0f000f0f0f000,0x3ff33ff00000000,0xeca0eca0eca0eca0,0xf5f5a0a0f5f5a0a0,0x54fc54fc54fc54fc,0x55ff44cc55ff44cc,0x5500ffaa5500ffaa,0x5f00ff005f00ff00,0x5000f0005000f000,0x5454fcfc5454fcfc,0x5555f0f05555f0f0,0x5555cccc5555cccc,0xaaaaff00aaaaff00,0x3300110033001100],[0xaa00bb00aa00bb00,0xfaf0fff0faf0fff0,0x50f000f050f000f0,0xbaba0000baba0000,0xeeee0000eeee,0xf0ff0000f0ff0000,0xc0c0f0f0c0c0f0f0,0xffffffff0000f0f0,0xffff0f0f00000000,0xdcdcdcdcdcdcdcdc,0xf3f0fff0f3f0fff0,0xc0f000f0c0f000f0,0xee000000ee000000,0xaa00aaaaaa00aaaa,0x88cc88cc88cc88cc,0x22aa22aa22aa22aa],[0xf3f0f3f0f3f0f3f0,0xffff5555fc004400,0xfeaaeeaafeaaeeaa,0xafaf0f0fa0a00000,0xafaf0f0f00000000,0x5400fc005400fc00,0xfc00a800fc00a800,0xfffffffffcf0cc00,0xafafafafa0a0a0a0,0xfafa00fafafa00fa,0xfa000000fa000000,0xaf00af00af00af00,0xfaf0f0f0faf0f0f0,0x55ff00aa55ff00aa,0xbb33aa00bb33aa00,0x5500aaaa5500aaaa],[0xaafff0f0aafff0f0,0xfa00f000fa00f000,0xfaff0000faff0000,0x5000f0005000f00,0xf0fffff0000f0f0,0xaafaf0f0aafaf0f0,0xaf0f0000af0f0000,0xabab0000abab0000,0xbb00aa00bb00aa00,0xececeeeeececeeee,0xffffffff50505050,0xafafafaf00000000,0xa000a000a000a000,0xa000a000a000a00,0xffff3030ffff3030,0xf0f0c0c0f0f0c0c0],[0xf0000000f000000,0x3232323232323232,0xcccc0000cccc,0xf2f2f2f2f2f2f2f2,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0x7070707070707070,0xffa0ffa0ffa0ffa0,0x8a8a8a8a8a8a8a8a,0x6666666666666666,0x55f055f055f055f0,0xffeeff00ffeeff00,0xff444444ff444444,0x5544ffcc5544ffcc,0x88aa00aa88aa00aa,0xfc00f000fc00f0],[0xff30fff0ff30fff0,0xff88ff88ff88ff88,0xff888888ff888888,0x2222000022220000,0x44f444f444f444f4,0xcceecceecceeccee,0xff550000ff550000,0xff330000ff330000,0xccff0000ccff0000,0x5577000055770000,0xbbaabbaabbaabbaa,0xdd00dd00dd00dd00,0xbb00bb00bb00bb00,0xcc000000cc000000,0xaaa0aaa0aaa0aaa,9570295239278626],[0xfffff000fffff000,0xcceeeeeecceeeeee,0xcc444444cc444444,0x54f054f054f054f0,0xfffffffffc00ec00,0xf3fff1f5f0f0f0f0,0xfaf050f0faf050f0,0xffff55fff0f050f0,0xfafa50f0fafa50f0,0x55ffaa0055ffaa00,0xff005500f0005000,0x2aa22aa02aa22aa,0xaa000f00af00,0xfafa00f0fafa00f0,0xffffffffcc00eeaa,0x33ff115500000000],[0x30f33ff00000000,0xfefaeeaafefaeeaa,0xfef0fef0fef0fef0,0x11ff000011ff0000,0x5f5f5f5f50505050,0xafafa0a0afafa0a0,0xfafafa00fafafa,0x5000ff005000ff00,0xbaba0000baba,0xaa008800aa008800,0x8800aa008800aa00,0x3333110033331100,0xaaff88ccaaff88cc,0x7733550077335500,0xaf000f00af000f00,0xfc000000fc00],[0x3ff03ff00000000,0x300ff000300ff00,0xfcfcfc00fcfcfc,0xfcfc00fcfcfc00fc,0xfaaaf000faaaf000,0xfc005400fc005400,0xab00ab00ab00ab00,0x5400540054005400,0xa8a8fcfca8a8fcfc,0xaaaa0202aaaa0202,0x4500ff004500ff00,0xfa00aa00fa00aa00,0x5500f5005500f500,0xfcf0fff0fcf0fff0,0x22aa00aa22aa00aa,0xffffffffa0a0aaaa],[0x5f5f555500000000,0x55aaaaaa55aaaaaa,0xfcccccccfccccccc,0x5050fafa5050fafa,0x50f0f0f050f0f0f0,0xaf0faa00af0faa00,0xf5f00000f5f00000,0x5f0f00005f0f0000,0xffff0f00ffff0f00,0xfaaa0000faaa0000,0xaaaaaaa0aaaaaaa,0xaaa0a0a0aaa0a0a0,0xaa0a0a0aaa0a0a0a,0xf5f0f5f0f5f0f5f0,0xa0f0a0f0a0f0a0f0,0xbbbbbb00bbbbbb00],[0xfffffff0fffffff0,0xf0000000f00,0xf4f4f4f4f4f4f4f4,0xc8c8c8c8c8c8c8c8,0xa8a8a8a8a8a8a8a8,0xcececececececece,0x7f7f00007f7f0000,0x8080808080808080,0x8c8c8c8c8c8c8c8c,0xffc0ffc0ffc0ffc0,0xccc0ccc0ccc0ccc,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0x7770fff07770fff0,0x88f800f088f800f0,0xfefcf0f0fefcf0f0],[0xccfcf0f0ccfcf0f0,0x77ff000077ff0000,0xff880000ff880000,0x7700ff007700ff00,0x7744774477447744,0xbb88bb88bb88bb88,0xee000000ee0000,0xee44ee44ee44ee44,0xeeccaa00eeccaa00,0xffeeccccffeecccc,0x3322000033220000,0xccee0000ccee0000,0xccee00aaccee00aa,0xeeaacc00eeaacc00,0xaaee00ccaaee00cc,0xbbaa3300bbaa3300],[0xaa88ffccaa88ffcc,0x7755330077553300,0x33cc33cc33cc33cc,0x33f033f033f033f0,0xccf0ccf0ccf0ccf0,0xaa880000aa880000,0xffeeaaaaffeeaaaa,9757796331596458,0x5544000055440000,0x7755000077550000,0xfffcfff0fffcfff0,0x3000f0003000f0,0x8800880088008800,0x2200220022002200,0xcc88cc88cc88cc88,0x3322332233223322],[0xcc44cc44cc44cc44,0x30f030f030f030f0,0x33ff000033ff0000,0xaa22aa22aa22aa22,0xccffccccccffcccc,0xcc00cccccc00cccc,0xfa00fa00fa00fa,0x5550555055505550,0x5070507050705070,9607678634631714,0xffff0000ffff00,0xffcc0000ffcc,0xffff00f0ffff00f0,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0xf0f0f000f0f0f00],[0xccccffccccccffcc,0x7700000077000000,0x20f020f020f020f0,0xfefef0f0fefef0f0,0x57ff02aa57ff02aa,0x77ff55ff70f050f0,0x3ff02aa03ff02aa,0xffff5555fc005400,0x5450545054505450,0xfc00fe00fc00fe00,0xfcf00000fcf00000,0xf0f0f0f0c000e0a,0x33ff115530f01050,0xcf0fefafcc00eeaa,0x5500ff005f00ff00,0x555500005f5f0000],[0x4444eeee4444eeee,0xf500a000f500a000,0xffffffffeca0eca0,0x135f135f00000000,0xafaf0000a0a00000,0xfafaaa00fafaaa00,0xfafa50fafafa50fa,0xfa005000fa005000,0x500af000500af00,0x32fa00fa32fa00fa,0xffff0505f0f00000,0xf0fffff0000fafa,0xcd00ff00cd00ff00,0xfa505050fa505050,0x5af05af05af05af0,0xfaf05050faf05050],[0x55ffaaaa55ffaaaa,0x54fcfcfc54fcfcfc,0xf0faf0f0000aa00,0xec00ec00ec00ec00,0x5500f0f05500f0f0,0x5400fcfc5400fcfc,0x55000f0055000f00,0xab000300ab000300,0xa8a80000a8a80000,0xa8000000a8000000,0x5050aaaa5050aaaa,0x5550f0f05550f0f0,0xffff0000f0f00000,0xfcf0fefafcf0fefa,0xaaaa0000a0a00000,0xdcfcccfcdcfcccfc],[0x54fc00fc54fc00fc,0xa800fc00a800fc00,0x5555ff005555ff00,0x5400ff005400ff00,0x5454ff545454ff54,0x57ff000057ff0000,0xabff0000abff0000,0x2aaaaaa02aaaaaa,0xaaaa02aaaaaa02aa,0xfc545454fc545454,0x5454fc545454fc54,0xbaba00bababa00ba,0x20a22aa020a22aa,0xeca0eeaaeca0eeaa,0x55fff0f055fff0f0,0x55f0f0f055f0f0f0],[0xaaf0f0f0aaf0f0f0,0xff0f0f00ff0f0f0,0x1f1f00001f1f0000,0xeeeee0e0eeeee0e0,0xe0e0eeeee0e0eeee,0xeeee00eeeeee00ee,0x5fff00005fff0000,0x5f0000005f000000,0xa000ff00a000ff00,0x5f5f0a0a5f5f0a0a,0x5f5f50505f5f5050,0xffa0a0a0ffa0a0a0,0xa0a0ffa0a0a0ffa0,0xfafac8c8fafac8c8,0xc8c8fafac8c8fafa,0xa0afafa0a0afafa],[0xfefeccccfefecccc,0x3232000032320000,0xccccfefeccccfefe,0xff000500ff000500,0xffffffff0000fafa,0xffff050500000000,0xf5ff0000f5ff0000,0xf5000000f5000000,0xa00ff000a00ff00,0xf5f5c4c4f5f5c4c4,0x3b3b0a0a3b3b0a0a,0xff0a0a0aff0a0a0a,0xa0aff0a0a0aff0a,0xafff0000afff0000,0xaf000000af000000,0xff505050ff505050],[0x5050ff505050ff50,0xf0f0faf0f0f0faf0,0xf0f050f0f0f050f0,0xba30ba30ba30ba30,0xa00aa000a00aa00,0xaa00a000aa00a000,0x55ff50f055ff50f0,0xaa00faf0aa00faf0,0xaa000a00aa000a00,0xa000aa00a000aa00,0xf5f00000f5f0,0xecfcecfcecfcecfc,0xffffa0f0ffffa0f0,0xfafff0f0fafff0f0,0x5000f0f05000f0f0,0xa8fca8fca8fca8fc],[0xf5f05500f5f05500,0xaaffa0f0aaffa0f0,0x5500f5f05500f5f0,0x5f0f55005f0f5500,0xffffffff5050f0f0,0xbaba3030baba3030,0xafaa0f00afaa0f00,0xfcfca8a8fcfca8a8,0xf0faaaa0f0faaaa,0xfcfcececfcfcecec,0x3300bb003300bb00,0xcc004400cc004400,0xfcfc5454fcfc5454,0x3300bbaa3300bbaa,0x3333aaaa3333aaaa,0xff00aaaaff00aaaa],[0xf500f000f500f000,0x5f000f005f000f00,0xba00ba00ba00ba00,0x3000ff003000ff00,0xfaaa0000faaa,0xf5550000f5550000,0xaaaaa000aaaaa000,0xa000aaaaa000aaaa,0xafaa0000afaa0000,0x5f5500005f550000,0xa0aaaaaaa0aaaaaa,0xaaaa0a00aaaa0a00,0xa00aaaa0a00aaaa,0xf5005500f5005500,0x55005f0055005f00,0xaa00af00aa00af00],[0xaa00fa00aa00fa00,0xaf00aa00af00aa00,0x4c4c44444c4c4444,0x5f0055005f005500,0xfaaaaaaafaaaaaaa,0x5550505055505050,0xaafafafaaafafafa,0xfafaf0fafafaf0fa,0x5050f0505050f050,0xa0a0aaa0a0a0aaa0,0xa0aaa0a0a0aaa0a,0xe0e0e0e0e0e0e0e,0xa0a00000a0a0,0x500050005000500,0xfffffafafffffafa,0x505000005050000],[0xa0a00000a0a,0x5000500050005000,0x5050000050500000,88304527626320,0x3333222233332222,0xf0f0c0c0f0f0c0c,0xf3f3f0f0f3f3f0f0,0xfaaafaaafaaafaaa,0xfff00000fff0000,0xafaaafaaafaaafaa,0xa0aaa0aaa0aaa0aa]]
def WP:=[[16,19,18,17,0,20,22,6,5,24,21,7,23,25,4,26],[3,28,2,27,8,29,30,31,32,35,36,37,34,33,38,39],[40,44,45,46,41,47,49,43,42,48,52,54,50,55,53,51],[58,56,59,57,60,61,63,64,65,67,68,66,70,69,72,73],[62,74,75,77,71,79,78,80,83,76,85,88,89,86,82,84],[92,93,90,81,91,94,95,87,96,97,99,101,98,104,100,102],[106,107,110,115,108,112,105,116,119,120,113,122,125,109,121,111],[126,127,103,128,123,124,130,131,133,129,134,135,137,138,132,140],[114,141,118,142,146,147,148,139,150,151,153,154,143,155,136,144],[145,156,157,158,159,149,160,161,162,163,164,152,165,166,167,117],[169,170,171,172,173,174,176,177,178,179,180,181,182,183,184,185],[186,187,188,189,190,191,192,168,193,194,195,175,196,197,198,199],[200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215],[216,217,218,219,220,221,222,223,224,225,226,228,229,230,231,232],[233,234,235,236,237,238,239,242,243,244,245,246,247,248,249,250],[251,252,253,254,255,256,257,258,259,260,261,262,263,227,264,265],[266,267,268,269,270,271,272,273,274,275,276]]
def s0T:=0xacacacacacacacac
def s0R:=[0,1,2]
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:List (List Nat):=[]
def s0d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 3:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s0C1 s0K1
  have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
  exact lSr2 s0B l2

def s1T:=0x2e2e2e2e2e2e2e2e
def s1R:=[0,1,2]
def s1E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:List (List Nat):=[]
def s1d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 3:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s1C1 s1K1
  have l2:=lSF2 s1d2 0 [] (dH s1P 0 0 []) c (LN0 true s1T 1)
  exact lSr2 s1B l2

def s2T:=0x88b088b088b088b0
def s2R:=[0,1,2,3]
def s2E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[2,0,1,3]]
def s2d3:=mD WD WP 9 12 [0xc41234ca01b3]
def s2x3:=t16 s2d3
def s2d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 5:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zS 1 s2B s0B s0L (zS 4 s2B s1B s1L (zN))
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,2048,32768] [1,2,4,8,64,256,512,1024,4096,8192,16384] s2C1 s2K1
  have l3:=lSF2 s2d3 0 [] (dH s2P 0 0 []) c (LN0 true s2T 2)
  have n3:2=s2d3.length:=by decide +kernel
  have l4:=lSF2 s2d4 2 s2x3 (dH s2P 4 4 [291]) c l3 n3
  exact lSr2 s2B l4

def s3T:=0x9898989898989898
def s3R:=[0,1,2]
def s3E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 10 [0xfcc04f3114]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 16 20 [0x1c14cf01401dc4da014]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s3C1 s3K1
  have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
  have n1:2=s3d1.length:=by decide +kernel
  have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1 n1
  have n2:4=s3d2.length:=by decide +kernel
  have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2 n2
  exact lSr2 s3B l3

def s4T:=0xaadcaadcaadcaadc
def s4R:=[0,1,2,3]
def s4E:=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:=[(13107,4,[0,3,2],false)]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:=[[0]]
def s4d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 5:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zS 0 s4B s3B s3L (zN)
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,64,128,512,2048,8192,32768] [1,2,32,256,1024,4096,16384] s4C1 s4K1
  have l4:=lSF2 s4d4 0 [] (dH s4P 2 3 [229]) c (LN0 true s4T 3)
  exact lSr2 s4B l4

def s5T:=0x8888fbf08888fbf0
def s5R:=[0,1,2,3,4]
def s5E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,3,19)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:=[(252645135,5,[0,1,3,4],false),(168430090,3,[1,3,4],false),(13369548,3,[0,2,4],false),(4042264335,5,[0,1,3,2],false),(251662080,3,[4,1,0],true),(2863289685,5,[1,2,3,0],false)]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,2,3)]),(0,[(1,2,3)]),(1,[]),(0,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[])]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[4,5,6,7,8,9,11,12,13,14,15,19,23,27,31],[0,1,2,3,10,16,17,18,20,21,22,24,25,26,28,29,30])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[4,0,2,6,3,1,9,5,8,10,11,12,13,14,15,16],[17,18,7]]
def s5d3:=mD WD WP 5 9 [67938226772]
def s5x3:=t16 s5d3
def s5d4:=mD WD WP 59 87 [0xfcdc42354c4135ce4c4125f324cbbf2354cb135ce4cb125f324015ce8c5015ce4015cefd1704fd171015ce4]
def s5x4:=t16 s5d4
def s5d5:=mD WD WP 38 53 [0xc4012354c4b5cbb760b70bfb5fcd0b50135ce40125f324c501254]
def s5x5:=t16 s5d5
def s5d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 7:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zS 0 s5B s2B s2L (zS 1 s5B s0B s0L (zS 2 s5B s0B s0L (zE 2 4 s5B s2B s2L (zS 8 s5B s1B s1L (zE 0 4 s5B s4B s4L (zN))))))
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 9 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,64,128,256,512,2048,4096,8192,16384,32768,524288,8388608,134217728,2147483648] [1,2,4,8,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s5C1 s5K1
  have l3:=lSF2 s5d3 0 [] (dH s5P 0 0 []) c (LN0 true s5T 2)
  have n3:1=s5d3.length:=by decide +kernel
  have l4:=lSF2 s5d4 1 s5x3 (dH s5P 3 3 [1557]) c l3 n3
  have n4:10=s5d4.length:=by decide +kernel
  have l5:=lSF2 s5d5 10 s5x4 (dH s5P 60 76 [0x2e0440e064494a02422b0022b12b207130b0713069b1b3b4b5b611ab23e1b35e010110500b41]) c l4 n4
  have n5:9=s5d5.length:=by decide +kernel
  have l6:=lSF2 s5d6 9 s5x5 (dH s5P 46 54 [0x69202a12210232b02b7210810e1b10b2013810818b317703b40b53]) c l5 n5
  exact lSr2 s5B l6

def s6T:=0x2828282828282828
def s6R:=[0,1,2]
def s6E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:List SD:=[]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,1,2,3]]
def s6d1:=mD WD WP 6 10 [845140462964]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 12 18 [0xc4024d7b7c6014c0b7]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 4:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zN
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s6C1 s6K1
  have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
  have n1:2=s6d1.length:=by decide +kernel
  have l2:=lSF2 s6d2 2 s6x1 (dH s6P 4 4 [257]) c l1 n1
  have n2:4=s6d2.length:=by decide +kernel
  have l3:=lSF2 s6d3 4 s6x2 (dH s6P 4 4 [291]) c l2 n2
  exact lSr2 s6B l3

def s7T:=0x1818181818181818
def s7R:=[0,1,2]
def s7E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:List SD:=[]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s7d2:=mD WD WP 52 97 [0xc4d32401fce401f6b401fd17240f82140f3b24f3c0b50fd173b5fcc0b5c0cf141fcf24fd1151b5fd174b7f31b7f6cda04]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 44 65 [0xc4012401d3b3d701b3cbb7c6b7012c14c00124cfb70f41b5012dc4f6c0124dab7]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 5:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zN
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s7C1 s7K1
  have l2:=lSF2 s7d2 0 [] (dH s7P 0 0 []) c (LN0 true s7T 1)
  have n2:15=s7d2.length:=by decide +kernel
  have l3:=lSF2 s7d3 15 s7x2 (dH s7P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s7d3.length:=by decide +kernel
  have l4:=lSF2 s7d4 12 s7x3 (dH s7P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s7B l4

def s8T:=0x3c803c803c803c8
def s8R:=[0,1,2,3]
def s8E:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:=[(21845,5,[1,2,3],false)]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0]]
def s8d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 6:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zS 0 s8B s7B s7L (zN)
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,64,128,256,512] [1,2,4,16,32,1024,2048,4096,8192,16384,32768] s8C1 s8K1
  have l5:=lSF2 s8d5 0 [] (dH s8P 2 5 [61376]) c (LN0 true s8T 4)
  exact lSr2 s8B l5

def s9T:=0x2c2c2c2c2c2c2c2c
def s9R:=[0,1,2]
def s9E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,1,2,3]]
def s9d1:=mD WD WP 6 10 [134977922340]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 11 18 [0x1d324d71b5c6b7cfb7]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 4:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s9C1 s9K1
  have l1:=lSF2 s9d1 0 [] (dH s9P 0 0 []) c (LN0 true s9T 0)
  have n1:2=s9d1.length:=by decide +kernel
  have l2:=lSF2 s9d2 2 s9x1 (dH s9P 2 2 [1]) c l1 n1
  have n2:4=s9d2.length:=by decide +kernel
  have l3:=lSF2 s9d3 4 s9x2 (dH s9P 4 4 [291]) c l2 n2
  exact lSr2 s9B l3

def s10T:=0x98b098b098b098b0
def s10R:=[0,1,2,3]
def s10E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(65280,4,[0,1,2],false),(61680,4,[3,1,0],true),(43690,3,[1,2,3],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,2,0)]),(2,[]),(1,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[0,1,2,4,3,5,6]]
def s10d3:=mD WD WP 10 15 [0xc4b4124f04b4014]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 13 17 [0xc401234d7b7b40124]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 6:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 8 s10B s3B s3L (zS 4 s10B s9B s9L (zS 1 s10B s0B s0L (zN)))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [16,32,128,2048,4096,32768] [1,2,4,8,64,256,512,1024,8192,16384] s10C1 s10K1
  have l3:=lSF2 s10d3 0 [] (dH s10P 0 0 []) c (LN0 true s10T 2)
  have n3:2=s10d3.length:=by decide +kernel
  have l4:=lSF2 s10d4 2 s10x3 (dH s10P 9 9 [12886290961]) c l3 n3
  have n4:3=s10d4.length:=by decide +kernel
  have l5:=lSF2 s10d5 3 s10x4 (dH s10P 18 20 [0x32524112060e141140e5]) c l4 n4
  exact lSr2 s10B l5

def s11T:=0xacf4acf4acf4acf4
def s11R:=[0,1,2,3]
def s11E:=[(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(52428,5,[2,3,0],true)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0]]
def s11d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 6:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 2 s11B s7B s7L (zN)
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,16,32,64,128,1024,2048,8192,32768] [1,2,8,256,512,4096,16384] s11C1 s11K1
  have l5:=lSF2 s11d5 0 [] (dH s11P 2 5 [61312]) c (LN0 true s11T 4)
  exact lSr2 s11B l5

def s12T:=0xaaacf4f4aaacf4f4
def s12R:=[0,1,2,3,4]
def s12E:=[(0,2,3),(1,0,2),(2,0,4),(3,17,25),(4,3,19)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:=[(5570645,3,[1,2,4],false),(252641280,3,[0,1,3],false),(3435973836,6,[3,4,2,0],true),(252645135,6,[4,0,1,3],false),(16711935,6,[0,1,2,4],false),(4278255360,5,[0,2,1,4],false)]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(0,3,1)]),(3,[(0,1,0)]),(2,[(2,1,3)]),(2,[(1,3,1)]),(4,[]),(4,[(1,0,3)]),(5,[]),(2,[(2,3,1)]),(3,[(3,1,0)]),(4,[(3,0,3)]),(3,[(3,3,0)]),(2,[(3,0,1)]),(3,[])]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[2,4,5,6,7,10,12,13,14,15,18,19,21,23,25,27,29,31],[0,1,3,8,9,11,16,17,20,22,24,26,28,30])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[1,0,2,7,9,4,11,5,13,14,15,3,16,18,17,6],[8,10,12,19,20]]
def s12d5:=mD WD WP 18 25 [0xf226012540f0c237f22b60128]
def s12x5:=t16 s12d5
def s12d6:=mD WD WP 28 33 [0x601235401235c249012354b6b7f220127]
def s12x6:=t16 s12d6
def s12d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 8:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zS 0 s12B s1B s1L (zS 16 s12B s0B s0L (zS 2 s12B s8B s8L (zS 0 s12B s10B s10L (zS 0 s12B s11B s11L (zS 8 s12B s4B s4L (zN))))))
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 16 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,16,32,64,128,1024,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,8,256,512,2048,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824] s12C1 s12K1
  have l5:=lSF2 s12d5 0 [] (dH s12P 6 7 [17699088]) c (LN0 true s12T 4)
  have n5:3=s12d5.length:=by decide +kernel
  have l6:=lSF2 s12d6 3 s12x5 (dH s12P 131 32 [0x1e021b015101e271b0511011b05511b1101070e0b40020e710301b5041e32211b6b310101e041e03101e00e1110e0722706601441e07766101076e2b7b24e504,0x84403e09e10880b100b208e1090090e1]) c l5 n5
  have n6:5=s12d6.length:=by decide +kernel
  have l7:=lSF2 s12d7 5 s12x6 (dH s12P 30 40 [0x2e15aa53e1b1b3b2b82e1a2e653a5335a5a3e2b9]) c l6 n6
  exact lSr2 s12B l7

def s13T:=0xaee0aee0aee0aee
def s13R:=[0,1,2,3]
def s13E:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:List SD:=[]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:List (List Nat):=[]
def s13d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 4:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zN
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,32,64,128,512,2048] [1,16,256,1024,4096,8192,16384,32768] s13C1 s13K1
  have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
  exact lSr2 s13B l3

def s14T:=0x3e3e3e3e3e3e3e3e
def s14R:=[0,1,2]
def s14E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:List SD:=[]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,1,2,3]]
def s14d1:=mD WD WP 6 12 [34970962851108]
def s14x1:=t16 s14d1
def s14d2:=mD WD WP 15 20 [0x1d324d71b512c14c0124]
def s14x2:=t16 s14d2
def s14d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 4:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zN
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s14C1 s14K1
  have l1:=lSF2 s14d1 0 [] (dH s14P 0 0 []) c (LN0 true s14T 0)
  have n1:2=s14d1.length:=by decide +kernel
  have l2:=lSF2 s14d2 2 s14x1 (dH s14P 2 2 [1]) c l1 n1
  have n2:4=s14d2.length:=by decide +kernel
  have l3:=lSF2 s14d3 4 s14x2 (dH s14P 4 4 [291]) c l2 n2
  exact lSr2 s14B l3

def s15T:=0x8282828282828282
def s15R:=[0,1,2]
def s15E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:List SD:=[]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0,1,2,3]]
def s15d1:=mD WD WP 6 10 [827927133284]
def s15x1:=t16 s15d1
def s15d2:=mD WD WP 12 18 [0xc4024d7b7c6014c0b7]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 4:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zN
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s15C1 s15K1
  have l1:=lSF2 s15d1 0 [] (dH s15P 0 0 []) c (LN0 true s15T 0)
  have n1:2=s15d1.length:=by decide +kernel
  have l2:=lSF2 s15d2 2 s15x1 (dH s15P 4 4 [272]) c l1 n1
  have n2:4=s15d2.length:=by decide +kernel
  have l3:=lSF2 s15d3 4 s15x2 (dH s15P 4 4 [291]) c l2 n2
  exact lSr2 s15B l3

def s16T:=0x8890889088908890
def s16R:=[0,1,2,3]
def s16E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(61680,4,[3,0,1],true),(43605,4,[0,1,2],false),(255,4,[2,0,1],false),(52275,4,[0,1,2],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0,2,1,4,5,6,3,7]]
def s16d3:=mD WD WP 13 21 [0xc4d323401f6bb30f821b3]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 16 23 [0xc40123401d3b3d701b3cbb7]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 6:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 4 s16B s14B s14L (zE 0 3 s16B s3B s3L (zS 0 s16B s15B s15L (zE 1 3 s16B s3B s3L (zN))))
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [16,128,2048,32768] [1,2,4,8,32,64,256,512,1024,4096,8192,16384] s16C1 s16K1
  have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
  have n3:3=s16d3.length:=by decide +kernel
  have l4:=lSF2 s16d4 3 s16x3 (dH s16P 10 10 [219112605026]) c l3 n3
  have n4:4=s16d4.length:=by decide +kernel
  have l5:=lSF2 s16d5 4 s16x4 (dH s16P 18 22 [0x34570e111220e11e10e110]) c l4 n4
  exact lSr2 s16B l5

def s17T:=0xacccacccacccaccc
def s17R:=[0,1,2,3]
def s17E:=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(61680,3,[0,1,3],false)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0]]
def s17d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 4:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 4 s17B s0B s0L (zN)
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,64,128,1024,2048,8192,32768] [1,2,16,32,256,512,4096,16384] s17C1 s17K1
  have l3:=lSF2 s17d3 0 [] (dH s17P 1 1 [0]) c (LN0 true s17T 2)
  exact lSr2 s17B l3

def s18T:=0xa8cca8cca8cca8cc
def s18R:=[0,1,2,3]
def s18E:=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:List (List Nat):=[]
def s18d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,64,128,2048,8192,32768] [1,2,16,32,256,512,1024,4096,16384] s18C1 s18K1
  have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
  exact lSr2 s18B l3

def s19T:=0x98f098f098f098f0
def s19R:=[0,1,2,3]
def s19E:=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(43690,3,[1,2,3],false),(52428,3,[0,2,3],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[2,3,0,1,4]]
def s19d4:=mD WD WP 6 7 [205525556]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 6:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zS 1 s19B s0B s0L (zS 2 s19B s0B s0L (zS 4 s19B s6B s6L (zS 8 s19B s3B s3L (zN))))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,64,128,2048,4096,32768] [1,2,4,8,256,512,1024,8192,16384] s19C1 s19K1
  have l4:=lSF2 s19d4 0 [] (dH s19P 1 1 [2]) c (LN0 true s19T 3)
  have n4:1=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 1 s19x4 (dH s19P 26 27 [0x4232020211212103031131310e1]) c l4 n4
  exact lSr2 s19B l5

def s20T:=0x8890f0f08890f0f0
def s20R:=[0,1,2,3,4]
def s20E:=[(0,20,21),(1,20,22),(2,0,4),(3,19,27),(4,5,21)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(3422604288,3,[0,2,4],false),(15728880,4,[4,0,1],true),(4294901760,6,[0,1,2,3],false),(2576980377,4,[0,2,3,4],false),(2863311530,4,[1,2,3,4],false),(2852170240,3,[1,2,4],false),(2857740885,6,[0,1,2,4],false),(3425946675,6,[0,1,2,4],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1),(1,0,1)]),(4,[]),(5,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(6,[]),(2,[(2,0,1)]),(7,[]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(3,0,2)]),(2,[(1,0,3)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[4,5,6,7,12,13,14,15,20,23,27,31],[0,1,2,3,8,9,10,11,16,17,18,19,21,22,24,25,26,28,29,30])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0,1,2,5,7,6,13,16,19,10,12,4,20,8,14,17],[3,21,22,23,24,25,9,28,11,15,18,26,27,30,29,31],[32,33,34,35,36]]
def s20d4:=mD WD WP 12 19 [0xfd17601234c4f6d2354]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 75 15 [0xfd177012354fd116b7c4d3b3c4c61b5cfc4b5c40f41b3dac40b301f6db301f6bb3d70f41b30f821b3cbc6b5f3c0b5c6012fd1177fd17801237fd115b70f4112f,0xd1797fd11801237]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 42 61 [0xc401235401d3b3d701b3cbb7c6b7cfb70123f5670f411237da0b50123f057]
def s20x6:=t16 s20d6
def s20d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 8:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 10 s20B s0B s0L (zS 4 s20B s6B s6L (zS 16 s20B s16B s16L (zE 0 1 s20B s17B s17L (zS 1 s20B s18B s18L (zS 9 s20B s0B s0L (zE 0 3 s20B s19B s19L (zE 1 3 s20B s19B s19L (zN))))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 19 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [16,32,64,128,4096,8192,16384,32768,1048576,8388608,134217728,2147483648] [1,2,4,8,256,512,1024,2048,65536,131072,262144,524288,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s20C1 s20K1
  have l4:=lSF2 s20d4 0 [] (dH s20P 1 1 [0]) c (LN0 true s20T 3)
  have n4:2=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 2 s20x4 (dH s20P 29 38 [0x128b50b0b0b10e0b00b00e21350b101101011]) c l4 n4
  have n5:18=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 18 s20x5 (dH s20P 289 100 [0x33811b11001422430b603b7b80044b9ba554e130b60030b2300b20c0010e2b2020b20040e010c10e0bb0e01020900b5099bc0e09090e034311c3130bd03113,0x22a30b50c2300a3ae0511800c4311c50bb01e06226b7c21e03116e11611300c6311001322b3b8331e2b33b3b3150010e010be30e3be00110010010be02083c73,0xb9bc7711001c80bd01e072270110117717030c90e010e220b4ba0b4b40e0100b401050105003bf50e3bf00110010010bf020]) c l5 n5
  have n6:10=s20d6.length:=by decide +kernel
  have l7:=lSF2 s20d7 10 s20x6 (dH s20P 36 50 [0x8b1b6b7b811b91babb12e3c011c11bcbd12e31e12121122122]) c l6 n6
  exact lSr2 s20B l7

def s21T:=0xa8eca8eca8eca8ec
def s21R:=[0,1,2,3]
def s21E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:List SD:=[]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:List (List Nat):=[]
def s21d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 4:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zN
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s21C1 s21K1
  have l3:=lSF2 s21d3 0 [] (dH s21P 0 0 []) c (LN0 true s21T 2)
  exact lSr2 s21B l3

def s22T:=0x99b099b099b099b0
def s22R:=[0,1,2,3]
def s22E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(13107,3,[2,3,0],false),(61680,4,[3,1,0],true),(3855,4,[3,0,1],false),(43605,4,[0,1,2],false),(43690,3,[1,2,3],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(0,2,0)]),(3,[]),(4,[]),(1,[(1,1,0)]),(1,[(3,1,0)])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[1,0,2,4,5,3,6,7,8,9,10,11]]
def s22d4:=mD WD WP 20 26 [0xd701234b4b70123f054ba01234]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 6:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 0 s22B s1B s1L (zS 4 s22B s9B s9L (zS 0 s22B s15B s15L (zE 0 3 s22B s3B s3L (zS 1 s22B s0B s0L (zN)))))
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,128,256,2048,4096,32768] [1,2,4,8,64,512,1024,8192,16384] s22C1 s22K1
  have l4:=lSF2 s22d4 0 [] (dH s22P 10 10 [69343666215]) c (LN0 true s22T 3)
  have n4:4=s22d4.length:=by decide +kernel
  have l5:=lSF2 s22d5 4 s22x4 (dH s22P 22 25 [0x14810e1943310101a1b00e120]) c l4 n4
  exact lSr2 s22B l5

def s23T:=0xaaecaaecaaecaaec
def s23R:=[0,1,2,3]
def s23E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:List SD:=[]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:List (List Nat):=[]
def s23d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 4:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zN
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 0 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048,8192,32768] [1,2,16,256,1024,4096,16384] s23C1 s23K1
  have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
  exact lSr2 s23B l3

def s24T:=0xaaa8ececaaa8ecec
def s24R:=[0,1,2,3,4]
def s24E:=[(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,2,18)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(252645135,4,[0,1,3,4],false),(16711935,4,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,19,21,23,25,27,29,31],[0,1,4,8,9,12,16,17,18,20,22,24,26,28,30])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0,1,2,3,4]]
def s24d4:=mD WD WP 10 13 [0xc00135401dcb3]
def s24x4:=t16 s24d4
def s24d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 6:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 0 s24B s18B s18L (zS 0 s24B s21B s21L (zS 8 s24B s23B s23L (zN)))
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 3 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,32,64,128,1024,2048,8192,16384,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,16,256,512,4096,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824] s24C1 s24K1
  have l4:=lSF2 s24d4 0 [] (dH s24P 0 0 []) c (LN0 true s24T 3)
  have n4:2=s24d4.length:=by decide +kernel
  have l5:=lSF2 s24d5 2 s24x4 (dH s24P 12 12 [3376920199186]) c l4 n4
  exact lSr2 s24B l5

def s25T:=0x8b008b008b008b0
def s25R:=[0,1,2,3]
def s25E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(43690,4,[1,2,3],false),(43605,5,[0,1,2],false),(52428,4,[0,2,3],false),(52275,4,[0,2,1],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,0,2)]),(2,[]),(3,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0,2,5,1,4,3,6,7]]
def s25d3:=mD WD WP 10 16 [0xfd17a0234cade014]
def s25x3:=t16 s25d3
def s25d4:=mD WD WP 20 25 [0x1d02340123cd4ca01234deb7]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 6:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 1 s25B s9B s9L (zE 0 3 s25B s7B s7L (zS 2 s25B s6B s6L (zE 1 3 s25B s9B s9L (zN))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [16,32,128,2048] [1,2,4,8,64,256,512,1024,4096,8192,16384,32768] s25C1 s25K1
  have l3:=lSF2 s25d3 0 [] (dH s25P 0 0 []) c (LN0 true s25T 2)
  have n3:2=s25d3.length:=by decide +kernel
  have l4:=lSF2 s25d4 2 s25x3 (dH s25P 10 10 [13223612706]) c l3 n3
  have n4:4=s25d4.length:=by decide +kernel
  have l5:=lSF2 s25d5 4 s25x4 (dH s25P 10 12 [1162088890983]) c l4 n4
  exact lSr2 s25B l5

def s26T:=0x6e6e6e6e6e6e6e6e
def s26R:=[0,1,2]
def s26E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:List SD:=[]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0,1,2,3]]
def s26d1:=mD WD WP 6 14 [0xfd17b4fd17c14]
def s26x1:=t16 s26d1
def s26d2:=mD WD WP 12 21 [0xc6014c0b70f41b5f6c0b5]
def s26x2:=t16 s26d2
def s26d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 4:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zN
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s26C1 s26K1
  have l1:=lSF2 s26d1 0 [] (dH s26P 0 0 []) c (LN0 true s26T 0)
  have n1:2=s26d1.length:=by decide +kernel
  have l2:=lSF2 s26d2 2 s26x1 (dH s26P 2 2 [1]) c l1 n1
  have n2:4=s26d2.length:=by decide +kernel
  have l3:=lSF2 s26d3 4 s26x2 (dH s26P 4 4 [291]) c l2 n2
  exact lSr2 s26B l3

def s27T:=0x9a9a9a9a9a9a9a9a
def s27R:=[0,1,2]
def s27E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:List SD:=[]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0,1,2,3,4]]
def s27d1:=mD WD WP 3 4 [55812]
def s27x1:=t16 s27d1
def s27d2:=mD WD WP 19 25 [0xf412401dc4da014da024da04]
def s27x2:=t16 s27d2
def s27d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 4:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zN
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s27C1 s27K1
  have l1:=lSF2 s27d1 0 [] (dH s27P 0 0 []) c (LN0 true s27T 0)
  have n1:1=s27d1.length:=by decide +kernel
  have l2:=lSF2 s27d2 1 s27x1 (dH s27P 2 2 [0]) c l1 n1
  have n2:5=s27d2.length:=by decide +kernel
  have l3:=lSF2 s27d3 5 s27x2 (dH s27P 5 5 [4660]) c l2 n2
  exact lSr2 s27B l3

def s28T:=0x9afa9afa9afa9afa
def s28R:=[0,1,2,3]
def s28E:=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(13107,4,[0,2,3],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[1,3,4,5,6,7,9,11,12,15],[0,2,8,10,13,14])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0,1,2]]
def s28d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 6:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zS 0 s28B s26B s26L (zS 4 s28B s6B s6L (zS 8 s28B s27B s27L (zN)))
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 3 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,512,2048,4096,32768] [1,4,256,1024,8192,16384] s28C1 s28K1
  have l5:=lSF2 s28d5 0 [] (dH s28P 14 20 [0xe11e12e10e210e221e3]) c (LN0 true s28T 4)
  exact lSr2 s28B l5

def s29T:=0xaefcaefcaefcaefc
def s29R:=[0,1,2,3]
def s29E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,2,3,1]]
def s29d3:=mD WD WP 9 12 [0xbc123402dcb3]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 5:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 0 s29B s1B s1L (zS 0 s29B s0B s0L (zN))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s29C1 s29K1
  have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
  have n3:2=s29d3.length:=by decide +kernel
  have l4:=lSF2 s29d4 2 s29x3 (dH s29P 4 4 [291]) c l3 n3
  exact lSr2 s29B l4

def s30T:=0x99b899b899b899b8
def s30R:=[0,1,2,3]
def s30E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(3855,4,[0,1,3],false),(61680,4,[3,1,0],true),(43605,4,[0,1,2],false),(255,3,[0,2,1],false),(13107,3,[2,3,0],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,2),(3,0,3)]),(1,[(1,1,0),(0,2,3)]),(0,[(1,0,2)]),(2,[]),(3,[]),(1,[(1,1,0)]),(0,[(1,1,2)]),(1,[(3,1,0)]),(0,[(3,1,2)]),(4,[]),(1,[]),(0,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[4,5,2,3,6,9,0,12,13,14,10,11,1,7,8,15],[16,17]]
def s30d3:=mD WD WP 12 21 [0xf6e1234f2712f054f6eb7]
def s30x3:=t16 s30d3
def s30d4:=mD WD WP 31 39 [0x1d3234d701b30123f5640123f0540128ba0124]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 6:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 0 s30B s3B s3L (zS 4 s30B s9B s9L (zE 0 3 s30B s3B s3L (zS 0 s30B s0B s0L (zS 0 s30B s1B s1L (zN)))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,128,256,2048,4096,32768] [1,2,4,64,512,1024,8192,16384] s30C1 s30K1
  have l3:=lSF2 s30d3 0 [] (dH s30P 3 4 [27414]) c (LN0 true s30T 2)
  have n3:3=s30d3.length:=by decide +kernel
  have l4:=lSF2 s30d4 3 s30x3 (dH s30P 22 24 [0x23701412891400140100b2b3]) c l3 n3
  have n4:6=s30d4.length:=by decide +kernel
  have l5:=lSF2 s30d5 6 s30x4 (dH s30P 30 35 [0x57852112093321a12b00b4b550b621a2b00]) c l4 n4
  exact lSr2 s30B l5

def s31T:=0x99b8ffb099b8ffb0
def s31R:=[0,1,2,3,4]
def s31E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(4026593280,4,[4,0,1],true),(16711680,3,[0,2,1],false),(4042322160,6,[4,3,1,0],true),(3435973836,4,[0,3,2,4],false),(858980352,3,[2,3,0],false),(202116108,3,[0,3,4],false),(1431655765,4,[3,2,4,1],false),(2779096485,6,[0,1,3,4],false),(2863311530,5,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false),(252645135,6,[0,1,3,4],false),(4278190335,6,[0,1,2,3],false),(572662306,3,[2,3,4],false),(251662080,4,[4,0,1],true),(168430090,3,[1,3,4],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,0)]),(0,[(0,1,0),(0,2,0)]),(1,[]),(2,[(0,3,2),(3,4,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(0,0,1)]),(0,[(0,1,0)]),(0,[(0,2,0)]),(0,[(3,2,0)]),(8,[(1,1,2)]),(2,[(1,3,2),(0,4,0)]),(9,[(1,0,1)]),(8,[(2,1,2)]),(10,[(0,0,3),(0,1,3)]),(10,[(0,0,3),(0,2,3)]),(10,[(0,1,3),(0,2,3)]),(9,[(1,0,3)]),(11,[(3,0,3)]),(10,[(0,0,3),(3,4,2)]),(8,[(0,0,3)]),(12,[]),(10,[(0,0,3),(0,1,3),(3,5,2)]),(9,[(2,2,3)]),(9,[(1,2,3)]),(0,[]),(11,[(0,0,3)]),(2,[(3,3,0),(3,4,1)]),(11,[(3,1,3)]),(13,[(0,2,0)]),(9,[(1,1,3)]),(10,[(0,1,3)]),(2,[(0,2,0),(3,4,1)]),(2,[(0,2,0)]),(10,[(0,1,3),(3,4,2)]),(9,[(1,2,3),(3,1,4)]),(9,[(2,2,3),(1,4,1)]),(2,[(2,3,2)]),(2,[(0,3,2)]),(10,[(0,0,1)]),(8,[(3,0,3)]),(2,[(0,3,2),(3,4,0)]),(8,[]),(10,[(3,0,3)]),(2,[(1,3,2),(0,4,1)]),(2,[(1,3,2)]),(9,[(2,0,1)]),(10,[(0,0,3)]),(2,[(3,3,2)]),(10,[(3,0,1)]),(10,[(3,1,3)]),(10,[(0,2,3)]),(10,[(0,0,2)]),(2,[(3,2,0)]),(7,[]),(9,[(2,0,3)]),(2,[(0,3,0)]),(9,[(3,1,3)]),(2,[(3,3,0)]),(9,[(1,1,3),(0,0,4)]),(13,[]),(14,[]),(9,[]),(2,[]),(10,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[4,5,7,8,9,10,11,12,13,14,15,19,20,21,23,24,27,28,31],[0,1,2,3,6,16,17,18,22,25,26,29,30])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[2,0,5,27,4,6,12,7,23,44,14,33,10,64,15,9],[26,25,65,66,40,35,67,41,34,36,49,19,22,31,32,58],[39,69,16,51,11,45,55,75,13,80,50,62,74,76,83,84],[85,96,20,110,59,68,70,73,81,82,86,113,53,71,72,77],[78,79,87,97,98,99,100,102,103,104,109,115,60,89,90,91],[92,93,94,95,101,105,107,30,108,114,116,118,129,161,57,174],[200,215,229,88,106,111,112,119,120,121,42,47,123,132,139,140],[142,146,54,176,192,202,203,271,1,117,48,122,125,127,128,131],[133,134,135,136,137,138,141,143,144,145,156,157,158,159,160,162],[168,170,171,175,178,179,180,184,185,186,193,201,204,217,218,221],[222,228,230,231,63,253,17,18,21,28,124,126,130,52,147,148],[150,151,153,163,164,165,167,169,173,177,181,182,183,187,188,189],[190,194,195,197,198,199,205,206,207,208,209,210,211,212,214,216],[219,220,223,61,224,225,226,227,236,274,277,3,8,29,38,149],[152,154,155,56,166,172,191,196,213,232,233,234,235,237,238,240],[241,242,243,244,245,246,248,250,251,252,254,255,256,260,261,262],[266,267,278,279,280,281,282,283,284,285,286]]
def s31d2:=mD WD WP 4 8 [3418288948]
def s31x2:=t16 s31d2
def s31d3:=mD WD WP 19 33 [0xcacbbebf46f6fbf34cb6f33b3be01f334]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 295 115 [0xfd17d01354fd17eb7fd11913cd8c41f1ab3c41f0b3cd4c4f233cd54fd11ac4138cabec418c4f011cd80f33d338f830bf234ca01f0bfd11b4caf8401f0b4cbd5b,0xf234c7cbdfb3cbbebfb3cacbbe154cb6bf3cd4cacb6bf346f6f13540f6fbfb3cb0f33b30bf23fd11c4c70f6f35401f42d63401f42fd17f801f422f344f8401f4,0x22401f423cd4f1bd96124cabe0bf14fd11d0bf234d9602f054d9601cd4cad96014d9fd11e6124d9601fa64d960fa714f7060134601f338d9f271254fd11fd901,0x8d901f4ab84d901f3354f57d901f4a4d901fd12054d9f70018f7001f34801f33b301f33b834f85bf2b301fd180b3f7113cd54f7113f148f85b7]
def s31x4:=t16 s31d4
def s31d5_0:=mD WD WP 373 72 [0xd7c413cd54fd18101234c401fd121cd54c40123fd1824f72c401cd54f72b5fd1830128f86013cd8caf860137f86012b834f4b013cd54caf4b0137f22f4b01234,0xfd11912354c41f1ab5c41f0b234c41d33cd54c4f23237dfc41b5c4b413cd7cac4b4137c4f08128bcc413cd7cabcc4137bec4128c4613cd7cac46137c4612b834,0xc4f0112354b6c413cd7cab6c4137fd1840128c40123f2a40fd185123540123fd12270bfd33cd7ca0bfd3370bfd32b834c70d33cd5401f1a801f0b3b3ca01f0b3,0x701f0b2b834f2201f0b2701fa8b301f0b23fd11b4fd18601f0b234f84b701f0b3cd4ca01f0b34f83012354fd123013cd701f73b3ca01f733701f732b834d7cb1,0x3cd540f74b5ca0f741370f7412b834b41fd1872354cbb41d68cbf04b418cbd5128cbdfb5]
def s31d5_1:=mD WD WP 391 82 [0xcbb4bf2354c7cbb4b3cbb413cd7cacbb4137cbbe128cb6bf234cb613cd54cacb6137cb612b834cbf2712354cb0123f2a4cb0bf3cd54cacb0bf37cb0bf2b834c7,0xcb03cd54cac7cb0370f6f18fd1240b50123fd11c8cbfa9123701f23d68b401f422340bff23235401f42b301f4223401f233cd54f5801d637f58f04018f58013c,0xd7caf580137d50bf1234c7df0b301fd1882354fd11a018c70123f7540123f75fd1894fd18a0123f7540bffd125235401fd18bb30bf123fd1264f1b6bf123401f,0xd18c2354f1bd9012701f873cd7faa01b3cafaa0137bcf8812860bff4323401f433cd54f5901b3caf590137f59012b834ca601f89546012b8f894cabe60154be6,0x12b84be012f0554be0bf1234cabe015401fd18d238fd11d01b360bf23f05460123f2a40fd18e12354]
def s31d5_2:=mD WD WP 371 99 [0x60123fd12740fd18f12354601fd128234d96018d96012460bf13cd4ca60bf134601b83cd4ca601b834612b83f2f4f06612b834601b83f144f11601b83401f8a3,0xcd54f8b01b3caf8b0137f01012f057f0101cd7fd19001238b6f27b5b60123f2a4fd191012354b6f4cb5fab013cd7cafab0137fd1920127fd193013801fd194b3,0xfd129012b3fd129f27b5f27bfb5f6ebfb3c7f6eb5d9012f0580bf123f2a4d90bf2f0554d90b3fd1950123f2a40123f2afd1964fd1970123f2a4fd198b70fd12a,0x1fd0f0354f4c0b5f4c0f8c18fd1990128f4c013cd7caf4c0137f8d013cd7caf8d0137f8d012b834d901f4a354d901f4a7fd11f0bf1380bf1f4ab8340bf13fd12,0x54f8ed90137f8ed9017f8e0bf1b834d9012f34540bf1f34cd7ca0bf1f3470bf12b8f3440bf1f34fd19a54fd19b0bf1f347]
def s31d5_3:=mD WD WP 232 104 [0xbf12f2af344d90bf1cd54cad90bf17d90bf12b84d90bf1fa654d90fa7bf17f57d90bf124d901cd54cad9018d9fd11e0128d901fa67d90fa718c70bf13cd4f70,0xbf1354f700b30bf1b83cd40bf1f333540b5ca0bf1b834f060bf1270bf2b83f5a4f440bf2b8340bf1b83f144f110bf1b834f88013cd54caf880137f06013cd70,0x13f5a8f440138f06ca0137f44b7013f2ff147f060138f06f110137f7112b88f85b7013f5af147f711237f44013f148f44f110137]
def s31d5:=((s31d5_0++s31d5_1)++(s31d5_2++s31d5_3))
def s31x5:=t16 s31d5
def s31d6_0:=mD WD WP 299 93 [0xd7c412354d70b5fd19cb7c40123fd1217f72c40123b0f72b5f86b7f4bb7c41d3b3c4b41b3bcc4b5c46b5b6c4b5c40123f057bac40123b0c4013cdb0cac40137c,0x4012b88f22c401270bfd38c70b501f1ab301f0bb301f0b23401d33cd54ca01d33701d32b88f2201d327c4018fd19db701fd12bb3fd12301b301f73b3d7cb1b3d,0x7013cd7cad70137d7012b88f22d701270fd12cb30f74b5cbb4b5cb6b5cb0123f057bacb0123b0cb0bf8c7cb0b3cb013cd7cacb0137cb012b88f22cb0127b401f,0x238b7f58b401b3f58b5b401d68f04b4018d50128dfb7b40bfb5c7b40b3b4013cdb0cab401376123f5670fd19e1237]
def s31d6_1:=mD WD WP 324 114 [0xfd19f012354c70123f5670123f75b00123f754b401235401fd125b30fd1a01b30123fd1267f1b61237f1bb6b5f1b0bfb5f1bc70b301f878faa01b30f08b5c7bc,0xb5bc013cdb0cabc0137601f4328b7f59601b3f59b560123f897be60123b0beb560bbb560123f05b0f7660123b0bab760bf12346013cd54ca601376012b83401,0xf8a2354f8b01b3f01b7b60123f057bab60123b0b6013cdb0cab60137fab01280bb1f4d8fd1a10bb18ba0bb127ba012370fd12db5fd1a20b50bb12f0570bb13cd,0x7ca0bb137f270128f27b5f6eb70bf123f0580bfb3c70b50123f2a70123f2a4fd1a30123540bbb50123fd1277f76ba0127f760bf237f76c70b3]
def s31d6_2:=mD WD WP 230 83 [0xba0fd12a12354baf4c0b3b7ba01fd0f08ba0f8c18f57012801fd128b3ba0bf1b3ba013cdb0caba0137f8d01280bf1f4a8f8e0bf180bf123f3470bf1270b5d90b,0xf1238d90bf12b0d901237d90127c70bf12340bf13cd54ca0bf1370bf12b834f880123540f0db5c7013cd7cac7013701b83cd7ca01b837012b83f2f7f06012b83,0xb0f060127012b83f5a70128f44012b837f44012701b83f147f1101b837fa9012801fd1a4b30fd1a51b3]
def s31d6:=(s31d6_0++(s31d6_1++s31d6_2))
def s31x6:=t16 s31d6
def s31d7:=mD WD WP 80 116 [0xc401235401d3b3d701b3cbb7b4b70123f567f1b01237bcb76b7b6b70bbb50123f057f7601237bab70bfb5c70b5013cd7ca0138012b8b3f220128]
def s31x7:=t16 s31d7
def s31d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 9:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 12 s31B s6B s6L (zS 16 s31B s0B s0L (zS 4 s31B s25B s25L (zS 2 s31B s23B s23L (zS 16 s31B s1B s1L (zS 2 s31B s0B s0L (zS 0 s31B s13B s13L (zE 0 2 s31B s28B s28L (zS 1 s31B s29B s29L (zS 16 s31B s30B s30L (zS 0 s31B s19B s19L (zE 3 4 s31B s22B s22L (zS 1 s31B s1B s1L (zS 8 s31B s6B s6L (zS 1 s31B s0B s0L (zN)))))))))))))))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 67 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [16,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,16777216,134217728,268435456,2147483648] [1,2,4,8,64,65536,131072,262144,4194304,33554432,67108864,536870912,1073741824] s31C1 s31K1
  have l2:=lSF2 s31d2 0 [] (dH s31P 0 0 []) c (LN0 true s31T 1)
  have n2:1=s31d2.length:=by decide +kernel
  have l3:=lSF2 s31d3 1 s31x2 (dH s31P 2 4 [48096]) c l2 n2
  have n3:4=s31d3.length:=by decide +kernel
  have l4:=lSF2 s31d4 4 s31x3 (dH s31P 16 32 [0x1f3dbbbbdaf3dc6bbdadac6dbbbdbc61]) c l3 n3
  have n4:55=s31d4.length:=by decide +kernel
  have l5_0:=lSF2 s31d5_0 55 s31x4 (dH s31P 111 40 [0x10e010fa000101bbda1101e0042c654db242442f025c6dbf0274e0f0351f03dcfa115fa11dcb4d10b40d114cccc1e05141b10d20f040c9db605101cd50cd5f05,0x6a4acd5f06f0265e2655f05f060f04101c61cedd]) c l4 n4
  have l5_1:=lSF2 s31d5_1 55 s31x4 (dH s31P 154 116 [0xceddb36b44ded32a202e0c7c7f3df3d24cede2e1d4d5dfd4b4d3d5f6b151540f07d4b1f280d50f6cf12cef13566df611f07f13114f121571f140f1450015144f,0x155f16f17f185f0310f1804ce0dd151411dcb311001c061101e022d60d661020016017d724def08f6d00f6d00d1d3f080611f09f09c1f0ad7108]) c l4 n4
  have l5_2:=lSF2 s31d5_2 55 s31x4 (dH s31P 173 35 [0x1086ad6f0af0bf198f0cf0a8f0df0e0022fd01886d4f0bf1af295f08d5f1911b4b6b511306f6e010fa2cc66011f6e1e851f1bb1c1e0b18b1844b1e14b1c95c95,0x2f1b8f1c0151f1c8b1c20e12b1b1f0a0b10151d74c3151f6e0e121b01b1bdf1df0f2b12bdd8f2a282822bd22b011f1d1f0f1f2b1baba1f2bbe2c2f00bec22821,0x521c210bdbef1c01f1ef10101bdf1ef10be]) c l4 n4
  have l5_3:=lSF2 s31d5_3 55 s31x4 (dH s31P 113 84 [0x1c2f1c1bdf00d8be1f0ff1c1bdf00c2d8bef1cf2a0e0bdf0b0be00be00f190f0c0e0bdf0d00bd00f0e00be11f1ef00f001be1f1afd025b1b111b1b61f10d85d2,0xf28f29fa3b0b1e055bd11d8b05f1ffa3f1fb514f3e11f205010e0f2c6011f2d5f3ef2e5f2df2e144f2c5]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:232=s31d5.length:=by decide +kernel
  have l6_0:=lSF2 s31d6_0 232 s31x5 (dH s31P 1304 44 [0x42a4e084224bb5424e0115011040084474c5507020013105b00e2a0e0da00210778c6db2148b9bc027f02010701020013105b00e4702fa00f030e1272e113125,0xb00213120dc2272d1ccd22406220425112011022f2f272e0f04f052fd02b2f062424ce442442dd442de44d357731479711774d447e187d5dff07884488778f28,0x6611f12f1327a042e0c7b42200274427f1472e0f15f16f17282448f1872e1ca1100d6f08f09478f0a2f0b44b9bcbbc5660c6131f020f03b911b9d100f046d3bb,0x6dff12b9b9f15d6b9b9bcb91bc1bce0b9b9bcbc55b3b30110cc00f05b355b3f07f13f16f080f1920d2078f17b9bc1010870f067722c1a8c18e144c7c7b1b1c10,0xa0af0cf0df0ea4e074044a4a24544c94040f1a5dd9061060041040e013105b00e3fd02e0f290022760296a6240484a45115011044f1bf1d5cd5cdf0faad88de4,0x46996a656cd5969684a4545484845cdcd5f2af2bf00f1e5cdf105f1fcd6d36e1c56f0cf1a60f2916130f301166f1bf10060b565e115155655b35e0b35e0f0d50,0x1105f1df1f050b65f0e04f3e0f0f0f3051010d80442e01150110200274427822b9bc07040013105b00e3440088017007041040e013105b00e5424e0115011048,0x4474e0f2052c1c122076772404e05115011044f2cf2df2ef3f42ce4e08422422424224f405bbb9660110c511c5f2000f2cbb66f40c5c55515155c55e0bc55011,0x500f2d55b3508400f2ec55101006106001020013105b00e420e17204262042511201102e1f31f6ff4129f7077991144f42f4366f21f71f44f32f45f462a2e2c,0x7bfb4220202474f21f4762e0f4822f49f4af33215f0b4f346f4b2f0944cfc8352a22a02e1c7b0b122002e072f44c1c12f482e5f35f4cf4d2e04742e0442e05f7,0x2c9200f32f2f22f4ef366e0b90110661316cff73600f316e0f40f456cf6f496f35f4eb3cf1c8b3f741b33b3b3c8e0cf6c8c855b3bc0110b300f6fb35b35f46b3,0xf4ab3f4cf363f010fa4200f41f216f33f4dcfc810106f751c2002f765779fa5074d44474341240e1f774511401104fa6fa7040a4f4f541900f50f51714270021,0x1501102002270022f52f53110f760f5003b00e37f427110e03030e07050f510e37f4370e1704020013105b00e17f2100f220e01060204051100110e0d5f71117,0xf540e2f7802f772bab0f222f443f373002409742cb52f54f32110f4f0f520e03f790e1dff45611003030030fa8300311050f530e3f07f46b3110e261228c0b,0x4e177b4e00b40a264062382211211501102002231133]) c l5 n5
  have l6_1:=lSF2 s31d6_1 232 s31x5 (dH s31P 1488 52 [0x46021141150110400846541135411242f7a2760096c0624248c0c0f7a33515131c01010131c01e086863116311696c06811381138fa98f7b113131313131c01e,0x4020013105b00e3797110e07474021e3f55451140110f7c004350472273822112213125b0011020021e122330076772424f56f23335151e00101e277a00227,0xb47b47007077071f57f23b4e110121e101e0771e0faa12f5522f56f571c21f7d1214424464924146430e184511401108004f245261400211501102002620022f,0x58f387001f2890e06204051100110e080e32406f7e42cb5f2f110f240f580e03fa80e1f126016130030030f79300311050f380e3f13b301b3100742772f599a7,0x4e074a4024e1a44511401104a90404f5a54026a272804272e0115011020022722f5bf7ff8027107b40f81f5c9a1b47c4bf6a077f5df5e001007a04020013105b,0xe0100f14f470070f820f830e0f6d0f840e0f857097c4bf8a1f82711fab79f39c3f5fa1f861722af8780fac0797c4bfaf8830d92298946f59448f22f8368862,0xc1c12f48c7c78f57aa8e2f89f8ac7c7f398f25f6000d1f5af20f5b0110c411c466f15f49b4b4c4c46006f25b5b6bff3ab5c4b51bf1bfb4b4bfb5b6bf00cc55f7,0xf0f81131f5d0f84b3b3f16f4ab4b4b300b3f60b6f3bb600d2f801193316f5c11f5ef17f33f6bf6b6f61f8b6b4b488f8cf8df3af3baa4464240464a4484511401,0x108004f8e526042e0115011020026282e0f8ff90006a01104020013105b00e0100f189611090f910fa20f920e11f91611fadf936f26a0f94066f62f11ca30e06,0xf8e6f8f0613160f92611f116b5d6611f1166060b3ca1ca1b311ca6b6ca00b355f900110b3b6f08b311b30b30e01442511501107008220078f63f9508801103b0,0xe32110e03030e0880020e320e2a040e040e2607110013105b00e41410e267080020013105b000d90e37060104051100110e180020e244112e04f9622004406f,0x63003110e03f640e13110030030f6530030b3f950110e3511011240251150110700f97744f34511571137f987f9333744f34511571137f987f9951143114f9a4,0xf98411313151513131644851315961136969511481148f9b484f9c11313151513131f9a8151f660242f272b1b1c1b1f9bf39c3b1c20b1f670f680044b1e122b1,0x2b12b10b10a0440e044a4b144f2f4f9cc9554242240407676f5fc3c3f262400f274c343351335d0b0151510133021312d72d71e0f0a44f4b51153113faefaffb,0xfb151143114f274c341131315135d01313d7d71e004425115011070082211330670110013105b00e34110e07226f872002422335121e00101e224f960e11144,0xc12e0a002b12b1200282e0022022b1e0200f2f225440e122c9c9]) c l5 n5
  have l6_2:=lSF2 s31d6_2 232 s31x5 (dH s31P 996 17 [0x7f9df69600fb2fb300241251150110700fd0ef44007f62fb4fb50f9d0fb21105b00e41410e2f690fb3053040e740e1607040013105b00e340e27006f880200,0x10e045110e01100d90e5c3b1bab04435302060fb4110e03f650e1300131050050f6450050b30fb5110e41510022074472a511501104008277278fb6fb7fb8f3f,0x28828282e1b0b0221312fb9fba2e0b0b12e2bafd0f7fbb2b0232c7fd0f9b028828282e2c2d022fbcfbd22c22e2fbe21c221f6a0b12b10fbffc0bab0fc12f2722,0x8828282e21312c2d02f6ad92e0c2b12e2fd101fd102fd1032288231183118c3228211321132e111313131213312d711b12bab042fb9fbc0f6a2f672fc2fc3fc4,0x2f6a23f672fd107fd108fd1092288282820022bdfba22befbd2e0be20020607001002a0013105b00e010e08f7d0f8900f660f6820e0bd0fc5be0fc60e380fd10,0xc0f66f6802d90bdfd10d0befd10e0e12882be8bd8d9f8a00d982bd2be2002be00bd4242a4e0242242e2442f3c5d16fb66f0cf35f25b50e0fbf131fc20fc5baba,0x131fd110bafd111f3cb5b1b1babab500f3cb6b0f9eb5bab51b0fd113fd1141b03b0b1b1b0b5b6b0ccb3fb7b3f0df4cf60b60e0fc0131fc30fc655b1b15005f9f,0xb6d2fb8f0ef4df22fc700fbb131fbef273314fc111fc4f6cf6c4fc8fc94b1b1fcafcbf9ef9f2244224a02e01150110200274427f7e2e1fccfcd0670e04a00100,0x13105b00e010040e020e2f2066fcc0e0110cb11cbf3cb5f1af4ec9c9cbcbf3c0b50551515e1b55e0b35fcd0e01105b65f365c9505006fce030f3a00fcffd11f0,0x3f9e0e13b611031001e030b530030b3fd1200f3b005fd1210f9f0e01e000100f61fd122f69730610e0f8bfd123fd124002442511501101003007f23fc7f23fc,0xefd120fd125fd12600fc8fd1275223074fd128446490e14c344fcf551410101224330401410e0fc9fd129fd12a262700211501101002820022fd11ffd1210fd1,0x22fd1230f8c00fd127fd1290fca0e13b611001001e030b50e0f010f69fd1240f8d005fd12a0fcb0e611040201150110e27f75110e370061e10051100110e7670,0x1101150110e2110e3]) c l5 n5
  have l6:=(LNa l6_0 (LNa l6_1 l6_2))
  have n6:170=s31d6.length:=by decide +kernel
  have l7:=lSF2 s31d7 170 s31x6 (dH s31P 1530 109 [0x7bbda2992b0b9323bcb02c6db323f02f032dc2a2a2d189cc7bb2978787d2878f047f05228f062b92bc2ce2dd2e1bcb9debcd3b9bc22b9d422d589cc496969956,0x95969696a64da9545484848df4a4f075b043534b09f28439349e0f12f134aa9ab2495f30f145f15f305a5f30f16aaf177bbf184994b053435b04d683438f084f,0x98a4a8f0a7bb4989f0b5875787878785454848484845c5f195f0cc55c55c5f0df3ff3ff0e69929f182b0993b72399b0b82993239f1a292a2a2f29296989f0b9,0x6969f1b69699f1d22692cf2c82f0f2d82f2a2e0f2bc8cff00c8f1ecfc822cff1022f1f7330c6f3ef200d6f2cf2d0b03f2e3b703f37f40b0b80990f310a0a0f6f,0x7d2979f1b737939373097009f3733f370330f4100f7003f423f430f370030e18686311639313636939f216c069811381138f7113138f448c0c0f321131311313,0x131331c0113e01c0133f45f461ac03ab21373f47133f48133f4913131313133133a1a3f4a7979711373133937f33979f3431133113f4bf23f23f351131313131,0x3131633098f4c098f4d0b0393b70399b0b809f47090a0a0f4e8f046869963609633939006838d00380800f3603f733f740d00030e17aa7dcfa4f757f09f76fa5,0x7b0c4373bfb07f31f77373fa6fa79e07f05979f1d7bf979bf79f217f339a9a7a99bfc4c4bff4ff50f51f52b2f53aab2b2bfc4f22bff54c4bfaac4b2f78aab2b2,0x6aa698f79698f7a6b093639b06993639fa999b28f0668699ca69699699f346996aa9a8f118ca8f7b8f558aab2caf11f7ccaf56f11caaaf11b2aab20c6898f570,0x92882d08380830f4f0082330b03faa3b703d0f7db0b80f24f580f380a0a0f7e232d03f593230f24200203f5a3f5b0d00030e1ce44f0f511531133f7f3f801313,0x393f81f50c3c3f7b51143f59313434f583f5cf5d4c34f5e11313113131313515113e0133c3133f82f831a33ab2131389138f8423f8513131313133132a1a2fab,0x288231183118f51228211323133f3932f5f2e0f86113131312131210d6f87909facf884330b05f893b7035f8ab0b80f24f850f250a0a0f60dd44d853350330f5,0x200f5554540f24433f393f3a00403f3b5f610500300d90d902dc898f8b2928df82f2ab08ba8f418f4b8b2f5322b282aa2b0baf8c3b723b0f8db0b82f38f8ef8f,0x3f9023f91f92fadf932f26b22b0ba2b0b02f5cf5d2f5ff3a2b2a2a2f26b0baf94b0f62bab022bab2f6322b2b24f0929492f954aa4b023432b04f2523432f962f,0x26b224f0742f2b5cbcb5f70f32f35f36b222b22f72424f7224f5e2f8642f264a2b2a5cbf645f65cb522cbb222b2def14f19f00f4233f73b733b7f22b5b5f7cf5,0xa33f3bb733b7f94b5b5f643b8b7f97b5b53b7b5b533b83b83b83b83b7b73b6b8b6b8b8d3f15f0cf1ef4333f74f54b6b6f56f5b33f61f62b6b6f65f99b6b63d4f,0x16f0df10f0133f010f31f9a9f9bf9c090330b2f7800b2b2f0133f010f38f66f27f67f680f250330b2f6300b2b20b033faeb7f01b0fafb80303f973f990f01030,0x330aa03303a0a031309130fb0130fb1130f9d131313131aa03b2d5f17f0ef1f31130110b200b231130110b200b21131313101031a0d7a]) c l6 n6
  have n7:20=s31d7.length:=by decide +kernel
  have l8:=lSF2 s31d8 20 s31x7 (dH s31P 42 89 [0xbbdac6dbb8b7b7b8f02f03dcd1ccb2b2d2b8b7b7b8f04f05f06ceddb2b2deb8b7d3b8d4b7b8b2b2b7d5b2b2df]) c l7 n7
  exact lSr2 s31B l8

def s32T:=0x88fa88fa88fa88fa
def s32R:=[0,1,2,3]
def s32E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:List SD:=[]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:List (List Nat):=[]
def s32d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 4:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zN
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384] s32C1 s32K1
  have l3:=lSF2 s32d3 0 [] (dH s32P 0 0 []) c (LN0 true s32T 2)
  exact lSr2 s32B l3

def s33T:=0x606060606060606
def s33R:=[0,1,2]
def s33E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:List SD:=[]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,1,2,3]]
def s33d1:=mD WD WP 6 11 [0xc1dc4c0f6c4]
def s33x1:=t16 s33d1
def s33d2:=mD WD WP 16 21 [0x12c14c012402dc4f6c024]
def s33x2:=t16 s33d2
def s33d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 4:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zN
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s33C1 s33K1
  have l1:=lSF2 s33d1 0 [] (dH s33P 0 0 []) c (LN0 true s33T 0)
  have n1:2=s33d1.length:=by decide +kernel
  have l2:=lSF2 s33d2 2 s33x1 (dH s33P 4 4 [257]) c l1 n1
  have n2:4=s33d2.length:=by decide +kernel
  have l3:=lSF2 s33d3 4 s33x2 (dH s33P 4 4 [291]) c l2 n2
  exact lSr2 s33B l3

def s34T:=0x8e8e8e8e8e8e8e8e
def s34R:=[0,1,2]
def s34E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:List SD:=[]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:List (List Nat):=[]
def s34d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 4:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zN
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s34C1 s34K1
  have l3:=lSF2 s34d3 0 [] (dH s34P 0 0 []) c (LN0 true s34T 2)
  exact lSr2 s34B l3

def s35T:=0x98fa98fa98fa98fa
def s35R:=[0,1,2,3]
def s35E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(65280,4,[0,1,2],false),(61680,4,[3,0,1],true),(50115,4,[0,1,3],false),(13107,3,[2,0,3],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(3,0,2)]),(3,[])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[1,3,4,5,6,7,11,12,15],[0,2,8,9,10,13,14])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0,1,5,3,4,2,6,7]]
def s35d3:=mD WD WP 5 7 [2038308]
def s35x3:=t16 s35d3
def s35d4:=mD WD WP 14 18 [0x1d3234d701b3cf018]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 6:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 8 s35B s3B s3L (zS 4 s35B s6B s6L (zE 1 2 s35B s34B s34L (zS 0 s35B s1B s1L (zN))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,64,128,2048,4096,32768] [1,4,256,512,1024,8192,16384] s35C1 s35K1
  have l3:=lSF2 s35d3 0 [] (dH s35P 0 0 []) c (LN0 true s35T 2)
  have n3:1=s35d3.length:=by decide +kernel
  have l4:=lSF2 s35d4 1 s35x3 (dH s35P 8 8 [538251571]) c l3 n3
  have n4:3=s35d4.length:=by decide +kernel
  have l5:=lSF2 s35d5 3 s35x4 (dH s35P 13 17 [0x42641e270e11e10e7]) c l4 n4
  exact lSr2 s35B l5

def s36T:=0x8aee8aee8aee8aee
def s36R:=[0,1,2,3]
def s36E:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(61680,4,[0,1,3],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[1,2,3,5,6,7,9,11,15],[0,4,8,10,12,13,14])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0]]
def s36d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 5:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 4 s36B s34B s34L (zN)
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,32,64,128,512,2048,32768] [1,16,256,1024,4096,8192,16384] s36C1 s36K1
  have l4:=lSF2 s36d4 0 [] (dH s36P 2 3 [227]) c (LN0 true s36T 3)
  exact lSr2 s36B l4

def s37T:=0x889a889a889a889a
def s37R:=[0,1,2,3]
def s37E:=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(13107,4,[0,2,3],false),(61680,4,[3,0,1],true),(255,4,[0,1,2],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,3,4,7,11,15],[0,2,5,6,8,9,10,12,13,14])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[0,1,2]]
def s37d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 6:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zS 0 s37B s33B s33L (zS 4 s37B s14B s14L (zS 0 s37B s27B s27L (zN)))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,16,128,2048,32768] [1,4,32,64,256,512,1024,4096,8192,16384] s37C1 s37K1
  have l5:=lSF2 s37d5 0 [] (dH s37P 12 17 [0xe11e12e10e91e121]) c (LN0 true s37T 4)
  exact lSr2 s37B l5

def s38T:=0x889afafa889afafa
def s38R:=[0,1,2,3,4]
def s38E:=[(0,0,1),(1,20,22),(2,0,4),(3,17,25),(4,5,21)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(16711935,6,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false),(15728880,4,[4,0,1],true),(3342387,4,[0,2,4],false),(858980352,4,[0,2,3],false),(2857740885,6,[0,1,2,4],false),(3284386755,5,[0,1,3,4],false),(4042260480,4,[3,0,1],true),(4294901760,6,[0,1,2,3],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(3,0,2)]),(6,[]),(5,[]),(7,[]),(8,[])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,23,27,31],[0,2,8,10,16,18,21,22,24,25,26,28,29,30])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[3,2,0,4,1,8,10,6,9,16,13,14,5,11,12,15],[18,20,21,17,7,19,22,23]]
def s38d4:=mD WD WP 6 10 [67195831636]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 73 113 [0xd70d3235401f6db301f6bb3d7da0b3d702f05701f3b238cfc6018c6012fd1177c6012f05701fa5237dacf018cf012f0570f771237fd1180b5]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 22 33 [0x1d32354d701b3c6b7cfb7dab7012f057]
def s38x6:=t16 s38d6
def s38d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 8:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 0 s38B s28B s28L (zS 8 s38B s32B s32L (zS 4 s38B s6B s6L (zS 0 s38B s26B s26L (zS 16 s38B s33B s33L (zE 0 3 s38B s35B s35L (zE 1 2 s38B s36B s36L (zS 20 s38B s14B s14L (zS 16 s38B s37B s37L (zN)))))))))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 10 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,8388608,134217728,2147483648] [1,4,256,1024,65536,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s38C1 s38K1
  have l4:=lSF2 s38d4 0 [] (dH s38P 0 0 []) c (LN0 true s38T 3)
  have n4:1=s38d4.length:=by decide +kernel
  have l5:=lSF2 s38d5 1 s38x4 (dH s38P 30 33 [0x24210022330e03422b1b1240601601240]) c l4 n4
  have n5:14=s38d5.length:=by decide +kernel
  have l6:=lSF2 s38d6 14 s38x5 (dH s38P 174 77 [0x60e160e03b211724423e1030060711b324423e1060e0a00b00e0303110b470912b84b9412253351e09b515515110ba70912442533591e1b6b71551151157bb,0x7bc110124423e10a1b601e101e00313130e1b00b511b704403e101102e00e2304413131004043]) c l5 n5
  have n6:6=s38d6.length:=by decide +kernel
  have l7:=lSF2 s38d7 6 s38x6 (dH s38P 38 46 [0x6b20b311a2e18338011b022b42e00830382e151312e28]) c l6 n6
  exact lSr2 s38B l7

def s39T:=0x1a1a1a1a1a1a1a1a
def s39R:=[0,1,2]
def s39E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:List SD:=[]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[0,1,2,3]]
def s39d1:=mD WD WP 6 10 [66610777892]
def s39x1:=t16 s39d1
def s39d2:=mD WD WP 13 21 [0xd324cb0b50f41b5da0b5]
def s39x2:=t16 s39d2
def s39d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 4:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zN
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s39C1 s39K1
  have l1:=lSF2 s39d1 0 [] (dH s39P 0 0 []) c (LN0 true s39T 0)
  have n1:2=s39d1.length:=by decide +kernel
  have l2:=lSF2 s39d2 2 s39x1 (dH s39P 2 2 [1]) c l1 n1
  have n2:4=s39d2.length:=by decide +kernel
  have l3:=lSF2 s39d3 4 s39x2 (dH s39P 4 4 [291]) c l2 n2
  exact lSr2 s39B l3

def s40T:=0xab00ab00ab00ab0
def s40R:=[0,1,2,3]
def s40E:=[(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[0,1,2],false)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s40d3:=mD WD WP 17 32 [0xfd1a60124fd12e1234fd1a7b7cade014]
def s40x3:=t16 s40d3
def s40d4:=mD WD WP 46 60 [0xc601234012c18c00128cfb7b4b70123f56401d02340123cd4ca01234deb7]
def s40x4:=t16 s40d4
def s40d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 6:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zS 2 s40B s6B s6L (zS 0 s40B s9B s9L (zE 0 3 s40B s39B s39L (zN)))
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,512,2048] [1,2,4,8,64,256,1024,4096,8192,16384,32768] s40C1 s40K1
  have l3:=lSF2 s40d3 0 [] (dH s40P 0 0 []) c (LN0 true s40T 2)
  have n3:4=s40d3.length:=by decide +kernel
  have l4:=lSF2 s40d4 4 s40x3 (dH s40P 34 36 [0x1781024019a1001b0b10125012610103013]) c l3 n3
  have n4:10=s40d4.length:=by decide +kernel
  have l5:=lSF2 s40d5 10 s40x4 (dH s40P 21 29 [0xe214563b2b322010e510b4b5b6b7]) c l4 n4
  exact lSr2 s40B l5

def s41T:=0xa8af8800a8af88
def s41R:=[0,1,2,3,4]
def s41E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,5,21)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:=[(202116108,3,[0,3,4],false),(572662306,4,[2,3,4],false),(2694881440,4,[1,3,4],false),(2863289685,6,[1,0,2,3],false),(858993459,6,[0,2,3,4],false),(65535,4,[0,3,1,2],false),(3435934515,6,[0,2,3,1],false),(3425946675,6,[0,2,1,4],false)]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(3,1,0)]),(3,[(2,1,3),(2,3,1)]),(4,[(2,2,3)]),(4,[(0,2,3)]),(5,[]),(6,[(2,2,3)]),(3,[(2,1,3)]),(4,[(0,2,3),(2,0,4)]),(4,[(0,2,3),(2,1,4)]),(4,[(1,2,3),(0,1,4)]),(4,[(2,2,3),(3,2,3)]),(7,[]),(3,[]),(3,[(1,0,3)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(6,[]),(4,[(0,1,3)]),(4,[(2,1,3)]),(3,[(0,3,1)]),(4,[(1,2,3)]),(3,[(2,3,1)]),(4,[(3,2,3)]),(4,[])]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[3,7,8,9,10,11,13,15,19,21,23],[0,1,2,4,5,6,12,14,16,17,18,20,22,24,25,26,27,28,29,30,31])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0,1,2,8,3,6,7,33,28,29,30,10,37,15,31,16],[32,35,36,24,72,27,11,34,38,39,4,12,13,40,41,42],[43,46,47,50,51,52,53,20,60,63,64,68,74,26,5,9],[14,44,45,48,49,17,54,55,18,56,57,19,21,58,59,61],[62,22,65,66,23,67,69,70,71,73,25,75]]
def s41d4:=mD WD WP 47 90 [0xf06d72354f1bf041b3f1bf272b3f276b5fd1a8f270b3f0623f058fd1a9f0623801f8fb834fd1aa0128c501f8f8]
def s41x4:=t16 s41d4
def s41d5:=mD WD WP 283 42 [0xfd12f02354d702b8b3d70235f324c5d702354f22b7f1bb41b3b40f23b3f04b4018f04b5b4023f058b40125f324c5b401254fd12ff1b0237f1b023f057f1b0125,0xf324c5f1b012540123f897be012376023f057c5601234f27023f0554f27023702b83f058023f055f324c5023f0554f22b7023f2a8fd1ab023801235fd1304012,0x35fd1ac40123fd1ad54f2001237c501bd2340123fd1ae54012f4e37c3012b834c3c50127f06012354f06b5f1101b3012b83f32401f8f35701f8f354fd1af0135,0xf324c501237c50fd1b02354c5f2201234fa9012354]
def s41x5:=t16 s41d5
def s41d6:=mD WD WP 58 81 [0xd702354b401b5f1bb76b7023f05701d0238ca01b301bdb3c301b3012b8801235f324c5012354f22b7]
def s41x6:=t16 s41d6
def s41d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 8:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zS 2 s41B s1B s1L (zS 1 s41B s9B s9L (zS 5 s41B s14B s14L (zE 0 4 s41B s8B s8L (zS 0 s41B s25B s25L (zS 0 s41B s21B s21L (zE 1 4 s41B s40B s40L (zE 1 3 s41B s25B s25L (zN))))))))
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 28 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [8,128,256,512,1024,2048,8192,32768,524288,2097152,8388608] [1,2,4,16,32,64,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s41C1 s41K1
  have l4:=lSF2 s41d4 0 [] (dH s41P 0 0 []) c (LN0 true s41T 3)
  have n4:10=s41d4.length:=by decide +kernel
  have l5:=lSF2 s41d5 10 s41x4 (dH s41P 124 23 [0x101101820021009140290bf0020290bf401211a110a12d302101b340e14b511001ab311740504640e0103201d4021b001002210bb8bbbc7bb33c000c0b6b72b,0x1c10e1c1b6b100b11b7d520]) c l4 n4
  have n5:48=s41d5.length:=by decide +kernel
  have l6:=lSF2 s41d6 48 s41x5 (dH s41P 389 13 [0x1e00e211081010101101e5020202029ab3b5711bc0b201e002e1b60b7113b4b031e171b1122bdbe71e10c20810220113b4b03112171e1b0c3122c4c531100102,0x203d63d71e331c61223c70140b11c31d8d90081c61da104040e24041e0c8c9cacbdb0dc0200120020e0b20010e1dd0e020de03020e0201020e420df0320200f0,0xe022020012020e1cc00100f010e0f020f03020202003cd01020e4f040f050220020e0f0620e12cecf693131f073f0813f09103b21610c86e0023203f0a23ce,0x3533d03e0b8abdc4b41b01c9b810100f0bf0c202f0d2d03b93e05b9b011b41f0e0b20511022036b9b85b3bec5c7f0fca5e0cdcf3b9d13311f10100102203b836,0xd2b5cbd233d13]) c l5 n5
  have n6:13=s41d6.length:=by decide +kernel
  have l7:=lSF2 s41d7 13 s41x6 (dH s41P 44 61 [0x1ba1181212191a1b31b41121ba1bab51b2b21ba1cc72bc2b62b72b1bdbec2]) c l6 n6
  exact lSr2 s41B l7

def s42T:=0x99b0ffb099b0ffb0
def s42R:=[0,1,2,3,4]
def s42E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,9,25)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:=[(4026593280,4,[4,0,1],true),(251662080,4,[4,0,1],true),(858980352,3,[2,3,0],false),(4042322160,6,[4,3,1,0],true),(572662306,3,[2,3,4],false),(252641280,4,[3,0,1],false),(2863289685,6,[1,2,3,0],false),(3435973836,4,[0,3,2,4],false),(2863267840,3,[1,2,3],false),(4294901760,6,[0,1,2,3],false),(1431655765,4,[3,2,4,1],false)]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(0,3,2),(3,4,1)]),(4,[]),(3,[(0,3,2),(3,4,0)]),(5,[]),(6,[(0,2,3)]),(3,[(1,3,2),(0,4,1)]),(6,[(2,1,2)]),(7,[]),(3,[(2,3,2),(3,3,2)]),(8,[]),(9,[(3,1,3)]),(10,[]),(3,[(0,3,2)]),(6,[]),(3,[(1,3,2)]),(3,[(2,3,2)]),(9,[(2,0,1)]),(3,[(3,3,2)]),(9,[(0,0,3)]),(9,[]),(3,[])]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[4,5,7,8,9,10,11,12,13,14,15,20,21,23,24,27,28,31],[0,1,2,3,6,16,17,18,19,22,25,26,29,30])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:=[[0,2,4,1,6,10,29,24,28,22,25,26,27,30,12,31],[32,33,14,7,13,34,16,35,36,37,38,3,5,8,9,11],[15,17,18,19,20,21,39,40,41,42,43,44,45,23]]
def s42d4:=mD WD WP 55 94 [0xfd1b101234caf4b0180123fd1224f8301234cad7cb354d7cb2b834fd124013540fd1312b8340fd132b5f711b5f85b7]
def s42x4:=t16 s42d4
def s42d5:=mD WD WP 125 54 [0xf72012354f4b01234cac401354c4012b83401f1a2354ca01d3801d32b834d7cb2354cad701b3d7012b8340fd12c12354cbb4b5bacb0b3cacb018cb012b834d5b,0x7012b83f2f4f06012b8340fd12db5012b83f5a4f44012b834f57b7]
def s42x5:=t16 s42d5
def s42d6:=mD WD WP 37 54 [0xc401235401d3b3d701b3cbb7b4b7bcb70bbb5ba0b5ca018012b834]
def s42x6:=t16 s42d6
def s42d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 8:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zS 12 s42B s6B s6L (zS 8 s42B s6B s6L (zS 16 s42B s1B s1L (zS 4 s42B s25B s25L (zS 1 s42B s1B s1L (zS 16 s42B s15B s15L (zE 0 4 s42B s11B s11L (zS 2 s42B s21B s21L (zS 17 s42B s0B s0L (zS 16 s42B s22B s22L (zS 0 s42B s13B s13L (zN)))))))))))
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 24 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,128,256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,8388608,16777216,134217728,268435456,2147483648] [1,2,4,8,64,65536,131072,262144,524288,4194304,33554432,67108864,536870912,1073741824] s42C1 s42K1
  have l4:=lSF2 s42d4 0 [] (dH s42P 0 0 []) c (LN0 true s42T 3)
  have n4:11=s42d4.length:=by decide +kernel
  have l5:=lSF2 s42d5 11 s42x4 (dH s42P 62 79 [0x371c07121c1a4ab0703b81c2c34b8b121521e1c4861860313553b20803603b3b4b503b9b6ba031]) c l4 n4
  have n5:22=s42d5.length:=by decide +kernel
  have l6:=lSF2 s42d6 22 s42x5 (dH s42P 240 58 [0x1211300310071e041e0a21e0b7211c5b0b112121e02e0525300380022b3bb12142c66b2b311223003500251121221b4c7b5b6c81211310e0133100ba1e321b4b,0xc21e0bd11c9bebf10015510e230320b711cab7bc0e220e312210e230320211b3220020e41221210e4303101e10e210e1522b70e430310511b95bd0010ef60b06,0xb5be0e14e10e14e10e3b1b2b6bf0e1cbcccdb80e5cecfd0d10e530e540]) c l5 n5
  have n6:10=s42d6.length:=by decide +kernel
  have l7:=lSF2 s42d7 10 s42x6 (dH s42P 44 52 [0x7ab0b130038006944bb3003b200b4944900d20b5030309b60490]) c l6 n6
  exact lSr2 s42B l7

def s43T:=0xaafcfcfcaafcfcfc
def s43R:=[0,1,2,3,4]
def s43E:=[(0,24,25),(1,0,2),(2,0,4),(3,17,25),(4,9,25)]
theorem s43B:bOK s43T s43R s43E=true:=by decide +kernel
def s43Z:=[(858993459,4,[0,2,3,4],false)]
def s43C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,8,9,16,17,24,26,28,30])
def s43C1:=t16 s43t.cuts
def s43K1:=t16 (s43t.kws.map mK)
def s43P:=[[0]]
def s43d4:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s43L:Lw true s43R s43T 5:=by
  have z:∀ s∈s43Z,SP true s43R s43T s:=zS 0 s43B s17B s17L (zN)
  have tp:TP true s43R s43T s43t:=mTP2 z
  have c:=mDC2 s43B tp 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,256,512,65536,131072,16777216,67108864,268435456,1073741824] s43C1 s43K1
  have l4:=lSF2 s43d4 0 [] (dH s43P 2 2 [0]) c (LN0 true s43T 3)
  exact lSr2 s43B l4

def s44T:=0xbcbcbcbcbcbcbcbc
def s44R:=[0,1,2]
def s44E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s44B:bOK s44T s44R s44E=true:=by decide +kernel
def s44Z:List SD:=[]
def s44C:List (Nat×List (Nat×Nat×Nat)):=[]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s44C1:=t16 s44t.cuts
def s44K1:=t16 (s44t.kws.map mK)
def s44P:=[[0,1,2,3]]
def s44d1:=mD WD WP 6 12 [0xfd11614f3c24]
def s44x1:=t16 s44d1
def s44d2:=mD WD WP 10 17 [0xc4124cbb7c6b7cfb7]
def s44x2:=t16 s44d2
def s44d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s44L:Lw true s44R s44T 4:=by
  have z:∀ s∈s44Z,SP true s44R s44T s:=zN
  have tp:TP true s44R s44T s44t:=mTP2 z
  have c:=mDC2 s44B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s44C1 s44K1
  have l1:=lSF2 s44d1 0 [] (dH s44P 0 0 []) c (LN0 true s44T 0)
  have n1:2=s44d1.length:=by decide +kernel
  have l2:=lSF2 s44d2 2 s44x1 (dH s44P 2 2 [1]) c l1 n1
  have n2:4=s44d2.length:=by decide +kernel
  have l3:=lSF2 s44d3 4 s44x2 (dH s44P 4 4 [291]) c l2 n2
  exact lSr2 s44B l3

def s45T:=0x9bf09bf09bf09bf0
def s45R:=[0,1,2,3]
def s45E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s45B:bOK s45T s45R s45E=true:=by decide +kernel
def s45Z:=[(43690,4,[1,2,3],false),(21845,3,[2,3,1],false),(52428,3,[0,2,3],false),(61680,4,[3,0,1],true),(65280,4,[2,1,0],true),(13107,4,[2,3,0],false)]
def s45C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2),(3,3,1)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(3,1,0)]),(0,[]),(5,[]),(4,[(0,2,0)]),(5,[(0,2,1)]),(3,[(0,1,0)]),(5,[(3,2,1)]),(3,[(3,1,0)]),(3,[(0,2,0)]),(0,[(3,0,2)]),(3,[(3,2,0)])]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[4,5,6,7,8,9,11,12,15],[0,1,2,3,10,13,14])
def s45C1:=t16 s45t.cuts
def s45K1:=t16 (s45t.kws.map mK)
def s45P:=[[6,3,4,1,9,5,8,2,19,20,18,21,22,11,26,27],[16,7,23,24,12,25,13,17,0,10,14,28,15,29,30,31]]
def s45d3:=mD WD WP 14 25 [0xfd1b20134baf5b024b41f5cb3]
def s45x3:=t16 s45d3
def s45d4:=mD WD WP 55 101 [0x1f6b23401fd12bb3f5b01b3c60bbb3bac60b3f0401b3b41f23b3f04b41b3dab7dabcb501f5cb30f8c1b3baf4c0b3ba0f8cb3]
def s45x4:=t16 s45d4
def s45d5:=mD WD WP 31 50 [0xd701234c6b7b4b7b4b5bcb7da0b70bbb3ba01b5ba0b301d0b5]
def s45x5:=t16 s45d5
def s45d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s45L:Lw true s45R s45T 7:=by
  have z:∀ s∈s45Z,SP true s45R s45T s:=zS 1 s45B s44B s44L (zS 0 s45B s1B s1L (zS 2 s45B s0B s0L (zS 4 s45B s6B s6L (zS 8 s45B s9B s9L (zS 0 s45B s26B s26L (zN))))))
  have tp:TP true s45R s45T s45t:=mTP2 z
  have c:=mDC2 s45B tp 18 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [16,32,64,128,256,512,2048,4096,32768] [1,2,4,8,1024,8192,16384] s45C1 s45K1
  have l3:=lSF2 s45d3 0 [] (dH s45P 1 2 [189]) c (LN0 true s45T 2)
  have n3:3=s45d3.length:=by decide +kernel
  have l4:=lSF2 s45d4 3 s45x3 (dH s45P 22 23 [0x3731725a331808109972b62]) c l3 n3
  have n4:14=s45d4.length:=by decide +kernel
  have l5:=lSF2 s45d5 14 s45x4 (dH s45P 209 124 [0x1133151a10181332616421e021433101916351316b0b15be1e0214151b73316161616301306001b81b21b91ba060b2b9b2b30e73636366366060bbbfbbb40e71,0x3312e05202c024b3b42e05425b64747b07c170070704e3040e213312e052c22042240042422042202b52c32bc2c4040b1b5bcb50e713130042420e05e205]) c l4 n4
  have n5:10=s45d5.length:=by decide +kernel
  have l6:=lSF2 s45d6 10 s45x5 (dH s45P 28 35 [0x46a685569b0006b1455b74b800bab3b4505]) c l5 n5
  exact lSr2 s45B l6

def s46T:=0x889bf0f0889bf0f0
def s46R:=[0,1,2,3,4]
def s46E:=[(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
theorem s46B:bOK s46T s46R s46E=true:=by decide +kernel
def s46Z:=[(572662306,4,[2,3,4],false),(16711935,7,[0,1,2,4],false)]
def s46C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[4,5,6,7,12,13,14,15,16,17,19,20,23,27,31],[0,1,2,3,8,9,10,11,18,21,22,24,25,26,28,29,30])
def s46C1:=t16 s46t.cuts
def s46K1:=t16 (s46t.kws.map mK)
def s46P:=[[1,0]]
def s46d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s46L:Lw true s46R s46T 8:=by
  have z:∀ s∈s46Z,SP true s46R s46T s:=zS 1 s46B s39B s39L (zS 0 s46B s45B s45L (zN))
  have tp:TP true s46R s46T s46t:=mTP2 z
  have c:=mDC2 s46B tp 2 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,64,128,4096,8192,16384,32768,65536,131072,524288,1048576,8388608,134217728,2147483648] [1,2,4,8,256,512,1024,2048,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s46C1 s46K1
  have l7:=lSF2 s46d7 0 [] (dH s46P 32 34 [0x1e101010101001010101010010010010ed]) c (LN0 true s46T 6)
  exact lSr2 s46B l7

def s47T:=0x88b8fcfc88b8fcfc
def s47R:=[0,1,2,3,4]
def s47E:=[(0,18,19),(1,0,2),(2,0,4),(3,20,28),(4,2,18)]
theorem s47B:bOK s47T s47R s47E=true:=by decide +kernel
def s47Z:=[(5570645,3,[2,1,4],false),(2857740885,6,[1,0,2,4],false)]
def s47C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s47t:Tb:=(s47C.map (mC true s47Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,8,9,16,17,18,22,24,25,26,28,29,30])
def s47C1:=t16 s47t.cuts
def s47K1:=t16 (s47t.kws.map mK)
def s47P:=[[1,0]]
def s47d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s47L:Lw true s47R s47T 6:=by
  have z:∀ s∈s47Z,SP true s47R s47T s:=zS 0 s47B s1B s1L (zE 0 3 s47B s35B s35L (zN))
  have tp:TP true s47R s47T s47t:=mTP2 z
  have c:=mDC2 s47B tp 2 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,256,512,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s47C1 s47K1
  have l5:=lSF2 s47d5 0 [] (dH s47P 10 11 [1104042594320]) c (LN0 true s47T 4)
  exact lSr2 s47B l5

def s48T:=0xaaacfcfcaaacfcfc
def s48R:=[0,1,2,3,4]
def s48E:=[(0,20,21),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
theorem s48B:bOK s48T s48R s48E=true:=by decide +kernel
def s48Z:=[(5570645,3,[1,2,4],false),(252641280,3,[0,1,3],false)]
def s48C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s48t:Tb:=(s48C.map (mC true s48Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,21,23,25,27,29,31],[0,1,8,9,16,17,20,22,24,26,28,30])
def s48C1:=t16 s48t.cuts
def s48K1:=t16 (s48t.kws.map mK)
def s48P:=[[1,0]]
def s48d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s48L:Lw true s48R s48T 6:=by
  have z:∀ s∈s48Z,SP true s48R s48T s:=zS 0 s48B s1B s1L (zS 16 s48B s0B s0L (zN))
  have tp:TP true s48R s48T s48t:=mTP2 z
  have c:=mDC2 s48B tp 2 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,256,512,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824] s48C1 s48K1
  have l5:=lSF2 s48d5 0 [] (dH s48P 6 7 [17699088]) c (LN0 true s48T 4)
  exact lSr2 s48B l5

def s49T:=0x888899b0888899b0
def s49R:=[0,1,2,3,4]
def s49E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
theorem s49B:bOK s49T s49R s49E=true:=by decide +kernel
def s49Z:=[(4026593280,4,[4,0,1],true),(16711935,5,[0,1,2,4],false),(13107,3,[2,3,0],false),(65535,6,[0,1,2,3],false),(3855,4,[3,0,1],false),(11141290,3,[1,2,4],false),(252645135,6,[0,1,3,4],false),(3435934515,6,[0,1,2,3],false)]
def s49C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(3,[(2,0,1)]),(4,[]),(5,[]),(6,[(0,0,1)]),(3,[(1,0,1)]),(6,[(2,0,1)]),(7,[]),(3,[(1,2,3)]),(3,[]),(6,[])]
def s49t:Tb:=(s49C.map (mC true s49Z),[],[[]],[4,5,7,8,11,12,15,19,23,27,31],[0,1,2,3,6,9,10,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
def s49C1:=t16 s49t.cuts
def s49K1:=t16 (s49t.kws.map mK)
def s49P:=[[0,3,6,1,4,5,12,8,11,2,14,15,10,7,9,16],[17,18,13]]
def s49d5:=mD WD WP 9 13 [0xc4013cd54d7b7]
def s49x5:=t16 s49d5
def s49d6:=mD WD WP 22 30 [0xc401235401d3b3d701b3cbb7013cd7]
def s49x6:=t16 s49d6
def s49d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s49L:Lw true s49R s49T 8:=by
  have z:∀ s∈s49Z,SP true s49R s49T s:=zS 12 s49B s14B s14L (zS 0 s49B s2B s2L (zS 0 s49B s1B s1L (zS 0 s49B s22B s22L (zS 0 s49B s15B s15L (zS 1 s49B s0B s0L (zS 0 s49B s16B s16L (zE 1 4 s49B s30B s30L (zN))))))))
  have tp:TP true s49R s49T s49t:=mTP2 z
  have c:=mDC2 s49B tp 14 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [16,32,128,256,2048,4096,32768,524288,8388608,134217728,2147483648] [1,2,4,8,64,512,1024,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s49C1 s49K1
  have l5:=lSF2 s49d5 0 [] (dH s49P 5 5 [14640]) c (LN0 true s49T 4)
  have n5:2=s49d5.length:=by decide +kernel
  have l6:=lSF2 s49d6 2 s49x5 (dH s49P 136 32 [0x141e000530031e121e0991e1ab21e12121e042500530031271227e021122500530031441122144b0b34e1121e10e0155310e01331e0b11e0411212211221e1a2,0xb02030e552850e230e158850e430e280]) c l5 n5
  have n6:5=s49d6.length:=by decide +kernel
  have l7:=lSF2 s49d7 5 s49x6 (dH s49P 46 52 [0xab0b4b55005300346645005300346b1400b60b70406560306360]) c l6 n6
  exact lSr2 s49B l7

def s50T:=0x9998fbf09998fbf0
def s50R:=[0,1,2,3,4]
def s50E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,3,19)]
theorem s50B:bOK s50T s50R s50E=true:=by decide +kernel
def s50Z:=[(16711935,6,[0,1,2,4],false),(252641280,4,[0,1,3],false),(4042264335,6,[0,1,3,2],false),(4278255360,6,[4,2,1,0],true),(3435973836,4,[0,2,3,4],false),(168430090,3,[1,3,4],false),(3284386755,6,[1,0,3,4],false),(1431655765,4,[2,3,4,1],false),(4026593280,4,[4,0,1],true)]
def s50C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,3),(0,1,3)]),(1,[]),(2,[]),(3,[(0,3,2)]),(4,[]),(5,[]),(3,[(1,3,2),(0,4,0)]),(0,[(1,0,1),(0,4,3)]),(0,[(3,1,3)]),(3,[(0,2,0),(1,4,1)]),(0,[(0,1,3),(1,4,2)]),(6,[]),(7,[]),(0,[(0,0,1)]),(8,[]),(3,[(2,3,2)]),(0,[(2,0,1)]),(0,[(3,0,3)]),(3,[(0,2,0)]),(0,[(0,1,3)]),(3,[]),(0,[])]
def s50t:Tb:=(s50C.map (mC true s50Z),[],[[]],[4,5,6,7,8,9,11,12,13,14,15,19,20,23,24,27,28,31],[0,1,2,3,10,16,17,18,21,22,25,26,29,30])
def s50C1:=t16 s50t.cuts
def s50K1:=t16 (s50t.kws.map mK)
def s50P:=[[1,4,5,3,0,8,12,23,14,2,22,11,24,29,25,26],[27,28,30,31,33,6,7,9,10,13,15,16,32,34,17,35],[18,19,20,21]]
def s50d4:=mD WD WP 11 19 [0x1f0bfd1b334cb6bf28]
def s50x4:=t16 s50d4
def s50d5:=mD WD WP 69 104 [0xf4b012354b6c4b50bfd3b301f0bb301f0b23401f7323540f741b3cb6b5cb0bfb3c7cb0b3f5901b360bf1234f8b0123540bf1f4a8]
def s50x5:=t16 s50d5
def s50d6:=mD WD WP 27 41 [0xc401235401d3b3d701b3cbb76b7b6b70bfb5c70b5]
def s50x6:=t16 s50d6
def s50d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s50L:Lw true s50R s50T 8:=by
  have z:∀ s∈s50Z,SP true s50R s50T s:=zS 0 s50B s19B s19L (zS 16 s50B s3B s3L (zE 2 4 s50B s22B s22L (zS 8 s50B s40B s40L (zS 2 s50B s23B s23L (zS 1 s50B s0B s0L (zE 1 2 s50B s35B s35L (zS 0 s50B s13B s13L (zS 12 s50B s6B s6L (zN)))))))))
  have tp:TP true s50R s50T s50t:=mTP2 z
  have c:=mDC2 s50B tp 22 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,256,512,2048,4096,8192,16384,32768,524288,1048576,8388608,16777216,134217728,268435456,2147483648] [1,2,4,8,1024,65536,131072,262144,2097152,4194304,33554432,67108864,536870912,1073741824] s50C1 s50K1
  have l4:=lSF2 s50d4 0 [] (dH s50P 1 1 [4]) c (LN0 true s50T 3)
  have n4:2=s50d4.length:=by decide +kernel
  have l5:=lSF2 s50d5 2 s50x4 (dH s50P 25 29 [0x903411a2babb224704751700bcbd]) c l4 n4
  have n5:14=s50d5.length:=by decide +kernel
  have l6:=lSF2 s50d6 14 s50x5 (dH s50P 207 120 [0x11220b0b004334600a2112673be21e021e0b11012043341b3b40100122131108104334100b51121bfc011230220423e0245200b62121b22b7b82200611c10609,0xe1463e0645206b200440e02b90e4211c20e14334207200c3220e26262b1b7b90e1c4090e14c53e0c64510e0440e010012160e34334101b8005110e2]) c l5 n5
  have n6:8=s50d6.length:=by decide +kernel
  have l7:=lSF2 s50d7 8 s50x6 (dH s50P 40 50 [0xa7b1b308805335b400b508b005335b600b203c705c80e15003]) c l6 n6
  exact lSr2 s50B l7

def s51T:=0x8898baba8898baba
def s51R:=[0,1,2,3,4]
def s51E:=[(0,0,1),(1,4,6),(2,0,4),(3,20,28),(4,1,17)]
theorem s51B:bOK s51T s51R s51E=true:=by decide +kernel
def s51Z:=[(15728880,4,[4,1,0],true)]
def s51C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s51t:Tb:=(s51C.map (mC true s51Z),[],[[]],[1,3,4,5,7,9,11,12,13,15,19,20,23,27,31],[0,2,6,8,10,14,16,17,18,21,22,24,25,26,28,29,30])
def s51C1:=t16 s51t.cuts
def s51K1:=t16 (s51t.kws.map mK)
def s51P:=[[0]]
def s51d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s51L:Lw true s51R s51T 6:=by
  have z:∀ s∈s51Z,SP true s51R s51T s:=zS 4 s51B s9B s9L (zN)
  have tp:TP true s51R s51T s51t:=mTP2 z
  have c:=mDC2 s51B tp 1 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,16,32,128,512,2048,4096,8192,32768,524288,1048576,8388608,134217728,2147483648] [1,4,64,256,1024,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s51C1 s51K1
  have l5:=lSF2 s51d5 0 [] (dH s51P 2 3 [235]) c (LN0 true s51T 4)
  exact lSr2 s51B l5

def rT:=0xabff11f5a8f010f0
def rR:=[0,1,2,3,4,5]
def rE:=[(0,12,13),(1,12,14),(2,0,4),(3,5,13),(4,11,27),(5,0,32)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0xcccccccccccccccc,7,[4,0,2,5,3],false),(808464432,4,[3,0,4],true),(2290649224,3,[4,2,3],false),(0xc0c0c0c0c0c0c0c,5,[4,0,5,3],false),(0xf0000000f000000,3,[0,5,1],false),(0x1100110011001100,3,[5,2,4],false),(0xff0000ffff0000ff,8,[0,5,2,1,3],false),(56294136361779,4,[2,5,3,0],false),(4026593280,4,[1,0,4],true),(0x1111000011110000,3,[5,2,3],false),(4294967295,8,[0,4,2,1,3],false),(0xffff00000000,4,[3,0,1,2],true),(0x3030303000000000,4,[3,0,4],true),(0x3300330033003300,6,[4,0,5,2],false),(0xaaaaaaaaaaaaaaaa,6,[4,2,5,1,3],false),(0x3333333300000000,6,[3,2,0,4],true),(0x9999999999999999,9,[4,0,5,2,3],false),(0xf000f000f000f00,5,[4,0,5,1],false),(0xffff00000000ffff,8,[4,0,2,1,3],false),(0xffffffff00000000,8,[3,1,2,0,4],true),(0x3333333333333333,8,[4,0,5,2,3],false),(0xaaaa5555aaaa5555,5,[0,2,5,1,3],false),(4278255360,6,[0,4,2,1],false),(0xff00ff0000ff00ff,8,[4,0,2,1,3],false),(0xf000f00000000000,4,[1,0,4],true),(0x2222222222222222,4,[4,2,5,3],false),(0xc0c00000c0c0000,3,[0,5,3],false),(0xa5a5a5a5a5a5a5a5,6,[4,0,5,1,3],false),(0xf000f0000000000,3,[1,0,4],true),(0xffff0000ffff0000,6,[0,5,2,1,3],false),(0x3300000033000000,3,[0,5,2],false),(0xff00ff00ff00ff00,8,[4,0,5,2,1],false),(855651072,4,[2,0,4],false),(0xcccc3333cccc3333,8,[1,0,2,5,3],false),(0x3300330000000000,4,[2,0,4],true),(3435921408,3,[0,2,3],false),(0xf0f00f0ff0f00f0f,6,[2,0,5,1,3],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,0),(1,4,3)]),(1,[]),(2,[]),(3,[]),(3,[(0,1,0)]),(0,[(0,1,4),(2,1,0)]),(3,[(2,1,0)]),(4,[]),(3,[(1,3,2)]),(3,[(3,3,2)]),(5,[]),(6,[(1,3,2),(0,5,4)]),(0,[(2,1,0),(1,4,3),(3,5,6)]),(7,[]),(8,[]),(9,[]),(10,[(0,0,1),(0,2,1)]),(11,[]),(12,[]),(13,[(1,1,3),(0,4,0)]),(14,[(1,1,2)]),(8,[(1,0,2)]),(15,[(0,2,3),(3,4,0)]),(10,[(0,0,1),(3,5,4),(0,3,4)]),(16,[(0,1,4),(1,5,3),(1,3,2)]),(17,[]),(13,[(3,1,3)]),(16,[(0,1,4),(1,3,2)]),(16,[(0,1,4),(3,3,2)]),(16,[(0,1,4),(3,5,4)]),(17,[(0,1,0)]),(16,[(0,1,0),(1,5,3),(1,3,2)]),(18,[(0,1,0),(1,5,2)]),(19,[(0,3,4),(1,3,4),(3,5,6)]),(20,[(0,1,0),(3,5,4),(0,6,3)]),(20,[(0,1,0),(3,5,4),(3,3,2)]),(21,[(1,1,2)]),(14,[(0,3,4)]),(19,[(0,3,4),(1,3,4),(0,2,6)]),(0,[(0,1,0),(1,4,3)]),(22,[(0,0,1)]),(23,[(0,1,0),(0,3,4)]),(19,[(0,3,4),(2,0,4),(3,6,2)]),(20,[(1,1,0),(0,3,4),(0,6,5)]),(20,[(1,1,0),(1,3,2),(0,4,5)]),(22,[(1,0,1)]),(19,[(1,3,4),(0,1,0),(0,0,5)]),(20,[(1,1,0),(3,3,2),(0,4,5)]),(0,[(2,1,0)]),(19,[(2,3,4),(1,5,1)]),(22,[(2,0,1),(1,4,3)]),(15,[(2,2,3)]),(20,[(2,1,0),(3,3,2),(1,5,6)]),(19,[(0,3,2),(2,5,4)]),(10,[(0,0,2),(2,5,1)]),(0,[(2,1,0),(1,5,3)]),(10,[(2,0,1),(2,2,1)]),(20,[(3,1,3),(2,1,0)]),(20,[(2,1,0),(0,3,0)]),(16,[(2,1,0),(1,3,2),(3,5,6)]),(10,[(2,0,1),(3,5,2)]),(19,[(2,3,4),(3,3,4)]),(22,[(2,0,1),(3,4,2)]),(19,[(2,3,4),(2,0,4),(3,6,2)]),(22,[(3,0,1)]),(23,[(3,1,0),(0,3,4)]),(24,[]),(0,[(2,4,0),(3,5,1)]),(20,[(0,3,0),(1,1,5),(0,6,4)]),(20,[(0,3,0),(1,1,5)]),(25,[]),(17,[(1,3,2)]),(19,[(0,2,4),(1,1,5),(0,6,0)]),(13,[(1,3,2)]),(13,[(3,3,2)]),(20,[(2,1,0),(3,3,2)]),(0,[(1,4,2)]),(13,[(3,1,0)]),(26,[]),(19,[(1,3,1),(0,5,0)]),(10,[(1,0,3),(0,5,4)]),(0,[(0,4,0)]),(10,[(1,0,3),(0,5,4),(0,4,1)]),(20,[(0,1,0),(3,5,4)]),(20,[(0,1,0),(1,3,2)]),(10,[(1,0,3),(0,5,1)]),(20,[(0,1,0),(3,3,2)]),(10,[(1,0,3),(2,5,1)]),(19,[(0,3,2),(1,5,1)]),(10,[(0,0,2),(1,5,3)]),(10,[(0,0,2),(0,5,1),(3,6,4)]),(19,[(0,3,2),(1,5,4)]),(10,[(0,0,2),(1,5,1)]),(6,[(3,0,4)]),(10,[(0,0,2),(1,5,1),(0,0,1)]),(6,[(0,3,4)]),(10,[(0,0,2),(3,5,1)]),(14,[]),(16,[(1,1,3),(0,1,0)]),(16,[(1,1,3),(0,5,0)]),(16,[(1,1,3),(2,5,0)]),(27,[]),(16,[(0,1,4),(1,5,3)]),(16,[(0,1,0),(1,3,2)]),(16,[(0,1,0),(3,3,2)]),(19,[(3,3,4),(3,1,0)]),(16,[(3,1,0),(1,3,2)]),(20,[(3,1,0),(1,3,2)]),(20,[(3,1,0),(3,3,2)]),(20,[(0,1,3)]),(28,[]),(10,[(0,0,2)]),(16,[(1,1,3),(0,1,4)]),(20,[(1,1,3),(0,1,4)]),(6,[(1,0,2),(0,5,4)]),(6,[(0,0,4)]),(13,[(1,1,3)]),(16,[(1,1,3),(0,5,4)]),(10,[(0,2,1)]),(19,[(0,2,4)]),(29,[]),(30,[]),(19,[(3,3,2),(1,5,4)]),(19,[(0,3,4),(3,5,0)]),(19,[(0,3,4),(0,1,0)]),(19,[(0,3,4),(3,1,0)]),(19,[(0,3,4),(2,0,4)]),(6,[(1,0,2)]),(19,[(2,0,4),(3,5,3)]),(0,[(0,1,4),(1,5,2)]),(19,[(0,3,0),(3,5,0)]),(19,[(0,3,0),(3,5,2)]),(20,[(0,1,4),(3,5,3),(1,3,2)]),(10,[(0,0,4),(3,5,4)]),(10,[(0,0,4),(0,5,1),(1,5,1)]),(31,[(0,1,0),(1,3,2)]),(10,[(0,0,4),(1,5,1),(0,0,1)]),(19,[(0,3,0),(1,5,4)]),(22,[(2,0,1)]),(19,[(3,3,4),(3,5,0)]),(31,[(3,1,0),(1,3,2)]),(19,[(0,3,0),(1,3,4)]),(31,[(2,1,0),(1,5,4)]),(1,[(0,1,0)]),(32,[]),(19,[(0,3,0),(2,3,4)]),(0,[(0,1,4)]),(13,[]),(19,[(3,3,0),(1,5,4)]),(19,[(3,3,0),(1,3,4)]),(16,[(3,1,4),(1,3,2)]),(19,[(3,3,0),(2,3,4)]),(16,[(0,1,0),(1,5,3)]),(10,[(0,0,1),(3,5,0)]),(19,[(0,3,4),(1,3,4)]),(20,[(0,1,0),(3,5,3),(1,3,2)]),(19,[(0,3,4),(3,5,2)]),(10,[(0,0,1),(3,5,4),(1,0,1)]),(0,[(0,1,0)]),(21,[]),(10,[(0,0,1),(1,0,1),(0,2,6)]),(10,[(0,0,1),(1,0,1),(3,5,6)]),(20,[(0,1,0),(3,5,3)]),(20,[(0,1,0),(0,3,4)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(31,[(3,1,0)]),(19,[(0,3,4),(1,1,4)]),(18,[(0,1,0)]),(10,[(0,0,1),(2,2,1)]),(19,[(0,3,4),(2,2,4)]),(6,[(0,0,4),(1,2,1)]),(6,[(0,0,4),(3,2,1)]),(19,[(1,3,4),(2,3,4),(0,2,5)]),(19,[(1,3,4),(2,3,4)]),(20,[(1,1,0),(0,3,4)]),(20,[(1,1,0),(0,3,5)]),(20,[(1,1,0),(0,4,5)]),(20,[(1,1,0),(1,3,2)]),(19,[(1,3,4),(0,1,0)]),(20,[(1,1,0),(3,3,2)]),(19,[(1,3,4),(3,1,0)]),(19,[(1,3,4),(0,2,5)]),(19,[(1,3,4),(3,2,5)]),(19,[(1,3,4),(0,0,5)]),(10,[(2,0,1),(1,5,3)]),(19,[(2,3,4),(1,5,1),(0,6,0)]),(19,[(2,3,4),(1,5,1),(3,6,0)]),(6,[(3,3,4)]),(15,[]),(33,[(2,1,0)]),(10,[(2,0,1),(3,5,3)]),(10,[(2,0,1)]),(19,[(2,3,4)]),(19,[(2,3,4),(3,5,0)]),(34,[]),(10,[(2,0,1),(0,2,1)]),(14,[(2,0,2)]),(19,[(0,3,4)]),(35,[]),(10,[(0,0,1)]),(20,[(2,1,0),(3,1,0),(1,3,2)]),(20,[(2,1,0),(3,5,3)]),(20,[(2,1,0),(0,3,4)]),(19,[(2,3,4),(3,1,0)]),(20,[(2,1,0),(3,1,0)]),(19,[(2,3,4),(1,1,4),(3,3,6)]),(19,[(0,2,4),(1,1,5)]),(10,[(0,2,1),(1,3,5)]),(19,[(2,3,4),(0,2,4),(1,1,6)]),(19,[(2,3,4),(0,2,4)]),(18,[(2,1,0)]),(19,[(2,3,4),(2,2,4)]),(19,[(2,3,4),(0,0,4)]),(19,[(2,3,4),(2,0,4)]),(20,[(3,1,0),(0,3,4)]),(19,[(3,3,4),(0,1,0)]),(18,[(3,1,0)]),(20,[(0,3,4),(0,1,5)]),(20,[(0,3,4),(3,1,5)]),(16,[(1,1,3),(0,5,4),(0,6,0)]),(20,[(0,3,4),(0,5,0)]),(16,[(1,1,3),(0,5,4),(2,6,0)]),(0,[(1,4,3)]),(0,[(3,4,3)]),(20,[(0,3,0),(3,5,4)]),(16,[(1,1,3),(2,4,0),(3,6,5)]),(31,[(3,3,2)]),(31,[(1,3,2)]),(20,[(0,3,0)]),(19,[(1,1,4),(3,3,5)]),(19,[(3,1,4),(1,5,3)]),(19,[(0,2,4),(1,3,5)]),(19,[(0,2,4),(2,3,5)]),(36,[]),(19,[(2,0,4),(1,5,3)]),(19,[(2,2,4),(1,5,3)]),(19,[(2,2,4),(3,5,3),(3,6,0)]),(19,[(2,2,4),(3,5,3)]),(10,[(3,0,2)]),(19,[(3,3,2)]),(19,[(0,0,4),(1,3,5)]),(19,[(0,0,4),(2,3,5)]),(19,[(2,0,4),(3,5,2)]),(19,[(0,0,4),(2,3,5),(1,6,1)]),(20,[(2,1,0)]),(20,[(0,1,0)]),(10,[(1,0,3)]),(16,[]),(0,[]),(6,[]),(20,[(3,3,2)]),(16,[(2,1,3)]),(10,[(0,0,2),(0,5,1)]),(19,[(0,3,2)]),(16,[(1,1,3)]),(16,[(0,1,4)]),(19,[(0,3,0)]),(10,[(0,0,4)]),(16,[(3,1,4)]),(19,[(3,3,0)]),(10,[(3,0,4)]),(16,[(0,1,0)]),(10,[(0,0,2),(0,0,1)]),(16,[(1,1,0)]),(20,[(1,1,0)]),(19,[(1,3,4)]),(10,[(1,0,1)]),(16,[(2,1,0)]),(16,[(3,1,0)]),(20,[(3,1,0)]),(19,[(3,3,4)]),(10,[(3,0,1)]),(10,[(0,3,4)]),(19,[(3,1,0)]),(10,[(3,3,4)]),(16,[(1,3,0)]),(16,[(3,3,0)]),(16,[(1,3,2)]),(16,[(3,3,2)]),(16,[(0,4,0)]),(19,[(0,0,4)]),(10,[(0,4,1)]),(16,[(2,4,0)]),(19,[(2,0,4)]),(10,[(2,4,1)]),(10,[(3,0,2),(3,5,1)]),(10,[(3,0,2),(0,0,1)]),(20,[(3,1,3)]),(31,[(2,1,0)]),(31,[(0,1,0)]),(31,[(1,1,0)]),(19,[(0,3,0),(2,5,4)]),(6,[(1,2,1)]),(6,[(3,2,1)]),(19,[(0,3,4),(1,5,1)]),(10,[(0,0,1),(3,5,2)]),(10,[(0,0,1),(1,0,1)]),(10,[(1,0,1),(0,2,5)]),(16,[(1,1,0),(0,4,5)]),(10,[(3,3,1)]),(16,[(3,3,4)]),(10,[(3,0,1),(3,5,2)]),(20,[(0,3,4)]),(20,[(2,3,0)]),(13,[(3,3,0)]),(10,[(1,3,1)]),(16,[(2,1,4)]),(16,[(3,3,4),(3,5,0)]),(10,[(0,2,1),(2,0,5)]),(18,[]),(16,[(1,3,0),(0,4,0)]),(16,[(1,3,0),(0,4,5)]),(10,[(2,2,1),(3,5,0)]),(19,[(2,2,4)]),(10,[(2,2,1)]),(6,[(3,2,4)]),(16,[(3,3,0),(0,4,0)]),(16,[(1,3,2),(0,4,0)]),(16,[(3,3,2),(0,4,0)]),(16,[(2,4,0),(1,5,1)]),(16,[(2,4,0),(3,5,1)]),(20,[]),(19,[]),(10,[]),(31,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[4,5,6,7,12,20,21,22,23,27,29,31,32,34,36,37,38,39,40,44,48,49,50,51,52,53,54,55,56,57,59,61,63],[0,1,2,3,8,9,10,11,13,14,15,16,17,18,19,24,25,26,28,30,33,35,41,42,43,45,46,47,58,60,62])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[1,7,3,2,10,14,15,13,4,25,0,17,97,6,18,120],[147,78,40,109,20,48,30,249,64,158,290,66,189,111,119,16],[93,138,26,51,166,73,121,49,74,289,325,110,5,45,198,227],[144,228,11,56,246,250,291,21,192,245,135,193,248,322,37,200],[81,84,86,270,257,251,77,258,271,22,115,140,265,70,107,146],[199,266,281,282,123,141,323,260,272,324,125,163,261,126,284,327],[27,50,75,108,195,267,8,128,139,274,285,376,58,105,118,273],[382,275,303,328,329,339,28,83,124,196,207,215,229,326,342,368],[374,33,384,52,233,239,256,293,314,335,347,352,379,61,79,599],[687,688,890,254,340,23,341,349,351,358,367,380,383,385,388,421],[91,466,131,542,543,920,238,240,294,304,336,343,371,373,378,381],[386,391,416,455,495,532,702,169,208,262,288,330,332,19,337,344],[348,353,354,377,393,398,403,408,413,414,418,422,423,92,104,429],[127,527,530,605,608,154,685,686,689,690,694,703,706,715,170,185],[194,203,331,333,338,345,346,356,360,363,366,369,372,35,395,415],[95,420,450,468,487,494,496,514,142,145,556,557,589,597,598,600],[601,604,607,636,691,693,700,705,718,734,767]]
def rd3:=mD WD WP 14 30 [0x9fd133f07a4b42f07fd0f1402f30b3]
def rx3:=t16 rd3
def rd4:=mD WD WP 61 120 [0x9b4d6f07a49b4f07f4d89b42f07f7849f90b42f074fd1330f075a4fd1b42f30b39f5d2f30890f30f4d8902f30fd13440f0ad0fd1355402f073fd0f14]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 398 115 [0x1c93f1cb1401f5e35701c9f5e37601f5f80f022c93f18401f2b35f454901c9370f0a2f285a40f0a2c937901f5f3b14012c93f094f24012c934f1901c93b14c0,0x60cc89c0b5be01d65701fd1363801d635fd13749b4d6cc3a4b41d635f094b40d6f075a460d6cc379b701d635f09401fd13835b149bc12f60a4bcb4125f094fd1,0x390123b14b2fd13901234b4602f07a49b4b59b4b3b412fd13a5f094fd1b5012354b42f07fac5a4fd13bb42f078b40f07f4d8b402f075f784f90b402f0754bc0f,0x3d25b14bcf3d25f0e49bcf0d12b14fd13cbc125f09401d138bef0a25a4b2f61013540fad1d18be0bbd15b14d201d137601f5e8601fd13d8f610fae1354dbbe0b,0xb5b14dbd20137d20bbd02a4d20bb23b14b2d20bb234bad2023b1460bb2f0f7b260bb2f0f4faf0125f624f5d2f305c2a40f30f4db302fb0f3057]
def rd5_1:=mD WD WP 230 13 [0xfd1b602f305a402f305c2fd13440f3d2b8f0e4d20f0223b140f02d1357d20f0c237b2d20f0c234b60f0c23f094f79d201234d20123f454601bd890cc8d20123f,0x94f24d201234012d45fd1b74fd1b8f0a235a40f0a2fd1b980f0a2fd1ba370f0ad025fd13e4fd1bb0f0a23540f0a2fd1358fd13f0f0ad027fd1bc0f0a2370f0a,0xfd1bdb3902f353fb149fd14002f353490f07f4d3a4902f073f7849f9002f0734fd1be0125f094fd1bf0123702fd14135fb14f101d835b14f100ccb302fac35f7,0x84f1502f075a4]
def rd5:=(rd5_0++rd5_1)
def rx5:=t16 rd5
def rd6_0:=mD WD WP 437 25 [0xb2fd1c001235401f1afd14235b14b201fa82354b2fd143018c801f1a2b8a401f1a2b85b14b201f1a2b854b201f0b2b834f250f3b35a4f3cf250b3612c13f1c70,0x1c135f1cb14012c93f1ca4012f5e35b060123f1cb14b260123f1c4b2f16601234f250135f634f25f4f01354f2561235a4f250135b14b2f2501354c601c935b14,0xc601c93b0012c9f5e3a4f250bb35b0baf250b3f2501b8b30f91c18fd144601235460fb2b3ba02f9235a4012f9235b14b2012f92354012fd1c135a40f91235fd1,0xc24fd1c30f9123540fd145135b140fd1c4fb212354612c13f12a4012c98beb412c15b0b412c1f1379b412c93b0012c9fd1c57d512c13f12b0b412fd1c635b0b4,0x12c1f1d7be0bb2c17be012f287be012c93b0ddbe012760bb2f285b0ba602c93b0ddba60276012f5f7c3601c13b14dd60127b26012c934ddb26012b0f7a60123a,0x4fd146b7601f26c176012fb37]
def rd6_1:=mD WD WP 440 11 [0x6f022c135a40f022f2b80f022c135f18490f022c93a40f0c2f2b35b090f0c2c93b0012f2b35f184012f2b35f0e40bb2f2b35a4ba0b5012f2b35b14b2012f2b35,0x4012fd1c735a4fd1c80128012f2bb83b0c5012f2b7012f28f135b0012c9f133b09012c93f184901c135f4549012c93f0e40f0a2c135a490bb2f28790bb2c93b0,0x9ba0b39012f5f79c301c13b14012c135f0949012c93b14f24012c13549b2012c9349012fb43a49f7a0127901f26c179012fb37012f28f1d5b0fd1c9012370f0d,0x12f2870f0d12c93b0f030b502c9cc7dd02b3f1901c135b14f19012c93a401f5f35b14c301c937dd0123fd1ca4ddfd1cb01234f06012c93a4f15b701fd1ccb301,0x2fd1cd35b0012f36f0f7012f36f1d760123f64b14b260123f644b26012f37349012f373b149b2012f3734c00f29135b14c06123c2b0c0b26123c24c0602cc3a4,0xc0601bd3b14]
def rd6_2:=mD WD WP 462 39 [0x9c002cc3a49c001bd3b14c001235f094c0f24012354c00cc35b14be0fb5125a4fd1470bb8cfbeb7cff100135b1401f23d68fd1ce0135a4bcb401d65b14be012d,0x65a4d501d635b1401d635f12b0012f7b3f12a4012fd13635b0f4601d635b14dfb7b41d635c2b09b41bdd63a49b41d635b149b412f7b3a4b40d6cc35b0601bdd6,0x3b0601d635b1401d635c2b0012fd1cf35a4901bdd63b0901d635b149012f7b3a4b601d635b140d6cc35a4f04bcb4015b14f04d50137f04dfb5f04b401d45a401,0x2fd13837f0460135b14f04b6b59bcb41bd2a49bcb4125b149b2bcb41254bc012f605a4beb40125b14b2beb401254d50123f12b14b2d50123f124b2dfd501234b,0xe012fb65a4b2bed501254fd1d01235a4fd1d10b7d5012d4760123f12b14b260123f124b4012f135b14b2b4012f1354b4f151235b14b401235fd1374f46df0123,0xb14fd1d2b4012354f46b2df012349dfb4123b14]
def rd6_3:=mD WD WP 443 19 [0x9b2dfb41234b2df6089df0123b149b2df01234df012d45a46012f603b0b4602cc7fb701235b14f931235c2a4b412d48fb7b41235b149b6b4123b09b2b6b41234,0x9012f603a49b402cc7b401235f094f24b4012354b4f02235f0e4b412f1389f931235a49b412d479b412f383b09f941279b412f1d79c7b4123b149b2c7b412349,0xb412f603a49b42cc7b41235f094fd148b4123a4f9401235b14b2f94012354fd14901235b14b4012f1d7b2fd149012354b2b4012f1db00fb81235b14b20fb8123,0x54b4f3e1235b14b2b4f3e12354fd14a01235b14b2fd14a012354b402f075a4bc0fd1d328fb912380fbab7fd1d40b5bc0f3d27fd14bbc0235b14f20bc012f47a4,0x2cc37f20bc0f08127fd1d501235b00f0812d47f480f08123b00f08123f00b140f082cc3a40f08fba128f20bc6012b09f20bcb3f9501235b14bc01235f094f24,0xbc012354f95f02235a4]
def rd6_4:=mD WD WP 454 1 [0xbcf02235f0e49bcf3d25a49bc12d489bc12f383b09bcf0d12b09c7bc123b149bc2cc3a49f20bc127bcf951235b14bc1235f0940fd14c1235b14fd14d0b5bc0f0,0xd127f1ebc0135a401f2cd18901bdd13b0901d135b149b2b661234601f7c23a49602cc7601235f094f2460123549bebb25a49be12b876f0a235761f7c237962cc,0x861235f09401f43d135b14f03b2612354f96012d15a4b2f96601254f6101235a4b2f6501d1354f6101d135a4f6101860fad12354db01d135b14be0bb2d15a4be,0x1d135b14be012fbb5a4be012d1b8b0d2012d13b0601f2d8601d13c2b146012f5e3a4d212d135b060bbd135b1460bb2fbb5a4ba60bdd13b0ba60d135b14601d1,0x3f00b0612d8d13a4602d1cc7b2601bdd134c3601d13b14c5b7601f26d13a46012fd13d701f2dd135b001d135c2b14f3fb2db01354dbf610135a4f3fdb0fae135,4]
def rd6_5:=mD WD WP 454 126 [0xf9760bb25a4be0fd14e18dbbe0bb8dbbe0135b14dbd20123a4db6013c2b14db60bb35b0badb608db60fad1354c5db6013b14bed21235a4be60bb25b14b2be60b,0xb254be612d83a4be602cc7f20be6012b0fd1d660123b0be0f39b3be6012f4eb0b2be6012b84f97be0bb25a4be012fbc3b0fbdbe0bb25b0bebb25c2b0faf01235,0x7be012d47be01f5c27be0bb25b14b2be0bb254debe0125b14deb2be01254be12d835a4be02cc8f20be0127be012b8ceb0b2be012b854be012f145a4f0160123b,0x14b2f01601234b660bbd02a4b660bb23b14b2b660bb234bab66023b14bad20235a4d201bd23b0c8d2018d201235b14b2d2012354d2012b83a4601f2d35b14f66,0x6018d260123b0b2d2601234d20bb23a4bad20b3d201d0b3ded2018d20123b14b2d20123460bbd02c2a460bb23c2b14b260bb23c2460bb2f0fa4ba6023c2b14]
def rd6_6:=mD WD WP 453 10 [0x601f2d3b146012f0f8b26012f0f34bad26235a4b2d2612354d2bb235a4bad2b5d21235b14b2d2123540fd1d71235a4f9801235b14b2f980123546012d45b14f4,0x860123b0b2fd1d8012354b26012d4b0b26012f3834f48b26012b06012d4b8a4c56012d4b0fd1d9012d45b0fafb76012f67d4b0fd14f601276012d45f624fd150,0x6012d454fd15160123a4fd152b76012fd153760bb2fd1545b060bbd025f684f6960bbd025460bbd025b14b260bbd02546bb2d83a4602f358ba62d8357ba62d83,0xb0baf9902357ba0f39b3ba60f3923b0bab60235b14b2f9a012354f9a60123b14b2f9a6012346012f1d3b14b26012f1d34b26f3e1235460f0d123b14b260f0d12,0x34612d83cea4b2612d8354c5612d83a4602cc3ceb0b2602cc354c5602cc3a4f1e60127f03612d876012d83f21462d8cc3a4f4062d88612d83f214f2e612d834f,901311964068]
def rd6_7:=mD WD WP 425 118 [0x612d83b14b2612d834f03602cc3a4f036b3602cc3f214f2e602cc34602cc3b14b2602cc34602f073a4fbe601234f9901235b14b2f990123540f391235b14b20f,0x39123540f3912b83a460f39123b14b260f3912340f9b1235b14601f508601f26860f9b123b0601f267b260f9b1234fd1db01235a40fbfb5fb9012b83b0fb9b50,0xfbfb760fbf12790bb2f0fb0901f2d3b14012fb035a4012d4f0f7f5d12d45c2b0012fb0d45b0012d45c2f6240bb2f0f5b14b20bb2f0f5402f305c2a40f3d235f1,0x84f9c0b5f790f0223540f3d235f0e4f9c0b50f02235f4540f022b83f0e4d20f0223a49b60f0223b1490f3d2b8a460f02235b140f02235f094f240f022354b26b,0x7d20f0c23a49b60f0c23b149b2b60f0c2340f0c235f094f240f0c2354b26b7d2012f513a4f7901f2c35401f2c35f454d201f2c23a4012fd15535b0]
def rd6_8:=mD WD WP 463 20 [0x12d4f135a4d20123f1849f79b6012340f0a235f184902cc37d20123f0e49b60123f4540f0a235f0e4601bd237902cc7901bd3f45401235f09790123fd1dcb0b,0x601235f094f24b60123549d20123b149b2d2012349f010123b149b2f01012349b60bbd02a49b60bb23b149b2b60bb2349bab6023b149b60123f0949f24b60123,0x4bab6d2235a4b2b6d2123549f0112b8a4b6f0a2357b61235f0949fd1561235a49f3112b83b09012f6779012d4b8b0012fd155d45b09f5d1289fd157b59012f67,0xd4b09012d45f6240f0a2fd1dd35a40f0a235fd13e4fd13f0f0a23540f0ad025a40f0a235b14b20f0a2354902f353a40bb235f094f240bb2354ba60235b14ba02,0x35f094f24ba023549f9d123a49f52123b149b2f52123490f0d123b149b20f0d1234f0301f7c23a49012d83f2149f0302cc3a4902cc3f2149f2e02cc34902cc3b,0x149b202cc34902f073a4]
def rd6_9:=mD WD WP 403 21 [0x9fbe01234fd1de01235f094012b83b0c50128012fd13a357fd13c0128c560123b14901f267b601f9e357f9fb6018f0101f9e8f010fd1df235a4f010fc0123b0f,0x9ff010135b14fd1e001235a4f01012d47f0102cc37b2f01012b854fd15801235b14b6012d47fd1e1012d45a4b6012d45f624b60bbd025f684f69b60bbd0254b6,0xbbd025b14b2b60bbd0254f03bab6235a4f03b2b612354f1eb60123a4fd1e201235b14b601f508b601f268fd1e301235a4b20fc112354c50fc1123a4f06f3112,0x35b0fd1e40b5fd15901235b14b2fd159012354f06012d45a4f15b7f04f5d018fd1e501280fd1e6b5fd1e70b5f1101f678fd1e80128012fd1e937fd1ea0128fd1,0x5ab7c50fc2123b0fd15ab70fd1eb1235b00bb2fd15b702f35fd14138fd1ec02f3580f3535ceb002f3535fb14fd14002f35354f1e0bb35a4fd15c0bb280fd1ed2,0x38f1eba0b3f9d01235b14]
def rd6_10:=mD WD WP 272 61 [0xb2f9d0123540fc31235b14b20fc3123540f0d1fd15d35b14fd15e0128b2fd15e012354b20f0d12b8b001d835cef214012c9d83b0f1e01d835a4f1012b301d835,0xceb14f1512d835a4f3ff0302cc3b00cc35cef214f1e0cc35a4f1002b50cc35ceb1402f07fac35a4fd13b02f0780f07f4d802f0735f784f9002f07354c502f075,0xa40cc3f148f1502cc38f40f1e08f1e0135f214f1ef2e01354f1001bd35b14f1e018b2f1e01354fd1ee012b83a40fbab5c8f190135b140fc4235fd15f4fd1600f,0xc42354fd16101235a4fd161b5fd1ef0b70fd1f0b50fd1623f147fd1f10138]
def rd6:=(((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 437 13 [0xb401d3235b14b2b401d32354601d3235b14b2601d32354fd1f201235a401f1a2fd142801fa827fd14301b3c801f1ab301f1a235b14b201f1a235401f1a2b85a4,0xf8401237de01f0bb301f0b235b14b201f0b235401f0b2b83a4c501f0b27fa001235b14fa0b2012354fa0012b83a401d32fa135b001fd1f32701d32b83ceb001d,0x32f6a35b901fd1f427c801d32b83b001d32b835b14b201d32b8354f8301235a4f151d3b301fd1f5b3012f3780f3b235f1cb0f160f3b235b00f3b235f634f4f0f,0x3b2354c60f3bc135a4f3c0235f1cb0f3cf160235b0f3cf4f02354f3cc60c135a40f29128fd1f60b5fd1f7b7f5bb40127b6f5b01237c5f5b012b0f0301237f960,0x127f160123801235f1cf634f4f01235f1c4012c135f1ca4bc012860123b0f1001235b00bb235f1cb0ba0b501235f1cb14b201235f1c4012b83f1ca4f1901235b,0xf1601235f634]
def rd7_1:=mD WD WP 404 92 [0xf16f4f012354f1701235a4fd1f8b7f16012c18bcf160127f1660123b99f16b5f160bb235b0baf160b3f1601235b14b2f16012354f16012b83a4c5f160127c601,0xc135f634f4fc601c1354f2501235a4c6612c18c601c135b14b2c601c1354c6012c935a4c6012c93b9ddc60127f25c60135b0f25b5c60bbc1b3bac60b3c601c1b,0x88f25127c601d6b3c601d18c6601235b14b2c66012354fd1f901235a4c601f518012f928bab6c6028b6c601235b14b2b6c60123540f91235a4fd1fa01b50fd14,0x5b5c8c60135b14fd1440123540fb2b50123fd1fb5a4fd1fc01237d5012c18012c135f12b9df012c135b9b46b59b4b5b4012c97b4012c93b9ddb40127b41f232c,0x135b0d5b41b3b412c135f12b9f46b412c135b9dfb7b412c135f00b9c7b412c135b9ddb4127ddb4123b0ddbc12357]
def rd7_2:=mD WD WP 423 75 [0xddbc123a49612c1357fd16360127fd163b5be012c1860bbb3ba60b3601bd2c13b9c360186012c135b14b26012c13546012f2835a46012c93b9dd601276012c1b,0x87c56012c1b090f022c135b990f0cb39012f2b7b7012c1f1389012c135f1849012c135f0e490bb2c135a49ba0b3901bd2c13b99c30189012c135b149b2012c13,0x549012f2835a49012c979012c93b99012c1b879c5012c1b00bb2f285b90bb2c9380bb2c93b0dd0bb2357dd0bb23b0ba012c9357ba012c93b9ddba0127ba02c93,0x5b0ba02c93b0ddba02357ddba023b0012f2835f007012c93b0012fd1fd35b0012c1f1d80fd1fe1270f0d12c18c7012f287c7012c93b9ddc70127f03012c135b0,0x2c1cc7fd1ff012801bd2c93b0dd01bd27f19012c135b0012f5f7c301c135b14c3012c935a4]
def rd7_3:=mD WD WP 399 67 [0xc3012c93a4012c935b14012c93b0dd012357dd0123b0b2012c9354b2012c934ddb2012354ddb201234012fb435a4012fbc8012fbc3b0dd012c9357dd012c93b9,0xdd0127f7a012c9357f7a0127012c9b83b0c5012c935b0c5012c93b9012c9fd2007fd201012c97012fb48f7a0128012c935b0012c93b0dd012b88dd01fd20227d,0xd012fd2037dd0123fd2044dd0123fd2054f06012c135a4fd1460127f15012c1801f268012fb38012fd2068b4012f367012f3635c2b0b6012f3635b90bb2f36b0,0x12f3635f007c7012f3635b9012fd2077012f36b87b41235f64b0bc0b7bcb56012370bb2357ba0b501235f64b14b201235f644cf012f3735a4bcb76012f373b9,0x9b70bb2f3735b0ba01b5ba0b3012f3735b14b2012f37354fd20801235a4c00f29b5]
def rd7_4:=mD WD WP 449 6 [0xc0cf61235a4c0cf0135b14c0b2cf01354c0cf0bb35a4c0bacf08c0cf01b88c0f04017c0bcb4127c0f04b4137c0bc1235f00b0c0c7bc1235b9c0db017c06123c2,0xb0c0601bd23b0c0601235b14c0b26012354c0ba0235c2a4c001235c2b14c0b201235c24c0012f0f35a4c001f2c79c001bd23b09c001235b149c0b2012354c0ba,0xb60235a4c0b601235b14c0b2b6012354012fd20935a4c0012f1d8fd20a0127c002cc8c001bd35b140123fd20b5a4fd20c012370fd20db560fb5b50fd20eb3012,0x35f53fc540fc61235f5340bb235f53a4ba0b501235f53b14b201235f534012b83f53a40f291235fc540f29fc612354b40f291235a4fd1470b30f29bbb3ba0f29,0xb30f291235b14b20f29123540f2912b83a4c50f29127cfd501235b0cfdfb56012f2b7cfbe0127cf60bb8bacf608cf601235b14b2cf6012354cf6012b83a4c5cf,6296240]
def rd7_5:=mD WD WP 434 117 [0xcff1001235a4cf0135ceb140123fd20f5a4fd21001237cff15b7cf01f50701f232d68b401f23235b14b2b401f232354fc701d635a4bcb4012d67d5012d63b001,0x2d635f12b9f46012d635b9dfb7b412d635c2b99b412d635b9dab4018b401bd8b401d635b14b4012f7b35a46012d67012d635c2b99012d635b9b6b701bd801d63,0x5b14012f7b35a4fc8f04018b40fc0128f04bcb4012b0f04d50123b0f04dfb5f04b401dc7c8f04b4017f04b40135b140fc01235a4f0460b5f04b6b5c8f04017f0,0x40135b149bcb4125a4bcb401bd8c8bcb4017bcb40125b14b2bcb401254beb40125a4d50123f12b0dfd50123b0d5b401235b14b2d5b4012354f06d51235a4d501,0x2fb68fd164d50127bed5012b0d51235c2b09d51235b0d5012dc8dad50127d501235b14b2d50123549b4123f12a4b401235f12b14b2b401235f124]
def rd7_6:=mD WD WP 460 127 [0x60123f12a401235f12b14b201235f124b401fd21135a4b401fd2128b4012f137f46b401235b14f46b2b40123549dfb4123a4dfb401235b14b2dfb4012354df12,0x35c2a4df60123b09dfb59df1235b0df012dc8dadf0127df01235b14b2df012354b4601bd23a4b4601235b14b2b460123549b4123c2a4b401235c2b14b2b40123,0x5c24fb71235c2a4b412dcb3b41235c2b14b2b41235c249b6b4123a49b401bd89b401235b149b2b40123549b4f02235a49b4f0cb39b412f1379b41235f1849b41,0x235f0e49b412dc35a49b4123f00b99c7b4123b09b41bd89c3b4189b41235b149b2b412354b6b401235b14b2b6b4012354f93b401235a4f93b5b4012d47b4012f,0x3837b40fd213127b4f77b3b401f7db3f94018b401235f00b14b2b401235f004b4012f1d5a40fb81237b4f3eb5c7b401235b14b2c7b4012354b4012f6035a4b7]
def rd7_7:=mD WD WP 412 5 [0xfd21401235a4b412d88f03b4128b402cc8fd2150128fd216b7fd217b7fd218b7b4f3ab5b4f19b5b40fd165b5b7fd2190b5b4f54b5f17b4b5bc01f87235b14bc0,0x12fd16635a4fd21abc0127012fd1667bc0fd21b28bc01235fd21cb0bcfd16701235b9b79f1fb5f1f01235ceb0c3f1f01235b9f1f01235b14b2f1f012354fd14b,0xbc0235a4bc01bd23f47b0c3bc018bc01235f47b14b2bc01235f474c70123f47a401bdb301235f47b14b201235f474bc0f081bd23a4c3bc0f0817bc0f081235b1,0x4b2bc0f08123549f081235a4f081235c2b00f0812fd21d35b0fd21e0f081270f0812dc7da0f081270f08123f00b9c70f08123b00f081bd80f081235ceb0c30f0,0x81235b9c30f08123b90f081235b14b20f0812354bc601bd23a4c3bc6017bc601235b14b2bc6012354bc1235c2b14b2bc1235c249bc01bd23a49c3bc0179bc012,219924]
def rd7_8:=mD WD WP 425 81 [0x9b2bc0123549f951235a49bcf02b39bcf0cb39bc1235f1849bc1235f0e49bc12dc35a49bc123f00b99c7bc123b09bc1bd89c3bc189bc1235b149b2bc12354fd2,0x1f01235a4bc012d47bc012f3837f48bc0127bc01235fc9b9bc01f7d235b90fd14c18bc01235f00b14fd14d01235a4bc0f0d127c7bc01235b14012fd22035a4f0,0x3bc128bc02cc8f20bc0127bc01bd35ceb00fd2211235b9bc012f6a7fd22201237bcf19b5c3c8bc018fd2230127bcf17b56012f518601f2c279012d179b66123b,0x99601bd89601235b149b260123549612d135a49be12796bbb39ba6b39c76123b0961bd8961235b149b26123549612b83a4901bd2701f432d135b0601f43235b1,0x4b2601f432354f0361235a4db60b5f966012b0f65012d137f65018b2f656012354db012d135a4d5b7]
def rd7_9:=mD WD WP 456 105 [0xbe012d135a4b66012d13b9b6012d135b96012d13c2b9612d135b060bb2d135b9ba60b36012d13f00b9c76012d13b9601bd8601bd7c3601286012d135b146018b,0x26012d13546012fbb35a4fbd601276012c9d13b9c36012b06012d1b87c56012d1b06012d135b9012d135c2b901bdd135b901d135b14f1761235a4f3fdb0b5f3f,0xdb017f3fb26012354f97601235a460fd14eb3db601235fd2244db60fae12354dbd501235a4dbbeb5dbb660123b9dbb601235b9db60123c2b9db60bb235b9badb,0x608db601bd3b9db601235b14db6017b2db6012354db6012b83a4c5db6012b0c8db0135b9db0135b14f0661235a46012fb68fd16460127b2d56012354beb60123,0x5a4be61235c2b9be60bb25b9debe6018be601bd23b9c3be6017be601235b14b2be6012354be6012b8a4f97be01235b0fbdb7f1fb7]
def rd7_10:=mD WD WP 427 56 [0xbe01235c2a4beb5be012dc35b0dabe0127be0bb2b0be01235f007c7be01235b9debe012b0be01bd237be01235ceb9c3be01235b9c8b7be01235b14b2be012354,0xbe012b85a4bab660237b2b66012354f5560123a4f01b7b660bb8bab6608b6601d08deb66017b660123b14b2b6601234d201235a4ba60235c2b0601bd23b0c860,0x18601f2d235b9f666018601235c2b14b2601235c246012b83c2a46012f0f35b9d260123b9d2b560bb23c27ba60b3601d0b3de6018601f2d23b960123c2b14b26,0x123c246012f0f3a4d261235b0d2b56bb235c27ba6b5c86123761235c2b14b261235c24f98601235a4f98b56012dc35b14b26012dc3546012d435a46012d4b06,0x12f383b0f48601276012dcb87c56012dcb060fd2251235b9601f5c8]
def rd7_11:=mD WD WP 474 123 [0xda601235b14b2da6012354da6012b83a4c5da6012b060bbd025b960bbbd23b0c360bb860bb235b14b260bb2354ba601235b14b2ba6012354ba60bd235a4ba60b,0xd23b9ba60235ceb0c3ba60235b9c3ba6023b9c8ba60235b0ba60235b14b2ba602354601235f00b14b2601235f004f9a60123a4de60123f00b0601fca23b96012,0x3f00b14b260123f0046012f1d3a46f3e1235b0b2c7601235460fa2123a460f0db3dec760b3c760123b14b2c76012346012fd15435a4de601d02b0601f7e23b96,0x1d0235f684f69601d02354601d0235b14b2601d0235460fd2261235a460123fd168b96012fa13b0de601235b14deb26012354612d835a4602cc8f2060128601,0xbd23ceb9c3601bd3b9b2601bd2354c5601bd23a4601bd2d8b06b561b3f03601bd28f036b360bd2cc760b3f4060bd28f206018601bd23f214f2e601bd234]
def rd7_12:=mD WD WP 460 109 [0x601bd23b14b2601bd234f9901235a4601235ceb14b2601235ce46012b83cea46012f6a35b90f391276012f4e8c3c860123b9c3601235b14c3b26012354c36012,0xb83a4c30f3912b06b7601bd86012f4e7c360123fa34c360123fa44c360123b14c3b26012346f541235a4601f7fb3c8b26012354c5c860123a46012b83b14c560,0x1235b0c560123b9b26012b8354b26012b834c5b26012354c5b26012346123f2f5a460123f147f1160123b06012b83f2fb96b5f06612b83b06012b83f14b0f116,0x12b83b9f116012b06012f5035b0601f262760f9b123b9601f26890bb23c2b09ba0b3901f2d23b090123c2b149b20123c249012f0f3a4f011235c2b0b6bbb5ba,0xb6b5b61235c2b14b2b61235c24012d435c2a4012d47012fd22735b0012dcf0f80bbd025c2b90bb235c2b14b20bb235c240bb2f0f5c2a4]
def rd7_13:=mD WD WP 448 12 [0xbb2f0f5a4ba0235c2b14b2ba0235c2402cc35c2a4fd22801235b001f7cb302fd22935c2b001f2d35c2b1401f2d35b0f660135c27f660135b0012f0fb3b2012f,0xf35401f02235f18401f02235f0e40f022f5135a40f022f1380f02235f1840f02235f0e49b60f0223a490f3d235b09f9c0b390f02bd23b090f02235b149b20f0,0x2235490f022b83a40f0cf2c235b00f0c2f1380f0c235f0e49b60f0c23a49fd22a0235b090f0cbd23b090f0c235b149b20f0c235490f0c2b83a49b6012f517b60,0x12f5135b901f2c235f18401f2c235f0e49b601f2c23a4b601f2c235b9012f1335f184012f1335f0e4b6012f1335a4012dc80fd22b28f9c0b501d02f137012f13,0x35b14b2012f133549b60123f18490bb235b09ba0b39c70123b0901bd89f790123549012b83f1849b60123f0e490bb235b09ba0b39c70123b0901bd8901235f45,80269373862116]
def rd7_14:=mD WD WP 412 55 [0x9bab60235a49b601bd23b99c8b60179b601235b149b2b60123549b6012b83a49d2012b09f55b59f01b59b60bb89bab6089b601d089deb60179b60123b149b2b6,0x1234b6d21235a49f01b59b6bbb39bab6b39b61235b149b2b6123549b612b83a4012fd22c35b09f311289012d489012d4b09012f383b09012dcb8790f0a235b9,0xb790bbd02890bbbd23b09c30bb890bb235b149b20bb23549fd22d0235a49ba0bd23b09c3ba089ba0235b149b2ba023549f52123a4901fcab390123f00b149b20,0x123f0049012f1d3a49fd22e012790fa2b390f0db39dec70b39c70123b149b2c701234901f7e23a49012fa17902cc35b0901f7c23b001bdb3901bd2d879f0301b,0xd2b090bd2ccb090b39f400bd289f20018901bd23f2149f2e01bd234]
def rd7_15:=mD WD WP 464 18 [0x901bd23b149b201bd2349012f4e3a49c30123b149c3b201234901235f094b79012b83b149c501279f24012354b79b2012b8349c5b2012b09012fd22f3a49d512,0xb879f1f0b59f1fb39f110127901f268b601f8a235b14bab602f8035a4b6012f8035b14b2b6012f80354b6012fd23035a401bdf807b6fd2310128bab6f5508b6f,0x5501235b14b2b6f55012354c8f550135a4b6012f9e8f9fb60127b6f0101235b14b2b6f01012354f01012f9e35a4f9ff010127f01012dc7daf010127f0101bd8c,0x8f01018f0101235b14b2f01012354f01012b85a4fd15801237b6012dc35b14b6012d435a4b6012d4b0b601f5c237dab601235b14b60bbd025a4b60bb235b14b2,0xb60bb2354bab601235b14bab60bd235a4bab60235ceb9c3bab60235b9c8b7bab60235b14b2bab602354b601235f00b14deb601d025a4b601d0235f684f69b601,0xd02354b601d0235b14]
def rd7_16:=mD WD WP 432 125 [0xb2b601d02354deb601235b14deb2b6012354f03b61235a4b602cc8f20b60128b601bd23ceb9b2b601bd2354b601235ceb14b2b601235ce4b6012b83cea4b6012,0xf6a35b9b6012f4e7c3c8b60123b9c3b601235b14c3b2b6012354b6f171235a4b601f7fb3c8b2b6012354c5c8b60123a4c5b601235b14b2b6012b8354c5b2b601,0x2b0f06b61235a4b60123f147f11b60123b0b6012f507b601f26270fd156180fc1b5f3101235b14b2f31012354f31012b835a4c5f310127012d45b14012f3838f,0x480128b2012d454b2012f3837f48b20127012f6735a4012d4b87c5012d47f5db7fd157b7012f678fd14f0128012d45f624fd150012d454fd15101235a4f06012,0xdc8fd1520127f15012dc8012fd15370fd2321280fc2b50fc2123b0fd1480b50f7712b8357c50f77127012b83fc9b9fd23301235b001f7d2b83b0c501f7d27]
def rd7_17:=mD WD WP 357 64 [0xdaf1501235a40bbd025f684f690bbd02540bbd025b14b20bbd02540bb2d835a4f030bb2802f3580bbbd35ce7f100bb235b0f49b70bb2f6a70f3abb238f190b5c,0x3c80bb80f54bb28f170b50bbf7f27ba02d838f03ba028ba0bd35ceb0baf100235b0baf49b5ba0f3ab3baf190b3c3c8ba08ba0f5428baf170b3f9d01b3def52b7,0xf5201235b14b2f52012354012f1d35b14b2012f1d3540fc31235a4de0f3eb5c8b70f3e1235b14b20f3e12354c80fa2135a40f0d12fd15d8c80f0d1270f0d1235,0xb14b20f0d123540f0d12b85a4b2c7012b8354012fd16935a4012fd1693b0fd2340128012fd235357fd16a0128fd236b7fd237b70fd238b5fd2390b5fd23ab7fd,0x23bb7fd23cb7f03012d8802d8cc7f4002d88c801b5012d835f214f2e012d8354]
def rd7_18:=mD WD WP 442 7 [0x1bdd835cea401bd2c9d83b9012d835ceb9012d835b14b2012d8354012fd15b35a4012d8b88c5012d87f3ff0301bd23b9f0302cc35b9f03f40028f03c801b3f0,0x301235f214f03f2e012354012fd23d35a4f0301235b14f03b2012354f03012b835a4c802cc702cc35f214f2e02cc3540bdcc35cea402b502cc35b14b202cc354,0x2f0735a402ccb8b3c502cc8f40f2e02354f400bd35cea4f20012b85b0f1701bd23b001bd35cef214f2e01bd35ce4f1001bd235a4f49b7f1e01801bd35ceb14b,0x201bd35ce4f1001bd23a4f1e018f1e01bd357f1e018fbe01235401bd3f145a40f811bd237f150b5c3f100123b9fd23e01235b0f1001235b14b2f10012354f100,0x12b835a4f10012b83b9c5f100127fd23f01235b0f4901235b14b2f49012354f49012b835a4d5012b83ceb9f1fb70f3a1235fa340f3a1235fa44fd24001235a4c,135215797]
def rd7_19:=mD WD WP 396 7 [0xf3a1235b14b20f3a123540f3a12b835a4f1901235fa34f1901235fa44fd15c01235a4c8f19b7f1901235b14b2f19012354f19012b835a4c3c80135b14c3c8b2,0x1354c3f170123a40fd2411235b00f541235b14b20f5412354f170fc4235a4fd242f170b3fd24301b3f1701235fd15f4fd160f17012354f1701235b14b2f1701,0x2354f17012b83a4c5f17012701f7f2b85b0f11c80137f11c801b83b0c80f811235b0c8f150b30123f2f5b14f06012370f81b5f150b501f50801f26b3b2d5012b,0x8354b20123f2fb9f06b20123b0b2f1f012b87b2f57b5b20f8112b0b2f150b3d50123f2f5a4d5b5d50123f147f11d50123b0f06f1fb5f06f1fb3f060fd131b3f0,0x60fd132b3f1f0123f147f11f1f0123b0012fd244b87fd16a012802fd162801f7e3f147fd16b012b837fd245b7fd16b01270fd24612b88fd16c0b5f11fcb017fd,23855400]
def rd7_20:=mD WD WP 19 41 [0xf15012fd24735a4fd248f150127fd249b5fd24ab7]
def rd7:=((((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))++((rd7_5++rd7_6)++(rd7_7++(rd7_8++rd7_9))))++(((rd7_10++rd7_11)++(rd7_12++(rd7_13++rd7_14)))++((rd7_15++(rd7_16++rd7_17))++(rd7_18++(rd7_19++rd7_20)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 316 88 [0xc001d3235a4b4b76b79b701f6d8fd24b01b301f1ab301f0bb3fa001b3de01d3b301d3235ceb9c801d3235b901d3235b14b201d3235401d32b835a4c501d327c0,0xc6018c0c6b3c00b5c60f3bb3f3cc60b3cfc6018cf0128fc7b7f5bb7f65b7c601235f1cb0b7fd24c01235b0f16c6b7f16b5c601235f634f4fc6012354c6012c13,0x5a4c6018c612b3c6b40128bcc6b5c66b5c601235c2b99c601235b9b6b7c60bb8bac60b3c601235ceb0c8c601235b9c601235b14b2c6012354c6012b835a4c5c6,0x127c001c17cf12b3b40b7b4b5bcb760b79b70bbb3ba01b5ba0b3012c135f00b0c7012c135b901bdb3c301b3]
def rd8_1:=mD WD WP 356 9 [0x12c135b14b2012c1354012f2835a4fd24d0128012c9c18012c9c13b9012c935b0012c93b001235fd24e7dd012c135b0dd012c13b9dd01235b0dd0123b0fd24f,0x12357012c1b88c5012c17c60127012c18fc80128012f368f3f0128c001235f64b0b7fd25001235b0c0012f378b7c0cf0128c0cf017c0cf128c0b40b5c0b4b3c,0xbc0b5c0bcb3c060b5c001235c2b99c001235b9c0b6b5c00bb8c0ba01b3c0ba08c001235f00b0c0c701235b9c001bd8c3c0018c001235b14c0b2012354c0012b,0x835a4c5c00127fd251b50fb5b5fd2520b5cf01235f53b0b7fd25301235b0cf0f29b5b7cf01235fc54cf0fc612354cfb401235a4cf6b59cfb5cf0bb8bacf0b3cf,305516208]
def rd8_2:=mD WD WP 350 119 [0xc8cf01235a4cf01235b14b2cf012354cf012b835a4c5cf0127b401f238fc7b4018b4012d67b7fc8b40128f04b7f04b5bcb40127d5b401237d5b5b401235f12b0,0xb7f46b401235b0dfb7dfb5b46b7b401235c2b9b4b59b401235b09b4b3b6b40b5b4012dc7dab40127b401235f00b9c7b401235b9b401bd8b401235ceb9c3b4012,0x35b9c8b7b401235b14b2b4012354bc01f87235a4bc012fd16d7b7bcfd16e0128b7f1fb7bc01235f47b0b7bc0f081235b0b7bc60b5bc1235c2b99bc01235b09bc,0xb3bc012dc8dabc0127bc01235f00b9c7bc01235b9bc01bd8bc01235ceb9c3bc01235b9c8b7bc01235b14b2bc0123549601235a496b390b5601f43b3]
def rd8_3:=mD WD WP 364 101 [0xf65601235a46012d17b7f3f60128dbb7dbb5d56b7beb7beb5b66b7b660123b9b601235b0601235c2b060123b06123576012dc35b0da6012760bb8ba601b3ba60,0x8601235f00b060123b0c7601235b0c760123b9601d0235b0de6018601bd8601bd23b9601235ceb0c3601235b9c360123b9c8601235b0601235b14b2601235460,0x12b835a46012b83b9c5601235b0c560123b990123c2b0b612357012dcb3da01280bbb3ba01b5ba0b3c701b5fd254b701d0b3de01b301bdb3c801b301f2db301f,0x2d235b9f6601235c2b0f6601235b901235c2b14b201235c24012b835c2a4012f0f8012f0f35b960128901f02b390b390f0cb3]
def rd8_4:=mD WD WP 378 116 [0x9012f5135a4b7901f2c28b79012f138b701235c2b0901235f184901235f0e49b601235a49b60123b99b61235b09012dc89da012790bb89ba01b39ba0890123f0,0xb09c701235b09c70123b9901d0235b09de018901bd8901bd23b99c30189c801235b0901235b149b20123549012b835a49012b83b99c50127b601f8a235b0b60,0x12f807b7b6f550128b7b6f01b7b7b6012dc8dab60127b60bb8bab601b3bab608b601235f00b0c7b601235b9b601d08deb6018b601bd8b601235ceb9c3b601235,0xb9c8b7b601235b14b2b6012354b6012b835a4c5b60127f31b5012dc35b14b2012dc354012d435a4012d47012f3838f480128012dcb88c5012dc7]
def rd8_5:=mD WD WP 422 84 [0xf771235a401f5cb301235fc9b001f7d235b0da01235b14b2da012354da012b835a4c5da01270bbd02b00bbbd2380bb235ceb0c30bb235b0c8b70bb235b14b20,0xbb2354ba01235cea4c8ba01235b9ba01235b14b2ba012354ba0bd235a4ba0235ceb0c3ba0235b0c8b7ba0235b14b2ba02354f5201235a4de01235f00b0c8b701,0xfca235b9fd25501b301235f00b14b201235f004012b835f00a4012f1d35b90f3e128012fd25680fa21280f0db5dec70b5c701235ceb9c8c701235b9c701235b1,0x4b2c7012354c7012b835a4c5c70127012fd2577fd12e0128de01d02701f7e23701235fd130b0fd25801235b001d0235f684f6901d0235401d0235b14b201d023,0x540fd2591235a4fd25a0b5fcbb701235fd168b0012fa135b0de01235b14deb201235401bd2d835a401b3]
def rd8_6:=mD WD WP 408 46 [0xf0301bd235a4f030180bd2cc80b5f400bd2b3c301bd8c30128f20b7c801bdb3c801bd23b9c801235b001bd235f214f2e01bd235401bd235cea401bd23b001bd3,0x5701bd235b14b201bd235401bd2b835a4c501bd27f1001235ceb9f1001235b9f4901235ceb0f4901235b9c30123ceb0c80135701235ceb14b201235ce4012b83,0x5cea4012b83b0c50128012f6a35b0c30f3a128b7c3f190b5b701bdb3012f4e801235ceb0c301235fa34c301235fa44c3c801235a4c3c80123b9c3c80135b0c30,0x1235b14c3b2012354c3012b835a4c80f54127b7c8f170b5b701f7fb3c801235b14c8b2012354c8012b835a4c8012b83b9c5c801235b0c5c80123b9012b835b14,0xc50128b2012b8354c5b20127d5012b835a4012b83f2fb0]
def rd8_7:=mD WD WP 91 5 [0x123f2f5a4f06012b837f060127f1f012b88012b83f5ab0f57012b83b001f7eb3012b83f14b00128f11012b837f110127fcb012b880f81127f150b5012f50801,992808]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++rd8_3))++((rd8_4++rd8_5)++(rd8_6++rd8_7)))
def rx8:=t16 rd8
def rd9:=mD WD WP 135 52 [0x1d3235a4c601b3012c18c00128cfb7b4b7bcb76b701235c2b0901235b0b6b7012dc8da01280bbb3ba01b5ba0b301235f007c701235b001d0b3de01b301bdb30,0x1235ceb0c301235b0c8b701235b14b2012354012b835a4c50128]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1193380]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 2 rB s5B s5L (zS 4 rB s6B s6L (zS 3 rB s0B s0L (zS 2 rB s2B s2L (zS 24 rB s0B s0L (zS 8 rB s1B s1L (zE 3 4 rB s12B s12L (zS 0 rB s13B s13L (zS 12 rB s14B s14L (zS 16 rB s1B s1L (zS 0 rB s20B s20L (zS 32 rB s21B s21L (zS 36 rB s6B s6L (zS 8 rB s22B s22L (zS 1 rB s24B s24L (zS 32 rB s25B s25L (zE 0 1 rB s31B s31L (zS 8 rB s2B s2L (zE 4 5 rB s38B s38L (zS 32 rB s41B s41L (zS 0 rB s42B s42L (zE 0 4 rB s43B s43L (zS 8 rB s16B s16L (zE 3 5 rB s46B s46L (zS 44 rB s14B s14L (zS 1 rB s21B s21L (zS 18 rB s0B s0L (zE 0 2 rB s47B s47L (zS 40 rB s1B s1L (zS 16 rB s48B s48L (zS 24 rB s0B s0L (zS 8 rB s49B s49L (zS 8 rB s15B s15L (zE 1 4 rB s50B s50L (zS 40 rB s9B s9L (zS 18 rB s0B s0L (zE 2 4 rB s51B s51L (zN)))))))))))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 326 2147483647 33 31 2147483648 (oL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,0x800000010000,562949953683456,0x8000000100000,9007199258935296,0x80000001000000,0x200000004000000,0x800000010000000,1073741824,4294967298]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) [16,32,64,128,4096,1048576,2097152,4194304,8388608,134217728,536870912,2147483648,4294967296,17179869184,68719476736,137438953472,274877906944,549755813888,1099511627776,17592186044416,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000] [1,2,4,8,256,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,16777216,33554432,67108864,268435456,1073741824,8589934592,34359738368,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,0x800000000000,0x400000000000000,0x1000000000000000,0x4000000000000000] rC1 rK1
  have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
  have n3:3=rd3.length:=by decide +kernel
  have l4:=lSF2 rd4 3 rx3 (dH rP 5 13 [0xf42f24f42af24]) c l3 n3
  have n4:11=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 11 rx4 (dH rP 47 84 [0x300f422f428d1b21e1f421f241e0f38f3912f80f24f2baf38fd009f39314143134411fa7d1fa8d72d73]) c l4 n4
  have l5_1:=lSF2 rd5_1 11 rx4 (dH rP 42 61 [0x3a114144110331331e0331313fd00c0f4ef4e077f24f6f7f38f397f2b17a1]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:100=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 100 rx5 (dH rP 127 44 [0x303022102e03e043021f42f24f42f240280420310e220e23f24f4280080f3885830e18f380e030e1200440e3226404e004e0f2b00f2bf2b0e040e0404430e221,0x10e026175121476a73665133f39f39b2c40b23b03b23]) c l5 n5
  have l6_1:=lSF2 rd6_1 100 rx5 (dH rP 164 110 [0x13f8010f80303b30b0fa70e180020830a03f80b3030fa7f8130b0f81fa81fd14e1fa80b30fd14e0b30f823b300f4e8f4e0f6f180800f6ff831f830305358350a,0xa033a0073a310130b200132fa9fa955f39f4e0e020e18fa9005880e181c40e1110011010e11b00e111013003a0a00118f3af390b9f3a]) c l5 n5
  have l6_2:=lSF2 rd6_2 100 rx5 (dH rP 111 74 [0xf59f4ef59021010e0dcdcf3af5900dc2a2a227117e011f0ef5a20440f5b1f5b2f43fd0180f430f7055f845faa752f84fabf4f015f5b90f85fd01800f5c0f4ff8,0x5dcdc2f4312c72fd15e0fd15e2f5d3f503f5d0f5b0f86f870b001e1aa02a10e0f701f86f87]) c l5 n5
  have l6_3:=lSF2 rd6_3 100 rx5 (dH rP 225 88 [0xd7a03f4f8d1fd163205f5df85b23facf5c1f50331e63141e041e35d75d15d111d11e03d1d111d111d11e2d13d111d111f5d11d11e2f841d1d13311d11fd165d,0x1d1faa1f501e6f5e1d11e233d111d11e102e0131252020f25f3b0302112fab92e0a11dcdcfadfd169fd1631fac1fd165dcdcfd16a9e0faefd16c332a32343434,0x31334e03931e3332a3234343431334e03fd01d3fd16d13a13131313a03e0a1b037311bb201f503141e0331e3]) c l5 n5
  have l6_4:=lSF2 rd6_4 100 rx5 (dH rP 193 56 [0x313131faf331311331441e03e0113faf31314114e01e13e1433443e043f5f3f5f133113e1d113131bb1e751f501e331e0f442e0f5fb0fd01f00fb03e17b03fb0,0x11b014fd1721e3414114e01eb41fd1724114e01e53171e8a31e1771e3b01e0b01e1b01e1b010b08b0f71fb1f71744fb120fb18424f7275f72b0ab03f45f45fd1,0x773fd177b025f72522b0b0fd020fd020f303f30b0f240f71b0f88f88]) c l5 n5
  have l6_5:=lSF2 rd6_5 100 rx5 (dH rP 180 51 [0x5a22f0ef5a2f73f734f463f518f5101f730fb185711f72f731e07171611f0ef5a2726711711717e01e3710b00fd0220a2a44b0a42e1f0ee111f0ee5f5af0ee0f,0x5af5afb2f5af0ef0e2322fb2fb211fb2e122373172410180e1334f463320f2421108f45f5164e03344f604f74f3534f613f60f463fd024fd024f74f613e0b9f3,0x53f608f74bbf47f35f62114e1f0344f034e034488f47f62f618]) c l5 n5
  have l6_6:=lSF2 rd6_6 100 rx5 (dH rP 173 115 [0x1b2fd1778e0fd026b988bb833f47f62617171771e171e1fd0241e0b0b01e022002880330303e0838a002b300a02b30fd022fd022f753e0838a05f75fd027303e,0x252525202b78fd02952117e3337788bbbbf03bb117e588bbbb73773713831e083883b0b017b2138373781b288781b27883831373e01e1771e3]) c l5 n5
  have l6_7:=lSF2 rd6_7 100 rx5 (dH rP 360 46 [0xb081b2bb88b9bb833b0b03813bb3a3178e0781b27883788313731b2b088f3ab0b0bb833bb83813bb3117e1fd163bb7788bbbb3377b0b01b200bb820802015218,0x1b2f30858e1fd02afd02a88bb88fd02a1e441e3411a44b2b21e08b21e2b2b21b233afd02b0b001a02aa0fd02b02b30a0f471fd02c122fd02cfd02c221d2fd02e,0x1fd02fd2d211d2f621fd02f12322fd1833313e1f631233113d733fd186f76313ba3e1144141441e341e0cc1e1331faf114133441e3fd188113113131311331e1,0x331e3331e341fd1881e33343f893f891441e5f26fd1881331411a44b2b211fd01f21e431e3a4e0fb3fd18cfb3fd18dfd18c1e1fd18d1c81e1c8110011c81001e,0xf483f463fd0351e00011331e1001fd03611f463004b00]) c l5 n5
  have l6_8:=lSF2 rd6_8 100 rx5 (dH rP 388 121 [0xa2a44f46f8af8a1e3441e4b01133fd037fd0371e334e0334343fd18f3fd18f31e23441e3033c413031001e03e01313fd19133131c41e3331131fd191131e2d8,0x10e11b0f89fb3f46fd192b2f8b33fd18cb2b93f60f74f35f61fd192b0fd18df8b1e74141661e5b01e0b01e05e0a5ab20a024b3055d1335ab2a05fd194a4fd039,0x4fd1961f311c8f264e264e0f26f8c4c8fd19944f264fd19af264e0643fd19b4e011f8cfd19b1e722c8fd19c1e0f2611c81f8df26f2611f261e1231e271e17711,0xf311b2b21e0af8efb41e1c81c81c8c8110011f48f4800f481f481e002c81e2001100f481e0d11e233d111d11e08b21e2b2b21b2331313313b2313b213f5fb2b2,0x3380818b21e0b2b211b231b2131331b23e0131318b21b21e0b2f59b2b21e0b2331b21313313b2331313171e377fac1fd16511f771b2b211aafd1a1f8f]) c l5 n5
  have l6_9:=lSF2 rd6_9 100 rx5 (dH rP 192 33 [0x1318b21001e0b2fd03bc8fd03c11fd1a3f521ef40f5efd03e1f448518b21b2b21e3b2b21b2b2fd03f8270aa0a2a70120020a02b30a002bdfd0410870a2a0a002,0xc7c055a033a03a0021c05a0fd0430e0f03f03fd04492afd044fd04422997fd045f64210170770e020f6477f8e77f2bf2b77007f2b0070e177fb4070e07730e02,0x2a2244114e199001e12a40e2110e021]) c l5 n5
  have l6_10:=lSF2 rd6_10 100 rx5 (dH rP 157 12 [0x1fd02cfd02f02e00203083f90b0f900f243ab212e01231f91b01f91012110120e2fad7f12fd1a82171a1fd1697f127fd16adc7f772e10077dc2dcdc77fd1a87f,0xaefd0477fd1a177f2bf2bdcdcaa7dc7e0fd048dce07fd16cdc7f8f77fd009fd00933771d72e0a11d71d71e3d7e11e031d7021202f24f901f910e020e42114011,0xe31313131e7]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10))))
  have n6:683=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 683 rx6 (dH rP 1486 77 [0x2ca0203cd02c8028e003f273e003300aa0a0021e12201704112e2110fd04c42e0022f242240100a0a4420024e070b040b0f38173374507aa7002002a1124406,0x70447f0bb0f39764201014b60202f80f2525010b9b90f250202e1f252e1ca22ca2f240e02e2b011b0f5300f532e0f53fa7caf53ca2cd0fd0500fd050f532cdfd,0x50f3b25010330f3b03032e0f3b3322cd2200233f3811f3922f81cd66334466f0566aaf05266f0562121a6116226f80fa7f8144fd052613340aa0200244a1120,0x4b0044f3c44b6b674010167b0010b9b00202f062e1b00e02e0b011b622b000b02e0b0b0b6b0b00b60fd055b02b6fd055c4010330303f072332002f3811b63322,0xfa8b64133aa44542121a41144522b0fa87433aa6422744144541145b6b6100b002e11020021e122100c81b9221212e3c811c810fd05710100c4023231020021e,0x133c821fd0573322121332e01e041e85331e0aa1e0221e1a01a4a710e2a0a0e020e0a41142e0a0e54461410a04a1a610e4a2200a0e02020e0a1e12a220e51141,0x2f80102b0212fa71b0103f38313f811fa81100401a2a1020021a211a210b0101e540404e1fd0434e16fd0434e011b6b640100a0a4420024a24211a0b040b6b66,0x42323440a0a050e571150e341430312e1a0a2e0030221e32201b3003310aa230021e12201b30224112e4112e5411441164b34fd0582e292ef801e191b31fd058,0x1b31030303030020200109010fd059330020034313431320032932322323202020201e10e123fd14e4223e043e012e002024101072e0020221e32201b3002021,0x2e0017020021e1220170412e1110ee20ef80411441160e51e103020020f4e2020e04010330aa020021e133017012332e11143310aa020021e12201704112e211,0x3300aa030021e1017041e42403213314411244211541145993136167312e0114221e741e251220aa02002411403100b040224e0742e04141292e51e191b012e,0x541174b04fd05a2ef40717103300aa030021e12201704112e21162414106120202e1020221e322f651f651b00221f92010f924103031203032e00301e322f6f0,0x3f83fa91f3a010143134131c5411224e06f6f431134fd05e443383f59f5b440e0aa0e2411442230e3110e040e14e01010761220106e02e20201e3fb51e152201,0xb3021a2a24143032e0030221e32201b30f832f591010b022120202212e012e002012f651e322f651f65001f6521f92010f92f5b103031203032e00301e322414,0x1e0221e751220aa02002411440030b0402e1441142e00161022020021e12201b014112e211b01]) c l6 n6
  have l7_1:=lSF2 rd7_1 683 rx6 (dH rP 1328 104 [0x1b300330033030021e12e11fd0604112e0110e01a2a0e41e12312010b30e51e1010e11e03340aa020021121120b01041e4037001713134143112403213313e0,0x8441124424e1b0f431e0411221e133aa3b211441e30170017020021e1220170417122772e11e1a2a221033130021e12201b30412e11101b00022020021e122b0,0x1b0112e1b011b01010fd060b021fd0600330033030021e122f43112e01141e0212121e17141e0221e44221141e451e2002e0b3f704262002242b3602003020,0xf8430030e8aa030e220511571170e520e2305115faa11b10e6220202020e1fab0e0f4f0fd062faaf6f21002020fab52f8323020e32500f85f5c0e220e33020f4,0xf300300fd06302f3a278fa987b002108f850e080fd0630e1308fd15e878585080b30e43810e080800f5c00b211b2b210b210e1b20fd0640e130b21b210b20b30,0xe63110b20e3230e023fd14e320f4e2424262602b3f70220f844200320330fd06544fd065fd06566fd0650b3b3003304343434303300f5d303f5003030e1f8646,0x4045006b30e040f870040f5d4020e130e3230e123f5023e2f860e55115fd06511fd0650ea20ef401e10e740fd06600404e0640b30e03040040404740b30e0304,0x442020fd067f06f59b0fd163028fac2020f93f07f5bf430203300aa030021e1200201b00331141e20010101e2003010e111330303440a0a6fd1652030f5efd,0x167fad116022006b00f0b3fd165f323f5e20fd06af133b9fd1673f28440020f87029411441160b34020b80294912e041160b3fd16940fd16a2202202020e0900,0x91e101b3001b30e3aa0e21e122320e420e1110e4aa0e21e12e030e220e1fae001102fae10e11020e12012122002110e133033030e123139313d0033020e13931,0x3fd1633130e2930320303202020201e1c2b90e022020e12911b9fac11b9022020e129119fd16c11d00e2920220202202020201e1030341e00a0a20301e02121e,0x22101b0003300aa02003122121120b0106141e376fd16d5faf1901051006765fd16d1f5f65fd070fd071f44c05fb0149117faffd072791fb055033080087fd1,0x72fd072733055055b1fb035535e31616161665110330b200b23305506e1155131135b15e561f5ff716f711e0fd070fd07159fb1f44c0511661f72556e01e7556,0x161161161161e75151161616161e65c01556e115515b15e2155155115e31e25515e015141e23e0113561313b111f123131e73153]) c l6 n6
  have l7_2:=lSF2 rd7_2 683 rx6 (dH rP 1158 99 [0x3b113133f121e535c01353e25315b153e113535531353e11e135513531530fd0623710136b0c43110040aa020021e1330100201b0b311001411331133b2b21e1,0x3021004f5ff45fd1774f30f8815f45f03f7347613f51f600b23363f74b2f35021b9f35b0f6113f47f6245115fd177f73767b10330800833757f300b07037b173,0xe07f5188b0f477f75331313e0886f0f66110330b200b2611f880b36066116b16f60f61f621337fd1833f636fd1851fd0620f76fd1883f8913fd18ab30fb31f76,0xfd18a03fd18cfd18d1b134e0010330a0af8afd18f33202088fd190fd191fd19211f8bb10023300b0b00fd194fd1953f4403fd192010fd1961fd1971fd188b3fd,0x18c0f8c130fd18db3fd199fd19a1fd19b0f8ab30fd19c1f8d1fd0743fd18fb30f8e183608fb4f772020fd1900fd1a1f77f8f1fd1a3030fd191fb61fd0750151f,0xd1925fd196b301b1fd19cf641fd063033b0017e10f893fd0633fb300800833fd07255fd1970f8cb0b3b0fd19a00117331fb0b1aaf8df8eb2b2f8ffb6f64f90fd,0x1945f6413fd1955f911fd1a80e55e1f73f03fd19cf030ef815e10e549127f03f8d70e450ef0071150e375570e97f03f8d75e10ed50ef4075750e516240e51e10,0xe010b30e11161160e010eb1e10e116160e51e100b30e85511550e950ef40a4a43f82370a0a00303e30e23f82370e4330e33030e030e53b6130330b303e20e933,0x530e430e5a4a4003f823f824313f513f8e3202080805e01150e05505e105503e20083f823f820e13308003f513f8e35353033080808080e05005e205500550a,0x41a133420021e10e015c0110500313b611f60313b20b201e301503b613133f60b200b21e105c01053e200b20e1330b20035531350330b20b20e05005015007aa,0x7fd1a953a3e10e23030e573370e133a3e00e0a0a030e1a0e073130e8f72037010fd1a917133a330e063e00aa0e1a63130e930e13002600fd1aa3fd1abc7fd1ac,0x6a5a65fd1ab03e20e9353fd1ac0e1303a030e030e1a300603e20e231360e13063030e02e0f94630e030dc3e00e02003aa0dc01007fd1ae001fd1af0e2dc32332,0xaa0e251150ea5566020e183f9438b2008fd1ae0e2880e08585080b30e380e0b2800b20e010b2363b201100b2fd1af0e2b2b20b21b210b20b30e2b20e02e0fd1,0xb0fd1b1600232355f74fb40a0a020e5fd1b20051150e82fd1b020fd1b25200202055f35f770e22500b0fd1b30e3b00280b0]) c l6 n6
  have l7_3:=lSF2 rd7_3 683 rx6 (dH rP 1371 112 [0x833fd1b10e180e08585080b30e1808b20880e2fd1b300f850b0212b0b9f8fb00e450e6b00050e2b0fd1b30e051150e35e10e6f5c0e1b0b9f8f85e10ef1050e5f,0xd1b30e250e15e10e5122b00e51e10e410f3311f6111b9010e71e10e11b9b2f610e51e10e2fd1b40e55511550ea50ef70c4313f473fb630e250e95115005e10ef,0x90f473fb6353530ea50e55e1010c30e1133c40e51e10e511f62313010e51e100fd1b50e0133f620e51e10ef505531350e650e143137f640a0a75202057557577,0x5705775431373b130a0a050eb71150e375570e973b1353530ee50ef0075750e7b000b13370e75e10b30b30e160e06313550e250e351150e113360e51e100b30,0xe85531350ea50ef00105507e113340aa0200277051150e0550f75f905e37557554173fd1b63030375548080557010710711775750570557fd07233fd1b703308,0x855770550415e04551155033a3e10e2303030e773730e13e20e4353fd1b80e1303a030e030073fd1b637f64030375808057557e050570757e05fd07233fd1b,0x70330800855770550f75f905e37575e0431373b130a0a050eb71150e375570e973b1353530ee50ef0075750e5141e655631311030311b20b201e10150a30030e,0x60303e163030e030e163130e31f0f1e855631311030311b20b201e30150161606101001e20e166010016c011c0c06b36b30e2b310b3c00b30b31010100100b3,0x1b3113360e5151e050b30e65531350ea50ef0030fd1b9fd1b6113340aa020021001e001001051011fd1831e651201fd1b76242255f63f912e152252e15e0151b,0x455431355fd185fd1a80a0a5520205e17005500151005505e11343440a0a050e571150e3754400400440e0346545434436445e0366fad334fd1ba434314660e5,0x4e26460ef8154540e67aa4fd1bb4a4a6460a02323440a0a7520205755754405704e10e15e1010104114e05e161161e95114313461436114141e131e433110046,0x33443388fd1bcfd1bd44114141270e010ed1e10e5a1a4114123230020201e30e015001e0fd1bc1212b00e010e11010e110e41e10e911fd1bd12323010e71e100,0x363767b002034314434e064e000440e033743e04488b0fd1be4e30046443344aa44b2b2fd1bffd1c0442147440e450e971150e3a4a40a0a0a4a4002323442020,0xe05e01150e0550212b0b0fd1bf0e450e551150e92323fd1befd1c00e250e351150043310aa02002770110055056445e377010717012fd1c1]) c l6 n6
  have l7_4:=lSF2 rd7_4 683 rx6 (dH rP 1007 77 [0xfaa280802fab021010e4252fd1c120550e020e03f4f03030e2309f5d020e5b30030043f50230e133f8642e24e06542002e04e024e13364334e15549224454954,0xe1cb44642e047b04002242413346334e06448e1fb7fd1c34400f7400b1fd1c4fd1c50202fd1bcb002fb7fd1c50202fd1bdfd1be02fd1c3fd1654f5efb720fd16,0x7fd1c3010fad1fd1ba4b14622421e10042e00e0fb4b2fd1c6f78022020020fd1c81fd1bff780220fd1c9020021fd1c0112012a23440e0a0a020200a0e071160e,0x61071fd1bb60223a20aa0a0e0cb1160e76cb44020e020e0aa2010dc01070e330dcdcfd1c4fd1c600fd1ca00dc20202fd1b210010e1b9255fd1c5f780e02fd1ca,0xe0225002011232341e00a0a20201e20101150101015023320aa020025007401515005505655445e3654313e00aa020021e133017012332e111411f8b1fd1cb6,0x740100aa020021e101701e133b0013123303032e0020221e33e21b0033c4010221d0010d0123303032e00201e3331640106122160106e02e20201e52201b3021,0x33a2a23340132e0020221e33301b301b9b001012e00202e10202fd07a1e322fd07a1fd07a001fd07a21d0010d033c4010123303032e00201e33e1413311221e7,0x51b03102b133033020021e13301b0312332e11133c40103301b30033020021e133221d0123322114117171e13340aa020021131120b01071fd1cc1e540101701,0x7020021e051e0fd1cc220170712217e02e11e1a2a2213343103320021e13301b302e111b00102fd1c11b0022021002e01e122b000112e012212e0b011b01010d,0xb021d0c401033033020021e13312332211413311212131e1713311221e1331133221141e251e2fd1b9b0b7353767b0bd103173343f8b4fd1cbf19b702fd1cdf,0x8a76f3db71fd1cdfd18f33f1fb7fd19088fac028fd163fd19133fd19433b0b73e08fd195f22b7]) c l6 n6
  have l7_5:=lSF2 rd7_5 683 rx6 (dH rP 815 89 [0xb3030fd1ce0e1212120fae20fd1ce002110120e24010110a0a20201e0213123101b0010040aa02002123131120b0101e1f95f2cb720e2101e20b3001001fd0,0x814a404a0afd1cff2520fd1cf2f3b304e1fd0664e05fd1d04e0645b34e10434fd1d1401f66fd1d390fb8fd1d519020fd066009fd1d6b30fd1d75062006fd1d87,0x65fd1d915e115fd1dafd1dbfd1dc1404c024424fd1dafd1ddc0550fd1cffd0180952fd1d15fd1d3fb8fd1d7fd1d85005e3fd1d1fd1d9fd1db5e54912fd1d5791,0xfd1dc4040015f66fd1defd1df76190fd1e09030fd066009100fd1e1b301fd1e2fd1e3fd1e41063006fd1e544fd1defd1e209fd1e60e05605500b30b30e010e55,0xe1fd1dffd1e0fd1e3fd1e50ec50ef405e10e743137fd1e40a0a050e572250e3570049fd1d011224e065454954e0110171e034fd082324fb9fd1d64b0b724fd1e,0x82520667b0bd152fd1e902c742fd1ea4110550599f6711fd08422fd084fb99fd1e811fd1e9f6755f67911fb911f67f6799f6794010170aa02002100122017012,0xe4112fd1eb24488b0c4248fd1ec3520667b0352fd1ed1241221122152212e012112ef20f672e19119fd1ec11fd1edf6755f67292e91e15151f671514e3543e04,0x43fd08511334433fba6f79fbb0fd1f1434fba34fd082334055055b9fd08255fd1d1fb955b9f79fd082b93e4b93503353353fbb440344334e2f664e17b04f5f46,0x44b7fd1f2fd1f3114e06c5f7144fd08644fd1f4fd1f574074e4b0fd1f61159fd1f2fd1d3fd1e8fd1f4b011fd1f3fd1f5fd1f61401e14141e2402fd1f7b00b0b7,0x24b04404e1fd1f7447b0474b0fd1f8717171fd1f91e5711451e34141e141e3a0024aafd1fafd1fb4a0a0b0b7021102202b00e0b022b0f19b0e000b011b0b0dfd,0xfb7b0e20b70b7b0b01103302002fd1f8b7fd1f6bd11b7b71e74141e0d1d11e3fb81fd1f41b01e0fd1f51bd1e0]) c l6 n6
  have l7_6:=lSF2 rd7_6 683 rx6 (dH rP 1062 124 [0x114e06fd16d4334fd088443388fd1fcfd1fd43fd1fc1511b011020220201d21e5fd089001d21010d2fd1fd1531311030320201e131e2044010014e0116054054,0x41141145445511422429424e01164d04fd03e944114114fd03e44991e1410134114f4443113114c644fd1fefd1ffb0dff25ca59fd1fe5fd201fd1d711fbcfd20,0x35b7b7f3bcd59fd1ff1fd204464e511d1d1114e5fd205fd206115fd1d8fd1e9b0fbcfd205115fd1f6fd204fd20631717151e5740347334338834e6b0fd207464,0xe51334aab2b234e4fd208fd20917fd1f91e541e041e25a07aa6fd20abda0a0b0bd1e1b0b05502202002b011f2db0e000b0b01fd2081b0b0f10f10bdb0b0f10b0,0xb00bd0bdb0b01133bd5503302002311bdfd1f6b7fd2071fd2091bde1fd20b8fd1de815b1fd20cb0511fd1dffd1ecfd1fcb01595fd1f2b7511fd1fdfd20715fd1,0xf31e73341e0d1d11e3fd1e01f10b9195bd3131e061e161e36fd20ef961fd1d91b91e0f101e451d211f1a1e0f1a1d21513311bd1e6464e511d1d1114e13344fd2,0x11f97fd213b2fd1e2b2b11fbaf7a151b0f25ca5fd1fe5fd215fd1e311fd208f791fd211fd2165151b7f3bcd5fd1ff1fd209fbb1f9714fbd1e041e8f26fd21741,0xe041e0d1d11e44c71e041e8fd08fd541e041e141e341e9c6fd21814141e041e44c01eac6541e041e141e545114114fd217114d51e7fd2181e0c641e041e141e3,0x554fd219d1fd21a1fd21b1e0d11e0d11e033d1d14d1fd21cd111d1e01d11e0d1fd21dd1d14d144d14e3d1e11d14d14334d1f68f691e9fd2201fd1da1fba1d11f,0xd2211d11e951ec611d1d11e361e3551ecfbefd222fd1db1f791e0fd2051e1f681e0c611fbe1fbe1e1551551e9c611c6fbb1e0fd2061e1f691e3fd1e5fd1edfd2,0x1111f97a3431a040aa0200233a5005711705505533fd20efd2195e50f14a2ab5002500fd1ea225500a33fd1fbb6d7fd20a0550f14b5553553f96fd21a5e3f14b,0x5545e120024b647b14fd21b9a91e0aa22335411b11b11fd223559e30110021e0a340aa020023a26700406704141fd21cf1477f0b77fd224fd22502f2522fd224,0x1fd2275f3b33fd2251fd229511aa22622a311f72631134141fd21d6d5f1466f1466fd227fd229431a33440aa02002b12a3011006b006cbfd22afd22b66aa2233,0x7755116141556cbfbffc02fd22a2f25fbff252002f683fd22b3f3bfc0f3b30f692fd1f191fd22043139fd1f1fd20bfd2130a0a9920209e022301100b0b00]) c l6 n6
  have l7_7:=lSF2 rd7_7 683 rx6 (dH rP 1093 28 [0x110aa024004224401100b0404e1992211337799549911b11b115524212544114114524424e074499112fd1dd0fd1e609227aa73371170b0b00dcdc3113fd20c1,0xf7a1fd221dcdc99f149fd23099110aa020024e0227054054e01145445511005450aa020023005722405505e06115e165e243310aa02002622340070b06061616,0x96699110aa020024e00070b0401144991133223311541161615e069e042e012e14411544114114544990114010110aa020021003211201501e4401a2a100210e,0x12112112015b311001e3510e1331e551e2040101ea5500400141e8b92034324434e063423341412323440a0a050e572250e33e0aa334323431343e243e01313,0xe04fd01d3393143034131c5431301431103300aa0300210012201704112e21e07fd2321133117141e041e2fd233fd234b03bb1102202002b0f2db0e000b0b01b,0x91b0b0f10f103303033b0330330330e03223bd3b73e01bd3a3a3e34fd01d3e04323431343e243e013133fd2363e07313fd2373e1bb1b91b01e0cafd23633b733,0x1cd3e3134343e0a4304003b63e08b231fd238131e9001e0b9b01151e0b6010202121120201c61e5fd0941fd094001c611c6010d033c431311330103031211202,0x1e33313313e0fd2393e01e0b0b951b95913e0131451e541e141e53371fd23211331e53354027b07bb03bbb0b71247b03a04aafd23a3fd23b47fd23ca0a033b0,0xb73e0a13300433443e073fd23d343e2040303e0bb3e0433a433034043b0387b2137b17370e03700737fd23e737bb7bb7e0bb77b0bb11fd234bbfd233b0b71173,0x3bbfd23f3377bbe18bbb2100bbe1b05b051e0b911b0e002202b00e0b022b011f19b0e000b0dfdffd23db0b0bbb7b0b0dfb0b00b70b7b0b0b7b7c43b751133113,0x3302002b711b733b7b733bbbbb7b713313e0fd2403e01e0b0b91591331b91e0b91e05151e35331e3fd0951313e213e013e151331331313bb3e1fba3fd2413bb,0x3e16dffd096ca5fd243b91f791b9]) c l6 n6
  have l7_8:=lSF2 rd7_8 683 rx6 (dH rP 1129 93 [0xfd2443b73cd33fbb331414fd2451e741e341e44fd245141e13e0113fd24641313141fd24711331e44141e6d5d54141e341e441e6c654141e341e44113fd24631,0x4d51e5331c6413131e0331e4c63b143fd2481fd2491133131133d133b13e0113e013131343433443e313e04fd24a3e0d143fd24b31bb1e533fba131fd24c131e,0x5fc11e35131bb1e53113e01e361e3df1e8fd097fd24ff791b91e3fd24b1e0c611fd0971311351b71e333c611c61c6fbb13131e0331e1033a03a2a30200334a30,0x3431303303e043e04334353e100a3a2033003223300a353b63fd23b03303e053e053fd2483353533b5545353023434b6734fd249334131fd23c130043101303,0x133a3e110aa020034a234003033043fd25031fd23db922fd2501a3e10a3a20300232a4013003303343fd2513e122a33a3a2323e073e063e063e06fd24a336336,0xfd25232fd2512b9b9fd0965fd25202b6b0fd24b23230a0a442020994224013004b00113441413133224474e0993e00023aa339331fd238337fd23e03303dc3e0,0x13e01fd24c3393932424241149911227fd237fd239755fd2401fd2411fc15e199fd25303450135411450aa02003400442230540445e144110e140e0411005541,0x41e05e123320aa020024224300404b00114499112e14411341e1334499fd2530330100a1a2030021001213201501e7410e141e631311351e5012001e0686b0c4,0x2b100fd2542483b0c48fd09800fd254200b1b301fc2fc3b1b247334e11144114e5b0f5487fc4b0c4b13fc2b2b11fc5fd067f06b9b0fd25afc31b91b0fd25bc4f,0x93f07331f5407b071e84141e041fc61e041e5f981e0b014014fd25e1e541fc641414114e01e8421e14141e041e447a34e31e14e5b0b6b281e1fc7117171e071f,0x991eab001e4b0fd261b01e0b01e1b01e0b011b01e1c401e1b011fd09911f541e1b61e241e541e041f98141e68b211b200113311ab2bab2a1b2e11b2e14a404a0,0xafd2623b020fd26228e0f07303e024012411424424e07448e1b0fd26344038b0c4248b041414e11142242fd26442474b04b041148e1b0fd265fd0980fd2665fd,0x264b308b0fd26784e2fd268fd2694e074b0b34e178fd26a0fd263f93f07b7fd265f43fd2672440b3048fd26b81b07]) c l6 n6
  have l7_9:=lSF2 rd7_9 683 rx6 (dH rP 644 82 [0x420045fd26cfd26dfd26e4f30fd26f0636b0063006b03fd270431fd271fd272fd2733fd2747b0134025fd26c7fd275fd276476402fd277fd278f5187fd27973,0x36b0008fd27afd27b6b0fc87fc200887e2fd277767e180fd27db00fd26b2b0fd27db08b0fc30fd262b00b0fd26b2b055fd26db0e000b0fd272b0e2fd275fd27,0x8fd279b0b0fd27db0c4b0fd27eb0e0fd26702fc8f47845125fd26efd27678167708fd27a7b08863e18e0bb881b20068e045fd26fb07bbfd27f8fd2804fd27e40,0x27b0781fd2810fd2823f3a030447fc2700570e070b30e220e55e1b0fd282fc3b00ec50ef605e30e840101e5004001e041e141e3fd2660b008b0fd2834fd284fd,0x2691147b04b0fd2854421fd1be0fd283538b0c4fd28641101fd28767b388c42b08b00b0382fd285b085b0b7b024204fd287f19b742fd288fd28938b0328b0360,0x3b0362b03483f9a3fd28a48fd28b0fd286476f3db7241fd2887fd28c038f1fb7248fd28d878e11b28e378e0088fd26a2fd26bb088fd26bb0088fd28eb011b02,0x2fd09bb011fd289b0e3fd28b11b0e0fd28cfd28d88b0fd28fb0e10382fd2838538b0b71b08e05f22b7fd28f12412217002212ef10fd09c2e19119b011b0fd09c,0xb0b0fd09c292e91e191b01b01b011401e74141e141e34040025fd1f77b078202488b0c4248b011fd2071b7fd1f834133146477fd290744544fd2864e2fc64e2f,0xd26c4fd288474f0e4f5a4e074e576fd291fd2924e07113f751f30fd293fd2947fd2958fd296fd297fd298161b0f221fd26dfd289b0b0fd291b013b71fd1f8b7f,0xd292fd2994e0744f98fd26f4744b074b0fd2990fd287f19b742fd29a2fd26ebbfd29b04fd29c116347]) c l6 n6
  have l7_10:=lSF2 rd7_10 683 rx6 (dH rP 1199 40 [0x313c5334616c547131e071fd29d1eab011fd09d10a02fd29eaa4f3c4fd29f4a0a04fd2a0f19b702f3c4e4f25424fd29a24fd29c427464f5a4f0e4e0f3c4f3c44,0xf454fd1cd46fd29d4fc674f0e4f5a4f3cf3c4f3cf3c47f3c47f3c4f0ef3c4f0ef3c7667f5af0efd2a1f0ef5afd2a2767637aa41774a4a6cb4460a347242424e3,0x7bbbb7b0b0244211fd2a3fd2a434527fd2a541fd2a6474fd2a7f19b71c500416fd2a8c54242c54c5f19b7bb160101e0741177115f2c02202002b0e011b0f1900,0xf19fd1f2df11f19f19f0edffd2a1f0edfdffd2a3b7b7b0e1f19f190b70b7b7f19b7b7133b703302002fd1f8b7311b7fd1f3b711fb2b7fd2a2fb2b7b7fd2a4fd2,0xa9b741014411441414141f9844fd2aa7fd2a87b0fd2a944b077b01134113f54683e38bb881b2683368e0443e188334e13344fd2abfd2ac74074e0764e73344f9,0xb4f9cf553e043423e083443f563038f9bb03630b0b00b0b98e1b0fd2abb0e0b9b0e1f9cf563e2b03c403e283fd2acf543f5531e0373740aa02002c51163e1414,0x406b0076671b161611b1473141376b06b16f9d4343f9e66fc9fd2b4fcaf9f46436f463f9d133f9e3434f9a3e01fc4fc92f3a02fd281271be484b0c48fd2b7010,0x214801fd2b8fd2821fd2b41b0fd2b7fd2b8fca133f9f1411c51c5116446334373e0884e23344fd2704fd28a4e13f4643b144b144fd2b9fd2ba43344334fd09f6,0xfd09f6fd09f44636f463e243434343e243434fd2bb343fcb3e1fd2bd44f7b3f46fa0f463fd2c034f463114e06fd2bb44f034474f0344334e1fcc4bb6fa1fd2c3,0x46fd2c44434331343fcb343e183fd2c5343fd2bd34fcc83f9a33bbf7b1b2fd2738fd271838b1833883fd0a0b138be83bb8338bb8e0fd026fd2c68811fd272fd2,0x8bfd2b9b9fa0b9fb7b0b0f9ab9fa1fd2c58e0b9fd2c68b933fd2c7b9f9ab93e0b93313fd2ba3fd2c03fd1c333fd2c33e083fd2c83114e1b143e14b13344fd2c4,0x4488fd2c7fd2c8331171417e11fd27471711fd2907e0b07b07fd2c967b0fd2ca76766716fd09f1fd09f1167117fd09f6b061b6717fa211b6fd2cc71177b07b61,0xe6b0fd2cd1fd0a1fcd1e1fd0a11b017171e071fd29d7171fa271711717e01e77171e033fd2c91fd2cc1e333131e1fc73371e071e2b01e0b01b01fd2cd1e4b011,0xb01b01b01331133fd2ca1fcd1e3a36b61a040aa02002fd29e11fd2cf3a070b0b00b6b6fd0a2be33fd2d0fd2d12002b000fd2d088fd2d2dfb0fd2d330f9300fd2,0xd13fd2d5b7fd2d6fd2d720454fd29efd1fb5d7fd29f4f20bebe4476b0c4fd2d8fd2d9b6ba0bea2af20002002fd2da55fd2db330b3b30bef203b6b63f20bef20b,0xe3bebef203f20488fd2d2fd2d5fd2dcfd2ddfcefd2df7ba7aa700700a300be7377337be737be88b0fd2d67fd2e03e3886f0f11aa0e16befd2d3fd2d73387fd2e,0x1fd2d84386fd2e2fd2d94a7301101fd2a04be467]) c l6 n6
  have l7_11:=lSF2 rd7_11 683 rx6 (dH rP 1242 38 [0x202088f07028f06303033fd0a4433b0b738338fd0a54f22b7110f20f2002fd2e35e0fd2862e0002f9bc90b3b30f20f20fcc11f9bf20bef20e34488fd2e4fd2e5,0x88fd2e6fd2e71170e077007e2f037fd2e87e1fd2e97e1887e067bb7788bbbb6e3776bb6611006e3886688bbbb110f06f0602fd2750e0fd28c29dfdf151fd291d,0xffd2a1f9cf13f3d00f3df06f06fa111f9cf3df3df06e0f1ff06e1fd2e6dfbbbbb7b7dfdff3de10b70b7f07b7b7f06b7e1110f07f0702002b7b7151fd292b7fd2,0xa2f55bdf07f07fd2c311f55f07e0b7f07f07fd2e7b7bbbbb7b72ca2b088022002f06883cd3cd330330f07334be250352fd2ea41f1fb783838be871b2f518503f,0xd27700838fd2eb838e0bb8e1fd2ec18fd2edf1fb718338fd2ee338e0bb8e061b2008802021180212ca2caf06f0688112fd278050fd28d22df11dff56f32f1f00,0xf1ffd2c511f56f1ff1f88b7b7dfdff1ff1f0b70b7b7f1fb7b73cd3cdf07b733112002b711b73e011388b7b702f1318f2813e4884e1b433be4e0fd2f1fd2f2433,0x71b2787838b18338be83388378338bb8e11b200fd2798fd2f188b9fd0a7fd0a788f068e233fd2f38fd0a7838331300fd2f23e18f073e083fd2f43114e1311344,0xbe443374334be8e1fd2f3fd2f43376aa227cb3371417cb3367b0fd2f53e0030fd2f5f9330b631b2683e38bb883368e04e5334433436388334334be88fd2f6fd2,0xf76300b00808b98e4fd2f68b0b0b208b00b088f06b0b0f068b083e280f070303e483fd2f7b6303f07033f0732fd2e3784521b2785838838b18338be8378e1bb8,0xe12552fd2e488c4b02552fd2e588255202fd2e688b78df2552fd2e78806311006bb66336bb3388bbe08110070e037e0bb377337be737bb88b0bb8bb0101bbb00,0x21fd2a3bb0101bbbb1fd2a422117fd2a5337fd2ea73738fd2f887b0fd2f9731b1137bbfd2fa73b0731120027aa7711fd2a6330b07031fc51f9938fd2fb87b0fd,0x2fc7be73737bbfd2fd73b07301514be471fd2a71702fd2f8fd2fbfd2feb0878e11b2808e178e0fd0a8200302fd2f9fd2631fd2fcf07854fd2fa4fd2fd4f22b73,0xb28fcf33f12fd30038773781b2838fd30188fd302378e1fcf8bb8bb38b0fd303883fd3048873378fd27a78b1fd305b17bb7fd2933b0738383e27fd2e8373fd2e,0xb3e1833b18bb8bb3b0fd30683fd307b13bb3e3b0b030b23f94fcf8fd30881fcf8b17878e0fd3098878e1bb8e11b2878fd1ae7037008838fd301fd3088fd30938,0xe2bb8bb38b0fd30a883fd30b8878fc5f99ba8fd27b7873377bb7fd2943b07383fd1c43e2fd20c3bb3e283388bb8bb3b0fd30c83fd30d7fd30e373be3e2b0b038,0x8be781b270e087008f128fd3028e2bb8e1bbf7533bb3bb3be8e11155bbfd295bbfd240bbbb88bbbb1b278b3087008fd3008fd3038e1fd30a8878e1bb8c488c48,0xe01b270e03700838fd3048338fd30b8378e1bb]) c l6 n6
  have l7_12:=lSF2 rd7_12 683 rx6 (dH rP 1117 5 [0x1b2b00e08b0008b98fd3068e0fd1c5b0b088fd30c88bb8e1bb8b0fd30fbb88c4c48fd0a8c481b2f470e03fc800838fd3078338fd30d83bb8e1bb20020aa02002,0xc5116300406b00116fd2ec77fd310fd31102fd3101b08fd311181fd2a81bb411c51c56486030361610aa02003611c56408030b0606fd2ed8787fd312fd313fd3,0x146411c51c51466fd2fe0210fd312fd0a80218b0fd31318fd314b0b71186868e0bb880e168e0668e16fd2973e1836fd2966fd2eefd315fd3161b270e03700838,0xb18338be8378e1bb8e11155bbfd296bbfd2983e1bbbb8e1bbbb8e0668e3bb8f7c1b2006fa368e163e18e0bb8f7c1b20068e1fd315b98e3bb8fa3fd0a81b2fd27,0xd0e08f358fa3fa388bb88bb8f7c8f7cfd30f8fd3163e18e0bbf7c81b200bb8710e111331e3254178470202118021bb411511b05e0b0b0151b0b011b0e0b911b0,0xe088dfdf88b7b0b0f22b0e1f10fd318fd319511b0f10fd31ab9b98e0fd0abfd0ab8fd31bb0b0f22f2211fd27e5e0fd28f11f22e1dfdfb7e01131fd2a91e0fd0a,0xc55b0b0b7b71155b71513b711fd2993113e0b7b788fd0acb7bd1fd0acb7b7bdfd31c3e188fd0acb755b7f22115511b7b71171fd2323311331e7331fd2aa400fd,0x31d482fd31e2484b0c4183fd31f13131771fd320331e73341e3414141e98fd3214b0b71188fd322883e18e0bb881b28e1bb88bb88012001fd31884250252b141,0xbe484b0c48fd3194e06443e1884344fd31afd31c1b2fd2808588fd27f8e038b183f63838be8388bb8e1bb8e0bb8fd02afd31b88141e101e141413314e01e5fd3,0x231e03131321331aa13e0b23131318b211b21b2113e111ab2bab2a1b233b21b2e0fd0adfd324b2b21b91e101e1b91e0b2e01fd324b213311fd0ae11313311303,0x13313e013e0b2313141e63311331b1aa41fd32311b2b2113e11ed71710713317e01e5313131332131311b01b0101e13311b01313131330131363f9631fd0af32,0x6b6fd325335f1a3fd32633533fd32733b63e113fd0af3310a32030afd0afb62030b63fd328335fd3293ba303303303a3e00a3203afd0b03312030b63fd32531,0x3031a0330a0fd0b102fd325a1afd3261fcc1e0c91fd0af3fd0af1010fd0afe011212121151120201e101b3011fa11e0f131fd0b21b61010fd0b2e01121902010,0x1d211fd32a1e15fd0b31e0fd0b3001fd0b4d2d211d2010d211fd2c31e0bd1fd0b4133010fd0b411202011fd32b1e151e161e06161136116e01e7511fd323d21f,852705]) c l6 n6
  have l7_13:=lSF2 rd7_13 683 rx6 (dH rP 1780 123 [0x6e11f0361611f036fd2c411fd32366f036f031fd0b1fd0b161fd0b161fb51cb261166fd02efd0b16d2fd0b1121121e3fd02efd32a1d2fd32b1e1d21fd02e1d21,0xfd02e1b61212ca11fd2c51e0f32121202015331e3fd0b5001310303313e113313e12030133113e013313e1203013133a0a133113ba033020020aa020021e1031,0x1b001e7030311fc41fc7110a12010a1120031e1b20311001b0b31100b21b21e23313313e123311331fd32c3e0a3a133113ba3e111b91e0b91e2b6212110331,0xe3fd324fd0b61fd02612e5911b9fd2b7fd2c611fd324b9fd0b6b9fd026b92e492ef40fd0b61e19191fd0b61fd0261e0231e0b91e0b91e0010b61e3fd0b70010e,0xf80551155fd2b811b90e650e51e10e5511b01b9fd2c710202fd02c1fd32a1120201d21e3fd0b8001e0fd0b81d21010d25313e0fd2c810303fd02f1fd32b11202,0x331e34e51e0fd03741411441164cc4cc1b341411441164b04ccccb63e20304343e0134343134313e21003431303100330b63441413431e241a4a1e3b21b21e4,0xb22311fd064231cccc113fa411431341410a1a1241fb5112121e63131cc3114e11fd18841411441164cc4cc1fd037414fd32d114fd32e41164cc4cc1e6cccc1c,0xcfd32f1e1cc1cc1cc1cc13e113434fd217313fd2464b4313b43e113434fd330313fd3314313e21e53fa4fd33213fa41fd33311b4131f26331cc343fd33443434,0x3e0aa3b234334343fd335314114fbd114021121e0fbd1e0fb51e1fd0bafd32d11f26fd3301141fd2471141414114e01e5fd3361e04c71421121e13e01fd0bbfd,0x32e113fd33141aa1e0331b2b21e281b21b2e0113311ab2bab2a1b2e11b2e11fd0671c8021121e5cccc11ccfd3381e1fd3351e0b2e11cc11cc131fa4fd339113f,0xa41f931f27021121e133cc11fa41e0331e033b2b21e04141e6f26fd3331331e0aa41fd33611b2b21e2040140b601b61e1b21e3011001b3b311001e3411441010,0x104121141fd0bc1410101e701b30110e54d5114d541160ead50ef801d511b410e546fd33b4433441144114e5fd33cfd33d114c71142141001e1c71e0fd0bc110,0x1b3c1110d54141e241e57b2b2110e01100f121e0f311fd0be1eaf061c821001e60e01c8fd33e1e1fd33c1c81e1c81e0c811c8101fd0bffd33f11001f071f2721,0x1e4c811fd0bf1e1fd33d1e1f271e24141e6d5d51141e141e5fd341131f52301300113b031b341141fd03741ecb0011d0dd1e4d0fd3421040141e103031e501,0x3001fd03cf0011001e2fd03cfd3431e1fd3443b2b2f52336026273b0341144141b31141fd32e1edd81b01e0fa51413131541fd2181e1410103031fd3311e0410,0x101e75113101cc01e1b41c631361617330a024fd345a1afd34614114414141241fd0bc14e010101e701b301141041fb54313412121e63131fd0bb31e0401001e,0x10101e1011011b0115fd1fe1010202121120201e0c61e3fa5001e0fa51fa51c61010d01c6b7313fd1ff1010303121120201e331e046fd3474e1331144114e5,0xf52fd34814114fd349114b31e8c801e141414114e01e74f29114fd32e141e8c654141e241e4464e3b333441e14e5c8b61b01e4f3efd0c51e0fd0371fd34a1e90,0x1d0dd11001d301b6fd32f1100110e011fd3421e3cc11f151e1fd3481e1b61e241e6c651141e141e543fd34b4334e13e3134334343fd34c314014fd34d1100100,0x1e5c8b31e141414114e01e5314d5113fd331141001e2331c6c041331e0331e44343034004e03e3134334343b631c40110011001e0f3e331131fd34f131e6f3ef,0xd3501e0f0401b6fd3321100110e011fd3431e50e01fd351f00fd1991e2fd34c1b61e1b61e1fd3501e0d811fd352114114fd333114d51e8c61331e0331e5]) c l6 n6
  have l7_14:=lSF2 rd7_14 683 rx6 (dH rP 1648 120 [0xf0b3f9df32343f9e34b2334f523fc9133fd2b4fd06af13b0fd353b01fd3543fca3f28f543f9fbd31643e04e13fd334344fd33b4fd3414fd3444e134f46fd3474,0x43fd34b1334aab2b24e5fd355fd3561b218b211b21133aa33b21b2e1331e0b2e04e8313aab2b2334e0334b144fd357fd35846fd2bb4e31144114e53344fd3594,0xfd35afd35b4343fcb4343aa3e043e0b23443fd35c3fd2bd3b2fd359f523f7b13fd355b9fa0b0b0fd335fd33cf52fd35d11b2e1b9fd357b9f52fd0c9b9fd211b9,0xfd35afd35c33fd35e3fd3563fd2c0f5433fd33d3e0b93e2b23fd35833f973fd35b3117e1167171167e067633177fd35f77b0fd360761e77141e241e2fd3611e0,0x7fa217fd3621e541717141771e6fd35ffd2cc331171141141e3b0fd2cd1e4b0fd36311b01e0b011b01e2fd360fcd1133b01e0f541e0b61e171e541e071fd3614,0x1e4bafd0ca4a40110b60a0a1fd0cabaa11a202044b6b6fd34511b6013a0b0b00b6b1baa2afd03900330b6b600b1fd3643737fd039baaab2b2b6b6fd365b62015,0x1fd345d755fd346b304b1fd21afd2481fa6ba144fd3661ccd8fd367b6b6be0baa2ab6002002d755fd368330b6b3e0b600bafa6fd369fd36ab633b611fa61a1ba,0x1afa64b2b2b6b6fd36bb6fd36cf1577baa2af3100330b6b600baf317337fd21bfd249ababa1af31bab2b2b6b6fd366b654fd365ab2fd3661fd367114fd25e140,0x1e9c8fd34911f26fd34d1e141e14e01e54e11fd19b414fbd114fbd4fd25e116fd3624c84f261fd36d414f25114241164c8fd36e4f26fd36f1fd37011fbd1e3c8,0xfd3711f26fd3721fbd11fbd1f261f261f261c811f2001fa6fd3701100211220021101b3b3110011fd3591fa61fa611fa6e011b2b211b2b21e071e10011f031e0,0xf311fd37311f311b2b2f31f311e3b2b21e00e01161e0001e161161e661b2b266b2b21e0f0601c8fd371110020021e50e01c8fd3741e1fd35a1c81c811c8e01e2,0xc811c81c8101d0fd37511001b701f27fd372110020021e3f27f27c811c61c61e1fd35b1f271f2711f271e442141e9f29f2911d5d51141e241e5b2181b20011ab,0x2ab2bab213311b2e01b2e11b25031b218100b211aab233b2e11b2e01e0b2b221caca11221f1f20021e50501fd0ccfd377c81b2b21e1fd35c1b2b21c611fd0cc1,0x1d0fd378110531cdcd11321b720021e133c611c6f271331e0331b2b2116b4b11abaa4b4b211b21e13b4b413b43aa3363b23b1136fd3793e1b2abab2fd0cda4f,0xd0cda1aba3a3ab21b213fd0cef57b23fd37b31fd0ce318b211b2113311ab2bab2aab2b2a1b2aab21b2e1180b2100b21001e1b2b2b9b2f57b2b21b2e2331b2c8b,0x213130310031003b23313e2fd37b3b213e0b2313141e6331b141fd21d1e2aa11aa1bab2e111ae14e0abaa4e03a1aa4b2b24e5b6b6181b2b211b2113311ae1b21,0xb2b2aa1b2e04e7334e0334fd24a4a1ab2b2aa4aa4bab2b2fd37cfd37d01ab6b2b080b2c800c8b6b9b2e3fd37cb2c8b2c8f68fd24bc8b2c8b233b63b63b6303f2,0x7003e0b23e2b23fd37d33f693f27318b211b2e0113311ab2bab2a1b2e11b2e11711001e33311a1ba1a11b2b211b2117200201a2a17fd0631e13301b0f3f110f7,0xd7711fc51f99331b21b21e2baa1a1e131f1531fc4fc711b2e11e13311a1ba1a11b231e3b2fd37e0011b2e011b2b21b2e01b2b20011b2b280b233f12fd37f308f,0xd37e3fd380181b200b21e0b23fd3803b2b211b2e21b213b2fd0d1fd381b2b23fd382b2b21b2fc5f99beb211b21abaabafd0be1e13f15fd34a13fd34fb23fd1c6,0x33baaa3baf7afd221313fd24c3e1b2aab2b21b213fd0d1fd383b23fd384bafd385a1aba3a3a31fd0d13b21181b20011b2b2ba1b2f12b211b2e01b2e11e0bb1e5,0x331a1abab2e111fd2411fc111b2b21e08b211b20011fd37fb211b2b2fd381b2b21b2e11b2f3eb2b21e08b211b200f3eb2e033113b2fd382b231b2e11]) c l6 n6
  have l7_15:=lSF2 rd7_15 683 rx6 (dH rP 1115 77 [0x18b211b2b201011b9b2b2f7811b2b2fd383b2b21b2e11b2fd0d2fd3861b2b2f3e1e08b211b200f3eb2fd0d3f3eb233113b2fd384b231b2e111bb1e6331e0aa11,0xb2e111b2b210e0b218b21100b211b2b9b2e41b2fd0d4fd0d3f77b211b2b21b2b21b2d810e031e08b21100b2b2d8fd386b233b233b2e01d8b21e0b21fd25afd26,0x111b6fd33811c8fd33e1e8cc01e1fd35d1e1b61e3f001c8b6fd03bc81fd1a1fd1c81fd215fd22211fd243fd24ffd25afd26111fd353fd363fd387ccf00f001b6,0xc81c8fd37411b6fd377c811b6c8b6c8b61e6fd35101fd03c01fd38811fd3891fd38a1fd38b1f001cc11b01e8fd0d5fd38811b91e0b2b211b2b21c611fd0d51fd,0xd51e051e0f221e8fd0d6fd3891b911b2e011b2fd38d1e0fd0d61e2c61d801fd25b11b6fd33911f48fd33f1eadd1e1fd35e1e1b61e1ddd0d8d0f48b6b6f481d0,0xd001d011d0d811d0f48b6b6f481fd1a3fd1c91fd21611fd244fd25b11fd3541b6f481f48fd37511b6fd378f4811b61ec551b71e5c611c61331e03311b2b21e1,0x5131e0551b71e5c61133133b2b211c61e341e6331e0aa11b2b21e031451e34141f98141e5fd31fbd64317fd3201e34171fd36141e5b25b2b218b211b2e011b23,0x3b2aab2e01b2b211b2b21b2b21b2b218b211b2e01b25b2b21e133f91b211ab2bab2ab2b21b2e11b2e01b2fd03ffd38db2b2b0208302b00230235325663370057,0xe07002313016bb0338f32302b083b00338123322002212063006fd38e3620363767b03628fd38f11b0b0fd2abfd38efd38f1133fd2ac602fd3900b16fd39166,0xfd392f2dbd26fd3930a026aafd394fd395bda0a0f2dbd022552b16fd3966f2dbd0101e175b91102202fd3900e0fd39322b0e011b0f2d00f2db9b9fd2ab1fd357,0x1f2df2df10f10bdbdb0b0f2df2d0bd0bdbdf2d53310330200233b711bd33fd2ac1fd3581bdbdfd397bd61013611731137161fd36167b0fd3977e06033a0aa020,0x363134a0303303e2663f6a32002b000f6afd399f10203536353fd3957f4037f0bb03e003a2a3003002353fd39a3be03303e2b6f403f4033f40f40f0bfd3993f,0xd39b301307372020f2802110f40f40025522002f9bf200b3b30f40f40f9b1fd3591f403f40e1bdbdfd39cfd39dfd39efd39f110f13f1302002f1011f10f9cf06,0xfd0d800fd0d8f13f13f9c1fd35a1fd0d8fd0d8f13e0f32f13f13fd39ef10bdbdfd0d8f100bd0bdf28bdbdf13bdbd110f28f2802002bd11bdf55b7f28f28f551f,0xd35b1f28f2833fd39fbd2ca2b00220f13f0b335025283fd3a0f323fd2edfd2ecf3238020331022ca2caf13f13112002f1011f10f56f1ff3200f32f561fd35c1f,0x32f323303033f323e2bd3e0002313bd3b73e018f2532552fd39c3b03532fd39d255202fd39ebd]) c l6 n6
  have l7_16:=lSF2 rd7_16 683 rx6 (dH rP 1257 90 [0xf103532fd39f010102010311312276447fd3a0b0fd3a13e00023aa3313fd39637be03303e01b037301537371bb028fd3a2fd0d930020283fd3a13f2820fd312f,0xd31316fd3143136166313616bbfd3a2200fd310fd0d9208b0fd3118710e11141e031e634317020331021415dffd3a4fd3a5f221313b71fd397b7311b7b7117fd,0x1f91131e041e2300636237b038013001fd3a4350252836376b03fd3a5401a5533b1fd364550aa0200233711705505e1407017a37730aa02002711fd3a6330b07,0x7be3388b0fd3a77fd3a80e8205115b011b00e320e0b9b60e0202020ef403135313fd3a70e13b6033137173fd3a9fd3653fd3aa13021fd3a8b60020e120e15e1,0xfd2d2b6b6fd3990ec20020ea20e220e15e10e250e12020b0b9b6b0b0b600220e12020e620020020e051150e51b91fd0670e51e10e3fd2d31020ef5050e620e45,0x353fd2d53b630e820020e420e25e10e520f933b63fd2d6b600220e12020e551150e3133f930e51e10e3fd2d71020e1f05743437fd3660a7201a7511207027057,0x557577075b377007d775f05b5fd1fb3fd3ad3fd2d8fd36711510a12010a11552052cb205e2010d71a5115e0d7d7055055d733fd3ae100a1a202d700d722d7d70,0xad75d7505d70b6b5fd2d9b61151e05e3d7d7575e30f14a2afd0da00250e0fd3af2233fd2dab6d7fd3b00c05b35500f14fd0da553553fd327fd3695e3f14fd0d,0xa545e13e000a3a20330e0322353b63fd3b1033b333003e053e053fd36a3353533fd0db5e0353f05fd0dcfd2da3fd3b23fd2dcfd36b550af0520fd0dd0a55f05f,0xd0dd20502fd3b3205e3d7d7550c05b3550055d75e2d733fd3b4100a1a202d70e0d722d75d750d75b3d7d700b6fd0defd2ddb61151e05e3d7d75e30afd0dfa0b3,0xf2b00f2b5e1fcefd329fd36cfd39b5e305a0a505a0a50afd0df0b3a05a0a5f2b05f2b50f2b0f2b0f2b00f2b005e10e05e30ef0050e3fd0e00e45353fd2df3f15,0x30e8500fd0e00e450e25e1433410ab6a20200277a1100550b6fd0e1fd2e0b655115e17755a01aafd3b54fd3a9fd3ad113340aa0200211a10011a010510fd2e11,0xe651a04aafd3b6fd043fd3ae4b6fd0e24343fd2e2b60ab6201a551120205e1b67a5005011a0550b6d755431a330aa0e471170e7900431a73b130aa0e2711fd3b,0x70e4be0e77f82fd3b870e173b130e5b13f8230e97f827fd3b90eabe0ef0013a60abaa0e31e100b30e1aa0e26fd223313b10e2a0e0a00a0aba0a0a0eb70107110,0xfd3ba02fd3b8141e0aa11221e75113340aa0e4a1120e51001141aa1e12121a1e1712121e2aa11221141e451e0]) c l6 n6
  have l7_17:=lSF2 rd7_17 683 rx6 (dH rP 1880 61 [0xa0a0f2cb70b3b302e2002fd2e411fd39c5e1025022005002010b305505b32e40e0202020020051510e920eb2e10e1fd2e511fd39d0ee202e10e52e1020e1fd2e,0x611fd39e0ef90202e1020d40e120ef202d60e82e10e1fd2e711fd39f0ee202e10e12e199f037fd2e8f037fd04590f030fd04533fd045fd04520202299f039fd3,0xbb19159f03001f03100b3b302204402002411401100b340224e07442244229920027fd3bcfd3bd791197fd2e911fd37370b3b3020f4129022022020fd3be290e,0x90097912e0710e0b3fd3bf70fd3c01e101b30017001fd3be0e020e310fd3c110e020e8411441270e5110e240e5440e7511571240e5110e230eb511561160ef8,0x11e10e522662269616106602002611964060070b360663366229922044020024415144fd3c240070b34044224411442244229910fd3c10e110e32020e51e10e5,0x1e420e430e610fd3c30e51e121e0010b30e51e10e010e5110e115510e171170efe01e10ef00a3a33923e0933fd2eafd2eb33203023931335533100330a22a2e0,0x2411403150b34024224e0fd3a02e10e121fd3c42e1a4a40e12003411442230540e01100885544a3a30e13002313532340330e0310053e0a3a336332393e112,0x393133403153033023a2a2e142e0002411441030b3402244112e01fd3c4002e10033a3a30e31313200313132313033013a41c7a121440e120031e12312015c,0x1105001e1b2b21e143a10aa020023341170b060334141fd379f1466f0b66fd3c5fd3c6010373012202202002b911fd3c5b0b90e0b9b0b900fd0e622b91b91f5,0x7fd0e6b922f132f132330303323303303002313fd3c6330e03c43e21fd37b32f283f283f2511b9fd2271fd2f3122010202212e11220202e0d5221001f29001e0,0xf291d52010d01d5f3b313fd2291fd2f412201030321332212202022331001e0431a33440aa020023371140b0b006cbfd0b16cbfd3c7fd3c83603010360301702,0xe3fbfb9b9b0b9b0fd0e7b902202e00b9002fd3c711b9b9001b910fd0e700b9fd0b223e10303323e123fc033fd2f53303302003fd3c83133003310fd0b4302aa0,0x20020020220262e0fd3c922010121c7b60127f25b9fd3cab92cacafd252fd2f6fd37cca002e002fd3c90e02e20110f2900f29ca2e21ca2e1d5b0b0f29ca0d00d,0xd52cdd5f3b3fd3cb32cd33fd2f7fd37dcd0032302002330110cd332e0122fd3cccd673376712101a6117a11a112267b0fd3cc7e0630301fd3cc30431373b130,0xa0a7573732020858755711533057075573573e2835373b135353e2838373737537353e18587858535583575753573355313361336b211b21e135c01353e1b235,0x35531353e1b23b235531353e1b21b21355b23531532323440a0a75202057557135440570220aa02002431443170b040224e0742e0110aa020024114422305405,0x41145448855441401a2a10020021e12312015b31100441e5b2b21e14010330aa020021e133017011331e303300aa030021131e0017041e20e01a2a0e4131e031,0x10e51e10100110aa02002411440030b04011449944110aa02002411403100b040114e074499442032fcff9423e29337fd301332030233aa0931337fd1ae331ba,0x3309322020292e299f127fd302f1272020229119f12001f12100b0b00310301702e199fd3007fd303fd37f7fd0e8fd0e80202922020fd3cd2239119fd3ce7b,0x31fd37f10f33b0b003323030323e09337fd30433030393203093133003310]) c l6 n6
  have l7_18:=lSF2 rd7_18 683 rx6 (dH rP 1609 64 [0xfd3cffd3cd8383f12f94fd3ce3b2fd2f8fd3d032fd3d10f3a00322b92e09b9b9b0fd306b9b0fd0e8b9020292e1020b992fd3d1233911b9b9001b910fd0e800b9,0x3e02030323e0933fd2f9fd307330303932030931330033104313e0b1b10a0afd0449fd3bb992020993371170b0b007377310713fd3d21335fd2fa51b2b2f94fd,0x3d32e00020aa29119fd3d303fd3801ba70b0b002e199fd3087fd309fd38072e19202202e0002411401100b0402242e04e072201100112202202002911901170b,0xb0f33229977f49f4992e00b0b00220330200291190310b0b02e19977922323440a0a4420209944713404b00220220200291190110f4900f492299b0b0f49f49,0x922f490d0d00220330200291190310d0d0f492e099fd263fd3a19201174147403010e0aa20101020e1710e02001200112e591197fd30a11fd3817f3fb0b0f3f2,0xe7fd3d42e792e91e191b01717103030020200303010b001072003e293137fd30b31fd382320302020202029323223001e100120021fd3d52b0fd3d42212e0fd2,0xfb1fd3d60032002020e3fd3d70012002a0a1e000120e22200fd1ca2e29119b0fd30c11fd383b0f3f00f3f202020922020fd3d722002f3f292e30020021e1dc00,0x1b000103030f3f20303010dc010d02003e29313fd2fcfd30d31fd384320302020202029323223001e12dcdc27fd3d8fd3d979fd23011997fd30e11fd3857dcfd,0x48fd048dc2dcfd3da29722122121212dc92dc92e071177fd048fd3db7dcfd3dc1191d71dc1dc17171731371201fd3de21201e17a1a1e301701e171133fd3df2,0x20aa71e10b010fd2fd1e271d71e3dc10ee20ef80911971170e51e102020020fd3e0202011210121e27712121e47100b20b2b20010e0b2b20011b200b2b20b2,0x1b20e0fd3cd2e0fd3d42212210021fd3e100220220020020fd3e2202f3a43082fd3d041fd3d60b308fd3e336320283630b3043310aa020e2201e10e92002fd2f,0xe11fd3a20e220e12020020e020e2fd3e40e0fd3e51e10e1fd3d12b01fd3e3002fd3d70e02210020fd3e420110120e320e120020020fd3e520e08800880e18008,0x808580e0fd0ea1fd0ea10e51e10e951150ea20ef402e0fd3cf62022fd3d502fd3e021221210e02b0fd3e1220fd3e261fd0ea102201e1002201b000220611fd25,0x371170b0600fd3c1202fd3c402020e11e101500170f15b0f15b0022020e12911b0001b0022020029119b0fd30f11fd386b00e292022020220202002001e101fd,0x3de0e01e10e010023623538136fd0eb325438fd3d241fd3df4f2cb78e208580e780e03300aa03002443114045054e0114544550e8fd1ce05115b022b00e4fd1c,0xe110e25500fd3e30e1550ef405115c42230011050055411341e1611541e14554114544885564648864115411455445445540010aa0200233411705505533115e,0x30e75115b022b00e3110e050ef203135323c4003103313414311fd2a8fd3e61bb6fd3e72e36961616f1502202002611966061b366b0606223e22363e11330330,0x2003631336030030330632343310aa020023341170b06033616169e031030120]) c l6 n6
  have l7_19:=lSF2 rd7_19 683 rx6 (dH rP 1212 11 [0x2e39b9b91b91fd0ecb902202002911b9b9b00b900b0fd0ec00b9923e10303323e12393e110330200393133c403003933114313412202202002611961060b06f1,0x52e169116f1562262e103302002611960030d0602e16911d0662e13320aa0200244311404b00441144fd3c24e09e0c544fd0ed0101e0201fd3e82202202fd1b0,0x2e09119b000b0f6b00f6b2e0fd1b0229911f6bf6b2292292fd3e82f6b0d00d0e0f6b2e0033020029119c40032e199119241131c541e120fd3e42fd3e812002,0x10e11020e020020fd3e520e320e02b2e20b21b20e0b20e010e2110b200401011330aa02002331e101501e10e110e01e10e110e31e121120e2101010eb13130e,0x513132313030e220031e1231201b3fd3e9110fd3ea40e01e3b2b21e10120e010e51e5010b30e31e10e1110330100a1a2030021e13101501141e60e014fd3e911,0xb31001e60e41e5001101b30e210fd3ea0e51e23110e11e10100110e01020e51e121120e210f4a0e11e1010e1110e11f6c0e81020e51e123120e11e101001e04,0x1e855441e5b2b21e5b2b21e041e855441e5710e010101e101101e371212002e21122121e5221e331030110101e4b01b91e2020221202010331e351e1fd0f1001,0x1b0012e010020021e600fd0f21e4c6fd0f21fd0f21e0b9b6f10b9b91b91fd0ebb902202002f2d11b0b9b01b915b0fd0eb00b9f10f10331102202002b011f19b0,0x11b0f2c00f2cb6b6dfdf11f2cf2cdfdfb7b7f2cf2c0e55115fd31811fd3a40ea50ef401e10e72e59119fd319fd31b11fd38dfd3a5fd0f355fd0f32e492ef60fd,0xf31e15151fd0f31513fd2a9bd1e031030313e11331303032030133131533130d0101b7013231002002131e0311c61e451b7fd397b73110fd3cccd3103033b93,0xe1bd3e1103302003bd3133c433153bd30b70b7b7f2c1103302002b731b7c4113b6b6b7b711b7b7fd3eb147171fd3ec71e871fd2aafd3edfd3ee4b0b71fd3eb37,0x3417fd3ec11317141e341402112131e03113fd0f4131e641421001e60b3101e4411fd3eefd3ed7b03bb737731071031741474731371211fd3ef2121e27a1a1e3,0x31731e17171fd3ef1e5fd3f01e14123171e03134143110e0aa0e2422442270e3110e040031140134141031c541e3fd3f01e1221e3220aa02002400440070b040,3166532879072]) c l6 n6
  have l7_20:=lSF2 rd7_20 683 rx6 (dH rP 73 88 [0x402fd1b760f2cb7240e01a2a0e51012212112010b30e410100220aa024002e0400401100b04024224e0642e0]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 l7_6) (LNa l7_7 (LNa l7_8 l7_9)))) (LNa (LNa (LNa l7_10 l7_11) (LNa l7_12 (LNa l7_13 l7_14))) (LNa (LNa l7_15 (LNa l7_16 l7_17)) (LNa l7_18 (LNa l7_19 l7_20)))))
  have n7:1284=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1284 rx7 (dH rP 4399 112 [0x200b8a0a2002b80e040406060e320e2304e06020e02020e3424242420e34e00b8a4a2044c720023346460b3404e3b143443644b144f144e16f14445494e2646,0x4c045f42f244e00b8a4a2044de20024e1330b3404e3b14e036434b144be4e1336bebe44b14b14e236b1437b14b04c488f38f394e104a2a40b844d920024e1330,0x4b3c1440fd0f74e633644ba4e1aa6baba41ba4141144a1ba1a6ba4ba4bab2b2b6b64402202e0b10e120b1022411441160b340e02e0f01002e000220202092022,0x2020e12e352e092e0b42e0f800022b3c322020c220202020e020021e101b3001b30e120e020eb20e020e020e020ee24e26460ec20ef4054540e54b522f2544b,0x54b145402b14244b144b146464f534fd05040b5b8224022f2522bc2b524b522422b5bc4b5242bc42f534f532e0fa70402e24f816b44c56fa840f53b34b3fd050,0x22422b5262fd14e2f53f4e2fd050f6fb5f83464b5fd0504f534fd0506f53642244d34b14b4402b1424e26b147b14b04fd0554022402e34d9242bc4224224242,0xe0b6040224f8145454fa92e040b0b34b3b00242f3a2262272b0f592fd055f5b7f4346f704fd0554b0476761b44b1104d3102b42f01224b40221010221c515151,0xda2e010c8b31b3fd057042242b142411441b116b14c84fd05722bc2de24de212bc4b422122b4424221212212212c8f842fd057faa1fab11b41fd0571c81fd057,0x1c81030400b8a0a20e2a20a00290e02060f4f0e320e120e02020e3b5212f3a2120e420e120e04003020e020200b8a0a020e36212621220f85a0e2a020e220e3f,0x5c6fd15e00420e330400b8a0a20e2a20a002f5d0e040b6020e320e120e02020e3fd14e21272120e4200f50b60c10220e22002f42b9cab9f38b9b6b9c100b92e0,0x20200c120220c120220020f530220e12e0f4e2e052e0f592e0f842e0c10e12e0020202002c1f86cab6cac100cac100b6030300200fd0f70032003fd0f70c12,0xcd0d50b60f150f0a0320e22003f243cd3f393b633220020200f0a30320f0a3032e00e1322f6f3225322f5b322faa3220202020f87cdb6cdb57f057e0434344f,0x5e0b50b5b8a0af052b5f05b5f05f05b5155147f81a1241fd163a726b5f83161b5f0547f43141fab75b0b052020f5cf50f86f8766440b3b304664d5d5463b136,0x4fac06a2a60b814c56a21a264fd16520026f05440b3606e34466b666b666b661551611b646f70141b465c0656b6e06446d560e3b1010401060e220fd0fc0e120,0xb124242626020b30e8202411441160e220e12b80ef3020e1202e252e10020e920ef401e10e720eb50e050e0b40e0f5e0eeb10454e0546460ea50ef4054540e52,0x2fd0fc2e0b82e392e092e0fd1672e0fad2e1fd058fd1692e1fd059fd16a2e2fae2e2411441164fd0584fd0592e292ef801e19191fd0591fd05812e0f0102020e,0x29202202020e42e392e092e0fd16c2e0fd16d0022b3c122020faf0f5f0e022411441160b34020202020e020021e101b3001b302e0b832b13e22323232332332e,0xb123232e732e0323e143134313e22932322323e21e1319331d030e23232002e032253229322b4322f440032b3c332020c20330220e0b109313b13130330e393,0x3203030e120202020e020021e1015001b30225202e0f012e10b82e292e0b42e0fb02022b3c32e10c22e7411441164c0452e292ef801e1515151c0140154b119,0x490b82e092bc102210102e21fd172191c519501b39b31042242554524f711194411fb14c0452e149212942124242e0122121212592591191f721515151c0122f,0x45202e0f012e10b82e45b52e19fd17722f302022b3c32e10c22e5411441174b04fd0fd2e292ef801e191b017171262e0fd1672e0fd16c2e01212e3121f3022f6,0x5f8822f92f7362e0414106120202e1020221e32201b3062262f5162611f606f7411b466f351b1106b16f656f922e16f61212f476212602210226262212122122,0x1221022102f65f622f92f751fd18311b411da151c515f921f6512e0f921f651f9201b3f65b31022f63202e0f012e10b82e352e0922b42022b3c32e10c22e5411,0x441164fd0354fd0362e292ef801e19191fd0361fd035112b40161022020021e12201b30262e0fad2e0fd16d2e01212e012e2b0fd18522fd060fd18662e04112e,0x211701b17b11f76702e110221010221fd17215151fd1882e0701b37b31072272f8962611fd18a7fb311fd18c76b06fd0602e17fd18d212f8a721272722121221,0x2212b0fd18f2fd060fd1901fd19111fd1921fd0601b01717122b32e2fd1692e2c12e392e092e0f882e0fd18522c2c22e2f8b2e2411441164b34c22e292ef801e,0x191b31f581b312c22c30d0040e320200105010d00e22e0fd16a22020faf2e352e092e0f732e0fd18602200fd1940e022411441160e2920220202202020201e10,0xe020fd0ff0e13020fd19525252f512f89020b30e8302205115fd19611b10ea20020202020e1fd1970e0f8c50100fd199fd19a001fd19b0e63fae30f5fb1fd19c,0xb1f8d242426260b3f8b20fd1940330322434343430330e3f8e303fb403030e15040b1b106b10e2f77464045006b30e020e120020fd1a12e252e10020ed20ef51,0x1e10e524244b52420404454e0f4b4e0b5494e0b54e0f71464644c0f09445f0c110220240f8f04224e01160b340454e011411454499445110220200244b111404,0xb30445443fd103344b5334e2f604fd18a34c0f1c443f2135434141e045449924244f352420404e2f7e4e0d94b14e36f74447fb344b0d344c4f04110220240fd1,0xa304224114460b3404fd1964e01144fd107448e1fb6f644416113fd108316f11331e7f9031f1af16113f2a6631131141e061e0020220201e501b3012211f7610,0x12214012e010b8210f9101221e301b3f58110c214114fd10c114de1e6b41e0fd18c11ccf0011d8dd4e01e441e0b2e11e166fd1a81102202002b11164406b306,0x6763fd10d367f08336bd6fb1766736b0f0d663f1d3b16341416b16fd1a9fd1aafd1ab0e249b8fd1ac29090b829929152519291f61291fd18d00b39b3c12b3090,0xf3404400f8e0e029411441160b340e0b80092e0010600b800b82202202020e090091e1015001b302e2b52e0bc2e992e752e352e092e0f472e0f8a2e1c0f2e2e1,0x5f362fb42e24114411fd1a94c0452eb1e1515151c010e020fd1140e1202121212120f94020b30e424006020e220e31e000120e32fd1ae01010e4101020e420fd,0x1150e12021212121020b30e42020e0200fd1af00110e22e0fd11622020c12e352e092e0f622e0fd18f22f58fd1b002200fd1970e0229119fb611fd1aaf5800f5,0x800200209202202020e122020922020fd1af02c21e15001f580012c22fd1b10d00d00e2c220105010d00e22e0fd11722020f0a2e352e092e0f752e0fd1900220,0xf8c0e0229119f6411fd1ab0e2920220202202020201e2511f05fd118117b51121211fd1b221211fd1721e4fd1831e0fd19111b0f17115f18f771e0411b14102,0x21120201e501b301e15112211fd1b311c51221614022020021e10b31015116fd11b116b51e2b51e0f721e0b41e0fd19211c0f23115f2f61e041e85100b10e4b,0x80eeb1045343543430ea50ef4054540ea20020b832232532320020ed20ef511e10e5550330200295933fd1b4fd1b5f95fd1b60550fd071b1fd070b14545e0953,0x5535b1fd1b7b1fd1b8b15e1454f1455445e04455fd1b9fd1ba556fd1bb5e2fd071fd1bcfd070fd071525e025955b15fd1bdfd1befd1bffd1c05ef00fd071fd1c,0x1fd071fb75eff0fd1c3fd1c45ef103e225535b12323533b15b55b153b13b13e15353e2553535f123f123e25e835e035e035e135535e0fd1c5fd1c63353e05e23,0x5533553f78b103302002fd1c8b1fd1c9fd1b455fd1ca330b3b30b1fd0624fd1964b1e0fd1b7b13b1b1f7834b14befd1cbfd1cc3344fd1cdfd1cefd1cffd1d0fd,0x1d144b1b17f666b16fd1d37c4b0b0c4fb8fd1d5f78b10fd1d63fd0ff3fd1d7002002fd1d8b1fd1d9f9555fd1da330fd1dbb3e0fd1dc004141e0fd1b8b1f7833b,0x14ba4bafd1ddfd1de3344fd1dffd1e0fd1e1fd1e2fd1e311b1b1fd1e4fd1e51b11b4b1d8ccccd8fd1e6fb90e2f8e0e3905e3fd1cbf03fd1ddf030ef2050efd05,0xfd1e80e15b50e1fd1e9fd1ea0e1fd1ebfd1ec0e75e10e53e20e2a020e0a0030c7003fd0743fd0740e233030e030530e3c7a02005a020e030e03030e550400fd1,0xedfba00b6f790e23e20023205023c70e03fd0743fd07403302fb420532322553535fd1cc3fd1de3033005520202020e05005e005e005e0fbbfd1f105e0fd1f2f,0xd1f30505050505e20550055030e030fd1c13e40e0a0a030e03030e5fd1f401007fd1f5001b4003fd1f60a00a20e4fd1f73350e33e20e2a020e0a0030fd1f8353,0xfd1f90e33030e030fb73e00a0a03030e3fd1fa0c7007fd1fb006fd1fc0e223fd1fd320e02055fd1cdfd1df002fd1fe0e622020fd1ff25250e020b30e420020e0,0x501007fd200001fd2010e2233fbc0e12020fd20325250e020b30e120e02055fd1cefd1e00e220020e2fd2040050100fd205fd206001b40e2]) c l7 n7
  have l8_1:=lSF2 rd8_1 1284 rx7 (dH rP 4137 114 [0xe2fd1970e3205e3fd1cfb9fd1e1b90ef5050ec50e2fd2040e250e050e1fd207fd2080e1fd209fd20a0e75e10ef81f8c0e320553535fd1d03fd1e230ee50ed50,0xe050e1fd20bfd20c0e1fd20dfd20e005e10b1fd075050055b55e225e2b1fd1d1b1fd1e3b10550e4520052005fd1e8500550fd1f40fd1fa0e1520052005005005,0x50e050050e05f965e0c555005e1005e100550e0550e090ea50e1b4da0e1fd210fd2110ed5353b13b130ea50ef405e10e5b10e0b13b13b1055b13b130e650edf,0x970b45e10e35050e2f97fd2130e45e10e6b10e2b13b130b105535350ef7050ef40fd2130f7a5e10e250e050ecb1fd0630fd19900b17d3b1b1fd1e4b472fd1b95,0x5b17f66b1b1fd1e4fd1e57b10b0b00e47200720fd1e950fd1edfbb007fd1f5007fd1fb0e17200fd20520050507fd20000fd205fd2060e1fd20700fd20b7f9655,0x75fd215fd2160e2b0b37b3007fd21755fd218fd219750550e0b0b37b30e0b1fd0630fd19a00b1f66b1fd1e5b1fd1ba55b10b3b30e3fd21a0fd21b0fd1ea50fba,0xfd1f10e1fd2000fd20605050e0fd20800fd20cfd21c55fd21d0b3b300550e655313563130b10eb50eff01e1050e250e2b40f7a0e9b133b10e5f970f685e10e0b,0x30b30e160e01055b13b130e250e950100f97fd2130e75e10e1b133b10e6fd2130f695e100b30e5b10e3b105535350ef3050ef0050e050eb1b46b1126d3006212,0x120e1121c515151da0e2b3b4b3c31b30b40c2066010016fd1c311b1fd1c56fd1d31b11b46b10b360e3fd1eb10b6fd1f2001b4006fd1fc0e110101fd201001b,0x40e1fd20900fd20d1fd220151b4150150e01b3e000b4b1b1fd1d30fd221b40b400fd201b455fd2220b3fd223b30fd2240b1fd0640fd19b00b1fd1bbfd1c455b1,0xfd1c60b3b30e3fd1ec50f79fd1f30e15050e0fd20a00fd20e0550e0b10eb50e0500f68f690ed535373b130ea50ef4075570e5f77151e0fd1b43fd225355fb8fd,0x1e6757f0503035e120205e27f9601051fd226070511557fd217151fd22075e1f955e0055055f955e0f9533fd2270330250e0f952fd22815c5500100f955fd229,0xf955e005506151e055fd1d5fb9655b65e61155fd218fd219151b45e2f955e20e22e0f0122020b82e352e092e0b42e0f300022b3c322020c202200b10e0224114,0x41160b340e39202202020e120202020e020021e1015001b30e3b10e320553535b13b130ef3050ef8050e050e1f68f690e1b4f7a0e75e10e790ea50e0b40e0fd2,0x2a0ed4e26460ea50ef4054540e644040054245454b14fd22b44544fbf4fc00540e4420042005fd22e400450fd22f0fd2300e1520042005004005050e050050e0,0x5fd231455c5450045e0005fd2324545045e000550e0f760eb50e0500f5e0ed4e26470ea50ef607545540e610e41050e3606f5e0e360554e0626050e954540e46,0x6010016fd23311fd234fd2356fd23611b466f631b1126b10b360e3fd23710b6fd2380106001200620e110101001001200120e1fd23900fd23a1e2da151c51501,0x50e21b30e01b3e00e1f350e2f010e2b80e45b50e15da00b40e2c30e2c20e545114541160ea50ef601511510e660e46b405050e060e660264655440e250e55445,0xe4660600fd23b726b16f457b1655fd23c7fd23d66fd23e70b060e47200720fd23f50fd240fd24107070e172006200505070060e1fd24200fd2437fd23155756,0xfd2440e26b37b30075670550067002fd195020e4105010fd23b0e7202425262fd245020b30e52020e05115fd24611b10e6220202020e1fd2470e0fd248b1fd06,0x5b1f8d2e00e240406060e53303439363b103b130b103304343434303300fd249303fd24a03030e1fd24b464045006b30e02fd1a10ef60202e252e10020e920ef,0x401e10e64044b50402424e454e0b54e0fd22b46464545440220240e042fd24c4e064605404e355454e2fc1464645454455445b5b545424e15e04455454545fd2,0x334554554554e225545fd24e24fc15464645454545454e05464645455445e945454545e14494e0334334e2fd2344fd23c3543440220200244b146404504e2355,0x3544fc14e1b14b1454544554594e15e044545445fd2354554554554e15245424fc15b14b1454544545454e054fd24f4fd25045455445e945454545e104044f63,0x402424e4b14e36fd236447fd23d4b04c4440220240e042fd2514e260b3404e2fd2464e06fd2524e3fd2536fd254fc24411633633611fbf6116e0fd1a83f1a63,0x13316b146fd25246e1fc302022020f54fc4fc5464e006b3010044f4512240044042fd0fc2400240e042fd25a4e2604b3b34400114e2b14114e01b4146fd23e4c,0xc4d814414e264e1fd25b6fc6f984466f90667337336bd6fc076673b0636602202002b14464406b306e033b16b146466fd25efc7f990090ec5b50e15fd22e0e0f,0xd2370e0fd23f0eefd2490454e0546460e950ef8054540e6a002c70e1a2020050a20a200c70e04040b60fd2400e1242420e424240e2220e030440e420e02020e4,0x24c7052e205505450545055fd238055fd24105050505242420020e02424042022052fd24a2454e054fc34fd25e054020202020e05005545404500550020aa0e1,0x10fd22f01070e1a20a002fd2610e3306fd24f4e02260e020e02020e3fd2622240e4a002fd2630e1a20200a2a00b80e0c70fd23006070e1262420e224260e320e,0x306fd2504402020e220e22fd2030e01050e010e070e12b142002055fd253fd25b002fd2640e222024250e020b30e320e0fd2650020fd1ff26240e12024250e0,0x20b30e220e41050e010e060e32055660220e420eb50e050e0fd2390e0fd2420eefd24705e3fd254f54fc6fc70ee50e650e2fd2650e45e10ef0020eb50e050e0f,0xd23a0e0fd2430efc0fd24805e3fc2fc4f98f990e650e95e1117f05575507051fd26601057fd231551b5155fd232475141575e115fd24b14b14b1554402025520,0x205e16544055045645510065fd26715c5500466402202002654405501156565e0115455141565e1156155445e36445e0325303232302e29322b4322fd2683032,0xb3c332320c23e1232e039313b1313e223232932322323e22e532e0321e1315331c039b5191550c722c725e1291919b1fd26911b15c0c05902e1102210102e21f,0xd26a191c519501b39b3102e1992129c721252c72e0122121212592591e1515151c0132b130322bc32320b82e03225322922f443032b3c332320c23e123239313,0x7b131b13e223232932322323e22e532e0321e131b0331732b12e4121322322121f4422fd07afd26b22f15fd26c226233b1013123303032e0020221e33301b306,0x2262b162611b161b116b16d3101b46b16b16b12e16fd26d212fd26e6221226022102262622121221221221022102fd07afd26f2f15fd2701fd27111b411da151,0xc515f151fd07a12e0b41b41b401b3b4b31032b1303232302e03225322922b43032b3c332320c23e1232363136b131b13e223232932322323e22e532e0321e131,0x9331d032b121b42e4121322132e1b0fd27222fd11efd273b131022b1233033020021e13301b3012332e1117d31b11b47072272b1fd2452fd27411b171b117b1f,0xd11eb0b0b1702e110221010221fd26a15151fd2752e0701b37b3102e17fd276212fd277722122727221212212212b0fd2782fd11efd2791fd27a11fd27b1fd11,0xe1b01717132b332323232e132293229322fd26b322fd27232f4ac23e122322b129313b1313e223232932322323e22e532e0321e131b3331b330e032f4ac30032,0x32002e032253229322fd26c322fd27303300330220e0b109313b13130e320200105010d00e2930320303202020201e15e34f1494e09449966fd27459c0f09995,0xf0c110330200233fc811fd27d0b3b304545311311559e1b1fd27efd1d9b1b14beb14e0b144fd26937b1636b17c4b1b0d3b0b1c4f041103302002fc811fd27f33,0xb3b304b14fd2463113fd11fb1fd280fd2813388fd282fd283fd284fd28511fd1c91b10132310f7f20021e13301b3f6c110f4a1b11ba141e331b1131b11e0ccf,0x11d8ddfd039fd0391141e1331e033b2b21e10e29f7f290029929152519291fd26d291fd27600b39b3c12b3090f340f03f120290e0fd24909119fd28011f030,0xb3b30e0f7f0092e0010f7f00f7f00f7f2202202020e090091e1015001b30323232323e2232e0932323e2252e032253229322fd26e322fd2773232c0f2e32325f,0x3622322fd24a29313fd281313e22e532e0321e1315331c030e3202121212120fd1ae020b30e120e0fd286003020e220e3fd287001e000120e2]) c l7 n7
  have l8_2:=lSF2 rd8_2 1284 rx7 (dH rP 4901 44 [0x2f9403010e4101020e72021212121020b30e120e12020e0200110e22e1002e352e092e0fd26f2e0fd27822f6cfd1b10220220e0fd2470911b9fd28211b9f6c0,0xb90e29202202020e120922020fd28722002f4a1e15001f6c0013f4a2fd1b003030e2f4a20105010d00e23232002e032253229322fd270322fd2790330220e0f,0xd24809313fd2833130e2930320303202020201e251f05171131211fd28831211fd26a1e4fd2711e0fd27a11b0f17115f1811fd24b1fc8313fd28410303112020,0x1e501b301e15113211fd28911c5132133fd28a0330210fd28b01221e10b310151b6161e6b41e0fd27b11c0f23115f2f1161fd2851e8514e1b54a24e002fd28c4,0x23346463f29434e3fd1bc43443644d544f144e16f14445494e26464c045fd28dfd28e4404454e0f4b4e0b54944f71464644c0f09445f0c11422445fd28f44224,0xe01164c04554411411454499550fd28cfd066045fd28f4005952fd2905fd291fd292fd293fd29405504545545e045595e0fd290fd295fd2965e0fd297454f145,0x54455fd2985e0fd2995e0445fd29a565e20e2f8f0e2b50e225e1fd29bfd29cfd29dfd29e0ef5050e950e2fd29f0e5fd2a00e250e020e0fd2a10e0b40e75e10e5,0x4424494e2544fd22b46464545440440440045fd2a24e0646054054e26445445e1045e0994b54f1494e09449966fd2a359c0f09995f0c11c722c7422545fd2a2f,0xd2a49fd2a511fd2a65c0c054545fd24e911fd2a41155fd2a79e3fd2a89f67fd2a9992e102e1b5b5202e202e302e092e0b42e0fd2aa2022b3c32e10c22e6fd24c,0x229119fd2ab11fd2ac5c0c052e492ee92e2f9b2e0f67f9c2e11e1515151c014b1b5b83b1b13e243434343e14b5b143344fd2904fd2a446463fd08243e243b14f,0xc1343b14f5533fd0853e0b143434343e2f5666f9d3fd082f9efd0823fc936fd082344c544ce4e254944fd2b4464c0454e4fd2914fd2a54e06fca447f9f4b04b7,0xfd1bd4e2644b744fd2b7fd2b84fd2b9ce4042424042fd2ba040fd2bb24fcbbf7f9fc940b0b34b3b004e2fd1b44fc84e26fd2bd4f7b74b04b74fa04fd2c04bf4e,0xbf47474b04b7bf44bf7667b7b0fccb0b7fa17464b74b047676116e11fd292616db46fca41c56e0c96fd0896d2fd1be661164141fd2c3461db41566d26db4646,0x9565fd2c4fd2c5db6db464e056c056e11fd1b561611db6fd2c611b466b51b1156b16fd0896d21b6616db11b6db6116601210626b66d21e621012101fd089fd2c,0x71d2fd2c81da11c511da151c515d21d211c5c5d21b41d201b3b4b31044bf44bf4e0f4b4e0b5445fd2c9449fd2ca44fa24644c0f09445f0c114e11fd293414e11,0xc546c54fd1244c6fd1bf44114114c644fd2ccfd2cd66b4466db664b546649556b14464456c056676676fd2946fd2a66c947f9f646c56b06bdfd1c066bd664646,0xfcd6bd6c9fd2cffd2d0c96756fd2d1b17b16c9b5b570727270726070627b165756c97f9fbf706b37b36076676fd1b66fd27d6bd6c97fd2d26fd2d16fd2d3fd2d,0x476b06bd7fd2d57fd2d67c9bd7f0bc97e2b07bdc9bdbdc97667bdb0fd2d7b0bdfd2d87c966c57bdb0b0bd767644bf44b544c54454e4fd29b4fd2ab4e16fd2c64,0x47fd2d24b04c444ce4e25494e0b54e0fd2b4464c045fd1b74e364e0b74e1fd2d96fd2dafd2db441163361fd29c61336116e0c93f1a636e11b1613113b1b14641,0xfd2dc6e1b16d26db46469565fd2ddfcedb464e056c056e11fd29561b1e06fd2bd116fd2d16c9fd2df6f1a6d21fd2e0616db11cbdb611661166f1a6d21e751151,0xf1afd2e11d2fd2e21e35115d21d211cefd2dcd21f1a1d251f1a1514c544b514544bf4e2f4b4e0b545494e0b54e0fa24644c0f09445f0c114e11fd29d414e11b4,0x146fd2d34cc4d84e11fd1b84141144f55441fd2dc46fd2e34fbe4c64e1fd2e46fd2e5fd2e64414ceb5b5154f7b14fd2e714fd2e8115151e0ce5151fd2e91fd2d,0xcdb15fbefd2ea1c6fd2eb5f0c4e11fd296414f55ce4f7b1fd2c316fcdfd2d44fbe4c61fd2ec414ce114ce41fd2ed16fd2ee4fbe4c61e2fd2ef11fd2f011fbefd,0x2f11c6fd2f21ce11ce1c61c61c61fbe166da66db46649556b14464456c056673376fd29e6fd2ac3376673b063b163bd634646fd2e36bd6c9fd2f3fd2f4550f14,0xa2ab500250e0fd2a72245f4b5a04a0fd2f55fd2f633fa0b6b6fd2d50550f14fd07055454b13553fd2e0fd2ec55454595e0f14b54e15e1fd2f7454b55fd2f8565,0xe2a420fd2f90a9204049b1fd2fa994f4b55449449966fd2fb59c0f09995f0c110aa02fd2970e092233fd2c011fd2d60b3b3055311311554545994499110aa020,0x233711747f4b6a24a267fd2fc0b360fd1c1631134141fd2ed46466d5f1466f144646e09565fd2fdfd2feb56fcf4646b54456c05a4266fd300a6264f4b466fd3,0x1664f4b669556f144464456c056606a2a60b820023376670b06066fb763c7634646fd2ee6d56f144646fd302fd303110220422fd3049fd30549fd30692e0fd2,0x980fd29f0922f56971170b0b004b19fd30749fd308955911f56fd2d91fd2e41fd2ef554f149fd30949b59e06694495e09c0f09995f0c56659911022020026561,0x1645fd30a50040065fd30b05505e011611451541565e14546565e645465e224266fd30c26264fd30d466fd30e664fd30f46646964495e06c0f09665f0c110220,0x20026961160b3605561166161fd2f055696556990401fd310fd31105014fd31241b1fd313514fd3144f14545e0445595e1110220250e0fd2a82f9bf9d5711705,0x505e011f9d115e465e4ca0fd28d2f252ca0925fd2990fd2a0509fd2a92f9cd6f9ed6fd2b7fccfd2c4fd2c7fd2ccf4cfd2cffd2d7f09f095050f09f09caf42f25,0xf2595e195d65e0d6f9efd2dafd2ddfd2e1fd2e5fd2f1fd2f3f09f0955f09f099559cad655cad6cafd2fdcafd302ca55f295e195955d4f09d65d655f095e0d6f0,0x955f0950f0cf0c50f0cf0c55f0c55f0c5d55cd5f09d65e2f0c5f0c5e0cd0fd28e2f3b2cd092505092d4fc9d4fd2b8fa1fd2c5fd2c8fd2cdf6dfd2d0fd2d8cdf2,0x4f3bf3b95e195d45e0d4fc9fd2dbfcefd2e2fd2e6fd2f2fd2f49559cdd455cdd4cdfd2fecdfd3035e19595d45d453e1b13a23e0034323434343e843e04343e14,0x393534343f123f123e2fd315344044035b13004e0244b14b14045035543434544534e1b1445334343443344554e1fd3164fd317434530e6b1020e2b14e2b14b1,0xef5050e950ec50e020e0fd3180e0b40e754540e5440114224322435b144b111454c04e03b13445443fd319344b5334e2fd31a4fd31b34c0f1c443f2135b1434,0x141e045334e1992e1b1b52e10202e0bc2e10b82e302e092e0b42e0fd31c2022b3c32e10c22e3b12e24114411b14c0452e492ee92e71e1515151c013b1b130323,0x23032b1030b12b1b1c97b1bf303b33b3303e1b13b13b13bd37b13b1e0fd31d3e273737c9373c97373e2c9bdbdc97fd31efd31f73b0fd320b03fd3217bdc573b0,0xb033b073114e114b11443b1b131c54e0bfb14b14b14414131b113431541ce34b1443344b53434fd322fd323fd3249445fd325fd3264e33e04c034e11b1414114,0x41b116b14d3151b44b14b14b11b6414ce114ce41b416fd32740b4b8121042b4bc4b64b61e2fd32811b41121012101fd094fd3291c6fd32a1da11c511da151c51,0x5c61c611c5c5b41b41b401b3b4b3104e1b44e1b14b14e037b143b1b1b74b04434b144ce3b14e23b1b1434b7433445494e13e0c0434433fd32bfd32cfd32dfd32,0xe4e0d34b1bfb54b4fd32f454e2b14b14e2b1b1fd3304fd32f7b14b04b74042424042fd331040fd33224bf45454bf7b1b140b0b34b3b004fd3334fd3344bf4e0b,0xf47fd33547fd3364b04b7bf44bf7fd337fd338fd339fd33a7b7b0fd33bb0b7fd33c7bf4f0ff0f4b74b047b07b044da4e3b14b14e037b1436b14c44b04e0ce433,0x445494e13e0c043b14e23b1434b74433fd33dfd33efd33ffd340443e2b131b1b1db3b11b13b1b1fd3303b13533b1b1b53e113f123f12db313dbf12313e61e635,0x3153fd095fd34113fd3421e2b135315b131d231ceb131fd0953353e0544bf4e13fd103344b545494e13e04c0f1c443f21114e114b11443b1b1131b14d84cc4e2,0x1b14144f55141431b13b1b14b14b14433fd343fd344fd345fd3464e0fd347bf14fd34814fd349115151e051511b1b115fd097fd34a1c6fd34b5f214e114b114f,0x55ceb1b1fd31d11b14fd32fb14b141fd34c414ce114ce41fd34d1cbfd34e4fd0974c61e2fd34f11fd35011fd097fd3511c6fd3521ce11ce1c61c61c61fd09713,0xe000a3a20330e032233b13a03a033fd353353b63fd33303303e053e453fd34c3e053e1533b543445335fd354334b53fd3553fd3563e2a32030a320303e0b13e0,0xfd1033e0434393fd3573fd3583e0f1c3e0f21330aa0330e032239313fd3340330353e01313e25934493e00aa0300236331b4337fd33533b13a23a233fd359033,0x3fd24f3e013e01fd34d3e4b5b533b53e19335fd35a3b533443e2a3233fd35ba3233b13e0b13e0fd1033e0539334b533b5fd35c343e40fd06aa3a20300236336,0xfd327337fd33603303e0fd2503e0c73e0cbfd34e33b53e1b5fd35d311022032249fd35e39b142e0002f5697fd3231fd3281fd32b7fd3370b0b00439b149fd35f,0x355f56191fd33d1fd3431fd34f55439fd36049b539e34b5499fd3615539c0f1c993f215fd3629599110220200265fd31e11fd33835b140030045fd3630550556,0x151e0431541535e143435fd3625e7fd3644545b595355323294fd36524293b1493b1394fd36643349e04495539c0f1c993f21110220200266fd31ffd3241b41f,0xd32cfd339fd33a0b3b30556161fd33e1fd3441fd350559e055fd3679903014fd36804013b1413b1314fd36943345e04455935531102202002f9d57117055055f,0x9d151e05e4fd3675e4b90fd3152b92ca0b92505092d6f9ed6b9fd320fd325fd329b9f4cfd32dfd33bb9f1c5050f1cf1ccab9fd096b995e1b9d6f9e5e0d65fd33,0xfb9fd341fd345fd351b9f1cf1c55b9f1c9559cad655cad6cafd35acafd35dca55f295e195955d4f1cd65d65e2f1c55f1c303f21303f21353353e25f1cd635d43,0x5f213f213f213553032323032503092d4fc9d43fd321fd326fd32a3f6dfd32efd33c3e1935e03d4fc9355d45fd3403fd342fd346fd35239353cdd4353d4cd3cd,0x35e19595d45d454e0f7e4e0d94fd36a4fd36b4e26b144b0d344c4f044e11fd36c41411446b14cc4d84e11f7841411441b447fd36d4b04fd0994e1fd36e6fd36f,0xfd3704e0b4d3b814b414b41e6b4b41b0b41b4b44e11fd371414f7b114fd3727fd36db44b04b01b6414fd373114fd37441b417fd3754b04b61e2fd37611b411b0,0xfd3771fd099fd3781fd37911b41fd0991b0171714b4d3104b42f01124b40b8121010121c515151da1b1b110ccb4b3c31b3d8b40c24e11b1414ce114ce4b41b16,0xb1b44cc4d81ba414de114ce41ba16ba4ba4ba1e2f5711b411ccf001d8dd1ce11b41d81cc1d81cc14e1d94a24e002fd37b424e13e0fd127434e3374344be4e133,0x7beb044be4be4e237be437b14b04c488fd37cfd37d44]) c l7 n7
  have l8_3:=lSF2 rd8_3 1284 rx7 (dH rP 4964 62 [0x44044fd37e4e0f7e4e0d94fd37f4e0bf4e0fd38047fb344b0d344c4f041142244fd381fd38244224114474b04b04114e08e1b0fd38344fd371fd36c0fd37bfd0,0x9804fd381fd382400fd384fd37ffd3842fd38555fd386fd387fd3880b3b304e0b14b1fd389fd38afd371fd3874be4befd38bfd38cfd38dfd38e44fd38f7fd390,0xfd3917fd392b0fd393b0fd394fd39544fd396fd3977f666fd3916f6a7c4b0b0c4fd399fd39a0e2fd1a30e2f350e225e1fd39bfd39cfd36cfd3880ef3050eefd3,0x9d0e6fd39e0e250e050e1f68f690e120e75e30e544244fd39f4e2fd39b4e27fd23d4b04c444044044004fd3a0fd3a14e270b040474e376b0fd3a244fd384fd39,0xb04b1b144bebe4e0fd3a344fd3a487b1686f6a7c4fd3a5b0d3b0fd3a6c4f0411fd0a222fd0a2422fd3844fd3a0fd3a1fd3a711fd3a8fd3a9fd3aafd128d0d0fd,0x12844fd3ab11fd3a9fd3acfd3ad8e07fd3ae87fd3afb0fd3b0b0fd3b1fd3b2fd3b32e002e0f63202e202e352e092e002e0f442022b3c32e10c22e5fd25129119,0xfd37f11fd3aafd128d0d0fd1282e292ef30fd3b42e0fd09cfd3b52e11e19191fd1281d0144544fd3b64e2fd3b74fd3b84e07fd2d24b04c444f7b4e2fd3854fd3,0xa744bf4e0fcb474b04b0474e376b0fd3b94e154e5fd3a34fd3964e17b1446f0f4c44b04e0fd3724e2fd3864fd3a844fcb4e0c54fd3ba4f194b74e0fd3bb4e1fd,0x3bc4e2fd3bdfd3befd3bffd3c0fd3c147fd3c24e0b04c5454b14da40424240fd3c3240fd3c40424fcbbffd3c5b145c5c54bfb704b3f19b3404e2fd1ca4fd27f4,0xfd2b444bf44fd3c6fd3c74fd372fd3ba4f194b74fd3c84fd3c94f3cbffd3ca44f3c4bf4fd3cb4fd3cc4f194b7bf4bf4bffd3cdfd3cefd3cffd3d0fd3d1b7f19f,0xd3d2f19b7fd3d3bffd3d44c54c5b74f19b7f194b7f19f19b776b4477476767446767676b473377fd3887fd3aa7bd7fd3ba3b07337b147fd36d7fd3d543437667,0xb0fd3d6746436737b1d3b83b1b133be3b133b1636fd3d73b1436fd3d83e14fd36db143344fd3874fd3a94e13b043e243434343e243434fd3d9343fd3da3e1fd3,0xdb44fd3dc3b0fd3ddb03fd3de34b033b1b130323230326030623b165356c97b1d3303b33b3303e1636363637b13b16b1b43e173737c9373c97373e2c9bdbdc97,0x6673b0f0db03f1d76673b0b0336731163361fd39c61611fd3c63366fd3df3f1a6376671b161611b141b437b1776b06b16fd3e043434646fd3e166fd3e2fd3e36,0x6fd3e4fd3e5fd3e6fd3e7464fd3e8464e036f9a3c46b064b4b143344fd3894fd3ab4e16fd3e9b1fd3ea3f9a43e243b14fd252343433b1b13fd1293e0b143434f,0xd3eb343fd3ec33b133be3e1fd3ed44fd3eeb1fd3ef33b1b13f9afd3f0f9a3fd3f1b1fd3f233b1434f9a3e27e11fd38a717fd2bd11fd3bbfd3c77b1b16fd3f3b4,0xfd3f47b07b01b6717fd3f511b6fd3f6711771167b07b61e3b411fd3f71e2b0fd3f81f15fd3f91e5f151b011b4b47fd129171b4b41b01b6ba0bea2ad90020024b,0xef7ebea04a0fd3fabefd3fbfa055fd3c8330b3b30befd0624b14b13b6b634d94bee0d9be3bebed934e188fd3fcfd3fdbefd3fefd3ff4be4bfbebe7fd4006be6f,0xd4017c4b0b0c4fd402fd403a420fd4040abe20404b1b14bebe44be44fd40537be636be7c4beb0d3b0bec4f04110aa02002fd2c011fd3c9330b3b3031134be4d9,0xd9be334488fd406fd407fd408fd4094fd373de404d94d94049fd38b040fd3ac94bf4bf5b5454fd3bcbffd3ca7fd3d9c940f3db34b3b7044d94d944fd1cb4fd28,0x4e16fd3ebfd3f54fd3737fd3d94f3d4b74d9d94d9d94d9bf47d947d94f3dd94b7d9bffd40a44bfbf7fd40b66fd40c7b7f3dfd40df3db7fd40e7bf46bf4b74b7,0x47676a4244c7a4244c74e3be4be4e037be436f0f4c44b04e10c74a24a240c720024e1330b3404e13b6434be4be44d94e13bebe43bebe4f1f4b788fd40ffd4104,0xe024c7424c74e1be4be44d9d9bebe4bebe4b74f1f44fd374ce42fd38c545fd3ad24bf45454bffd3d5fd3dac945f1fc04c0b754fd1cc4fd2814e1fd3e0fd3ecfd,0x3f64fd374fd3d5fd3da4f1f4b7bf44bffd411fd412fd413fd414fd415fd416b7f1ffd417f1fb7fd418bfbf4bfbf4b74b74b7f1ff1fb7110aa02002711fd3cb33,0x77f080b3703141b434647be77be47437be7786877667fd419fd41a74647464e0367376764b4ba4033408fd38d484e17fd41bbe3fd0a743e283434343e0b133b1,0x3e183be8d934d9343be3bebe3e1848fd41c8fd41d33be83fd0a7fd41e83fd41f7fd42033f0f434fd0a73e2a4277b8a72040476fd421774f7e7e0676744644767,0x67607a2a70b820027c77fd3cc330b070673747fd37537be437be478687b0fd4227464367337b8d9b83b14033beb13b13be3bebe3be838fd4233be436fd4243e1,0x4fd375ba403be34d908fd38e484e13b043e0be33d983434343e283834d9343be3e1848fd4253b0fd42683fd42734b03110220422fd42855455fd3a32e0002bf1,0x1bffd3dbc90b3b304b14b1fd3ed11fd3db4be4bef20bffd40af20bf8844fd429bf87fd42a686f0f7c4fd42bb0d3b0fd42cc4f04bf44fd42988fd42dfd42ebfbf,0x401fd42f90fd39601494b1b144bebe4e0fd429bf7bb6fd4306bb7fd431c4b0b0c41102202002bfbf151fd3bdbffd3cdfd3dcc90b3b30fd3ee11fd3dcbfbffd4,0x1cfd425fd4294bf4bbbbfd432fd433bfbf11022042277f6840072e070fd39d0722711fd3ce770b0704b17fd43447fd37e7fd3e11fd36e1fd3767477fd43547d9,0x77fd411787876744fd4367e1b0d377c4f04fd437787fd4387b0fd4397bbfd43a77b07c4fd36efd376f57788787f66fd200f69708b18fd38ffd3900708fd3ae7b,0xb7fd3be7b07c478878fd43bb1fd43cfd43dfd43efd43f8b18fd1cdfd2538fd2d9bbbbfd33dc4b0b0c488befd440fd4418fd4428be8e17fd40b878fd41278788f,0xd438f6a8fd42abb8bbfd4438b0fd4448c4fd4458bb8bb8b0fd4468c4fd447c4b0b0c41102202002611fd3cf6e1fd4480b36061b41646466fd413664646fd4377,0x67e0fd449fd44afd44b6fd44c46466f6ac46b06e0fd44d4664466477644fd44e6e1b0d366c4f041102202002611fd3d0660b3606161b466fd414686887fd4386,0xfd44f7fd450fd451fd45266bbf7c6fa366fd453fd45486b18b1688be8be88fd438fd4558f0fbb8bbfd4568fa3fd4578f7cfd4586b4b468868fd39106086bb6fd,0x3bf6fa36f7c68868fd1ce686bb6fd33e6fa36f7c8e16fd40c868fd41568688bb8bb8fa3fd4598f7cfd45af7cbbfa3bb04017f4407024241b1fd45b714fd39f47,0x7476744fd45c77fd4557b07c4110220270e072fd3b4711fd3d1770b070fd3e21fd3f7177fd4167e1fd44f7b0fd45d7fd45efd36ffd377f00b00fd37c2b02f060,0xb02fd392fd3930fd39eb00fd3affd3b02fd3b5b0fccdf5b05fd3c0fd3d2b0fd3ddf0db0d3b00b00b0d3f06f38fd067f06fb6fd1cffd254fd282fd2dadfdffd33,0xffd3e5fd3f0fd3f8fd36ffd377b0fd3ddd3d3b0b0d3d3f06fd3fcf06fd406f06fd40ddff06fd40ffd417b0fd419fd41ef06b0fd426f06b0b0d3fd42ddfdffd43,0x2b0fd446fd449fd450fd459b0d3f04d3b0fd45fdffd460fd461b0d3b0b0dfb0d3b0e0d3c40f04f04c40f04f04c4f04c4f04c4f04c4f07d3e0c4b7c4b7c4f04f0,0x4c4f04f04fd370fd378ddf070fd37d2f932f070fd3832fd3940fd3a20fd3b12fd3b9fa1b75b75fd3c1fd3d3fd3d6fd3def1df07f39f93f07f64fd1d0fc2fd283,0xfd2dbb7b7fd340fd3e6fd3f1fd3f9fd370fd378fd3d6fd3def07fd3fdf07fd407f07fd40eb7b7fd410fd418f07fd41afd41ff07fd422fd427fd42eb7b7fd433f,0xd439fd447fd44afd451fd45afd45dfd462fd463b7fd464fd465b7117e1157147bf71b541577b1771b517bffd3d47e0b0754b11fd46641fd3b67fd3e7141fd379,0x747477bf47477fd467fd46877fd44bfd4527b0fd46276447b07c447f0f7f0f47b07b04fd379ce4e2fd399545fd3b247bfb5b5457b144bf5454fd3c245b04b054,0xe2fb84fd2844fd469b1fd46a4fd46b7b14e2b04b74fd4024fd40847be47be4bf4e0bf4b04b77fd42afd46cfd46dfd46e7bf44bfb7b0fd45fb0b7fd463f0fe07b,0x7b0b74b0466c9466446646fd46f6fd47077446b06c4116e11551611c5665c0656141b466bf4646fd43a66fd45efd460fd464f0f7f0f447b76f2266f0ffd4714,0x6b16b1446be6f0f46f0ff0f6f0ffd472f0ff0fbf6f0f6b74b4b44e2fd39a545fd3b34454d7445f224b754e2fd1d54fd2854e2f224b74fd4034fd4094bf4e0bf4,0xf224b7bf44bfb7f22fd461f22b7fd465b74b744b4b113b434b41e6b4b1b83b4b413b43e113434fd2dc313b13b1b13e113434fd473313fd47433ba33ba3e11e2f,0xd47533b113fd0aefd47613fd4771fd47833b1131fd0ae3e76313b1136fd4797b1b43b1b1b83e113737fd47a313fd47b7313e61e63313b0fd47c13fd47d1e2331,0x31b031b4b13173e6fd1083e1b1fd2e033b63e213e1f113310a32030a63cbb62030b633fd47efd47f331db3b6313e0fd480a3033b1a303e1fd481335ba303303e,0x4131313131a32030a320303e0f163e0f2a13313e41130a0a1120301313311303306e11f03616db11f03db6fd3ebfd3f51fd4736fd47a6c9fd47a6f036f031f11,0xf1161f11cbf11db6116601f11106f116fd0b3f116d2f111fd48211db1e391019101fd0b3fd4831d2fd4841e2dbfd485fd486151fb515dbb5d21d211defd473d2,0x1fd0b31d201b3fd0b3b3103e4b63136313b6a3233c7a3233c73e5cb33b63e113b633cbf11331b631303c7a3203c7a323e12030b63cb3344303303e2b631cbf11,0xf11313b6323c7323c73e113fc33dbdb313dbfd3e0fd3ecfd3f61fd4743fd47b3c9fd47b3e11e623532153fd0b5fd48713fd4881e2db353fd0bc1531d231cefd4,0x7431fd0b53353c03c0353e463131363633de3e363373e163e110a3203fd06aa2030b63cb33c763ba03303e4631313631363303e363363e163313a3233b1233b6,0xb63cb33cb63ba3e1136311fd3ed1e0c911363b61fd4821102021e521213523211531f1af16113f2a1e120201e501b3063316331e601013903011931f1a311fd3,0xee1e0c91e002021e120201e501b30136311fd3e11e071131fd48961f1131102021e7fd48a31f1af16113f2a1e120201e5f5701b0063316331e8fd48b31f1a311,0xfd3e21fd3f71171e002021e120201e701b001363e011b11e0b11131fd48c61f11311b6212331e7031f1af16113f2a1e03b123211fd0b6fd48d1e5fd475fd12a1,0xd012e4b1202e1b12e09119fd3e3fd3ef11fd475b1fd12ab1d0b1202e0bc202b82e492ef0052e092e0b42e002022b3c32e10c22e3b42e3fd0b6fd48e2e11e1919,0x1fd12a1d0163316331331e7231f1a3e011b11e0b11e0010b61e003013b11fd0b7fd48f1e501b30e1b10e020eb50e050e0b40e020eeb1551155fd3e411b10ea50,0xedb40e2fd4900e11e10e5fd0b2b9b6b91b9f541fd2ddfd2e111b9fd341fd3e5fd3f0fd3f81fd476b9fd47cb9f0dfd47cf16b9f1ab91b6b61fd0b2fd48311b6fd,0x487b611b6b601210b62fd0b2b6f1ab61e62fd48dfd48e101210fd48ffd490f16f2af161e2fd491151f4c15f161f1a11f00fd476f161f1a1f16f1610f1a01f163,0xe5f16e0313d2313f15303f2a303f2a3e113fc43fcefd2e2313fd342fd3e6fd3f1fd3f91fd4773fd47d3f1dfd47d13b63fd0b4fd484313fd488b6313303230321,0xe623032101e2fd492353f6d151ddfd47761fd2bd3131b111fd3e71e071631311711f051ef00ce31f1a31e7ced2151b0161db3131b11331b1b11e0b11631361fd,0x48511cb11cb1e7331e3531f1a31e03b113c51e0fd478d21fd0b81cbb1fd12bb11b1fc51dbb51b115b1b1db1b11b1b1fd3e8fd3f211fd478b1d2b1fd0b8d21fd4,0x81cb1cb01210cb2cbfd0b1dbfd48611fd0b1cbdbcb11cbd2fd0b8cbd2121012101e6fd0b8fd4911d2fd4921c5c51b51b41c515d201b3fd0b8b31011b41c51d21,0xd21d21fd0b814b4b44042424042fd39b040fd37f24bf45454bf7b1b140b0b34b3c404e2b14b14e16b1b44b47b14b04c44be4be4d94e0bf47be47be4b04c4bf44,0xbf7fd45566f6a7c4b0d3b0c4f047bf46f0f4c44b0476764414b41a244de4402b6424e13e04ccfd493443fd4944e83361e0ba4141144a1ba1a6ba4ba4ba1ba414,0x1144a1ba1a6ba4ba4bab2b2b6b64e0b4f7e4b4deb8121fd4951b4121b41fbd1b41fd4961b4b41b4ccb4ccfd4971ccb4b4fa4fd4984e11fd1d6414fd2e7114fd3,0x484b41b46fd499b44cc4fa41ba414fd49a114fd49b41ba16ba4ba4ba1e2fd49c11b411ccfd49d1fa4fd49e1fd49f11b41fa41cc1b41cc14b4d94b4def011b410,0x101fd4a01b41c71c71fd4a11b4b410c8b4b3c11b3b4b40fd4a24e11fd1d7414fd2e8114fd3494b41b46fd4a3b44c84fd0bf1b6414de114fd4a441b416fd0be4c,0x84c81e2fd4a511b411c8fd4a61fd0bffd4a71fd4a811b41fd0bf1c81b41c81]) c l7 n7
  have l8_4:=lSF2 rd8_4 1284 rx7 (dH rP 5153 16 [0x1fd36a01b6fd495110011b41001e021e301b3b31100141b141e2fd4a911ba41e1b61e5b41e5f571e0b41e0ccf0011d8dd110e2f910e2f760e22551155fd36a11,0xfd4aa0ef3050ec50e4b40e550e050e120e1b4f7a0e4c30e2c21511510e51fd36b112e01b6fd4a01101221e0b41e5d0fd4ab11fd03cfd4ac1b141141e1fd4ad11,0xba41e0b2b21e3b21f571b21b11e0ccf0011d8dd11b21b21b41e12e402f452e3fd25a29119fd36b11fd4aefd03cd0d0fd03c202e002e492ef0052e092e0b42e00,0x2022b3c32e10c22292e2b42e61e19191fd03c1d0114114fd496114fd4a11e3511c51e0b41e1fa5fd4af11c6fd4b041f7b1141ce41fd2e91e14141de1141fd49b,0x1e041ebce1e0b11d81cc1e2b44e11fd1da414bf151ce4b14fa211ce4411fd4b14fa54c61fd4b24140fd4b3b8121042fd4b4bc4ce114ce411cb4fa54c61210121,0x1fd4b511ce1e3fa5fd4b61c6fd4b71c5c51b51b41c515c601b3fa5b31011b41c51c61c61c61fa513e113636db313b16b1b41b13b13b1b13e113636f11313db6,0x313303230323e11e623032103f1af1613f2a1e2da353c51531d231b4b131b43303b33b3304b4d31b34b4fd493fd4971b44b4b3c11b41b31b31fd4ab1b41c01c0,0x1fd4af1b4e1ddc24e11fd1db414fd2ea114fd34a4b41b46fd4b8b44cc4dd1b6414fd4b9114fd4ba41b416fd4bb4cc4c81e2fd4bc11b411ccf001f00fd4bd1fd4,0xbe11b41f001cc1b41cc14b4f04104b4fd494fd4981b44b40fd4a21b410101fd4ac1b415151fd4b01b4e1ddc34e11fd1dc414fd2eb114fd34b4b41b46fd4bfb44,0xdd4d81b6414fd4c0114fd4c141b416fd4c24b64d81e2fd4c311b411ddfd4c41d8dd1fd4c511b41d81c61d81b4166fd3df7e063fd10d367f086fd4aa6fd4ae6bd,0x6fd4b13e06b0f0d663f1d11466416b11b111644d86cc676671b161611b147fd36d31b16b06b16fd4c64343fd4c766fd4c8fd4c9fd4cafd4cb46436f5236fd4cc,0xb1fd3ea4fd36db143fd49934fd4a34fd4a94fd4ad4e13f52fd4b843fd4bf3b1b133ba3ba33b1636fd4cd3b1436fd4ce3e2fd0cd3e0b143434fd2e3343b13e143,0x434fd4cf343fd4d03e1fd4d144fd4d23f52fd4d3f523fd4d434f5236b4fd4d5fd3f416b417b41e6b1b11b0b41b4b47e116717fd31d116fd4d67fd36db476761b,0x6717fd4d711b6fd4d87fd0cd11b477b07b61e6b0fd4d91f15fd4da1fd4db11b41f151b017171b6be0baa2ab60020021bab4baa01a0b6bafd4dcb655fd4b2330b,0x6b3e0b600bade4bafd10cba4b1bafd4ddfd2ecfd34cb633b64141e0debaa1ba1a4e1b2b2b6b6bafd4defd4df1ba1cebabab6fd4e01ba1b4bad8baccbafd4e1b6,0x1a21001001a21be01a2a10020021e13301b3b311001b1141ba1e3a1ba1a1ba1e0ccf0011d8dd1e0331e041e0aa11b2b21e14fd373d9104fd4e2defd4e31de4de,0xb8191010191fb515151ce1fd473f1110c8fd4b9b3c11b3c6fd4c00f344e11fd1dd414ce114ce4fd3731fd4736fd4cffd4d74c84c61dede41de4dece41de16de,0x4c8de4c8de1fd4e411ce11fd4e511fd4e611c8fd4e71c6fd4e81ce11ce1c61c81c61c811a244c714c74a24410c74a21a240c720024e13304b3c1440d54e11e04,0xba144ababa1a1ba4ba4ba4e533b61ba4144de1414a1ba1ababa4ba4bab2b2b6b644124fd4e9c7b51c74fd49b2bc4fd374bf121515121fd0bc15151ce1fd474db,0x15f15fd4bac0f2e1c0c6fd4c15f364e114ba14dedebaba11ba4ba4ba41fd1de414ce114ce4fd3741fd474fd4c6fd4d0fd4d84fd0cc4c61e2fd4ea11fd4eb11fd,0xccfd4ec1c6fd4ed1ce11ce1c61c61c61f1514b4be10abaa4b40b211b21e20abaa1b4bab83c8b413b43aa3b23434fd2ed313fd34d3baabaa3b1bafd4ee3e1b2a,0xbab2dea4dea1abaababa3a3ab21b21b2fd4efaabab23c8fd4f0b23fd4f11fd4f2aaba131c833a3a66f117706a2a60b820026c76cb3306b0c1660fd12c46641e0,0x6ba1ba11644ba6ba6e1cb47fd3753376ba4a1ba41b26b2b6e0cb46436c836fd4f3ba4fd375be40abaa4fd0be0b8b2b64b24e13c8fd4bb43fd4c2a3b1aba3abab,0xaabab2ab2fd4f4aba4a6fd4f5a3a33abaa3deb23434fd2ee343fd34e3e1b2ab2a4dea4aba3a3ab24b2fd4f63c8fd4f7b23fd4f834c831bf012e010b512211511,0x512e00021e051e0fd4b51101b3c011051b141e2fd4d111ba41b61fd4e411b2b21e1b21fd4f91b21b41e0ccf0011d8dd1e1b2b21e2001191191001bf012fd12d2,0x10020021e301b3b3110041b1141ba1e5b41e0fd4fad81cc1e2fd4d21e1fd4f61e87012e010f4111fd48b20021e301b0c3110f331b141e0fd36e1fd3761fd4c71,0x1ba1fd4fb41de1e0f31b21b21e7ccf0011d8dd11b21b41e4f3e1fd0d21fd36efd376fd4551b2fd49cb2f31fd4a51fd4fcfd4fdb21010b21e2fd0d2fd4bc1f3ef,0xd4c3f31b2b2f31b2fd4feb1fd4ffb2b1b2fd1dffd25bb2fd2e4fd2ef11fd343fd34ff3efd0d2fd0d2f3eb2b2bafd500fd501b2fd502b2bab2e1f31fd4e5b21b2,0xfd4eaf31b2f31b2b2b4b4b2fd4f91b21fd503b2fd0d2fd504b2f3efd505b21b21b2fd0d2fd506b2f3efd507f3e1fd0d21b21b4b4f7a10b2b16b4f6a1b2b4b26b,0x4b21b4010b2b41e2b4b41d8b4b26b4b1b2b16b4b2b2bab2bab2b2b4f57b2b41b21fd508b2b4b4b2d8b46b2b26b2fd1e06b26fd2f011fd344fd3506fd0d46d8b2,0xe16fd4e6b21b2fd4eb6b26b2b21b21b2fd0d4fd509b2d8fd50ad81fd0d41e0fd48a17012fd115210020021e301b0b3110041b1141ba1e6f57d81cc1e2fd4c81e,0x1b61e5fd36ffd377d310b6fd49d2fd11612c8fd4a60c1121010121f4c15151fd4b61fd476f161f00ccf000c310f00fd50bf00fd50cc8b6b6c81fd1e1fc61fd2e,0x5fd2f111fd345fd351fd36ffd3771fd476fd4c9fd4d3fd4d9f00ccccf001b6c81c8fd4e711b6fd4ecc81fd4f01b6fd4f7c8ccccc81e2fd50611fd5091dde01fd,0x50d11fd50e1f001cc1f00f001cc1f0010ddfd50fddfd5101ddd8dd0c2fd370fd378f0410b6fd49e2fd11712f27fd4a70f0a121010121f6d15151fd4b71fd477f,0x2ad8ddd8ddd8b6d8f27ddddf00d811c6d81dd1ddddf27b6b6f271fd1e2f981fd2e6fd2f211fd346fd352fd370fd3781fd477fd4cafd4d4fd4da1b6f271f27fd4,0xe811b6fd4edf271fd4f11b6fd4f81e2fd50711fd50a11fd51111fd51211711f05fd118117b51e3db1e5b0f17115f1841f7b11b11fd31d1141fd3791fd4cb1fd4,0xdb411ba11411cb1ebd81cc1e2b41c61fd0d514fd379bf14fd49f14fd4a81151511fd513db11515115fd0d5fd4be1c6fd4c55f184e11fd1e6414fd5141b11fd51,0x5b1fd5164ce114ce4fd0d54c61fd4e14141ba1cbba4ce114ce4fd0d54c61fd4f911fd5171e3fd0d5fd50d1c6fd5111b4b4c61fd0d51c61c61e0b4b4b5151b14b,0x4f0f14b414b4115151e0b45151b415b4b41b4b45f2f16b4b11b14b416ba1ba41b41e0fd5181b4ce1b41b44e11fb9414ce114ce4fd0d64c61b6414ce114ce4b64,0xb61e2fd0d6fd50e1c6fd512c61c613e1b13a23e003632363637be3ea73e077373e0737373737373e2fd51936606603b1b13006e02b1556e006b303363636e173,0x736fd51a3377fd51bfd51cfd51d6bd6766736b030e6b1020e2b15e16e10ef3050edfd51e0e850e050e0f5e0e020e75e10e566011622632263b1e0116e0fd3d7b,0x16b1663367337336bd6fd51f766736b0f0d663f1d3361616fd52077fd521fd5222e0b12e00202e202e352e092e002e0f302022b3c32e10c22e3b12e061196fd3,0xd711fd4cd66b16b12e292ef30fd5232e31e19191fd12e1d0166566fd4796e1b16b163b1b163bdb166fd3d8bd6b16633673376fd5246fd5253376673b063e06e2,0xc9fd526fd527776b56b16c5656062626062fd528060fd5292b1e06bf656c56c960f2db36b3bd06e2b16b16bdb16b1b16fd3d86fd4796fd4cefd4d666b16bd6fd,0x52a6fd52b6c9bd6f0bc96e2f2d6bdc9bdbdc9fd52c66fd52dbdf2dfd52ef2dbdfd52fc9fd53066bdf0fbde26f2d63303a2a300300233b13a03a033fd531353fd,0x52a3be03303e6b63f083e1f0833f0873f0bf0bfd53233fd533fd53433bdc937363e2a32030a320303e473bd3fd53536373e0f0d3e0f1d330aa03002313fd52b3,0xbe03303e013e0f08f083f0bf0bfd53636fd47af11707f087f0870796070697c965756c97fd3d9d9706b37b36076f086f0876f036f036f036f037fd3d96fd47a6,0xfd4cffd4d76f036f037f08f087f08f08f0bf08c97e2fd0d8f087bdf08c9fd537bdbdc9c97667bdfd0d8fd538fd0d8bdfd5397667bde17676a3233c7a3233c73e,0x4f0b3f0b3736373e40c73a23a230c73002343f0b3403303e4b6f0b3f0b33f0bf0833bdf0b3f0b3e2fd53a3323c7323c73e2f0b3f0bf0bf08c93f0b3f0b3e2fd4,0x7bdb32fd51a535fd52023c9bd535c9c9fd3d5fd3dabf353c03c035fd1a93fd25e3c93bd3fd3d5fd3da3fd47bfd4c6fd4d0fd4d83e1c9bdbdc9fd53bfd53cfd53,0xdfd53e3f32fd53ff323fd540c9bdc9bd3bdbd33f32f323e00aa03002313637be33d903303e013e2773373e17337fd5413733773e2a3233b8a320303e0b13e0fd,0x10d3e06363636373e303a2a30b83002363637be03303e2773e17b0311022032265535562e0002c911c9fd3dbbf0b3b306363fd3db1fd4d117373f40c9fd537c9,0xc9bdbdfd542c976673fd543b0f0db0fd5443f1dc9bdbdfd542fd545fd54603016906013963367337bdbdfd542c976673b0b031102202002c911c9fd3dcbf0b3b,0x30fd3dc1fd4d21c9c9fd542bdc9bdfd547fd54811022032277f5e30072e070fd51e0722711fd52c77fd4550b070737b167fd549371fd4c71737fd54a77f0837f,0xd53b767bd7fd54b7737b0f0d773f1dfd54c7e0b0fd54d1102202002fd31e116e2fd44d06b30616163636fd53c7373fd54c767e0fd54efd54ffd5506fd55166bd,0x6636b0366fd44863367337e06bd6fd5526636b0f0d663f1d1102202002fd31f116e0f6a06b3061616fd53d76fd5537fd554fd55503017f30070232713b1316fd,0x5567337767bd7fd557773b073110220270e072fd523711fd52d770b07071fd4c817fd53e77fd5537b0fd5587fd559b9fd47cf16b00fd5192b02f130b02fd51b0,0xb00fd5212b0fd320f105b05fd526fd52eb0fd3ddd3b0f0db00b00b0f0df13b9fd06ab9fd1aab9fc7b9fd2f3b9f10b9b0fd3ddb9fd47cfd4c9fd4d3fd4d9f0df0,0xdb0b0b9f0df13fd532f13fd536f13fd538f10f13fd53afd53fb0fd541f13b0f13b0b0f0dfd545f10f10fd547b0fd54efd554b0f0df1df0db0f10fd55ab0f0db0,0xb0f10b0e1303f1d303f1d3e5f0de03bd3bd3f1d3f1d3fd47df2a3032323032fd51c030fd52223fd321bd535fd527fd52ffd3d6fd3def043e1fd1ab3f993fd2f4,0x3bd3fd3d6fd3de3fd47dfd4cafd4d4fd4daf283f283f28fd5393bd3fd540f283f283fd546bdbdfd548fd54dfd54ffd555fd558fd55bbdfd55cbd117e1157137b,0x171b531577bf771b517c9fd53077bf7b075731b161fd55d371fd4cb1fd4db73737c97fd55efd55f7fd5507b0fd55b76773b073bd7e1b066bf633673376fd5606,0xfd56177663b063116e11551c5116e0f0f56c056161b46c96fd559fd55afd55c76bd7bd60e2323200320e1223b15535b1fd5623b1b1b43b1b1fd563003b33b30e,0x3232020e13b1353b13b1b1fd4dd300330e4f7f303bc03030e120202020e0fd56400fd565fd5665fd567505500b3b30e020e120e2fd1160e2fd5645e1fd3fcb6,0xb6fd5320ef1020020ed20e220e35fd5680e15d60e0fd5690e0fd56a0e75e10ef5120e5fd1170e2fd5655353fd3fd3b630ec20020e720e45fd56b0e15d40e0fd5,0x6c0e0fd56d005e102bc20fd07520025f4b5e2b15fd2f75e2fd354fd3fefd47efd4defd5330550050e05005b82200225005f372200225bc02bc0b520e122005b8,0x2250022005225b5002020e050050e05fd56e5e0c555005e0c355050c25fd56f5e0fd57055005e10e055002bc20fd0752002fd57155fd572fd3fffd47ffd4dffd,0x5340b3b300f370e0bc0f37202bc02bc0f3720e120f372b502020e0fd56800fd56bfd5735fd574505fd57550fd5760b3b3002bc20fd06320027f7eb6b1b6fd10c,0x7b1fd2f855fd3557fd400b6b6fd4e070b0b00e422bcbc00fd0be220f41202bc022bc0fd0be220e122002200202020020e1fd56900fd56c7fd56e5575b6fd5770,0xe2b0b37b30075b670550e0b07001b46b11b16f7e002e100220e1221c515151da0e2b3b31b30e02202002611fd3566fd40111b460b360e3f6e202bc0220220e12,0x2020020e1fd56a00fd56d1e10150e01b300f05b5fd11855fd566fa03fd5783fd402fd4e17171e00a12010a55117720502cb205e47fd56ea1051fd579a7055fd,0x56f151b5571175e1b65e0055055b65e0b633fd57a100a1a20250e0b62215c55a01a0b65fd57bb65e00550b6b5655fd567fd403b66151e055115e7fd570151b55,0xb6115e2b65d7d755]) c l7 n7
  have l8_5:=lSF2 rd8_5 1284 rx7 (dH rP 4691 22 [0x20eab1fd2fa393b1b13b130ef30fd57c0e050e1fd57dfd57e0e1b4fd57f0ef30bc0ef40fd5809fd58190ec9090e39119fd40511fd5350e4b80ef209bc0ef00b,0x80020e090e090eb90e81e10ed611fd35761160f7e0e2b10ecbc0ef811fd58211b410da0e250e220ef20b10fd10c0e3fd2fb11fd35871170ef30bc0ef3050e0fd,0x5830020ef601fd58411fd58510e620e020e620e020e020e020e2f0a0e220e19119fd40611fd5360ed20e920e220e11e10e8c10ef2020e020e620e020e020e020,0xe79313fd4073130e920e520e21e2fd5801fd1181511a12010a120101e4fd5821e0fd58411b0f17115f18fd2c0313fd4081e0710a0a11201021201e701b301e15,0x11a21001001a2133fd5860aa0210e01221e10b3101fd58116151e6b41e0fd58511c0f23115f2ffd4091e061ea510f37f37025522002fd40afd482fd4e4fd5370,0xb3b3005f3702bc00f3700f370f370f3700f3700f372b5b5252505fd58720fd5882020e0fd58900fd58a0b3b300f41f410299fd58b9fd58c29200291197fd40b1,0x1fd4e570b3b30e07f419fd58d009b82900f410092e0010700f4100f41299291525190e2b39b3c12b3090f34220220e0fd58e290e190091e101500170e6511561,0x160fd58f0e2fd5900e950ef80fd58e0ea151151050fd5910e250b50e290ea296fd592296fd593006f6e2900299291525190e2b39b3c12b3090f3406602002611,0x96fd40c11fd4e660b360e0f6e0092e0010600f6e00f6e220220290e1fd5940090091e1015001b30e1fd5950e0fd5960ec5b50e15fd5970090ed511571170e950,0xef40fd5940e31511510e6c1c109009d655d6fd40dfd483fd4e7fd538c100c100c100c1cac1d60c10c100c100c15fd58905d6090900d4c1d65d655c1005c1c100,0xc10f340f3400f0a0f0a00c1c105d405f340f340f340f0af0a09009d455d4fd40efd484fd4e8fd53900f0a00f0acdf0ad40f0a0f0a5fd58a05d409090d45d452c,0xb2620e4212b6a020e0a0020c70e222040030e420e020200c7a02005a020e220e35e000420e3a002c70e1a203040050a20a200c70e0405020e12fd1312fd11520,0xe421270e2220e520e02020e4200552e0ca2e0ca2e20e1220e02e0ca2e0ca220e12ca0ca2e10ca2002ca55cafd40fb6b6fd53ac100c10202020200cac1220050c,0xa220ca220ca0205022020202002d5ca5ca55005c100b6003cd003203030502020cd0d5205050b60d5323cd323cd322320e1220e0322cd322cd0cd32320cd2003,0xcd353fd4103b630202020200cdf0a320050cd320cd3220202020cd5cd52e6b52e0bc2e592e8fd5982fd5992e39119fd411fd41211fd4eafd53b5c0c052e352e0,0x92252e1c0f2e2e15f362e3fd59a2e71e1515151c012cb2cb20020e0212b62205025c7052020025115fd41311fd53c5fd59b05055fd59c0550202022fd59a2205,0x550050051511511505051501502e00150050505052e8fd59d2e0fd59e2e352e092252e1c0f2e2e15f362e792e99119fd414fd41511fd4ebfd53d5c0c052e7fd,0x59f2e31e1515151c01021c70522051fd5a0051fd5a1055051505152e0050505052fd1312fd13120020e0212b6052020025115fd41611fd53e05502020220522f,0xd59f005005151151015001502ca2ca2e1cac1c12ca2ca252ca2552d655d6fd417fd487fd4ecfd53ff2e55f2e252525255d4f2ed65d65e2f2e55f2e2cd525f365,0xf365f2ed65e2f365f362cd2cd2e1cdf0ad42cd2cd2552d455d4fd418fd488fd4edfd54025252525d45d4532230323230326030223b165356fd5a23b17b1b8b83,0x7b1d3303b33b330332323236363637b13b16b1b4fd4ee3e223bc2f0837f08373bc7f08373bc3e12f0b2fd5a326273fd0e6fd5a423fd5a576673f0bfd0e63367,0x3030100b8a0a20e1201010e1a20a00290e1fd41c1fd12d22fd5a30e020e02020e020e312210e430100b8a0a20e11010202f410e17172270e020e02020e020e31,0xe02210e42202e0b12fd0fc2e000291197fd41d11fd4ef70b3b30e02e0bc002e00022020209202202020e12e352e092e0b80e322b3c322020c2202020b4220e02,0x21e101b300170e120e020eb20e020e020e020ed511571170ec20ed20e41e10e62202002fd2fd11fd35afd419fd41e11fd4f0fd5412fd1162e2fd5a4c100c10,0x20200c1202200c1002e20e1202020202200220e02c11e12fd5a62e25c10010e0c10012c10e12203030e2c12010d5010f150032003fd13203302003fd2fe313f,0xd41afd41f31fd4f133fd11732323fd5a50020200f0a303200f0a003232e00202020220032001e12fd5a73232250e073137171171101b8a0a121171e07120201e,0xbc701701e771717172272fd1f7fd26227f4b1b11fd1337b1b5fcf11b5b57fd42011fd4f27d5f29f29d522bc2b5270b5b8221022bc7b522122b5bc7b5212bc727,0x2e010221022122121212f29fd5a62d5fd5a72e01b51b81015701b37b31011b41c51d51d5171713223323232236326fd301363b16b1fd42136b13b13e20323230,0x2230b1032b1fd5a835b153b16b1b8b83b16b1b430303b33b33023236f11363bc6363e22cb2fd5a9262fd5aa3fd0e7fd5ab23fd5accb66cb3cbfd0e7336fd0e73,0x20e520e225e16e10ef5020020ec20e820e020e020e020e75e10e52e0b12fd0fc220220200261196fd42311fd4f460b360e02e1002e352e090e12e0b80022b3,0xc322020c200200209202202020e1202022020fd5ad0020021e101b3001b306f4b6b16fd1336b162bc26b52fd1f9626c7b56b5fd35c6fd42466fd4f566f296d56,0xb50b82e0fb526022fd5ae0602e260656c56b860f29b36b3d502e16b522622b5bc62bc6b526262e0c722b5262fd5af2f29fd5b02d5fd5b1cbfd5b266c7fb5d5c7,0xd5c7d56f2960a00290e1a203060aa0e1206070e12fd5a92fd12d20e2212b50e320fd425fd4f602020e2200262620e221260020f6e0e1206e000302020e0a0a02,0xe3cb6cb00c720e3a002b80e1a2030600a2a00b80e0c70b6020e12fd5aa2fd11520e320fd5ad212fd5af0e3207b602020e22007b62e0fd5ab2e0fd1162e20e12,0xe252e0fd5b00e0220e12c102e00fd06a2002fd302cacafd35db0fd426b6b6fd4f7b0c100c10e2c12022002200c10c10e022020202002c1b0cab6b0c100cab000,0xb0003fd12c003203030e2c120cd0d50b60f15323fd5ac323fd117322320e1223225322fd5b10e13230f0a2003fd3033cd3fd422fd4273b6fd4f830e2f0a30320,0x3200f0a20202020fd5b3cdb6cd7cb7cb1e0571a7271b8a12070771b517cbfd5b27e0b075f05773637cb0a1201b8a7f0571712020cb7b0fd5b376770b070c77e,0x1b066c7633610b8a1a20200277660b0606e11e0551b6116e056c056e2b661616b6e076c77d563e1223532322553535b13b13e2232330323032553535f123f123,0xe22230325025252525355235e035e03055fd5b4fd5b535e0b4fd5b635303535305e1355335532e0402e1402250402240454545455b4455fd5b74055455042242,0x25422454e05464645452e1452425424242422425252525525e045454545e10e92b80ec2e10e1fd42911fd5420ef30202e10020ee2e4b12fd5b82e391197fd42a,0x11fd4f975b0b05202e0bc202b82e492ee92252022b3c32e10c22ed1e15151717162262552511561165fd5b915155b15e12e15521256212502210225252212122,0x1221221022102552551511511515101551512e051515015e010751b1751fd5ba702e11022101022101515152e07015751072272552511571175e12e175212572,0x1272722121221221255255151151515171712e45252e35115fd42b11fd5435e12eb5fd5872ef0052e052e05225c22252eb1e15151515105050e1252c30020200,0x105010502202e05252e00025115fd42c11fd544002200220e35fd588200220202e10e02e052e05005220020201e102202e05252e100525115fd42d11fd545500,0x5002200220e35fd5892002202020e12e00e02e052e05225d400522002052200251e15001500105050e1252d60520105010502202e05252e00025115fd42e11fd,0x546002200220e35fd58a200220202e10e02e052e05005220020201e10e133010e13993139b13130330e0323200120e132193515321fd5bb391b439003b33b30e,0x49303903030e110101010e090091e1015001b30e3492f0112090b8120e11212151519191b4191fd5bc00b3b31b30e044010e1149114941160b340e3910490106,0xe110101010e090091e1015001b30e1b10e0fd5bd0ea50090ed511571170ea50ef401e10e6660100161196fd43011b466fd5be19196b10b360e3910990106001,0x200620e110101001001200120e19009191191191512150150e21b30e01b3e00e0f4ffd13401001199b19fd5bf1991197fd43111fd4fa70b0b00e4729bc009b81,0x209109901070e112001200101010010e19009121515190e2b0b31b30019119101500170e190e090ea20e090e090ea90e15115fd43211fd5470ea50eb50e190e1,0x1e10ef3090e090ea20e090e090efb05115fd43311fd5480e650e750e11e12e0fd5c032e399fd43b7fd43cfd4fe7232fd5c122fd5c23020292e1fd5c0f4529292,0xfd5c332fd0e8fd5c4223fd5c520202fd5c62e19119fd5c77fd2001fd4fe1f5700b0b003e1223b132322b1fd307393b1e0fd434fd43d3b1b13b13e12323303230,0x32fd045fd58b393fd598fd0453fd0453e2223032b1029292fd5c82fd5c33fd0e8fd5c923fd5cab1fd5cb35953b1e0f68f693b1e0b430303b33b330fd5cc9fd5c,0xd939fd0e833fd0e8fd0e83]) c l7 n7
  have l8_6:=lSF2 rd8_6 1284 rx7 (dH rP 4485 115 [0x220220fd5c02b120029119fd5ce001fd4ff1f5770b0b002e0fd5c02e299fd43e7fd43ffd4ff72e0fd5cf22fd5d0292e14292fd5d122f49fd5d222fd135fd5d32,0x62e4402e14022fd1fd040224fd30645454fd5d4406b14b46f5e40f49b34b3fd1350422422fd1fd4224fd3084e0fd35f4fd37e646fd5494f494fd1352e14fd58c,0x242fd599424242422429262fd5d12f49fd5d52fd135fd5d6fd5d7464fd1354f494fd1356f4962e0fd5c12fd5cf2e791197fd44011fd5007f7db0b0f7d2e3b82e,0x92e0922fd5d82e1f3ffd5d92e1f7dfd5da2e7fd5db2e892e91e191b0171712fd1fefd2642bc22bcfd30999fd360fd435fd441fd489fd4fbfd501fd54af7df3f,0xf3ff7d2e29292fd5dc2fd5d82f3ffd5dd2f7dfd5debcfd5df292bcbc2fd0be2f7d2f3f2fd5e09fd5e19f7d9f3f9f7df3ff3ff7d0202e1bc0e29202202020e12e,0xfd5c22fd5d02e000291197fd44211fd50270b0b002e392e090e222b3c122020fd5e22020e0fd5e3220e120021e101b0001702e8b82e3b42eb61197fd43811b4,0x76b06f152e492ef00b42e31e191b0171712e0b12e0f63002e1002e352e090e222b3c322020c20220200261196f6a11b460b360e39202202020e12020220e1b40,0x20021e1015001b309fd306199b119e00b82e092bc102210102e210151c519501b39b310fd0e122fd0e1255291919fd361fd436fd44311fd503fd54b5c0c052e,0x1992129fd0e121252c02e012212152152592591fd5e41e09515151c0101010e3b401010e12fd5c3fd5d127117002fd5d80e220e120b42121020b30e522001e10,0xe6fd5e50e32b80ec2e10e151150e320e920e2202e250020ef20b10e0f760eb50e050020ed511571170ea50ef00b40e31511510e52e4fd5c42fd5d22e391197fd,0x44411fd5047c3b0b0c32e2fd5d92e0c12e492ef0092e0922b322f33c22e3fd5e62e71e191b0171710b00b00e12f332c30020200105010702202e0fd5c52fd5d3,0x2e000291197fd44511fd5057002e0fd5da002fd5e2220e2920220202e452e090e02020e0fd5e722001e12fd5c8622002fd43711fd54cfd5e800fd5e9002fd5dc,0xe620e52021210020fd5ea020b30e120200220e5fd5eb0e0fd5ec1e200120ea2e10e151150fd5ed0e720e920e6202e25020fd5ee0020efb02202fd5c662611fd,0x362711760060b06002fd5db0fd5e320fd58e202fd59a02020e521210e01fd5efb4fd5f00b0fd5e620fd5e71e200101502e00170e32202e0fd5c92fd5d52e100f,0xd26529119b0fd44611fd506b0c300c3002e0fd5dd002c1220e29202202020e12e352e090e022c3fd5f1209220e0fd5eb220e02f331e15001b00010d00d00e12f,0x332fd1360f3320105010d002202e0fd5ca2fd5d62e00029119fd439fd44711fd507fd54d002e0fd5de002f0a220e2920220202e452e090e02020e0fd5ec22001,0xe2fd5ccfd5d71711771171fd5e071b5102021e121211b52120101e0b51e0fd5e411511b0f17115f18201fd5f221201e701701e1711fd5f31fd5f402201152002,0x1e10b0101fd5cd61fd43a11b61fd5e161b51e8511c0f23115f2f1e7510e75115612660b10e3110e360e050e260e35e000460fd5f50e6424200420e1fd28624fd,0x30a45454fd5f64d36b4426b100b3b34b30e044040e1fd2864e26b44b4600b340e4fd58f404fd59b06060e15040fd5e8fd5ed06fd5f50e0fd5f700fd5f8fd5f9f,0xd5fa46fd5fb4045006b30e85115612660f350e31160e650e260e35e000560e7323200320e1623b155356fd5fc3b16b4326d3003b33b30e033060e13635363b16,0xb4300330e4fd590303fd59c03030e15050fd5e9060e0fd5fd00fd5fefd5ff565055006b302e10e2202e25020b80020e851150fd5f50ee20efd1b40e0b80e5511,0x571170ea50e91511510e6b40ef00fd2875115fd44911fd54e0fd5f70e2fd5fd0ec50ee50e3fd5eb0e7151151050e250e220ef225115fd44a11fd54f0fd5f80e2,0xfd5fe0e650ef00fd5ec0e4151151050e25020611fd31efd44b11fd550fd5f911fd5ff020211cb11cb711f0520201e251e7901501e1b41e451515151cbf5cfd13,0x7cb1551fd60011fd60151155fd5fa115e31551cb11cb55115e0115e2121121e3551551551b451955151e05115515155151516161616121511b421b45121511b4,0x5b515156e1155151155fd5fb115e3155155115e0115e21e2551551551515115e01515515150fd15efd138010015fd30a15155b151515fd364fd44c11fd551055,0xe4120052005fd59110055010cb0e1120012001001001010e050050e01b51512150015e0001151c5100150e01502e132626f632332e19292632fd0ecfd602223,0xfd6032e3696161b402202002611966f6a061b460b36062e16223223323232236326fd30e363b16b13b16b1b43e30323230223060326fd60435653b16b1d3306b,0x1b4f7a3b1303b33b33023236fd592363fd59d6363e22929262fd6053fd0ecfd60623fd607fd60866939fd0ec336fd0ec326b12e062e74292622f6bfd60922fd1,0x39fd60a2202202002611966f6a160060b3602e1696161b462e162e2402e14022fbc040224fd30d45454fd60b4d36b4406b140f6bb34b3fd139042e1422fbc422,0x4fd30f4e0fd36646b44b464f6b4fd1392e14fd593242fd59e424242422429262fd60c2f6bfd60d2fd139fd60efd60f464fd1394f6b4fd1396f6b602202e0b12f,0x452e000291197fd45511f5770b0b00e02e0bc002b8220e29202202020e12e352e090e222b3c322020c22020e0b4220e120021e101500170cb22cb25529fd30d1,0x9199b19119fd44efd45611fd508fd5525c0c052e190221022992129cb21252c02e01022102212212152152592592e01b5191015501b39b3101191c51515151c0,0x10e5511561160f350e2b10ea50ef40b40ea151151050e250e220ea2e0fd6022e0fd6092eb92e0922b322f4dc22e561196fd45711b466b36f152e292ef40b42e3,0x1e191b31b41b312e0fd6032e0fd60a002e1002e352e090e022f4dc30220200261196fd45811b460d060e39202202020e12020220e1b40020021e1015001d0020,0xfd5ea2fd6052fd60c0e12021210e020b30e21010e4101020e12002fd44f11fd5530e220e120200220e3fd6100e0fd6111e10e220fd5ee2e10e2202e250020e5f,0xd6120ef5051150ea20ef001b4fd0eafd5f02626022021210e1b0b420b401010e21012e00e2220611fd36771170b0600fd594202fd59f02020e11e1015001702e,0xfd6062e0fd60d002e1002e352e090e022f4dfd136022020fd2040229119fd450fd45911fd509fd554f4d00f4d00200209202202020e1220209220e1fd61002f,0x4d1e15001f4d00122fd13bfd5f12e0fd6072e0fd60e002e1002e352e090e1d00d00e2f4d20105010d0022020029119fd451fd45a11fd50afd5550e2920220202,0x2020220e1fd6111e2fd6081fd60f1f05171e151e3511b0f17115f18611fd31ffd452102021120201e701b301e1510e3101f760e4101010e71e10e51e420e210e,0x100110e2330010e13b1fd313313b1b1fd45b313b10330e0323200120e1321fd61335153b11f443b11b432003b33b30e4fd595303fd5a003030e110101010e0f,0xd61400fd6151e1015001b3001b10e010e710101fd5e50e410fd1150e51e121e0010b30e51e1010e0100110e24fd6162f01120fd6170b8120e1121fd31215151f,0xd618121b11b41f3000b3fd619b3c31b30fd61a0c200440010e114fd314114fd3694fd39f116fd5560b340e3fd596104fd5a101060e110101fd5e501fd6120e0f,0xd61b00fd61c1fd61d11fd61e1015001b300b6b601fd3125e11b110015115fd45c11fd5570550e05200120e35fd59710055010b60e1120e1120e012151c515005,0x515001001001010e050051fd61f1e0501500150e1fd6140e0fd61b0eb50e050020eafd1af0e15115b011b00ea50e950e4fd6100e01511510ef30fd6150e0fd61,0xc0eb50e050020efb05115fd45d11fd5580e650ebfd61115115171717171e001011b50102121e0b51e0fd61f117171711771170202117117201021fd62001e051,0xe501701e1fd13c1717175171fd61d7171155115b5b51512115515157517157f50fd13d7155171175115e2157171177511557575121512fd6211e3551551fd13c,0x571715151e091fd6221fd623022020021e1051051515151e65151fd45e11fd55911b611b61e051e3fd13c1e051511951fd13c1fd13c1b61b6121e021fd13c515,0x15e0151fd61e51511551151d71551515fd0a5b6b6fd0a515515115e2155155115e31e25515e0151caf86fd13eca1551b0fcc1fd6241fd625b0fd320d611d6b0f,0xd45f11fd50db0f1755f171551b001210b02cad611cad6b011b0ca55f29121012101e351155d4f171f4cd6155b0f1710501f1715d61f4c155f17151d6b0f17151,0xf171f4cf4cfd6261f4cf4cfd62710b6212ca0121f4c0fd628101f4c2fd6291f4cd61551f235010f23f23cab6b6ca1551d611d6fd460fd46111fd50efd55af235,0x5f231551cad611cad6ca11b6ca55b61e351155d4f231f4c1515fd0ab5151f23f23151f235f185f185d55cd5f17d6501f1810f18f185115e0115f18cdf87fd13f,0xcd1551fd62afa11fd62b1fd62cfd62dfd321d411d4fd462fd46311fd511fd55b1551cd01210fd62e2cdd411cdd4cd11fd5b3121012101e351151f6dd415515d4,0x1f6d1510f15f2f1f2f501f6df6dfd62f1f6df6dfd63010b6212cd0121010121f6dd415e0f2f5f2f5b65cd5f23d65115e0115f15cdb6b6cd1551d411d4fd464fd,0x46511fd512fd55c1551cdd411cdd4cd11b61e351151f6d1515fd0ac117e1157177b17bffd3d477c97b075fd6311fd63241fd2b974141fd51447477bf7fd633fd,0x6347fd6007b0fd62a76447b07b047747b0fd6311fd632131b11171fd4691fd46a11f1231311711f051edce1131fd0f131e7b51e0ce151b01d21]) c l7 n7
  have l8_7:=lSF2 rd8_7 1284 rx7 (dH rP 1089 123 [0x3e113b13b1db313b13b1e1fd46631b13b13e113f123f12db313db30323032f12313e21e223032101e13fd0f1fd62413fd62b1da353c5151e131d231b1b5b53b1,0x1b1b435303b33b33031fd0f131711f05fd118117b51e3b11e351e0ce11b01541fd2b91fd6351fd6361141fd46b11411cb1ebc61fd0f21e2c614fd2b9bf104fd6,0x372f01124fd6380b8121010121c515151da151b11b41b510fd0f2b31b3c604e11fd225414ce114ce4fd3b6116fd55d4fd0f24c61fd578414ce114ce41164fd0f,0x24c61e6fd0f2fd6251c6fd62c1e1c61c61c61fd0f21e07e1157177bf7c9fd53077bf7b075731b1fd6351fd63671fd5151fd51673737c97fd639fd63a7fd6017b,0xfd62d7c5773b073bd7e1b07313711771e071b51a121171e02121ea01131731e97171717cb7cb1e05717707cbfd5b277c77b075f05773cb37cb7a1271b57f051,0x12cb27cb7b0fd62e7b6773b073c77e1b01fd63bfd63c1711771171fd63d71b5172121e3011fd5e411511b0f17115f1811fd63e2121e67171e271fd63311fd639,0xfd63f11fd640fd46c151010cb11711f0511fd63e10101e551e321101501e851e055151510e551150fd6410e2b1fd46711fd55e0ec50ee50e5fd5f20e850e221e,0x10e2b50e020eb1fd6421fd6431f05171e101e451e0b511b0f17115f18fd63411fd63afd46d1cb1cb212112121e0fd6441e3fd6211e351c01e2512e0b12e0fd64,0x5202e202e302e092e102e1b5b52022b3c32e10c22e59119fd468fd46e11fd517fd55f5c0c052e492ee92e4fd6202e31e1515151c0171717171e2211fd61f1197,0x17171177101071e001011fd6441e501701e1713c5c533b13fd140363636c9363b16b13b16b1b43e30323230623060326c935653b16b1d3356b1b4b53b1303b33,0xb33063636c9363c96363e2c9bdbdc9fd5f366fd6223fd0ebfd626fd0eb3fd62fc966bd3bdbd336fd0eb34c5c54042424042fd646040fd64724bf45454bf4d36b,0x4456b140f2cb34b3b7044fac4fd14144fd2274fd28a4bf4e0bf46b44b464f2c4b74fd57a4fd5864bf4e0bf46464f2c4b7bf44bffd5f466fd623b7f2cfd627f2c,0xb7fd630da464b74b74b76f2c60e6fd28b0fd6480e2b15115fd46f11fd5600ef5050e950e5b40e2fd6280e250e020e020e0b40e71e10e52e4b12fd6492e1fd228,0x2e09119fd470fd47211fd518fd5615c0c05202e0bc202b82e692ef0002e092e1b4b52e102022b3c32e10c22e292e0b42e4fd0f3fd6292e11e1515151c01]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 l8_7)))
  have n8:464=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 464 rx8 (dH rP 2840 120 [0xb8f01b82f01b1b8b1b8b82b1f422f24b1b5b1f38b1f39b1fd0f7b1c1b12f01f0122bc2f022b8f022b82bcb8f022b82bcb82bcb8f0222f802bc2fa72bcbcf812b,0x5e02bcbcfa82bcbcfd14e2bcfd0f7c22c3c1c32c22b52f4e2f6f2f832c1fa92fd0f7f3af59b5f5bb5fd0f7b5c1b5fd0f7c1c1fd0f7f43f70f842b82faaf01f01,0x2f012fabb8f022f4ff852f5c9b52b59fd15e2f5df50f862f87fd163fac2c2f58fd165c3f1b2c3c2f5ec2f1eb822b8fd167fadfd169f43f702f4ffd16a99faefd,0x16cfd16dfaff5fc2f58f58c22e1b8f44292fb0b82b82b82b8229292fd1722f712f58fb12c2f72f459fd1779c29f589c2f58f58c20b1fd0ff0fd167fadfd1690f,0x30b1f88b1f85f88f73f5155b1f60f74b1f35b10b3b30e3b80bc0b80bc0f6150f47f620f750fd1830e2f84f305050f630fd1850e0fd18600f765fd1880b55b50f,0x89fd18afb3fd18cfd18d0f8afd18ffd190fd191fd1920f8b0c20c30c30c2fd1945fd195505500b3b30f43f70fd1960b80f010f010b80f30fd1970f8c5b50b55f,0xd1990fd19afd19bfd19c0f8df8efb40c20c30c30c20f42fd0fc0f43f700f30f77fd1a1f8ffd1a3fb655f64f90f91fd1a8fd1a9fd1aa0b3b30e3fd1ab50fd1acf,0x940fd1ae0fd1af0e15050fd1b00fd1b10e0fd1b200fd1b3fd1b45fd1b5505500b3b30b1f88fd1972b82bc2bc2b82f4ffd1962fd1b69b52b59fd1b72fd1b8fd1b,0x9fd1ba2fd1bbfd1bcfd1bd2c2f6cfd1bec3f1b2c3f4afd1bfc2f1ef7f22b12f4fb1f88f77fd1a1f8ffd1c099b1fd1c1b1fb7b1f4ab1f6cb12e1f7ffd1c3292fd,0x1c4f7f2f7f2f4a2f6c229292fd1c52fd1c62f6cf782f4afd1c8fd1c99fd1ca9f4a9f6c9f4af6cf6cf4ab5e1b8fd1cbf01f4bf01b5b8fd1ccf5cfd1cdfd1cefd1,0xcff8cfd1d0fd1d1cff66cffd1d3fb8fd1d5fd1d6fd1d7dafd1d8fd1d9f0cc2f09c3f09c3f0cc2b5f24f4bb5fd16af73f51fd1a3fb6fd1c0b5cfb5e0cff66fd1d,0xafd1dbfd1dcfd1ddfd1defd1dff0cf0cf09f09f0cf0cb5fd1e0b5fd1e1b5cfb5e0cfb5fd1e2b5fd1e3b5f09b5f0ccfb5b5cffd1e4fd1e5fd1e6fb9f0cf09fd1e,0x8f09f0cfd1e9cfb5cfb5f0cb5f09b5f0cf09f09f0cb1b5b5b1b8fd1eabcb1bcb5b8b1fd1b6fd1ebfd1ecb1f89fd1edfbacff66cfb1f79fbbfd1f1b1dafd1f2fd,0x1f3b1c2f1cc3b1c3f21c2b5b1fd103b1faeb1f60f64f90b1cff66b1b5b5cfb5fd1f4b1fd1f5fd1f6fd1f7b1f21f21b1f1cb1f21b5fd1f8b5fd1f9b5cfb5e0cfb,0x5fd1fab5fd1fbb5f1cb5f21cfb5b5cffd1fcfd1fdfd1fefd1fff21f1cfd200f1cf21fd201cfb5cfb5f21b5f1cb5f21f1cf1cf21fbcfd203fd204d9b8fd205f01,0xf7ef01d9b8fd206f5dfd207fd208fd209fd19afd20afd20bfd20cfb8bfb5bfb5fd20dfd20ef96fd210fd211f04c2d3c3d3c3f04c2d9f38f7ed9fd16cf74f91fd,0x1c1fd1dabfbffd1f4f97fd213f7afbcfd203f96fd210f04d3d3f04d9fd215d9fd216d9fd217bfd9fd218fd219d9fd21afd21bd9fd21cfd21df04d3d3f04f68bf,0xbff69fd220fd221fd222fd223fd224fd225f04d3fd226d3f04fd227fd228fd229bffd22afd22bbff04d3d3f04f04d3d3f04f11b1fd108b1fd16db1fd1a8b1fd1,0xdbfd1dcb1dbb1fd1f5f97fd213f7ab4fbfb1fc0b1fd211fc0f2ab1f16b1f11fd22ef11fd22ff11fd230dbf11fd231fd232f11b4b4fd233f11b8b1bcb1b8fd234,0xbcf11f16f11f2afd235dbdbfd236fd237b4b4fd238fd239fd23ab1f8ab1fd1bbfd23bfd23cf2af16fd23df16f2afd23efd23fb4b4dbfd240fd241b1b5b1dadbb,0x5f2af16f16f2ab4fd204fbff2ab4f16b4f2ac2b1c3f16c3b1c2fbcfd203fd242b4b8fd243fd244f01f01b4f01defd245b8f02b4f87fd246fd247b4f8dfd248fd,0x249b4daceb5b4b5fd24afd24bb4fbffd24cb4c2f00fc1c3f1bb4c3ddfd24ec2f1edef39fd10cdefaff35fd1a9fb7fd1ddfd1dececefd1f6fd1f7fbcfd203b4fb,0xffd24ffd250fd251ddf00f00dddefd252defd253defd254cedefc2fc3deb4f54b4fc4fc5ddf00f00ddfd25acecefd25bfc6f98b4b4fd25efc7ddf00f99f00ddf,0xd261fd262fd263b4b4fd264ceddf00f00ddddb4f00b4b1fc0fd24cb1b8fd265bcb1bcf08b8b1fd1b8fd266fd267b1f8bfd268fd269b1f79c9b5b1b5fd26afd26,0xbf96fd210fd242b1c2f0dc3b1c3f1dc2f08b1fd10db1f5fb1fd1aab1fd1dfb1c9b1f96fd210b1fc0fd24ffd250fd251f1db1f0db1f08fd26cf08fd26df08fd26,0xec9c9fd26ffd270f08fd271f08fd272f08f0df08f1dfd273c9c9fd274fd275fd276fd277fd278f1df0dfd279f0df1dfd27afd27bc9fc8c9f1dc9f0dc9f1df0df,0xdf1d02bc20fd0ff2002bcf010bc0f01bcfd27dfd1e055fd1f8fd215fd22efd252fd26c0b3b300b8f020b80bc0bcbc0f02202bc02bc0f0220e2b8b820b52b502,0x20e0fd27e00fd27f5bcfd280fd2810b55bcb5cf0bcbcfd2820bcbcfd2830bc0c20c30c30c2fd2845fd285505500b3b302f010fd2862bc0f010bcbc0b8b82bc0,0xb52b50fd2872bc0fd2882bc0fd2890c20bcc3f1b0c30bcc2f1e02202002fd1e199fd1f9fd216fd22ffd253fd26d0b3b300b80bc0b8f020f02202bc02020e120b,0x52b502020e0fd28a00fd28bfd28c9fd28d90b3b300b3b30b8f02f02b8f44f61fd1abfd1c3cfb5b5cffd217fd230fd254fd26ef34c1c1f34b8f02f02b8f02f02b,0x5f02cfb8f02b8f02b8c1f02b8c1f02cffd28eb5b5cfcffd28ffd290fd291fd292f34c1fd293c1f34fd294cfb5cfb5f34b5c1b5f34c1c1f342f01c7b52bcc7b52,0xb5b52bc2b52bc2b5c7b8b82bcc7b52bcc7b52c2c7c32c3c7c2c7b52bc2bcc7b52f47fd1ac2b5c7c7b5fd218fd231fc2fd26fd5c1c1d52b52bc2b52bcc7b8b5f0,0x22b5c7b8b5c7b52bcc7b52bcc7b52bcc7b52bc2c72b52fd2952fd2962c1fd2972d5fd298b5c7b5c7d5c7d5c7d5c1c1d5bcb5bcb5bcb5bcb5b5f02f02bcb5bcb5,0xbcb5bcb5fb0f62f94fd1c4cfb5b5cffd219fd232fc3fd270f36f2ef2ef36cfb5b5cffd299fd29afd29bfd29cf36f2efd29df2ef36fd29ecfb5cfb5f36b5f2eb5,0xf36f2ef2ef36b822b82f75fd1ae2fd1e2b5b5fd1fafd21afd21bb4b4f54fd271bcf012bc2f01bcfd29ffd132c1c1fd13222bc2f022b8f022b82bcb8b8f02b8b8,0x2bc2bcbcb82b822b52fd2a02b42fd2a12fd2a22bc2bc2fd2a32c1fd2a42fd132fd2a5fd2a6b4b4b5bcfd2a72b52bcb5b5fd132b5c1b5b8e0fd132b4c1b4bcc22,0xc3c1c32c22f01bcfd2a82bcbcf012bcbc2bc2fd2a92bc2fd2aa2bcb5b52b5bcfd2abb8e02c2c1c32c3bcc2b82bc2b8fd10d2fd183fd1af2fd1e3b5b5fd1fbfd2,0x1cfd21dfd233fc4fc5fd272fd12cc1c1fd12c2e1b8f022b82bcb8b82bcb8b8fd0beb82b822b52fd2ac2f9b2f9c2c1f552fd12cf56f9db5f9eb5fd12cb5c1b5fd,0x12cc1c1fd12cb522b52f5c5fc95fd2b42fd1b62552cf55cff68fd235fd25afd2735c0c052b82bc2b82bc2e1b5f37cffd28e25f372cfb52b5252c022b5b55fcac,0xf2f9f5fd2b72da5fd2b82c25fd2b9c3f1b2c35fd2bac2f1e5cfb52b55fca252525fd2bb25fcbcf5cf5e3c0c050f8c9fd2bd0f899f7b0b80bc0bc0b80b5b55fca,0xcf0fa09fd2c00da9fcc0c20c30c30c20f4efd12d09009cf55cff69fd236fd25bfd2740b3b30e3cf50b5cf0fd2a00fd2ac0e15fca0b55cfb59090e0fa100fd2c3,0xcf5cf505500b3b30f4122f412f5dfd2c4fd2c5fd2c6fd2c72fd1b82f63fd1b02fd1e499fd1fcfd220fd221fd237fc6f98fd275f33c3c3f332b82bcfd2c8fd2c9,0x2b8fd2caf022bc2e1f41fd28f292fd299f412f412f332c322fa2fd2cc2f9f9b52b59fd2cdfcdfd2cffd2d02c2c3fd2d1c3f1b2c3f33fd2d2c2f1e2929fd2d3fd,0x2d4fd2d52fa2fcdfd2cf2c3fd2d62f33fd2d7fd2d89fd2d99f339c39f33c3c3f330f6ffd1140fd17200fd1c5fd1e555fd1fdfd222b4b4fd276fd2dafd2db0f8a,0xf8dfd2dcfd2dd0b3b30e3fd29050fd295fd29a0b40f9b0b80bc0b80bc0e15050fd2d3fd2d4fd2d5b4fce0fd2df0fd2d0fd2df00fd2e000fd2e1fd2e2fd2e35b,0x4fd2e455fd2e50b50da5b50550b4fd2ccfce0b3b300c20c30c30c22f87fd2e6fd2e72fd1bbfd2e8fd2e92b82bc2bc2b82fa2fd2ea2da9b52b59fd2ebb4fcefd2,0xec2c2f4dfd2edc3f1b2c3fd13bfd2eec2f1ef6e22f6e2fd185fd1b12fd1e699fd1fefd223fd224b4b4fd25efd277fd13bf4df4dfd13b2e1f6efd291292fd29bf,0x6e2b42f6e2f6e229292fa2b4fcefd2effd2f0fd2f12f4dfd2f22fd13bfd2f3fd2f49b49fd13b9f4d9fd13bb4f4db40fd19afd2f5fd2f60f8bfd2f7fd2f80b80b,0xc0bc0b80fd2dffd2ec0fa05b50b55fd2f9fcdfd2cffd2ea0c20c30c30c20f83fd1150f7100fd1c6fb955fd1fffd225fd238fc7fd2780b3b30e3fd29250fd296f,0xd29c0fd2a10f9c0e15050fcdfd2cf0fd2dffd2effd2f0fd2f100fd2fa00fd2fbfd2fcfd2fd5fd2fefcf505500b3b30c1fa9fd116c1fb1fd186fd1b2f78fd1e8d,0x6d6fd200fd226fd23df99fd279f1bc3c3f1bc1fd27ec1fd28ac1fd293d6c1fd297fd29dc1fd2a4c1f55c1c3c3c1fd2bbd6d6fa1fd2d6fd2e0fd2f2fd2faf1bf1,0xef1bfd300d6fd301d6f1bc3c3d6f1bc3c3f1bc2f1ec2f1ec2f1ec2f0af1be0c2d4c2f1ec2f1ec2f1ef0af3afd117f0af72f76fd1b3fd1c8fd1e9d4d4fd201fd2,0x27fd23efd261fd27af0afd27ff0afd28bf0afd294d4d4fd298fd29ef0afd2a5f0af56fcbd4d4fd2c3fd2d7fd2e1fd2f3fd2fbfd302d4fd303d4b5f59fd118b5f,0x45fd194fd1b4fd1c9fd304fb8fd305fd306fd307fd308fd309f79cfb5b5cffd228fd229fd23ffd262fd263fd27bf18f17f17f18b5fd284b5fd28cb5b8fd30abc,0xb5b8fd30bbcb5cfb5e0cfb5fd2a6b5f9db5f17b5f18fd30cf9ffd30dfd30efd30ffd310fd311fa0cfb5b5cffd2d8fd2e2fd2e3fd2f4fd2fcfd2fdf18f17fd300,0xf17f18fd302dae0b5e0f18c2f17c3f17c3f18c2b5b5cfdadab5b5f18b5f17b5f18f18f17f17f18f18c5dadafd312c5dadafd313c5b8dabcc5bcb5b8c5dadafd3,0x14c5dadafd315dadacfb4b5b5c5c2dac3c5c3dac2b5f5bfd11bb5fd177fd195fd1b5fd1cacfb5b5cffd22afd22bb4b4fd264fc8f2ff23f23f2fb5fd285b5fd28,0xdb5cfb5e0cfb5b4b4f9eb5f23b5f2fcfb5b5cffd2d9b4fd2e4b4fd2fefcff2ff23fd301f23f2ffd303dadab4b5c5e0f2fb5f23b5f2ff2fb4f23b4f2f]) c l8 n8
  have n9:28=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 28 rx9 (dH rP 64 61 [0xf02f42f01f01f24f38f39f80fa7cfcff81fa8fd14ef4ef6ff1ef1bf1bf1ef02f83f02fa9f02f3acff02f59f5bf02f43f02f70f02f1bf02f1ef84cfcffaafabf4,0xff85f5cf1ef1bfd15ef1bf1ef5df50cff86cff1ef1bf1bf1ef1ef1bf1bf1e]) c l9 n9
  exact lSr2 rB l10

def T_raw:=12393644446345859312
def wit:Circuit:=⟨[⟨.not,[3]⟩,⟨.and,[1,3]⟩,⟨.and,[2,6]⟩,⟨.and,[0,4]⟩,⟨.or,[8,9]⟩,⟨.or,[7,2]⟩,⟨.or,[11,5]⟩,⟨.or,[0,7]⟩,⟨.and,[11,4]⟩,⟨.or,[13,14]⟩,⟨.not,[15]⟩,⟨.or,[10,16]⟩,⟨.and,[17,12]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=32) (p1:=33) (p2:=37) (p3:=45) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_129489__k13
theorem PEqualNP.Outside.V_meta_129489__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12393644446345859312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12393644446345859312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129489__k13.upper, PEqualNP.Outside.V_meta_129489__k13.lower⟩
