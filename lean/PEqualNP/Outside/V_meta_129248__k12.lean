import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129248__k12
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


def WD:=[[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xf0f00000f0f0,0xf0f00000f0f00000,0xf000f000f000f000,0xf000f000f000f0,0xa0a0a0a0a0a0a0a0,0x2222222222222222,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a,0x3333333300000000,2863311530],[0xc0c0c0c0c0c0c0c0,0x5050505050505050,0xffccffccffccffcc,0xeeeeeeeeeeeeeeee,0x8888888888888888,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xffffccccffffcccc,0xfcfcfcfcfcfcfcfc,0x2a2a2a2a2a2a2a2a,0xff000000ff00,0xffffffffaaaaaaaa,0xfafafafafafafafa,0xf0a0f0a0f0a0f0a0,0x3333333322222222,0xcc00cc00cc00cc00],[0x4444444444444444,0xaa00aa00aa00aa,0xffaaffaaffaaffaa,0xff000000ff0000,0xffffff00ffffff00,0x3333000033330000,0xcccccccc00000000,0xf000f000f000f00,0xf0c0f0c0f0c0f0c0,0xfff0fff0fff0fff0,0x5555555500000000,0xffffffffcccccccc,0xffffffffa0a0a0a0,0x22222222aaaaaaaa,0x5555000055550000,0x4c4c4c4c4c4c4c4c],[0xfcfcccccfcfccccc,0xaaaa0000aaaa0000,0xa0a0a0a0aaaaaaaa,0x5f5f5f5f00000000,0xfffffffff0f0f0f0,0xaaaaaaaa00000000,0xff00cc00ff00cc,0xcccc0000cccc0000,0xffffffffc0c0c0c0,0xf0f0f0f00000000,3435973836,0xa2a2a2a2a2a2a2a2,0xecececececececec,0x3300330033003300,0xf0f0c0c0f0f0c0c0,0xcccc0000cccc],[0xfc00fc00fc00fc,0xffffaaaaffffaaaa,0x3f3f3f3f00000000,4042322160,0xccc0ccc0ccc0ccc,0xaa22aa22aa22aa22,0xf0c0f0c0f0c0f0c,0xcc0ccc0ccc0ccc0c,0x30f030f030f030f0,0xaaa0aaa0aaa0aaa,0xf0f0f000f0f0f000,0xccccfcfcccccfcfc,0xffff00f0ffff00f0,0xa0a0f0f0a0a0f0f0,0xffaaff00ffaaff00,0xf0f0f0f000000000],[0xffffffffff00ff00,0xeaeaeaeaeaeaeaea,0xec00ec00ec00ec,0xffc0ffc0ffc0ffc0,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xe0e0e0e0e0e0e0e0,0xaa00aa00aa00aa00,0x3232323232323232,0xa0aaaaa0a0aaaaa,0xffaa0f0affaa0f0a,0xafafffffaaaaaaaa,0xddddccccddddcccc,0xf0f0f0f0a0a0a0a0,0xaaaafafaaaaafafa,0x30303030f0f0f0f0],[0xfafaaaaafafaaaaa,0xf0fffff00000000,0xaaaa0000aaaa,0x7070707070707070,0xb0b0b0b0b0b0b0b0,0x5f4c5f4c5f4c5f4c,0xff22ff22ff22ff22,0xffa0ffa0ffa0ffa0,0xff30ff30ff30ff30,0xdcdcdcdcdcdcdcdc,0x5f005f005f005f00,0xfa00fa00fa00fa,0xf500f500f500f500,0xf2f2f2f2f2f2f2f2,0xccc0ccc0ccc0ccc0,0xc0ccc0ccc0ccc0cc],[0xf0fcf0fcf0fcf0fc,0xd0d0d0d0d0d0d0d0,0x5454545454545454,0xff33ff00ff33ff00,0xffffc0c0ffffc0c0,0xeeeeaaaaeeeeaaaa,0xc0c0f0f0c0c0f0f0,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0x3333330033333300,0xf000f0f0f000f0f0,0xf0affaa0f0affaa,0xdd00dd00dd00dd00,0xf0a0f0a0f0a0f0a,0x22aa22aa22aa22aa,0xf8f8f8f8f8f8f8f8],[0xffff00ccffff00cc,0xf0a00000f0a00000,0xf0a00000f0a0,0x50f0f00050f0f0,0xf0a0f000f0a0f000,0xffffccccf0f0c0c0,0xffff0a0affff0a0a,0xffaa0000ffaa0000,0x3322332233223322,0xffff0f0faaaa0a0a,0xf0f00000fafaaaaa,0xf0f0aaaafafa,0xa0a0a0a0f0f0f0f0,0xccccccccc0c0c0c0,0xc0c0c0c0f0f0f0f0,0x3333f3f30000f0f0],[0xffffffff0000f0f0,0xccccccccfcfcfcfc,0x3333333300003030,0x3333333333003300,0xfffff0f0fffff0f0,0xaaaa0a0aaaaa0a0a,0x3333333330303030,0xc4c4c4c4c4c4c4c4,0xf5c4f5c4f5c4f5c4,0xa2a0a2a0a2a0a2a,0x22a222a222a222a2,0xff88ff88ff88ff88,0xcceecceecceeccee,0xcc44cc44cc44cc44,0x8a8a8a8a8a8a8a8a,0xaa88aa88aa88aa88],[0xcececececececece,0xff0cff0cff0cff0c,0xfcf0fcf0fcf0fcf0,0xf4f4f4f4f4f4f4f4,0xc8c8c8c8c8c8c8c8,0xa8a8a8a8a8a8a8a8,0xff00c000ff00c0,0xf000f030f000f030,0x3f3f00003f3f0000,0xf0000000f00000,0xf0000000f0,0xccffccccccffcccc,0x5500550055005500,0xfc00fc00fc00fc00,0xaeaeaeaeaeaeaeae,0xfcccfcccfcccfccc],[0xee00ee00ee00ee00,0xff220000ff22,0x20f020f020f020f0,0xf222f222f222f222,0x3030ff303030ff30,0xc0c0f0c0c0c0f0c0,0x2222aa222222aa22,0xc000c000c000c0,0xffff3030ffff3030,0xffcc0000ffcc,0xf030f030f030f030,0xc0f0c0f0c0f0c0f0,0xccccffccccccffcc,0xcccc00cccccc00cc,0xf0f000f0f0f000f0,0xb3b3b3b3a0a0a0a0],[0xf5f5c4c4f5f5c4c4,0x3b3b3b3b0a0a0a0a,0xfffffffff0a0f0a0,0xf5f0f5f00000000,0xf0f00050f0f00050,0xfaaaf000faaaf000,0xaafa00f0aafa00f0,0xf0f0a0a0ffffaaaa,0x5d5d0c0c5d5d0c0c,0x55555555cccccccc,0xaaaafafa0000f0f0,0x3f3f3f3f2a2a2a2a,0x33333333aaaaaaaa,0xc0c0c0c0d0d0d0d0,0xffffcccc55554444,0xff2aff2aff2aff2a],[0xd500d500d500d500,0xfcccf000fcccf000,0xccfc00f0ccfc00f0,0xffff0f0fcccc0c0c,0xcccccccc00c000c0,0x3333333300300030,0xffafffafaaaaaaaa,0xa000a0aaaaaaaa,0xa0a00000aaaaaaaa,0x2222323222223232,0xffaaff0affaaff0a,0xcccccccc0000c0c0,0xff00ff000000f0,0xffffa0a0ffffaaaa,0xfafa0000fafa0000,0xfafa0000fafa],[0xff0aff0aff0aff0a,0xf5f50000f5f50000,0xffaa0000ffaa,0xf050f050f050f050,0x5050f0f05050f0f0,0x3333222233332222,0xf0f0a0a0f0f0a0a0,0xf0f05050f0f05050,0x50505050f0f0f0f0,0xf0f0f0f050505050,0xddddddddcccccccc,0xfcfc0000fcfc0000,0xfcfc0000fcfc,0xffff0c0cffff0c0c,0xf3f30000f3f30000,0x2222aaaa2222aaaa],[0x3030f0f03030f0f0,0xaaaa2222aaaa2222,0xf0f03030f0f03030,0xf0f0f0f0c0c0c0c0,0xaaaaaaaa22222222,0xf0f0f0f030303030,0xaaa0aaa0aaa0aaa0,0x3330333033303330,0xfff00000fff00000,0xfff00000fff0,0xaafaaafaaafaaafa,0xff0f0000ff0f0000,0xffffffff00f000f0,0xff0fff0f00000000,0xc0ccccc0c0ccccc,0xaaaaa0a0aaaaa0a0],[0x3333303033333030,0xff00f000ff00f0,0xcccc0c0ccccc0c0c,0xa0a0aaaaa0a0aaaa,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xa0a0a0aaaaaaaaa,0xfcfcfcfccccccccc,0xaaaaaaaaa0a0a0a0,0xff00ff00f000f0,0xaaaaaaaa0a0a0a0a,0xafafafafaaaaaaaa,0xcfcfcfcfcccccccc,0xaaaaaa00aaaaaa00,0xaaaaaaaaaa00aa00,0xf0f0f0f0f000f000],[0xf0f00000f0f0000]]
def WP:=[[16,18,17,19,0,20,6,5,4,7,22,23,2,24,25,21],[3,26,27,28,29,30,31,32,33,36,34,35,37,38,40,41],[42,44,46,47,48,49,39,51,53,45,54,8,55,50,52,43],[56,57,58,61,62,63,64,65,66,67,69,70,71,73,68,74],[75,76,77,79,80,82,83,84,85,86,87,88,89,90,78,91],[93,94,81,59,95,96,97,98,99,100,101,102,103,104,105,106],[92,60,72,107,108,109,110,111,112,113,114,115,116,117,118,119],[120,121,122,123,124,125,126,127,129,130,131,132,133,134,135,137],[139,140,141,142,143,144,145,146,147,148,149,150,151,152,154,155],[156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171],[172,173,174,175,176,177,178,128,179,180,181,182,183,184,185,186],[136,187,138,188,189,190,191,192,193,194,195,196,197,198,199,200],[201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216],[217,218,219,220,221,153,222,223,224,225,226,227,228,229,230,231],[232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247],[248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263],[264,265,266,267,268,269,270,271,272,273,274]]
def s0T:=0x2e2e2e2e2e2e2e2e
def s0R:=[0,1,2]
def s0E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:List (List Nat):=[]
def s0d2:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 3:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s0C1 s0K1
  have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
  exact lSr2 s0B l2

def s1T:=0xacacacacacacacac
def s1R:=[0,1,2]
def s1E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:List (List Nat):=[]
def s1d2:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 3:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s1C1 s1K1
  have l2:=lSF2 s1d2 0 [] (dH s1P 0 0 []) c (LN0 true s1T 1)
  exact lSr2 s1B l2

def s2T:=0x2828282828282828
def s2R:=[0,1,2]
def s2E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 10 [819102194548]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 12 18 [0xbe124b7b1b6104b9b1]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 4:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s2C1 s2K1
  have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
  have n1:2=s2d1.length:=by decide +kernel
  have l2:=lSF2 s2d2 2 s2x1 (dH s2P 4 4 [257]) c l1 n1
  have n2:4=s2d2.length:=by decide +kernel
  have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2 n2
  exact lSr2 s2B l3

def s3T:=0xbcbcbcbcbcbcbcbc
def s3R:=[0,1,2]
def s3E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 9 [65230133796]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 10 17 [0xbe024c9b1b6b1bdb1]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s3C1 s3K1
  have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
  have n1:2=s3d1.length:=by decide +kernel
  have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1 n1
  have n2:4=s3d2.length:=by decide +kernel
  have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2 n2
  exact lSr2 s3B l3

def s4T:=0xe8e8e8e8e8e8e8e8
def s4R:=[0,1,2]
def s4E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:List (List Nat):=[]
def s4d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 4:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s4C1 s4K1
  have l3:=lSF2 s4d3 0 [] (dH s4P 0 0 []) c (LN0 true s4T 2)
  exact lSr2 s4B l3

def s5T:=0xace0ace0ace0ace0
def s5R:=[0,1,2,3]
def s5E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:=[(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false),(65280,3,[0,1,2],false)]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(2,[]),(1,[]),(3,[])]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,1,3,5,4,2,6,7]]
def s5d3:=mD WD WP 5 7 [252449332]
def s5x3:=t16 s5d3
def s5d4:=mD WD WP 13 17 [0xbd023410b2b5d1108]
def s5x4:=t16 s5d4
def s5d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 6:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zS 0 s5B s2B s2L (zS 2 s5B s3B s3L (zE 0 3 s5B s4B s4L (zS 8 s5B s1B s1L (zN))))
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [32,64,128,1024,2048,8192,32768] [1,2,4,8,16,256,512,4096,16384] s5C1 s5K1
  have l3:=lSF2 s5d3 0 [] (dH s5P 0 0 []) c (LN0 true s5T 2)
  have n3:1=s5d3.length:=by decide +kernel
  have l4:=lSF2 s5d4 1 s5x3 (dH s5P 7 8 [1966928]) c l3 n3
  have n4:3=s5d4.length:=by decide +kernel
  have l5:=lSF2 s5d5 3 s5x4 (dH s5P 19 21 [0xe630e121212212216447]) c l4 n4
  exact lSr2 s5B l5

def s6T:=0xaac0eec0aac0eec0
def s6R:=[0,1,2,3,4]
def s6E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,10,26)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:=[(4042264335,6,[0,1,3,2],false)]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[6,7,9,10,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,12,16,17,18,19,20,21,24,26,28,30])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0]]
def s6d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 6:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zE 2 4 s6B s5B s5L (zN)
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 1 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [64,128,512,1024,2048,8192,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,16,32,256,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824] s6C1 s6K1
  have l5:=lSF2 s6d5 0 [] (dH s6P 2 3 [233]) c (LN0 true s6T 4)
  exact lSr2 s6B l5

def s7T:=0x606060606060606
def s7R:=[0,1,2]
def s7E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:List SD:=[]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,1,2,3]]
def s7d1:=mD WD WP 6 10 [853680036900]
def s7x1:=t16 s7d1
def s7d2:=mD WD WP 16 20 [0x2c64b902412c34c2124]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 4:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zN
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s7C1 s7K1
  have l1:=lSF2 s7d1 0 [] (dH s7P 0 0 []) c (LN0 true s7T 0)
  have n1:2=s7d1.length:=by decide +kernel
  have l2:=lSF2 s7d2 2 s7x1 (dH s7P 4 4 [257]) c l1 n1
  have n2:4=s7d2.length:=by decide +kernel
  have l3:=lSF2 s7d3 4 s7x2 (dH s7P 4 4 [291]) c l2 n2
  exact lSr2 s7B l3

def s8T:=0x6e6e6e6e6e6e6e6e
def s8R:=[0,1,2]
def s8E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0,1,2,3]]
def s8d1:=mD WD WP 6 10 [134759777540]
def s8x1:=t16 s8d1
def s8d2:=mD WD WP 12 19 [0xb6104b9b11bcb5c21b5]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 4:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s8C1 s8K1
  have l1:=lSF2 s8d1 0 [] (dH s8P 0 0 []) c (LN0 true s8T 0)
  have n1:2=s8d1.length:=by decide +kernel
  have l2:=lSF2 s8d2 2 s8x1 (dH s8P 2 2 [1]) c l1 n1
  have n2:4=s8d2.length:=by decide +kernel
  have l3:=lSF2 s8d3 4 s8x2 (dH s8P 4 4 [291]) c l2 n2
  exact lSr2 s8B l3

def s9T:=0x1a1a1a1a1a1a1a1a
def s9R:=[0,1,2]
def s9E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,1,2,3]]
def s9d1:=mD WD WP 6 10 [133971254052]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 13 20 [0x1c024c91b51bcb5c11b5]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 4:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s9C1 s9K1
  have l1:=lSF2 s9d1 0 [] (dH s9P 0 0 []) c (LN0 true s9T 0)
  have n1:2=s9d1.length:=by decide +kernel
  have l2:=lSF2 s9d2 2 s9x1 (dH s9P 2 2 [1]) c l1 n1
  have n2:4=s9d2.length:=by decide +kernel
  have l3:=lSF2 s9d3 4 s9x2 (dH s9P 4 4 [291]) c l2 n2
  exact lSr2 s9B l3

def s10T:=0x26e026e026e026e
def s10R:=[0,1,2,3]
def s10E:=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(61680,4,[0,1,3],false),(255,4,[0,1,2],false),(43605,4,[1,2,0],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(2,[(2,0,2)]),(3,[(0,2,1)]),(2,[(2,1,2)]),(4,[]),(2,[(1,1,2)])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[0,1,2,3,12,13,15,17,10,14,16,21,6,22,18,5],[19,20,24,41,9,4,7,23,25,26,28,29,30,31,32,35],[11,46,8,27,33,34,36,37,38,39,40,42,43,44,45,47],[48,49]]
def s10d2:=mD WD WP 8 15 [0xf1cb7b64b7f3234]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 69 109 [0xb7da234b7b6f068b7dab68b7b63bf4b8b7b634cab8b724f1c108f1cb6104f321034b6f0db5cab8b90410f6134b810d54f621034f63028]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 208 27 [0xb7be02341023f644be123bf4b8be12341023f334b7b60234b7b607cab7028b7123bf4b8b7123410f068da1081023f344b610f0634dab6107b6103f344b6103bf,0x4b8b61034cab98b9103bf4b8b9103410f65271f6608cab81024c4102341023f1d4f67102341023f354f6810234b8102bf410d53710d534f0e103bf4f0d10234b,0x8b31024f1e1023410f1f81f0f08]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 41 58 [0xbe10234b7b1b6b1b6107b9b1ca10281bcb5c11b51023bf4b810234b3b1]
def s10x5:=t16 s10d5
def s10d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 7:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 1 s10B s4B s4L (zS 0 s10B s0B s0L (zS 4 s10B s7B s7L (zS 0 s10B s8B s8L (zE 0 3 s10B s9B s9L (zN)))))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,32,64,512] [1,16,128,256,1024,2048,4096,8192,16384,32768] s10C1 s10K1
  have l2:=lSF2 s10d2 0 [] (dH s10P 0 0 []) c (LN0 true s10T 1)
  have n2:2=s10d2.length:=by decide +kernel
  have l3:=lSF2 s10d3 2 s10x2 (dH s10P 4 4 [17733]) c l2 n2
  have n3:15=s10d3.length:=by decide +kernel
  have l4:=lSF2 s10d4 15 s10x3 (dH s10P 95 118 [0x12002242200596a37306a7103b3204ba101502b4b5029ba11b660b0ab1100bbb1b1b22bcb2032107b201101120b72b71bd11c7b71b02b90120be1]) c l3 n3
  have n4:38=s10d4.length:=by decide +kernel
  have l5:=lSF2 s10d5 38 s10x4 (dH s10P 227 47 [0x40e0122135830040e09640e012213a8340e17b30e0b5b6b0101b21bc001b713070e0120122112120201bd1be1c81b40e1b30e2b4bfc0b40202e50e5c10b1c2c3,0xb1308c98ca12210e0b50e0bbc130e03c410cb012121e0cc1321e12100cd121e0ce13121121219b6bfc2cf080c5c533b83e01d0d1212d223b8800d3331221b836,0xb0c0c33c4b9b93b83e0c6100d41d51d61e0212213c61e02]) c l4 n4
  have n5:11=s10d5.length:=by decide +kernel
  have l6:=lSF2 s10d6 11 s10x5 (dH s10P 26 31 [0x40509602a03070b322b53b6b0332b22]) c l5 n5
  exact lSr2 s10B l6

def s11T:=0xa72fa000a72fa
def s11R:=[0,1,2,3,4]
def s11E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(3342387,3,[0,2,4],false),(3284386755,7,[0,1,3,4],false)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[1,3,4,5,6,7,9,12,13,14,17,19],[0,2,8,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[1,0]]
def s11d6:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 7:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 0 s11B s0B s0L (zE 1 2 s11B s10B s10L (zN))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 2 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [2,8,16,32,64,128,512,4096,8192,16384,131072,524288] [1,4,256,1024,2048,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s11C1 s11K1
  have l6:=lSF2 s11d6 0 [] (dH s11P 37 43 [0x10e110e110e110e11010101e0010010010010e11010]) c (LN0 true s11T 5)
  exact lSr2 s11B l6

def s12T:=0x24e024e024e024e
def s12R:=[0,1,2,3]
def s12E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:=[(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[0,2,1,3]]
def s12d3:=mD WD WP 10 12 [0xb91034b81024]
def s12x3:=t16 s12d3
def s12d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 5:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zS 0 s12B s0B s0L (zS 0 s12B s0B s0L (zN))
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,64,512] [1,16,32,128,256,1024,2048,4096,8192,16384,32768] s12C1 s12K1
  have l3:=lSF2 s12d3 0 [] (dH s12P 0 0 []) c (LN0 true s12T 2)
  have n3:2=s12d3.length:=by decide +kernel
  have l4:=lSF2 s12d4 2 s12x3 (dH s12P 4 4 [291]) c l3 n3
  exact lSr2 s12B l4

def s13T:=0x2c2c2c2c2c2c2c2c
def s13R:=[0,1,2]
def s13E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:List SD:=[]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,1,2,3]]
def s13d1:=mD WD WP 6 10 [64966571556]
def s13x1:=t16 s13d1
def s13d2:=mD WD WP 11 18 [0xc024b70b5b6b1bdb1]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 4:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zN
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s13C1 s13K1
  have l1:=lSF2 s13d1 0 [] (dH s13P 0 0 []) c (LN0 true s13T 0)
  have n1:2=s13d1.length:=by decide +kernel
  have l2:=lSF2 s13d2 2 s13x1 (dH s13P 2 2 [1]) c l1 n1
  have n2:4=s13d2.length:=by decide +kernel
  have l3:=lSF2 s13d3 4 s13x2 (dH s13P 4 4 [291]) c l2 n2
  exact lSr2 s13B l3

def s14T:=0x38c038c038c038c
def s14R:=[0,1,2,3]
def s14E:=[(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(21845,4,[1,3,2],false),(43690,4,[1,2,3],false),(50115,4,[0,3,1],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(2,[]),(1,[(0,1,2)]),(0,[(1,2,1)]),(1,[(3,1,2)]),(0,[(3,2,1)])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,1,4,11,9,10,12,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s14d3:=mD WD WP 17 27 [0xf101034f0eb1b8f07124f0c1234]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 48 61 [0x1bc0234102c371c80271023bf4b810234f07b110b281023d64b310234d1b1]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 6:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 0 s14B s7B s7L (zS 1 s14B s9B s9L (zE 1 2 s14B s13B s13L (zN)))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff [4,8,128,256,512] [1,2,16,32,64,1024,2048,4096,8192,16384,32768] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  have n3:4=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 4 s14x3 (dH s14P 34 36 [0x178011024012501310310926a010110b0b1]) c l3 n3
  have n4:10=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 10 s14x4 (dH s14P 23 32 [0xe210e210010e0452236b2b3b4b5b6b7]) c l4 n4
  exact lSr2 s14B l5

def s15T:=0xac0fa000ac0fa
def s15R:=[0,1,2,3,4]
def s15E:=[(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,4,20)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(2290649224,3,[4,3,2],true),(2863289685,6,[1,2,3,0],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,3,4,5,6,7,14,15,17,19],[0,2,8,9,10,11,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[1,0]]
def s15d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 6:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 3 s15B s1B s1L (zE 0 4 s15B s14B s14L (zN))
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 2 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [2,8,16,32,64,128,16384,32768,131072,524288] [1,4,256,512,1024,2048,4096,8192,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s15C1 s15K1
  have l5:=lSF2 s15d5 0 [] (dH s15P 11 12 [17660922368224]) c (LN0 true s15T 4)
  exact lSr2 s15B l5

def s16T:=0x25a025a025a025a
def s16R:=[0,1,2,3]
def s16E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(43605,4,[2,1,0],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(1,[(0,2,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,1)])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0,1,2,11,9,10,12,3,4,5,6,7,8,13,14,15],[16,17,18]]
def s16d3:=mD WD WP 16 25 [0xf371024f38b1b9bd034f11028]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 46 60 [0xb610234102c67b91027bdb1f21b11023d2410b22341023d64b310234d1b1]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 6:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 2 s16B s7B s7L (zS 0 s16B s9B s9L (zE 0 3 s16B s9B s9L (zN)))
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,16,64,512] [1,4,32,128,256,1024,2048,4096,8192,16384,32768] s16C1 s16K1
  have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
  have n3:4=s16d3.length:=by decide +kernel
  have l4:=lSF2 s16d4 4 s16x3 (dH s16P 34 36 [0x124102510301310781026019a1001b0b110]) c l3 n3
  have n4:10=s16d4.length:=by decide +kernel
  have l5:=lSF2 s16d5 10 s16x4 (dH s16P 24 33 [0x10e14536b2b3220e110010e1b4b5b6b7]) c l4 n4
  exact lSr2 s16B l5

def s17T:=0x1ada1ada1ada1ada
def s17R:=[0,1,2,3]
def s17E:=[(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(255,4,[1,0,2],false),(65280,4,[0,1,2],false),(39321,4,[0,2,3],false),(52428,3,[0,2,3],false),(61680,3,[3,0,1],true)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2),(2,1,3)]),(1,[(0,1,2),(1,0,3)]),(0,[(0,1,0)]),(2,[]),(1,[]),(3,[]),(0,[(0,0,2)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(1,[(3,1,2)]),(4,[]),(0,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[4,5,2,6,3,7,10,0,12,13,14,11,1,8,9,15],[16,17]]
def s17d3:=mD WD WP 11 19 [0xc40234bcf1bb5c4bcb5]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 19 29 [0xbe10234b6b1bdb11bcb51bc8c11b5]
def s17x4:=t16 s17d4
def s17d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 6:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 0 s17B s3B s3L (zS 8 s17B s9B s9L (zE 0 1 s17B s8B s8L (zS 2 s17B s0B s0L (zS 4 s17B s1B s1L (zN)))))
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,64,128,512,2048,4096] [1,4,32,256,1024,8192,16384,32768] s17C1 s17K1
  have l3:=lSF2 s17d3 0 [] (dH s17P 3 4 [31511]) c (LN0 true s17T 2)
  have n3:3=s17d3.length:=by decide +kernel
  have l4:=lSF2 s17d4 3 s17x3 (dH s17P 22 24 [0x248201359a1135351311b2b3]) c l3 n3
  have n4:6=s17d4.length:=by decide +kernel
  have l5:=lSF2 s17d5 6 s17x4 (dH s17P 28 35 [0x8144966a2002b4b5161b62b00e022b00e02]) c l4 n4
  exact lSr2 s17B l5

def s18T:=0xbebebebebebebebe
def s18R:=[0,1,2]
def s18E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 10 [814975065188]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 15 20 [0x1c024c91b510c64bd104]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s18C1 s18K1
  have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
  have n1:2=s18d1.length:=by decide +kernel
  have l2:=lSF2 s18d2 2 s18x1 (dH s18P 4 4 [272]) c l1 n1
  have n2:4=s18d2.length:=by decide +kernel
  have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2 n2
  exact lSr2 s18B l3

def s19T:=0x6f606f606f606f6
def s19R:=[0,1,2,3]
def s19E:=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(65280,4,[0,1,2],false),(255,4,[2,0,1],false),(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(43690,3,[3,1,2],true),(52428,3,[3,0,2],true)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(1,1,0),(2,2,0)]),(1,[(2,1,0),(1,2,0)]),(0,[(2,0,2),(2,1,2)]),(1,[(2,1,0)]),(2,[]),(1,[(1,1,0)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(2,2,0)]),(3,[]),(1,[(1,2,0)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(4,[]),(5,[]),(1,[]),(0,[])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[4,5,7,10,18,19,6,20,21,9,11,14,12,15,0,1],[2,3,8,13,16,17]]
def s19d3:=mD WD WP 17 25 [0x2c6c334c22c68b92c38b9c228]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 17 21 [0x2c634b902812c38c2128]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 6:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zS 8 s19B s7B s7L (zS 0 s19B s18B s18L (zS 0 s19B s0B s0L (zS 0 s19B s0B s0L (zS 1 s19B s1B s1L (zS 2 s19B s1B s1L (zN))))))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 18 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,16,32,64,128,512,1024] [1,8,256,2048,4096,8192,16384,32768] s19C1 s19K1
  have l3:=lSF2 s19d3 0 [] (dH s19P 4 8 [3014964662]) c (LN0 true s19T 2)
  have n3:4=s19d3.length:=by decide +kernel
  have l4:=lSF2 s19d4 4 s19x3 (dH s19P 32 36 [0x450162621610780b74793ab1ab13a39589b8]) c l3 n3
  have n4:4=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 4 s19x4 (dH s19P 30 37 [0x1b0131b0415b002103b2738b202200b922ba0]) c l4 n4
  exact lSr2 s19B l5

def s20T:=0x8bf88bf88bf88bf8
def s20R:=[0,1,2,3]
def s20E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(50115,4,[0,1,3],false),(3855,3,[0,3,1],false),(65280,3,[2,1,0],true)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0)]),(1,[]),(0,[(0,1,2)]),(2,[]),(3,[]),(0,[(3,1,2)]),(0,[]),(4,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0,1,4,3,7,2,5,6,8,9,10,11]]
def s20d4:=mD WD WP 16 23 [0x102c3341c8027f071b5d1b1]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 6:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 0 s20B s9B s9L (zS 1 s20B s18B s18L (zE 1 2 s20B s3B s3L (zS 0 s20B s1B s1L (zS 8 s20B s0B s0L (zN)))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 8 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,64,128,256,512,2048,32768] [1,2,4,1024,4096,8192,16384] s20C1 s20K1
  have l4:=lSF2 s20d4 0 [] (dH s20P 10 10 [355602530]) c (LN0 true s20T 3)
  have n4:4=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 4 s20x4 (dH s20P 26 27 [0x71011010101012833944a242b0]) c l4 n4
  exact lSr2 s20B l5

def s21T:=0x25ace5a025ace5a
def s21R:=[0,1,2,3,4]
def s21E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,10,26)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(251662080,3,[0,1,4],false),(2852170240,3,[4,2,1],true),(21845,3,[1,2,3],false),(3435934515,6,[0,1,2,3],false),(13107,4,[0,3,2],false),(2857740885,6,[2,1,0,4],false),(3284386755,6,[0,3,1,4],false),(52428,4,[3,0,2],false),(3233857728,3,[4,0,3],true),(4294901760,6,[0,1,2,3],false),(202116108,3,[0,3,4],false),(2290649224,3,[4,2,3],true),(3435973836,6,[0,2,3,4],false),(65535,6,[1,3,0,2],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(2,0,2),(3,0,2)]),(4,[(1,0,1)]),(4,[(0,2,1)]),(5,[(0,1,2)]),(4,[(2,2,1)]),(3,[(0,2,3),(2,0,4)]),(6,[]),(3,[(0,0,2)]),(7,[]),(8,[]),(9,[]),(9,[(2,0,2)]),(10,[]),(3,[(0,0,3)]),(7,[(1,1,0)]),(4,[]),(11,[]),(9,[(0,1,3)]),(5,[]),(12,[]),(13,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[1,3,4,6,9,10,11,14,15,17,19,20,22,25],[0,2,5,7,8,12,13,16,18,21,23,24,26,27,28,29,30,31])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0,1,2,11,4,18,13,12,9,5,15,7,24,25,26,27],[28,29,21,6,19,30,22,3,8,10,14,16,17,20,31,32],[33,34,23]]
def s21d4:=mD WD WP 6 9 [7653505364]
def s21x4:=t16 s21d4
def s21d5:=mD WD WP 35 49 [0x102f39354b9bd07b91c8281c82d261c8b227b31c88f110237]
def s21x5:=t16 s21d5
def s21d6:=mD WD WP 50 66 [0xb6102354102c67b91027bdb1f21b11023d261c823610b2b51023d66b310236d1b1]
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 8:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 8 s21B s0B s0L (zS 9 s21B s1B s1L (zS 0 s21B s1B s1L (zE 1 4 s21B s16B s16L (zS 0 s21B s9B s9L (zE 0 3 s21B s17B s17L (zE 1 2 s21B s17B s17L (zS 2 s21B s18B s18L (zS 6 s21B s1B s1L (zS 16 s21B s16B s16L (zS 2 s21B s0B s0L (zS 3 s21B s1B s1L (zS 2 s21B s19B s19L (zS 0 s21B s20B s20L (zN))))))))))))))
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 24 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,16,64,512,1024,2048,16384,32768,131072,524288,1048576,4194304,33554432] [1,4,32,128,256,4096,8192,65536,262144,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s21C1 s21K1
  have l4:=lSF2 s21d4 0 [] (dH s21P 0 0 []) c (LN0 true s21T 3)
  have n4:1=s21d4.length:=by decide +kernel
  have l5:=lSF2 s21d5 1 s21x4 (dH s21P 64 79 [0xb11220e22bc0e0b10011400104040440e19910b80090909900100b00e11b001b00b0b0002bd0e1]) c l4 n4
  have n5:7=s21d5.length:=by decide +kernel
  have l6:=lSF2 s21d6 7 s21x5 (dH s21P 301 90 [0x208040e420210e22be0e11010e2411311772110012161e000232411200b12e10110b200b3727112bf0108040e46020010b200aa0e1212101201121211001e02,0xc01e0c10010e01040b40040500303b9b90e62300660415e0101b3010b401b841510554053e04544540b500b6005044505c20010b720ba0084090b500aa0e2602,0xe41100170e040800303770e823006600101008800450e366002301a0b00b600aa0e320104030e22070e0770e3]) c l5 n5
  have n6:11=s21d6.length:=by decide +kernel
  have l7:=lSF2 s21d7 11 s21x6 (dH s21P 45 62 [0x5335b1b2b3b4b5b6b7b7366353885ba353bb3bb3363c3c4c5c636633c76e03]) c l6 n6
  exact lSr2 s21B l7

def s22T:=0x6a6a6a6a6a6a6a6a
def s22R:=[0,1,2]
def s22E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:List SD:=[]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0,1,2,3,4]]
def s22d1:=mD WD WP 3 4 [7108]
def s22x1:=t16 s22d1
def s22d2:=mD WD WP 19 24 [0x1bc041bc241bc4c2104c1124]
def s22x2:=t16 s22d2
def s22d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 4:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zN
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s22C1 s22K1
  have l1:=lSF2 s22d1 0 [] (dH s22P 0 0 []) c (LN0 true s22T 0)
  have n1:1=s22d1.length:=by decide +kernel
  have l2:=lSF2 s22d2 1 s22x1 (dH s22P 2 2 [0]) c l1 n1
  have n2:5=s22d2.length:=by decide +kernel
  have l3:=lSF2 s22d3 5 s22x2 (dH s22P 5 5 [4660]) c l2 n2
  exact lSr2 s22B l3

def s23T:=0x3e3e3e3e3e3e3e3e
def s23R:=[0,1,2]
def s23E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:List SD:=[]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[0,1,2,3]]
def s23d1:=mD WD WP 6 10 [65402792228]
def s23x1:=t16 s23d1
def s23d2:=mD WD WP 15 20 [0xc024b70b502c64b9024]
def s23x2:=t16 s23d2
def s23d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 4:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zN
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s23C1 s23K1
  have l1:=lSF2 s23d1 0 [] (dH s23P 0 0 []) c (LN0 true s23T 0)
  have n1:2=s23d1.length:=by decide +kernel
  have l2:=lSF2 s23d2 2 s23x1 (dH s23P 2 2 [1]) c l1 n1
  have n2:4=s23d2.length:=by decide +kernel
  have l3:=lSF2 s23d3 4 s23x2 (dH s23P 4 4 [291]) c l2 n2
  exact lSr2 s23B l3

def s24T:=0x1e1e1e1e1e1e1e1e
def s24R:=[0,1,2]
def s24E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:List SD:=[]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0,1,2,3,4]]
def s24d1:=mD WD WP 3 4 [49188]
def s24x1:=t16 s24d1
def s24d2:=mD WD WP 13 20 [0x1c0240b1b1b70b1c91b5]
def s24x2:=t16 s24d2
def s24d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 4:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zN
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s24C1 s24K1
  have l1:=lSF2 s24d1 0 [] (dH s24P 0 0 []) c (LN0 true s24T 0)
  have n1:1=s24d1.length:=by decide +kernel
  have l2:=lSF2 s24d2 1 s24x1 (dH s24P 2 2 [0]) c l1 n1
  have n2:5=s24d2.length:=by decide +kernel
  have l3:=lSF2 s24d3 5 s24x2 (dH s24P 5 5 [4660]) c l2 n2
  exact lSr2 s24B l3

def s25T:=0x1efa1efa1efa1efa
def s25R:=[0,1,2,3]
def s25E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0,1,3,2]]
def s25d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 6:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 0 s25B s22B s22L (zS 0 s25B s8B s8L (zS 2 s25B s23B s23L (zS 8 s25B s24B s24L (zN))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 4 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,512,1024,2048,4096] [1,4,256,8192,16384,32768] s25C1 s25K1
  have l5:=lSF2 s25d5 0 [] (dH s25P 7 10 [63114195681]) c (LN0 true s25T 4)
  exact lSr2 s25B l5

def s26T:=0x7b807b807b807b8
def s26R:=[0,1,2,3]
def s26E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(43690,4,[1,2,3],false),(3855,4,[3,0,1],false),(52275,4,[2,0,1],false),(52428,4,[0,2,3],false),(21845,4,[3,1,2],false),(255,3,[0,2,1],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[(0,1,2)]),(3,[]),(4,[(2,1,0)]),(4,[]),(0,[(2,0,1)]),(3,[(3,1,2)]),(1,[(3,1,2)]),(5,[]),(2,[]),(1,[])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[3,4,5,7,8,9,10],[0,1,2,6,11,12,13,14,15])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[3,0,1,4,9,5,2,7,12,13,10,11,6,14,15,16],[17,8,18,19,20,21,22,23,24]]
def s26d3:=mD WD WP 8 15 [0xbef3b234bef3cb5]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 65 90 [0xb8be234be023d64d1be0234c2c98c9023d64d1c902341023f6a4b8c21234102f6b7102f6c71081f3b0281f3cb5]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 28 39 [0xbe0234c9b1c21b11c8b5b81b51023d64d110234]
def s26x5:=t16 s26d5
def s26d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 7:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 1 s26B s24B s24L (zS 0 s26B s22B s22L (zE 1 3 s26B s9B s9L (zS 2 s26B s9B s9L (zS 0 s26B s9B s9L (zS 0 s26B s1B s1L (zN))))))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,32,128,256,512,1024] [1,2,4,64,2048,4096,8192,16384,32768] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
  have n3:2=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 2 s26x3 (dH s26P 31 33 [0x1126622603363800925300b1b17277897]) c l3 n3
  have n4:13=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 13 s26x4 (dH s26P 142 43 [0x1e025532535352200220e180292b21101e50e1b30e2b6b4b6b5311322004b7a400b10b320020b8313100402b9420e1403113402ababbaa2b0003080e0b840669,0xb43131bc0a02424e0223113400bd4b022b2b5772424]) c l4 n4
  have n5:7=s26d5.length:=by decide +kernel
  have l6:=lSF2 s26d6 7 s26x5 (dH s26P 26 34 [0x58101951515151b00b20b30b40b0b5b0b7]) c l5 n5
  exact lSr2 s26B l6

def s27T:=0x1818181818181818
def s27R:=[0,1,2]
def s27E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:List SD:=[]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s27d2:=mD WD WP 52 86 [0xbec02410f3a410f3d410f6d41f31041f0624da1b51f6eb5f221b5b9bd040f1b24c40b5f6fb1f3eb1c2c114]
def s27x2:=t16 s27d2
def s27d3:=mD WD WP 44 61 [0xbe102410c08b7108c9b1b6b1102c64b91024bdb11bcb5102c34c21024c1b1]
def s27x3:=t16 s27d3
def s27d4:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 5:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zN
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s27C1 s27K1
  have l2:=lSF2 s27d2 0 [] (dH s27P 0 0 []) c (LN0 true s27T 1)
  have n2:15=s27d2.length:=by decide +kernel
  have l3:=lSF2 s27d3 15 s27x2 (dH s27P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s27d3.length:=by decide +kernel
  have l4:=lSF2 s27d4 12 s27x3 (dH s27P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s27B l4

def s28T:=0x388038803880388
def s28R:=[0,1,2,3]
def s28E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(42405,5,[0,1,3],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0]]
def s28d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 5:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zE 0 2 s28B s27B s27L (zN)
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 1 4095 4 12 4096 68736258049 0xffffffffffff [8,128,256,512] [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768] s28C1 s28K1
  have l4:=lSF2 s28d4 0 [] (dH s28P 2 3 [229]) c (LN0 true s28T 3)
  exact lSr2 s28B l4

def s29T:=0x1ae01ae01ae01ae
def s29R:=[0,1,2,3]
def s29E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(21845,4,[1,3,2],false),(3855,4,[0,1,3],false),(13107,4,[0,2,3],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,2]]
def s29d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 6:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 0 s29B s7B s7L (zS 0 s29B s24B s24L (zS 0 s29B s9B s9L (zN)))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,32,128,256] [1,16,64,512,1024,2048,4096,8192,16384,32768] s29C1 s29K1
  have l5:=lSF2 s29d5 0 [] (dH s29P 8 12 [0xed1e32e11e1]) c (LN0 true s29T 4)
  exact lSr2 s29B l5

def s30T:=8915853892365548
def s30R:=[0,1,2,3,4]
def s30E:=[(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,0,16)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(1431655765,7,[1,4,2,3],false),(16711935,6,[1,0,4,2],false),(808464432,4,[0,3,4],false),(3342387,4,[4,0,2],false),(65280,3,[0,1,2],false),(1145324612,4,[2,3,4],true),(572662306,4,[2,3,4],false),(1347440720,4,[1,4,3],false),(15728880,4,[0,1,4],false),(3425946675,7,[0,2,1,4],false),(84215045,3,[1,4,3],false),(3435934515,5,[0,2,3,1],false),(4042322160,6,[0,1,3,4],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(3,3,4)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,3,1),(0,2,4),(3,3,4)]),(3,[(3,1,2)]),(6,[]),(1,[(3,1,3)]),(0,[(1,3,1)]),(7,[(1,2,1)]),(8,[]),(0,[(3,3,1)]),(6,[(3,1,2)]),(7,[(3,2,1)]),(9,[(3,2,3)]),(10,[]),(11,[]),(2,[(3,1,2)]),(0,[(1,3,1),(0,2,4)]),(0,[(1,3,1),(3,3,1)]),(7,[]),(12,[]),(0,[(0,0,2)]),(9,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,2,1)]),(0,[(2,2,1)]),(0,[]),(9,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[2,3,5,6,7,10,11,13,15,16,17,18,19,20],[0,1,4,8,9,12,14,21,22,23,24,25,26,27,28,29,30,31])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[2,4,1,5,3,0,12,8,17,10,23,7,9,13,34,29],[11,39,31,32,33,35,36,37,38,60,28,70,6,14,18,22],[40,41,43,55,56,15,16,19,20,42,44,45,46,48,49,54],[26,57,58,27,65,66,21,24,25,47,50,51,52,53,59,61],[62,63,64,67,68,69,71,72,73,30]]
def s30d5:=mD WD WP 55 83 [0xf00bd02354f00bd026bd023f3f7ccbd025d34f701025f404f41235cb4af0010254f0010f717cc10f127]
def s30x5:=t16 s30d5
def s30d6:=mD WD WP 261 86 [0xbd023bf54bd0235cb4cdbd02354bd0235d34ccbd0235410235f404f721023541bc235cb4c110235d34ccc1102354a1023bf90f412391f01235cb4b310b510b08,0xa10810f13235410235cbd34cc10235cb4f00102354f0010261f4202371023f3f6acd10236f73b5f74b1ab3107b3cc102610b02db36a10b061023f436a10f1423,0x6a1023f759b1a10235d34acc102354f4410235d3410f12810f122354cc1025d34cc10f762354cc10f777b1]
def s30x6:=t16 s30d6
def s30d7:=mD WD WP 64 82 [0xbd023541bcb1c11b51023bf61f01023610235cb4f08102354cdb1b3b110b08a10810235d34cc102354]
def s30x7:=t16 s30d7
def s30d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 9:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 0 s30B s10B s10L (zS 0 s30B s25B s25L (zS 4 s30B s9B s9L (zS 0 s30B s22B s22L (zS 8 s30B s1B s1L (zS 2 s30B s4B s4L (zS 1 s30B s9B s9L (zS 4 s30B s7B s7L (zS 4 s30B s24B s24L (zE 1 3 s30B s26B s26L (zS 0 s30B s0B s0L (zE 1 4 s30B s28B s28L (zS 4 s30B s29B s29L (zN)))))))))))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 31 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,32,64,128,1024,2048,8192,32768,65536,131072,262144,524288,1048576] [1,2,16,256,512,4096,16384,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s30C1 s30K1
  have l5:=lSF2 s30d5 0 [] (dH s30P 14 16 [0x5e020041003434c1]) c (LN0 true s30T 4)
  have n5:9=s30d5.length:=by decide +kernel
  have l6:=lSF2 s30d6 9 s30x5 (dH s30P 629 92 [0x3030b033b00e230330e4b03b03035573370030e13030e1b03b133b73b800373730e23b93b00030030099b5b57b57b503036060b0b1b0b3b1b3b0b07b5b570330,0x6006b3b1b0b0b26b1c2cacab1c2b16b0b3b0b10057570e050e5242424bacb0057150150e524420e210e1303030e1400103004300301080100330123041140ebb,0xb0e64e117310e54e130bb0e3400103c3410e011316210106130e2806bc53533030e53021120e28032124020141215e1244210081420025b75e14e211441415e1,0x43141cc1bd11445e6b85e1434345411ccbc153533030e31021120e33001103b9515344242414801041410220057150310161e1661157150310161e1661162e01,0x21620e11e3010106144221e2001226611010e05001100661651571601036162121e30220030612101661651576101036162121e1200212201280621101014cd0,0x11b65757c16cdc16030368112112022011686b62e15dbb31c244b6122410121011211575766030311211220021e1]) c l5 n5
  have n6:43=s30d6.length:=by decide +kernel
  have l7:=lSF2 s30d7 43 s30x6 (dH s30P 736 34 [0x7709e07c47b17c47c40e2b70b10b80b9b1060a0a0b1b3b1ba0507050e430dc0e24e137370e42040e020e0bb0e0bc0eabd0e84e1050e03050e420e0302030e03,0xe943343e10ea30e84b64c5044033003b72e14543454413310030402e102e20430442e14400430010c602202e14e034e0305070ce05090e94e117310e92040e0,0x20030e7c70e94e153350353053b853545353553355330bd0e030430dd400c7003e240cf0d00d103de0033004d24d3423233423df3f000e15070e050e92040e02,0x30070e64e137370e540e6c30e54e1153313353e0130e13f01421f0213420e133033003b9411413310e2404003300c3401010d40414115671765006313002e1,0x21c8161c9160d5806600662e11d5810e12e10cf012e002e01066d602e2d70d880158785178a008a61161d88100f03300130e21060d0018bea121f041c8120e0,0x6010e0a8be001e18587878500f05383008bea62f06f078c9620e1bf808a008a6bf868bf8bf0e2c6060d10d460a6d608be0e1a6d96da49949e2b32e1199195171,0x597464b62e14d241401340f0832e116d91f09f0a101c9602e3c022c02e015b2717b2540f0b313401c86010f0cf0d2c02e14b2b24b2b266b2ba22b22e01b2b214,0x64c52e1cb24d3412e1d7216da12e0c02e0]) c l6 n6
  have n7:13=s30d7.length:=by decide +kernel
  have l8:=lSF2 s30d8 13 s30x7 (dH s30P 42 64 [0x9b49b49b4a9b4b72b4929b49b4b8aab92b3f0e2babbbcbd2ab62c5ac6a2ce2c7]) c l7 n7
  exact lSr2 s30B l8

def s31T:=0x24ea2ee024ea2ee
def s31R:=[0,1,2,3,4]
def s31E:=[(0,0,1),(1,0,2),(2,11,15),(3,2,10),(4,5,21)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(3855,3,[0,1,3],false),(2290649224,3,[4,3,2],true),(15728880,3,[1,0,4],false),(3233857728,3,[4,3,0],true),(2857740885,6,[1,2,0,4],false),(16711680,3,[1,0,2],false),(2863289685,5,[0,1,2,3],false),(2852170240,3,[4,1,2],true),(4042264335,5,[0,1,2,3],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[1,2,3,5,6,7,9,13,15,17,18,19,22,25],[0,4,8,10,11,12,14,16,20,21,23,24,26,27,28,29,30,31])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[1,0,2,3,5,9,10,4,11,6,12,7,13,14,8]]
def s31d4:=mD WD WP 6 8 [4063298100]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 29 37 [0xb610354b9b1dc102341c80254b81b510b0234]
def s31x5:=t16 s31d5
def s31d6:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 7:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 0 s31B s0B s0L (zS 3 s31B s1B s1L (zS 4 s31B s0B s0L (zS 6 s31B s1B s1L (zE 0 3 s31B s17B s17L (zS 16 s31B s0B s0L (zE 0 4 s31B s12B s12L (zS 9 s31B s1B s1L (zE 2 4 s31B s12B s12L (zN)))))))))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 9 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,4,8,32,64,128,512,8192,32768,131072,262144,524288,4194304,33554432] [1,16,256,1024,2048,4096,16384,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s31C1 s31K1
  have l4:=lSF2 s31d4 0 [] (dH s31P 1 1 [1]) c (LN0 true s31T 3)
  have n4:1=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 1 s31x4 (dH s31P 41 49 [0x101e30010e011220e1101e00e6202e00e5233151212231e02]) c l4 n4
  have n5:6=s31d5.length:=by decide +kernel
  have l6:=lSF2 s31d6 6 s31x5 (dH s31P 46 51 [0xe1150261207018049110212a0b0b10104112121b211b311421]) c l5 n5
  exact lSr2 s31B l6

def s32T:=0xaaccecccaacceccc
def s32R:=[0,1,2,3,4]
def s32E:=[(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,9,25)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(251662080,3,[0,1,4],false),(4042260480,3,[0,1,3],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[2,3,6,7,10,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,12,16,17,20,21,24,26,28,30])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[0,1]]
def s32d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 6:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 8 s32B s1B s1L (zS 20 s32B s1B s1L (zN))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 2 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,64,128,1024,2048,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,16,32,256,512,4096,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824] s32C1 s32K1
  have l5:=lSF2 s32d5 0 [] (dH s32P 10 12 [1099794747616]) c (LN0 true s32T 4)
  exact lSr2 s32B l5

def s33T:=0xaaceaa00aaceaa
def s33R:=[0,1,2,3,4]
def s33E:=[(0,0,1),(1,8,10),(2,9,13),(3,2,10),(4,9,25)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(202116108,3,[0,3,4],false),(3233857728,3,[0,3,4],false),(61680,3,[1,0,3],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[1,3,5,7,9,10,11,14,15,17,19,21,23],[0,2,4,6,8,12,13,16,18,20,22,24,25,26,27,28,29,30,31])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,1,2,3,4]]
def s33d4:=mD WD WP 12 14 [8024464773153332]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 6:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 2 s33B s0B s0L (zS 6 s33B s0B s0L (zS 4 s33B s1B s1L (zN)))
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 3 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,8,32,128,512,1024,2048,16384,32768,131072,524288,2097152,8388608] [1,4,16,64,256,4096,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s33C1 s33K1
  have l4:=lSF2 s33d4 0 [] (dH s33P 0 0 []) c (LN0 true s33T 3)
  have n4:2=s33d4.length:=by decide +kernel
  have l5:=lSF2 s33d5 2 s33x4 (dH s33P 14 14 [281681168764964]) c l4 n4
  exact lSr2 s33B l5

def s34T:=788341247364350
def s34R:=[0,1,2,3,4]
def s34E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(168430090,3,[4,3,1],true),(2863289685,6,[1,2,3,0],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,2,3,4,5,6,7,10,11,14,15,17],[0,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,1]]
def s34d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 6:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 1 s34B s1B s1L (zE 0 4 s34B s29B s29L (zN))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 2 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [2,4,8,16,32,64,128,1024,2048,16384,32768,131072] [1,256,512,4096,8192,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s34C1 s34K1
  have l5:=lSF2 s34d5 0 [] (dH s34P 10 12 [1159659003392]) c (LN0 true s34T 4)
  exact lSr2 s34B l5

def s35T:=0x2eff2e002eff2e
def s35R:=[0,1,2,3,4]
def s35E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(1145324612,3,[4,2,3],true),(2290649224,3,[4,2,3],true),(50529027,3,[0,3,4],false),(2694881440,3,[4,1,3],true),(255,3,[0,1,2],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,6,7,16,20,22,23,24,25,26,27,28,29,30,31])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0,2,4,1,3]]
def s35d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 6:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 2 s35B s1B s1L (zS 3 s35B s1B s1L (zS 0 s35B s0B s0L (zS 5 s35B s1B s1L (zS 0 s35B s0B s0L (zN)))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 5 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,4,8,32,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152] [1,16,64,128,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s35C1 s35K1
  have l5:=lSF2 s35d5 0 [] (dH s35P 10 11 [13120913698]) c (LN0 true s35T 4)
  exact lSr2 s35B l5

def s36T:=0x88b8fff888b8fff8
def s36R:=[0,1,2,3,4]
def s36E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,6,22)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(286331153,3,[2,3,4],false),(4042260480,3,[3,1,0],true),(16711680,3,[0,2,1],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,16,17,18,22,24,25,26,28,29,30])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0,1,2]]
def s36d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 6:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 0 s36B s0B s0L (zS 20 s36B s0B s0L (zS 16 s36B s1B s1L (zN)))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 3 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,4,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s36C1 s36K1
  have l5:=lSF2 s36d5 0 [] (dH s36P 4 4 [18]) c (LN0 true s36T 4)
  exact lSr2 s36B l5

def s37T:=0x2eefeee02eefeee
def s37R:=[0,1,2,3,4]
def s37E:=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(2863289685,6,[1,2,0,3],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,4,8,16,20,24,26,27,28,29,30,31])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[0]]
def s37d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 6:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zE 0 4 s37B s25B s25L (zN)
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 1 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432] [1,16,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s37C1 s37K1
  have l5:=lSF2 s37d5 0 [] (dH s37P 2 3 [229]) c (LN0 true s37T 4)
  exact lSr2 s37B l5

def s38T:=0xaefcaefcaefcaefc
def s38R:=[0,1,2,3]
def s38E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[0,2,3,1]]
def s38d3:=mD WD WP 9 12 [0xf78023412c38]
def s38x3:=t16 s38d3
def s38d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 5:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 0 s38B s0B s0L (zS 0 s38B s1B s1L (zN))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s38C1 s38K1
  have l3:=lSF2 s38d3 0 [] (dH s38P 0 0 []) c (LN0 true s38T 2)
  have n3:2=s38d3.length:=by decide +kernel
  have l4:=lSF2 s38d4 2 s38x3 (dH s38P 4 4 [291]) c l3 n3
  exact lSr2 s38B l4

def s39T:=0x24ef2ee024ef2ee
def s39R:=[0,1,2,3,4]
def s39E:=[(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,5,21)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(855651072,3,[0,2,4],false),(3855,3,[0,1,3],false),(1347440720,3,[1,3,4],false),(15728880,3,[1,0,4],false),(4042264335,5,[0,1,2,3],false),(2852170240,3,[4,1,2],true),(2290649224,3,[4,3,2],true),(65535,5,[2,0,1,3],false),(4294901760,5,[0,1,2,3],false),(2857740885,6,[1,2,0,4],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(2,0,2)]),(5,[]),(6,[]),(7,[(3,0,3)]),(7,[(1,1,2)]),(8,[]),(9,[]),(7,[]),(8,[(2,0,2)]),(8,[(2,1,3)])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[1,2,3,5,6,7,9,12,13,14,15,17,18,19,22,25],[0,4,8,10,11,16,20,21,23,24,26,27,28,29,30,31])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[0,1,2,3,9,5,11,6,14,10,17,15,16,18,19,23],[24,27,28,34,35,36,37,7,20,21,22,25,26,29,30,31],[32,33,38,42,43,4,8,12,13,39,40,41]]
def s39d4:=mD WD WP 23 32 [0xab60c034f4510271023f244b810b2b04]
def s39x4:=t16 s39d4
def s39d5:=mD WD WP 155 79 [0xb60c0235410c0b0234a10c0710f46254c910b0234ac91071f062354da1b5f371027ab61034ab9b510ce354f4710810b023d24a108102f7954f091027f7a0237f,0x5b1f48b110b023bf4a108b810b2254b810b0234ab8107f110235412f7b8f0c12810b2b034d1108]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 102 7 [0xbe10235410c08b7108c9b1b6b1102c67b91027bdb1f21b11023d261bc0236102c37c21027c1b11c8b51023bf6b810236f07b110b281023d66b310236d1b110b0,37003528]
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 8:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 8 s39B s0B s0L (zS 0 s39B s0B s0L (zS 4 s39B s0B s0L (zS 4 s39B s0B s0L (zE 2 4 s39B s12B s12L (zS 9 s39B s1B s1L (zS 3 s39B s1B s1L (zS 0 s39B s38B s38L (zS 16 s39B s12B s12L (zE 0 3 s39B s17B s17L (zN))))))))))
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 14 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,4,8,32,64,128,512,4096,8192,16384,32768,131072,262144,524288,4194304,33554432] [1,16,256,1024,2048,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s39C1 s39K1
  have l4:=lSF2 s39d4 0 [] (dH s39P 0 0 []) c (LN0 true s39T 3)
  have n4:4=s39d4.length:=by decide +kernel
  have l5:=lSF2 s39d5 4 s39x4 (dH s39P 98 116 [0x8812e002332e01e0001e621e182ca21132001e00e11e0221b02121b1312e032332e4002002e000200221257a21a1e1371e33a1e02112bc1122]) c l4 n4
  have n5:30=s39d5.length:=by decide +kernel
  have l6:=lSF2 s39d6 30 s39x5 (dH s39P 624 90 [0x20e02010e270120e22e0020e08500cb52e155122130031541b0b1002512212209023a142102202200275522050e02010e2401002020e0b2b312017bd110be1e,0x109013bf1e18221e121e1b42121e03202072e1300221622441e007202e00031244221612213232e1ccb51202101e00021e1521121e00e052012212315212002e,0x3320e030e5210c00020c1b6b70e016004400520e110e21010100112e30101e033002e03c2020c3221622441002c4002c50e020e344001620e110022151212,0x10031e10101e0050920c6050030e02010e04010e130330305200530e41002b8b900104005020e02010e0401050530e2ba0bbc70cd2030e01020e0103050e23,0x3151921ce113071cf01d013ba00121e2001e0c8110220020e110e020220e0160044003020e210e01010e110112e10720e01e024422162e110102bcc92e0b02b2,0x162112212b623166112213b8bb314416131c8212c91412141414614132b12b31b422b512b72312213b9c731212]) c l5 n5
  have n6:24=s39d6.length:=by decide +kernel
  have l7:=lSF2 s39d7 24 s39x6 (dH s39P 42 64 [0x8b0b1ab2b3bdbebfb4996446b5c0c1b6b7c2c3c46446c5c6b8b96ba44bb66446]) c l6 n6
  exact lSr2 s39B l7

def s40T:=0x22e022e022e022e
def s40R:=[0,1,2,3]
def s40E:=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(43690,4,[1,2,3],true),(255,3,[0,1,2],false),(42405,4,[0,1,3],false),(3855,3,[0,1,3],false),(43605,4,[0,1,2],false)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[0,1,5,6,3,7,8,9,10,2,4]]
def s40d2:=mD WD WP 8 14 [0xf09b724f0eb734]
def s40x2:=t16 s40d2
def s40d3:=mD WD WP 29 41 [0xb72c334c2b728b723bf4b8b7234f091024f0e1034]
def s40x3:=t16 s40d3
def s40d4:=mD WD WP 33 39 [0xb70234102c38c210271023bf4b8102341023d64]
def s40x4:=t16 s40d4
def s40d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 6:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zS 1 s40B s4B s4L (zS 0 s40B s0B s0L (zE 0 2 s40B s7B s7L (zS 0 s40B s0B s0L (zE 0 3 s40B s7B s7L (zN)))))
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 5 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,32,512] [1,16,64,128,256,1024,2048,4096,8192,16384,32768] s40C1 s40K1
  have l2:=lSF2 s40d2 0 [] (dH s40P 0 0 []) c (LN0 true s40T 1)
  have n2:2=s40d2.length:=by decide +kernel
  have l3:=lSF2 s40d3 2 s40x2 (dH s40P 4 4 [8995]) c l2 n2
  have n3:6=s40d3.length:=by decide +kernel
  have l4:=lSF2 s40d4 6 s40x3 (dH s40P 19 19 [0x23562170935480a61]) c l3 n3
  have n4:6=s40d4.length:=by decide +kernel
  have l5:=lSF2 s40d5 6 s40x4 (dH s40P 17 19 [0xe120e6435416711841]) c l4 n4
  exact lSr2 s40B l5

def s41T:=0x9898989898989898
def s41R:=[0,1,2]
def s41E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:List SD:=[]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0,1,2,3]]
def s41d1:=mD WD WP 6 10 [0xf2214f3e04]
def s41x1:=t16 s41d1
def s41d2:=mD WD WP 16 20 [0x10c64bd10410c34c1104]
def s41x2:=t16 s41d2
def s41d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 4:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zN
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s41C1 s41K1
  have l1:=lSF2 s41d1 0 [] (dH s41P 0 0 []) c (LN0 true s41T 0)
  have n1:2=s41d1.length:=by decide +kernel
  have l2:=lSF2 s41d2 2 s41x1 (dH s41P 2 2 [1]) c l1 n1
  have n2:4=s41d2.length:=by decide +kernel
  have l3:=lSF2 s41d3 4 s41x2 (dH s41P 4 4 [291]) c l2 n2
  exact lSr2 s41B l3

def s42T:=0x8e8e8e8e8e8e8e8e
def s42R:=[0,1,2]
def s42E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:List SD:=[]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:List (List Nat):=[]
def s42d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 4:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zN
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s42C1 s42K1
  have l3:=lSF2 s42d3 0 [] (dH s42P 0 0 []) c (LN0 true s42T 2)
  exact lSr2 s42B l3

def s43T:=0x98fa98fa98fa98fa
def s43R:=[0,1,2,3]
def s43E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s43B:bOK s43T s43R s43E=true:=by decide +kernel
def s43Z:=[(65280,4,[0,1,2],false),(61680,4,[3,0,1],true),(50115,4,[0,1,3],false),(13107,3,[2,0,3],false)]
def s43C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(3,0,2)]),(3,[])]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[1,3,4,5,6,7,11,12,15],[0,2,8,9,10,13,14])
def s43C1:=t16 s43t.cuts
def s43K1:=t16 (s43t.kws.map mK)
def s43P:=[[0,1,5,3,4,2,6,7]]
def s43d3:=mD WD WP 5 7 [17792036]
def s43x3:=t16 s43d3
def s43d4:=mD WD WP 14 17 [0x10c0234b7108bd107]
def s43x4:=t16 s43d4
def s43d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s43L:Lw true s43R s43T 6:=by
  have z:∀ s∈s43Z,SP true s43R s43T s:=zS 8 s43B s41B s41L (zS 4 s43B s2B s2L (zE 1 2 s43B s42B s42L (zS 0 s43B s0B s0L (zN))))
  have tp:TP true s43R s43T s43t:=mTP2 z
  have c:=mDC2 s43B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,64,128,2048,4096,32768] [1,4,256,512,1024,8192,16384] s43C1 s43K1
  have l3:=lSF2 s43d3 0 [] (dH s43P 0 0 []) c (LN0 true s43T 2)
  have n3:1=s43d3.length:=by decide +kernel
  have l4:=lSF2 s43d4 1 s43x3 (dH s43P 8 8 [538251571]) c l3 n3
  have n4:3=s43d4.length:=by decide +kernel
  have l5:=lSF2 s43d5 3 s43x4 (dH s43P 13 17 [0x42641e270e11e10e7]) c l4 n4
  exact lSr2 s43B l5

def s44T:=0x28e028e028e028e
def s44R:=[0,1,2,3]
def s44E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s44B:bOK s44T s44R s44E=true:=by decide +kernel
def s44Z:=[(3855,3,[0,1,3],false),(43605,4,[0,1,2],false),(255,4,[0,1,2],false),(43690,3,[3,2,1],true)]
def s44C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[1,2,3,7,9],[0,4,5,6,8,10,11,12,13,14,15])
def s44C1:=t16 s44t.cuts
def s44K1:=t16 (s44t.kws.map mK)
def s44P:=[[2,0,5,4,3,1,6,7,8,9,10]]
def s44d2:=mD WD WP 8 14 [0xb81f494b8f0524]
def s44x2:=t16 s44d2
def s44d3:=mD WD WP 33 48 [0x10f4934b8be124b8b7b5b812c34f091024f050234b8c2124]
def s44x3:=t16 s44d3
def s44d4:=mD WD WP 25 33 [0xbe10234b7b1b9b1102c37c21027b81024]
def s44x4:=t16 s44d4
def s44d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s44L:Lw true s44R s44T 6:=by
  have z:∀ s∈s44Z,SP true s44R s44T s:=zS 0 s44B s0B s0L (zE 0 3 s44B s7B s7L (zS 0 s44B s42B s42L (zS 1 s44B s1B s1L (zN))))
  have tp:TP true s44R s44T s44t:=mTP2 z
  have c:=mDC2 s44B tp 4 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,128,512] [1,16,32,64,256,1024,2048,4096,8192,16384,32768] s44C1 s44K1
  have l2:=lSF2 s44d2 0 [] (dH s44P 0 0 []) c (LN0 true s44T 1)
  have n2:2=s44d2.length:=by decide +kernel
  have l3:=lSF2 s44d3 2 s44x2 (dH s44P 4 4 [13090]) c l2 n2
  have n3:7=s44d3.length:=by decide +kernel
  have l4:=lSF2 s44d4 7 s44x3 (dH s44P 19 19 [0x312506170849a00267a]) c l3 n3
  have n4:6=s44d4.length:=by decide +kernel
  have l5:=lSF2 s44d5 6 s44x4 (dH s44P 24 25 [0x34241461005517810e1901010]) c l4 n4
  exact lSr2 s44B l5

def s45T:=0x2ece2e002ece2e
def s45R:=[0,1,2,3,4]
def s45E:=[(0,0,1),(1,0,2),(2,2,6),(3,5,13),(4,9,25)]
theorem s45B:bOK s45T s45R s45E=true:=by decide +kernel
def s45Z:=[(2863311530,6,[4,2,3,1],true),(43690,4,[2,1,3],true),(2694881440,4,[4,1,3],true),(3435934515,6,[0,1,2,3],false),(1145324612,3,[4,2,3],true),(61680,4,[1,3,0],false),(255,3,[0,1,2],false),(16711680,3,[0,1,2],false),(65535,6,[1,3,0,2],false),(2857740885,6,[1,0,2,4],false)]
def s45C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,3,1)]),(1,[]),(2,[]),(0,[(3,2,3)]),(0,[(0,3,2)]),(3,[(2,0,1)]),(4,[]),(5,[(2,2,0)]),(3,[(3,1,3)]),(5,[]),(0,[(0,3,1),(2,2,0)]),(6,[]),(7,[]),(0,[(3,3,1),(2,2,0)]),(0,[(0,3,2),(3,4,1)]),(0,[(1,3,2),(0,1,4)]),(8,[(1,0,1),(0,3,4)]),(8,[(2,0,1),(3,4,2)]),(0,[(2,3,2),(1,4,0)]),(8,[(1,0,1)]),(9,[(2,1,3)]),(0,[(2,1,2),(1,4,0)]),(8,[(2,2,0)]),(9,[]),(3,[]),(8,[(2,0,1)]),(0,[(2,2,0)]),(0,[]),(8,[])]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[1,2,3,5,9,10,11,14,15,17,18,19,21],[0,4,6,7,8,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
def s45C1:=t16 s45t.cuts
def s45K1:=t16 (s45t.kws.map mK)
def s45P:=[[6,2,1,0,11,9,7,12,3,4,5,33,34,35,36,26],[31,32,37,38,41,22,27,28,29,30,39,8,19,20,40,42],[43,46,47,53,23,24,25,58,65,10,13,14,15,16,17,18],[21,44,45,48,49,50,51,52,54,55,56,57,59,60,61,62],[63,64,66,67,68]]
def s45d4:=mD WD WP 69 106 [0xf7db70234f7eb70354b7f10b502f7f8b7f0f28b7023f254c5c40234c5102f1d4f8010234c510d57f0d023f4a4c51f81034c5f82027]
def s45x4:=t16 s45d4
def s45d5:=mD WD WP 208 44 [0xb70f3d2354b7023f336b70f46236b7bc08b7c8b5b8b7b5b70b28b3b708c5b70234c4bc02354c4b51023f1d7f83102361bc0b27c51bc02341023f35541023f844,0xb3c110354c5c110234f4802354f101b1f1010710d52810d57c51023bf4f8510234b8f0d0235410f868b81023f4a4c5b8102341f8702354f11b5f0c1b11f0fb5b,0x31023f254b1c5b310234c510f887c51f8907c510f8a7]
def s45x5:=t16 s45d5
def s45d6:=mD WD WP 43 58 [0xb7023541bcb1c11b51c8b51023bf6b810236f07b110b28b3108c510234]
def s45x6:=t16 s45d6
def s45d7:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45L:Lw true s45R s45T 8:=by
  have z:∀ s∈s45Z,SP true s45R s45T s:=zS 1 s45B s5B s5L (zS 1 s45B s2B s2L (zS 5 s45B s3B s3L (zE 1 4 s45B s40B s40L (zS 2 s45B s1B s1L (zS 4 s45B s41B s41L (zS 0 s45B s0B s0L (zS 16 s45B s0B s0L (zS 0 s45B s43B s43L (zE 0 3 s45B s44B s44L (zN))))))))))
  have tp:TP true s45R s45T s45t:=mTP2 z
  have c:=mDC2 s45B tp 29 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,4,8,32,512,1024,2048,16384,32768,131072,262144,524288,2097152] [1,16,64,128,256,4096,8192,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s45C1 s45K1
  have l4:=lSF2 s45d4 0 [] (dH s45P 0 0 []) c (LN0 true s45T 3)
  have n4:13=s45d4.length:=by decide +kernel
  have l5:=lSF2 s45d5 13 s45x4 (dH s45P 120 30 [0x32bd1be1381b59a2b6060b0b1262e13e36b20b32c030a210052b2ceb34270e1574e0715b74cf33447274d0b54430e0d10d2b8ab8522003bfd3d4bf2c12c20e01,0x14e03030b0426d5b1262566c352b96]) c l4 n4
  have n5:40=s45d5.length:=by decide +kernel
  have l6:=lSF2 s45d6 40 s45x5 (dH s45P 319 35 [0x3e0011bd0be0b52ba02b6110b00b1020a2b21b3121622bae0b723e2b8bf3e1b63e011014c3b9425a21e00c41155c51331e0030d604205d700221e00101e1c65c,0x7939394d839b09948441e04d9da0024a20440440e0303040e27db0dc1010180c1c8022007dd2883e0de8c949b911df002f007caacb228b188400477cbcc0330e,0x111f010924020e24e01b2131314f02340f030c4141e025521141565461331b900f0441e02f055f0655221b31e0c641e15565cd6422b4c0f074f08455f092e0b4,0x2b4b4b72b425242c22c555c74c8cc445cd5]) c l5 n5
  have n6:10=s45d6.length:=by decide +kernel
  have l7:=lSF2 s45d7 10 s45x6 (dH s45P 43 62 [0xbb3bbbbbd31313bb3c932323be11b5b6b0b1b22bcca2b31b7121522bce0b82]) c l6 n6
  exact lSr2 s45B l7

def rT:=0x313f3330a0afa2a
def rR:=[0,1,2,3,4,5]
def rE:=[(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,5,21),(5,0,32)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0xf0000000f000000,3,[0,5,1],false),(0x1010101010101010,3,[5,3,4],false),(0x5050505000000000,3,[4,1,3],true),(0x30003000300030,3,[5,0,4],false),(0xaaaaaaaaaaaaaaaa,6,[4,1,5,2,3],true),(0xff00ff00ff00ff,7,[0,4,5,2,1],false),(0xff000000ff0000,5,[0,5,2,1],false),(52428,3,[3,0,2],false),(3422604288,3,[0,2,4],false),(0xa5a5a5a5a5a5a5a5,6,[5,3,0,1,4],false),(0xaa00aa0000000000,3,[4,1,2],true),(0x9999999999999999,8,[5,3,0,2,4],false),(0x888800008888,3,[5,2,3],true),(0xffff00000000ffff,9,[3,0,2,1,4],false),(0xaa55aa55aa55aa55,7,[0,5,2,1,4],false),(0xf0000000f00,3,[0,5,1],false),(0x33000000330000,3,[5,0,2],false),(0xffffffff00000000,6,[4,1,0,2,3],true),(4294967295,6,[0,3,1,2,4],false),(0xf0f0f0f0f0f0f0f0,6,[5,3,0,1,4],false),(855651072,3,[0,2,4],false),(0xff00ff00ff00ff00,6,[0,5,1,2,4],false),(0xffff0000ffff,6,[3,2,0,5,1],false),(0x3333333333333333,6,[5,0,3,2,4],false),(0xcc33cc33cc33cc33,8,[0,5,2,1,4],false),(0x1100110011001100,3,[5,2,4],false),(0xff00ff0000ff00ff,8,[0,3,1,2,4],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,3,4)]),(5,[(0,0,3),(1,0,2)]),(5,[(0,0,3),(2,0,2)]),(6,[(2,0,2)]),(7,[]),(8,[]),(9,[]),(10,[]),(5,[(2,0,2),(0,0,1)]),(4,[(0,3,0)]),(4,[(2,3,0)]),(5,[(0,3,0),(0,5,1)]),(5,[(0,3,0),(2,5,1)]),(5,[(0,3,0),(1,5,2)]),(5,[(0,3,0),(3,5,2)]),(5,[(0,0,1)]),(11,[(2,2,0),(3,2,0)]),(4,[(0,1,2)]),(12,[]),(5,[(1,0,2),(3,4,5)]),(13,[(1,1,4),(3,3,5),(2,2,4)]),(11,[(2,2,3),(0,3,1)]),(14,[]),(6,[(0,3,1)]),(6,[(3,3,1)]),(15,[]),(16,[]),(11,[]),(4,[]),(17,[]),(18,[]),(5,[(1,0,4)]),(19,[]),(5,[(0,0,3)]),(5,[(2,0,3)]),(6,[]),(20,[]),(5,[(3,4,2)]),(13,[(2,1,2),(0,2,0)]),(21,[]),(5,[(2,0,2)]),(5,[(3,4,0)]),(22,[]),(18,[(2,3,4)]),(5,[(0,0,1),(1,0,2)]),(18,[(0,3,1)]),(5,[(0,0,2)]),(5,[(1,0,2)]),(11,[(0,3,1)]),(11,[(2,3,1)]),(11,[(0,3,4)]),(13,[(1,1,4),(2,2,4)]),(11,[(2,3,4)]),(5,[(3,0,2)]),(23,[]),(11,[(2,2,3)]),(24,[(2,2,4)]),(5,[(1,4,2)]),(13,[(1,3,4),(2,2,4)]),(24,[(3,3,1),(0,2,4)]),(24,[(3,3,1),(2,2,4)]),(5,[(0,3,1)]),(13,[(2,2,0),(2,2,4)]),(5,[(0,3,1),(2,0,5)]),(11,[(2,3,4),(1,5,2)]),(13,[(2,2,4),(1,5,3)]),(25,[]),(11,[(1,2,3)]),(5,[]),(13,[(1,1,2)]),(13,[(0,1,2)]),(13,[(2,1,2)]),(11,[(1,2,0)]),(11,[(2,2,0)]),(13,[(2,2,3)]),(24,[(1,3,2)]),(24,[]),(5,[(3,4,1)]),(11,[(0,2,0)]),(11,[(3,2,0)]),(24,[(3,3,1)]),(13,[(3,0,2)]),(13,[(0,2,0)]),(13,[(0,2,4)]),(24,[(0,2,4)]),(13,[(2,2,4)]),(26,[(0,3,4)]),(26,[(2,3,4)]),(5,[(0,3,2)]),(26,[(1,3,1)]),(5,[(2,3,2)]),(26,[]),(13,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[1,3,5,9,11,12,13,14,15,17,19,25,27,32,33,36,37,40,41,44,45,46,47,48,49,52,56,57],[0,2,4,6,7,8,10,16,18,20,21,22,23,24,26,28,29,30,31,34,35,38,39,42,43,50,51,53,54,55,58,59,60,61,62,63])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[0,1,2,8,3,36,9,39,4,33,32,11,19,22,34,29],[43,46,31,30,7,58,72,14,40,26,37,65,41,13,28,47],[38,5,10,110,44,109,97,6,98,99,104,108,87,100,101,102],[12,103,105,107,27,112,113,51,174,61,238,89,117,119,122,123],[49,56,70,23,111,35,106,114,115,120,121,136,139,142,148,149],[50,155,52,53,54,171,198,199,200,201,203,209,221,222,223,224],[232,73,116,118,124,125,126,127,131,132,133,134,135,137,138,140],[141,154,156,157,159,161,162,163,165,166,170,178,57,180,183,184],[185,186,187,190,191,192,193,194,195,196,197,202,204,210,212,213],[214,215,220,233,239,240,242,243,244,85,322,323,20,21,42,128],[129,130,143,144,145,146,147,151,153,158,160,164,167,168,175,176],[177,179,181,182,188,189,205,206,60,207,208,211,216,217,219,225],[227,228,229,230,231,234,235,236,237,241,66,246,247,248,249,250],[251,252,253,254,80,17,18,25,150,152,55,169,172,173,59,218],[226,67,245,74,78,257,258,259,261,262,263,264,268,269,270,271],[272,273,274,275,276,277,281,282,283,284,286,287,288,289,290,291],[292,293,294,295,296,297,304,305,314,315,316]]
def rd5:=mD WD WP 95 24 [0x10b2b0f264bb0ceb03b44bba0ce7bb0f4b8bbf4c08bb023f246bbf4d0236a10f4e6bbf150b257d8c72354c7ddb5c40b2b0b4410b2b0f274ba1bcb2b0b44ba123,0x5f4f4f280b2b02b44b3f2808]
def rx5:=t16 rd5
def rd6_0:=mD WD WP 387 25 [0xb90c0b25b4410f208b610b25f26410b227b310810b0236a108deb610b254de10b226b3de107de10b0234ade107b60b25b4d44bbb60b25b441f8b0237bab610b2,0x6b610b2b09ab610b26ba1023f506102f8c359b9cd10b26f8d10236b9ba10b26bb0ce236bb0ce7bb0b023d26bba08bb023f519af521023610ceb06a10ce710f4b,0x8f4c10810ce35f8e4f8f10ce354f451023b441023f246f4d1023610f90802f165b4d44bb02f165b4410f4e27a102f166102f91561f92027dd0235f17610f9323,0x5910f29b226a10f29239bbf1502359f1510b26bbd90b227bbad90239f94102359f95102354a1f96023b44f97102359c71bc8d80235d44f98102354c71cf8c710,0xb225b44ac710239c71f992359]
def rd6_1:=mD WD WP 391 29 [0xc71b225b44b3c718c71b0236ac712356ac71239f02c71235410b2f2a5b4410235f9a6a10236a10f2a39dd0235d4410235f9bb4410f532359bba10b03910b0f53,0x26f54102359af5410239bbaf2b8f5510b259d71f562354c402f9c5b44c40f9d27c4ba237c40b227b3c408c40b0236ac40810b225f274b310810b0236a108f0a1,0xb2254b3f0a107f0a10b0234af0a107ba1bcb225b44ba1bcb0239aba1bc71bc0b2b09c1ba1b2256ac1ba1239ba1d52359aba123bf910d5b039102f9e5610f9f2,0x71cff13237ba1b5ba1235cbf03410f1335b4910235f4fb44d80b2259b3d808d80b0236ad808f2c10b256af2c1036a1023fa06dd0235f1841f570b03b44ba10b2,0xb026aba10b26b3ba10b06ab3ba106]
def rd6_2:=mD WD WP 182 10 [0xf5810235b44af5810239aba1023f59410b22db5b4410b2b02f2d910b2b02db9f2e10b2b029f0b10b2b0910f5ab2256b31fa17b3fa218b302fa37fa4b3027ab31,0xb06b310b02f2d6b310b02db9b3f2e10b029ab31f2b06ab310f146a102db39f280b026fa5b1afa6108a102fa79a1fa8236af5b108af5b17afa91026af5c10236,949224864425]
def rd6:=(rd6_0++(rd6_1++rd6_2))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 376 121 [0xf3010235b44babe18be10b226b3be107be10b0239abe107b90c02359bbb110f20810c0b226b310c0710c0b0239a10c02359a10c023d0b610235f264b1deb6102,0x354deb5b60235b4d44bbb60235b44bab61b5b610b229b610b26b3b61027b610b0239ab6107ca02c6359f221027f381026102fab36fac1027102fad561023f506,0x102fae36b9023d256cab90236b910235cb9b9cd10235d0b9bab5b910b2910f36237bbbd08bd10b226b3bd107bd10b0239abd107bb023d259f521023610ce810c,0xe7f4710810b023d26a1081023f519faf1023610fb02356ca0235b4d44bbca0235b44ca10b0239aca107fb1102359102f166dc0235b4d44bbdc0235b44]
def rd7_1:=mD WD WP 421 44 [0xdc10b225b44b3dc107adc10239fb2102359b31025f17910b023610fb32359f0210235f17910fb4235d0f2fb31026f2f10b023910f292359f15108bbd9b5c2d91,0xb5d910b229b3d9107ad910239fb5102359df10235f184df10b225b44b3df107df10b0239adf102359adf1023d01bc0235b4d441cf0235d0c710235b44c71810b,0x225b4d44b310810b0236a102356a10239f0210235910f2a235b4410fb68bb10235cb9bbcd10235d0bbba102354bb10b225b44bbb3107bb10b0236bb10b023d0b,0xba102359bba1023d010fb72359f55108f04d7102354d710b225b44b3d7107d710b0239ad7102359ad71023d0d710235f034c410235b44c4b510235f274f0a102,0x354ba1bc235b441bc0b226b31bc071bc0b0239a1bc07]
def rd7_2:=mD WD WP 375 124 [0x12c33bf5b44f091026102fb836fb91027f051023561023fba9102fbb36c2123bf56c11cf236c1ba18c110b226b3c1107c110b0239ac11071cf23bf59ba1b510d,0x523610b023bf9a108fbc102359fbdb11f010b226b31f0107a1f0102391cf235cb9ba1b5b3102710b023610f13235910235cbb4f034fbe10235b4410fbf8f08ba,0x18f08b31026f0810b02391f4202359cd10b226b3cd107acd10239cd10235b4f034d810235b44d8b5f2c1b11cf0b226b31cf071cf0b0239a1cf0710b225b4f184,0xb310810b0236a102356a10239f0210235910fc0235b44fc110810fc28f0410b226f04b3107f0410b0239f04a1071f5702359ba10b226b3ba107ba10b0239]
def rd7_3:=mD WD WP 383 38 [0xba10235f5db44aba10235d0aba1023d0ba10235f03410b2b025b4410b2b029a10b2710b2f19256f0b10b27fc310236fc4b11023fc59fc610236f1e10235610f1,0xf8b310b0239ab3107b31fc70259b3f1e18b310f1f7b31f0f07b31025f259b3102fc859b31025b4fc94b3102fca5b44b310b026b310b029ab310256ab31029b31,0xf19256f0bb3107f2310236102db7a10b0239a10b0610b023d3610b02f2d39f2310b02610b02db6fcb10b02610b023f439f2e10b0239f0bb110b023b4f1a4fcc,0x10235b44fcdb1fce1026f5e1023710f148a1f2b0239af5e18a10f147a1fcf07a1023b4f594a10f1923b44a1023b4f1a4fd11310235b4410fd1148102fd1156fd,0x11610237102fd1177fd11810271f568f5f10b5]
def rd7_4:=mD WD WP 66 117 [0xf5f1235b44fd1191027fd11a1023710f5a8fd11b08dd1b1ddb510fd11cb5f0210235f1a4fd11d10235b44f44b110f128fd11e108f5cb110fd11f8]
def rd7:=((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))
def rx7:=t16 rd7
def rd8:=mD WD WP 247 69 [0xbe10235b4410c08b6108102c67b91027bdb11023d26ca10236dcb110235f179f2f102359d9b1dfb110235b4d44bb10235b44d7b11bcb5102c37c21027c1b1102,0x3bf61f01023610235cb9f08102359cdb11cfb510235b4f184f0410235b44bab110b2261023d67b310236b3102610b023710b023910235f5d6a102359a10239fd,0x12010235610f19810235b4f034f0b10235b44f02b110235d39cc10235910235b4f1a4]
def rx8:=t16 rd8
def rd9:=mD WD WP 7 8 [270752580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 10:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 24 rB s0B s0L (zS 4 rB s0B s0L (zS 36 rB s1B s1L (zS 4 rB s0B s0L (zS 1 rB s6B s6L (zS 0 rB s11B s11L (zS 16 rB s12B s12L (zS 2 rB s1B s1L (zS 10 rB s0B s0L (zE 0 2 rB s15B s15L (zS 41 rB s1B s1L (zE 0 1 rB s21B s21L (zS 3 rB s0B s0L (zE 4 5 rB s30B s30L (zE 0 3 rB s31B s31L (zS 8 rB s0B s0L (zS 16 rB s0B s0L (zS 32 rB s32B s32L (zS 0 rB s33B s33L (zS 4 rB s34B s34L (zS 8 rB s0B s0L (zS 8 rB s35B s35L (zS 0 rB s36B s36L (zS 0 rB s37B s37L (zE 1 3 rB s39B s39L (zS 8 rB s0B s0L (zE 3 5 rB s45B s45L (zN)))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 97 68719476735 28 36 68719476736 (oL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) [2,8,32,512,2048,4096,8192,16384,32768,131072,524288,33554432,134217728,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,562949953421312,4503599627370496,72057594037927936,0x200000000000000] [1,4,16,64,128,256,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,67108864,268435456,536870912,1073741824,2147483648,17179869184,34359738368,274877906944,549755813888,4398046511104,8796093022208,0x4000000000000,0x8000000000000,9007199254740992,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] rC1 rK1
  have l5:=lSF2 rd5 0 [] (dH rP 24 30 [0xe1120e1210e11e60e2120e3120022]) c (LN0 true rT 4)
  have n5:17=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 17 rx5 (dH rP 375 123 [0x1e041e14141440010e0810e6110e32002100120e210010120e3cb0e01001200120e1cb0e310120e0120210e010e3210010e110e52100210e5210082e2c6c6112,0xe0c62c61e1cc112cc1e0cc1e02cc2081101010e22cb0e3210e610e3210e1b9112443cc6cdcec74881166cc1d2d3b066cc3cdd4ce8833d563d6330e210c2cd10e,0xf3010bcce10e6c20c2d200fd00f0ef30bc0bcd3fd0100e420b0b0f9a0b0b00e2600b00b006e00060600f9b060eabcd40e9bcd60e3112e311361e021e3360e012,0x10e010e7cf10e22100cf0011b10e0210011b1d5001e1d73010e3108d70e1d701e102018223121e02f611e231f621e3611311b01b21e221e2f611e982133]) c l5 n5
  have l6_1:=lSF2 rd6_1 17 rx5 (dH rP 299 126 [0xf08f082182e011622f082211622621e022112321e03223221182233bc2322fd01821e0221131e2d81e70e010e710e5121e02d81e40010e3220e121e600102112,0xf9c0e5120011221e12e11e00be0e010010120e3d00010e012001001120e1d00e2110120e210010120e3ca0e11200120e1ca0e110120e410e710e822c8122c8,0x220010d00e010e22ca0e31c8001e1226320e310430e51140e21e10011d9d92c3c3f093b901f09141e241e041241141e831e031e4010e71e021e10e510c8110]) c l5 n5
  have l6_2:=lSF2 rd6_2 17 rx5 (dH rP 79 100 [0x240033240101001001da110e01010e210e541e642e04e06441141e20e3db1103bcdadb1e131e00e12100cf00d91e832e00e1]) c l5 n5
  have l6:=(LNa l6_0 (LNa l6_1 l6_2))
  have n6:158=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 158 rx6 (dH rP 2053 103 [0x10101010e81010101120e1b02e0112e162b221212112e11e304100110100b412121e141e04112412411040141e20110100b412121e221e30b21001101004121,0x21e22b21e00b801b21e20110100412121e221e9b01e00e114cb1e881e331131e031e1010b710010e0a1011010ea29003b300cd0e11e381e2cb81e0f0a1081010,0xcd1e0501008121861f0af0a1141040161e661e00110100612161e531e031e031031001101004121331e0810801100bc3bc10bc0131e6bc1e001101004121bc11,0x101010e82b310e0211200ce0e11e10110100b0100b012120110100f9a100b41921990d200d300d400d6001010e1b0020b4020209210101010e710e2cf0e112b,0x321b312310110300230021e10110100f9b10030110100310030d700f0b00d800d00e232e062232e1b322112e0c6ca2e11e5b31e421e161131e021e0ccc81e10f,0x930a122931da0101010e92d2002d700101050210e0110e4db0e0f0c00101155010100bf0bf0e32ce02cf1e108bf1bf0100812ca1c820bfbf1bf0100b4121da0,0xe22bf0bfbfb4020e6bf0101010e52d3002f0b10e0210e0101010e92d4002d80010e0210e1db0e8101010e52d6002d010e02110e0f0c0e0110e110e010e110b10,0x10121101e00110400130013121e331e104010401050e0b10e22041e1011010081212011010061216050050010160201e6818181412121e231314141213351b4,0x5145145121214b0343223422308010b201050e050e220b21e101101004121201101004121b2050050010140201e101101004100b0121201101004100612160b1,0xc50050505005001010e1402060201e101101004100bc121201101004100b8121f0d05005005005001010e1402070201e6c2131c21412121e231314141213351b,0x45145145121214b4343223422340e040b14004b0410040e3c70e81b10010e410e010012100c50e2b903100f27b91b8136b8b83f011f28133bd6c1f0d3112f021,0x5bf1e145c51b95155121211cb1f9c118c51c541818121214c51c541b91f01121f024b94b942c52c5c5f6322b91e5210e312011014b1010b5130012121e721e26,0x3121e40101010e3bf0e21010e110210ee101010e41010010210e0101010e81010e11021010ea101010e4101001021004e1b0688113366c96f0e6f0f66f03f041,0x16c963f2963e018410e0110430be01130033223884433101033fd02d63f2a33080b110e080c70c7010af0e031006bd010e2b10e3b60e070e029003b300bf0e0b,0x50e0f2b0e0f2c00b00600b286808ac7c70c6a00a8b200868ab0f0f806bd0c6bf00b5c6b2006e20bf00b500f6400f6500b0f6606f2d00b50bf0c60c6060b00101,0x1010e0500500500510101e2004100812121004100612160e140206020e210e040c2f031010030e3b60e1f2e0e1f2b0e15003020e670e1f2f0010e040bcf0410,0x100f2a0e1f2c0e1500c4020b283808a0b0008300838ab0f29803bd060033003e20b100b500b600f3000b00300b50b1030603030080b2060b2070e0f310e2b006,0xb286808a0b900868b0806b80b900b96e10700b500b006b90b9001010b10e01001210110e2b10e61010e1b50032e18232e1112e31e1421e1b11e44121e26131e0,0x21e30101010e82020e310210ea101010e42020e110210e010101010e1b10e0b50e35001010101210e1b60e11e10110100b0100312f101f322011010031003121,0x30f3300b500b600f11001010b500b103020302032e16f102e082e1112e3113fd030001e1b3011001121e26f321e031e021e33d5]) c l6 n6
  have l7_1:=lSF2 rd7_1 158 rx6 (dH rP 1780 117 [0x1e101b1f34110b10110181212b11e100121b11b11d5d52b111041f3501b51b11b4b4001e101101b01212100121e0b41e031d5d5001e10110110f1101471212,0x21e18810e0110400430013223880033b863b80e310e0b0010060e56020013010030eb3020081080100310e650e22030070e378f120b90b2100f6701100101011,0x10e550e21010e370e4101010e42020e310e1101010e820210e488101833883e10110400430013223f6863f69080103010e85002038010af6a30e0f6b0e1b60,0xe03b0300883e0f6a63113e1f13b03f141f9d18b0773001f68810b4800815180f6b11822f058b48810108f13b4b4b0b0b4e10404b0800166101101162261010b0,0xb0b4b41e133001f69bc101104004bc22c4bcf14b4b4010101010e810101210e21e52f6c1e021e70f15100110100b412f151e1211f151e0612f0511040161e401,0x10100b012121e90310011010041231121e131e00b001100b430f9e0131e40110100412121e3822b3020f6d11f361e1f161e36113131e2f62f3711b01b21e1f62,0xf381e288122011040043003e02b71e0282811f362236363e213f3821293f6e63f39112882322f6f36363e22923f382e282828282a22a2f08f3a26f3b23f3c2f7,0xf3d2e0922f3e36f083322332238282e0ca2e081212e0dcdc1e02f1721f6e2f3ab022dc020dc221102f7110125b40201126b022b0020462e1b01212e01e02f18,0x2162f3b22110101b402011322322c221212e01e02f192132f3cb222b2020b222110101402011822b3020f722bcb8f70b205b4020bc2b222f9f020fa0bc2e0bc2,0x1212e01e02f0621f392f3d221102f3f1012540201e3f1a1e621e16113121e02f3e1e10e2210200210ea2900100f710e3f3f020e0110010110e91010e1103b810,0xfa11b0b21b813131b2f371e73121e2f6111611311b01b21e80c9100110100b41211c91e0c81e0f131e02c91e0b012c91104101e30110100b41216b01e3b01e0,0x21e10fa21010031313dd1e30f731001101004121e0311f031e1211dd1e00f7410100b4b011f14dd0f75101e30110100412f401dd1e2f041e121e122121212128,0x21212011040023002e0b721e02e111020103010e91002b3202200f760e4212f6c1e321e422128102800215120f7680021182e01212f41f4111622f0522110204,0x6226221261011060021e0212112211221231023001104002113212121132232211020823bc0023020bc322c42212bc1011040021e021211221121e00e121e2f4,0x21e9001e10110110be014b1100312121e101101004100b41212121e5011010f7704f78100b4121201101004100b41ba21bdf430f4400f4500f4600f47001010e,0x14020b40201e101101004100b0121201101004100b41921990f7900f7a00f4800f49001010e14020b40201b33113310110400430031e10110100410030110100,0x410030f4a00f4b00f4c00f4d0e2221e12bd2bdf43113366c3c3bd292bdf4ebdf4ff1b11010f1710f440e11010e92f7900f05f4a0010e01f4e0e3f1c0e810f181,0xf450010e52f7a006f4b10e01bd0e010f1910f46010010e92f48003f4c0010e01f4f0e1f1c0010e710f0610f470010e52f4900c4f4d10e01f1b00]) c l6 n6
  have l7_2:=lSF2 rd7_2 158 rx6 (dH rP 1860 81 [0x40e540e040b10040340e24010401050e0b10e22041e1011010031212011010031213050050010130201e6b213161412121e231314141213351b451451451212,0x146343223422303010301050e050e22031e1011010041212011010041213050050010140201101e00110100410031129112b31e121e601101004100712120110,0x1004100b8121bd05005005005001010e1402070201e6b2131b21412121e231314141213351b45145145121214b4343223422340e040b14004430e71e4413121e,0x431e23921223bd63e0122131131e1f1d63f1e110101010e81010e010e1101f1d0e310e7101010e41010010160e0101010e81010e110130ea101010e410101001,0x1f1e00104411b034e434e3113434224e03344234b144223b0c16f5033f1f4463e24242080a10fa3004040b110040e0104f500e1b10e729003b30e1b500f510e,0x110040e110e040430e9f510e15004020e810040010e0404f1f0e540201101e001101004100312121e2321e2010101010e1b10e0b50e35001010101010e1b6001,0x1e141e00e014f7b110b101101b4121f05411001414411041f7c01b5141e20e01101612161001e0b41e031e20e0110110f7d0147121c4113311b23e4d963d9f7,0xe3443611223e2233933223b2c363c3f7f3f20336363e02320e5100b010e060660e56020100c20130330ed30200810b2003103010f7ef7f0e550e22030070e37f,0x520e0f20b83f521b9030f80010e01e10110110be014b1100812121e10021121e1011001100101130e550e21010e373322c33363322331e1c3bd3c3110e210101,0xe42060e1101bd0e0101010e820310130e281003010e85002033010e2b60e118810e0b4b40011011b422b8b4e0f01b4b410106644b4e104046b4441b0610e011,0x1162261010b4b41e133441bcbc10e01104004b422b8b4b4311b8b83b863b81e3011010041003112112b71e66141b813112f16112b31ec6141b81312f1612b31,0xe2414131312ba13b34f5314f5413f551b8f5612121464342233223010101010e81010100f810e3f8201e1f1711f531e041e404100115110f81100b41c141e0d9,0x1121141441104011441e1f1811f541e40110100b4161161121e4f1911f551e40310011010041331e041121131e00b8011d931e1f0611f561e40115110f821004,0x1c41141121e1de2e01e0212dede1212c12622de020de22110101b402011622402041e0212121262e0110101b40201e2212121232322302032211010140201123,0x20bd3b4020322fd03e020fa41e02121212c42e011010140201e3f831e621e021e10e2210021020220e9290010e22001e3011010041003112b71121e221e221e,0x10110011001120e81010e1101e304100110100b41241e241e1241241104101e3011010061241e321e5031001101004121e2231e00b8101e3011010041231e321,0x1081003010e91003b330e2f570e231881220c1c100110b400b41122c1c1daf0211c1c1f4ef1dc3c3121266c1c1f21f221104046e0c1441b061220110600b4112,0x211bd66bd1212f23f241e0c2312203300315130f57400411221133f4f33fd03f12123c433f21f2311]) c l6 n6
  have l7_3:=lSF2 rd7_3 158 rx6 (dH rP 2059 52 [0x300b4bd3c16c40f8403c3393b400b4c3c330fa50c4c3c333f85c41bcbc12201104004112211f1bf1ef1ffd0401212f22f241e1210e1b31e441f201e0ba1e90e0,0x81005100b40e0f86100b8100b40ee20f050e17050b40201e10c0c01c000f87100db1150121204c01c000f88100f1c1150121f210e2c0502c00c0c0075020f890,0x150f25107010b8010e27502071e10771700f0c115012120471700110121f2207502707701010e0210020e0210ed10e020e02010f58010e810e020020e4f250e2,0x2001e101101004100312121100211c61e50e0110400130013121e000131e50110100410031212011010041003121305005005005001010e1402030200b001060,0x1050e050e22061e101101004121201101004121605005001014020e01e10110110be014100312121100100114c51e24180e110100110110405430043224e2340,0x40104010e6204100410040e5c00e04020e940104010e2204100410040070e040200101e24e0b000440014410110b40046224e11010141c5001e10110100b0121,0x21100110101e04e06141b00e2110b40046224e01141010141e20e01101006121600114040e74b40100b00410040e56020e61004b401004040e5402042020242e,0x12122412f8a2142f8b220e01016020e044224602021b04f8c14f8d4b061414e001014400400b00eab010100b40610100b40e22060e1df0b4020040104010e2c,0x502041e10f5910011012120f5a100110121f230df5020f8e01010e2b00106010e22060e3100b4100b400df0e0b4020e3f5b010f5c010df5020f8f0401040107,0x502041e1011012120110121f2401010e62100210e510e020e420106010e410e62001e10110100411001351212110e11e03121e1b2fa63b218180e31313e00101,0xf8663f5d400433501013223440c20103010e22030bc100b2500f5d1003b80e320c40070e0df005030b207030b80550e2703b233b20b2b20b900b93b2dd30330b,0x900b93e10e2303b90b900b2100c20310030ed303020331010e4331313b2bc110101f87f5940043223001e2c2011010041212110110e212b21b2fa6113b2131c2,0x1010e43e0f5d11440101f88f5a400432231e10013011010041213110110e21331e00b2100c20310030ed30302013c2fa7331f901331220110400400b23e1c402,0x2f89f8e0e220103010e81020e3f250e22100210030ee20e120e01e10110100410081212110021e60e0110400130013121e000131e104010401050e0b10e2204,0x1e10110100b0121201101006121605005001016020e01e10110110be014b111050181212110e1100121e27718180e310100110400411030533223b863b844010,0x1e0b2c200bcfd0440e1bcf401bcf91101104004c422bc7f5bbc101017177001e10110110f9201471212110e121e00101e033441bc1bc0e41104004b822c4b8f5,0xcb810101b81e20e0110110f7d0147121c40e11172020272e012122f8512f9321f942f95220e0101004270202f960e8210020210e510e020e71002100f970e620,0xe1200101010ea2020e1210e1100110e2130e91010e21e1011010041003121201101004100312130b1005005005001010e140203020e01e101101004100312121,0x10e113121e22120e32201012e11140023002e01e501101004100311290121e021e7ba1ba1e3b0141b01b012912f421e24141b81b812919ba451451551b851212,0x14b04b0422b0922b81e30110400130013101e7414131312131e1]) c l6 n6
  have l7_4:=lSF2 rd7_4 158 rx6 (dH rP 539 107 [0x1e5414131313121e36141b0131212451451351551212146434223322304010401050e0b10e22041e10110100b0121201101006121605005001016020e01e1011,0x100410031212110e321e22218180e5220110400430031123f5863fd0451e8814181812121e24141313121345145135155121214643422332231e30110100410,0x3012112b31e66141f1213112f1a1121ec6141f981312f1a12b31e2414131312f8313b345145135155121214643422332231e6301101004100312101e12e00e0,0x20b1022002040e71e10110110be0141008121210010021e2b0b018810e01104001300132230e1b863b84408100f070703100b8070e1b10e350e22030e1b50e17,0xb00e270e01e101101004100312120021e38810e0110400130033221220e322c163f97440210020210e2b10e72b10010e1b50e020020]) c l6 n6
  have l7:=(LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4)))
  have n7:271=rd7.length:=by decide +kernel
  have l8:=lSF2 rd8 271 rx7 (dH rP 4728 118 [0x1b7b71b7b71ba15151cb1b14b51be4b11b6b2717b2b61b329192b31b7b71b71b71e2b2141b21b212121e24141b21b21ba21b2cd4ce14d21b2d31b8d4121214b8,0x4b2422bdb222b81b7b71b71b71b7b711a1d611818181818a1cf81b7b71e2313131313131d71a151a1b18a1b58b11b68a178a1b38a198af0af0b16d813d01cac8,0x131b0136f0a33663e21550ba1b70b71ba0aa0b10b50be0b10b607070b60b32f099da092dbb3f0c1e2a5150a100a100b412f0d1f2720110100bf100b4121f010f,0x28bff0200f0e0bf0f0f00f03001010e1bf020b402011a1fd04711a51a1a1aa18a1f044181812121e2b71a1b71f2914141b21b2121b215a451451b25155121214,0xab1bb1a4ab5f2a1b1b2ab6f2b1ab2a7f2c1a2b31a291a4b04b0422b0b222f2615fa8151b71b71ba1aa1b145b5f641be45b1bb15e07f6515e0b6f661b329192b3,0x11d61fa31151a1c7c71af2d1f2e41a1a12121e24141f2f1f30121f3145c5f1014515e0155121214f074f07422f07fd04b22f631aa0b71f320a1b70afa80b10b5,0xa0b10a070a0b60a190a1b31e10a1a1c7c71008100812a1f3320110100b2100b2121b20f1100f3400f3500f12001010e1b0020b2020b286808aaf2d0b0ab10be,0x8b18b1b1b200868ab0f67806bd06bb00b566b70a0b76f68b2006e20bb00b500f69af6a0a0a05af6b0f1300f1400b0060bebe00b50bb060600ab6f9d0a0a7f6c0,0xa6b30a690a60b001b1b10be1b70be1ba0be050be0f9e0bea0be070be0b60be290be2b31e101f041f2e01b10beb0beb1100b012f6d1f36201101006100612160b,0xb00b500f1600f37001010e1602060201771b61b71b71ba1b615151f381b1b4b6b5f6e1beb1b6b1bb3aa1b329192b31e6b21b1b2a7173a12f391f6f21e2313131,0x31213b1f3a1b4f3b13b61b4f3c121213b1b4b1b1332233223b28b2808a0b9008b2a70a8a8aab08b080b2b80b900b9b200b2b2b70a0b7b2f70b8b0b0b20700f3d,0xf3e00700f710a0a050b00f720e2b10a0b107b90b9007ab20b00b0b30ab090a17b6071b70b71ba0705050fa00b1070be0b10aa0b329092b31e10110100b9170,0xab2a712120110100b9100b2121b20700f3f00f1a00700101070070b9020b20208aa8b73fa18a3b78ab458ab4fa28b1b0b58ab0b13ab68a398a3b3b2838b48a8b,0x8b083a8ab2a738ab0dd8b43f73373b03e6b4f74b0b0f75b43b6b4b4f4033b0b033b0b433b0b03e21991b31b71b71ba1b3151b31f761b16b51be6b11b3371b33,0xb62aa1e661b01b0132a9192a1e2313131312f4213b3f15f7716f7813f431f44f451212136f1533223322328a2fd04c82f0d2e0a28a2f6d82f39828a2a92a2a2a,0xaf4622b2dcb0b0b2e29f47229b2b2b7ab72a2b7b2f79af7adcf482b0f492b2f4a2f4bf4c2e0922f4d2f4e2a2a25b2b0dcb0b022b0b0b12a2b1b0b5b2229b2b62,0xa2ab2729a19b3191b71b71ba1915191f4f1b1b0b51beb0b11997199b62aa11cf1fd04d11f271e0f331b0f671f36b01f6fb01b0dd192a2a91e2b01c91f1b1f1c1,0x2919f1dc9f1e1b0f501f1ff511f7bf7c12121c9b0c9b0b022b092292aa8b72f7e8a2b72a252a2f7f8b12b58a2b18a278a2b62ab328282e282828282a2a2a9bd2,0x236363e3b322f203f41f5226f8023f532f54f552e0f5622b336f413322332230ba1b7bab71f81baf820b71e101101004100b41f461bd1550bafa90b10b50b50b,0x10b607070b60b3bdba9fa409bdbab3f831ba5150ba1004100b41babd1bdf570f2100f2200f2300f24001010e14040b40b401e6b71a1b71a16141b21312121ba5,0x15151fa9514f841fd04f413131213155451451351551212145b1bb1545b5fa51b135b6f8515357f86152b319291b3464342233223151b71b71f8715ba1551b14,0x5b5f991545b1bb15b857f8815b85b6f891b329192b31e6bd141b81f73121215151ba514f251ba41b81b8121bd451451551b85121214b84b8422bdbd22b80b71a,0xa1b71550baba0b10b50b50b10b607070b60b319091b31e10110100410031b2130ba151ba5100410031f58313f8a0f8b00f8c00f8d00df001010e14040303043,0x34044040044b70a0be4a30033b0b0304f844f2504bab10b54b14b1b140034f59343f5a0bb00b500f8e050b5050f5b00f5c004040b5b500b50bb040400b607070,0xb54b309490b330301b61b71f5d1b71e6b2141b2131b2131771b615151fa71b14b6b5f991b54b6b1bb3b6b61b339193b31e24143ba7173b613134f9014f9113b6,0x1b4f92131b414b4434b443e2b233b20b2f2f0b900b93003b2b70a0b7b2a3b2f1b303b80b900b93ba707373b673f933e0f940700f9500f9600700f970507050f9,0x8030700700b1070b107b90b9007730303b309390b3071b70b71fd0ff17b60705050fd1000b107070b10770b339093b31e10110100410031b2130110100417073,0xba71ba313faa0700fab00fac007001010e1404030303b7b2a3ab2b73773b6b4535b4fd1043b16b53b56b13b6b63b339393b3b233b2b4b2f30b2b866b23b2b233,0xb2f1c3b43b8363633b6373ba73e1b4fad66faeb43b6b4b4faf33fb0b433b66b4fd05133663e21b31b7b3b71fd109b3fd10a1b71ba11fd0521e36141b81319f47,0x13b31991b3151b31fd10b1b14b51b34b11b3371b33b63b3b31ba1e0f5814f591ba413f931ba33ba9193b34fb114fb213fb31b8fb41319146434643e2232b02e2,0x62b02b0232f4222922b72a2b72abd2236363e3ba929393b39defb526fb623fb72fb8fb92e0922fba2fd11629292536de332236b1292b16b532233b6292937299,0x191b71b71fd11719b31915191fd1181b14b5194b11937193b62991e66141b01312912f201e2414131319293ba94fbb14fbc13fbd1b8fbe121214643422332233,0xb7b2a3ab2b73993b3b353b3b3fd11d3b16b53b36b13b3373b33b63b3b3b2cd33fd053b2f01b2f31b2c166b23b2b233b3b29f1d3bdf573bd3f8a63f5a6fd0543e,0xf943faa33b3393ba9c1fbf66fc0c13fc1fc2fc3fc4339fc593b336c133663e2cef0bf17f17b1bbe1b1f28f0255f10f11f3a77f74f77f48f1ef52b1bbe1b1f21,0x55f8bf9077fadfb1fb5fbbfbfbbbbf5eb17b17b1bbbbb1bbbbfc6fc757fc85fc95fca5fd0567f6371e1011010041fd12a0a0be1a100b01212011010041ba0505,0x1fd12b1006121605b1050b10b1b105005001010b55f5e0e1402005b6fd12c05057fd12d052b309290b360200be4a0a4fd12e0b54fd12f0b54ba0b1b10550b507,0x70b60b349094b3466404404bb0b50b54bbb400b06b0b0604404bb0b50b54bb400646460bbb1bb0505b10fcb00fcc004040bb0b50bb0b54bb0b54bb0b560b00b,0x5fd132b5fd133b5fd134b5fd135bbe0b5fd136b5fd137b5fd138b5fd139d2d8f18f18f0e55f34f3bf3df3ff75f78f49f50f80f2255f8cf91f95fabfaefb2fb6f,0xbcfc0fcdfce5fcffd13d5fd13e5fd13f5f5ef5ef8ff8fb233b20b6b2ab2fd1400a0b250700b23b60f3e0f1a3b63b2f1f30b63fd1413ba0b6035070033b60f960,0xfac3b63e10770b10b50b50b10550b339093b30fc600fcd00570f5f7f600505030b60fd1440c00b630703b60d13b60d1d3d0f19f19b6fd145fd146b6f0f55f35c,0xf13f16c0f43f4af51f53b6fd147fd148b6f2355f8dc0f5bfd058c0fb3fb7fbdfc1f5ff60f00b6fd149b6c0b6d1b6fd14ac0fc75fcbfce5d15fd14b5c0fd14cc,0xfd05a1e101101004100b41fd14d0a051a121201101004100b41ba05051fd14e121fc2050050057050505501010e2b15bb050b1075fd14f4020075f00b40202b,0x309290b3077a0a7fd15007b8fd15107b8ba07b60b107070b10550b379097b3b8caf06b80550b900b9b4f3c0707b4f40f44f4bf7bf5405b80b900b9b4f920707b,0x4fafb8fb8b8fc30700fcf00f5f7f6005057050507070707b90b90b4f0007b4f9f077fd1527fd1537fd1547fd155f5ff60d17e2fd1567f00d4c8f06f06f0355f1,0x27f14f377f45f4cf7cf55f2455df7f5cf7d7fb4fb9fbefc47fc85fccfd13d5fd1575f0057fd1587fd05b150a1a0fd159150fd15a150ba0550b105b5fd15b0505,0xb1bb05b6d11b309190b31e101101004100312120110100410031213050050050505701010e140203020232bd0b32a2fd15c0a0220200fd05c20032e10b32fd15,0xd2ba0b302206003300332230990b10b50b30b10b3070b30b62b3b30fc900fd13e00d100fd1570259092b30e1302030201e6b0141b01b012912f561fd15e1a191,0xa1e24141f981fb012919fc51ba9fd15f19191fd1609fd16145145155155125929191b394b04b04292b0fd05d4b19bb191b14b59fd16292299b69f261919979f0,0x299092a0a2fd163099fd164099ba09b30b10b5090b10907090b62992b02b00220200b0200b02e10220fd05e00fd05eb400b492290fca00fd13f00fd14b00f00,0x9292590e1b0020b40201b31b3afd1651a1b3fd166fd1671b31fd1681b31ba1991b14b3b5fd05f1b34b3b1bb1b33b37f261b33b3b6d12b3b31e66141f721312,0xf4d12b31e2414131312fba13b34514513515512b319259464342fd16923b33223b866b00b0f070b90b50b97b400b0b0fd16a0a0beb0a6b0b0606b80b90b50b97,0xb40066ba07076fd16b6e10700b500fd14400700fd16c0507050b0060b170b107077b970b90b50b1b160b006b309690b30beb9a0ab970b5b970b5b970b5050507,0x770b1b10b3b9909b9b3b233b00b0f070b900b930033b0b0303b80b900b93003e20700b500b600700b0030b1070b17b90b903030262b00220200b0200b02e2fd,0x16d0a0be2a02206006b400662266ba09096fd16e0bb00b500fd14c00fd158002902fd1690fd16f0909050e16b192b1090b3960200b60909072b1b1]) c l7 n7
  have n8:46=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 46 rx8 (dH rP 64 43 [0xcbcdb7b7ced2d3d4bbd6cfbbd7f0bd8d0cac8f09dadbf0cf0df27bbf01f99bbf28f02f0ef0ff03f04f29f2abbf2bf2cf64f65bbf66f2df2ef2ff30f31f10f32f,0x33f11bbf34bbf35bbf12bbfd05ffd060fd060f26f26]) c l8 n8
  exact lSr2 rB l9

def T_raw:=18224955866500892117
def wit:Circuit:=⟨[⟨.and,[2,3]⟩,⟨.not,[6]⟩,⟨.and,[1,7]⟩,⟨.or,[8,4]⟩,⟨.or,[0,6]⟩,⟨.and,[1,5]⟩,⟨.and,[2,10]⟩,⟨.or,[11,12]⟩,⟨.or,[10,5]⟩,⟨.not,[14]⟩,⟨.and,[13,9]⟩,⟨.or,[16,15]⟩],17⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 12:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):12 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=12) (p0:=0) (p1:=32) (p2:=34) (p3:=46) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 10;exact rL) h hlt
end PEqualNP.Outside.V_meta_129248__k12
theorem PEqualNP.Outside.V_meta_129248__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18224955866500892117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18224955866500892117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129248__k12.upper, PEqualNP.Outside.V_meta_129248__k12.lower⟩
