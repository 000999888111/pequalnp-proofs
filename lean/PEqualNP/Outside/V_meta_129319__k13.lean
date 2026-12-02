import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129319__k13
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


def WD:=[[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xfffffffff0f0f0f0,0xeeeeeeeeeeeeeeee,0xffff0000f0f0,0xffffffffff00ff00,0x2222222222222222,0xffffccccffffcccc,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xfcfcfcfcfcfcfcfc],[0x3300330033003300,0xcccc0000cccc,0xffff3300ffff3300,0x5500550055005500,4278255360,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xf000f000f000f00,0xcc00cc00cc00cc,4294901760,0xcc00cc00cc00cc00,0xffaaffaaffaaffaa,0xff000000ff00,4294967040,4042322160,0xfafafafafafafafa],[0xfffffffffcfcfcfc,0x3322332233223322,0xf0f0f000f0f0f00,0x3333333330303030,4294954188,0x4444444444444444,0xff00ff00f000f000,0xc0c0c0c0c0c0c0c,4244438268,0xffff0000f0f00000,0xffccffccffccffcc,0xeeee0000eeee,0xffffffffffff0000,0xff000000ff0000,0xaaaaeeeeaaaaeeee,0xee00ee00ee00ee00],[0xff00ff00fc00fc00,0xffffffff33003300,0xff00cc00ff00cc00,0xffff0000ff000f00,0xcccc0000cccc0000,0xeeaaeeaaeeaaeeaa,0xfffffafafffffafa,0xff00aa00ff00aa,0xaaeeaaeeaaeeaaee,0xfcfc0000fcfc,0xffffffff0000f0f0,0xfc00fc00fc00fc00,0xee00ee00ee00ee,0xfffffff0fffffff0,0xffffff00f0f0f000,0x3333330033333300],[0x5050505050505050,0x5555000055550000,0xffff0000cccc,0x5555505055555050,0xff003300ff003300,0xffffccccf0f0c0c0,251662080,0xffffffffaaaaaaaa,3435973836,0xffaaffaafaaafaaa,0xfffffffffc00fc00,0xffff0000ffff0f00,0xa0a0a0a0a0a0a0a,0xe0e0e0e0e0e0e0e,0xcccc8888cccc8888,0xffff0000fcfc],[4008636142,0xf0f0a0a0f0f0a0a,0xff00aa00ff00aa00,0x5550555055505550,0xff000000ff000000,0x3333333333003300,0xccc0ccc0ccc0ccc0,0xcccccc00cccccc00,0x3333000033330000,0xffffffffcc00cc00,0xff00ff00f000f0,0xf0f0f000f0f0f000,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a,0xfff00000fff0,0xccccffffccccfcfc],[0xccccccccc0c0c0c0,252645120,0xfffffffff000f000,0xffffff0000000000,0xaeaeaeaeaeaeaeae,56294136361008,0xff00ffffff00fff0,0xffffffff0000cccc,0xfcf0fcf0fcf0fcf0,0xffffcc00ffffcc00,0xffffffffffffcccc,0xff00ffccff00ffcc,0xf0f00000f0f0000,0xffff0000fcfc0c0c,0xffffccccff00cc00,0x3300ffff3300f3f0],[0xffff0000ffff0c0c,0xffffffffee00ee00,0xffffffffff00cc00,4294905600,0xeeeeee00eeeeee00,0xbb00bb00bb00bb00,0xff000000ff000f00,0xcc44cc00cc44cc,0x8888cccc8888cccc,0xf300f300f300f300,4294914816,0xaaaaaaaaeeeeeeee,0xeeeeeeeeeaeaeaea,0xaaaaffffaaaafafa,0xfffffffffffff0f0,0x5555555550505050],[0x8888888888888888,0xc0c0c0c0c0c0c0c0,0x88cc88cc88cc88cc,0x44004400440044,0xaaffaaaaaaffaaaa,0xfff00000fff00000,0x3322332232223222,0xff00ff00ffffff00,0xff001100ff001100,0xffffffff0000eeee,0xff000000f000,0xff00ff00cc00cc00,0x3330333033303330,0xffff0000ffffcccc,0xf0fff0faf0fff0fa,0x5555550055555500],[0xeeeeeeaaeeeeeeaa,0xff00cc00ff00cc,0xfcfcf0f0fcfcf0f0,0xf0000000f0000,0xffffffff0e0e0e0e,0xffffffffff00fff0,0xffff0000fafa,0xeeee0000eeee0e0e,0xeeeeeeeee0e0e0e0,0xffff0f00ffff0f00,0xffffffff0000fcfc,0xfeaafeaafeaafeaa,0xfffffffffafafafa,0xffccccccffcccccc,0xf0f0c0c0f0f0c0c,0xf0f0f0f0c0c0c0c],[0xffff4444ffff4444,0xa0a0a0a0a0a0a0a0,0x5454545454545454,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xf0fcf0fcf0fcf0fc,0xfafa0000fafa,0xfcfcf8f8fcfcf8f8,0xcccc00cccccc00cc,0xffffffaaffffffaa,0xffcc0000ffcc,0xccffccccccffcccc,0xccccccc0ccccccc0,0xaaafaaaaaaafaaaa,0xf0f0fcfcf0f0fcfc,0xeeeeaaaaeeeeaaaa],[0xeeee0000eeee0000,0xffff3300f3f03300,0xfcfcfcfcfc00fc00,0xffff3300ff003300,0xff00ff00fc00fc,0xfcfcfc00fcfcfc00,0xffffffff0f000f00,0xffffffff0000ff00,0xffaaffaaf0a0f0a0,0xfffffc00fffffc00,0xffffffff0c0c0c0c,0x5555444455554444,202116108,0xffffffccffffffcc,0xeaeaeaeaeaeaeaea,0x3030303030303030],[0xf4f4f4f4f4f4f4f4,0xf0c0f0c0f0c0f0c,0xaaaa0000aaaa,0xcccccc88cccccc88,0xff33aa22ff33aa22,0xffff00ccffff00cc,0xaaaaffaaaaaaffaa,0xffff5500ffff5500,0xf0f00000f0f0,0xffccff00ffccff00,0xf0fff0f0f0fff0f0,0xcc00cccccc00cccc,0xccccc000ccccc,0xf5f5f0f0f5f5f0f0,0x3322332230203020,0xffffaaaafefeaeae],[0xcccccccccfcccfcc,0xff22ff22f222f222,4244438016,0x3300333333003330,0xffccffccfcccfccc,0xf0f0f0c0f0f0f0c,4294967244,0xf0fff0fff0fcf0fc,235802126,4293984240,0xffff0000fff0,0xeeeeeeeeee00ee00,64764,0xcccc0000c0c0,0xfffffffff300f300,4294904844],[0xff33ff33f030f030,0xffffffffff003300,0xffffffffffff3300,4278242304,0xff00ff00ff00cc00,0xf0f0f0f0fcfcfcfc,0xaa00aa0aaa0aaa,0xffff0000ffff3300,0xccff0000ccff0000,0xffffee00ffffee00,0xfc00fc00fc00fc,0xfffffcfcfffffcfc,0xffffffffffccffcc,0xf3f0f3f0f3f0f3f0,0xff00ff00cc00cc,0xfffffffffff0fff0],[0xffff0000ffffff00,0xccccccccffffcccc,0xffff0c0cffff0c0c,855651072,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8,0xaa00aa00aa00aa,0xf0a0f0a0f0a0f0a0,0xf030f030f030f030,0xffff00eeffff00ee,0xffccff88ffccff88,0xff00fa00ff00fa00,0xff00fa00ff00fa,0xff00ffeeff00ffee,75058848482372,0xccccffccccccffcc],[0xcccccc00cccccc,0x5555555055555550,0xa0f0a0a0a0f0a0a,0xfcfcfcf0fcfcfcf0,0xff0fff00ff0fff00,0xeeeaeeeaeeeaeeea,0xfffafffafffafffa,0xc000c000c000c,0xff33ff00ff33ff00,0xee00ee0eee0eee,0xccddccddc0d0c0d0,0xfcfc0000fcfc0c0c,0xffff3300f0f03000,0xccff0000c0f0,0xffffffff3300f3f0,0xffffff00fcfcfc00],[0xffaaffaafeaafeaa,0xffffffccfcfcfccc,0xccff0000ccfc,0xaaaaffaaaaaafaaa,0xfff0ccc0fff0ccc0,0xf100f100f100f100,0xffffffffbb00bb00,4294919236,0xff004400ff004400,0xbbbbbbbbb0b0b0b0,0xffffffff55005500,4294945450,4294953984,0x2aa02aa02aa02aa,4227922944,0x33ff33ff30f030f0],[0xffccffccf0c0f0c0,0x5555110055551100,0xffff00003300,0xccffccffc0f0c0f0,0xffff3333f0f03030,0xff00ff0033003300,0xdddddddddcdcdcdc,0x330033003f003f00,0xaaaaaaaaaeaeaeae,0xff00ff00f300f300,0xcccc0000cccc0c0c,0xffffff00fffff000,0xccffccffccfcccfc,0xff00ff00ff00f000,0xff000000f0,4291624908],[0xcfcccfcccfcccfcc,0xf0000000f00,65280,0xffff0000ff00,0xffff3322ffff3322,0xffffffff33223322,0xffff0000aaaa,0xffffffffeeeeeeee,0xff000000ff003300,0xf2f2f2f2f2f2f2f2,0x4c4c4c4c4c4c4c4c,0x3232323232323232,0xf8f8f8f8f8f8f8f8,0xcceecceecceeccee,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0],[0x8c8c8c8c8c8c8c8c,0xc4c0c4c0c4c0c4c,0x5054505450545054,0x404040404040404,0x4400440044004400,0x5544554455445544,0xcc04cc00cc04cc,0x5500554455005544,0xff00ff44ff00ff44,0xaaffaafaaaffaafa,0xccccc8c8ccccc8c8,0xfef0fef0fef0fef0,0xee000000ee,0xeeee00eeeeee00ee,0x5500ddcc5500ddcc,0x33ff22aa33ff22aa],[0xfcf00000fcf0,0xffaa0000ffaa,93458488382720,0xff330000ff330000,0xccccc0c0ccccc0c0,0xff00f000ff00f0,0xf5f5f5f0f5f5f5f0,0xf8f8fcfcf8f8fcfc,0xffffccc0ffffccc0,0xccc0ccccccc0cccc,0xfcf0fcfcfcf0fcfc,0xe0e0a0a0e0e0a0a,0xa0a0e0e0a0a0e0e,0xfffaaaaafffaaaaa,0xafafaaaaafafaaaa,0xccc8ccc8ccc8ccc8],[0xaaaeaaaeaaaeaaae,0x888c888c888c888c,0xaaaafffaaaaafffa,0xffff8888ffff8888,4092605184,0xaaaa0202a2a2,4244376588,0xffff1111ff001100,0xee0e0e0eee,0x332233223f2a3f2a,0xffff000033000300,0xffffccccff00cf00,0xffff3300ffff3f00,0xffff0000ff000300,0xaa00aa02aa02aa,0xffffff00fffffc00],[0xffff0000ff000c00,0xfffffffff100f100,0xffffffffff001100,0xffff0000ffff0e0e,0xffff1111f0f01010,4294967280,0xffffff000f0f0f00,0xffff0000ffff00,0xffffffff0f0f0f00,0xf0f0f0f0f0f0f00,4042321920,0xf0f00000f0f0f00,0xffaa0000ffaa0f0a,16515324,0xff00ffffff00fffc,50529024],[0xcc00cc00ffffcc00,0x33003300ffff3300,0xffffccccf0ffc0cc,1431651396,0xffffffffaaaaeeee,0xffff3333ff003300,0xf000f000fc00fc00,0x2222333322223232,0xaaaaeeeeaaaaeaea,0xff00ffccff00ffc0,0xff003300ff003f00,0xeeeeaaaaeeeeaeae,0x3333333332323232,0xff00ff00fa00fa00,0xffffccccffffc0c0,0xcc00cc00cf00cf00],[0xeeeeeeeeeeaaeeaa,0xff00ff0f000f00,0xffff0e0effff0e0e,0xee000000ee00,3993038336,61166,0xeee0eee0eee0eee0,0xeeeeee00eeeeee,0xee00eeeeee00eeee,0xeeeeeeee0000eeee,0xfffcfffcfffcfffc,0xcc00ff00cc00ff00,0xf0f0fefef0f0fefe,0xffffffffffffff00,0xf0f0fff0f0f0fff0,0xf0f0f0f0f000f00],[0xccccccccffccffcc,0xf0f0f0f0fff0fff0,0xff00ff000000ff00,0xffffbb00ffffbb00,56221121917730,857879330,0xff000300ff000300,0xfffff300fffff300,0xff000c00ff000c00,4278203136,858993408,0xffaaffaaeeaaeeaa,0xffffff00ffff3300,0xff000000ff00cc00,0x3333333333303330,0x3333333333333030],[0xffff3333ffff3030,93823560601680,0xcccccccccc00cc00,0xffff3333ffff3300,56075093029632,0xcececececececece,0xaaa0aaa0aaa0aaa0,0x7070707070707070,0xd0d0d0d0d0d0d0d0,0xecececececececec,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0xe0e0e0e0e0e0e0e0,0xdcdcdcdcdcdcdcdc,0xff88ff88ff88ff88,0x7700770077007700],[0xcc44cc44cc44cc44,0xf0faf0faf0faf0fa,0xf000a000f000a00,0xf000a000f000a,0x4444cccc4444cccc,0xfafaf0f0fafaf0f0,0xaaaa2222aaaa2222,0x4040404040404040,0xaafaaafaaafaaafa,0xcc0ccc0ccc0ccc0c,0xf000f000f000f0,0xcc00fefacc00fefa,0x55ff55aa55ff55aa,0x33ff32fa33ff32fa,0xaa00af00aa00af00,0xaaeeeeeeaaeeeeee],[0xaaaafefaaaaafefa,0xdd55dc50dd55dc50,0xffaaffeeffaaffee,0xcc008800cc0088,0xfff0faf0fff0faf0,0xcccc88cccccc88cc,0xcc00cc44cc00cc44,0x5450545054505450,0x33cc33cc33cc33cc,0xaa00ee00aa00ee,0xeeeeaaeeeeeeaaee,0xccc0ccc0ccc0ccc,0xf000f000f000f000,0x55ff50f055ff50f0,0x88aa88aa88aa88aa,0xaaaaaa00aaaaaa],[0xaa00aaaaaa00aaaa,0xcccc4400cccc4400,0x33ff30f033ff30f0,0xcc0ccc00cc0ccc,0xaaff0000aaff0000,0x33ff000033ff0000,0xcc000000cc0000,0xff00f000ff00f000,0xf0f4f0f4f0f4f0f4,0x4040444440404444,0x4444440044444400,0xfefefafafefefafa,0xfafafefefafafefe,0x505050005050500,0xf0f0f0a0f0f0f0a,0xc0c0c4c4c0c0c4c4],[0xcc44cc00cc44cc00,0xf050f000f050f00,0x5544550055445500,0xf0c0f000f0c0f00,0x5050545450505454,0xfffa0000fffa,0xffff5550ffff5550,0xffff000cffff000c,0xcccc000ccccc000c,0x88888c8c88888c8c,0xeeeeeaeaeeeeeaea,0x8c8c88888c8c8888,0xeaeaeeeeeaeaeeee,0x5505550055055500,0xcc0ccc00cc0ccc00,0x888888cc888888cc],[0xafafafaaafafafaa,0xc0c0c0ccc0c0c0cc,0x88cc888888cc8888,0xeeaaeeeeeeaaeeee,0x7777000077770000,0xffff2222ffff2222,0xffff0a0affff0a0a,0xff55ff00ff55ff00,0xc0c0ccccc0c0cccc,0xffffccccfcfccccc,0xffffffeefefefeee,0xff00ff00f0f0f000,0xfefeaaaafefeaeae,0x202aaaa0202a2a2,0xccffccffcc00cc00,0xffff0000ff000500],[0xffffffffff00fffc,4294966272,0xff00ff00fffffc00,0xff00ff00fcfcfc00,0xffff3333fcfc3c3c,16711692,0x3333332232323222,4244438220,0xffff00ffff000f00,0xffffffff33003330,0xeeee2200eeee2200,0xffee3300ffee3300,0xf030f000f030f00,0xf0f0f0fef0f0f0fe,0xffffffff000000ee,0xf0e0f000f0e0f00],[0xfff01110fff01110,0xffffffffeeeeee00,4008635904,0xf000f000f0f0f00,0xfffffffff400f400,0xffffffffff004400,0xffff0302ffff0302,0xfcfc0000fcfc5454,0xccff0000ccee,0xffffffffff000300,0xfefefeaafefefeaa,0xfffffffffcfcfc00,0xfcfc0000fcfcfc00,0xffffffffff000c00,0x3333332233333322,0xffffffff55551100],[0xffff0000f3f0,0xffffccccfafac8c8,0xff00ff00fc30fc30,0xf0f0f000fcfcfc00,0xffffffff0000fafa,0x333333333f003f00,0xff000000ff000c,0x3333333330003000,0xffffffaafafafaaa,0xccccccccc0f0c0f0,0xffff0000f000,0xfffffffffcccfccc,0xff00ff00fffff000,0xfffffffff0f0,0xffffffffff000f00,0xffffffffaaaafafa],[4278193920,0xff00ff000000f0,0xaaaaaaaaeeeeeeaa,0xf0f0f0f0fcfcfcf0,0xe000e000e000e00,0xff0eff0eff0eff0e,0xe000e000e000e,0xe0e00000e0e,0x11ff000011ff0000,0xf0fef0fef0fef0fe,0xffffffff00ee00ee,15597806,0xffeeff00ffeeff00,0x1100ff001100ff00,0xe0eee0eee0eee0ee,0xeeeeeeee00ee00ee],[0xf400f400f400f400,0xf4f40000f4f4,4109694196,0xbb000000bb00,3137387264,0xffffffffffff4444,0xbbb0bbb0bbb0bbb0,0xff444444ff444444,0xbbbbbb00bbbbbb00,0x44ff444444ff4444,0xbbbbbbbbbb00bb00,0x44444444ffff4444,0xfca8fca8fca8fca8,0xf3a2f3a2f3a2f3a2,0xf3f2f3f2f3f2f3f2,0x302030203020302],[0xffaacc88ffaacc88,0xffaa3322ffaa3322,0xffaaffaacc88cc88,0xffaaffaa33223322,0xffffffff0f0a0f0a,252317450,0xffaaffaa0f0a0f0a,0x3130313031303130,0x3333110033331100,0xcfcfcececfcfcece,0xccffcceeccffccee,0xcfcfcfcfcececece,0xccffccffcceeccee,0xccccffffcccceeee,0xfc000000fc00,4294966524],[0xaaaafefeaaaafefe,0xff00ff0003000300,0xffff0000fffffcfc,0xf3000000f300,4076925696,0xffffffffffff0c0c,0xff00ff000c000c00,0xffff00000c0c,0xf3f3f300f3f3f300,0xf3f3f3f3f300f300,4243651824,0x5555440055554400,0xffffffffffffcc00,0xffffffffeeaaeeaa,0xfffffffffcf0fcf0,0xffff0000cc00],[0x33ff330033ff3300,0xccffcc00ccffcc00,0xfffffffff0fcf0fc,4043108604,0xcc00ccf0fcf0fc,0xf3f00000f3f0,4092654576,0xffffbbaaffffbbaa,0xfffff3f0fffff3f0,0xf0f03000f0f0300,0xffffffffbbaabbaa,0x5555555511001100,0xfffffffff3f0f3f0,0xf0f0f0f03000300,0xff00ee00ff00ee00,56281251459888],[0xf000c000f000c00,0xff00fc00ff00fc00,0xf000f300f000f300,0xffffffff0f0f0c0c,0xfff0fcf0fff0fcf0,56294136361728,0xff00ff0000003300,0xf000fc00f000fc00,4042325244,0xff00ff000000cc00,0xfff03330fff03330,0xff00ff00ee00ee00,0xffff0000eeee,0xfff0fff0ccc0ccc0,858796848,0xf000f000f300f300],[0xffff0f0fffff0c0c,0xffffff00cccccc00,0xff000000cc00,0xfff0fff0fcf0fcf0,0xaa00aa22aa22aa,0xffffff00ffffcc00,0xf0f0fffff0f0fcfc,0xaaaaffffaaaaeeee,0xf0f00000fcfc,0xff0000003300,0x5555000055554444,0xfff0fff033303330,0xffffff0033333300,0xffff3330ffff3330,0xffffffff33303330,0x3333333033333330],[3486306252,0x3333030033330300,0x3333333303000300,0xaa00aa00af00af00,0xffff5555ffff5050,0xffffffff33333300,0x3333333333333300,3435973632,0xaaaaeeaaaaaaeeaa,0x3030333030303330,0x3333333300003300,0xaaaaaaaaeeaaeeaa,0x3030303033303330,0x3333000033333300,0xcc00cc00ff00cc00,0x3300330033333300],[0xff44ff44ff44ff44,0xffffffff44444444,4289396650,0x3333222233332222,0x3333333322222222,0xf0f0f0f0a0a0a0a,0xff00ff00aa00aa00,0xff00ff00aa00aa,0xff0cff0cff0cff0c,0xffffffff00cc00cc,0x3300ff003300ff00,0xffffeeeeffffeeee,0x5555555544444444,0xff00ff00ffccffcc,0xcc000000cc00,3422604288]]
def WP:=[[16,18,17,20,0,19,21,23,22,6,7,5,24,4,26,3],[25,2,30,27,31,32,33,29,35,8,28,36,39,34,40,41],[37,42,44,45,46,38,49,43,50,51,54,52,53,47,55,56],[48,57,59,58,60,61,62,63,64,66,68,67,71,69,73,65],[75,76,72,74,78,79,80,77,82,81,84,85,86,88,83,94],[95,96,92,93,70,89,98,99,100,90,101,91,102,103,104,97],[106,107,108,109,110,111,112,113,114,116,117,118,115,105,119,120],[123,124,125,126,131,132,133,135,130,87,137,138,139,140,141,142],[143,144,145,147,148,121,149,136,150,127,151,128,129,154,134,122],[155,156,146,159,160,161,162,163,164,165,166,153,167,168,169,170],[171,174,175,177,178,179,180,182,158,186,188,190,191,192,193,194],[195,152,196,197,198,199,200,202,203,172,204,173,205,176,206,207],[208,209,210,181,211,183,212,213,214,184,185,215,216,187,217,218],[219,220,189,221,222,223,224,225,226,227,228,229,230,232,233,234],[235,236,237,201,239,240,242,243,244,245,246,247,248,250,251,252],[253,254,255,256,257,157,258,259,260,261,262,263,264,265,266,267],[268,270,271,272,273,274,275,276,277,278,279]]
def s0T:=0x1e1e1e1e1e1e1e1e
def s0R:=[0,1,2]
def s0E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:=[[0,1,2,3,4]]
def s0d1:=mD WD WP 3 3 [1844]
def s0x1:=t16 s0d1
def s0d2:=mD WD WP 13 19 [0x17340b6b6b30b6d11b4]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 4:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s0C1 s0K1
  have l1:=lSF2 s0d1 0 [] (dH s0P 0 0 []) c (LN0 true s0T 0)
  have n1:1=s0d1.length:=by decide +kernel
  have l2:=lSF2 s0d2 1 s0x1 (dH s0P 2 2 [0]) c l1 n1
  have n2:5=s0d2.length:=by decide +kernel
  have l3:=lSF2 s0d3 5 s0x2 (dH s0P 5 5 [4660]) c l2 n2
  exact lSr2 s0B l3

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
def s1d2:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 3:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s1C1 s1K1
  have l2:=lSF2 s1d2 0 [] (dH s1P 0 0 []) c (LN0 true s1T 1)
  exact lSr2 s1B l2

def s2T:=0xacacacacacacacac
def s2R:=[0,1,2]
def s2E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:List (List Nat):=[]
def s2d2:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 3:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s2C1 s2K1
  have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
  exact lSr2 s2B l2

def s3T:=0x3e3e3e3e3e3e3e3e
def s3R:=[0,1,2]
def s3E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 14 [0xfd1494fd1c534]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 15 20 [0x734b30b403d24f17034]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s3C1 s3K1
  have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
  have n1:2=s3d1.length:=by decide +kernel
  have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1 n1
  have n2:4=s3d2.length:=by decide +kernel
  have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2 n2
  exact lSr2 s3B l3

def s4T:=0x2828282828282828
def s4R:=[0,1,2]
def s4E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:=[[0,1,2,3]]
def s4d1:=mD WD WP 6 13 [0xf46f684f17b34]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 12 21 [0xf46134b3b6f68104f17b6]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 4:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s4C1 s4K1
  have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
  have n1:2=s4d1.length:=by decide +kernel
  have l2:=lSF2 s4d2 2 s4x1 (dH s4P 4 4 [257]) c l1 n1
  have n2:4=s4d2.length:=by decide +kernel
  have l3:=lSF2 s4d3 4 s4x2 (dH s4P 4 4 [291]) c l2 n2
  exact lSr2 s4B l3

def s5T:=0xaec0aec0aec0aec
def s5R:=[0,1,2,3]
def s5E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[2,0,4,6,5,1,3,7,8]]
def s5d3:=mD WD WP 5 9 [67943924516]
def s5x3:=t16 s5d3
def s5d4:=mD WD WP 17 20 [0x132d841032bc4c110324]
def s5x4:=t16 s5d4
def s5d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 6:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zS 1 s5B s3B s3L (zS 0 s5B s4B s4L (zE 1 3 s5B s4B s4L (zS 0 s5B s2B s2L (zN))))
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048] [1,2,16,256,1024,4096,8192,16384,32768] s5C1 s5K1
  have l3:=lSF2 s5d3 0 [] (dH s5P 0 0 []) c (LN0 true s5T 2)
  have n3:1=s5d3.length:=by decide +kernel
  have l4:=lSF2 s5d4 1 s5x3 (dH s5P 8 8 [290468192]) c l3 n3
  have n4:3=s5d4.length:=by decide +kernel
  have l5:=lSF2 s5d5 3 s5x4 (dH s5P 23 25 [0x10122122121210e330e04748]) c l4 n4
  exact lSr2 s5B l5

def s6T:=0xbcbcbcbcbcbcbcbc
def s6R:=[0,1,2]
def s6E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:List SD:=[]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,1,2,3]]
def s6d1:=mD WD WP 6 14 [0xfd1c704fd14a34]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 10 20 [0xf46034d1b6f68b6f0bb6]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 4:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zN
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s6C1 s6K1
  have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
  have n1:2=s6d1.length:=by decide +kernel
  have l2:=lSF2 s6d2 2 s6x1 (dH s6P 2 2 [1]) c l1 n1
  have n2:4=s6d2.length:=by decide +kernel
  have l3:=lSF2 s6d3 4 s6x2 (dH s6P 4 4 [291]) c l2 n2
  exact lSr2 s6B l3

def s7T:=0x1a1a1a1a1a1a1a1a
def s7R:=[0,1,2]
def s7E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:List SD:=[]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,1,2,3]]
def s7d1:=mD WD WP 6 10 [136320090932]
def s7x1:=t16 s7d1
def s7d2:=mD WD WP 13 21 [0x1734d11b41f47b4f841b4]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 4:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zN
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s7C1 s7K1
  have l1:=lSF2 s7d1 0 [] (dH s7P 0 0 []) c (LN0 true s7T 0)
  have n1:2=s7d1.length:=by decide +kernel
  have l2:=lSF2 s7d2 2 s7x1 (dH s7P 2 2 [1]) c l1 n1
  have n2:4=s7d2.length:=by decide +kernel
  have l3:=lSF2 s7d3 4 s7x2 (dH s7P 4 4 [291]) c l2 n2
  exact lSr2 s7B l3

def s8T:=0x1818181818181818
def s8R:=[0,1,2]
def s8E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s8d2:=mD WD WP 52 105 [0xf4673410fd149410fd1c8410f8541fbd041fd1c934fd14a1b41fbeb4fd14b1b4f17f0b040f8334fd1ca0b4fd1cbb6f69b6d3f8414]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 44 68 [0xf461034107b2b310b2d1b6f68b6103d24f171034f0bb61f47b4103b94d31034f84b6]
def s8x3:=t16 s8d3
def s8d4:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 5:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s8C1 s8K1
  have l2:=lSF2 s8d2 0 [] (dH s8P 0 0 []) c (LN0 true s8T 1)
  have n2:15=s8d2.length:=by decide +kernel
  have l3:=lSF2 s8d3 15 s8x2 (dH s8P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s8d3.length:=by decide +kernel
  have l4:=lSF2 s8d4 12 s8x3 (dH s8P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s8B l4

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
def s9d1:=mD WD WP 6 14 [0xfd1cc4fd1cd34]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 11 19 [0x734b30b4f68b6f0bb6]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [4148]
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

def s10T:=0x2c802c802c802c8
def s10R:=[0,1,2,3]
def s10E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(43690,4,[1,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,1,3],false),(3855,4,[0,1,3],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[]),(3,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[0,3,2,5,1,4,6,7]]
def s10d3:=mD WD WP 10 14 [0xf861024c3ba134]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 20 25 [0x1c603241032d84c310324bab6]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 6:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 1 s10B s7B s7L (zE 0 3 s10B s8B s8L (zE 1 2 s10B s9B s9L (zS 0 s10B s4B s4L (zN))))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [8,64,128,512] [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768] s10C1 s10K1
  have l3:=lSF2 s10d3 0 [] (dH s10P 0 0 []) c (LN0 true s10T 2)
  have n3:2=s10d3.length:=by decide +kernel
  have l4:=lSF2 s10d4 2 s10x3 (dH s10P 10 10 [17737721139]) c l3 n3
  have n4:4=s10d4.length:=by decide +kernel
  have l5:=lSF2 s10d5 4 s10x4 (dH s10P 15 18 [0xe510e2112253671e1]) c l4 n4
  exact lSr2 s10B l5

def s11T:=0x9898989898989898
def s11R:=[0,1,2]
def s11E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:List SD:=[]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,1,2,3]]
def s11d1:=mD WD WP 6 12 [0xfd14b14f6904]
def s11x1:=t16 s11d1
def s11d2:=mD WD WP 16 22 [0x10d24f0b10410b94f84104]
def s11x2:=t16 s11d2
def s11d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 4:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zN
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s11C1 s11K1
  have l1:=lSF2 s11d1 0 [] (dH s11P 0 0 []) c (LN0 true s11T 0)
  have n1:2=s11d1.length:=by decide +kernel
  have l2:=lSF2 s11d2 2 s11x1 (dH s11P 2 2 [1]) c l1 n1
  have n2:4=s11d2.length:=by decide +kernel
  have l3:=lSF2 s11d3 4 s11x2 (dH s11P 4 4 [291]) c l2 n2
  exact lSr2 s11B l3

def s12T:=0x8e8e8e8e8e8e8e8e
def s12R:=[0,1,2]
def s12E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:List (List Nat):=[]
def s12d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 4:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s12C1 s12K1
  have l3:=lSF2 s12d3 0 [] (dH s12P 0 0 []) c (LN0 true s12T 2)
  exact lSr2 s12B l3

def s13T:=0x98fa98fa98fa98fa
def s13R:=[0,1,2,3]
def s13E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:=[(65280,4,[0,1,2],false),(61680,4,[3,0,1],true),(50115,4,[0,1,3],false),(13107,3,[2,0,3],false)]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(3,0,2)]),(3,[])]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,3,4,5,6,7,11,12,15],[0,2,8,9,10,13,14])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,1,5,3,4,2,6,7]]
def s13d3:=mD WD WP 5 6 [1104948]
def s13x3:=t16 s13d3
def s13d4:=mD WD WP 14 19 [0x107324b310b2f0b10b0]
def s13x4:=t16 s13d4
def s13d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 6:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zS 8 s13B s11B s11L (zS 4 s13B s4B s4L (zE 1 2 s13B s12B s12L (zS 0 s13B s1B s1L (zN))))
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,64,128,2048,4096,32768] [1,4,256,512,1024,8192,16384] s13C1 s13K1
  have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
  have n3:1=s13d3.length:=by decide +kernel
  have l4:=lSF2 s13d4 1 s13x3 (dH s13P 8 8 [538251571]) c l3 n3
  have n4:3=s13d4.length:=by decide +kernel
  have l5:=lSF2 s13d5 3 s13x4 (dH s13P 13 17 [0x42641e270e11e10e7]) c l4 n4
  exact lSr2 s13B l5

def s14T:=0xaefcaefcaefcaefc
def s14R:=[0,1,2,3]
def s14E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,2,3,1]]
def s14d3:=mD WD WP 9 12 [0xbd032413b9b2]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 5:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 0 s14B s1B s1L (zS 0 s14B s2B s2L (zN))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  have n3:2=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 2 s14x3 (dH s14P 4 4 [291]) c l3 n3
  exact lSr2 s14B l4

def s15T:=0xa8aea8aea8aea8ae
def s15R:=[0,1,2,3]
def s15E:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(3855,4,[0,1,3],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,15,13,14]]
def s15d3:=mD WD WP 65 118 [0x10fd14c24103fd1ce4fd1cf1034f18102410dc34f0610b21fd14d3241fd1d0b410fd1d1b21fd14e3b2f571b410fd14fb210f34b2f8610b2c3ba134]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 49 70 [0xf4610324107b2b310b2d1b6f6ab61032cc4fbf10324bdb61c6b41032d84c310324bab6]
def s15x4:=t16 s15d4
def s15d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 6:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 0 s15B s12B s12L (zN)
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,32,128,2048,8192,32768] [1,16,64,256,512,1024,4096,16384] s15C1 s15K1
  have l3:=lSF2 s15d3 0 [] (dH s15P 0 0 []) c (LN0 true s15T 2)
  have n3:15=s15d3.length:=by decide +kernel
  have l4:=lSF2 s15d4 15 s15x3 (dH s15P 22 28 [0x102304567890ab0b10b300b4b2b2]) c l3 n3
  have n4:12=s15d4.length:=by decide +kernel
  have l5:=lSF2 s15d5 12 s15x4 (dH s15P 18 23 [0x12340e156780e39ab0b10e3]) c l4 n4
  exact lSr2 s15B l5

def s16T:=0xaaafe4ecaaafe4ec
def s16R:=[0,1,2,3,4]
def s16E:=[(0,4,5),(1,0,2),(2,1,5),(3,3,11),(4,0,16)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(3435973836,6,[3,4,2,0],true),(252645135,6,[4,0,1,3],false),(84215045,3,[1,4,3],false),(65280,3,[2,1,0],false),(3342387,3,[0,4,2],false),(3422604288,4,[4,2,0],true),(16711935,5,[0,1,4,2],false),(2576980377,6,[0,4,2,3],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,0),(3,4,2)]),(2,[]),(0,[(0,3,1),(1,4,2)]),(3,[]),(1,[(2,2,0)]),(4,[]),(0,[(1,3,1),(3,2,4)]),(1,[(1,1,0),(0,3,4)]),(1,[(1,1,0),(3,3,4)]),(5,[]),(6,[]),(0,[(1,3,1)]),(1,[(1,1,0)]),(0,[(2,3,1)]),(7,[]),(1,[(3,1,0)]),(1,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[2,3,5,6,7,10,13,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,4,8,9,11,12,20,22,24,26,28,30])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[4,2,0,5,6,1,10,11,13,17,20,18,19,21,22,12],[16,25,3,7,8,9,23,24,14,15,26,27]]
def s16d4:=mD WD WP 20 43 [0xbbf241254f2410f1bb0f01f2410b0fd1d2b6fd1d3b6]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 54 88 [0xfd1d41325410fd1d5b2bb1325bf4f2410b2f2410254103f1b5bf4f01103b0f87bb13254bb1dbb2bbfd1d61b2]
def s16x5:=t16 s16d5
def s16d6:=mD WD WP 26 36 [0xf6b10325410325bf4f87103254f0eb6bb1b2]
def s16x6:=t16 s16d6
def s16d7:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 8:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 2 s16B s10B s10L (zS 0 s16B s13B s13L (zS 0 s16B s1B s1L (zS 8 s16B s2B s2L (zS 0 s16B s2B s2L (zS 10 s16B s7B s7L (zS 0 s16B s14B s14L (zE 0 1 s16B s15B s15L (zN))))))))
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 18 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [4,8,32,64,128,1024,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,16,256,512,2048,4096,1048576,4194304,16777216,67108864,268435456,1073741824] s16C1 s16K1
  have l4:=lSF2 s16d4 0 [] (dH s16P 0 0 []) c (LN0 true s16T 3)
  have n4:5=s16d4.length:=by decide +kernel
  have l5:=lSF2 s16d5 5 s16x4 (dH s16P 29 39 [0x225511b70113b0405b1ab2b3b8b0b9b104baa04]) c l4 n4
  have n5:10=s16d5.length:=by decide +kernel
  have l6:=lSF2 s16d6 10 s16x5 (dH s16P 142 48 [0x1e12e014b0511b1115311061107101011001e0010e0b4a42428e1583858b2b34bb7040bc61e2224511510141b41e00bdb6110b4002e004be5b5050e11e0010e1,0xb5b504bf4c03e140042e03e140040ab6030303303e0030e1]) c l5 n5
  have n6:5=s16d6.length:=by decide +kernel
  have l7:=lSF2 s16d7 5 s16x6 (dH s16P 32 38 [0x2e139937667b0b1ab22e9b3236937939397676]) c l6 n6
  exact lSr2 s16B l7

def s17T:=0xbebebebebebebebe
def s17R:=[0,1,2]
def s17E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:List SD:=[]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0,1,2,3]]
def s17d1:=mD WD WP 6 10 [0xf0b74d1d24]
def s17x1:=t16 s17d1
def s17d2:=mD WD WP 15 20 [0x1734d11b410d24f0b104]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 4:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zN
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s17C1 s17K1
  have l1:=lSF2 s17d1 0 [] (dH s17P 0 0 []) c (LN0 true s17T 0)
  have n1:2=s17d1.length:=by decide +kernel
  have l2:=lSF2 s17d2 2 s17x1 (dH s17P 4 4 [272]) c l1 n1
  have n2:4=s17d2.length:=by decide +kernel
  have l3:=lSF2 s17d3 4 s17x2 (dH s17P 4 4 [291]) c l2 n2
  exact lSr2 s17B l3

def s18T:=0xe8e8e8e8e8e8e8e8
def s18R:=[0,1,2]
def s18E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:List (List Nat):=[]
def s18d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s18C1 s18K1
  have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
  exact lSr2 s18B l3

def s19T:=0xace8ace8ace8ace8
def s19R:=[0,1,2,3]
def s19E:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(65280,3,[0,1,2],false)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,1),(1,0,2)]),(1,[(2,0,1),(2,0,2)]),(0,[(1,0,1),(2,2,0)]),(1,[(0,0,1),(0,0,2)]),(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(1,[(0,0,1)])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[5,4,6,7,8,9,16,10,11,17,18,22,25,0,1,23],[24,27,12,13,19,20,21,26,28,30,31,32,33,47,14,15],[29,34,35,37,38,44,45,49,50,2,3,36,39,40,41,42],[43,46,48,51,52,53,54,55,56,57,58,59,60,61,62]]
def s19d3:=mD WD WP 92 47 [0xf48f0b034f48d31b21fbec6b2f0703d24c3fd150134f0bf270b2f0b0fc0cc4f28f0b0b2f0b0f0234fd15113241f47f2734f2e03cc4fd1511b4d3f57134bd0f83,0xb2d31f07b2c3d31f884c3d31fc14fd1520324c3fd152034]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 215 102 [0xfd1d710324103f85b0fd153103b01fbdb4fd154d11034f48b6f48b4d1f0b0324d3d11b2f0b03d2b01fbe03b01c603d24c31b4fd15010324f0b032cc4f0b03b0f,0xb1c6034c3f0b1b21f27032410fc0b2f2810b21f4703cc4d31b41f27b41f2703410fc03cc4f2810b2f571034bd1f47b4d3bd1b210f83324d31f47b21f2e0b2c3,0xd31b2c3d313410f02b21f070324103f88b010fc13b0c31f07034b6c3103f884c310fc134f1c103241f21b41fd1d8b41fd1d9b4]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 68 89 [0xd110324103d2b0f0b103b01032cc4103b0bd10341f470324d31b41c6034c310324c310341032bc4fd1da10324]
def s19x5:=t16 s19d5
def s19d6:=mD WD WP 5 5 [66340]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 7:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zS 2 s19B s17B s17L (zS 0 s19B s4B s4L (zS 0 s19B s18B s18L (zS 8 s19B s2B s2L (zN))))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,64,128,1024,2048,8192,32768] [1,2,4,16,256,512,4096,16384] s19C1 s19K1
  have l3:=lSF2 s19d3 0 [] (dH s19P 8 16 [0xb2b3ceb2b2cfb3b3]) c (LN0 true s19T 2)
  have n3:20=s19d3.length:=by decide +kernel
  have l4:=lSF2 s19d4 20 s19x3 (dH s19P 160 74 [0x1023202450782524564916b739b813aa1b9c33ba003300b2b2bb6b0b4b561bab71221b122022c4bcb63b89200488bb22bc430b04bd203b425200557c5be3c5be,0x11b610e1bf9c0c111b3b344008b5422103c621012e157b95007bf25c7c010210c102122012]) c l3 n3
  have n4:47=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 47 s19x4 (dH s19P 279 122 [0x113169ab9ba002bb2b0031e03b4331b5113e0b13b133c3c3bc1a1b6bd330220b13611c53302203b43b13e0bebf33b7b7c0c13be0020e3220c61210220c722d00,0x23e6bf0e0c84c94d1d222b04d322d40030e2d50e13e5ca7cb73d636c4c4c8cac21e0022011c21e03d7a3c21e002201b5b8b8c9cbc21e3cccd00d80e01e18b68c,0x1010e11e12d923012da2db1102201cc1001e002202dcdd2b051012de2df1e15bd5c11e1cd120322f0002f011210020e122f0223211f03002020020200]) c l4 n4
  have n5:13=s19d5.length:=by decide +kernel
  have l6:=lSF2 s19d6 13 s19x5 (dH s19P 28 38 [0x3116393a0b9ba30bbb01b410b51b1bc10b6bd0]) c l5 n5
  exact lSr2 s19B l6

def s20T:=0xeef8eef8eef8eef8
def s20R:=[0,1,2,3]
def s20E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0,3,2,1,5,4,6,8,9,7]]
def s20d2:=mD WD WP 7 14 [0xcb1bc4fd1550b4]
def s20x2:=t16 s20d2
def s20d3:=mD WD WP 28 41 [0xcb132410ccbc4bd10b2fd155032410d8bc4ba10b2]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 35 40 [0x1073241032cc4bd103241032d84ba10324102bc4]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 6:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 0 s20B s2B s2L (zS 0 s20B s2B s2L (zE 2 3 s20B s18B s18L (zS 0 s20B s18B s18L (zN))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s20C1 s20K1
  have l2:=lSF2 s20d2 0 [] (dH s20P 0 0 []) c (LN0 true s20T 1)
  have n2:2=s20d2.length:=by decide +kernel
  have l3:=lSF2 s20d3 2 s20x2 (dH s20P 4 4 [21828]) c l2 n2
  have n3:6=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 6 s20x3 (dH s20P 19 19 [0x354216097218467822]) c l3 n3
  have n4:6=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 6 s20x4 (dH s20P 25 26 [0x50301010406313139371182e0]) c l4 n4
  exact lSr2 s20B l5

def s21T:=0x38a038a038a038a
def s21R:=[0,1,2,3]
def s21E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(42405,5,[0,1,3],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0]]
def s21d4:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 5:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zE 0 2 s21B s8B s8L (zN)
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,256,512] [1,4,16,32,64,1024,2048,4096,8192,16384,32768] s21C1 s21K1
  have l4:=lSF2 s21d4 0 [] (dH s21P 2 3 [225]) c (LN0 true s21T 3)
  exact lSr2 s21B l4

def s22T:=0xaef4aef4aef4aef4
def s22R:=[0,1,2,3]
def s22E:=[(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(52428,5,[2,3,0],true)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[2,4,5,6,7,9,10,11,13,15],[0,1,3,8,12,14])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0]]
def s22d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 6:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 2 s22B s8B s8L (zN)
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,16,32,64,128,512,1024,2048,8192,32768] [1,2,8,256,4096,16384] s22C1 s22K1
  have l5:=lSF2 s22d5 0 [] (dH s22P 2 5 [61344]) c (LN0 true s22T 4)
  exact lSr2 s22B l5

def s23T:=0x88ba88ba88ba88ba
def s23R:=[0,1,2,3]
def s23E:=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:List SD:=[]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:List (List Nat):=[]
def s23d3:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 4:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zN
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 0 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,8,16,32,128,2048,32768] [1,4,64,256,512,1024,4096,8192,16384] s23C1 s23K1
  have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
  exact lSr2 s23B l3

def s24T:=0xaaccfed8aaccfed8
def s24R:=[0,1,2,3,4]
def s24E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(1145324612,4,[2,3,4],false),(4042264335,7,[0,1,3,2],false),(5570645,3,[1,2,4],false),(3855,4,[0,1,3],false),(252641280,3,[0,1,3],false),(255,3,[1,2,0],false),(252645135,7,[0,1,3,4],false),(65535,6,[1,3,2,0],false),(808464432,3,[4,0,3],true),(84215045,4,[1,3,4],false),(1431655765,6,[1,2,3,4],false),(4042260480,3,[0,1,3],false),(13107,3,[3,2,0],false),(4042322160,5,[4,3,1,0],true),(3435934515,6,[0,2,1,3],false),(3425946675,4,[1,0,2,4],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(1,[(3,0,2),(1,0,3),(3,2,5)]),(1,[(3,0,2),(1,0,3),(0,2,5)]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(1,0,1),(2,1,2),(2,4,3)]),(6,[(1,0,1),(0,4,2)]),(7,[(1,3,0),(2,4,1)]),(6,[(1,0,1),(2,4,2)]),(0,[]),(8,[]),(0,[(2,0,2)]),(1,[(1,0,2),(2,1,3),(1,5,0)]),(6,[(3,0,2),(1,0,3)]),(9,[]),(6,[(3,0,2),(1,0,3),(3,2,5)]),(1,[(3,0,2),(1,0,3)]),(1,[(3,0,2),(1,0,3),(0,1,5)]),(1,[(3,0,2),(1,0,3),(2,1,5)]),(7,[(1,3,2)]),(10,[(1,2,3)]),(11,[]),(1,[(1,0,3),(2,1,2),(1,5,0)]),(6,[(2,1,2),(2,1,3)]),(1,[(1,0,3),(3,2,4)]),(1,[(1,0,3),(0,2,4)]),(7,[(1,2,3),(3,1,3)]),(1,[(1,0,3),(0,2,4),(2,1,5)]),(7,[(3,1,3),(1,4,2)]),(1,[(1,0,3),(0,1,2),(0,1,4)]),(1,[(1,0,3),(2,1,2),(2,1,4)]),(7,[(1,3,0)]),(10,[(1,2,3),(0,0,4)]),(10,[(3,2,3),(1,4,1)]),(12,[]),(1,[(2,1,2),(2,1,3),(1,5,0)]),(6,[(2,1,3),(1,4,2),(3,0,5)]),(6,[(1,0,1),(2,1,2)]),(13,[]),(1,[(1,0,1),(2,4,3)]),(10,[(1,1,3)]),(1,[(1,0,2),(2,1,3)]),(10,[(3,2,3)]),(14,[]),(7,[]),(1,[(3,0,2),(2,1,3)]),(1,[(1,0,3),(0,1,2)]),(1,[(1,0,3),(2,1,2)]),(1,[(1,0,3),(0,1,4)]),(7,[(3,1,3)]),(6,[(1,0,3),(3,2,4)]),(6,[(1,0,3),(2,1,2)]),(6,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(2,1,4)]),(6,[(3,0,3),(0,1,2)]),(6,[(3,0,3),(2,1,2)]),(1,[(0,1,2),(1,0,4)]),(0,[(1,1,0)]),(6,[(0,1,2),(1,1,2)]),(6,[(1,1,2),(2,1,3)]),(7,[(1,0,1)]),(13,[(1,2,1)]),(1,[(1,1,2),(2,4,3)]),(1,[(2,1,2),(1,4,0)]),(15,[]),(1,[(3,1,2),(1,4,3)]),(1,[(2,1,3),(1,4,0)]),(6,[(2,1,3),(1,4,2)]),(6,[(1,2,3),(0,1,4)]),(7,[(1,3,1)]),(6,[(2,2,3),(3,4,1)]),(6,[(1,0,1)]),(6,[(3,0,1)]),(10,[]),(6,[(1,0,2)]),(6,[(3,0,2)]),(6,[(1,0,3)]),(6,[(3,0,3)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(6,[(2,1,3)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(6,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[3,4,6,7,9,10,11,12,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,5,8,16,17,20,21,24,26,28,30])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[3,0,11,4,5,6,12,23,46,40,16,75,15,36,42,8],[10,21,22,44,13,73,45,25,88,110,62,1,9,97,78,98],[100,101,111,87,89,90,92,93,94,95,103,104,106,107,108,113],[118,123,33,71,91,96,99,102,109,112,114,115,26,116,117,120],[122,124,125,128,132,50,60,61,81,17,105,27,119,126,127,129],[130,136,137,151,154,163,184,76,77,80,82,83,131,134,140,142],[144,149,152,51,158,159,160,161,162,168,172,56,29,121,34,48],[133,138,139,141,143,145,146,147,148,150,156,165,166,167,169,170],[171,173,175,176,177,193,79,2,18,19,24,28,30,35,135,49],[153,155,52,157,164,54,174,178,179,180,181,182,183,185,186,187],[188,190,191,192,59,195,197,198,199,200,201,202,67,68,84,7],[14,20,31,32,37,38,39,41,43,47,53,55,189,57,58,194],[196,63,64,65,66,203,69,204,205,70,206,72,74,85,86]]
def s24d3:=mD WD WP 7 17 [0xf3cf132bf4fd156b6]
def s24x3:=t16 s24d3
def s24d4:=mD WD WP 225 56 [0xf0610fc2c541fd1db0254f6cf07b4bd03f35bf4f01bd0bfc54f01bd05f194bdf8932bf4bd0f8ab2bd03fc3b0fd157032b0bd03fd158b0fd15902bff194bd0f1b,0xb2f01bd0b2bd0fc4b2fc5bd0b2bd0f6d2bf4f01fd1dc03b0f01bd0f6db0f13c602b0f0702bfc54102f8bb0c3db32bf4c3f130b2f13f14b4f130f1bb2f01f130b,0x2f3c12bfc54fd1dd102bf4f0702bff194f0703f1bbf4f01f0703b0102f8bf194fd1de02bfb0f13fd15a02bf4f130fc4b2fc5f130b2f3c12bff194fd156b6f3cf,0xd1df32bf4f490f6db2f130f022541fd1e00b210fd1e1b2f13102f8c4]
def s24x4:=t16 s24d4
def s24d5_0:=mD WD WP 365 67 [0xc31dc354d7c3132b0c31725c5410dcfd15b5410dc5c54f06102b2f061035b74c7f0610354f061035fc24fd15cf0610354f06105c541032fd10d54f8d073291f8,0xeb410fd15db2f6c1c60b0f070d2b0f6cc310b2db0d2b010d22f35b0bbf6c1024f8d0d2254f07032ccb0dbb6103f35b01032fd1e291f8932cc9bdf57032bf4bbb,0xdb4bd02bfc54bd025bff194f01bd035bf4bd032bff8f4bdf49032bf4c3bdb4bdf14b4fc6bdb4bd02bff194bd03f1bbf4f01bd032b0f01bd039fd15e103254bd1,0x3f359fd15f103291c602bfc54f011c60354f070325bf41032f8b54bbc3132bf4c3102bfc54c3103f1b54c3f011039db032bf41032f35b01f1402bfc541032fc,0x354f1302bf410f1b2bfc54f0110b210f1b25f194f0110b2f58032bf41f22b6f8db4]
def s24d5_1:=mD WD WP 274 92 [0x1f8e032bf4f3c13259f3c13254f0110f6db210f342bf4fd15f103b21c6f14b21c602bff194f011c603bf4c3f070329b6fd1e31b61032f8b9fc6c31329c3102bf,0xf194c3103f1bbf4c3f0110391f140f8a291b41032fc3b01f1402bff1941032fd158bf4f1302bff1941fd15ab610f1bb2f0110b210fc4b2fc510b2f3c1032bf4f,0x3c1b2102fd1e4b01f89032b01f89b21fd1e50b4f01f49b41fd1e6b4f0110f6db0b6f0e0f02324f0e10f34b010f0225c54c31f34254fd1e710b21f342d8b0fd16,0x102b0fd1e813b2f131c60b21f07025c54102f8c9c31db3254c3f1310b0fd1e9103b0fd157b610f59b210fd1eab2]
def s24d5:=(s24d5_0++s24d5_1)
def s24x5:=t16 s24d5
def s24d6_0:=mD WD WP 370 2 [0xc317325410dcb210dc39f061032b0f061039d71032b010725c54107325b74c71073254fd15410b0f48b6c3d11b2d11025c54d110325b74c7d11032541c60d29c,0x31b4bbb61025f194f6c1025410d225b74c710d2254bd032cc9c31b61f27032af481032cc9bbb6102cc5c541032cc5b741032cc5f8f410329fd161103254bdf57,0xb6b610325f904fd162103254bd0325bf4bd0329c3bd103254bbb6bd1025c541c60325bf4c31b4bb1032a1f14032591f1403254102bfc541025bff1941032bfb7,0x4c71032bf4103f1b259103f1b254f0110325bf4f011032541c6032bf4c31b41f14b4fc61b4102bff194103f1b2bf41032bff8f4fd1621032bf4f01b6f0e1c603,36]
def s24d6_1:=mD WD WP 216 43 [0xc3f0e1032410f023254c31c6b21c60f34b01b410325f4a41c632d8541c6025c54bb132d854102d85c541032d85b74c71032d854f6e1032ac31f07b4b610325f8,0xc4c3ba13254c31325b84bbc313254c31025c54c310325b74c7c310325410325c24ba1025c54103de254f5a103b01dbb41032f359103f0f29f1310b0f58103b21,0xf22b4c71032b741f8d03254c710fc7b2c71f8e0b0b6]
def s24d6:=(s24d6_0++s24d6_1)
def s24x6:=t16 s24d6
def s24d7:=mD WD WP 100 120 [0x1073254d110b210d2b01032ccb0bd1032910325bf410329f0e103241c6032541032d89c310329bab610325b84bb1032541025c5410325b74c7103254]
def s24x7:=t16 s24d7
def s24d8:=mD WD WP 6 6 [1061460]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 9:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 2 s24B s3B s3L (zE 2 4 s24B s19B s19L (zS 0 s24B s2B s2L (zS 0 s24B s18B s18L (zS 16 s24B s2B s2L (zS 0 s24B s2B s2L (zS 0 s24B s19B s19L (zS 0 s24B s20B s20L (zS 4 s24B s1B s1L (zS 0 s24B s4B s4L (zS 0 s24B s5B s5L (zS 20 s24B s2B s2L (zS 0 s24B s2B s2L (zS 4 s24B s21B s21L (zE 1 4 s24B s22B s22L (zE 1 3 s24B s23B s23L (zN))))))))))))))))
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 88 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,32,256,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824] s24C1 s24K1
  have l3:=lSF2 s24d3 0 [] (dH s24P 0 0 []) c (LN0 true s24T 2)
  have n3:2=s24d3.length:=by decide +kernel
  have l4:=lSF2 s24d4 2 s24x3 (dH s24P 18 27 [0x1c0f4c101bd13bd1e1c91bdc904]) c l3 n3
  have n4:45=s24d4.length:=by decide +kernel
  have l5_0:=lSF2 s24d5_0 45 s24x4 (dH s24P 280 10 [0x110e355f7450e4b4551e25e1b4431bdbdc11e1c1b51001c943312116e0cacab96331226116464e1b94433b9344b9603004400102f751e00e0d902113e1115cbb,0x1c033ccacbc0cc3cd20f0e00f4db11f0e01e0ceb1da02f4ec20c402f76113b63db11c5c6dccfc0c001001020100c5f4c0f0eb7d0b10f0fb711d1f0e00c6c0d96,0x3151d243733d3f4f6063dd10be2bcd314dd1c71100132be4e1d91c2de13b943113e51d21c71de141d444df135d41f00133113cbdf161f0131f10ccf5001314e1,493922501636]) c l4 n4
  have l5_1:=lSF2 s24d5_1 45 s24x4 (dH s24P 264 25 [0x5f00f316f310e155f51370e2500774407735247f771d24f02171e2203311f03f4fd5f11317313073f040be2f78f0314f041c7d51e0f1113b91e0ce17117c0da1,0x54deb9b9c41c23f323e01e0f05141d644f0633f05f4e13c5d41f07f01b61f10c6f50df13dcd61f12db1cff06d71f130e35f07f310e273051c07374f33cdf3347,0x4e21f0830f0ef08f523d1f4d3f52d0f5171c0405e0010010e0150550e15f1414360e45560440e7550605f154e15e14450e155f213f141d2d361434b24f093c06,0x2be0f79f093c71f7ac2546311]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:119=s24d5.length:=by decide +kernel
  have l6_0:=lSF2 s24d6_0 119 s24x5 (dH s24P 1720 113 [0x1100112e1112e0620bd202c9caf7b1010e01010e110220101020bd100b4900331104030b4b405505051e20101b421b4b41221520122bd1b41b4151210b4d90b4,0xb405055b4cbb4b45122121103b5b531134432b51212e1121b5e1ccb5c1cdcec112212112b5e1c1dac2c11e2b521b5b51221c12b51b51c1121c1b5c4b5b5c1124,0x1311334430db401124422c9114e1f7c1eaca15cb11ccc4131413141b4b45cd5141c511c6011dc0ce0e0200690033110403001100100155620036631134432211,0x22116b2212101621e02e060110262211226b21e1516131413141e76b965141011616101006110e020069006a1107031001066cf162d02212006e11137632e061,0x12e06011026e1f0f162d12212336e10d26011332e0631136464d31e2b31b314b313b63e0616131416141344394494aa4aa3e04b94a4a4a4ab6b9e2ab9a34a43a,0xcfb9f0fb93b644d333443e0b7b61b71b7616144a6a60303e000100dd00120116060a0e0b60300440e030e1320550050be01e020e011010e2110e02006900330e,0x21e004031001626b2be11001c70de00d4402f7d1515e0b3e1116161e034433443aa050e041355df2b8003b74554b75464bb1414244343400b84001001011604,0x30010040e34400100110f00012210036631e0220234432e1112e060110266b2b7445141551414434340e03130e211604030e040e14400550335053355332552,0xf0255b15f03b15b15d5b10505e1f110e020f000b10b102203f040f328b12b12022f0502d62f0620b1b10b1b1f07b1e00f12f040f13f0811001f050f1440f1502,0x6f022f7e5b3511611344334431515b35f0355b3b3115b155730403040f2162f09f346f340f35f2223443644f532b22f1626f17f546bcf36f37142f234413e044,0x30f38401e04e02242f02332f1641143434bcb273341e04e1f24f0a6f0a13132e344366966330f396032421e0266214416e0b2f0a1e2b3b31b3f033e0134b313b,0x33f25f091f171f241413141f3a44f3b3443e04b313b13b3d5131b63b63e2b61416141b644b6f3c44f3d1144a3e0b74553314241b74f26f3e1414434340404334,0x424100100f18001011f2704030010400420e23440e0453552f5573f3af10f3cf100413b84040e01010e310260f1910f360609303070550e14210304003573341,0xf11f28f3bf01f3df014e11f283e05161163f56696f5733443b842100b8b85b8b85b8b8f35f3777f28f0104041010e0102100502007f3f003b111040f581001,0xf292f2af340f2b1f2c2f2d221200377311f1a44f592e11221f052b22f7f01102f40f41f54f42f2e12132e2d62b2443f437f447f5a3b10f45f1a01127f2921441,0xf5af2ff0ae042f234234430f464011242f06242f404114e2f801e2b3b31b3f07b6e0b3b3f5bf25f2a1f411f2f141f47141f4844f49f5c44f5d4b1b1001020100,0x30e1f12050102f5e0f5f10f42070f6030b1070f48f100e0b80400b74b7f04b74b74f26f614f1b141424434340404b840e1f18011f6204030e040e24e00e041f6,0x3b883b812f1a11f643f657f817f573b14400b8e2f13f08b8f28f2bf2e77f49f0104045005305e00100f661020e0110200f30f6700331e0001]) c l5 n5
  have l6_1:=lSF2 s24d6_1 119 s24x5 (dH s24P 887 104 [0x3b2b231221003f82b2311b222b2e22e1112b20110020e11010e15f66012110010069003300b401e00403f68f8320320e76f4a0e150550e86f4a0630e050560e0,0x550f690606909f840e27f3f05f676e10f69f6a6f4a0576506905697f855050574451415e14514144344934340e03130e8f0bf6a001102f6b505502051f681511,0xf0956f6c561134433549453315515622f0cf0c0055112e3f0cbff0ce062331ea51e2bf1f866131413141b9f0b51bf34314101b21241311334430bb4011244211,0x4e1f874bf2611662f2c2012262e06d0221be122f22f2d2e011036631e02b5b50344311f6df88744b2141b264610144f6e4434344b2010244f890f6b110060e05,0xe25511335522112e1b2b226006236303f6f6e006602e136636bc22f16b26e0bcbc1f6d615511364f6e463e0443ca611f17b26f705115b26e0bc643314355bf0,0x24451415e01131314e1f7134340e03031e65141314131e655f71001010110e01032011020106093030551104034012212110366311344022112211b2b24e12e,0x6d122c7224f2342311336630d4f8a01e042332f6f11d7d7f72d7f72d2f8bdef151d41f8cf38bf663131663636bfbf4e10143001010e31030310060063060550,0xe04134033b63113e91e3b31b313b33f2513e0f6c1f70131313e1445116365303315334001b7b755b74f2645e0001f8d156f336f8ef3e54435695533033134015,0x544550e2330e2300c5007dd0e24f180e0116060300101040033d8d80e0161001f8f16c666f90f27b2003663012034416600446b2]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:101=s24d6.length:=by decide +kernel
  have l7:=lSF2 s24d7 101 s24x6 (dH s24P 1221 73 [0x12212121221221b421212122122122b41212122bd12121b4312291322c9ca12e0d9cb1223122cc13b4bab4bab4bacdb4bad7d7cedad712212e031229132c2122,0xc41223122bb131212122122122121212212e01212122db12121a6a6a6c5af916b2c6dcb22e1ababa2b02b02b0b02b6b0a292cf2d02b62f0f2a9a9a9d1ad2b6b6,0xd3ddb602020ab00ab002b0020be0b0be0b0b00d8b0a2f1c2022c7020de22d4c402d82df20f1ca003f1c9a309af1cf00af1cd80220f020d803f03d50f11d830be,0xb00c22202f04f3203f1d909b13022035f050d65302020ab00b1b0020be02b00b0b0f06f070b05b0b12f1d2022f120252f1350f1db105f1df08b1f1d505052e13,0xab023b02b0b02b0f063234238383e1273f142f15238424f2132f09f35424bb2237373b13c38f223b18c3383349f53d133c3ba49384f164f1738f36f374d54d6f,0x23f3842e4ab02b1b02b0b02b0f078e0b12c32f242f392f252f3a2b1c3b1c3b1c3f3bb1c3c3f3cf3df26f3e88b0323833833838382e13ab023b02b02b032f4b3f,0x182f2723f4b3f4b020f55020c2020206cf0f30f1e0200200f14f2405f186f19f0d036f569f3f096f1e3ba022035f580bb536262e0f296f1902526506f30056f2,0xaf30f1e505051121121221221221221212121212212e0122f1f122f29221212e0122f2b1f0bf1ff0bf1f23121329f0bf1ff2cf0bf1fbf2f0d2bff2df1abf2312,0x2f591322f40f416c4226f19f1e636969632e063b2f426bbb2322bd22db26d02bcf0d22c722f122f15f392b2f2762f0d6f0d26f192e1f2e62f436f442bc6bc6bc,0x6f45bcf0d6b2f2ff46b2121212121221329122302f1e135f5b12531e22212210210212215221210212e0f2e51210f20f2005f20f47f20f20505051e222132121,0x21421321212121231212122f431323421313e0737338383e012134934432f4812122f494bb242bbf5c4bb223e24949334bbbbf5d4bbbbf5e42e336f0f23f732d,0xf2f1334f21438326362f2b6f442334232336363bc383bc8f7333443b3cdb3c5b3f00b3f0838f22b33839d193f5ff2af2cf45f47388339933883399338bab7ceb,0x7c637d3b73f925f02b7534f16438524d5425f6037735f2df2f534435f61424bb523735338383e04933493834f1b3e248f1b020f620d6020bbf63202f64f65034,0x909330334f1b80da0dc07dd03f930e24f1703837730f1af46034430730338383034f1b383]) c l6 n6
  have n7:17=s24d7.length:=by decide +kernel
  have l8:=lSF2 s24d8 17 s24x7 (dH s24P 46 84 [0xb0bdb0c9bac8cab0bac8b0d9b0cb8cccdb08cebac8c8badac2c4db8c5c68bac8bac88c8dcbac888cfd08]) c l7 n7
  exact lSr2 s24B l8

def s25T:=0xa8eca8eca8eca8ec
def s25R:=[0,1,2,3]
def s25E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:List SD:=[]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:List (List Nat):=[]
def s25d3:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 4:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zN
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s25C1 s25K1
  have l3:=lSF2 s25d3 0 [] (dH s25P 0 0 []) c (LN0 true s25T 2)
  exact lSr2 s25B l3

def s26T:=0xace0ace0ace0ace0
def s26R:=[0,1,2,3]
def s26E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false),(65280,3,[0,1,2],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(2,[]),(1,[]),(3,[])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0,1,3,5,4,2,6,7]]
def s26d3:=mD WD WP 5 9 [67946353444]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 13 22 [0xf0b032410fd1ecb4c110b2]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 6:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 0 s26B s4B s4L (zS 2 s26B s6B s6L (zE 0 3 s26B s18B s18L (zS 8 s26B s2B s2L (zN))))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [32,64,128,1024,2048,8192,32768] [1,2,4,8,16,256,512,4096,16384] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
  have n3:1=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 1 s26x3 (dH s26P 7 8 [1966928]) c l3 n3
  have n4:3=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 3 s26x4 (dH s26P 19 21 [0xe630e121212212216447]) c l4 n4
  exact lSr2 s26B l5

def s27T:=0xa8acece0a8acece0
def s27R:=[0,1,2,3,4]
def s27E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,2,18)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(16711680,3,[0,1,2],false),(1145324612,4,[2,3,4],false),(202116108,4,[0,3,4],false),(2857740885,7,[0,1,2,4],false),(5570645,4,[1,2,4],false),(4278255360,4,[0,1,2,4],false),(84215045,4,[1,3,4],false),(13369548,4,[0,2,4],false),(16711935,6,[0,1,2,4],false)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(2,2,0)]),(3,[(1,2,0),(3,0,4)]),(2,[(3,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[5,6,7,10,11,13,14,15,18,19,21,23,27,29,31],[0,1,2,3,4,8,9,12,16,17,20,22,24,25,26,28,30])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[1,0,2,8,6,7,9,3,5,11,10,4,12,13,14,15],[16,17,18,19,20]]
def s27d4:=mD WD WP 6 10 [0xf29f1c0354]
def s27x4:=t16 s27d4
def s27d5:=mD WD WP 39 55 [0xbb1df324db03254bbdb0324f1c03bc54103f4bb2f29103b0f130329]
def s27x5:=t16 s27d5
def s27d6:=mD WD WP 64 77 [0x10325bf4f0e103254c310391df032b01df0324bb103254bb10324103bc5410325c54f36103254]
def s27x6:=t16 s27d6
def s27d7:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 8:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 16 s27B s2B s2L (zS 2 s27B s0B s0L (zS 2 s27B s6B s6L (zE 0 3 s27B s19B s19L (zS 0 s27B s4B s4L (zS 8 s27B s25B s25L (zS 0 s27B s4B s4L (zS 2 s27B s6B s6L (zS 0 s27B s26B s26L (zN)))))))))
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 11 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,4,8,16,256,512,4096,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s27C1 s27K1
  have l4:=lSF2 s27d4 0 [] (dH s27P 0 0 []) c (LN0 true s27T 3)
  have n4:1=s27d4.length:=by decide +kernel
  have l5:=lSF2 s27d5 1 s27x4 (dH s27P 49 57 [0x1e002e010107100171171e001071e0071071b08b0b08e445959177171]) c l4 n4
  have n5:7=s27d5.length:=by decide +kernel
  have l6:=lSF2 s27d6 7 s27x5 (dH s27P 235 24 [0x1e00110010110311321131e70e1233214410e2701010e13433440e2402e356560ef402e10e5112e115510e2101902e36e10ee902e16e10e72e3110b11100101,0x2121e3011002100191012121121e20b210e09012121e10e510010e12010e1112e012e642435b03b343432ef2042e1b45b55130101131b6122121102121e021e4,0x33020021e055122332e4121]) c l5 n5
  have n6:10=s27d6.length:=by decide +kernel
  have l7:=lSF2 s27d7 10 s27x6 (dH s27P 43 53 [0xe23020404090b120204a06b20b3b40b5b602ab724a2b82b94a4a]) c l6 n6
  exact lSr2 s27B l7

def s28T:=0xeac8eac8eac8eac8
def s28R:=[0,1,2,3]
def s28E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:List SD:=[]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:List (List Nat):=[]
def s28d3:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 4:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zN
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s28C1 s28K1
  have l3:=lSF2 s28d3 0 [] (dH s28P 0 0 []) c (LN0 true s28T 2)
  exact lSr2 s28B l3

def s29T:=0x8ea08ea08ea08ea
def s29R:=[0,1,2,3]
def s29E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(52428,3,[0,2,3],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0]]
def s29d4:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 5:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 2 s29B s1B s1L (zN)
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,64,128,2048] [1,4,16,256,512,1024,4096,8192,16384,32768] s29C1 s29K1
  have l4:=lSF2 s29d4 0 [] (dH s29P 2 2 [0]) c (LN0 true s29T 3)
  exact lSr2 s29B l4

def s30T:=0x88aabaf088aabaf0
def s30R:=[0,1,2,3,4]
def s30E:=[(0,8,9),(1,12,14),(2,0,4),(3,1,9),(4,1,17)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(4026593280,3,[4,1,0],true),(858993459,6,[0,2,3,4],false),(168430090,4,[1,3,4],false),(52428,3,[0,2,3],false),(2863289685,6,[0,1,2,3],false),(3342387,3,[0,2,4],false),(4042322160,5,[4,3,1,0],true)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,2),(0,0,3)]),(2,[]),(1,[(0,0,2),(1,1,3)]),(1,[(2,0,2)]),(2,[(2,1,0)]),(3,[]),(1,[(2,1,3)]),(4,[(2,2,0)]),(5,[]),(6,[]),(4,[]),(1,[(0,0,2)]),(1,[(0,0,3)]),(4,[(3,1,3)]),(4,[(1,2,0)]),(1,[(1,1,3)]),(1,[(1,2,3)]),(1,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[4,5,6,7,9,11,12,13,15,17,19,21,23,27,31],[0,1,2,3,8,10,14,16,18,20,22,24,25,26,28,29,30])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,2,6,4,1,5,9,10,3,11,18,7,19,8,20,21],[23,25,26,27,28,22,24,29,30,31,17,12,13,14,15,16],[32,33,34,35]]
def s30d4:=mD WD WP 6 10 [0xfd1ed10254]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 99 27 [0xf6af6b03254f6a1025c54f6a1035b741fd14d3254c7fbf103b0bafd1ee1329ba125c54f91ba1254ba135b74c7ba1354c71025c54f911025b74f91c710254fd1e,0xf103b0f0a1b2fd1f010b41f92b2]
def s30x5:=t16 s30d5
def s30d6:=mD WD WP 47 67 [0xf6a103254fbfb6f6bb6ba1b21025c54f9110254103f1db210325b74c7103254dab6]
def s30x6:=t16 s30d6
def s30d7:=mD WD WP 6 6 [1061460]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 8:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 12 s30B s1B s1L (zS 0 s30B s5B s5L (zS 1 s30B s6B s6L (zS 2 s30B s2B s2L (zE 0 4 s30B s13B s13L (zS 0 s30B s2B s2L (zS 4 s30B s29B s29L (zN)))))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 19 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,64,128,512,2048,4096,8192,32768,131072,524288,2097152,8388608,134217728,2147483648] [1,2,4,8,256,1024,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s30C1 s30K1
  have l4:=lSF2 s30d4 0 [] (dH s30P 0 0 []) c (LN0 true s30T 3)
  have n4:1=s30d4.length:=by decide +kernel
  have l5:=lSF2 s30d5 1 s30x4 (dH s30P 55 68 [0x410b181430e15022380e1250e02b0552e20e122034002e2b212b02e140e020e0202]) c l4 n4
  have n5:17=s30d5.length:=by decide +kernel
  have l6:=lSF2 s30d6 17 s30x5 (dH s30P 301 106 [0x4224160701e229b221001b1146c04611b31b4601003ba00430e490200103030e210b5214224120701e0200611b11e021c12121e0255bb50053e02e15005600,0x525c250e150b65b7020b86b908121b300121c3170018c4002b6828287002720bc0e21ee71ebb0b02b02b72e2bdbe221c51424262102712102e060e0220b40909,0x1010020b8bfbf4030020c60bd0e220e160b21194224100122006b56226b9bcbe2002010c7002c800430e070e010e020022020e02]) c l5 n5
  have n6:10=s30d6.length:=by decide +kernel
  have l7:=lSF2 s30d7 10 s30x6 (dH s30P 41 52 [0x31a1e2b11b31b419117313aa3aba3a3a171717b51bb7b6b7b8b9]) c l6 n6
  exact lSr2 s30B l7

def s31T:=0xa8a8fdeca8a8fdec
def s31R:=[0,1,2,3,4]
def s31E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(251662080,3,[4,0,1],true),(16711935,4,[0,1,2,4],false),(13107,3,[2,3,0],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[2,3,5,6,7,8,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,4,9,16,17,18,20,22,24,25,26,28,30])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0,1,2,3,4]]
def s31d4:=mD WD WP 12 15 [0xf17102541032bf4]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 6:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 8 s31B s1B s1L (zS 0 s31B s25B s25L (zS 0 s31B s2B s2L (zN)))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 3 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,32,64,128,256,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,16,512,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s31C1 s31K1
  have l4:=lSF2 s31d4 0 [] (dH s31P 0 0 []) c (LN0 true s31T 3)
  have n4:2=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 2 s31x4 (dH s31P 12 12 [3303939244289]) c l4 n4
  exact lSr2 s31B l5

def s32T:=0xea8aa000ea8aa
def s32R:=[0,1,2,3,4]
def s32E:=[(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,2,18)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(202116108,3,[0,4,3],false),(572662306,3,[4,3,2],true),(252645135,5,[0,1,4,3],false),(13369548,3,[0,4,2],false),(2857740885,6,[1,0,2,4],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[1,3,5,7,11,13,15,17,18,19],[0,2,4,6,8,9,10,12,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[0,1,2,3,5,4,6,7,8]]
def s32d4:=mD WD WP 6 7 [215024212]
def s32x4:=t16 s32d4
def s32d5:=mD WD WP 23 30 [0xf6b103254f87b610325b74da103254]
def s32x5:=t16 s32d5
def s32d6:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 7:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 2 s32B s1B s1L (zS 1 s32B s2B s2L (zS 0 s32B s29B s29L (zS 2 s32B s1B s1L (zE 0 3 s32B s10B s10L (zN)))))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 5 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [2,8,32,128,2048,8192,32768,131072,262144,524288] [1,4,16,64,256,512,1024,4096,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s32C1 s32K1
  have l4:=lSF2 s32d4 0 [] (dH s32P 0 0 []) c (LN0 true s32T 3)
  have n4:1=s32d4.length:=by decide +kernel
  have l5:=lSF2 s32d5 1 s32x4 (dH s32P 6 6 [69636]) c l4 n4
  have n5:4=s32d5.length:=by decide +kernel
  have l6:=lSF2 s32d6 4 s32x5 (dH s32P 44 44 [0x10010120315141610020201010101002202202023738]) c l5 n5
  exact lSr2 s32B l6

def s33T:=0xaaccfef0aaccfef0
def s33R:=[0,1,2,3,4]
def s33E:=[(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,2,18)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(1145324612,4,[2,3,4],false),(4042264335,6,[0,1,3,2],false),(252645135,6,[0,1,3,4],false),(5570645,3,[1,2,4],false),(2863289685,6,[1,3,2,0],false),(1431655765,6,[1,2,3,4],false),(4042260480,3,[0,1,3],false),(11141290,3,[1,2,4],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[(3,0,2)]),(3,[]),(2,[(3,0,2),(0,1,3)]),(2,[(3,0,2),(2,1,3)]),(0,[(1,0,2)]),(4,[]),(5,[(1,2,3)]),(6,[]),(2,[(0,1,2),(0,1,3)]),(2,[(2,1,2),(1,4,0)]),(7,[]),(2,[(2,1,2),(2,1,3)]),(2,[(3,1,3)]),(2,[(3,2,3)]),(4,[(1,2,3)]),(2,[(0,2,3)]),(2,[(0,2,3),(2,1,4)]),(5,[(1,2,3),(0,0,4)]),(2,[(1,2,3),(0,1,4)]),(2,[(3,2,3),(1,4,0)]),(5,[(3,2,3),(1,4,1)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(1,[]),(2,[(0,1,3)]),(2,[(2,1,3)]),(5,[(1,1,3)]),(5,[(3,2,3)]),(5,[]),(2,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[4,5,6,7,9,10,11,12,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,3,8,16,17,20,21,24,26,28,30])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,3,9,2,6,1,8,12,4,7,35,37,38,39,15,25],[30,33,36,40,28,31,32,34,5,41,42,47,26,16,17,43],[44,24,49,50,53,57,58,29,10,11,13,14,18,19,20,21],[22,23,45,46,48,51,52,54,55,27,56,59,60,61,62,63],[64,65,66,67,68,69]]
def s33d4:=mD WD WP 50 98 [0xbdfd1f13254bd03f93b0fd15e032b0bdf22b4fd1f210b2f07025c54102fd163b0fc8125b0fd1f3b6fd1590b4f490f94254]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 189 48 [0xbdf5703254bd0325f904bdfd1f403254c3bdb4bddfb4bbbdb4bd025c54bd0325b74dabd0325410f34b0fd1f5103b21c6dfb21c6025c54c3f0703254b6fd1f61b,0x61032fd1639bbc31329c31025c541df0f5b2541032f9391df025c54db032541032f35b01fd164025c5410f1db2da10b210fd1f7b2fd16510b2fc8103254fc81b,0x2f580b41f22b61f22b21f8e0b4daf49b41f95b4da10f94b0]
def s33x5:=t16 s33d5
def s33d6:=mD WD WP 47 63 [0xbd032541c6b6c31b41dfb4bb1b41025c54103f1d25410325b74c7103254dab6]
def s33x6:=t16 s33d6
def s33d7:=mD WD WP 6 6 [1061460]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 8:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 2 s33B s3B s3L (zE 2 4 s33B s26B s26L (zS 0 s33B s26B s26L (zS 0 s33B s2B s2L (zE 0 4 s33B s20B s20L (zS 0 s33B s5B s5L (zS 20 s33B s2B s2L (zS 1 s33B s2B s2L (zN))))))))
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 32 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,256,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824] s33C1 s33K1
  have l4:=lSF2 s33d4 0 [] (dH s33P 0 0 []) c (LN0 true s33T 3)
  have n4:11=s33d4.length:=by decide +kernel
  have l5:=lSF2 s33d5 11 s33x4 (dH s33P 112 17 [0xbb0530053b618bc1bd44559a06531e12e153022cd42b70e3b0ce9053153b1170cfb042b1438b6072d08110720220784b2b3c24c34b8be47071e0b2d1002e03d,0x2a2d3220bfd4bfd53]) c l4 n4
  have n5:38=s33d5.length:=by decide +kernel
  have l6:=lSF2 s33d6 38 s33x5 (dH s33P 307 30 [0x100bb3e10e01b61bc303010a0b70b003e3b15e01b21b80e5110312be113300121bf0010c40c5d60d70d80e110322300c022d90e3a0c610e1c7c8c60e4b7203da,0x2b45c1331dbc010e02c40e0208c98c1c1020dc0e12052231dd210e0b00c720e0bd2bd2de4e2b9b94b9b1424c2424b9c54c84c9424df424ca22cbf0022f015e00,0x101e1010f021f030321b4313521cac31e0b312116b2660606062f04f052f06020202232521212b32110110100f0752131e0611221e020f089e0cc00c000f093f,0xa2b45b3332611ccb87722cbb31212]) c l5 n5
  have n6:10=s33d6.length:=by decide +kernel
  have l7:=lSF2 s33d7 10 s33x6 (dH s33P 41 62 [0xe2b5030b5b50b5bb0b50930ba0b60bc0a0b703ba3ba3bab03b4b4b1b2b8be]) c l6 n6
  exact lSr2 s33B l7

def s34T:=0xeaeceaeceaeceaec
def s34R:=[0,1,2,3]
def s34E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(3855,3,[0,1,3],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0]]
def s34d4:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 5:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 0 s34B s2B s2L (zN)
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,2048,8192,16384,32768] [1,2,16,256,1024,4096] s34C1 s34K1
  have l4:=lSF2 s34d4 0 [] (dH s34P 2 2 [0]) c (LN0 true s34T 3)
  exact lSr2 s34B l4

def s35T:=0xeefafcf8eefafcf8
def s35R:=[0,1,2,3,4]
def s35E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(855651072,3,[0,2,4],false),(1431633920,3,[1,2,3],false),(4042264335,5,[1,2,0,3],false),(4027576335,5,[0,2,1,4],false),(252645135,4,[0,1,3,4],false),(4278190335,6,[0,1,2,3],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,1,2,8,9,16,18,24,28])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0,1,4,6,7,8,2,3,9,10,11,12,13,14,5]]
def s35d4:=mD WD WP 18 26 [0xbd03d254f23bd1034f2313b924]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 53 66 [0x1073254103d2b0103cc9bd1032b0bd1039103b92b01032b84f23103254f2310324]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 7:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 8 s35B s2B s2L (zS 16 s35B s2B s2L (zE 2 4 s35B s34B s34L (zE 2 3 s35B s34B s34L (zS 0 s35B s28B s28L (zE 3 4 s35B s20B s20L (zN))))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 6 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,256,512,65536,262144,16777216,268435456] s35C1 s35K1
  have l4:=lSF2 s35d4 0 [] (dH s35P 0 0 []) c (LN0 true s35T 3)
  have n4:3=s35d4.length:=by decide +kernel
  have l5:=lSF2 s35d5 3 s35x4 (dH s35P 37 40 [0x13610010110e631145701001e00e01101100450]) c l4 n4
  have n5:9=s35d5.length:=by decide +kernel
  have l6:=lSF2 s35d6 9 s35x5 (dH s35P 39 45 [0x31014121050891e10a020e21b00b1b220072116b3010]) c l5 n5
  exact lSr2 s35B l6

def s36T:=0x8aac8aac8aac8aac
def s36R:=[0,1,2,3]
def s36E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(42405,4,[0,1,3],false),(43690,4,[1,2,3],false),(3855,3,[0,1,3],false),(13107,4,[0,2,3],false),(255,3,[0,1,2],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[2,3,5,7,9,11,15],[0,1,4,6,8,10,12,13,14])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[1,3,2,0,5,4]]
def s36d4:=mD WD WP 6 7 [16985028]
def s36x4:=t16 s36d4
def s36d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 6:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zE 0 2 s36B s12B s12L (zS 1 s36B s17B s17L (zS 0 s36B s2B s2L (zS 0 s36B s4B s4L (zS 0 s36B s2B s2L (zN)))))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,128,512,2048,32768] [1,2,16,64,256,1024,4096,8192,16384] s36C1 s36K1
  have l4:=lSF2 s36d4 0 [] (dH s36P 3 3 [770]) c (LN0 true s36T 3)
  have n4:1=s36d4.length:=by decide +kernel
  have l5:=lSF2 s36d5 1 s36x4 (dH s36P 16 19 [0xe3330e121121e12425]) c l4 n4
  exact lSr2 s36B l5

def s37T:=0xaceaaceaaceaacea
def s37R:=[0,1,2,3]
def s37E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(43605,4,[0,1,2],false),(21845,4,[1,2,3],false),(3855,3,[1,0,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,3,5,6,7,10,11,13,15],[0,2,4,8,9,12,14])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[1,3,2,0,4,5]]
def s37d4:=mD WD WP 6 7 [202441508]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 6:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zE 0 3 s37B s18B s18L (zS 0 s37B s4B s4L (zS 0 s37B s2B s2L (zS 2 s37B s17B s17L (zS 8 s37B s2B s2L (zN)))))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,1024,2048,8192,32768] [1,4,16,256,512,4096,16384] s37C1 s37K1
  have l4:=lSF2 s37d4 0 [] (dH s37P 3 3 [770]) c (LN0 true s37T 3)
  have n4:1=s37d4.length:=by decide +kernel
  have l5:=lSF2 s37d5 1 s37x4 (dH s37P 14 16 [0xe73321121e12425]) c l4 n4
  exact lSr2 s37B l5

def s38T:=0x88ae88ae88ae88ae
def s38R:=[0,1,2,3]
def s38E:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(3855,4,[0,1,3],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[1,2,3,5,7,11,15],[0,4,6,8,9,10,12,13,14])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[0]]
def s38d4:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 5:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 0 s38B s12B s12L (zN)
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,4,8,32,128,2048,32768] [1,16,64,256,512,1024,4096,8192,16384] s38C1 s38K1
  have l4:=lSF2 s38d4 0 [] (dH s38P 2 3 [227]) c (LN0 true s38T 3)
  exact lSr2 s38B l4

def s39T:=0xa8aceceaa8acecea
def s39R:=[0,1,2,3,4]
def s39E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(1145324612,4,[2,3,4],false),(983055,3,[1,0,4],false),(4278255360,4,[0,1,2,4],false),(16711680,3,[0,1,2],false),(84215045,4,[1,3,4],false),(3855,3,[1,0,3],false),(202116108,4,[0,3,4],false),(13369548,4,[0,2,4],false),(5570645,4,[1,2,4],false),(252645135,6,[1,0,3,4],false),(3435934515,6,[0,1,2,3],false),(65535,5,[1,0,2,3],false),(16711935,6,[0,1,2,4],false),(3284386755,5,[1,0,3,4],false),(2857740885,7,[0,1,2,4],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[]),(0,[]),(3,[]),(0,[(3,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(1,2,3),(0,0,4)]),(10,[(2,1,2)]),(10,[(1,2,3)]),(11,[]),(7,[(1,0,1)]),(4,[(0,0,2)]),(10,[]),(12,[]),(8,[(2,0,1)]),(8,[(0,0,2)]),(13,[]),(6,[(3,0,2)]),(7,[(3,0,2)]),(9,[(1,2,3)]),(12,[(3,2,3),(1,4,0)]),(12,[(3,2,3)]),(9,[]),(14,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[1,3,5,6,7,10,11,13,14,15,18,19,21,23,27,29,31],[0,2,4,8,9,12,16,17,20,22,24,25,26,28,30])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[0,3,1,2,4,6,7,8,9,14,10,5,18,27,17,24],[30,29,31,38,40,43,50,53,12,21,33,35,41,42,44,45],[47,48,49,52,54,58,61,65,32,37,39,46,51,55,57,59],[62,63,26,34,36,60,64,66,89,117,67,87,88,92,94,100],[101,116,126,56,11,13,70,71,72,74,77,78,80,84,90,91],[95,96,97,99,102,107,108,109,110,115,118,119,120,124,125,131],[132,143,146,68,69,73,76,79,81,82,83,85,86,93,103,104],[105,106,111,112,114,122,123,127,129,130,133,134,135,136,138,140],[141,142,144,145,150,28,75,98,113,121,128,137,139,147,148,149],[154,157,160,163,15,16,19,20,22,23,151,152,153,155,156,158],[159,161,162,164,165,166,167,168,169,170,171,172,173,25,174,175],[176,177,178,179,180,181,182,183,184,185,186,187]]
def s39d3:=mD WD WP 15 28 [0xcdf1c0bf4f961b9f0c4cd1f21df4]
def s39x3:=t16 s39d3
def s39d4:=mD WD WP 209 123 [0xf1710f4bf0c410fd166bc54f17fc90b2f171f6fb2fca10b2f17f97b4db03ccb7410f8abc54f1c03bfb74cd10bcbf4f24f1c0bc54f1c03bff0c410fd167bc54c3,0xf4c13b74cdf0e10bc4bb1b9bcf0c4bbf5c1b9bc41b9bc5fd1684f961b9bc5410b9f4bf0c41f6fb9bc5410fcbb2f970b9b21fd169b410fd16ab2bbd3cd124fd16,0xb10bc541f21f5bb21f21df3b74cd1df0bc41f21df3f0c4fd16c10bc54bbcd10bc4cdf1c1054cd1f21b2103fd16df0c4f96103b01f6ffcbbc54fcaf970b2]
def s39x4:=t16 s39d4
def s39d5_0:=mD WD WP 373 87 [0x103fd1f8254fd1f9103b0d1fd16eb4fd1fa1b4d11f22b210d2f5bb0103fd1fbb0db03d2b010f70b2103fd1fcb01fd16f03b0cd10d2b0fd1fd103b0f17f1c0bc9,0xf1710f4bb2f1710bc5f0c4f29f1710bc54f5cb61df03ccb74db032cc54bb103ccb74f29103cc54f13032b0cd103b0fd1fe10329d3f2410b0c3103bfb74103f8a,0x2541f1403bc9c11f140391f14032c54f361f1403241f14032b74da1f140324f1c0325bf4f24102bc54103bcbfb74da103bcbf4f1c03bc59f2410b2f2410bc541,0x3bcbff0c4f5c103bcbf41032fcc91fd1ff03254cd1032bf4103fd167254d3f4c13b0c3b6f4c103bc9c1f4c1039f4c1032c54f4c1032b74d310f9825410f982b,0xc910f98b01fd200032b0fd2011b4c3f0e103b74f0e103bc9f0e1032f0c4f0e103bc9cdf0e10324bb1b9bc54]
def s39d5_1:=mD WD WP 379 82 [0x1f21b9bc5410b9f4bb210b9bc5f0c4f2910b9bc54f5cb61fd1700329d31dbb2bbd3132b74bbdad31324d3cd10254d31f953b0f29c31039c3cdb4fd16b1032910,0xf713bc9c110f713910f7132c5410f7132b7410f5b2bc5410f5bb0fd2021032b0fd203b61f21dfb21df03bcb741df032f0c41f21df3bc541df03bcf0c4cd1df03,0x24fd16c1032541db03bc9c11db0391db032c54f361db03241db032b74da1db0324fd20410325410f702bc910f70b0bb103bcb74bbda103bc4bb103bcf0c4bbf5,0xc103bc4bb1032fcc4bbcd10324fd171103254f1c1035b7410fcd32541f21035b74f58103bc541f22b4cd10b01f4903b21f95b410f94b0fc91032b01fd172b41f,0xd16f03bc9f29103fce9fd205103bc9fd171b6103bc5fd2064f1c1035f0c410fcd3bc54103bc5fd1684]
def s39d5_2:=mD WD WP 138 13 [0x1f21035f0c41fd17003bc54103bc5fd2074f29fcf10354103bcfd16d9f96103bc9103f4bf0c4fc9103bc541f6fb41f6fb21fd1720b41fd208b41f97b4b61fd16,0x9b6fd2091032910fd20ab2fd20b10b210fd20cb2fd20d10b21fd20eb4fd20f1b4103fd166b010f593b0103fcbb01fd21003b01fd211b4fd2121b4fcab610fd21,0x3b2103fd16ab0]
def s39d5:=(s39d5_0++(s39d5_1++s39d5_2))
def s39x5:=t16 s39d5
def s39d6_0:=mD WD WP 391 29 [0x10fd14c25410325fd173410329fd21410324f1810254f06103b010f72324d7103254d71032410325fd2154fd153103254f48b6d3d11b2d11032bc9d11039c1d1,0x1039d110325c54f36d1103254d110325b74dad1103254c3103d291dfb4bb1b41032fcea10325f194103d225b74da103d225410325fd2164f1710bc54d31032cc,0xb01dfb4bb1b4103ccbca1032cc5c54f361032cc54103cc5b7410325f8f4d310325bf4c3b61f14b41f14032541032bc5bf4103b0c1103b01032bfc54f361032bf,0x4f24103259f241032541032bfb74da1032bf4f0110325410325bf4f4c103254103f98b01032fd2179d3f0e10329c3b6f0e1032bcaf0e1039c1f0e1039f0e1032,0xc54f0e1032b74bb13b925410b9bc9]
def s39d6_1:=mD WD WP 336 100 [0xf03103254fcfb6bbd31b2d310325b74dad3103254f6eb4c3103bc9c310325c54c3f36103254c31035b7410f713254103f5bb01032f9391df032bc91df039c11d,0xf0391df032c541df032b741db03254103f70b01032f359bb1032bc9bb1039bbc11039bb1032c54bbf3610324bb1032b74bbda10324103fd11854f1c1032b01f2,0x1b4103bc5b74da103bc5410325f0c4f29103254103bcfce9f1c103bc91f21b4fcf1b4103f4bb0103bc5f0c4f29103bc54f5cb6f13103291fd164b4fd1651b41f,0xd16eb41fd218b41032fcc9f5810325b74f581032541f220325b741f2203254cd10325b74cd1032541f49b41f95b4103f94b0]
def s39d6:=(s39d6_0++s39d6_1)
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 139 54 [0xf46103254107b2b310b2d1b6103d2b0f17103b01032cc9f6b1032910325bf4f87103254f0eb6103b9b0d3103b01032d89c3103291dfb410325b84bb103254f23,0xb61032bc9103b0c1103b010325c54f3610325410325b74da103254]
def s39x7:=t16 s39d7
def s39d8:=mD WD WP 6 6 [1061460]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 9:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 2 s39B s0B s0L (zS 0 s39B s2B s2L (zS 8 s39B s25B s25L (zS 16 s39B s2B s2L (zS 0 s39B s4B s4L (zS 0 s39B s2B s2L (zS 2 s39B s17B s17L (zS 2 s39B s17B s17L (zS 0 s39B s4B s4L (zS 0 s39B s36B s36L (zE 1 4 s39B s15B s15L (zS 0 s39B s34B s34L (zS 0 s39B s37B s37L (zE 1 2 s39B s38B s38L (zE 0 3 s39B s19B s19L (zN)))))))))))))))
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 29 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648] [1,4,16,256,512,4096,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s39C1 s39K1
  have l3:=lSF2 s39d3 0 [] (dH s39P 0 0 []) c (LN0 true s39T 2)
  have n3:3=s39d3.length:=by decide +kernel
  have l4:=lSF2 s39d4 3 s39x3 (dH s39P 14 24 [0xb6b60b6200b5b5b7e0b6b7b5]) c l3 n3
  have n4:39=s39d4.length:=by decide +kernel
  have l5_0:=lSF2 s39d5_0 39 s39x4 (dH s39P 113 24 [0x320e1210e230200b640b50b7cd0b62bf0d8002c0c0002b03230e0d9d9204003ce22ceb82043cfb920e1225cfb90b82004b8c122c2c1200b000c20220e12e030c,0x22ba020baba0060220e3c3c4]) c l4 n4
  have l5_1:=lSF2 s39d5_1 39 s39x4 (dH s39P 163 98 [0x20e0d020c5c6c3c704bb0c6202d100c80bcc400121c903c92b03d22d20b000220e1f087662e033d32d3ca03f08d42d40cacada02da0040c00220e12e008cb4,0x820c3cb04c4c9cb0042ced50042d30d6b52bb20e1203d5b8bad63cacb2e0bfbc280046006402e00e180042b90d500a0d03]) c l4 n4
  have l5_2:=lSF2 s39d5_2 39 s39x4 (dH s39P 81 114 [0x42d40d60e12adb82c5cc2b6db2c622cc332323b50b7bb0c7f09f09cddcf094322a826d80bf6dfd166336bc0c80e52200b5003bb22003bf00bc]) c l4 n4
  have l5:=(LNa l5_0 (LNa l5_1 l5_2))
  have n5:159=s39d5.length:=by decide +kernel
  have l6_0:=lSF2 s39d6_0 159 s39x5 (dH s39P 1280 2 [0x10010101010101011010101010105e7ae1010101011010101054544524254e123230e41010101010110101010101045e04554454e1011010015e16a6a0e210,0x10101101010105e3011010017e70e21010101101010108e10130300137737738380e21010101101010107e10e2101010101011010101010106e2868677677011,0x1001274223320e01011710107474474e10110100147474e10e21010101101170101047e0470e01010010105445242544232300715100233264460e15531312b,0x6320034360e13838101020710e01120021bd00550020302030080e120e050e0203060f0a0e750b082b0288b080b0e12b052644b0e35646040600b5b706bd4394,0xcd030bf0300464f595383583d855c0656f5ad91ce54b8451940e1220e1cf0303553e1a634354b304054542323445b934533c134340e010100101054452425442,0x3230edb10eac20e9bac3c4d038a3375f5b38633ac56f5cc6138433ac7940022020200a030e02353253a53321300263a33bb1d138634338633a43aa0303a3c5c7,0x3a3c8363e110383a3b303034232bc334349be44711bd5c9493438d28310011400101e000412f08be223321e10e1140d3cad4dacbd51d642dbccdc232349232,0x3005df0506560e1d30f0a0445525e025f28f29f0bf0c23230045442424b04e0544b0ca44b045242544540404d440054242454e0141020e144f0d95e06dabd552,0x2502f284e00550be00f2a44233251025e0c95dbf295544a4a404044d2cb400cc44f0e2424e0141020e1494e164d54dc4220430300424323e0102344334340104,0x14001010544524254423230e0110612f4bbe223320e01e3001f2b1f0f6001f10f2cf119f2d95504055f2e60be0565f2ff125e06233214203a030aa3f300303a2,0x32f313363132067be6f5d61f2bf2e513836f5e61f0f38f00f2f223322332af016dd665600f10265f12552523320e26050e15a55f1362a26a5a5a6446b0b0f2c2,0x552b0e04b04b0b055446f1122550e15e06dd6449f2d6262ae100af0000f01addf14661122610011007178f027e16001880ef60f320e5f0200b10e5f03f15f16f,23]) c l5 n5
  have l6_1:=lSF2 s39d6_1 159 s39x5 (dH s39P 1478 15 [0x1101001274223320e37447440f4c3022373e04360e5373875526f18bd2bd721e167761e17e1f04f0543be337f045f1934341f33f05011010012742233200110,0x110074473308302e03783325200332138360e32002733f34343638383638833483e1630331d2f00008830033f35831e0601061010e02c0f36223321e10e0f1a,0xf1bf1c9f1d9d860c0066760406e2f37f386e12332142038030f4d83803038232f3933631320f37223322332f1e18f066de60f1a060e167266f38662523320e1f,0x1f706606866f20628268686b0f1bb06b0b0442662b0e044b066f1c600442266006e1de6f1d9c58004462628e100f068def21661411d91c61040110012b8f4e22,0x3320e01e2f1800f3af3bf22f23f07f3cce70b80f4f7e0060447f3df3e7744233220153403044340303423243e042013f3d22332233284f24f25490f3af0a0662,0xf0a7f3e772523320e47f027060064477f3ff4024424f3b4b04627424e0744b047744b0447f22446244220141007740047474e077f23bd662200606044f4197e1,0xf07448244220141c74008f04484004f2444f424e1f3c446220e149448f05f2540e2101030101101e001010301101106373776e238323200f502e082002e05200,0x242602020202d650e122f4320f51020e1232e082002e05200242602200220f1e722f442aa3f43ccf01030f4588f443f06f24f46030432332b43f262692323532,0x33220f4730300f48236f2733223e125226adc6866f25432324344dd030f5243de4b33b30303134b4343e0220f5320200b32e452e13bb22f342e440e0202e00e1,0xf540305353a003f4963f5f323200f602e0b120e22f61260202c20202df50e122f5520f62020e1232e0b120e22f632602f32200220f1f722f5620f64302237800,0x3f65360e32002733f572ba0f6602f03220f6702e8326f5822b4c33f55f0bf13030f68f15b4f563f20f3ff693f6a0303743b43f2626f5823e0220f6b20200f6c2,0xe432c4f492f1622f572e4603f6df6e3305300f6f36f2733226d0f0c6f1766f4063232644600f7025502332142055d1544550f710644266023321420664e16604,0x30300424323e042246643434565b75e0f7256f7300b5045223325102550f740b5662740233220157766773d7030f75f0d9d73f760309f413b4232b4336353224,0x3a20343e1cd00f772f78c12233014203344f45a4382034330f790cd8bf332f7abe223301420f0983344f4684323e060f7bc10be00f7c33b42536325422b9b4c8,0xd7f0ef14b4f19d7f35f21f42b43f263b4446633663344f7d00424f7e203324102f474e00f7f04332f8042233020148f333344f484e00406466040643363f2734,0xe02433425442244]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:122=s39d6.length:=by decide +kernel
  have l7:=lSF2 s39d7 122 s39x6 (dH s39P 1831 126 [0x1101101e05b601e05b201e0af4a01e08b101e0b5b701e09cd01101010101010101011010101010105e78a8a011010101101010101010101e001170101010101,0x15b201e07bf01e08b101e08d801e09c001e0d9ce0157757757578e10110110115011501180118011b8011901010110101010101011010101010105e78e101101,0xe05011cf0118011b90119011b30101010110101010101011011c10101010105c2ba58c35c45d08c58c61e35115e21515151551151155115cf11a1c71bb1d11e1,0x5eac85e085e0bc5e09ac9ad201101010101e05011a0118011f0801190e21e2501010101e00110101010105e0ad35e5ae11e2515118318e21a1a51ca1831311aa,0x313b911d41da153cb38a553c835aa5d55d631183db8a3aa3ccaa39011010101010115011501e0af4a01e08b11190e21010101e0901e101010101101105e76aa6,0x1e25151a14119119e251dc141df1911411f28f29114b3114f0bf0c54f0d54f2a49f0e554bc45f4bf2b44f0f44f10484cc484f2c1e00110101010101150115011,0xa011811f110e2101010101e291010101011011045e04554454e199f11691e19f2d556f2e6955689f2f69a81e55151a1a119911951f121a1f3016119115f31f00,0x5af0156dd56969f13a690010010110110101010101010101e05110101e00101011f1401715778f0257e057571801180119011f32018e1117e0cf115e01e0787e,0xf037e097e0b37711711c11151151ca181dc1f12551e1571717177f15157757757578f168f170e21010310110101010101011010118310101e00107373771501,0x117e2381838319011f4c0131883b9118e035883f037531139883b3881e2c7171133181df1f3071718831e08818173f183887f047f0583f19883119f3311691e,0x2bb161d41811911699b3656f346965689f3569881e061718181e09e0116f36f1a68f1b66f1c66969f1d8690e2101010101101101010101101170101011911010,0x1147e0477447150101174e1180101181b31e0b3f374b3119e045b3f384b375484f4d4b3481e5d1171da1411411971f147f1514181991e1bd4f39f1e74f0674de,0x49f1f44f2044f21010101010110117011501e08f4e01e08b11190e2101010101101e001010101101e0bd6776776e2886575c22a55a2253cb352b1213c8312f3a,0x5f0b5f312787282b1373f18272f3b313f0321f367f397258252b18b12882b22b22552b13f222b13f23293f072f3c39575ba5b255d355f4f5f3d5f0c5f0057f02,0x75b2f3e7f247f1a7f1e7b1e05b25b2f25f3ff40f415a858778b1b1b28b18b1575c35e2f0d5f015775f1b7f0675b25b2575c45e14d55454f2a46dd514bc416f42,0x577547f0446f1c44de66f50414b3614b2b254b255945696994e284f07484f4345e019f5169516971619f4469b2689f4569985e175d05e2d65d759f0e5695775d,0x77f0576979f1f65b2b25d7b255695596996a88c5ac9ab443db34b1a4f0f49f13a13cc31f46f26b48f1684b133f1949f1d44f208f47f48313b38143f2234b1944,0x9b453f0735f27f524894839399488314f5339413941314f54354f49394539b1488a88c66d2a6433464f1046968f17643346944f21643f2334b164464839489]) c l6 n6
  have n7:26=s39d7.length:=by decide +kernel
  have l8:=lSF2 s39d8 26 s39x7 (dH s39P 42 85 [0xb6b5b7cdb2bfd8b2b1c0f4ab1d9ceb8cfb2b9c1b2b1c2bab1c3c4d0c5b1c6c7b2b1bbb2d1b2c8b1bcb1c9]) c l7 n7
  exact lSr2 s39B l8

def rT:=0xffff3322fe023e22
def rR:=[0,1,2,3,4,5]
def rE:=[(0,0,1),(1,1,3),(2,8,12),(3,2,10),(4,5,21),(5,8,40)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(93458488382720,4,[2,5,1],false),(2694881440,3,[1,4,3],true),(0xa000a000a000a0,3,[1,4,5],true),(858980352,3,[3,0,2],false),(0x30003000300030,3,[5,0,4],false),(65535,6,[3,0,2,1],false),(0x500050005000500,4,[4,1,5],false),(252641280,3,[3,0,1],false),(0xcc33cc33cc33cc33,8,[4,0,5,2,1],false),(0xf0f00f0ff0f00f0f,9,[2,3,0,5,1],false),(1426085120,4,[4,1,2],false),(21845,4,[3,1,2],false),(0x5555555555555555,8,[4,3,5,2,1],false),(65280,4,[0,1,2],false),(0x1111111111111111,4,[3,5,4,2],false),(4294967295,8,[3,4,0,2,1],false),(2863311530,5,[1,2,4,3],true),(0xf0f00000f0f,6,[3,0,5,1],false),(0xf0000000f00,4,[0,1,5],false),(0xf0f0f0f0f0f0f0f0,6,[4,3,5,0,1],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,5,3,4],true),(0xf0f0f0f0f0f0f0f,8,[4,3,0,5,1],false),(0x808080808080808,3,[4,3,5],false),(0x3333333333333333,7,[3,5,0,4,2],false),(0x505050505050505,6,[4,3,5,1],false),(0xaaaa5555aaaa5555,9,[0,3,5,2,1],false),(0x404040404040404,3,[4,3,5],false),(0x5050505050505050,4,[4,3,5,1],false),(5519032976645,4,[3,1,5],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,1,3),(3,3,0)]),(6,[(2,1,0)]),(5,[(2,3,2),(1,4,1)]),(7,[]),(8,[(2,1,4),(1,3,2)]),(8,[(2,1,4),(1,3,2),(1,4,2)]),(9,[(2,4,3),(1,5,0)]),(5,[(2,3,2)]),(10,[(2,1,0)]),(11,[]),(12,[(1,3,2),(3,4,5),(3,0,5)]),(12,[(1,3,2),(3,0,5),(1,6,2)]),(6,[]),(0,[]),(12,[(1,3,2),(2,4,5)]),(13,[(1,0,1)]),(5,[(1,1,3)]),(12,[(1,4,3),(1,5,2)]),(12,[(1,3,2),(1,4,5)]),(14,[]),(15,[(1,2,4),(0,0,3),(2,5,6)]),(16,[]),(17,[(1,1,3)]),(17,[(2,1,3),(3,3,0)]),(18,[(1,0,1)]),(12,[(1,4,3),(1,3,2),(2,5,2)]),(10,[(3,0,2)]),(10,[]),(17,[(2,1,3),(0,3,0)]),(6,[(3,0,2)]),(8,[(2,1,4),(2,3,2)]),(15,[(2,2,4),(1,4,3),(0,0,6)]),(5,[(2,1,3),(2,0,2)]),(19,[(2,0,2)]),(19,[(1,4,0)]),(17,[(2,3,2)]),(8,[(1,4,0),(2,5,2)]),(20,[(1,3,4),(2,5,2)]),(13,[]),(15,[(3,4,0),(1,5,1)]),(9,[(3,4,1),(1,5,3),(1,0,3)]),(21,[(3,4,1),(3,0,3),(1,6,5)]),(15,[(0,4,0),(0,0,3)]),(15,[(3,4,0),(3,1,3),(1,6,5)]),(17,[(1,3,2)]),(5,[(0,3,2)]),(17,[(3,3,2)]),(21,[(1,4,3),(0,1,5)]),(5,[(0,3,2),(1,1,4)]),(5,[(0,3,2),(3,4,0)]),(17,[(0,3,2)]),(17,[(1,3,2),(0,0,4)]),(15,[(1,4,3),(0,0,5),(2,2,6)]),(17,[]),(5,[(0,0,2),(1,1,4)]),(15,[(3,1,3),(3,5,0)]),(12,[(1,4,3),(2,4,0)]),(12,[(1,4,3),(2,5,0)]),(12,[(3,4,1),(1,5,0)]),(22,[]),(12,[(2,4,3),(1,5,2)]),(19,[]),(8,[(1,4,2)]),(12,[(1,3,2),(3,0,5)]),(21,[(1,2,4),(3,0,3)]),(12,[(1,3,2),(3,4,5)]),(12,[(1,3,2),(0,4,5)]),(21,[(1,2,4)]),(8,[(1,1,4)]),(21,[(1,2,4),(0,4,1)]),(15,[(2,2,4),(1,4,3)]),(23,[(2,4,1)]),(21,[(1,2,4),(2,4,3)]),(15,[(1,2,4),(3,4,0)]),(23,[(3,0,3)]),(8,[(1,1,4),(1,4,2)]),(9,[(1,2,4),(3,0,1)]),(21,[(1,2,4),(0,5,1)]),(20,[(3,3,4)]),(20,[(1,3,4)]),(21,[(1,2,4),(2,5,3)]),(15,[(1,2,4),(0,0,3)]),(15,[(1,2,4),(3,1,3)]),(15,[(1,2,4),(3,4,3)]),(23,[(1,4,1)]),(23,[(1,0,3)]),(17,[(2,1,3)]),(21,[(2,2,4)]),(12,[(1,4,3),(1,3,2)]),(8,[(2,1,4)]),(12,[(1,4,3),(2,5,2)]),(21,[(2,2,4),(2,4,3)]),(23,[(1,0,1)]),(8,[(2,1,4),(1,4,2)]),(8,[(2,1,4),(2,4,2)]),(8,[(2,1,4),(1,0,2)]),(21,[(2,2,4),(3,0,3)]),(15,[(2,2,4),(3,1,3)]),(15,[(2,2,4),(3,4,3)]),(15,[(1,2,4)]),(24,[(1,3,0)]),(18,[]),(21,[(3,4,1),(1,5,0)]),(25,[(3,4,1),(1,5,0)]),(20,[(2,0,4)]),(23,[(1,2,0)]),(8,[(2,3,4)]),(15,[(1,4,3),(0,5,0)]),(15,[(1,4,3),(0,0,3)]),(24,[(3,0,2)]),(21,[(3,0,3)]),(15,[(1,4,3),(3,1,3)]),(21,[(0,4,1),(1,2,5)]),(8,[(2,0,4)]),(15,[(1,4,3),(2,5,1)]),(8,[(1,0,4)]),(12,[(1,4,3),(1,5,2),(3,0,6)]),(15,[(2,4,3),(3,5,0)]),(9,[(0,4,1),(1,2,5)]),(21,[(0,4,1),(2,5,3)]),(21,[(0,4,1),(1,5,3)]),(15,[(3,4,0)]),(9,[(3,4,1),(1,5,0)]),(8,[(2,1,2)]),(21,[(3,4,1),(1,5,3)]),(8,[(1,3,2)]),(8,[(2,0,2)]),(21,[(3,4,1),(3,0,3)]),(15,[(3,4,0),(3,1,3)]),(15,[(0,4,0)]),(8,[(1,3,2),(1,4,2)]),(8,[(1,3,2),(2,0,2)]),(21,[(3,4,1)]),(8,[(2,4,2),(2,0,2)]),(26,[]),(5,[]),(5,[(3,3,2)]),(15,[(3,3,0),(3,4,3)]),(8,[(2,2,4)]),(9,[(1,4,3),(3,0,5)]),(21,[(2,4,3),(1,5,2)]),(21,[(2,1,3),(1,5,0)]),(27,[]),(21,[(0,4,3),(1,2,5)]),(21,[(0,1,3),(1,2,5)]),(21,[(3,0,3),(1,5,4)]),(21,[(3,0,3),(3,5,1)]),(24,[]),(15,[(0,4,3),(3,5,0)]),(15,[(3,4,3),(3,1,3)]),(21,[(1,4,3)]),(5,[(1,3,2),(0,0,4)]),(5,[(1,3,2)]),(15,[(2,4,3),(1,5,1)]),(15,[(3,4,3),(3,5,0)]),(21,[(3,4,3)]),(15,[(3,3,0)]),(15,[(0,0,3)]),(15,[(3,1,3)]),(15,[(0,0,3),(1,4,5)]),(15,[(2,0,3),(1,5,4)]),(15,[(3,3,0),(1,5,1)]),(21,[(2,4,3)]),(21,[(0,1,3)]),(23,[]),(8,[]),(12,[(3,4,1)]),(12,[(1,4,0)]),(12,[(1,4,2)]),(20,[]),(12,[(0,4,1)]),(12,[(2,4,0)]),(12,[(2,4,2)]),(12,[(3,3,1)]),(12,[(1,3,2)]),(9,[(1,2,4)]),(12,[]),(25,[(1,0,4)]),(9,[(1,2,4),(2,1,3)]),(15,[(2,2,4)]),(9,[(2,2,4)]),(17,[(3,1,3)]),(9,[(3,2,4)]),(24,[(2,3,0)]),(24,[(1,0,2)]),(21,[(0,4,1)]),(28,[]),(23,[(1,2,1)]),(15,[(1,4,3)]),(21,[(2,1,3)]),(8,[(1,0,2)]),(15,[(2,4,3)]),(9,[(0,4,1)]),(9,[(3,4,1)]),(8,[(2,3,2)]),(8,[(2,4,2)]),(9,[(3,4,1),(2,1,3)]),(9,[(3,0,1)]),(15,[(2,3,4)]),(12,[(1,4,2),(3,0,5)]),(9,[(2,4,3),(3,5,1)]),(21,[(0,4,3)]),(15,[(0,4,3)]),(21,[]),(15,[]),(25,[(0,4,1)]),(25,[(3,4,1)]),(25,[]),(9,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[1,5,9,10,11,12,13,17,25,26,27,28,29,30,31,33,37,40,41,44,45,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[0,2,3,4,6,7,8,14,15,16,18,19,20,21,22,23,24,32,34,35,36,38,39,42,43,46,47])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[3,1,0,2,4,17,14,8,18,26,12,6,32,58,43,64],[66,21,13,27,169,76,152,20,140,104,5,106,24,174,67,89],[11,72,126,31,39,60,97,68,49,44,170,209,90,9,73,181],[79,94,208,38,92,40,134,179,155,115,29,91,137,193,139,112],[171,63,161,78,147,162,163,7,35,34,167,52,190,196,173,107],[172,230,231,157,175,203,214,105,184,215,216,217,263,75,222,225],[62,69,118,218,219,220,226,233,238,243,281,305,331,374,109,117],[122,160,16,234,235,236,241,257,272,302,325,330,342,70,81,87],[95,110,129,130,135,154,10,229,23,232,237,240,242,247,254,258],[260,261,267,276,279,293,300,304,334,341,489,502,572,177,194,221],[223,227,228,244,248,250,251,252,253,255,259,262,264,266,268,278],[282,285,287,51,301,303,307,313,318,319,324,329,335,336,339,340],[348,352,283,372,406,421,423,425,101,432,436,453,469,530,119,549],[567,568,580,598,176,15,22,224,239,249,265,269,271,274,280,284],[288,291,292,294,50,297,299,56,309,311,314,317,321,328,332,333],[337,338,343,344,349,85,310,320,351,390,392,409,412,422,430,434],[435,439,478,482,492,494,498,504,506,508,534]]
def rd4:=mD WD WP 103 67 [0xb1b3baf0084fd174b32f73b0b3dd5f1064b1cbce1b54b1f99cbb2b1cb1f008412f00b8d54102f00f104f2f12f00d54102f37f004f4d58f1e4c4f4ddd58402f37,0xf9af084fd17502f37b0b12f9afd21964fd176b102f9a4ce1f2a2f004f4df1f58b54]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 402 10 [0xd4725b88407c28b540725f3884d7025f5d90725fd1779c407dd59075f098b54fd178025684025f09fd21a64fd178025f099072f00584b10728f5e4b1072f0084,0xc4fd1190259c4f9b7b207fd21bb2d4b332c264d4b325b884b3b925f1064b3c6cfd69b30c28b54b325b8f0484d0b3ba259c0d0b3ba354b1b3ba8b54b32f73684b,0x1b3ba2f08b0b3dd5b869b325f106d54c4b30dd5840f9c58b54b1b302f008402f9cd664cb1f2b58b54cbce1b2b1cbce1264b1cb108b54f99cb15b0b1f99cb1264,0xcb1fd11a58b54b1cb1b0b1cb12f0884fd1791058b54b1ce10cc9b110ccf0084b1bd10b0103f74c264105b78f1e410f055f0964f9d102584d41025f094b10fd11,0xbfd21c264b1fd21d0fd11bb0b1f9e1b9b0f2cf9d10254b110d8f0084102f75c2910fd11c8b54fd11d10b210f75c2b2c0103f75c24102fd17a584b1102fd11e9b,73064585129]
def rd5_1:=mD WD WP 402 48 [0xba105f388410f738b54ba10f00584b1ba108f5e4b1ba10f008410fd21e5f2d9c4f4e1029fd174102f7391025fd11e9f4e102f089f4e102fd11e9d010dd5910dd,0x5f1064b112b8d5b54102f00b884b1102f10b54b1102f38841025fd17b9f5f102fd21f910fd17c8b54105fd11fb2c810dd58410dd5f0964102f005d54f2fb112d,0x5b54b1102f379b1102d5f5e4b1102f00d54102fd17d584f151028fd2204f15102fd17d8410ddf4f59f4ddd5690fd12058f1e4c40ddfd120584c4fd17e0ddb010,0x5fd17f8f1e4fd22110dd58410ddfd222b010fd2232b0b112fd22464b1f9e126d54102f37f084b102f37f9a64fd175b102f379fd176b1102f374102fd180584fd,0x225102f509102fd180b0ce102f0054b1ce1f2a2b54b1ce102f5e4b1ce102f004b110f09b54105fd1218b0fd226025f0964fd2271025f094f1f0f1a58b54f1f1f,0x9fb2f4d0b20f1ad6b2b10f1ab2102f00f2084fd122108b54]
def rd5_2:=mD WD WP 69 118 [0x10f2a2f0084b1102fd17b9f2f102f009b1fd12308b54b110fd228b2b1102f008402f1ad6f2d4c4f4d02584b1102fd2299102f00f089f2cc810dd54]
def rd5:=(rd5_0++(rd5_1++rd5_2))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 461 108 [0xf161032c2641073c26b54d01072584103256fd18141025f518410325f51d94c910f762564103256fd18241025f6084c010325f604b110f613264b1ce1079c4b1,0x10728410f61256ab110f6129b11072f08ac17b925b8647b925b8684d47325b864d4072584b107b9264073256f1e4073f055b764f770735af1507329073f78259,0xc8073b9254073f742564073d856f51407d858b54fa0072564fa10732540f72732c264da0b40fd22ab4f160b4072c2684c9072c2640732c26b54073b0c0073c26,0x40725f04840732fd22b564ba0758b54c4ba072584c8ba073254c0c4ba073ad7f5a0732640732fd1245ad0073258407325f1064725b868d540725b88b54d00725,0x840725f1069c907de2564073256f3d407325f3864c0d0073254fd22c07256407fd0e7b2073256fd1814073fd12556b54f0603256f5d4]
def rd6_1:=mD WD WP 441 97 [0xd703256f5d40725f5d840732fd18364d7f18c10259d7f18025684d7f18032b764c8f180732540725f518407325f51d94c40dc72584c80dc7325407fd22d25640,0x7325fd22e4fd22f072564c907f76b2073256fd1824073f7656b5407325f608407b2c007325f6040732fd23056407325fd184a0725fd184684fa2d70259d70725,0x8b5407325fd17764f16c8073254fa3072584cd072564fd185073254fa4073264f390732540725f79840732f2064b107329c8073258407325f0964fd1190325ab,0x10f617329b10732f30a07dd5684f7707b2c407258d54b10726af15072684ce0f6272564c4ce072584b1ce07264c40f6272584072fd1836afa2c4072590f3a725,0x6a075b78b54c80725840725f09690725f0964f2c072590725f7a84c70758b54f1f072b20fa5b407cfb0f2507b2072d6b0]
def rd6_2:=mD WD WP 415 101 [0xb107258b54b107290725f2db0fd119025684c407cf25907cf2d664fa4072684f9b725b0072f20b0f11c407259f11072d664072f4f584c4b10729b1072690f617,0x25b0b10f61729b1072f309b1072f08a0725fd18664c90f3a7259c9c807254fd1870732640f3a7f26259cd0f3a7b00f3a7325f314c80f3a73254073256fd23140,0x7f2625f314c807f26254cd0725f314c8cd0725407256fd1884c8073254fd189072564fd232c8073254fd18ac8079f2cc8073b0f2cc8079fd18b072564fd233b6,0xb33b925c29b33b929f03b3ba3259d4b6c1b3b925b8ab3b925b8684b33f0525b864d4b33b2d4c1b3025ad4b302584b1b30b9264b303256f1e4f15b303264b3c63,0xcf59b1b3c6329b3c6cf5684b3c62d6b0b1b3c62b0b3f0a32c264b332c26ca4b302c2684c9b302c264b303c26b54c0b303c264]
def rd6_3:=mD WD WP 443 3 [0xb3325b86f044b3025f0484b3ba25b869c0b3ba35b864d0b3ba325af0db6b3ba058b54b1b3ba32564b1b3ba32ab3ba58b54b3ba2d6684b1b3ba25b0b1b3ba29b3,0x3de256ca4d0b3032584b30325f1064b325b868d54d0b302584b3025f1069c9b30de2564b303256f3d4c0d0b303254b3032f2064032f9c59b30dd5684c4b30258,0xd54b1b3026af15b302684c4b3ce0259b1b3ce0264b30cf58b54b1b302b002f9c5684b30cf2d664b302f20684f11b302d664c4b1b30284b1b30269b1b302f0891,0x3256fd23441025fd126841f3b058b54fd127102584c910fd1282564103256fd2354c0fd127103254b11fd1290264d010d2258410d225f1064f28102c2ab11f2,0x7329b11f272684b1cb103264cb1f2b25684cbce1b2cb1058b54b1cb102684cb132fd23664cb1fd11a3259b1cb132af99cb125684cb1fd11ab2cb158b54b1cb12,1668]
def rd6_4:=mD WD WP 451 29 [0xb11032fd18c64fd17910256841f2b0cc58b54ce1b4b1ce102cc6410f7b58b54b110ccb0b1102f7b64b1102fd18c684b1102ccf08ab1102fd12aad0bd10259bd1,0x356f3d4c0d0bd10354b1bd108b54b1bd102f0884fd12bb1102ad4bb1325f3e4103fd2372564fd12c10325f3e4fd238103264d41032c29103b9c26b54ba103f7,0x4564d41025b884d010b925a10b925f1064d4c1125b8ad4125b884b11b92b864bb1b92f639d4bbc11259d4bb12584bbb11b9264d4c11025ca4f3910b925410258,0xf1e410f055b76841025f64afd18dd410259fa6b6d41025b7a10f78256ac810b925a10b925f0964fa7b11b92af2fb6b110fd11bb0b110b92f309f0303f6525ad4,0x10325f1e4f03103f05b76403f6525fa8a03f65256f1e403f05f655b764fd12d0325fa8afd12d03256f1e41035b79c71035910325f1ed94fd12e1035b764d4103,0x25f644103256fd2394c010325f644]
def rd6_5:=mD WD WP 436 10 [0xc810325d5410325fd11f64f151032fd18eaf9d10325ad4c810325403f78fd23a2564103256fd23b4f2cc810b9254f9dc81039fd18fb6103fd23c2564f2e0258b,0x54c8f2e0325410258fd0ee410f3f58b54fa9102584103256fd23d4c0fa9103254125b8f7c84b10f0232640f02258b54c40f0225840f022d669b10f022b0cd0f0,0x22564c80f023254fd12c102584b11032f32410cf5f3284f2510b2102d6b0b1102b0b1fd12f10264c41c60cf5841c60cfd6641fd1900258410fd13058b54b110d,0x8b0b1102d8f0884b1f0703264b1f0702684b1102faa64105c28b54c4102c284f4010259cd102c264c81032c24c0c41039fd23e132c2641032c26fd23f4fd1311,0x3c26b54fa0102c264fa11032c24103c28b541032fd11c64fd11d10329102c28b5410b2f40102c284102fd11c69fd11d102b0c910f0f2c2641032c26fd0f1410,270847339348]
def rd6_6:=mD WD WP 440 120 [0xc0103c2b541032f75c264103f75c26b54c0f401032c24c0f40103a1025b8f04841025f048fab4fd1321025f0484102d69b11025b0b11029fd24010326f044ba1,0x5b88b54d0ba102584ba1035f3864c0d0ba10354f4e1032564b1f4e1032ab6b1ba103f30910fd13358b54ba10d6b0b1ba105b0b1ba109ba105f2db0fd1911025,0x84c4b1ba1029102f736af4e1025b0b1f4e1029b6b1ba10f30b0b1ba102f08ad0f7d1025a10325fd19264f11d0103254d0c1102584c11025f1064d010258f7e41,0x25f106a1025fd24168410dd5b89d010258d541025f106a125b88d5b54b112b86d54f7f125b88b541025b88f3d4d010de258410258f3d4b1102b88b541025f10,0x9f2f102591025f38b8841025f38a1025fd19269f11d01025af111025f1064d0b110284b1102f1064fd193d0102584facb6d010325f3d4d0103fad254]
def rd6_7:=mD WD WP 426 25 [0xb1db03264db0258b54b1db02684cddb02564c8db0325410258fd0f1410f0f58b54cd10f0f564c8103f0f541025f33fd19484b1102f33abb13dd56ca4b1102fd1,0x3464bbb1126d54bb10b78b54bb102f09641025fd1958410f262c264bb10f262f3141032c29c1ce1256ca4103fd2422564f0d103dd9cdf41029c8f410325410fd,0x19635b76410fd243325ac8103fae254f40103fd1359f39102584f2cf3910254f391032f2040f4232d664b10f4232903f1a58b54b11032f0084032f1ad664b103,0x2f1a9fd12210329b1fd197b6b1fd198b2b1103fd1999b1103fd19a9b10fd19b329b1fd1230b2b1f9e1b4c4fd19c10258410fd19d58b54f5f102b0c4f5f10284f,0x5f102fd244910fd136258b54c410fd13625840f42258b54c40f4225840f422d669b10f422b0102fd17cb0fd1371058b54c4fd1371025841025fd19e8b54fd245,0x10259b1ce10264105b78d5b54]
def rd6_8:=mD WD WP 427 19 [0x10dd5b7684c810258d541025f096a1025fd11f68410dd58b54b11025d59b11029f15102589f1510291025f2dd5910258f1eac410cf25d54c410dd25840ddfd12,0x56afd17e0ddb210dd5fd17fb010dd58f1e4c410dd584102f4f58d54c4f1510284fa7b1126d54f2fb6b1102f30b0b1102f08ab1102f3764f15102fd18e684f15,0x102f64afd1380258b54c4fd1380258410fd13958b54c410fd13925841025f508b54c4102f5084fd246102f5069102f508b54fa9102f508410258fd0eeb54c41f,0xd19f02584fd24710258b54b1ce1025ab1ce102ace1025f2d9ce102f2064f11c4ce10254b1ce1f430264b1ce1f2a9b1ce1fd13ab0b1ce102f309b1ce102f084f0,0xa1058b54b110b7b0105f09b0c8b110284b1102f09641025fd121684025f09fd248641025f09fd1219f52102f09ab1102f7a84f521058b54c7b110b00fd1a025b,0x1fd2490b4f1f10cfb0]
def rd6_9:=mD WD WP 377 125 [0xb1f1f1028b54f1f1025f2d8402f1a58b540cfb40b4faf0cfb410f9fb2105fd13bb0fd1a110cf5b0fd1a110cf58410cfd68b54b110cfb0102f20b010fd13c5b0b,0x1f2510b010fd13d5b010f2a2b2b1102f00584b6b110f2a28b54f2fb110b0f52b1109fd13eb6fd24ab1102b0b11028f5e4b1102f008b54b1102f0084b1102f2d8,0xb5410258fd24ba02f1a5f2d840cf2f1ad664f4d025684c402f1a5902f1ad669b102f1ab0faf0cf2d664c4102f9f58410cf2d6f2d4102fd24c584c410f9b2b0c4,0x102f20af39b6fd12210269b1102f4f9b1fd24d1029c4b11f43b2c4b110f5391f43025f08a10f53b2b11f43029b1fd1971026ab1fd198b2b110fd199b0b110fd1,0x9ab0b10fd19b2b0b1fd1230b2b1102f30f089b1f9e1026ab110f532f08ab11028fd24e4b1102f08fd24f84b1102f088f5e4fd250b1102f0884b1fd251102a]
def rd6_10:=mD WD WP 73 124 [0xf59f262564cd0f59b2c80f593254c8fd2520b2c8103fd253b0c81032fb04c81032f204fd18ff2cc810254f2cc8102f204c0f401032fb04c0f391032f204]
def rd6:=(((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 437 74 [0xd7103b92564f0310739107325c2be10732a10fb1732a1073256f044d7ba1032564f16b6ba107356b5410dc325b864d71032af1610325910725b8684d01073256,0x4d7f231032be10dc3256ca4f1610325bef0d10732564103fd125910325fd1a2a103256f5d4f18103256d9410dc325fd0f96410b2fd1a310325a10dc3256f5141,0xb2fd1a4103256410dc25684c910dc256410dc3256d94d7103f762564b6103256f604fd1a51032564d7c1b6d71025684c9d7102564d71032b7ad7da1032ac0d7,0x10325af16c7b410fd1a6b010f62b2b1107b2b110732bece1072568410f62b0107258b54c410725841072d66ab1107259b11072ac9c710725641732f80afd1a71,0x32910f3ab2cd107b0c8107325410fd1a83256410fa5b210fd1a9b273b925b8af1807b925a]
def rd7_1:=mD WD WP 445 64 [0xd7073b92564c107b007b925c5a07b925684073f0525640732fd1aa9fb20732907325fb3af03073b925af030739073256d54d40732564073b925b7a073b9256b5,0x4073b9256d94732d85b8640dc73d85af060b4d70732b0f16b6f860732a072d85684c9072d8564073d856b54c0073d856407325f81af6e07325a073256fb44fd1,0x3f0732564073fb5b007325c2a073290fb17329073256f044f06ba073564ba0f727329d7ba0b2f16b6ba0725684c9ba072564ba07325b7adaba07325beba07325,0x6b54ba0739c0ba073564ba073256d94c4ba07325647325b86ca40dc7325b864f060b4d70732af160732590732bc9c107329f6607325be07325b868407b2c9072,0x5b864073deb2073de25bef5a07325b8af5a07325be07325b86b54c007325b864]
def rd7_2:=mD WD WP 406 89 [0x73256f544d007325640732fd1189fd1ab07329f230dcb4d7f230732be0dc73256ca4f060b4f1607325be0732bc56ac107329f670732564073f55b0fb6073b0f,0xdb6fd254b60732fd2559fd25607329073fd125b007325fd1a2afd25707325a073256f5d4fa20732564f06f180b2d7b6f18c107b0f180725684f1807325b764f,0x18073256b54f18073256d94f060dc32564073fd15bb00dc7325fd0f9a0b4fd1a307325afd2580dcb40dc73256f5140b4fd1a407325640dc725684c90dc725640,0xdc7325b7ada0dc7325be0dc73256b540dc73256d94c40dc732564073fd259907325fc2afd15c07325a073256fd25a4fd25b0732564f16f060b2f060725684c9f,0x60725640732fd25c9fd25d073290f72732b7ad7073fd1ac25ab6d70732fd10d9b6d7073f7629b6073256f604]
def rd7_3:=mD WD WP 423 43 [0xfd1a50732564f16d70b2d70732bc9d7c10732ad707325684d707b0c9d7072564d70732b7ad7da0732ad7073256b54c0d70732564f1607325b7bef16c707325be,0xf56b40fd1a6b4c1072bc9072bc568407325f0c64f2907325a073256fb74fa307325640fd140b40fd25eb407325f63afd14107325a073256f794f110732564c10,0x725684c1073256d940725c5684073256f444ce07325640f62b407325b7684073258b54073cf2564f25073b00732d6684b1073259b10732564b10732684b10732,0x64072568d54ce07256840f62b4fa20b40725b79c70725907258b5407cf25684072568fb74f110725684f25b6c40725a072d669072568f444b10725684b10729c,0x90725b764c9c70725a0732f809b6fd1a70732b0c7b6]
def rd7_4:=mD WD WP 439 105 [0x73f1d2b764f0a07325a0f3a7325b7a0f3a7325be07f2625b7acd07325acd0725b7acd0725ac70732b790735b76b54c00735b76407325f31b74073256fd1ad4c,0x807325b74c80732564c80732540fc77325640fd15db4073fd1aeb007325b7a073256f7a4fd1420732564c7da0732ac707356b54c0c70735640f9273290fd1a8b,0x4f1f073256b54f1f07325640fa573256b540fa5732564fd1af0b4c007325b54fd14307325640fd1b0b40fd25fb4073fd1b1b007325fb8ac0c40732540fb97325,0x640fd1a9b40732f4f9073fd1b229b3ba3b9b0b33b925b8ac1b30b925ab30b925c5ab30b925684b303f052564b30325fb3af03b303b925af03b3039b303256d54,0xd4b303b92564d4b3039b303b9256d94b3c6325c564b3c6325684b3c6b2c9b3c62564b3c63256d94b303fb52564b30325c2ab30329]
def rd7_5:=mD WD WP 436 106 [0xb30fb13264b303256f044b3ba325b864b3ba3256ca4b3ba025684c9b3ba02564b3ba0356b54c0b3ba03564b3ba03256d94b3ba325c564b3ba325684b3bab2c9b,0x3ba2564b3ba356b54c0b3ba3564b3ba3256d94b3325b86ca4c1b30325b864f66b30325beb30325b8684b30b2c9b3025b864b303deb2b303de25bec0b30325b8a,0xb303256f544d0b3032564c1b303256ca4f67b3032564b303f55b0f0db303b0b3f56b4b3f56b2fd141b30b4f11b6c1b3025684c1b303256d94b3025c5684b3032,0x56f444b3ce032564b303cfb0b3032d6684b1b303259b1b3032564b1b3032684b1b303264b302568d54b3ce025684c7b3b4b30258b54b30cf25684f11b30b2c4b,0x3025ab302d669b302568f444b1b3025684b1b3029c9c7b302564b3032f809b3f0a0329b3f0ab2cdb30b2c8b303254fd142b3032564]
def rd7_6:=mD WD WP 425 128 [0xc0c7b303564b30f92329b3b4b3f1f0b4b3f1fb2b30fb9b4103fd260b0fd261103b0fd262b6103f85256d941f3b0325fd1b3641b4fd26310325a1f3b03256fd12,0x641b4fd26410325641f3b025684c91f3b025641f3b0356b54c01f3b035641f3b03256d94c110325f82641025f82684c91025f8264103fd128b2103fd12825bec,0x10325f82a103256fd2654fd12710325641fd266b41fd129b4b1d11032a1fd129025684d110258b54c4d1102584d1102d66ab1d110291032fd267564d1132f80,0x91fd2680329cdd110b0c8d1103254fd26910325641fd26ab4fd26b1b4103d225f4aa103d2256f324103d225c264103d22a103d2256f044f1213d225b86410d22,0x5b8684d0103d22564103d2256f334bb13d2256ca4f0d103d22564103d225fbabecb13b925be103f05cc9103fd26c29103fd26db0d3cb13b0cb1c6b2f281c60b0]
def rd7_7:=mD WD WP 442 124 [0x1032ccc264f28ba1025a1f273256841f27b2c91f272564cb10325fd1449b6fd1b410325acb103256fd1454b6fd1b51032564cb1325b8abbcb1325acb13256ca4,0xf12cb132564cb10325684cb10b0c9cb102564cb10356b54c0cb103564cb13fd26e29fd26fcb13b0cb1325fd144afd1b4cb1325acb13256fd1454fd1b5cb13256,0x4cb1325684cb1b2c9cb12564cb1356b54c0cb13564f281025b89103decc5a1032fd27091032fd2719bbf281029f2810256ca41032fd2725641032fd2739f12f2,0x8102910256fd2744fd2751025641032f7bb0b11032cca1f2b02cc5684ce1b410cc58b54102f7b5684102f7b564b1102cc684102fd276564fd2771032b0bb1032,0xf90afd27810325a1025fd12a84bd103f05564f03bd10329bd1032c2bef12bd1325b8abd1025b8684bd103de564c0bd1035b8ad0bd10325bebd103256f334]
def rd7_8:=mD WD WP 454 124 [0xbbbd13256ca4c9bbbd102564f0dbd1039bd10325fbabeb1bd10325beb1bd1032bebd1058b54bd102d6684b1bd10259b1bd102af031032bf641032c2910325bf6,0xf04410fd27932564b11032bfab1102bf684fd12b1025a10fd27a32564bb13b9256f3e4f03103b0d410325befd146103b9256410325f4a6f3e410325c2a103291,0x325f04ad010325abbfd14610326410fd27b325a10fd27cb210fd27db2bbf6913b9b0f03f691039d41032d8a103b925c2be103b92a103b9256f044f03ba10325,0x64d4b6ba103b956b54c110b925b86410b925b8684103f0525b864f031032ad4103259d0103b925bec11b925b8bef66b61b925b868413f05b925b864f0313b92a,0x1325b86d54d413b925b864d413b013b9deb2c013b9b0bbc11b925bebb1b925684bb13256d54d4bb13b92564d4bb139bb13b92b7ac110b9256ca4103f05b0]
def rd7_9:=mD WD WP 448 6 [0xd410325ca4f0d103b9256410b925f63be10b9256f794d4c1102564c110b9256d94d41025c56410f0525684f0310b2d41025a10b925b76910b9258b5410b9cf25,0x64b110b9b0b110b92a03b9f65259103b925fa8a103b9256f1e4f03103f052564d4b6103f05b95b7be03f05f6525befd12d03f05b0103f0525fa8a103b0fd27e1,0x325a103f05256f1e4103b0fd12e1032564103f055b7ac7103f055a103f05256d94d4fb21032564fd27fb4103b9256f644fa6103b92564d4f031039f03103b92,0xb7bef031fd2800325bef03103fd1b69b6103256f644fa61032564f031032b7ac0f0310325a10325b76d54f77103564f151032b0f151032afd12ed4103259fd18,0xdb6103fd281910325fd282afa6d410325ad410325b7bed4c710325be103f78b99103f789c0103b95b7ac8103b925bec8103b9254103f74b92564103f749103b9,2489226]
def rd7_10:=mD WD WP 460 26 [0xf2e025684f2e0325b764c7f2e0325af2e03256b54c0f2e032564f2e03256d9410f3f25684103f3f25fd1b764103b0fd28310325a103f3f256fd0ee4103b0fd28,0x41032564103f3f56b54c0103f3f564103f3f256d941025fbb684103fd1b825fbb64103fd1b825bec010325fbba103256fd2854fa910325641325b86f7c41025f,0x7c8410256f7cd54103fd2862564fd287103b0d3125b8684d313de25b864c0d313b0d310258b54103fd2882564c8d3103254103fd28925640f0232bc9c10f0232,0x90f02325c5a0f023256840f02b2c90f0225640f023f1db20f02325b7ac70f02325adab60f023256b54c00f02325640f023256d94c40f0232564fd16010b2fd28,0xab6103f34256d94fd28b10325f4a641025f4a684c91025f4a64103f1d29c7103b0103de259103256fd28c4fd12c1032564103256f32fd28d4c1103256f324103,0x25f328410b2103256f32fd28e4]
def rd7_11:=mD WD WP 437 108 [0xc010325f32410325f32d94fd28f1032564fd12fb61c603cf9f251c6039b11c6032afd12f10256841c60258b541c60cf5684f251c60b0c41c6025a1c602d66ab1,0x1c6029fd2901032564cd1c60b0c81c60325410fd291325641fd1900b2f6e1032b8afd13f10325ca41032fd130564b11032d8a10d858b54102fd1305684b1102d,0x89f0a1032564fa010b0fa1103254f070325684f070b2c9f070256410256fd2924fd2931025641032faab0c3103cf9b1c31032a102faa5684102faa564c310cf5,0x684b1c31029fd294102564fd295103b2fd296b6103fb5256d94fd13110325c2641032c2b8bef231032c2a1032c2c5a1025c2684c91025c264103f1d291032c2b,0x7ac71032c2adab6103f0f2591035c26b54c01035c2641032c26d94c41032c264103256fab4f4010325641032c2fd297afd1311032c2a]
def rd7_12:=mD WD WP 472 14 [0x1032c2f8164f0a1032c2a1032c26ca41032bcc264c1103291032c2fd298afd2991032c2a1032c268410b2c9102c264103f0fb21032c26b54103b0c01032c264c,0x10391032c26fab4f401032c264103256f04fd29a4fd29b103256f04410325b8a10325f04ca4c1103256f04410325c5a10325f048410b2103256f04fd29c4fd2,0x9d103256f044c010325be103256f04fab4fd132103256f044fd1321032564ba1025b8684ba1035b86b54c0ba1035b864d0ba10325bef0db610fd133b0ba10358,0xb54b1ba1032564b1ba1032be10fd13325684ba10258b54ba10b0c4ba102584ba102d66ab1ba10259b1ba102acdba102564c8ba103254c0ba1035b54c0c4ba103,0x54fd1911032564103fd29e25b8af12f7d13b0f7d1025b8684d0f7d1032564103de256ca4f0d1032b864d010325ca4c11325b86af671325b86413de25b86ca4f0,0xd1329d01325b8a]
def rd7_13:=mD WD WP 457 128 [0x13fae25b864f12c113b2f1213deb01032fd12491032fd1245befd29f10329fd2a010325b8af11b6c1f6610b0c11025b8684c1103256f544d0c11032564103fd2,0xa125b8be10fd2a2325be103256fd2a34b11032b864d0103258410325f1064f2f10325a1025b868f7e41025b868d541b4f7f125b868410deb410de25a1025b88b,0x54f111025b8684b11029d01025b8ad01025a1025f1069f2f10259c910de25b864c910de25bef0a1325b8acd10b2103de5b7ac810325b84c7103de5641032fd2a,0x45b8a10325b86f3d4fac10325b864103de5f81be103de256f544d0103de2564103de25b8be103de256f3d4103b0fac1032564fa01025b8afa110325b84fd1431,0x32b86410325f38910325f38befd2a510325ac0d010325b84c0d0103254103fad25b864d010325f544103fad256af0d1032afd193d01032564facb6103fd2a69]
def rd7_14:=mD WD WP 467 29 [0xdb032bc564c1db0329db0325684db0b2c9db02564db0325b79c7db0325adb03256b54c0db03256410fd2a7b2fd2a810b2103f0fbc9c1103f0f910f0f25684c91,0xf0f2564da103f0f2a103f0f256fd0f14103b0fd1b91032564103f0f2b7a103f0f59c7103f0f5a103f0f56b54c0103f0f564103256f33fd1944c1103256f3341,0x325f338410b2c010325f334103fd2a92564fd1b9103256f334bb13256cafd1474bbc113256ca4bb13256cad54bbf67132564bb132b76ca4fbcbb132591032fd,0x2aa564bb1032f63a10325fd134abbb11032a1025fd134684bb12568d54bb102b7684bb10258b54bbb1102684c9bb102b764bbf0a1325abbcd10b0c8bb103254b,0xbf0a132b764bb10f26b0bbcd10b0bb103b76b54c0bb103b764bb1032f31b74c8bb1032a10325fd19564bb1032fb8a103fd2ab256ca4f0d103256fd1474fd2ac1,0x326ca41032fd2ad564fd2ae10329]
def rd7_15:=mD WD WP 436 26 [0xc110256cad54f0dc11032564fb6103256d54103dd256ca4103dd9f77103b0f0d103256d54f1510326ca410fd2af3256410325fd2b0acd103256ca4cd10b0f0d1,0x32b764c810325ca410325fd2b164fd1ba10325afd2b2b6032fd1bb56ca41032fd2b3b0103f5556fb4403f552fd1bb564fd2b403f552910325fd2b5a1032fb06,0xca4fbcf0d1032564103fd0e7256ca410b210fd0e72564103fad256ca4103fd2b6b0103fd148b0f0d1fd2b7032564f0d103fd1489b6f41032bc9c1f410329f410,0x325c5af410325b7ac7f410325a10fd196b2fd2b810b2103fae25b7a103fd13525fd1bcbe103b0fd2b910325afd2ba10325fbaac1b6c71032a103fd1bd259103f,0xd1bd25be1032fd2bb910325fd2bcaf12cd1025af12c81032540fcd32bc564c1f56102910325fd2bda103256fd2be4f561025684fa31025afd2bf1032564fd185,0x103254fd1be1032564fa41032a]
def rd7_16:=mD WD WP 435 113 [0xfd2c0103256410fd14025684fd2c110325641025f63684f391032564f39103254fd2c210325641025f798410325f206410329c1ce10259ce1025c5afd1bf1032,0x5a103fd13db0f451032d6ab1f451032a0f423256841f2b032d664b11f2b032ace1032d6ab1ce1032a10325fd1c0af0a10325684b11032b764c8103258410325f,0x964f5210325ac7b11032a103cf58b54b110329032f1a5684103cf2d664b1103cf2a03cf2f1a5afaf03cf2910325fd13bab1f251032a10fd13c325a10f2a3256,0x84b11f4303256410f2ab0b1103f53b0b6b110f2a32684b11032f30ab11f4303264fd1c1b11b2fa7b6b110f2ab0f2fb110b0b11fd13ab2f52b11b2b11032f30af,0xd13eb11032ab1103f539fd19c102568410258f7eb5410fd19d25684c410258f7e4f5f1025684f5f102910fd13625b0fd2c310b21025fd2c49]
def rd7_17:=mD WD WP 415 64 [0xf4510258b54c4f45102584f45102d66ab1f4510290f42259fd13710b41025fd19e91f2b0258b54c41f2b025841f2b02d66ab11f2b0291025b768d5410258d5b5,0x410cf256d5410dd2568410ddb0f7710b2c410258d54b110256ab11029f151025684f151029fd138025b010fd139b41025f509102b0f7f10258b54f7fc4102584,0x1fd19f0256a1025fd1c09ce10258b54ce10cf2564f11ce10b0c4ce102584ce102d66ace10256f444b1ce102564b1ce102684b1ce10264f0a1025684105b78b54,0xb1102b7684c81025a1025f09691025f0964f2c102591025f7a84f52102569c71058b54c7b11026841fd1c20258b54f1f1b410cfb210cfb0f11102b2f2510b010,0x2d6b010258b5f444b110258b54b110291025f2db00cf2f1a56840b4faf0cf2b2]
def rd7_18:=mD WD WP 395 99 [0x102f9f56841025fd13b910cf25f2dac410cf25a10cf2d66a10cf2d664b110cf2684fd1be10259fa4102910f9b25b01025f209102b0f11c410259f11102d66410,0xfd13c25684b1f251029102f4f5ac4b11029fd1bf10256910fd13db2b11f430b210f2ab0b110f53b2b6b11025f08ab11f43026afd1c1b11b2fa7b6b110f2ab0f2,0xfb110b0b11fd13ab2f52b11b2b1102f309fd13eb11029b110f53b0b1102f08a1025fd18664c9f0a10259c9c810254fd1871032640f59325b791f220f2625acd1,0xf220b01f220325f314c81f2203254f0a10f262564cdf0a10b0f0a10325f314c8f0a103254103256fd2c54f0a10356b54c0f0a10356410f2625f314c810f26254,0xcd1025f314c8cd1025410256fd1884c8103254fd2c61032564fd18910b0fd2c7c8103254fd1bab6fd18ac8109f2cc8103b0]
def rd7_19:=mD WD WP 87 25 [0xf2cc810254c7fd2c8032564fd2c91b4fd2cab60fd1a03256b54f1f10325fd1c364b6c0fd2cb0325ac01032fb0afd2cc10325ac01032f20afd2cd10325afd18b1,0xb01fd2ce0fb93b2fd2cf10b0]
def rd7:=((((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))++((rd7_5++rd7_6)++(rd7_7++(rd7_8++rd7_9))))++(((rd7_10++rd7_11)++(rd7_12++(rd7_13++rd7_14)))++((rd7_15++rd7_16)++(rd7_17++(rd7_18++rd7_19)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 398 121 [0x1073b9256410732d8aba10732a107325b8bef23107325be1073256ca4f18103256410dcb2f0610b2d7b6f16b610732bc9c110732a107325c5be107325684107b,0xc910725641073f1db0107325b7bec7107325bedab61073256b54c0107325641073256d94c410732564073b990732d89ba0732907325b8af2307325a073256ca,0x4f1807325640dcb4f060b40f72b4d70b4f16b60732bc9c10732907325c5a0732568407b2c9072564073f1db207325b7ac707325adab6073256b54c0073256407,0x3256d94c40732564b6b303b9b2b3c63b0b3032d8b0b3ba0329b3bab2b30325b89b3f230325ab303256ca4b3032bc564c1b30329b30325c5ab30325684]
def rd8_1:=mD WD WP 428 70 [0xb3025684c9b302564b303f1db2b30325b7ac7b30325adab6b303256b54c0b3032564b303256d94c4b3032564103f85b01032fd2d091f3b032910325f82a10325,0x6fd2d14d11032bc564c1d11032ad110325c5bed110325684d110b0c9d1102564d1103f1db0d110325b7bec7d110325bedab6d1103256b54c0d11032564d11032,0x56d94c4d110325641c603d29ba1b4103d225b8bebb103d225be103d2256ca4f12103d2256410d225684c7103d22564c0b6103d2256d94103b92cc564d3103b01,0xc6b4ba1b41f2732acb10b4cb1b21032cc5b89bb1032cc5be1032cc56ca4f121032cc564f281032af2810b01032cc568410b2c9102cc564103cc56b54c0103cc5,0x64fd16110329fd2d2b610fd14eb2103fd14fb010325f90a103256fd12a4bd103b92564]
def rd8_2:=mD WD WP 433 81 [0xd3bd1032564bd1c6b2babd1b2bd10325b8bebbbd10325bebd103256ca4f12bd1032564bd10325c5bebd10325684bd10b0c9bd102564bd10356b54c0bd103564b,0xd103256d94103b925bf64d3103b01c6b4ba1b410325bfb8bebb10325bfbefd2d310325be10325bf6ca4f1210325bf64c1b6f2410325be10325bf68410b2c9102,0x5bf64103f1b25af01103b0c010325bfafd12b10325be103b9256f3e4d3103b01c6b4ba1b410325b8abb10325afd2d41032564c1103256f3e410325c5afd2d510,0x32564c7103256f3e4103fd2d62564fd2d7103b0fd146b6f69103b9b0103b92d8aba103b92a103b925b8be1b4bb13b925a103b9256ca4c110b9256410b925c5a1,0xb925684103f05b92564103f0591032fd1aa9fb2103b929fb2103910325fb3af03103b925af031039]
def rd8_3:=mD WD WP 463 87 [0x103256d54d4103b92564d41039103b925b7ac7103b925be103b9256b54c0103b92564103b9256d94f2e0325641032fd2d8b0103f3f2910325fbba103256f7c4d,0x31325b864d31025684d310325b764c7d310325bed3103256b54c0d31032564d3103256d940f0232564103f34b210325f4aa103256f3241c632d85641c6032bc9,0xc11c6032a1c60325c5be1c603256841c60b0c91c6025641c603f1db01c60325b7bec71c60325bedab61c603256b54c01c60325641c603256d94c41c603256410,0x32d85b8be1032d856ca4f8610325641032d8568410b2c9102d8564103d856b54c0103d856410325f81af6e10325a103256fb44fd13f1032564f07b4103f88b21,0xb21032d8b010325f8ca103256fd2d94c310325684c310b0c9c3102564103fb5b010325c2a1032910fb1329]
def rd8_4:=mD WD WP 454 89 [0x103256f044ba10325b864baf2310325beba103256ca4ba1032bc564c1ba1032aba10325c5beba10325684ba10b0c9ba102564ba103f1db0ba10325b7bec7ba10,0x325bedab6ba103256b54ba1039c0ba1032564c0ba103aba103256d94c4ba10325641032f93afd2da103291df032b7a10325b8fd2dbaf7d10325b8be10325b86c,0xa41b4f121325b8641032bcb0c11032910325b8fb3bef6610325b8bef6610325be10325b868410b2c91025b86410325b8b7ac710325b8be103deb0103de25be10,0x325b8f81afd1c410325b8bef5ab6f5a10325be10325b86b54c010325b86410325b86f54410325ad010325b864d010325bedbb4103f70b21032f359103f0f2910,0x325b8a103256f334bb13256ca4bb1032bc564bbc11032abb10325684bb10b0c9bb102564bb10325b7abb1032a]
def rd8_5:=mD WD WP 467 110 [0xbbc71032564bbda1032bebb103256b54c0bb10325641032fd118a1fd1ab0329103256cafd1474fd2dc103256ca41032bc9c11032910325c5a103256cad54f671,0x3256ca4f67103256410325b76ca4c710325a103f55b0103f552564103256cafb44fbc103256ca4fb6b6fb61032564103256caf544f0d103256ca4f0d1032564,0xf41b4103faeb21032fd2dd9103fd1352910325fbaaf121032bc5af12c11032af1210325c5bef1210325b7bef12c710325be1f21032bcaf561b4f561032ac1102,0xbc9102bc568410325f0c64f2910325a103256fb74fa3103256410fd140b210325f63afd14110325a103256f794f111032564c11025684c0c11032564c1103256,0xd941025c5684c010325c564103256f444f45103256841f2bb4ce1b4ce103256410325b7684c710325a103258b54103cf25684103cf2564]
def rd8_6:=mD WD WP 430 63 [0xf2510325684f2510325641032d6684b1103259b11032564b11032684b1103264102568f7e4f4510256841f2bb4102568d54f7f1025684ceb61025b79c7102591,0x258b5410cf25684102568fb74f111025684f25b6c41025a102d669102568f444b11025684b11029c91025b764c9c71025a1032f809c710329103f1d2b7a1f22,0x3259f0a1b4f0a10325be10f2625b7acd10325acd1025b7acd1025ac71032b791035b76b54c01035b76410325f31b74103256fd1ad4c810325b74c81032564c8,0x103254fd2dec7103256410fc7b0fd1c4c710b2103fd1ae910325b7a103256f7a4fd1421032564c7da1032ac710356b54c0c710356410f923291fd1c203256b54,0xf1f1b4f1f1032564fd1afb6c010325b54fd1431032564fd2dfc0b610fd1b0b0]
def rd8_7:=mD WD WP 55 79 [0xfbcc01032564103fd1b19f11c0103b010325fb8bec0c410325410fb9325641032f4f9103fd1b229]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++rd8_3))++((rd8_4++rd8_5)++(rd8_6++rd8_7)))
def rx8:=t16 rd8
def rd9:=mD WD WP 202 121 [0x10732564b6b30b4d11b6103d2b01032cc9bd1032910325bfa103256f3e4103b92564d3103b01c6b41032d89c310329bab61dfb410325b8abb10325af23b61032,0x56ca4f1210325641032bc9c11032910325c5a1032568410b2c9102564103f1db210325b7ac710325adab6103256b54c01032564103256d94c41032564]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [16983396]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 8 rB s0B s0L (zS 5 rB s1B s1L (zS 5 rB s1B s1L (zS 16 rB s2B s2L (zS 4 rB s2B s2L (zS 0 rB s5B s5L (zS 8 rB s6B s6L (zS 16 rB s2B s2L (zE 1 3 rB s16B s16L (zE 2 4 rB s24B s24L (zS 8 rB s6B s6L (zS 0 rB s4B s4L (zS 0 rB s27B s27L (zS 8 rB s3B s3L (zS 0 rB s28B s28L (zS 0 rB s30B s30L (zS 1 rB s29B s29L (zS 0 rB s5B s5L (zS 8 rB s3B s3L (zS 4 rB s31B s31L (zS 1 rB s32B s32L (zS 0 rB s33B s33L (zS 3 rB s2B s2L (zS 0 rB s35B s35L (zS 0 rB s26B s26L (zE 0 4 rB s39B s39L (zS 2 rB s2B s2L (zS 4 rB s25B s25L (zS 0 rB s4B s4L (zN)))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 214 134217727 37 27 134217728 (oL [0x40000008000001,281474978807808,4398046543872,68719477248,0x200000040000008,0x8000001000000,35184372350976,549755817984,8589934656,0x40000008000001,281474978807808,4398046543872,68719477248,0x200000040000008,0x8000001000000,35184372350976,4096]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,549755813887]) [2,32,512,1024,2048,4096,8192,131072,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,8589934592,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,4,8,16,64,128,256,16384,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,4294967296,17179869184,34359738368,68719476736,274877906944,549755813888,4398046511104,8796093022208,70368744177664,0x800000000000] rC1 rK1
  have l4:=lSF2 rd4 0 [] (dH rP 4 5 [189457]) c (LN0 true rT 3)
  have n4:18=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 18 rx4 (dH rP 126 43 [0x223322102e012332332e2332e2322332240332e0f1b2232e332e0bff1ebf322f1ff1f142e042f1b2e442e21212f20f20121f2012f28f281212e1f2921f28112e,0x3f20202f2922b01f0c2e03437740303730300303022]) c l4 n4
  have l5_1:=lSF2 rd5_1 18 rx4 (dH rP 143 79 [0x2e032e233220220220f1b22f1ef1ff2a2f2af64f642e1303003e0001401f2a22f233f652f23f6512131d21e0d21e341f4b1e1f241004e000400c5e00e0f2bf0c,0xf4cf6621f4ca212f162f160e022020272001400217f171e14f17441422412e012e1771414223e02]) c l4 n4
  have l5_2:=lSF2 rd5_2 18 rx4 (dH rP 24 31 [0xf1622f64f23220010102232342e2122]) c l4 n4
  have l5:=(LNa l5_0 (LNa l5_1 l5_2))
  have n5:139=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 139 rx5 (dH rP 229 40 [0x3b7b0363341331432233223e1213002e0120700b021f9a21e22f37056f1b0f1b2e11141f1b41e10010010101e031e1322841101e12042232e0442e012242e141,0x122002e1b703e10f1e33003303e00b0b00e0b0330b030f1e03e300330e0432e13e22e0130f1e3e202e033020220820265061fd01311bc06f1b223b6f1f2e2500,0x6b6061fd0131015636f1f101e1220022001e13e0]) c l5 n5
  have l6_1:=lSF2 rd6_1 139 rx5 (dH rP 377 77 [0xf20141131f20112e11e1011011556f2011434313312233223e202e21122001122b001323150062e0120b6005020f9b0611f4d06110156f201232f280b620f281,0x2e111221e322112e1112001220022412211221e1011001e1010010110115081c10151132343fd019411311311f291e1221322bc411221e1020f29220e1101010,0x131e201e00131e10e4110e0f9a40e040011031101e10202e202020212e002e2f2a2e1b62e3050022bc01f64f2a1bc01552200bc0f23f65332002bc32200501e1,0x2ea33223212232e332232e212e043139310322113e0212e132e232e232e012e232e232232b822]) c l5 n5
  have l6_2:=lSF2 rd6_2 139 rx5 (dH rP 451 97 [0x322f9c032b6b63022f24f2b2243341133113e02e2323433fd019f6633fd0193029f662e034bc43e2bc11bc33bcb832bc32bc32e2112e11e0211311f671e10110,0x311001e202f6700221e031bc1122bc41bc2eaf4c2e00110b6b602e10101011031e3f241e00b6b60f3700f2400b601e6b001100b022352e0102122005580e250e,0x2225511221e3002201e00022112250550b0085500bc2e31e12e1112230d223b03b03e203b033d233fd01c33f16b03bf3f16322f170f4edf23f1702e142114fd0,0x1e33f174e20e311043300f4b24411330053223e62e03532e03202c83e50b13e0223e42e33f2c2353232e132e0332e03f2c2e23fd021302e0c83e4223303030b0,0x3e1220e3b7030e03300330e13e120e03320f3802004004b0040b00b000b00e3b00b00b0020e1b040f380e0433403e10e5]) c l5 n5
  have l6_3:=lSF2 rd6_3 139 rx5 (dH rP 581 52 [0xf3933b1433f3944b1442e14e12f3932bff3a3bff4f3f3af4f2e032242f38224402e243342e242232e03e02c83f0e2c81c83e1c8c832ef20f4b2e03e12f4b2e3f,0x2d2ed3232f9d22332e032e33bf3232e333c83f502e0c81c83e22c8f2d32c832b0012f4e202f3b0f512f172e1b0060060f3a60122f51200b00f0df4b242f4f110,0x3320e020443314225422452542e0114433f3b4e2fd024f2e44f0d40200f2e220e341133044044040e02113340040020e1f9a040e1400402324f6822442e3422,0x402e1fd0f5232e142f2d442242e0423314e02b1f6842e0b12e14fd0f624542324fd0f62e342f2c2e142e342e242e01133002e00220e042242424fd025212e802,0xe002e202202e01133002204f3702e2f3700f50002e1334112e13e12e032e33312232e1b00e07032120110101131b02b0334b03120210101102e0101022110711,0xc81f0e12f52212f69f9e2242e2772e1992e142e4f5211f692e2f6a0711c81f9ef6ab01e031b01e5211c812c83f0e2c81f0e1e031e52f6bf6c12f6d2e1f4b2e2f,0x6b11f6d2e792ebf532e51c8c83f6e2e0c81f6c131e221f531211]) c l5 n5
  have l6_4:=lSF2 rd6_4 139 rx5 (dH rP 310 45 [0x2212e0fd100122fd100f521272f69f3c740f9ef3c122192e0122172e41221202e1f5412e012e2f6a2f531f3c212e1177312721c81e272112112e0120f6e27d82,0x12212e0142212e1312e1f6f2e0112e012142e112e112212e030300303b0f163b03f55b0f555a1f1bf174af4e0227bf447e10e0c90e3c90a020e4400440e44422,0x4e074e30e240ea10e0b00022341143f563e1221332e1f561f70002e012070221da2e0f2114f71112f2100f210f702200f710e240e340e7c9a0e2c90e1110e111,0xe1f9ff720aa020040f572115131b011233f561321232]) c l5 n5
  have l6_5:=lSF2 rd6_5 139 rx5 (dH rP 568 53 [0x2fd02921242122120f21201b0522120e0f73fd02a20f732fd0290212022114303e01133f0cf0c330e02343422332e134112203e011332e0012e00e1703200227,0xe0701001e00110112e23212232e132232e302e201122bc41bc22312201e00101e0011031e4220e12e3b00e07030e030300330343343313e243e043e043b343b,0x34223e12203e00e03300330223e1033200103e0030332d82332324f2c3e0b32231b333b33e1b3432e002e27020422492243442e7402e1fa042e032442242e212,0x210101102e01010221102020010220e02e5002e1323202e1702e202002702e0002b00e070033030030e6b00bf0e23e00330300330330030e33423230334b030,0x3e0b0223e0b03343703743e0037733003003030300332e2322332323232e033fd10e23223f1e2f383232323232e30e0334022ce7fa1330f3dfd1112207223220,0xb00e0703437740337fa13e1770373030e03303030f3d3303e003]) c l5 n5
  have l6_6:=lSF2 rd6_6 139 rx5 (dH rP 387 92 [0x3e0034fa2b0fd10e0fa2fd111fa20b00b00b70e1f39bfa22343b3b34223322b33e0fd02dfd11322b3f58fd115b333434223e002e0f7420a20af3a28f740f4f12,0x3fd02e34343fd02e0c834113322343e00f3d3303e0732e132f59223e02232e5322302fa303223303f3d22f2ff7511223e002324f2d347307fd02f2e202270022,0x2fa4022324f9d2e042b3f593233b3f7633b3312fd02d2fd030fa4f77fd030f582fa5fd03032343433fd02e30c8f2ff7702f580f50f2fc9200b02e0b00a0201,0x21b0f3b1fd121fd1221a00fd121b30a0f51fd1220fa6cd270e4c9fa60c9c90e0c9a200c92a032e334334303e02233223e0fa7fa623f5afa8232e0372f5afa972,0x7322fd127f7822022f1f2e1f742e20272e1fa877c921b00b00ab302e0102270070e3120e17707a0200f5a0e07022]) c l5 n5
  have l6_7:=lSF2 rd6_7 139 rx5 (dH rP 539 14 [0x10011010112e01232232e1322320101101031e320e0234032233223e02e232ce223e02230330330e2b0a0010400220400120e1140e140e040e540e0440440402,0xe202ce04220202e00240242e100223e070e17e00e020020b04242e74e000b0e00e4220b000b0b000b00ee2f101e120e021e02e202e302002e102200202e30220,0x220220e12012741731101e000110101141141411212172117221e0712271241147431e171e271773711414131e131e030300301e000110101102020e33033003,0x3030100110101e00030110101e13c8f57293223922432e1122332e1fd12832e1332e032212e002202e00200220232332922022431103e01133fd035fd035330,0xfd0351170227012741731311701e00101101031e030303030faa330e03e003112230faa3e20343433fd036fd0363302fd0360223fa9fd037232020e1110e3404,580340982871394]) c l5 n5
  have l6_8:=lSF2 rd6_8 139 rx5 (dH rP 653 35 [0xf561fabf5b1f212fab220f5b220f711241fd12a202f21234139314303221133facfac33f79fa64032cd4f3e30f7a3f5cf3034114343e0113e022fd13203cdcd3,0x22f7bfd134341143e011332e132102202fadfac921141d23131fae1e2fd1381e1341133fd039f7c33f0d3faf1fd13bf5b13413fae3143faf3e01133facfac33,0xfd13cfac11d8d8f29f2efd138f7cd8d8fad2fb0220110cd70220e84f7d40e144044040e2c9a0e0c9f3e0c9c90c940f7ef5c100110d8c50e27f5c0d8d80d8110e,0x1331100c50e1fb1fd1420aa02f7a0e0fd1430f7b1e00700f7b00722114303e01133f0cf0c330f0c11f0c022f0c034112203221133020323aaf7f20a1170e0221,0xf3f3411433403e01122fd146f3f330f3f1170e2703202322fd147200f7822fb2400f80f40334e1f3c4e0002e11120e440e240e210e0fb20e240f7d0e1402f800,0x20e170020e1f8002e102ce22702e002e20220220032e40202e10e027f312e1b222f2a22792e04fb37002e032e07f312e602270220e1300331220200770020f3,0x102007012401fb3202da2fd03b7f23fb433277273fd03b72e17e25f23270f5b2202f5d3e003322323037203207212232302232329220332e032322332e3332e6,0x32302e23212232e1322322327312f81f82]) c l5 n5
  have l6_9:=lSF2 rd6_9 139 rx5 (dH rP 721 24 [0x32e0337223223343212e23212e3322323443342e0732e0113341919fb527424114422f812172112292212fb6127f832e1722132239432e1322344149413374e1,0xf820022414402e10e023202e312e1141322113223fb62e14322432e112232232e0773413f83314334221132e13342332e4f84232232e6332232f5e3e02e132e0,0x32e072232232232e0342232e0432e11223323cd02e1002e0f9c2e3fa3fa72f79fd1472e002e2722f842e5caf41fb2323232f5a2fb7fb8f3e2231fd15913032e0,0x3ca2200303023220227f312e1b2002e1020200322ca2202e0ca2f242e1f2ff5cf8072e072e2322f41fb80202e3f2bfd0f5f54f6ffa0f75f30f402cab20277272,0x32e132334343427912211232e13f8523223434347411227337f853273273237221133941149fb5449fb944942e279fb92e0714744121fb612311712e071e0737,0x171141431f831e031e132232232e032e332e232e092d832e03f852e3344332e032e832e002002e80f672e012002002e70e32e00e13e0020f5e320320202202e0,0x72e4121002020202e20110101101031e002e00e12204330e03303033030101101031e0030101101031fd1591e12e13fd15e1c8f7e220030df32ca34334334332,0x2332e0ca02e102202e270200]) c l5 n5
  have l6_10:=lSF2 rd6_10 139 rx5 (dH rP 43 55 [0x2255001e1220e1220e020e420e120f732f86020070e02e1020e12]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10))))
  have n6:651=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 651 rx6 (dH rP 1559 104 [0x1401012c5fd03d96701160112f251e18f06303610183032201303f06f063e8f0630303f063b03e8830303f1b33b4f1e32426636363e863632e03263e2223bf36,0x336b133616133b7261322033068216133516f1b6b11121f1e52c15380630220e4100c500770110e070e5b01100a121610b466101a0a1221f1f6110a1206b40b4,0xf1f0e2201010e0b01100b860e1b103620c1001100110c5c1c19c10e0110b4c111011601126b60a03421323613e043203343121e0351120321f2031530021210,0xe421121010032321e20011b41e0fd0411fd04121211b4141601b41e0b51e4a112322021e00101bf803320021210e122b0101003e021233100123191323022311,0x3e101031303033b19bc133139b11bcbc12121b1c344062b739f2893b01b013e0212f2992020332319132342031131120323934133143392324b1213923113313,0x42243112032139f28331a31132233223353b01b0133b09b055b0199b0511551060b05f0d11bf00bf199180f290303bf32300b0034212122033031313e0f2a332,0x3091321f64313033830021210e12070f230e01b010f6532321001211200900201b61020020011b03223110e31e0b001e0b0b030b08201b6102002232231e000f,0x23001a01170e0110e0770e0b72e01921700701b01771170e01b610bf0e2b00f2a1e00010e0110e3b0110e0230033100900b0b00110e6b00e1190133b6b042331,0x1b4b00011b6b0e0b7b0b7b03b7300b73b73f65a0b7322131621255211921e2301221e1322121021e131e1c1211921e50112171e0a1e0322121021e131e001160,0x11c1156b6101a10161011cc011f9c16f261101cccc1e43131e2611f261e13131e461142114f4274f241fd047211921e5011217322121021e33131171e12e2323,0x2e092e092e23232e432e21292e13e12e332e132232ebc62e20202e69292e779d872f2b242661e031316161e62266322121621e522312261e00116011f66c626b,0x6101a1011f2b6011cc011f67f4c161101cccc1e03131e6611f243131e631e00116011bc63e7243266363636363e34a2e13636231b61320322311332232102136,0x1363e1633636332c125521c19201550e0622b011b0322120321b1c11b151e7202551e031315101e222322121021e150b10b10b105b1202550e05e600822b055b,0x522520022b626621b6b62615656e20622b011b0322121021661662c125521c1925115519506225c1b011b0352a211200219319500210b6201770e322011b032,0x23210210010011b8b4b86b8b4b8500b8f16005b85b4f17b888b86b46b8b6b656b4f4e441e001e3b61301e04141b441e231c131e0]) c l6 n6
  have l7_1:=lSF2 rd7_1 651 rx6 (dH rP 1410 58 [0x4501011b8fd03db4c1961e001e3d31301e04141f1641e2381e001010e01e301e1b61e13101e04141f17401e631316101e3f2c1e0b61e131311b81101f3811433,0x40343e11393351e03131e03fd04a1130361f3931f3a3112241841e131e2316101e203433113e01d313311630313512243841131133553110101e6311301e2450,0x16b41e00e2116011635031e00010f25001e10e0b8114101b4441e431101e131d31131f4f61b61101f2d110151e4b61e131516101e0f22101f4ebab41e2fd04d1,0x1011f2c114b81f3a580f9d1011f503b81f3b151106101b48b468b4528dfbcbc003b4388bc46464b6b6368bc4403034533b444544f51414414b40330440134b6b,0xc52233884e0114bce05420504b40b6454161bc1614101e431310161e14114df41e0351e0220303e0bc4e1bc4161002bcf2e4240061bc414114224454515144b0,0xb00505b45bcbcb45b4161005bc600615bc122f08588050511c154bcf2e5400414145b60144004bc00454b733bc4114bc001188220e180c110150b81010f68005,0xe31b60e0fd0f510030011601143403001001220e24002288b45c1161bc551510060604404314116411434014006454b7bc4e1bc4488411401141e531e031316,0x101e20880e6fd0f63036101b4303510100303f52303600330e11001f06e0033434d30d330e53e5f6930303f9e3e2b430303f6ab4f6b3303f523f6cf6d3f530e2,0x4b646e1433434434b646633b6633b638636e13e563b63e263b6e033836b1b1b4b4150b43361c113f08f6ef08351513e053160603e203e2c135313133d23e1c13,0xb43fd10036fd0f66238030b6831c113c11c1f9eb6b1c1343113e20f6a336b613f08f6e331b6311343d23303e1f08f3c33f08f5433b4351513355611b4006b40f,0x6b0b46b61f08b415e00505b4b4f08f0808d52b43f08f6f0f5262f6c8025335511fd0500f6d0fd05011005e000c1c13f08f3cf083e2b6313e003e0f08341130f5,0x333133143b13f08f08f55063036bf3063062f54f55b60b600b40600b4080e510100b60100b408b4303806530380e2b60100b60c1b40b40e2b4c10110e3f56110,0x6b61016b401080f70101df01015f165114101e431310161e1411411311011f170b40b8101b8b601f21f7111006bc0e6f9f0b60b6101303bcf720e2b6001b60e0,0xf571f731100b8b805101b8006bc0e6b60b6101fa0005001001b60b450343343b603343e11313e01313fa03e00361fd10e310306380040b663511c15115006003,0x1bc51225b4445b48f56bc500880f7200b60fa1050bc0303bcbc03bcf3d]) c l6 n6
  have l7_2:=lSF2 rd7_2 651 rx6 (dH rP 1430 112 [0x600b610100510130350e41b6110511030530e010e0600b40f210f570e0f3d00220030e4c1101805e00b81010f430060e4301001303031133113e10301031220,0x3e103003306320e460e01010b61106b8c10e1b13b4300363c1320110e1110b6c1c1b4c1119c10e011001b4115101510101e431310101e10110e0110330010331,0x3b6335131313e003e00301031030013011c1001fa2105b8050e11001220e1550e3100116011535030010010600b60b60e1b60014101e2310161e141141311223,0x43403e11313113e0131393511533036153114101e2310161e12231e04334340334313e0b813e2131e03b41130361fd11331f5830b40e5c10c1101e0610100303,0x51e200110101e2313101e1011011b411b4141b401e1fd1151f741e3b41e0f591e4b6115311061e14101e2313110fa3116b61141141e031c131e033b83e043e11,0x135423e3fd11533443e15b6c1b656c155c1c15e011c16c196c1c16f74c1e2b8f2ff75b8f87b81e191141e131e081141e331141131f2f14101e031310161e0f59,0x1e6b64114131f751e131311b81e201b4f8715b811fa45f58151b413b8110163433b6334243e2bc335414101141e4311311fd0521131316101e28336080e3c10c,0x11015101003e001633100130303e0113e1010310330330233b1bc13313b19f51fd050440b4061bcbc1c1e015139f769351513e0511fd11e960603e04303e0113,0x113036394343133139340343b143e0113036139f76331b6311313313e19f7733935151330b4065e0b4b45511600619911551233fd053fd05239fa5fd05423321,0x1538fd11e0303630632f77411401141e6351e031316101e22203303e2131303131303e01330313010e2c1001fd121105b80533100fd122001b622550e1b73bc3,0x336113e01313bc3131331133886330530c1605c1511511600633225c111bc513b631523e0113e0c1611001331bcc1c1bce00363e011630313bc1311322bc331,0x133bc332233223353515155330b460591160061bc51b0b05b45115bcbc22050b4c15c110155b81515f43bc56e15bc603115bc1343031133113e0130336b61831,0x223e0bc3e068300228b4003e11188bcbc668bc81b681015c196410101141e531101131316101e200301b6220e050b455c15b6161bcbc5e0151bc50e15bc31061,0x5bc1530800b6043343503b633031313e01313e0fa73e1091361f5a313033fa83060e4c10161fd1270fd1280e01510faa35301001e10e0900]) c l6 n6
  have l7_3:=lSF2 rd7_3 651 rx6 (dH rP 2057 64 [0xe2601153503110e06001e00b601009c10110c10e0bc01e00010e4b61153011fd12a150115530b6f2f011b8fd1271011fab9f759c1b81b60e363bc031e000fd1,0x28001b6011f5b060e0110e09f790b6f3e001901b600b801519b811b80e36050fa71e0001060e0110e1b6110e083003310090b000fd054f870110e4b60e119013,0x3446633b4b6110011b0b0b8b8b6e15fa8050f7af3e0b603bc300b6bc3faabc09c1101010fba11f5c31811bc11611441103443600414b41455114e2b401165151,0xe331316101e5331e1311b6112214113181e02201141e1312231e06101e3f301e0b61e1221e12201101e3f43113101e0b61e0f7b10e2118011635031e00012211,0xe05112201141e131e23161b61101fd1341101b41e4b61e131516101e0b71bc1e0f30115118114b01133df4114116011434034006154154450116b01151e3313,0x16101e431e20b00e5b80c11010110601010f43003e00361e101b60e0fad110101e43101e1011001e0b01151501e5551e0fbb1e4b611315311061e24d3110ba1e,0x43110fae116b61141141e03bc1e0311df14101e2310161e0fbb1e0b61e3b641141131e0311b881f431e201651010110101e1311331011001e2b61e0b81e0b61e,0x3011001101e101e231131001f261e16114e01b61003443600414514b4010144b44b44e0004b40116c111c11e2b61e031316101e831e0b810155801f7cfaf1102,0x2433443e211322323523e05232b8353e21133b6535b83343343403343e013933fd13b13e013b63311331bc33fd05611303613b8b83313fd05633dfdf03433113,0xe01b6133116303135122343e01133553414114b6441141e2b61e1313161b61e2b81e03131131b6b61f26110116b816b6101b81b8b6110e211c1001b610635031,0xe000b8001060e3b6101b60b61010e0303b601b80e01011b6f261b61b641011401141e53131e2f261e0313113110e211fd13c01f441b6b63fb00310f2601b8cce,0x1f3814f2634031001e23131e23131e0f441f2611f443141f9f401e041e4313131f7d1131f7e1fbc1101fb161b61101fd1421e1f2c1e161143443600414b810,0x4f4244fd05840101fd1434e2fd058f7f4004f3fb440116fd04711fd1431131316101ea31311fd1461e24101e0313110fd147116b611f59114114131f791e131,0x311fb21e1220e3bc0f8010130306020f40023322bc001b60e0f3110fb3fb4101f5d00530303113e10120f81321b63113223e0020f8232e033032e032f2e23f3c,0x2f72424334422fb532923923f3e23e1fb622322f402f8223f83232f842b6b62f5e32f41fb72b622b62fb8c622b834334033434313933fd15913e111303613c6c,0x6331b63e0fd056f833e0113fd056fd15abc3fd15b33fd05632201141e12231e031221161b61101f851e1f301e14fb9110c41e23110fd15e116b611fbb1141141,0x131e0311fbdbc1f861e10343311311630321b632bcb81332234332bcf843231312233532020202022fd1612b622b6b62b6020c62e0022f5420020fbc0f7ff772,0x292002fd1469fb292e1fd15a2fbd22b6020fd1626e034434b6b64b661b6414114313161b6e01e63bc361bcf5e31b63fd15b11f8631b666b61b6b6f441b6b8011,0x1101e13131131001e001f441e1b8110e211fd1643bc031e000c6001b606060e3b6101303b6f41001f440e0fd16210b6b61010b80e211fd1653fd1660310fd1,0x6701f44b6e0cce03403100101fb114f3f3131e7f44fb731f4431131f26f2650b81010fd168500b00e3bc0fd16910150e060e31b60e0fd16a10151330e211bc06,0x1001060050e04643343443e04b6464b646416141414b6343040061b6413e54b6366363b6363b63e2434363b6363b6e033434383638364b6464b646e230b633,0x663e11133133610313b6163e2633b63b63e003031133113e10103122303e0003]) c l6 n6
  have l7_4:=lSF2 rd7_4 651 rx6 (dH rP 1911 29 [0x223303d13353353e05fd16b3655006110511030630e0d3300100105e00e2b40e228310e0fd16cfd16dfd16efd16f0c1065e0005115356160311fd170c115500f,0x80fd169220e35580fd16c00b450f430050e050e4fd1710e0fd172014101e431310161e14101141e131315101e250b800220e380fd16d101303050e03301fd173,0xe0f88114101e2313101511fd1751f5d15e034030e1100131318101e2303515311001303e20b6220330300300220e180110050f400e250e010105b6010500605,0xb70e1bc0110e1330e01b601220e380e0fd16e1010050fd1711010fd17350e260e2f32220e1c11010050b81010fd17760e2f320e3b6220e380fd16f00fd02a5,0xfd1720050f8850e050e4c111005b8101f5d0306100310e0b70e2fd02af5c00f7c0f3150fd16a005bc0e6fd1780fd02a05fd1790fd17afd17b0bc050e25e00f5,0x5050f6f0e15fd02afa45fa555fd02a80085e200880053322330e0116011434030e110010e2336223e01133133630113813e203bc3bc332201141e331101131,0x316101e2220e380c110150b81010f4300303060e03301b60e0f321220e218130f810301513e05310010e03e003031133113e10300330e035fd16b343e1032235,0x110011062230f8203003e1b6313e003003113013310330e06e2b8b8554646b6e011651153053b66b604031b6b61b6b4b6b60b606e35115350131061b6b61b8,0xc15566b6e1f081025e0fb555611c15115351360061d3315e2b4f08f08b425115e0fb60c1065e0c1c15e01153c15b61e06006193115519c19914101e431310161,0xe141141e0351e03e25b62243e05335850e21180115351300103122008050e1500334b74433bc4bc4411641143401400615414bc0336b73bc3e11131e03e0b663,0x313513e01133bc3bc4101141e331e031316101e2311bc0b70e3bc0c1101bc050b81010fd17c003e0016330e210e0f321bc0f3205bcdf00bc008055088228f55,0x890e26b8080e2b6110511030530e0110010e460601153503110010019c10e311220e1c110150b81010f4350fd1610060e250e031010e0f321223003313131313,0x331030103130035135232553e423e053e0fd17efd17f3e453533d2232323fd1802bf3fd181353b4e31b400b4fd18200b0b4b0b4fd183b4fd184b4b42b42566b,0x2b4fd18533445404400244544005411224433fd18244242e04fbe110f0004330e34202406020040e211242d94fd05d4433fd183404ba04422420024044f22fd,0x187044640e04e1f22f004004fbf5433254d3246454e003542433443d2fd1844e0204e054420020fd18940544511202b4330040e042020e34b0002b40042f2502,0xe02040202240e3f2500f250fd1800e040e0b000114f9b242f9b0033b44e2004b40044d6242452460204fd18af22450e04e029f45205b00f22b0640e04224200,0x24411f45e0f2200bafd181fd185bab4b4fd060fbe004f22fd187f22400bf0045323253e6232e030323203030353232523253ea2232302303553e02233fd18b23,0x2352e0383203fd18cb03b1b1c42e6b720232b13d2d2203230c430b13e12e13223223fd18d232b12202202fd18e320fd18f5e0b0e105b00b0e2005e0b155bab0e,0x20050b75b0055f0d50e5500b00b0b70e2800820280bf003030e0b030332322020e022114524254e1042044533b44e354220200204b4080b00082028fd17e00d2,0x280e02e10e0500b0004b000400400b042020e9f06f06d3b044b04b0b04b000f060b7b0004fd17f0d140d1404d2080e0fd19000fd1910d104e1b000404fd192b,0xfd1930400b00b0fd1944fd1950e2]) c l6 n6
  have l7_5:=lSF2 rd7_5 651 rx6 (dH rP 2435 70 [0x66b62e2426226226262bf2664624e28224d2464bf24262e2bf2bf4224bf46e044242b1d3b1e12b129b1d2f89cbbfb4b1bf0bf205b154b1fd197b14b04b04e120,0x22020448e32328b4b4002b482e13566f89b4b03b03fd198b43b4d223288fc044bfb4fd19abfb19b1e1232b100b40fd1910b40b4b103023506b1b1b03b03b1b13,0xd223202b42fd19b442b12433b142200240fd192042604b1fd19744064e103d22022fd198424b14bf43342b1fc142e04454b05b05b05b0544b05b055b45e1b0b,0xbff0d0fd1930f0dbf60b1b1005f0db00b0bfb4babfbfb1b1bf5b15e0f085e122fd0620fd194080e1b055b02882bfb1b1bf05d220254b1fc154e0b14e06003,0xba434045b14334e00fd19504044043344fc04bf4b14bf4b1880bf400bf04b44bf515323253e6232e035323253b03bf3fd01c35123255323253ec22323523bf3,0x553e0255323232e13832fd19d3fd19eb032d2b123d222b122d22e2b72bf232b13d2b12d2d232d23d2d23bfd23e12e1322b1fd19f3b1223232e0bf22bf2fd1a03,0x2fd1a1fd1a25e0b0e25b05b0e1bf5b0bf55d2b055b055b0b05b0b05bf5b0bfbfb75b0bf55f0d5bff0de0bff0dbfb1b1bfbfb05bfbfb05b7b1bfe22552f4b52b0,0x2b02e2b752bf5225225b05f4bb028fd062f4b28bfb1f4bbf5fd062525b02bf55b1fd19fb05bf5b022b02bf2bf2e1b7b153b7b13b1b733b13ba3e3b73bfb7553b,0x1b1b739b7335bf8b7bfbfb7b7bf3e2fd063fd0633bffd0633b1fd0633bfb1bf353bf3b15b13bf8bfbf8bf8e2bf282bf00fd064bf3fd0643bfe13b03bfbf32322,0xbf2bfe02206066060e0b40fd1a300b4002020e4620e1b4400b0fd182b042b4420420e0422420020b440114b4443344004b4fd1830b405004b4606fd1a4f8a040,0x600620260fd1980202e000fc204202e0002260e060e0f8b0fd1a80400b4b40b000b4b406006bf006600b40e5f8c00b00e42b42200332824843303542e03443d2,0x22fd1a34e3f8c0020020fd1aa40e1b4400b7fc000b7fd1ab600620260b40e1b000442020e120620020b004042202002006006600fd19a00fd1a40f8b0e0fd1ab,0xe0b0404b02b4020e24022420020e11100330e1332b10d3206003502033003d20e2440440e0420020e020026020e02040b002240e2260b700fd19b0060e1b700,0x24255445224e004220200204b104e222428424b14b74e052452552452b052e6b72b74e2d222452482b74b1445224524b02b04b1b0542e14242282b725020e122,0x40e31100332200254204404e1240fd1ac04264b0112244332e1452e25420440442002045544060224e06112233442242242e04824b04400bfb04112026330e3,0x4202e0002e0420e060e0f00004602200411202600330e12200404202e000cc002429b444b44e260e04224200204b000404e0b44e0004b4332e054fd1ad246454,0xe0040443fd18b434e0622042242245442002045542e0542e0112426e024264e13364e322424624bf46f004e0224242e064cc6404025226004f00e060426020e3,0x4602202240e250226060060e0fd19d0e1626004200400620f00020e0406f8df0064611644cc644cc0404330404e304f8df8d0e04e3f0e40cc060e24fd0660660,0xc80400f8d00f00ccccf26644f0e4c864066004fbf04f8d0fd18c404fd19e0e14e104ccf0ef8d00c840114f4d242f4d33fc2404c404e6fc32424b1f22fd1af400,0x4f8e2460204fd1b1b44f224fd187002429f4244f424e022420020450e044fd06740404e2fd067fc44004fc5b442e10202e202e002e00202232e602e100422be2,0xef60fc12fd19f2e14e12eaf8f2e9fd1b52e4d92e1332b14fd1b62464b1422040443fd18d434e1200204b1d942e3b1f8f422442e14fc624542b142044044240fd,0x1b8042645522112233442242242e04fd1b924542ef40d922b62ef600fd1af0fc42eafd1ba66b62e36262262bf2462664fd18e224fd1a0266462464bf4e12e142,0x24224fc624fd1b92e0bf22bf66cc66f00112026330e3224202e1420e0cc0400f002e06020e22240e2d902e26060060fd1a10e340062e00fd066020fd1ba02660,0x240f000cc060e2c80400fd1bc00fd0666e0ccccf444c8640660644cc0fd18f404fd1a20e24f8e04fc50c8fd1b540fd0664e1f8de005b0042060b00e2bf0e3606,0x500b00e064b6642624e22e164e364202200206402025500522b00404220200f060020e250b002250280e020e52052552b02b02e352252b720b00505d222052,0xfd1900280e1b022b0200205b1b0502e1025b7b1220202b0420440422420020b054b1055f432e6b72005224520020e12e10242202020b720e1b0505b10b72202,0x255f322b02b02e35225050b00522552002b022b02002e36020e24040400223e10022]) c l6 n6
  have l7_6:=lSF2 rd7_6 651 rx6 (dH rP 1594 123 [0x426202042e060e32203300226b62626e222b055b0522542646d52bf66bfb044b0022462604020660662662662b02b02262262262262b72bfb055b055225d226e,0xd52bf66bfb022b026b02bf66b06bf2e1bf2b722bf2bf25255b45e122b044b0422020020b140b055b052252882bfb1b1bfb152552552b02b02252252e2b752bf,0x5b055b05d222552882bfb1b1bfb022b025b02bf5b1b05bf2e1bf2b722bf2bf602026066022b40082200b0040422020020e3342139236134233121e0351120321,0xfd1bd3121120e02011232231e000100110011211201b01e0a1e1322121021e0b41101b411011b51e00bf10133200b002121002200b0101003e02120033100121,0x12e0303113e101031303003e0133519b1112121020539fd1be93b01b013e02122020332112243031131120323934113921212324112230112032139fd1be331a,0x31133029fd1bf32e03353b01b0133b01b01b09b05110b05011bf00bf199100591129251125001e10039fd1bf53e01133a113035113e04430313313988303bf10,0x1b0b01001121210e1223232e011227001a0e0fd1c01711007b010170e011bf1010e3fd1c100b01e0001203342121342231313fd1c13320121fd1c23103303b70,0x3afd1c30021210020e0b01013232110021120020b0110322320120e170fd1c00e0fd1c300212121242241e2322121021e131e0212114112141e1a1e032212102,0x1e10131101e00011001e0f26101e0b51e0b213131e401011212114112141322121021e3013131171101fd1c41132be2e432fd1bf2e13e12e232e232232e13223,0x2e7002b62e70d807202e0011b622122326121e52124166422312201e10010101e0f441013131e4b51e0fd1c41e001031e0342121342231313632322012163133,0xb63e12e1632236212120202200b01103221203210010e31e5f4322122320121e12120e55f3222050b002252002202021120a22b011b01223201216612d526446,0x621212925112250b011b03221200219319521120022b01103223201210010e11b0b01b0101301b013b01b0b0303b0101343e6b003343e0b03e1b030303b03b03,0x31b033b01b01175101f1c01f90fd1c611b0b01b0110f90b40401b01011b07a01b0b01c50b010151e051b012151577112119215131e231151e03d6212121c021e,0x4511212361e3b41d61e1b51131e1c01e0511211921151e001512b01b4c01151211311511322121021e2511216121131e2510121515b4c0115121e1322121021e,0x4b0211911251e02232b4121e15151e0001131e452532e03252213923513e453113e028321b1313e0535531313e0532139235123245223328321b1314223]) c l6 n6
  have l7_7:=lSF2 rd7_7 651 rx6 (dH rP 2376 54 [0x3b03e5b033b003c333f063f0633f143e1fd1c73b033b03fd06c30303b731313532112e033238fd1c733281b13123245324253142121212101140114322121021,0xe151e0223212e1181201fd1c8112192b112e6121212132232002100101142e11223223212e002212b3120fd1c91551e101b01b01b01b0101159019b051b01b01,0xb0101e20b0050e11001500b01b0b7110010802f33859b4822850077b002061210e0702002e10e0500b00b01010e0b032320e310012112e0011b0302620300100,0x100770070220e3b19b419b159b4912959b12b161219b3b31b491e02059599b01b01323220209b4211211b011b032232002b499b1b3b311998b4c9c92b482e185,0xaab3b3b48e02121b38b01b01b3b33b4d623288b38b41b3b312e0f33191825b011b03223b481b3b3184e022b3b34e1b38b3b3b0b08b3b19001b491e02950a9b1b,0x19e021992b15199b01b019932322b32b39b41129191b125b011b032232b3b32b49b1400114e19e3471177117154e15115f4611b4558fd1cab1261412e0322320,0x21991711721992b1b1144994432232b3b321991fd1cb11fd1cc29fd1cd92e0b3fd1ce55b01b0155b01b01595b061910115b0b00bf00bf1991b0199b05515595,0x5b0b05bcb3b3bc199159519122001150219925515595e0b011b028821991522559fd1cd5595b7b7443b73b755b1141e00011b7199b7b1b11449951158b3b3819,0x9199885151e0b01c0b4112151211931e4322121b421e4b01251e0d221e125213d621c0fd1cf11281e151e051c0b41131e031151e18f33c0c082b42e0b3b3c08e,0xb0b0285121f339b38b0e01b01b3b3b0b032328b38b4b381b3b312e0112b011b038252b43d6b481b3b318b4e02b482b3b3b48e0b38b3b38b3b19b3b391b41e09,0xb1b19e02b151219e1b01b019932322b32b39b411b125191d22b011b032232b3b32b49b19b3b31b4919b1b19e4515115b411fd1d0211921b1131e021192151322,0x121521e151e0215123212e11812b31fd1d1112b111d2232232b3b321991fd1d211fd1d32b12e092e2192912192b112e11229fd1d439223212e0bc2212b312b3f,0x91155b01b01e05115b01b01b01b01159b05119b05b0b05bcb3b3bc1991b051b015b01b01e091515b05b01b05b7911bcbc1251192b011b0288219915225215251,0x2e219251252e0521b021159fd1d41515b022128212e1b7953b73b73b1119331133b73b7b755b7b1119b751158b3b381991e091b11b71b71e091915151e091911,0x8bc881c9c91b01b0b3b3b4821214242e0b3b33232441b3b313833223e0833b43d63e0b333b3330b482121b4b4085a2e2b3b3b01b01b3b3323220021b3b31f338,0x4e12861214b38c0c02e0058522b3b3b01b01b3b33232b0b08b320021b3b31144124191425223223481b3414e1b34e02442b34e0991b01b09b12121b3b34141e0,0x32322b32b3440021092010e150211001101b0100323200200210029b14e12b161214991120595b3b311b01b0199323299200219921441241914251132232b342,0x4994e0b341441b019b051b01b01b01b01e65b0b05bcb3b3bc19911b0b015b05b01b0b711b0b011bcbc11b0b011952112141412232b3b512b31552192b112e612,0x132232b34219412e112232e1bc2211521121b11211921e1711701173221e0511a221121721e13212211221021e02e01c812c83011fd1d6f0e21c81e031e4f0e0,0x1fd1c811fd1ca1fd1d111b21e1b51131e52022fd1d70fd1cbfd1d8741272244fd1ccfd1d974fd1da2292e992ecfd1cd2fd1d42e1fd1d811fd1d92e9fd1db2edf,0xd1dc2e51b1211921e121121b1101177117321221fd1db12321221021e02e31b31271fd1dd112192b112e2192b112e21929132237117277219913212e21229392,0xe0172119152e072211c8c83011fc7fd1df2e01c8131e501fd1c911fd1ce1f911fd1da3121fd1dc121e3fd1dd1e0b51e0b019b051b01b01e2b01b01e091515b0b,0x51b0b01bcb3b3bc19911b0b015b05b01b05b7911b01b01151911bcbc12112e041103223200214b112424544114e050110223310e090040e74002112e0b01103,0x22320091021001202050e52292eff041142ef70fd1e0292e11141e02361251e1421231e22210b03e04303e403b03b030343e2b0b031212e03221fd1e13343236,0x32033423233b4fc8303b7011fd1e31221320b4fd1e1fd1e3121244]) c l6 n6
  have l7_8:=lSF2 rd7_8 651 rx6 (dH rP 1117 76 [0xa1b0011b00b012210a12123212212232101a221c80112c83f0e21e04101e231e241e03141e12e492e592e692ef1041142e6fd1e42e71212e412e012e0121212,0xe912e31e12212322101a2e31c801c83fd1e52e01e041013121fd1e0121ca1e241e031421fd1e41211210221026101e401e231130332023e1002833023e203e10,0x302633020303e0212144212122110114322320021741440047210212021102602101e4001101261e0211311321ca12112102021102602e0101e301101031132e,0x1ca121fd1e61216121e12ef7092292ef5001172eafd1e62326621213e062e13113322332a3302136136fd1e7b87011b71b8021121121e061b4131f4511b41b4,0xfd1e71b4311b411011fd1e870a0101f5fb71103010b7330b71103b73e00303e1033b73b73e1b73e2b7330b033b13e0b12b123e2b13e2b136322002200b76b46b,0x360e1b46b466b40e19100110e17330e3b00e070e244212144661e101143223200216414e062326621212e13113322332a330fd1ea2136136630021210e411b03,0x22302100921002001522150b8b0424221da14fd17e7443010c388303c52013e04fd17f3e103e043e0b043e203b433c33e0fd06f3c030303fd1eb3fc933153372,0xb1132030b8fd18031b115351dafd1ebdafd1813fc953fd1ed50e015f16fd1824852f17fd183400a0a102fca001fd1effd1f01fd184b467533032530e2100c500,0x1170e3110e1b011070a101f4efd185007b4da1fca751a120fd1efb400c97700c9b0b0c0c0c9e12c92585b02c9fd1f14407c97007e1c97c97e044c9272c97a727,0x7c97fcb7700c077c9447e0007fd1f37e5b4f1c70c95007b847007c97e6c9007e100c9c9442c927e1c9a277c9700c97dac97700227bfc97b477fd1f1007e1fcb7,0xe2c987c9a0404e5c904e10fd1f404c04e0224fd1f54e47440404224e07f6044004e3774004fd1f774e000474e10047004e124a2474700447e0400224477007e1,0xfd1e777fd1f50047f60747da44004e30044b044b044b04474b0b04b0b0010fcc1b0963cd3035]) c l6 n6
  have l7_9:=lSF2 rd7_9 651 rx6 (dH rP 1504 87 [0x110b400110c5b4b41100b4ba11b4fcc0e0110401011c570a0e1b00e1fd1f40e1b55b22802b50e23e11e10e1fd1f91511b01c0c0101b0bc1e45131301e45221b,0x2e11e001da01e1fbe11fd1f1fd1f5fcc1001bc1102211a1e20110e0101da101e03421392361e034234311203213f04fcd331a3113fd1fb3133133c0c0335321,0x120e0232231e000fce001a011bf00110e0b2c00010170071e141da1312fd1fd21da21fd1fe12151e0a41f2cfd01efd18713131fd01e1fd01e1e234434fcafcb4,0xf60da4b5114b53fd1ff3da3113dab511b5b54fd1fb220fd200221fd1ff0501fd201fd2021342323114343c043e022323c023e252322353e21133b8535b23e042,0x233433034743e2232b1223fd07111033b2b23e0fd07133c0c00e4b5331100b20e1b2101070e0fd1f300fd1f70b22a101200303b201b20e01011fd0720fd20300,0xfd204001b51b5fd2053fd2060310de01b201f38fd072fbf1e23131e24b2b2340310013131e0b51fd07411fd0743141e041e0415b441e1311b41e33131df1fd20,0x71e2451c005122351f04fd20851211352253fd207f250b8fd20953121e1f45da113fd2081412c0fd2091e03443e043543313133113f34336113fd20a3df1fd20,0xb31e0fd20c311343393e042343e023e15332fd20d323fd20e3b75335fd20afd20d53e023510021210e120b00c51210e03e021233100123191326303231123e00,0x1031303033fd20bfd20e3e01331f39fd189112121c3c3440cd273f04fcdf043b0121fd20ffd21031313c3f102121fd211f042020332319132634303113112032,0x3c33411433f04f92311f3a5fd20c511445b45115b5fd1fb53232f275fd20ff923351f0451e0431123c5123511343e0c02332fd210396fd2110303bf352132b02,0x11da31321120101e0a1e1322121021e001101e0b51e030147d8010fd2130121101bf0121011701fd213171b54211fd209b01e00121e02300b003421212403213,0x13c033230b51321fd2143130330021210e12070fce0e01210fd21532321001211200b50021120e211bf3223110e3110230033100b500110e0110e0b00e11f930,0x13b7300b8fd215a0c04cd1fd0782201fcffd217212e33232152352e232121f4f25121212e2121411428421b14121b0211b1151282121120e02011232231e0002,0xcd1010e1710100303cd1001011fd0790e21173fd21803100101f2db4fd18a1e23131e20114340310013131e0b51f9311f933121f45da1fd208f0411331da3b,0x21fd1fd1421211401e3a1e1320121e021e00212101101e1c51e3321201e021e0201fd213011fd1fe0f922fd2192217da1fd1ff1fd21a3221032013155102f9d,0x521fd21b925610e052b077b05c512105500fd2005322120321fd21cfd2191f92b74a0151fd219110fd20150fcffd21a05fd21dfd21e0fd21f0f50525250b00b0,0xe077005500522520025132f3b52121e0052b05fd1edb01213f0453322120021c3315c0114051a0fd2201015]) c l6 n6
  have l7_10:=lSF2 rd7_10 651 rx6 (dH rP 1728 124 [0x1b69613131f0c101e634030e110010114303f0c19fd22131931131900b81f0cb5110b519b802c11010e350b81010b5003030f0c0e0330190e0fd22213113303,0x3113e10103132303e00035211c11515cb050b439fd221535151003131e0f0c0f0c03e01133430311311303f0c35341143390313319df00f0c1010e3f0c10130,0x3f0c0101e0003421213203303411203213f35fd223331a31133f35fd2243311c0c0335353e020021210e2200b00b00c51210e03e021200331001211232303112,0x3e00103130303003e11351cbcb332121cbcbb4b402053f35fd223f353b01213e02122020332112343031131120323cb34343b4cb511cb525003f35fd22453110,0x1e13e001133a1135341134433f35031331c0c0303bf0021210e22003232c001101017001a0e0f941bf110072033421213e0434024321313c03320121fd22631,0x30a303b703c0afd2270021210e5bf10132321e1002112002021103223200c51120e1b40e270f940e0fd227100170fd2280070e2220e41c4b4c413131a101e63,0x40300fd2280c4010010b5114b5303a1b423123113120021ab5110b51a1e0510e0101001131101e4ba11a1021192161101001e3a1e3320121e0211211210101e3,0xc51223101e0210101e300220e1fd2280e0700c00e270e07007233fd221332234332e033fd2242c0323e32e035341143c043303e01133aa330021210e020e3b00,0xc51210e03221203210010e5205fd22200250e05022520020e2b000b452121b450205b01213f3553322120021cb31e02201141e231e3318101e34101e4310151e,0x341141e2351e2011001101e201e3311301e441011401141e53131bc101e2f341e03131131df81fd07b1101fd22911091b6196934030e1100101143131bc101e6,0x303bc1bcfd22a31931131900fd22b1bcfd22c110fd22d19f340151e2515151011f349091b61565050b40e110019151bc101e2bc00515bc110013322343d303ba,0x3313131313bc3e051bc31303300220e380c110150f341010fd22e00303050e0330190e0fd22f1303031133113e1010313322303e00030b450511c1511500331b,0xc515622448fd053bc5303055225fd050050b411c11513bcfd22a535151003131e080503e04303113311311303835334343113bc031331880e080e1bc10100510,0x130350101e00e3811051103053110e122df0fd22b0e08100121120e02011232231e000100110e0b011211201b01e0a1e1322121021e0ba01fd07c11011b51e00,0xbf101210e021210e1223e0232e033227001a0e0fd2301711007b010170e0b01010e3b30b300bf00100134303b33e0d5d52232203e0220c53030322003e023030,0x21210020e0b010132320e121120020b0110322320320e1f5f0e070fd2300e0b30e010b73b30c12331b01031b0343e103344303e2b33033033fd07d53e0223e1,0x223303fd2310353303c4b1c43e2b130303b13e34c403c40e6334303b13b123023fd2323e0fd233020020b3fd234330fd2350b233fd07d5301c3b1b30bab0]) c l6 n6
  have l7_11:=lSF2 rd7_11 651 rx6 (dH rP 2199 114 [0x3e003e1033230c5343343033220220e33e12020e2a3221120012011b0322300103200b70e070e1b70021122143e01a13e0223230213b013403e10373e24fd18b,0x3e243113e0f10133fd02f3e0443e2b333fd02f33fd02fc03e043e1232452211b1335300330e0313fd22933cc13e00fd18c30331b5133b233130fd231331ca300,0x3e10211221433223230231a337513e0403e2773303fd23673223fd22a2e232e432c72e13e22c72e032232e1322323e24fd18d3e2433b5133fd02ffd2323e0113,0x43e143e1fd02ff95b33f9633fd02f3e14223e12324b1223b1fd2333311223353220fd2392e60220fd22b2e202e202e20d8072e00f95220213fd22c23612324fd,0x18e3b322332b33213b3fd234331a31134223b342233f96332203b3330030e03313fd22d33cc13e00fd18f3033130fd235331ca331b5133fd23603e103e103211,0x2e000b01103223200ce332100120205220e133001313e003213fd22e23512320522332032103102230e3250fd22f20502020522050b005200202202d52552121,0xa2e144b011b0322382a03321b1b11b153321210e122b011032232032100170fd2390e080e02200220c50040220e2220e14400240c544b344b7022022442e014,0x924614e1041322414a22122473212274220021742e042c840c804f0e24e0161440303e041414c800c841c84122f2e2ef40c72e24e12eafd23a2ecfd23b2e5442,0x14924612244041344321227fd23a42e10021742e34b32474c840c804f612e04e01610303e044002c8fd23b421c8414114c842112e0b01103223200ce30210012,0x205220e521121410122320121151b1121f682512e61213223200210012e11232202120b720e1b0507b10b7220200225fd0f52502b02b02e5050b002252002b0,0x22b02002e2142121212101140114322121021e151e0223212e1181201fd23d1121b62612e6121212132232002100101142e11223223212e002212b3120fd23e1,0x551e101b01b01b01b010115901b6b061b01b01b0101e20b0050e11001500b01b0b71100121c42b112e6121212132232002100101142e11223223b5212b122022,0x12b3120b51551e101b01b01b01b010115b101bab051b01b01b0101e20b0050e11001500b01b0b7110014424272121040431044224e0514a2210200204703212e,0x100214b02e0443341b514e0b14e0224e42e04542e00e2202001fd23d106cc33001b5104b20410010e13003004421212427310404043212e0424220021472e34b,0x30204fd23f742b1c42b102e24272e2b7200224040420020e14242e202242e000204b1752e00220443344b1441b514e2224e22e34b324540e22e0001fd23e106c,0xc33041001001b5104fd23f003003002244041e101b01b01b01b0101e0b115101bab051b01b01b0101e20b0050e11001500b01b0b7110012112020e011232231e,0x10e1110011211201b11e0a1e1322121021e0b41e0b4b41e0b511bf101303b023010e0b030370e6b0303003003b00f270e1c5030e3b0330e0b033030b030e5,0x20e2303e200330303e203e10303c53303030300b730321210e12200303b7323220fd240023320ce020fd2410733001a0e0fd2421711007b0007b010170e0b000,0xb3b01010e5b300b0b300bf0e51001343e2403e3b33e0f273b330228300b030320e2b00f143030fd243003030b00e03300ce0e0f9703e22032083e420320c5303,0x3030322003b033b00b4b00b033b000330b7b00f52b00024b0b0b7b03030b0b733b02030300b0008110e120b000770fd2400e580b00118008303b70bf80e0b73,0x3110e3730300330e2fd245001a0100b03030e3b030300303b0010100a030100b0330e2b033030b030e370fd2410e180fd24511002121020e1b010132320e321,0x1220e0b01103223200ce3020e370fd2420e0b30e1303e003e200383303fd2463e203e103030303e1b0303e6b03fd247303f063e203b4fd2483]) c l6 n6
  have l7_12:=lSF2 rd7_12 651 rx6 (dH rP 1488 73 [0xb0303b00220e3b00f143030fd24900b00f270e3ce0e0fd24a0b0330e0b033030b030e5b00fd190b00e8b70fd19103b03b70e93b03003b030e4343e103343e4,0xb03e0b0b03fd07f30303b73e34303e203b03b030343e043e1b033b03b0b03303e200330303e203e103030303e34303e4b037303403e303773343e5033403343e,0x173033037f143e17fd24b3e37e03fd24c3303fd24db0303f6ab7fd1923e2b730303b73e34030e6334303b73b7fd24ecefd24f3ce0ce3e10ce00fd25007fd2513,0x30fd2527cef14b0e10b4b00b0e20077f14ce0b4f6bb0fd1930b0e200b40b7b000b00f0d0e5fd25300b00b0ceb7ce0e2343e2403303e4fd2533e0b03fd2543030,0x33fd2553f6cb0e33b030b00ce0b00ceb0e13b7fd24eb03b03b03fd25500b0303b7f980e0fd2570b00330f1ef6db0fd1940b0e200fd2480b7b00b0e10fc90b00e,0x6b00ceb000707fd24bcefd24fb0ce0ceb0e10e1fd2580b00b7cef983e24303e403b73b0343e2403e3b7303b733b7f9830b7fd2593e24303e203b7b7f98ce03f5,0x3b7fd1953e2b730303b7303340e5730303ce7ce30ce00fd25a0e0b03030e3b030300303b00e5b0330e2b033030b030e570fd2500e1fd2590fd25a0e1b11b7b13,0xfd080233231b13f89b40fd25bbf2a0b4b433b4cb0b10b4b1b13e0030b10c530331b01b031b03b81b81343e34334343e1b33fd02d33f4733f4753e022332233c3,0x353343f6eb1fd1973e2b13b13b13b13e34434fd25b4b34b14c743343b13b13b123b123e1b32fd25cb32fd25db3fd25e33fd25ffd260f48b233f4753f471b3fd2,0x61b4b033b031f473e043e423b1c5343343b13322b122fd25cb30fd08322fd25d0b32112120e011b032230010320070e3a223afd25b0fd1983b1fd262b1fd2630,0x208fd262fd264503b1003fc0b1fd26520a3350a0fd029fd19afd263fd26512030afd19b3421213303123434331a13e022332a330fd24d213b013e077311223e2,0x7fd24b3e2523245232343342352335223e0533fd266033535303afd19db3c03fd2673fd26803fd24d33b3fd2693fd084c03113343113e01fd085313e04fd19e3,0x433033fd084fd08533421213303123434322332a330fd252231a337513e07fd26a3e17733732e332232fd24e2e13e22db232e432e63232e132232239392e2f49,0xf49fd240fd24f3f492f493f493e0fd26af49f49db223f3c22fc1fd19f32e23232e2fd262424334422c72fd26b32fd26cfd26d2e1fd26e22322fd088fd26f2e6f,0x12e3022fd0882fd2412e17d8d872f542e002e1fd2702112e03323b3fd271332a13b3fd25e331a31132324fd1a03b33242b342b3fd26b323322b33b333fd2720,0x3b13f012303afd25f0fd1a1fd26cfd085fd270b33fd2733fd27403fd2523fd2753fd276fd085b333113343313fd085fd260331ca3113e14fd1a23303343fd085,0xfd26d33fd08431313532112e033230fd24333281b1312324532023553b10b105b1b152552e0b055b0002fd0290f9708282f6f2550202853e45332238f983e052,0x324585b15a0bcbcb180fd08a808e122fd08a0fd245082f552882112e000b01103223200ce30210010070fd26f0e180e03022032101fd277102110f030fd277fd,0x1a3a3a20e6c500b7070e270e1b70e9c500b40e2b400fd0290e1c9107220e780e370e870e4]) c l6 n6
  have l7_13:=lSF2 rd7_13 651 rx6 (dH rP 1269 46 [0x7c9007e1227bf7744c92f7082121c9c90a2288b0101b3b3323220021b3b312112e0011b032230010010070e0b0c90a101fd278c9511fd2790012b01015c000,0xc981fd27afd27b1101b0b0110b01b010fd279fd27ac033032033421213203343431121120321731e037731b4112121171701711011b51e4a112322021e00e510,0xe0c50e1610107fd1f30e370b21010e0303c801ca0e017b05070b02e1b0007c5f21fd1a47f9067b470fd1ef07b477b37fd27a7007007fd2797007f71f8afd1c67,0x21792761fd1f07e0440a7a1727e0fd27b00b017a00177323227c5020417b0121120e11a10b0322300100c50010070e417a01fd27cfd27d1fd27e110f1cf9ffc2,0x400fd27fb30a01fd280fd2811a120fcafd28277c9e0447e0007fd2832c927e5c9a27e1c9fcb0e12002a0e1fd22807fd2840e270e070072fd285003b3fd286342,0x1213e042243e0203213b3fd287331a31130322332233b33f722e5fd2622242e0fd282fd2842e40f49272e142fd28822b222fd28933fd28afd28b2fd28c2e2720,0xa101fd28dc0c9b31fd28efd28f10e310e0b50e070061010e27fd28300303c8fd288001ca0e0fd290107fd291101007002e100a70e0600fd2770e370fd28600b3,0x70707060fd2920e2fd29302b320020e0275070b20f1ff576f8b06b36fd1e1a00a7fd27c670b30fd2630e2fd28007a00a7b3fd28e77bd070fd290f73fd1a821,0x792761fd27d7440a7a17277fd2817e03232fd28977fd28f27a02047e0007fd29171a7e0510077211200322300100b2001a070e370fd28a0e07007b000b01b013,0x3fa0f8cb01b01b3b40a0bfb3f0d00bf00bf1b3b310e072002e000c500220e0220e37101b00e121210202e000323200100100330e322f270e0330e92028700202,0xe0b000782020033203223c532303030233203c018102fd28500a0b3fd2948021b70300330e3f270f270e3b7302103fd286fd294020330331fd10efd1aab3fc82,0x121b3c30a2bf3b3fd287b33b01b01003e0232202033211234203113e020323b33433433b30307101b00e121210202e00032320010010e72028700202e0b00078,0x2020e0220022050022702200b00e02200fd28b0e0a02fa18e021218fd2640a22b3b3b01b01c0b3fd28cb3b300328a3028820201b3312112e0011b03223001031,0xe6a00b70502b3b4b3fd029b3fd2790e222022f3dfd1abb3fd1e3b3fd26500301203b3fd29500c50e0b40e07fd2950e0203fd29500c500b70e2700b7002f0310,0xfd2922fd29403fd2933021211203313130332032103203]) c l6 n6
  have l7_14:=lSF2 rd7_14 651 rx6 (dH rP 1670 120 [0x121e10114131e3316101e74101e0310161e241e041e0381e141e50114011431317101e2b81e03131131771b61101fd2961101b666131316101e634030e110010,0x11430361bcfd29731b631131b600b617b6110fd2981b6b81e10171717171011b8b601b666191bc16101e20bc0b40e1100160061bcbc1100102b00c11010e370b,0x81010fd29900303060e03301b60e0fd29a1311330303113e10103132303e00035211c11818cb080b43bcfd297bc37171003131e060603e011334303113113036,0x383411433bc031331883421392361342331121120321731e037211201b01e0a1e1322121021e0ba01711011b5113403e3b33e203b3303e1c53e0033c03343e04,0x3e1833c03e04212122033033230ce33213b3fd29b331a311330332b3fd29c32332233b33b01b01b3c033babab01b010b0050e1bffd2530ce0b0bf1b3b31b000b,0xb3b3b03ceb033424343e0b033b033fd254331383cbcb332121cbb302053b3fd29bb33b01b01003e0232202033211224303113e0230ce3323b3343b303342030,0xb033b03e0b0d53b0e00e4330fd29d0020b02d50e0330e1fd29e32203323c53230033030233203cb81125003b3fd29cb33e0fd2550ce0b0110e13e003e1a31303,0xe083411433b330ce3313318801fd29fa0c12041b01041b04474470404004e170044044750e0224422400404c5040c4c46c404b364a00a0fd29f60744704040e6,0x404400a0b324024e10200207bd040fd2a00b2407500440040040240544b34e00e022022302139236130213131303320321032030acb24306a0c10a4fd08d00fd,0x2a1b3a0ba0e64220e240e940a0e6bc0acb442121442204e11014b3323244200214b310e2110300310e0b5110e04fd1f40ea4004421210404e021404a474e0004,0x14a0014744323224c5020414b010e0b510e11fd296106cc0e11b5104b2340310e11ca0e340e34fd1f70e34421214421404a4740404e032324e124a0204774004,0xfd2a241a447510074e17440404e8774004fd2a324a247474f600e122300330e0ce0e040e5404020fd2a4020e04fd2a50e04242fd2972e842fd29c4243342e242,0xfd2a642e1424224422fd2a42242e1422420e0b510e11fd298106cc003403100fd2a0001ca001b5104fd2a20e140e140e24fd2a3004004b00e040e5b00e1ce0e5,0xb00e22e00025220e0420020e2b0001401201fd2991025223025203fd29d00100104040e120020e040e7208fd29a002522070b00025208fd29e0e287020020b02,0x20e440e5b00e4220e0b00e1f1400b0b00b0b00e440e0b00e2fd2a80e122300330e0fd2430440e840e4220e1ce0e0b000b00e640fd2a40e44004040e230e0ce0e,0x140ec220e0b00e1ce0e1b00b00e6b00fd2a80e1b00ea220e0b00e1f970e0b0b00e4b00cb82121cb82205b3b3b01b014b3fd2a6b34b000b032324420201b3310e,0x24300330e0ce0e340e940e03622b130120a0e71b710101e00e01713b730e221210021f10b101b0100323220021002211211b01103223200244b4b1e2]) c l6 n6
  have l7_15:=lSF2 rd7_15 651 rx6 (dH rP 1484 27 [0x100fd08eb3fccb01b0011b00ab31cdf10b4fd08f220963cd323b43fd08fb4e0f03b41b41b4fd2a14141e0f04f10f101f1013f103fd08ffacb4facfd2ac44b1b1,0x2323b4b12121b3b34141e0b1b1b01b012b32b34e001c570fd2acb3a0e71b410101e00e01713b430e0342121340334311211203213cb331a113b40021210e3112,0x1010032321e101c50e011b01001b01001b010e021210e0101e032322020e12300330e0ce00b70e070fd0900e1a0ec20e05002b120e3fcfb0002b12208020e121,0x920610e1210e01b0100323200202301a0e02211200b01103223200ce3020e72319132630123113e101032303033030e0960e0101e00e01b41003bc3001910e4,0x1f1001b020e2b100f10b10b1fd08f04300103e003b131313e003e16303010310330339302303e503320323032030021210e120b0101003e0232003301a0e020e,0x3b730e83733b730e420ab401b01b101b010021210e0101e0b4b10e01b0132322020e021fa225121212e61210114322320021001352251210211b11512e11232,0x20213a22b330701001b02b700cb02230300120a02300a0342121240331313b333230ce3322b3313033121e10114131e3316101e74101e0310161e241e041e03b,0xc1e101e200110101e3311301e202c11010e3b40fd0911010fd2ad00303060e03301b60e0fd2ae1311330303113e10103132303e00033421392361e0340343311,0x211203213c3331a113f04fd2af31121120e211232231e00e11c5001100114c51fd2af2fd2b02211fd2b1332b1fd2b20021210e0200b0101003e023200330e01a,0xe02211212303113e1010323030032100c5101b0b3b010e0404022050e4220e04020033421213e04024331313b33320322b331034421211204e11014b1323220,0x214b120021210e1120e1b01010040323200202301a0e021401201fd2ad102511322320020e510010e0520020b1fd2ae00250e0fd2b10b0022b120020e711220,0x1141e231e3318101e24e3542e54b1242452200212140e022004041010e043232001001442121441204e1b1410132322020b142112e03223200214b1141102424,0xb12e144224454211241b1132e11221bc2215211a21f302b112e612132232b34241142e13b5212b12b312b3b52112e041103223200210012020511220e1211201,0x11511b113221210221f7b25121212e501143223200232212102e3112e041103223200214b11242451122b14e152e102020212e2120221fd13425121212e2121,0x114322310013221e0b11511232]) c l6 n6
  have l7_16:=lSF2 rd7_16 651 rx6 (dH rP 2476 108 [0x211204110114322320024b04e2544dfdf442121e03e0223200215410214e0dfdf44b0421120021103223200b510210010e721210e53e0232e01121212782001a,0xe0fd2b310bf201b100b021120e122101b103223200b51120e12520e422070fd2b3b0050025221c0020120520e12207fd2b40522020fd2b502c025fad2502b02,0xb02e505fd1f90b0502252002b022b022002e41121b01e3a122320121e251e141fbbb0513131b01b01e634434c04df1b04141143b03b01b023123b5113512b0b0,0x21dfb511b5b51a1e0500c810121210e772b31012e01010b100303c832321121c00201220e05101faec8fd1ac1e23131c8101e201b514fd09234030e110013131,0x7b3101b511b51fd0921303c81c8311c000fd2b514e1004400fd08e422112e14b044fd08e411220040e640e2211211411032232002100100110e3342121343403,0x303121e0223b31120321b83203b33221e0f09141e0a122122327121e021621211711717731171e0701171771e1f09101e0ca1e13131e2cc1e471311311401140,0x1141e531317101e2fd0941e03131131771fd2b61101fd2b711214fd2b624614e07e011441a14432232742174141147474e10470e810fd2b760cc10011001ca10,0x4b23403100101b510e2211211441a144322324721471447741417474e17470407740407e11141144b241ca010034431471447447041b501474e2047044002121,0x40e0210e141010e0432320010017110371105e080e123003e010e0b5020061010e370b21010e0a0e11ca0e017b05070b02e1b0b02707c5f7c5252725270fd201,0x70fcf07722520020072522780207faf52527217927610fd20207440b40772252002b07c517a2210b007b07503e0212277227c502332271a7b0b022319132630,0x30331a1223e00130c532230302230330322320512031133030321123b333120321ca320223023030300334232313fd2b831433443e0232372337223732211337,0x3f0e3323722f0efd2b93423231133433443343223e1f0e232b23e2113f0eb23341141441143131e27171e2fd0951e031fd2b81131131e2771fd2ba1171fd2bb1,0x1342323213fd2ba23613743343443347433813a2213312213b5237237337c03112732137b8322732732e03737037377343e013fd2bb33cc134340334313ca331,0x1331371e037b2331373e043443343431393311331337337113363737137fd0953313733773422339343443343e0622332232237332732337532e0732e0002121,0xe522b00c51210e03e021200332201a0e02033732737231130343e01ca1331e0371343e043431133773232452121223242743113e02325332a330fd2bc213b11,0x3e055307011210112cdcd00121b410a101610021210e4112322302100b5210020032230c02b3301a03ca3421213e043403432131223b333230b51322b0313033,0x22cd0701170117fd09627171f0e77f0e1711701e06116fd0721e1cc1301fd2bd1e23131e3fd0721e001e00101e0ca1e0613131e0b21e0ca11011001101e20110,0xe11fd2be106cc0e11ca104b2304fd2bf003fd2c0100b2001ca0e340e34fd2030ef101610e31b5107a3c80310010e21160e11ca107b23c803100b2001ca0e87fd,0x2040eb40e110fd2c160cc10e31b5104b2340310010e130331fd2c2133cc3030331ca133b333130b2331ca3003e0003030300344c820303e0f0e2fb0c8e06161f,0xd206f0ec8fd2690c80fd2c37171c8c8001c8c813301160e31ca107b20c8100b2001ca0e023003020e53b3c83e003fd097ca3431313e0434034331313ca331f0e,0x31426141211322320021451412014941449f4244339411449fd2c4449432e092e4323234334223223fd2c52e532e33fd2c62e13232bb2e234213923113312234,0x334112032139bb32e0312e09fd2c532112233532e4d82e39bb92e5727090fd2c42e2d82e39fd2c72e01120e132231e000bb02e001220061010e130362e01902,0xfd2c7171100701160e13c80310fd2c80190ca117a0196cc13131e634031001011419fd2c6319311319b5199f4d12142f4d619f4d4411337e1322320021f4d92,0x7112fd2c999fd2caf09f099b4211234301120322355331a221334112e1332233530011212100770e13232e011227001a0e0b82712207]) c l6 n6
  have l7_17:=lSF2 rd7_17 651 rx6 (dH rP 2781 50 [0x323fd2c9341292ec32e132e032232e132232e77720fd2ca702e792272e071e0f0914122327121e02e016171121217e0122312271e1701177171e1f091013131e,0x4cc1e4731131101b619634030e11001011431319101e6303fd03519fd2cb31931131900fd2cc17fd2cd110fd2ce19fd0942112123033230fd2cf332a1355331a,0x32133430343fd0363fd099fd2d03e1fd099fd2d133ba30021210e1120e07003232fd2d20e27001a0e0b81712007234fd2cb242344fd1d843e042e043fd2d02fd,0x2d2424e022fd2d34e033400440044fa9fa94420200fa90070290fd2cc2020e322fd2d1200207070070214fd2cd2461447747113223274217414474744114e277,0x740e64010fd2ce60cc100113403100104f4a0e01b51040044fd2d5fd2d620201fd2d7fd2d81fd2d9212fd1ff3411232343fd282443e043fd2d53e4fd2da232,0x321133fd2db3fd2dc23232fd2dd3fd2decdcd3e0fd2dfdd3e0fd2e0fcd232233433223034744311033fd071dd3e2fd0713e0223b1fd071fd2e123b323fd07133,0x42139236131313423344311203213f04fcd332231123fd2d63fd09c13f04fd2da331f043113f04fd2e233f10341f7df09fc3131fd2e33fd2e41f091f091e6344,0x34fd27f4fd09c1f044141143fd2e53fd09c1f04fd2e631f0431131f04e0fd2e71b5b511b5b51f10f102e23232e3322121b123b121f7e2b112e212121212b3421,0xb141411422bc2212b312b3b515577fd2e8cd11d800d8dd2d82020d8fcefbcfd1af2929770707e0fd2e1d8fd2e2d8fd2e72d82d82d800d82d82020d8fd2e90e33,0x31100dd0e0b500f091010e0fd28300fd2a3007303f18fd2db0b5b501fd0740e012b5a12100b5011f090fd2ea00fd2eb03fd2ec0310fd2ed01fd074b5fd2eeb50,0x1fb1f09f8e13131e6340310014f4ab51fd074fd2dc31fd0743b5113b51fd074b521120e0232231e000fce0022011200f091010e1303f18fd2dd001f930e0fd2e,0x91711007011f090e13fd2ef0310fd2f001f930ca117a01fd142f09fd1b113131e63403100101141f93fd2de31f9331131f93b501b6fd013613131f0c101e6340,0x30e110010114303f0c19fd2f131931131900fd2f21f0cb5110b519b53421213203303411203213f35fd223332231123f35fd2f33311f35fd2f433ba300a10121,0x210e4200303a3232fd2f501101fd09e0e0fd2f6171100220e0f94121100701c4e013131f09101e634030e1100101b514c4303fd2f71fd09efd2f831fd09e3113,0x1fd09e00fd2f917a110ca1bab5233fd2f1332234332e033fd2f323fd2f5fd2f833223e12e03fd2fafd223341143fd2844334303e01133aa33200f94002e009fd,0x2f200220e022fd2f4200fd2f600220d80e0a11a0e57a021213434123320321355331a321343e2fd09ffd2fb33fd09f300212100210e14004323240e24001a0e0,0xb8141200423323343f492422324fd28a244fd2fc224e0fd1d94e134374e3744fd2fd4fd2fef78f784fd2fff3644223344b120422422474e10404e074e00047f3,0x64e07447744004e00fd300044fd08e22112e14544fd08e4e0fd08efd30120207f787e0007f3629727d8722fd2fb200200f7ffc407077fd301700721121132232,0x47214714e17e047441414e17e04f4a7411220040e44040e2f4a0e04a020e240e1f36007072a00420e1f9a00fd08d0e3400fd08dfd2fd0e0f4a0e2407747e0471,0x1411344314710044744774041b5014e37404bd07a0fd3020f9a00fd30300fd3040fd3050400fd30600f4a74744b5b54e104de7b200f24f3ff9afc504fd1daf9a,0x40f4af9a0040400f4a0f4a00f4afd2fe40f4a2112e03223200ce302100171102020b1220e120fd30702e0b300522f402ef70fd2a42e3fd3070fd2d5072e9fd30,0x82e7fd3092e5b22e6003003e010e0b502e00061010e3a020fd3080201ca0e0fd30a107fd30b10100720b720e1b72e1022002275527b10b12b1f312b102e6b127,0x22b120020fd2d7072e172b122b3020fd30afb3b1217927612b127440fd30c070fd2d8073e021227fd3097272b1227a02332e07b30207fd30b71a7e052e07752,0xb1fb42b102e6b1fd30d2b172b720022b12b300fd2a520fd30e070e12b122b1272b12022b1b7b12e0b3020fd30f2202200b17b1755221121410122320b512b315,0x521f5d2b112e61213223200210012e112232e1022122f812efd003342ef70fd3102b22e2319132630303e00130b232e230303320fd31132e13b323032e7f492e,0x2fd3112e6f822ef1003342e6fd3122e7320b11203113303033120fd310321ca321123b3022302e0303020fd3123203224fd3132e242e942c72e1433442e242e0,0x42242e142242e4c72c72e6fd2fc33fd314422fb52e6c742e2fd3152e1fd31622fd317232e03fd3182e7344332233432e432f072e332e632232e13f832f8f3239,0xfd319fd31a2fd31b392e23232e134fd31c43f4927424334422fd31527fd31d3fd3112e1fd31efd31ff072fd320327fd3212e172232e1343432f0a232fd3222e3,0x32b232e33342232e732232e8fd3232e8f0a2e5f842ef1043342e6fd3242e9f5e2efa0fd26b2e343342e9fd3202e7f0b2e4b22b22e232e533443342232e13fd32,0x52e532e03f0b32e13b22e64fd326fd28a402fd3112e232e5fd3272fd328f412e5fd26c2fd28842fd2dbfd2fd2e0fd30822fd312272e332e1b22e0b227223324f,0xd329fd32a43fd32b22fd32c32e0fd32d2fd32e2fd32ffd33023fb72fd1b5322fd1dc22fd1e423232e132fd23b23fd26d43fd2dc34fd2fe422fd3163fd321232f,0xd3242cacafd331de22b23fb82ebfd26e4fd3324fd2fcfd2dffd2ff422fd3172e07f0a2e172ebfd3312e332e433443343434113363737137fd33333193e07fd31,0x93e0113e07e03fd3343373344341919fd335474fd03b194141143113373b119fd3189fd31a391931139171e3911911977fd33617fd337117fd33819fd0953433,0x92234433434332732337bb32e37fd31b322332e13fd3392373]) c l6 n6
  have l7_18:=lSF2 rd7_18 651 rx6 (dH rP 2684 13 [0x44214924614343e074e034b521244fd0a4fd31c4420021dd424112fd0a4fd33a44b440021210e53e021220fd31d02332e072001a0e0b8207b112e00734233fd3,0x3323bb32234433434332732e57f0a322332e13fd33b232e17fd33c2e87fd15a2e07fd3362e30fd33a07f952fd2e1772e672e2734213fd3372361372323344334,0x744334112732137b232e27327fd320322131b52e07373c023fd15b2fc6323fd3342fd33932e3b32b32232334433f9622b332b3b34b324b3473b5b327b33b3237,0xfd33bb3b23b82e1b32b32322b33b32e172273703737e03b334313fd33833cc13e040334341e037de331ca3e07fd3213e0113732112e03223200214b114110242,0x4b122b141122442244542e10202e21220220ca212a21f852b112e21212121322310010114122322321215514fb9412121e033fd0a54113223200215410214e0f,0xd0a5fd33d44b4400c810121210e7303c83232e01121fd0a6020fd33e127b312102e00e0fd2b312e001b100701fd15ec8fd1b813131c8101e634030e1100101b5,0x14fd300303c81c8fd32231fd0a631131fd0a600fd33f17b3a11b50ca1fd092b52d82fd2b32e50fd33dd80722d82fd33e2ead8fbd2e0d8fd30172e4d821121414,0x3b5b3b3b5b31b5b321f862fd1b912e3b32b32212132232b3b34b321b3412e112232e1bc2212324b12121223242743e1232b1332a330fd340231a33b1f0f13113,0x2b1fd323323322335303377372e0311303431121ca327b213e043e043427fd3243231317322fd1612efd00fd2e8072ef30fd0a82e7fd3410b2fd3422e202022f,0xd3412b222b2020de2fd343020e222fd3442e1f2bfd1622fd1ba02e2d827022fd2700d80772d822112113223200210014120e41140e0400434212134033034112,0x3213b3b232e03122032b3fd32532112e0323b33012fd345210a1011fd34360021210e47322302100b5210020112fd3260e0f1800cd230fd34622301ac0003ca,0xfd344b33421213e0403433433230b51322355331a2213303322332e03b323b332fd345020e222fd346002e300f3700b20e3b200b22e00b2020b227b20272201e,0x61fd347161e1cc131101fd34813131e7fd30231e101e001013131e0de1e0ca11611010101101e2031e00e11fd349106cc00304fd34a003fd34b100de001ca04,0xfd2a20e140e140e24fd2ea0040040e6f180e01610e27fd3033c8031001001b5107afd32900fd0960e0116003c803100de001ca07fd2910e470e27fd2eb00fd32,0xa0070e340e14010fd34c60cc10e134031001001b5104bd0e04fd304400430331fd34d133cc303033130de331ca33b303e00e03b3303030fd32b3303440303e0f,0xd34e2e0fd166c8e06161c8fd2750c80fd34ffd2ecfd30500227712c8fd32ec821b27117c8f0e3301160e2c8100de001ca07fd30b00300302e00e120fd32c0207,0xc83e003fd350cab33b33431313e040343343313cafd351331ca3113e2ca30fd3470f370e2fd34e0fd3500b2b27b2b2c50f4cfd167f37fd1bc0f37fd1dff37fd1,0xe50fd352f3707d8f3770f610fd2760e2d8fd2ed07fd3060fd353fd32efd3540fd3557d8d877b2b201fd168b051b01b01b0101e60b0050e11b0011001500b01b0,0xb011b05b7b1110b011001151515b11b010150b0110e050bf0e1ce0e0100100b005b00e4b0505075b1b0e105b00b0e2007b00b70e2b70b00e35fd16ab050b0e20,0xa0b0050e1a00b02e14282b0232e2a28223fd16b25323232e2323433432234b14a3223b03b1b053323200220e380c110150fd3561010fd35700303050e033019,0xe0fd3581250fd356205020205e022050b0022520020e150220e1141040e0210fd35720512020522322320321001220021092061202050022011b00225200210,0x1220ed250fd35820502020522050b002252002e0002052e0b00505220200f140020e120205e10220e5101b0b00e02112e03223200fd243302100120205220e5,0x2112e0b01105220200ce00210012020500220e550ea2052e0b00505220200f9700220205220e521210e1120e1b010132322020e0112200ce001150202050e150,0xfd3070050050bfb7050110e1ce301100b70b10e525fd1712502b0525b02e6b7b1250050b002252800fd2a820e1b022b0200207b1b050252252025b7b12202020,0xb720e1b0507b10b7220200225fd1722502b0525b02e5050b002252002b022b02002e31121b010122b020121151b1121fd1732512e61b12510225200210012e11,0x25b7b1220217b10b05020b720e1b722020022b0b020b050b022b0200225f882502e502252002e201fd175b051b01b01b0101e60b0050e110011b001500b01b0b,0x711b0b01100110b011b1520b720e1b0507b10b7220200225f322502b02b02e5050b002252002b022b02002e3112e0b011032232002100120205220e321121410,0x122320121151b1121fd1772512e61213223200210012e1123220210020b1fd35900250e0fd35a0b0022b120020e920b1200b00fd21f0b1220200fd35b00280e7,0x75b1b0b05b0b0505b00b0e2007b00b70e2b70b00e35fd179b050b0e20050b0050e1500b0e0275207fd21f0e05227270fd35c07287b0500b02e1fd17a525270fd,594867770433538]) c l6 n6
  have l7_19:=lSF2 rd7_19 651 rx6 (dH rP 458 41 [0x75527b1207fd35d0b122720fd35e02b320b720e1b72e1022002e0b1fd17b2b102e5022b12002e2311330303113e10103132303e00032112e0411032232002147,0x144114400472112e0011b03223200210310e355225fd050050b411c11513bcfd313535151003131e080503380280e08212100220e1b01010e0b032320e110013,0x1133430311311303bc3bc3411433bc031331bcbc3e24303e403b73b73433433b703e10b7fd35f21121141103223200214b1144114e0b131133430311311303c8,0x3c834113443bc33c8031331c8fd360211200b01103223200ce30220010e521121410122320b512b32151b1121fd17c2b112e61213223200210012e11232e0022,0x12032112e0b01103223200ce302100120205220e3]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 l7_6) (LNa l7_7 (LNa l7_8 l7_9)))) (LNa (LNa (LNa l7_10 l7_11) (LNa l7_12 (LNa l7_13 l7_14))) (LNa (LNa l7_15 l7_16) (LNa l7_17 (LNa l7_18 l7_19)))))
  have n7:1231=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1231 rx7 (dH rP 6145 57 [0x141b4bb1e6bb11911bb1193131b81f031e251c11e051b4b911b21e0b51e0b21191161153131b81f1b1e4311b411313161f1e1e2242554e05445455464bb15965,0xbb14958585b15bc22c1353e088b044b0c14cf25254c14bb1256261492882b7b1b1b75151b15e1b1658615b1133d331931933bb3533631531933bb3113e2f1ff2,0x336f281f2931343b4f053e8f033f033f083f03353533c13e4c33e0d6383f2a3b13f6433b4f233606b4f150e0b8b4b4b8f03b4f03b4b600b66b4bb10960bb1b4,0x90b4f03066b4b488c16c16e0b4b97b4b47f6588b4c1ab20c10f9cac1b2b21096061aa0b4f2405151f2bb43535c1c11b4f66166b601961b606bb6b426a01921a0,0xc1bb61153563661661202660e06b86b86868600606602266c16b8e1822862a0c10f67206606e006b4f130e0b49b49f039f039b600b6099060bb1996b4bb10966,0xb4b9c11c11e0cd9b49f4c9b19a00ac10be9c19f160c10be1996e010a99515135356b46f17c1c1161b59c6191b861b24c616451991b535153f4e1c5b4f2c1b5b8,0xa1a1f381b51a41c65bb11b819119b831c23bb151c25bb1e241b514c634434b44b81b4413c6131b55151e0b51c61353515311f39b81453c255f19f1933639c2b9,0x36f19393e39c23f1939535353533ba4bb4536433434cf43c34f65484f4c49353b53b5353993af3af4f3f2d8a3af9df503f3b9a3e1535353f515f2e3353535358,0xf688926255b925256253bb263ba253525352552a28252a2a3b1253a23c2253235253252522552e23b1253b033b032523d62882b7b1c1b7322323b02b03b1b053,0x2e13232282b706c1c29b9096b6a0b20bb060a0c57b50b5750f2d8505fd0f5fd0f60990a0f520f690a0c1c26f99079c26f99768686b609069b606c26f9900f1b0,0x7080f2a00f9c00f670e1787f9e700707f6a7f6b060f6c06f6d08f530090e0916199be191b6ac1ba19661a15191b515c1f3b15c15196a19c1f691a1996196f621,0xe26196f6216196f6211b619119b6c111fbac1b1c1f646f24c1619f16c119fba1b1161fba1e091916b1f6e619911661242551e43131e0bb11911bb1195151e222,0xc111b41e13221e0fd10012512511921821e231e3316181e4bb11911911bb151511b51151191151e0315161e241551e2c61e0fd0b2131315151e2b01151151e0b,0x51313181f9e1e5351e101bbbb1e43131b6101e0b811911bb1191e1611b8c111b81e13131a101e0b811911b51191e261e3311351e341bbbb1e2c611911dc11931,0x31b61bb1e4bb11911bb11961c611c6c111b411b211911b51193131a171e4f3c11911b5119313161c61e2c61e03131131b861fd0b411f541f6f1166c466dcdc19,0x1993dc193dc196b6196dc1b61b619191b61dc191dc196e03b1b136f2bc461991c411f553f51193b1196a199f6a1a1a19191a1f56191b5193b13619f703193113,0x1966f2116f7111f9ff7219c61b819191c651511519151c6515161511c6966ba66bbbb191996bb196bb196b6196bb1b61b619191b66e0ba55b46b4ba619919f2e,0x15e0196a199f6b1a1a19191a65f57615911661242663e6b613933bb13b63e163636363223b43f73c13b93e32a13933fa012a32232362bf3633131363e0616313,0x633202550e05e600865bb10960bb1590b150228d1c155b4b055b052258280fd0540f6c2c15fd10e1255251590b1b1055c61515fa1b153636e05b13351955b1f3,0xd133bb31931933bb383833f2d2183192383113e151831202883e883030383223e2223230203f6e33f573e068366b661961b666bb6b46c126a61921a6c1fd1116,0x1156533166126266d56d5656565656e5226d5b055b0522562a6fd0536f6d2bf66bf663636252559595e215951595858595bc65bb15965bb159225f23c155b4b0,0x55b0512521592882a99ac15fa212552515939f70535151583131e065683e1bb31931933bb3b13c133f3b31931933b13113113b13635343b1b13e51393139bc3b,0x13bc393b73b13e31393139a3f533a39339b13133188606e00e069696bc696006066066b610960bb16b66e0b4c1679f397f68889bf00bf06606bfa109c10f691b,0xfa6e015135366161e06e1b601961b606bb6b46c126a01921a0c1fd113611535631166202660e069696868600606602279b87822820020660b86f216e081661b4,0xd9bb4c6b81ba4b84b8b834434b4f584b9b81b4411c611fd11511c6191bb193131b81f741e3c6ba3c6131f59b81fa3b8c61e0f2f1c613f751f873fa41d3b8b61f,0x76fd11ef771b61b61fa51fd1211b63fd1223b81fa6311fa7b815e04e2bab94d34d34d3d34b4f5a4b984b44bc54454fa855fd12744d4595bb498b4fd1288bcb4f,0xaabc4e2b84f874b84fd12a545454fab5f5b44d3d3454545f794f3e54b65f7a4f5c5b64b65f304fd1325b68bc8bc4d3b93d339393d43b83f7b3d33b83d3ba3b6d,0x3d3fd134fad3d3e0b6fbb3b6d3fae3d3d3b6b4d6f05d643343d34d34d3d34b44b44b44b43e2d333fd1383f7c3faf3f083fd13b3e2b43b43b43fd13cb4fb033f7,0xd3f7e3fbcfb13fd142f08f08fd143f7ff08b4b9f150b4f580b9b80b4f5a0b9b40bab60ba0b60b6b600f3f0b90b8b4b4b8fd146b4fd147b4b6fd0b600fb2b6b4d,0x4090bbb6b60b4f800b8f40b8f31b600b6b8b80f760b8b4fb30fb4f5db8f810b600b6f82fb50f7a0d3fb6f830f84f5e00baba0e2b60f410fb70b60b6b96b6096b,0x60d46b60b86b60b86b60fb86b60fd1590b6b60b60b60b60b66e00b80b8080b40b60b60bab60e1b8e1fd15a88b46b600fd15b60b6b60b888b860060b6e1060060,0x8bc0e2b4b9f130b40b40b40b400f3f0b900bab60ba0b60b6b6b49b49f859fb99b600b60be99fd15e00be99b4bb0b6b4fbdb4f86b600b60bebeb4be00b8b4fa5b,0x4b80fd161b600b60bebe00fd162b4f30b4d30fd1630e2b60f410b60fd1640baba1c64c61bb4b81b8b81991fd1653fd1661fd1673fd1681b6b4fd1691fd16ab8b,0x61b61fd16b1fd16c1b6c1bbbb41fd11514c634434b44b81b4411b81919b831c23fd16d1c11c2c1fd16e1e23c6131fd16fb81b81e0fd1701c613fd1713b81fd17,0x2311fd173b813ba4d44d33d3c1f19c2f19433434fa843d34fd1464fd15a4f85493f88c23b83fd1753fd1653b83993b6f32fd1773fd178fd179b63b6fd17afd17,0xb3fd17c9b63e29c23f8839c13c13c13c13e2fd0523fd052393fd17dfd052fd17e33fd17f3fd1803fd181399fd182fd18395d33d45bb3ba3f88c23b83fd1843fd,0x1673b83995b63fd1855fbe3b65b63fd1875fbf3b65e133535fd12753fd1388fd147c18bcfb9c1bc33c23fd16d33f883939d683c13bc3c2c1fd1893e2535353fd,0x18a5fd18b3353535358bc8bc6b6b6d4b6ba6b66e0c1b8c1b8c188f7c6b6fd0b6b66b66b6b66b6b6c26b6b6b86b6b6b86b68fd18c6b68fd18d6b6b66b66b66b66,0xb6c19c19c1889b69b6e06b66b6b66b888b86b6b666b6e1668fd18e86b668bc66b66e0b60ba0d40bb0b6e10b8fd18ffd1900fd16ab8b80fd178fd191fd1920fbe,0xfd193fd1940990b60fd1950f890b6c1f99c20f740b80fd1280faf00fb200fd15b0e1c19c2c1fd16e9c19c19b6b609b69b609c2c1fd1970b8fd198b8fc0b600b6,0xfd19afd19bb8fc10b60fd19d0b6fd19e0fd19ffd1a00090e09c1ba19c1bb1b61b6b61b8191fd16c19c1fd17c19c1fbf19b6b619c1f891b6199c1f629c111fba,0xc1faac1fd13bb6f80c1b619fd15ec1191e1c119c1fd1891b619c1fd19711b61919b6fba1fba1b61fba1e09191b6fd1a1fd1a2b619911b6b615e0411434434ba1,0xf871d34fd1a34f40481fbd41e231311fd1a4191fd1671981fd1981e23b8c63b81f8a1c6f8a5151e0fc21c613b8b8353515318b61f8b8fd1a81b61b61f8c1fd1a,0xa1b61bc811ba4fd1ab1d34ba1fd16519191fd1ac1f8ac63b8b81b65fd1ad1fc35b61b61fd1af1f8e1b65e041f5914c634434f314b81f86411c611fd16f13131b,0x81fc01e23b81f8a3b8c65c6151f4311fd1b11c61353515311fc4b81bbf00bb01fa314b834030e2b81f761ba0b81001e23131b61011b8191fd16a191e13131b6b,0x8b60b81b61b6b611fc51b81303b63b81f8b1fc33b81df310b8b810011b61f8f1b81b6bbd9bb4c61f2f1c44c634434fb44b61be414ba1fa51ba4fd1b51c6191fd,0x170193131b61fd19a1e3fd1b6191fd16c193c61fc23c61fd1b1b6b61fc5b8c61b61b8b61b8c6c61b61b6b63fc63b61befd1b831be3fd1b91f8c1f8e3fd1ba1b8,0xb6b6b81b6b6fd1bbfd0b41f8f1b6fd1bcfd1bdfd1befd1bf1b8b8dce0c4fabc4fd13cb6f5dc4b6b6bec4b6c4fd1c0c4fd1c1fd17d9fd18a9b69fd19bb6b699b6,0xfd1c29fd1c39b6fd1c4f90b6b6befd1c6beb6befd1c7fd1c8fd1c9fd1cab6beb6b6fd1cbb6b6fd1ccfd1cdb6fd1cefd1cfc6e0b8c6b8c6b899c6b8c6b8c6b6b8,0xb8b6c6c6bebbd9bbbaf5bbafb0b6f81bab6b6bebab6fd17e9fd18b9b69fc1b6b699b6b6fd1d0fd1d1b6b6bebeb6e26e043343b64fd1d2b6fd1d34bab6b93b634,0x434b6464b6463e2b6393fd1d43b63e163b6363b633b63b83b83b63e163b6363b6e033b6f916b6b63b66b63b66b68fd1d6b63b66b63836e25e00fd12205050f7d,0xd100d100ba0f7a0d30fd1d70e15fd054fd1715fd17f55fd0548fd18e00fd19d8fd1d8fd1d9090fbefd05490fd054fd1a105e20085b8fd1dac60f8b0b85fd1db,0xfd1dcfd1dd0fc6fd1c45fd1d008fd1d6b60fc75b65b6b605fd1dfbcfd1e000f91fc70e2fd1e1b6be0fc80fd1e3fd1e4fd1e50b63ba0fd1e63d30ba3fd1783939,0x3fd1e73b83fd1e83fc33b83b6b60fc7f5f3b60fd1ea3fd1eb0b68e0033434030e53e5830303fd1a23e2830303f90b8fd1d133b60fc78fc9b638fd1ed3fca0e26,0xb6b6fd1ef6b6b6ba6b6b696b6b6fd1f06b65b86b65b85b6f5f6b6b66b66b66b66b66e05b8b85d555f7e6b6e0d566b6b665b8b85fd18055fd0536b6e0fd19e66b,0x6b665e16b6566b6b65b666b65b68fc9b665bc6e25e1fa6cb5cb5f795fbcfb18f84cb8bcbecbbccbba5f305d3fd1f1fcb59fd1725fd1815959989fd19f8bc99bc,0xfd1f3fd1f4595fbf995e2df585befd1b8befd1c65bebcbe5b85f8c5b85fd1f585fd1df8fd1ed5bcbeb6bcf605b65b6b68bc8bc8b65fc85b68fd1f7bcbef603ba,0x4fcc3d34ba3fd17c39393fd1f93b83fcd3f8e3b83b6b63b6bcfd1fb3fd1ebbcb6bcf60beb1e0433434f3e43fd1424f5e4bc4be4bc3e39339bc3fd1a03bc393e2,0xbc3fd0b73bc3bee033bcfd1e03fcabc3b6bcf60bcbeb6bcbebcbcfcebc6e00fa70b80bc0fd1430e6b60f410ba0b6b89fd1739fd182bcbc960060b6b606b6090f,0x896b6b8bcbcfc460060b6e106b60f8f0b86b660060bcbc06b60fc80fd1eb6b60b6b60b60b60b6b60b6b60b60fd1fd0b60ba6b6096b60fd1fe6b60b86b60b86b6,0xfd1ff6b60fd2000b6b60b6b66e00b80b8080f7f0e5b89b89fd18388960060b6b60b888b860060b6b8b6fd1cbb6b60b660060b68bcfce00b60b60b6b6bbd9bbb,0x8c6c6b8bab9d3d3b6b9bab6b6bebab6b89c69c29c29b69c2b6b699b6b8c6b8c6b6b8b8b6b6c6beb8c6b6b6f5ff91b6b6bebeb6e2b4bbc654bb45d9564bb46b4d,0x945545bb5f005bb5f224ba54ba454554b94e0fd2014b4fd2024b9b44b44b44baba4d94e0fd20354fd2045d9454fd2055d944fd20645454d6f0064fd207fd208f,0xd20946f2264fd20afd20bfd20c4645454545f22fd20df00f22b9f19b95e68585b15b15b9ba5d6e08b9ba8b1b9bab15e2fd20e585fd20ffd2105fd211b18585b1,0x5b158f928b155b9242b0225225262526252e2b72b74e2ba525454d65d628424b14b742244525254524b02b04b1b0542552e14254b122625282646254b126282b,0x746b4f05564d6b4f05d3544545f0554d658585b15b1455454fd2134d6454baba46d6d6fd214fd2154d68d66fcf46d6fd2174d6b16454fd2014b9454bad6d6454,0xd2d248b4fd2184b9884b1b4fd2194b9b1b14e1545454fd21a5fd21b4454545fd21c4fd21d58fd21e8b1d2d6f055d2d65e1d25f0555d658585b15b1d2d6d25d6d,0x6b9d2d6d6d28d6d2d6d2b15e2fd21f585fd220fd2215fd222b18585b15fd223b1fd22458f948b1b4f15b96b46b4686860f1506f15660f1506b4f1506600b4fd2,0x20b9b40b980b4fd2180ba60ba0606600fd2260b90b488fd2276006b450fd20705b4fd2280fd229fd22ab4fd22b06006fd22cfd22d050d68508fd22e00baba0e,0x260fd22f0fd2300626262626e0b626262e36226262006b9260f00260526252628266260626060b40fd01c08228826060ba60e18228200206e102e102622020b4,0xf13be6b46b46b16b1600606f1360f1306b4f13660f130b40b40b9b10b4fd21900fd2260b900ba60ba06066b4b1b1fd23160060f1df1db4f1d005b4fd20ab450f,0xd23260060b1b100fd233b15b4d6050e260fd22f060fd2340baba55c62452b052e262526252e2b72b74e2522454ba5b925254fd2355fd23628424b14b74552545,0x45524b02b04b1b0542552e1424226252826b7625b7b126282b746b0545b064ba454d64545545546b054f95b0646b054f96b0655c6b05445b04b0b04b05b05b05,0xb0544fd203445454e054fd227484fd2314b14545455b054b048b04fd239b0544b04b04b04b08fd23a8b1bbbbb8644545646006e00bb06fd01cf00066004fd204,0x4f000fd20e404fd21f0e2ba0fd2070ba0f000e14e1656054646604fd23b5f00040064f00050f954505400550e260f610f0006bbbbc6664bb465d945646e74bb,0x46f09bb4c44fd2054c44d94fd20f4e0fd2204fd229464f1d464ba4fd20a4ba4fd23d4d94b14b14fd239664fd23b5d94665655d9d94646645464554654fd23e45,0x4f96456f0066f006e0fd23ffd0b94f6146fd240fd241fd242fd2435e0]) c l7 n7
  have l8_1:=lSF2 rd8_1 1231 rx7 (dH rP 5454 78 [0xdcdcbe6b16b16e6dc6dcc4fd210b1b1fd21afd2216fd22ac466f1dc46c4f97c4fd2456b1fd24666b1fd247b16f1dfd248b1fd249b16f1d66fd24a66fd24bfd24,0xc6fd24dfd24ed9e065565d95ba5e16f0056d9d9dcbbbbc665656e3bb66bbbafd21155fd21bfd2226fd22bba66f1dba665fd24f665b16e4b62426262626262262,0x262e262bf4e1264fd2504ba264822482642464bf264f00452642242462bf46e0426826626bf626bf6256262642422bf2bf55f5f2b02b02e35225262526252b72,0x50b00522552800d120ba5b925250fd2515fd2520e1b022b02002b055d92525b055fd25305b1b0502562526266025b7b122852020056f1d2505b1fd25426262,0x828260ba280d62805280f952526625506280fd2552688f9124252e6620040408224820020e14224200204fd2465fd24f026252560284f98220202626262626e0,0xfd257fd25826e0bab926b0526b0526526626bf626bf6e0b62b02b02262262262262b72bfb055b055225526e0d52bf66bfb022b026b02bf66b06bf2626256bf2b,0x722bf2bf55be2b02b02252252e2b752b7526252625b055b0552525fd21c5fd2232882b7b1b1b75ba5b925255fd2595fd25ab022b025b02b055b1fd247b05b75b,0x52525b05225282b756b7526266262b726252628b7b1546b7b14b1b764ba4b14d64b1454b14f964546646b7b14fd255b76b755b1b1beb74454b7b1b74b1b76b7,0x6b7e14e2b14b144fd21db1fd2244fd22e464b14b74e16454b74b15b144b7b14f98b746b75b756b78668b766b66e5bf060bf60660bf60606bf60fd20d0f000f92,0x80fd21ef940e660fd22f0ba06f0088fd23abf00bf06e10bf60f6105bf6bf00bf0660bf6050fd255bf6066060606606626262626260fd25b260ba260f00260526,0x25262826606e1b626262e362262662060f000fd01c08228820020e18228200206f006fd24a66062e1062682260606641b95bb1e091191619161931315151e24b,0xa11b544ba1b2164534434b44b41b4411993bb131b551b55bb1e0b51bb13fd25c15351b5b4a1b5b4fd25d1c51a1b51fd25e1a353515311fd25ffd0ba123b92532,0x323225225262526252e232343343ba22533ba25263c328424b14b732233525253523b02b03b1b0532552e13253b122a25282a3a253b12a282b736393639453b9,0x55b93e493395353535336453c34ba353b53b5353993afd260fd2613fd2628a3afd263fd2643fd2659a43343ba44ba34f03484f03493e1535353fd2665fd26733,0x53535fd2683fd26958fd26a8909b96b90796768686090696a09069906600f0307080f030ba00ba00ba0b2060a0e1787fd26b7007750b50c57b507fd26c7fd26d,0x6006fd26efd26f050fd2628508fd27000990e2a0fd2710fd2720a0196b91e261616101e091191a191619011f030b10f030e11900ba1190be061af031b116101,0xe09191151b515196006199119959fd2651510011a0fd2710a1919911c6221e222311912512511fd27328121e121241e10114131e3316101e4911511b51151e24,0x101e0310161e3c6141e0b51e0513131fd26b181e441e041e0351e2b8101e0b51e0b81313101011911b511911b81e401e200110101e3311301e4c61411911b511,0x911b21313171a1e3911b511911fd2741e041e50114011431316101e2bb1e03131131fd0ba61fd0bb1101fd2751e099be066193b1193fd2661a0fd26c190a1a19,0x191a191b5191fd276061966c431316101e634030e110010114303619fd27731931131900fd27816fd279110fd27a19bb151bb15191e10151515161011bb9199c,0x60661955159fd2671a0fd26d190a1a19191a061966ba61616101e2050b40e1100160061591100133b6223e112a33fd27b13932a32232632363bf23243131343f,0xd27c03ba33131363e061631303305f5f22050b00225200210902512500fd27d0e1202061010e350bb1010fd27e00303060e0330190e0fd27f131923833fd2622,0x18311330303113e10103133f91223e2223203230302320303e000321a6d5fd28026a61961160b460611500331661d56b622b055b052252662bf66bf2d5264466,0x303095be22b055b05525295fd2682882a99a15952512595fd28129251161615cb050b439fd277535151003131e060603e01933b133fd26531931133430311311,0x30363533be343e4b13e0fd2693fd2703a393a3e041143390313318806b60e0fd25f07080fd26a0e510a00fd27110900a006061010e3610130360101e00021a00,0xfd28220a0196110e261103063110e06b6220fd0ba07022820020e12020fd0ba0fd2780e081001313933513e0453e65343113e053193193353e0fd283361fd284,0x310353343543e353e153030353e019133534331b513353353193193353e1fd285fd286336b21fd287313e0453e65435334353343e153e15353535353b4b46767,0xe0b4f1c77b0179b0751c9c90b40b44646e0b4fd28866b0b251b01b4b5fd289b2f1c88b4a00ab0b45109b0051b490b4f1c03b03b0441b4fd28a1441914b054e01,0x1404541901944534434b21fd28b414464e074e077440404e16fd28c4e1b24e1a00404fd0bc0449b46cd69e1f039f03b01b01090b4b4fd28c4141e06699b01b01,0xf039b19a00a0990b005199b0b451093b03b06b46fd28d4e11914b0511411404541901944534434fd28e46494464e094e09f620404fd288414414e094e1a00404,0x904196bb11993193bb16196bb1e36b5116194c419194bb34434fd28946194141143bb193b1196a195bb1a15a19159bb1a15b5be191661a353615531531131966,0xb216b511b5b51553319133534343113e052183192353e0b01831342323e3703342235322323020353e1653e019133534343113e05319319335113b1363b0343e,0x31393135433443e153e1a353a35353133188966767e09677b01b01090fd0bd4b446e2b01b01fd0bd889bf00bf0660b0bfa109b0051bfa3b03b06161e06615112,0x1192151131e351e0b0141b911b41fd28fb4c01131e0b21e1b5151e03fd29021251e0fd29112512511b521c021e131e0b81c01e2211911251b01e022311b51251,0x2511fd2922b4121e251e031e55101ba11b41fd293b4c011b21e1b51131e0a101e221392351232553e65223113e2f0528321b131522303ba33f463fd2943e1f11,0x3e1fd295353e0553830303b1332513192e03113e2f19238fd29633281b131232553e65325243c333b43d633f013e1fd2973533538383b13b1359b95b995e6858,0x59595b9ba5ba55c38b9ba89b9ba95e2c0585fd298fd2995fd29a9858595b158b3895f056d99e0d69565e2b4b5b4b555b4c35e06f46ba8afd29bfd29cb4fd29d8,0xa9afd29efd29fb4fd2a09a5599c2c255f05f059955c25f0555f055e0c2585859c25f05955b4fd28fb4fd29355f46fd2945e1b4d688b4fd2a1f46fd2a28899b4f,0xd2a3f46fd2a4995e2c0585fd2a5fd2a65fd2a79858595fd2a8b1fd2a958b3895f0599d655fd2aafd2ab5d655fd2948fd2acfd2ad89fd2aefd2af955c25f0555f,0x55e0c2585859c25f0595e2c0585fd2b0fd2b15fd2b29858595fd2b3b1fd2b458b389b48b486868e02121b38b4b408b980b48fd2a182b42e0b3b378b287b48fd,0x2b5b01b01b3b3663b4fd2b6232858b3a00a8b4fd2b720580fd29d28508b308b41b3b312f3319182522b011b0322308ba825025f468fd2b8b481b3b31f3384464,0x64e0b38c0c008ba80f468fd2a22b482b3b378b24748fd2b9b3b366b0b08b3a00a08b309b19b16b169e221992b15109b990b49fd2a3b3b391b41e0cd9dd99b49f,0xd2ba99b01b0166993232a00a099090fd2bb2959b4fd2a02052b32b39b429191b12511b011b0322309ba925025f469fd2bc2b3b32b499b1446464e09909ba90f4,0x69fd2a4b3b31b491da9f0f4949fd2bd996699a00a0990161515161b5451b545155153516351c5b051b5b0a1a151b51a41c2b051151515153131b01b01e2451b5,0x1b54534434b4481b44135153515b051b5b0518151b515193b03b01b0311b3815e1b55b55e285b5595fd2beb5fd2bf559c25fd0b295e28585959fd29555fd2978,0xfd2b5fd2b989fd2bafd2bd9858595b158b38915211921b11131e321192151511541fd29811fd2a51fd2b0f4611b43221e0b212912911b521521e151e03121512,0x3212a171e4fd2c021511b52152e01812b31fd2c1112192b1126b126292992e2192912192b1132239c49fd29929299fd2a69fd2b12b3b321991fd2c211fd2c326,0x62e11229fd2c4392232122a292b32a1a29192a19fd2c5fd2c62919b5fd2bf292262212b312b3fd2c7155115115b01b01b01b01155b21515155fd2c8b01b01159,0xb019b051b065b0615155b01b01e091515b0b055ba5fd29a15155fd2a75fd2b26b3b361991b06e0b05b01b05b7916a155b31a1a15191a16612192512152512552,0xe21925126522625b011b0552525fd2a85fd2b328821991522515221521b021159fd2c41515b022122528215a2152a255be2262a26212e1b7953b16119363b73b,0x731133663b73b7b755b719b7b11e091b11199b71b71e091915115991919fd2a99fd2b46b3b361991191e096151e091916198b311a1e0a1866812628282a0ba28,0xfd29d280c5280b5252825262a2550a280b32a28c228025c02872e3822826b32800c007022820020e17225200207b37b302252250288b322802091619191a9ba,0x199fd2a019195b21919b5fd2bf15b7b115b761a6a19bcb31a155b719b7b11e2b71b71b71b71e091195115b1b7b7b16b3b36199151b716151e091916b78b71b75,0xb715186681255c2c2254526255265d925242b0225252e3b72b74954e25224528424b14b745254525252525262a25282a4a254b12a422424b02b04b1b0542e142,0x54b12282b721c225121521526252625225252e312141144ba25254fd2c9322328421b14115535221521b0211b1151252525262a25282c51a251b12a2e1123228,0x2125c22502b02b02e352252a2526252b720050b002252800fd2ca20ba25250fd2cb0e1b022b02002b05252c5b0507b1b0502522522525262a025b7b122852020,0xa250b12a2192512121225252e3152152a252625b011b052252882199119252519b022121b021159fd2cc1515152525152e1152b7522525262a26212a252a281,0x951e04141e392151192151315151e242121e1341e041b441131151e03fd2cd2125121fd2ce21e3]) c l7 n7
  have l8_2:=lSF2 rd8_2 1231 rx7 (dH rP 5368 22 [0x11912512511921191125141e02232b4121e44101e23101a1e241e031141b441e133139235139236324532053e4035353021392351232453e1223113e028321b1,0x314223e15355331932532631923191325223113e0238fd2cf33281b1313e024532453e45353535232453e224235538808b4078b4766a00a1b4920510928508b4,0xb4868682121b4b44242e0b4fd2d0b01b01fd2d1b43b4fd2d2232858fd2d3441b4fd2d41019425025419241914252241143223481fd2d5414804404e50fd2ca0,0x4ab208404e164e02442fd2d644fd2d74484990b1909b19b166a00a09901092b151992059b1696b12121b4fd2d64141e099b01b019932322b42fd2d8440194250,0x254192419142511411432232fd2d942494904404e400a09404e164fd2d04144149941e04101e23101a1192151192151e241e0321211441141212e011321211b0,0x1e541411921b111921b113171a12151215119215119215142121e13212141144114322121521e151e0215123212e11812fd2da1fd2db11299192b1192b12662a,0x2b1292a1a229fd2cc1922abe192b1192b12192b11262926b12e2121212132232fd2d142194141142e11229fd2dc39223212e062212fd2dd12fd2defd2df15515,0x1515151e1b01b01b01b01b01b0115915519b0519b05b0661ab0519b0a1a15191ab019b051b0615b065b01b01e25b0b056b4fd2d7619916b05b01b05b79116612,0x551251921212e052821a212a26621925121212e2121262262b011b028821991522521b021159fd2dc1515b022126212e1b79513b15be361a361913b163434311,0x33b73b7b75519914b11941e2b7b119b71a15115a419b7b11e2b71b71e241144fd2d34619416151e09191186681860890789766bf00bf06601bfa2051092bfa96,0x686621214b446e0b01b016632322121e0221b411211921611b81e301e07177411b41131101e33221126110fd2e021261191191261e1311351e221191126101e0,0x22320121261191191261e201e001e5010e01101e3311301e221392361232083e003e20223113e0203232631931932610310223028330283e203e10303032112e,0x3113e0230fd2e133263263193193261fd2e231232883e083e283202428338283e2b43e183538383007760e0a020612109007002020260e02622007007710100,0x600632320e12061092061090e110012019102622011732230e0260190190261001007760e0a0e07020020260e026007070040e0640060e5266d92626a2606926,0xb52605262526282a26262a2a06260a266c2c2260626c22662e262e062662600b40b40822882060620e18228200206e102e102622020e09660e0a0e021092061,0xe4101e060060e017160063232002020e22061092061090020191026110117322320020260190190260e19660e0a0e6100160040040060e32112151022132012,0x1261151191261e2521218151e4541181212e01251e028113113b01e226262c526264fd2e3264ba169262526282c526262a2a16261a21c22612162162e6121411,0x43223274216413822182167621161612e1123227211621192161171e321192161011741160117322121021261191191261e1b21e03113223212712e0161201fd,0x2e421be121fd0bf1216119216119112192612e26a262a2aa2162612192613223200226191926100101172e26292926122322321226622022126120fd2e522abe,0x16226fd2e61a2619261916b2119116017171717101161915161b260196616161a6a061a1aa116161050b40e261919061001a00a66151966166106610011a1616,0x1a23c226323232626262a2262262e23234334264cf4ba26322326424646263b5352632232362636e032682a26262a2a66266a2262623232262626262a26263fd,0x2e7263ba263526352652a26262a2a36263a23c22632352632262262e236263b033b032232662b766b7322323b02b036b0632262623232262b721123b13031131,0x12032326319319326223633113a3e268343363e2603e01931931221b732e0a83268326262a2a2619261926192615262526282a26262a16621926121212e61621,0x601170228200210017221210211fd0bf6fd2e616162e11626822062161b41e231bb1e3b41e051b4fd2e8411b411311b41e33131a1fd2e91e061e0fd2ea1e0611,0x91191163113b811fd2eb1e291e06151e03131b41a1e361191191161b413101e5b41b4fd0c0011b41e33113a11011313933613e0b1b13e00303e2b73113e1fd2e,0xc3a1b131336319319336b13e003b133b13b13b13e5833053e01913363b73113e2fd2edfd2ee33a613b1fd2ef33163363193193363e0b1b13e0b13b13e3b1343b,0x133b13b13b13e1b13e2833b153b46b3600b7109b70616060e0b4b46ab4ae0660b4065151667b4763b73b768b466b4a0a06166b46fd2f016b76019b4190b76e0b,0x7f331916b76aa51153b7b73b4616610b76f33190196b76f336b36006060e0fd2e8fd0c0ab46a660f3306e07474b7b74846ab7b20a0b7fd2f166b766d9b76b76a,0xb76e09b766b5b7665b76b75b76b7b1b7a66b766ab7ab76b76b7ab766c2c2b76e0b76b76b7b7b1b76b7b766b766b76b7e06b4e1b1b1b7b7b1b16e1b76e1b7b1b7,0xb7b16e1b76e1b76b76b7e366b71e091e0615151e03151a1e36115119116151e03151e45411b11e0351e251e1b13113811b11e0613101e8bbfd0bf11b401161a1,0xe73113311361a1101e361191191161e06161a16164fd2f2164ba1691635163b11c566166a1a16161a41c2b761e0611631b1361b716b761e24114344346461641,0x3b1131b16161e061613b73b71b73116613319133638383113e1b71631336218319236363e002023e00336363e4a6332322383203b12243c2b763e36366be3663,0xa336b13636b73b73b73b734334364cf4ba3634434646464b7363b535363e16363b736e033693a66366a3ab7636b7a3b73b73b7636b7b766b726262a26263fd2f,0x3263ba263526352652a26262a2a36263a23c226323232262262e2323b033b032232662b766b7322323b02b036b0632e1326362262b706b760ae0060fd2f4060b,0xa0c57b5067506b7506b7b10660a06060a06c2b76076b77b7e1a060a60b7b700fd2eb070b70b10600fd2f10e27b77b17600fd0727076760a600b1a0b7b70e0606,0x1e0b2141e3613131f031b81e2b41e2911b5b41e051b4fd2f511311b4113131fd0ba1fd2f61e244242541514e4343e0b44e4b21414b5454544cf24254e0b2125,0x42514b524c02b74fd2f74e05445451541311334331b5133b233531531b533b23e1fd2f8fd2f933b8b21fd2fa313e04fd2013e143e043e043b443e2b43b433c33,0xe0fd06f383fd2fb3b13fd2fc3fd2fd3b4e0f58b4b4fd202b46b46b4515107b20c9b97e0b9b4c0b44b847b9b8e07b4b9700b2fd2fe005b2b2151b4b5fd2ffb2fd,0x30088b4b2ab20b40fd301ab2e010b250c51ac50b4fd30203535441b4fd30317c9c97b4c9c9b4f1cb4f1cb4b877b8b477b47b4f1c7c9b2b97b2c97c9fd30477b2,0x7b2775b27757fd30577fd3067b27fd307c9c0c9b8b2a77fd308b8ab2e1775b8a7c9fd309fd30afd30b7b877b8fd30c77c07c0fd30d77b2b97e54b9b94fd03db9,0x4b2544ba454b8b84e17b9b247477447fd03d44fd2f54c0fd03d4b877b87fd2e8fd03d74b2ba4b24e0fd30e74b27b2474fd30f7b24e2b8a474a74fd310fd311fd,0x312447fd3134b8b24c047e2b4b4696951510cd0cde0b4b94141e000b4fd31400f02b450b21510b5fd315b1b1b4a00ab40beb4b4f02fd3160b20b21b4b55cd510,0xa3535b8b4b8fd317441e2b545145ba1b515115b5b93b2b215fd3181b5511fd3191b5141f595fd203115115131315151e245534434fd2fefd3044fd30eb21fd31,0x4413b5153b551b281b51811b51fd31a1353515311fd31bb2101fa3f09fd2041e23131b8101e64b8b8340300b20b200b2b811b50b810013131b8b2a10b51c51b2,0xb8b211b51c511b51fd31c1303b83b211b531c0310b2b21001e0b51b2141f2ffd05dfd2051161916193131b21fd05d1e64b2b234434fd2fffd3064fd30fb21f02,0x414bab511b54b53fd31d1b13b11b5b2a1b5b5fd31e1a1b5a1b51b5f02fd31f1a1b5b5be1b51b5b51a3fd3203b21f02fd32131f023fd32211b531b2f18b2b21b2,0xb51b51b5fd323b5fd3241b2b234313fd32533bb13e11143e14434343fd307433b21313b53e0113b53f113f11335113fd3263b81fd3273113b5313b5c03fd3283,0xf043fd3293fd32a31143f755fd2063e3639fd32bc236fd32cbb3933fd29033fd2cd5353535343343ba4b2453534cf43c34fd3004c04fd3154f04353b5353b533,0xb533b5535353fd31d5f1133b5b53afd32dfd32e3fd32fc0a3afd330fd3313fd332f04a35fd3333fd33453f04535f04c0fd335c0f0421f8725121212e26252625,0x2e2121411432234f01528421b14135221515521b0211b11512552e112322a25282c51a251b12a282131134343e01b5133b233cf11535313513423231143e0434,0x3c043e0113b53535312513b523c02b73fd3363531126252526253b2253ba25355b9253552552a28252a2a3b1253a23fa425323232252252e2323433432523fd0,0x6f28424b14b73525235523b02b03b1b0532252823b12325282b701f76b4fd2071e23131b8101161916191e1011434030e2b8b81001313171011b2b511b51b213,0x3b83cf151b5351c0310b2b510011a1b51fd3371a511574b2b2755405b2101b55b8b8a35531e0fd338fd3391fd11efd208f25b5f25fd2f6110707e0b47fd3087,0xb200b2b510b501b5b2fd328b5c0b5b810b51b8b20b5fd33a0fd33bb21106fd33c909f2560b20b20c50a0c57b20b27a0fd32fc0505fd33dfd33e0b5b20a0fd33f,0xfd3400a0f1ef77f25fd20907b2b27f25c0f25fd2ceb80fd2e00b8b20fd2e9f2500b2070c00fd2fb00fd30100b20e17b27b270b207b207fd31e7b20b80fd3410,0xb8b20c0fd34200b20e0f93]) c l7 n7
  have l8_3:=lSF2 rd8_3 1231 rx7 (dH rP 5491 43 [0x41fa5f9bfd20a1e23131f9b1f9b1e361916194c411b5434434b4fd3094fd310cd1b4414f36b53dd131b5cd1b5cddd1e0b51dd11b5b53fd3433cd1f02313cfb5c,0xf151b535b5fd3441f18cd1cdab5b21b51c5b5fd345b5fd3461f0fb51e14151e0b21e0b51e0a3151b81fd3391e1fd20b1e3ba1e0da1fd30afd311b41e0baf0f11,0xf0f11b511fd3291fd3361da1fd33a1e1b511b516191916baba1b2da51a1f0f5b21b51bab51afd347fd33215fd34851fd349daa1fd34afd34bfd3401a1b5b5ba1,0xfd121f45fd20c1e2f451f451da1f451e0fd2ea11f02daba11badabafd2f7bafd2fcdafd302fd30bbafd312da1f02fd316ba1f02daf0f1da1fd31ada1fd31cdaf,0xf1e0b5f02fd31f1f0f1b5dafd34cfd34dda1f02f0211f18da1fd1225252551510b00b0e04747fd313454b400550055b21515b5fd3205fd32a5fd33325255b22,0x80fd33b0fd3412fd34e5fd34f12552515b50fd343fd34c03b835e1fd3503351f0255fd351fd35213113343433b2131b53e0fd32f21831b52383e051c03134232,0x303e043743e203b233fd33423283230203fd34d3e1b8c03fa6525251151515b0cbb0e05fd2fdc0c0454b45cb55c053f02fd3215355b21515b552252c0c02af02,0xf02afd3535fd35412552515b55c03131e0b855c03e0113343433b2131b53e0fd33231b131b533b1113fd3553b835343e11143e04343fd30d43e2f633f023e1a3,0xfd3423a3f023fd35031331c0c0fa7fd20d696951510707e24b44b400b2fd31b00f18b2510b550b21fd33588fd0c3bf00bf0f18f180f18bfa10b5fd3390fd3401,0xbfa3535b81b81e0b8b8c69c6bbd99b89b59c29c29b89c29e2b8b5b5b8bab9bab9b8b9bab89b9ba9b8b5b8b5b8e19b5fd356b8c69b8fd357fd358b89fd359fd35,0xa99fd35bb8923b925323232e262526252e232343343ba22533b225253c328424b14b73252353525253523b02b03b1b0532552e13253b122a25282a3a253b12a2,0x82b743b95b93e363936393e15353535343b934f0135454b23c33ba44ba34b44b44b44b4353b5353b533b533b5535353fd35c5f0133b5b53afd35dfd35e3fd35f,0xc0a3afd360fd3613fd362f35a353535fd3633fd3645c0fd365c0f350b4b9b4b907b2b27f1cb4f1cb4a00ab460906b490b4f1c00b2b907b20b40b40b200ba00b2,0xb20c50a0e17b27b270b207b27a0b20c57b207fd3667b20a00afd367fd368050fd35fc050c0fd36900b2b50b20e0fd09e0a0fd36a0fd36b0a01b9b4b91e2fd04,0x11fd0411a101e3619161901b91cddd0b40b400fd36c0b901ba00ba11b20be051acd1cd1a101e0b5f12fd36d1dd1b51a1b5fd36e15ddb21b5a00a1f12f1211fd3,0x6fb45b4fd3621510011a0fd36a0a1fd3701b5b50b4b90b4b9c9b9b20b40b40a0e0a0b8b800fd36c0b907c9c97f1cb4f1cb4a00ab400b40b4f1c07c97c9700775,0x5707fd3717b20a00afd37200c00c0fd37300b2ba0e5161b59fd356191b56dc0b2b21b53b11b13fd35c1a0fd3661b50a1a1b5f12fd36d1b51b5a1a1b5b51b51,0xb5b5be01c4e013131a101e6340300fd3710c4010010b51b514c4b5303a1f12fd37431f1231131b200b21ab5110b51b2b2205fd35700250e050225200210b5025,0x12500fd3750e351010e0b00e1d10e150b21010b5003030a0e03301f120e0fd376131b523833fd35f218311330303113e101031233fd3583328303e0223203230,0x3030330300303e00032cb5fd3595525b0b0cb5e0252cb5fd3632c0cb2af12cba15b5525125b45fd377cb5115151b0cb5b05cbc0cb050b43f12fd374535151003,0x131e0a0a03e01b533b133fd36231b131133430311311303a353e0fd35a3e0b1343e2b13e0fd3643fd3693a3f123a3411334343fd37343f63031331c0c0009fd3,0x5b00660e0b2080fd3650e510a00fd36a10b500a00a1010e070e5a101303a0101e000bab99c69b9d9c2bab9baf34bab9d3d3bab9bab99b9ba9f349c29c29c29c2,0x9c29e2f34fd378f34fd379f34fd37af34fd07b9fd37bfd37cf34fd37d9fd37efd37ffd380fd3819fd382fd38399fd384fd385941b95b91e3619161931315151e,0x24ba11b544ba1b2154534434b94c01b9411b5b53f11131b551b55f111e0b51f1113cf15351b5b5a1b5b5fd3861c51a1b51fd3871a353515311fd388c010b9b98,0xb907fd283878e2008860906fd38990fd2ec800b907080fd0780ba00ba00ba0b2050a0e1787c07007750b50c57b507fd38a7fd38b08fd38c00fd38d8fd38ecf05,0xc38a08b300baba0e2a0fd38f0fd3900a0b9b9b1b90b1fd284b1fd07db1e200b30b1b1006fd3919b16090b90fd07d0b1b90c3c30e2ba00ba00ba0be050afd07d,0xb1b1fd392b300b30dbfd393dbfd394fd07ddb0db05fd395b5fd07d50b5b300b10dbb1b1fd39600dbb15c3c30a00fd39700db0a0fd38f0a0fd3980baba23b9253,0x23232e252252e3323e3c354c35c328323b13b73223422323b02b03b1b0532552e13232e24242282b7213fd3782351232453e1223113e2f0128321b1314223033,0x43e4533830303b13e213b533513b5335334533053e20353530313fd37933513e0453e04331b513353e0c0381fd392313443e45335313fd37a33bb13e00fd20e3,0xe20331b5133b83e003033b831b531b533b810313003e00330303e203e1030303313fd37b33bb13e04fd20f3e6433b231b531b533b23e073a13dbfd393331be33,0xba31b531b533fd399033443e003343e1b3303303dbf113e4fd39a3e1fd39bc0c083fd0c53303fd39c533639c4fd37c36c4dc390b13c4b1b1c4fd2103e2b13030,0x3b13e20b1b13c4c73a0fd38a3c40a3a0c4dbfd3943c40c4abe3c43b53b53fd39d4c4b10b13c40e6334303b13b1fd39e30db3fd39f3e0fd3a00db00fd3a10b3fd,0x3a2330fd3a3dbbaf115e105baf11550ba0ba505e200b3dbf11c406ba9bafd37d56babb0905baba55bafd21105e200b30b150055babac70a0fd38b0ba0a0a0db0,0xba0a5ba505baba0e5b300505b10e2233fd37e2363232483e3223e22a33cf33ba32a33238fd38c332a3b33bf343cf03ba34223e3b33e053b3303033250fd37f20,0x5020205530322050b005328030d1200fd3a40e2220e45e00f113030fd3a500303050e03300db0e0fd3a603e3ba23833c323a320832083e403030233fd3802383,0x23208223e3230fd38d332830300223e103e000353355d5fd3a70d550533500330b15025d5fd38125652d525e122b055b0d5532a838d52bfb1b1bf522d544b153,0x3025cbfd38225e02cb25e235322b055b0c35c32882ab1b1acb5c7522c3050cb3b1fd39e535353003030e080503e5ba33b133c333a334b1330b13e4038353e0f,0xd38333b13e14b13e043e3c73b33a33b1fd39633ab143e1b103e1088090fd3846060e080f9253030e0fd388070b30e4fd3970e0a30a00fd38f30ba00a080e5530,0x330350e5533023a00fd3a820a03ba0e1533030530e1280fd385206020208220c0070820020e2220c00fd3a10e080e18b4f5a8868682828b4b40808b484242e0b,0x3b3787b4b04b04b3b3004b4cf242858b34ab2040fd3a9a4b2b220540c32aa08b3044b7b3b3b7b4b169692b12b10b10b1b4b1b3b34b74b7e0cdb1b1b4b1b1b04b,0x400b1b140cf24205a00a40beb14b1fd3aa040be2b154b4c320a2b32b344161515161b2451b545155153515351c5b051b5b0a1a151b51a41fd12ab0511511513,0x131b01b01e241b514534434b4481b441315351b051b01811b51513b03b01b0311b381442425416124254e2343e04e2224e0b212b142b114b524524b74554e225,0x5424242474a154144fd3ab21541b52452e04842b34fd3acb042b1fab2b142e262926292e2b72b7242b14c4b12b14b14c7b12b3424b14b74e12b1b12e1422b1fd,0x3ad4b12242422a2b12b32a4a2b14b12a4fd3ae2b14b52b122bc22b72b342b3fd3af5e0b0e25b05b0e25b05b05b05b05b05e0b1b05f5bb055b0e26b05b06b05b0,0x5b05b0b7b0b75ba5b05e1c75bcb3b3bcb7b1b1b7b05e0b05b0b7b05b7b1b05ab055b3b0ab7ab05b7b1b0ab7bcbcb725f792552b02b02252252e2b72b72e1b055,0xb05c352882b7b1b1b75ba5225e0b022b025b02b055b1fd3adb05b75b022b0225282b75a2b752a255be2252a282b72e1b7b154b74b74ba4e0b14e2b1b14b74b7b,0x7554b1f3eb7b14b74454b79b749b78b78b7e14e2c7b14b3484b14b74e15454b74b15b144b7b14b3b74ab74b7ab78bc88b725f7a2502b02b02e662526252b7200,0x50b002252800d120fd3b050e1b022b02002b055b2252c5b055fd3b107b1b0502e255025b7b12285202005abe2505b1fd3b22a262828260b2280c32a0c5280b52,0x52825252a2550a280b32a28f5c28024272e68200404022420fd3a90280e14224200204b37b302252250284b32202025f302552b02b02e6b72b726252625b055b,0x52252882b7b1b1b75c75b022b025b02b05b1b05b7b052525b052e1b72b72255282b72a252a28b7b1546b7949b764ba4b14c34a454b14b5454b145454a4ab7b1,0x4b3b7ab7554b1fd132b7b14b74454b7b74b78b78b7e14e6b3484b1fd3aa4b7b14e15454b74b15b144b74b74b754b75b78bc88b759c65d995e685859595b9ba5b,0xa55c38b9ba89b9ba95e2c0585fd3b3fd3b45fd3b59858595b158b38941b9b05115151515161516153131b01b01e2451b51b545451b21b54534434c0481b94115,0x535153515b051b5b0518151b5151b135153515b0a1b5b051c51a1b5151a3b03b01b0311b3815b9b95b9ba5e68585b15b15b5b55ba55c38b9ba8b1b9bab15e2b5,0x585b5fd3b65fd3b7b18585b15b158b38b125b9254242b02e262526252e2b72b74e2ba525454c3528424b14b742244525254524b02b04b1b0542552e14254b122,0xa25282a4a254b12a282b728b928025272e6628262828200c00702282800ba2280b20ba2a0e172252002250b50c52807b37b302252252a252825028225528020b,0x12a0b3280a0b1b9b7b10b75b75b7e20080b7b7006b79b76090b9050b7b10b1c30e2b100ba00b10be0ba0a5b7b7550080b1b15b1005b1b5b1fd3b655b1b20b180,0xb70b75b7050ab75b7b1050800800a0b30a0b1055441fd3b3146bb3324b141b521b144b24e074a1b14124541b521544fd3b84424252425040434430404422420,0x2404550e02244fd3b9242452e0480204fd3bab04262b19fd3b4292b16dc0b1c42b1b12a2b32b12a2a0b12b10a2b14b1b5fd3b62b14b1fd3bbfd3bc2b1c42b10,0x2e6b720242b10b12b14d2d220020e24042e10224224fd3bd242b12202202b3020fd3be5e005b055fd3bfb055b205b0e105b00b0e2005e0b106b055fd3b505b05,0x6bb05bab0550a0b3050a0a0b1050a05bab050b0e20050b7b0005b055f0d50e5500b00b0b70e241f7b5fd2131e0b511f011619161931315151e241b514f014515,0x1b24f0134434b44b41b4411b5b53f01131b55151e0b51f0113f0115351b5b4a1b5b4fd3c01c51a1b51fd3c11a353515311fd3c2c010f1ffd1348fd21407fd285,0x878e2f060fd2e10f068fd06c860906fd3c390fd2ed800fd2f807080c30d10fd3c40d10fd3c50a050b20fd3b00e1787c07f140fd3c60f147fd07f750b50c57b50,0x7fd3c77fd3c808fd3c90fd3ca0fd3cb8fd3ccfd3cdb9050ba8a08fd3ceb3fd3cf00c3c30ce0fd3d00fd3d10ce0a0fd3d20fd3d30af06f20fadf06fd215d1f06f,0xd286f06f14f06fd296f06fd2cff06fd3d4f06fd3d5cefd2eef06ced1fd2f9d1f14d1cfc3c3d1fd3d6d1fd3d7cefd3d8d1cef14fd3d9f14fd3daf14fd3dbf14fd,0x3dccefd3ddfd3def14fd3dfcefd3e0fd3cad1fd3cccefd3e1fd3e2fd3e3fd3e4cecefd3e5fd3e6ce6f28fbb6fcfd5a66a6b26b86868a66aab2b2ab8b2b2b8d58,0x8c3abdd5aab8ab8a8a8ae1b888b2ab2bdb8b2aa8b3a]) c l7 n7
  have l8_4:=lSF2 rd8_4 1231 rx7 (dH rP 5365 89 [0xb1f29faeb1fd217cbb1fd287b1f47b1e2fd2e2b1b3b1b1fd2efb1b1c7b16fd3e79b16fd3e89cbfd2facbf47cbb1b1c3b3fd3e9cbb3b1c7fd3eacbb1c7b1ab15c,0xbbac7c7f47b1b1fd3ebb3fd3ecf47b3b1c7fd3edc7fd3eec7c7b1c7f475fd3efb5f475fd3f0b5b3b1b3b1b1c7b1b1fd3f1b1c7c7b15cbbab1ab1b3b3b1b3afd3,0xf2fd3d2b3afd3f3fd3f4c3e06b4b46887b4b4700ab40fd3c40b4ab23aa50530c3b4b2b20fd3e9b408b48b4fd2185353b4b408084848e0b4b95353fd3f5b43b4c,0x3535b4f27fd3f6fd3f744b1b4fd3f8b132ab40fd3b030c352a2882e0b8b4b4b8002b40fd3c5082a0b3b3053358b45335305fd078503c3448b38b12b428802024,0x848b3b38b36996b1b1cdb4b4cd00ab40fd3d80b4abd0b4c7fd3eab4b40be30a5b153b4c3b40beb1b4b1b4fd21953530b10b1b4b94b14b1e0c7b45353c3c730c3,0x5350fd08f8b48fd3f9442112e03113e2f11238fd3d933281b131232453e224243343e453e05538383b13b1313b533513b53353e34533453e2535353531133433,0x1b513353e1c0fd3da338b21fd3eb313e0453e043343e2533535533113343113e20fd3c633ab833b831b531b533b81fd3ec313e04fd21f3e2433034334383e2c0,0x3e1c0353b13c0331133433b231b531b533b23e17fd3dd33ab213c7fd3ed331be33c331b531b533fd3fa3e04fd2203e54334334343343e1b33f0133b13c7f013e,0x1c7fd3fb3e3c0c083fd0c633fd3fc3fd3fd53363939364b1b13c4c43af48f48fd3c7fd3de3f48b3f48abd3ac7f48c7fd3ee3c7b1c7abe3f483b53b53fd3fe4b1,0x3fd13cb1b1fd21afd2213e2b13b13b13b13e3c44b14d2d24fd3f54b34c74b143343b13b13b1fd3ffc7fd4003c7b1c73e1b1c7b3b3fd401b1b3fd40233fd403fd,0x404c7c7f0155b4f0155f0df015e2b45b45e2c05b3c7f01c756b49f0d9565e0bae0f0dafd0c7fd0c7fd3c8fd3dff0dfd0c7b3fd0c7ab2b1ac7c7f0dc7b1a55b4f,0xb055fd21bfd222b45e2b45b35b15b1baba5e0f0d5b3b4bab3b1b4bab1b35b35b15c7b1c75b1b3b3b12332e03e22a33b933c332a33238fd3c9332a3b33bf23248,0x3e243c343b9332423e4b33e053b33b13833832552e0b055b0002fd0780fd3ca0828fd0785fd3a70b1b102f7d25e035302024e054b455f013535fd405b153835e,0x1b1335b1c755b1fd406533c323833ba23a3e224832483e4538382332e03e3230fd3cb33283b3302324832023b33e08835f27fd3a453354b4545335e0335b15b1,0x2552e0b055b0d552f278fd3cc882abfb1b1bf2f7e255d52524455b1535385b12552e0b055b0c352c38fd3e18828ab1b1ac35db2fbc25e4353c352552454b45e1,0x3b1fd3ff53535385853b13b1fd4075e08558335c39c395e2c3c358c3c3fd3cefd3e2c3c38c3b1ac3c3b1ac3c3db55f23fb155fd21cfd223cb5e28585b15b15e2,0xfd2fdcb58fd3f6cb8b1c3cbb1c3c355d2c75c0585c7fd3fbc7fd4005c7b1c75e18b38b18558b1c7fd40733c333b133ba33a3e34b1334b13e4b138353e243e5b3,0xfd3e333ab333b1fd3f133ab13e04b13e243b143e3b13b13b133b1fd4073b18833b1c7be3ba3a3e2ba4b134b1ba3e2b13b1b1fd407c33393934b1b13e2fd0c8fd,0xc8fd3cffd3e43fd0c8b3fd0c83ac7fd0c83b1c7a4b13fd142b1b1fd21dfd2243e2b13b13b13b1343344fd3f74b34c74b1b33fd0c93b13c7e03b1c7b3b3fd408,0xb16996887fd3c2fd0c3700bffd0c30fd3d00b3bfa0b3b303bfafd0c30fd3d230c3b3bfa8fd1438fd21ef94535308084b44b3e05353b3b335358b18b1e08823a0,0xfd083fd40928a03c353354b484533535538e0b32882e07c0c07002fd0830fd3d1082a0b3b302f7f2880202c0b3fd401b3b38e0b3fd4088e0b125b9254242b02e,0x262526252e2b72a4e2ba22544ba25254c328424b14a42244525254524b02b04b1b0542aa2a2e0a4254b122a25282a4a254b12a2a2a262828263ba253c3283528,0x3b2252aa2a2852828ab23a283b32a23b928323232e632343343ba228328424b34a32232382a3b3b8b332a28228a3283b322a2a22828228d128024282e662008d,0x1248248282e0828820200404022402820d10e1422488224804b3b8b302aa0284b3208208200770060f150109b40e070e660071017007003038fd40a0080e1f9c,0x610010e4b2a07b4b47b488f03a00a6e00f03b40b4b400610960f15b4e06b46e0b4fd40bb41b41fd40cb43838f33b41b4fd40d10b40f3f60fd226060090b460,0xb4070b30b40e1b90e4b90e0cd00b40e0b470fd40e00b108b40e2b20e1fd40f00be0e0fd4100e0b200bd00a00a007b4676b36b4a00a600b406600b4607b37fd4,0x117007700707bd7bd00b4fd30970fd412a00afd41300b30b3b300b3b400bdb90e2abd00a0fd4140bda00fd4150a0b2beb200a0a0bdb90b9b906b90b9fd4160b9,0x70b30b90a0e0a0aa0b9bd7fd288676b36fd2d0a00a600fd40b06607b37fd4177007700707bd7bd0a00afd41800b30b3b300baba0e2a0e0af40868682121c9c90,0x80b44242e0b3b37878b28b01b01b3b3773232a00a8fd419fd41a20580fd41b28508b30441b3b316b4b460b4b408877a00a1fd41cb5b00510b5b0c050c0fd41d0,0xf31fd22788b01b01fd2fec9fd304c9b24848e0fd411fd4177878e0b0b251b01fd41eb5fd41fb23b03b0441fd420fd421100b4101600b470e6b80070b2010b570,0xe0303c0fd4220080e1fd30100c510010e167b4770b277aa0e0fd41c7877007e050770b4e07b4171b47fd305774747a7e1fd41e00710b570b277373c044177116,0x1919161b24b21c5451b5b21b535153fd4231c57b21b27a1a1fd4241b51a41fb3b4fd2281e0b511b23131a171e241b514b23443474a1b4413b2131b571b27b21e,0xb51b21373a1c0311771fb4fd2297fd2896761717b4670fd2ff7fd30607fd37174747a7e00b47fd30907b977b37fd41f7007e0b210b570b217b57077b20e0373,0x5c0778fd41d7447e1b20707fd42571be7e0fd426177fd42701b571b507fd428770f2bf5d6fd22a06b36fd2d1a00a660906fd40c906607fd429670b30fd3f50c4,0xa0c40a0aa00bd0bd00fd42afd42b0fd42c7a00afd42dfd42e0b10f48b3b10b3fd42fb30bd7b3fd43070c4c40b200b207bd070fd4310bdabe0bd0fd432bdfd433,0xa7fd4340b57b50fd4357b2b27b2760b2b270b27b37b27007750b2057b27b2bd0b4f816fd22b06b36b4a00a660906b4906600b30b40b2a0ba0a0aa00bd0bd0a0,0xafd436fd437050fd0c7b350b3b300b2ba0e2a0bd0bd0a0020286008700202e000b90e1fd43800b000770b20070fd4390080e080fd43a20205a0e2d10e1b9025,0x2500c30e3bd0e0fd43b008060208020807070a0030ba20530c32080e32323700202e00073030e18030fd43c232080e7f82fd22c6b46b4e08383fd30cfd3720b,0x20ab4b44848e0fd413fd4187fd43d7fd41cc03c03fd42dfd43600a00a8850fd43efd43f0e080fd44030c3844b3fd441fd442b343fb58fd22d3e3639363933fd2,0xb633fd2d28383838343343ba4b2453a34cf43c34fd443484fd40e4b3353b5353b53e183c03b33fd42ec0fd43733c3c33afd38eb93ba8a3afd444fd4453fd446b,0x3a38fd43a3fd43c838388b38b30020286008700202e000fd43800b000770b20070fd4470080fd440020580e2d100fd3a900c30e3bd0e0fd44800b40600807070,0xfd44300fd3c40050e3830370e673030030c3080f270e568860b2a07c08700a00a8fd443cf0b380fb68e02828c0c08b482d52e0b3b3b0c0b0c0b3b300820580f2,0x78d5d5b7b3b3b726252526255b22a5ba25b0525b052552a28252a2ab7b125b7a25f832552b02b02252252e2b72b7b055b052525f2728e0d52b7b1b1b7b022b02,0x5b02b05b1b05b7225282b72b72282b7f848e028286868c0c08fd3f682cb2e0b3b3080b4b0c0b0c0c0b3fd42fb3b3787c000820580c328080e08cba8b20a08fd4,0x49ab3b3afd44a8fd44b02582508fd44cb386b3b460b3b407b3fd41d700a00a3fd43ffd446b70b130c3b7b3b188f5efd22eb3fd2d3b73b73fd30dfd373b3fd3f7,0x4a4ae0b3b35353b3b3003b70b130fd0c8b708804488b3ab1b3fd44db3fd44ea00600b4600b470e8a7007007007fd44100b3fd44f0080e1fd40f00bd00fd4500e,0xa0e0b4f416fd22f07b4676b36b4a00a0660660906b490b4070b30b40e6aa7b37fd420700707bd7bd0750b50c57b5a00a0b3b30fd451cf050c3b350e2bdfd452,0xbdfd45060b40e0bd0e0a07070fd43f080e4a0e1600fd40db4070e6fd41500700770fd43200fd44200b30fd44d0e4fd45000bd6609fd4539060ba0b20a0a750b,0x57b505fd454fd44605b350fd4550a0bd0ba0a0fd450bd0f66fb76fd23007fd28a676b36fd2d4a00a06fd2f060bd0fd303070b30fd3f80e3fd41000bd7b37fd42,0x1700707fd426bdfd4337bd0bda00a0bdb3b3fd44e0e0bd00bdba9c6b9d9b6b89c29c29c29b69c2b6b699b6b8b9bab8bab9bab9b6b9bab6b6b9bab6b8fd456b8f,0xd457b6b8b8b6b6fd458fd459b8fd45ab6b6fd45bfd45cb6b6fd45dfd45eb6e241b9f09b91e361916193131b8171e24b211b544b21b21c5453443474b81b9411b,0x2b53b2131b571b27b21e0b51b213fd45f15351b57a1b27b21c51a1b51fd4601a373b81c031177125b9254242b02e262526252e2b72b74e2ba22544b2252a4c32,0x8424b14b74252454525254524b02b04b1b0542552252824254b122a25282a4a254b12a282b743b98b93e363936393e18383838343343a454b23c33ba44ba34b9,0x484b94b3353b5353b533fd46133fd46283c03b33fd463c0fd46433baba3afd3cdfd3e0cfcf3c38fd465a3afd466fd4673fd468b3a38fd469fd46a3fd46b8fd46,0x538fd46c3fd46d88b38b30b4b96b907b2676868a00a660906b4906600b2b20b27080b40b2a0ba0a0aa00bd0bd0787b27007750b20c57b207bd7b20a00afd443c,0xf050c38508b300b2ba0e2a0bd0bd0a0b9b96b907fd28b676b36fd2d5a00a066006fd46e966090b9070b30b90e2ba00ba00b20be0a0a7b37fd46f700707fd470b,0xdfd4717bd0bd057b5750b5a00a0bdb3b3fd47200fd473b35fd474fd4680500bd00bd0a0bd0a0bd0baba0b9b906b907070b30b90b9bd0a0e0a0aa7fd28c676b36,0xfd2d6a00a06600fd475607b37fd476700707bd7bd00fd477fd31070fd478a0fd4790abd0b3b300b3fd47a0e3a00a00baba241fd45614252241143425243fd461,0x4ba42502544fd47b481b3414464484404042442b34e5b34e1a00404b3001b544504541b5441fd45714b054e11b514453445443fd4624b21fd46f414c0460440,0x4e30fd47c04ab20c0404484e0fd30e4e28fd4764e2844b24e11fd458146bb4404b241b501b544b2344347147fd470441be04ba41b501b544fd47d44744774470,0x44fd30f04c44e1774044fd31004ba4e270044047b20e04e57e04b20404fd47e7406c4c49fd459096c46dc0aa0c44b10b14fd4630c4bd0a0c4bdfd4710c40c4ab,0xe0c44b50b54fd47f0c4c46c404b364a00a0660744704040a0c40c4a00bd0c4004fd4800c4440fd4810abd0b3fd48240bd4e10b200b207bd040fd4837b2b2057b,0x2750b27b2760b2b270b27b37b270077b2c406baba9fd45a096ba6bb0aa0bab3505bafd4640bab20a0bd0ba0a0baba6ba06b36fd2d7a00a06600b30ba0a0ba0b2,0xa00bd0ba0a0fd4840ab20b3b30e2208fd45b002522070b00025208fd46a0e1ba02502500cf0e3b000860087002800200ba0e1fd48500b000470b20040fd48600,0x400b00b2a0e8bd0e0fd48700d1d10b0d108804040d14d104d1fd4690d10d100d1fd3cacf0e2d1d1b0d10b044b04b0b04b000b00b7b0004fd3130d1404040d10d,0x100d1fd48800fd4790d104e1b0fd489004fd48a04fd481b0fd4840b0b2b20b0fd48b4fd48c00fd48d00fd48e0]) c l7 n7
  have l8_5:=lSF2 rd8_5 1231 rx7 (dH rP 5390 117 [0x3ba02802503c3203fd45c30282203343028203fd46b0e48060208020804040400d10e34020020e340e0b2d5b24d5d54b0d54aa4e2d54e0fd4654d54ab0e14b2,0xd5b0b24b044b0b0b2d1b0ab0a4d5d5b0d54b044b04b0b04b0b7b0a44b24b24e3d5bd4d5a4e1b04bdb0b244b04b02cb8fd45d882522b0c0cbb088252cb8fd46cc,0xb8ab3b3a08ba825025cb8fd48fcb8e06868c0cb8cb2cb82b3b3080cb4b3fd482b347474b00fd48b0b04040e0a0a04430ba44b134fd46840b14b34604404e1004,0x40fd49004ab248443fd45e34b7b14e0334344b1443fd46d4b344b3fd47244ab144b34e5ab344b340fd48c0404408825fb82502b02b02e262526252e2b720050b,0x2525fd0780ba25250fd3b02800d120e1b05225b0b055b22525b055fd0ca200205b1b0502aa2a2e0a025b7b122a25282a0a250b12a20202628262823fd15928,0x323232e63233ba283c32535283b2252aa2a25282a3a283b32a033432823c320020e13b82283230203b3b8b332a2e0a3283b3220209b49f030e160f13610900b4,0xfd47591b41e06e099b41b41cd99b43b13b1fd49199b16b46fd492a9bd0a09fd4939b499f166e0090e2b40cd0b10f030e760e210960f130e0101e00e01b413b13,0xe4fbdb1696921210b10b4b3b34141e0cdb1e0ddb1e0b01b01b1b13232a00a0b1b10b10fd4942b15b1b4fd4952052b32b34469960b4b40b1b1cdcda00a0f07f0,0x7010b5b0b451b4b5b005f86fd231b1b1b01b01fd314ddfd411fd4764141e0cdb1cdb1b3b3f07ddb01fd496b5b0dd513b03b08fd4208fd4974400600901610e61,0x1e0cd0e0a0e110b570b81cd00b13530eab810b500b810b500b4b4f9b1f9b1696900b4fd4774141e0b4b4f1ab4fd49600f02b4cd0ddcd10b5003b43fd498fd49,0x9b4fd49ab1b4b1b4fd49bcdb4cdfd49cab4bd0a0b4fd49d44f02b4fd316cdcd509060e2b40b10b40e750e01b410e2101e00e010b5cd0dd3b430e4161919161b2,0xbe1a051b5b51b535153fd49e1c50fd49f1b50a1a1dd1b51a01fd161b4fd2321e23131a101e201b514dd340300fd4120fd478010013131a101e0b51dd1303a1f,0x123110010060092b120e2fd4790e7cd0dd00fd4a00fd4a10e0fd343b00b10e0a0e12b12002080200fd4a200be0e0fd4a30e0fd4a420500fd4a52050e09060e2b,0x30b30a0e330fd4a620830c32080023230e837300b10e032322020e390fd4a760f13003b130ecfd4a8cd0f10f100e03f1030b40e7500b10fd4a930c30e53fd162,0xb1fd2333e3639fd4aac236fd4abbb393e1b130303b1303343ba0be053a34cf03c30e5353b5353b53f1033f103b330303dbf10db33c3c33a0fd4ac3fd4a60a3a0,0xdb3ba0a303b13b1db3db0e2b4b12b12b16969b3b3b1b7b4b7e0b4b1c7b1b1b0b4b0b4cdb1b1b4b10fd4a9b1205002b32b3a0a0b1b4b1b1fd3aab4b1c36996b1e,0xcdb4b4cd00ab40fd4ad0b4abdb4c7fd3eab1b15b4b4b13b13b4fd47a4b14b1e0c7b4b43b4330c3b1b10fd08fb3b4b3fd4ae4409060e3fd4affd4b000cddd0b1,0xe7db002b120e8b4b10e0fd498b00e1205b10fd08f2020e026252526250be2a0ba25b055fd4b125b055b22552a28252a2a0b1250a25fd1632502b02b02e6b720,0x50b002525fd08f20020e1b05225b0200205b1b0502e1025b7b122020e1b46060090e7a0e0b470cd00b40b3b40fd4b200b100bd0e0fd4520e3fd41000a090600,0xbd0e0a00fd4b30cd0b10fd4b40e5a00f0300fd49260e0fd4140e5b40e1fd49c700bd0b3fd4ae0e3fd45200bd0e06fd4b5909660b20be0a0a0c57b50b5750fd4a,0x6b3505fd4b6fd4b70fd452bd0a0bd0ba0a0f17fd1646fd23407fd28d676b36fd2d8abd00fd0cca06600fd317070b30fd3f900fd40f00bd0e17b37fd4977bd00f,0xd090707bd7bd0a0fd4a20abd0b3b30e0bd0bd0ba9c6b9d9b6fd0919c29c29c29b69c2b6b699b6bab9bafd091bab9bab9b6b9bab6b6bebab6fd091fd4b8fd091f,0xd4b9b6fd4bafd091b6b6bee1b6b6fd4bbfd4bcb6b6bebeb6e241b9f09b91e361916193131da1f091e24ba11b544ba1b21a4534434b9fd4164b9da1b9411b5b53,0xf0f131b5da1b5c5c51e0b51f0f13fd4bd15351b5daa1b5b5fd4be1c51a1b51f0f1a3fd4bf3da1f02311f18da125b9254242b02e262526252e2b72b74e2ba2254,0x4ba252a4c328424b14b742244525254524b02b04b1b0542552e14254b122a25282a4a254b12a282b743b9b1b93e363936393e1b13b13b13b1343343a454ba3c3,0x3ba44ba34b94b34c74b1353b5353b53e1b33fd0cd3b13c7e033baba3afd4c0fd4c13fd4c2b3a3ac7c73c3b1a3b13b13b1c73c7b1b1b3b3b10b9b96b907fd28e6,0x76b36fd2d9a00a660906fd4c3906600b9070b30b90ba00ba00ba0b20a0a0e17b37fd4c47bd00c57750b50c57b507bd7bd0abd00fd4c5afd4c6fd4c7050fd4c2b,0x350b3b300baba00bd0bd00a0bd0bd0a241fd4b81425114114322304ba42502544fd4c82b3424b14464490404b3414414e4b144a00404b1001b544504541b5441,0xfd4b914b0511441b5144534434fd4c4484dd494604404e200a0f074044b14e0fd417414414e1b344f07001fd4ba106bb11001b5104b834030e3b801b501b500b,0x80e160090e5100140e040e040040e320b1fd4bb00250e0fd4bf0b0022b1200200ba02502500fd4c90e160090e1d10e5da0f0f0040fd4ca0040e0a0e4be0e0fd4,0xcb003ba02802803fd4c2203fd4bc30280e03343223200fd4c500280e09060e2404040ef0040e0214fd4cc2451242455445224114322344f0128421b141e02242,0x50254e5544800404b102112e04114322344ba248214b11242455445112244254254e3fd4cd45448484b14b145649b4946455454b54b5454c345454ba8a4fd4ce,0xb4fd41b4ab1a4fd4cfb4fd4954a45b4fd1a355fd235fd23645445455458585b15b144b54b54e054544b4484b44b14f014e0fd4cd545454fd4d05f01445454545,0x8b38b121121414355155b22b0121151b1121f8a2512e252252e3121322342524fd4cd28421b1412552e11232282e051251b12282121fc22b112e262926292e21,0x21212132234c42b12b14fd4d02b3421b14141142b1b12e11223223b1b521b12b12a2b12b32a1b1a2b11b1b1fd4d12a1b1b5be2b11b1b52a22bc2212b312b3b51,0x5521f8b25121212e6625262521210114322320020ba25250fd4d2100132212102155fd0ca11b11512e2551232285202115abe2515b1fd4d32a262828260ba280,0xfd41b280c5280b22a28252c52a2550a280b32a28fd1a828025272e68200b207022820020e1722520b202807b37b30225225028228020b121f8c25121212e6121,0x262526254114322328421b1414ba25254fd4d435221521b0211b11511552e1123225528212a5b2252c5285fd4d51b1516191916b1ba1b1b1fd4951b11b15b21b,0x11b1b51ab7b115b751a8a1b1bcb31a155b71fd1aab7b11e2b71b71b71b71e25115b1b7b7b18b3b381b1b115b11b71b15151e0b5b1fd4d11b11b18b78b71b75b7,0x1518bc88145fd1abb05446b05b0645b044b04b0b04b05b05b05b054b55445454454e054b44df4b44b445454545454545454ab054c0b0a4ab054fd4d6b0a4e1b0,0x4b04b04fd4d7b0544b04b04b04b0dfc0dfc005fd1adb050b0e6005b060506b0505b0005fd3180b050b0050b200fd47c00ba05050fd4d80e1b0e25050758b0a50,0x50c5b055fd0ca07fd4d9b05055005b0b05050c5b0a0b0500b250b20e0fd0a605abe0505fd4dafd4db0a161919161b50c01b50ba1883b8b80551a1c01b51a01fc,0x35f951e231315101e201b514b234030e11001313178101811b51b21303515311001b01fd1afb051151151b01b01b01b01e36151615b01fd3191b055b0b05dfc0,0xc0df1f07f0711bab05b051fd4dcb015b051b051b01b3115f07fd4dd15151a155155b2155b05b015b055115b05b051a1b3df11ab05b0a1c01b55161919161b54c,0xf1b54ba1b1b13b5f0a1c5b5b5fd4defd4df1b5b3b5ab215541f8e5f9611b111b1131315151e241b514f6334434fd41d4b31f074131b13b115b3151b311b51f07,0x135351553151c0b3b3c01161919161b54fd4d71b54c43b2b21a5fd4d91b55a1a15f07fd4dd1b515abe1a15b11b515b5be41fd1b15fd239131315151e35115134,0x434fd41f4b31f074141b514fd4e035351553153b515135b51b2b3b3b21b38b5fd0ca118b5b515531b533533531a31133434331b11335113b1383b03e24343e25,0x3a335533a53433113443e253355313318869960c0fd0c308877bf00bf0b3b301bfab00510b5b0bfafc4fd23a88b01b01fd31bb24fd4204b37878e0b3b3b0bc51,0xb01bcb33b03b08181e08801fc56fd23b13131a101161916191e534030e2b21b51b50b2100101b514fd4e1303a3b21b11b53b11b3c031c031130b2b21b800b817,0xab211c50b51b8ab21b51b8b2b21a1b8b2b21b51c5a1a1b8b831133430311311303a33b831b131b533b83534113e244343343a3e2b303e2133153883ab133b3c0,0x301f8f6f611e23131a101e3619161901b514b234030e110010ba1b51b50fd4e231317a101a11b51b211aa303a1b3313fd4e3151b5351b800b810b2b5de1b8b81,0xe0f091411911b511a116131317171e361f091e0911b51e3911b57117711731317171e2bb1e03131131771fd4e41171fd4e511414fd4e664bb144744774471104,0xb241b501a44b234434747174144f36041b501b547441b501b54e270044047fd0ce0e04e37e04fd4e70404fd4e87471141144b241b541a44b234437474147144b,0xa4474477447441b541b5474e01b541b54e174744747f364e67e04fd4e94474fd4ea74764979464b5b5454f1ab5be4a4c454c345454cf7a4fd4eb7fd4284a7a4b,0x2754a4b4fd1b5b4fd23d474474b4f424f7877f787b4f4274c44b54c4b54e374f784b4f1a4f1a74f364e0fd4e074fd4e17f36474f1a7f364474f784f1a47e2fc6,0x52527617125270fd320074e074fd4ec0fd343077225200277b212b172b117b5b00b0750e03737a7275727252332e0780207fd4ed71be7e0fd4ee177fd4ef2157,0x1b5275b0b03113343433b221b331b523b33e07127c0321be33fd4f021831b5238342323232303340334322323023037b23e3727c0323232e1383203fd4f17323,0xfd1b8253223522352252252e23232e1453fd3213fd3744532523fd3fb2c04243344225352e135223c0b052235b1b0552e052b2352252c0235fd4f2235252552c,0x32c0fd4f32b822525b25b222535343e213fd4f433bb13e14334344334433433b213b533b113a313b5313b573733737fd0a83e0113737137b2331533537fd4f2,0x3e01b531b537e03fd4f53373fd4f67343fd1b95fd23e33b133b133639fd4f7c236fd4f8bb393e15373735343fd32234fd0a83ba4cf4ba3c33fd39a44fd3b9347,0x4b34f0a47353b5f0abe35b13a33b5b13b13b57b3373b373f0a7f0a33b5b53a7fd4f93fd4f07a3a7fd0a8b2b23575a3735355f0a3f0a757c077c07]) c l7 n7
  have l8_6:=lSF2 rd8_6 1231 rx7 (dH rP 6053 56 [0x3113434323b131b521a33b21173732153275133f0a34232323234334344334312b1213b52372373753e027532321531b52e0383273fd4fab0326252526253fd4,0xfb253ba25355be2a3552552a28252a2a3b1253a23fd1ba25323232e632343343fd39b225327424b1473525235523b02b03b1b0532e13253b12272741fd1bb6fd,0x23f1161b5161b2313171b26b21e361b5161fd4e44b21b51b54b234434b2b24b271bd414fd4e71b51b54fd4e93b21b33b31b57a1b27b21a1b8a1b8b2b21a1aa3b,0x3371b3c031c03fd4f5181b5381b877b817b2b5de1b8b871164fd4fc7407b271b501a77a35731e077b2771b877afd1bcfd2407b567b21717b5670b507474b20b5,0x77b37b577de10b570de17b57077b20e0373b2c077b3b5771b27e0b2177b201b571b27706fd4fd909660ba0fd4fe0fd4280ba0c57bdb2be0a7aa0fd4f0b3505f,0xd4fffd5000b5b20a0b2e00c50b8a0f54fd1bd6fd24107b2676b36fd2daab20fd2e40ccab206600b2fd32307b20b30fd3fc0b20fd4250fd47e0b20e17b37b27b2,0xade0b20b27b2a07bd7b20ab20fd4ed0fd4f1ab20b3b300b8b2b20bd0b8b20ca711cc4fd501747de1b51ca7de3fd5027317de71b27b2e041fd1beccfd24211cc1,0xb51b51de3131e3cc1b51b51fd4e54de1b51b54de34431f0b414fd4e81b51b54fd4ea3de1b53de1b51b2ca1b2dede1ca1caca1f0bfd4f331f0b3fd4f61b51b53f,0xd4fa1b2b2ccfd503fd504ccfd505fd506fd507fd508b2b5f0bcab2defd509fd50afd50bfd50ccadedeb2e0ccf6ffd1bfccfd243fd275b2b5b5b2ccfd2c1ccfd2,0xdbcaf0bcccab2b5fd324b5b2defd39cfd3acfd3bafd3fdcaf0bf0bcab2b5b2b5b2b5f0bb2decacaf0bf0bca4196dc13193dc16196dc1e36b5161919934434fd4,0x2946194141144c419194fd50d3b13619fd50e31931133fd50f19193b11966fd51016b511b5b56a9bd191a9fd5119fd51219b5199bb166199199fd513199c4193,0xb1193fd5141a7fd515197a1a19191a16e0196dc131316171e09191161916b53b1b13677619917117373619fd51631931131977fd51717fd518117fd51919bb06,0xc49c4fd51afd0476c4dc090c4c4fd047c404fd2c2fd0474fa900fa90fd0cffd047074470b5b50c44b10b14fd51b0a0fd51c0c40a0a0fd0cf0b20a4c4f1a04040,0xe3fd0cf0c404c4b50b54c4400fa90fd0cffd51d40fd0cf4e10fd0cf00fd51e07fd51f040fd5207bafd0ce41fd1c0f4df9713131f4d1f4d1e7619161934434fd4,0x2afd42b4fd480f181f02414c4b51b54b54f1ab53fd5213f181f02fd52231f023fd52311b533fd524b5fd5251b11b53b1b5fd5261f02f18f18fd5271b5b51b51b,0x5fd528b5fd529b5ab5bd1b51ab5fd52ab5fd52b1ddb51f02b5fd31f1b5b5161b59fd52c191b56dc0b5c41b53b11b13fd52d1a0b5fd52efd52f1b50b5abd1b5f1,0x2fd36d1b5b501c4fd013c413131a101e6340300fd42c0c4010010b51b54c4b5303a1f12fd53031f1231131f1200fd5311ab5110b51bab5764979464b5b54f484,0xb14b14fd5327a4fd5337fd4354a7a4f1a7b24a4c4c44f55fd1c1f42fd24544fd2c3f424f4277fd08d7f1af42774474e274fd08d4f1af1a4f1a74c44b54c4b547,0x4fd08d4f1afd53447f1a4fd53544fd53647f1a77fd53777fd5384fd53947fd53afd53bfd53c7f36f362b1fd1c42b102e662926292b7202b127022b12b300fd48,0x120c42b12b10fd53d0e2fd521072b1a2b12a2aa022b1fd53eb7b12272b122b3b12202202b3020fd53f0b1abe2b10b1b1fd5402a7b1fd541fd5422b17b1b5fd54,0x32b1755262929263c42b33f482b32aa2b1b13a22b3fd5443b322abe3fd5452b33b52b323f902fd24632e63232323322320020e23342a2b12b1a322b3fd5463b3,0x223232e002202b3320fd5477b3b22f70fd1c62fd247fd27722fd2c422fd2dc2e2fd50e2fd5162e1fd39e2fd3ad2fd3fffd4002fd42ffd4822fd51dfd522fd530,0xfd534fd54822fd54922fd53e2fd5462fd54afd54b2fd54c2fd54d2bebe2fd54efd54f2fd550fd5512b222b22fd552d722b2fd54c43fd1c7b1fd24833639fd553,0xfd55436fd555dc393e1b137373b133b133b133c44fd5564c43f483fd39f44fd3bd3474b34f0a4743fd52334fd5353b5b53a7fd5573fd5457a3a7fd558f0ad73b,0x27f0aabe3b1b1373b13b1fd54af0afd54b3f0a7f0a3b1b53b53b17f0a77fd55977b3fd55afd55b33b37fd55c7f0afd0a821fd1c82b112e612121212629262932,0x232b3421b14141144c42b12b14fd55d2e11223223b1b51b12b12b1b122bc2212b312b3b52ab1bd2b12a2b3b1fd55e1551b1b1fd4d11b5b1161919161b54fd55f,0x1b54c43b5f0a1ab5b5fd560fd5611b5b3b5abd1b5f07fd4dd1b1b141fd1c9b1fd24913131b11b11e3b111b1134434fd4304b31f074141b514fd5363b13b11b1f,0xd54c31f073b51b13b1b51f07b3b3fd5621b3b3b5fd56311b3b5b51f07b5262929262b13fd5642b13c42b1b12a2b32b12a22abe3b122b1b23a3b1f0a23fd1ca2b,0x132e632323233fd3a022b1327424b14743342e1322b1fd54d3b1223b12b13b1b52272272b3327fd5657552e2b22b222fd5662b222b2b22b2b22b2d72f21fd1cb,0x2fd24afd2782e6fd5102fd517fd3a122fd4012b2b22fd51efd527fd531fd5372e1fd5592fd56222b2b22b2fd5676f71fd1cc6fd24bfd2796b36fd2dda6bd6bda,0xa66a6b56fd518fd3a2b3b3fd402abde1aabdbdafd51fb5b5fd538ab3b3aab3fd54eb3abdfd55afd55bb3b5fd563b3ab2aab2abdbdf0bb2e001fd1cd6fd24c131,0x31a101e7619161934030e1100101b514fd5390c41b51b50fd568303a1b3fd54f31bd31133fd5691b11b53b11b200b217ab51a0b50bdb5f0b1b2b21b2e01aa06f,0xd56a909660c40fd56b0fd4350c40fd545b3b10b1fd56cfd56d0b5b50a0fd56ebdd70b20b2ab27aa0f9ffd1ce6fd24d06b36fd2deacc0fd2e50ccabd06607b567,0xb30fd4030bd0fd4310fd4830bd0e2b5fd52807fd53aabd0fd53f0fd547abd0b3fd550b30bd7b3b570b2caf0b0bd0b2bdfd5670ca7abdbd0b57ab57b2b2ccfd5,0x6ffd570ccfd571fd572fd573fd574fd575fd576fd577fd578caf0bfd579decaf0bbde0ccf72fd1cfccfd24efd27accfd2c7ccfd2dfcaf0bcccaccb5b5fd519fd,0x3a3fd3affd3befd404caf0bf0bcafd520b5fd529b5fd53bfd53ccaf0bfd551f0bcaf0bfd55cb5b5fd565dee0b0e105b00b0e2007b055b20505b055fd57a75b10,0x5fd1d0b050b0e200ab060506b050b7b000b0050b300fd48400ba05050fd57b0e1a5a05b0ab0aa0b05b7b100b350e25abe0505b1fd57c0a057b3750b275760b27,0x757570077b2b306bc909660ba0b30fd0c70b3ae00550a0b30b30a0f57fd1d16fd24f06565a00a0660050b30e5aa05a5a05b3bcb30e24b4f73fd1d2fd1d36fd2,0x504fd27c644b8486446b496649a66aa66a44b24b244cf4e0c34aa4ab24aa4b4bd4bda4e254b2454b2a4b84a4bdb8b244cf454c345484a484a4ab2b24b2aa4ab4,0xbd4bdae3262828263ba283c3283c5283b2252aa2553a283b32a23f9128323232e63230334322320020e13223230203b37b332a2525a3283b32202023fd1d6253,0x23232ea32343342844d12322342254b14a23323223b052235b03b1b053285285fd57d2a2a2aa3232a52b752250fd57e205020205500522050b002250280e0d12,0xfd3b00e1220e1d1025025050fd57f0040fd5800040e050e4fd5810e0fd58202052e0b00505220200fd3ca002800ba0e1202055005220e1fd488002502550fd,0x5830050fd5840050e050e4fd5850e0fd58605609b490605e10b5b4b505b4c3055a0ba0a0fd3d7cfcf0c30d1a0a0fd5870fd4a50a05b4fd1d755fd251fd25205e,0x60080b1500b40505505b40d10fd4380d1fd4850e25e20080fd4ecfd53d5fd57b0800505fd588b1fd5890e225fd1da2502b0525b02e652525252b720050b00225,0x2800fd48920fd57f25250fd5830e1b022b02002b055fd0ca07b1b0502582525255025b7b12285202005b1fd58a2505b1fd58b25161515161b5451b5451551535,0x1c5351c5b051b2b0a1a151b51a41fd1dbb051151515153131b01b01e2451b51b545344347481fd4a04135153515b051b2b0518151b5151b13b03b01b03117712,0xb0b020b050b022b02002b055b20b057b1025fd1dc2502e652525252b72002252800fd48a20fd58025250fd5840e12582525255025b7b12285202005b1fd58c25,0x5b1fd58d25e2b55b55e285b55b15fd58eb5fd54355fa1fd1dd5fd253fd27e5e28585b15b1fd3a555fd4058fd439fd4868b1fd4a1fd4cab18585b15b158b38b1,0x2e13d123283232285285b2323223fc725323232e6323033432230220e23223b05223503b1b0532553253b1205205225fd1df2502b02b02e352252b7202e1050b,0x2800fd48b202520fd5880e22252002b0522b05075b1fd53eb0505b022b028520202a522a2505a2052a255b222a2ab7b15b7e10b7b107b7b17aa00ae2b7550b1,0xfd1e0b7b1075b77a00ab7090b790b7b700fd350070b300fd48c0e0b100fd5890e170077b1007b107b17b100b3b10800800b1abe00b10a25fd1e12502b02b02e6,0xb7b125026252625050b002252800fd48d20e2fd58125250fd585b022b0200207b1b050b055fd58a2525b055fd58c25a252a025b7b122aa20202850b15fd58f25,0xfc82502b02b02e6b72026252625050b0022520020e2ba25250fd590b022b0200207b1b050b055b2252c5b055fd5912e102b722aa20202850b15fd58f20b720e1,0xb0507b10b7b1225020020b15be25fd1e32502b02b02e65252525050b002252800fd48e20fd58225250fd586b022b02002b055fd58b2525b055fd58d258252525,0x5285b7609b79060ba0b10fd4a50b17b15b20b17b1b5fd54305b7b105aa0a0a0b10b30a0550b1fd1e4b7b1075b77b7e1a00a05b7b1b750b10fd351070b70b10e2,0xb10fd4a30fd4cb0b17b7757007057fd4eeb1fd54075b1fd57c0b1a00a0b1b75b7b105080b3080b15b1b15fd592b1fd593b15fd594b1fd595fd5965b155b18b1b,0x385f3dfd1e55fd254fd27f5e68585fd352fd3765fd3a655fd4068fd43bfd48785e2c058858533c3233fd5973328223e3fd46b30fd38d30303e120832083e40d1,0x303030303e000328fd1e62802628262824282e68200c3804040822482080820e25280b5252825252a2a25282a0a280b32a4224200204b3dfb302e10284b32202,0x33ba2332e03e3fd43c30fd3cb30303e22082083e40303030303e000321fd1e82812121262826282e612141144ba28284fd598322327421b3411b28382218218,0x78211b31b312825252c52a25282c51a281b32a2e11232272125f5f2502b02b02e662526252b720050b002252800d120ba25250fd3b00e1b022b02002b055b225,0x2c5b055fd0ca07b1b05025a252a2aa025b7b12285202005abe2505b1fd58f2a28fd1ea28028272e6620262826280c007022820020e2ba28280fd599722820020,0x7c0b3fd5447b30b30528250b52e108288228252a2a2082082a252a280b38363939363ba0b33c30b33c53b33b5353aa0b1b108803fd1eb6fd2553e6a303036303,0x3434030e53e1730303b37b33303a3830080080285fd57d2e13d5232832322aa3232e3524232b02552a2a23fc925323232e2323433432234b14a3223b03b1b053,0x3232e082820280c3202022550a202a2aa28fd1ed28025272e26202e10c00720020e2228200207c0b3fd5467b30b3722520202a22a28b3833b18b23a3a3e24303,0xe2a0b13ab1a8e033939330b33fd0c803e10b1b13a08308a03fca6f983e2a303036303340e5730303b37b3308008066b4fd1ef66fd257fd258b466b4966b49656,0x56565a66aa66ae15b2e15d55e1b4ab2ab2b2d5ae0b4bdd5bda55b2e155d5ba5e1b4c3ab2ab2e1d5b2ae1b4bde0aa5e1ab85aab2bd5b2aa58aa5b1ae225cbfd59,0xa25e02cb25e522b055b055252c35c32882ab1b1acb5c75252c3b1b1525025cb4b1fd548545454004040e08050442552e0b055b0c75c3252a52882ab1b1acb5ba,0x2fd1f125e6252c7b1b1cb5255255b1fd5495e485b15e18558b1556b49b49565e2b4b5b4b555b4c35e0acbba8afd59bfd59cb4fd44c8ab1ac7c7b4c3b1a55b4fc,0xb55fd259fd25ab45e68585b15b15b4b45cb5e1b48b4cb8b1b4c7cbc7b15e2c0585c7c75c7b18585b15b158b38b1161515161b5451b54515515351a351c5b051b,0x5b0a1a151b51a41fd1f5b0511511513131b01b01e241b514534434c0481f0741315351b051b01811b51513b03b01b0311b381233234343353533b152b732b7b1,0x5b223f6025323232252252e5433432523fd40728424225322323b02b0223225282255282252262828260ba280fd44c280c5280b52528252a2a2550a280b32a28,0xfd1f728025272e25225226200c007022820fd4490280e1722525005207b37b30225225028220b328033c33e0fd59d3e0b1343e3c73b33a3b1fd3963e24b1330b,0x13e403b13b13433433b103e10b1b34b1fccb7b1446b79b7649b744b14b7b74b7b1b7bcb7e14c3b14e2b14e0b14b34bc4b1b14b1b7454b14b5454b145454a4ab7,0xb14b3b7a4ab754b1b7a4e1bc4b34b74b1e044b74b74b74b7b7bcbcb7]) c l7 n7
  have l8_7:=lSF2 rd8_7 1231 rx7 (dH rP 762 14 [0x33ba3e243e3db33b3fd59e33ab33b1fd3f13e34b134b13e4b13b13b13433433b1b13e1b1b1b341fcdb7b11e361916193131b71b71e241144ba1b11b14fd59f34,0x434b34bc1b1411b5b13b1131b15151e0b11b113b115351abca1b1bcb31c51a151b11a3b73b71b753151b1bcbcb313353e24343e1f0a33b3fd5a033ab33553113,0x3434331b133b1113b13b13553433113443e0bc33b1b131331b1b30b1fd1fbb7b107b1b77b7e1a00ab760906b790b7b700fd355070b70b10b300fd49000ba0b10,0xb10fd5a10e17b77b17b300fd092775b1b20b10c57b5b1fd5a207b17b10ab100b1ab7b1050ae00b7b700b3b1080b108b1008a050b1b1fd58f0a28b18fd58f8825,0x2882b3bcb3bcdfbcb3b3c0bcae028b18e0282e282828282285252828828fce28828282282282e1dfc0c0df82828fd408288282282882e082820b4fd1fd6fd25b,0x660906b497b2676868a00a06600aa0b2b20b27080b40a0e0a00bd0bd0750b27b205fd5a3cf05850c30a0b20b20a0a0bd0bd0a787b2700707bd7b20a00a08b30,0xe225fd1ff2502b02b02e262526252e2b720050b002250ba25250fd5a420020e1b022b0b055b22525b055fd0ca2002075b1fd566b05052aa2a2e0a0525b75b122,0xa25282a05a2505b1fd58f2a202023fd2002832323262826282e632303343ba28283c3322320020e13528253b23223230203b37b332aa2a25282a3a283b32a2a2,0xe0a3283b322020]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 l8_7)))
  have n8:456=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 456 rx8 (dH rP 3543 86 [0xbbbbb9bbbbd4d49b99b9b9c6c69c2bbd49c6bbd49c2bbd49c2bbd49c2bbd49c29be9c29d49bebbe0c6f1bb9c6b9f1eb9f1fb9f20b9f289f29b99c6b29c2c2f2a,0x9b2c2f649c2c2f239cfc2b29c2c2f659b29be9c29f9c9bec6f24c6f2bc6f66c6fd0b49f67f4cc6f169f17f4ef2cf389f39f3a99f4ff2d9d4e0c6f9db9c6b9f50,0xb9f3bb9f51b9f2ebef68b9bec6c2fd0f5c6fd0f6c2f52c2f69c2f9ec2bec2f6abec6f6bc6f6cc6f6dc6fd0b4c6f53f6ec6fd100bef3cf54f6ff55bef56f70beb,0xef21f71bed4d4f9fd9bbbbd9bbd4bbd4bbd4bbd4bbd4bbd4d9f72b9d9b9f57f73b9fa0fd10eb9fa1b9f3db9fd111b9f1dd9fa2d9fd113d9f58d9fd0b9d9fd115,0xf74d9f59f1dfa3f2ff75f87f1dfa4f76f1df1dfd11ef77f1d9b9c2f9fbabbbb9b2b9fa59b9bbb29b9b9fd1219b9b9fd1229b2b9fa69b9b9b29be9fa79b99beba,0xbb9b9bbbbb9bb9bb9bb9bb9bb9bb9e2bab9babbbab9bab9bab9bab99b9ba9bbf5abbfa8bbfd127bbfd0bb9fd128faabbfd12a9fabf5bf79f3e9f7af5c99f30fd,0x132959c25bb95bbb25bb5b25b2b255c25bb559c25bb959595b5b555bb9c29b95bbf7b55fd134b2fadfbbb29faefd13895bbbb5e2b25b25b5f7c5bb95bb5c25bb,0x5c25b29c25bb9b25be9c25bb9beb25faf595fd13b59fd13cb2959c25d4955c25d455bbd45bb5c25c2c2585859c25d495fb0f7d5f7e55fbcc2b9c2fb15c25b9c2,0xfd142c2fd1438f7ff3f89fd146fd14795e2b2c2d75c25b25fb2c2f805c0585f40f315fb395bbbb858595fb4b1f5d58b25c28f815b29be5c29f825be8b3895c2c,0x29b95fb59cf5b95b25fb65c25b25bbbb8b25f838c25b29be5f849c25be59c25d495e2bb5c25bbd4585859595f5ef415fb755fb88fd159fd15a89fd15bf8595e2,0xfb9585fd15efbd5f869858595fd161b1fd16258fd1638969c26d4969c26d4968686bbb26bb6b26b2b266c26d46b2fd164fd165b2fd16688fd1676fd168fd1696,0x6b99c29b96fd16a6fd16bfd16c6b288fd16d6b2b266b29c29b26fd16e6fd16ffd170b2fd171668866fd1728c28c26fd17368f8866bbbb6e2be6c26fd1756be69,0xc26d49696969c26d4966c26d466bbbe6bb6be6bebebbf32fd177bbfd178b1b1fd1796fd17afd17b66d0d066b99c29b96fd17cbbb1b1fd17d6fd17ebb66d0d0bb,0xd066b29c29b26fd17f6b1fd18066b1b166fd1819c29c26fd1826e2b26c26b26fd1836bbe0f1bf9dbbf72b9b2b5b5b2bbbbb5c2b5bbfd184c2bbfb0bbf5eb2fd1,0x64bbb2bbf32bbf02b2b9b2b5b9b2e2b9fd185b9fbeb2fd187fbfb9fd189b2b9fd18ab9f02b5b9b9b2d7b5b2b5fd18bb2b2fd18cb2d7b2b2b5fd18db2d7b5fd18,0xefd18fb5fd190fd191fd192b5cfb2b2b5fd193fd194fd195b2b2f02beb5f89fd197fd198b5beb2fc0fd19ab2f02fd19bfc1f02b2fd19db2f02b5bbb9b9c2fd19,0xeb5b9bbb9bbd4b2e0b5b9d7b5b9b9fd19fb5b9b9fd1a0b2b2b9fd1a1b5b9b2b2b5beb9fd1a2b5b9b9bebab9b9bbb9bab2b5b5b2bbf7dbbf41b2fd165bbb2bbfd,0x177bbf12b2b2b5b9b2b9b2bab9bab9b2b9fd1a3bab9b2bab9bab9b2b5b2b5b2e2b5fd1a4b2d7b5b2f8afc2b2f12f8bfd1a8f12b2f8cb2f12babbb9c2b9fd1aab,0x9bbb9d4bab9bab9e1f19b9f57baf19f7bf19f11f19f7ef19fb7f19fd166f19fd0d2dbfd178f19dbbab9b9bab2b9fd1abbab9b9b2b9b9cfbab2b9fd1acbab9b9b,0x2babeb9fd1adbab9dbbebab9bab9e0fc3bab9e0bab9bab9bab9badbf11fd1aff11f8ef11fd1b1f11fd0c5dbfc4fc5f11f8fdbfd1b5fd1b6fc6fd1b8dbfd1b9fd,0x1badbdbfd1bbfd1bcdb5f1ef505f73b95e6bb5c25bb5c258585b15b15fd185b95b9b9fc35b9cfe28fd1bdb98b1fd1beb9b15e2b25fd1905b25fd1bf5c0585fd1,0xc0fd1c15fd1c2b15b9b98585b15fd1c3b1fd1c458b25f908fd1c65b2b1be5fd1c7b1fd1c85be8b38b15bb5b9c2fd1c95b95b9bbd4bab9b95b25b9fd1cafd1cb5,0xb95b9b2d75b9fd1cc5b28fd1cd5b98b25beb1fd1ce5b9b1be5b9b95b9ba5e68585b15b15b9ba5bab95b9c3e08b9ba8b1b9bab15e2c0585fd1cffd1d05fd1d1b1,0x8585b15b158b38b1c3bbcfc2c3cfcfbbcfcffd1ccc3b2cffd1d2c3cff01b2b9e0c3b2cfcffd1d3fd1d4c3cfe0b2f91c3becffd1d6c3cfc7beb9f05f1ff3bf05f,0x5fa0fd10eb9f01fd134f05f01f05fbcf05fb8f05fd167f05fd0d3c7fd179f05c7f01fbeb9f01b9b9cfcfc3e0b9fd1d7b9fd1d8c7fd1d9b9c7f01fd1daf01fd1,0xdbf01fd1dcf01fd0c6c7fd1ddfc7f01fd1dfc7fd1e0fd1e1fc8fd1e3c7fd1e4fd1e5fd1e6fd1e7c7c7fd1e8f5fc7ab26c2b2fd0d46bbb2d4ab26b9b96b9ba6b2,0x6b86868a66aa66ab2b2b9ab2b8b2b2fd0d5ab2b8b2b2d7ab28fd1eaab28fd1ebab2b2ab2abdab2abeb8b2b2b8ba88b9b2b9b2e0ab2abdbaab888b2ab8b8aab2b,0xdb8b2aa8fc98ab2a8b3ae2b9f20f51f15fa1b9b2fadf15b2f15f7ff15fd159b2fd168f15b2f15bbfd1edc2f15bbfcac2bdfd17af15bdb2fd187fbfb9fd1a3b2b,0x9fd1bdb9fd1d7b2b9b2b9b9b2e2bdfd1effd1f0b9fd1f1bdb2fcbb2fd1f3b2e3fd1f4fd193b2b2fd1f5f60b2fd1f7fccb2fd1f9bdb2fcdfd1fbb2fcefd1fdfd1,0xfef90fd1ffcffd200fd201bdfd202fd203bdb9e0b2bdb2bdbdbefd204fd205fd206fd207bdbebabbb9b9c2fd208bab9e0bbd4b2e2b9fd209bab9b2b2bab9b9fd,0x20abab9b9fd20bb9b9fd20cbabeb9fd20dbab9bdbebab9e1bab2fbbf99b2f99f3ff99fd15ab2fd169f99b2bdfd17bf99bdb2b9fd189bab9b2bab9bab9b2b2b9b,0x9b2b9b2bab9fd20ebab9bdb2fd20fb2fd210b2e2fd211f92b2fd213bdb2fd214fd215fcfb2fd217bdfd218fd219bdb2bdb2bdab26c2ab26bbb2b2fd20cab2b8b,0x2ab2b8b2ab28fd21aab28fd21bab2b2ab2abdab2abe6f28f2e6f3db96b26b86868a66aa66ab8b2b2b8b988fd1d8ab2e1b9b2abdbdab888b2ab8b8aab2bdb8b2a,0xa88aa8b3ae2b9f29f68f13fd111b9ddfaef13ddf13fd146f13fd15bbdfd16bf13bdbed0f13bef13bbfd21cc2f13bbfd21dc2ddfd18ab9ddb9fd1beb9fd1d9bdf,0xd1effd1f0b9fd20ebdbeb9beb9b9bee2ddfd21eddfd21fbdfd220ddbdbed0d0ddd0beddb2fd221f89ddb2fd222fd223bdfd224f94bdbed0d0befd226fd227fd2,0x28fd1c7fd229cffd22afd22bbebdbdbebdb2fd22cfd205bdb2fd22dfd22eb9e0babbb9b9c2fd22fbab9e0bbd4babebebab2b9fd230bab9f0fb2bab9b9fd231ba,0xb9b9fd232bab2b9fd233bab9bdb2b9b9d0bab9e1baf0ffd138f62f0ff62fd147f62f85bdfd16cf62bdbed0f62bebab9baf0fbab9bab9bab9fd1f1bab9bdbabeb,0x9b9beb9bef0ffd234f0ffd235bdfd236f0fbdbed0d0f0fd0bebdf95f96bdbed0d0bebebdbdbe5f24f6b5fa2f5a5e6bb5c25bb5c258585b15b15b5b55fd1af55f,0xd1dafd239b95fd1905b9fd23afd23b8fcbfd20f8b1fd21efd234b15b2d75b25f615d7f615b2585b5fd23d5d7b15b2b28585b15b158b25fd23e8fd23f5b2b1be5,0xfd240b1fd2415be8b38b15bb5c25c25bbb5b95fd242b5cf5b95f61d75b2e15fd243b5f975b2b5be5fd245b5fd2465be5f2bf6c5fd113fa85fd0b255fd0b25e3f,0xd16d5b25fd17d5f075b5fd18bb55d7f8e55fd1dbb2fd1f3fd210b2f07fd21ffd235f075b25f615b2d75d7b25b2fd0ca5b5fd2475d7b5b25c05f075fd2485b2fd,0x249b2f07bbf66f6dbbf58fd127b8b2b2b8bbc0c0fb9b8b2b2b8b8b2b2c2b2bbb8b2bdfd17ebbbdb8b2fd18cb2b8b2fd1b1c0c0fd1dcb8b2b2b8b8b2b2fd193b2,0xb9b8b2bdfd220fd236bdb8b2b8b2b8b2b2b8b2b8b2b8b2b2b8b2fd24ab8b2b2b8b2b2b8b8b2b2fd23eb2f97b8b2bdc0fd24bc0b8b2b2b8b2b8b2b8b2b2fd24cb,0x8b2b2bebbf67f53bbfd115fd128b2dcb5f7cb5dcb2d7bbf40bbfd15eb2fd16fbbb2bed0bbbebbbbb5c2b5bbfd24dc2b2d7b5fd18db5fd1a4b2d7fc4fd1c0fd1c,0xffd1ddb2fd1f7fd211b2bed0d0befd24eb9b5f89b5b9fd24ffd250b2d7b5fd23db2d7b5fd247b2bdb2fd24ab2d7b2bdb2b2beb2b2d7d7b5beb5bebeb2fd251fd,0x252b2bed0fd253d0bed0fd254fd255b5fd240b5fd246f98fd257b2b2bdb2b2beb2b2fd258fd0d5b5fd24cb2b2fd259fd25afd25bfd25cb2e0dcf4cf6edcf74fa,0xadcf31dcfbdbdfd170dcbdbed0dcbedcfd25ddcfd25efc5fd1c1fd1d0fc7bdfccf92bdbed0d0befd25ffd260fd261fd262bdfd263fd264bdbed0fd265d0bed0f,0xd266fd267fd268fd269bed0bdbdfd26abebdfd26bfd26cbdfd26dfd26ed7e0b2bbb2bbb2d7b2d7b2d7b2d7b2e1d7d7d0bbf16fd100bbf59fd12abbfb3bbf86b2,0xfd171bbb2bed0bbbef8ffd1c2fd1d1fd1dfb2fd1f9fd213b2bed0d0beb2fd26ffd270b2bed0d0beb2bdb2be6f17f3c6fa3fab6b26b8ab26c26bbab26868a66aa,0x66ab8b2b2b8ab2b2fd271b2b9ab2fd1b588fd1e0ab2b2aabdbdaab2b8b2b8b2ab2b888b2ab8b8aab2bdb8b2a8b2fd272ab2b2ab2abdab2abe8fd273b28b2ab2a,0x8b3ae25f4ef545f2ff5b5e68585bb5c25bb5c25b15b15fc0f8a5fd1b655fd1e18fc9fcdfd214fd2158fd274b95f905b9fd275fd276b1fd224f95b15e2b2585b2,0xfd277d75fd23e5b25fd278fd279fd27a5fd251fd2635fd26fb18fd273b28fd27b5b25b2b2b15fd27cb1fd27d58fd272fd27b8b38b1b1fd27ebed05fd27fb1fd2,0x80fd281fd2825be8bb8c28c28bbfd283b98fd284fd285cf8b9b2b28fd286c0f978b28b2b28fd27bfd287b3be8fd288b3fd2898be8f2cf6f8f75f798faf8b28e6,0xfd1808b3b2fd19afc2b2fc688fc88fd1fbfcf8b3f94f96b3b288c08b2b28b3fd252fd264b2fd270b38b28fd27b8fd28ab2b38fd28bb3fd28c88b38b3ab26c2ab,0x26bbab2b2fd28dab2b2b9ab25b2ab25b25b2fd287ab2b2ab2abdab2abe6f38f556f87f3e65656565a66aa66a5b2b25fd1b855fd1e3ab2e0fd217aabdbda5e1ab,0x85aab2bd5b2aab25b28fd28ab2a5b1ae25f39f565fa4f7a5e3fb455fd16158585b15b15bb5c25bb5c25fd19bf8b5fd1b95fd1c35fd1e4fd1e58fd202fd2188b1,0xd0d0b1fd28eb95fd1c75b9fd28ffd2905e2c0585d0fd253d0fd2655d0b1d05b25fd2405b25fd29185fd27c8fd28b5b1d0beb1fd2925be5bebe8b38b18b25fd27,0xf5b28fd293b1d0fd292b1bbb1c2b1c2b1bbfd294b9b1fd295fd296cfb1b9f63b2b1fd297fd298fd246b1b2b1bebeb3b2b1fd299b3fd289b1b2b1fd292d0b1f3a,0xf70b1f76f5cb1fd13bb1f63b1b1f5db1b1fd162b1f88b1b3b1e1f63fc1fd1a8f63fd1bab1fd1c4b1fd1e6fd1e7b3fd203fd219b3b1d0d0b1f63b1b1fd248b3fd,0x24bf63b3b1d0d0f63d0b1b3b1fd27db3fd28cb1b1beb1fd292b1d0beb1d0b3b3fd29ab16f4ff216fd11ef306fd13c6b26b36fd163a66aa66aabd6c26bbabdb2f,0xd19df8cb2fd1bbb3b3fd1e8abdbdaabdbdaabdbdfd205bdb9abdb2b3b3fd249ab2b2aabdbdb2bdaab2bdfd24cb2b2abdab3b3aab3b3aabdb3fd27fb3fd289abd,0xab2beab2abeabebeab2b2ab26c2ab26bbab2b2fd29bab2b2b9ab2b8b2ab2b8b2ab28fd29cab28fd29dab2b2ab2bd6f2df716f77fd1326b26b86868a66aa66ab8,0xb2b2b8fd1bc88f5fab2b2aabdbdab888b2ab8b8aab2b2bdfd26ab8b2ab2a88aabd8b3fd29aaab2ab2ab2be]) c l8 n8
  have n9:35=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 35 rx9 (dH rP 64 45 [0xd4f1bf1ed4f1ff20d4f28d4d7d4f29d4f2ad4f64d4fd0d4d4f23d4d0d7f65f9cd7f24f2bf66f67f4cf16f17f4ed0f2cf38d0d7f39d7f3ad7f4fd7fd0d5d7f2df,0x9dd7f50d0f3bf51f2ef68d0fd0f5fd0f6d0d0f52f69d0]) c l9 n9
  exact lSr2 rB l10

def T_raw:=18446518824116305442
def wit:Circuit:=⟨[⟨.or,[2,5]⟩,⟨.not,[6]⟩,⟨.or,[3,5]⟩,⟨.or,[4,7]⟩,⟨.and,[9,8]⟩,⟨.and,[9,6]⟩,⟨.or,[1,11]⟩,⟨.not,[12]⟩,⟨.or,[0,12]⟩,⟨.and,[3,6]⟩,⟨.or,[15,14]⟩,⟨.or,[10,13]⟩,⟨.and,[17,16]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=1) (p1:=3) (p2:=11) (p3:=43) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_129319__k13
theorem PEqualNP.Outside.V_meta_129319__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518824116305442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518824116305442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129319__k13.upper, PEqualNP.Outside.V_meta_129319__k13.lower⟩
