import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132948__k13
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
def y2:=0xff00ff00ff00ff00
def y3:=0xaaaaaaaaaaaaaaaa
def y4:=0xcccccccccccccccc
def y5:=0xffffffff00000000
def y6:=0xeeeeeeeeeeeeeeee
def y7:=0x8888888888888888
def y8:=0xffffffffcccccccc
def y9:=0xffaaffaaffaaffaa
def ya:=0x2222222222222222
def yb:=0xffffff00ffffff00
def yc:=0xaa00aa00aa00aa00
def yd:=0xcccc0000cccc0000
def ye:=0xffff0000cccc0000
def yf:=0xffff000000000000
def yg:=0xaaaaaa00aaaaaa00
def yh:=0xaa00aa00aa00aa
def yi:=0x3300330033003300
def yj:=0xaaaa0000aaaa0000
def yk:=0xb0b0b0b0b0b0b0b0
def yl:=0xbb00bb00bb00bb00
def ym:=0xff000000ff000000
def yn:=0xcccccccc
def yo:=0xd0d0d0d0d0d0d0d0
def yp:=0xcc00cc00cc00cc00
def yq:=0xdd00dd00dd00dd00
def yr:=0xaaaaaaaaaaaa
def yt:=0xcccc0000cccc
def yu:=0xcccccc00cccccc
def yv:=0x88aa88aa88aa88aa
def yw:=0xaa00ff00aa00ff00
def yx:=0x8800880088008800
def yy:=0x6666666666666666
def yz:=0x8888000088880000
def yA:=0xcccccccc00000000
def yB:=0xff000000ff00
def yC:=0xdddd0000dddd0000
def yD:=0xfcfcfcfcfcfcfcfc
def yE:=0x2222aaaa2222aaaa
def yF:=0xb000b000b000b000
def yG:=0x2200220022002200
def yH:=0xaaaa2222aaaa
def yI:=0xbbbb0000bbbb0000
def yJ:=0x5500550055005500
def yK:=0x4444444444444444
def yL:=0xffff0000ffff00
def yM:=0xffaa0000ffaa0000
def yN:=0xaaff0000aaff0000
def yO:=0x9900990099009900
def yP:=0x7700770077007700
def yQ:=0x1100110011001100
def yR:=0xcc00cccccc00cccc
def yS:=0x9090909090909090
def yT:=0xccff0000ccff0000
def yU:=0x8888aaaa8888aaaa
def yV:=0xc0c0c0c0c0c0c0c0
def yW:=0xff000000ff0000
def yX:=0xffff2222ffff2222
def yY:=0xaa00aaaaaaaaaa
def yZ:=0xcc00cccccccccc
def y10:=0xcccc0000ffff0000
def y11:=0xcccccccccccc
def y12:=0xd000d000d000d000
def y13:=0xcc00ff00cc00ff00
def y14:=0xaa000000aa000000
def y15:=0x88aa00aa88aa00aa
def y16:=0xaaaa000088880000
def y17:=0xcc88cc88cc88cc88
def y18:=0xeecceecceecceecc
def y19:=0xbbaabbaabbaabbaa
def y1a:=0x8888cccc8888cccc
def y1b:=0xfcfc0000fcfc
def y1c:=0x8888888800000000
def y1d:=0x88888888cccccccc
def y1e:=0xff00ff0000000000
def y1f:=0xaaaaaa00aaaaaa
def y1g:=0xffccffccffccffcc
def y1h:=0xb0b00000b0b00000
def y1i:=0xffff4444ffff4444
def y1j:=0xb0b0f0f0b0b0f0f0
def y1k:=0xcc0ccc0ccc0ccc0c
def y1l:=0xffffcccccccc
def y1m:=0x88880000cccccccc
def y1n:=0xcccc000000000000
def y1o:=0xff0000ffff0000
def y1p:=0x88cc88cc88cc88cc
def y1q:=0x88ff000088ff0000
def y1r:=0xee00ee00ee00ee00
def y1s:=0xeeeecccceeeecccc
def y1t:=0xb030b030b030b030
def y1u:=0xffffff00cccccc
def y1v:=0xffaaffaaffaa
def y1w:=0x8888cccccccccccc
def y1x:=0x8080808080808080
def y1y:=0xd0d00000d0d00000
def y1z:=0xddff0000ddff0000
def y1A:=0x8800ff008800ff00
def y1B:=0xb0b00000b0b0
def y1C:=0xcc000000cc000000
def y1D:=0xffffffccffffffcc
def y1E:=0xf0f0fff0f0f0fff0
def y1F:=0xcc000000cc
def y1G:=0xf000f000f000f0
def y1H:=0xaaaaaaaa00000000
def y1I:=0xeeeeaaaaeeeeaaaa
def y1J:=0xaaaaaaaa
def y1K:=0xffff0000
def y1L:=0xf3f0f3f0f3f0f3f0
def y1M:=0xf000f000f000f00
def y1N:=0xffff6666ffff6666
def y1O:=0x6666eeee6666eeee
def y1P:=0xddccddccddccddcc
def y1Q:=0xbb00ff00bb00ff00
def y1R:=0xcc0000cccc0000cc
def y1S:=0xf0fffff0f0fffff0
def y1T:=0xf0f0fcfcf0f0fcfc
def y1U:=0xcccccc00cccccc00
def y1V:=0xc0c0c0c0c0c0c0c
def y1W:=0xffffffcccccccc
def y1X:=0xaaaa00aa88aa00aa
def y1Y:=0xff00ffaaff22ffaa
def y1Z:=0x88880000ffff0000
def y20:=0x88880000cccc0000
def y21:=0x88aaaaaa88aaaaaa
def y22:=0xaaaa0000
def y23:=0xffffff00000000
def y24:=0x88888888aaaaaaaa
def y25:=0xffffaaaaeeeeaaaa
def y26:=0xdcccdcccdcccdccc
def y27:=0xd0f0d0f0d0f0d0f0
def y28:=0x2222eeee2222eeee
def y29:=0x5555000055550000
def y2a:=0x8800aa008800aa00
def y2b:=0xbb330000bb330000
def y2c:=0x4444cccc4444cccc
def y2d:=0xc0c0ccccc0c0cccc
def y2e:=0xff000f00ff000f00
def y2f:=0x77ff0000ffff0000
def y2g:=0x8800880000000000
def y2h:=0xaaffaaffaaffaa
def y2i:=0xffaa3322ffaa
def y2j:=0xff44ff00ff44ff00
def y2k:=0xaa00aaaaaaaaaaaa
def y2l:=0xaaaa0000ffff0000
def y2m:=0xaa000000aaaaaaaa
def y2n:=0x88880000aaaa0000
def y2o:=0xcc880000cc880000
def y2p:=0x88cc000088cc0000
def y2q:=0xcccccccccccccc
def y2r:=0xcc000000cc0000
def y2s:=0xfefefefefefefefe
def y2t:=0xff0cff0cff0cff0c
def y2u:=0xfff0fff0fff0fff0
def y2v:=0xff00ff00ff00ff0
def y2w:=0xaeaeeeeeaeaeeeee
def y2x:=0xa0aaaaa0a0aaaaa
def y2y:=0xd050d050d050d050
def y2z:=0xee00ff00ee00ff00
def y2A:=0x6622662266226622
def y2B:=0xd0d0f0f0d0d0f0f0
def y2C:=0xdd00ff00dd00ff00
def y2D:=0xeeff0000eeff0000
def y2E:=0xbb003300bb003300
def y2F:=0xcc0c0c0ccc0c0c0c
def y2G:=0xfc00fc00fc00fc00
def y2H:=0xffff0f00ffff0f00
def y2I:=0x3333330033333300
def y2J:=0xf3f3f3f0f3f3f3f0
def y2K:=0xcccccc0ccccccc0c
def y2L:=0x3030303030303030
def y2M:=0xf0f0f000f0f0f00
def y2N:=0xff55ff00ff00ff00
def y2O:=0xaaffaa00aaffaa
def y2P:=0xffaaffaacc88cc88
def y2Q:=0x44cccc0044cccc
def y2R:=0xffffaaaaaaaaaaaa
def y2S:=0xff00ffaaffaaffaa
def y2T:=0xff000000000000
def y2U:=0x7777000077770000
def y2V:=0xff22ffaaff22ffaa
def y2W:=0xffffffff4444cccc
def y2X:=0x55aaffaa55aaffaa
def y2Y:=0xffff000033330000
def y2Z:=0xaaaaaaaaaaaaaa
def y30:=0x3333ffffcccccccc
def y31:=0xaaaa8888aaaa
def y32:=0x88aa000088aa0000
def y33:=0xaaaaaaaa88888888
def y34:=0xcc00cc00cc00cc
def y35:=0x80aa80aa80aa80aa
def y36:=0xff0eff0eff0eff0e
def y37:=0xff44ff44ff44ff44
def y38:=0xf0fcf0fcf0fcf0fc
def y39:=0xff0aff0aff0aff0a
def y3a:=0xaaa0aaa0aaa0aaa
def y3b:=0xee00ee00ee00ee
def y3c:=0xaaeeaaeeaaeeaaee
def y3d:=0xf2f2f2f2f2f2f2f2
def y3e:=0xc0f0c0f0c0f0c0f0
def y3f:=0x9000900090009000
def y3g:=0xdcdcccccdcdccccc
def y3h:=0xb0003000b0003000
def y3i:=0xdd005500dd005500
def y3j:=0xddddccccddddcccc
def y3k:=0x2200330022003300
def y3l:=0x1010101010101010
def y3m:=0x2f002f002f002f00
def y3n:=0x7722772277227722
def y3o:=0xdd550000dd550000
def y3p:=0x2200ff002200ff00
def y3q:=0x3333000033330000
def y3r:=0xff00fffcff00fffc
def y3s:=0xfc000000fc
def y3t:=0xc0cfcfc0c0cfcfc
def y3u:=0xfcfcfc00fcfcfc
def y3v:=0xff00fff0ff00fff0
def y3w:=0xccf0fc00ccf0fc
def y3x:=0xc0c0c0f0c0c0c0f0
def y3y:=0xaaaaaa88aaaaaa88
def y3z:=0xcc44cccccc44cccc
def y3A:=0xf0f0f0fcf0f0f0fc
def y3B:=0xc0c0c0ccc0c0c0cc
def y3C:=0xc000c000c000c000
def y3D:=0xcf00cf00cf00cf00
def y3E:=0xf00ff000f00ff00
def y3F:=0xf0fff000f0fff00
def y3G:=0xaaaaaa0aaaaaaa0a
def y3H:=0xff0fff00ff0fff00
def y3I:=0xaa000000aa00
def y3J:=0xf0fff0f0f0fff0f0
def y3K:=0xffffccccffffcccc
def y3L:=0xf0f03030f0f03030
def y3M:=0xaa22aa22aa22aa22
def y3N:=0x77ff000077ff0000
def y3O:=0x88000000ffff0000
def y3P:=0x88ff000000ff0000
def y3Q:=0x77770000ffff0000
def y3R:=0x88000000cccccccc
def y3S:=0x55ffffff44cccccc
def y3T:=0xaa00000088000000
def y3U:=0xffffffffff000000
def y3V:=0xffffffff33000000
def y3W:=0xaaffaa33aaffaa
def y3X:=0x3322ffaaffaaffaa
def y3Y:=0x55ffff0044cccc
def y3Z:=0xffffff00ff00ff00
def y40:=0xaaaaffffcccccccc
def y41:=0x88aa00aa00aa00aa
def y42:=0xffff0033ccff00
def y43:=0xaa00ff00bb00ff00
def y44:=0x55aa55aaffaaffaa
def y45:=0x8800000088000000
def y46:=0x55ff0000ffff0000
def y47:=0x44cc44cccccccccc
def y48:=0xaa00aa0000000000
def y49:=0x88cc88cc00cc00cc
def y4a:=0x8888000000000000
def y4b:=0x8800aaaa8800aaaa
def y4c:=0x8888cccc0000cccc
def y4d:=0x33ff33ffcccccccc
def y4e:=0x22aa22aaaaaaaaaa
def y4f:=0x33ff0000ffff0000
def y4g:=0xcc00cc0000000000
def y4h:=0x88008800aaaaaaaa
def y4i:=0x44cccccc44cccccc
def y4j:=0xaa00aa0088008800
def y4k:=0x88008800aa00aa00
def y4l:=0xffccccccffcccccc
def y4m:=0xffffffff22220000
def y4n:=0xcccccccc4444cccc
def y4o:=0xff00ff00cc00cc00
def y4p:=0xaaaa0000eeeecccc
def y4q:=0xcc88cc8800000000
def y4r:=0x88880000aaaaaaaa
def y4s:=0xcc88cc88ffaaffaa
def y4t:=0xffaa0000cc880000
def y4u:=0x55ffff00000000
def y4v:=0xffeeccccffeecccc
def y4w:=0xcc880000cccccccc
def y4x:=0xffaa0000
def y4y:=0x88cc88cc00000000
def y4z:=0xeeffcccceeffcccc
def y4A:=0xff550000ff550000
def y4B:=0xaaff0000
def y4C:=0x88cc0000cccccccc
def y4D:=0xaaff000088cc0000
def y4E:=0xffff00aaccee00aa
def y4F:=0x88cc00cc88cc00cc
def y4G:=0x8888cccc00000000
def y4H:=0xccff00ff00000000
def y4I:=0xcccc00cc00cc00cc
def y4J:=0x2222aaaaaaaaaaaa
def y4K:=0x3333ffff00000000
def y4L:=0x5555000044440000
def y4M:=0xff55ff00ff44ff00
def y4N:=0xaa00aaaaaa22aaaa
def y4O:=0xeeeeaaaaffffaaaa
def y4P:=0x88aa00aaaaaa00aa
def y4Q:=0xff00ff0055005500
def y4R:=0xff33ff3300000000
def y4S:=0xff0000aaff0000
def y4T:=0xaaaaaa00aaaa
def y4U:=0x5555ffff00000000
def y4V:=0xaaaa0000ffaaff00
def y4W:=0xcccccc0000cccc
def y4X:=0xcc0000ffff0000
def y4Y:=0xccff00ffcccc0000
def y4Z:=0x88cccc0088cccc
def y50:=0x5500ff005500ff00
def y51:=0xff33333300000000
def y52:=0xff00550055005500
def y53:=0xff000000cc0000
def y54:=0x88ee88ee88ee88ee
def y55:=0xff66ff66ff66ff66
def y56:=0x8282828282828282
def y57:=0xf4f4f4f4f4f4f4f4
def y58:=0x8ace8ace8ace8ace
def y59:=0xff08ff08ff08ff08
def y5a:=0x8aaa8aaa8aaa8aaa
def y5b:=0xff2aff2aff2aff2a
def y5c:=0xf000f000f000f000
def y5d:=0xafa0afa0afa0afa
def y5e:=0x888a888a888a888a
def y5f:=0xff02ff02ff02ff02
def y5g:=0xa8aaa8aaa8aaa8aa
def y5h:=0xff22ff22ff22ff22
def y5i:=0xafaaafaaafaaafaa
def y5j:=0xf5f0f5f0f5f0f5f0
def y5k:=0xcceecceecceeccee
def y5l:=0xaf00af00af00af00
def y5m:=0x8c8c8c8c8c8c8c8c
def y5n:=0xeaeaeaeaeaeaeaea
def y5o:=0x88008800880088
def y5p:=0xa8a8a8a8a8a8a8a8
def y5q:=0xa000a000a000a
def y5r:=0xf0faf0faf0faf0fa
def y5s:=0xcc44cc44cc44cc44
def y5t:=0x8a8a8a8a8a8a8a8a
def y5u:=0xa0a0a0a0a0a0a0a
def y5v:=0x9090000090900000
def y5w:=0xd4d44444d4d44444
def y5x:=0xdcdc0cccdcdc0ccc
def y5y:=0xd0005000d0005000
def y5z:=0x9010901090109010
def y5A:=0x9900110099001100
def y5B:=0x9090f0f09090f0f0
def y5C:=0x9900ff009900ff00
def y5D:=0x909000009090
def y5E:=0x9999000099990000
def y5F:=0xb010b010b010b010
def y5G:=0xbb110000bb110000
def y5H:=0x9090b0b09090b0b0
def y5I:=0x9900bb009900bb00
def y5J:=0xf4f44444f4f44444
def y5K:=0xd444d444d444d444
def y5L:=0xb0f00000b0f00000
def y5M:=0x6600660066006600
def y5N:=0x9988998899889988
def y5O:=0xd010d010d010d010
def y5P:=0xdd001100dd001100
def y5Q:=0xf2d0f2d0f2d0f2d0
def y5R:=0xf444f444f444f444
def y5S:=0x2222f2f22222f2f2
def y5T:=0xb000ff00b000ff00
def y5U:=0xbbff0000bbff0000
def y5V:=0xb000f000b000f000
def y5W:=0xb0f0b0f0b0f0b0f0
def y5X:=0xbb22bb22bb22bb22
def y5Y:=0x8800dd008800dd00
def y5Z:=0x6666aaaa6666aaaa
def y60:=0xbbbbaaaabbbbaaaa
def y61:=0xb0b03030b0b03030
def y62:=0x9999aaaa9999aaaa
def y63:=0xb030f030b030f030
def y64:=0xbb88bb88bb88bb88
def y65:=0xbb000000bb000000
def y66:=0x44cc44cc44cc44cc
def y67:=0xd0d05050d0d05050
def y68:=0xeeccffcceeccffcc
def y69:=0x2200aaaa2200aaaa
def y6a:=0xeeaaeeaaeeaaeeaa
def y6b:=0xffffff00ffffff0
def y6c:=0xcc4444cccc4444cc
def y6d:=0xf00000f0f00000f0
def y6e:=0xaaaaaa02aaaaaa02
def y6f:=0xc0c0cfc0c0c0cfc
def y6g:=0xaaaaaa08aaaaaa08
def y6h:=0xfffff000fffff00
def y6i:=0x33ff330033ff3300
def y6j:=0xf0ffff00f0ffff0
def y6k:=0xff0f0f00ff0f0f00
def y6l:=0xaaaa0000aaaa00
def y6m:=0xffffcc00ffffcc
def y6n:=0xaaaaaaccaaaaaacc
def y6o:=0xf2f2f2f0f2f2f2f0
def y6p:=0xc4c4c4ccc4c4c4cc
def y6q:=0xffff0a00ffff0a00
def y6r:=0xf4f4f4fcf4f4f4fc
def y6s:=0x8c8c8c0c8c8c8c0c
def y6t:=0xf0f0faf0f0f0faf0
def y6u:=0xf0f0ff00f0f0ff0
def y6v:=0xfffcff00fffcff00
def y6w:=0xfcfcfc00fcfcfc00
def y6x:=0xfc00fcfcfc00fcfc
def y6y:=0xffff0c0cffff0c0c
def y6z:=0xffffff0cffffff0c
def y6A:=0xffcfff00ffcfff00
def y6B:=0x3030fcfc3030fcfc
def y6C:=0xcfcfcf00cfcfcf00
def y6D:=0xcc0ccccccc0ccccc
def y6E:=0xc000ccccc000cccc
def y6F:=0xfffff0f0fffff0f0
def y6G:=0xf0ff0f00f0ff0f0
def y6H:=0xf00fff00f00fff0
def y6I:=0xcc00cc0ccc00cc0c
def y6J:=0xffff00f0ffff00f0
def y6K:=0xffff00ccffff00cc
def y6L:=0xc0c0f0f0c0c0f0f0
def y6M:=0xf3f3f0f0f3f3f0f0
def y6N:=0x8888880088888800
def y6O:=0xeeeeeecceeeeeecc
def y6P:=0xa0a0a000a0a0a00
def y6Q:=0x444444cc444444cc
def y6R:=0xf000f0f0f000f0f0
def y6S:=0xfcf0fcfcfcf0fcfc
def y6T:=0xc0c00000c0c0
def y6U:=0xc0ccccc0c0ccccc
def y6V:=0xffccff00ffccff00
def y6W:=0xcc000000cc00
def y6X:=0xff00cc00ff00cc00
def y6Y:=0xffcc0000ffcc
def y6Z:=0xff00ffccff00ffcc
def y70:=0xf0f00000f0f0
def y71:=0xf0f00000f0f0000
def y72:=0xcccc00cccccc00cc
def y73:=0x30f030f030f030f0
def y74:=0x55ffffcccccccc
def y75:=0x55ffffffaa0000
def y76:=0xccddffff00000000
def y77:=0xaaffffff550000
def y78:=0xffff00cc33ff00
def y79:=0x88ff0000ffff0000
def y7a:=0x88cccccc00cccccc
def y7b:=0x8800aaaaaaaaaaaa
def y7c:=0x88cc00cccccccccc
def y7d:=0x88aa00aaaaaaaaaa
def y7e:=0xbbbbbbbb00000000
def y7f:=0xaa002200aa00
def y7g:=0xdd88ffaadd88ffaa
def y7h:=0x5500ffaa5500ffaa
def y7i:=0xcc880000ffff0000
def y7j:=0x3322ffaa3322ffaa
def y7k:=0xcc880000ffaaffaa
def y7l:=0xcc880000ffaa0000
def y7m:=0xffaacc88ffaa
def y7n:=0xffaa0000ffeecccc
def y7o:=0xffffffff0044cccc
def y7p:=0xffffffff33220000
def y7q:=0xcccccccc0044cccc
def y7r:=0x88cc0000ffff0000
def y7s:=0x5500ffff00000000
def y7t:=0xffffffff4400cccc
def y7u:=0xaaffff0088cccc
def y7v:=0xaaff0000eeffcccc
def y7w:=0x88cc0000aaff0000
def y7x:=0x5555ffff4444cccc
def y7y:=0xffff00aa00aa00aa
def y7z:=0x5500ffaaffaaffaa
def y7A:=0xccee00aaffff00aa
def y7B:=0xffffffff000000
def y7C:=0xccffffff00000000
def y7D:=0x33ffffff00cccccc
def y7E:=0xaaff00ff88cc00cc
def y7F:=0xffff00ff00ff00
def y7G:=0xaa00ff00ff00ff00
def y7H:=0xaaff000088ff0000
def y7I:=0xaaaaaa22aaaaaa
def y7J:=0xff005500dd005500
def y7K:=0x88ff0000aaff0000
def y7L:=0xff22ffaaff00ffaa
def y7M:=0x5555000011110000
def y7N:=0x55005500ff00ff00
def y7O:=0x88008888888888
def y7P:=0xaa0000aaaa0000
def y7Q:=0xff55000055550000
def y7R:=0x22aa22aa22aa22aa
def y7S:=0xff00000000000000
def y7T:=0xaaaa000000000000
def y7U:=0xcc0000cccc0000
def y7V:=0x55550000ffff0000
def y7W:=0x33ff000033ff0000
def y7X:=0x33ff33ff00000000
def y7Y:=0xff33000033330000
def y7Z:=0x44444444cccccccc
def y80:=0xaa00aaffaaffaa
def y81:=0xff00ffcccccccc
def y82:=0xeeaacc00eeaacc00
def y83:=0x88888800888888
def y84:=0xeeaaeeaacc00cc00
def y85:=0xeeeeaaaacccc0000
def y86:=0x888888888888
def y87:=0xffff000000ff0000
def y88:=0xff000000ffff0000
def y89:=0x5555555500000000
def y8a:=0xaa00aa00aa00
def y8b:=0x550000ffff0000
def y8c:=0x440044cccccccc
def y8d:=0xffaaffaa00000000
def y8e:=0xcc88ffaacc88ffaa
def y8f:=0xaa0000ffff0000
def y8g:=0x880088cccccccc
def y8h:=0xccee00aaccee00aa
def y8i:=0xaa00aaffff00aa
def y8j:=0xaaffaaff88cc88cc
def y8k:=0xaa00aacceeccee
def y8l:=0xcccccc00000000
def y8m:=0xffffffff00cccccc
def y8n:=0xcc0000cccccccc
def y8o:=0xaaaaffff8888cccc
def y8p:=0xff0000ccffcccc
def y8q:=0x5555000000000000
def y8r:=0xff00ff00ff00
def y8s:=0xaa00aaaaaa00aa
def y8t:=0xaa00aa22aa22aa
def y8u:=0xff000033ff0000
def y8v:=0xaa00aa88aa88aa
def y8w:=0xff0000ccff0000
def y8x:=0xcc000000ff0000
def y8y:=0xeeee0000eeee0000
def y8z:=0xff00ff00ffaaffaa
def y8A:=0xffffffff00cc00cc
def s0_T:=0x7ffe7ffe7ffe7ffe
def s0_R:List Nat:=[0,1,2,3]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[],[0],[1],[2],[0,1],[0,2],[1,0],[1,2],[2,1],[0,1,2],[0,2,1],[1,0,1],[1,0,2],[2,1,0],[2,1,2],[0,2,1,2],[1,0,1,2],[1,0,2,1],[2,1,0,1],[2,1,0,2],[1,0,2,1,2],[2,1,0,1,2],[2,1,0,2,1],[2,1,0,2,1,2]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,15])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384]
def s0_QM:List Nat:=[1,32768]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 3 14 2 4 0x5555555 0xfffffff s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,2,5,20,262,14,17,227,744,10,15,4,32,6,7,1],[222,223,38,151,61,21,482,298,559,114,575,323,583,41,56,367],[29,159,31,182,183,234,235,9,192,244,13,25,11,24,100,190],[81,103,171,173,196,175,150,704,42,522,117,636,267,342,855,640],[641,642,639,486,824,126,125,756,128,55,204,760,576,762,88,162],[336,134,653,284,359,3,18,288,363,623,328,806,588,22,220,73],[127,701,700,104,813,887,105,82,447,80,341,577,34,87,138,8],[139,86,35,164,427,346,557,294,476,505,168,92,457,350,91,587],[224,69,44,201,67,411,412,174,97,72,541,542,231,258,440,571],[76,63,23,50,65,12,30,59,51,52]]
def s0_d_2:List (List Nat):=[[y1x,y2s,y2],[y35,yD,y2],[y54,y0,y2],[y7,y0,y55],[y56,yD,y2],[y7,y0,y36],[yv,y0,y2t],[yv,y0,y37],[yv,y57,y2],[y58,y0,y2],[yv,y38,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:11=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[y3,y4,y0,y2],[y7,y3,y0,y37],[y7,y6,y0,y2],[y3,y4,y0,y39],[yv,y4,y0,y2],[y1x,y3,yD,y2],[y3,y4,y0,y59],[y5a,y4,y0,y2],[y3,y4,y0,y5b],[y35,y4,y0,y2],[y3a,y3,y4,y2u],[y2v,y3,y4,y0],[y2v,y3,y4,y5c],[y2v,y3,y4,y2u],[y7,y0,y2s,y2],[y3b,y7,y0,y2],[y5d,y3,y4,y2],[yh,y7,y0,y1g],[y7,y3c,y0,y2],[y7,y3,y0,y2t],[yv,y0,y2,y1g],[yv,y6,y0,y2],[yv,y0,yD,y2],[y3,y4,y0,y36],[y5e,y4,y0,y2],[y3,y4,y0,y5f],[y5g,y4,y0,y2],[y3,y4,y3d,y5h],[yv,y4,y1L,y2],[yh,y5i,y4,y0],[yh,y3,y4,y1L],[yh,y3,y4,y5j],[yv,y5k,y0,y2],[yv,y3e,y4,y2],[yh,y5l,y4,y0],[yh,y5m,y0,y2],[yh,y1p,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=11) (nx:=s0_x_2) (dH s0_P 24 41 [0xb4d3b5b6d4d5d601b72d77d8d9dab5b8db3b91ba]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3:=t16 s0_d_3
theorem s0_n_3:37=s0_d_3.length:=rfl
def s0_d_4:List (List Nat):=[[yh,yc,y4,y0,y2],[yh,y3,y4,y0,y2],[y1x,y3,y4,y0,y2],[y3,y4,y5n,y0,y2],[y5o,y3,y4,y0,y2],[y3a,y3,y4,y0,y2],[y7,y3,y6,y0,y2],[y7,y6,y0,y2],[y7,y3,y0,yD,y2],[yh,y7,y4,y0,y2],[yh,y3,y4,y0,y9],[yh,y3,y4,y0,y1g],[y5p,y3,y4,y0,y2],[y3,y4,y0,y2s,y2],[y3b,y3,y4,y0,y2],[y5q,y3,y4,y0,y2],[y7,y3,y4,y0,y2],[yh,y3,y4,y5r,y2],[y3,y3c,y4,y0,y2],[y3,y4,y0,y39],[yh,y3,y5s,y0,y2],[yv,y3,y4,y0,y2],[yv,y4,y0,y2],[y3,y4,y6,y0,y2],[yh,y1M,y3,y4,y0],[yh,yJ,y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4:LN true s0_T 4 s0_d_4:=lSF (nl:=37) (nx:=s0_x_3) (dH s0_P 97 86 [0xdcbbbc4bdbe87dd2debddff00f01f028f039f04f05f067f07f08f095f0af0ba2f0cf0d5b0f0ef0f6bcbff100f11f12b865f13f14f154f16f17af18f19bef1a1,0xbbc0c18f1bf1cc2c3f1db6f1ef1ff204c1f21bf4bac4b1c4f22f233f241f25f26f27c5f28c6f29f2af2bc7]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4:=t16 s0_d_4
theorem s0_n_4:26=s0_d_4.length:=rfl
def s0_d_5:List (List Nat):=[[y7,y3,y4,y0,y2],[y3,y4,y6,y0,y2],[yh,y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5:LN true s0_T 5 s0_d_5:=lSF (nl:=26) (nx:=s0_x_4) (dH s0_P 82 70 [0xc8c9cacb1c6f2cf2df2ef2fb0f30b2b1b3c8caf31f32f33ccf34f35f36f37b2b1b3cdcecbcef38f39f3af3bc9cdf3cc0f3df3ef3fcff40f41f42f435f440f45b,0xf46f47f48f493f4af4bc36f4cf4daf4ef4ff509f51ccf52b9f5309d0f54d1f55f56d2]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
def s0_x_5:=t16 s0_d_5
theorem s0_n_5:3=s0_d_5.length:=rfl
def s0_d_6:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_6:LN true s0_T 6 s0_d_6:=lSF (nl:=3) (nx:=s0_x_5) (dH s0_P 24 51 [0xb4f57c5b2b3d1f58d2d01f59f5acf6b7f5bc72f5cf5df5e3c2]) s0_cfg s0_l_5 s0_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 7:=lSr s0_B s0_l_6 (by decide +kernel)

def s1_T:=0x7e7e7e7e7e7e7e7e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[],[0],[1],[0,1],[1,0],[1,0,1]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4,8,16,32,64]
def s1_QM:List Nat:=[1,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0,7,11,1,8,6,2,17,9,10,5,14]]
def s1_d_2:List (List Nat):=[[y7,y6,y0],[y3,y4,y3d],[y5t,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:3=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y7,y3,y4,y0],[y3,y4,y6,y0],[y5u,y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=3) (nx:=s1_x_2) (dH s1_P 4 4 [0x12]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3:=t16 s1_d_3
theorem s1_n_3:3=s1_d_3.length:=rfl
def s1_d_4:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4:LN true s1_T 4 s1_d_4:=lSF (nl:=3) (nx:=s1_x_3) (dH s1_P 12 13 [0x342516789ab0]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 5:=lSr s1_B s1_l_4 (by decide +kernel)

def s2_T:=0x7efe7efe7efe7efe
def s2_R:List Nat:=[0,1,2,3]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zC (mS (w:=8) s2_B s1_B s1_L (by decide +kernel)) zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[])]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[],[0],[1],[0,1],[1,0],[1,0,1]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s2_QM:List Nat:=[1,256,32768]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 9 9 7 13 3 8 0x1249249249 0x7fffffffff s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8]]
def s2_d_5:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5:LN true s2_T 5 s2_d_5:=lSF (nl:=0) (nx:=[]) (dH s2_P 11 14 [0x123456778ef30]) s2_cfg (LN0 true s2_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 6:=lSr s2_B s2_l_5 (by decide +kernel)

def s3_T:=0x7efefeee7efefeee
def s3_R:List Nat:=[0,1,2,3,4]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff000000ff000000,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zC (mS (w:=4) s3_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s3_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=16) s3_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=24) s3_B s1_B s1_L (by decide +kernel)) zN)))
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(2,[(0,0,1)]),(3,[(0,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(2,[(2,0,1)]),(3,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,1,2)]),(0,[(0,0,1),(3,4,0)]),(0,[(0,0,1),(0,4,2)]),(0,[(0,0,1),(3,4,2)]),(0,[(0,0,1),(1,0,1)]),(1,[(0,0,1),(1,0,1)]),(2,[(0,0,1),(1,0,1)]),(3,[(0,0,1),(1,0,1)]),(0,[(1,0,1),(2,0,1)]),(0,[(1,0,1),(0,0,2)]),(0,[(1,1,0),(3,1,2)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,1),(3,4,2)]),(1,[(2,0,1),(3,4,2)]),(2,[(2,0,1),(3,4,2)]),(0,[(2,1,0)]),(1,[(2,1,0),(3,4,2)]),(2,[(2,1,0),(3,4,2)]),(3,[(2,1,0),(3,3,2)]),(0,[(2,0,1),(0,4,2)]),(0,[(2,0,1),(1,4,3)]),(0,[(2,0,1),(3,4,2)]),(1,[(2,1,0)]),(0,[(2,1,0),(3,4,2)]),(3,[(2,1,0)]),(0,[(2,0,1),(3,0,1)]),(0,[(2,0,1),(0,0,2)]),(0,[(3,0,2)]),(0,[(2,0,1),(3,0,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,4,0)]),(0,[(0,1,3)]),(0,[(0,1,3),(3,4,0)]),(0,[(0,1,2),(3,4,2)]),(0,[(0,0,2),(3,1,2)]),(0,[(3,1,2),(1,4,0)]),(0,[(3,1,3),(3,4,0)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,0,3),(3,4,2)]),(0,[(0,0,1),(3,4,0),(1,5,3)]),(0,[(0,0,1),(0,4,2),(1,0,1)]),(0,[(0,0,1),(3,4,3),(3,5,2)]),(0,[(0,0,1),(3,4,2),(1,0,1)]),(0,[(0,0,1),(1,0,1),(3,4,5)]),(0,[(1,0,1),(2,0,1),(3,5,2)]),(0,[(1,0,1),(0,0,2),(3,1,2)]),(0,[(1,1,0),(3,1,3),(3,5,0)]),(0,[(1,0,1),(3,0,3),(3,5,2)]),(0,[(1,0,1),(3,4,3),(3,5,2)]),(3,[(2,0,1),(3,3,2)]),(0,[(2,1,0),(1,4,3)]),(0,[(2,0,1),(0,4,3),(3,5,2)]),(0,[(2,0,1),(3,4,3)]),(0,[(2,0,1),(0,4,2),(3,5,0)]),(0,[(2,0,1),(0,4,2),(3,5,3)]),(0,[(2,1,0),(0,4,3),(3,5,2)]),(0,[(2,0,1),(1,4,3),(3,4,2)]),(0,[(2,1,0),(1,4,3),(3,4,2)]),(0,[(2,1,0),(1,4,3),(3,1,0)]),(0,[(2,0,1),(3,4,2),(3,4,3)]),(0,[(2,1,0),(3,4,2),(3,4,3)]),(0,[(2,0,1),(3,4,2),(3,0,1)]),(0,[(2,1,0),(3,4,2),(2,0,1)]),(0,[(2,0,1),(3,0,2),(1,4,5)]),(0,[(2,0,1),(3,0,3),(3,5,2)]),(0,[(3,1,3),(3,4,2)]),(0,[(0,1,3),(3,4,0),(3,5,2)]),(0,[(0,0,3),(3,4,1),(3,5,2)]),(0,[(0,0,1),(3,4,3),(3,5,2),(1,0,1)]),(0,[(0,0,1),(1,0,1),(3,4,5),(3,6,2)]),(0,[(0,0,1),(1,0,1),(3,4,5),(1,6,3)]),(0,[(2,1,0),(3,4,2),(1,4,5)]),(0,[(2,1,0),(2,0,1),(1,5,3)]),(0,[(2,0,1),(1,4,3),(3,0,1),(3,6,2)]),(0,[(2,0,1),(1,4,2),(3,0,1),(3,6,5)])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[],[0],[3],[0,3]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30],[0,4,8,16,24,31])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s3_QM:List Nat:=[1,16,256,65536,0x1000000,0x80000000]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 92 92 63 26 6 64 (oL [0x41041041041041,0x41041041041041,0x41041041]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffff]) s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[15,11,41,3,7,22,24,35,12,40,21,9,60,105,100,147],[103,97,38,42,96,5,93,102,152,111,92,94,99,106,101,104],[107,148,66,142,110,86,109,1,108,158,160,208,113,139,23,25],[134,138,4,162,164,169,141,209,119,153,117,126,133,140,145,150],[155,31,8,16,17,98,136,204,61,112,151,218,146,124,263,265],[95,118,310,143,37,343,30,192,53,223,227,55,52,54,10,159],[39,236,13,14,161,163,206,210,116,183,121,187,188,267,120,127],[130,303,135,486,485,319,499,131,181,345,359,137,368,144,725,557],[558,224,230,235,239,184,233,238,6,172,381,36,252,49,166,165],[180,122,156,271,123,125,128,129,324,314,62,168,64,170,518,348],[178,349,355,357,189,194,195,552,69,221,316,229,576,406,240,232],[149,154,245,234,228,759,253,601,300,301,18,132,26,27,179,32],[33,34,211,217,220,237,43,256,45,47,273,50,280,51,287,2],[0,207,77,213,216,190,440,441,443,57,446,58,448,59,114,115],[458,459,631,462,469,471,304,305,308,484,320,264,322,676,506,645],[678,63,174,175,521,687,182,527,531,532,193,540,199,371,311,202],[203,205,384,385,730,219,562,222,74,393,400]]
def s3_d_2:List (List Nat):=[[y3f,y5v,y6],[y3,y12,y5w],[y2w,y12,y1y],[y3,y12,y5x],[y3,y5y,y3g]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2:=t16 s3_d_2
theorem s3_n_2:5=s3_d_2.length:=rfl
def s3_d_3:List (List Nat):=[[y5z,y6,y2,y1],[y5A,y6,y0,y1],[yO,y6,y0,y1],[y5B,y6,y2,y1],[y5C,y6,y0,y1],[yS,y6,y2,y1N],[yS,yO,y6,y1],[y3f,yS,y6,y1],[y5D,yS,y6,y2],[yO,y6,y0,y1N],[yO,y5E,y6,y0],[yk,yq,y6,y1],[yl,yC,y6,y0],[yw,yo,y6,y1],[y3,y12,y1y,y6],[yw,yC,y6,y0],[yi,y5F,y6,y1],[yi,y5G,y6,y0],[y5H,y6,y2,y1],[y5I,y6,y0,y1],[yw,y1z,y6,y0],[y3,yF,y1h,y4],[y3,yF,y4,y5J],[y3,yo,y5K,y1],[ya,yF,y1h,y4],[y3,y12,y3g,y1],[y2w,yo,y2,y1],[y3,y12,y1y,y26],[y2w,y1y,yo,y2],[y2x,yF,y1h,y4],[y3,yF,y5L,y4],[y3,y2y,y26,y1],[y3,y3h,y1h,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=5) (nx:=s3_x_2) (dH s3_P 9 19 [0xbfb5cdf0ac0c9c1c2c3]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3:=t16 s3_d_3
theorem s3_n_3:33=s3_d_3.length:=rfl
def s3_d_4_0:List (List Nat):=[[y7,yk,y6,y2,y1],[ya,yl,y4,y0,y1],[y7,yl,y6,y0,y1],[yy,y7,y0,y2,y1],[ya,y1A,y4,y0,y1],[yP,yx,y6,y0,y1],[y1O,y7,y0,y2,y1],[y1O,y3,y0,y2,y1],[yi,yx,y6,y0,y1],[y1O,yz,y0,y2,y1],[y1O,y6,y0,y2,y1],[yQ,yx,y6,y0,y1],[y1A,y7,y6,y0,y1],[yP,y1q,y6,y0,y2],[y1A,y3,y6,y0,y1],[y1A,y6,y0,y1],[yP,yc,y6,y0,y1],[y5M,y6,y0,y2,y1],[yP,y1r,y6,y0,y1],[yS,y3,y4,y2,y1],[yO,y3,y4,y0,y1],[yS,y3,y6,y2,y1],[yO,y3,y6,y0,y1],[yy,yS,y3,y2,y1],[yy,y3,y0,y2,y1N],[yy,yO,y3,y0,y1],[y7,yw,y6,y0,y1],[y7,yS,y6,y2,y1],[y7,yO,y6,y0,y1],[yy,y7,yS,y2,y1],[yy,y7,y0,y2,y1N],[yy,y7,yO,y0,y1],[yy,yS,y6,y2,y1],[yS,y6,y2,y1],[yy,y6,y0,y2,y1N],[yy,yO,y6,y0,y1],[yO,y6,y0,y2,y1],[yO,y6,y0,y1],[y5N,y6,y0,y2,y1],[y7,y2z,y6,y0,y1],[y2A,y4,y0,y2,y1],[ya,yk,y6,y2,y1],[ya,yl,y6,y0,y1],[y3,yo,y6,y2,yX],[y3,yo,yq,y6,y1],[y1x,yk,y6,y2,y1],[yc,yo,y6,y2,y1],[yi,yk,y6,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_0:LN true s3_T 4 s3_d_4_0:=lSF (nl:=33) (nx:=s3_x_3) (dH s3_P 43 98 [0x6e0cebbcfc06fd055e1f29c0d8b1cab1cab1fd057caf2af0ab6d9c1f53f54b3b6c3cfcaf0ac3bccae2b1b5dacaf0bc4f0c]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_1:List (List Nat):=[[y3,y12,yo,y6,y1],[y1B,yk,y4,y6,y2],[y3,y2B,y6,y2,y1],[y3,yq,y6,y0,y1],[y3,y2C,y6,y0,y1],[y3,yq,y6,y0,yX],[y3,yq,yC,y6,y0],[yc,yq,y6,y0,y1],[yi,yl,y6,y0,y1],[yx,yl,y6,y0,y1],[yc,yC,y6,y0,y2],[yi,yI,y6,y0,y2],[ya,yw,y6,y0,y1],[yc,y1P,y6,y0,y1],[y1O,yj,y0,y2,y1],[yc,y27,y6,y2,y1],[yc,y1z,y6,y0,y2],[y3,y2y,y6,y2,y1],[y3,y3i,y6,y0,y1],[y3,y5O,y6,y2,y1],[y3,y5P,y6,y0,y1],[y28,y29,y6,y0,y2],[yi,yc,yT,y6,y0],[yw,y3j,y6,y0,y1],[yU,y13,y6,y0,y1],[y2A,y1p,y0,y2,y1],[y2A,y6,y0,y2,y1],[y2a,y13,y6,y0,y1],[y3k,yw,y6,y0,y1],[y3,yo,y18,y2,y1],[y3,y4,y5Q,y2,y1],[y3,yk,y1Q,y4,y1],[y3,yk,yl,y4,y1i],[y3,yk,yl,y4,y1],[ya,yk,y4,y2,y1i],[y3,yF,yk,y4,y1i],[y3,yF,yk,y4,y1],[y3,yk,yl,yI,y4],[ya,yk,yl,y4,y1],[y3,yF,yk,yI,y4],[y1B,y3,yk,yl,y4],[yy,y3,yo,y2,y1],[yy,y3,yk,y2,y1],[ya,yS,y4,y2,y1],[ya,yl,y4,yo,y1],[ya,yw,y4,yo,y1],[y3,yk,y4,y5R,y1],[ya,y3,y4,y12,y1y]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_1:LN true s3_T 4 s3_d_4_1:=lSF (nl:=33) (nx:=s3_x_3) (dH s3_P 29 67 [0xf0dc2f2b66b2c5dbd06f96d0f2bc5dccaf2cf0ed19f97b1f0bb2fd058f55c2f98b4]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_2:List (List Nat):=[[y5S,y3,y4,yo,y2],[y3l,y3,yF,y4,y1],[y3,yk,y4,yq,y1],[y3,yo,y6,y2,y1],[ya,yk,y4,y2,yX],[ya,yk,y4,yq,y1],[ya,yF,yk,y4,y1],[y1B,ya,yk,y4,y2],[yw,y3,yk,y4,y1],[y3,yo,y26,y2,y1],[y2x,yk,y4,y2,y1],[y3,yF,y1h,y4,y2],[y3,y12,yo,y26,y1],[y2x,y1h,yk,y4,y2],[y3,yF,y1h,yk,y4],[y3,yF,y1h,y4],[y1B,y3,yF,yk,y4],[y3m,y3,y4,y1y,y2],[y3,y5T,yk,y4,y1],[yE,yk,y4,y2,y1],[yw,y3,y4,yo,y1],[y3,yq,y18,y0,y1],[y3,yq,y1s,y0,y1],[y3,y1j,yl,y4,y1],[y3,y1j,yI,y4,y2],[y3,yl,y5U,y4,y0],[y3,yl,yI,y4,y0],[y3,y2B,y1s,y2,y1],[y3,y2C,y1s,y0,y1],[y3,y1j,y1Q,y4,y1],[ya,y1j,y4,y2,y1],[y3,y5V,y1j,y4,y1],[y3,yF,y5W,y4,y1],[ya,y1Q,y4,y0,y1],[ya,yl,y4,y0,y1i],[yy,y3,y0,y2,yX],[yy,y3,y0,y2,y1i],[ya,yl,y4,y0,yX],[ya,y5X,y4,y0,y1],[y3n,y4,yq,y0,y1],[ya,yw,y4,yC,y0],[ya,yl,yI,y4,y0],[yy,y3,yq,y0,y1],[yy,y3,yl,y0,y1],[ya,yO,y4,y0,y1],[ya,yl,y4,yC,y0],[ya,y5Y,y4,y0,y1],[y3,yl,y1P,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_2:LN true s3_T 4 s3_d_4_2:=lSF (nl:=33) (nx:=s3_x_3) (dH s3_P 28 76 [0xb5fd059b5c6f2df2ef0ff99dddef2fbdf30f10f2fd2f2dd1f11b2f31f56fd05afd05bc5cac46]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_3:List (List Nat):=[[yw,y3,yI,y4,y0],[yE,yI,y4,y0,y2],[yw,y3,y4,yC,y0],[y3,yl,y4,y2D,y0],[y3,yl,y4,yC,y0],[y3,y1t,yl,y4,y1],[y3,y2E,yI,y4,y0],[yE,yl,y4,y0,y1],[ya,y1t,y4,y2,y1],[ya,y2E,y4,y0,y1],[y5Z,y4,y0,y2,y1],[yE,y1j,y4,y2,y1],[yE,y1Q,y4,y0,y1],[yi,y3,y4,y2y,y1],[yi,y3,y4,y3o,y0],[yE,y60,y4,y0,y2],[y3,y1t,y2b,y4,y2],[y3,yF,y1t,y4,y1],[y3,y3h,y61,y4,y1],[yi,y3,y1t,y4,y1],[y3p,y3,y4,y3o,y0],[yi,y3,y2b,y4,y0],[yw,y3,y1j,y4,y1],[y62,y4,y0,y2,y1],[yw,y3,y4,y1z,y0],[yw,y3,y63,y4,y1],[yw,y3,y2b,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_3:LN true s3_T 4 s3_d_4_3:=lSF (nl:=33) (nx:=s3_x_3) (dH s3_P 10 22 [0xc5c4c7c7f57f9af1272f0e]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4:List (List Nat):=((s3_d_4_0 ++ s3_d_4_1) ++ (s3_d_4_2 ++ s3_d_4_3))
theorem s3_l_4:LN true s3_T 4 s3_d_4:=(LNa (LNa s3_l_4_0 s3_l_4_1) (LNa s3_l_4_2 s3_l_4_3))
def s3_x_4:=t16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4:171=s3_d_4.length:=by decide +kernel
def s3_d_5_0:List (List Nat):=[[y7,y3,y6,y0,y2,y1],[y7,y3,yk,y4,y2,y1],[y7,y3,yl,y4,y0,y1],[ya,yK,y3,y0,y2,y1],[ya,y7,y6,y0,y2,y1],[ya,yK,y7,y0,y2,y1],[y7,y6,y0,y2,y1],[ya,y7,y4,yo,y2,y1],[ya,y7,y4,y0,y2,yX],[ya,y7,y4,yq,y0,y1],[ya,yx,y4,y0,y2,y1],[ya,yP,y4,y0,y2,y1],[yE,y7,y4,y0,y2,y1],[yP,yx,y3,y4,y0,y1],[yx,y7,y6,y0,y2,y1],[yE,yz,y4,y0,y2,y1],[yE,y3,y4,y0,y2,y1],[yx,y3,y6,y0,y2,y1],[yx,y6,y0,y2,y1],[yi,yx,y3,y4,y0,y1],[y1A,y7,y3,y4,y0,y1],[yP,y7,y6,y0,y2,y1],[yG,y3,y4,y0,y2,y1],[yP,y1q,y3,y4,y0,y2],[y1A,y3,y4,y0,y1],[yP,y3,y6,y0,y2,y1],[yP,y6,y0,y2,y1],[yP,yc,y3,y4,y0,y1],[yy,y3,y4,y0,y2,y1],[ya,y3,y6,y0,y2,y1],[yy,y7,y3,y0,y2,y1],[yy,y3,y6,y0,y2,y1],[yy,y3,y0,y2,y1],[ya,y7,y4,y0,y2,y1],[y7,yc,y6,y0,y2,y1],[yi,y7,y6,y0,y2,y1],[yy,y7,y6,y0,y2,y1],[yy,y7,y0,y2,y1],[yy,y6,y0,y2,y1],[y7,y1r,y6,y0,y2,y1],[yQ,y7,y6,y0,y2,y1],[y7,y3,y18,y0,y2,y1],[y3,y64,y4,y0,y2,y1],[y7,yw,y3,y4,y0,y1],[ya,yJ,y4,y0,y2,y1],[y3,yk,y4,y6,y2,y1],[y3,yl,y4,y6,y0,y1],[ya,yK,y6,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_0:LN true s3_T 5 s3_d_5_0:=lSF (nl:=171) (nx:=s3_x_4) (dH s3_P 182 29 [0xab8bfbbc0b8e1af135f14d3fd25ff15ae98f130d3fd0380f14055fd1b65e04b6f9b5b65d3d30e2f9c5f58f9dfd1bcf9ef9eb656e0b5f9ee15624b3b9f32c4d3f,0x9fb60e3b2fa0fa0c2fd115c5b9f32fa0fa05fa1cdcb5fa2fa2b6566b26fd1c1c96fa2e16e00cd8be0f0e0fd1c6b1e1d4e0aad1fa3fd1c8b1e0fa4fa5dff2dfa6,0xb1e35cd6fa7b3add5f336fa8b1e0f2ffd1d0f59f56fd1d1b1e5f12b1f5acbfd1d4f34f5bf5cfd1c3f00fa9fd1d6faab1e15cbc9f356fd1d9b5f36620f1600bff,0x1c0d5b1fabfacfd287f01d5fd1dc]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5_1:List (List Nat):=[[ya,y3,yo,y6,y2,y1],[y3,yo,y6,y2,y1],[yG,y3,y6,y0,y2,y1],[ya,y3,y6,y0,y2,yX],[ya,y3,yq,y6,y0,y1],[y3,yq,y6,y0,y2,y1],[y3,yq,y6,y0,y1],[ya,yc,y6,y0,y2,y1],[ya,yJ,y6,y0,y2,y1],[y28,y3,y4,y0,y2,y1],[yi,y3,yp,y6,y0,y1],[yi,yc,y3,y6,y0,y1],[yQ,yc,y3,y4,y0,y1],[yx,yc,y6,y0,y2,y1],[yG,yc,y6,y0,y2,y1],[yE,y3,y6,y0,y2,y1],[y28,y3,yd,y0,y2,y1],[y28,y3,y6,y0,y2,y1],[yi,yc,y4,y6,y0,y1],[yi,yc,y6,y0,y1],[yQ,yc,y4,y6,y0,y1],[y3,y1P,y6,y0,y2,y1],[yU,y4,y6,y0,y2,y1],[yw,y3,y4,y6,y0,y1],[yi,y3,y4,y1r,y0,y1],[yi,y19,y6,y0,y2,y1],[yi,yv,y6,y0,y2,y1],[yU,y3,y6,y0,y2,y1],[yU,y6,y0,y2,y1],[yi,y3,yT,y6,y0,y2],[yw,y4,y6,y0,y1],[yi,y3,y1r,y6,y0,y1],[yQ,y3,y4,y1r,y0,y1],[y3,y4,y2z,y6,y0,y1],[yQ,y3,y1P,y0,y2,y1],[y3,y19,y4,y0,y2,y1],[yQ,y3,y4,y2D,y0,y2],[y3,y4,y2z,y0,y1],[yG,y3,y4,yo,y2,y1],[ya,y3,y4,yo,y2,yX],[y3,yk,y4,y2,y1i],[ya,y3,y4,yo,yq,y1],[y3,yk,yl,y4,y2,y1],[y3,yk,yl,y4,y1],[ya,yK,y3,yo,y2,y1],[ya,yK,y3,yk,y2,y1],[ya,y1x,y4,yo,y2,y1],[ya,yc,y4,yo,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_1:LN true s3_T 5 s3_d_5_1:=lSF (nl:=171) (nx:=s3_x_4) (dH s3_P 197 121 [0xf138fd1ddf0bf37fd1defadd4b8fabd6f17fd1e0fd28cf02fd28efd1e2fd13855faef18f3866f37f03f39f140f0df0bf03f115b4f3afaff3afb0facf0df0dfd1,0xecfd298f0de15d6b4f045f17f3afb1fd1ee0e4f5d1b32e0fd1f0cdf5855f05b4f5766f3bcef39606fd1f5cff39f29f5e1b3c6b311f5ff5f1d82fd2a2f5ff5f11,0xf5ff5ff5ede1b5adeaf0daf16bda15f5dfb2c66fb3b3fb4fb5fd2a7fb6fb66e1fb6e1fb2fb30d8fd152f60f61f610bdf61f6111f61f611e0f3c122fd041e1daf,0x62b7f06fd2acf37f19c7f1afd2aefd132fb7fb87f637e0f0bb7f1bf1af64fd133f6597fb9f55f3dfbaf66f3efd2b3fbbfd162f67fd2b9f018fadf1bd6]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5_2:List (List Nat):=[[ya,yJ,y4,yo,y2,y1],[ya,y3,y4,y12,yo,y1],[y1B,yK,y3,yk,y4,y2],[y3l,y3,yk,y4,y2,y1],[ya,y3,yk,y4,y2,y1],[ya,yk,y4,y2,y1],[yc,y3,yk,y4,y2,y1],[yi,y3,y4,yo,y2,y1],[y1x,y3,yk,y4,y2,y1],[y3,yF,yk,y4,y2,y1],[y3,yF,yk,y4,y1],[y1B,y3,yk,y4,y2],[y3m,y3,y4,yo,y2,y1],[yc,y3,y4,yo,y2,y1],[yi,y3,yk,y4,y2,y1],[ya,yU,y4,y0,y2,y1],[ya,y3,y18,y0,y2,y1],[ya,y3,y4,y2B,y2,y1],[ya,y3,y4,yq,y0,y1],[ya,y3,y4,y2C,y0,y1],[yG,y3,y4,yq,y0,y1],[yG,y3,y4,yC,y0,y2],[yG,yv,y4,y0,y2,y1],[yG,y3,y18,y0,y2,y1],[yG,y3,y4,y27,y2,y1],[y3,y1j,y4,y2,y1],[y3,yl,y4,y0,y1],[yG,y3,y4,y1z,y0,y2],[y3,y1Q,y4,y0,y1],[yG,yK,y3,y0,y2,y1],[ya,y3,y4,yq,y0,yX],[y3,yl,y4,y0,y1i],[ya,yK,y3,y0,y2,yX],[ya,yK,y3,y0,y2,y1i],[y3,yl,yI,y4,y0,y2],[ya,yc,y4,yq,y0,y1],[ya,yJ,y4,yq,y0,y1],[ya,y3,y4,yq,yC,y0],[y3,yl,yI,y4,y0],[ya,yK,y3,yq,y0,y1],[ya,yK,y3,yl,y0,y1],[ya,yx,y4,yq,y0,y1],[ya,yc,y4,yC,y0,y2],[ya,yJ,y4,yC,y0,y2],[ya,yl,y4,y0,y2,y1],[yc,y3,yl,y4,y0,y1],[yi,y3,y4,yq,y0,y1],[yc,y3,y4,yq,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_2:LN true s3_T 5 s3_d_5_2:=lSF (nl:=171) (nx:=s3_x_4) (dH s3_P 208 81 [0xf17f1bfbcf02f68b7fd15afd15eb7f30f3fdbfd0437f55b8f69fbdb8be7f9a7fbef01b8f2ef01fd16afd216fbff1cfd217f6afd219fd218f6bf06fd2c5b8f40f,0x41fc07fc1fc2fd21f9f69fc3f6a7799fc4fd21dfc5f0cfd2ce7f6377dbf6bf0c7b7f06fd2cffc6dafd2d0d67fd2d1d276f1df1ddadcf6cc8f1d8c7fd17ec7fd1,0x7fb7e3f4200fd044fd1560fd2d6dc0b7f430fc7f6c0f6dfd2d4fc8f6d5fd04655f44dcf45f448f43c7fc9fd139f10fca7fcb79e3f450fd047fc9fc7fd13bf6ef,0xd048e1f36fd2dbfb0fd2def030fd049f1afc8f6ffccfcdfcd22fcdfcdf1ef3efcefd25ef46fd16bfd18cfd2e3fd04b0b4f1ff3a0fd23af1100fd04cf64fd13df,0x70f97e1f47fd04ef66fcefcffd0e7fd193fd16cfd2ead50faf0f04fb10f71f7200fd2eddcfd2ee0b4]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5_3:List (List Nat):=[[yi,y3,yl,y4,y0,y1],[y3,yl,y19,y4,y0,y1],[yQ,y3,yl,y4,y0,y1],[ya,y3,yl,y4,y0,y1],[ya,yl,y4,y0,y1],[yc,y3,yI,y4,y0,y2],[yi,y3,y4,yC,y0,y2],[yx,y3,yl,y4,y0,y1],[yE,y3,y4,yC,y0,y2],[y3,y65,yl,y4,y0,y1],[y3p,y3,y4,yC,y0,y2],[yc,y3,y4,yC,y0,y2],[yi,y3,yI,y4,y0,y2],[ya,yy,y3,y0,y2,y1],[ya,yy,y4,y0,y2,y1],[ya,y2c,y3,y0,y2,y1],[ya,yJ,yc,y4,y0,y1],[ya,yc,y18,y0,y2,y1],[ya,y2c,yj,y0,y2,y1],[ya,y2c,y4,y0,y2,y1],[ya,yi,yc,y4,y0,y1],[ya,yw,y3,y4,y0,y1],[ya,y3n,y4,y0,y2,y1],[ya,y1a,y4,y0,y2,y1],[ya,yJ,yN,y4,y0,y2],[ya,yw,y4,y0,y1],[ya,yJ,yp,y4,y0,y1],[ya,y19,y4,y0,y2,y1],[ya,y3,y13,y4,y0,y1],[yx,y3,y18,y0,y2,y1],[yi,yc,y3,y18,y0,y1],[yc,y3,y4,y27,y2,y1],[yc,y3,y4,y1z,y0,y2],[yG,y66,y3,y0,y2,y1],[yc,y3,y1t,y4,y2,y1],[yc,y3,y2b,y4,y0,y2],[yE,y29,yd,y4,y0,y2],[yE,y3q,y3,y4,y0,y2],[yE,y3,y4,y67,y2,y1],[y3,y1t,y4,y2,y1],[yE,y3,y4,y3i,y0,y1],[y3,y2E,y4,y0,y1],[yE,y29,y3,y4,y0,y2],[yc,y3,y4,y1P,y0,y1],[yi,y3,yp,y4,yT,y0],[yi,yc,y19,y4,y0,y1],[yc,y3,y19,y4,y0,y1],[yi,yv,yc,y4,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_3:LN true s3_T 5 s3_d_5_3:=lSF (nl:=171) (nx:=s3_x_4) (dH s3_P 179 15 [0x2fd2efc6f482f492f0e9fd1692f73d5fd0e2f74d5f5efd04ff4afd0e1f4bfd04fe100fd243f75f390f6dfd2f20fd19d2f6cfd2f4f0424f0fb1b1f3dfd235f47f,0x1efd23cb1b1fd161fd2e1fd192fd18bfd2e8f2ef74fd23ec1fd17afd19efd19800f76fd10efd24af77fd1b301bb004f20d00f4cbd5fd050f1ff710600f78bd1f,0xd051fd0b90f79fd051e111f21f72bb1e0fd052fd16f0fd197f7a51f44fd2f8f05f45fd2f9f57f7afd2f8fd2eefd2f9fd1a4fd1a51e0fd24ffd250fd0fb0f3bf0,0x68c7fd2fdc7fd2f2fd148fd0f47fd1a4f7b7fd25477fd0ff77ce00fd053fd2fd0fd19dfd149f772fd2fbfd054fd0542fd3012fd257fd054fd05444fd300fd302,0xfd2fc0de0e0144]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5_4:List (List Nat):=[[yi,yc,y3,y4,yT,y0],[yi,y3,y4,y27,y2,y1],[yi,y3,y4,y1z,y0,y2],[yG,y19,y4,y0,y2,y1],[yG,y3,y4,yT,y0,y2],[yw,y3,y4,y3j,y0,y1],[yi,y3,y4,y2D,y0,y2],[yQ,yv,y4,y0,y2,y1],[yQ,y3,yN,y4,y0,y2],[yU,y3,y13,y4,y0,y1],[yi,y3,y1C,y4,yT,y0],[y2a,y3,y13,y4,y0,y1],[yw,y3,y4,y68,y0,y1],[y3k,yw,y3,y4,y0,y1],[y69,y3,y4,yT,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_4:LN true s3_T 5 s3_d_5_4:=lSF (nl:=171) (nx:=s3_x_4) (dH s3_P 36 92 [0xfd2ef4d8c7fd303c70f7cf21f7211f22fd303fd2edf2a0f4c00f7c2e0d92e1fd0a72fd104f6011f22fd3060fd307]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5:List (List Nat):=((s3_d_5_0 ++ s3_d_5_1) ++ (s3_d_5_2 ++ (s3_d_5_3 ++ s3_d_5_4)))
theorem s3_l_5:LN true s3_T 5 s3_d_5:=(LNa (LNa s3_l_5_0 s3_l_5_1) (LNa s3_l_5_2 (LNa s3_l_5_3 s3_l_5_4)))
def s3_x_5:=t16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5:207=s3_d_5.length:=by decide +kernel
def s3_d_6_0:List (List Nat):=[[ya,y7,y3,y4,y0,y2,y1],[ya,y7,y4,y0,y2,y1],[ya,y3,y4,y0,y2,y1],[yx,y7,y3,y4,y0,y2,y1],[yx,y3,y4,y0,y2,y1],[yP,y7,y3,y4,y0,y2,y1],[yP,y3,y4,y0,y2,y1],[y7,y3,y4,y6,y0,y2,y1],[y7,y3,y6,y0,y2,y1],[y7,y6,y0,y2,y1],[y7,yc,y3,y4,y0,y2,y1],[yi,y7,y3,y4,y0,y2,y1],[ya,y3,y4,y6,y0,y2,y1],[ya,y3,y6,y0,y2,y1],[yc,y3,y4,y6,y0,y2,y1],[yc,y4,y6,y0,y2,y1],[yi,y3,y4,y6,y0,y2,y1],[yi,y3,y6,y0,y2,y1],[y3,y4,y1r,y6,y0,y2,y1],[y3,y4,y1r,y0,y2,y1],[yQ,y3,y4,y6,y0,y2,y1],[yQ,y3,y4,y0,y2,y1],[ya,y3,y4,yo,y2,y1],[y3,yk,y4,y2,y1],[yG,ya,y3,y4,y0,y2,y1],[yG,y3,y4,y0,y2,y1],[ya,y3,y4,y0,y2,yX],[ya,y3,y4,yq,y0,y2,y1],[ya,y3,y4,yq,y0,y1],[y3,yl,y4,y0,y2,y1],[y3,yl,y4,y0,y1],[ya,yK,y3,y4,y0,y2,y1],[ya,yK,y3,y0,y2,y1],[ya,yc,y3,y4,y0,y2,y1],[ya,yc,y4,y0,y2,y1],[ya,yJ,y3,y4,y0,y2,y1],[ya,yJ,y4,y0,y2,y1],[ya,y3,yp,y4,y0,y2,y1],[ya,yi,y3,y4,y0,y2,y1],[yx,yc,y3,y4,y0,y2,y1],[yc,y3,y4,y18,y0,y2,y1],[y3,y4,y6a,y0,y2,y1],[yG,yc,y3,y4,y0,y2,y1],[yE,y3,yd,y4,y0,y2,y1],[yE,y3,y4,y0,y2,y1],[yi,y3,yp,y4,y0,y1],[yi,yc,y3,y4,y0,y1],[yG,yi,y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6_0:LN true s3_T 6 s3_d_6_0:=lSF (nl:=207) (nx:=s3_x_5) (dH s3_P 915 39 [0xbfd7f7dbaf7ef4dfd2cbf15b9b68d7d7b9fd12bf0af7fc1fd202c3b3fd203b6fd12ef7ff7fbcb5fd204fd205f7fe38ef613f63f43bcfd135bab2c2fb90fd2d8f,0xd2d9fd013e1b2ba4e1cbf6fc9bcfd1354fd13e4befd013e1ba4e0fd20eb5f17b24d10e0bafd141bae0fd014e1b2ba4e2fa44fd212dff5df16b5f17dd4fd1464f,0xd014e144f33b9f36b9f2ff56f59f12aacbdffd20bfbdfd14cf36ae1f0055fd14efc0d3d3fd2ecae1f5bf5cf35ae3c2c955d1f16fd208fd20cd3d3fbcfbeae1f3,0xc55f80fd221d3d3fd222ae96e14e00e0ddf01f43f00d54fd2f4f1abe4f34aafd158b0f3ef23f7ab9d2fd12eb9aa8f07f07d4d4f02d4dbc8f44f42f03f11fd22c,0xf18f45fd22ffd230f15d2d4d4b4c6fd231fcbd4e1cbc8fd302f00b4b0f68f0fb0bddef6fc9f76fd308fd309fd30af81f81f68b0110b4f81f81b0b0ceb0f241e2,0xcff81e1b01f41f7100b0b0f23fd310f34f67cef04d93c8f54f53fd245fd246c833b0b0f82f82f04b011da1fd317f1af67f82f82f0fb0f24b0b011fd0ab1e0f82,0xe111f3c1f66fd17a1c8fd0ab11f4e1e0fd1411fc21e00b0d9fd01ce1f4e1e2fd01ce111f41f2911fd24bf80cffd16ff4e1f4ffb8fb70fd01de1f4e1e3fd0b01f,0xd24fbd1f3f1fd01de111c1f7df02fd158db8e0f65fd251f1bfd321f1bf3dfd185fd186fd250f83f06fd183f06fd253fd323fd324c1f02f4afd188fd0ba8f30f3,0x1f7cfd25af69fd32bfd25bfd18df84e0fd0bfbbf40f64f1cfbff84f6af85f85fd192fd260f86f86fd330fd0c4f84e0fd0c5fd0c6f85f85fd265fd197fd263fd2,0x64f86f86fc1fd335fd198f85f85fc4fd336f86f86fd2687e2fd269f0c8fd26bf2b0fd26dc8f50f650d00dcf2c4f871f50e2fd0d4f50fd342d00fd1a50e2fd0d7,0xfd345c8f88f50e1b34f181f19e2f83f19fd1830e2f100fd1aafd26c0fd343b3f18f89fd1acf19f190e1f19e1f033b7fd185d00e0fd1adbc0f1ef46c3f7ef42f,0x3ef110e0b7e2f3db7fd186fd26ff100fd1aa0fd0e1fd34bfd1b1c3f42f1ffd1b3f70f46b7b7fd284fb4b7e13f25f251fd160f74f4bf25f25f9c4e0f259e1fd19,0xff252e1fd1ba22f269e32e1f4bf8a2f4cc0d6fd161f49f739e2fd28f22fd35ffd0f32f26fd3619e3f7722fd3639e1fd36422fd2969e3f339fd18ff25f9f2fd35,0xc8f1c0f490fd28db6d2fd0f9fd1c9f12b6fd14cb8b8f4ab8fcff88fd27af1ffd1b7fd1bffa7f89fd281fd355fd35dd2d4b8fd0b9fd27bf79f6efd282b8e10e04,0xf08fd0c93f483fd0f7f0cfd299b40f510e1bcb41f8bf300e0f1e0f47bcf7bfd29cfd29df8bf8bf510e1f8cf8be1004fd02cfd1993f9d3fd1c70fd29fc6f51fd1,0x24c61f8df310e1f460fd0e7fd1a8fd2a1f8df8df510e0fd1040fd2a3fd1060f8de10011fd02efd1910f9b0fa1bcfd1a8fd1060e011f09f6b0f780fd0f2f13fd,0x2690fb5f8c00ddf14fd2d8fd13edef14f872f7b11fd10a1bdfd154fd19b2fd1a2f8ef8e1e40f8ee11e5f8ee144f08f32f480fd10cf87fd10df761e0fd030fd37,0xb0fd37c0fd356c5fd37afd1cdfd110f8fc544f0510e1f52e2fd112f52fd3800e2fd1140fae0e1fd0f40fd343c4f05fa8fa5f52f520e1fd11600f8ff52e100f38,0xf3f0e2f90f903e1f91befbaf04fa633f90f9033f90f90f26f4b9bdbefd119fd11abdfd11b00f92f923e1fd11c33befd10afd37dfd383f92f9233f0fcef24f8cf,0xa9f92f9211f09fd11df780fd11ef93f2c0fd120]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_d_6_1:List (List Nat):=[[yi,y3,y19,y4,y0,y2,y1],[y3,y19,y4,y0,y2,y1],[yQ,yi,y3,y4,y0,y2,y1],[yi,yv,y3,y4,y0,y2,y1],[yU,y3,y4,y0,y2,y1],[yi,y3,y4,yT,y0,y2],[yw,y3,y4,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6_1:LN true s3_T 6 s3_d_6_1:=lSF (nl:=207) (nx:=s3_x_5) (dH s3_P 129 75 [0xf93f4f4f382fd38ef54fd11922f2621f4ff41f13f21f21fd11a2e04e09f21e1f8a9902e4f382f21e12200d90fd122f4ffd123f3f1f3b2f2cfd1234fd2c342be2,0xf53fd11bfd27004e2fd1d29f1de14e5fd0a7d8f60fc5fd1d2f1df1d44f1de1fd120fd38ef3bfd2c30e2f22e1f913dafd1d3fd11c3f913e0f22f22fd1263f22f2,0x23e1fd1f6fd128fd129fd397f20e33e1f37f2af62fd101fd105faaf20e13e1f20e13e2f20e2]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_d_6:List (List Nat):=(s3_d_6_0 ++ s3_d_6_1)
theorem s3_l_6:LN true s3_T 6 s3_d_6:=(LNa s3_l_6_0 s3_l_6_1)
def s3_x_6:=t16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6:55=s3_d_6.length:=by decide +kernel
def s3_d_7:List (List Nat):=[[y7,y3,y4,y0,y2,y1],[y3,y4,y6,y0,y2,y1],[ya,y3,y4,y0,y2,y1],[yc,y3,y4,y0,y2,y1],[yi,y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_7:LN true s3_T 7 s3_d_7:=lSF (nl:=55) (nx:=s3_x_6) (dH s3_P 267 10 [0xbfbbc0b4c6f75d7e5f15b9bae1b6f0afc6f2bf4de1f96d0c1b3f05c3bfbbb4c6d7e1bcbabacefd0d4f4df4dfd10cd7e1fd09dbabab5f32f4df4df98d7e94e1c1,0xb3f05c3c4b2f24cff24f75cff07e3c2c5b0b0f2ad9f99f88f23f23f8ffd112c4c0b2f07e3f29d8b0b0cdcbf58fd110f23f23f10fcaf07e5c9beb0e1f0ed1f89f,0x6ef23e1fccf1ef07e91e1bfbbd7c4b2f078e6fa38f62f2ddff27f79f27ccf27f27ddf33fd0b0fd0b1fd0e2f1ff28f16f28f94f28f28f70f47fd11ef93bfbbc4b,0x2f59f12f838e3f5af00f27f27f34f5bf48f26f28f28f8af4c8e1f5cf27f27f35f49f28f28f738e90e4f3cb9f80f31d5dff7df7ef08e5ccf1ccc3e5bcc2c5f5af,0xf4af08e1bacce2f1c3e1f08e1cce2d63e2f08e800cccc33d2dff02dbc8d1f18fd0fe3e0f09e53f403e7f033fc3b5cdcbf35fbbf2ef09e13d63e5f09e13f403,0xe7f09e83e3]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
def s3_x_7:=t16 s3_d_7
theorem s3_n_7:5=s3_d_7.length:=rfl
def s3_d_8:List (List Nat):=[[y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_8:LN true s3_T 8 s3_d_8:=lSF (nl:=5) (nx:=s3_x_7) (dH s3_P 28 63 [0xbfbbc0c1f95e1f15ccccc3b2f94f94bef95e1b3ccccb9c9f94f94c2f95e93e1]) s3_cfg s3_l_7 s3_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 9:=lSr s3_B s3_l_8 (by decide +kernel)

def s4_T:=0x8e8e8e8e8e8e8e8e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,128]
def s4_QM:List Nat:=[1,16,32,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[]
def s4_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=lSr s4_B s4_l_3 (by decide +kernel)

def s5_T:=0x80ee80ee80ee80ee
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=4) s5_B s4_B s4_L (by decide +kernel)) zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[],[0]],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,4,8,32,64,128,32768]
def s5_QM:List Nat:=[1,16,256,512,1024,2048,4096,8192,16384]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0]]
def s5_d_4:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4:LN true s5_T 4 s5_d_4:=lSF (nl:=0) (nx:=[]) (dH s5_P 2 3 [0xe3]) s5_cfg (LN0 true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 5:=lSr s5_B s5_l_4 (by decide +kernel)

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
def s6_d_2:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 3:=lSr s6_B s6_l_2 (by decide +kernel)

def s7_T:=0xaaacaaacaaacaaac
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s6_B s6_L (by decide +kernel)) zN
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[],[2]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[4,8,32,128,512,2048,8192,32768]
def s7_QM:List Nat:=[1,2,16,64,256,1024,4096,16384]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0]]
def s7_d_3:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=0) (nx:=[]) (dH s7_P 1 1 [0x0]) s7_cfg (LN0 true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=lSr s7_B s7_l_3 (by decide +kernel)

def s8_T:=0x2aaaaafc2aaaaafc
def s8_R:List Nat:=[0,1,2,3,4]
def s8_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xcccccccccccccccc,5,[3,4,2,0],true),(0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true),(0x3333333333333333,4,[0,2,3,4],false),(0xc0c0c0c0c0c0c0c0,4,[3,4,0],true),(0x33003300330033,3,[0,2,4],false),(0x333300003333,3,[0,2,3],false),(0xf000f000f000f,3,[0,1,4],false),(0xf0f00000f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mS (w:=1) s8_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) s8_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=4) s8_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s8_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=6) s8_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s8_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s8_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s8_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s8_B s6_B s6_L (by decide +kernel)) zN))))))))
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(0,0,1)]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(7,[]),(0,[(1,0,2)]),(0,[(2,0,3)]),(0,[(3,1,2)]),(0,[(0,2,3)]),(8,[]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,0,1),(0,4,2)]),(0,[(0,0,1),(2,4,3)]),(0,[(0,0,1),(1,0,1)]),(0,[(1,0,1),(0,0,2)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,1),(2,4,3)]),(0,[(2,0,1),(1,4,2)]),(0,[(2,1,0),(3,4,2)]),(0,[(2,0,1),(0,0,2)]),(0,[(2,1,0),(2,0,3)]),(0,[(0,0,3),(3,4,0)]),(0,[(0,1,3),(3,4,0)]),(0,[(0,0,2),(0,4,3)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,2),(2,4,3)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,0,2),(1,0,2)]),(0,[(0,0,2),(1,0,3)]),(0,[(0,0,2),(2,0,3)]),(0,[(0,0,2),(1,2,3)]),(0,[(0,0,2),(2,2,3)]),(0,[(1,0,3),(0,4,2)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,0,3),(3,4,1)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,3),(2,4,2)]),(0,[(2,1,3),(3,4,2)]),(0,[(2,0,3),(3,0,2)]),(0,[(2,0,3),(3,0,3)]),(0,[(2,0,3),(1,2,3)]),(0,[(2,0,3),(3,2,3)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,1,3),(3,4,0)]),(0,[(3,1,3),(1,4,2)]),(0,[(3,1,2),(1,4,3)]),(0,[(3,0,3),(3,4,2)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(3,4,2)]),(0,[(0,2,3),(1,2,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(1,0,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(1,2,3),(2,2,3)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,2,3),(3,4,0)]),(0,[(2,3,2),(3,4,0)]),(0,[(2,2,3),(3,2,3)]),(0,[(0,0,1),(0,4,2),(1,0,1)]),(0,[(0,0,1),(1,0,1),(2,5,3)]),(0,[(2,0,1),(1,4,3)]),(0,[(0,0,2),(3,4,0),(1,5,1)]),(0,[(0,0,2),(0,4,3),(1,2,3)]),(0,[(0,0,2),(2,0,3),(1,5,1)]),(0,[(0,0,2),(2,0,3),(1,2,3)]),(0,[(0,1,3),(1,3,2),(3,4,5)]),(0,[(0,0,2),(1,2,3),(1,0,5)]),(0,[(2,1,2),(3,4,0),(1,2,3)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,1,3),(3,4,2),(1,2,3)]),(0,[(0,2,3),(2,0,4),(1,2,3)]),(0,[(0,2,3),(1,2,3),(3,4,5)]),(0,[(0,2,3),(1,2,3),(1,0,5)]),(0,[(0,2,3),(1,2,3),(3,1,5)]),(0,[(1,2,3),(2,0,4),(1,5,1)]),(0,[(1,2,3),(2,1,4),(3,5,0)]),(0,[(1,2,3),(3,0,4),(1,5,1)]),(0,[(1,2,3),(3,1,4),(3,5,0)]),(0,[(1,3,2),(2,3,2),(3,5,0)]),(0,[(2,3,2),(3,4,0),(3,4,1)]),(0,[(0,0,2),(0,4,3),(1,2,3),(1,0,6)]),(0,[(0,2,3),(2,1,4),(3,5,0),(1,2,3)]),(0,[(0,2,3),(2,1,4),(1,2,3),(3,5,6)]),(0,[(0,2,3),(1,2,3),(3,0,5),(1,6,1)]),(0,[(0,2,3),(1,2,3),(3,4,5),(1,6,1)]),(0,[(0,2,3),(1,2,3),(3,4,5),(3,6,0)])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[],[1],[3],[1,3]],[2,3,4,5,6,7,9,11,13,15,17,19,21,23,25,27,29],[0,1,8,10,12,14,16,18,20,22,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[4,8,16,32,64,128,512,2048,8192,32768,131072,524288,0x200000,0x800000,0x2000000,0x8000000,0x20000000]
def s8_QM:List Nat:=[1,2,256,1024,4096,16384,65536,262144,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 96 96 32767 17 15 32768 (oL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[6,5,7,11,16,17,13,59,96,99,98,111,105,100,101,97],[81,110,104,102,103,108,112,120,137,155,107,167,121,123,124,191],[128,129,132,134,206,143,144,161,168,106,175,115,119,179,122,188],[125,192,126,140,46,149,157,136,64,109,117,159,163,18,208,234],[166,114,42,44,249,118,56,80,130,131,174,133,203,138,205,139],[147,152,285,223,146,187,66,460,1,8,243,9,369,10,142,393],[273,156,158,162,50,164,169,170,171,14,15,181,190,316,315,327],[63,21,172,26,72,35,74,310,311,77,47,79,183,185,313,55],[314,184,186,52,53,127,196,193,82,202,194,204,141,207,274,340],[211,212,280,346,215,282,348,217,153,222,225,145,160,226,88,148],[339,24,113,224,350,358,359,246,245,244,34,492,38,12,43,513],[154,256,276,165,51,405,399,287,57,173,176,177,180,303,182,189],[261,308,433,434,195,197,380,385,259,283,413,60,198,61,384,286],[449,451,452,454,65,209,333,272,318,328,90,91,92,93,94,95],[68,69,230,298,236,70,71,73,75,76,116,78,255,322,135,83],[252,220,352,290,356,84,85,86,87,319,150,89,227,19,20,338],[22,464,23,345,466,347,357,478,351,25,361]]
def s8_d_3:List (List Nat):=[[y1b,yg,yV,y2],[y6b,y3,y4,yb],[yg,y2F,y0,yb],[yg,y6c,y0,yb],[yg,y1R,y0,yb],[y3,y1R,y1S,yb],[y3,y1R,y6d,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3:=t16 s8_d_3
theorem s8_n_3:7=s8_d_3.length:=rfl
def s8_d_4_0:List (List Nat):=[[y3,yV,y2,y3r,y1],[y3s,y3,yV,y2,y1],[y1b,y3,yV,y2,yb],[yg,yV,yD,y2,y1],[y3t,y3,y4,y2,yb],[y1b,y3,yp,y0,yb],[yg,y4,y0,y2G,y1],[y6e,y4,y0,y2,y1],[y1b,yg,y4,y0,y2],[y3u,y3,y4,y0,yb],[y6f,y3,y4,y2,y1],[y6g,y4,y0,y2,y1],[yg,y1C,y4,y0,yb],[y6h,y3,y4,y0,yb],[y3,y1C,y0,yb,y1D],[yt,yg,yp,y0,yb],[yt,y6i,y3,y0,yb],[y6j,y3,y4,y2,yb],[yg,y4,y1T,y2,y1],[yg,y1k,y0,y2,y1],[yg,y1k,y0,y1,yb],[y3,y2d,y2,y3v,y1],[yg,y4,y0,y2e,yb],[y3w,y3,y4,y0,yb],[yg,y4,y0,y2,y2H],[yt,y3,y3x,y2,yb],[yg,y4,y1L,y2,y1],[yg,y2d,y0,y2,y1],[yg,y13,y4,y0,y1],[y3,y2F,y0,yb],[y3,y4,y0,y6k,yb],[yu,yg,y4,y0,yb],[yu,y2I,y3,y0,yb],[yL,yg,y4,y0,y2],[yL,y3,y4,y1S,y2],[y6l,yg,y4,y0,yb],[yL,yg,y4,y0,ym],[yL,yg,y4,y0,yb],[y3y,y4,y0,ym,yb],[y6m,y3,y4,y0,yb],[y3,y4,y2J,ym,yb],[y3,y4,y1S,ym,yb],[yL,y3,y4,y1S,ym],[yL,y3,y4,y1S,yb],[yL,y3,y1R,y0,yb],[y3,y1R,y0,yb],[yg,y3z,y0,y1,yb],[y6n,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0:LN true s8_T 4 s8_d_4_0:=lSF (nl:=7) (nx:=s8_x_3) (dH s8_P 36 60 [0x182b68228223f9fb7b742afa0fa1b1b739ce7b2bf3fa2fa3b33b3b8b2fa4]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1:List (List Nat):=[[yg,y4,y3A,y2,y1],[yg,y2K,y0,y2,y1],[yg,y4,y2J,y2,y1],[yg,y3B,y0,y2,y1],[yg,yR,y0,y1,yb],[yg,y4,y1E,y2,y1],[yg,yR,y0,y2,y1],[yg,y4,y6o,y2,y1],[yg,y6p,y0,y2,y1],[yg,y4,y0,y2,y6q],[yg,y4,yq,y0,y1],[yg,y4,y6r,y2,y1],[y6s,yg,y0,y2,y1],[yg,y4,y6t,y2,y1],[yg,y3z,y0,y2,y1],[y6u,y3,y4,y2,y1],[y1F,y3,y3x,y2,y1],[yL,y3,y4,y1E,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1:LN true s8_T 4 s8_d_4_1:=lSF (nl:=7) (nx:=s8_x_3) (dH s8_P 1 1 [0x1]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4:List (List Nat):=(s8_d_4_0 ++ s8_d_4_1)
theorem s8_l_4:LN true s8_T 4 s8_d_4:=(LNa s8_l_4_0 s8_l_4_1)
def s8_x_4:=t16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4:66=s8_d_4.length:=by decide +kernel
def s8_d_5_0:List (List Nat):=[[y3,y3C,yD,y2,y1],[y3,y1k,y0,y2,y1],[y1b,y3,yV,y2,y1],[y3,yV,yD,y2,y1,yb],[yg,yV,y4,y0,y2,y1],[y3t,y3,y4,y2,y1],[y1b,y3,yp,y0,y2,y1],[y3,yp,y0,yD,y1,yb],[y3,y4,y0,y2,y6v,y1],[y3,y4,y0,y2G,y1,yb],[y3,y4,y0,y2,y3r,y1],[y3s,y3,y4,y0,y2,y1],[y1b,y3,y4,y0,y2,yb],[y1b,yW,y3,y4,y0,y2],[y3u,y3,y4,y0,y2,y1],[y3,y4,y0,yD,ym,yb],[yg,y4,y0,yD,y2,y1],[y3,y1U,y0,yD,y2,y1],[y3,y4,y0,y6w,y2,y1],[y3,yR,y0,yD,y2,y1],[y3,y4,y0,y6x,y2,y1],[y3,y4,y0,y2,y6y,yb],[y3,y4,y0,y2,y1,y6z],[y3,y4,y0,y2,y6A,y1],[y3,y4,y3D,y0,y1,yb],[yt,y6B,y3,y0,y2,y1],[y1V,y3,y4,y2,y3v,y1],[y1F,y2L,y3,y0,y2,y1],[yt,y2L,y3,y0,y2,yb],[y3,y4,y6C,y0,y2,y1],[y1V,yg,y4,y0,y2,y1],[y3,yp,y38,y2,y1],[y3,y1C,y4,y0,yb],[y3,yR,y0,y2,y1],[y3,y6D,y0,y2,y1],[y3,y6E,y0,y2,y1],[y3E,y3,y4,y2,y1,y6F],[y6G,y3,y4,y2,y1],[y3,yp,y0,y1g,y1,yb],[y6H,y3,y4,y2,y1],[y3,yp,y1T,y2,y1],[yt,y3,yp,y0,yb],[yg,yp,y4,y0,y2,y1],[y3F,y3,y4,y0,y2,y1],[yg,yp,y4,y0,y1,yb],[y3F,y3,y4,y0,y2,yb],[y3,yp,y0,y1,yb,y1D],[yg,y4,y0,y2,y1g,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_0:LN true s8_T 5 s8_d_5_0:=lSF (nl:=66) (nx:=s8_x_4) (dH s8_P 180 10 [0x3fa501e0021012e21e128b411212fa6212e1a29f362001fa7a1b40912212122b224124b34fa842b3b828226b911b400b7ab3c0112110b10300b19b8fa9f04b70,0xf3702e0faa20e0bf60f3800143f371f050010fab1e102e1f39baf390e033cf33b602e3002e34e1f3a0013e20fac1e102e7f3bb0f3b040bb10014bab00e0fadf3,0xcfaeb6f3d0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1:List (List Nat):=[[y3,yR,y0,y2,y2u,y1],[y3,y6I,y0,y2,y1],[y3,y4,y1T,y2,y1,yb],[y3,y1k,y0,y2,y1,yb],[y3,y1k,y0,y1,yb],[yB,y3,y1k,y0,y1],[y1M,y3,y4,y2,y1,y6J],[y3,y4,y0,y2,y6K,yb],[y3G,y4,y0,y2,y1],[y3,y2K,y0,y2,y1],[y3,y4,y0,y2e,y1,yb],[y3,y4,y0,y2e,yb],[yt,y3,y3e,y2,y1],[yt,y3,yT,y0,y2],[yt,y3,y6L,y2,y1],[yt,y3,y13,y0,y1],[y3w,y3,y4,y0,y2,y1],[yt,y1G,y3,y4,y0,yb],[yt,yg,y4,y0,y2,y1],[y3,y4,y0,y2,y2H,yb],[yt,yg,y4,y0,y2,yb],[yt,y2I,y3,y0,y2,yb],[y3,y4,y1L,y2,y1,yb],[yB,y3,y4,y6M,y2,y1],[y3,y2d,y0,y2,y1,yb],[yB,y3,y4,y0,y3H,y1],[y3,y13,y4,y0,y1,yb],[y1M,yg,y4,y0,y2,y1],[y3,y2F,y0,y2,y1],[yu,y3,y4,y0,yb],[y3,y4,y0,ym,yb],[yg,y4,y0,ym,y2,y1],[yL,y3,y4,y0,y2,y1],[yg,y4,y0,ym,y2,yb],[yL,y3,y4,y0,y2,yb],[yL,y3,y4,y0,y2],[yg,y4,y0,ym,yb],[y3,y4,y0,ym,yb,y1D],[y2M,y3,y4,y0,ym,yb],[yL,y3,y4,y0,ym,yb],[yL,y3,y4,y0,ym],[yL,y3,y4,y0,yb],[y3I,yg,y4,y0,y2,yb],[yg,y1U,y4,y0,y2,y1],[yg,y4,y0,y2,y1,y1D],[y1F,yg,y4,y0,y2,y1],[y2M,yg,y4,y0,y2,y1],[yB,yg,y4,y0,y2,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_1:LN true s8_T 5 s8_d_5_1:=lSF (nl:=66) (nx:=s8_x_4) (dH s8_P 214 128 [0x22f06f0720010d0f08002f3efaff3e0023e52f0944fb020e0f3f00f40f0af400e03341e10e110e01e20e01e12f412e00e01e0001e02d1f42300f06f43bcf440f,0x45f46f47b0d2c10d3f4801214c2f4941441214c3f0b010d4fb1bcfb202d52e0f0c0e23c40d60f0cf4af0c030c507e710133b5c6033c6b5f4b0f0d3b5b57f0e77,0xbaf4af0ff4cc7f10f4dc8f4db6fb3f4e0d70fb4f4ff110bd3c7b5f500f123b5e10f13d80f513f14c93f5233f10b5f53f5477d9cacbf55f56f15fb5bcf57f5877]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_2:List (List Nat):=[[yB,yg,y4,y0,y2,y1],[y6N,yg,y4,y0,y2,y1],[yg,y4,y6O,y0,y2,y1],[y6P,yg,y4,y0,y2,y1],[y6Q,yg,y4,y0,y2,y1],[y3I,yg,y4,y0,y2,y1],[y3,y1U,y0,y2,y1,y1D],[y3y,y4,y0,y2,y1,yb],[y3G,y4,y0,y2,y1,yb],[y3,y4,y3A,y2,y1,yb],[y3,y2K,y0,y2,y1,yb],[y1F,y2I,y3,y0,y2,y1],[y3,y4,y2J,y2,y1,yb],[y3,y3B,y0,y2,y1,yb],[y3,y4,y1E,y2,y1,yb],[y3,yR,y0,y2,y1,yb],[yB,yW,y3,y4,y0,yb],[y3,yR,y0,y1,yb],[y3,yR,y3J,y2,y1],[yB,yW,y3,y4,y1E,y1],[yB,y3,y4,y3J,y2,y1],[y3,yR,y6R,y2,y1],[y3,yR,y0,y6S,y2,y1],[yB,y3,yR,y0,y1],[yB,yL,y3,y4,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_2:LN true s8_T 5 s8_d_5_2:=lSF (nl:=66) (nx:=s8_x_4) (dH s8_P 93 46 [0xf59f5adaf5bf5cf16f17fb6f5dfb7bef5ef18fb8dbfb97f5f77c8773cbfba20010f60fbb0f5f1f61f19fbcdcf15fbdfbef1a1f620dadd0fbff1b00b524032f63,0xf64f6300244024e0cc0312144fc02e00e22fc12cc4b503]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5:List (List Nat):=(s8_d_5_0 ++ (s8_d_5_1 ++ s8_d_5_2))
theorem s8_l_5:LN true s8_T 5 s8_d_5:=(LNa s8_l_5_0 (LNa s8_l_5_1 s8_l_5_2))
def s8_x_5:=t16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5:121=s8_d_5.length:=by decide +kernel
def s8_d_6_0:List (List Nat):=[[y3,y3C,y4,y0,y2,y1],[y6T,y3,y4,y0,y2,y1],[y3,yV,yD,y2,y1],[yt,y3,yV,y0,y2,y1],[y3,yV,y4,y0,y2,y1,yb],[y3,yp,y0,yD,y2,y1],[y3,y4,y0,y2G,y2,y1],[y1b,y3,y4,y0,y2,y1],[y3,y4,y0,yD,ym,y2,y1],[y3,y4,y0,yD,y2,y1,yb],[yB,y3,y4,y0,yD,y2,y1],[y3,y4,y0,y2,y2t,y1],[y3,y4,y3D,y0,y2,y1],[y1V,y3,yp,y0,y2,y1],[yt,y2L,y3,y0,y2,y1],[y1V,y3,y4,y0,y2,y1,yb],[yt,y3,yd,y0,y2,y1],[yt,y3,y4,y0,y2,y1],[y6U,y3,y4,y0,y2,y1],[y3,y1C,y4,y0,y2,y1],[y3,y4,y0,y2,y6V,y1],[y6W,y3,y4,y0,y2,y1],[y3E,y3,y4,y0,y2,y1],[y3,yp,y0,y2,y1g,y1],[y3,yp,y0,y2,y1,y3K],[yt,y3,yp,y0,y2,y1],[y3,yp,y4,y0,y2,y1,yb],[y3,yp,y4,y0,y1,yb],[yB,y3,yp,y4,y0,y1],[y3,y4,y0,y2,y1g,y1,yb],[yB,y3,y4,y0,y2,y1,y3K],[y3,y4,y0,y6X,y2,y1],[y6Y,y3,y4,y0,y2,y1],[y3,yp,y4,y0,y2,y1],[yt,y3,y4,y1T,y2,y1],[y3,y4,y1T,y2,y1],[yt,y3,y4,y3L,y0,y2,y1],[yt,y3,y4,y3L,y2,y1],[y3,y1k,y4,y0,y2,y1],[y3,y1k,y0,y2,y1],[y3,y4,y0,y2,y6Z,y1],[y1F,y3,y4,y0,y2,y1],[y3,y4,y0,y2e,y2,y1],[yt,yi,y3,y0,y2,y1],[yt,y3q,y3,y0,y2,y1],[yt,y1G,y3,y4,y0,y2,y1],[yt,y70,y3,y4,y0,y2,y1],[yt,y3,y4,y0,y2,y1,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0:LN true s8_T 6 s8_d_6_0:=lSF (nl:=121) (nx:=s8_x_5) (dH s8_P 864 86 [0x35fc2fc20e01e002e1181e0010e0132e055fc300f6501f1c0e210e0f36ee1e181e2fc41e5f541e2a10902e011001e00e1101e00e21101200b2f1d220e0101920,0x104313e0fc5e00181131fc61134110031131b8b9335fc7e11eb0f5802b10f66e11e24e01e1220cebf011f66e311a11b8141e0f18121e0bade0330e01b61b0bbf,0x1e9b9fc8f671f68fc9f041b1f69fcabaf061bf1b01fcb1fcc011f6a0300fcd01fcee31e00e2b40e21e6f6b00f0a0205f38e11e2001e1001001e20fcf0211bc0e,0xb40e0110e02e0fd01b1101e002101322c11f5e1e14f1fc21e0fd01c1e0012410022c34f6bfd0f1dffd1e31f0a1f6cd7f202001fd1e7f6d1f6e0e0101f2110e1,0x10fd01d0440010e0556efb0055fd01e0e11101f1c0e21e001e20e0110120e06fd01ffd01f0e0113e123e12202c5220fd020e20e4441310e022501066fd02100f,0xd173001e003fd1ed3e020e066f6f0e01100fd175001103f703e1500110f6f0e333c73e120f3ae01e100fd1f00fd1ef1100c80102fd0241e12e1fd1f211221e02,0xe2c62e01dc10e310fd02504110e0202bd22f12f2200fd1f6c82010e02f71e0d8f712e0402c52e0fd1f8b92e2bd2f232e03e2110e522fd0270e03e123322caf72,0xc800120e1101121fd1fb0112e26fd028fd0281e902e2066fd0291e20e11e001fd1fc0e2101e10e310e06f22ef600f07e000f2101f1c0e2101e00e210e0f07ee1,0xe4dc1e2f211e90f1902101101040f73e00e0110e210f73040e220e06f08e30e01e402e11e00e21012e0f08ec011330e12e0013e01310f15f640da20fd02de40f,0x1f0e3c60e2f74013100f2400112e06e00d9f250e11e003f530e022d90c20e0206f3fe10e213e51e0020f75be0e1f7601e00e111fd0301e1f2610e12db0022fd0,0xfe21e02f742e1fd0311e1f271e00f000e0fd1190313100cc01e13102f19fd1fef24fd1132101f286200102]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1:List (List Nat):=[[yt,y3,y4,y0,y2,yb],[yt,yW,y3,y4,y0,y2],[y3,y4,y1L,y2,y1],[y3,y2d,y0,y2,y1],[y3,y4,y0,y2,y3H,y1],[y3,y4,y0,y2,y2H],[y3,y13,y4,y0,y2,y1],[y3,y13,y4,y0,y1],[y1M,y3,y4,y0,y2,y1,yb],[yB,y71,y3,y4,y0,y2,y1],[yu,y3,y4,y0,y2,y1],[yB,y3,y4,y0,ym,y1],[yB,y3,y4,y0,y2,y1],[y3,y4,y0,ym,y2,y1,yb],[y3,y4,y0,ym,y2,yb],[y3,y4,y0,ym,yb],[yg,y4,y0,y2,y1,yb],[yg,y4,y0,y2,y1],[y3,y1U,y4,y0,y2,y1,yb],[y3,y1U,y4,y0,y2,y1],[y3,y4,y0,y2,y1,yb,y1D],[y1F,y3,y4,y0,y2,y1,yb],[y2M,y3,y4,y0,y2,y1,yb],[yB,y3,y4,y0,y2,y1,yb],[yB,y3,y4,y0,y2,yb],[yB,y3,y4,y1E,y2,y1],[y3,y4,y1E,y2,y1],[yB,y3,y72,y0,y2,y1],[y3,yR,y4,y0,y2,y1],[y3,yR,y0,y2,y1],[yB,yW,y3,y4,y0,y2,y1],[yB,yW,y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1:LN true s8_T 6 s8_d_6_1:=lSF (nl:=121) (nx:=s8_x_5) (dH s8_P 581 15 [0xf290e23fd1ff30e0f770e0fd11c10f29e0f2af290c300bd0e2f780cc02e1f790e23fd20033221102e000f79040e01e40f48e41ef200f050fd19901e40f49e41,0xef00fd2071e2fd11710cd02fd036e51ef202f7af2b225021e50f44e41ef400f010fd19b06f0be31e20e01e205021e40f7b01001e00f2c020f0bec1e2f7b1e10f,0x2c0221e6f001e2f7cfd19a4f01fd2154f2df2e3133f141214fd1200f2b04066f7d0e11e003fd125311001122f7d03e00202f7e220e3102f0f2fd03a0e0332066,0xf02efd0cff2ff7f0207e2f8070e43e5fd0b2d23227ebf817e10b0033c500f7e00f300f820f0933fd12633fd12e3f83f41f46f425fd1ac5f475e0d8fd196fd17e,0xf2af1ad4f84f3df85fd20ffd1f7f17f86fd135f3cf31f80fd1a3f81c4f87f88f87d6c4f4cf4ff32f4bf45f33f89fd13d55fd1b75e0f8a5b2bbd7fd0f7f12cafd,0x194fd124f8bf8cf28fd216f8dfd108fd20df2dfd1f5fd1faf8ef8fcf5d6f88f1af902200120f910e06f90f900e011330e12e0f6720022d4f92fd0c7f92f23f93,0xf911f302005fd141fd0c9fd143f24fd0971f84d9200f110fd145f13f7a4f0133f31fd03efd210f941fd144f83f34f95c9fd23a2d6f020f0320f350e1f960e03f,0xd23c3370550f35c4f350e033f033dde00e01100f9703f703e0c93dd0e03e1f551e50dde41ef400c90f980f99e0001003f973e0fd1c73e0f95f963f990e03e122,0x6f1be30e011330e11122d0240e22e3f1bec0fd0d6040e22e00cb4024e1f52f9a0f592f7ffd23f2f984f9b0f5633f033fd1cad23fd0430e1fd1c90e03fd24233f,0xd23e0fd1c53f033]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6:List (List Nat):=(s8_d_6_0 ++ s8_d_6_1)
theorem s8_l_6:LN true s8_T 6 s8_d_6:=(LNa s8_l_6_0 s8_l_6_1)
def s8_x_6:=t16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6:80=s8_d_6.length:=by decide +kernel
def s8_d_7:List (List Nat):=[[y3,yV,y4,y0,y2,y1],[y3,y4,y0,yD,y2,y1],[y1V,y3,y4,y0,y2,y1],[y3,yp,y4,y0,y2,y1],[y3,y4,y0,y2,y1g,y1],[yt,y3,y4,y0,y2,y1],[y1M,y3,y4,y0,y2,y1],[y3,y4,y0,ym,y2,y1],[y3,y4,y0,y2,y1,yb],[yB,y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7:LN true s8_T 7 s8_d_7:=lSF (nl:=80) (nx:=s8_x_6) (dH s8_P 464 55 [0xf1def60fd002e0fd003e0fd00481e0fd1011e0f761e0b41e2a1e5f8d1e291e2f651e2d210b2021f1eef901e0a1e5b31e2f851e5f301e2fd1551e2b81e0fd1071,0xe0fd1061e0b911b7b1cefd10a1e0f1d1e0f201e6bf1e0d41e0fd10b1e0f5b1f20ee1e5de1e2fd10d1e5f691e2f3110b0022f22ef500f9cf25081e13fd1623110,0xd02f772df2f6a21b31de1e0d10f9c0101bc0c11013e01310d3c20c321f72ef701e5d11e5f571ef30f2510d50f940f7c1e0c51106e40bbfd1210b41f0d1f0e11c,0x7f10fd176fd1770df0dc0bd0fd0da1e006ee191e0b60c10e0f140bb1e1d801f51121f2310cacb02f601e0f1e1e0f2e1e2f621e2fd1331e2f9a1e1f86da1e1fd1,0x86fd1871e50f2ee41ef20f8b1e1fd0db10f160f430f2fef500b7033d0010f75010e22e1f89313f043103e14e00bef262f33f32dbf27f9df000be2f335ef40f61,0xcc5e5b2b1b0c4d3c2d5f82fd130fd0e8f5af8ef17cacbfd188f28f01f2a1f78bdf6c1f4ef11f13fd17ff93f16fd16afd16bfd16df18f68fd138fd0f2f1ff6e1f,0x6df5cf051dbf27f9df00c0cdf34f9ef34f32f9ec0f26cd0f02e40df0f091fd0fa010f2dfd14cf9b0f8a3f2b1f2c013fd0fbfd19cf8f3bef2fc0cd50f02ee0ce0,0x33c300fd13100d70fd0e90f5033f8c33c93f5d3bec0cdf0fcffd14f]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7:=t16 s8_d_7
theorem s8_n_7:10=s8_d_7.length:=rfl
def s8_d_8:List (List Nat):=[[y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8:LN true s8_T 8 s8_d_8:=lSF (nl:=10) (nx:=s8_x_7) (dH s8_P 26 54 [0xfd000ed8b4aba9b2c1bbd1bcb3c7deb6f0eb8c6f0db0d3b9b7b1d5]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 9:=lSr s8_B s8_l_8 (by decide +kernel)

def s9_T:=0x88e088e088e088e0
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zC (mS (w:=4) s9_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=1) s9_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=2) s9_B s6_B s6_L (by decide +kernel)) zN))
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(1,[]),(2,[]),(0,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[],[0]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[32,64,128,2048,32768]
def s9_QM:List Nat:=[1,2,4,8,16,256,512,1024,4096,8192,16384]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[2,0,4,1,6,3,9,8,7,10,5]]
def s9_d_2:List (List Nat):=[[y1G,y3M,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:1=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y73,y3,y4,y2],[y1G,yc,y3,y4],[y3M,y4,y0,y2],[yh,y1G,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=1) (nx:=s9_x_2) (dH s9_P 2 2 [0x52]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3:=t16 s9_d_3
theorem s9_n_3:4=s9_d_3.length:=rfl
def s9_d_4:List (List Nat):=[[y7,y3,y4,y0,y2],[yc,y3,y4,y0,y2],[yh,y3,y4,y0,y2],[y1G,y3,y4,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4:LN true s9_T 4 s9_d_4:=lSF (nl:=4) (nx:=s9_x_3) (dH s9_P 13 13 [0x1082364002479]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4:=t16 s9_d_4
theorem s9_n_4:4=s9_d_4.length:=rfl
def s9_d_5:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5:LN true s9_T 5 s9_d_5:=lSF (nl:=4) (nx:=s9_x_4) (dH s9_P 20 23 [0x51310e121a10e173630e140]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=lSr s9_B s9_l_5 (by decide +kernel)

def s10_T:=0x8080ee008080ee00
def s10_R:List Nat:=[0,1,2,3,4]
def s10_E:List (Nat×Nat×Nat):=[(0,8,9),(1,8,10),(2,19,23),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zC (mS (w:=4) s10_B s9_B s9_L (by decide +kernel)) zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[],[0]],[9,10,11,13,14,15,23,31],[0,1,2,3,4,5,6,7,8,12,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[512,1024,2048,8192,16384,32768,0x800000,0x80000000]
def s10_QM:List Nat:=[1,2,4,8,16,32,64,128,256,4096,65536,131072,262144,524288,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 5 5 0xffffff 8 24 0x1000000 (oL [0x1000001000001,0x1000001000,0x1000001000001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0,1,2,3,4]]
def s10_d_6:List (List Nat):=[[y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6:LN true s10_T 6 s10_d_6:=lSF (nl:=0) (nx:=[]) (dH s10_P 7 10 [0x12334ef91]) s10_cfg (LN0 true s10_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 7:=lSr s10_B s10_l_6 (by decide +kernel)

def s11_T:=0x1bbabbba1bbabbba
def s11_R:List Nat:=[0,1,2,3,4]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mS (w:=0) s11_B s2_B s2_L (by decide +kernel)) zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[],[2]],[1,3,4,5,7,8,9,11,12,13,15,17,19,20,21,23,24,25,27,28],[0,2,6,10,14,16,18,22,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,8,16,32,128,256,512,2048,4096,8192,32768,131072,524288,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def s11_QM:List Nat:=[1,4,64,1024,16384,65536,262144,0x400000,0x4000000,0x20000000,0x40000000,0x80000000]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 1 1 4095 20 12 4096 (oL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0]]
def s11_d_6:List (List Nat):=[[y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6:LN true s11_T 6 s11_d_6:=lSF (nl:=0) (nx:=[]) (dH s11_P 2 5 [0xefe1]) s11_cfg (LN0 true s11_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 7:=lSr s11_B s11_l_6 (by decide +kernel)

def s12_T:=0x1bba1bba1bba1bba
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(0x3333333333333333,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=0) s12_B s1_B s1_L (by decide +kernel)) zN
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[],[2]],[1,3,4,5,7,8,9,11,12],[0,2,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,8,16,32,128,256,512,2048,4096]
def s12_QM:List Nat:=[1,4,64,1024,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[0]]
def s12_d_5:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=0) (nx:=[]) (dH s12_P 2 5 [0xef80]) s12_cfg (LN0 true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 6:=lSr s12_B s12_l_5 (by decide +kernel)

def s13_T:=0xacecacecacecacec
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[4,8,32,64,128,1024,2048,8192,32768]
def s13_QM:List Nat:=[1,2,16,256,512,4096,16384]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[]
def s13_d_3:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 4:=lSr s13_B s13_l_3 (by decide +kernel)

def s14_T:=0xaaaceeecaaaceeec
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=0) s14_B s13_B s13_L (by decide +kernel)) zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[],[2]],[2,3,5,6,7,9,10,11,13,14,15,18,19,21,23,25,27,29,31],[0,1,4,8,12,16,17,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[4,8,32,64,128,512,1024,2048,8192,16384,32768,262144,524288,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s14_QM:List Nat:=[1,2,16,256,4096,65536,131072,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 1 1 8191 19 13 8192 (oL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0]]
def s14_d_4:List (List Nat):=[[y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=0) (nx:=[]) (dH s14_P 1 1 [0x0]) s14_cfg (LN0 true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 5:=lSr s14_B s14_l_4 (by decide +kernel)

def s15_T:=0xaafcfefcaafcfefc
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(0x3333333333333333,4,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mS (w:=0) s15_B s13_B s13_L (by decide +kernel)) zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[],[1]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,8,16,17,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s15_QM:List Nat:=[1,2,256,65536,131072,0x1000000,0x4000000,0x10000000,0x40000000]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 1 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0]]
def s15_d_4:List (List Nat):=[[y3,y4,y0,y2,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4:LN true s15_T 4 s15_d_4:=lSF (nl:=0) (nx:=[]) (dH s15_P 1 1 [0x0]) s15_cfg (LN0 true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 5:=lSr s15_B s15_l_4 (by decide +kernel)

def s16_T:=0x88f088f088f088f0
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=1) s16_B s6_B s6_L (by decide +kernel)) zN
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[],[0]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[16,32,64,128,2048,32768]
def s16_QM:List Nat:=[1,2,4,8,256,512,1024,4096,8192,16384]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0]]
def s16_d_3:List (List Nat):=[[y3,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=0) (nx:=[]) (dH s16_P 1 1 [0x0]) s16_cfg (LN0 true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 4:=lSr s16_B s16_l_3 (by decide +kernel)

def stop_T:=0x77ff0f0affee3f2a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,2,18),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xf0f0f0f0f0f0f0f,9,[0,3,4,1,5],false),(0xf0f0f0f0f0f0f0f0,9,[4,0,3,1,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,5,3,2,4],true),(0xcccccccccccccccc,7,[4,2,0,3,5],false),(0xff00ff00ff00ff00,7,[1,5,0,2,4],true),(0xffffffff00000000,7,[4,2,0,3,1],false),(0xf0f00000f0f0000,7,[0,1,3,5],false),(0xaa00aa00aa00aa00,6,[1,5,2,4],true),(0xcccccccc00000000,6,[4,2,0,3],false),(0x5555555555555555,5,[4,3,1,5,2],false),(0x3333333333333333,5,[4,0,3,5,2],false),(0x1111111111111111,4,[4,3,5,2],false),(0x55555555,4,[4,3,1,2],false),(0x33003300330033,4,[4,0,5,2],false),(0xff00ff,4,[4,0,1,2],false),(0xff00ff0000000000,4,[0,1,2,4],true),(0x8800880088008800,3,[5,2,4],true),(0x8888888800000000,3,[3,2,4],true),(0xaa00aa0000000000,3,[1,2,4],true),(0xcc00cc0000000000,3,[0,2,4],true)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=0) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=8) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=32) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=16) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=9) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=34) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=40) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=11) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=35) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=41) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=42) stop_B s6_B s6_L (by decide +kernel)) zN)))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(6,[]),(1,[]),(3,[]),(2,[]),(0,[(0,0,3)]),(7,[]),(6,[(0,0,1)]),(8,[]),(1,[(0,1,3)]),(0,[(1,0,3)]),(1,[(1,1,3)]),(0,[(2,0,4)]),(6,[(2,0,3)]),(1,[(2,1,4)]),(0,[(3,1,3)]),(6,[(3,2,1)]),(1,[(3,2,3)]),(0,[(0,0,1)]),(6,[(0,0,2)]),(1,[(0,1,2)]),(0,[(1,0,1)]),(6,[(1,0,2)]),(1,[(1,1,2)]),(0,[(2,0,1)]),(6,[(2,0,2)]),(1,[(2,1,2)]),(1,[(0,1,0)]),(1,[(0,3,0)]),(0,[(0,3,4)]),(6,[(0,1,3)]),(1,[(0,3,4)]),(0,[(1,3,4)]),(6,[(1,1,3)]),(1,[(1,3,4)]),(0,[(2,3,4)]),(6,[(2,1,3)]),(1,[(2,3,4)]),(9,[]),(16,[]),(10,[]),(1,[(0,1,3),(0,5,2)]),(0,[(0,0,3),(0,5,1)]),(12,[]),(6,[(0,0,1),(0,4,2)]),(8,[(0,2,3)]),(13,[]),(0,[(0,1,4),(3,5,0)]),(6,[(0,2,3)]),(8,[(3,3,2)]),(11,[]),(15,[]),(1,[(0,2,4),(3,5,1)]),(6,[(0,2,3),(3,4,0)]),(1,[(0,1,3),(0,5,0)]),(2,[(0,0,4)]),(3,[(0,2,0)]),(7,[(0,0,3)]),(18,[]),(19,[]),(0,[(0,1,4),(3,5,2)]),(1,[(0,2,4),(3,5,0)]),(17,[]),(1,[(0,1,3),(0,5,4)]),(0,[(0,0,3),(0,5,4)]),(6,[(0,0,1),(0,4,3)]),(7,[(0,0,1)]),(1,[(0,2,4),(3,5,3)]),(0,[(0,1,4),(3,5,3)]),(6,[(0,2,3),(3,4,1)]),(0,[(0,0,3),(1,0,1)]),(1,[(0,1,3),(1,1,2)]),(6,[(0,0,1),(1,0,2)]),(0,[(0,0,3),(2,0,1)]),(1,[(0,1,3),(2,1,2)]),(1,[(0,1,3),(0,1,4)]),(0,[(0,0,3),(0,0,4)]),(1,[(0,1,3),(0,3,2)]),(0,[(0,0,3),(0,3,1)]),(0,[(0,0,3),(1,3,4)]),(1,[(0,1,3),(1,3,4)]),(6,[(0,0,1),(1,1,3)]),(0,[(0,0,3),(2,3,4)]),(1,[(0,1,3),(2,3,4)]),(5,[(0,3,0)]),(14,[]),(1,[(0,1,3),(0,2,4)]),(0,[(0,0,3),(0,1,4)]),(4,[(0,4,1)]),(0,[(1,0,3),(0,5,2)]),(1,[(1,1,3),(0,5,0)]),(0,[(2,0,4),(1,5,1)]),(1,[(2,1,4),(1,5,2)]),(0,[(2,1,3),(3,5,0)]),(6,[(2,2,1),(3,4,0)]),(1,[(2,2,3),(3,5,1)]),(0,[(2,1,3),(3,5,2)]),(6,[(2,2,1)]),(1,[(2,2,3),(3,5,0)]),(0,[(2,0,4),(0,0,2)]),(1,[(2,1,4),(0,1,0)]),(3,[(0,3,0)]),(0,[(2,0,4),(0,1,2)]),(8,[(0,3,0)]),(1,[(2,1,4),(0,2,0)]),(8,[(0,2,0)]),(0,[(3,0,4),(3,5,2)]),(1,[(3,1,4),(3,5,0)]),(5,[(0,2,0)]),(6,[(3,0,3)]),(0,[(3,1,3),(1,5,4)]),(1,[(3,2,3),(1,5,4)]),(0,[(3,0,4),(3,5,3)]),(6,[(3,0,3),(3,4,1)]),(1,[(3,1,4),(3,5,3)]),(0,[(3,1,3),(0,3,2)]),(1,[(3,2,3),(0,3,0)]),(2,[(0,4,1)]),(0,[(3,1,3),(0,2,4)]),(7,[(0,3,1)]),(1,[(3,2,3),(0,0,4)]),(0,[(0,0,1),(0,5,2)]),(1,[(0,1,2),(0,5,0)]),(0,[(0,0,1),(1,0,1)]),(6,[(0,0,2),(1,0,2)]),(1,[(0,1,2),(1,1,2)]),(0,[(0,0,1),(0,3,4)]),(1,[(0,1,2),(0,3,4)]),(0,[(0,0,1),(1,3,4)]),(1,[(0,1,2),(1,3,4)]),(0,[(0,0,1),(2,3,4)]),(1,[(0,1,2),(2,3,4)]),(0,[(1,0,1),(0,0,2)]),(1,[(1,1,2),(0,1,0)]),(0,[(1,0,1),(0,3,5)]),(1,[(1,1,2),(0,3,5)]),(6,[(1,0,2),(0,1,4)]),(1,[(1,1,2),(0,3,0)]),(1,[(3,4,0)]),(0,[(1,0,1),(0,3,4)]),(1,[(1,1,2),(0,3,4)]),(0,[(1,0,1),(1,3,4)]),(1,[(1,1,2),(1,3,4)]),(0,[(1,0,1),(2,3,4)]),(1,[(1,1,2),(2,3,4)]),(1,[(1,1,2),(0,5,0)]),(0,[(2,1,0),(3,5,3)]),(6,[(2,2,0),(3,4,1)]),(1,[(2,2,1),(3,5,3)]),(0,[(2,1,0),(3,5,2)]),(1,[(2,2,1),(3,5,0)]),(6,[(2,2,0)]),(0,[(2,0,1),(0,0,2)]),(1,[(2,1,2),(0,1,0)]),(0,[(2,0,1),(0,3,4)]),(1,[(2,1,2),(0,3,4)]),(0,[(2,0,1),(1,3,4)]),(1,[(2,1,2),(1,3,4)]),(0,[(2,0,1),(2,3,4)]),(1,[(2,1,2),(2,3,4)]),(0,[(0,0,2),(1,5,3)]),(1,[(0,1,0),(1,5,3)]),(6,[(1,0,1)]),(0,[(0,0,2),(2,5,4)]),(1,[(0,1,0),(2,5,4)]),(0,[(0,1,2),(3,5,3)]),(7,[(3,3,0)]),(1,[(0,2,0),(3,5,3)]),(4,[(3,4,0)]),(1,[(0,2,0),(3,5,1)]),(0,[(0,0,2),(0,3,4)]),(1,[(0,1,0),(0,3,4)]),(1,[(0,1,0),(1,3,4)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,3,4)]),(1,[(0,1,0),(2,3,4)]),(0,[(3,1,2),(0,3,4)]),(1,[(3,2,0)]),(0,[(3,1,2),(2,3,4)]),(0,[(0,3,2),(1,0,5)]),(1,[(0,3,0),(1,1,5)]),(0,[(0,4,2),(2,0,5)]),(8,[(2,2,0)]),(1,[(0,4,0),(2,1,5)]),(5,[(2,2,0)]),(1,[(0,3,0),(3,2,5)]),(1,[(0,3,0),(0,5,4)]),(1,[(0,4,0),(3,5,3)]),(1,[(0,3,0),(1,3,4)]),(1,[(0,3,0),(2,3,4)]),(1,[(0,3,0),(0,0,4)]),(0,[(0,3,4),(1,3,4)]),(6,[(0,1,3),(1,1,3)]),(1,[(0,3,4),(1,3,4)]),(0,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,1,5)]),(6,[(1,1,3),(0,0,4)]),(1,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(0,2,5)]),(0,[(2,4,3),(3,5,0)]),(6,[(2,3,1),(3,4,0)]),(1,[(2,4,3),(3,5,1)]),(0,[(2,4,3),(3,5,2)]),(6,[(2,3,1)]),(1,[(2,4,3),(3,5,0)]),(1,[(0,1,4),(0,5,2),(3,6,1)]),(0,[(0,0,4),(0,5,1),(3,6,0)]),(1,[(0,1,3),(0,5,2),(1,1,2)]),(0,[(0,0,3),(0,5,1),(1,0,1)]),(1,[(0,1,3),(0,5,2),(0,6,0)]),(0,[(0,0,3),(0,5,1),(0,6,2)]),(1,[(0,1,4),(0,5,2),(3,6,0)]),(0,[(0,0,4),(0,5,1),(3,6,2)]),(1,[(0,1,3),(0,5,2),(0,6,4)]),(0,[(0,0,3),(0,5,1),(0,6,4)]),(1,[(0,1,4),(0,5,2),(3,6,3)]),(0,[(0,0,4),(0,5,1),(3,6,3)]),(1,[(0,1,3),(0,5,2),(1,3,4)]),(0,[(0,0,3),(0,5,1),(1,3,4)]),(1,[(0,1,3),(0,5,2),(2,3,4)]),(0,[(0,0,3),(0,5,1),(2,3,4)]),(0,[(0,0,3),(3,5,1),(3,6,2)]),(1,[(0,1,4),(3,5,2),(3,2,1)]),(0,[(0,0,4),(3,5,1),(3,1,0)]),(1,[(0,2,4),(3,5,1),(0,6,3)]),(0,[(0,1,4),(3,5,0),(0,6,3)]),(1,[(0,1,4),(3,5,2),(3,6,3)]),(0,[(0,0,4),(3,5,1),(3,6,3)]),(0,[(0,1,4),(3,5,0),(3,6,1)]),(6,[(0,2,3),(3,4,0),(3,5,2)]),(1,[(0,2,4),(3,5,1),(3,6,2)]),(1,[(0,2,4),(3,5,1),(0,6,0)]),(0,[(0,1,4),(3,5,0),(0,6,2)]),(2,[(0,2,1),(0,5,4)]),(0,[(0,1,4),(3,5,0),(3,6,2)]),(1,[(0,1,3),(3,5,2),(3,6,0)]),(1,[(0,2,4),(3,5,1),(0,1,3)]),(0,[(0,1,4),(3,5,0),(0,0,3)]),(1,[(0,2,4),(3,5,1),(0,1,0)]),(0,[(0,1,4),(3,5,0),(0,0,2)]),(1,[(0,2,4),(3,5,1),(1,3,4)]),(0,[(0,1,4),(3,5,0),(1,3,4)]),(1,[(0,2,3),(3,5,1),(3,4,3)]),(0,[(0,1,3),(3,5,0),(3,4,3)]),(6,[(0,0,3),(3,4,0)]),(1,[(0,1,4),(0,5,0),(3,6,1)]),(0,[(0,0,4),(0,5,2),(3,6,0)]),(6,[(0,2,1),(3,4,1)]),(1,[(0,2,3),(0,5,0),(3,6,3)]),(0,[(0,1,3),(0,5,2),(3,6,3)]),(1,[(0,2,4),(0,5,0),(3,6,1)]),(0,[(0,1,4),(0,5,2),(3,6,0)]),(1,[(0,1,3),(0,5,0),(0,6,4)]),(0,[(0,0,3),(0,5,2),(0,6,4)]),(1,[(0,2,4),(0,5,0),(3,6,3)]),(0,[(0,1,4),(0,5,2),(3,6,3)]),(1,[(0,1,3),(0,5,0),(1,1,2)]),(0,[(0,0,3),(0,5,2),(1,0,1)]),(1,[(0,1,3),(0,5,0),(2,1,2)]),(0,[(0,0,3),(0,5,2),(2,0,1)]),(1,[(0,1,3),(0,5,0),(1,3,4)]),(0,[(0,0,3),(0,5,2),(1,3,4)]),(5,[(0,2,4),(0,5,0)]),(1,[(0,1,3),(0,5,0),(2,3,4)]),(0,[(0,0,3),(0,5,2),(2,3,4)]),(1,[(0,2,3),(3,5,0),(3,6,1)]),(0,[(0,1,3),(3,5,2),(3,6,0)]),(1,[(0,2,4),(3,5,0),(0,6,3)]),(0,[(0,1,4),(3,5,2),(0,6,3)]),(1,[(0,1,4),(3,5,0),(3,6,3)]),(0,[(0,0,4),(3,5,2),(3,6,3)]),(6,[(0,2,3),(1,0,2)]),(1,[(0,2,4),(3,5,0),(1,1,2)]),(0,[(0,1,4),(3,5,2),(1,0,1)]),(1,[(0,1,4),(3,5,0),(3,2,1)]),(0,[(0,0,4),(3,5,2),(3,1,0)]),(6,[(0,2,3),(1,1,3)]),(1,[(0,2,4),(3,5,0),(1,3,4)]),(0,[(0,1,4),(3,5,2),(1,3,4)]),(1,[(0,2,3),(3,5,0),(3,4,3)]),(0,[(0,1,3),(3,5,2),(3,4,3)]),(1,[(0,2,3),(0,5,4),(3,6,3)]),(0,[(0,1,3),(0,5,4),(3,6,3)]),(1,[(0,1,3),(0,5,4),(1,3,4)]),(0,[(0,0,3),(0,5,4),(1,3,4)]),(1,[(0,2,3),(0,5,4),(3,6,1)]),(0,[(0,1,3),(0,5,4),(3,6,0)]),(1,[(0,2,3),(0,5,4),(3,6,0)]),(0,[(0,1,3),(0,5,4),(3,6,2)]),(1,[(0,1,3),(0,5,4),(1,1,2)]),(0,[(0,0,3),(0,5,4),(1,0,1)]),(1,[(0,1,3),(0,5,4),(2,1,2)]),(0,[(0,0,3),(0,5,4),(2,0,1)]),(1,[(0,2,3),(3,5,4),(3,4,3)]),(0,[(0,1,3),(3,5,4),(3,4,3)]),(1,[(0,2,3),(3,5,4),(3,6,1)]),(0,[(0,1,3),(3,5,4),(3,6,0)]),(3,[(0,3,4),(0,5,0)]),(1,[(0,1,3),(3,5,4),(3,6,0)]),(0,[(0,0,3),(3,5,4),(3,6,2)]),(0,[(0,1,4),(3,5,3),(3,6,4)]),(6,[(0,2,3),(3,4,1),(3,5,3)]),(1,[(0,2,4),(3,5,3),(3,6,4)]),(1,[(0,2,4),(3,5,3),(0,1,3)]),(0,[(0,1,4),(3,5,3),(0,0,3)]),(1,[(0,2,4),(3,5,3),(1,1,2)]),(0,[(0,1,4),(3,5,3),(1,0,1)]),(1,[(0,1,4),(3,5,3),(3,2,1)]),(0,[(0,0,4),(3,5,3),(3,1,0)]),(1,[(0,2,4),(3,5,3),(0,3,0)]),(0,[(0,1,4),(3,5,3),(0,3,2)]),(1,[(0,2,4),(1,2,1),(3,5,6)]),(0,[(0,1,4),(1,1,0),(3,5,6)]),(1,[(0,1,3),(1,1,2),(0,3,2)]),(0,[(0,0,3),(1,0,1),(0,3,1)]),(1,[(0,1,3),(1,1,2),(1,3,4)]),(0,[(0,0,3),(1,0,1),(1,3,4)]),(1,[(0,1,3),(1,1,2),(2,3,4)]),(0,[(0,0,3),(1,0,1),(2,3,4)]),(1,[(0,1,3),(1,1,2),(0,2,0)]),(0,[(0,0,3),(1,0,1),(0,1,2)]),(1,[(0,1,3),(1,1,2),(0,2,4)]),(0,[(0,0,3),(1,0,1),(0,1,4)]),(1,[(0,1,3),(2,1,2),(1,3,4)]),(0,[(0,0,3),(2,0,1),(1,3,4)]),(1,[(0,1,3),(2,1,2),(2,3,4)]),(0,[(0,0,3),(2,0,1),(2,3,4)]),(1,[(0,1,3),(0,1,4),(1,3,4)]),(0,[(0,0,3),(0,0,4),(1,3,4)]),(1,[(0,2,4),(1,4,3),(3,5,6)]),(0,[(0,1,4),(1,4,3),(3,5,6)]),(1,[(0,1,3),(1,3,4),(0,2,4)]),(0,[(0,0,3),(1,3,4),(0,1,4)]),(1,[(0,1,3),(1,3,4),(0,0,4)]),(0,[(0,0,3),(1,3,4),(0,2,4)]),(1,[(0,2,3),(0,1,0),(1,5,6)]),(0,[(0,1,3),(0,0,2),(1,5,6)]),(1,[(0,1,3),(0,2,0),(2,5,6)]),(0,[(0,0,3),(0,1,2),(2,5,6)]),(6,[(0,0,1),(2,0,2)]),(1,[(0,1,3),(0,2,0),(2,1,6)]),(0,[(0,0,3),(0,1,2),(2,0,6)]),(6,[(0,0,1),(2,1,2)]),(1,[(0,1,3),(0,2,0),(2,3,6)]),(0,[(0,0,3),(0,1,2),(2,3,6)]),(1,[(0,2,3),(0,1,4),(1,5,6)]),(0,[(0,1,3),(0,0,4),(1,5,6)]),(1,[(0,1,4),(0,0,3),(1,5,6)]),(0,[(0,0,4),(0,2,3),(1,5,6)]),(1,[(0,1,3),(0,0,4),(2,5,6)]),(0,[(0,0,3),(0,2,4),(2,5,6)]),(6,[(0,0,1),(2,0,3)]),(1,[(0,1,3),(0,0,4),(2,1,6)]),(0,[(0,0,3),(0,2,4),(2,0,6)]),(6,[(0,0,1),(2,1,3)]),(1,[(0,1,3),(0,0,4),(2,3,6)]),(0,[(0,0,3),(0,2,4),(2,3,6)]),(1,[(2,2,3),(3,5,1),(0,6,0)]),(0,[(2,1,3),(3,5,0),(0,6,2)]),(1,[(2,1,4),(3,5,2),(3,6,0)]),(0,[(2,0,4),(3,5,1),(3,6,2)]),(0,[(2,1,3),(3,5,0),(0,0,2)]),(1,[(2,2,3),(3,5,1),(0,1,0)]),(1,[(2,2,3),(3,5,1),(0,6,2)]),(0,[(2,1,3),(3,5,0),(0,6,1)]),(0,[(2,1,3),(3,5,0),(0,1,2)]),(1,[(2,2,3),(3,5,1),(0,2,0)]),(0,[(2,1,3),(3,5,2),(0,0,6)]),(1,[(2,2,4),(3,5,0),(2,1,6)]),(0,[(2,1,4),(3,5,2),(2,0,6)]),(6,[(2,2,3),(0,0,4)]),(1,[(2,1,3),(3,5,0)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,0,3),(3,5,2),(0,6,0)]),(1,[(2,1,3),(3,5,0),(0,1,0)]),(0,[(2,0,3),(3,5,2),(0,0,2)]),(6,[(2,0,3),(3,0,3)]),(1,[(2,1,4),(0,1,0),(3,6,4)]),(0,[(2,0,4),(0,0,2),(3,6,4)]),(6,[(2,2,3),(1,4,0)]),(1,[(2,2,4),(0,1,0),(1,5,6)]),(0,[(2,1,4),(0,0,2),(1,5,6)]),(4,[(0,2,4),(2,1,5)]),(1,[(2,1,4),(0,2,0),(3,6,4)]),(0,[(2,0,4),(0,1,2),(3,6,4)]),(6,[(2,0,3),(3,2,3)]),(1,[(3,1,4),(3,5,0),(0,6,3)]),(0,[(3,0,4),(3,5,2),(0,6,3)]),(1,[(3,2,4),(3,5,0),(3,6,3)]),(0,[(3,1,4),(3,5,2),(3,6,3)]),(6,[(3,2,3),(0,4,1)]),(1,[(3,1,3),(3,5,0)]),(0,[(3,0,3),(3,5,2)]),(1,[(3,1,4),(3,5,0),(0,0,4)]),(0,[(3,0,4),(3,5,2),(0,2,4)]),(1,[(3,2,3),(3,5,4),(3,6,0)]),(0,[(3,1,3),(3,5,4),(3,6,2)]),(0,[(3,0,4),(3,5,3),(0,3,2)]),(1,[(3,1,4),(3,5,3),(0,3,0)]),(0,[(3,0,4),(3,5,3),(0,6,2)]),(1,[(3,1,4),(3,5,3),(0,6,0)]),(1,[(3,1,4),(3,5,3),(0,6,4)]),(0,[(3,0,4),(3,5,3),(0,6,4)]),(0,[(3,0,4),(3,5,3),(0,2,4)]),(1,[(3,1,4),(3,5,3),(0,0,4)]),(1,[(3,1,4),(0,4,0),(3,6,1)]),(0,[(3,0,4),(0,4,2),(3,6,0)]),(6,[(3,2,3),(1,4,1)]),(1,[(3,2,4),(0,0,3),(1,5,6)]),(0,[(3,1,4),(0,2,3),(1,5,6)]),(5,[(0,0,4),(2,3,5)]),(8,[(2,3,0)]),(1,[(3,1,3),(0,0,4),(2,1,6)]),(0,[(3,0,3),(0,2,4),(2,0,6)]),(6,[(3,0,1),(2,0,3)]),(1,[(0,1,2),(0,5,0),(3,6,1)]),(0,[(0,0,1),(0,5,2),(3,6,0)]),(6,[(0,0,2),(3,4,1)]),(1,[(0,1,2),(0,5,0),(3,6,3)]),(0,[(0,0,1),(0,5,2),(3,6,3)]),(0,[(0,0,1),(0,5,2),(1,0,1)]),(1,[(0,1,2),(0,5,0),(1,1,2)]),(0,[(0,0,1),(1,0,1),(0,3,2)]),(1,[(0,1,2),(1,1,2),(0,3,0)]),(0,[(0,0,1),(1,0,1),(3,4,2)]),(1,[(0,1,2),(1,1,2),(3,4,0)]),(1,[(0,1,2),(1,1,2),(0,3,4)]),(0,[(0,0,1),(1,0,1),(0,3,4)]),(1,[(0,1,2),(1,1,2),(1,3,4)]),(0,[(0,0,1),(1,0,1),(1,3,4)]),(0,[(0,0,1),(1,0,1),(2,3,4)]),(1,[(0,1,2),(1,1,2),(2,3,4)]),(1,[(0,1,2),(0,4,0),(2,5,6)]),(0,[(0,0,1),(0,4,2),(2,5,6)]),(6,[(0,0,2),(2,0,3)]),(1,[(0,1,2),(0,4,0),(2,1,6)]),(0,[(0,0,1),(0,4,2),(2,0,6)]),(1,[(0,1,2),(3,3,0),(3,6,5)]),(0,[(0,0,1),(3,3,2),(3,6,5)]),(1,[(0,1,2),(0,3,4),(1,3,4)]),(0,[(0,0,1),(0,3,4),(1,3,4)]),(1,[(0,1,2),(1,3,4),(0,5,6)]),(0,[(0,0,1),(1,3,4),(0,5,6)]),(1,[(0,1,2),(1,3,4),(0,0,6)]),(0,[(0,0,1),(1,3,4),(0,2,6)]),(1,[(0,1,2),(2,4,3),(3,6,5)]),(0,[(0,0,1),(2,4,3),(3,6,5)]),(1,[(1,2,1),(0,2,0),(3,6,3)]),(0,[(1,1,0),(0,1,2),(3,6,3)]),(2,[(0,2,4),(3,5,0)]),(6,[(1,2,0),(3,2,1)]),(1,[(1,1,2),(0,3,5),(0,6,0)]),(0,[(1,0,1),(0,3,5),(0,6,2)]),(1,[(1,1,2),(0,4,5),(3,6,0)]),(0,[(1,0,1),(0,4,5),(3,6,2)]),(1,[(1,1,2),(0,3,5),(0,6,4)]),(0,[(1,0,1),(0,3,5),(0,6,4)]),(1,[(1,1,2),(0,4,5),(3,6,3)]),(0,[(1,0,1),(0,4,5),(3,6,3)]),(1,[(1,1,2),(0,3,5),(0,3,0)]),(0,[(1,0,1),(0,3,5),(0,3,2)]),(1,[(1,1,2),(0,4,5),(3,4,0)]),(0,[(1,0,1),(0,4,5),(3,4,2)]),(1,[(1,1,2),(0,3,5),(1,3,4)]),(0,[(1,0,1),(0,3,5),(1,3,4)]),(1,[(1,1,2),(0,3,5),(2,3,4)]),(0,[(1,0,1),(0,3,5),(2,3,4)]),(1,[(1,1,2),(0,4,0),(3,6,5)]),(0,[(1,0,1),(0,4,2),(3,6,5)]),(6,[(1,0,2),(3,3,4)]),(1,[(1,1,2),(3,3,0),(3,6,1)]),(0,[(1,0,1),(3,3,2),(3,6,0)]),(1,[(1,1,2),(3,3,0),(3,6,5)]),(0,[(1,0,1),(3,3,2),(3,6,5)]),(0,[(1,0,1),(0,3,4),(1,3,4)]),(1,[(1,1,2),(0,3,4),(1,3,4)]),(1,[(1,1,2),(1,3,4),(0,1,6)]),(0,[(1,0,1),(1,3,4),(0,0,6)]),(1,[(1,1,2),(1,3,4),(0,5,6)]),(0,[(1,0,1),(1,3,4),(0,5,6)]),(1,[(1,1,2),(1,3,4),(0,0,6)]),(0,[(1,0,1),(1,3,4),(0,2,6)]),(0,[(1,0,1),(2,4,3),(3,6,0)]),(1,[(1,1,2),(2,4,3),(3,6,1)]),(1,[(1,1,2),(2,4,3),(3,6,5)]),(0,[(1,0,1),(2,4,3),(3,6,5)]),(1,[(1,1,2),(0,5,0),(1,3,6)]),(0,[(1,0,1),(0,5,2),(1,3,6)]),(1,[(1,1,2),(0,5,0),(2,3,6)]),(0,[(1,0,1),(0,5,2),(2,3,6)]),(6,[(1,0,2),(2,1,4)]),(1,[(1,1,2),(0,5,0),(3,4,6)]),(0,[(1,0,1),(0,5,2),(3,4,6)]),(0,[(2,1,0),(3,5,3),(0,6,2)]),(1,[(2,2,1),(3,5,3),(0,6,0)]),(1,[(2,1,2),(3,5,4),(3,6,0)]),(0,[(2,0,1),(3,5,4),(3,6,2)]),(6,[(2,0,2),(3,4,3)]),(1,[(2,2,1),(3,5,3),(0,6,4)]),(0,[(2,1,0),(3,5,3),(0,6,4)]),(1,[(2,1,2),(3,5,4),(3,6,3)]),(0,[(2,0,1),(3,5,4),(3,6,3)]),(1,[(2,2,1),(3,5,3),(1,3,4)]),(0,[(2,1,0),(3,5,3),(1,3,4)]),(1,[(2,2,1),(3,5,3),(2,3,4)]),(0,[(2,1,0),(3,5,3),(2,3,4)]),(0,[(2,1,0),(3,5,2),(0,6,3)]),(1,[(2,2,1),(3,5,0),(1,6,3)]),(0,[(2,1,0),(3,5,2),(1,6,3)]),(1,[(2,2,1),(3,5,0),(2,6,4)]),(0,[(2,1,0),(3,5,2),(2,6,4)]),(1,[(2,1,2),(3,5,0),(3,6,3)]),(0,[(2,0,1),(3,5,2),(3,6,3)]),(6,[(2,0,2),(0,4,1)]),(0,[(2,1,0),(3,5,2),(0,3,4)]),(0,[(2,1,0),(3,5,2),(1,3,4)]),(0,[(2,1,0),(3,5,2),(2,3,4)]),(6,[(2,0,2),(3,0,1)]),(1,[(2,1,2),(0,1,0),(3,6,3)]),(0,[(2,0,1),(0,0,2),(3,6,3)]),(1,[(2,1,2),(0,1,0),(3,6,2)]),(0,[(2,0,1),(0,0,2),(3,6,1)]),(0,[(2,0,1),(0,3,2),(1,5,6)]),(6,[(2,0,2),(1,4,1)]),(1,[(2,1,2),(0,3,0),(1,5,6)]),(6,[(2,2,0),(3,3,0)]),(1,[(2,2,1),(0,4,0),(3,6,1)]),(0,[(2,1,0),(0,4,2),(3,6,0)]),(1,[(2,1,2),(3,4,0),(1,6,5)]),(0,[(2,0,1),(3,4,2),(1,6,5)]),(1,[(2,1,2),(3,3,0),(3,6,1)]),(0,[(2,0,1),(3,3,2),(3,6,0)]),(0,[(2,0,1),(0,3,4),(1,3,4)]),(1,[(2,1,2),(0,3,4),(1,3,4)]),(1,[(2,2,1),(1,3,4),(3,5,6)]),(0,[(2,1,0),(1,3,4),(3,5,6)]),(1,[(2,1,2),(1,3,4),(0,1,6)]),(0,[(2,0,1),(1,3,4),(0,0,6)]),(1,[(2,1,2),(1,3,4),(0,0,6)]),(0,[(2,0,1),(1,3,4),(0,2,6)]),(1,[(2,1,2),(2,3,4),(1,6,5)]),(0,[(2,0,1),(2,3,4),(1,6,5)]),(0,[(2,0,1),(2,4,3),(3,6,0)]),(1,[(2,1,2),(2,4,3),(3,6,1)]),(6,[(0,0,1),(1,0,1)]),(1,[(0,1,0),(0,5,3),(1,5,3)]),(0,[(0,0,2),(0,5,3),(1,5,3)]),(0,[(0,0,2),(2,5,3),(1,6,4)]),(1,[(0,1,0),(2,5,3),(1,6,4)]),(6,[(2,0,1),(1,4,3)]),(0,[(0,0,2),(2,5,4),(3,6,3)]),(1,[(0,1,0),(2,5,4),(3,6,3)]),(6,[(2,0,3),(3,4,1)]),(1,[(0,2,0),(2,5,3),(3,6,1)]),(0,[(0,1,2),(2,5,3),(3,6,0)]),(1,[(0,1,0),(2,5,4),(3,5,4)]),(0,[(0,0,2),(2,5,4),(3,5,4)]),(7,[(3,3,1)]),(1,[(0,2,0),(3,5,4),(3,6,1)]),(0,[(0,1,2),(3,5,4),(3,6,0)]),(0,[(0,0,2),(3,5,3),(1,6,4)]),(1,[(0,1,0),(3,5,3),(1,6,4)]),(6,[(3,0,1),(1,4,3)]),(0,[(0,0,2),(3,5,4),(3,6,3)]),(1,[(0,1,0),(3,5,4),(3,6,3)]),(7,[(3,3,1),(3,4,0)]),(2,[(3,4,1),(3,5,0)]),(4,[(3,4,1),(3,5,2)]),(6,[(3,2,3),(3,4,0)]),(1,[(0,2,0),(3,5,3),(0,6,4)]),(0,[(0,1,2),(3,5,3),(0,6,4)]),(0,[(0,1,2),(3,5,3),(1,6,4)]),(6,[(3,2,1),(1,4,3)]),(1,[(0,2,0),(3,5,3),(1,6,4)]),(0,[(0,1,2),(3,5,3),(3,6,4)]),(6,[(3,2,1),(3,4,3)]),(1,[(0,2,0),(3,5,3),(0,3,4)]),(0,[(0,1,2),(3,5,3),(0,3,4)]),(6,[(3,2,3),(3,3,1)]),(1,[(0,2,0),(3,5,4),(3,4,3)]),(0,[(0,1,2),(3,5,4),(3,4,3)]),(0,[(0,0,2),(3,5,1),(3,6,3)]),(1,[(0,1,0),(3,5,2),(3,6,3)]),(0,[(0,0,2),(0,3,4),(1,3,4)]),(1,[(0,1,0),(0,3,4),(1,3,4)]),(1,[(0,1,0),(1,3,4),(0,5,6)]),(0,[(0,0,2),(1,3,4),(0,5,6)]),(1,[(0,2,0),(1,3,4),(3,5,6)]),(0,[(0,1,2),(1,3,4),(3,5,6)]),(6,[(1,1,3),(3,2,4)]),(1,[(1,3,4),(0,2,5)]),(0,[(1,3,4),(0,1,5)]),(1,[(0,1,0),(1,3,4),(0,0,6)]),(6,[(2,1,3),(1,4,0)]),(1,[(0,1,0),(2,3,4),(1,6,5)]),(0,[(0,0,2),(2,3,4),(1,6,5)]),(1,[(0,1,0),(2,4,3),(3,6,5)]),(0,[(0,0,2),(2,4,3),(3,6,5)]),(1,[(3,1,0),(3,5,3),(0,6,4)]),(0,[(3,0,2),(3,5,3),(0,6,4)]),(1,[(3,2,0),(3,5,4),(3,6,3)]),(0,[(3,1,2),(3,5,4),(3,6,3)]),(1,[(3,1,0),(3,5,3),(1,3,4)]),(0,[(3,0,2),(3,5,3),(1,3,4)]),(1,[(3,1,0),(3,5,3),(2,3,4)]),(0,[(3,0,2),(3,5,3),(2,3,4)]),(0,[(3,1,2),(0,3,4),(1,3,4)]),(1,[(3,2,0),(0,3,4),(1,3,4)]),(1,[(3,2,0),(1,3,4),(0,0,6)]),(6,[(2,1,3),(3,4,2)]),(1,[(3,2,0),(2,3,4),(1,6,5)]),(0,[(3,1,2),(2,3,4),(1,6,5)]),(0,[(0,3,2),(0,0,5),(1,0,5)]),(1,[(0,3,0),(0,1,5),(1,1,5)]),(1,[(0,3,0),(2,2,5),(3,6,4)]),(0,[(0,3,2),(2,1,5),(3,6,4)]),(6,[(2,2,1),(3,4,3)]),(0,[(0,3,2),(2,0,5),(1,6,1)]),(1,[(0,3,0),(2,1,5),(1,6,2)]),(6,[(2,0,1),(1,4,2)]),(0,[(0,3,2),(2,1,5),(3,6,0)]),(1,[(0,3,0),(2,2,5),(3,6,1)]),(3,[(2,3,0),(3,5,2)]),(8,[(2,3,0),(3,4,2)]),(1,[(0,4,0),(2,1,5),(3,1,5)]),(0,[(0,4,2),(2,0,5),(3,0,5)]),(1,[(0,4,0),(2,1,5),(1,3,4)]),(0,[(0,4,2),(2,0,5),(1,3,4)]),(0,[(0,4,2),(2,1,5),(3,6,3)]),(6,[(2,2,3),(3,4,1)]),(5,[(2,3,0),(3,5,4)]),(1,[(0,4,0),(2,2,5),(3,6,3)]),(0,[(0,4,2),(2,0,5),(1,6,1)]),(1,[(0,4,0),(2,1,5),(1,6,2)]),(0,[(0,4,2),(2,0,5),(3,6,1)]),(6,[(2,0,3),(3,4,2)]),(1,[(0,4,0),(2,1,5),(3,6,2)]),(3,[(0,4,0),(2,2,5)]),(6,[(2,0,3),(1,1,3)]),(6,[(2,0,1),(3,3,1)]),(1,[(0,3,0),(2,1,5),(3,4,3)]),(0,[(0,3,2),(2,0,5),(3,4,3)]),(0,[(0,3,2),(3,0,5),(1,6,1)]),(1,[(0,3,0),(3,1,5),(1,6,2)]),(6,[(3,0,1),(1,4,2)]),(0,[(0,4,2),(3,1,5),(3,6,0)]),(1,[(0,4,0),(3,2,5),(3,6,1)]),(1,[(0,4,0),(3,1,5),(3,6,3)]),(0,[(0,4,2),(3,0,5),(3,6,3)]),(1,[(0,4,0),(0,5,3),(3,5,3)]),(0,[(0,4,2),(0,5,3),(3,5,3)]),(0,[(0,3,2),(0,5,4),(1,3,4)]),(1,[(0,3,0),(0,5,4),(1,3,4)]),(6,[(0,1,3),(2,0,4)]),(1,[(0,3,0),(0,5,4),(2,1,6)]),(0,[(0,3,2),(0,5,4),(2,0,6)]),(1,[(0,4,0),(3,5,3),(0,3,0)]),(1,[(0,3,0),(3,5,4),(3,4,3)]),(0,[(0,3,2),(3,5,4),(3,4,3)]),(0,[(0,3,2),(3,5,4),(3,6,0)]),(1,[(0,3,0),(3,5,4),(3,6,1)]),(1,[(0,3,0),(1,3,4),(0,0,4)]),(1,[(3,4,0),(3,5,2),(3,6,1)]),(0,[(3,4,2),(3,5,1),(3,6,0)]),(1,[(1,3,4),(0,2,5),(3,6,1)]),(0,[(1,3,4),(0,1,5),(3,6,0)]),(1,[(1,3,4),(0,2,5),(3,6,0)]),(0,[(1,3,4),(0,1,5),(3,6,2)]),(1,[(1,3,4),(0,0,5),(0,1,6)]),(0,[(1,3,4),(0,2,5),(0,0,6)]),(1,[(1,3,4),(0,0,5),(1,1,6)]),(0,[(1,3,4),(0,2,5),(1,0,6)]),(1,[(1,3,4),(0,0,5),(2,1,6)]),(0,[(1,3,4),(0,2,5),(2,0,6)]),(6,[(1,1,3),(2,0,4)]),(1,[(1,3,4),(0,0,5),(3,2,6)]),(0,[(1,3,4),(0,2,5),(3,1,6)]),(3,[(2,2,0)]),(1,[(2,3,4),(3,5,2),(3,6,1)]),(0,[(2,3,4),(3,5,1),(3,6,0)]),(1,[(2,3,4),(3,5,2),(3,6,0)]),(0,[(2,3,4),(3,5,1),(3,6,2)]),(1,[(2,4,3),(3,5,0),(1,1,6)]),(0,[(2,4,3),(3,5,2),(1,0,6)]),(1,[(2,3,4),(3,5,0),(2,1,6)]),(0,[(2,3,4),(3,5,2),(2,0,6)]),(6,[(2,1,3),(0,0,4)]),(1,[(2,4,3),(3,5,0),(3,2,6)]),(0,[(2,4,3),(3,5,2),(3,1,6)]),(1,[(0,1,4),(0,5,2),(1,1,2),(3,6,7)]),(0,[(0,0,4),(0,5,1),(1,0,1),(3,6,7)]),(1,[(0,1,3),(0,5,2),(0,6,0),(1,1,2)]),(0,[(0,0,3),(0,5,1),(0,6,2),(1,0,1)]),(1,[(0,1,4),(0,5,2),(3,6,0),(1,1,2)]),(0,[(0,0,4),(0,5,1),(3,6,2),(1,0,1)]),(1,[(0,1,3),(0,5,2),(0,6,4),(3,7,0)]),(1,[(0,1,3),(0,5,2),(0,6,4),(1,1,2)]),(0,[(0,0,3),(0,5,1),(0,6,4),(1,0,1)]),(1,[(0,1,3),(0,5,2),(0,6,4),(1,3,4)]),(0,[(0,0,3),(0,5,1),(0,6,4),(1,3,4)]),(1,[(0,1,4),(0,5,2),(3,6,3),(1,1,2)]),(0,[(0,0,4),(0,5,1),(3,6,3),(1,0,1)]),(1,[(0,1,3),(0,5,2),(1,1,2),(1,3,4)]),(0,[(0,0,3),(0,5,1),(1,0,1),(1,3,4)]),(1,[(0,1,3),(0,5,2),(1,1,2),(2,3,4)]),(0,[(0,0,3),(0,5,1),(1,0,1),(2,3,4)]),(0,[(0,0,3),(3,5,1),(0,6,4),(3,7,2)]),(1,[(0,1,4),(3,5,2),(3,6,3),(1,3,4)]),(0,[(0,0,4),(3,5,1),(3,6,3),(1,3,4)]),(0,[(0,0,3),(3,5,1),(3,6,0),(3,6,2)]),(1,[(0,1,4),(3,5,2),(0,6,0),(3,7,3)]),(0,[(0,0,4),(3,5,1),(0,6,2),(3,7,3)]),(0,[(0,0,3),(3,5,1),(3,6,2),(1,3,4)]),(0,[(0,0,3),(3,5,1),(3,6,2),(2,3,4)]),(1,[(0,2,4),(3,5,1),(0,1,3),(1,3,4)]),(0,[(0,1,4),(3,5,0),(0,0,3),(1,3,4)]),(1,[(0,1,3),(0,5,0),(3,6,1),(1,7,2)]),(0,[(0,0,3),(0,5,2),(3,6,0),(1,7,1)]),(1,[(0,1,3),(0,5,0),(3,6,3),(1,7,4)]),(0,[(0,0,3),(0,5,2),(3,6,3),(1,7,4)]),(1,[(0,1,3),(0,5,0),(0,6,4),(1,3,4)]),(0,[(0,0,3),(0,5,2),(0,6,4),(1,3,4)]),(0,[(0,1,4),(0,5,2),(1,1,0),(3,6,7)]),(1,[(0,2,4),(0,5,0),(1,2,1),(3,6,7)]),(0,[(0,1,4),(0,5,2),(1,4,3),(3,6,7)]),(1,[(0,2,4),(0,5,0),(1,4,3),(3,6,7)]),(1,[(0,2,3),(3,5,0),(3,6,1),(1,1,2)]),(0,[(0,1,3),(3,5,2),(3,6,0),(1,0,1)]),(1,[(0,2,3),(3,5,0),(0,6,4),(3,7,1)]),(0,[(0,1,3),(3,5,2),(0,6,4),(3,7,0)]),(1,[(0,1,4),(3,5,0),(3,6,3),(1,3,4)]),(0,[(0,0,4),(3,5,2),(3,6,3),(1,3,4)]),(1,[(0,2,3),(0,5,4),(1,3,4),(3,6,7)]),(0,[(0,1,3),(0,5,4),(1,3,4),(3,6,7)]),(0,[(0,0,3),(0,5,4),(3,6,1),(3,7,2)]),(1,[(0,2,3),(0,5,4),(3,6,1),(1,3,4)]),(0,[(0,1,3),(0,5,4),(3,6,0),(1,3,4)]),(1,[(0,2,3),(0,5,4),(3,6,0),(1,3,4)]),(0,[(0,1,3),(0,5,4),(3,6,2),(1,3,4)]),(1,[(0,1,3),(0,5,4),(1,1,2),(1,3,4)]),(0,[(0,0,3),(0,5,4),(1,0,1),(1,3,4)]),(1,[(0,1,3),(0,5,4),(2,1,2),(1,3,4)]),(0,[(0,0,3),(0,5,4),(2,0,1),(1,3,4)]),(1,[(0,2,3),(3,5,4),(3,6,1),(1,1,2)]),(0,[(0,1,3),(3,5,4),(3,6,0),(1,0,1)]),(1,[(0,2,4),(3,5,3),(0,1,3),(1,1,2)]),(0,[(0,1,4),(3,5,3),(0,0,3),(1,0,1)]),(1,[(0,1,3),(1,1,2),(1,3,4),(0,2,4)]),(0,[(0,0,3),(1,0,1),(1,3,4),(0,1,4)]),(6,[(0,0,1),(1,0,2),(2,1,2)]),(0,[(0,0,3),(1,0,1),(0,1,2),(2,3,7)]),(1,[(0,1,3),(1,1,2),(0,2,0),(2,3,7)]),(6,[(0,0,1),(1,1,3),(2,0,3)]),(1,[(0,1,3),(1,3,4),(0,0,4),(2,1,7)]),(0,[(0,0,3),(1,3,4),(0,2,4),(2,0,7)]),(1,[(0,2,4),(0,1,0),(2,5,6),(3,7,3)]),(0,[(0,1,4),(0,0,2),(2,5,6),(3,7,3)]),(1,[(0,2,4),(0,0,3),(2,5,6),(3,7,1)]),(0,[(0,1,4),(0,2,3),(2,5,6),(3,7,0)]),(1,[(2,1,3),(3,5,2),(0,2,0),(3,7,3)]),(0,[(2,0,3),(3,5,1),(0,1,2),(3,7,3)]),(1,[(2,2,3),(3,5,1),(0,2,0),(2,3,7)]),(0,[(2,1,3),(3,5,0),(0,1,2),(2,3,7)]),(0,[(2,0,3),(3,5,2),(0,1,6),(3,7,3)]),(0,[(2,0,3),(3,5,2),(2,1,6),(3,7,0)]),(0,[(2,1,3),(3,5,2),(0,6,1),(3,7,3)]),(1,[(3,1,3),(3,5,4),(0,4,0),(2,1,7)]),(0,[(3,0,3),(3,5,4),(0,4,2),(2,0,7)]),(1,[(3,1,4),(3,5,3),(0,0,4),(2,1,7)]),(0,[(3,0,4),(3,5,3),(0,2,4),(2,0,7)]),(1,[(0,1,2),(0,5,0),(3,6,4),(3,7,3)]),(0,[(0,0,1),(0,5,2),(3,6,4),(3,7,3)]),(6,[(0,0,2),(3,4,1),(1,0,2)]),(0,[(0,0,1),(0,5,2),(3,6,3),(1,0,1)]),(1,[(0,1,2),(0,5,0),(3,6,3),(1,1,2)]),(0,[(0,0,1),(0,5,2),(1,0,1),(3,6,7)]),(1,[(0,1,2),(0,5,0),(1,1,2),(3,6,7)]),(0,[(0,0,1),(1,0,1),(0,4,2),(3,7,6)]),(1,[(0,1,2),(1,1,2),(0,4,0),(3,7,6)]),(1,[(0,1,2),(1,1,2),(3,3,0),(3,7,5)]),(0,[(0,0,1),(1,0,1),(3,3,2),(3,7,5)]),(1,[(0,1,2),(1,1,2),(0,3,4),(1,3,4)]),(0,[(0,0,1),(1,0,1),(0,3,4),(1,3,4)]),(1,[(0,1,2),(1,1,2),(1,3,4),(0,5,7)]),(0,[(0,0,1),(1,0,1),(1,3,4),(0,5,7)]),(1,[(0,1,2),(1,1,2),(1,3,4),(0,0,7)]),(0,[(0,0,1),(1,0,1),(1,3,4),(0,2,7)]),(1,[(0,1,2),(1,1,2),(2,4,3),(3,7,5)]),(0,[(0,0,1),(1,0,1),(2,4,3),(3,7,5)]),(1,[(1,2,1),(0,2,0),(3,6,4),(3,7,1)]),(0,[(1,1,0),(0,1,2),(3,6,4),(3,7,0)]),(1,[(1,1,2),(0,1,0),(3,6,4),(3,7,3)]),(0,[(1,0,1),(0,0,2),(3,6,4),(3,7,3)]),(4,[(0,2,4),(3,5,1),(3,6,0)]),(0,[(1,0,1),(0,0,2),(0,6,1),(3,7,5)]),(1,[(1,1,2),(0,1,0),(0,6,2),(3,7,5)]),(1,[(1,1,2),(0,3,5),(0,6,4),(1,3,4)]),(0,[(1,0,1),(0,3,5),(0,6,4),(1,3,4)]),(1,[(1,1,2),(0,3,5),(1,3,4),(0,0,7)]),(0,[(1,0,1),(0,3,5),(1,3,4),(0,2,7)]),(1,[(1,1,2),(0,5,0),(2,3,6),(1,7,4)]),(0,[(1,0,1),(0,5,2),(2,3,6),(1,7,4)]),(1,[(1,1,2),(0,5,0),(2,4,6),(3,7,3)]),(0,[(1,0,1),(0,5,2),(2,4,6),(3,7,3)]),(1,[(1,1,2),(0,5,0),(3,3,6),(1,7,4)]),(0,[(1,0,1),(0,5,2),(3,3,6),(1,7,4)]),(1,[(1,1,2),(0,5,0),(3,4,6),(3,7,3)]),(0,[(1,0,1),(0,5,2),(3,4,6),(3,7,3)]),(1,[(2,2,1),(3,5,3),(0,6,4),(1,3,4)]),(0,[(2,1,0),(3,5,3),(0,6,4),(1,3,4)]),(0,[(2,1,0),(3,5,3),(0,2,4)]),(0,[(2,1,0),(3,5,2),(0,6,4),(3,7,0)]),(0,[(2,0,1),(3,5,2),(2,6,3),(3,7,0)]),(1,[(2,2,1),(3,5,0),(3,6,3),(1,7,4)]),(0,[(2,1,0),(3,5,2),(3,6,3),(1,7,4)]),(1,[(2,2,1),(3,5,0),(3,6,4),(3,7,3)]),(0,[(2,1,0),(3,5,2),(3,6,4),(3,7,3)]),(0,[(2,1,0),(3,5,2),(0,3,4),(1,3,4)]),(0,[(2,1,0),(3,5,2),(1,3,4),(0,6,7)]),(0,[(2,0,1),(3,5,2),(1,3,4),(3,6,7)]),(1,[(2,1,2),(0,1,0),(3,6,4),(3,7,3)]),(0,[(2,0,1),(0,0,2),(3,6,4),(3,7,3)]),(0,[(2,0,1),(0,4,2),(1,5,6)]),(6,[(2,0,2),(1,4,3)]),(0,[(2,0,1),(1,3,4),(0,2,6),(1,5,7)]),(1,[(0,2,0),(0,5,4),(1,5,4),(3,6,7)]),(0,[(0,1,2),(0,5,4),(1,5,4),(3,6,7)]),(1,[(0,2,0),(2,5,3),(3,6,4),(3,5,3)]),(0,[(0,1,2),(2,5,3),(3,6,4),(3,5,3)]),(1,[(0,2,0),(2,5,3),(3,6,1),(2,3,5)]),(0,[(0,1,2),(2,5,3),(3,6,0),(2,3,5)]),(0,[(0,1,2),(0,3,4),(1,3,4),(3,5,7)]),(1,[(0,2,0),(0,3,4),(1,3,4),(3,5,7)]),(0,[(0,0,2),(1,3,4),(0,2,6),(1,0,7)]),(1,[(3,1,0),(3,5,3),(0,6,4),(1,3,4)]),(0,[(3,0,2),(3,5,3),(0,6,4),(1,3,4)]),(1,[(3,1,0),(3,5,3),(1,3,4),(0,0,7)]),(0,[(3,0,2),(3,5,3),(1,3,4),(0,2,7)]),(1,[(0,4,0),(0,2,5),(1,2,5),(3,6,7)]),(0,[(0,4,2),(0,1,5),(1,1,5),(3,6,7)]),(0,[(0,3,2),(1,0,5),(0,2,4)]),(1,[(0,3,0),(2,2,5),(3,6,4),(1,3,4)]),(0,[(0,3,2),(2,1,5),(3,6,4),(1,3,4)]),(1,[(0,3,0),(2,2,5),(3,6,1),(1,3,4)]),(0,[(0,3,2),(2,1,5),(3,6,0),(1,3,4)]),(1,[(0,4,0),(2,1,5),(3,1,5),(3,7,3)]),(0,[(0,4,2),(2,0,5),(3,0,5),(3,7,3)]),(1,[(0,4,0),(2,1,5),(3,1,5),(3,7,2)]),(0,[(0,4,2),(2,0,5),(3,0,5),(3,7,1)]),(1,[(0,4,0),(2,2,5),(3,6,3),(1,3,4)]),(0,[(0,4,2),(2,1,5),(3,6,3),(1,3,4)]),(3,[(0,4,0),(2,3,5)]),(5,[(0,4,0),(2,3,5),(3,6,2)]),(1,[(0,3,0),(2,2,5),(3,6,1),(2,3,4)]),(0,[(0,3,2),(2,1,5),(3,6,0),(2,3,4)]),(0,[(0,3,2),(0,5,4),(1,3,4),(3,6,7)]),(1,[(0,3,0),(0,5,4),(1,3,4),(3,6,7)]),(1,[(0,3,0),(0,5,4),(2,2,6),(3,7,1)]),(0,[(0,3,2),(0,5,4),(2,1,6),(3,7,0)]),(6,[(0,1,3),(2,0,4),(1,1,3)]),(1,[(0,3,0),(0,5,4),(2,1,6),(1,3,4)]),(0,[(0,3,2),(0,5,4),(2,0,6),(1,3,4)]),(0,[(1,3,4),(0,0,5),(3,6,1),(3,7,2)]),(0,[(1,3,4),(0,2,5),(0,0,6),(1,0,6)]),(1,[(1,3,4),(0,0,5),(2,1,6),(1,7,2)]),(0,[(1,3,4),(0,2,5),(2,0,6),(1,7,1)]),(1,[(1,3,4),(0,0,5),(2,2,6),(3,7,1)]),(0,[(1,3,4),(0,2,5),(2,1,6),(3,7,0)]),(1,[(1,3,4),(0,0,5),(3,1,6),(1,7,2)]),(0,[(1,3,4),(0,2,5),(3,0,6),(1,7,1)]),(1,[(1,3,4),(0,0,5),(3,2,6),(3,7,1)]),(0,[(1,3,4),(0,2,5),(3,1,6),(3,7,0)]),(0,[(2,4,3),(3,5,0),(3,6,1),(3,7,2)]),(1,[(2,4,3),(3,5,0),(2,1,6),(1,7,2)]),(0,[(2,4,3),(3,5,2),(2,0,6),(1,7,1)]),(1,[(2,4,3),(3,5,0),(2,2,6),(3,7,1)]),(0,[(2,4,3),(3,5,2),(2,1,6),(3,7,0)]),(1,[(0,1,3),(0,5,2),(0,6,4),(3,7,0),(1,1,2)]),(1,[(0,1,3),(0,5,2),(0,6,4),(3,7,0),(1,3,4)]),(1,[(0,1,3),(0,5,2),(0,6,4),(1,1,2),(1,3,4)]),(0,[(0,0,3),(0,5,1),(0,6,4),(1,0,1),(1,3,4)]),(0,[(0,0,3),(0,5,4),(3,6,1),(3,7,2),(1,3,4)]),(0,[(0,0,1),(0,5,2),(3,6,4),(3,7,3),(1,0,1)]),(1,[(0,1,2),(0,5,0),(3,6,4),(3,7,3),(1,1,2)]),(0,[(0,4,2),(2,0,5),(1,6,1),(0,2,3)]),(0,[(0,3,2),(2,1,5),(3,6,0),(0,2,4)]),(0,[(0,3,2),(3,0,5),(1,6,1),(0,2,4)]),(0,[(0,4,2),(3,1,5),(3,6,0),(0,3,2)]),(1,[(0,3,0),(0,5,4),(2,2,6),(3,7,1),(1,3,4)]),(0,[(0,3,2),(0,5,4),(2,1,6),(3,7,0),(1,3,4)]),(3,[(0,0,4),(2,3,5),(3,6,2)]),(1,[(0,1,3),(0,5,2),(0,6,4),(3,7,0),(1,1,2),(1,3,4)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[],[2,1,0,1,2],[4,3,2,1,2,3,4],[2,1,0,4,3,2,1,3,2,4]],[1,3,5,8,9,10,11,12,13,17,18,19,21,22,23,24,25,26,27,28,29,30,31,33,35,40,41,42,43,48,49,50,51,52,53,54,55,56,57,58,60,61,62],[0,2,4,6,7,14,15,16,20,32,34,36,37,38,39,44,45,46,47,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[2,8,32,256,512,1024,2048,4096,8192,131072,262144,524288,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x800000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,4,16,64,128,16384,32768,65536,0x100000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x800000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 892 892 0x1fffff 43 21 0x200000 (oL [0x40000200001,0x200001000008,0x1000008000040,0x8000040000200,0x40000200001000,0x200001000008000,0x8000040000,0x40000200001,0x200001000008,0x1000008000040,0x8000040000200,0x40000200001000,0x200001000008000,0x8000040000,0x40000200001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[43,46,6,8,58,39,50,1,62,2,7,33,85,57,59,22],[25,105,36,103,51,19,16,119,124,13,30,48,113,88,38,84],[197,56,5,897,40,893,895,620,41,93,112,147,637,94,939,47],[892,901,911,965,651,191,971,930,192,563,898,900,902,904,905,907],[962,151,924,925,927,929,45,915,922,931,961,202,32,998,909,910],[964,966,914,918,938,940,108,968,976,117,1102,29,35,894,95,1050],[114,449,903,1005,906,125,908,193,933,936,941,53,66,937,943,944],[96,106,34,963,20,977,973,995,23,1016,1017,1019,31,1020,200,37],[1039,1042,1044,1059,1062,26,184,49,121,27,994,1051,899,621,564,912],[1065,1003,1018,917,652,661,919,1024,554,1027,926,1030,617,1031,622,642],[932,934,982,935,983,1095,1700,1184,68,54,957,959,420,960,123,969],[967,972,979,1002,1013,190,1021,1022,204,146,1058,1063,101,179,1094,1098],[1630,1116,673,1137,97,12,15,28,152,168,181,3,896,951,421,1008],[916,921,493,553,974,948,1083,645,568,855,856,866,867,991,221,52],[69,1702,1187,72,942,358,376,396,122,133,136,188,1192,145,1025,150],[1068,566,199,1091,162,1104,1112,1120,1014,1126,672,676,1134,1135,61,1310],[102,109,118,1041,1043,1055,1057,149,160,163,165]]
def stop_d_4:List (List Nat):=[[y2f,y0,y9,y1,y8],[y1l,y3,yd,y0,y2N]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4:LN true stop_T 4 stop_d_4:=lSF (nl:=0) (nx:=[]) (dH stop_P 1 5 [0xfd37b]) stop_cfg (LN0 true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4:=t16 stop_d_4
theorem stop_n_4:2=stop_d_4.length:=rfl
def stop_d_5_0:List (List Nat):=[[yn,y3N,y0,y9,y1,y5],[y2f,y4,y0,y9,y1,y5],[y2f,y3,y0,y2,y1,y8],[y2g,y0,y9,y1,y8],[y3O,y4,y0,y9,y1,y5],[y2h,y3,y4,y0,y1,y8],[y1W,y3,y4,y0,y9,y1],[y3P,y3,y0,y2,y1,y8],[yh,y3Q,y0,y2,y1,y8],[y1u,y7,y0,y9,y1,y5],[y1v,y7,y0,y2,y1,y8],[y3R,y0,y9,y1,y5],[y3S,y4,y0,y9,y1,y5],[y14,y4,y0,y9,ye,y5],[y1v,yc,y4,y0,y1,y8],[yc,yd,y0,y9,yf,y8],[y2i,yc,y4,y0,y1,y5],[y3T,y4,y0,y9,ye,y5],[y2i,yc,y4,y0,ye,y5],[y1X,y4,y0,y2,ye,y5],[y2h,y3,y4,y0,y1,y3U],[y2O,y3,y4,y0,y1,y3V],[y1u,y3,yA,y0,y9,y1],[y3W,y3,y4,y0,y1,y5],[y74,y3,y4,y0,y2,y1],[y3X,y3,y0,y2,y1,y8],[y3,yd,y0,y2,y2P,yf],[y3Y,y3,yA,y0,y2,y1],[y3W,y3,y4,y0,ye,y5],[y75,y3,y4,y0,y2,y1],[y2Q,y3,y76,y0,y2,y1],[y77,y3,y4,y0,y2,y1],[yj,y4,y0,y1Y,ye,y5],[yH,y1a,y0,y2,ye,y5],[y1W,y3,y4,y0,y1,y3Z],[y1W,y3,yd,y0,y2,yf],[y1l,y3,yd,y0,y2,y2R],[y3,yd,y0,y2S,yf,y8],[y15,yd,y0,y2,yf,y8],[y1l,y3,y4,y0,y2N,y1],[y3,yd,y0,y2j,yf,y8],[y2k,yd,y0,y2,yf,y8],[y3,y40,yd,y0,y2,yf],[y1l,y2T,y3,yd,y0,y2],[y41,y0,y2,y1,y8],[y42,y3,y4,y0,y1,y5],[yH,y43,y4,y0,y1,y5],[y16,y4,y0,y1Y,ye,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=2) (nx:=stop_x_4) (dH stop_P 53 18 [0xd5fd36dd5fd36e040d504e0fd36ffd370fd3704e000fd37110fd372fd373fd373fd37200bd241173347fd374fd375cac8fd376fd377fd377cb3fd378fd379fd3,0x79fd378fd37afd37a2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[y42,y3,y4,y0,ye,y5],[yH,y43,y4,y0,ye,y5],[y78,y3,y4,y0,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=2) (nx:=stop_x_4) (dH stop_P 1 1 [0x4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa stop_l_5_0 stop_l_5_1)
def stop_x_5:=t16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5:51=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[y44,y1H,y4,y0,y1,y5],[y45,y4,y0,y9,y1,y5],[y46,y4,y0,y9,y1,y5],[yn,y3N,y3,y0,y2,y1,y5],[y2f,y3,y4,y0,y2,y1,y5],[y2g,y4,y0,y9,y1,y5],[y2g,y3,y0,y2,y1,y8],[y3O,y3,y4,y0,y2,y1,y5],[y47,y4,y0,y9,y1,y5],[y44,y48,y4,y0,y1,y5],[yx,y0,y9,y1,y5,y8],[yn,yx,y0,y9,y1,y5],[y79,y3,y4,y0,y2,y1,y5],[y49,y3,y0,y2,y1,y8],[yv,y1q,y4,y0,y2,y1,y5],[y7a,y3,y0,y2,y1,y5],[y1q,y3,y0,y2,y1,y5,y8],[yn,y1q,y3,y0,y2,y1,y5],[yY,y2U,y4,y0,y2,y1,y5],[yY,y7,y0,y2,y1,y8],[yz,y4,y0,y2V,y1,y5],[yz,y3,y0,y2,y1,y2W],[y15,y4,y0,y2,y1,y5],[y4a,y3,y0,y2,y1,y8],[y1m,y3,y0,y2,y1,y5],[y2h,y3,y4,y0,y1,y5],[yz,y0,y2,y9,y1,y5,y8],[y1W,y3,y4,y0,y2,y1],[y4b,y4,y0,y9,y1,y5],[y7b,y4,y0,y2,y1,y5],[y4c,y3,y0,y2,y1,y8],[yZ,y2U,y3,y0,y2,y1,y5],[yn,yh,y2U,y0,y2,y1,y5],[y4d,y3,yp,y0,y2,y1],[y3P,y3,y4,y0,y2,y1,y5],[y4e,y3,y0,y2,y1,y8],[yh,y3Q,y4,y0,y2,y1,y5],[y4f,y3,y0,y2,y1,y8],[y1c,y0,y2,y9,y1,y8],[yh,y1c,y0,y2,y1,y8],[y4d,y3,y4g,y0,y2,y1],[y4h,y4,y0,y9,y1,y5],[y1Z,y1d,y3,y0,y2,y1,y5],[y1Z,y4,y0,y2,y9,y1,y5],[yh,y1Z,y4,y0,y2,y1,y5],[yZ,y7,y0,y9,y1,y5],[y7,y0,ym,y9,y1,y5,y8],[y7,y0,y1e,y9,y1,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=51) (nx:=stop_x_5) (dH stop_P 399 76 [0x2e140fd2b1fd2b201e1b2050e1b2b2fd2b3fd2b4114e20e04f4f44fd2b5fd2b64e1d597caf22fd2b701180ca0010cb0088fd2b8fd2b90e011f2214e0cb44fd2b,0xafd2bbfd2bb4e097f9100144f124e121418e4fd2bcfd2bd2e111fd2b1fd2b2040550cb0e04e0fd2befd2bffd2bf4e004e32e0010040d50e144fd2c0fd2c197fd,0x2c2330118e11fd2c3fd2c4fd2c44e0f23cefd2c51e1fd2c6fd2c70fd2c8fd2c9550e3115e0fd2cafd2cbfd2cb4e001e1b2050e1b2b2fd2ccfd2cd0e21180b611,0xfd2cefd2cffd2cfb6e000cccc0e21180b611fd2d0fd2d1fd2d1b6e011c1c1bc0fd2d2fd2d3010bc00c80fd2d3fd2d20f241f501b80fd2d4fd2d54b800df1e1b8,0xfd2d5fd2d42205050e155fd2d6fd2d70e1fd2d8fd2d9331e08e11fd2dafd2dbfd2db4e08335e1fd2dcfd2dd97f51fd2de0e2330fd3b604e204e0fd2dffd2e0fd,0x2e04e0f0000b3e20b3e0f92fd2e1fd2e2fd2e2b3e201cb1e0418e2fd2e3fd2e4fd2e44e014e33e0001e3f0014fd2e5fd2e6fd2e64e20e03fd2dcfd2dd2205050,0xe155fd2e7fd2e8f25cf1e3408e4fd2e9fd2ea011d611cb1e0405e2fd2ebfd2ecfd2ec4e004e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[y7,y0,y2,y9,yf,y1,y8],[yu,y7,y0,y9,y1,y5],[y1v,y7,y4,y0,y2,y1,y5],[y1u,y7,y3,y0,y2,y1,y5],[yr,y7,y0,y2,y1,y8],[y7c,y3,y0,y2,y1,y5],[y7d,y4,y0,y2,y1,y5],[yu,y3,yq,y0,y1,y5],[yu,yv,y0,y2,y1,y5],[yu,y3,yC,y0,y2,y1,y5],[y15,y4,yC,y0,y2,y1,y5],[yu,y3,yT,y0,y2,y1,y5],[yr,yI,y4,y0,y2,y1,y5],[y1m,y3,yI,y0,y2,y1,y5],[yr,y2l,y4,y0,y2,y1,y5],[yr,y7e,y4,y0,y2,y1],[y20,y1d,y3,y0,y2,yf,y5],[yr,y1d,y0,y2,y1,y5],[y3R,y3,y0,y2,y1,y5],[y4i,y4,y0,y9,y1,y5],[y2X,y14,y4,y0,y1,y5],[y14,y4,y0,y9,y1,y5,y8],[y3S,y3,y4,y0,y2,y1,y5],[y14,y3,y4,y0,y2,ye,y5],[y1v,yc,y4,y0,y1,y5],[yc,yd,y0,y9,y1,y5,y8],[yc,yd,y4,y0,y9,yf,y5],[y2a,y4,y0,y9,y1,y5],[yc,yA,y0,y9,y1,y8],[y4j,y4,y0,y9,y1,y5],[yc,y4,y0,y9,ye,y1,y5],[yc,y4,y0,y9,ye,y5],[y4k,y4,y0,y9,y1,y5],[yc,y10,y4,y0,y9,y1,y5],[yc,y3,yd,y0,y2,yf,y8],[y3T,y3,y4,y0,y2,ye,y5],[y7f,y3,y4,y0,y2,ye,y5],[yH,yc,y4,y0,y2,ye,y5],[y2h,y3,y4,y0,ym,y1,y5],[yz,y1s,y0,y2,y9,y1,y5],[y2O,y3,y4,y0,y4l,y1,y5],[yj,y4,y0,y2,y9,y1,y4m],[yj,y4n,y0,y2,y9,y1,y5],[y21,y4,y0,ym,y9,y1,y5],[yj,y4,y7g,y0,y2,y1,y5],[yj,y4,yC,y0,y2,y9,y5],[y22,y7h,y4,y0,y2,y1,y5],[y2m,y4,y0,ym,y9,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=51) (nx:=stop_x_5) (dH stop_P 268 98 [0x11f011e2f261fd2ed1b1fd2eefd2effd2effd2ee550b1f01b13b1b1d60e2b10fd2f00d1fd2f1fd2f2fd2f2fd2f1d1d111fd2f3fd2f400fd2f5fd2f613e01fd2,0xf7fd2f813e01fd2f9fd2fa3fd2fbf52ccfd2fc3fd2fd2f53c1202e00fd2fefd2ff3b602e00fd300fd30101f2711fd302fd303001f26220110f281f261fd30400,0xfd305fd306fd306fd30522fd307fd308fd308002fd308fd307011f021bdf93f03bd37933f020c5b02f03bce10fd309fd30a0bc0bc00f290fd30afd30901f941b,0xdf04bd4f042205050e155fd30bfd30c00cb0e0404e208e2fd30dfd30efd30e4e0220404e2fd30ffd31002f034f2abdfd311fd3122f2b5e1f1354e3fd311fd312,0x4f14442205050e155fd313fd31402f2abdf04bdc5b0f13d7f054420fd2d3fd2d2f540f5510f1500b1fd42a22fd315fd316]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[yj,y4,y0,y2,y9,y1,y2W],[y1m,yj,y0,y2,y9,y1,y5],[y2m,y4,y0,y9,y1,y5],[y1m,y0,y2,y9,y1,y5],[yn,y23,y3,y4,y0,y9,y1],[y2X,yj,y4,y0,y1,y5],[yj,yA,y0,y2,y9,y1,y8],[y16,y4,y0,y2,y9,y1,y5],[y1u,y3,y4,y0,y9,y1,y5],[yj,y4,y0,y4o,y9,y1,y5],[yj,y4,y0,y2,y9,ye,y5],[y4p,y4,y0,y2,y9,y1,y5],[y2n,y4,y0,y2,y9,y1,y5],[y24,y4,y0,ym,y9,y1,y5],[y3,y2o,y0,y2,y1,y5,y8],[y3,y4q,y0,y2,y1,y8],[y3,y7i,y4,y0,y2,y1,y5],[y3,y17,yd,y0,y2,yf,y5],[y3,y17,y0,y2,yf,y1,y8],[y3,y17,y0,y2,ye,y1,y5],[y3,y17,y0,y2,ye,y5],[y3,y17,y0,y2,y2Y,y1,y5],[y1v,y3,y4,y0,y2,y1,y8],[yn,y7j,y3,y0,y2,y1,y5],[y3X,y3,y4,y0,y2,y1,y5],[y3,y1n,y0,y2,y9,y1,y8],[y4r,y4,y0,y2,y9,y1,y5],[y3,y7k,y4,y0,y2,y1,y5],[y3,yd,y0,y2,y2P,y1,y5],[y3,yd,y0,y2,y9,yf,y8],[y3,y4s,y4,y0,y2,yf,y1],[y3,yA,y0,y2,yM,y1,y8],[y3,y4,y0,y2,y4t,y1,y5],[y3Y,y3,y4,y0,y2,y1,y5],[y3,y4,y0,y2,yM,ye,y5],[y2i,y3,y4,y0,y2,y1,y5],[y16,y4,y0,y2,y9,ye,y5],[y3,y4,y0,y2,y4t,ye,y5],[y2i,y3,y4,y0,y2,ye,y5],[y3,y7l,y4,y0,y2,y1,y5],[y7m,y3,y4,y0,y2,y1,y5],[y3,y4,y0,y2,y7n,y1,y5],[yn,y4u,y3,y4,y0,y2,y1],[y3,y2o,y0,y2,y4v,y1,y5],[y3,y4,y0,y2,yM,y1,y7o],[y3,y4w,y0,y2,yM,y1,y5],[y4x,y4u,y3,y4,y0,y2,y1],[y3,y4w,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=51) (nx:=stop_x_5) (dH stop_P 162 100 [0x116fd317fd3180e010b12200fd316fd315fd315fd31611fd318fd317fd317fd318001fd31900df0022fd31afd31bfd31b002fd31bfd31a11d800f160d6f56f17,0xf03116e2f576e0308e0fd31cfd31dfd31d4e097340fd31efd31ffd31efd31f1f01f29fd3b9117920f581100f58d9f590fd2947f18f04b0f5ab4f18303f2cda3,0xf5b9737933f5bc5b0227923f2bf13dbc5b04b0c54f1449727920f953fd3ff13fd320fd321fd322fd323f96f5c3fd322fd323]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[yU,y4,y0,y2,yM,y1,y5],[y3,y4,y0,y2,yM,y1,y7p],[y3,y7q,y0,y2,yM,y1,y5],[y2p,y3,y0,y2,y1,y5,y8],[y4y,y3,y0,y2,y1,y8],[y7r,y3,y4,y0,y2,y1,y5],[y1p,y3,y0,y2,yf,y1,y8],[yr,yN,y4,y0,y2,y1,y5],[y2p,y3,y4z,y0,y2,y1,y5],[y21,y4,y0,y2,y4A,y1,y5],[y4B,y7s,y3,y4,y0,y2,y1],[y3,yN,y4,y0,y2,y1,y7t],[y4C,y3,yN,y0,y2,y1,y5],[y4C,y3,y0,y2,y1,y5],[y3,yN,yA,y0,y2,y1,y8],[y3,y4D,y4,y0,y2,y1,y5],[y7u,y3,y4,y0,y2,y1,y5],[y3,yN,y4,y0,y2,ye,y5],[y3,y7v,y4,y0,y2,y1,y5],[y7w,y3,y4,y0,y2,y1,y5],[yh,y1m,y0,y2,y1,y5],[y1f,y2X,y4,y0,ym,y1,y5],[yh,y7x,y4,y0,y2,y1,y5],[yh,yj,y4,y0,y2,ye,y5],[y3,y4,y0,y2,y1,y7y,y8],[yr,y7z,y4,y0,y2,y1,y5],[yr,yJ,y4,y0,y2,y1,y8],[yh,y3,yd,y0,y2,yf,y8],[y3,y4,y0,y2,y1,y4E,y5],[yH,yJ,y4,y0,y2,y1,y5],[y3,y4,y0,y2,ye,y4E,y5],[y3,y4D,y4,y0,y2,ye,y5],[yh,y16,y4,y0,y2,ye,y5],[yH,yJ,y4,y0,y2,ye,y5],[y3,y4,y7A,y0,y2,y1,y5],[y2Z,y3,y4,y0,y2,y1,y3U],[y7B,y3,y4,y0,y2,y1],[y1f,y3,y4,y0,y2,y1,y3V],[yu,y3,y7C,y0,y2,y1],[yu,y21,y0,y2,y1,y5],[yu,y7D,y3,y0,y2,y1,y5],[y4F,y3,y0,y2,y1,y5,y8],[y3,y7E,y4,y0,y2,y1,y5],[y1f,y3,y4,y0,y2,ye,y5],[y1u,y3,yA,y0,y2,y1],[yj,y4,y0,y2,ye,y25,y5],[yH,yj,y4,y0,y2,ye,y5],[y4G,y3,y0,y2,y1,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=51) (nx:=stop_x_5) (dH stop_P 161 12 [0x3fd324fd325fd326fd3273f5c0f97d0330118e10fd328fd329fd3294e09706fd32ad02fd32bfd434f98f5dfd32cf99313fd32dfd32efd32efd32ffd330fd3301,0x1fd32ffd33003f2cdafd331297fd33237933fd333c5b02f0609701fd334fd33520b0011fd336fd337bcb1f9a66b50fd3383f162d7fd3384c5b0fd332d7db401b,0x1b1fd339fd33a113e01fd33bfd33c13e01fd33dfd33eb8b1b1fd245d0b0b8e11fd33ffd3404b81b8f171e1b8fd340fd33f11fd341fd341f07330118e10fd342f,0xd343fd3434e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[y1a,y3,y0,y2,ye,y5],[yH,y29,y4,y0,y2,ye,y5],[y2q,y3,yd,y0,y2,yf,y5],[y2q,y3,y4,y0,y1,y3Z,y5],[y7F,y3,y4,y0,y1,y5],[yz,y1I,y0,y2,y1,y5,y8],[y1W,y3,y4,y0,y2,yf,y1],[yz,y3,yd,y0,y2,yf,y8],[yu,y3,yd,y0,y2,yf,y5],[y1l,y3,y4,y0,y2,y1,y2R],[y3,yd,y1I,y0,y2,yf,y8],[y3,yd,y4H,y0,y2,y1,y8],[y3,yd,y0,y2V,y1,y5,y8],[y3,yd,y4,y0,y2S,yf,y5],[y15,yd,y0,y2,y1,y5,y8],[y15,yd,y4,y0,y2,yf,y5],[yr,y1w,y0,y2,y1,y5],[yr,y7G,y4,y0,y1,y5],[yr,y3,yd,y0,y2,yf,y8],[y3,y4I,y0,y2,y1,y8],[y15,y0,y2,y1,y5,y8],[yn,y15,y0,y2,y1,y5],[y11,y3,y4,y0,y2N,y1,y5],[y3,yd,y0,y2j,y1,y5,y8],[y3,yd,y4,y0,y2j,yf,y5],[y2k,yd,y4,y0,y2,yf,y5],[y2k,y4,y0,y2,yf,y1,y8],[y1w,y3,yd,y0,y2,yf,y5],[y1w,y3,y0,y2,yf,y1,y8],[y20,y1w,y3,y0,y2,yf,y5],[y3,y40,y4,y0,y2,yf,y1],[y1l,y2T,y3,y4,y0,y2,y1],[y2r,y3,yd,y0,y2,yf,y8],[y1a,y3,yd,y0,y2,yf,y5],[y30,y3,yd,y0,y2,y1],[y41,y4,y0,y2,y1,y5],[y4J,y3,y0,y2,y1,y8],[y30,y3,y1n,y0,y2,y1],[y11,y4K,y3,yd,y0,y2,yf],[y11,y30,y3,y0,y2,yf,y1],[y1l,y3,yd,y0,y2,yf],[y3,y7H,y4,y0,y2,y1,y5],[y16,y4,y0,y2,y1,y25,y5],[y3,y4,y0,y1Y,ye,y1,y5],[y1X,y4,y0,y2,ye,y1,y5],[yH,y4L,y4,y0,y2,y1,y5],[y1X,y4,y0,y2,y1,y5],[y3,y4,y0,y4M,ye,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=51) (nx:=stop_x_5) (dH stop_P 216 67 [0x4e0f08fd344fd3454f08f5e30b1b1fd346fd3471fd437fd264fd2203770f09fd2d5fd2d4f5ff5ab0fd438a30fd3a0f60fd3483fd349fd34afd34afd268066f61,0xf62fd26b4f0afd34bfd34c01ccdcd2f63dc02e00fd34dfd34e02e00fd34ffd350f0af9bbe0e01131b1fd351fd352fd352fd351fd353fd35300fd34bfd34cfd34,0xcfd34b010fd354e4fd355fd35601fd409f64f65fd284fd2844f654f2d0f2df9cf9d340b6c1c14b677f661f673f68f69fd40bf5ab03b8fd43ffd40dbb3433f9ef,0x9f331e03f9ff9e10f2e00fd359fd35a0e21fd3db330d1010fd35b0d1fd35cfd35dfd35dfd35cd1e1f9ef9f330e03f9ff9e3e3b7ee97fd35efd3dcfd35f02f074,0xfd360fd361fd360fd361fa0fa1fa0fa1fd3dc2f19fa0fa1fd364fd365fd364fd365]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[y4N,y4,y0,y2,ye,y1,y5],[y1a,y3,y0,y2,ye,y1,y5],[yH,y16,y4,y0,y2,ye,y5],[yH,y3,y4,y0,y2,ye,y5],[y7I,y3,y4,y0,y2,ye,y5],[y16,y4,y0,y2,ye,y25,y5],[yH,y3,y4,y0,y1Y,ye,y5],[y3,y4,y0,y1Y,ye,y5],[yH,y3,y4,y0,y7J,ye,y5],[y1X,y3,y4,y0,y2,ye,y5],[y1X,y4,y0,y2,ye,y5],[yH,y4L,y4,y0,y2,ye,y5],[y3,y4,y0,y4M,ye,y5],[y4N,y4,y0,y2,ye,y5],[y7K,y3,y4,y0,y2,y1,y5],[yu,y3,y10,y0,y2,y1,y5],[y2n,y4,y4O,y0,y2,y1,y5],[y3,y10,y4,y0,y7L,y1,y5],[y4P,y10,y4,y0,y2,y1,y5],[y31,y7M,y4,y0,y2,y1,y5],[y4P,y4,y0,y2,y1,y5],[y1w,y3,y0,y2,y2Y,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=51) (nx:=stop_x_5) (dH stop_P 62 63 [0xfd366fd367fd366fd3672fd3dd2fd344fd345fd345d34f05f05fa2fd35fd3f055e1d354e3fd360fd3614e0fa0fa1fa24f08f2ff5efd364fd36544fd366fd3674,0xfd3e097fd3683f6a02fd369fd36afd36bfd36cfd3e1200fd36bfd36cfd287c1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5)))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa stop_l_6_0 (LNa stop_l_6_1 stop_l_6_2)) (LNa stop_l_6_3 (LNa stop_l_6_4 stop_l_6_5)))
def stop_x_6:=t16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6:262=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[yY,y1H,y4,y0,y2,y1,y5],[yY,y48,y4,y0,y2,y1,y5],[yx,y7,y4,y0,y9,y1,y5],[y45,y3,y4,y0,y2,y1,y5],[y46,y3,y4,y0,y2,y1,y5],[y2g,y3,y4,y0,y2,y1,y5],[y47,y3,y4,y0,y2,y1,y5],[yx,y4,y0,y9,y1,y5],[yx,y3,y0,y2,y1,y5,y8],[yn,yx,y3,y0,y2,y1,y5],[y7,y1q,y3,y4,y0,y2,y1,y5],[yh,y7N,y1H,y4,y0,y1,y5],[y7O,y3,y4,y0,y2,y1,y5],[y49,y3,y4,y0,y2,y1,y5],[yY,y3,y4,y0,y4Q,y1,y5],[y7P,y3,y4,y0,y2,y1,y5],[yY,y3,y4,y0,y2,y7Q,y1,y5],[y1q,y3,y4,y0,y2,y1,y5],[yY,y7,y4,y0,y2,y1,y5],[yY,yj,y4,y0,y2,y1,y5],[yY,y3,y4,y0,y2,y1,y8],[yn,y7R,y3,y0,y2,y1,y5],[yr,y1H,y4,y0,y2,y1,y5],[yu,y3,yp,y0,y2,y1,y5],[y1o,y3,y4,y0,y7S,y2,y5],[yr,y7T,y4,y0,y2,y1,y5],[yr,y3,y4,y0,y2,y1,y5],[yu,y3,y1C,y0,y2,y1,y5],[yu,y3,y4,y0,y2,y1,y5],[y2Z,y3,y4,y0,y2,y1,y5],[y4a,y3,y4,y0,y2,y1,y5],[y2q,y3,y4,y0,y2,y1,y5],[yz,y4,y0,y2,y9,y1,y5],[yh,yz,y4,y0,y2,y1,y5],[yz,y3,y0,y2,y1,y5,y8],[yn,yz,y3,y0,y2,y1,y5],[y4b,y3,y4,y0,y2,y1,y5],[y7U,y3,y4,y0,y2,y1,y5],[y4c,y3,y4,y0,y2,y1,y5],[y1o,y7,y3,y4,y0,y2,y1,y5],[y1o,y3,y4,y0,y9,y1,y5],[yh,y7V,y4,y0,y2,y1,y5],[y1o,y3,y4,y0,y2,y1,y8],[yn,y7W,y3,y0,y2,y1,y5],[y1o,y3,y4,y0,ym,y2,y5],[y1o,y3,y4,y0,y2,yf,y5],[yZ,y3,yp,y0,y2,y1,y5],[yZ,y3,y4g,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 1037 25 [0x2e50e31120204e10fd0cdfd0cee12e1001e14e10fd0cdfd0ce2e202fd588050e020505e005050e322fd0cffd0d00e01e09e007701150e21ca1100fd0d1fd0d20,0x2201331449e04771221e0233244f224e2fd58bfd0d3fd0d4110e21199701177f910e01c81e00df00fd0d5fd0d60220e019971e277fd58f21331220044f004e11,0xf0be2fd0d7fd0d82e005055fd59120ca505fd58a0c80e0fd5901515e2151505f011f2702e3fd0d0fd0d0fd0cffd0cffd0d0e32e50880e140550df0e04e0f014e,0x1fd0d9fd0dafd0da4e004e32e0010e111cb1e0001f2711fd0dbfd0dc020255cdafa324d54e60fd0defd0df0e0119973022033077fd69a20e220011fd0e0fd0e1,0x32231e081702211778e122101e08118114f0341fd0e2fd0e30e03310fd0e4e0220fd0e5fd0e5fd69c2e1020e02020040fd0e6fd0e40e13e001fd491009e00773,0x220330f3020e220040fd0e7fd0e8fd0e9fd69c70e020fa4d4fd0ea022012217fd0ebe1fa3e00221e00330b2b2f2bf13fa3fd0ebfd0ebfa3fa31100330033002,0x2002e0020f140e110d700fd0ecfd0ed0077002200770010e22e00e166fd0eefd0ef1e0441fd48f14e034fd69e4e01d70114e064e265e0fd0f0fd0f1fd0f14e60,0xe2330fd4930e2104e0fd0f2fd0f30022002e00e366b1e1fd0f40066fd0f5fd0f611221e33e0116e11e1fd0f71b1fd0f8fd0f94e002001e40e020b1fd59cb1e06,0xe1b1b1fd0f40066fd0f5fd0f6e003310beefd01121b1fd497b1e06e311fd0f71b1fd0f8fd0f902201e0bbefd00e03310997002201f6b022f300e2110010f3000,0x66fd0fafd0fb0e01e09e0077022118001e00f0c00fd0fcfd0fd0220e019971e233fa5013310fa6006e011fa50110fd0fefd0ff1e3ca1e0b2fd6a7151b111f181,0xb2b2fd100fd101001b20e1f170e01e750e1fd102fd1030e2b10500f0c0e0c6fd6a9f180e0fd104fd105fd105c6010fd106e30f950010e31180e111fd107fd108,0xe03320507002e00112250e15e1fd398550550e0fd109fd10a012e010fd5a51e19e017731e231fa521331224e01fd10bfd10c4432231e08171e2338e13310441,0xe28e0f0d88fd10dfd10e880550cda4fd6a04fd6adb34e2fd5a4464e20e0b3b344fd10ffd10f4e0b3e0fd110fd1114e614e20e04fd5a8fd112fd113004e21f6c4,0xe214e5fd114fd114b3b3fd115fd116fd1164e2b3e20b3e2100b3fd4a2fd117fd118114e02e004e41e504b3e13e004e40e14e10e03e911044331b3e2fd119fd11,0xae13e10e330b3e0fd119fd11a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y1c,y7,y3,y0,y2,y1,y8],[y4e,y3,y4,y0,y2,y1,y5],[y4f,y3,y4,y0,y2,y1,y5],[y1c,y4,y0,y2,y9,y1,y5],[yh,y1c,y4,y0,y2,y1,y5],[y1c,y3,y0,y2,y1,y8],[y1Z,y7,y3,y4,y0,y2,y1,y5],[yn,y7X,y3,yp,y0,y2,y1],[y4h,y3,y4,y0,y2,y1,y5],[yZ,y3,y4,y0,y2,y7Y,y1,y5],[y1Z,y3,y4,y0,y2,y1,y5],[yZ,y3,y4,y0,y2,y4R,y1],[yZ,y7,y3,y0,y2,y1,y5],[yZ,y3,y4,y0,y9,y1,y5],[yh,y7Z,y4,y0,y2,y1,y5],[yZ,y3,yd,y0,y2,y1,y5],[y80,y3,y4,y0,y1e,y1,y5],[y7,yp,y4,y0,y9,y1,y5],[y7,y0,y2,y9,y1,y5,y8],[yn,y7,y0,y2,y9,y1,y5],[y7,y4,y0,ym,y9,y1,y5],[y7,y4,y0,y1e,y9,y1,y5],[y7,y4,y0,y2,y9,yf,y1,y5],[yh,y7,y0,y2,y1,y5,y8],[yn,yh,y7,y0,y2,y1,y5],[y7,y1H,y3,y0,y2,y1,y8],[y81,y3,y4,y0,y1e,y2,y1],[y7,y3,y0,ym,y2,y1,y5,y8],[y7,y3,y0,y1e,y2,y1,y8],[y7,y3,y0,y2,yf,y1,y8],[y3,y4,y82,y0,y2,y1,y5],[y83,y3,y4,y0,y2,y1,y5],[y1f,y7,y4,y0,y2,y1,y5],[yu,y7,y3,y0,y2,y1,y5],[y3,y4,y84,y0,y2,y1,y5],[y3,y4,y85,y0,y2,y1,y5],[y86,y3,y4,y0,y2,y1,y5],[yr,y7,y4,y0,y2,y1,y5],[y11,y7,y3,y0,y2,y1,y5],[y32,y3,y4,y0,y2,y1,y5],[y4S,y3,y4,y0,y2,y1,y5],[yv,yj,y4,y0,y2,y1,y5],[yx,yv,y4,y0,y2,y1,y5],[y32,yv,y4,y0,y2,y1,y5],[y4S,y3,y4,y0,y4Q,y1,y5],[yv,y4,y0,ym,y2,y1,y5],[y32,y3,y4,yT,y0,y2,y1,y5],[y4T,y3,y4,y0,y2,y87,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 1168 109 [0x3e20118e0fa7880505e20505e2fd11bfd11cfd11c3e00e022109973022033077fd4a40e2110010f310050f0900fd11dfd11e022013317b39e0b37732230e0330,0xb3fd4a6b3e1f0ab3b3fd11ffd12011001e1c81e0818e4dc8e1fd121fd122001b3e13e0001e5fd3a01010f0e00fd123fd1243e008080df1e0fd4a51f0c808fd4a,0x78fd4aa30404e0dc4f0e40404e21441fd11cfd11cfd11bfd11bfd11ce431414e23e30330cda5535f0853e25e1fd125fd1260e03320507002e00107750e15005f,0x2d5e00e2fd127fd128711fd129fd6b8031fd043f6d022013317fd12ae1fd12be012210e0330f68f2efd106fd106fd12afd12b0e0220e01fd12ce03e31fd12dfd,0x12dfd6b8004e33313fd12efd12c1122012203e00e311fd39b1e0301f3211fd12ffd13004e0fd5b1404e0fd6b94e1201f3201e064e268e4fd131fd1324e401e0f,0xd5b41e0221e0b3e2fd133fd134117701717711331106e4113e013fd135fd136332e102e1020e22004040fd137fd13840e12e3121515e215002e03155122fd139,0xfd13a04f014455f18554dc445e1fd13bfd13cfd13c4e0f194e0d34e3f1a4e32e01e3401f271e0418e4fd13dfd13e0014e02201ca1e021fa81b11e1f2ff191e02,0x2fd13ffd14012e00e0200c80e0208e2fd6bb8e00f3210d30022fd141fd142020b3e0015b151f1afd047fd046002fa90033004e4040550f0e0e04fd143fd144fd,0x1444e004e72e0010e033001e3f071e00fd145fd1463e40405e0330104e6fd147fd148fd1483e403e1004e1331e0314fd149fd14a334105b1b140f19fd050fd04,0xf033f333300df0e21fd6a115e30d701d311fd14bfd14cfd14c3e004e2330b100f0c0e0fd05103f1a0e2f3400fd14dfd14efd14e3013303e0020223237565e225,0x120330fd14ffd1500e011997702201725020e03300fd6c300fd151fd152003300330022002e0020fd1530e1fd154fd15511221122113e0116e111fd1561b161f,0x2f11fd157fd158323223237464e26474e2fd159fd15a323213137464e234032332fd15bfd15c440e011997002e001fd6c415030e3711fd15dfd15e0033003300,0x2e00066b10fd15f0e160f3400fd160fd1611122012203e00e111fd162330011fd163fd1640e12e001009e00770221050e1b2e00e0fd165faa02201331449e047,0x734e231123324e0b3fd167fd168144fd0e50e030e0220770e03e001fd4b900fd169f23f230cece2e30e3fd16afd1692e20505e005050e22e00e0fd16bfd16c0e,0x12e001fd4b900faaf23f230cece0221050e1b2b20d2d20e0fd165faa0220133144fd168fd0e6fd0e64fd0e4fd0e44e0123324e0b3fd167fd168144fd0e505012,0x1e1311f9a1b1e0fd16d1f23ce1ce1fd16efd16d1e02033022113fd4bb2fd062f355b20fd165faafd16fc2fd6c820bcfd170fd171fd171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y4T,y3,y4,y0,y2,y1,y5],[yz,y3,y4,yC,y0,y2,y1,y5],[yz,y3,y4,y0,y2,y1,y5],[yj,y3,y4,yC,y0,y2,y5],[y1J,y4U,y3,y4,y0,y2,y1],[yj,y4V,y3,y4,y0,y2,y1,y5],[y4V,y3,y4,y0,y2,y1,y5],[y1J,y23,y3,y4,y0,ym,y2,y1],[y1J,y23,y3,y4,y0,y2,y1],[y20,y2l,y3,y4,y0,y2,y1,y5],[y20,y3,y4,y0,y2,y1,y5],[y4W,y3,y4,y0,y88,y2,y1,y5],[y4W,y3,y4,y0,y2,y1,y5],[yz,y3,yI,y4,y0,y2,y1,y5],[y2l,y3,y4,y0,y2,yf,y5],[y4X,y3,y4,y0,y2,y1,y5],[y1d,y3,yd,y0,y2,y1,y5],[y20,y1d,y3,y0,y2,y1,y5],[y4X,y3,y4,y0,y2,y4R,y1],[y1c,y1d,y3,y0,y2,y1,y5],[y1d,y3,y0,y2,yf,y1,y5],[yr,y89,y4,y0,y2,y1,y5],[y3,yd,y4,y4Y,y0,y2,y1,y5],[y3,y4,y4Y,y0,y2,y1,y5],[yr,yK,y4,y0,y2,yf,y1,y5],[yr,yK,y4,y0,y2,y1,y5],[y1f,y14,y4,y0,y2,y1,y5],[y4i,y3,y4,y0,y2,y1,y5],[y14,y4,y0,y9,y1,y5],[y14,y3,y4,y0,y2,y1,y5,y8],[yc,yd,y4,y0,y9,y1,y5],[y1K,yc,y4,y0,y9,y1,y5],[yc,yA,y4,y0,y9,y1,y5],[yc,y4,y0,y9,y1,y5,y8],[yn,yc,y4,y0,y9,y1,y5],[y8a,y3,y4,y0,y2,y1,y5],[yr,yc,y4,y0,y2,y1,y5],[yc,y3,yd,y0,y2,y1,y5,y8],[yc,y3,yd,y4,y0,y2,yf,y5],[y2a,y3,y4,y0,y2,y1,y5],[yc,y3,yA,y0,y2,y1,y8],[y4j,y3,y4,y0,y2,y1,y5],[yc,y3,y4,y0,y2,ye,y1,y5],[yc,y3,y4,y0,y2,ye,y5],[y4k,y3,y4,y0,y2,y1,y5],[yc,y3,y10,y4,y0,y2,y1,y5],[yz,yj,y4,y0,y2,y9,y1,y5],[yj,y4,y1s,y0,y2,y9,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 1058 95 [0xe03310997002e001f6b12230e2fd17266fd170fd171fd4bd2fd173fd17450f6eafd1750e01e0aef400e033003e020e0fd174fd1740e0b200b2b200fd176fd17,0x70e26e1b1fd6c60fab2203e00fd179fd17a3fd17bfd17cfd17d200f1be1fd17bfd17b13317997122023320220fd17efd17efd17be10e011b8b8fd17ffd1800e2,0x11001fd5bf0fd1812203e00e0fd17ffd18032fd5c4fd06bf365b61fd182fd183012e0101e19e01771e2503301e0fd183c1c1fd106fd106fd182fd183b6e0c4fd,0x6cb1b8fd184fd18502201e099772211332013e010fa66e0fd186e0b8b8fd5c6b8fd187fd18850f6eab6b6fd189fd18ae132b6e00b1b120e0b6b60e0b60e02201,0x331449e047732230e04e224e0b3fd18bface004fd12d01e021e17177133021201fd5c71e2fd18df25f251cfcf1e23e2fd18efd18d331e12e010fd5c711fd18ff,0x25f251cfcf1e2503301fd18f1c1c11b6b611fd190fd18ffd3bcc10220133144facfd12efd12e4fd12cfd12c32234e004e0b3facfacfd18bfac044fd12d3e2080,0x802211808e233011fd191fd1920510fd3bcc130b1e020200f6f00fd1930f25cf0cf0fd194fd193e0021233003e00e12e00e36f6f0b1b1fab00fd195fd196fd19,0x72fd198fd19931020212b2b21fd1972fd199fd199fd197fd197fd19afd19a7997122132230330fd198fd19911fd19bfd19bbce000fd19cfd19d6e22e06e1b16f,0xd19e0660fd3bb66fd19cfd19d2e4001e3200fd19ffd1a00220e019971e2332013e010fd5ca0061f701e2fd1a100fd1a2fd1a30ca1e0f701f71f93e0f712f722e,0x10fd5890e0fd5cb1f71e02e11bde00f0f102e3f71f71f93f93f71e32e50bde000f37b01e033f05f0f0bafadf38ba01ca1e121e0b21b21b21e1fd1a6f2af2a1f7,0x3f73112e01b2fd5d01504401fd1a61b21bdbd1d81b2b2fd1a7fd1a6f16bd0442244fd5d3455144fd1a8f2af2a4f73f734e20448844bdbd4e08e0fd1a9fd1a8e0,0x4e1bdbd00c80e1201180f310e011808e20808e2f1c8e1fd1aafd1ab05f015e1f0f554fd5924e1f744e1244d8550f1c10e044fd1acfd1ade44f2a4e3fd5d14fd3,0xca4db44bd4bd1e22211fd5d81e0fd1aee012244bdbdfd5d91441f271e0414e218e4fd1affd1ae00fd59e0331199701f6b12230e111fd1b0fd1b10022002e0006,0x6b1b1fd1b20066fd1b3fd1b400110d8b1b1baf99baf164f990e03320505e002250e21f751100fd1b5fd1b60e1df0e0300404e00404e6f1c4e10f0be0fd1b7fd1,0xb8fd1b84e223320404e00404e4f7444fd1b9fd1ba0202f384b04fd3ca40f39bafd1bbfd1bc21445e1b04fd1bcfd1bc44fd3cf4f1d4e4db4e0f3afd1bbfd1bc4f,0xd4d70e03320505e005050e21f761100fd1bdfd1be0202f3bf39bafaeb400fd6e45f771fd100fd10100f7716fd4da6e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y22,yj,y4,y0,y2,y9,y1,y5],[yu,y3,y4,y0,ym,y9,y1,y5],[yu,y3,y4,y0,y9,y1,y5],[y14,yj,y4,y0,y9,y1,y5],[y2O,y3,y4,y0,ym,y1,y5],[yj,yA,y4,y0,y2,y9,y1,y5],[yj,y4,y0,y2,y9,y1,y5,y8],[yn,yj,y4,y0,y2,y9,y1,y5],[y3,y2o,y4,y0,y2,y1,y5],[y8b,y3,y4,y0,y2,y1,y5],[y3,y4q,y4,y0,y2,y1,y5],[y8c,y3,y4,y0,y2,y1,y5],[y3,y17,yd,y0,y2,y1,y5],[y1K,y3,y4,y0,y2,y8d,y1],[y3,y17,y0,y2,y1,y5,y8],[yn,y3,y17,y0,y2,y1,y5],[y3,y17,y4,y0,y2,yf,y1,y5],[y1v,y3,y4,y0,y2,yf,y1,y5],[y1v,y3,y4,y0,y2,y1,y5],[y3,y1n,y4,y0,y2,y9,y1,y5],[y11,y3,y4,y0,y2,y9,y1,y5],[y3,yd,y0,y2,y9,y1,y5,y8],[yn,y3,yd,y0,y2,y9,y1,y5],[y3,yd,y4,y0,y2,y9,yf,y5],[yU,y4,y0,y2,y9,y1,y5],[y3,y8e,y4,y0,y2,y1,y5],[y3,yA,y0,y2,y9,y1,y8],[y3,yA,y4,y0,y2,yM,y1,y5],[y33,y4,y0,y2,y9,y1,y5],[y3,y4,y0,y2,yM,y1,y5,y8],[y3,y4,y0,y2,y2P,y1,y5],[y3,y4,y0,y2,y9,ye,y1,y5],[y3,y4,y0,y2,y9,ye,y5],[y24,y4,y0,y2,y9,y1,y5],[y3,y4s,y4,y0,y2,y1,y5],[y3,y10,y4,y0,y2,y9,y1,y5],[yn,y3,y4,y0,y2,yM,y1,y5],[y3,y2o,y4,y0,y2,yM,y1,y5],[y3,y4,y0,y2,yM,y4v,y1,y5],[y2Q,y3,y4,y0,y2,yM,y1,y5],[y2Q,y3,y4,y0,y2,y1,y5],[y4x,y3,y4,y0,y2,yM,y1,y5],[y2p,y3,y4,y0,y2,y1,y5],[y8f,y3,y4,y0,y2,y1,y5],[y4y,y3,y4,y0,y2,y1,y5],[y8g,y3,y4,y0,y2,y1,y5],[y1p,y3,y0,y2,y1,y5,y8],[yn,y1p,y3,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 995 70 [0xb1fd5e1f67faeb42fd6e9fd5e4fd5e50fd3da2fd5e7fd4e2fd6ef1e06fd1bffd1c006e0fd5ea6e0f26220660fd6f166f2f6e016f266f26e06fd1c26fd5ecfd1c,0xfd1bffd1bffd1c02206e12fd3e12e00e06e2bdf93f930bdbd02e00e122bdbd2e11b5ef801e1b100f4ff18f0ffd5a2f3cfd4eafd4b0f4fb4faefd6bcfd3e52f1,0x2b4fd3e7fd5f42fd6fb11fd4e66e69e01771e250330f781fd1c3fd1c432231331449e047732230e033248fd1c5fd1c60e41180732230778e2f5688fd1c7fd1c8,0x32230019973223177fd5f82133122001e08e2fd1c9fd1ca2e0121e071771331e2544fd1cbfd1ccf28faf22554e403377fd1cdfd1ce47334e3f78550f561055fd,0x1cffd1d0fd1d04e2fd3ee4fd3ef4f944e62e001e2fd3f114e218e2fd1d1fd1d205103051f28fd3eefd087fd086b17fd07802030b1b1fd1d3fd1d40e0f1ee1b1b,0x11331fd1d4e1fd1d3e11c2e10032230220fa9f1ef1eb1f150b1fd1d5fd1d5b1b1fd4b4c2fd3f2fd5fffd1d3fd1d4fd1d5fd1d5001e0f3db40e022fd3f4f79bff,0xd0ba2fd6022fd708122fd603b411663b7fd0bbf18d8fd5b8fd49cf78fd5fef79b0fb0b4fd6befd5fa3f3e3f3fb4b43fd6061166fd3f3b7fd0bdf164f283f3f7f,0x7afd5f932201f750155158e7fd1d6fd1d700fa8fa800fa8fa83e0232fafe2257755995e21225033058fd1d8fd1d9faffaf41dc4e1f1c4e1f4f4e004fb14404f5,0x644343f798e0da4da44fd1da4f2cfd1dbfd1dafd1da4e0fd4e84e0f404dd4e4030331f40f41bf302201f740144f3c4e05e3fd1dcfd1dd00fd4eb4e2f783f40f3,0x7b0b4fb2fd5f63f4233f7bf7cb432322323f3e574744949fd1defd1df3232f42474e2fd6044fd3caf3c4f124fd3ef3b0c5f3db4fd1e0fd1e1fd4e92fd4ec4f42,0x4fd3ff4f7c4b04fd5fb35e1db5e1f5c5445e1f945e13b04b044fd1e14c5fd1e0fd1e144fd5064e0fb34fd4024e0fd5fc4e0342201f760155fd3e8515e3455fd1,0xe25fd0c9fd1e3fd1e200fd3e95005f430e02328e37595e2f5e575022044fd1e4fd1e500f578fd3e88f3bf3db4fd4ee2f5e22fd610f10f7dfd5fd33fd4053fd60,0xf13f44b73f60fb2b435f621fd1c3fd1c4f623fd1e6fd1e713fd408fd6151fd616fd1e8fd1e902201e099772211332013e010fd61716611fd1ea1fd612fd1e8fd,0x1e92fd618fd619fd40efb2b42fd71e0c2fd1ebfd1ec3fd40a012e0101e19e017702211503301e0f97d0d0f451fd1eef9702201331449e047732230e04e224e0b,0x3fd1effd1f0e004fd1f1fd1f1322301180702211778e1010fd41000fd1f2fd1f30220e019973223177fd7232133122004e11b3e2fd1f4fd1f53304f45550fd41,0x105e5fd1f6fd1f7e24e2f464e0d04d01e1220221f7e1e1d0d014e218e31fd1f8fd1f9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y1p,y3,y4,y0,y2,yf,y1,y5],[y2p,y3,yN,y4,y0,y2,y1,y5],[y3,yN,y4,y4z,y0,y2,y1,y5],[y4B,y3,yN,y4,y0,y2,y1,y5],[y4Z,y3,y4,y0,y2,y4A,y1,y5],[y4Z,y3,y4,y0,y2,y1,y5],[y3,yN,yA,y4,y0,y2,y1,y5],[y3,yN,y4,y0,y2,y1,y5,y8],[yn,y3,yN,y4,y0,y2,y1,y5],[yh,y2c,y4,y0,y2,y1,y5],[yh,y50,yj,y4,y0,y1,y5],[yh,yj,y4,y0,y2,y1,y5,y8],[y3,y4,y8h,y0,y2,y1,y5],[yr,yJ,y4,y0,y2,y1,y5],[yh,y3,yd,y0,y2,y1,y5,y8],[yh,y3,yd,y4,y0,y2,yf,y5],[y8i,y3,y4,y0,y2,y1,y5],[yh,yU,y4,y0,y2,y1,y5],[yh,y3,yA,y0,y2,y1,y8],[y3,y8j,y4,y0,y2,y1,y5],[yh,y33,y4,y0,y2,y1,y5],[yh,y3,y4,y0,y2,ye,y1,y5],[yh,y3,y4,y0,y2,ye,y5],[y8k,y3,y4,y0,y2,y1,y5],[yh,y24,y4,y0,y2,y1,y5],[yh,y3,y10,y4,y0,y2,y1,y5],[yr,yj,y4,y0,y2,y1,y5],[y2Z,y3,y4,y0,ym,y2,y1,y5],[yz,y3,y1s,y0,y2,y1,y5],[y1f,y3,y4,y0,y2,y4l,y1,y5],[yU,yj,y4,y0,y2,y1,y5],[yj,y3,y4,y0,y2,y1,y4m],[yj,y3,y4n,y0,y2,y1,y5],[y21,y3,y4,y0,ym,y2,y1,y5],[y21,y4,y0,ym,y2,y1,y5],[y22,y50,y3,y4,y0,y2,y1,y5],[y22,y4U,y3,y4,y0,y2,y1],[y2m,y3,y4,y0,ym,y2,y1,y5],[yj,y3,y4,y0,y2,y1,y2W],[y1m,yj,y3,y0,y2,y1,y5],[yu,y23,y3,y4,y0,y2,y1,y5],[y2m,y3,y4,y0,y2,y1,y5],[y8l,y3,y4,y0,y2,y1,y5],[yu,y3,y4,y0,y2,y1,y8m],[yu,y3,y4,y0,y2,y51,y1,y5],[yu,y3,y4,y0,y2,y51,y1],[y1m,y3,y4,y0,y2,y1,y5],[y1m,y3,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 962 26 [0x510302651d0f46fd094f7e2fd61f3fb4f065f471fd1eef97fd1faf4731fd1fbfd1fcfd1fc0fb4f062fd727b1fd1fdfd1fe3fd416fd1fe3fd51dfd72a1fd728f,0xd1fffd200fd20002201e099772211332013e010fd72b6e0fd201e00330f41bff24fd202f453f37b0fd61b3f5033fd522f24fd203fd203fb4fd41df063fd41e3f,0xd62b13f44b7fd2046e21e320110fd62c1e0fd20500fd206fd2072fd527fd3e12e30e02fd208fd209b0066f7f6b5fd099f48b51106f176e216b26b2e0126fd20a,0xfd20bfd20bfd63066997122132230330fd20cfd20afd425b1fd49bbce1b1b16e0b1fd20d0066f49b1fd20efd20fb1bc00fd630fd5153fd72406fd7386b5f80b5,0x4f804e2331499732234220033244fd1f1fd1f14b3fd210fd211e04fd1f10033033055fd15333220e01150e1fd212fd2130e23300fd5160fd214e0044ddddfd52,0x33440f0e0e2104e20b3e0fd215fd214fd2144e623327494e2f50474e4fd216fd2171100330033004e2220e0104e0fd218fd2192fd4282fd5214b0b0fd52302,0xf484f4ab5fd21afd21b2fd52f4e03355fd21be04e0fd42a4fd5314e15e3fb5544fd21afd21b4fd5334e222049973223477fd731233201014e05fd21cfd21d003,0x3033fd21efd21e05f43f430e220e01050e1fd21ffd21e2fd42e2fd52502f4ab50022002e00022006e1bee8322121e1fd0fafd0fbfd42f0e16fd7426e0fd74165,0xf770fd220fd22000fd221fd22231e02321e032e0322022003e00e05e13300aa0e0336e0fd223fd224fd2240fd223fd223044fd537440e1fd3d500fd225fd22,0x50fd224fd2230e033100fd226fd227fd2270fd226fd2260441040e03300fd744f6700fd228fd228066fd227fd2260221211501f69136f98f5d0501f691e1311f,0xd4331b1e0f5d1f98f981f5df5df98f5d1e0503301d2d21bcfd7431fd208f06210e0fd5360e26fd7446e2b1fd7450fab03e00fd22bfd22c2c4c4221fd22d0fd3d,0xbfd22efd22f6e1fd3916e03166fd230fd231fd2316fd230fd230144144633b600fd3dc66fd232fd23246b66b6e0fd231fd230fd230b6e006e4def53f530dede0,0xfd235fd23510fb60e1fd3dd00c1c10f53de0c4c43c40f81110e03310997002e00123320e1fd22ffd22f0fd237fd3defd2370f9df9d00fd22efd22f0e21fd49a1,0x9977221133200fa600fd239fd23a1446e0fd4976fd23be01e233fd23c1b8fa616e111fd23c1b8fd23dfd23bfd23bfd23db8e00b8b81b1e006e3fd23ee01e2b8b,0x81b81fd23f16e111b11fd23fe00220e019971e2335033006e01e0b61b61e2b61b6e2f53de06e1dee01e2c1e00b6b600dee00fb6fa20fd42010fb60fb60e11dee,0x2f53f53dee31c1e00b1e1b6b60]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[yu,y3,yA,y0,y2,y1,y5],[yn,y23,y3,y4,y0,y2,y1],[y4F,y3,y4,y0,y2,y1,y5],[y1f,y3,y4,y0,y2,y1,y5,y8],[yj,y3,yA,y0,y2,y1,y8],[y16,y3,y4,y0,y2,y1,y5],[y1u,y3,y4,y0,ym,y2,y1,y5],[y1u,y3,y4,y0,y2,y1,y5],[yj,y3,y4,y0,y4o,y2,y1,y5],[yj,y3,y4,y0,y2,ye,y5],[y4p,y3,y4,y0,y2,y1,y5],[y2n,y3,y4,y0,y2,y1,y5],[y24,y3,y4,y0,ym,y2,y1,y5],[y4G,y3,y4,y0,y2,y1,y5],[y8n,y3,y4,y0,y2,y1,y5],[y1a,y3,y0,y2,y1,y5,y8],[yn,y1a,y3,y0,y2,y1,y5],[yW,y3,yA,y0,y2,y1,y8],[y3,y8o,y4,y0,y2,y1,y5],[yW,y3,y4,y0,y2,ye,y5],[y8p,y3,y4,y0,y2,y1,y5],[yu,y3,yd,y0,y2,y1,y5],[y2q,y3,y4,y0,y2,yf,y1,y5],[yz,y4,y1I,y0,y2,y1,y5],[yz,y3,yd,y0,y2,y1,y5,y8],[yz,y3,yd,y4,y0,y2,yf,y5],[y11,y3,y4,y0,y2,y1,y2R,y5],[y3,yd,y1I,y0,y2,y1,y5,y8],[y3,yd,y4,y1I,y0,y2,yf,y5],[y3,yd,y4,y4H,y0,y2,y1,y5],[y3,yd,y4,y0,y2V,y1,y5],[y15,yd,y4,y0,y2,y1,y5],[yr,y8q,y4,y0,y2,y1,y5],[yr,y3,yd,y4,y0,y2,yf,y5],[yr,y3,y4,y0,y2,yf,y1,y8],[yr,y8r,y3,y4,y0,y2,y1,y5],[y3,y4I,y4,y0,y2,y1,y5],[yr,y3,y4,y0,y2S,y1,y5],[yr,y3,y4,y0,y52,y2,y1,y5],[yr,y3,y4,y0,y52,y1,y5],[y15,y3,y4,y0,y2,y1,y5],[y15,y4,y0,y2,y1,y5],[yr,y3,y4,y0,y2,y1,y8],[yn,yE,y3,y0,y2,y1,y5],[y3,yd,y4,y0,y2j,y1,y5],[y2k,y4,y0,y2,yf,y1,y5],[y1a,y3,yd,y0,y2,y1,y5],[y1w,y3,y4,y0,y2,yf,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 1128 38 [0x1133113e0116e111b8e0fd240fd2411fd640f5b10e01e0fd242b8e1110fd3e01e1b8fd243fd24402201e09970221122503301e0fd24511d0d0fd4351fd246fd2,0x453fd53bb03fd747033fd53c06620b5fd0a9fd437b50e1f0c0e030e0fd247f2cf2c0dada044104003e00b6fd53e00f4f00dddd00b60b6e0fd248fd247fd247b6,0xe00e0331009e00770221040e1f3c0e0fd249fd24ab17fd0683271b1e0fd24bfd24c41102201b8e1b1b1fd24ce1fd24be112214e0b8e611f33b8fd3e4fd528fd5,0xbbb8b1b1fd24dfd24d1b1fd4381b1fd24bfd24c4411fd24dfd24dfd24efd24f04414120fd3e5b0b0b6e1b0fd250e1b0e0f3844fd53db6e224b6e1f12f482fd43,0x9fd43a2fd250b0b022066de30e06997122123320330e0fd3e76fd251fd2516b66b6e0fd252fd2530e13e001009e00770221050e1fd3e80f43f4300fd254fd255,0x5012150fd3e936fd0c9fb7322301180702211338e1010f9b00fd256fd2570220e019973223133b82133122004e11b3e2fd258fd25933440550f9b105e5fd25a,0xfd25bfd25b4e2fd051e04fd43c4e22e002e11fd16214e208e31fd25cfd25d04e23e040fd54144fd25ef2cf2c4dada4e014e7ddddb3b3fd25ffd25efd25e4e1dd,0x4e7233247744994e3034334e2fd0c4e34e33345fd54255b0c5c54b0e1443e01b84e3fd74e44fd260b0144fd5434e2220499732234331233244fd261fd26145fd,0x262fd2634fd2611123117133113e0116e511bbe423304330e0fd43e0fd0fefd0fffd43f1e16fd7526e01151fd7511fd264fd220fd220fd4411e0fd265fd264fb,0xb0511fd754fd4410fd104fd10501afb8afd54af7a7353fd750b6fb82002230e1fd441606fd65166f82f83fb9fb94f833b232fd266fd267fd19b031f6afd2680,0x1f542021211616b26b26e1f61fd26afd26a6f61f61622b25504406f616b25fd26bfd26b5fd4486b2b2fd26af61fd655fd26b06e4ccf52f521cccc1e2f630fd26,0xffd26f01cc1d2d21f841f52ccfd44bd200fd54602e00e16fd44c0e2b1fd44db1fab00fd270fd271fd449fd75df4bf1f3fd759fd654fd75c0660f1ffd272fd273,0xfd273be0c2c22c21bc0e02021e099702211223012e0101fd27411fd275fd2751fd276fd44ffd2761fd277fd27400fd59c05566fd278e00bcf6b022bc0e266bc0,0xbc0066bcbcfd279fd278fd2780bcbc0b1e206e1fd27ae00bcbc0bc0fd27bfd27b0e166b10fd27b0066fd27cfd27a0e02210997022102250e26e1b20b2e20b20b,0x20e3f52cc06e1cce00b2b210d2e00e11cce01e2f631f630f63fba1fd45101b2b21ccccf52f52cce31b21b20b2100d2e06e3fd5556e01fd762336d106f346e0f4,0x96fd27e6d16d16d1e0fd272fd273fd273fd272d1d16e20e31fd557330e010fd27f00fd280fd281126e3f64fd283fd2831f64f641e25144f851f641fd284fd284,0x1fd4531fd283f64fd454fd2840e4560fd455f9dfd45600f9c0fd286fd2860f9cf9cfd286f9ce00202b1b1fd553b1b1400f9df9d0023e02171331332121e6544a,0xe10330b6e00266510fd457c1fbb0fd287fd288]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[y1w,y3,y0,y2,yf,y1,y5],[y11,y2T,y3,y4,y0,y2,y1,y5],[y2r,y3,yd,y0,y2,y1,y5,y8],[y2r,y3,yd,y4,y0,y2,yf,y5],[y11,y3,y1n,y0,y2,y1,y5],[y3,y1n,yd,y0,y2,y1,y8],[y4J,y3,y4,y0,y2,y1,y5],[y3,y1n,y0,y2,y1,y8],[y11,y3,yd,y0,y2,yf,y5],[yn,y4K,y3,yd,y0,y2,y1],[y4r,y3,y4,y0,y2,y1,y5],[y1l,y3,y4,y0,y2,yf,y1],[y3,yd,y0,y2,yf,y8],[y8s,y3,y4,y0,y2,y1,y5],[y8t,y3,y4,y0,y2,y1,y5],[y8u,y3,y4,y0,y2,y1,y5],[y16,y3,y4,y0,y2,ye,y1,y5],[y3,y4,y0,y2,ye,y1,y25,y5],[yH,y3,y4,y0,y2,ye,y1,y5],[yH,y3,y4,y0,y2,y1,y5],[y53,y3,y4,y0,y2,ye,y1,y5],[y16,y3,y4,y0,y2,ye,y5],[y3,y4,y0,y2,ye,y25,y5],[yH,y3,y4,y0,y2,ye,y5],[y53,y3,y4,y0,y2,ye,y5],[y8v,y3,y4,y0,y2,y1,y5],[y8w,y3,y4,y0,y2,y1,y5],[y2n,y3,y10,y4,y0,y2,y1,y5],[y3,y10,y4,y4O,y0,y2,y1,y5],[y31,y3,y4,y0,y2,y2Y,y1,y5],[y31,y3,y4,y0,y2,y1,y5],[y8x,y3,y10,y4,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=262) (nx:=stop_x_6) (dH stop_P 727 100 [0x510fd459c1fbb0b1e020200fd44c00c10fd287fd2870c1e302120400c1c100b80fd558631fd0bbb7fd559fd662b1fb0b0b8b8fd76afd76c1fd667bbf86bbfd5,0x5afd661fd563f7a73b8b8fd769bb4f863e40e311300fd289fd28a16e7113313fd45e11d9f59f591d9d91e2313f59d9d93e00e02210997002e001fd56532230e2,0x1e00fd28d0060fbc00fd28efd28f0f0c00fbc00d9e00f79010dde03e10d9f59e0d90fd4991e0fd5663e1fd46131d9e2f59f59d9e431dde03e9773e3b7fd290b7,0x3e0fd462fd290b7e23fd66ffd45e3e51e03fd291fd2920e03310997022103350e1fd293fd293fbd0f43f430e1fd294fd2933e10b7ef11fb8f83fd65afd562b0e,0x1f99f3ff80fd52dfd64ffd652f1ffd76e3e1b0b0f5ae0b0fd549fd54cf86fd7603e2fd6703b0e3f5af5ab0e73fd755fd758fd554fd6683e2b730e03310997302,0x2033022bcbc33201100104e10fd296fd2970e033209973022033077fd56b233201100104e0fd298fd29902202332449e0477322311233244fd29afd29b11c5b0,0x24fbe0fd249fd24afd29cfd29dfbe2fd4394fd29efd29ffd29efd29f0344b0fd467fd56e234b030fd469fd43afd43dfbff87fbff870e03310997002e001fd570,0x30220330e266f556e0fd2a200fbff87fd571fd46c3fd573c5b01b8b8fd77ffd2a3fc0fd2a3fc02fd56ffc1fc2b6e1b0fd29ce1fd29de0fd3cf44fd57644b6e1f,0x5cfb54f88fc14fd29cfd29d5e2f885e1445e1fd29efd29fe24e1fc24e2fc1b6b033b0b0f87e0f1dfd4724fd4734fd474fd57bfd57c44b033b0fd2a5fd2a5f3af,0xd42dfc144fd477f4bf4bfbff874e0fd57e4e0fd479443e045fd54255fc0c5c54b0b04e0b84e03344fd74e44fd2a3fc04e0fd57d4e022109973022033077fd78c,0x233201100104e10fd2a6fd2a702201221449e047734e231123324e0b3fd2a8fd2a9144fd2614e03fd581f7df105fd47c0fd254fd255fd47c20fd2aafd2abfd68,0x9fd79020fd47ffd2acfd2ad0e03310997002e001fd79212230e2fd2ae66fd2acfd2ad1f7df10b13fd793fd2affd2b02fd791]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2)) (LNa (LNa stop_l_7_3 stop_l_7_4) (LNa stop_l_7_5 stop_l_7_6)))
def stop_x_7:=t16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7:320=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[yx,y7,y3,y4,y0,y2,y1,y5],[yx,y3,y4,y0,y2,y1,y5],[yY,y3,y4,y0,y1e,y2,y1,y5],[yY,y3,y4,y0,y2,y1,y5],[yz,y7,y3,y4,y0,y2,y1,y5],[yz,y3,y4,y0,y2,y1,y5],[y1o,y3,y4,y0,y1e,y2,y1,y5],[y1o,y3,y4,y0,y2,y1,y5],[y1c,y7,y3,y4,y0,y2,y1,y5],[y1c,y3,y4,y0,y2,y1,y5],[yZ,y3,y4,y0,y1e,y2,y1,y5],[yZ,y3,y4,y0,y2,y1,y5],[y7,y4,y0,y2,y9,y1,y5],[yh,y7,y4,y0,y2,y1,y5],[y7,yj,y3,y4,y0,y2,y1,y5],[y7,y1H,y3,y4,y0,y2,y1,y5],[y7,y3,yp,y4,y0,y2,y1,y5],[y7,y3,yd,y4,y0,y2,y1,y5],[y7,y3,y0,y2,y1,y5,y8],[yn,y7,y3,y0,y2,y1,y5],[y7,y3,y4,y0,ym,y2,y1,y5],[y7,y3,y4,y0,y1e,y2,y1,y5],[y7,y3,y4,y0,y2,yf,y1,y5],[y3,y4,y8y,y0,y2,y1,y5],[y7,y3,y4,y0,y2,y1,y5],[y3,y4,y0,y8z,y1,y5],[yv,y3,y4,y0,y2,y1,y5],[yv,y4,y0,y2,y1,y5],[y3,y4,yT,y0,y2,y1,y5],[y1J,yj,y3,y4,y0,y2,y1,y5],[y1J,y3,y4,y0,ym,y2,y1,y5],[y2l,y3,y4,y0,y2,y1,y5],[y3,y4,y0,y2,y1,y8A],[y1d,y3,y4,y0,y2,y1,y5],[y1d,y3,y0,y2,y1,y5],[y34,y3,yd,y4,y0,y2,y1,y5],[y34,y3,y4,y0,y2,yf,y1,y5],[y14,y3,y4,y0,y2,y1,y5],[yc,y4,y0,y9,y1,y5],[yc,y3,yd,y4,y0,y2,y1,y5],[y1K,yc,y3,y4,y0,y2,y1,y5],[yc,y3,yA,y4,y0,y2,y1,y5],[yc,y3,y4,y0,y2,y1,y5,y8],[yn,yc,y3,y4,y0,y2,y1,y5],[yj,y4,y0,y2,y9,y1,y5],[y3,y17,y4,y0,y2,y1,y5],[y3,yd,y4,y0,y2,y9,y1,y5],[y1K,y3,y4,y0,y2,y9,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=320) (nx:=stop_x_7) (dH stop_P 2590 46 [0x2e0c3c3fd5fcc322c7fd009fd009c7c32c3aa5c3335e2c35c35e022c32fd73dc35c35c35c35e4f225e0c9cdfd02a2fd5fd2e1c3759c39572fd73d2c3cb57c375,0xfd600c3c853c335fd6025e12e5f512e9c95c95e2c95c95c95f00c9d652e1cde1fd02ae32e50fd02cf0b0e13310d4e02e50230c0c0fd7462e10220ca0e02e2fd4,0xc7020e0f4c60b900d4e0fa4d4020f30f30b9e42ca20f02f4ce16fd4c967d4e32e5f29230f04f30e1f2bfd74d2e6f142eed72e2d52e1d4e12e16f4c6f4ce0f54f,0x4cf4cfd6112e1d4d4fa4fa4d4e32e50f4cf4c0e0700fd6120c9fd4d3c9c9acdcd0c7c70221150e4c9c9ae001e1ae05afd7540e2c9e01100aa0fd615fd616c9fd,0x4d7fd4d8c97af6ee3ae00cb12021fd759afd754a0f0d03030fd75b06e1ae00fd037f070f0810ae00e1ae1c91e1ae00c6f5fc9f090aef000b2100ae002201331d,0x4b9fa4e0b9d4d4b9b9732230e03324e3b3e3f30b9b9fd03cfc3fd03cb9e0c0f95c0e1b9e8f0442b924fd6204f0ab33b93b3fd4e2b37c0fc3e3c0e0b93b92b92b,0x93c0f95c0b92b93b93b92f0e4b34c0e144f6544fd4e5c0e14e1c0e1b3e1c0e1b3b3f66b3b3fd627c0ecf2ec0e2b9e0c0f32c0e13e303fd4ea0cdcda02211aa8e,0x4080801e1808e03300fd76b03301e03f1a33fd03ffd0403e1fd4eb3078909870c812021fd4ed1f0d87078fd4ee8fd76b3e2080808f330f3410808e23edfd3b13,0xe11fd040e2fd03ffd03ffd040e31fd041fd041f313e50220e0c0fc3fc3c03e4b9c0c0fd77223e1b9b92001b9b91b91e0d31e03b9b913e2fd6331b9b91fd043f6,0xd331b91b9e5f0242b924fd6343d33b97f6de33e5b9f0afa5e1fd3b5fd7763e5f92323fd3b83e16464e0fd3b944fd4fa6464e23e2f193e2fd3bb3e91b9b91f6df,0x6dfd043fd043f6de31b91b9e23e12e015155f222f512e3fd77c21f07515fd7641f33515fd77915155f6f552e43151515fd3be1f7052e7fd046fd046fd047fd04,0x7fd046e32e1f722e2f0f2e9f0588fa82e0332e432ef40050552e2fd60720f08505fd6250f340e0fd63a1515e2151505f381f1502e1fd049fd049fd04afd04afd,0x49e32e50b3b30e0ae43030e027ae02e1007e00afd7680e53e001fd4d300acdcd0aa2e30e22002e10e1aa3eb2208082e10808e13300fd76a0e13e003fd4ea080,0xa2e10aa8e52e03233d833fd04bfd04c332eb1515e12255fd73c15153e12e25fd5fc5e4f6f5e1a51a331aa53e32313e0fd04dfd04e330ae52121e0ae01e37e05a,0xfd7693e1021201fd61213e01e4acdcdae01e23e2aa1e03a3e0aa3e205055f005e0fd7500f5f505fd7663f1a3fd3b13e3fd78630505e0fd3be5f38505053d83e6,0x2fd04fe3fd050fd050fd04fe83f755fd05153f1c3e6f743ed223e423ef4008080d61e0fd4d11f09808fd4e783e2fd4f33080808f700f1510808e21441fd052fd,0x52fd053fd053fd052e31414e23e112e07ae001cb11fd50a11db11fd74b1e02211fd74f177a1c4c4b1221e02e11f76122f72221e0311f3b1f7511a1cdae52203,0x30221e02e00fc3fc3c000c800fd50e00f0200fd748002e002fd74e0c0c0fd7633e200fd7780232e30f14002f0f223e20fd3b8033f1c330cda0fd056fd057330a,0xaf0e2e13233037ae00c2c2b100f0d00fd64f00f1d00fd761077a3e200fd77b0330f050e1200f3a003e10fd3d203e1f74330a0cdae5021233003e002efc03ef80,0x67fd059fd05ae3fd059e02e83e52e1fd05ae1fd059e32e53e72207ae32e50ae43eb2ef103ef002e1aeb2e13e52ea3ef302e1fd05bfd05bfd05cfd05cfd05be32,0xe53ec075909572e50f7757075fd7943ed2cee42e6fd3d52e0d22e03ef702e1cecef23f23cee32e53e5cee1f6722fd74af69d2d2fd7983ef40cee3f23f23cee3f,0xd3d92d223e9fd3daf77b2b2fd65bfd65cb2b2f35e1b2e1f89e13efe0f35e0fd062e3f35e0fd51dfc4b2e1f89e03e7f35e4f89e1f35e3f89fd51ff89e13e80300,0x730300f850e06e1fd063e02e202fd799007e00befd65f220e0336e0fd063fd00efd00e0f8af8a2e30e03300fd3e0202e10e366fd064fd063c421f81f8117fc5e,0x313c4fd521fd522c4e11fd79312e1c42fd795c477be2e5c4c4226363c4b8f8afc5fd068e0fc5e0fd068fc5bebe220c4e1f3cc4fd3e422be2e6fd3e5f12b6e1f,0xd527fd528f36e0fd06be3f36e02e8fd669f85f1be1fc6fc62ef60f36e12e1fc6e1b6e12e1f36f36fd06bfd06bf36e32e5fc6f78fc6e12ef203e22e23e52e1fd0,0x6efd06efd06ffd06ffd06ee32e53ea22175919572e51f1257175fd7ab3e62ef703cfe42e53fd3ec3e0c13e72e1cfcff25f25cfe32e53e12e1cfe12e1f28c1c1f,0xd7aefd3ef33fd7772ef40cfcff25f25cfe32e5f9433c116e2211727711fc41e0fd073e033117e01bbfd7aa3e213fd7b0126e5fd073fd011fd0111f8bf8b1e022,0x11fd7b113e2131e231133fd074fd073330f1ef1e0c237fc7e033202c2fd672fd673c2e10fd7a6c277bb3e2c23fd7acc2bce43e7f8bfc7fd078e0fc7e0fd078fc,0x7e012c2e0fd534fd535c233bbe13bb2fbd20cb13031fd3f717f4dfade3f4de02fd5362e10fd5ff03030fd67702e8f3e2e91f4de02e11bae00f3f102e1f4df4df,0xadfadf4de32e50bae02f512e9f3e2e2fd6032e1f73e12e1f57bdbdfd67bf42f7bf7cfd67ebd2e2f73f73f2af2af73e32e5fd67abdf40bd16e0cb66201fd67f11,0x21e2b2171e077b2133b2e31fd680161f571e3baf39f391f4df4d1e02211fd7c01504401bae11fb31babafd402ba30344232244fd6834e255144baf39f394baba,0x1221004e1f0be174baba44bae14e3f404e0f0bbae104baba0e1c800200320203311fd07ee0011bfbff310e61f421e2fd07ee002211babaf0be2fd404f0bf0bfd,0x7ffd07e5e1f005e035f115fd080fd08055f3f5b0554fd6044e035e0fd4055520332520055f7b5e7fb3550fd40410e0fd081fd080e45f391e0212fd6814f604f,0x6244ba5ba1e1311232211fd6881220e01fd082e01e2babafd689151441d61e0311414e01414e6f7c4e11f0be2fd083fd082fd40af07fd40bfd68cfd54dfd54ef,0xd084fd084faee0fd0842f452f3e2e3fd5502e1fd68afd61cfd68bfd40cfd7cdfd7cefd084e12fd5002e5b4e1fc8f46fc9fd693b4e62b4e72e1b4e22fd7802e57,0x2e2b4e12eff0175919572e51f4757175fd6951fd41653135fd6971515e02e11fd418515fd69915f241f5052e1fd086fd086fd087fd087fd086e32e5fd41c88fa,0xfb21f072b2e11161f5761e0b4b4fd642b2b4e0fd089e1b4e06b2fd4dcb2e21b2f47b2e3fd69db2fd69e55fca44fd6a0b4b46e0b2fd418b2b23b235b4b45fcbf7,0xf7b4e2b2f8cb4b466b4b4fd782b2b4e1fd69c33b2f48b44e02244f6b4558e0b4f3df3d4b4b44e02244fd7e444344232244fd6a54b4e08e04f404e1b4b4448e57,0x4744b44fd08ab4e144b4b444b4e144fd4194e034e0b4b4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[y3,yA,y4,y0,y2,y9,y1,y5],[y3,y4,y0,y2,y9,y1,y5,y8],[yn,y3,y4,y0,y2,y9,y1,y5],[y3,y4,y0,y2,yM,y1,y5],[y1p,y3,y4,y0,y2,y1,y5],[y3,yN,y4,y0,y2,y1,y5],[yh,yj,y4,y0,y2,y1,y5],[yh,y3,yd,y4,y0,y2,y1,y5],[y1K,yh,y3,y4,y0,y2,y1,y5],[yh,y3,yA,y4,y0,y2,y1,y5],[yh,y3,y4,y0,y2,y1,y5,y8],[yn,yh,y3,y4,y0,y2,y1,y5],[yz,yj,y3,y4,y0,y2,y1,y5],[yj,y3,y4,y1s,y0,y2,y1,y5],[y22,yj,y3,y4,y0,y2,y1,y5],[yu,y3,y4,y0,ym,y2,y1,y5],[yu,y3,y4,y0,y2,y1,y5],[y14,yj,y3,y4,y0,y2,y1,y5],[y1f,y3,y4,y0,ym,y2,y1,y5],[y1f,y3,y4,y0,y2,y1,y5],[yj,y3,yA,y4,y0,y2,y1,y5],[yj,y3,y4,y0,y2,y1,y5,y8],[yn,yj,y3,y4,y0,y2,y1,y5],[y1a,y3,y4,y0,y2,y1,y5],[yW,y3,yA,y4,y0,y2,y1,y5],[yW,y3,y4,y0,y2,y1,y5,y8],[yn,yW,y3,y4,y0,y2,y1,y5],[yz,y3,yd,y4,y0,y2,y1,y5],[y3,yd,y4,y1I,y0,y2,y1,y5],[yr,y3,y4,y0,y2,yf,y1,y5],[yr,y3,y4,y0,y2,y1,y5],[y2r,y3,yd,y4,y0,y2,y1,y5],[y3,y1n,yd,y4,y0,y2,y1,y5],[y3,y1n,y4,y0,y2,y1,y5],[y11,y3,y4,y0,y2,yf,y1,y5],[y11,y3,y4,y0,y2,y1,y5],[y3,yd,y0,y2,y1,y5,y8],[yn,y3,yd,y0,y2,y1,y5],[y3,yd,y4,y0,y2,yf,y5],[yU,y3,y4,y0,y2,y1,y5],[y3,yA,y0,y2,y1,y8],[y33,y3,y4,y0,y2,y1,y5],[y3,y4,y0,y2,ye,y1,y5],[y3,y4,y0,y2,ye,y5],[y24,y3,y4,y0,y2,y1,y5],[y3,y10,y4,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=320) (nx:=stop_x_7) (dH stop_P 2711 50 [0x88f338e121101f4201e0fc88e2b48fd08bfd08b0b3fd4efb3e028e0fd416882022383fca8b48e8f4988f208f2088fd08b8f41fd08cfd08b00fd551b3e0f80b3b,0xf8e4fd3be8e05f7b5e1f46554fd63e4e1fd4284e1255fd4fe5e1f245e13fcb554f494455f115f1155fd08d5f37fd08efd08de45f3d55fd552554fd77e4e1fd56,0x84e12f555b0554fd69a4e035e0fd42a552553252fd6a14fd42b4fb544b45b44e22244fd6ad488fd08fe04e02244fd7ed44344232244fd6ae4b4b4fd6af5541f7,0x4e1f7c4e1fc94e084fd4ff4414f5044343f7f8e2f214f2144fd08f4f44fd090fd08f44fd5534e0fd4304b74e22efc0b4e12e1fd431f47fd4323fd433fd434fd,0x6b53b4e1f80f55fd430fd6b0b4e5fb2e1b4ef202ecfd6b1fd694fd6b23fd4353fd6b3fd6b4b4e12e8175919572e51fd43657175fd7f71fd43853135fd7f9552e,0xf401f7ee22e315d0e0515fd43a1f9b52e1f7ef7efd094fd094f7ee32e5fd43c88d02efe0fd43dfd436fd43e3fd6bf3fd580fd581fcce0fb4e3fcce02e8fd6bdf,0xd6b6fd6be3fd43f3fd800fd801fcce12e1f06e1fd442fb8fd444fd6c4f06e8fcce32e7f06e12e0772ef0072e50f086e0fd4456f8dfd099e0f8d2e3f832e10fd6,0x1d0e0fd6c56f8de02e16b5e00f6a602e1f8df8dfd099fd099f8de32e50b5e01121266fd44866266fd5766e2b5e06b4677b5633fd7fc01f08202121e06616b26b,0x26e1b5f4af4a6b5b5662e06b2fd8095504406b5e15f846b5b5fd44bb532244fd44c4434420442244fd6cd455644b5f4af4a4b5b54e204e233b3b3b5e04e077b5,0x4e1b3e144b5b54e0b3b5e104b5b50e1200323300fd57803310fd09ae0080bfbffd5820e3f340e120110010f310e040b30b5022b30b5b5b3e2f1fb3b3fd09bfd0,0x9a4e13e045fd57a5fd09ce04e0b0b0fd5834e03344fd7fa44244323344fd58f45f385e3f6a554fd6434e1fba4e1244f84550f1f4400fd09dfd09ce44f4a4e3fd,0x6ca4fd4514fd45244b54b54e1244fd4534434420442244fd6d4404fd09ee04e2b5b5fd6d54e33e041fd57b4fd09ee04e0b7b7fd5844e21f1504e264e26b3e2fd,0x9ffd09e00300fd6d606e0af4ef4e077022fd8170afd7680e46fbb6e0fd4d766af6ef6e0aa0b2b210a0e1fd40a00aa0e0aa6e1fbb6636e0fd4d866fcdfd0a1fd,0xa16fcdfcd655fd59955633b60e0202fd40b66fb9fb95006c66c6007fcde0622c627720c660fd0a1fcd00f8500fd6da006fd6db6e0f8666fcef4ef4e077002e0,0xfd81dfd81e0befd65f0e2336e0fcefd0a4fd0a40fcefce044fd45f440e0300fbcfd40c00bebe066fd0a4fce122fd6e11e0fcfe01131e277211c4fd5a2c41b1f,0xd8231fd6631fd0a661fd40d1e0f5b1e0fd8201e0bb1b11fcf1fd0a7fd0a71fcffcffd0a7fcf1e0f8e1b8b8fd4641bbbb11db62126fd6e56f5bfc467bbe512121,0x712bbe31fbeb8fd467b8313fd468fd469fd82afd82b1f3b66fd66466bbe01f8efd40ef8e1fd5856bbe06fd0a66fd0a61bbe01f0c1e0fd7a01bbe21fd46cf811f,0x81fd6ed1bbee1f8e1f8ebbe12e000b506e2baf4ef4e07702e10e46e2bafadfad0baba2e102fd536220e22f452e100baba1e0f81f8117b5e02e5b5e4b1c4c4b11,0x121fbd2e5fd586b5b5b1b16fd4596fd81fb5b5fd0a9e0b5e4220fd6d9fd59f022b522fbd20db63036fd5ae67b5e52e3b5e80fd64b03030fd82e0f762eeb5e22f,0xd64c2e16b5e02e16b5e00fc2602e1b5eb2e10b5e00e1f0d00300300fd5a6003e001fd5ac00fd0aaf41f410f20f200b3b31080e03300fd82c0e1fc800bfbf0066,0xfd0aae0022b6077bf0060fd47000fd0abfd0aab0b00c6f5fc6e2f11fd0ace1fd0ade0f3f44fd5af446f1bfd61ef1be20c6f88c6e3fd5b2c6fd5b300f46f6a4b0,0xb046e0202fd507c6b0b060fd47060e0b0e5c6f4efd787f1bfd474f1bf1b2b0e0c6fd475c6c67b0b06e1366fd47666366fd6f76e4f4ef4e7622fd838677b76b06,0xe1f096e03166fd0aef44f446f21f21144144663e06f1bfd5ad00fc966b7b746b66b70660fd0affd0ae2e8175ae22e51ae41fd47953135fd83a552ef401515e02,0xe11ae215fd47b1fd47c52e1aeb2e1ae10880202b3b33233b3b3fd5b9b3e3fd0b0f41f41b3f20f20b3e010330f31e3447b3fd0b0fd0b0b3e1bfe15e04fd47d45b,0xfbf1b3b3bf4e33e045fd5bb55b0f37f374f11f114e0b04e03344fd83b44244323344fd5be4e9b0b054fd47d4455b0e54fd0b14e0b04e3b0e04fd47f447474e12,0x44fd4804434424e2b3b3fd0b2e04e277b74e53e041fd5bc44fd0b2f44f444f21f214e014e7b7b74454b7b74e0b716e0211fd5c111af8cf8c1771e2afd769133f,0xd84266fd48366fd61561e3af6ef6e1aa1e2a0b6b601ae11fd4841aafd485a66fd4836e021e36b26b26e1fd61666f82fd0b4fd0b46f82f82622b255644fd70613,0x136f825fb9fb95fd48766b2671b2e03773633b2fd0b4f82fd488fb90e033fd8490f8fe000c2fd70ac20b1fd84b00237730e2fd3f40b100f580e0fd48c0be0e0f,0xd0b660fd48dbefd48e00f8f0fd0b7fd0b70f8ff8ffd0b7f8fe00bcfd48fbc0f4b00bebe0e0f58f850f1d63036fd5d067f8fe30fd3ffbcfd491bc202fd492fd49,0x3fd854fd85503f1ef1e02bee10202070f3a6e0f796bee00f5cf1e0f1efd4490bee20f170e0fd3f16bee06bcbcfd0b66bee00f4bfd496f4b0fd717beef000f4bf,0x4b00bee0116fd5d86e0fd71966fc466fd5da66bbf8cf8c1771e0bbfd7aa113e01fd85bfd85c126e5bbfd0b9fd0b91bbbb1e0211fd84c15144fd71d1bbe11fd49,0xe1bbbbfd49fbb16e6311b7b71bff8cf8c1771e233131e1bffd0bafd0ba1bfbf1e23e213fd72013e01e03fd4a133bfbf330f0d020fd4a2023e10bfe00fca010bf,0xe03e2f6c307bffd0bae3bfe00fd4da12021fd5e23e1fd7203eefa73e11bfee3e50f1ef1e0e07b7e0b1c2c2b13edb7e0006fd4866fd5ddb1b130f6c3e2b7fd4a4,0xb7b73e1fd725b7b7fd0bbe0b7e41fd5c61fd49d33b7e13b71f1d62126fd7266f6c317b7e31fd51012121fd86613ecb7e03fd3d23e16b7e01fd420616b7e03e6f,0xd5123e2b7e23e51b7ee3e5fd484f5ffd487fd70efd716fd5deb0e1fb3fcbf84fd58ab0e13fd6493e5b0b0fb0e0b0fd5c4fd4defd5c7fd49efd84efd856b03e0f,0xd4a13fa73e3fd7273b0ef403b0e13fd7893e6b03fb13e87373e7773e673e473e41f0966fd49766b7e01f7f616b7e03e11b7fd0bde0b71fd4df1e0fd5d73e6fd4,0xa531b7ee3e7fd485fd488fd70dfd5df3e17e1fd402f48fd44bfd58bfd705fd708fd48dfd85f3e27e1f7ae07fd5c5fd5c8fd49ffd84d3edfd72437e23e6fd4a43,0xe3fb13e17e3f7af7a7e5fd845fd848fd5cdfd71f3e2773e8075ae20f5e52025fd8690ae43eb0505e0fd4245fd44d50ae23ef60aef003e6fd3b13e1dae1fd404f,0x49f1ffd58efd470ddddfd5bd3e6fd4f13e2fa73e4dae3f2cf2cdae43fd5b0ddddfd47d3ef30074909470fd40542024fd5ea0f8847074fd5eb423e90404e0fd42,0x84fba40404e03ef20fd0c2e3fd0c3fd0c3fd0c2e3fd5b44fd0c44e23e5b0e1f60fd42bfd451fd591fd4acf88fd4ad2fd4aefd4affd5f02b0fd475b0e2fd5bf3e,0xfe0b0e5c5e1b0e6c5e0b0fd0c6e4fd5ecfd5b1fd5ed2fd5eefd5effd4b02b0fd5b5b0e2fd47f3ef90b0fd0c6e0f62fb5fd452fd592fd4b1fd4b2fd4b3fd5f43e,0xf20b0fd0c6e2c5c5fd0c6e3fd5f1fd5f2fd5f3fd4b43ef10075909570fd40852025fd8750fd47757075fd8763eb05fb7e105fd42d5fd454505f43e053ef60fb7,0xe3fd0c9fd0c9fb7e3fd4785f4353e5fd4b7fd477fd4b82fd739fd73afd5fb23e1f10e1fd409fd42ffd455fd595fd0cbe13e9f10e0f7de3f10e0fd5f7fd5b7fd5,0xf82fd4bb2fd879fd87a3efd0f10e3f7df7df10e3fd0cbe13e7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=(stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa stop_l_8_0 stop_l_8_1)
def stop_x_8:=t16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8:94=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[y7,y3,y4,y0,y2,y1,y5],[y3,y4,y6,y0,y2,y1,y5],[y1J,y3,y4,y0,y2,y1,y5],[y34,y3,y4,y0,y2,y1,y5],[yc,y3,y4,y0,y2,y1,y5],[y3,y4,y0,y2,y9,y1,y5],[yh,y3,y4,y0,y2,y1,y5],[yj,y3,y4,y0,y2,y1,y5],[yW,y3,y4,y0,y2,y1,y5],[y3,yd,y4,y0,y2,y1,y5],[y1K,y3,y4,y0,y2,y1,y5],[y3,yA,y4,y0,y2,y1,y5],[y3,y4,y0,y2,y1,y5,y8],[yn,y3,y4,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=94) (nx:=stop_x_8) (dH stop_P 810 114 [0xf90e0fd004e0c7e5d5ca2e1fd498fd499f91c8ae1fd49cfd49df00d63e1f6cfd4a132f90e022c7e122f022f032f292a2f04232c7e1f2b22f90f13f90af9033f1,0x43d73c7e3fd009fd009c7e3f542a2fd391232f1733a223e32ef103ef10c72e092e8f0c2e072e03e42e1fd00afd00afd00bfd00bfd00ae32e53e3fba3e893e0c7,0x3e12f582233fd4b0fd4b13e073e0fd4b23e4f8ae12e1f962be23e223ef10f8ae3fd00efd00ef8ae3f0d2be23e52e7fd3f22e092e0c73e02e072e0fd4b52e13f0,0x73322fd4b7fd4b82ef40f8be12e232f093bb3e22e1f8bf8bfd011fd011f8be32e5fd3a033bb2e1ca2e032e0c72e092e3f0a2e072e0fd4392e032eadc2e9fd012,0xe12e1f0ebabafbcf2df66f68fd463ba2e0fd012fd012f39f39fd012e32e5fd45fbaf65ba2f022e8dc2e5f2e2e2fd4442e1fd015e12f122e2f322e23f19b4b4fd,0x467f1af2ffa9fd46ab42e1c72c72e2929fd015fd015f3df3dfd015e32e1f602e2fd4a22e2f332e072e0fd4652e0322fbeb4d3b42e332e0fd40e2e092e0c72e37,0x2e0f452e032e0fd4ca2f032edfd3b22e2fd4452e1fd018e12e1fd3b3b5b5fd470fd3b5fd3b6f92fd473b52e0fd018fd018f4af4afd018e32e5fc2b5f9ab5e1fd,0x3b8c8fd3b93fd4763fd419f247e0f4ee37e0f6ff0a2e1fd41cfd41d2e0fd474fd43dfd4753fd3ba3fd4d5fd4d6f292fd45527e122f2e2fd3b22e07e12f832f96,0x27e1fd3ee22fd4b47e1f72f0ff05fd47e7ef00fd4aa2f3e27e12e832e0fcb2e1792e1c7c72e272e032e0fd4dd2ef407e12e17e1f15d8f16fd4827ec2e272e17e,0x1f75c8f1c2fd485fd486f552f1333f7b7e1f0ef19fd3b3fc87e1f1f33fd4ba7e3f8ce37e0fd425fa2f492db2fd4e3fd4e43e0f76f3b3e1fd48afd48b7e3f563f,0x93e07e13e0f1d3f3a37ef00fd4ac33f867fd3d27e13e023e0fd48f3e9793e1773e023e0fd4ed337e13e17e1f65d3f9af467e13ef407ef203e6773d63e223e1f,0x20e1f2df1afd3b5fc9f72bfbff7f3e573e093e0f3c3e023e0f3b3e073ef20fd3d43e1f20e3f41f41f20e3fd41ebfbff153e6f143e1f11e1f66f2ffd3b6f47f0f,0xb0b0f483f843e2fd3d53e223e2fd3ec3e2f1d3e4fd3d43e4f11e3f37f37f11ed39fcab0b0d83fb13e2fd4333e223fd48c3e2f673f693e27373e323e0fd4943e3,0x93e073e023e0fd4f23e073e0fd4953e1d73e1f21e1f68fa9f92fd415f05b7b7fd4243e6f283e2f3a3e8f21e3f44f44f21e3fd420b7b7f163e5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:14=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y3,y4,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=14) (nx:=stop_x_9) (dH stop_P 52 7 [0xd5caf0df13fd000e1f91c8dff54f5177f17fd398f96f22f327fd000e0f29f04cbf2ed677dcf27f02f03f2d7fd000e299fd000e3fd39177f00f66f68f2bfd39bf,0xa7f017]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 9800097724217016533
def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 7) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_132948__k13

theorem PEqualNP.Outside.V_meta_132948__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800097724217016533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800097724217016533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_132948__k13.upper, PEqualNP.Outside.V_meta_132948__k13.lower⟩
