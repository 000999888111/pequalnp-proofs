import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127909__k14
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
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xff00ff00ff00ff00
def y3:=0xcccccccccccccccc
def y4:=0xffffffff00000000
def y5:=0xffff0000ffff0000
def y6:=0xffffccccffffcccc
def y7:=0xf0f0f0f000000000
def y8:=0x3300330033003300
def y9:=0xffccffccffccffcc
def ya:=0xaa00aa00aa00aa00
def yb:=0xf0f0c0c0f0f0c0c0
def yc:=0xffffcccc00000000
def yd:=0xaa00aa00aa00aa
def ye:=0xf000f000f000f000
def yf:=0xa0a0a0a0a0a0a0a0
def yg:=0xff00ff0000000000
def yh:=0xaaaa0000aaaa
def yi:=0x2222222222222222
def yj:=0xff000000ff0000
def yk:=0xff00cc00ff00cc00
def yl:=0xff000000ff00
def ym:=0x3333000033330000
def yn:=0xf0f0c0c000000000
def yo:=0xf000f000f000f0
def yp:=0xffffff00ffffff00
def yq:=0xff00cc00ff00cc
def yr:=0xaaaaaaaa00000000
def yt:=0xaa22aa00aa22aa
def yu:=0xfcfcfcfcfcfcfcfc
def yv:=0xc0c0c0c0c0c0c0c0
def yw:=0xff00ff00000000
def yx:=0xfff0fff0fff0fff0
def yy:=0x3030303030303030
def yz:=0xf0c0f0c0f0c0f0c
def yA:=0xf0f3f3f00000000
def yB:=52986758885616
def yC:=0xf0c0f0c0f0c0f0c0
def yD:=0xaaaa8888aaaa8888
def yE:=0xaaaa0000aaaa0000
def yF:=0xf0f0c0cffffcccc
def yG:=0xffcc0000ffcc0000
def yH:=0xf0f00000f0f0
def yI:=0xffcc0000ffcc
def yJ:=37529424241186
def yK:=0xcc00cc00cc00cc00
def yL:=0x3333333300000000
def yM:=0x5f5f5f5f00000000
def yN:=0x50505050f0f0f0f0
def yO:=0xfff0fff00000000
def yP:=0xf000f0f0f0f0f0
def yQ:=0xa0a0a0a0a0a0a0a
def yR:=9757796331596458
def yS:=0xcceecceecceeccee
def yT:=0xaa88aa88aa88aa88
def yU:=0xfcfcfcfccccccccc
def yV:=0xf0f05050f0f05050
def yW:=0xf0f000f0f0f000f0
def yX:=0xffff00ff00000000
def yY:=0xf000f00000000000
def yZ:=0xffff00000000
def y00:=0xc0c0c0c0c0c0c0c
def y01:=0xcccc0000cccc0000
def y02:=0xf050f050f050f050
def y03:=0xff55ff5500000000
def y04:=0xa0a0a0a000000000
def y05:=0xf000f000f000f00
def y06:=0xeecceecceecceecc
def y07:=0xfc00fc00cc00cc00
def y08:=0x5050505050505050
def y09:=0x4444444444444444
def y0a:=9570295239278626
def y0b:=0xf0f00000f0f00000
def y0c:=0x50f050f050f050f0
def y0d:=0xffff555500000000
def y0e:=0xcc00cc00cc00cc
def y0f:=0xaaaaaa88aaaaaa88
def y0g:=0xffffffccffffffcc
def y0h:=0xcccceeeecccceeee
def y0i:=0x55ff55ff00000000
def y0j:=0xff0fff0f00000000
def y0k:=0xf000f000f0f0f0f0
def y0l:=0xeeeeeeeeeeeeeeee
def y0m:=0xf2f2f2f2f2f2f2f2
def y0n:=0xfafafafafafafafa
def y0o:=0x3333330033333300
def y0p:=56075093029632
def y0q:=0x55ff44cc55ff44cc
def y0r:=0xffff0f0f00000000
def y0s:=0xf0f00000f0f0f0f0
def y0t:=0xf000f00ff00ff00
def y0u:=0x8888888888888888
def y0v:=0xff22ff22ff22ff22
def y0w:=0xff00ffaaff00ffaa
def y0x:=0xaaaaaa00aaaaaa00
def y0y:=0xff000000ff000000
def y0z:=0xffffaaaaffffaaaa
def y0A:=0xccccffccccccffcc
def y0B:=0xffffaa00ffffaa00
def y0C:=0xcccc0000cccc
def y0D:=0xf003f000f003f00
def y0E:=56079371271936
def y0F:=0xf000f000000000
def y0G:=0xaaa0aaa0aaa0aaa
def y0H:=0xfc00fc00fc00fc
def y0I:=0x33000000330000
def y0J:=0xf0f0f000f0f0f000
def y0K:=0xcc00ee00cc00ee00
def y0L:=0xf0f0c0c0f0f0f0f0
def y0M:=0xffffcfcf00000000
def y0N:=0xffaaeeaaffaaeeaa
def y0O:=0x2200220022002200
def y0P:=0xfff0ffc0fff0ffc0
def y0Q:=0xffffffccff00ff00
def y0R:=0x2a2a2a2a2a2a2a2a
def y0S:=0xaaa0aaa0aaa0aaa0
def y0T:=0xff220000ff220000
def y0U:=0xfff00000fff00000
def y0V:=0xdddd0000dddd0000
def y0W:=0xd0d0d0d0d0d0d0d0
def y0X:=0xfffff0f0fffff0f0
def y0Y:=0x4c4c4c4c4c4c4c4c
def y0Z:=0xa000a000a000a000
def y10:=0x5f005f005f005f00
def y11:=0x3300ff003300ff00
def y12:=0x33ff000033ff0000
def y13:=0xcc000000cc000000
def y14:=0xf0f0505000000000
def y15:=0xf0fafaf00000000
def y16:=0xa0a0f0f0f0f0
def y17:=0xf0f000f000000000
def y18:=0xf0fff0f00000000
def y19:=0xf000f0f0f0f0
def y1a:=0xf0f000000000
def y1b:=0xfcccfccccccccccc
def y1c:=0xf0f0f0c0f0f0f0c0
def y1d:=0xffffffcc00000000
def y1e:=0xff005500ff005500
def y1f:=0xcfcfcfcf00000000
def y1g:=0xc0c0c0c0f0f0f0f0
def y1h:=0xfff0fff0ff00ff00
def y1i:=0xfcccfcccfcccfccc
def y1j:=0xffccffcccccccccc
def y1k:=0xffff2222ffff2222
def y1l:=0xffaaff00ffaaff00
def y1m:=0xff33ff00ff33ff00
def y1n:=0xfffff000fffff000
def y1o:=0xff000f00ff000f00
def y1p:=0xcf00cf00cf00cf00
def y1q:=0xf000f030f030f0
def y1r:=0x3ff03ff00000000
def y1s:=0xf050f05000000000
def y1t:=0xfaf0faf00000000
def y1u:=0xa000a0f0f0f0f0
def y1v:=0xff00dd00ff00dd00
def y1w:=0xaaa0aa80aaa0aa80
def y1x:=0xaaaaaa88aa00aa00
def y1y:=0xff55cc44ff55cc44
def y1z:=56294136348672
def y1A:=52982716575792
def y1B:=0x5500770055007700
def y1C:=0xaaaa00aaaaaa00aa
def y1D:=0xccfcccfcccfcccfc
def y1E:=0xf000c000f000c000
def y1F:=0xccffccffcccccccc
def y1G:=0xff00cc0000000000
def y1H:=0x55005500ff00ff00
def y1I:=0xaa00aa0000000000
def y1J:=0x3000300030003000
def y1K:=0x3300330000000000
def y1L:=0xaa0aaa0aaa0aaa0a
def y1M:=0xa0a0a0aaaaaaaaa
def y1N:=0xaa00aaaaaaaaaa
def y1O:=0xaa00aa00aaaaaaaa
def y1P:=0x5550555055505550
def y1Q:=0xffaaffaaffaaffaa
def y1R:=0xa8a8a8a8a8a8a8a8
def y1S:=0x88aa88aa88aa88aa
def y1T:=0xccc0ccc0ccc0ccc
def y1U:=0xf0caf8c0f0caf8c
def y1V:=0x5544ffcc5544ffcc
def y1W:=0xffeeaaaaffeeaaaa
def y1X:=0xffcc5544ffcc5544
def y1Y:=0xfff0ff00fff0ff00
def y1Z:=0xff00fff0ff00fff0
def y20:=0xaa000000aa0000
def y21:=0x7070707070707070
def y22:=0xecececececececec
def y23:=0xfaf0c8cffffcccc
def y24:=0xfc00cc00cc00cc00
def y25:=0xfff0ffc0ff00ff00
def y26:=0xf0f0c0f000000000
def y27:=0xf0f3f0f00000000
def y28:=52780600455408
def y29:=0x3330330033303300
def y2a:=0x3333330033003300
def y2b:=0xf050d050f050d050
def y2c:=0xff55dd5500000000
def y2d:=0xffffdddd00000000
def y2e:=0xaf0faf0f00000000
def y2f:=0xa000a000f0f0f0f0
def y2g:=0xf0f0d0d0f0f0d0d0
def y2h:=0xcfffcfff00000000
def y2i:=0xf0f0c0f0f0f0c0f0
def y2j:=0xffffccff00000000
def y2k:=0xc0f0c0f0f0f0f0f0
def y2l:=0xf0f0fff00000000
def y2m:=0xf0f0f0f0f0
def y2n:=0xfff0ccc0fff0ccc
def y2o:=0xff0fcc0cff0fcc0c
def y2p:=0xf0f0f0c000000000
def y2q:=0xff00ccffffcccc
def y2r:=0xff00cc00ffffcccc
def y2s:=0xcc00cc00ff00ff00
def y2t:=0xccccfcfcccccfcfc
def y2u:=0xffffff0000000000
def y2v:=0xccccffffcccccccc
def y2w:=0xcececececececece
def y2x:=0xb0b0b0b0b0b0b0b0
def y2y:=0xeaeaeaeaeaeaeaea
def y2z:=0x2aa02aa02aa02aa
def y2A:=0xfaf0faf0faf0faf0
def y2B:=0xf0faf0faf0faf0fa
def y2C:=0xf3f0f3f0f3f0f3f0
def y2D:=0xfc00fc00fc00fc00
def y2E:=0x300030003000300
def y2F:=0x202020202020202
def y2G:=0xfffcfffcfffcfffc
def y2H:=0x30f030f030f030f0
def y2I:=0xf0cafae0f0cafae
def y2J:=0xdd000000dd0000
def y2K:=0xffdd0000ffdd0000
def y2L:=0xffcc0f0cffcc0f0c
def y2M:=0x5577000055770000
def y2N:=0x8888aaaa8888aaaa
def y2O:=0xf3f00000f3f0000
def y2P:=0xf0000000f00000
def y2Q:=0xeeeecccceeeecccc
def y2R:=0x3f003f003f003f00
def y2S:=0xbb00bb00bb00bb00
def y2T:=0xffff4444ffff4444
def y2U:=0xaf00af00af00af00
def y2V:=0xffff5050ffff5050
def y2W:=0xaaaaaa00aaaaaa
def y2X:=0xffffcc00ffffcc00
def y2Y:=0xff003300ff003300
def y2Z:=0xcccccc00cccccc
def y30:=0xf0f0f000f0f0f0
def y31:=0xcccccc00cccccc00
def y32:=0x3f3f00003f3f0000
def y33:=0xccff0000ccff0000
def y34:=0xcc00ff00cc00ff00
def y35:=0xc0ffc0c0c0ffc0c0
def y36:=0xf4f4f4f4f4f4f4f4
def y37:=0xc8c8c8c8c8c8c8c8
def y38:=0xfaf0caeffffccee
def y39:=0x3ff00cc33ff00cc
def y3a:=0xf0f0d0d000000000
def y3b:=0xf0f2f2f00000000
def y3c:=35325853364464
def y3d:=0x300330033003300
def y3e:=0xff00cf00ff00ff00
def y3f:=0xfcfccccccccccccc
def y3g:=0xff0fcc0cffffcccc
def y3h:=0xcceeeeeecceeeeee
def y3i:=0x5fff5fff00000000
def y3j:=0xececececcccccccc
def y3k:=0x3333220033332200
def y3l:=0x50f050f0f0f0f0f0
def y3m:=0xaa008800aa008800
def y3n:=0xfaf0c8c0faf0c8c
def y3o:=0x3333002233330022
def y3p:=0xaa0088ffffcccc
def y3q:=0xf0fac0eaf0fac0ea
def y3r:=0xffffccee00aa00aa
def y3s:=0x3300110033001100
def y3t:=0xff00cf00ff00cf00
def y3u:=0x3000300000000000
def y3v:=0x300030033003300
def y3w:=52982716563456
def y3x:=0xff00cc00ff00ff00
def y3y:=0xfffffcccf000f000
def y3z:=0xffffccfc00f000f0
def y3A:=0xcc00fc00cc00fc00
def y3B:=0xfff0ffc0f0f0c0c0
def y3C:=0xf0ffc0fff0f0c0c0
def y3D:=0xcc00ff00cc00cc00
def y3E:=0xf555f55500000000
def y3F:=0xaaa2aaa0aaa2aaa
def y3G:=0xf000c000f000c0
def y3H:=0xf0ffc0ff00000000
def y3I:=0xf003f00ff00ff00
def y3J:=0xccfcccfccccccccc
def y3K:=0xaaaa88aaaaaa88aa
def y3L:=0xaa00aa22aa00aa22
def y3M:=0xaa22aaaaaaaaaa
def y3N:=0xf0f0f3f00000000
def y3O:=210200752368
def y3P:=0xf050f05050505050
def y3Q:=0xf0f0c0f000f000f0
def y3R:=0xff00cc00000000
def y3S:=0xff00ff0ff00ff00
def y3T:=0xeeeeeecceeeeeecc
def y3U:=0xeeeecceeeeeeccee
def y3V:=0xffa0ffa0ffa0ffa0
def y3W:=0xffffa0a0ffffa0a0
def y3X:=0xeeeeeeeecccccccc
def y3Y:=0xffffaaaaffff0000
def y3Z:=0xa0a08080a0a08080
def y40:=0xff30ff30ff30ff30
def y41:=0xff33ff33ff00ff00
def y42:=0xfcdcfcdcfcdcfcdc
def y43:=0xffff00aaffff00aa
def y44:=0xffddffddcccccccc
def y45:=0xfcfcdcdcfcfcdcdc
def y46:=0xf00af000f00af00
def y47:=0xffffddddcccccccc
def y48:=0xaa00ff00ff00
def y49:=0xffaaffaaff00ff00
def y4a:=0xaaaa888800000000
def y4b:=0xf3f0f3f00000000
def y4c:=0xf0c0f0c000000000
def y4d:=0x300030f0f0f0f0
def y4e:=0xffff3300ffff3300
def y4f:=0x5050707050507070
def y4g:=0x5555777700000000
def y4h:=0xaaaa0a0aaaaa0a0a
def y4i:=0xf030f000f030f0
def y4j:=0xff33ff00000000
def y4k:=0xf000f030f000f030
def y4l:=0xff00ff3300000000
def y4m:=0xaaaa0000aaaaaaaa
def y4n:=0xff000000ff00ff00
def y4o:=0xa0a2a2a0a0a2a2a
def y4p:=37532287543978
def y4q:=0xfcfcccfcfcfcccfc
def y4r:=0xffffccffcccccccc
def y4s:=0x3030303000000000
def y4t:=0xffccffcc00000000
def y4u:=0xffff00f0ffff00f0
def y4v:=0xfffff0f0ffff0000
def y4w:=0xffffff00ffff0000
def y4x:=0xffff00ffffff0000
def y4y:=0xe0e0e0e0e0e0e0e0
def y4z:=0xdcdcdcdcdcdcdcdc
def y4A:=0xc4c4c4c4c4c4c4c4
def y4B:=0xa2a2a2a2a2a2a2a2
def y4C:=0xfa00fa00fa00fa
def y4D:=0xaaa8aaa8aaa8aaa8
def y4E:=0xa2a0a2a0a2a0a2a0
def y4F:=0xff0aff0aff0aff0a
def y4G:=0x3330333033303330
def y4H:=0xa0aaa0aaa0aaa0aa
def y4I:=0xcfcccfcccfcccfcc
def y4J:=0xcffcc000cffcc
def y4K:=0xf0c0faeaf0c0faea
def y4L:=0xfff00030fff00030
def y4M:=0xaaaaa080aaaaa080
def y4N:=0xff00c000ff00c0
def y4O:=0x3f0000003f0000
def y4P:=0xf0fff0c0f0fff0c0
def y4Q:=9746766855577762
def y4R:=0xf0f2fafaf0f2fafa
def y4S:=0xf0d05050f0d05050
def y4T:=0xff22ffaaff22ffaa
def y4U:=0xffddff00ffddff00
def y4V:=0xdddddd00dddddd00
def y4W:=0xee00cc00ee00cc
def y4X:=0xaa880000aa880000
def y4Y:=0xcc00ee00cc00ee
def y4Z:=0xfffff0c0fffff0c0
def y50:=0xf0cffcc0f0cffcc
def y51:=0xaaaa0022aaaa0022
def y52:=0xaa88aaaaaa88aaaa
def y53:=0xffaaff88ffaaff88
def y54:=0xff88ffaaff88ffaa
def y55:=0xf0f0fafaf0f0fafa
def y56:=0xf3f3f0f0f3f3f0f0
def y57:=0xfff00000fff0
def y58:=0xaaaaa0a0aaaaa0a0
def y59:=0xaa00aaaaaa00aaaa
def y5a:=0xccffccccccffcccc
def y5b:=0xf0f00000f0f0000
def y5c:=0x8f008f008f008f00
def y5d:=0x80f080f080f080f0
def y5e:=0xc444c444c444c444
def y5f:=0xa222a222a222a222
def y5g:=0x8080808080808080
def y5h:=0x8800880088008800
def y5i:=0x7700770077007700
def y5j:=0x44cc44cc44cc44cc
def y5k:=0xc000c000c000c000
def y5l:=0x22aa22aa22aa22aa
def y5m:=0xffffbb00ffffbb00
def y5n:=0xbb000000bb00
def y5o:=0xff004400ff004400
def y5p:=0xffffaf00ffffaf00
def y5q:=0xaf000000af00
def y5r:=0xff005000ff005000
def y5s:=0xaaaa8800aaaa8800
def y5t:=0xaa88aa00aa88aa
def y5u:=0xaaaaa000aaaaa000
def y5v:=0xaaa0aa00aaa0aa
def y5w:=0xcc88cc88cc88cc88
def y5x:=0xf0a0f0a0f0a0f0a0
def y5y:=0xffaa0000ffaa
def y5z:=0xf030f030f030f030
def y5A:=0x3030f0f03030f0f0
def y5B:=0xcc0ccc0ccc0ccc0c
def y5C:=0xc0ccccc0c0ccccc
def y5D:=0x5555550055555500
def y5E:=0x5500550055005500
def y5F:=0x3f0000003f000000
def y5G:=0xc0ff0000c0ff0000
def y5H:=0xc000ff00c000ff00
def y5I:=0xcf000000cf000000
def y5J:=0x30ff000030ff0000
def y5K:=0x3000ff003000ff00
def y5L:=0xcfcf0000cfcf0000
def y5M:=0xfff00000fff0000
def y5N:=0xf00ff000f00ff00
def y5O:=0xffc0c0c0ffc0c0c0
def y5P:=0x3f3f3f003f3f3f00
def y5Q:=0xcc00fcf0cc00fcf0
def y5R:=0xf000fcccf000fccc
def y5S:=0x3f3f2a2a3f3f2a2a
def y5T:=0xcccc8888cccc8888
def y5U:=0xf0f0a0a0f0f0a0a0
def y5V:=0x3232323232323232
def y5W:=0x5454545454545454
def y5X:=0x404040404040404
def y5Y:=0xaeaeaeaeaeaeaeae
def y5Z:=0xc000c000c000c00
def y60:=0xf300f300f300f300
def y61:=0xfcf0fcf0fcf0fcf0
def y62:=0xc0ccc0ccc0ccc0cc
def y63:=0x5f5f00005f5f0000
def y64:=0xcccc4444cccc4444
def y65:=0xaaaa2222aaaa2222
def y66:=0xff00ffccff00ffcc
def y67:=0xf0fac0ea00aa00aa
def y68:=0xf3f0f3c033003300
def y69:=0xff03fc00ff03fc0
def y6a:=0xf003f00fff0ffc0
def y6b:=0xaaa0aa80aa00aa00
def y6c:=0x3330330033003300
def y6d:=0xfc00fc30cc00cc00
def y6e:=0xa022a200002222
def y6f:=0xf0faf2fa00aa22aa
def y6g:=0xf050d05000000000
def y6h:=0xfaf2faf00000000
def y6i:=0xa020a0f0f0f0f0
def y6j:=0xf0f3f0cff00ff00
def y6k:=0xff33ccff00ff00
def y6l:=0xa0a08080ffffcccc
def y6m:=0x5f5f7f7f00000000
def y6n:=0xf050c040f050c040
def y6o:=0xff55cc4400000000
def y6p:=0xafaf8c8c0f0f0c0c
def y6q:=0x50507070f0f0f0f0
def y6r:=0xafaf8f8f00000000
def y6s:=0xa0a08080f0f0f0f0
def y6t:=0xfff3fff00000000
def y6u:=0xfff0ccc00000000
def y6v:=0xf000c000ffffcccc
def y6w:=0xa022a200a022a2
def y6x:=0xff0fcc0c00000000
def y6y:=0xf000c0ffffcccc
def y6z:=0xf5f5d5d500000000
def y6A:=0xfff0ffc000000000
def y6B:=0xf000c0f0f0c0c0
def y6C:=0xf000c000f0f0c0c0
def y6D:=0xfff0cccffffcccc
def y6E:=0xa0a0a2a200002222
def y6F:=0xff0fcf0f00000000
def y6G:=0xf030f0f0f0f0f0
def y6H:=0xf000c000f0f0f0f0
def y6I:=0xfff0fcf00000000
def y6J:=0xf000c0f0f0f0f0
def y6K:=0xff0fcc0c0f0f0c0c
def y6L:=0xfff0ccc0f0f0c0c
def y6M:=0xaa22aa00002222
def y6N:=0xf0f0d0d050505050
def y6O:=0xf0f0f0c0f000f000
def y6P:=0x33ff03ff00000000
def y6Q:=0x30f000f030f030f0
def y6R:=0xdf00df00df00df00
def y6S:=0xdfdfdfdf00000000
def y6T:=0xd0f0d0f0d0f0d0f0
def y6U:=0xddffddff00000000
def y6V:=0xd0d0d0d0f0f0f0f0
def y6W:=0xdd00dd00ff00ff00
def y6X:=0xec00ec00ec00ec00
def y6Y:=0xecececec00000000
def y6Z:=0xeccceccceccceccc
def y70:=0xffa0ffa000000000
def y71:=0xdfccdfccdfccdfcc
def y72:=0xa0ffa0ff00000000
def y73:=0x3333202033332020
def y74:=0x5f005f00ff00ff00
def y75:=0xdfdfdfdfcccccccc
def y76:=0xa000a000ff00ff00
def y77:=0x5f5f4c4c5f5f4c4c
def y78:=0xe0c0e0c0e0c0e0c0
def y79:=0xeecceecc00000000
def y7a:=0xdcfcdcfcdcfcdcfc
def y7b:=0x50f050f000000000
def y7c:=0xeecceecccccccccc
def y7d:=0xddffddffcccccccc
def y7e:=0xfaf0faf0aa00aa00
def y7f:=0xf0faf0fa00aa00aa
def y7g:=0xc0c0e0e0c0c0e0e0
def y7h:=0xcccceeee00000000
def y7i:=0xf0005000f0005000
def y7j:=0xfff0ff50fff0ff50
def y7k:=0xf000f0a0f000f0a0
def y7l:=0xff00ffaa00000000
def y7m:=0xffccddccffccddcc
def y7n:=0xf0a0f000f0a0f0
def y7o:=0xff00550000000000
def y7p:=0xffaaff00000000
def y7q:=0xffffff55ff00ff00
def y7r:=0xf000faaaf000faaa
def y7s:=0xf0aafa00f0aafa
def y7t:=0xf0f0fafa0000aaaa
def y7u:=0xff00ffaa0000aaaa
def y7v:=0xffaaff0000aaaa
def y7w:=0xe0e0e0e0c0c0c0c0
def y7x:=0xee00ee00cc00cc00
def y7y:=0xdcdcdcdcfcfcfcfc
def y7z:=0xaf00af000f000f00
def y7A:=0xf0a0f0a0f000f000
def y7B:=0xddccddccffccffcc
def y7C:=0xa0f0a0f000f000f0
def y7D:=0x3333222233330000
def y7E:=0x55554444ffffcccc
def y7F:=0x7500750075007500
def y7G:=0x7575757500000000
def y7H:=0xff30ff3000000000
def y7I:=0xffcfffcf00000000
def y7J:=0x30ff30ff00000000
def y7K:=0xcf00cf00ff00ff00
def y7L:=0x30003000ff00ff00
def y7M:=0x5070507050705070
def y7N:=0x5577557700000000
def y7O:=0xf0c0f0cffccffcc
def y7P:=0xf0c0f0c0f0f0f0f0
def y7Q:=0x7050705070507050
def y7R:=0x7755775500000000
def y7S:=0x3f0f3f0f00000000
def y7T:=0x30003000f0f0f0f0
def y7U:=0xaaaa8a8aaaaa8a8a
def y7V:=0xaaaa8888aaaaaaaa
def y7W:=0x7070707050505050
def y7X:=0x7700770055005500
def y7Y:=0x3f003f000f000f00
def y7Z:=0xf030f030f000f000
def y80:=0x30f030f000f000f0
def y81:=0xceeeceeeceeeceee
def y82:=0xfcccfccc00000000
def y83:=0x3333300033333000
def y84:=0xffff0fff00000000
def y85:=0xcfffcfffcccccccc
def y86:=0xf0fff0fff000f000
def y87:=0xeeceeeceeeceeece
def y88:=0x55f555f500000000
def y89:=0x3333003033330030
def y8a:=0xffcfffcfcccccccc
def y8b:=0xfff0fff000f000f0
def y8c:=0xeeeececeeeeecece
def y8d:=0x5500f5005500f500
def y8e:=0x5555f5f500000000
def y8f:=0xccccfcfc00000000
def y8g:=0xff00fff000000000
def y8h:=0xffcccfccffcccfcc
def y8i:=0xfff0ff00000000
def y8j:=0xffffcfcfcccccccc
def y8k:=0xf000ff00ff00
def y8l:=0xcecececeeeeeeeee
def y8m:=0xf500f50055005500
def y8n:=0xfc00fc00cc00cc
def y8o:=0xaaa0aaa0aa00aa00
def y8p:=0xcfcccfccffccffcc
def y8q:=0x3333303033330000
def y8r:=0xf0f0f00000000000
def y8s:=0xf0f0f00ffffff00
def y8t:=0xf0f0fff00000ff00
def y8u:=0x505050f0505050f0
def y8v:=0x555555ff00000000
def y8w:=0xfcfcfcccfcfcfccc
def y8x:=0xffffffcccccccccc
def y8y:=0x5050f0505050f050
def y8z:=0x5555ff5500000000
def y8A:=0xc0c0f0c0c0c0f0c0
def y8B:=0xccccffcc00000000
def y8C:=0xcceecceeeeeeeeee
def y8D:=0xf0c0f0c0c0c0c0c0
def y8E:=0xccfcccfcfcfcfcfc
def y8F:=0x3333330033330000
def y8G:=0xf0f000f0f0f0f0f0
def y8H:=0xeecceecceeeeeeee
def y8I:=0x50f050f050505050
def y8J:=0xfcccfcccfcfcfcfc
def y8K:=0x3333003333330000
def y8L:=0xeeeecccceeeeeeee
def y8M:=0x5050f0f050505050
def y8N:=0x5500ff0055005500
def y8O:=0xc0c0f0f0c0c0c0c0
def y8P:=0xfcfcccccfcfcfcfc
def y8Q:=0xf00ff000f000f00
def y8R:=0xf000f0f0f000f000
def y8S:=0xffccccccffccffcc
def y8T:=0xf0f0f000f000f0
def y8U:=0x2020202020202020
def y8V:=0x2222222200000000
def y8W:=0x8a8a8a8a8a8a8a8a
def y8X:=0x30003000300030
def y8Y:=0xffff3030ffff3030
def y8Z:=0x33003300000000
def y90:=0xc0f0c0f0c0f0c0f0
def y91:=0xccffccff00000000
def y92:=0x88888888aaaaaaaa
def y93:=0xffff3333ffff0000
def y94:=0xf0000000f000
def y95:=0xff0000000000
def y96:=0xff00ffffff00ff00
def s0_T:=0x2c2c2c2c2c2c2c2c
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[4,8,32]
def s0_QM:List Nat:=[1,2,16,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,1,2,3]]
def s0_d_1:List (List Nat):=[[y3,y4y],[y4z,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_1:LN true s0_T 1 s0_d_1:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1:=t16 s0_d_1
theorem s0_n_1:2=s0_d_1.length:=rfl
def s0_d_2:List (List Nat):=[[y3,y0l,y0],[yi,y3,y0],[yf,y3,y0],[y08,y3,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=2) (nx:=s0_x_1) (dH s0_P 2 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:4=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=4) (nx:=s0_x_2) (dH s0_P 4 4 [291]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=lSr s0_B s0_l_3 (by decide +kernel)

def s1_T:=0x6e6e6e6e6e6e6e6e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4,8,32,64]
def s1_QM:List Nat:=[1,16,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0,1,2,3]]
def s1_d_1:List (List Nat):=[[y1,y4A],[y4B,y3]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[yf,y1,y3],[yQ,y1,y3],[y1,yv,y3],[y00,y1,y3]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 2 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=4) (nx:=s1_x_2) (dH s1_P 4 4 [291]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x2828282828282828
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[8,32]
def s2_QM:List Nat:=[1,2,4,16,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0,1,2,3]]
def s2_d_1:List (List Nat):=[[y0u,yf],[yQ,yi]]
set_option maxHeartbeats 0 in
theorem s2_l_1:LN true s2_T 1 s2_d_1:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1:=t16 s2_d_1
theorem s2_n_1:2=s2_d_1.length:=rfl
def s2_d_2:List (List Nat):=[[y0u,y1,y0],[yi,y1,y0],[yf,y1,y3],[yQ,y1,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=2) (nx:=s2_x_1) (dH s2_P 4 4 [257]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2:=t16 s2_d_2
theorem s2_n_2:4=s2_d_2.length:=rfl
def s2_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=4) (nx:=s2_x_2) (dH s2_P 4 4 [291]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x2e2e2e2e2e2e2e2e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,32]
def s3_QM:List Nat:=[1,16,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[]
def s3_d_2:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 3:=lSr s3_B s3_l_2 (by decide +kernel)

def s4_T:=0x28ec28ec28ec28ec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zC (mS (w:=1) s4_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) s4_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s4_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s4_B s3_B s3_L (by decide +kernel)) (zN))))
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(3,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[4,8,32,64,128,2048,8192]
def s4_QM:List Nat:=[1,2,16,256,512,1024,4096,16384,32768]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 5 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0,1,5,3,4,2,6,7]]
def s4_d_3:List (List Nat):=[[y0R,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3:=t16 s4_d_3
theorem s4_n_3:1=s4_d_3.length:=rfl
def s4_d_4:List (List Nat):=[[y1,yv,y3,y0,y2],[yy,y1,y3,y0,y2],[y1,yK,y3,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_4:LN true s4_T 4 s4_d_4:=lSF (nl:=1) (nx:=s4_x_3) (dH s4_P 8 8 [34943761]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4:=t16 s4_d_4
theorem s4_n_4:3=s4_d_4.length:=rfl
def s4_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_5:LN true s4_T 5 s4_d_5:=lSF (nl:=3) (nx:=s4_x_4) (dH s4_P 10 12 [0xeb2446171e5]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 6:=lSr s4_B s4_l_5 (by decide +kernel)

def s5_T:=0x3e3e3e3e3e3e3e3e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,4,8,16,32]
def s5_QM:List Nat:=[1,64,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0,1,2,3]]
def s5_d_1:List (List Nat):=[[y3,y0m],[y2w,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_1:LN true s5_T 1 s5_d_1:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1:=t16 s5_d_1
theorem s5_n_1:2=s5_d_1.length:=rfl
def s5_d_2:List (List Nat):=[[y3,y0l,y0],[yi,y3,y0],[y3,y0,y0n],[yQ,y3,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_2:LN true s5_T 2 s5_d_2:=lSF (nl:=2) (nx:=s5_x_1) (dH s5_P 2 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2:=t16 s5_d_2
theorem s5_n_2:4=s5_d_2.length:=rfl
def s5_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=4) (nx:=s5_x_2) (dH s5_P 4 4 [291]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=lSr s5_B s5_l_3 (by decide +kernel)

def s6_T:=0xa8eca8eca8eca8ec
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[4,8,32,64,128,2048,8192,32768]
def s6_QM:List Nat:=[1,2,16,256,512,1024,4096,16384]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[]
def s6_d_3:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x1a1a1a1a1a1a1a1a
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,8,16]
def s7_QM:List Nat:=[1,4,32,64,128]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0,1,2,3]]
def s7_d_1:List (List Nat):=[[y1,y2x],[y2y,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_1:LN true s7_T 1 s7_d_1:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1:=t16 s7_d_1
theorem s7_n_1:2=s7_d_1.length:=rfl
def s7_d_2:List (List Nat):=[[y1,y0l,y0],[y09,y1,y0],[y1,yv,y0],[yy,y1,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_2:LN true s7_T 2 s7_d_2:=lSF (nl:=2) (nx:=s7_x_1) (dH s7_P 2 2 [1]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2:=t16 s7_d_2
theorem s7_n_2:4=s7_d_2.length:=rfl
def s7_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=4) (nx:=s7_x_2) (dH s7_P 4 4 [291]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=lSr s7_B s7_l_3 (by decide +kernel)

def s8_T:=0xab00ab00ab00ab0
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mS (w:=2) s8_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s8_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s8_B s7_B s7_L (by decide +kernel)) (zN)))
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[16,32,128,512,2048]
def s8_QM:List Nat:=[1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s8_d_3:List (List Nat):=[[y4C,y1,y3,y0],[y0G,y3,y0,y2],[y1P,y3,y0,y2],[yo,y05,y1,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3:=t16 s8_d_3
theorem s8_n_3:4=s8_d_3.length:=rfl
def s8_d_4:List (List Nat):=[[yf,y1,y3,y0,y2],[y1,y3,y0,y0n,y2],[yQ,y1,y3,y0,y2],[y08,y1,y3,y0,y2],[ya,y1,y3,y0,y2],[y1,y3,y0,y2,y1Q],[y1,y3,ye,y0,y2],[y1,y3,y0,y2,yx],[yo,y1,y3,y0,y2],[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_4:LN true s8_T 4 s8_d_4:=lSF (nl:=4) (nx:=s8_x_3) (dH s8_P 34 36 [0x1781024019a1001b0b10125012610103013]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4:=t16 s8_d_4
theorem s8_n_4:10=s8_d_4.length:=rfl
def s8_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_5:LN true s8_T 5 s8_d_5:=lSF (nl:=10) (nx:=s8_x_4) (dH s8_P 21 29 [0xe214563b2b322010e510b4b5b6b7]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 6:=lSr s8_B s8_l_5 (by decide +kernel)

def s9_T:=0x1e1e1e1e1e1e1e1e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,4,8,16]
def s9_QM:List Nat:=[1,32,64,128]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,1,2,3,4]]
def s9_d_1:List (List Nat):=[[y0l,y0]]
set_option maxHeartbeats 0 in
theorem s9_l_1:LN true s9_T 1 s9_d_1:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1:=t16 s9_d_1
theorem s9_n_1:1=s9_d_1.length:=rfl
def s9_d_2:List (List Nat):=[[y1,y0l,y0],[y3,y0l,y0],[y0l,y0],[yi,y3,y0],[y09,y1,y0]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=1) (nx:=s9_x_1) (dH s9_P 2 2 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:5=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=5) (nx:=s9_x_2) (dH s9_P 5 5 [4660]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 4:=lSr s9_B s9_l_3 (by decide +kernel)

def s10_T:=0xacacacacacacacac
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[4,8,32,128]
def s10_QM:List Nat:=[1,2,16,64]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[]
def s10_d_2:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s10_l_2:LN true s10_T 2 s10_d_2:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 3:=lSr s10_B s10_l_2 (by decide +kernel)

def s11_T:=0x606060606060606
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,4]
def s11_QM:List Nat:=[1,8,16,32,64,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0,1,2,3]]
def s11_d_1:List (List Nat):=[[y0n,yu],[yQ,y00]]
set_option maxHeartbeats 0 in
theorem s11_l_1:LN true s11_T 1 s11_d_1:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1:=t16 s11_d_1
theorem s11_n_1:2=s11_d_1.length:=rfl
def s11_d_2:List (List Nat):=[[y3,y0,y0n],[yQ,y3,y0],[y1,y0,yu],[y00,y1,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=2) (nx:=s11_x_1) (dH s11_P 4 4 [257]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:4=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=4) (nx:=s11_x_2) (dH s11_P 4 4 [291]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=lSr s11_B s11_l_3 (by decide +kernel)

def s12_T:=0x2ac02ac02ac02ac
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(255,3,[0,1,2],false),(43605,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=1) s12_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s12_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s12_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s12_B s10_B s10_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s12_B s11_B s11_L (by decide +kernel)) (zN)))))
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(1,[(2,0,1)]),(1,[(2,0,2)]),(2,[]),(0,[(2,0,1)]),(2,[(0,0,2)]),(1,[(0,0,1)]),(3,[]),(4,[]),(2,[(2,0,1)]),(0,[]),(1,[(0,0,2)])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[2,3,5,7,9],[0,1,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[4,8,32,128,512]
def s12_QM:List Nat:=[1,2,16,64,256,1024,2048,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 13 13 2047 5 11 2048 17600780175361 0x7fffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[1,4,0,8,11,2,6,9,13,14,17,21,15,16,18,19],[20,22,23,26,3,5,24,25,27,28,29,39,7,30,10,31],[32,33,34,36,37,38,43,12,35,40,41,42,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58]]
def s12_d_2:List (List Nat):=[[y2z,yu,yx]]
set_option maxHeartbeats 0 in
theorem s12_l_2:LN true s12_T 2 s12_d_2:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2:=t16 s12_d_2
theorem s12_n_2:1=s12_d_2.length:=rfl
def s12_d_3:List (List Nat):=[[y1,y0m,yu,y2],[yd,yQ,y00,y2],[yd,yQ,y3,yx],[y1,y2A,yu,y2],[ya,y1,yu,yx],[y1,y2B,yu,y2],[yd,y1,yu,yx],[yz,y1,yu,y2],[y1,y2C,yu,y2],[y0H,y8,y1,y0],[y0S,yu,y2,yx],[y1P,yu,y2,yx],[y1,y2D,yu,yx],[y0H,y1,yu,yx],[y2z,y0,yu,y2],[y4D,y0,yu,y2],[y0H,y2E,y1,y0],[y4E,y3,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=lSF (nl:=1) (nx:=s12_x_2) (dH s12_P 4 5 [188808]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3:=t16 s12_d_3
theorem s12_n_3:18=s12_d_3.length:=rfl
def s12_d_4:List (List Nat):=[[y1,y3,y0,y0m,y2],[y2F,y1,y3,y0,y2],[y1,y3,y0,y2,y0v],[yd,yi,y3,y0,y2],[yi,y1,y0,yu,y2],[yi,y1,y0,y2,y9],[y1,y3,y2w,y0,y2],[y1,y3,y0,y2,y4F],[yd,yQ,y3,y0,y2],[yQ,y00,y1,y2],[yQ,y1,y3,y2,yx],[y1,y3,y06,y0,y2],[y1,y3,y0,y2A,y2],[ya,y1,y0,yu,y2],[y00,ya,y1,y0,y2],[ya,y1,y3,y0,yx],[y1,y3,yS,y0,y2],[y1,y3,y0,y2B,y2],[yd,y1,y0,yu,y2],[yd,y00,y1,y0,y2],[yd,y1,y3,y0,yx],[yd,y05,y1,y3,y0],[y1R,y1,y3,y0,y2],[y1,y0,yu,y2,y9],[y8,y1,y0,yu,y2],[y1,y3,yu,y2,yx],[y1,y3,y0,y2,y2G],[y0H,y1,y3,y0,y2],[y1R,y1,y0,yu,y2],[y2F,y1,y0,yu,y2],[y1,yu,y2,yx],[y1,y0,y2D,yu,y2],[y1,y0,yu,y2,y2G],[y0H,y1,y0,yu,y2],[y2E,y1,y0,yu,y2],[yT,y1,y3,y0,y2],[yz,y1,y3,y0,y2],[y1S,y1,y3,y0,y2],[y1,y3,y0,y2C,y2],[y0S,y1,y3,y0,y2],[y0S,y3,y0,y2,yx],[y0S,y3,y0,y2],[y1P,y3,y0,y2,yx],[y4G,y1,y3,y0,y2],[y4H,y1,y3,y0,y2],[y1,y3,y4I,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=18) (nx:=s12_x_3) (dH s12_P 105 15 [0x8050b9812e119b1551155ba92b126b2b212a662a2b3b312b492b1b422c1b51b011b62030721b62e0c1825ab4b722bb2bcb800112bd01bcbe2b510b8bfb0bf0b,0x5c22b002b76e0bb]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4:=t16 s12_d_4
theorem s12_n_4:46=s12_d_4.length:=rfl
def s12_d_5:List (List Nat):=[[yi,y1,y3,y0,y2],[yQ,y1,y3,y0,y2],[ya,y1,y3,y0,y2],[yd,y1,y3,y0,y2],[y1,y3,y0,yu,y2],[y1,y0,yu,y2],[y00,y1,y0,y2],[y1,y3,y0,y2,y9],[y8,y1,y3,y0,y2],[y1,y3,y0,y2,yx],[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=46) (nx:=s12_x_4) (dH s12_P 246 71 [0x2218913b1730220c3c34b2a0b30110b490223b57312214b05151b6b71370bb301bc3122662332b8bd3ccbe3e00bf701c271224b24b03223c4c5b9b9c6c702a,0x2e0cd2920e21010c80c900ca13c0ce3122122cf2d02b82c420e011cb1e0d1d2d3d40e510e11e1b61bdbac5ba1e10b3d5272c80e13031c01d600322d7301d8310,0xc9003001b7bec6d9dadb272dc4ca1cb110c00dd1e031311322de0df3031e03c71e0311]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5:=t16 s12_d_5
theorem s12_n_5:11=s12_d_5.length:=rfl
def s12_d_6:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_6:LN true s12_T 6 s12_d_6:=lSF (nl:=11) (nx:=s12_x_5) (dH s12_P 26 34 [0x4801491b14b240ab30b410b50b01b61b7]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 7:=lSr s12_B s12_l_6 (by decide +kernel)

def s13_T:=0x38c038c038c038c
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(21845,4,[1,3,2],false),(43690,4,[1,2,3],false),(50115,4,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=0) s13_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=1) s13_B s7_B s7_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s13_B s0_B s0_L (by decide +kernel)) (zN)))
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(2,[]),(1,[(0,1,2)]),(0,[(1,2,1)]),(1,[(3,1,2)]),(0,[(3,2,1)])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[4,8,128,256,512]
def s13_QM:List Nat:=[1,2,16,32,64,1024,2048,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,4,11,9,10,12,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s13_d_3:List (List Nat):=[[y2H,y1,y3,y2],[yz,y1,y3,y2],[y0e,y8,y1,y0],[y1T,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3:=t16 s13_d_3
theorem s13_n_3:4=s13_d_3.length:=rfl
def s13_d_4:List (List Nat):=[[y1,yv,y3,y0,y2],[y1,y3,y0,yu,y2],[y1,yK,y3,y0,y2],[y1,y3,y0,y2,y9],[y0e,y1,y3,y0,y2],[y8,y1,y3,y0,y2],[y1,y3,ye,y0,y2],[y1,y3,y0,y2,yx],[yo,y1,y3,y0,y2],[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=4) (nx:=s13_x_3) (dH s13_P 34 36 [0x178011024012501310310926a010110b0b1]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4:=t16 s13_d_4
theorem s13_n_4:10=s13_d_4.length:=rfl
def s13_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_5:LN true s13_T 5 s13_d_5:=lSF (nl:=10) (nx:=s13_x_4) (dH s13_P 23 32 [0xe210e210010e0452236b2b3b4b5b6b7]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 6:=lSr s13_B s13_l_5 (by decide +kernel)

def s14_T:=0x7fa07fa07fa07fa
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=0) s14_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) s14_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s14_B s1_B s1_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s14_B s7_B s7_L (by decide +kernel)) (zN))))
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,8,16,32,64,128,256,512,1024]
def s14_QM:List Nat:=[1,4,2048,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 5 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,3,1,4,2,5,6]]
def s14_d_4:List (List Nat):=[[ya,y1,y3,y0,y2],[y1,y3,y0,y2,y1Q]]
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=0) (nx:=[]) (dH s14_P 5 5 [9218]) s14_cfg (LN0 true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4:=t16 s14_d_4
theorem s14_n_4:2=s14_d_4.length:=rfl
def s14_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_5:LN true s14_T 5 s14_d_5:=lSF (nl:=2) (nx:=s14_x_4) (dH s14_P 18 22 [0xe1201e356330020e521e1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 6:=lSr s14_B s14_l_5 (by decide +kernel)

def s15_T:=0x25e025e025e025e
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mS (w:=0) s15_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s15_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s15_B s5_B s5_L (by decide +kernel)) (zN)))
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,4,8,16,64,512]
def s15_QM:List Nat:=[1,32,128,256,1024,2048,4096,8192,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[1,0,2,4,3,5,6]]
def s15_d_3:List (List Nat):=[[yQ,y1,yu,y2],[y0H,y1,y0,yu]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3:=t16 s15_d_3
theorem s15_n_3:2=s15_d_3.length:=rfl
def s15_d_4:List (List Nat):=[[y1,y3,y0,y0n,y2],[yQ,y1,y3,y0,y2],[y1,y0,yu,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_4:LN true s15_T 4 s15_d_4:=lSF (nl:=2) (nx:=s15_x_3) (dH s15_P 9 9 [13204726053]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4:=t16 s15_d_4
theorem s15_n_4:3=s15_d_4.length:=rfl
def s15_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_5:LN true s15_T 5 s15_d_5:=lSF (nl:=3) (nx:=s15_x_4) (dH s15_P 22 24 [0xe1135124421060010e11412]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 6:=lSr s15_B s15_l_5 (by decide +kernel)

def s16_T:=0x2fc02fc02fc02fc
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(43690,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=1) s16_B s9_B s9_L (by decide +kernel)) (zN)
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[4,8,16,32,64,128,512]
def s16_QM:List Nat:=[1,2,256,1024,2048,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0]]
def s16_d_4:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=lSF (nl:=0) (nx:=[]) (dH s16_P 2 3 [232]) s16_cfg (LN0 true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 5:=lSr s16_B s16_l_4 (by decide +kernel)

def s17_T:=0x2eaf8c002eaf8c
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(50529027,4,[0,3,4],false),(16711935,6,[0,1,4,2],false),(808464432,4,[0,3,4],false),(11141290,4,[1,4,2],false),(168430090,4,[1,3,4],false),(3435973836,4,[4,2,3,0],true),(858993459,6,[0,2,3,4],false),(2694881440,4,[1,3,4],false),(15728880,4,[0,1,4],false),(3284386755,7,[0,3,1,4],false),(16711680,3,[0,1,2],false),(84215045,3,[1,3,4],false),(3435934515,6,[0,3,2,1],false),(2863311530,6,[1,2,3,4],false),(2863289685,6,[0,1,3,2],false),(4042264335,5,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=0) s17_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s17_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=4) s17_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s17_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) s17_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) s17_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s17_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=5) s17_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=4) s17_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s17_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=16) s17_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s17_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) s17_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=1) s17_B s14_B s14_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s17_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s17_B s16_B s16_L (by decide +kernel)) (zN))))))))))))))))
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(0,3,2)]),(1,[(2,0,2),(2,0,1),(3,3,1),(1,4,6)]),(0,[(1,0,1)]),(2,[]),(1,[(0,0,2),(0,0,1),(3,3,1)]),(1,[(2,0,2),(2,0,1),(3,3,1)]),(1,[(2,0,2),(3,3,1),(1,4,5)]),(3,[]),(0,[]),(4,[(1,0,1)]),(5,[]),(6,[(3,0,3),(1,4,2)]),(7,[]),(8,[]),(9,[(1,2,1),(3,1,3)]),(8,[(2,0,1)]),(7,[(1,0,1)]),(0,[(2,0,1)]),(10,[]),(1,[(0,1,2),(2,0,4)]),(1,[(0,0,2),(0,3,1)]),(8,[(0,0,2)]),(1,[(2,0,2),(0,3,1)]),(8,[(2,0,2)]),(6,[(0,0,2),(3,1,2)]),(11,[]),(1,[(0,1,2)]),(6,[(0,2,3),(2,0,4)]),(1,[(0,0,1),(3,3,1)]),(6,[(0,2,3)]),(9,[(1,2,1),(0,4,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(9,[(1,2,1),(1,2,3)]),(6,[(0,2,3),(1,0,4)]),(6,[(1,0,2)]),(1,[(2,0,1),(3,4,3)]),(4,[]),(12,[]),(13,[(0,0,3)]),(6,[(3,0,3)]),(0,[(3,0,2)]),(14,[(0,0,1)]),(6,[(2,0,3)]),(9,[(1,2,1)]),(9,[(1,1,3)]),(9,[(3,1,3)]),(0,[(0,0,2)]),(14,[(1,0,1)]),(13,[(1,0,3)]),(6,[(0,0,3)]),(14,[]),(6,[(0,0,2)]),(1,[(3,1,2)]),(1,[(0,3,1)]),(6,[]),(13,[(3,0,3)]),(15,[]),(9,[]),(13,[]),(6,[(2,0,2)]),(1,[]),(6,[(1,2,3)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[2,3,7,8,9,10,11,13,15,17,18,19,21],[0,1,4,5,6,12,14,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[4,8,128,256,512,1024,2048,8192,32768,131072,262144,524288,2097152]
def s17_QM:List Nat:=[1,2,16,32,64,4096,16384,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 63 63 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[3,7,2,10,8,18,13,12,25,9,16,55,61,38,26,51],[53,19,44,59,32,50,66,43,63,15,17,68,75,79,81,37],[64,65,69,78,82,94,14,70,72,73,76,80,83,85,95,54],[74,89,92,96,98,102,121,153,67,77,84,29,87,91,93,97],[99,101,103,104,47,115,137,0,71,86,90,100,105,106,39,42],[46,49,107,108,111,112,113,114,120,124,138,139,144,155,56,58],[62,21,27,31,40,45,88,110,116,117,118,119,122,123,125,126],[130,131,132,133,135,136,140,141,142,143,145,147,148,149,150,151],[152,156,158,173,174,57,175,23,24,28,30,48,52,109,127,128],[129,134,146,154,157,159,160,161,162,60,1,4,5,6,11,20],[22,33,34,35,36,41,163,164,165,166,167,168,169,170,171,172]]
def s17_d_3:List (List Nat):=[[yh,y0,y0T,y9],[y0a,y1U,y2,y5],[y0a,y2I,y2,y5],[y0f,y0,y9,y0U],[y4J,y0I,y1,y0],[yR,y1U,y2,y5],[yR,y0,y0T,y9]]
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 3 9 [64641957644]) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3:=t16 s17_d_3
theorem s17_n_3:7=s17_d_3.length:=rfl
def s17_d_4:List (List Nat):=[[yh,y0,y0v,y9,y5],[yh,y3,y0,y2,y0T],[y1,y0,y0T,y9,y5],[y2J,y1,y0,y9,y5],[yR,y0,y2,y9,y5],[y1V,y1,yC,y2,y5],[yz,yT,yE,y2,y5],[y0a,yV,y2,y9,y5],[y1U,y1,y2,y9,y5],[y1,yC,y0w,y9,y5],[yz,y1,y0w,y9,y5],[y1,y0,y0w,yG,y9],[yh,y0a,yz,y2,y5],[y1,y4K,y2,y9,y5],[y2I,y1,y2,y9,y5],[yI,yj,y1,y3,yC],[yI,yj,yz,y1,y3],[yR,yz,y3,y2,y5],[yj,yz,yT,y1,y5],[yj,y1,y0,y9,y2K],[y0a,yj,yz,y1,y5],[y1,y2L,y9,yx,y5],[yR,y0,y9,yx,y5],[y0f,y0,y9,yx,y5],[y1,y0,y9,y0U,y0g],[y1,y0,y9,y4L,y5],[y0I,y1,y0,y9,y0U],[y4M,yC,y2,y9,y5],[y4N,y1,yC,y9,y5],[y4O,y1,yC,y9,y5],[y1,yC,y4P,y9,y5],[yj,y1,yC,yG,y9],[yI,yj,y1,yC,y9],[yR,yC,y2,y9,y5],[yj,yz,y1,yG,y9],[yI,yj,yz,y1,y9],[yR,yz,y2,y9,y5],[y4Q,y0,y2,y9,y5],[yR,yj,y0,y9,y5],[yj,y0,yG,y9,y1W],[yR,yj,y0,yG,y9],[yR,y4R,y2,y9,y5],[yR,y4S,y2,y9,y5],[yR,y0,y4T,y9,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=7) (nx:=s17_x_3) (dH s17_P 28 48 [0x2bdf0cbdbd0f602c5c5c6f61c6f62214bbbb002dd92c02c7]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4:=t16 s17_d_4
theorem s17_n_4:44=s17_d_4.length:=rfl
def s17_d_5_0:List (List Nat):=[[y1,y3,y0m,y2,y0v,y5],[y1,y3,y0m,y2,y5,y1k],[y1,y3,y0V,y0m,y2,y5],[y1,y3,y0W,y2,y0v,y5],[y1,y3,y0W,y2,y5,y1k],[y1,y3,y0W,y0V,y2,y5],[yh,y3,y0,y2,y0v,y5],[y1,y0,y0v,y9,y5],[y1,y3,y0,y2,y0T,y5],[y2J,y1,y3,y0,y2,y5],[y1,y0V,y0,y2,y9,y5],[y1,y3,y0,y2,y4U,y5],[yh,yi,y0,y2,y9,y5],[yj,yi,y1,y0,y9,y5],[y1,y3,y4V,y0,y2,y5],[yf,y3,y0,y2,y1l,y5],[yf,yE,y0,y2,y9,y5],[y0a,yf,y0,y2,y9,y5],[yj,yf,y1,y0,y9,y5],[yd,y3,yV,y2,y5],[yd,y1,y3,y0,y1m,y5],[y4W,y1,y3,y0,y2,y5],[yj,y1,y3,y0,y1l,y5],[y1V,y1,y3,y0,y2,y5],[yE,y1,y3,y0,y2,yG],[yI,yE,y1,y3,y0,y2],[y4X,y1,y0,y2,y9,y5],[y1V,y1,y0,y2,y9,y5],[yT,yE,y0,y2,y9,y5],[yE,y1,yC,y2,y9,y5],[yz,yE,y1,y2,y9,y5],[yj,yE,y1,y0,y9,y5],[yE,y1,y0,y2,yG,y9],[yI,yE,y1,y0,y2,y9],[y4Y,y1,y3,y0,y2,y5],[y1,yV,y2,y9,y5],[y1,y3,y0,y0w,y9,y5],[y1,y0,y0w,y9,y5],[y1,y3,y0,y2,y1X,y5],[yh,y1,y3,y0,y2,yG],[y1,y0,y2,y1X,y9,y5],[yh,y0a,y0,y2,y9,y5],[yh,y1,yC,y2,y9,y5],[yh,yz,y1,y2,y9,y5],[yh,y1,y0,y2,yG,y9],[yz,yT,y1,y3,y2,y5],[y2M,y1,y3,y0,y2,y5],[yD,y1,y0,y2,y9,y5],[yq,y1,y0,y9,y5],[y2N,y1,y0,y2,y9,y5],[y1,y0,y1m,y9,y5],[yj,ym,y1,y0,y9,y5],[yj,y1,y3,yC,y9,y5],[y1,y3,yC,y2,yG,y5],[yI,y1,y3,yC,y2,y5],[yj,yz,y1,y3,y9,y5],[yz,y1,y3,y2,yG,y5],[yI,yz,y1,y3,y2,y5],[y0I,yj,y1,y0,y9,y5],[yj,y1,y3,y0,yG,y9],[yI,yj,y1,y3,y0,y9],[yI,yj,y1,y3,y0],[yR,y3,y0,y2,y9,y5],[y3,y0,y2,yG,y1W,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0:LN true s17_T 5 s17_d_5_0:=lSF (nl:=44) (nx:=s17_x_4) (dH s17_P 201 21 [0x30032e0bdc522311bd003302c6bb1c5c62022bb0bbf6304bd71bb6cbf0c0102beaabfbf925e0bfe171232131b6c03c713c0f64c7f261131123959cc594e0f0d4,0x4225522500cdce021e1d55b61201b64012b6ccbdc11cf4cd6f65de0ce6c1f4cd511033f4d0020113e10033020233206cb1522c898332c800c27d03e003c226cb,0xb35e0c8c25e3f278d01b6]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1:List (List Nat):=[[yR,y3,y0,y2,yG,y5],[yR,y3,y0,y2,y5],[y2M,y1,y0,y2,y9,y5],[yT,y1,yC,y2,y9,y5],[yz,yT,y1,y2,y9,y5],[yz,yT,y1,y2,y5],[yj,yT,y1,y0,y9,y5],[y1,y0,y2,y9,y2K,y5],[y0a,yz,y1,y2,y5],[y0a,yj,y1,y0,y9,y5],[yH,y1,y9,yx,y5],[y1,y0,yG,y9,yx,y5],[y1,y0,y9,yx,y5,y0g],[yI,y1,y0,y9,yx,y5],[y0I,y1,y0,y9,yx,y5],[y1,y0,y9,y0U,y5],[y2O,y1,y0,y2,y9,y5],[yj,y1,yC,y0,y9,y5],[y1,yC,y2,y9,y5,y4Z],[y2O,y1,yC,y2,y9,y5],[yj,y1,yC,y9,y5],[y1,yC,y2,yG,y9,y5],[yI,y1,yC,y2,y9,y5],[yj,yz,y1,y9,y5],[yz,y1,y2,yG,y9,y5],[yI,yz,y1,y2,y9,y5],[y1,y0,y9,y1Y,y5],[y50,y1,y0,y2,y9,y5],[yj,y1,y0b,y0,y9,y5],[y1,y0,y1Z,y9,y5],[y1,y0,y2,y2L,y9,y5],[y20,yj,y1,y0,y9,y5],[y2P,yj,y1,y0,y9,y5],[yj,y1,y0,yG,y9,y5],[yj,y1,y0,yG,y9],[yI,yj,y1,y0,y9],[y0,y2,yG,y9,y1W,y5],[yR,y1,y0,y2,y9,y5],[yR,y0,y2,yG,y9,y5],[yR,y0,y2,y9,y5],[y0f,y1,y0,y2,y9,y5],[y0f,y0,y2,y9,y5],[y51,y1,y0,y2,y9,y5],[y52,y1,y0,y2,y9,y5],[y1,y3,y0,y2,y53,y5],[y1,y3,y0,y2,y54,y5],[yj,y1,y3,y0,y1m,y5],[yj,y1,y3,y0,y1Y,y5],[yj,y0o,y1,y3,y0,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1:LN true s17_T 5 s17_d_5_1:=lSF (nl:=44) (nx:=s17_x_4) (dH s17_P 239 113 [0x1b688b6b6a3f4da4ae13300af4ec7af4ec3c3b61bbc9993a3bee2ac1bed15bb6cb5c9d1114df40e042501d204f002f0e140f0140400f4f0404d60ae0f4f0e150,0xe050f00f28f01d60040b95b9006f0f9f666f020d7f03d7246e1cad39d862ca46d30e16e2cbc3d1f04d9af0560f04306d9394460064020e01240e246021e0f10d,0xf041211062151f06551155daf07caf045e2b355d3d91f67dab604f6811b6f27f07f08f11f12b6d2b6d8f05b6f27b6f06f0e53353553e01122]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5:List (List Nat):=(s17_d_5_0 ++ s17_d_5_1)
theorem s17_l_5:LN true s17_T 5 s17_d_5:=(LNa s17_l_5_0 s17_l_5_1)
def s17_x_5:=t16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5:113=s17_d_5.length:=by decide +kernel
def s17_d_6_0:List (List Nat):=[[yi,y1,y3,y0m,y2,y5],[y1,y3,y0m,y2,y5],[yi,y1,y3,y0W,y2,y5],[yi,y1,y3,y0,y2,y0v,y5],[y1,y3,y0,y2,y0v,y5],[y0a,y1,y3,y0,y2,y5],[yi,y1,y3,y0,y2,y5,y1k],[y1,y3,y0,y2,y5,y1k],[yi,y1,y3,y0V,y0,y2,y5],[y1,y3,y0V,y0,y2,y5],[yh,yi,y3,y0,y2,y5],[yi,y1,y0,y2,y9,y5],[yi,y1,y3,y0,y2,y5,yp],[yj,yi,y1,y3,y0,y2,y5],[yd,yf,y3,y0,y2,y5],[yf,yE,y3,y0,y2,y5],[yf,y1,y0,y2,y9,y5],[yf,y1,y3,y0,y2,y5,yp],[yj,yf,y1,y3,y0,y2,y5],[y20,y1,y3,y0,y2,y5],[yh,yd,y3,y0,y2,y5],[yd,y1,y3,y0,y2,y5,y6],[yd,ym,y1,y3,y0,y2,y5],[yE,y1,y3,y2Q,y0,y2,y5],[y1,y3,y2Q,y0,y2,y5],[yE,y1,y3,y0,y2,y1l,y5],[y1,y3,y0,y2,y1l,y5],[yE,y1,y3,y0,y2,y9,y5],[yE,y1,y0,y2,y9,y5],[y0e,yE,y1,y0,y2,y5],[yE,y1,y3,y0,y2,y5,y6],[ym,yE,y1,y3,y0,y2,y5],[yE,y1,y3,y0,y2,y5,yp],[yj,yE,y1,y3,y0,y2,y5],[y1,y3,y0h,y0,y2,y5],[y1,y3,y55,y2,y5],[y1,y3,yV,y2,y5],[y1,y3,y0,y2,y0w,y5],[yh,y1,y3,y0,y2,y9,y5],[yh,y1,y0,y2,y9,y5],[yh,y0e,y1,y0,y2,y5],[yh,ym,y1,y3,y0,y2,y5],[yT,y1,y3,y0,y2,y9,y5],[yT,y1,y3,y0,y2,y5],[y1,y0,y2,y9,y5,y6],[ym,y1,y0,y2,y9,y5],[y1,y3,yC,y2,y9,y5],[yz,y1,y3,y2,y9,y5],[yz,y1,y3,y2,y5],[yj,y1,y3,y0,y9,y5],[y1,y3,y0,y2,yG,y9,y5],[y1,y3,y0,y2,yG,y5],[y1,y3,y0,y2,y5,y0g],[yI,y1,y3,y0,y2,y9,y5],[yI,y1,y3,y0,y2,y5],[yT,y1,y0,y2,y9,y5],[y0a,y1,y0,y2,y9,y5],[y1,y0,y9,yx,y5],[y1,yC,y0,y2,y9,y5],[y1,yC,y2,y9,y5],[yz,y1,y2,y9,y5],[y1,y0b,y0,y2,y9,y5],[yH,y1,y0,y2,y9,y5],[yj,y1,y0,y9,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0:LN true s17_T 6 s17_d_6_0:=lSF (nl:=113) (nx:=s17_x_5) (dH s17_P 1465 23 [0x304043bd363c53c6030e1780030e87e50e360ec6e122940e03bb3f693dd3c02942e0c484434e01bdbb13131011221101211c7bebe31cc112112101202013f0,0xd55cd31e0230e032431353b211bf1183be11a1c5dd33b28128501215533212120201515335c6c03310821f130f2901f6af138f138f142121cef293320021d5cd,0x133800282882288241e188c78e1f1477c1bc7711004306034b7131cc1e7353ce4131e1c10030037001cf6f2a353de35cd3186f15cf10e011bf10011281e17117,0xbf117107050117757f0987008c8811c2f097711001e041a1e1434a4a4a1001e1d0c210046221c3272781277281c3512332200281e081151e55bf55bfc9151e28,0x1151e2717711813131811878d11f50832838032f09f09f16f5033833bab23200213df110215181e1c81e551123232020181e0d21e40330833f0e81ba871f01f2,0xb5140041e1d633f0f11c21f021e051a1d7f03aa1ba1e1cad3d82ba2baba1baba5120021e3f091e051f26f2611f2930121878301e451d21ca8380323e0bc35200,0x213f0412110e67e50e360ec6e124e12244259c48c998b4959c42e24d9244242424242442445e11e3f051f10112323202015151e6033004f051533f061c118bc8,0x71da5514506054d9151f101e1533f071e2f0851e0a1f11f12aa1bc1e15f1752bc5251250e05241e4bcbc15bc1151e05f4c11f13048178011011313f518f18312,0x1e2220021021855f521131e081aa11a1f2c13100334040e0551313153f193533131313300311f1a4306034b713b5f1b33113e1110e13300b5f1c3e0549348939,0x4e124244343434340e122d4f0af2d3f2e30e6440330f183370e23030303006f2ff303f1d30ef60707e50060e46e1b9205db52002550011b91cf1b966cb11b955,0xf1cf0af2ff315f325f1e1f33f00010133f2df3012f3153381f3418f53f541f01dab3b321b31251355320201012b3b33383b4131313553e0234020305e0353011,0x1b3f2833f2ef1df32335118251e0522002150025133f2b5e1335e2f1e3140041101e0d655f551e131f021a1f35aaf36f371f511f38314306034b731cc11353,0xf56d0131e1f08a133be3f39131f3a0e21a1a10e1a1a10b70e8f0b00b70e1f1ff20f3bf3c0f3d0e141914994e0146b70e3454f3e406b7406d40340664646226f2,0x1499469d49f35939d79f1194b7b746d46e04f3f4f574e06d4d46d4f40f413f423066066006006e0b70606e2f36f3733f39af03af12a0e06e2f43f443f4534191,0x94e0146dc4411434f580e1460640226f22411944146f464411434f590e06f0b404640062265f47115f5a60605b905db5b01e0c3161f381f3a1ca151f21f406cb,0x6f43f22656f5bf5c55f5ddb]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1:List (List Nat):=[[y1,y0,y2,yG,y9,y5],[y1,y0,y2,y9,y5,y0g],[yI,y1,y0,y2,y9,y5],[y0I,y1,y0,y2,y9,y5],[yD,y1,y3,y0,y2,y5,y6],[yD,y1,y3,y0,y2,y5],[yq,y1,y3,y0,y2,y5],[y2N,y1,y3,y0,y2,y5],[y1,y3,y56,y2,y5],[y1,y3,y0,y2,y1m,y5],[ym,y1,y3,y0,y2,y5,yp],[yj,ym,y1,y3,y0,y2,y5],[yH,y1,y3,y2,yx,y5],[y1,y3,y0,y2,y0U,y5],[y57,y1,y3,y0,y2,y5],[y1,y3,y0,y2,y1Y,y5],[y1,y3,y0b,y2,y5,y0X],[y1,y3,y0b,y0,y2,y5,yp],[yj,y1,y3,y0b,y0,y2,y5],[y58,y3,y0,y2,y5],[y1,y3,y0,y2,y1Z,y5],[y0x,y1,y3,y0,y2,y5,yp],[y0x,y1,y3,y0,y2,y5],[y0o,y1,y3,y0,y2,y5,yp],[y0o,y1,y3,y0,y2,y5],[y1,y3,y0J,y0,y2,y5,yp],[yj,y1,y3,y0,y5,yp],[y20,yj,y1,y3,y0,y2,y5],[y59,y1,y3,y0,y2,y5],[y1,y3,y5a,y0,y2,y5],[y0I,yj,y1,y3,y0,y2,y5],[y2P,yj,y1,y3,y0,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1:LN true s17_T 6 s17_d_6_1:=lSF (nl:=113) (nx:=s17_x_5) (dH s17_P 570 112 [0xd61f6b1f6cf6df6e1d3f17f1fb34040f41f441b31b310f000b3f00b3e0f5bf5c553e0553f6f3f7013131f2053343b704036535e03f19353e153511f714004155,0xb005115b333d85f3b5f42f455f285e1f5d5335311f724306034b73b5f1b3e0b3f3cb533b93b5db3e0513e1233220021f7381102133885e1f2cba811552035322,0x233102135f19535e133233220021f7481211033f2388f14f1abc0e77e50e360ec6e1b5d181813b5f1bb532352b50355202033b5f4801126f2ab3303021306f,0x15f481f1c1e140e07706f0b002e1500771717706f3d002020e020e0250e050141266007117200220021421007760e26e0468818146dc4424242e002064226f49,0x110e090c40060640040f4a226200202f22f4910e57e50e360ec6e28518146f464424242e002022561001e05151233220021e58181e151e1235f4b3118332002,0xb23201123b535b5f4b0621e105f4b1e0d21151f47512332250e05241e681151e281313e055320022350102126f15f48b335db0f49662f5a]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6:List (List Nat):=(s17_d_6_0 ++ s17_d_6_1)
theorem s17_l_6:LN true s17_T 6 s17_d_6:=(LNa s17_l_6_0 s17_l_6_1)
def s17_x_6:=t16 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6:96=s17_d_6.length:=by decide +kernel
def s17_d_7:List (List Nat):=[[yi,y1,y3,y0,y2,y5],[yf,y1,y3,y0,y2,y5],[yQ,y1,y3,y0,y2,y5],[yd,y1,y3,y0,y2,y5],[yE,y1,y3,y0,y2,y5],[yh,y1,y3,y0,y2,y5],[y1,y3,y0,yu,y2,y5],[y1,y3,y0,y2,y9,y5],[y1,y0,y2,y9,y5],[y0e,y1,y0,y2,y5],[y1,y3,y0,y2,y5,y6],[ym,y1,y3,y0,y2,y5],[y1,y3,y0,y2,yx,y5],[yo,y1,y3,y0,y2,y5],[y1,y3,y0b,y0,y2,y5],[y1,y3,y0,y2,y5,y0X],[yH,y1,y3,y0,y2,y5],[y5b,y1,y3,y0,y2,y5],[y1,y3,y0,y2,y5,yp],[yj,y1,y3,y0,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7:LN true s17_T 7 s17_d_7:=lSF (nl:=96) (nx:=s17_x_6) (dH s17_P 1225 15 [0xe01e0440bd0c5004c64f2411bbdd3c0113b2c7cc3b4f0dcd00110104400141e181b88ce100707003d50b010303104040401c11cf0e020242420211214724112,0x4472447214e02010e021e071de17c817172e24c22412424202020201d01c30040eb60e010e0c40e0c40e6101e171710e360ec16161e101e0c0101410101e3c91,0xe0b41e4de1ecd1187781e3f5edff5ed21171e087871e18b4b480f0ef018b2ba08470708411f2bd68c91e281817c8171b81e3b88b41187781f0ff02bad71baf03,0xbaca178187787711d311d88b4b850b4f045b4bc0547b40d9708b44f05115f105b41e281b88ce17171e0b81d118b41e1f1487781f06dabcf071bc55f081781877,0x57711511520e0722002240e1217e5200202020020620020202002020202021002400240024006e10b0113d5014001e2f11f12113c011f0f1f0610b006060b700,0x100b0b01e20b03f170b03f1810040044f52f24004400f2cf194040e11b1b11b1f1af1bf1c3f0af2df2e3b2c2161e2f2f1f301f021da116f1d61b1dbf316b76f3,0x2f1e6f336b0e01b1b11b1f34f53f54f55f35010b00e1b0b0b10b00b04001e2d71f071104040401b11b1033040045f16df5f0355f16f36f37313b4f1610e23f17,0xb0300b0003b23b2b240404040440044005e213f0a315f380e03b2b2131b2f563b2b0440b20f39004b24f2431b2f3a3b2b210e13304004b5f23d2b5caf23f08f,0x230e23f180b03003b200b240404040b5f0bb5f1f0e61171171070e2171710e46f1d0ef0010e8f20004016160f3b0e0f3c0024112146202424202110e02446244,0x62142201021e281812e2462412424210e112062401616244224414c42120c402469898989202420242e24f1e2442424244214f3d24410e02020e0f3e24006f21,0x6f3f0e57e7070f570e210b80e560ef1060e0f3e0e46e1010e260402441214c420242420244214f4024410e0244220026989895924224224f33244242420f2024,0x240e1f4a65650e010e070eb60e010040e67e80e360eef4a6e1f251c11d0161e2d3151f41f42115b411f2566f2a1b1e11f2555f0bf2505f0a50f43f441661f21,0x656f45460546011b1115dc5b1dc1e0f58c91e15f22b905f46f59b250f4746060545dcb11e0b91cf1c3161e2d8151b966f151b1f1ab1f34b9b11b1b955f1f1661,0xf3f656115dc11b1]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7:=t16 s17_d_7
theorem s17_n_7:20=s17_d_7.length:=rfl
def s17_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s17_l_8:LN true s17_T 8 s17_d_8:=lSF (nl:=20) (nx:=s17_x_7) (dH s17_P 42 86 [0xb0b8bdb0c5b8c6b8b1b8bbb8ddb8c0b8b0c7b0f24b0ccf0db0cdb1b0ceb0d5b1c1cfb1dec8c2d0b1c3b1c9]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 9:=lSr s17_B s17_l_8 (by decide +kernel)

def s18_T:=0x6ee06ee06ee06ee0
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(43690,4,[2,3,1],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(52428,4,[2,3,0],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=1) s18_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=4) s18_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) s18_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=2) s18_B s1_B s1_L (by decide +kernel)) (zN))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,0),(3,3,1)]),(0,[(3,2,1),(3,3,0)]),(1,[(2,0,2),(3,3,1)]),(1,[(2,1,2),(3,3,0)]),(0,[(0,2,0)]),(2,[]),(0,[(3,2,0)]),(0,[(0,2,1)]),(1,[]),(0,[(3,2,1)]),(2,[(0,0,2)]),(2,[(0,1,2)]),(1,[(0,1,2)]),(3,[]),(1,[(2,0,2)]),(1,[(2,1,2)]),(0,[]),(3,[(0,2,0)]),(3,[(0,2,1)]),(1,[(0,0,2)])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[5,6,7,9,10,11,13,14],[0,1,2,3,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[32,64,128,512,1024,2048,8192,16384]
def s18_QM:List Nat:=[1,2,4,8,16,256,4096,32768]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 20 20 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[5,8,4,13,16,20,22,7,11,25,21,10,23,33,12,24],[27,28,31,35,0,1,2,3,6,9,14,15,26,17,29,30],[18,19,32,34,36,37,38,39]]
def s18_d_3:List (List Nat):=[[y5c,y1,y3,y0],[y5d,y1,y3,y2],[y1,y5e,y0,y2],[y5f,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 4 8 [3116022716]) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=t16 s18_d_3
theorem s18_n_3:4=s18_d_3.length:=rfl
def s18_d_4:List (List Nat):=[[y5g,y1,y3,y0,y2],[y21,y1,y3,y0,y2],[y5h,y1,y3,y0,y2],[y5i,y1,y3,y0,y2],[y0Y,y1,y3,y0,y2],[y0Z,y1,y3,y0,y2],[y10,y1,y3,y0,y2],[yf,ya,y3,y0,y2],[yf,y1,yv,y3,y2],[y5j,y1,y3,y0,y2],[y0c,y1,y3,y0,y2],[ya,y1,yK,y3,y0],[y0R,y1,y3,y0,y2],[y1,y5k,y3,y0,y2],[y2R,y1,y3,y0,y2],[y1,yv,yK,y0,y2],[y5l,y1,y3,y0,y2],[y2H,y1,y3,y0,y2],[y0G,y1,y3,y0,y2],[y1T,y1,y3,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4:LN true s18_T 4 s18_d_4:=lSF (nl:=4) (nx:=s18_x_3) (dH s18_P 32 40 [0x205bd71abe1b020b0220227288080b336bf2b1c0]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=t16 s18_d_4
theorem s18_n_4:20=s18_d_4.length:=rfl
def s18_d_5:List (List Nat):=[[y0u,y1,y3,y0,y2],[yf,y1,y3,y0,y2],[ya,y1,y3,y0,y2],[y1,yv,y3,y0,y2],[y1,yK,y3,y0,y2],[y1,y3,ye,y0,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=20) (nx:=s18_x_4) (dH s18_P 121 27 [0x3322511a600b123e0211533b422900c14c22112b54b611b000633c3911c4224c5b542002b700c652c72e0b61e031b200c81e03b831862c9277b70e0b211ca30b,0x830e030b392cb2b23cc30010e21]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5:=t16 s18_d_5
theorem s18_n_5:6=s18_d_5.length:=rfl
def s18_d_6:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_6:LN true s18_T 6 s18_d_6:=lSF (nl:=6) (nx:=s18_x_5) (dH s18_P 24 26 [0x5334a1146004b1113b40039001]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 7:=lSr s18_B s18_l_6 (by decide +kernel)

def s19_T:=0x2ee02ee02ee02ee0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(43690,4,[2,3,1],false),(21845,4,[1,2,3],false),(61680,3,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[0,1,2],false),(52275,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=1) s19_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s19_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s19_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s19_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s19_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s19_B s0_B s0_L (by decide +kernel)) (zN))))))
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,2,0)]),(0,[(0,2,1)]),(2,[]),(3,[]),(4,[]),(5,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[32,64,128,512,1024,2048,8192]
def s19_QM:List Nat:=[1,2,4,8,16,256,4096,16384,32768]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 8 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0,4,1,6,2,3,8,5,9,7,10]]
def s19_d_4:List (List Nat):=[[y1,yv,y3,y0,y2],[y1,yK,y3,y0,y2],[y1,y3,ye,y0,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=0) (nx:=[]) (dH s19_P 7 7 [2359889]) s19_cfg (LN0 true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4:=t16 s19_d_4
theorem s19_n_4:3=s19_d_4.length:=rfl
def s19_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_5:LN true s19_T 5 s19_d_5:=lSF (nl:=3) (nx:=s19_x_4) (dH s19_P 17 19 [0xe120e661178339a131]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 6:=lSr s19_B s19_l_5 (by decide +kernel)

def s20_T:=0x6e006e006e006e0
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[2,1,3],false),(13107,4,[0,2,3],false),(52428,4,[2,0,3],false),(65280,4,[0,1,2],false),(3855,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=0) s20_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s20_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s20_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s20_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=8) s20_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s20_B s2_B s2_L (by decide +kernel)) (zN))))))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[5,6,7,9,10],[0,1,2,3,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[32,64,128,512,1024]
def s20_QM:List Nat:=[1,2,4,8,16,256,2048,4096,8192,16384,32768]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 6 6 2047 5 11 2048 17600780175361 0x7fffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[4,0,1,2,3,5,6]]
def s20_d_5:List (List Nat):=[[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=lSF (nl:=0) (nx:=[]) (dH s20_P 15 16 [0x12213443005050e1]) s20_cfg (LN0 true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5:=t16 s20_d_5
theorem s20_n_5:1=s20_d_5.length:=rfl
def s20_d_6:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_6:LN true s20_T 6 s20_d_6:=lSF (nl:=1) (nx:=s20_x_5) (dH s20_P 24 24 [0x121212121212343434345006]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 7:=lSr s20_B s20_l_6 (by decide +kernel)

def s21_T:=0xbcbcbcbcbcbcbcbc
def s21_R:List Nat:=[0,1,2]
def s21_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[]
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zN
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[4,8,16,32,128]
def s21_QM:List Nat:=[1,2,64]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 0 0 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[0,1,2,3]]
def s21_d_1:List (List Nat):=[[y21,y3],[y0Y,y0]]
set_option maxHeartbeats 0 in
theorem s21_l_1:LN true s21_T 1 s21_d_1:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1:=t16 s21_d_1
theorem s21_n_1:2=s21_d_1.length:=rfl
def s21_d_2:List (List Nat):=[[y0u,y3,y0],[y09,y3,y0],[yf,y3,y0],[y08,y3,y0]]
set_option maxHeartbeats 0 in
theorem s21_l_2:LN true s21_T 2 s21_d_2:=lSF (nl:=2) (nx:=s21_x_1) (dH s21_P 2 2 [1]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2:=t16 s21_d_2
theorem s21_n_2:4=s21_d_2.length:=rfl
def s21_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=lSF (nl:=4) (nx:=s21_x_2) (dH s21_P 4 4 [291]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 4:=lSr s21_B s21_l_3 (by decide +kernel)

def s22_T:=0xa8bc0000a8bc00
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,14,15),(1,8,10),(2,8,12),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(2863289685,7,[1,2,0,3],false),(3435973836,6,[0,2,3,4],false),(1426085120,4,[1,2,4],false),(21845,4,[3,1,2],false),(4042322160,6,[0,1,3,4],false),(572662306,4,[2,3,4],false),(168430090,4,[1,3,4],false),(65280,4,[0,1,2],false),(3233857728,4,[0,3,4],false),(808464432,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mEq (src:=0) (dst:=4) s22_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=2) s22_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) s22_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s22_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s22_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s22_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s22_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s22_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=6) s22_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s22_B s0_B s0_L (by decide +kernel)) (zN))))))))))
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(0,2,3),(2,0,4)]),(1,[(2,2,3),(3,2,3)]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[(0,2,3)]),(0,[(0,0,1)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(4,[(1,2,3)]),(4,[(0,2,3)]),(4,[(0,2,3),(2,0,4)]),(4,[(2,2,3),(3,2,3)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(0,0,3)]),(9,[]),(4,[(2,2,3)]),(4,[(3,2,3)])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[10,11,12,13,15,19,21,23],[0,1,2,3,4,5,6,7,8,9,14,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[1024,2048,4096,8192,32768,524288,2097152,8388608]
def s22_QM:List Nat:=[1,2,4,8,16,32,64,128,256,512,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 26 26 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[2,3,7,1,8,4,9,0,23,10,37,6,27,29,32,36],[28,30,31,33,34,35,11,13,14,41,5,26,15,38,39,40],[42,43,44,16,17,45,46,47,48,24,59,12,18,19,20,21],[22,49,50,51,52,53,54,55,56,57,58,25]]
def s22_d_5:List (List Nat):=[[y1,y3,y0,y2,y5,y5m],[y5n,y1,y3,y0,y2,y5],[yl,y1,y2S,y3,y0,y5],[yl,y1,y3,y0,y2,y2T],[y1,y3,y0,y5o,y2,y5],[y1,y3,y0,y2,y5,y5p],[y5q,y1,y3,y0,y2,y5],[yl,y1,y2U,y3,y0,y5],[yl,y1,y3,y0,y2,y2V],[y1,y3,y0,y5r,y2,y5],[y2W,yv,y3,y0,y2,y5],[yl,yj,y1,yv,y3,y0],[y5s,y3,y0,y2,y5,y2X],[y5t,y3,y0,y2Y,y2,y5],[y5u,y3,y0,y2,y5,y1n],[y5v,y3,y0,y1o,y2,y5]]
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=lSF (nl:=0) (nx:=[]) (dH s22_P 32 34 [0x7337010100370570101001bfb020212021]) s22_cfg (LN0 true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5:=t16 s22_d_5
theorem s22_n_5:16=s22_d_5.length:=rfl
def s22_d_6:List (List Nat):=[[y21,y1,y3,y2,y5],[y1,y2S,y3,y0,y2,y5],[y1,y3,y0,y2,y5,y2T],[yd,y09,y3,y0,y2,y5],[y09,yE,y3,y0,y2,y5],[yl,y09,y1,y3,y0,y2,y5],[y0Y,y1,y0,y2,y5],[y1,y2U,y3,y0,y2,y5],[y1,y3,y0,y2,y5,y2V],[yd,y08,y3,y0,y2,y5],[y08,yE,y3,y0,y2,y5],[yl,y08,y1,y3,y0,y2,y5],[y1,y5w,y0,y2,y5],[y1,y3,y5x,y2,y5],[y5y,y1,y3,y0,y2],[y1,yv,y3,y0,y0y,y2,y5],[y1,yv,y3,y0,y2,y5,yp],[yl,y1,yv,y3,y0,y2,y5],[yj,y1,yv,y3,y0,y2,y5],[y1,y3,y0,y2,y5,y2X],[y1,y3,y5z,y2,y5],[y5A,y1,y3,y2,y5],[y1,y3,y0,y2Y,y2,y5],[y1,y3,y0,y2,y5,y1n],[y1,y5B,y0,y2,y5],[y5C,y1,y0,y2,y5],[y1,y3,y0,y1o,y2,y5],[y2W,y3,y0,y2,y5],[y2Z,y1,y0,y2,y5],[y30,y1,y3,y2,y5],[y5D,y3,y0,y2,y5],[y1,y31,y0,y2,y5],[y1,y3,y0J,y2,y5],[yl,yj,y1,y3,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=lSF (nl:=16) (nx:=s22_x_5) (dH s22_P 613 12 [0xe12e10e11e10ec10e11e10e23230030e4203304554201c0b114220040b51121e27137323421273734145451b2b60b10120233040e0100240011420120e02400,0x1133040e01420026b12200b5b2110e32e10e11e10ec10e11e10e3250e7223320e1201b7b312202400b81121e271171252e0123231471711b9ba0b3012020250e,0x11220e111220120220e1110250e11220026b32200b8b9110e820e52e10e12e10e14e10e620e92e10e12e10e14e10e52e14e10ef002e10e52b41921bb3254d022,0x9bc23452692bda0902c1a227c27272e0bc262e1602030364545663030220ed2e10e12e10e14e10e11e12e14e11ed2e11e52202e00c302bb21361213262e064,0x54522033066447c4727242c84232364e160401016e05050440ed2e10e12e10e14e10e11e12e51ed4e11e54402420be02c9423231061410464e06440550660edb,0x4bfd1bf0e11e10e11e10e1101e12e51ed6e11e94e51ed6e11e50ef002e10e112210e114410ef202e10e12e10e16e10ef204e10e16e10e14e10e260e26b0b06e2,0xef40ab0d2b0]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6:=t16 s22_d_6
theorem s22_n_6:34=s22_d_6.length:=rfl
def s22_d_7:List (List Nat):=[[y0u,y1,y3,y0,y2,y5],[y09,y1,y3,y0,y2,y5],[yf,y1,y3,y0,y2,y5],[y08,y1,y3,y0,y2,y5],[ya,y1,y3,y0,y2,y5],[y1,y3,y0,y2,y1Q,y5],[yd,y1,y3,y0,y2,y5],[y5E,y1,y3,y0,y2,y5],[yE,y1,y3,y0,y2,y5],[y1,y3,y0,y2,y5,y0z],[y1,yv,y3,y0,y2,y5],[y1,yK,y3,y0,y2,y5],[y0e,y1,y3,y0,y2,y5],[y1,y01,y3,y0,y2,y5],[y0C,y1,y3,y0,y2,y5],[y1,y3,ye,y0,y2,y5],[yo,y1,y3,y0,y2,y5],[y1,y3,y0b,y0,y2,y5],[yH,y1,y3,y0,y2,y5],[y1,y3,y0,y0y,y2,y5],[y1,y3,y0,y2,y5,yp],[yl,y1,y3,y0,y2,y5],[yj,y1,y3,y0,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7:LN true s22_T 7 s22_d_7:=lSF (nl:=34) (nx:=s22_x_6) (dH s22_P 1193 65 [0x3e1030e1550e14c00e8707013e30e320e813e203e5130e11e10e13e1032e052524220e12b1172b52217303e20420220020b200b610123e123e64004144110b70,0xe53303002b30050e8707010e240050ec15e10e11e10e31e30e15e02e0323220e0220e12b8172b9221702202200550050020ba00b410125e22200212215005155,0x110a0e4303020e050e040e3707010ef2012d3240e11e10e11e10e110e320e220e920e02e10e220c2030e030312210e240c30e250514410e6770e16c4070e3303,0x20e050e040e3707010e2b20e2ba0e610e02d4240e11e10e11e10e110e2203030e020e050e370e02070ef202e20e112210e114410e17e00e0303020e050e040e,0x57e00e2b60e2b40e37e42d5240e11e10e11e10e410101010020107e72e20021e43121340041e45121e0010110012007e0202e00223e15e12e5353e12e0020292,0x1292e013e253e75e5bec5c6c700220022303e102020e22023032e0525243e0212ca2e013e123e203e023e188008969866060e63030e1550e14cb3e00e060e013,0xe10e93e203e623080e16e10e1101710173e11e93131e1551e14cc1e0010163e523e51336e11e181e372e1173132e0525242e00202cd3e113e1121212121e13e1,0x23e223313e2866918988116610404004200420050050e2404424342435e2488008969860e05e0414d64e01050e05e045e16060ea3303002d70050e360e010ed5,0xe1080e16e10e2505e1450e11e201710171ec313121d8135e16e11e181e051e0010161e0545e1151e77424217424343421e04e00404d95e0141411511514141e1,0x5e2486691898815e1451155151166101010101001717001da170e31001bebbc9bb1e0313121db1360061e4515141dc1160061e360e21e00ef307070e070e0ddc,0x5bcc8bc0e11661020de030e03030e11661040df0e25050010e5600762620762636362646565641e00e1bd0b70ce0a010010e01001c6bdcebd600616616006166,0x1e00e11cf0e07070e2303020e050e040e210edc7c1f00c10e11e10e11e10e31cf]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7:=t16 s22_d_7
theorem s22_n_7:23=s22_d_7.length:=rfl
def s22_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s22_l_8:LN true s22_T 8 s22_d_8:=lSF (nl:=23) (nx:=s22_x_7) (dH s22_P 40 62 [0xc033b1b555b2b6b7b3b8b9ba77b4353a3c23c33c43be5c55c65c75cacbcccd]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 9:=lSr s22_B s22_l_8 (by decide +kernel)

def s23_T:=0x3cbcbc003cbcbc
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,18,26),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(1431633920,4,[1,2,3],false),(11141290,4,[1,2,4],false),(1426085120,4,[1,2,4],false),(3435973836,4,[4,2,3,0],true),(4042322160,4,[4,1,3,0],true)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=16) s23_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=1) s23_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) s23_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=2) s23_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) s23_B s6_B s6_L (by decide +kernel)) (zN)))))
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[2,3,4,5,7,10,11,12,13,15,18,19,20,21],[0,1,6,8,9,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[4,8,16,32,128,1024,2048,4096,8192,32768,262144,524288,1048576,2097152]
def s23_QM:List Nat:=[1,2,64,256,512,16384,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 5 5 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,3,2,5,4]]
def s23_d_5:List (List Nat):=[[y1,yv,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s23_l_5:LN true s23_T 5 s23_d_5:=lSF (nl:=0) (nx:=[]) (dH s23_P 5 5 [4882]) s23_cfg (LN0 true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5:=t16 s23_d_5
theorem s23_n_5:1=s23_d_5.length:=rfl
def s23_d_6:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s23_l_6:LN true s23_T 6 s23_d_6:=lSF (nl:=1) (nx:=s23_x_5) (dH s23_P 20 27 [0xe210e210e742521e10e11e10e7]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 7:=lSr s23_B s23_l_6 (by decide +kernel)

def s24_T:=0x28ecec0028ecec00
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(4278255360,6,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false),(1347440720,4,[1,3,4],false),(84215045,4,[1,3,4],false),(202116108,4,[0,3,4],false),(2863311530,7,[1,2,3,4],false),(4278190080,4,[0,1,2],false),(4042322160,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=8) s24_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=16) s24_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=4) s24_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s24_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s24_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=1) s24_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=24) s24_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s24_B s19_B s19_L (by decide +kernel)) (zN))))))))
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(2,0,4)]),(0,[(3,1,2),(3,4,3)]),(1,[(3,1,2),(3,4,3)]),(1,[(0,1,3)]),(2,[]),(3,[]),(4,[]),(1,[(0,1,2),(2,0,4)]),(5,[(0,2,3)]),(6,[]),(0,[(0,1,2)]),(7,[(0,1,2)]),(7,[(0,1,3)]),(0,[(3,1,2)]),(5,[(0,0,2),(0,4,3)]),(5,[(0,0,2),(3,4,3)]),(5,[(0,0,2),(0,0,3)]),(5,[(0,0,2),(3,0,3)]),(5,[(3,0,2),(3,4,3)]),(0,[(0,1,3)]),(5,[(3,0,2),(0,0,3)]),(5,[(0,0,3),(3,4,2)]),(5,[(3,0,3),(3,4,2)]),(1,[(0,1,2)]),(7,[]),(1,[(3,1,2)]),(5,[(0,0,2)]),(1,[]),(5,[(3,0,2)]),(5,[(0,0,3)]),(0,[]),(5,[(3,0,3)]),(7,[(0,2,3)]),(5,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[10,11,13,14,15,18,19,21,22,23,27,29],[0,1,2,3,4,5,6,7,8,9,12,16,17,20,24,25,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,134217728,536870912]
def s24_QM:List Nat:=[1,2,4,8,16,32,64,128,256,512,4096,65536,131072,1048576,16777216,33554432,67108864,268435456,1073741824,2147483648]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 34 34 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[6,5,4,3,9,8,0,2,18,27,24,26,16,42,22,11],[12,14,29,33,19,30,35,38,41,43,45,1,34,37,40,46],[17,36,10,39,13,44,28,15,20,21,47,50,31,32,7,23],[25,48,49,51,52,53,54,55,56,57]]
def s24_d_5:List (List Nat):=[[y0R,y3,y0,y0y,y2,y5],[y5F,y1,y3,y0,y2,y5],[y1,y5G,y3,y0,y2,y5],[y1,y5H,y3,y0,y2,y5],[y1,y3,y5I,y0,y2,y5],[y5J,y1,y3,y0,y2,y5],[y5K,y1,y3,y0,y2,y5],[y11,y1,yK,y3,y0,y5],[y12,y1,y13,y3,y0,y2],[y11,y1,y13,y3,y0,y5],[y12,y1,yK,y01,y0,y2],[y12,y1,y01,y3,y0,y2],[y11,y1,yK,y01,y0,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=lSF (nl:=0) (nx:=[]) (dH s24_P 12 14 [0x6c07c066363363]) s24_cfg (LN0 true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5:=t16 s24_d_5
theorem s24_n_5:13=s24_d_5.length:=rfl
def s24_d_6:List (List Nat):=[[y0R,y3,y0,y2,y5],[y2R,y1,y3,y0,y2,y5],[y32,y1,y3,y0,y2,y5],[y1,yv,y3,y0,y0y,y2,y5],[y1,y3,y1p,y0,y2,y5],[y1,y3,y5L,y0,y2,y5],[yy,y1,y3,y0,y0y,y2,y5],[y1,y13,yK,y3,y0,y2,y5],[y1,y13,y3,y0,y2,y5],[y12,y1,yK,y3,y0,y2,y5],[y12,y1,y3,y0,y2,y5],[y1,yK,y01,y3,y0,y2,y5],[y1,yK,y01,y0,y2,y5],[ym,y1,yK,y0,y2,y5],[y1,y3,y33,y0,y2,y5],[y1,y3,y33,y0,y2],[y8,y1,y01,y0,y2,y5],[y1,y13,y01,y3,y0,y2,y5],[y11,y1,y01,y3,y0,y2,y5],[y11,y1,y3,y0,y2,y5],[y1,y34,y3,y0,y2,y5],[y1,y34,y3,y0,y5],[y5M,y1,y3,y0,y2,y5],[y5N,y1,y3,y0,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=lSF (nl:=13) (nx:=s24_x_5) (dH s24_P 451 38 [0x2e8662e710660e22662e2c16d36211226021621e0bb77c611010011211227321731bb66c21e10100115c1141bbc72121e23262001621e0bc77c81e0b4772121e,0x23272001731bc66c31e0b511c0c0141bc12c974bd3b232525b6b6441221be4b23e24763e0b23ca325526733122103663e0b23ccccbf343e2763bf4bd003b1e04,0xb13e17600377ca466c4030e03e240406463030c5c5400770033252508844830760e1122136640e34e10e18e10e18084480edb944b90e2403073700cdcd4660e1,0x4464bf4be367030be4c4b9255276031221be30467b900cecebd4e225250b3b344b33376122100367330e43e1b3e10e5b303e40e23e10e13e521120e167312662,0x1e10100114421120e176231126721101001144]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6:=t16 s24_d_6
theorem s24_n_6:24=s24_d_6.length:=rfl
def s24_d_7:List (List Nat):=[[y1,yv,y3,y0,y2,y5],[yy,y1,y3,y0,y2,y5],[y1,yK,y3,y0,y2,y5],[y8,y1,y3,y0,y2,y5],[y1,y01,y3,y0,y2,y5],[ym,y1,y3,y0,y2,y5],[y1,y3,ye,y0,y2,y5],[y1,y3,y0b,y0,y2,y5],[y1,y3,y0,y0y,y2,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_7:LN true s24_T 7 s24_d_7:=lSF (nl:=24) (nx:=s24_x_6) (dH s24_P 563 77 [0x221e05221c1112121212212212121212e01e341e0bb1e03131c6202e0110e512121212c2c7d4c7221e12e21e341e0bc1e03131c8212121221221212121e02e00,0x20e511212a11212ac3c9d5c9b02b65b02b65b000b60b0b4b4b00b0b044b0b6b033b64e001b42b42010e0bdb23e1beca0e34e000bfc4330cf00400b4033b443e1,0x402050e020e1102020100b00e1390300d6d70e5cb0cb448cb4480e740d00e94e1b72b15b72b15b700b10b7b5b5b70b744b19b7339b13e001b52b5201d8b24e1d,0x9da0e4bfc4040d0303e00e040b500330b543b934b902050e023e0010202010e14ba0e1dbdc0090e5d10d144c5933c50e2cf0e33e0030e2330433421212211221,0x121221221212121e10101e0202110e71e02e01e03131dd224112211212a4e121212211221121221221212331e10101e0202110e333003e01e041e0de2e011212,0xa323e02243345e825e025e4335c2d2d2c34b2404e004e2334414241424e23343e04e034393344]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7:=t16 s24_d_7
theorem s24_n_7:9=s24_d_7.length:=rfl
def s24_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_8:LN true s24_T 8 s24_d_8:=lSF (nl:=9) (nx:=s24_x_7) (dH s24_P 42 63 [0xb85b85b8b85ab85b85ba5b8595c1aabbc6babac2bc99c8c3abaabda9ab299ba]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 9:=lSr s24_B s24_l_8 (by decide +kernel)

def s25_T:=0x660066006600660
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[2,3,1],false),(13107,4,[0,2,3],false),(52428,4,[2,3,0],false),(3855,4,[3,0,1],false),(61680,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zC (mS (w:=0) s25_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s25_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s25_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s25_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s25_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s25_B s11_B s11_L (by decide +kernel)) (zN))))))
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[5,6,9,10],[0,1,2,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[32,64,512,1024]
def s25_QM:List Nat:=[1,2,4,8,16,128,256,2048,4096,8192,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 6 6 4095 4 12 4096 68736258049 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[0,1,2,3,4,5]]
def s25_d_6:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_6:LN true s25_T 6 s25_d_6:=lSF (nl:=0) (nx:=[]) (dH s25_P 24 24 [0x10101010101232323234545]) s25_cfg (LN0 true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=lSr s25_B s25_l_6 (by decide +kernel)

def s26_T:=0x3cbc00003cbc00
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,14,15),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(1431655765,7,[1,2,3,4],false),(2863311530,7,[1,2,3,4],false),(3435973836,6,[0,3,2,4],false),(65280,4,[0,1,2],false),(286331153,4,[2,3,4],false),(1431633920,4,[1,2,3],false),(4042322160,6,[0,3,1,4],false),(84215045,4,[1,3,4],false),(5570645,4,[4,1,2],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=0) s26_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=1) s26_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=2) s26_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=8) s26_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) s26_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=16) s26_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=4) s26_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) s26_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s26_B s2_B s2_L (by decide +kernel)) (zN)))))))))
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,1,3),(1,2,4)]),(2,[(1,1,3),(3,2,4)]),(3,[]),(0,[(2,2,3),(3,2,3)]),(1,[(2,2,3),(3,2,3)]),(2,[(2,1,3),(3,1,3)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(4,[]),(5,[]),(2,[(0,1,3)]),(6,[]),(7,[]),(1,[(1,2,3)]),(8,[]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(1,[(0,0,2),(2,1,2)]),(1,[(2,1,3)]),(2,[(0,2,1)]),(1,[(2,0,2),(0,1,2)]),(2,[(2,2,3)]),(1,[(0,0,3),(2,1,3)]),(1,[(2,0,3)]),(1,[(2,0,3),(0,1,3)]),(1,[(0,2,3),(2,0,4)]),(1,[(0,2,3),(2,1,4)]),(1,[(1,2,3),(0,0,4)]),(1,[(1,2,3),(0,1,4)]),(6,[(2,1,3),(3,1,3)]),(1,[(0,0,2)]),(6,[(0,2,1)]),(1,[(2,0,2)]),(1,[(0,0,3)]),(6,[(2,2,3)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(1,[(0,1,3)]),(6,[(0,1,3)]),(2,[]),(6,[(1,1,3)]),(1,[(2,2,3)]),(6,[(2,1,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(6,[(3,1,3)])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[10,11,12,13,15,18,19,20,21],[0,1,2,3,4,5,6,7,8,9,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[1024,2048,4096,8192,32768,262144,524288,1048576,2097152]
def s26_QM:List Nat:=[1,2,4,8,16,32,64,128,256,512,16384,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 51 51 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[4,12,13,15,0,16,1,10,18,5,14,6,2,8,11,44],[51,53,52,54,55,56,7,9,17,19,20,21,22,23,28,57],[58,59,60,3,24,25,26,29,35,40,61,62,63,46,65,48],[49,27,30,31,32,33,34,36,37,38,39,41,42,43,45,64],[47,50]]
def s26_d_4:List (List Nat):=[[yl,y1,y35,y3,y0]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=0) (nx:=[]) (dH s26_P 0 0 []) s26_cfg (LN0 true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:1=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y1,y3,y0,y2,y5O,y5],[y5P,y1,y3,y0,y2,y5],[yl,yj,y1,yv,y3,y0],[y1,y35,y3,y0,y2,y5],[y1,y5Q,y3,y0,y2,y5],[y1,y3,y5R,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=1) (nx:=s26_x_4) (dH s26_P 21 30 [0x46b1e064b1c8c8b509b0bb46b54646]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=t16 s26_d_5
theorem s26_n_5:6=s26_d_5.length:=rfl
def s26_d_6:List (List Nat):=[[y1,yv,y3,y0,y0y,y2,y5],[y1,yv,y3,y0,y2,y5,yp],[yl,y1,yv,y3,y0,y2,y5],[yj,y1,yv,y3,y0,y2,y5],[yo,y1,yK,y3,y0,y5],[yH,y1,yK,y3,y0,y2,y5],[y0e,y1,y3,ye,y0,y5],[yH,y1,y01,y3,y0,y2],[y0C,y1,y3,ye,y0,y2,y5],[y0C,y1,y3,y0b,y0,y2],[y2Z,y1,y0,y2,y5],[y30,y1,y3,y2,y5],[y1,y31,y0,y2,y5],[y1,y3,y0J,y2,y5],[yl,yj,y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s26_l_6:LN true s26_T 6 s26_d_6:=lSF (nl:=6) (nx:=s26_x_5) (dH s26_P 204 36 [0xb2bc7b30b51020aa1352bdb3708100b7be1a53b3710209b00820bfb67b30b8019b0c0b60e08b1b108e1c18c10e1330e11c11b921a12c2350e2808308c98e0ca0,0xb1b10e32e00b1b10e12cb2d60e0230e25ca1ba15351c3a100220020322cc002cc00b1b10e02001e70e51e2d70ef605e70e55e2d80ef601e8d90e91e10ef202e,0x2da2e250e95e10ef129e2b09e2b0b6bbdbbb]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6:=t16 s26_d_6
theorem s26_n_6:15=s26_d_6.length:=rfl
def s26_d_7:List (List Nat):=[[y1,yv,y3,y0,y2,y5],[y1,yK,y3,y0,y2,y5],[y0e,y1,y3,y0,y2,y5],[y1,y01,y3,y0,y2,y5],[y0C,y1,y3,y0,y2,y5],[y1,y3,ye,y0,y2,y5],[yo,y1,y3,y0,y2,y5],[y1,y3,y0b,y0,y2,y5],[yH,y1,y3,y0,y2,y5],[y1,y3,y0,y0y,y2,y5],[y1,y3,y0,y2,y5,yp],[yl,y1,y3,y0,y2,y5],[yj,y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s26_l_7:LN true s26_T 7 s26_d_7:=lSF (nl:=15) (nx:=s26_x_6) (dH s26_P 660 88 [0x74b34767476767b37e2b37e2b37e5b371e2a1e00101810121e0011331e93e5b5b7b6b81414161416161e8cd11001801cd110e11e031e0511a001211001e1010e,0x110011008800b980dcba0e3400660600440010e030e050e81e8dd0e91e10e210e5c40ea406060404061e8de0eb10e030e050e81e10e410eac50e21144161166,0x140e01e031e05110e1181121e8c311001c30121101e20e110011010c600df0c72e00e25e2ce5454565456563e355005805ce550515a515a3e18800c480c9c60e,0x13e00052520e030e03300330e4400660600440e0a0e010030e85e2f003e30e93e10b90ea30e825525f010406060404062332330eca01003e10e5c70e020ef003,0xe6224426226624212a2e010e0220e1282e5c22e2322002c202e103e1ba00cb0c52e0030e130022030e2b2e2bcb2e2bc0406060404060e9b5af02a0e0a0b4010,0xcf0ea303050d00ef502e2bd2e2bd0ea40406040606b7bef03be0e610d10e2a0b40e650f040e23030ec4406006604010e020e020e020e592b09b0d292b09b0d20,0xe9b6bff05bf0ef50d30400660600440e0a0e010e030e050e39d4b09b0d59d4b09b0d50e9b8c0f06c00ef50d3]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7:=t16 s26_d_7
theorem s26_n_7:13=s26_d_7.length:=rfl
def s26_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s26_l_8:LN true s26_T 8 s26_d_8:=lSF (nl:=13) (nx:=s26_x_7) (dH s26_P 38 60 [0x4e264e264e264464e0b533b4b7b4b6b4b8b4b9b4ba3c43c53c63c7cfd0d1]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 9:=lSr s26_B s26_l_8 (by decide +kernel)

def s27_T:=0x283c2800283c28
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(1426085120,4,[1,2,4],false),(2863289685,7,[0,3,1,2],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=8) s27_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s27_B s25_B s25_L (by decide +kernel)) (zN))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,5,10,11,12,13,19,21],[0,1,2,4,6,7,8,9,14,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[8,32,1024,2048,4096,8192,524288,2097152]
def s27_QM:List Nat:=[1,2,4,16,64,128,256,512,16384,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 2 2 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[0,1]]
def s27_d_6:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=0) (nx:=[]) (dH s27_P 14 23 [0xef001e10e11e10e11e10e3]) s27_cfg (LN0 true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=lSr s27_B s27_l_6 (by decide +kernel)

def s28_T:=0x3c7c28003c7c28
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(65535,6,[3,0,1,2],false),(1431655765,7,[1,2,3,4],false),(3435973836,6,[3,0,4,2],false),(65280,4,[1,2,0],false),(255,4,[0,1,2],false),(4042322160,6,[3,0,4,1],false),(202116108,4,[0,3,4],false),(1431633920,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=0) s28_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s28_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=2) s28_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=8) s28_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s28_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s28_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) s28_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=16) s28_B s11_B s11_L (by decide +kernel)) (zN))))))))
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,1,2),(3,3,4)]),(3,[]),(4,[]),(2,[(1,1,2),(2,0,2)]),(5,[(1,1,2)]),(6,[(1,0,2)]),(0,[(0,2,3)]),(7,[]),(1,[(0,0,1)]),(2,[(1,1,2)]),(5,[(1,1,2),(0,3,4)]),(4,[(0,1,0)]),(0,[(0,2,1)]),(3,[(0,0,2)]),(0,[(0,3,1)]),(3,[(0,1,2)]),(5,[(1,1,2),(2,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(6,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[3,5,10,11,12,13,14,18,19,20,21],[0,1,2,4,6,7,8,9,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[8,32,1024,2048,4096,8192,16384,262144,524288,1048576,2097152]
def s28_QM:List Nat:=[1,2,4,16,64,128,256,512,32768,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 30 30 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[3,0,4,9,7,6,1,21,11,10,2,22,8,5,31,30],[29,19,20,33,34,35,23,24,32,12,13,14,15,16,17,18],[25,26,27,28,36,37,38,39]]
def s28_d_5:List (List Nat):=[[y5S,y3,y0,y2,y5,y0z],[yl,yv,y3,y0,y2,y0z]]
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=0) (nx:=[]) (dH s28_P 8 9 [6073483954]) s28_cfg (LN0 true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5:=t16 s28_d_5
theorem s28_n_5:2=s28_d_5.length:=rfl
def s28_d_6:List (List Nat):=[[yv,y3,y0,y2,y5,y0z],[y5T,y3,y0,y2,y5,y0z],[y3,y5U,y0,y2,y5,y0z],[yl,y3,y0,y2,y0z],[y1,yv,y3,y0,y2,y5,yp],[yl,y1,yv,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s28_l_6:LN true s28_T 6 s28_d_6:=lSF (nl:=2) (nx:=s28_x_5) (dH s28_P 137 38 [0x55aa200214b134411434b4a5e0ab1b3b1933455420021661aa8bebf833a33a44c033c1334a4a54e15200216615545545545c233c3330e51e0060e06b3b2c4b20,0xe13b23b20e13e1020e222002b62020b30231b7]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6:=t16 s28_d_6
theorem s28_n_6:6=s28_d_6.length:=rfl
def s28_d_7:List (List Nat):=[[y3,y0,y2,y5,y0z],[y1,yv,y3,y0,y2,y5],[y1,yK,y3,y0,y2,y5],[y0e,y1,y3,y0,y2,y5],[y0C,y1,y3,y0,y2,y5],[y1,y3,ye,y0,y2,y5],[yo,y1,y3,y0,y2,y5],[yH,y1,y3,y0,y2,y5],[y1,y3,y0,y2,y5,yp],[yl,y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s28_l_7:LN true s28_T 7 s28_d_7:=lSF (nl:=6) (nx:=s28_x_6) (dH s28_P 527 3 [0xb455820021e1b333820021e1bd5351e1b812020116469e0649944945549e1b19b499b15e048842704072417343b11585b055487474b147445454545b1b9bab12,0x62bb2622b088b07bbbb7200202e10e12e052e072e0012e1017878080e02202202200720220e360bc0e060020e050e070e110e21b088b07bcbc70e778780e280e,0x570e9363e261e03e053537220e1221313e520021e3787820e121e031e020021e131e27447262c526224554200202e102e08272245542200720220e12e0012e10,0x1050e0220220e360c60e060e080e070020e110e21744745540e74554070ea50e846334336434843471e0220e1221513443455420021e3455420021e13120e121,0xe051e43e50e11e3060e0602b9b6c7b60e11e1020e220e11e1020e221e101e40060e0206020e020e020e02001e1013e50e11131b81e1bab7c8b70e11e10e11e40,480]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7:=t16 s28_d_7
theorem s28_n_7:10=s28_d_7.length:=rfl
def s28_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s28_l_8:LN true s28_T 8 s28_d_8:=lSF (nl:=10) (nx:=s28_x_7) (dH s28_P 32 52 [0x6e916b4661b3b0b5b0bdb0b8b01b0b91bab5c9b51b5ca11cbcc1]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 9:=lSr s28_B s28_l_8 (by decide +kernel)

def s29_T:=0x6a6a6a6a6a6a6a6a
def s29_R:List Nat:=[0,1,2]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[]
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zN
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,8,32,64]
def s29_QM:List Nat:=[1,4,16,128]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 0 0 15 4 4 16 4369 65535 s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0,1,2,3,4]]
def s29_d_1:List (List Nat):=[[y1,yv]]
set_option maxHeartbeats 0 in
theorem s29_l_1:LN true s29_T 1 s29_d_1:=lSF (nl:=0) (nx:=[]) (dH s29_P 0 0 []) s29_cfg (LN0 true s29_T 0) rfl rfl (by decide +kernel)
def s29_x_1:=t16 s29_d_1
theorem s29_n_1:1=s29_d_1.length:=rfl
def s29_d_2:List (List Nat):=[[y1,yv,y3],[y1,yv,y0],[y1,yv],[y00,y1,y3],[yy,y1,y0]]
set_option maxHeartbeats 0 in
theorem s29_l_2:LN true s29_T 2 s29_d_2:=lSF (nl:=1) (nx:=s29_x_1) (dH s29_P 2 2 [0]) s29_cfg s29_l_1 s29_n_1 rfl (by decide +kernel)
def s29_x_2:=t16 s29_d_2
theorem s29_n_2:5=s29_d_2.length:=rfl
def s29_d_3:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s29_l_3:LN true s29_T 3 s29_d_3:=lSF (nl:=5) (nx:=s29_x_2) (dH s29_P 5 5 [4660]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 4:=lSr s29_B s29_l_3 (by decide +kernel)

def s30_T:=0x1818181818181818
def s30_R:List Nat:=[0,1,2]
def s30_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[]
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zN
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[8,16]
def s30_QM:List Nat:=[1,2,4,32,64,128]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 0 0 63 2 6 64 65 4095 s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s30_d_2:List (List Nat):=[[y0u,y0l,y0],[y1,y3,y0m],[y1,y3,y0W],[y1,y3,y36],[y1,y2x,y3],[y1,y22,y0],[y0Y,y1,y0],[y1,y37,y0],[y5V,y1,y0],[yQ,y08,y3],[y3,y2y,y0],[y0R,y3,y0],[y1R,y3,y0],[y5W,y3,y0],[y00,yy,y1]]
set_option maxHeartbeats 0 in
theorem s30_l_2:LN true s30_T 2 s30_d_2:=lSF (nl:=0) (nx:=[]) (dH s30_P 0 0 []) s30_cfg (LN0 true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2:=t16 s30_d_2
theorem s30_n_2:15=s30_d_2.length:=rfl
def s30_d_3:List (List Nat):=[[y0u,y1,y3,y0],[y1,y3,y0l,y0],[yi,y1,y3,y0],[y09,y1,y3,y0],[yf,y1,y3,y0],[y1,y3,y0,y0n],[yQ,y1,y3,y0],[y08,y1,y3,y0],[y1,yv,y3,y0],[y1,y3,y0,yu],[y00,y1,y3,y0],[yy,y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s30_l_3:LN true s30_T 3 s30_d_3:=lSF (nl:=15) (nx:=s30_x_2) (dH s30_P 18 23 [0x2345678911ab0b2b3b1b1]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3:=t16 s30_d_3
theorem s30_n_3:12=s30_d_3.length:=rfl
def s30_d_4:List (List Nat):=[[y1,y3,y0]]
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=12) (nx:=s30_x_3) (dH s30_P 12 13 [38780996754096]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 5:=lSr s30_B s30_l_4 (by decide +kernel)

def s31_T:=0x6ea06ea06ea06ea
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false),(42405,4,[1,0,3],false),(3855,4,[0,1,3],false),(43605,5,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s31_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=8) s31_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s31_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s31_B s29_B s29_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s31_B s30_B s30_L (by decide +kernel)) (zN))))))
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,1)]),(2,[]),(2,[(2,1,2)]),(3,[]),(4,[]),(5,[]),(1,[]),(2,[(1,0,2)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(4,[(0,1,2)])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[1,3,5,6,7,9,10],[0,2,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[2,8,32,64,128,512,1024]
def s31_QM:List Nat:=[1,4,16,256,2048,4096,8192,16384,32768]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 12 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0,2,1,5,6,7,13,3,4,14,15,19,12,16,17,21],[11,8,18,20,9,10,22,23]]
def s31_d_4:List (List Nat):=[[y1,y3,y0,y36,y2],[y5X,y1,y3,y0,y2],[y00,y09,y1,y0,y2],[y09,y1,yK,y0,y2],[y1,y37,y3,y0,y2],[y05,y1,y3,y0n,y2],[y1,y5Y,y3,y0,y2],[y5Z,y1,y3,y0,y2],[y1,y3,y0,y60,y2],[y00,y05,y1,y3,y2],[y1,y3,y0,y61,y2],[y1,y62,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=0) (nx:=[]) (dH s31_P 11 12 [0xe0200127212]) s31_cfg (LN0 true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4:=t16 s31_d_4
theorem s31_n_4:12=s31_d_4.length:=rfl
def s31_d_5:List (List Nat):=[[y09,y1,y3,y0,y2],[y1,y3,y0,y0n,y2],[y00,y1,y3,y0,y2],[y1,yK,y3,y0,y2],[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s31_l_5:LN true s31_T 5 s31_d_5:=lSF (nl:=12) (nx:=s31_x_4) (dH s31_P 107 1 [0x20e08b1634114020059a520e1808b6022b2262003b341140b7603322b011b8593b93223773b404045aba1e03bbb0322b552112b510440b022bc1131b333b431e,0]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5:=t16 s31_d_5
theorem s31_n_5:5=s31_d_5.length:=rfl
def s31_d_6:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s31_l_6:LN true s31_T 6 s31_d_6:=lSF (nl:=5) (nx:=s31_x_5) (dH s31_P 24 26 [0x50b1060301043593a115311b2]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 7:=lSr s31_B s31_l_6 (by decide +kernel)

def s32_T:=0x6eeee0006eeee0
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(84215045,4,[1,3,4],false),(1145324612,4,[2,3,4],false),(4042260480,4,[0,1,3],false),(16711935,7,[0,1,2,4],false),(572662306,4,[2,3,4],false),(2290649224,4,[2,3,4],false),(2863311530,6,[2,1,3,4],false),(3435973836,6,[2,0,3,4],false),(2779096485,7,[0,1,3,4],false),(3284386755,7,[1,0,3,4],false),(4042264335,7,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=0) s32_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s32_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=20) s32_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s32_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=1) s32_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=3) s32_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) s32_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=2) s32_B s14_B s14_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s32_B s31_B s31_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s32_B s31_B s31_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s32_B s20_B s20_L (by decide +kernel)) (zN)))))))))))
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,2),(3,4,3)]),(1,[(1,0,2)]),(3,[(0,0,2),(1,2,3)]),(3,[(0,1,2),(3,4,3)]),(4,[]),(3,[(0,1,2),(1,2,3)]),(3,[(0,0,1)]),(5,[]),(6,[]),(3,[(0,0,2)]),(3,[(0,0,3)]),(7,[]),(3,[(2,0,3)]),(3,[(0,1,2)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(3,[(0,2,3)]),(6,[(1,0,3)]),(3,[(1,2,3)]),(8,[]),(9,[]),(10,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,18,19,21,22],[0,1,2,3,4,8,12,16,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304]
def s32_QM:List Nat:=[1,2,4,8,16,256,4096,65536,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 26 26 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0,2,1,8,3,12,15,18,10,6,7,14,20,22,4,5],[13,27,17,30,21,9,26,28,29,31,19,25,11,16,23,24],[32,33,34]]
def s32_d_6:List (List Nat):=[[y63,y1,y3,y0,y2,y5],[yf,y1,y3,y2,y5,y0X],[y1,y64,y0,y2,y5],[y32,y1,y3,y0,y2,y5],[y1,yv,y3,y2,y5,y0X],[y65,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s32_l_6:LN true s32_T 6 s32_d_6:=lSF (nl:=0) (nx:=[]) (dH s32_P 94 123 [0xe12e1010e24b3b340020e010010e2b4900101b40e0b41190ef402e50010e41e10e11221010e24aa40e13110010e61ba00101221ba0ef402e50010e41e1]) s32_cfg (LN0 true s32_T 5) rfl rfl (by decide +kernel)
def s32_x_6:=t16 s32_d_6
theorem s32_n_6:6=s32_d_6.length:=rfl
def s32_d_7:List (List Nat):=[[y0u,y1,y3,y0,y2,y5],[yf,y1,y3,y0,y2,y5],[yE,y1,y3,y0,y2,y5],[yh,y1,y3,y0,y2,y5],[y1,yv,y3,y0,y2,y5],[y1,y01,y3,y0,y2,y5],[y0C,y1,y3,y0,y2,y5],[y1,y3,y0b,y0,y2,y5],[y1,y3,y0,y2,y5,y0X]]
set_option maxHeartbeats 0 in
theorem s32_l_7:LN true s32_T 7 s32_d_7:=lSF (nl:=6) (nx:=s32_x_6) (dH s32_P 396 126 [0xe220e880e040e010e0c100250ef202e50080e48e10e320e020e3b50e040e010e0bb0020ef40202e500b50e2b60e0b311b50e320e020e8b00e040030020ea10e,0x52e700b00e4b011b00e4260e12bc0e8c20e040010e750e610e12e70010e41e10efc010e3b70e040e010e0bd020e2a232321200b70e2b80e0a11b720332033223,0x223212323232212231e0301e13034373e042e032123232e01e022717e01e2711720113511210be113101e201e0bf1e042e512123232212211212326332112e11,0xe2bf1e60ef902010e3b1e11e10e310e010010010e210e11e10b90b90b600100b9090101001100130b81e009b2b291e23121e020110b21001001e741e2b20e0]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7:=t16 s32_d_7
theorem s32_n_7:9=s32_d_7.length:=rfl
def s32_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s32_l_8:LN true s32_T 8 s32_d_8:=lSF (nl:=9) (nx:=s32_x_7) (dH s32_P 32 49 [0xbb565b65c354e1bc5bd5b86c464e1be6c564e3c6c7c0c04e1]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 9:=lSr s32_B s32_l_8 (by decide +kernel)

def s33_T:=0xaec0aec0aec0aec
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=1) s33_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s33_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s33_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s33_B s10_B s10_L (by decide +kernel)) (zN))))
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[4,8,32,64,128,512,2048]
def s33_QM:List Nat:=[1,2,16,256,1024,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 6 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[2,0,4,6,5,1,3,7,8]]
def s33_d_3:List (List Nat):=[[y0S,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s33_l_3:LN true s33_T 3 s33_d_3:=lSF (nl:=0) (nx:=[]) (dH s33_P 0 0 []) s33_cfg (LN0 true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3:=t16 s33_d_3
theorem s33_n_3:1=s33_d_3.length:=rfl
def s33_d_4:List (List Nat):=[[y1,y0,y2,y9],[y1,y3,y0,y2,yx],[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s33_l_4:LN true s33_T 4 s33_d_4:=lSF (nl:=1) (nx:=s33_x_3) (dH s33_P 8 8 [290468192]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4:=t16 s33_d_4
theorem s33_n_4:3=s33_d_4.length:=rfl
def s33_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s33_l_5:LN true s33_T 5 s33_d_5:=lSF (nl:=3) (nx:=s33_x_4) (dH s33_P 23 25 [0x10122122121210e330e04748]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 6:=lSr s33_B s33_l_5 (by decide +kernel)

def s34_T:=0x8b008b008b008b0
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(43690,4,[1,2,3],false),(43605,5,[0,1,2],false),(52428,4,[0,2,3],false),(52275,4,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=1) s34_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s34_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=2) s34_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s34_B s0_B s0_L (by decide +kernel)) (zN))))
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,0,2)]),(2,[]),(3,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[16,32,128,2048]
def s34_QM:List Nat:=[1,2,4,8,64,256,512,1024,4096,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 4 4 4095 4 12 4096 68736258049 0xffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[0,2,5,1,4,3,6,7]]
def s34_d_3:List (List Nat):=[[y1T,y1,y0,y2],[yo,y05,y1,y3]]
set_option maxHeartbeats 0 in
theorem s34_l_3:LN true s34_T 3 s34_d_3:=lSF (nl:=0) (nx:=[]) (dH s34_P 0 0 []) s34_cfg (LN0 true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3:=t16 s34_d_3
theorem s34_n_3:2=s34_d_3.length:=rfl
def s34_d_4:List (List Nat):=[[y1,y3,ye,y0,y2],[y1,y3,y0,y2,yx],[yo,y1,y3,y0,y2],[y05,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s34_l_4:LN true s34_T 4 s34_d_4:=lSF (nl:=2) (nx:=s34_x_3) (dH s34_P 10 10 [13223612706]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4:=t16 s34_d_4
theorem s34_n_4:4=s34_d_4.length:=rfl
def s34_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s34_l_5:LN true s34_T 5 s34_d_5:=lSF (nl:=4) (nx:=s34_x_4) (dH s34_P 10 12 [1162088890983]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 6:=lSr s34_B s34_l_5 (by decide +kernel)

def s35_T:=0xa8dda000a8dda0
def s35_R:List Nat:=[0,1,2,3,4]
def s35_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[(13107,4,[2,3,0],false),(808464432,4,[0,4,3],false),(2863311530,6,[1,2,4,3],false),(61680,4,[1,0,3],false),(2290649224,4,[2,3,4],false),(252645135,6,[1,0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zC (mS (w:=0) s35_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) s35_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=1) s35_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=4) s35_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=3) s35_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s35_B s34_B s34_L (by decide +kernel)) (zN))))))
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(1,0,1)]),(1,[]),(2,[(1,1,3)]),(2,[(2,1,3)]),(3,[]),(2,[(1,3,2)]),(4,[]),(5,[(1,2,3)]),(2,[(2,3,2)]),(5,[(2,2,3)]),(2,[]),(5,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[5,7,8,10,11,12,14,15,19,21,23],[0,1,2,3,4,6,9,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[32,128,256,1024,2048,4096,16384,32768,524288,2097152,8388608]
def s35_QM:List Nat:=[1,2,4,8,16,64,512,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 13 13 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[[0,2,3,1,5,9,11,6,8,14,7,13,10,4,12,15]]
def s35_d_5:List (List Nat):=[[y0o,y1,y0,y2,y5,yp],[yl,y1,y3,y0,y2,yp]]
set_option maxHeartbeats 0 in
theorem s35_l_5:LN true s35_T 5 s35_d_5:=lSF (nl:=0) (nx:=[]) (dH s35_P 2 3 [224]) s35_cfg (LN0 true s35_T 4) rfl rfl (by decide +kernel)
def s35_x_5:=t16 s35_d_5
theorem s35_n_5:2=s35_d_5.length:=rfl
def s35_d_6:List (List Nat):=[[y1,y3,y2,yx,y5],[y1,y3,y0,y2,y5,yp],[yl,y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s35_l_6:LN true s35_T 6 s35_d_6:=lSF (nl:=2) (nx:=s35_x_5) (dH s35_P 96 109 [0x31e0232e1121e13223313131313e11b213443311307747e02720e3b0a4841410090e1952250e1441e0b148009005545505004b1400900]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6:=t16 s35_d_6
theorem s35_n_6:3=s35_d_6.length:=rfl
def s35_d_7:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s35_l_7:LN true s35_T 7 s35_d_7:=lSF (nl:=3) (nx:=s35_x_6) (dH s35_P 44 48 [0x62a608611626262026001010a0a0e181b08b31014009b40]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 8:=lSr s35_B s35_l_7 (by decide +kernel)

def s36_T:=0x24a024a024a024a
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[(52428,4,[0,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,3,1],false),(255,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=zC (mS (w:=2) s36_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s36_B s30_B s30_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s36_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s36_B s0_B s0_L (by decide +kernel)) (zN))))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,1,2)]),(2,[]),(1,[(2,1,2)]),(3,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[2,8,64,512]
def s36_QM:List Nat:=[1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 6 6 4095 4 12 4096 68736258049 0xffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[0,1,5,7,6,2,3,4,8,9]]
def s36_d_3:List (List Nat):=[[y0Y,y1,y0,y2],[yQ,y08,y3,y2]]
set_option maxHeartbeats 0 in
theorem s36_l_3:LN true s36_T 3 s36_d_3:=lSF (nl:=0) (nx:=[]) (dH s36_P 0 0 []) s36_cfg (LN0 true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3:=t16 s36_d_3
theorem s36_n_3:2=s36_d_3.length:=rfl
def s36_d_4:List (List Nat):=[[yf,y1,y3,y0,y2],[y1,y3,y0,y0n,y2],[yQ,y1,y3,y0,y2],[y08,y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s36_l_4:LN true s36_T 4 s36_d_4:=lSF (nl:=2) (nx:=s36_x_3) (dH s36_P 10 10 [17538488115]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4:=t16 s36_d_4
theorem s36_n_4:4=s36_d_4.length:=rfl
def s36_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s36_l_5:LN true s36_T 5 s36_d_5:=lSF (nl:=4) (nx:=s36_x_4) (dH s36_P 12 16 [0xe143891e10e72e1]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 6:=lSr s36_B s36_l_5 (by decide +kernel)

def s37_T:=0x28cc28cc28cc28cc
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:List SD:=[(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(61680,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=zC (mS (w:=1) s37_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=8) s37_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s37_B s0_B s0_L (by decide +kernel)) (zN)))
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[4,8,64,128,2048,8192]
def s37_QM:List Nat:=[1,2,16,32,256,512,1024,4096,16384,32768]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[0,1,2]]
def s37_d_5:List (List Nat):=[[y1,y3,y0,y2]]
set_option maxHeartbeats 0 in
theorem s37_l_5:LN true s37_T 5 s37_d_5:=lSF (nl:=0) (nx:=[]) (dH s37_P 9 13 [0xe810e12e11e7]) s37_cfg (LN0 true s37_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 6:=lSr s37_B s37_l_5 (by decide +kernel)

def s38_T:=0x2cbc8c002cbc8c
def s38_R:List Nat:=[0,1,2,3,4]
def s38_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:List SD:=[(2863311530,7,[1,2,3,4],false),(4042322160,7,[0,3,1,4],false),(3425946675,6,[0,2,1,4],false),(65280,4,[0,1,2],false),(572662306,4,[2,3,4],false),(1431655765,6,[1,3,2,4],false),(16711680,4,[0,1,2],false),(16711935,6,[0,1,4,2],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=zC (mS (w:=1) s38_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=4) s38_B s12_B s12_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s38_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=8) s38_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=1) s38_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s38_B s36_B s36_L (by decide +kernel)) (zC (mS (w:=16) s38_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s38_B s37_B s37_L (by decide +kernel)) (zN))))))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,3),(1,4,2)]),(1,[(2,2,3),(1,4,1)]),(2,[]),(3,[]),(0,[(1,2,3),(3,0,4)]),(1,[(1,1,3),(3,2,4)]),(0,[(1,0,2)]),(1,[(1,2,1)]),(4,[]),(1,[(2,2,1)]),(5,[]),(1,[(0,2,3)]),(0,[(1,0,3)]),(1,[(1,2,3)]),(6,[]),(1,[(2,2,3)]),(7,[]),(1,[(3,2,3)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(0,[(3,2,3)]),(1,[(3,1,3)]),(1,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[2,3,7,10,11,12,13,15,18,19,21],[0,1,4,5,6,8,9,14,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[4,8,128,1024,2048,4096,8192,32768,262144,524288,2097152]
def s38_QM:List Nat:=[1,2,16,32,64,256,512,16384,65536,131072,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 23 23 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[3,8,2,0,1,6,7,10,13,14,12,20,4,17,22,5],[16,21,18,19,9,11,15,23,24,25,26,27,28,29,30]]
def s38_d_6:List (List Nat):=[[y1,y3,y0,y66,y5],[y0o,y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s38_l_6:LN true s38_T 6 s38_d_6:=lSF (nl:=0) (nx:=[]) (dH s38_P 39 52 [0x3e243e94e12e100304e50e1b133b100b444b420020220b4b10e3]) s38_cfg (LN0 true s38_T 5) rfl rfl (by decide +kernel)
def s38_x_6:=t16 s38_d_6
theorem s38_n_6:2=s38_d_6.length:=rfl
def s38_d_7:List (List Nat):=[[y1,y3,y0,y2,y9,y5],[y0e,y1,y3,y0,y2,y5],[y1,y01,y3,y0,y2,y5],[y1,y3,y0,y2,y5,y6],[y0C,y1,y3,y0,y2,y5],[ym,y1,y3,y0,y2,y5],[y1,y3,y0,y2,y5,yp],[yj,y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s38_l_7:LN true s38_T 7 s38_d_7:=lSF (nl:=2) (nx:=s38_x_6) (dH s38_P 376 98 [0x5e265e10e25030e030e16e10102e40e8606040e040e12e00eb2e0323212212e04242b92202e002e001e2b91e10e51e12e40e4b90ec3050107031e2ba1e10e710,0xe04040ba0e220e21e10e210eaba0e21e1a81a1aa00101a0a79713a713a5181810e19010110e2800808808e048e040e1990092001e23e1110e0114e11bb11010b,0xc02119b511a13131bb343113030313144110e11001101094040bb49940e43030700a0e04040b2020e61e1b2b21b21b20e51b21b20e610eab7b1b7b1b7b8b1b4b,0x1b70e67030e03b8b4b4b80e610e020bd0e6b8040e040ed3030702090e010e0404090e3b0e2b6b0e10e5b6e10e290e290ec]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_x_7:=t16 s38_d_7
theorem s38_n_7:8=s38_d_7.length:=rfl
def s38_d_8:List (List Nat):=[[y1,y3,y0,y2,y5]]
set_option maxHeartbeats 0 in
theorem s38_l_8:LN true s38_T 8 s38_d_8:=lSF (nl:=8) (nx:=s38_x_7) (dH s38_P 42 62 [0x75757b3565b375757575b366b3b5bcbdb5bebfc0c1b56b36b36b36b5c2b5c3]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 9:=lSr s38_B s38_l_8 (by decide +kernel)

def stop_T:=0x3af228c30f020c0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,4,20),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,9,[0,4,5,1,3],false),(0x2222222222222222,7,[2,5,3,4],false),(365072220245,4,[1,2,5],false),(0xa0a00000a0a,4,[5,1,3],false),(0x5500000055000000,4,[2,5,1],false),(0x2200220022002200,4,[2,5,4],false),(43690,4,[2,1,3],false),(0x3030303000000000,4,[0,3,4],false),(0x4444000044440000,4,[2,5,3],false),(0x3300330033003300,6,[0,4,2,5],false),(0xffff0000ffff,9,[0,2,5,1,3],false),(4785147619639313,4,[4,2,5],false),(0xffffffff00000000,9,[0,4,2,1,3],false),(2694881440,4,[4,1,3],false),(0xaa000000aa000000,4,[2,5,1],false),(0xffff0000ffff0000,7,[0,2,5,1,3],false),(0xf0f00000000,4,[0,1,3],false),(0x3000300030003000,3,[0,4,5],false),(0x3300330000000000,3,[0,4,2],false),(0xa0a0a0a000000000,4,[1,4,3],false),(0xf0f00000f0f00000,4,[3,5,1,0],true),(0xf0f000000000,4,[0,1,3],false),(0xcc000000cc0000,4,[0,2,5],false),(0x505050500000000,3,[4,1,3],false),(0x3333333333333333,9,[0,4,3,2,5],false),(0xffff000000000000,4,[3,2,1,0],true),(0xff0000ffff0000ff,9,[0,2,5,1,3],false),(0x5555555555555555,7,[4,2,5,1,3],false),(0xa0a0a0a0a0a0a0a0,6,[4,5,1,3],false),(61680,4,[0,1,3],false),(0xaa55aa55aa55aa55,9,[4,2,5,0,1],false),(0xaaaaaaaaaaaaaaaa,9,[2,5,4,1,3],false),(0xc3c3c3c3c3c3c3c3,8,[5,0,4,1,3],false),(0x1100110011001100,4,[4,2,5],false),(0xaaaaaaaa00000000,6,[4,2,1,3],false),(876173328588,4,[0,2,5],false),(0xf0f00000f0f0,6,[0,5,1,3],false),(0xffff00000000,6,[0,2,1,3],false),(0xa0a0a0a00000000,4,[4,1,3],false),(0xf0f00f0ff0f00f0f,9,[0,2,5,1,3],false),(0xffff00000000ffff,9,[0,4,2,1,3],false),(0xcccccccc33333333,8,[2,0,4,1,3],false),(0x3030303030303030,6,[0,4,3,5],false),(0x3333333300000000,6,[0,4,3,2],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=4) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=1) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=24) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=9) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=36) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=18) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=8) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=32) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=5) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=25) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=16) stop_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=32) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=12) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=40) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=37) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=20) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=36) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=18) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=32) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=48) stop_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=3) (dst:=4) stop_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=0) stop_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=5) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=4) stop_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=1) stop_B s32_B s32_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) stop_B s35_B s35_L (by decide +kernel)) (zC (mS (w:=8) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=33) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=2) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=4) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=32) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=33) stop_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) stop_B s38_B s38_L (by decide +kernel)) (zC (mEq (src:=4) (dst:=5) stop_B s38_B s38_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=5) stop_B s35_B s35_L (by decide +kernel)) (zC (mS (w:=4) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=32) stop_B s4_B s4_L (by decide +kernel)) (zN))))))))))))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,4),(1,3,1),(2,0,6),(3,5,2),(3,8,6)]),(1,[(0,0,1),(3,4,3),(2,2,5)]),(0,[(2,0,4),(1,3,1),(2,0,6),(3,2,6),(1,5,8)]),(2,[]),(0,[(1,3,1),(1,3,2),(0,6,4)]),(0,[(1,3,1),(1,3,2),(0,6,4),(3,7,5),(2,4,5)]),(0,[(1,3,1),(1,3,2),(0,6,4),(1,4,5),(0,0,8)]),(3,[]),(0,[(1,3,1),(0,4,5),(2,0,6),(1,7,3),(0,8,4)]),(0,[(1,3,1),(0,4,5),(2,0,6),(3,7,2),(3,8,5)]),(0,[(1,3,1),(0,4,5),(2,0,6)]),(0,[(0,0,4),(1,3,1),(3,5,6),(0,6,2)]),(4,[]),(5,[]),(1,[(0,0,1),(3,4,3)]),(0,[(0,0,4),(1,3,1),(0,0,6),(3,2,6)]),(0,[(2,0,4),(1,5,3),(1,3,1),(0,7,2)]),(0,[(2,0,4),(1,5,3),(1,3,1),(3,2,7)]),(0,[(2,0,4),(1,5,3),(1,3,1),(0,4,7)]),(0,[(2,0,4),(3,5,2),(1,3,1),(2,0,7)]),(0,[(2,0,4),(3,5,2),(1,3,1),(3,6,7)]),(6,[]),(0,[(2,0,4),(2,0,1),(1,6,3),(1,3,1),(0,7,4)]),(0,[(2,0,4),(1,3,1),(2,0,6),(3,2,6)]),(0,[(2,0,4),(1,3,1),(0,6,2),(1,5,7)]),(0,[(2,0,4),(1,3,1),(3,2,6),(1,5,7)]),(0,[(2,0,1),(3,5,2),(3,3,4),(1,3,1)]),(0,[(3,3,4),(2,5,1),(3,6,2),(1,3,1)]),(0,[(3,3,4),(1,3,1),(0,4,6)]),(0,[(3,3,4),(1,3,1),(3,4,6),(0,6,2)]),(0,[(3,3,4),(1,3,1),(3,2,6),(3,4,6)]),(0,[(3,3,4),(1,3,1),(2,4,1),(3,7,2)]),(0,[(3,3,4),(1,3,1),(0,0,6),(3,2,6)]),(0,[(3,3,4),(1,3,1),(2,0,6),(3,7,2)]),(0,[(3,3,4),(1,3,1),(2,0,6),(3,7,4)]),(0,[(3,3,4),(1,3,1),(2,0,6),(3,2,6)]),(0,[(3,3,4),(1,3,1),(0,6,2),(1,5,7)]),(0,[(3,3,4),(1,3,1),(0,6,2),(2,5,7)]),(0,[(3,3,4),(1,3,1),(0,4,6),(0,6,2)]),(7,[]),(0,[(3,3,4),(1,3,1),(3,6,2),(3,7,4)]),(0,[(3,3,4),(1,3,1),(3,2,6),(0,4,6)]),(0,[(3,3,4),(1,3,1),(0,4,6),(2,0,7)]),(0,[(3,3,4),(1,3,1),(0,4,6),(1,0,7)]),(0,[(1,3,1),(3,2,5),(0,4,5),(2,0,7)]),(0,[(1,3,1),(1,5,4),(0,0,6),(0,5,2)]),(0,[(1,3,1),(1,5,4),(3,3,6),(0,5,2)]),(0,[(1,3,1),(0,5,2),(1,3,6),(1,6,4)]),(0,[(1,3,1),(0,5,2),(1,3,6),(0,7,4)]),(0,[(1,3,1),(0,5,2),(1,4,6),(0,0,7)]),(0,[(1,3,1),(0,5,2),(1,4,6),(3,3,7)]),(0,[(1,3,1),(0,4,5),(2,0,6),(0,5,2)]),(8,[]),(0,[(1,3,1),(1,3,2),(2,2,4),(3,7,5)]),(9,[(0,2,3)]),(0,[(1,3,1),(1,3,2),(0,2,5),(0,6,4)]),(0,[(1,3,1),(1,3,2),(0,6,4),(3,7,5)]),(10,[(0,1,2),(3,4,3)]),(0,[(1,3,1),(1,3,2),(0,6,4),(1,4,5)]),(0,[(1,3,1),(1,3,2),(0,6,4),(2,4,5)]),(10,[(3,3,4),(0,1,2),(3,4,3)]),(0,[(1,3,1),(1,3,2),(0,4,5),(2,0,7)]),(0,[(1,3,1),(1,3,2),(1,4,5),(0,0,7)]),(0,[(1,3,1),(1,3,2),(3,4,5),(3,7,6)]),(0,[(1,3,1),(3,4,2),(3,6,5),(2,0,7)]),(11,[]),(0,[(1,3,1),(0,4,5),(2,0,6),(1,7,3)]),(0,[(1,3,1),(0,4,5),(2,0,6),(1,7,2)]),(0,[(1,3,1),(0,4,5),(2,0,6),(3,7,2)]),(12,[(1,3,1),(0,4,5),(2,0,6),(1,7,3),(0,8,4)]),(12,[(1,3,1),(0,4,5),(2,0,6),(3,7,2)]),(12,[(2,0,3),(2,0,4),(3,6,2)]),(9,[(3,2,3)]),(9,[(2,2,3)]),(0,[(2,0,3),(2,4,1),(1,6,3)]),(0,[(3,0,2),(0,0,4),(1,6,3)]),(1,[(3,0,1)]),(0,[(3,0,2),(0,0,4),(1,3,1)]),(0,[(3,0,2),(3,3,4),(1,3,1)]),(12,[(0,0,2),(1,3,1),(0,5,6)]),(0,[(3,0,2),(1,3,1),(3,5,6)]),(0,[(3,0,2),(1,3,1),(2,0,6)]),(0,[(3,0,2),(1,3,1),(0,6,2)]),(1,[(0,0,3),(0,3,1)]),(13,[(1,1,0)]),(12,[(1,3,1),(0,2,5)]),(0,[(1,3,1)]),(12,[(0,0,2),(1,3,1),(0,2,6)]),(12,[(0,0,4),(1,5,3),(3,0,2)]),(0,[(0,0,4),(1,5,3),(3,3,4)]),(12,[(0,0,2),(0,0,4),(1,6,3)]),(14,[]),(15,[(0,1,2)]),(0,[(0,0,4),(1,5,1),(3,3,6)]),(1,[(3,1,0)]),(12,[(0,0,4),(3,0,2),(1,3,1)]),(0,[(0,0,4),(3,3,4),(1,3,1)]),(0,[(0,0,4),(1,3,1),(3,5,6)]),(0,[(0,0,4),(1,3,1),(0,4,6)]),(7,[(0,0,1)]),(0,[(0,0,4),(1,3,1),(3,4,6)]),(0,[(0,0,4),(1,3,1),(0,5,6)]),(12,[(0,0,4),(1,3,1),(3,5,6),(0,2,6)]),(1,[(0,0,1)]),(0,[(0,0,4),(1,3,1),(0,0,6)]),(1,[(0,0,3),(0,4,1)]),(12,[(0,0,4),(1,3,1),(0,2,6)]),(15,[(3,1,2)]),(1,[(0,0,3),(3,4,1)]),(12,[(0,0,2),(0,0,4),(1,3,1)]),(0,[(0,0,4),(1,3,1),(3,2,6)]),(15,[(2,1,2)]),(1,[(0,3,1),(2,0,4)]),(0,[(2,0,4),(1,5,3),(1,3,1)]),(12,[(2,0,4),(1,5,3),(1,3,1)]),(12,[(2,0,4),(1,5,3),(1,3,1),(0,2,7)]),(12,[(2,0,4),(1,5,3),(1,3,1),(0,4,7)]),(0,[(2,0,4),(2,0,1),(1,3,1)]),(0,[(2,0,4),(1,3,1),(0,5,6)]),(0,[(2,0,4),(1,3,1),(2,0,6)]),(12,[(2,0,4),(3,5,2),(1,3,1),(2,0,7)]),(0,[(2,0,4),(1,3,1),(3,5,6)]),(12,[(2,0,4),(3,5,2),(1,3,1),(3,6,7)]),(12,[(2,0,4),(3,5,2),(1,3,1)]),(16,[]),(17,[]),(0,[(2,0,4),(1,5,1),(3,3,6)]),(12,[(2,0,4),(2,0,1),(1,3,1)]),(18,[]),(0,[(2,0,4),(3,5,2),(1,3,1)]),(0,[(2,0,4),(2,0,1),(1,6,3),(1,3,1)]),(0,[(2,0,4),(2,0,1),(1,6,3),(0,7,4)]),(19,[]),(0,[(2,0,4),(1,3,1),(1,5,6)]),(0,[(2,0,4),(1,3,1),(0,4,6)]),(12,[(2,0,4),(1,3,1),(0,2,6),(1,5,7)]),(12,[(2,0,4),(1,3,1),(0,2,6)]),(0,[(2,0,4),(1,3,1),(3,2,6)]),(0,[(2,0,1),(1,5,3),(1,3,1),(0,6,4)]),(12,[(2,0,1),(3,5,2),(1,3,4)]),(0,[(2,0,1),(3,3,4),(1,3,1)]),(12,[(2,0,1),(3,5,2),(3,3,4),(1,3,1)]),(12,[(2,0,1),(3,5,2),(3,3,4)]),(12,[(2,0,1),(3,5,2),(1,3,1)]),(12,[(3,0,2),(3,3,4),(1,3,1)]),(12,[(3,0,2),(1,3,1),(2,0,6)]),(20,[]),(0,[(1,3,4),(3,3,4),(2,5,1)]),(12,[(1,3,4),(2,4,1),(3,6,2)]),(0,[(3,3,4),(0,5,0),(1,3,1)]),(0,[(3,3,4),(2,5,1),(1,6,3)]),(0,[(3,3,4),(2,5,1),(1,3,1)]),(12,[(3,3,4),(2,5,1),(3,6,2),(1,3,1)]),(12,[(3,3,4),(2,5,1),(3,6,2)]),(0,[(3,3,4),(1,3,1),(0,1,2)]),(12,[(3,3,4),(1,3,1),(0,2,6)]),(0,[(3,3,4),(1,3,1),(3,4,6)]),(12,[(3,3,4),(1,3,1),(0,2,6),(3,4,6)]),(10,[(3,3,4),(0,1,3),(3,4,3)]),(21,[]),(12,[(3,3,4),(1,3,1),(0,1,2)]),(12,[(3,3,4),(1,3,1),(2,2,1)]),(0,[(3,3,4),(1,3,1),(3,2,6)]),(0,[(3,3,4),(1,3,1),(2,4,1)]),(12,[(3,3,4),(1,3,1),(2,4,1),(3,7,2)]),(10,[(3,3,4),(3,4,3),(0,3,2)]),(0,[(3,3,4),(1,3,1),(0,0,6)]),(0,[(3,3,4),(1,3,1),(2,0,6)]),(12,[(3,3,4),(1,3,1),(2,0,6),(3,7,2)]),(12,[(3,3,4),(1,3,1),(2,0,6),(3,7,4)]),(22,[]),(9,[(0,2,1)]),(0,[(3,3,4),(1,3,1),(0,6,2)]),(0,[(3,3,4),(1,3,1),(3,6,2)]),(12,[(3,3,4),(1,3,1),(0,4,6)]),(12,[(3,3,4),(1,3,1),(0,2,6),(0,4,6)]),(12,[(3,3,4),(0,5,2),(1,3,1)]),(19,[(1,0,1)]),(12,[(0,0,2),(3,3,4),(1,3,1)]),(12,[(3,3,4),(1,3,1),(0,2,4)]),(10,[(3,3,4),(0,1,2)]),(12,[(3,3,4),(1,3,1),(2,2,6)]),(12,[(3,3,4),(1,3,1),(0,4,6),(2,0,7)]),(12,[(3,3,4),(1,3,1),(0,4,6),(1,0,7)]),(9,[(0,1,3)]),(12,[(3,3,4),(0,5,2),(1,6,3)]),(12,[(3,3,4),(2,4,1),(3,6,2)]),(0,[(1,3,1),(0,0,5),(3,2,5)]),(0,[(1,3,1),(0,0,5),(3,6,4)]),(23,[]),(12,[(1,3,1),(0,2,5),(0,4,5)]),(12,[(1,3,1),(0,2,5),(3,4,5)]),(0,[(1,3,1),(3,2,5),(0,4,5)]),(0,[(1,3,1),(3,2,5),(3,4,5)]),(0,[(1,3,1),(1,4,1),(0,0,6)]),(0,[(1,3,1),(1,4,1),(3,3,6)]),(0,[(1,3,1),(2,4,1),(3,6,0)]),(12,[(1,3,1),(2,4,1),(1,6,3)]),(24,[(0,3,4),(2,2,1),(3,6,5)]),(12,[(1,3,1),(2,4,1),(3,6,2)]),(10,[(0,1,2),(0,4,3),(2,0,6)]),(0,[(1,3,1),(0,4,5),(1,0,6)]),(24,[(0,3,4),(0,2,1),(2,0,6)]),(24,[(2,2,1),(3,5,3),(3,6,4)]),(24,[(2,2,1),(3,5,4),(2,3,6)]),(10,[(0,4,3),(2,0,5),(0,3,2)]),(1,[(2,0,3),(3,4,1)]),(1,[(3,3,1),(3,4,0)]),(12,[(1,3,1),(0,0,5),(0,2,5)]),(12,[(1,3,1),(2,0,5),(3,6,2)]),(0,[(1,3,1),(2,0,5),(3,6,4)]),(12,[(0,0,2),(1,3,1),(2,0,6)]),(0,[(1,3,1),(2,0,5),(3,2,5)]),(25,[]),(12,[(1,3,1),(0,2,5),(1,6,4),(0,0,7)]),(12,[(1,3,1),(0,2,5),(1,6,4),(3,3,7)]),(12,[(1,3,1),(0,2,5),(3,6,4)]),(24,[(0,3,1),(0,5,4),(3,6,3)]),(24,[(0,3,1),(0,5,4),(3,5,4)]),(0,[(1,3,1),(0,5,2),(1,3,6)]),(12,[(1,3,1),(0,2,5),(1,6,4)]),(24,[(0,3,1),(3,5,4),(0,1,4)]),(12,[(1,3,1),(0,2,5),(0,4,5),(2,0,7)]),(24,[(0,3,1),(0,1,4),(2,3,6)]),(0,[(1,3,1),(1,3,2),(2,2,4)]),(24,[(0,3,4),(2,5,1)]),(0,[(1,3,1),(1,3,2),(0,2,5)]),(10,[(0,1,2),(0,4,3)]),(0,[(1,3,1),(1,3,2),(0,4,5)]),(0,[(1,3,1),(1,3,2),(1,4,5)]),(0,[(1,3,1),(1,3,2),(2,4,5)]),(0,[(1,3,1),(1,3,2),(3,4,5)]),(0,[(1,3,1),(0,4,2),(1,3,6)]),(12,[(1,3,1),(0,2,4),(3,6,5)]),(12,[(1,3,1),(2,2,4),(1,6,3)]),(12,[(1,3,1),(2,2,4),(3,6,5)]),(12,[(1,3,1),(2,2,5),(3,6,4)]),(0,[(1,3,1),(1,4,5),(0,0,6)]),(12,[(1,3,1),(1,4,5),(0,2,6)]),(0,[(1,3,1),(2,4,5),(3,6,0)]),(12,[(1,3,1),(2,4,5),(3,6,2)]),(0,[(1,3,1),(3,4,5),(3,6,0)]),(12,[(1,3,1),(0,4,5),(2,0,6),(1,7,3)]),(0,[(1,3,1),(1,4,5),(0,6,2)]),(12,[(1,3,1),(0,4,5),(2,0,6)]),(0,[(1,3,1),(0,5,2),(2,4,6)]),(0,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(1,4,1),(0,0,5),(1,6,3)]),(0,[(2,4,1),(3,5,0),(1,6,3)]),(1,[(3,0,2)]),(13,[]),(0,[(2,0,3),(0,5,4)]),(26,[(0,1,2)]),(0,[(2,0,3),(2,5,1)]),(1,[(3,1,2)]),(27,[]),(0,[(2,0,3),(3,0,2)]),(9,[]),(1,[(0,0,2)]),(1,[(0,2,1)]),(12,[(2,0,3),(2,0,4)]),(0,[(2,0,3),(2,0,4),(3,6,2)]),(12,[(2,0,3),(3,0,2)]),(0,[(2,0,3),(0,0,2)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,0,3),(2,4,1)]),(1,[(2,2,3)]),(12,[(2,0,3),(2,4,1),(1,6,3)]),(15,[]),(1,[]),(0,[(3,0,2),(0,0,4)]),(0,[(3,0,2),(1,3,4)]),(0,[(3,0,2),(3,3,4)]),(10,[(0,0,1),(3,5,2)]),(28,[(1,2,0)]),(12,[(0,0,2),(1,3,1)]),(0,[(0,0,4),(1,5,3)]),(29,[]),(0,[(0,0,4),(1,3,1)]),(28,[(3,2,0)]),(0,[(3,3,1)]),(0,[(3,3,4),(1,3,1)]),(0,[(1,3,1),(2,0,5)]),(1,[(0,0,3)]),(12,[(0,0,4),(1,5,3)]),(12,[(0,0,4),(1,5,3),(3,3,4)]),(30,[(1,3,0),(0,1,2)]),(0,[(0,0,4),(1,5,1)]),(12,[(0,0,4),(1,5,1),(3,3,6)]),(12,[(0,0,4),(3,0,2)]),(12,[(0,0,4),(1,3,1)]),(12,[(0,0,4),(3,3,1)]),(0,[(0,0,4),(1,3,4)]),(12,[(0,0,4),(3,3,4),(1,3,1)]),(0,[(0,0,4),(3,3,4)]),(10,[(0,0,4),(3,5,3)]),(12,[(0,0,4),(1,3,1),(3,5,6)]),(12,[(0,0,4),(1,3,1),(0,4,6)]),(12,[(0,0,4),(1,3,1),(3,4,6)]),(24,[(0,2,1),(2,0,5)]),(12,[(0,0,4),(1,3,1),(0,5,6)]),(12,[(0,0,4),(1,3,1),(0,0,6)]),(24,[(0,0,2),(0,1,4)]),(0,[(0,0,4),(1,3,1),(0,6,2)]),(12,[(0,0,2),(0,0,4)]),(0,[(0,0,4),(1,4,1)]),(0,[(0,0,4),(2,4,1)]),(10,[(2,0,4),(1,5,3)]),(0,[(2,0,4),(1,5,3)]),(0,[(2,0,4),(1,3,1)]),(30,[(0,1,2)]),(12,[(2,0,4),(3,5,2)]),(30,[(3,1,2)]),(12,[(2,0,4),(1,5,1),(3,3,6)]),(0,[(2,0,4),(1,5,1)]),(12,[(2,0,4),(1,3,1)]),(30,[(2,1,2)]),(0,[(2,0,4),(2,0,1),(1,6,3)]),(0,[(2,0,4),(2,0,1)]),(12,[(2,0,4),(1,3,1),(3,5,6)]),(12,[(2,0,4),(1,3,1),(0,4,6)]),(12,[(2,0,4),(1,3,1),(2,0,6)]),(24,[(2,0,2),(0,1,4)]),(0,[(2,0,4),(1,3,1),(0,6,2)]),(0,[(2,0,4),(3,3,1)]),(0,[(2,0,4),(1,5,2)]),(0,[(2,0,4),(2,4,1)]),(12,[(2,4,1)]),(0,[(2,0,1),(1,5,3),(1,3,1)]),(0,[(2,0,1),(1,5,3),(0,6,4)]),(31,[(0,2,0),(3,5,4)]),(32,[]),(12,[(2,0,1),(3,5,2)]),(10,[(3,0,4),(1,3,5)]),(0,[(2,0,1),(3,5,4),(1,3,6)]),(0,[(2,0,1),(3,5,4),(1,3,1)]),(12,[(2,0,1),(1,3,4)]),(0,[(2,0,1),(3,5,2),(1,3,4)]),(31,[(0,2,1),(3,3,4)]),(12,[(2,0,1),(3,3,4)]),(0,[(2,0,1),(3,5,2),(3,3,4)]),(31,[(0,2,1),(1,3,2)]),(24,[(2,0,1),(3,5,4)]),(12,[(2,0,1),(1,3,1)]),(0,[(2,0,1),(3,5,2),(1,3,1)]),(31,[(0,2,1),(1,3,5)]),(31,[(0,2,1),(2,4,5)]),(12,[(2,0,1),(3,3,4),(1,3,1)]),(0,[(2,0,1),(1,5,2)]),(33,[]),(12,[(3,0,2),(1,3,4)]),(12,[(3,0,2),(3,3,4)]),(10,[(0,0,2),(3,5,1)]),(34,[(1,2,0)]),(0,[(0,0,2),(1,3,1)]),(12,[(3,3,4),(1,3,1)]),(12,[(1,3,1),(2,0,5)]),(31,[(1,3,2),(0,5,1)]),(24,[(0,3,2),(3,5,4)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(3,3,4)]),(12,[(1,3,4),(3,3,4),(2,5,1)]),(10,[(1,3,4)]),(0,[(1,3,4),(0,1,2)]),(12,[(0,0,2),(1,3,4)]),(12,[(1,3,4),(0,2,4)]),(12,[(1,3,4),(0,2,5)]),(12,[(1,3,4),(0,1,2)]),(12,[(1,3,4),(2,2,1)]),(0,[(1,3,4),(2,4,1)]),(0,[(1,3,4),(1,5,1)]),(35,[]),(0,[(1,3,4),(2,5,1)]),(24,[(0,3,4),(2,2,1)]),(12,[(1,3,4),(2,4,1)]),(0,[(1,3,4),(2,4,1),(3,6,2)]),(24,[(0,2,4),(2,3,5)]),(12,[(3,3,4),(0,5,0),(1,3,1)]),(0,[(3,3,4),(0,5,0)]),(0,[(3,3,4),(3,5,0)]),(24,[(2,2,3)]),(0,[(3,3,4),(1,5,1)]),(12,[(3,3,4),(2,5,1),(1,6,3)]),(12,[(3,3,4),(2,5,1)]),(0,[(3,3,4),(2,5,1),(3,6,2)]),(24,[(0,1,2)]),(12,[(3,3,4),(2,5,1),(1,3,1)]),(24,[(0,3,4),(0,2,1)]),(12,[(1,3,4),(3,3,4)]),(24,[(2,2,4)]),(36,[]),(12,[(3,3,4),(1,3,1),(2,4,1)]),(12,[(3,3,4),(1,3,1),(3,4,6)]),(37,[]),(12,[(3,3,4),(1,3,1),(0,0,6)]),(12,[(3,3,4),(1,3,1),(2,0,6)]),(10,[(0,1,3)]),(10,[(0,1,2)]),(10,[(0,3,2)]),(0,[(3,3,4),(0,1,2)]),(12,[(3,3,4),(0,5,2)]),(12,[(0,0,2),(3,3,4)]),(12,[(3,3,4),(0,2,4)]),(37,[(3,2,3)]),(12,[(3,3,4),(2,2,1)]),(0,[(3,3,4),(2,4,1)]),(12,[(3,3,4),(2,4,1)]),(0,[(3,3,4),(2,4,1),(3,6,2)]),(0,[(1,3,1),(0,0,5)]),(12,[(1,3,1),(0,0,5)]),(12,[(1,3,1),(0,0,5),(3,6,4)]),(0,[(1,3,1),(0,4,5)]),(24,[(2,3,1),(3,5,4)]),(24,[(0,3,1),(0,5,4)]),(24,[(0,3,1),(3,5,4)]),(24,[(0,3,1),(0,1,4)]),(12,[(1,3,1),(2,2,1)]),(0,[(1,3,1),(3,2,5)]),(0,[(1,3,1),(1,4,1)]),(0,[(1,3,1),(2,4,1)]),(0,[(1,3,1),(3,4,5)]),(12,[(1,3,1),(1,4,1),(0,0,6)]),(12,[(1,3,1),(1,4,1),(3,3,6)]),(12,[(1,3,1),(2,4,1),(3,6,0)]),(0,[(1,3,1),(2,4,1),(1,6,3)]),(24,[(2,2,1),(3,5,3)]),(24,[(2,2,1),(3,5,4)]),(12,[(1,3,1),(2,4,1)]),(0,[(1,3,1),(2,4,1),(3,6,2)]),(10,[(0,4,3),(2,0,5)]),(12,[(1,3,1),(0,4,5)]),(0,[(1,3,1),(0,4,5),(0,5,2)]),(12,[(1,3,1),(0,4,5),(1,0,6)]),(12,[(1,3,1),(3,4,5)]),(0,[(1,3,1),(3,4,5),(0,5,2)]),(24,[(3,1,4),(3,5,3)]),(24,[(0,1,4),(2,3,5)]),(1,[(2,0,3)]),(1,[(3,3,1)]),(0,[(1,3,1),(0,0,5),(0,5,2)]),(12,[(1,3,1),(2,0,5),(3,6,4)]),(0,[(1,3,1),(2,0,5),(3,6,2)]),(0,[(1,3,1),(3,4,2)]),(12,[(1,3,1),(0,2,4)]),(0,[(1,3,1),(0,4,2)]),(12,[(1,3,1),(2,2,4)]),(38,[(1,1,0)]),(0,[(1,3,1),(2,4,5)]),(0,[(1,3,1),(0,5,2)]),(0,[(1,3,1),(3,5,2)]),(24,[(0,3,1),(3,1,4)]),(24,[(2,3,1),(0,1,4)]),(0,[(1,3,1),(1,3,2)]),(12,[(1,3,1),(1,3,2)]),(12,[(1,3,1),(2,2,5)]),(0,[(1,3,1),(1,4,5)]),(10,[(0,4,3),(1,0,5)]),(10,[(1,0,3)]),(12,[(1,3,1),(1,4,5),(0,0,6)]),(12,[(1,3,1),(1,4,5)]),(12,[(1,3,1),(2,4,5),(3,6,0)]),(12,[(1,3,1),(2,4,5)]),(0,[(1,3,1),(2,4,5),(3,6,2)]),(12,[(1,3,1),(3,4,5),(3,6,0)]),(0,[(1,3,1),(3,4,2),(1,6,3)]),(24,[(0,1,4),(0,3,5)]),(0,[(1,3,1),(0,5,2),(1,4,6)]),(0,[(1,3,2),(2,2,4)]),(12,[(1,3,2),(0,5,4)]),(12,[(1,3,2),(2,5,4)]),(12,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(1,2,4)]),(0,[(1,2,4),(0,0,5)]),(12,[(2,2,4),(1,5,3)]),(0,[(2,2,4),(3,2,4)]),(0,[(1,4,1),(0,0,5)]),(0,[(1,4,1),(3,3,5)]),(0,[(2,4,1),(3,5,0)]),(0,[(2,4,1),(1,5,3)]),(0,[(2,4,1),(1,5,2)]),(12,[(2,4,1),(3,5,2)]),(12,[(1,4,1),(0,0,5),(1,6,3)]),(12,[(2,4,1),(3,5,0),(1,6,3)]),(12,[(2,0,3),(0,5,4)]),(39,[]),(26,[]),(40,[]),(0,[(2,0,3)]),(0,[(2,0,3),(2,0,4)]),(12,[(2,0,3)]),(10,[(2,0,3)]),(12,[(2,0,3),(1,4,1)]),(12,[(2,0,3),(2,4,1)]),(28,[]),(0,[(0,0,4)]),(31,[(0,0,4)]),(10,[(0,0,1)]),(34,[]),(31,[(0,0,1)]),(12,[(0,0,2)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(31,[(1,4,2)]),(31,[(2,4,2)]),(41,[]),(31,[(2,0,4)]),(30,[(1,3,0)]),(12,[(0,0,4),(1,5,1)]),(10,[(0,0,4)]),(12,[(0,0,4)]),(31,[(0,4,1)]),(31,[(3,4,1)]),(42,[]),(12,[(0,0,4),(1,3,4)]),(12,[(0,0,4),(3,3,4)]),(0,[(0,0,4),(3,3,1)]),(43,[]),(31,[(2,2,4)]),(12,[(0,0,4),(1,4,1)]),(12,[(0,0,4),(2,4,1)]),(12,[(2,0,4),(1,5,3)]),(30,[]),(10,[(2,0,4)]),(12,[(2,0,4),(1,5,1)]),(12,[(2,0,4)]),(0,[(2,0,4),(3,5,2)]),(30,[(0,0,3)]),(12,[(2,0,4),(2,0,1)]),(12,[(2,0,4),(3,3,1)]),(31,[(0,2,4)]),(12,[(2,0,4),(2,4,1)]),(0,[(2,0,1),(1,5,3)]),(31,[(0,2,0)]),(10,[(3,0,1)]),(0,[(2,0,1),(1,5,4)]),(10,[(3,0,4)]),(0,[(2,0,1),(3,5,4)]),(31,[(0,2,1)]),(10,[(3,0,2)]),(12,[(2,0,1)]),(0,[(2,0,1),(3,5,2)]),(10,[(0,0,2)]),(0,[(2,0,1),(1,3,4)]),(0,[(2,0,1),(3,3,4)]),(0,[(2,0,1),(1,3,1)]),(0,[(0,0,2)]),(38,[]),(12,[(1,3,4)]),(12,[(3,3,4)]),(12,[(1,3,1)]),(24,[(0,3,2)]),(24,[(0,3,4)]),(10,[(3,3,1),(3,5,2)]),(0,[(3,3,2)]),(12,[(3,3,2)]),(24,[(2,2,1)]),(12,[(1,3,4),(0,0,5)]),(10,[(1,3,4),(0,1,5)]),(10,[(1,3,4),(0,1,2)]),(12,[(1,3,4),(2,5,1)]),(24,[(0,2,4)]),(10,[(1,3,4),(0,5,2)]),(12,[(3,3,4),(0,5,0)]),(12,[(3,3,4),(3,5,0)]),(12,[(3,3,4),(1,5,1)]),(0,[(3,3,4),(2,5,1)]),(10,[(3,3,4)]),(10,[]),(10,[(0,0,3)]),(10,[(0,1,4)]),(10,[(2,1,4)]),(24,[(2,3,1)]),(24,[(0,3,1)]),(12,[(1,3,1),(1,4,1)]),(10,[(0,4,3)]),(10,[(3,4,3)]),(10,[(0,4,2)]),(10,[(3,4,2)]),(24,[(3,1,4)]),(24,[(0,1,4)]),(10,[(3,3,2),(3,5,1)]),(24,[(0,3,2),(1,5,1)]),(12,[(0,2,4)]),(0,[(3,2,4)]),(12,[(2,2,4)]),(0,[(3,4,2)]),(10,[(0,1,4),(3,5,2)]),(0,[(0,4,2)]),(0,[(1,2,4)]),(12,[(3,2,4)]),(31,[(2,0,4),(3,5,1)]),(12,[(1,2,4)]),(12,[(2,2,1)]),(31,[(2,0,2),(3,5,1)]),(0,[(2,0,2)]),(0,[(1,3,2)]),(12,[(1,3,2)]),(0,[(1,2,1)]),(0,[(1,4,1)]),(12,[(1,4,1),(0,0,5)]),(12,[(1,4,1),(3,3,5)]),(12,[(2,4,1),(3,5,0)]),(12,[(2,4,1),(1,5,3)]),(0,[(2,4,1)]),(0,[(2,4,1),(3,5,2)]),(0,[(0,4,2),(1,3,5)]),(10,[(0,4,2),(2,1,5)]),(24,[(0,2,4),(1,5,1)]),(31,[(3,4,1),(3,5,0)]),(0,[(3,1,2)]),(31,[(3,2,1),(3,5,0)]),(31,[]),(0,[]),(0,[(2,0,4)]),(0,[(2,0,1)]),(12,[]),(10,[(3,3,1)]),(24,[]),(12,[(3,3,1)]),(10,[(3,3,2)]),(31,[(2,0,2)]),(12,[(1,4,1)]),(31,[(3,2,1)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[6,7,13,20,21,22,23,28,29,34,35,39,41,45,48,49,50,51,53,55,56,57],[0,1,2,3,4,5,8,9,10,11,12,14,15,16,17,18,19,24,25,26,27,30,31,32,33,36,37,38,40,42,43,44,46,47,52,54,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[64,128,8192,1048576,2097152,4194304,8388608,268435456,536870912,17179869184,34359738368,549755813888,2199023255552,35184372088832,281474976710656,562949953421312,0x4000000000000,0x8000000000000,9007199254740992,0x80000000000000,72057594037927936,0x200000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,256,512,1024,2048,4096,16384,32768,65536,131072,262144,524288,16777216,33554432,67108864,134217728,1073741824,2147483648,4294967296,8589934592,68719476736,137438953472,274877906944,1099511627776,4398046511104,8796093022208,17592186044416,70368744177664,0x800000000000,4503599627370496,0x40000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 623 623 4398046511103 22 42 4398046511104 (oL [4398046511105,16777216,281474976710720,1073741824,0x40000000001000,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,0x40000000001000,68719476736,262144,4398046511105]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,16777215]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[3,12,7,21,13,52,39,65,124,257,4,170,76,255,86,268],[85,269,84,54,250,1,57,91,14,10,128,159,362,132,92,327],[103,28,252,125,189,146,371,331,277,73,72,393,144,155,213,82],[617,549,283,280,612,29,26,390,615,504,551,100,493,397,567,497],[582,94,177,516,174,260,512,355,281,484,113,485,71,75,107,448],[265,547,560,83,291,521,500,550,611,11,172,336,486,271,284,308],[270,302,339,349,508,74,114,272,495,498,510,522,70,398,548,584],[77,88,569,576,259,310,357,494,501,258,385,587,99,104,180,555],[81,111,156,396,411,435,541,570,628,197,251,373,496,509,546,577],[264,299,412,420,430,502,566,16,624,626,634,657,266,571,578,95],[627,639,644,145,645,670,244,387,408,413,623,625,632,117,638,642],[643,153,649,656,666,669,673,683,206,208,696,730,274,332,353,358],[376,433,503,579,49,629,630,631,633,637,640,652,655,663,665,667],[668,674,675,688,698,700,715,721,278,318,729,436,849,442,487,505],[511,553,585,45,46,646,647,650,651,653,654,658,662,671,672,684],[685,687,207,692,693,706,713,714,719,720,722,276,309,380,749,389],[810,415,832,572,583,592,50,112,635,636,123]]
def stop_d_5:List (List Nat):=[[yJ,y23,y3,y0,y2,y4],[yJ,y38,y3,y0,y2,y4],[y1,y0,y24,y25,y6,y4],[y1q,y1r,y1,y7,y2,y6],[y0p,y39,y1,y7,y0,y4],[y0f,y7,y0,y07,y6,y4],[yt,y0K,y7,y0,y6,y4],[yt,y23,y3,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem stop_l_5:LN true stop_T 5 stop_d_5:=lSF (nl:=0) (nx:=[]) (dH stop_P 11 36 [0xfd000bafd0020afd005fd00602fd008fd009]) stop_cfg (LN0 true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5:=t16 stop_d_5
theorem stop_n_5:8=stop_d_5.length:=rfl
def stop_d_6_0:List (List Nat):=[[yt,y3,y7,y0,y2,y6,y4],[y0q,y1,y3,yn,y0,y2,y4],[yA,y0q,y1,y3,y0,y2,y4],[yB,y0q,y1,y3,y0,y2,y4],[yF,ya,yD,y3,y0,y2,y4],[y1,yS,yn,y0,y2,y6,y4],[yA,y1,yS,y0,y2,y6,y4],[y1,yS,yb,y0,y2,yc,y4],[yF,y1,yS,y0,y2,y6,y4],[y1,yS,y7,y0,yk,y6,y4],[yB,y1,yS,y0,y2,y6,y4],[yJ,y3,y1s,y0,y2,y6,y4],[yJ,y1t,y3,y0,y2,y6,y4],[y23,y1,y3,y0,y2,y6,y4],[yJ,y1u,y3,y0,y2,y6,y4],[yd,y0K,y0,y6,y4],[yJ,yd,yF,y3,y0,y2,y4],[y1,y3,y0,y67,y2,y6,y4],[y38,y1,y3,y0,y2,y6,y4],[y8,y1,y14,y0,y2,y6,y4],[y15,y8,y1,y0,y2,y6,y4],[y16,y8,y1,y0,y2,y6,y4],[y8,y1,y26,y0,y2,y6,y4],[y27,y8,y1,y0,y2,y6,y4],[y28,y8,y1,y0,y2,y6,y4],[y8,y1,y7,y0,yk,y6,y4],[yq,y8,y1,yn,y0,y5,y4],[yq,yA,y8,y1,y0,y5,y4],[yq,yF,y8,y1,y0,y5,y4],[y8,y1,y17,y0,y2,y6,y4],[y18,y8,y1,y0,y2,y6,y4],[y19,y8,y1,y0,y2,y6,y4],[yB,yq,y8,y1,y0,y5,y4],[yF,y8,yD,y1,y0,y2,y4],[y8,y1,y3a,y0,y2,y6,y4],[y3b,y8,y1,y0,y2,y6,y4],[y8,y1,y7,y0,y1v,y6,y4],[y3c,y8,y1,y0,y2,y6,y4],[yJ,yF,y8,y1,y0,y2,y4],[yB,y8,y1,yb,y2,y6,y4],[yA,y8,y1,yn,y0,y2,y6],[y1,yn,y0,y68,y2,y6,y4],[y3d,y1,yn,y0,y2,y6,y4],[yB,y8,y1,yn,y2,y6,y4],[y8,y1,yn,y0,yk,y6,y4],[yq,y8,y1,yn,y0,y6,y4],[yA,y8,y1,yb,y0,y2,yc],[yA,y8,y1,y0,yk,y6,y4],[yq,yA,y8,y1,y0,y6,y4],[yA,y8,y1,y0,y2,yc,y6],[y8,y1,yb,y0,yk,yc,y4],[yq,y8,y1,yb,y0,yc,y4],[yB,y8,y1,yb,y2,yc,y4],[yB,y8,y1,y7,y2,y6,y4],[yA,y8,y1,y7,y0,y2,y6],[y8,y1,yn,y0,y2,y6,y4],[y8,y1,y0L,y7,y2,y6,y4],[y8,y1,y7,y0,y3e,y6,y4],[y8,y1,y7,y0,y2,y6,y0M],[yF,y8,y1,y0,yk,y6,y4],[yq,yF,y8,y1,y0,y6,y4],[yt,y8,y7,y0,y2,y6,y4],[y8,y7,y0,yk,y0N,y6,y4],[yt,y8,y7,y0,yk,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=8) (nx:=stop_x_5) (dH stop_P 164 63 [0xbee00e0f1e1f1e44bdfd00f04f5c1f5cf5c4020fd011fd012121f6ffd01320baba0f6ffd01420e620e210e230e921212fd016231e1f5dbdfd0170bafd018baba,0xbaf5dbafd019401db0040fd01b00c601da1401fd01e40fd01f0014fd020401fd021004fd02204fd02300da0fd0244fd0250da40fd02640dada110c6fd026dae,0xdb0db40da660db6fd0286e00db40fd02940fd01e4010fd02afd02b10fd02a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[yB,y8,y1,y0,yk,y6,y4],[yB,yq,y8,y1,y0,y6,y4],[yt,yF,y3,y0,y2,y5,y4],[y69,y1,y3,y0,y6,y4],[y1w,y3,yn,y0,y2,y6,y4],[y1w,y3,yb,y0,y2,yc,y4],[y29,y1,yn,y0,y2,y6,y4],[y29,y1,yb,y0,y2,yc,y4],[y6a,y1,y3,y0,y2,y6,y4],[y1,y0,y3f,y2,y25,y6,y4],[y1,yn,y0,y24,y2,y6,y4],[y6b,y3,yn,y0,y2,y6,y4],[y6c,y1,yn,y0,y2,y6,y4],[yt,y3,yn,y0,y2,y6,y4],[yt,yA,y3,y0,y2,y6,y4],[yt,y3,yb,y0,y2,yc,y4],[y1x,y3,yb,y0,y2,yc,y4],[y2a,y1,yb,y0,y2,yc,y4],[y1,y0,yU,y2,y3g,y6,y4],[y1,yn,y0,y07,y2,y6,y4],[y1q,y1,y7,y07,y2,y6,y4],[y1,y7,y0,y24,y2,y6,y4],[y39,y1,y7,y0,y2,y6,y4],[y1r,y1,y7,y0,y07,y2,y6],[y1,y7,y0,y07,y6,y0g,y4],[y0p,y1,y7,y0,y07,y6,y4],[yt,y7,y0,yU,y2,y6,y4],[y0f,y7,y0,yU,y2,y6,y4],[y1,y7,y0,y6d,y2,y6,y4],[y6e,y3,y7,y0,y2,y6,y4],[y3d,y1,y7,y0,y2,y6,y4],[yt,yF,y3,y0,y2,y6,y4],[yt,y3h,y7,y0,y2,y6,y4],[yt,y3,y0,y6f,y2,y6,y4],[yt,y3,y6g,y0,y2,y6,y4],[yt,y0K,y0,y6,y4],[y3,y2b,y0,y2,y2c,y6,y4],[yt,y6h,y3,y0,y2,y6,y4],[y6i,yt,y3,y0,y2,y6,y4],[yB,yt,y3,y0,y2,y6,y4],[y1x,y3,yn,y0,y2,y6,y4],[y2a,y1,yn,y0,y2,y6,y4],[y6j,y1,y3,y0,y2,y6,y4],[y6k,y1,y3,y0,y6,y4],[y1q,y1r,y1,y3,y7,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=8) (nx:=stop_x_5) (dH stop_P 167 87 [0x11201fd02c12e004fa8e040fa9e0ba002fd02ff70606baf700fd03004f8940fcb0410fd0331befd033f89f89fcbfcb25fd035202b80b80fd03706e00f5ebdbaf,0xd0306bd2fd038bb0a660f5ef4d66fd03a602fd03bfd03c4fd03d4fd03ef4dbdbafd03f54fd04040fd0252040fd02c0257f8afd04254fd043254101f8bfd0440e,0x820e210e230eb1fd0081fd008f8afd008fd045fd0081e1befd04420f3102fd044104f8940fcbba01331af5e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=(stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa stop_l_6_0 stop_l_6_1)
def stop_x_6:=t16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:109=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[yi,y3,y1s,y0,y2,y5,y4],[y1t,yi,y3,y0,y2,y5,y4],[y1u,yi,y3,y0,y2,y5,y4],[yi,y1,y0A,y7,y0,y2,y5,y4],[y3i,y1,y3,y0,y2,y6,y4],[y1,y3j,y0,y2,y6,y4],[yM,y3,y06,y0,y2,y5,y4],[yM,y3,y0,y2,y5,y0B,y4],[yM,ya,y3,y0,y2,y6,y4],[ym,yM,ya,y3,y0,y2,y4],[yh,yM,y3,y0,y2,y6,y4],[y8,yM,y1,y0,y2,y6,y4],[y6l,y1,y3,y0,y2,y6,y4],[yJ,yM,y3,y0,y2,y6,y4],[yM,y1,y3,y0,y2,yc,y6],[y0i,yf,y3,y0,y2,y6,y4],[yf,y0h,y0,y2,y6,y4],[yf,y3,y0,y2,y0d,y6,y4],[y6m,y1,y3,y0,y2,y6,y4],[yf,y3,y0,y2,y6,y2d,y4],[yf,y1,y3,yb,y2,yc,y4],[yN,y3,y06,y0,y2,y5,y4],[y8,y1,y06,y7,y0,y2,y5,y4],[y04,y3,y06,y7,y0,y2,y5,y4],[y1,y2e,y3,y0,y2,y6,y4],[y0c,yr,y3,y0,y2,y6,y4],[yN,y3,y0,y2,y5,y0B,y4],[y3k,y1,y3,y7,y0,y2,y5,y4],[y3l,y1,y3,y0,y2,y6,y4],[y2f,y1,y3,y0,y2,y6,y4],[yN,ya,y3,y0,y2,y6,y4],[ym,yN,ya,y3,y0,y2,y4],[y8,ya,y1,y7,y0,y2,y6,y4],[y0q,y1,y3,y7,y0,y2,y5,y4],[ya,y1,y3,y7,y0,yk,y5,y4],[yq,ya,y1,y3,y7,y0,y5,y4],[yt,y3,y0,y2,y6,y4],[y3m,y1,y3,y7,y0,y2,y6,y4],[y0q,y1,y3,yb,y0,y2,y4],[y0q,y1,y3,y7,y0,y2,y6,y4],[y0q,y1,y3,y0,y2,yc,y4],[ya,yD,y3,y7,y0,y2,y6,y4],[ya,y1,y3,yn,y0,y2,y6,y4],[yA,ya,y1,y3,y0,y2,y6,y4],[ya,y1,y3,yb,y0,y2,yc,y4],[y04,ya,y3,y7,y0,y2,y6,y4],[yF,ya,y1,y3,y0,y2,y6,y4],[ya,y1,y3,y7,y0,yk,y6,y4],[yq,ya,y1,y3,y7,y0,y6,y4],[yB,ya,y1,y3,y0,y2,y6,y4],[y1,yS,y7,y0,y2,y5,y6,y4],[y1,yS,yb,y0,y2,y6,y4],[y1,yS,y7,y0,y2,y6,y4],[y1,yS,y0,yk,y6,y4],[y1,yS,y0,y2,yc,y6,y4],[yh,y3,y02,y0,y2,y6,y4],[y3n,y1,y3,y0,y2,y5,y4],[yJ,y3,y02,y0,y2,y6,y4],[y1,y3,y6n,y0,y2,y6,y4],[y3n,y1,y3,y0,y2,y6,y4],[y1,y3,y1s,y0,y2,y6,y4],[y1t,y1,y3,y0,y2,y6,y4],[y1,y3,y02,yb,y2,y6,y4],[y1,y3,y02,y0,y2,yc,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=109) (nx:=stop_x_6) (dH stop_P 1502 15 [0x22babab8b822ba2ba24b82e111ba22323f1122bae103300112e1cfcf33cf32323bae122120220022cece22ce2e1320466f2a0baba0ba53ba2aa201101e10e553,0x220011020202020e2202020226bd20011001e00e036bd301202121262301010101e244110e150505e203501155f12f120e1220010e010105301220e910011441,0xe10051e20050b110e055f35f351100110e010e3220e150e355322002e03312112112e21e10e3532200110e610e34dbdb40e11e10e110e0fd04efd04e0100110f,0xd04fba4ba10ba50ba2aa201103101e051e631551fd0501131e1331e34b11e10e355f45f450011f1e153f1ef1e1e301e0331e00301e2503122d410031e044aa00,0x1100140e144110e0202e10010200220210220232e100220022002e102202e212e101010101e22e3005200aa212200120e0baba0ba53ba2aa201101e10031e20e,0x35322001e031e10e1525511aafd021fd0210e11211001151f181e1b71e06b51151f181e0f181e2f18112255b3afd057b71e1001144005e00505e20250110e1f3,0x6f36a04fd0594f36f12662fd05a0ba0ba22ba44ba0aa20aa0311bc22442e13bc11440e1116422440e3110e12024521010e320e0230e410402204c301fd05d0ba,0xba0ba52ba0e0aa021212aa400520e321230baba0ba42ba220120212b70aa122442e0b72311001e144510022115e00f0610e211f64f64110e010e72450e252050,0x2340bd04040410fd0602142bd01fd0612c30410fd062f41104f000110110be0be0e21010101bee100110e245450bebe0bee501010101e2be060254fd065221a,0xe001aa1b71001150551e100f5df7011fd061fd066214254f5d1fd06113bc1e1601161001e15055f5df5ef1ef1e001e1b80bc54c5101f65f420402c3f5d0404fd,0x6910fd06a0440401f13f70fd06cbcbc11bcb71e1f18f35fd06a64f64f356057f4110fd06d0440404001f65bdfd06e2c30454bd10fd062bdf4111454f0004204,0x1f46f5efcc64220110f0fb80101e045405e01e022110110f5c1f4df2bf2bf8a1e2f5cf0ffd07311f8b1040445664645bdbdb8c622f2bce0110f4d11f8cf5ce0,0xf0ff0ff2bf5cf71b801010101001010010101014fd01245041e001100454501101e1f71fd012fd074fd0121e00101e20101e051e045401155f4df5cf8df5cf8b,0x1f5cf5c0101e2f2b1e2f2b12e012e012e0120e31221231221f72202baaba10ba00ba0aa001100121ba203663212212e012e0fd0762e11e3220e31e1f5ffcd1e1,0xfd077fd078210ba202beba221221ba5ba0112e101ba0212623fd07920bcbaaba10ba50ba0aa2011022366351e62e1fd076fd07a2b80ba0bab822f5fba525ba24,0x2b8b82e10211ba20212fce2323fcf220baba0ba53ba03aa32101103118223cfcf33fcdcfcf2e03233fcf21220202122152112e11202a2122621221fd07828121,0x2c82363f0f28fcf]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y3o,y1,y3,y7,y0,y2,y5,y4],[yh,y3,y0,y2,y03,y6,y4],[y3p,y1,y3,y0,y2,y5,y4],[yJ,y3,y0,y2,y03,y6,y4],[y1u,y1,y3,y0,y2,y6,y4],[y1,y3,yb,y0,y2,y03,y6,y4],[y1,y3,y0,y2,y6o,y6,y4],[y3p,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y2,y03,yc,y6],[yd,y0h,y0,y2,y6,y4],[yd,y0K,y3,y0,y5,y4],[yh,yd,y3,y7,y0,y2,y6,y4],[y1,y3,y7,y0,y2,y1y,y5,y4],[y1,y3,y0,y3q,y2,y5,y4],[yd,y1,y3,y7,y0,yk,y5,y4],[y1,y3,y0,y2,y5,y3r,y4],[y1,y3,y7,y0,y2,y1y,y6,y4],[yJ,yd,y3,y7,y0,y2,y6,y4],[y1,y3,y0,y3q,y2,y6,y4],[yd,y1,y3,yn,y0,y2,y6,y4],[yd,yA,y1,y3,y0,y2,y6,y4],[yd,y1,y3,yb,y0,y2,yc,y4],[yd,yF,y1,y3,y0,y2,y6,y4],[yd,y1,y3,y7,y0,yk,y6,y4],[y1,y3,y0,y2,y6,y3r,y4],[yB,yd,y1,y3,y0,y2,y6,y4],[yr,y0h,y0,y2,y6,y4],[y1,y0K,y0,y2,y6,y4],[y3s,y1,y0,y2,y6,y4],[yr,y3,yV,y0,y2,y6,y4],[y1,y3,y14,y0,y2,y9,y5,y4],[y15,y1,y3,y0,y2,y9,y5,y4],[y8,y1,yV,y0,y2,y6,y4],[y8,y1,y3,y14,y0,y2,y5,y4],[y15,y8,y1,y3,y0,y2,y5,y4],[y1,y3,y14,y0,y2,y6,y4],[y15,y1,y3,y0,y2,y6,y4],[y16,y1,y3,y0,y2,y9,y5,y4],[y8,y1,y0,y2,y0d,y6,y4],[y16,y8,y1,y3,y0,y2,y5,y4],[y16,y1,y3,y0,y2,y6,y4],[yh,yN,y3,y0,y2,y6,y4],[yh,y8,y1,y7,y0,y2,y6,y4],[y8,yN,y1,y0,y2,y6,y4],[y1,y6p,y3,y0,y2,y6,y4],[yJ,yN,y3,y0,y2,y6,y4],[yN,y1,y3,yb,y2,y6,y4],[y6q,y1,y3,y0,y2,y6,y4],[yr,y3,y2g,y0,y2,y6,y4],[yr,y1,y3,yb,y0,y2,yc],[yI,y8,y1,y7,y0,y2,y5,y4],[y1,y3,y17,y0,y2,y9,y5,y4],[y18,y1,y3,y0,y2,y9,y5,y4],[y19,y1,y3,y0,y2,y9,y5,y4],[y0O,y8,y1,y7,y0,y2,y6,y4],[y8,y1,y2h,y0,y2,y6,y4],[y8,y1,y0A,y7,y0,y2,y5,y4],[y8,y1,y2i,y0,y2,y6,y4],[y8,y1,y3,y26,y0,y2,y5,y4],[y27,y8,y1,y3,y0,y2,y5,y4],[y8,y1,y0,y2,y6,y2j,y4],[y28,y8,y1,y3,y0,y2,y5,y4],[y0p,y8,y1,y7,y0,y2,y6,y4],[y8,y1,y3,y7,y0,yk,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=109) (nx:=stop_x_6) (dH stop_P 1235 93 [0x6022c3fd07e1331e1221e10e122fd07f3121e1001103ba2ba10ba00ba2aa2011001e0ba30011031e53fd014fd014311331e50e1f5ff8efd013fd0131e300110,0xbaba0ba52ba220120212b702aa2112cece22f8ecece2e0b72e03412bf23f2b3a2fd081b731e00ba3011ba1e3ba5ba0312a2ab73010ba31e00bcba4ba10ba50ba,0x2aa201103101e051e631fd014fd0143131e20301e25331f1ef1efd013fd013b71e601e03310210110210220220110110110132e1050f73211001200323201202,0x1212fd082230110110101e20e920e630ef0025420050f730e145430e12fd083230e1220254c5101c2f72be2126fd079bd220ba0baba0ba0122020fd08520ba20,0x2203663210fd0860ba0ba1e03ba0ba02a2afd01830ba0201011001be54bd22126fd079be20f5f54c5101f66fd077110ba0baba5ba0112e0a20fd085fd0870ba,0x10a10a366311f4d60f8f024004fd06910fd0880803f8a6631fd06cf8b6686b7f18f0ffd0880fd28106f8cbd404001f66bdfd089f71254bd10fd0860ba0ba1e13,0x1ba5ba02a2afd018fd018110ba01e1011010b7201f8d662fcc02010210220010100110112e40021001200323201202121232301010101e40e8bc0e4f730e310e,0x2bc0e910e52021212fd08a230e210e21e20ef0010e620e820e220e12e50e51e522530e5113e1115421271fd08b031170e420e4bc0e31e1f7466f75fd08cfd08d,0x1040254f741fd08e04400f750ba0baba525ba242fd069f742e101202211ba2bd2323fd08f220baba0ba53ba03aa3210110311622fd06cf752e03233f1321270,0xe520bc0e3f74dbf67dbe00e21e20e04200f670baba0ba52ba220120212602aa211fccf672e0b72e032e212e012e01200122123520e321232060f744004fd08c0,0xe820e71e14dbc640e110e011d1d1010bab7a01ba51e4ba50ba0aa20110223aa355112211221b7112e01e122001e14b1550e311f68f682252e0120212122a2210,0x2021221501122002123b710baba0ba52ba0e01202aa12aa321001221520e321231e12253550e511660011881e1511ca1e0f1ed4f1e1e0f18151f181e2f1811f1,0x8133551e1b7611b7b7fd093542127fd094031a7212700404bd40bd04fd0950e430e34dbdb40e1511500c8c8050055afd0960e620e91e1f6966faa0011fd097fd,0x98010402f69f7604a00faa0e010e9f69dbfabdbfd01bfd01b010e31e30e04200fab2060f69c640b8fd097b8ac6c6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y8,y1,y2k,y0,y2,y6,y4],[y8,y1,y0,y2,y0r,y6,y4],[y8,y1,yn,y0,y2,y5,y6,y4],[yA,y8,y1,y0,y2,y5,y6,y4],[yq,y8,y1,yb,y0,y5,y4],[y8,y1,yb,y0,y2,y5,yc,y4],[y1a,y8,y1,y7,y0,y2,y6,y4],[yF,y8,y1,y0,y2,y5,y6,y4],[yl,y8,y1,y7,y0,y2,y6,y4],[y8,y1,y7,y0,yk,y5,y6,y4],[yq,y8,y1,y7,y0,y5,y6,y4],[yq,y8,y1,y7,y0,y5,y4],[y8,y1,yW,y0,y2,y6,y4],[y8,y1,y0,y2,yX,y6,y4],[yq,y8,y1,y0,y5,yc,y4],[y8,y1,y0s,y0,y2,y6,y4],[yB,y8,y1,y0,y2,y5,y6,y4],[y8,yD,y1,y7,y0,y2,y6,y4],[y8,y1,y2g,y0,y2,y6,y4],[y8,y1,y0,y1v,y6,y4],[y8,y1,y0,y2,y6,y2d,y4],[yJ,y8,y1,y7,y0,y2,y6,y4],[yO,y8,y1,y0,y2,y6,y4],[y8,y1,yn,yb,y0,y2,y6,y4],[y8,y1,yn,y0,y2,y6,y4],[yA,y8,y1,yb,y0,y2,y6,y4],[yA,y8,y1,y0,y2,y6,y4],[y8,y1,yb,y0,yk,y6,y4],[yq,y8,y1,yb,y0,y6,y4],[y8,y1,yb,y0,y2,yc,y6,y4],[y8,y1,yb,y0,y2,yc,y4],[y1z,y8,y1,yb,y0,y2,y4],[y8,y1,y0,y3t,y6,y4],[y8,y1,y0,y2,y6,y0M,y4],[y8,y1,y0,y2,y6,y0M],[y1A,y8,y1,y0,y2,yc,y4],[y3u,y8,y1,y7,y0,y2,y6,y4],[y3v,y1,y0,y2,y6,y4],[y8,y04,y1,y7,y0,y2,y6,y4],[y8,y1,yY,y7,y0,y2,y6,y4],[y8,y1,yn,y7,y0,y2,y6,y4],[y3w,y8,y1,y7,y0,y2,y6,y4],[yF,y8,y1,y0,y2,y6,y4],[y8,y1,y7,y0,yk,y2,y6,y4],[y8,y1,y7,y0,yk,y6,y4],[yq,y8,y1,y7,y0,y6,y4],[yt,y8,y0,y2,y6,y4],[y8,y0,yk,y0N,y6,y4],[yt,y8,y0,yk,y6,y4],[y8,y1,y0,yk,yc,y6,y4],[yq,y8,y1,y0,yc,y6,y4],[yP,y8,y1,y0,y2,y6,y4],[y8,y1,yn,y0,y2,yc,y6,y4],[yB,y8,y1,y0,y2,yc,y6,y4],[yB,y8,y1,y0,y2,y6,y4],[y8,y1,y0L,y0,y2,y6,y4],[y8,y1,y0L,y2,y6,y4],[y8,y1,y0,y3x,y6,y4],[y8,y1,y7,y0,y1b,y2,y5,y4],[y8,y1,y3,y17,y0,y2,y5,y4],[y18,y8,y1,y3,y0,y2,y5,y4],[y19,y8,y1,y3,y0,y2,y5,y4],[yF,yD,y1,y3,y0,y2,y5,y4],[y1B,y1,y3,y7,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=109) (nx:=stop_x_6) (dH stop_P 1197 109 [0xe620e751154dbc640055bfbf0561040421550101e00db0dbfd09afd09a0101ea40220110d2f771011022fac1510101e104045e010101e401e1da0f77bfbffac,0x1e0daf47fd09dfd09e181c61d211b8c00fd0a0fd09a66fd0a10240011022fd0a2fad2060f906402fd0a3b80110c6b80110f7711fadf47b8b81b81b8e00404b8b,0x80404bfce0110dae0bff47bfda0e620e91e1f9066fae0011fd0a3fd0a4010e410e5f90dbfafdbfd01ffd01f0e21001e1001e051e00101151040455110101e0fd,0xa51f77daf91dae001e00bf1e0bf1e004045561220101e201101e10dbc601e1fd0a0fd0a0110110122f9140060bc1f78fd0a60e620e4bc0e31e1f6066fb00011,0xfd0a7fd0a8010efb0bc0e810e2bc0e11e1fd293fd022fd0a9fd0220e210e11e10e010e4bc0e3f60dbfd294dbfd021fd021010e31e30022060f60b8fd29340041,0xfd295fd0a70e51dbdb10e1c811b00e2300c8c80cf00b0b0fd0ab56fb16d2f92d204fd29840f930466220404f79f1f011066f92d2dad2e0daf94f956c61db1f92,0xd2d2f7a044004401d2dbdbd2110110db11c6f92d26623fd0add2e0f6afb2fb3d204045c616150101e40110c61f94f09f09f6a1e2c6c6fd0af11f7b1151e001e1,0x4045e010101e4da1f95bfbffb21e0daf47fd09df96188d2c66dbd1fb3c6fb11d2f7bf9615566551e3c6d1c66dbd266f7ab0b0dbf1ff97dbdad2e0dab0d21e26,0x1dbc61e2d25561e26611d2d20ef811e3c6e10e210e11e1612104045e10101e2d2dbf1fdbf1fdaf1fda110101ef105dada5151121e15e11ef60f1fdaf1fda1eed,0x21e0616d111615511dbdbdada1e164bf6c860fd0b00ed50ef606e50e56e1b8f07604d1fd04e60fd0b26e001bfc860fd0b3b8f43661fd0b5fd0add266dad2b8c0,0xd2d2b8fd2a8f1f6616fd0ad20046440064e0600611601106d2db11c6bdbd2c0f78fd29566fd01e6fd0a26fd01efd2aaf7c66402bdb8c5fb401100110c6b8b804,0x4c6bdb8b80404fb5fd2aef09c60110f9411fd2aac6e2f09c6b8e11b81b8b8c60404b8b80404bfcef9511f7cdae0bff47bfda0ef2110e51e1fb4fd02afd0b6fd,0x2a0e210e11e10ef011e1fb5fd02bfd0b7fd02b0e210e91e10ef911e1fd2aefd02afd0b6fd02a0010e11e26040415e0110101e0f94c6fb6c6f7b1fd026fd0260,0x101e2f091e2f091151e001e1040451550101e2f95daf98daf961dadabf1e2bf10ebbf11b01dbc610e2200b0b0bfbf0cefd0b85db6fb3f1ff79d2db61da1f79f1,0xff97f1f04400440f79d20110611d11dadbc6f1f116622fb1f1ffd0b5dadaf1ffb6f9804045e161220101e401101e1d2dbc6d21e5d2e11e35e1151121e15e11ef,0x60d2e11eb0ef811e1f09fd028f09fd0280e210e11e302afd0b90402f90fd0ba04400fae04200faf02ba0202012bdc32fd0bb0102fd0bc]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y1,y3,y0,y2,y5,y3y,y4],[y1,y3,y0,y2,y5,y3z,y4],[y1,y3A,y0,y2,y6,y4],[y1,y3,yn,y0,yk,y2,y5,y4],[yq,y1,y3,yn,y0,y2,y5,y4],[yA,y1,y3,y0,yk,y2,y5,y4],[yq,yA,y1,y3,y0,y2,y5,y4],[yt,y3,yb,y0,y2,y5,y4],[y1w,y3,yb,y0,y2,y5,y4],[y1,y3,y0,y2,y3B,y5,y4],[y1,y3,y0,y3C,y2,y5,y4],[yF,y1,y3,y0,yk,y2,y5,y4],[yq,yF,y1,y3,y0,y2,y5,y4],[y0x,y1,y3,y7,y0,y2,y6,y4],[y0o,y1,y7,y0,y2,y6,y4],[y1C,y1,y3,y7,y0,y2,y6,y4],[y1,y0A,y7,y0,y2,y6,y4],[y1,y3,y17,y0,y2,y6,y4],[yt,y3,y7,y0,y2,y5,y6,y4],[y3,y7,y0,yk,y2,y0N,y5,y4],[yt,y3,y7,y0,yk,y2,y5,y4],[yt,y3,y7,y0,y2,y5,y4],[y2l,y1,y3,y0,y2,y6,y4],[y2m,y1,y3,y0,y2,y6,y4],[y18,y1,y3,y0,y2,y6,y4],[y19,y1,y3,y0,y2,y6,y4],[yt,y3,y0,y2,y5,yc,y4],[yB,y1,y3,y0,yk,y2,y5,y4],[yB,yq,y1,y3,y0,y2,y5,y4],[y1,y3D,y0,y2,y6,y4],[y1x,y3,y0,y2,y5,yc,y4],[y1,y6r,y3,y0,y2,y6,y4],[y1B,y1,y3,y7,y0,y2,y6,y4],[y6s,y1,y3,y0,y2,y6,y4],[yD,y1,y3,yn,y0,y2,y6,y4],[yA,yD,y1,y3,y0,y2,y6,y4],[yD,y1,y3,yb,y0,y2,yc,y4],[yF,yD,y1,y3,y0,y2,y6,y4],[yF,yD,y1,y3,y0,y2,y4],[yB,yD,y1,y3,y0,y2,y6,y4],[y1,y3,y3a,y0,y2,y6,y4],[y3b,y1,y3,y0,y2,y6,y4],[y1,y3,y7,y0,y1v,y2,y6,y4],[y3c,y1,y3,y0,y2,y6,y4],[yJ,y04,y3,y7,y0,y2,y6,y4],[yJ,yF,y1,y3,y0,y2,y4],[y1,y3,y0,y3E,y2,y6,y4],[y3F,y3,y0,y2,y6,y4],[y6t,y1,y3,y0,y2,y6,y4],[y6u,y1,y3,y0,y2,y6,y4],[y1,y0,y1b,y2,y6,y4],[y1,y3,y6v,y0,y2,y6,y4],[yO,y1,y3,y0,y2,yc,y6],[y1,y3,ye,yb,y0P,y6,y4],[yw,y1,y3,ye,yb,y6,y4],[y1,y3,ye,yb,y2,yc,y4],[y1,y3,y0,y2,y6,y3y,y4],[y1,y1D,y0,y2,yc,y6,y4],[y6w,y3,y0,y2,y6,y4],[y1,y3,y0,y2,y6x,y6,y4],[y6y,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y2,y0j,yc,y6],[yo,y1,y3,y0,yg,yc,y6],[y1,y3,y0,y2,y6,y3z,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=109) (nx:=stop_x_6) (dH stop_P 1551 110 [0xba0bac88ba0ba08c8882a2a0101c8b78b7010110010ba0ba18ba2ba2810a0a0a0ab71010112210ef2110e71e3c0e10e61e22c900120101fd0be62201060f771,0x1fd0bf101102c96a813261fac01011bebe0be0be5be51be01100bee01be0c9f31f31c91bee01bebec9c910102211220405212e0012002212202bf2ca212e1ca,0x2210ba0babf8ba0ba0bf8e1bf2020020201101221b7b70ba0baba3ba3182a2a81011001100220b714002101012fd2b1fd0c0bdc310202bd40101fadfd0c1c304,0x20454fd0c204640604c6bd2a0404bfce0110c311c3fa9e0bffd0c3bffa9c3b8060254fd0c404047566766522a2f4ef460110c311c3caf13caf4ee0cac3c30ba,0xbaba525ba242fd0c6f902e10120212bd2323fd0c72257fd0c80110c911fd2b1be0120fd0c9bebd20110befd0ca0c90c94545befd0c8f31be01100110bee2f31,0xbe0baba0ba53ba2aa2011031160e3223f130baba0ba52ba0e012021262aa10e12b7230baba0ba53ba03aa3210aa0311622fd0cbfae2e03233f130baba0ba52ba,0x220120212602aa211fd0ccfaf2e0b72e030101e15404055fd0cd1c9bec9befd033fd0330101e001e00f311e0f311e0012012c962b721126f910ef2110e7101e1,0x8e10e51e50101e13404053313f89c93f8930101e001e0031e031e00ba0ba3f7dbc33bc22ba53ba0aa201103aabc22bcbc2e13bc010254fd0bc0baba0ba52ba22,0x120212b70aa12fb722bc22bce02e0b723040ba4004bdf7e0bc3013bc2b7f42f7e04ba04040c32fd0bbbd44ba2bdbabaf07bd020c3bdbd2e033bdbdf65bdbdf7,0x8fd00ff07fd0bbf07fd00f0b72010ba0baba525ba242fd069f602e101202211ba2bd2323fd0d1220baba0ba53ba03aa3210110a11a22fd06cfb02e03233f1304,0xbe54bd2fd2930120fd0d20baba0ba52ba220120212602aa211fccfd2942e0b72e0362604f68f45571f07fd0d322c3bd2e133bdba4baf07bd020f07bdbdf66f07,0xbdbdfd295fd017f07fd0d4f07fd01721220ba0ba122100ba5ba20e12a2ba2201ba021210e020202020e220202022bebe200110e25e10be202be2be2be2be0101,0x101e20baba0ba53ba2aa2011031180e3732200380baba0ba50ba2aa201103833c8c833c83b7b73c8020202020e2202020226260620262626230056005e00e03,0x6630505060336630ba84081baba5ba0b0b0338b02aa20110330113b08331153f1ee0d431e003113b0e003322b7b7003612112e212e01218181e168118818b01e,0x86e01b71e255b0b0228b081668d38e06b568e0b3a88b0b7b08b7110ba0bac8c888bac845ba080c8c88b08c82a2a0101c8b7c8b76160160112121e1454211552,0xdb2db81dada1e361e2610110110be0be0e21010101bee100110e245450bebe0bee501010101e20ba34011ba11ba5ba0310a2ab710a0a31e00baba0ba50ba2aa2,0x1103121e23131e022115331f1ef1e22b71e621e0331e1b716b71b7b081f1ef1eb71e1b7610ba0ba1181ba5ba2812a0a0a0ab71e121121]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y1,y3,y0,y6z,y2,y6,y4],[y3F,y3,yb,y0,y2,y6,y4],[y2n,y1,y3,yb,y0,y2,y4],[y1,y3,y1E,y0,y0P,y6,y4],[y1w,y3,yb,y0,y2,y6,y4],[y29,y1,yb,y0,y2,y6,y4],[y1,y3,yn,y0,y2,y0P,y6,y4],[y1,y3,yb,y0,y2,y6A,y6,y4],[y1,y3,yb,y0,y2,y0P,yc,y4],[y1,y3,yb,y0,y2,y2o,y4],[y3G,y0D,y1,y3,y0,y6,y4],[y1,y3,yb,y0,y3H,y2,y6,y4],[y0D,y1,y3,yn,y0,y2,y6,y4],[y0D,y1,y3,yb,y0,y2,yc,y4],[y1,y3,y0,y3H,y2,y6,y4],[yB,y1,y3,yb,y2,y6,y4],[yA,y1,y3,yn,y0,y2,y6],[y1,yn,y0,y3f,y2,y6,y4],[yB,y1,y3,yn,y2,y6,y4],[y1,y3,yn,y0,y2,y25,y6,y4],[y3I,y1,y3,yn,y0,y2,y6,y4],[y1,y3,yn,y0,yk,y2,y6,y4],[yq,y1,y3,yn,y0,y2,y6,y4],[yA,y1,y3,yb,y0,y2,yc],[yA,y1,y3,y0,yk,y2,y6,y4],[yq,yA,y1,y3,y0,y2,y6,y4],[yA,y1,y3,y0,y2,yc,y6],[yt,y3,yb,y0,y2,y6,y4],[y1,y3,yb,y0,yk,y2,yc,y4],[yq,y1,y3,yb,y0,y2,yc,y4],[y1,y3,y0,y2,y3B,y6,y4],[y6B,y1,y3,y0,y2,y6,y4],[yP,y1,y3,yb,y2,y6,y4],[y1,y3,yb,y0,yg,y2,yc],[y1,y1F,yb,y0,y2,y6,y4],[y1,y3,y0,y3C,y2,y6,y4],[y1,y3,y6C,y0,y2,y6,y4],[y1,y3,y0k,yb,y2,y6,y4],[yB,y1,y3,yb,y2,yc,y4],[y1,y3,yb,y0,y2,yc,y0Q,y4],[y0E,y1,y3,yb,y0,y2,yc,y4],[y0F,y1,y0,yU,y2,y6,y4],[y1,yn,y0,yU,y2,y6,y4],[y1,y7,y0,y07,y2,y6,y4],[y1,y7,y0,yU,yk,y2,y6,y4],[y1,y7,y0,yU,y2,y6,y0g,y4],[y0p,y1,y7,y0,yU,y2,y6,y4],[yq,y1,y7,y0,yU,y2,y6,y4],[y1,y0,y07,y2,y6,y4],[y1,y7,y0,y1b,y2,y6,y4],[yP,y1,y3,y7,y2,y6,y4],[y6D,y1,y3,y7,y0,y2,y6,y4],[yO,y1,y3,y7,y0,y2,y6],[y1,y3J,y7,y0,y2,y6,y4],[y1,y3,y0k,y7,y2,y6,y4],[y1,y3,y7,y0,y2,y3g,y6,y4],[y1,y3,y7,y0,y2,y0j,y6],[yB,y1,y3,y7,y2,y6,y4],[y3I,y1,y3,y7,y0,y2,y6,y4],[yA,y1,y3,y7,y0,y2,y6],[y1,y3,yn,y0,y2,y6,y4],[y1,y3,y0L,y7,y2,y6,y4],[y1,y3,y7,y0,y3e,y2,y6,y4],[y1,y3,y7,y0,y2,y6,y0M]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=109) (nx:=stop_x_6) (dH stop_P 1304 11 [0x220ba0ba00ba5ba20e12a2ba22012021ba10e0202e1bebe0be2112e101202be28282be2be22be281221ae001aa2b7b722f000f002c8c82202202f00f002e0121,0x12e21fd2b221210101e24540551122110110fa81fd2b3bfbfca1e2fa8cafd0d611fb81040455112a0101e20110fa91fb9bfbfca1e2fa9cafd0d711fd2b61fd2b,0x32b046fb9fd0d82ca2bf20bf38a2cab7fb8f186fd2b6c8886cab762e0bebe2be2112e4122abea2a2beabe2abe2b712cafd2b22e2122562121ca3a28cabf07ca1,0x6b76ca8ca0ba0baba535ba3430e1732a2a7b7fd01b3011031160e122522aa2e0b02a2e0a22fd0d9fb12e062e03b7b732a32d42e1fd0daf922e260202e1640f7f,0x202662323fd0db22fd2b9f932e1a23d42e1fd0d9f792e0623f992f7f46fd2bb220fd0dc6f9310702fd0d82f9a0462f94012010fd0be26261054f9517fd0bf115,0x566b7f1ed4f1eb7b7861b7b733b78fd0ddf7af13b7b768b7e0101103fd2bd62f6aa813361fb211533f1ef1e33b031a123113fd0ddfb3332323b7b7361101011b,0xee10be511511be0110bebef9af31f31fd2bd1bee01bebefd0defd2be1f18fd2be68f7b1be1fd0be1186e0866b7f96f00fd0bf0ba0babfe1babfa5ba0bf08e0bf,0x8bf2a200102a10a1621cab7bfb70baba0ba50ba2201202b72621bf2bfbf2e0bfb7b72252e01202b52122a2b00b0b022002623b7b71e133b7b055b0b011cab7e1,0x6f1eb7d4b7f1eb7b0b0b7e166b71b7b71e345435511221e36136631e26d2d2b710ba0baba5ba311812a2a810110a11a3620b710ba24021baba5ba0112e101202,0x10623b712e152112e112e0a2122a2122123b71e055618b766d46d46b7e0fd0dff97228b7868b7b78b7b7fd2bff186fd2c0c886d3b7b768616d3d3b72e4672625,0x2fd2c12323fd0e022b862e66fd0e12b82b0262323fd0e222fba62e1060f07e06a06e0b8bd0e06e0b8600fba656ae0fd2c3ae06a66fd0e3bb6fd2c6fd2c7fd2c8,0x2fbb42626fd0e4fd0e32fbc2426262afd0e5fd2c726362662624fd0e6fd2c826622f9b4fd0e70efe0ae50e5bb0e550e4b06650202e1a6a2264062026262323fd,0xe822a62e0aa202aa2262b0226bf22022026232e01bd2b0722fd0e93ae003ae0262b0226c82e10220262e26aa4242bdc62e212621262323fd0ea2e36b82e0aa2,0xe0aa2e012e06232fd2ccfd2c1422012bd22fd0eb2e16b82e2122a1a2a26a3a2a2aa2e0aa2e16fd0b52e2623bdf430102b0702fd0d83ae023ae02e06fd0ad2e46,0xba0baba625ba2406b52e101202bd2323d42e462562b526b52e1aa2e1aa2e012622122662357bdc0fd2a8012002fd0ec2e262562f7d26f1f2e212622122662a1,0xa2af1ea3a2a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y6E,y3,y0,y2,y6,y4],[yF,y1,y3,y0,yk,y2,y6,y4],[yq,yF,y1,y3,y0,y2,y6,y4],[y3,y7,y0,yk,y2,y0N,y6,y4],[yt,y1,y3,y7,y0,y2,y6,y4],[yt,y3,y7,y0,yk,y2,y6,y4],[yt,y3,y7,y0,y2,y6,y4],[y0f,y1,y3,y7,y0,y2,y6,y4],[y0f,y3,y7,y0,y2,y6,y4],[y1,y3,y2p,y0,y2,y6,y4],[y1,y3,y1c,y7,y2,y6,y4],[y1,y3,y7,y0,y2,y6,y1d],[y3K,y1,y3,y7,y0,y2,y6,y4],[y1,y3,y26,y0,y2,y6,y4],[y1,y3,y7,y0,yk,y2,y6,y4],[y3L,y1,y3,y7,y0,y2,y6,y4],[y1,y3,y2b,y0,y2,y6,y4],[y1,y3,y0,y2,y2c,y6,y4],[yt,y3h,y0,y2,y6,y4],[yt,y3,y2b,y0,y2,y6,y4],[yt,y3,y0,y2,y2c,y6,y4],[yt,y3,y0,y2,yc,y6,y4],[y1,y3,y0,y2,y6F,y6,y4],[y3M,y3,y0,y2,y6,y4],[y6G,y1,y3,y0,y2,y6,y4],[y1,y3,y6H,y0,y2,y6,y4],[yB,y1,y3,y0,yk,y2,y6,y4],[y3N,y1,y3,y0,y2,y6,y4],[y1,y3,y2p,y1c,y2,y6,y4],[y3N,y1,y3,y1c,y2,y6,y4],[y3O,y1,y3,y0,y2,y6,y4],[y1,y3,y2p,y0,y2,y6,y1d],[y3O,y1,y3,y0,y2,y6,y1d],[y27,y1,y3,y0,y2,y6,y4],[y28,y1,y3,y0,y2,y6,y4],[y6I,y1,y3,y0,y2,y6,y4],[y6J,y1,y3,y0,y2,y6,y4],[yB,yq,y1,y3,y0,y2,y6,y4],[y1,y3,y3P,y0,y2,y6,y4],[y1,y3,y0,y2,y6K,y6,y4],[y1,y3,y0,yg,yc,y6,y0Q],[y6L,y1,y3,y0,y2,y6,y4],[y6M,y3,y0,y2,y6,y4],[y1,y3,y6N,y0,y2,y6,y4],[y1,y3,yn,y0,y2,y6,y0Q,y4],[y0E,y1,y3,yn,y0,y2,y6,y4],[y3M,y3,y0,y2,yc,y6,y4],[y2q,y1,y3,y0,y2,yc,y4],[y1,y3,y0,y1G,y6,y0Q,y4],[y1x,y3,y0,y2,yc,y6,y4],[y2a,y1,y0,y2,yc,y6,y4],[y1,y3,y6O,y0,y2,yc,y6,y4],[y1,y3,y3Q,y0,y2,yc,y6,y4],[y0E,y3R,y1,y3,y0,y6,y4],[y1,y3,y3Q,y0,y2,y6,y4],[y1,y3,y0,y2r,y2,yc,y4],[y6P,y1,y3,y0,y2,y5],[y1q,y1,y3,y7,y07,y2,y5,y4],[y1r,y1,y3,y7,y0,y07,y2,y5],[y3S,y1,y3,y0,y2,y5,y4],[y3S,y1,y3,y0,y5,y4],[y1,y3,y3T,y7,y0,y2,y5,y4],[y1,y3,y3U,y7,y0,y2,y5,y4],[y6Q,y1,y3,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=109) (nx:=stop_x_6) (dH stop_P 1615 114 [0x1101101010e21010101bd6bd600110e2bd6bd601101e16e101010101e24040011010bdfd2cebd2fd2aafd0c0c31720c0bd414017f7cfd0c1c3b04bd2fb50120,0xfd0c9be2bd0602040454be257fd0cafd0c8fd2ae0110befbdfd0ca0fbe0f9c45fbb54fd0ca75fd0cafb4fd0c8fd0c8f31be0110f9a11fd2cebee2f31be040204,0x454fd0ed040445fbc54b845b8e0c3bfce0110c311c3fa8e0bffd0edbffa8c3b80ba0baba525ba240b8b82e10120210bd2323fd0ee2e45254242b8b82e212e16,0x62e012b8212c32cf141445354343b8b83e0ce311b8311c33a1a1a3a3a3a060254fd0ef0ba0baba525ba242fd0c6f692e10120212bd2323fd0f02e0be54bd2c60,0x120be04020454fd0f1210ba202beba0202122112ba5ba20e41ba021ba12623be23113110ba3011ba11030100ba5ba2002a2afd0443010ba11ba1001150210120,0x20100110110110135e1050fbf1e0001e00e05e101101e1fbdfd042fd0f2fd04201010101e32211bebe0be0be11211fd2d345450e41101e1f9cf31f31fd2d4be,0xf311331e0fd2d31e0f31110f310100454500f9cbefd2d5befd044fd0440101e200110101e245405155f9abefd2d6befd2be1fd033fd0330101e0f311e2f3110b,0xa0ba2211ba5ba3220a2a220a0a1e0aa12211010101010e210101015e100110e2355301101e13f31f31301010101e20baba0ba52ba0e0aa02aab72aa1720e32b7,0x230ba0ba22ba5ba2112e1012021210aa3122123012012fd2d662fb60baba0ba53ba23aa3210110a11a22cfcf2e03233f132e25254242b8b82e212b8212c32cf2,0x8fd0ee221221455488cf11cff1311f1322cfcf2e0828f13f130baba0ba52ba220120212622aa211cece2e0b72e03141445354343b8b83e0ce311b8311c333b73,0xfd0f3331441455433ce11cef4611b7e0cece33f46b73b7b730baba0ba53ba03aa3210aa0a11a22fd0cbfaa2e03233f130baba0ba52ba220120212602aa211fd0,0xccfab2e0b72e030baba0ba53ba2aa201103aa822cfcf22cf3223cf380baba0ba52ba220120212b72aa1ce2cece2e0ce2b7232b721126f98210ba0ba00122112b,0xa5ba20e41ba0212124ba3320bab740b71bab7b0e0ba5ba022b0b70a2a220a0a221aa1e031e0b71b71e133131310baba0ba50ba2aa20110223aa3112e10110110,0x1010e21010101454500110e2454501101e1f6bfd040f31fd04001010101e20ba0ba0012ba5ba20e412021ba124ba332fd2d72b046fd2d8fd0f5d33c807d30101,0xe2355031533b7b73b71b730101e031e23133b7b711a30113311bfe00bf3b7303033bf1131e031e03131f801e10101e445403155fd2d7f89d3f89fd2bf1f89f89,0x101e2bf1e2bf1e0040411550101e0fd2d8fcbd3fcbfd2c01fcbfcb0101e2bf1e2bf12c80a63c828d3b756212a13d32d3b7b01f801e23310ba0baba525ba2427,0x20e4aa02126212300827b71e331e0b03b03b71b7311a31e031e031e20e13e50ef607e10e370eda6fd2c306606fd2db0abdfd2c606606fd2db0baba0ba66ba200,0x2202e20022030032e16e22e33fd0f62e33e12e16e12e53e12ef4062e03e12e9b80424622fd0f726622fd0f80e12e10e52e10ef4070e07e10e9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2)) (LNa stop_l_7_3 (LNa stop_l_7_4 stop_l_7_5)))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:384=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y1,y3,y6R,y0,y2,y5,y4],[y1,y3,y6S,y0,y2,y5,y4],[y1,y3,y6T,y0,y2,y5,y4],[y1,y3,y6U,y0,y2,y5,y4],[y0O,y1,y3,y7,y0,y2,y5,y4],[yJ,y1,y3,y7,y0,y2,y5,y4],[y1,y3,y6V,y0,y2,y5,y4],[y1,y3,y6W,y0,y2,y5,y4],[yi,yM,y3,y0,y2,y5,y4],[yi,y3,y02,y0,y2,y5,y4],[yi,y3,y0,y2,y03,y5,y4],[yd,yi,y3,y7,y0,y2,y5,y4],[yi,yN,y3,y0,y2,y5,y4],[yO,yi,y1,y3,y0,y2,y5,y4],[yw,yi,y1,y3,ye,y0,y5,y4],[yi,y1,y3,y0,y2,y0j,y5,y4],[yo,yi,y1,y3,y0,yg,y5,y4],[yi,y1,y3,y0,y2,y5,y0r,y4],[yi,y04,y3,y7,y0,y2,y5,y4],[yi,y1,y0,yU,y2,y5,y4],[yi,y1,y3,y7,y0,y2,y5,yp,y4],[yl,yi,y1,y3,y7,y0,y2,y5,y4],[yi,y1,y0A,y0,y2,y5,y4],[yi,y1,y3,yW,y0,y2,y5,y4],[yi,y1,y3,y0,y2,y5,yX,y4],[yP,yi,y1,y3,y0,y2,y5,y4],[yi,y1,y3,y0k,y0,y2,y5,y4],[yi,y1,y3,y0s,y0,y2,y5,y4],[yr,y3,y22,y0,y2,y5,y4],[y1,y3,y6X,y0,y2,y5,y4],[y1,y3,y6Y,y0,y2,y5,y4],[y1,y3,y6Z,y0,y2,y5,y4],[y3i,y1,y3,y0,y2,y5,y4],[y0Z,y1,y3,y0,y2,y6,y4],[ym,y0Z,y1,y3,y0,y2,y4],[yh,y3,y0,y2,y3V,y5,y4],[y1,y3,y0,y2,y70,y5,y4],[y1,y3,y71,y0,y2,y5,y4],[y72,y1,y3,y0,y2,y5,y4],[y10,yr,y3,y0,y2,y5,y4],[y10,y1,y3,y0,y2,y6,y4],[ym,y10,y1,y3,y0,y2,y4],[yr,y3,y0,y2,y5,y3W,y4],[y73,y1,y3,y0,y2,y5,y4],[y1,y3,y3j,y0,y2,y5,y4],[y74,y1,y3,y0,y2,y5,y4],[y04,y1,y3,y0,y2,y6,y4],[ym,y04,y1,y3,y0,y2,y4],[y1,y3,y75,y0,y2,y5,y4],[y76,y1,y3,y0,y2,y5,y4],[yM,ya,y3,y0,y2,y5,y4],[yh,yM,y3,y0,y2,y5,y4],[yM,y1,y3,y0,y2,y9,y5,y4],[y8,yM,y1,y3,y0,y2,y5,y4],[yM,y1,y3,y0,y2,y5,y6,y4],[yM,y1,y3,y0,y2,y6,y4],[ym,yM,y1,y3,y0,y2,y4],[yL,yM,y1,y3,y0,y2,y5],[yM,y1,y3,y0,y2,y5,yp,y4],[yl,yM,y1,y3,y0,y2,y5,y4],[yM,y1,y3,y0,yg,y2,y5],[yf,y3,y06,y0,y2,y5,y4],[yf,y3,y0,y2,y5,y0B,y4],[y0i,yf,y3,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 4238 52 [0xefd0fd0f90e01010025420010e210e045450e0a0e020eb10e010e120e228280ea2020022002202020e72002343534332662011001b1103e053e0223a3a22001,0xe10e11e10e312002202232230e310010010010202002a00220020020e68202e242a2e142e001100242024e10e22a220e12e1002e062e0300220e02202e10e210,0x102020404004200420b940440e74004ea0110014104e524a4a42001e10e11e10e311001103e10e310010101b8b8c9c502046406042e0aa2bdbd2c3c3236630c9,0x404c54c9c5b8b8c9c54545bdbdc5c5c9f0601100110fd095b1fd095c9f4fc9fd095c32e0020c3260202e1aa2c3b8b8c7bd23e10202022b12e0c922322525427,0x2c32e00120022122002323fd0fd220202002a00220020020e6202e152a2e152e0011002f0620236630e221220e12e1002e0a2e0300220e122002e230e2101020,0x20eefd0fe0ee1010045450010e210e045430e0a0e020eb10e010e53b9b930e610e2640343e0060b10b20e0b100b10b20e060033453643463b1b101e100110e16,0xe1011001b110b1365635011001103fd10066fd10030e310010010012e004402404020b20e0900f3e0b2004042454422542011001910945450e11121002202f6f,0xf112c8f5d01121002202f11f112f11c80e2101010143304040b20e0904404400f390b20040445450110445443019109454301103f6fbfbff70301103f11f0af1,0x13fd1050110110e2110110110e2101b8bd6bdb8bdb8b8bd020b80b82f6f2e133220404b8bdbdb8c5c945c254b845bdbdb8b8f11f110b81e0c20e0110c8cfc8f1,0x1f0af11c80640242e00060020b20e0f0600f060b20060f062452640e11121002202462f06b1265625011001f0610f066e100120e122002fd106626fd1060e210,0x101010e03ba43ba40e3ba3ba40ba53ba26320ea206020e63030e03030e037073220e21100110610e240e24040e24040e040e040410440160112e04121e1010ba,0x44010ba44211211441144122414110ba44010ba12244ba4ba4140603220101e00110220110010010610e0404040e64040e04040e04e0106001e02e06121e1211,0x2010ba34010ba3411381133122313110ba0ba1223f7d13ba5ba3350603220101e00101e022bd262e10bd260202c9c52e2bd22422fd106b8223fd1002625bd272,0x62e0012002202323fd10722bd6622bd62e36bd45b15bd5bd2bd5e0233bd6bd3252e0c55522622552c5552e235232c5262bd26262e26235656265236bd3255236,0x6323230402c9bdb8bd04540120f55c3bdbdc92c9f5ebd060204020454f150e75b10ef9050e2f610ecf615e10e310e05e10e5f5ef2afd10bf2a0ee20e0ba240e0,0xba220e020e020e680c90e020e0ba0ba240e120e02ba5ba25210e826230e1c920e030b7080e8ba340e0ba340e030e030e03030e2ba0ba340e1310ba5ba3532623,0xb930ee2ba42ba20e3ba2ba40ba52ba0e726210e0202020e66030e02020e027270e22312e0020ba24020ba2e01242e11e12e1141412e00ba24020ba2e142112ba,0x4ba212e0012002200620122312e0020ba24020ba2e012c02e11e12e1161312e00ba0ba2e1fb72112ba5ba22512e001200220062012e1305060550660650550e5,0x55b10e0676e0501100151056e157665300110e01e1056e15011001106e10e210101010e6b10ef60f3e0e05010045450050e270e045450e1ab10e120eb60e0300,0xc20e4c2e10e8b90e1bde130bd230bd23bd3bd3bd3bd3bd3bd3bd3bdbd435bd430bd76bd68bd5bd5bd37bd33bd35bd3e023abda3230313130303131303e076763,0xef200020020022002202020e65202f3e0e022542200110e0151054545225a4a22001e10e11e10053565653012002202f122f120e21010101002e10034353e042,0x23a3a22001e10e11e10e320202020e720022572011001f65103e053e0012002202232230e310010010010110115011421401101e001e00116011f65020202020,0xe220201202f3e254200110e2454501202112112f352f3501010101e20eb10ef2050e040020e360e030ee2e20e145450e12e10e370efa025420e710e045450e12,0xe220e228280ef4010e330efd047470e45040e170e043430e180e1a020e33e10efa010e21010012001201010e61101fd0f90e0454500110e01e0054545121a1a,0x12001e10e11e100131e061101100110c2e10e21010101001212001e051e04121a1a12001e10e11e10e310101010e61017b778011001e003e0c23e0081e000110,0x3e10e3100101010e510e510e810ef50c275750e310e075750e110e2b7e10eaa01010104110511041a0a1101101e001e00711061101010101010010010101101f,0xd0f9454500110e24545071e001e3b7e101010101e20eb10ef5050e040e040e020e360e030ef10fd0f925420e145450e12028280efa0225520e310e210e035530,0xe510e2102b7230ef5010ea10e0a0e020e8bb0e760e030ef502e20e350b40e15e10e5202e10eb20020022002202020e62020e0226bd2201100151f4d1105bd36b,0xd33226abda22001e10e11e1003366bd4330120022026230e210101010e810e010e0a0e020eb10e010ef4025720e310e035730e120e228230e610e21101e05f4d,0x1e04b121f060101010101e001e2b10250120202010e01021012020226bd200110e2bd6bd301202121262301010101e20ed10ef0050e040020e730020ee2e10e,0x1bd3bd30e12e10e163536032503253635353e96656b166565355635336633526a6a525051515030515130336e043076863653366335533663e20e850e040e0a0,0xe020eb10e030ef207e10e370e037730080e438830e630e2c94340353734f123c2b601e100110e25f8a0b250f120c903300f8b0b20e0fd05a00375750b111b100,0x1f8c10f71355735011001103f25f12fd05af2530e310010010010220220230b2202020b20e030330220223e122332201e10e0110e22572011001f8d103e053e0,0x12002202232230e3100100100101104554466401103131e37170110e051e001b22021311006010e015e02126f22f22110e0110133116710e3840e13400b20e0,0x300106020e660e030e145544c6c640e750e66050f5f0055f2cf2c0e222045342aa2011030bb1e330bb3131e33180031e3b111f8d1021301b220e130130300533,0x1132126221e10101001103fd111103fd1111133113811a34341134553564346a3ab1b1371e1773f811e18fcd1e13b11b1313131f8c1e0b111b11fce1e031136e,0x2b1115f5f3e165635711681163f8166f8131e13716713f8e16fd113100330033003003e0b102020e33003002e10034353e04223633220034340e3230b1202020,0xf710e03002002266205603353e00620223223003003e2b13034303e00335323e02303e00303e003e243e243e34343e653e353e76b16e0565653353e076863e50,0xe1453428320e81011010e230e4b20e1300100110530120220ec10e010e1380e13300b20e030050606020e33800330e145342f2a320e730e41053220e93e50030,0xb20e330e830ef707e10050e670e420e280ef105040450564e0004040e35505f8a0e045450501150e015105454554a5a4050b61150e01e1057454501100110fc0,0xf12fd05af120e210101010e340ef50f8b25420e310e210e045450e510e0a0e02fd05d2fd05d0ef6010e210b764c204454544b7a4ab700110e01e10e2504e10e6,0xb7034545011001f7310cd455435011001103b7b730e310010101]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yf,ya,y3,y0,y2,y6,y4],[ym,yf,ya,y3,y0,y2,y4],[yf,y3,y0h,y0,y2,y5,y4],[yf,y3,y0,y1e,y2,y5,y4],[yf,y3,y0,y2,y5,y0d,y4],[yh,yf,y3,y0,y2,y6,y4],[yf,y3,y3X,y0,y2,y5,y4],[y1H,yf,y3,y0,y2,y5,y4],[yf,y3,y0,y2,y5,y3Y,y4],[yf,yr,y3,y0,y2,y6,y4],[ym,yf,yr,y3,y0,y2,y4],[y8,yf,y1,y0,y2,y6,y4],[yf,y1,y3,yb,y2,y5,y4],[y3Z,y1,y3,y0,y2,y6,y4],[y77,y1,y3,y0,y2,y6,y4],[yJ,yf,y3,y0,y2,y6,y4],[yf,y1,y3,yb,y2,y6,y4],[yf,y1,y3,y0,y2,yc,y6,y4],[yf,y1,y3,yW,y2,y5,y4],[ya,y1,y3,y06,y7,y0,y2,y5,y4],[yr,y3,y06,y0,y2,y5,y4],[y8,y1,y06,y0,y2,y5,y4],[y1,y3,y78,y0,y2,y5,y4],[y1,y3,y79,y0,y2,y5,y4],[y1,y3,y06,y7,y0,y2,y5,y4],[ya,y1,y2e,y3,y0,y2,y5,y4],[y1,y3,y7a,y0,y2,y5,y4],[y7b,y1,y3,y0,y2,y5,y4],[y1,y2e,y3,y0,y2,y5,y4],[y0c,yr,y3,y0,y2,y5,y4],[yy,y0c,y1,y3,y2,y5,y4],[y0c,y1,y3,y0,y2,y6,y4],[ym,y0c,y1,y3,y0,y2,y4],[yL,y0c,y1,y3,y0,y2,y5,y4],[y0c,y1,y3,ye,y2,y5,y4],[y0c,y1,y3,y0,yg,y2,y5,y4],[ya,y1,y3,y7,y0,y2,y5,y0B,y4],[yr,y3,y0,y2,y5,y0B,y4],[y3k,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,y0B,y4],[y1,y3,y7c,y0,y2,y5,y4],[y3l,y1,y3,y0,y2,y5,y4],[y1I,y1,y3,y0,y2,y6,y4],[ym,y1I,y1,y3,y0,y2,y4],[y2f,ya,y1,y3,y0,y2,y5,y4],[y1,y3,y7d,y0,y2,y5,y4],[y2f,y1,y3,y0,y2,y5,y4],[yy,y0i,y1,y3,y0,y2,y5,y4],[y0i,y1,y3,y0,y2,y6,y4],[ym,y0i,y1,y3,y0,y2,y4],[yL,y0i,y1,y3,y0,y2,y5],[y0i,y1,y3,ye,y0,y2,y5,y4],[y0i,y1,y3,y0,yg,y2,y5],[yN,ya,y3,y0,y2,y5,y4],[ya,yr,y3,y0,y2,y6,y4],[ym,ya,yr,y3,y0,y2,y4],[ya,y1,y3,y0,y40,y5,y4],[ya,y1,y3,y1p,y0,y5,y4],[ya,y1,y3,y1f,y0,y2,y5,y4],[ya,y1,y3,y7,y0,y2,y9,y5,y4],[y8,ya,y1,y0,y2,y6,y4],[y8,ya,y1,y3,y7,y0,y2,y5,y4],[y0q,y1,y3,y0,y2,y5,y4],[ya,y1,y3,yb,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 3977 53 [0x11b3010a0101e040011010101101101101f8c015011011a0a1101101101101101f734545050b61e00e2454501101e3f9df35fd06df350110110101e20e910e,0xf0090e740eaf710050e360e9cd25420e15045450e12fd1172fd1170e220202202e2007020e020020220230e02e101100252f662202355322a2a200220e02e202,0x272e1022002202e10e210102020e320ef5032e10010e610e0357300a0e82e10eb10ec202e10e62202202202e3011002f8f202e052e035730220022022a22a2e3,0xe3200201010220220220220e211b30a010225f660122021a0a21010e010221012201202f8f010121b100101001e001e001101f8d255200110e25e1012021121,0x12f722f7201010101e2050605506655b10e6650550e06e10110015105676e0556a6a500110e01e10576652011001106e10e210101010e510e2a0ee10e3c20eb7,0x5750e310e075750e5c2e10e610e730ef0025520e310e210e035530e7a0e028230ef4010e220011b5010a01501e1b1010e01011011011601e0015011011a0a110,0x10e0101101e1b16e100110e26e101101e36e101010101e40eb10edd80e350e230e660e350e360e9226620e136630e126230efc010e640e810e010e0d10e0f5f0,0xc60e910e5b60e11e3f0dc6fd0b2c60e210e11e12e252e4b12e612e7b52e412e712e812e51e12212e05e12ef001e12e210110115011421bc01010101e1011601,0x1fd2810250120202010e010210120202255200110e25e1012021212fd04f2f4201010101e3a1e5b3141e051e041a1a1ebf811e061e151ef705e11e4515e11e2f,0x811e1b7e11e90011b30a01e05f66011a0a11010e01e101101f740101e0b100101001e001e001101fce5e100110e25e101101e3fd11af45fd0d3f4501010101e2,0x211215211221b4b1212121121121e021e021b521e025112e01d72121e02121121e0211212d725521e32e05e121211b312fd057281e6f751e4516131e101e0b7f,0x8101e03f811e36b5113f8e51161e102b7b101121e3b711454031552a2ab71f7511d4d40101e061e2610e250e32b10ef0080e220e320ef302e20e310e05e10e52,0xe10e9b8c5c9bd040404c524722bd10fc0050404505605505f67004040e24e00e045450501150e0151054545574545050b61150e01e1054656401100110f23f36,0xf36f230e210101010ec4bb0ef6040ec4e20e240e54e10e5f69fd059fd11dfd0590e92e202e002ec72e452a202252e04e12272e045452e10212e00202e202e062,0xe032ef0074742e14e1304230423743434e134343434e035443045454e23743343543e023a3a3230414130303131304e074473e643434343e3c5e02b820faa540,0x4c54fc0c5b8b8f23c5c5c94545bdc5bdf69c5c572246476642e0aa2c5226bdbd22c3c323663f36f3601100110f12e0f36fc0f36f12440304e003044a4e124b72,0xe143234e034e002440302c9424423224e30f123001100110224e1224242402a402e34242e24524242e244224e124e024e2224a4a20404a4140204141204e064e,0x324242e282824424e12525202e202e042e042e102212e10b1202e202232ef604e12242e04e12ed4e12e13022302a4242e24242e232232244353344203a3a223,0x414a30203131202e1b7424e123fab4234343242b72e332232432343423230862802452540e2120e021210286268050408020e52e155425011001fd288108454,0x500120e022028280e210101012e1b1202e002e00224202e202ef1042242ef6052e14e12242e04e252e14e12e212a242124e024e0211241a21442411214bc2446,0x244fab1212212212121212121fd288212424e024e011442e04e1241244212f352f352f351e14141bc1bc1002200220e122402020020020202002e1002e042e04,0xe22422002e062e0302020020020e28202e142e004404e10022002e104044226463434220220542f1252011001104e854e254346434454e1554e054e30e12e10,0x20bb0e320e62e10ef7020040e640e04e10ef2040e54e10e24062020e34080e246430e64e0044004400f1220e140e510400fd11e04022c320410010120fd11f0,0xe6f770ef20445450e310e210e045430e510e2103d3d330ef6010010ea10e0a0e020e8bb0e740e040e640ee4e20e540b40e14e10e550facfd05dfd120fd05d0ec,0x5020202242e0fd11e2e3322542c32bdc3bdfac2201202002e0102002112e100232e0a2a23fd11f2e0c32e2c323e20040040042004205404f390e64040e045450,0x110e015105435433525a5a52001e10e11e10033564e1011001103f36f3630e21010101002a22002e052e040e22a220e12e1002e0a2e0302020020020e6202e0,0x52e0011002fad202357300220e122002e230e2101020201101150114011a0a1fad01101e001e24010101101f390e21010101454500110e2454301101e13b7b73,0x1010101e40eb10ef2050e040e060e020e240e630e545450e143430e13e10e12002442e10e02242200242422012002200f1220424e124242e734842e142242c9,0x24e02234e20424042454ef413424a4a4240414140404141404e064e004e135533c9c934e53e1202e202e052e042e10212e00202e20202a2e032ef804e122f902,0xe048432ea32e134842e2426462424e0044054e0011001103f36534224e22aa2244225424554e154e4554e1114e1114e8a4a4f90441e14e11e14bc1e14141f734,0x1441e74114e4114e134e4114bc11b73b7b731e144144131bc1004300440e143403030040030303004242004e62464e02004e10e34040cd40440e34004e204404,0xe304403e1004004e034b1404e004e004343e1404e1303e14efd054ee54eb3e14e10e14e10e04064040e02aa20e04080e940e2440044044010e4f360340e440e1,0x4e50040bb0e340ef0040ed4e10040e640e840eec9424025270e111210022024f362c2b605f670b2500c200202200f770b200f360c92557250f0611f06001fae1,0xfaf757500120e122002fd121f362c2fd1210e210101010011b5010101501101101fd288011011011011601e0010101101fae0011010101101e144545050b61e,0xe2454501101e1fd122f64f64fd1220110110101e40e910ef0090e350e580e360eafaf0e7445450e15045430e13f19f1930e11e241e022112e31121e2212212,0xe0412212e31121242442101e121e024e221212e2f412f4121121e121210e250e4b10e820ef70fd0f90e6fd0f90e11025420050e045450ef002f412f410e15365,0x560304340304342662e13323e102025323523345435e03532f1232011001102e30404bd04102127fd124bd0ef30b10e210e740e040e310e010e040e040e240e9,0x10e240e11e1f91fd060fd125fd0600e210e11e1c522bd2b80402bdf696040404f9110fd1260012120014110e1121a1a12001e10e11e0b111010141e041101010,0x1010e21001001014e100110e01e004e201100fd1271e00f78fd061fd128fd06101001001010fd127101e0215160201240202e3a1a12e112b42e1161bc0202022,0x42212e112122040525112e0012002212202f3623212e1fd06a221]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[ya,y1,y3,y7,y0,y2,y5,y6,y4],[ya,y1,y3,y0,yk,y5,y4],[yq,ya,y1,y3,y0,y5,y4],[ya,y1,y3,y0,y2,y5,yc,y4],[y3m,y1,y3,y0,y2,y6,y4],[y0q,y1,y3,y0,y2,y6,y4],[ya,yD,y3,y0,y2,y6,y4],[ya,y1,y3,yb,y0,y2,y6,y4],[ya,y1,y3,y7,y0,y2,y6,y4],[ya,y1,y3,y0,yk,y6,y4],[yq,ya,y1,y3,y0,y6,y4],[ya,y1,y3,y0,y2,yc,y6,y4],[ym,ya,y1,y3,y7,y0,y2,y4],[ya,y1,y1g,y3,y0,y2,y5,y4],[ya,y1,y3,y0,y41,y5,y4],[ya,y1,y2s,y3,y0,y5,y4],[yO,ya,y1,y3,y0,y2,y5,y4],[yw,ya,y1,y3,ye,y0,y5,y4],[ya,y1,y3,y0,y2,y0j,y5,y4],[yo,ya,y1,y3,y0,yg,y5,y4],[ya,y1,y3,y0,y2,y5,y0r,y4],[y1,y3,y0,y7e,y2,y5,y4],[y04,ya,y3,y7,y0,y2,y5,y4],[ya,y1,y3,y0,y1h,y5,y4],[y0t,ya,y1,y3,y0,y5,y4],[ya,y1,y3,y7,y0,y2,y5,yp,y4],[yl,ya,y1,y3,y7,y0,y2,y5,y4],[ya,y1,y3,yW,y0,y2,y5,y4],[ya,y1,y3,y0,y2,y5,yX,y4],[yP,ya,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y0k,y0,y2,y5,y4],[ya,y1,y3,y0s,y0,y2,y5,y4],[y1,yS,y0,y2,y5,y6,y4],[y1,yS,y0,y2,y6,y4],[y1,y3,yS,y7,y0,y2,y5,y4],[yh,y3,y02,y0,y2,y5,y4],[y1,y3,y02,y0,y42,y2,y5,y4],[y1,y3,y0,y42,y2,y5,y4],[y1,y3,y02,y0,y2,y5,y6,y4],[y1,y3,y02,y0,y2,y6,y4],[ym,y1,y3,y02,y0,y2,y4],[yL,y1,y3,y02,y0,y2,y5,y4],[y1,y3,y1s,y0,y2,y5,y4],[y1t,y1,y3,y0,y2,y5,y4],[yl,y1,y3,y02,y0,y2,y5,y4],[y1,y3,y02,y0,yg,y2,y5,y4],[y3o,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,y43,y4],[yh,y3,y0,y2,y03,y5,y4],[yy,y1,y3,y0,y2,y03,y5,y4],[y1,y3,y0,y2,y03,y44,y5,y4],[y1,y3,y0,y2,y44,y5,y4],[y1,y3,y0,y2,y03,y5,y6,y4],[y1,y3,y0,y2,y03,y6,y4],[ym,y1,y3,y0,y2,y03,y4],[y1,y3,ye,y0,y2,y03,y5,y4],[y1u,y1,y3,y0,y2,y5,y4],[yl,y1,y3,y0,y2,y03,y5,y4],[yd,y3,y0h,y0,y2,y5,y4],[yh,yd,y3,y0,y2,y6,y4],[yh,yd,y3,y7,y0,y2,y5,y4],[yd,y1,y3,y1p,y0,y5,y4],[yd,y1,y3,y1f,y0,y2,y5,y4],[y1,y3,y0,y2,y1y,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 4346 95 [0x4022c3c32c9c3c3f7804c9254c52100110212c2f9df60fb00e250e8b10e5c70eebc0eebc45450e110e010e045450e5f60fd062fd129fd0620eb1e0011211201,0xe10e11e101e001e20110140110101001010010101010110140e211014e201e004e20110fb0f00fd12af000101e1516161bc1e2b41e030101340101341e031e03,0x131e1010202341e135113404053312f1223b930101e001e0031e031e0011f5601150114011a0a1bc01e20116011bc010101010e21010101454500110e2454501,0x101e1fd294fd065fd12cfd06501010101eb41e041e041a1a1eb41e041ef604e11e4414e11e2fd2951e1fb1fd061fd128fd0611e8f921e1001190101015011010,0x101101e001e00101010101101bc00110101e101101bc4545050b61e00e2454501101e1fd298f42fd12df420110110101e55160211bc401e024121a1a12e01e0b,0x41e0fd295161bc01e001bc41e1bc21121e0bc45405e01d71122110110f351f93f64f64f791e2f35fd06afd06a11f941b8b8bdc5c5bd0214640614242aa2e0fd2,0x94c3c3fb136630f951404c54f9dc52b8b82fd298c5fd122c545f0754c545bdc5c5bdf9122f64f060f411e0f4107f9311f7af35b1f35f64f9df64f35f6afb2011,0x1501101010011b1010101e0b401e00101010101101bc0011010101101101101bc4545040b11e00e2454501101e1f6afd062fd129fd0621e00101ef504b11ed4,0x1ef8041e84e21414e11e1fb2f00fd12af001e4516161bc1101e0bc401e0341e0b41e0f921e061e031bc1e101e001bc41e3bc51f261145403155f93f35fb3f35f,0x941fd122fd12f0101e2f641e2f6412e2c50202e0b82bdc5c5bd0204240202e63e1020202242e1b82322542bdbd22021422002323f1922520204240202e065562,0xe736630202e25252252422012002202f1224525e02e131e241ef1041e641121121e64e2101e64e21e53f41f4131e90e4b10e350ef0030eefd0fe0e6fd0fe0e21,0xeb45450050e045430e13f41f4130e43043040e4304045342f12320ea70606020e4303030e23077073220e110e0101410c2f1210e24040e040e2400440e24040,0xe240404104401f3601e04142412e0010144010144211211441144142112024401021224e014e1140f1203220101e001102210e010140010c2f3610e040404040,0xe020e640044040e24e00410f12001e15162612e111b41123010134010134113bc113313211202021223bc51134543350f1203220101e00101e0224242262e044,0x4b222402244242e246242424424e924e024e2224a224024242e262340412e0020414120434e004a24424e123232c262e1422fd1212b82e03f25faac90c22602,0x2e3572f41f41f952e00211220e02202323fd130221e422112e31121e241212212e0411221221b12e11121242442141e121e024e221212e2f412321121e12121,0xe1b10ee40ef6020e630e6c20e6c227720070e037730e12f41230e2402204100120fd1312e2c90c2020402c320410fd1320e05050e1240e1220e020e020e2c70,0xe020bc0bc0e3240e120e222542520110e82f36230e1c920e05050b70bc0e2c70e030e1340e1340e030e03030e7340e1301104543532f1223b930ee2042020e42,0x4025240e72f12210e070602020e4603020e22720770e2231214140201240202e11242e7141402240202e2422121224424112e0012002200f122012231215160,0x201240202e112bc2e412b42e116130202e2bc2212122542255112e0012002200f122012e13010101010e21010101001001010145450501e00e0401e1050bb141,0xbb10e1454501100fd1331e10f0f1e1f7bf0ff2bf0f0101010101e001e090101e10fd133110f2b1e441414141e641445454b1b11194949115bb45457117f9611f,0xff97f0ff2bf0f1fd2a41e097171fd2a51f2b1b8c5b82c520404b8b84545bdb8bdb8b8f7bf97b8b842256646452e0aa2bdbd2b82262c3b823663f2bce0110011,0xf0fcff0ff2bf24f2bf0f0220b2202202202020b20e020220202e6011002fd2a620275750e121220e022002e2302122002202282e00e21010202252e3020252e,0x342e452e14424272e2828220242820110022085f1154242e2502a50224242e25252e0542e24e12554254545225a204a2442472e2828504141502051512053565,0x653245274742525210a020012e1f3e22fd2a6202e001b222542002012020e212020bb22122120bb2e1112e11fd2a7262312e81f24fcf22112010121212181f11,0x1129192212a212421221219212912f3e1fd2a8212122455442525424911492e045452112711217a2fd2a91121c8fd2aa2f7cfcf6268fb42112172fb512f0ffc1,0x2f0ffcf2fcff0f1e17171fd2ae1fcf1002002e09002200220202002002020202209200220022002002090e020202e15242e3044045450e22422002e062e03024,0x2202282e0040402205532268635362e05f0ff24552201100110445e04545e0b955454585e0454f114464463553366344f11f11442e1f6f2202e002e4f3a2ee52,0x42e3b8e122f7c2e03e12e10221b12e10202e202232e83fd1372e53e12e1302e0a3034353e042033a3a232b230313130203131202e03233f5d2e23fd138232322,0x323232322b7cf2cfe123fb4323e22cf2b72e333223323323e1232300b20e02005040e12f240e122002f2400220e2f110820e825420110e8282300820e170ee47,0x4705400770e380f242020e4b70e336630f0f0f242020e0808f11f110e410f110e910e0a0e020e8bb0e760e030ef4045450e350b40e145450e5fb6fd07efd139f,0xd07e0ec202e5542c32bdc3bdfb622012002202002112e100232a2a23fd13a22b82e3b83e10330b2303030b20e030320320330303757501103e101f98103e2011,0x323323011033cd3e00110120e21101100110e31010440554401102326bf6252633011035f11f0a55335e0b952525e1454b74545e0b75442a2ac8c8626244255,0x2443553343404043e143343e253e1bfbf3c955b7bf3347401014e23e144011033404e15454e2504250423434343445454e13e04554354354337447525a525a35,0x533bfbf35041504134543447443051513033564e003e21e002021e0f3911f981011301b210e14543401303002a2a3113c911b7fd081301021e10101e030bb1e3,0x30bb3131e331fd2b100113131133113f0a11491941414191e091144114411f391fd2b21e041144545491149445544353e0454371173f7cb7ab7fd2b33afb811b,0x73b7fd081b73fd0813711761e33117113fb91e1bffd2b61e03fd2b71f2bfd13b1003003e0903030030030033003303030430940404090e030042004200400445,0x45044044354433434304403236323e1cd3e0004400420440440e070ef0054007474770010e3bff0a0e1330e3f11f0a0033b70e02a2ac8c80e3b70e0b7b90e320,0x2e202e052e042e10212e00202e202022a2e13b22e1f702e3fd13c2ef00cee122fd2b32e038ce32ec32e13ce832e100b20e03005040b70c90e33f0a0e1320e13f,0xa003e00e914543102f2a23cd30ee4040250550250220220050050350330e025420511500151f7f110545432e1050fd2b92150e024121053232012002202fd13,0xd230e210101010011f5601010115f7f01e001010101001101e001e0010101101101101fd2a601101e001e001101f984545050b61e00e2454501101e1f99f72fd,0x7ff720110110101e22e0c922c90202c92e2020c902e5c922332542c5c5f992e00211220e022122002323f9e220e250e820e750ef901025420050e045450ef00,0x2c82c80e15365560305380303e02662e133235363e2502025223e045435e03532f1132011001102e30150110101010e0100121001b2120101011001014545011,0x14110e21e00545450110121a121a0110fd2bbfd079fd13ffd079001100120010010101001e0b111010131e06110101]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yd,y1,y3,yb,y0,y2,y5,y4],[yd,y1,y3,y7,y0,y2,y5,y6,y4],[yd,y1,y3,y0,yk,y5,y4],[yd,y1,y3,y0,y2,y5,yc,y4],[y1,y3,y0,y2,y1y,y6,y4],[yJ,yd,y3,y0,y2,y6,y4],[yd,y1,y3,yb,y0,y2,y6,y4],[yd,y1,y3,y7,y0,y2,y6,y4],[yd,y1,y3,y0,yk,y6,y4],[yd,y1,y3,y0,y2,yc,y6,y4],[yd,ym,y1,y3,y7,y0,y2,y4],[yd,y1,y1g,y3,y0,y2,y5,y4],[yd,y1,y2s,y3,y0,y5,y4],[yd,yO,y1,y3,y0,y2,y5,y4],[yd,y1,y3,y0,y2,y5,y0r,y4],[y1,y3,y0,y7f,y2,y5,y4],[yd,y0t,y1,y3,y0,y5,y4],[yl,yd,y1,y3,y7,y0,y2,y5,y4],[yd,y1,y3,yW,y0,y2,y5,y4],[yd,y1,y3,y0,y2,y5,yX,y4],[yd,yP,y1,y3,y0,y2,y5,y4],[yd,y1,y3,y0s,y0,y2,y5,y4],[yr,y3,y0h,y0,y2,y5,y4],[y1,y0h,y0,y2,y6,y4],[y1,y7g,y3,y0,y2,y5,y4],[y1,y0K,y3,y0,y2,y5,y4],[y3s,y1,y3,y0,y2,y5,y4],[y1,y3,y7h,y0,y2,y5,y4],[yr,y3,yV,y0,y2,y5,y4],[y1,y3,yV,y0,y45,y2,y5,y4],[y1,y3,y0,y45,y2,y5,y4],[y1,y3,yV,y0,y2,y9,y5,y4],[y8,y1,y3,yV,y0,y2,y5,y4],[y1,y3,yV,y0,y2,y6,y4],[y1,y3,y7i,y0,y2,y5,y4],[y1,y3,yV,y0,y2,y7j,y5,y4],[y46,y1,y3,yV,y0,y2,y5,y4],[y46,y1,y3,y0,y2,y5,y4],[y1,y3,y14,y0,y2,y5,y4],[y15,y1,y3,y0,y2,y5,y4],[y1,y3,y7k,y0,y2,y5,y4],[y1,y3,y0,y2,y7l,y5,y4],[yr,y3,y0,y1e,y2,y5,y4],[y1,y3,y0,y2,y7m,y5,y4],[y1,y3,y0,y1e,y2,y6,y4],[y7n,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y7o,y2,y5,y4],[y7p,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y9,y5,y0d,y4],[y8,y1,y3,y0,y2,y5,y0d,y4],[y1,y3,y0,y2,y0d,y6,y4],[y1,y3,y0,y2,y5,y0d,y47,y4],[y1,y3,y0,y2,y5,y47,y4],[y16,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y0d,y7q,y4],[y48,y1,y3,y0,y2,y5,y0d,y4],[y48,y1,y3,y0,y2,y5,y4],[yh,yN,y3,y0,y2,y5,y4],[yh,y3,y0,y2,y49,y5,y4],[yh,yr,y3,y0,y2,y6,y4],[y1,y3,y0,y2,y1X,y5,y4],[yh,y1,y3,y7,y0,y2,y9,y5,y4],[yh,y8,y1,y0,y2,y6,y4],[yh,y8,y1,y3,y7,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 3947 93 [0x12151602012f9a0202e11ab3a2e6161c92102240202e012e3040525112e0012002212202f1123212e1fd088221f7b606022c3b82b8c3b8fd2bbc5f992c954c52,0x100110212c2fc1fd2bdb80e250ef4050e8b10eb45450e110e010e045450e5fd2bdfd086fd140fd0860eb1e051616181e301013fd2be010133113b5113e01e402,0x340102115113404053312f0f23b930101e001e0031e031e251ef30f561eb45451e441b11e251bb15145451e2fd2a91a1e0a1e1fd2bffd079fd13ffd0791ef40f,0xb91e061e30011f560101e05f7f01010101001e2010101101101101fd2a801101e001e001101fd2b24545050b61e00e2454501101e1fd2c0fd077fd141fd07701,0x10110101e65f96116d70211cafd2c101e02fd2a921ab3a12fb5221e261fb85101bc401e3221e045405e01d71122110110f0f1fbaf2bf2bfd2c31e2f0ffd088fd,0x8811fd2c41b8c5bdb8b8f97b8b8bd6021b866061b82f7c2aa2e0b8c3b8fd2bf3663b8b80404b822b8c5fd2c045f0754b845bdb8c5bdb822f2bce0b81e0f0707,0xfba11fd2c5f0fcff0ff2bfc1f2bf0ffd2c6b80110115fd2a401e00101011011011010101501101010011b1010101101101014545040b11e00e2454501101e1fd,0x2c6fd086fd140fd0861e00101e65fd2a5116f26161fd2ae1101e0d3fd2c701e03fb91e36b5113fd2b751e201bc401e451fd1421145403155fbaf0ffd2c8f0ffd,0x2c41fd13bfd1430101e2f2b1e2f2b12e1b82bdb8b8bd020b8260202e63e12e0b80202e1b80202b82e1542bdbd22021422002323fd144225202052b90202e0655,0x625262e7366302022552e352422012002202f1124525e02e130e550ed30e550ef4010eb45450050e045430e13bfbf30e5380e1330e070606020e53800330e145,0x342f11320e730e577073220e11e05162612e11120101380101331138113e011221e00202e051134543350f1103220101e00101e0226262e260226022c22b82e2,0x32322662646e046e326e0263663226a226026262e26e0fd14526362022616020616120336e003a2b8c02366323230ec20e630e840eb70ee27b820070e037b830,0xe12c2230e12c920c2020c00210fd1460e05050e12f150e122002f1500220e480c920e0240e92542520110e82f11230e1c920e05050b7080e73c40e132003c400,0x3e00e6340e41104543532f0f23b930ef002b90e1220e0706002b900220e46030e125240e72f112120e4720770e22312151602012b90202e112c02e7161321020,0x2e012e3542255112e0012002200f112012e130303023033023022007030e030032e00e0255201100151fbb1103e2272e0300210e02312103323e020120022023,0x230e210101012e2f662e0b612b61f7f21b4212b41fbb212b62e17fbc212f9b5b1212bb32322127212b42fd148231e1317131b41202e002ef1072e45202a2e102,0x12e00202e40bb2e062e032252e075752272e035732ef0037732e10e2b10ebf610e4fd2b90e7f610e050e010e0a0e020eabb0e060e0325420050e270fbc0e1454,0x30e120e22fd149230e830ebbb0010e0a0e020eb30e030e620ec2e20e350f9b0e143430e52e10e932323022302e072e033232e232323435343025727575237323,0xe053e0223a3a22303131302033131230bb2e17272e232323323e122322303030330230330230e52e1353232572011001fd2cc103e20e2120e021210233233012,0x212102332330e210101012e3020232e152e452332e0542ca272e23232202e032011002203e15252e2502a50225252e235232d722552e25e125e02535e08322,0x5a205a2f45272e2f452350515150205151203356563325523873232301010e02021bc45455010e0150e01102121e02127170110fd2cd66fd2ce2121271711fd0,0x8bfd08b11011031710e210e1ca40e1220f72020e48030e4d74545005050fbd0e9fbe66f9c00fd08efd08e1212212a2124212212121212121fd2cc212d7245574,0x2525727d7115fbd2e03573211271121772b41121ca62fbf36263fd2d32127212f722f72fd08f2fd08f31e1317131810e9bb0ef1020e0504002e10e370e03e100,0x20eb30e030e52e10ea2020e01b2202e0122ca4271151200202e10e222023232e1002232e0022031310e250702102020e43030e42277270e42020e12323020032,0xe850e040e0a0e020eb60e030ef30fd14a27720e370e037730e120e228230e92e202e002ef3052cc242b12e3fd069fd2cdfd069fbe22fbf2e03e12e10212e002,0x2e0b12e102232e83f822e53e12e1302e0a3034353e042033a3a232b230313130203131202e03232e23232e232322b7b72fd06cfd2cefd06cf9c23fd2d3323e2,0x2b72b72e333223323323e123230efd0504002e10e370e047430020ef1060e030e72e10ef6127420e45040e170e043430e4a020e323230efa020ea20ef2022572,0x10e610e03e10e110e623230e810ef0020201202bc001010e02200220e21202bc254200110e41e0050fd14d45430120221a221a02202fd14e23001100110e21,0x1001e100131e06110101020201202bc01011011f56010101011001202101202bc25420401e1050f9b00110e24543072a210a012021212fd14f2301101e001e0,0x711061101010101e2002e1002e052e040e22a220e12e1002e062e03020202020e61202e1b02e00110021202387300220e122002e10e210102020e620e5bb0eb,0x2e10e05040e570e03e10e0a020e72e10ea10eb2e1001e051e04221a1a22001e10e11e10e32020120230e62022b772011001e003e0b03e00120022023230e3100,0x10010011bc02020101005010e01545452127fd2cd6fd2d46f20fd15111010101101221e177122133117710101e00e410b7020e7c940e12208030fd1520e55050,0xfd2d5004545fbec6fd2d6c6f27fd1540e912122f8f2e0fd155121221242124121211211225727fd156115fd2d5245574252e0357321272fbf2a2fd2d72a212b7,0x2b7fd15723fd15827117721e231712b41121d361e031fd07f12e30202e252e152e2332e8b07201012e10202e15423e105252252e0fd1595252e2502250223232,0x25e0b925e125e0252e03355332b0272e35a225a2f68232552505150513f6873205120512323e0565430202e202e052e042e10212e00202e202022a2e13b22ef6,0xfccfd2d4fccfd2d622fd2d72e038fcc32ec32e138832e3020201b2202e000122b04271152e702202e23102020202e00e2310e450702020e4210103020e37027,0x72e40e222030ef1050e040e0a0e020eb10e030e6fd15a0e927720e370e037730e52c9230e630e2220220220b220220220b20e020220202e20e121220e022002e,0x232252e0011002fd2d8202357300220e122002e230e210102020070efa045450e710e045430e520e23c2c230e910e820e311b501010115fbb01e001101fd2cc0,0x10e0101e001e0011601e0010101101fd2d800101001e001e2b15e100110e2355301101e13fd07ffd07f301010101e40202022022002010e0220022020e020120,0x2e301102e010e221202434302202e0a2e0a02202e1002100220e2101002e1002e012e010202060fd2cdc32b8204212710f200e7f9b0e3c60e0fbd0e810e010e0,0xd10e0fd2d50ef0010e6bc0e810e2bc0e11e1f9ffd08cfd15bfd08c0e210e11e1c32b82060fbe2c9040204f9f10f27]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[yh,y1,y3,y7,y0,y2,y6,y4],[y1,y3,y7r,y0,y2,y5,y4],[yh,yw,y1,y3,ye,y0,y5,y4],[y7s,y1,y3,y0,y2,y5,y4],[yh,yo,y1,y3,y0,yg,y5,y4],[y1,y3,y0,y7t,y2,y5,y4],[y1,y3,y0,y2,y7u,y5,y4],[y7v,y1,y3,y0,y2,y5,y4],[y1,y3,y7w,y0,y2,y5,y4],[y1,y3,y7x,y0,y2,y5,y4],[y1,y3,y7y,y0,y2,y5,y4],[y1,y7z,y3,y0,y2,y5,y4],[yy,yN,y1,y3,y2,y5,y4],[yN,y1,y3,y0,y2,y9,y5,y4],[y8,yN,y1,y3,y0,y2,y5,y4],[yN,y1,y3,y0,y2,y5,y6,y4],[yN,y1,y3,y0,y2,y6,y4],[ym,yN,y1,y3,y0,y2,y4],[yN,y1,y3,ye,y2,y5,y4],[yN,y1,y3,y0,y2,y5,yp,y4],[yl,yN,y1,y3,y0,y2,y5,y4],[y1,y3,y7A,y0,y2,y5,y4],[y1,y3,y7B,y0,y2,y5,y4],[y7C,y1,y3,y0,y2,y5,y4],[y1H,y1,y3,y0,y2,y6,y4],[ym,y1H,y1,y3,y0,y2,y4],[y7D,y1,y3,y0,y2,y5,y4],[y8,yr,y1,y0,y2,y6,y4],[yr,y1,y3,y0,y2,y5,yc],[y4a,y1,y3,y0,y2,y6,y4],[y7E,y1,y3,y0,y2,y6,y4],[yJ,yr,y3,y0,y2,y6,y4],[yr,y1,y3,yb,y0,y2,y6,y4],[yr,y1,y3,y0,y2,yc,y6],[yr,y1,y3,y0,y2,y5,yX],[y7F,y1,y3,y0,y2,y5,y4],[y7G,y1,y3,y0,y2,y5,y4],[y1,y3,y2h,y0,y2,y5,y4],[y1,y3,y0,y2,y7H,y5,y4],[y1,y3,y0,y2,y7I,y5,y4],[y7J,y1,y3,y0,y2,y5,y4],[y1,y3,y7K,y0,y2,y5,y4],[y7L,y1,y3,y0,y2,y5,y4],[y1,y3,y1f,y0,y2,y5,yp,y4],[yl,y1,y3,y1f,y0,y2,y5,y4],[yo,yy,yL,y1,y2,y5,y4],[yw,yy,yL,y1,y0,y2,y5],[yo,yy,y1,y3,yg,y5,y4],[yy,y1,y3,yW,y2,y5,y4],[yy,y1,y3,y0,y2,y5,yX,y4],[yP,yy,y1,y3,y2,y5,y4],[yT,y1,y3,y7,y0,y2,y9,y5,y4],[y7M,y1,y3,y0,y2,y5,y4],[y7N,y1,y3,y0,y2,y5,y4],[yT,y1,y3,y7,y0,y2,y5,y4],[y8,y1,y7,y0,y2,y9,y5,y4],[yI,y8,y1,y0,y2,y5,y4],[yO,y1,y3,y0,y2,y9,y5,y4],[y4b,y1,y3,y0,y2,y9,y5,y4],[y1,y3,y4c,y0,y2,y5,y4],[y4b,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y9,y5,y0r,y4],[y04,y1,y3,y7,y0,y2,y9,y5,y4],[y1,y3,yY,y7,y0,y2,y9,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 4005 8 [0x22bd2e0c32202122602122fbf2aa2c32b82bd22c32e032320212022b12e0f99c32e03225254272c5f9f2e10120221122c3c22323fd157220ee20ec202002e10e,0x370e03e10e0a0e020ef1020e020e52e10ea1010e07040e26080e060b70110f7210e2bc0e2bc10770180020bb2e200212e012e2a0e32a210e12e100212e012202,0x2022022002010e31202e301100212024343022002202e10e2101020201010e070406080e460b7010010810bc0e4bc7710f720012e802bb2e002e932e642e26b,0xd6bd62262e0bd3bd32e0a2e002e83fd15c2e202e0120202e20232e002a2e13e12e10efb02e20e42020e170e03e10e4a020e32e10ef9020e020e220bb2e200212,0xe012e2a2a22002e010e12e10021220e2202022022002010e31202e301100212024343022002202e10e21010202e302e002ef3052a202252e0bd5bd52272e0bd7,0x6bd682e10212e00202e202e062e032ed76672e10e6b10e7f390ee5010045450050e270e045450e0a0e020ec6b10e140e1f280e2c2e10e5c20e46252602a502e3,0x5252e25262e3662265652556256656f066226a6a205051515020515120546a665326262e26262552766b726250efd050e040e0a0e020eb60e0427720e370e07e,0x10e120e22b72b70e380e42e1b1202e002e00225202e00202e002e232e842242ec52252eb65652252e06f066e052e176682e1011045540e01102121e021271701,0x10466451001101b22021211556010e015002121261700fd15efd15e11011031610e1b740e12200b20e020010e060e020e46030e145540e74c66450e455006050,0xf800e3fd15ffd15f0a2025240e012020bb22122120bb2e1112e11b92a23210012e1f0622fd2d8202e001b2252002012020e120fd1602e00fd1602e31c2232112,0x1012121213161212a242124552564211271121772f831121b7fd2db246a26b7b112f061f0622122121fae212f0612f061fd2dc212122656256f06115f802e06,0xe12712672fd2dd126fd1622f83626f831e17161b716100220022002002e0f060020020e2202002e1002e052e040e22422002e062e030220f0620020020faf0e0,0x20202e052e0056036630022002e2306030e12e10020b20e320e62e10020ef9050e670e07e10eb30e680e525240ea2012020e0282420e6b20e1252100110e5220,0xe0230e61010e12b90e12200b20e0200506002c200220e26030e125240e72f2a2320e45210e2230e320ef01504002e10e370e047470020ef1060e030e72e10e68,0xe21010012001201101fd0fe0e61010e0454500110e01e0054545121a1a12001e10e11e100141e061101100110c2e10e21010101002e1002e052e040e22a220e,0x12e1002e062e03020202020e6202e0c22e00110021202787800220e02202e10e28101102020101010104110511071a0a1101101e001e004110611010101101fd,0xfe01001001010101454500110e2454501101e1f07e1010107101e50eb10ef5050e040e060e020e340e030e6fd0fe0e745450e145430e13cdcd30e230e710e0a,0xe020e8bb0e730e040e630eb5e10e350b40e13e10e53e10ea30ef8010e7c60e0f800e810e010040e2b60e510e2d10e51e1f0cd1d1f0c0e210e11e851e2d41ef2,0x3b11e021131e531eb231e025e11e63e21e231e13e11e93101101150114011a0a1fd2de01010101e3bc0150110101010e0101101101015e100110e2355301101,0xe13b7b7301010101ecb5141e051e0f831a1a1eb41e061e151ef705e11e4515e11e5f07e11e6f831e10011b50101e05fbb01101fd2df010e01e1011601e001010,0x1101fd2dc00101001e001e2b15e100110e25e101101e1fd164f68f68fd16401010101e75160211caf8301e02f8321ab3a12fd2dd1e5225101d7b101e481e1261,0x245405511221101106136631e26b5b51b7fd2e01e451e2d41e9b4b11eb51e5f3b1e6f3b1e75e11e33553131e23b7b731fd2e01eab510e250e2b90ef003b10e33,0xe530ec30e15e10e310e03e10e53e10ef5010e010e0a0e020eb10e010e620eb2e10e310e046460e52e10eb2e1002e062e042e0a2a220021220e12e10e3220620,0x220220e72002e20110026202bd3bd3022002202e30e2101020202020022002202020e6202343534332662056003f84303e053e0223a3a220031310e131310e36,0x2002202232230e33003003003141414141e204210421e241446464114403644334161334343661166323a32303113e301130121e1311311301e1301e03131121,0x2e212121022102e312212e06424114e03544332191234354332126223a223a2e33223301130112112311311201e1202e212210032320031363e04323a3a32003,0x1310e131310e330303030e63036e10660036303e063e006e1003303363e00e3300303030eff06010026620060e260e036630e0a0e020eb10e030e120e226230e,0x630ec50e040e0a0e020eb10e030ef206e10e370e036630e536630e630e220232324543536565532832011001103003113113002e0626223252e035223e153633,0x22365560305380303e02662e05335363e10202454353532f2a32011001102e2532e0466468468646884e2664848464866b366b384468464668686e08668b0446,0xbf44686864e4848484648484884464489866846b96468b046646b74e264b74664b04866b06b5684464e084468686b7446e0b066b0b746466b76b76b7464e284b,0x4884e08496868684b044684704e384486e048484648744668b07668668686e24e1747474747464474748b048848646878784e08668202e002252e1b1202e002,0xe002e582efa04225e12252e0585e12242ec78782e103305e07011001102326d3625263e058c4553352525e2b7554545b75e1b082a2a8824247725245e12e1b12,0xe002e842242eeb0202e00202e002e232ed676722b02e0686e082e1766ce2e10404204b8b87117fd167bd002a22002e042e040e221220e12e1002e062e0302204,0x20020020e68202e301100242024e1022002202e10e2101020200424200424e424a4a42001e10e11e10e3440440b940440e74004e20110014104e2011001103e1,0xe21010101b8b82c5c5202046406042e0aa226bd22c3c323663c5c50c90404c54c9c5b8b8c9c5c9c54545bdbdc5c5c9f0601100110c9b1c9c9fd167c9c904046,0xe120404bfce0110b811b80110c8cfc8bffd168bfc866b8fd2e10e71e10e4101e10efb1fd2e1fd093fd169fd0930ec4404554166101103636113117e00110e120,0x26060e07e12626c8c8660e0cf70733676730e044045541661011036a6113117e001107b872726767e22626c8c8662cf72733676732e202e002ef30524202e16b,0x86b82272e03e12e10212e00202e202232ed3e12e1302e1303a353e04223a3a2230313130203131202e03232e23232e232322662676723f84323e226262e33223,0x23323e1232312120101e061e051154545e0212606c16fd16bfd16b110101e021121331e1871e133116810101e24fd15e2b82c2f2260c922126fd16c1bf6c8602,1651495277]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[y1,y3,y4c,y7,y0,y2,y9,y5,y4],[y7O,y1,y3,y0,y2,y5,y4],[y1a,y1,y3,y7,y0,y2,y9,y5,y4],[yl,y1,y3,y7,y0,y2,y9,y5,y4],[y1,y3,y7,y0,y2,y5,y0g,y4],[yI,y1,y3,y7,y0,y2,y9,y5,y4],[yI,y1,y3,y7,y0,y2,y5,y4],[y1,y3,yW,y0,y2,y9,y5,y4],[y1,y3,y0,y2,y9,y5,yX,y4],[yP,y1,y3,y0,y2,y9,y5,y4],[y4d,y1,y3,y0,y2,y9,y5,y4],[y4d,y1,y3,y0,y2,y5,y4],[y1,y3,y7P,y0,y2,y5,y4],[y1,y3,y0s,y0,y2,y9,y5,y4],[y0O,y8,y1,y0,y2,y6,y4],[y0O,y8,y1,y3,y7,y0,y2,y5,y4],[y7Q,y1,y3,y0,y2,y5,y4],[y7R,y1,y3,y0,y2,y5,y4],[y1S,y1,y3,y7,y0,y2,y5,y4],[y8,y1,y0,y1i,y2,y5,y4],[y8,y1,y3,y2h,y0,y2,y5,y4],[y1J,y8,y1,y0,y2,y6,y4],[y7S,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,y4e,y4],[y8,y1,y0A,y0,y2,y5,y4],[y8,y1,y3,y2i,y0,y2,y5,y4],[y8,y1,y3,y0,y2,y5,y2j,y4],[y0p,y8,y1,y0,y2,y6,y4],[y0p,y8,y1,y3,y7,y0,y2,y5,y4],[y8,y1,y0,y2,y1j,y5,y4],[y8,y1,y2k,y3,y0,y2,y5,y4],[y1K,y8,y1,y0,y2,y6,y4],[y1,y2k,y3,y0,y2,y5,y4],[y7T,y1,y3,y0,y2,y5,y4],[yH,y8,y1,y0,y2,y6,y4],[y8,y1,yb,y0,y2,y5,y6,y4],[y8,y1,y7,y0,y2,y5,y6,y4],[yl,y8,y1,y0,y2,y6,y4],[y8,y1,y0,yk,y5,y6,y4],[yq,y8,y1,y0,y5,y6,y4],[yq,y8,y1,y0,y5,y4],[yZ,y8,y1,y0,y2,y6,y4],[y8,y1,y0,y2,y5,yc,y6,y4],[y8,yD,y1,y0,y2,y6,y4],[yJ,y8,y1,y0,y2,y6,y4],[y8,y1,ye,y0,y2,y6,y4],[y8,y1,yb,y0,y2,y6,y4],[y1A,y8,y1,y0,y2,y6,y4],[y8,y1,y7,y0,y2,y6,y4],[y8,y1,y0,yk,y2,y6,y4],[y8,y1,y0,yk,y6,y4],[yq,y8,y1,y0,y6,y4],[y8,y1,y0,yg,y2,y6,y4],[y8,y1,y0,y2,yc,y6,y4],[y1z,y8,y1,y0,y2,y6,y4],[yO,y8,y1,y3,y0,y2,y5,y4],[y8,y1,y3,y0,y2,y5,y0r,y4],[y3u,y8,y1,y3,y7,y0,y2,y5,y4],[y3v,y1,y3,y0,y2,y5,y4],[y8,y04,y1,y3,y7,y0,y2,y5,y4],[y8,y1,y3,yY,y7,y0,y2,y5,y4],[y1a,y8,y1,y3,y7,y0,y2,y5,y4],[yl,y8,y1,y3,y7,y0,y2,y5,y4],[y8,y1,y3,yW,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 3371 88 [0x1bf6c8626fd16e60626260646e0062626a6a6260616160606161606a616e036e57b8b87e26ef017b87b86e50fd16f2b82c0fd16b212616fd170060fd2e2bb212,0x7fd171b820404c9b8f3a2b82b824545b8e3bfce011001102b826112126b86c8cf2b82a2ab86c8bffd172bfc8b8e1c3b8b8336b8663161cb2fd2e17117fd174b8,0xb8c322c92c7c32122c366161c32e0aa226bd2b8b8366304044545f50fd2e1c3f50d3f4601100110caf13cad3fd174d3cab8b801010e02024545e1010e0150e01,0x1021211a2127170110fd2e266fd2e3002121271711fd094fd094110110717101010101005010e0154545e07117fd2e26fd2e46fd176fd1771101010e01101331,0xe1771e133117710101e00e044045540e011026261a2127e0011016610202776060e077002726267700bfbf660ce703663044045547b8011026261a2127e00110,0x166172726767e227262677bfbf662ce723663202e202e052e042e10212e00202e202e0a2e032ef60676722f852e036632ea32e136632e602e002ef5052a2e152,0xe041142292e046432e10212e00202e202e0a2e032212eb32e131612e10101e12124545e061e051151101102121e0212b7170110066c1112121261c011fd16ffd,0x16f11211231610e640e040e0b10e010e010e040e040ebb10e210e640e810e240e11e1fd2e5fd095fd179fd0950e210e11e12f690404bdb8b80404bd04fd2e5fd,0x17a002a22002e052e040e221220e12e1002e062e030220b220020020b20e020020200202e20110029202454502122002202282e00e2101020200424200423533,0x44323a3a32001e020e11e10e3430b2404040b20e03003030e040044545011001910343430110011033b93e00e2110110101b8c52b8b82020b866060b82e0aa2b,0xd2262c3b823663b8b80404b8b8c5c94545bdbdb8b8bfce01100110c8cfc8bffd17bbfc80e820e45bb0efd055440e7fd168c8fd0b9c80e250e55e10ee50e1640e,0x13406020e660e030e14545006050fd2e600554c6c640e7c8c80ee40e0fc20e010e050e0d10e0fd2e60e3c60e950e290ef4055c65c65f0dc6fd0b0c60e250e15e,0x1302e1304a353344203a3a2230414a30203131202e04242e24242e232232e06424e1239423434324262e33223243234434423230404c92b824545b8b82b82b8b,0xfce01100110200611212600c8cf2a2ac8bffd17dbfc8b8b862bd2c3b836630ea5bb0ef515e10e250e140e25e10e5fd2e7fd096fd17efd0960ef1010e1caa0e12,0x20e0ca0e020e480fd0ab0e34545e0005050fd2e80e9fd2e966fd2ea0e1f76f760e210b70fd0b80e7f7640e1340e0f760e030e55050fd2eb004545e0fd2e9c6fd,0x2ecc6fd17ffd1800eebb0e8c60e0fd2e80e0f3f0010e0d10e0fd2eb0ee1c70ef601e1fc3fd097fd182fd0970e3190e11e12fd2e7060fd2e9f6c0404b8b8fc3fd,0x17f0ef005bb0e830ef605e10e1fd184bfbffd1840e450ed55440e96a0e122050e060e020e46030e145540e74c66455006050fd2ef0e3bfbf0ebc60e0fd2ef0e0,0xfc40e010e050040e690e5500d10ef605e1f0cbfbff0c0e250e35e300220022020202020e6202e152e0a0e22a220e12e1002e0a2e032252e0056002f852023663,0x220e122002e230e26030202202e202e052e042e10212e00202e20202a2e032ef804e12292e046432242e932e134642e10011411010dc001e10e41e1001e8d1,0x1e0fd2f00e2c605051021011050501010e2101010101101e3f0dc6fd0a1c60110110101e204045e015221152215220101e60110f0d001e3c600c61fd2f1d1d1f,0xd2f211f0d1e3c61e0c6d2d21e5fd2f311cb1d21fd2f41046c0060466f4322b8fc3b822b8b8220404f43c5f9fc5d1d10110f4300611fd2f511600fd2f111fd2f6,0xc6c6f43c6f0dc6c6d1f0dd1c6f43b8fd2f7b8fd2f8b8b8fd2f9fd2fa66f4366f0c0e7bb0e8c60e0fd2fb0e410e1190e0d10e0fd2fc0ef001c70ef601e1fd2f7f,0xd0a3fd187fd0a30e4190e11e10eff2101001e1fd2f8c6f09c60e7190e310e010e01e4501101e101e2010e01e10e2404050101040011001404040101010101010,0x11001101010cb1e10f471fd2f31e2f47fd2f9f47fd188f471e00cb110cb1e0fd2fd1e0fd1881149901101f471b00191091b01b00e2404090090040404040e24,0x40110fd2faf47fd188f4701010011411010d0001e1001e0c61e0fd2fe001e1001e50e5505051011011050501010e2101010101101e1f0cd1d1f0c0110110101,0xe4515131151040411513551e10101e0cb11f1ffd2f1c6fd2ffc6fd2f41f1ff1f1e10101e2fd2fd110f0c01e00d101e2f0c1e0d11e0d11e2d110ef8010e7c60e0,0xbc0e710e0bc0e0bc0e910e91e1fd300fd0a6fd18afd0a60e210e11e10e290e2f9b0e3c60e0fd3010e290e2fd3020010e0d10e0fd3030ef0010e6bc0e910e2bc0,0xe11e1fd304fd0a7fd18bfd0a70e210e11e10ef80b00efc010e310e0b00e0d10e0fd3050c60e2b0b011c6b0f0dc6fd0b3c60e2b00e29b01b01155150fd0ab450f,0xd0ab455c6c65fd0abb0d7d752115f485d25fd0ab10bc410bc411c611bc1e6bc1bc1e0b001e1b00c6e0fd306fd307d2d1d2d1fd308fd309b0b011c6b01c61e0c6,0xc6f0dc6d2e0c61fd30a1e0fd30bb01d21fd30cfd30d1d21fd30e1011491e10dc101e2011f0d101e091e10fd30f1e4d1f0c1e1fd310fd3111e15c6c65151121e1,0x5e11ef70c61f0dc6fd0b5c61e8fd3121e1fd2e5b8c5b8fd31306469606fd314b84f0dc6c6b86e0f432b8fc3b8f02f0c66b8fd31506460c54f0dc6c6c5f91b8b8,0xc5fd300c5fd304c5f0c66c56d1d1fd316061b8160fd317fd30761fd31816fd319c6e0f0dc6b8c6f0dc6f0dc6e0d1f0d6d1c6c6fd31afd31bb8fc3b8fd31cf0c6,0x6b8f0c66f0c0e8bb0e2b10e71c70eab60e0fd31d0ef301010e2101001e1fd31ac6f09c60e210e010e0100190e1190e010e01e20e2c60900900b10190590f0909,0xc60bc00fd31e0fd31f001010bc0bc0110fd30a11c6fd31bc6f09c61990101fd3201f0914991e2f471b019f3f1b01b014415454591194545414141e2414fd30b,0x11f47fd31cf47fd188f47fd3211fd18810ef60b00eff0c60fd3220e390b011b0f0cbfbff0c0e310e0b00010e2b000d10e1b0b01bfb0115515f1f5fd0b8b0f26f,0x2650fd0b8450fd0b8453115f3255d155fd0b81bc1bc1e20bc410bc41e3bc11bcb011b0fd323fd307f1fc6fd324fd325f1fc6fd30cfd30d11fd312f1ff0cd1f1f,0xd1f1ff1fb0011b001e0fd3201e0fd321b0b01d1b01d1e01e2d1e01e0011491e10d0101e201e1c6f0d1e1fd326fd327101e091e10fd3281e2f0c1e15e1151e45e,0x11ef30fd30e1e1f0cd1d1fd0ad1edd10e06043040e445541c6c640ec706020e660e03006070fd3050077c8c80e11221e02662662112030484050434356865330,0x40455616151fd2f0154545e00c60c6fd18ffd18f0101e00101e26fd3294bf6c8602fd313fd1900e760e0a0e020eb40e030ef206e10e360fd3140e16e10e56e10,0xe92b8c22c9206024fd15ff2c60fd315fd19126620602fd3296fd3161bfc860fd1922b82c00fd193fd18f2662fd2f516fd194c32bd2fd2e76060fc50402b82fd2,0xf7fd1950e210e1ca40e1220e0f2a0e020e480fd0ab0e34545e0005050fd2fb0e9fc566fd32b0e1fd0bafd0ba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6:List (List Nat):=[[y8,y1,y3,y0,y2,y5,yX,y4],[yP,y8,y1,y3,y0,y2,y5,y4],[y8,y1,y3,y0s,y0,y2,y5,y4],[yD,y1,y3,yb,y0,y2,y5,y4],[yD,y1,y3,y7,y0,y2,y5,y6,y4],[yD,y1,y3,y0,y2,y5,yc,y4],[y4f,y1,y3,y0,y2,y5,y4],[y1B,y1,y3,y0,y2,y5,y4],[y4g,y1,y3,y0,y2,y5,y4],[yD,y1,y3,y7,y0,y2,y5,y4],[y1,y3,y1E,y0,y2,y5,y4],[y2n,y1,y3,y0,y2,y5,y4],[yO,y1,y3,y0,y2,y5,y6,y4],[y1,y3,ye,yb,y2,y5,y4],[yw,y1,y3,ye,y0,y5,y6,y4],[y1,y3,ye,y0,y2,y5,yc,y4],[y1,y1D,y0,y2,y5,y6,y4],[y1,y3,y0,y2,y2o,y5,y4],[y1,y3,y0,y2,y0j,y5,y6,y4],[yo,y1,y3,y0,yg,y5,y6,y4],[yo,y1,y3,y0,y2,y5,yc,y4],[y4h,y1,y3,y0,y2,y6,y4],[y1,y2t,y0,y2,y6,y4],[y1,y3,y0,y1o,y2,y6,y4],[y1,y3,y0,y2,y0r,y6,y4],[yH,y1,y3,y0,y2,yc,y4],[y1,y3,yn,y0,y2,y5,y6,y4],[yA,y1,y3,y0,y2,y5,y6,y4],[y1,y3,yb,y0,yk,y2,y5,y4],[yq,y1,y3,yb,y0,y2,y5,y4],[y1,y3,yb,y0,y2,y5,yc,y4],[y1,y3,yb,y0,y2,y0P,y5,y4],[y0D,y1,y3,yb,y0,y2,y5,y4],[y0D,y1,y3,y0,y2,y5,y4],[y1,y3,yn,y0,y2,y5,y4],[yA,y1,y3,y0,y2,y5,y4],[y1,y3,yb,y0,yg,y2,y5,y4],[yw,y1,y3,yb,y0,y2,y5,y4],[yZ,y1,y3,yb,y0,y2,y4],[y1,y0,yU,y2,y5,y6,y4],[y1a,y1,y3,y7,y0,y2,y6,y4],[yF,y1,y3,y0,y2,y5,y6,y4],[yF,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y6,yp,y4],[yl,y1,y3,y7,y0,y2,y6,y4],[y1,y3,y7,y0,yk,y2,y5,y6,y4],[y1,y3,y7,y0,yk,y2,y5,y4],[yq,y1,y3,y7,y0,y2,y5,y6,y4],[yq,y1,y3,y7,y0,y2,y5,y4],[y0x,y1,y3,y0,y2,y6,y4],[y0o,y1,y0,y2,y6,y4],[y1,y3,y0J,y0,y2,y6,y4],[y1,y3,y0,y2,y6,y2u,y4],[y1C,y1,y3,y0,y2,y6,y4],[y1,y0A,y0,y2,y6,y4],[y1,y3,yW,y0,y2,y6,y4],[y1,y3,y0,y2,yX,y6,y4],[yt,y3,y0,y2,y5,y6,y4],[y1,y3,y0,yk,y2,y5,yc,y4],[y3,y0,yk,y2,y0N,y5,y4],[yt,y3,y0,yk,y2,y5,y4],[yt,y3,y0,y2,y5,y4],[y4i,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y1G,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6:LN true stop_T 8 stop_d_8_6:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 4787 43 [0xe210b7080e7fd0b840e1340e080e030e55050fd2fc004545e0fc5c6fd32cc6fd196fd1970ee6042020e445540e71c6640e270e060e020e460377006070fd322,0xe3bfbf1221e00204b7405042e056c0652266211236630404554545e0616151fd2fe1511011001100c6601e1fd193fd19312e202012b10a02e11ab3a2e01e121,0x2b42e0161bc21022b10202e012e30405212e0012002212202c923212e1c9221060226bd22c3c32c35720110212fd32df6d1e0313161bc1e4b41e001013b10102,0x32113b5113e01e4023b101021e03404053312f4223fd19930101e001e0031e031e0002a22002e052e040e221220e12e1002e062e030220b220020020bc0e0200,0x20200202e2011002bc2027575022002202e10e210102020e810e010e0a0e020eb10e010ef4045450e310e045450e5fd32efd0bcfd19afd0bc0eb32320032353e,0x4323a3a32001e10e11e10e3330b2303030bc0e03003030e030037575011001bc103e2011001103e10e21010101c32e2020bc260202e1aa2c9b8b8fd32e2c526,0x2e03e12c50202c92e35254272c52e00120022122002323f6d220e6b10e0b20ef30504002e10e370e07e10020e5b10e560e030e52e10eb2e10074c850e1221af0,0xa22001e10e11b01b111070c838686b03020202020e62022f007200110e01b010b0787b001200cb22b002f002f0007007001010101022045342aa2011030bb31,0x131130bb3e111311388003e1020200306303008336832626223cf730cf0cf003603cb303cb3e283832efa052e4b011b022b32e08e12e192e3b32e7b52e312ef0,0x8818182e281e06aa1e5001e10101401808008b011711801086681168181161b911b7161b716113130202116565b0840408b0116631130308d3fd32f08083e08,0x6b568336116882a2ad4d40101b0b7b08b701b070611661e1212e2121221212121121212122c642101e002401e1250bb141bb12e00454521212f0d21212c62212,0x212c62c621e221eb2cb112fd0ea1e4212e2121210221b1101b22e312122beb0be2b01e24112e0021e029484b021be2be120bea22bea2f4922122be2be101e00b,0xea21e021e2201e0b111210131e0611212102021e2212e0114543421323220a2a3113212622010a1e730bb1e330bb3131e33182211313113311381e000161e561,0xe20101b0840180800aa811681167118010bf1e1b71611b7b911681e3516181e32121d3fd330212133116b51133020211b081842408b01161812a2ad4d401011b,0x7b91101e0061e061e001101250124012a0a2bc0101010101210a210126012bc020201202bc0e22020202255200110e25e101202112112c02c001010101e35151,0xbc1bc1e6bc1bcc05c05b0fd331115dc5b1115bbc05c05b011c0b4b411c0b4c0e11e1b01c01b41c0101010101010101010e2101010175750401e1050dc00110e2,0x75750bb1a110a071e001e3c0e101101e00a110711061101010101e331313131e33411341e23bc13bc6e2f57115fd2f0345564353e1f7d66f7d381163bb6ab7c1,0x3a81163dc66dc33711871e33116113b41e0a661e03b416b41e35cd1b463e01e26e01b93c016b46b5163b9131313131e23131131136e211535563236563581163,0x6ab73a36d463d431b013b016b01e10202e752542b10f6efd2f12262e4012020bb221221206266232e63b52e0c3c32fd332c3c3fd333262323e20220a53423aa3,0x21011030a31131130bb3aa3113113b5b5223e2232fd19efd2f23263232236f133262623233f13f133fd334f13f13fd335363e5b53b530101e121211fd3362114,0xbe0556212151b0112001e0212a0e01e1ca0e01e1be0fd332f09f09fd3342a11212a11be11befd0befd0be11211b4112b0161e2cb11221e02e0161221b3b31aa,0x2021ab3a12211211b4112161b00101e44540551151fd2f31b01101e1ca0b001e1f000fd333bfbffd3351e2f00fd0bffd0bf1e1cb11313118f18b4f181212116,0x36355fc6fd2f468b568e062625511811b083381b46163232b5e0262a3a3b56b568338b086181b462ad3b3282ad4b5e0d48b4b48b01b01b0b52b721b5b52616b7,0x1661b7b4112e41fd3372e3ca42ca261a512e612102e012e18282e112e0a2a1b32e182e3a8161212e1a5561212e0acaab32e0a2e086680202e1070ca2ca2e1001,0x2e0022722028282e1ca2e182280e850e040e0a0e020eb60e030ef2027720e370e07e10e120e228280e92e202e002ef3052bb242202e16f6e6f6e22b52e03e12e,0x10212e00202e0b12e102232e83b52e53e12e1302e1303a353e042233a3a232b530313130203131202e03232e23232e2323226626fd19e6fd19e23b5323e22626,0x2e333223323323e1232304041e02124040b086565b58112008bffd33828280e0110081716036632ab0b3282a8e1b06116b5b56621121e0661b7b712211516122,0x18fd3391e12e01ab3a1221121121b50101e04340b0818b5b011011001e16036638181e26b5b51e06b7112211581b5626e01828268ab31a281e12e01212e31221,0x21212121225562326562561156e1211212826626b728126b026b52b56b71612aa25262525225252525e0255232322a2a2a2a2c0aa25aa22a22a2a2a506560250,0x6655260bb5e0bb62e00366a2c05e12c05e136636e02c03626353366332e36c022bd622bb22d02b82c0226226623dc2e262562c026fd2f52e2126221122662323,0xfd1a022062b1260164b1620022aa20110606611bd1160bb2e0a113c0bdc3bdfd32d2c326fd2f6bd2bd62c0226e12626e0fd1a166c0c3c3c0fd33ac3c3fd33bbd,0xbd6e1366360262b122660b2bd466202e16a6a226061616020661b1bd12603a616633bd2bd2e2c22c222c222c22323226bd2bd6bd6266bd26bd6bd32626262262,0x26e0fd1a126362c3c3236632632360404fd33c2b8245c054b845b8b822bdb86b8bdb8b8fd33dbfce0110c311c320cb611211606c8cf2a2ac8bffd1a2bfc8b8c3,0xb8b8226b86b8bdc3b83663c322fd33ebdc3f50fd33fc3c3bd021c366061c32fc72aa2e0bdb8b8c3c3663663040445c054c075f50fd2f722f4ef460110c311c3c,0xaf13caf4efd1a3f4ecac3b8b8c32fd3415762fd2f8fd0e301200110fd33211fd33af4926bd2b8c3e10404c92fd3422c9fd343fd3442f60fd2bd4545bd2bd2f6c,0xe0fd0e3f09f0920061121260e01100110bebe2a2abef09f49f09bec3c32c766bdb823663b8c3c3b826261226bd2fd0e354fd2f9bbbb11bbfd33311fd33bf58b8,0xc3b8c3b822c9bdb82e0b8bd122b866161b82e0aa2b8b82b866bdb8236630404fb0b84545b8e1fd2fab8b8bfce01100110f00cff00bff58bff00b8e0bb0110114,0x114011a0a140101010101e001e001140114011014011014001010011011011014e200110e24e101101e1fd33cfd0c2fd1a5fd0c20110110101e20e2404090e0,0xb10bb104b1040404040e210104040110b411fd0c3fd33dfd0c3fd1a6fd0c30b410190101b41b4102020104010402020e220202020455440524544200110e2454,0x52110701010a0b41101c860cb86068fd3450112102b412c8b4282801010101b4181040404040e2101010401040404454500110e345544054454430110b411b70,0xcbb7ab7fd3460a3b7b730101070106010110110b411bf6013b41bfb41e101101150114011a0a1bc0101010101e001e00116011bc0150110101010e0101101101,0x1454500110e2454501101e1fd33efd0c4fd1a7fd0c40110110101e35151bc1bc1e6bc1bc75757c1115bb5b1115bb75757117b411b4fd33ff4ef4efd1a81b41e,0xb47171b41f4e1121221242124212212121212121212245574252557257fd1a9115fd2fb2e075752112bb1a21772b41121ca62fc786268fd34727127721121ca,0x28fd0c72fd0c781e17171b4181131313131e33411341e3311375757fd1aa115fd2fc345574353e15573571173fc7b7ab7fd3483ab411b73b7fd1abb73fd1ac3b,0xb11771e33717713b41e1d361e0311f4e110110110be010e210101010011001101015bebe500110e05011050fd1ad0e05e10be100cbbebe110be1fd336bebe11b,0xebefd341bef6bbe01010101001100110101e10cb110f6b1e0fd3491e0f6b1e2311fd3491e00101e06113151b04040558116cb1fd332befd34abef59fd1af1e2b,0x41e00301e00601e031e061e401e00b001e001e00f091e0f091e047470e01010e110e610e047470e01020ebfd342fd0c9fd1b0fd0c90e3b20e2b10e510e010ef7,0x1b10eb7bebe50e01010e110e210e075750e0be010e7fd343bef6bbe0e5f560e510e010ee5050be0b20e6f6b0b27bebe5011001f5610f5675750be100be10fd34,0x4bef6bbe0e21010101002e1002e052e040e22a220e12e1002e062e03020202020e6202e0b02e00110021202787800220e122002e10e210102020eab10e0b20eb,0x7e10e05040e570e03e10e0a020e73e10e5b10e410e9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7:List (List Nat):=[[y4j,y1,y3,y0,y2,y5,y4],[yq,y1,y3,y0,y2,y5,yc,y4],[y1,y3,y4k,y0,y2,y5,y4],[y1,y3,y0,y2,y4l,y5,y4],[yP,y1,y3,y0,y2,y5,y6,y4],[y2q,y1,y3,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y5,yc],[y1,y1F,y0,y2,y5,y6,y4],[y1,y3,y0k,y0,y2,y5,y6,y4],[y1,y3,y0,y2r,y2,y5,y4],[y4m,y1,y3,y0,y2,y6,y4],[y1,y2v,y0,y2,y6,y4],[y1,y3,y0s,y0,y2,y6,y4],[y1,y3,y0,y4n,y2,y6,y4],[yB,y1,y3,y0,y2,y5,y6,y4],[yB,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,yc,y0Q,y4],[y0E,y1,y3,y0,y2,y5,yc,y4],[y0E,y1,y3,y0,y2,y5,y4],[y4f,y1,y3,y0,y2,y6,y4],[y1B,y1,y3,y0,y2,y6,y4],[y4g,y1,y3,y0,y2,y6,y4],[yD,y1,y3,yb,y0,y2,y6,y4],[yD,y1,y3,y7,y0,y2,y6,y4],[yD,y1,y3,y0,y2,yc,y6,y4],[y1,y3,y2g,y0,y2,y6,y4],[y1,y3,y0,y1v,y2,y6,y4],[y1,y3,y0,y2,y6,y2d,y4],[yJ,y1,y3,y7,y0,y2,y6,y4],[y0G,y1,y3,y0,y2,y6,y4],[y1,y3,y1E,y0,y2,y6,y4],[y2n,y1,y3,y0,y2,y6,y4],[y1,y3,yY,y0,y2,y6,y4],[yO,y1,y3,ye,y0,y2,y6,y4],[yO,y1,y3,y0,y2,y6,y4],[y1,y3,ye,yb,y2,y6,y4],[y1,y3,ye,y0,yg,y6,y4],[yw,y1,y3,ye,y0,y6,y4],[y1,y3,ye,y0,y2,yc,y6,y4],[y1L,y1,y3,y0,y2,y6,y4],[y1,y1D,y0,y2,y6,y4],[y1,y3,y0,y2,y2o,y6,y4],[y1,y3,y0,y2,y0j,y6,y4],[yo,y1,y3,y0,yg,y6,y4],[yo,y1,y3,y0,y2,yc,y6,y4],[y3Z,y1,y3,yb,y0,y2,y6,y4],[y4o,y1,y3,yb,y0,y2,y6,y4],[y4o,y1,y3,y0,y2,y6,y4],[y1,y3,y1E,yb,y0,y2,y6,y4],[y1,y3,yb,y0,y2,y0P,y6,y4],[y3G,y1,y3,yb,y0,y2,y6,y4],[y0D,y1,y3,yb,y0,y2,y6,y4],[y0D,y1,y3,y0,y2,y6,y4],[y1,y3,yn,yb,y0,y2,y6,y4],[y1,y3,yn,y0,y2,y6,y4],[yA,y1,y3,yb,y0,y2,y6,y4],[yA,y1,y3,y0,y2,y6,y4],[y1,y3,yb,y0,yk,y2,y6,y4],[yq,y1,y3,yb,y0,y2,y6,y4],[y1,y3,yb,y0,yg,y2,y6,y4],[yw,y1,y3,yb,y0,y2,y6,y4],[y1,y3,yb,y0,y2,yc,y6,y4],[y1,y3,yb,y0,y2,yc,y4],[y1z,y1,y3,yb,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7:LN true stop_T 8 stop_d_8_7:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 5227 15 [0x1212001e051e04121a1a12001e10e11e10e310101010e61017b77b0011001e003e0b03e0011001103e10e31001001001e43311616181e2b41e4b5b51e00301,0x16b511331e10101e251fd2fd1b0454055cb1fd333f00fd34bf00f86fd1b21e101e00b0b01e001e00bf1e0bf1e02e202e002ef10025242e3411422b02e048482e,0x10212e00202e202e062e032212ec81812e1141414141e204210421e24144b74b041144035443341b01334343b011b7323a323a3113e3011301e3311311301e13,0x1e03131022025240e0a2020bb22122120bb2e1112e1b0b92a212e10202b02002062020e120cb2e00cb2e3b0b9232ce720ce0ce26262b736630032320074bf50,0xe1bf2b0abfab02001e10e11b01b1110701e1bf633030303030e63037b07b000110e01b010b03bf73011001103bfbf307007001010cb101b0131313131131131e,0x6313b0b7b7b03353e0b011b031b013e5d43e0b0b011b9b73311b03e4b53131e03e391e53113e011313e01efb04545101e001401e250bb141bb1e1045431e2cb1,0xe2cb1e13d1d131ef40f0c1e0d11e031e10202e9542112212e4012020bb22122120bb2e1112e11b90a2312e81b92321121e12121213161e70121b1101b2121e94,0xb04b0141e201e694b0b043b0121a121a1e53f09f093101e20101e0b11e10101e061ecf591e101101150114011a0a1bc0101010101e001e00114011bc01010101,0xe210101101bc5e100110e2355301101e13b7b7301010101e55151bc1bc1e6bc1bc8585b0fd34c115d05b1115bb8585811c0811c08e11e1b0181b4b418b41121,0x22124212422bc22bc121212121212245564252fb766fb726f4a115fd2fe2e06e1211271121b772b41121662bb6a26b7c12112162b4126b42d0626d01e1b7161b,0x716101010101010101010e2101010175750401e1050d000110e27575071a110a01101e18e101101e001e00bb110611010107101e502202524220120206221221,0x20bb2e1aa2e1b5b522a22112e5fa0fd2ff2262ecf46b92e032f46f462fd34af46f46fd34b26262b73663202e202e052e042e10212e00202e202e1a2e13b42ef6,0x6fa06fa022fa02e036632ec32e136632e11e3fd34d1e131e034b0436115b03313c8d338116d331331e4331e431e4313101e033113b511331655686683e01131,0xe4b03b53030311b033070b033b03d3d33d33030113e2b0301370311331e00e850e040e0a0e020eb10e030ef207e10e370e037730e53f76f7630e630e1212a242,0x12455257421127112177241a21bcb12bcbc626bcfd34e12bc1fd1b522122121bc212bc12bc1bc2121225727bc115bc2e0757521272bc12bcbc2f422f421e1717,0x1bc1bc10101010104110511071a0a1101101e001e0071106110101010101001001010101454500110e2454501101e1fd34ffd0bcfd19afd0bc0110110101e434,0x3411345535743bcb7a3ab7fd350371e177341e1bcb11e13bc1fd1b6313131bc1e0bc11bc1bc1e0311375757bc115bc3e15737117bc11b73b7b731e131713bc1b,0xcbc1e15220211b3b10aa12421ab3a12bc1e122161bc5101bcb101e421124540551122110110f421fa1f7ef7efd3521e2f42f7ef7efd3531c3c3bdc522021bc66,0x61bc2bc2aa2fd294b8b8fd34f223663c5c50404fd298c52c3c3245f0754c575c5fd30022f7ef060110fa1f071e0f07fd354fd355f42b1f42f7ef6df7ef421e0,0x513161bc1e101e0b5b101e0341e16b5113bc51e001bcb101e845403155fa1f42fd356f42fd3531fd199fd1b70101e0f7e1e2f7e11212212a2124212212121212,0x121fd2df212d724557a252557257d7115fd3012e07575211271121772b51121f45a2fd35786268fd35827127721121f452f45fd0d12fd0d1f451e17171b41810,0x10101101bc01011011f56010101011001101101101bc4545040b11e1050f9b001e0050fd3020e04545071a110a01101e1fd359fd0d2fd1b8fd0d201101e001e0,0x71106110110110101e33131f74313f3b1e734113411311375757fd156115fd3033e145574353557357117b411b73fd357b7ab7fd35a3a3b7fd164b73fd1b91e,0x1371177113717713b511f68611311f681e2c3c52e0021c366061c32fd3572aa2c3b8b8fd3592236630fd35b1404c5b1fd11ac5c5fd2c0c322c3fd164c545f075,0x4c575c5fd30422f68f060110c3c31e0f07c3fd35cf45b1f45f68fd11af68f4501101250124012a0a290a010101012101210126012fd35d02501201202f3e010e,0x10210120202254200110e2454501202112112f0f2f0f01010101e2020201047b1017fd35e0402020e22020202047574052bebe200110e27e121107e1b007760,0x67fd35f0be202be2be2be2be01010101b0181e0bc4bc41174c85c85741e0af00ac8b07a1e17e2c8fd360b06c86b0b017171bc1bc1e6bc1bc7f007c87b0117b0e,0x17b07b07117b0f5811b0f00f58f00fd0e9f001711717171b01b0102020104010402020e2202020204757fd361647b105266200b860e2366327f850660771017b,0x37f840620262626230b80b806033663022047746e02aa260a1b7190c811800737367670e17e0cf667c87c8037606767768c8220770b7b083134343134853564,0x316a3ab793a6131773fd36081318fd3623776373736373737373e26e2f84767fd3053e16b063b076cf686863fa266fa237cf7cf3766733fd36366fd1bb312122,0x12212e21212121212122b05b0252b3b32b0b011b0b02e0b088b022b0b492121b3e021b0121b0b028b52b5821fd364121b0b0b3e028281e1b0b0181fd365b0fd3,0x66181b007060e26070e2707060707606e10760e16e17790077b5060a07070676067706a7e00a8b0686b06e10707e09b7b066b0b71e2491496e016a1ab71e17e0,0x1414141414141e2414474746468e046b046b01e0711c876e1b78fd365116fa26e1b716113130202116565b0b04b04088b0b01166037c8d3fd3670b07c83fd360,0xb011b03b06b56b03fd36361162a2a8b0fd3668b0d4d40101b0b7b0b0b7661e066101101240124012a0a2401010a0101210121012401240202012024001010012,0x21012024244200110e24e1012021212f352f3501010101e341414141e64144c6454b1114949115bb4545b011c6f0d11c6f0dc6fd0eac61e1b01b01fd3681fd0,0xea1e3bebe1e7b11e0fd3691e74beb0beb0b01e441b11e251bb1914b04b011be1be117bea11bea1f49be11bef49befd0ebbe1e3bea1ebfd36a1e061e441414141,0xe34411441e24414e0646491149448544353e046438116376ab7f853a81163fd1bc66fd1bc33711661a1e13116113fd36a1e18fd36b1e03fd36c16fd1bd1e3491,0x497e06e01e26616b71414141414141e241446b046b047478e0464676ab76a8116e2711bf1e0b7fd36d16fd1bd1e45fd368116f261b01121e0d3fd36e21e03fd3,0x6a1e36b5113fd36c121211b0b0114b04281b0b011612a2a81d4d41e2b7fd36d1161e2612e052622422bc212121f8126282122d70212e01221255052112e10120,0x212fd04f28212122828122a212e04221a2a121212a21212120212e0d72212e011212255052112e10120212ca2ca212122ca2fd1be10110a250124012a0a2b401,0x101010a2101210126012fd36f020201202fd11a00101001202101202d7255200110e25e1012021212f452f4501010101e22e0d722fd37020202e15622b0be0b,0x2b0b02e112212ca2b0f5826282e01fd37222072be28282b0212282881e5fd3732121d74ca4b0cab01161b31a51fd374221121fd37221e0ca17c81fd375bfbfc,0xa21fd3642121b4a2a1b31e0c8cafd0dc221e2afd376161fd37712e35f48226d722722b02121f4926282e4b042b02112e31121fd37921282821212282811221a5,0x561e121acaab32e0a11b3ca66fd37a0bc0bc117ca70cab0e02211207121fd379cacafd37bcafd0d8ca2b0b02caca11cacafd0d8cacafd37cca010404010a7505,0x74011a0a7b40770a11017b30776067fd37d070707070e21010707e200110e27e10711fd1bf0ca11cafd1bfcafd0d8ca07101b00101b01b012e852f4862d722f6,0xe62f6e2f6efd3062e1622fd37e212b02662b52e0fd3752fd37b2626b5223fd37f2f142c32e0b5b522b7b762fd0692212421242e1f932fba2fa12c32323224f6e,0x5fd380c164f6eb12526626f6ef6e6f6efd3072e036632fd381fa027fd382121fd38376e03fd37fb52626262626d4b5b52b53d4fd384c3c3fd385366336631221,0xa556e12b5ab5ab52b5ca1186aa1b71b5b52283ca38ca6ca63ca8fd19efd30822f13f138ca8ca6623fd37f626b58ca6f13f1362b52b5b5cab7fd386b5b7313434,0x313a853564316b5a3ab7b5e0378131873a6131b5b53fd37fb563fd06c3b7363f793fd2c33fd3523f133e26e2fd19efd19e6fd19efd3093e16638686b56f1363f,0xd1c16b56b5b53fd387f13f13fd38836633fd38966b530101e121d711fd38a21145be05561d7112121151fd30ab01e02071e0211a0a01e1ca07bebefd384f09f0,0x9fd3872a11211a11be11befd0befd0be1e1b0161e2fd38b11221e05f48216d71211b3b31aa12721ab3a12b01e261b01e74545e01151fd30bb01e5ca1b0f001fd,0x385bfbffd3881e2f00fd0bffd0bf1e1fd38c104041e02124b040b0b06565b0b08811207cabffd38d2bffd38eca0701106636632ab0b32b0fd38fa8b0b08b0611,0x6b5b566b011b01e0661b0b7fd390b5b71221e05fd391116d71211cafd3921e12fd39321ab3a12fd3941e4b51e34b043b0b01181b5b01e361366381fd3651e26b,0x5b51e06b7113131e0212fd353f18b4f1811656355fc6fd30c65628e05511b011b023b5e1266a3a663b56b56ca3fd389b0b02ad3b32d3fd37ea6181b46d4b5e0d,0x4b01b01fd38bb4b4fd38cb0b5661e0661b7b46f18f1868f18fd1bef18b7f7566f14f18f94f18fd2c4f18b7f18b7f18b7fd2e066b5f186fc6f3268366fc666fc6,0x6fc6fc66fc6fd30d6b5b56b7266b566fc68b4b48fd3778fd37cb7b5e16e0ab76b56e0b7fd3868fd366686f14b76af14b7fd3956a66d4b5b56b56d4b7fd396fd3,0x97b7b7fd39066b5b7b7b4b51e15886e016b4ab31ab7b51e1b7b4b515161b71b711611b71e261b76556536656656fd1c2115fd30e6e11e0811cab76e1b78b0116,0xb066b56b56b7161]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8:List (List Nat):=[[y7U,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y3t,y2,y6,y4],[y1,y3,y0,y2,y6,y0M,y4],[y1,y3,y0,y2,y6,y0M],[y1A,y1,y3,y0,y2,yc,y4],[y04,y1,y3,y7,y0,y2,y6,y4],[y1M,y1,y3,y0,y2,y6,y4],[y1,y7,y0,yU,y2,y6,y4],[y1,y0,yU,y2,y6,y4],[y1,y3,yY,y7,y0,y2,y6,y4],[y0F,y1,y3,y7,y0,y2,y6,y4],[y0t,y1,y3,y0,y2,y6,y4],[y1,y3,yn,y7,y0,y2,y6,y4],[y3w,y1,y3,y7,y0,y2,y6,y4],[yF,y1,y3,y0,y2,y6,y4],[y1,y3,y7,y0,yk,y2,y6,y4],[y1,y3,y7,y0,y2,y6,y0g,y4],[y0p,y1,y3,y7,y0,y2,y6,y4],[yq,y1,y3,y7,y0,y2,y6,y4],[y3,y0,yk,y2,y0N,y6,y4],[yt,y1,y3,y0,y2,y6,y4],[yt,y3,y0,yk,y2,y6,y4],[yt,y3,y0,y2,y6,y4],[y4i,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y1G,y2,y6,y4],[y4j,y1,y3,y0,y2,y6,y4],[y1,y3,y0,yk,y2,yc,y6,y4],[y0f,y1,y3,y0,y2,y6,y4],[y0f,y3,y0,y2,y6,y4],[y1,y3,y1c,y0,y2,y6,y4],[y1,y3,y1c,y2,y6,y4],[y1,y3,y0,y2,y6,y1d,y4],[y1,y3,y0,y2,y6,y1d],[y3K,y1,y3,y0,y2,y6,y4],[y1,y3,y2i,y0,y2,y6,y4],[y1,y3,y0,y2,y6,y2j,y4],[y3L,y1,y3,y0,y2,y6,y4],[y1,y3,y4k,y0,y2,y6,y4],[y1,y3,y0,y2,y4l,y6,y4],[yq,y1,y3,y0,y2,yc,y6,y4],[y1N,y1,y3,y0,y2,y6,y4],[yP,y1,y3,y0,yg,y2,y6,y4],[yP,y1,y3,y0,y2,y6,y4],[y2q,y1,y3,y0,y2,y6,y4],[y1,y3,y0,yg,y2,yc,y6],[y1O,y1,y3,y0,y2,y6,y4],[y1,y1F,y0,y2,y6,y4],[y1,y3,y0k,y0,y2,y6,y4],[y1,y3,y0,y2r,y2,y6,y4],[y4a,y1,y3,y0,y2,yc,y6,y4],[y4p,y1,y3,y0,y2,yc,y6,y4],[y4p,y1,y3,y0,y2,y6,y4],[y1,y3,yn,y0,y2,yc,y6,y4],[yB,y1,y3,y0,y2,yc,y6,y4],[yB,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y1G,y2,yc,y6,y4],[y1,y3,y0,y2,yc,y6,y0Q,y4],[y0E,y1,y3,y0,y2,yc,y6,y4],[y0E,y1,y3,y0,y2,y6,y4],[y3R,y1,y3,y0,y2,yc,y6,y4],[y7V,y1,y3,y0,y2,y6,y4],[y1,y3,y0L,y0,y2,y6,y4],[y1,y3,y0L,y2,y6,y4],[y1,y3,y0,y3x,y2,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8:LN true stop_T 8 stop_d_8_8:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 5221 13 [0x1101250124012a0a2bc0101010101210a210126012bc02501201202bc010e010210120202255200110e25e101202112112f422f4201010101e201010be01010,0x10101010010010101017bebe5040b11e1050dc001e0050fd30f0e0757507bea110a07be11011be1be1f49befd0ecbe01101e00a11071106110110110101e3313,0x13131e7341134113bc113bc6e2f57115fd3103e145564353f7d656f7d35811681163b56ab7fa03a3f146d46f143d41e1371187113b0116b0113b511661a3b411,0x6b41e35151d41bc1e6bc1bcf7d5d45b0f57115fd3115f57b4f7d5f7d5b011d4b411d4f14d4f14d41e1b01b01b41b41e25b4cd8b4b51e16e016b46b516b7b4151,0x6161b71e2b71b711611b76e2fd1c3115fd3126556526656658116b76ab76a66d466d4b71b01b7b016b01e12e16f0722bd622422f832b82f072c32f0723f81262,0x260212f9522fd35b2625bd2726fd3152e1012021262323fd1132201101260124012a0a2601010101012101210a24012602020120260e220201202626bd200110,0xe2bd6bd301202121262301010101e22526262c52aa26262f072f072f072f072323226e2b12b0662fd398662fd399662566ae02a2a2a2a2a2ae06fd1c426aa6fd,0x39a6e2f0262e0366afd39bfd39cfd39dfd39e366336635aac556655c55c55e266c56a6ab0afd1c4afd1c4a5a6a6ab0fd39f6b06fd3145c1656bb6e0ab055b0b0,0x66fd1c5fd1c56652e10202262fd3a0bd262262b062726fd3162e1122fd1bd262c32fd3a223fa22e066220626262323fd1bb2e56fd3a422bd622722fd1bb262c3,0x2fd3a623fd1bc2e262fd39842426b82e31126621262323fa22201040401004b166006fd31464066a0a660670661016b00a6106e00606060607007007070606e2,0x660e26e106e106e50b80b806606e32e662f02bd262262fd39962f6e26fd3172e1122fd1c62b82fd3a92623fd1c122b52626266226623d423b52e46c022b522,0xb52b82fd3ad2623f142e262562fd0e126fd3182e212622112662323fd1c12261bd64b1bd4661fd3afbd64b16e2bbbd46e0a6a6e21616766b56a616e1bde16bd6,0xbdf7abdfd2c5bdfd354fd355bdc3fd35cbd6bd6bdbd6bd6bd66bd6fd31966c0bd6bd6ecfd1a16e1fd3b0c3c3fd3b16e70404fd2942fd3b2c5fd3b3fd3b4fd3b5,0x2f6afd2c645fd39bb04f6c75bdf6c6f6cbd2fd0e32f6ce0fd31afd31bfd0e3fd0e3f09f092076112116060110fd38411fd3b0bebe2a2abef09f49f09bec3c3b8,0xb83663b8c3c3b81414fd3b6b8fd3b72b82b8c545fd39c54b845b8e0c3b8b8fd33dbfceb811b8c311c32b8fd3b86112116b86c8cf2b8fd3b9a2ab86c8bffd1c7b,0xfc8b8c3b8e1c3b8b83fd3ba6b8663c322fd3bbc3f50fd33f021c366061c32fd3bc2aa2c3f6cb8b83663040445fd39d54f5075f50fc3f43c3d3f460110c311c3c,0xaf13cad3fd1bfd3cac3b8b8c3b822fd3bebdb8b8f022b8bd6121b866161b82b02aa2b8e0f6c36631414fb2b845fd39eb04b845b8e1fd31cb8bbbfceb811b8fd3,0x8511fd3b1f00cff00bff58bff00b8e0c34747040b11e1070fd1c8001e0070fd31e00110e24747071e107011001101e1fd3b2fd0c9fd1b0fd0c9011011f561e00,0x7110711010e01e101e0010101010101e201101e05fd1c901e04b101bea0a1fd3bf0101010101e001e00116011fd3c00115011501bebe0be1bc0101010101e001,0xe0011bc011bc4bebe500110e245450be101be1befd3b3bef6bbe01010101e20110110be01011b1010010010101017bebe5070f561e1050fd1ad001e0050fd31f,0xe0757507bebe110be0be101be1befd3b4bef6bbe01e20711071e201e00101e35fd3c115f561bebefd3c21e6f6b1fd3c37bebe57f56115fd31d5f56fd1ad7575,0x7be1befd38abe1befd3b5bef6bbe1e17171fd3c41f6b12121212121e05dc21e04b121721bea21e021bea21e02116211fd3c51212e21212121212122beb0be2b0,0x1e32e0787b021be2be121be2be12be2be1e90303030301047b1017fd3c6040e210103037e10475740500110e23773077a7fd3c70a0110b011b73b7b7307e1b01,0xe00101010131b01ea5d01e14b11e0a1a1fd3c81ef0071ef207b77b01e4313b0b073b01e53b7b731ef10f3b11fd3c41e00101e061f26113131151fd3204540b01,0x55b0116fd384befd3c9befd38b1f59fd1af110371e00661e231e061e001e00b071e4f091e2f09101101140114011a0a140101010101e001e0011401140114011,0x4011401140101010101e001e001140114e200110e24e101101e1fd3b6fd0edfd1cafd0ed0110110101e341414141e6414454549114959b445457117b411fd0ed,0xfd3b7fd0edfd1cafd0ed1b41e097171b41b411212212421242124212412121212121224554a25245544254911492e04545211271121c8a2b51121c8a2fd3b886,0x268fd3ca2b01121c8b02b41121c8b42fd3b98fd0ee2fd0ee8fd1c71e1b0181b4181141414141e6414454549114959b44545b011b0b411b4fd3cbfd0eefd0eefd,0x3cc1e1b01b01b41fd0ee1141414141e74411441144114e05454911493e04455443544554435b011b7b411b73fd3b8b7ab7fd3cd3a3fd3bab7fd0f3b7fd1cb3fd,0xf31e13711bf6113b011bfb0113b511bf6113b411bfb41e341414141e6414454549114959b44545b011b0b411fd0f3fd3cefd0f3fd3cffd0f31e1b01b01b41b4,0x101101150114011a0a1bc0101010101e001e00116011bc0150110101010e010110110101454500110e2454501101e1fd3bbfd0effd1ccfd0ef0110110101e321,0x22124212421221212121212121224557a252557257fd1a9115fd2e82e07575211271a21772b51121caa2fd3bc86268fd3d027127721121ca28fd0f02fd0f081e,0x17171b4181131313131e734113411311375757fd1aa115fd2eb3e145574353557357117b411b73fd3bcb7ab7fd3d13a3b7fd1cdb73fd1ce1e137117711371771,0x3b511d3611311d31e201101140114011a0a140101010101e001e0011401140101011014001010011011011014e200110e24e101101e1fd3befd0f1fd1cffd0f1,0x1010101e3212212421242e112121212121224c8544252f00424b0114b02e0484b0211271121f00a271a21c8b02b086268fd3d221121f002b012f00b02f002f0,0x1e1b0181b0181141414141e34411441e24144b74b04b0114b044bf544353e04bf43b011b73b0b7ab7fd3d33ab011b73b7b733711bf61e3311bf11371e1bfb01,0xe03b01bfb01e45f32116f26161b01e3b5b51e1371e16b5113b01e951fd3214545b0155fd385f00fd3d4f00fd38c1f86fd1b21e2b0b01e4bf1e2bf10110115011,0x4011a0a1fd3d50101010101e001e0011401190150110101010e0101101101101f39454500110e2454301101e13b7b7301010101e4044047740066a6061b7190b,0xf11b7166372727767670e12076607707b70b0b733667bf7bf7ce7667b7bf2124242124b752564277266a21772fd38eb7121b7fd3d6216a26b796272e27272727,0x2726226b062b06f85767fd3222e06e12762672fd38f626fd1bc2fd1bd626fd1bc7ce7ce766ceb766b711bc4bc41174bf5bf574bffd38eb0abfab0b0761e17e21,0xe1bf6bfb017171bc1bc1e6bc1bc7b07b07b0117b0e17bf7bf7117b011b0f86bfbff861711717171b0f861bf1b0131313131131131e23131e1b0b7b7b03b05b03,0x5b0b011b0b03b0b53e2b7d4b73d4b0b011fd36db73b7b73b0fd39011b0b7b5e033b0b491e131b01e0b0b0311fd3d7b0b01e3b5e001101140114011a0a1401010,0x10101e001e0011401140101011014001010011011011014e200110e24e101101e13b7b7301010101e341414141e641445454b1114949115bb4545b011b0fd391,0x11fd1d0f0cd1d1f0c1e1b01d11f0c1d1112122124212422422412121212121224b75442526424911492e046462112711216a2fd3931121b7fd3d8276a26b7f84,0x2112162fd394126fa22fd1bb626fa21e1b7161b7161ebb11e0fd3d91eb4b04b0141b11e251bb1e4914b0b04b0b01fd3931a1e0a1e5f59f09f09f591e971e061e,0xcf591e4516161b71e23411f8313bc31e13f3b01e6355031533b7b73b71b730101e031e231e131313131e2341e431e03131101e13f3b1e3311355031533b7b73b,0x71b730101e031e23101101150114011a0a1fd3da0101010101e001e00114011b4010101101f3b00101001101101101fd1645e100110e2355301101e13b7b7301,0x10101e331332323e053f3263f263fd1d1fd3233b56233b533b7311b033a36633fd38963f1423fd3813b7b7d43b53e0fd3dbfd3dc33b53633b53e01331655633,0xb011b766a6e01b71b4b71d46d46b73b4b72b72b7b7fa0fd3246d36233d3b723fd381663f14b7d3fd395b7b73d4d43f14b7d3d3b7b7d366b7b7f4666b72124242,0x124b7525642fd381b527b7121b77266a21b7b5216d4a26b7f14b4b462fcc2e2fb32fd2c82fd3562f462b726226626fa0fa06fa0fd3252e06e126262fd37e626f,0x142fd1c66d426d4f14fd3c9f46f46fd3d4b766b7b766b7133f3b13fd3dd30303113563b0b03b07033b0336b733b7b73b7e033b01e03b0f861e13fd3df03713b0,0x3b01e0331e4fd3e01e1f3b1e14b04b03161b51151fd3e1b0b0fd3dbc8d3c8fd3961fd3e2116d3fd1d213fd3df1e63fd3d711bf1b0171e5bf113b4116b5113316,0x556b066fd3e3331e0611b51e1b06b530bc0bc11b0b07b07033b0b0fd3dcd3d3fd0f5fd397b0d3fd0f5037113fd3e4b0e03b0b03d3b01e0b0d310104040104750,0x574077a0a7fd3e50770611017b501e0067b4070707070e21010707e200110e27e10110b011b0fd1cdd3d3fd0f507101b007101fd1cdb01b01e45f32116f26161,0xb71e03711f5913b01e54b04331b033b7b73b71b731e23fd3e41131e23101101150114011a0a1bc0101010101e001e00114011bc0150110101010e01011011011,0x1bc5e100110e2355301101e13b7b7301010101e521221242124212bc212bc12121212121224556a252fb7656fb7256f4a115fd3262e06e1211271121b772b51,0x1216a2b56a26b7b52b011216b02b511216b42b56b52b56b51e1b7161b716115151bc1bc1e6b51b5fb75fb75b0f4a115fd3275f4ab4b55b55b011b0b511b4b5e1,0x1e1b51b51b51b510101010101010101010010010101017575040b11e1050d0001e0050fd3280e07575071a110a01101e1f59f09f09f5901101e001e007110611,18696268480997]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9:List (List Nat):=[[y0G,ym,y1,y3,y0,y2,y4],[ym,y1,y3,yY,y0,y2,y4],[yO,ym,y1,y3,y0,y2,y4],[ym,y1,y3,ye,y0,yg,y4],[yw,ym,y1,y3,ye,y0,y4],[ym,y1L,y1,y3,y0,y2,y4],[ym,y1,y3,y0,y2,y0j,y4],[yo,ym,y1,y3,y0,yg,y4],[y1M,ym,y1,y3,y0,y2,y4],[y0t,ym,y1,y3,y0,y2,y4],[y1N,ym,y1,y3,y0,y2,y4],[yP,ym,y1,y3,y0,y2,y4],[ym,y1O,y1,y3,y0,y2,y4],[ym,y1,y3,y0k,y0,y2,y4],[y7W,y1,y3,y0,y2,y5,y4],[y7X,y1,y3,y0,y2,y5,y4],[y7Y,y1,y3,y0,y2,y5,y4],[y1,y1g,y3,y0,y2,y5,yp,y4],[yl,y1,y1g,y3,y0,y2,y5,y4],[y1,y3,y7Z,y0,y2,y5,y4],[y80,y1,y3,y0,y2,y5,y4],[yO,yL,y1,y3,y0,y2,y5],[yw,yL,y1,y3,ye,y0,y5],[yL,y1,y3,yW,y0,y2,y5,y4],[yL,y1,y3,y0,y2,y5,yX],[y1,y3,y81,y0,y2,y5,y4],[y1,y3,y0,y3E,y2,y5,y4],[yO,y1,y3,y0,y1i,y2,y5,y4],[yw,y1,y3,ye,y0,y1i,y5,y4],[y1,y3,y0,y82,y2,y5,y4],[yo,y1,y3,ye,yg,y5,y4],[y83,y1,y3,y0,y2,y5,y4],[y1,y3,ye,yW,y2,y5,y4],[y1,y3,ye,y0,y2,y5,y84],[yP,y1,y3,ye,y2,y5,y4],[yO,y1,y3,yY,y0,y2,y5],[y1,y3,y0,y1b,y2,y5,y4],[yP,y1,y3,yY,y2,y5,y4],[y0t,y1,y3,yY,y0,y5,y4],[yO,y1,y3,ye,y0,yg,y5],[y1,y3,y85,y0,y2,y5,y4],[yO,y1,y3,y0,y2,y5,yp,y4],[yl,yO,y1,y3,y0,y2,y5,y4],[yO,y1,y3,y0,yg,y2,y5],[y1,y3,ye,y0,y2,y5,yX,y4],[yl,yw,y1,y3,ye,y0,y5,y4],[yw,y1,y3,ye,y0,yg,y5],[yP,y1,y3,ye,yg,y5,y4],[yw,y1,y3,ye,y0,y86,y5,y4],[y1,y3,y87,y0,y2,y5,y4],[y88,y1,y3,y0,y2,y5,y4],[y89,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y8a,y5,y4],[yl,y1,y3,y0,y2,y0j,y5,y4],[yo,y1,y3,y0,y2,y5,yX,y4],[yl,yo,y1,y3,y0,yg,y5,y4],[yo,y1,y3,y0,yg,y8b,y5,y4],[yo,y1,y3,y0,yg,y1j,y5,y4],[yo,y1,y3,y0s,y2,y5,y4],[y1,y3,y8c,y0,y2,y5,y4],[y8d,y1,y3,y0,y2,y5,y4],[y8e,y1,y3,y0,y2,y5,y4],[y1,y3A,y3,y0,y2,y5,y4],[y1,y3,y8f,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9:LN true stop_T 8 stop_d_8_9:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 3546 102 [0xeb20e020e020e020e820e020e510ed20e520e72e10e145450e12e10e770eff1504002e10e13e10020e230e12e10e33e10e12e10034353e04223633220034340,0xe633f840202003003003003020202020e2202266207603383e006202232230030030e370efa16e10e16e10080e1d80e460e360e26e100808848004404e16e046,0x64680e48890080080608060804040e240404040740464646846b04e00660686e10eb10ef2020e020e020e020e820e020e620e82e20e14e10e12e10e12e13392e,0x2432332033203323234242e242423022302232232e06424e33544334343242620362233223223304430443443442e008848004404e10e06e04664680e1889060,0x80080080608040404040e240446b046807404646066806e24e00eb20e020e020e020e820e020e310ef3020e62e20e1bd3bd30e12e10ef5060e040e040e020e34,0xe030e360efc026620e136630e12026230e230eb30e040e030e020e820e030e510ed30ef00345450e143430e13e10e32e10e12e1002e052e040e22422002e062,0xe030e122f850020020020020202020202020e2202e0b02e0076036630022002e2306030eb10ef2040e040e040e020e820e040e640e84e20e14e10e13e10e12e3,0x9202e002ef3002e002ef105242e34e26432e10242e0020262e032242e533464002a22002e062e040e221220e12e1002e032e030220620020020e63202e301100,0x26202bd3bd3022002202232e00e210102020e810e010e0a0e020eb10e010ef50346460e310e043430e53e10ef5050e040e0a0e020eb60e040ef2026620e370e0,0x6e10e120e226260ea202e352422012002202002112e1002824525265652e556232252e1536632e102052b90202e0655625262e35236630202252422012002202,0xf2a235252e13252e402e002ef10026242e341142262e046462e10212e00202e202e0620232212ec6616162e1002e1002e062e040e22a220e12e1002e062e0302,0x202020e6202e062e006600262026e100220e02202262e00e26606602023e1b134303e243e243e34343e88323e02303e00303e003ed686e08676733b03e076cf,0x63e546b94704e3b044b96e0464b74b0487446688766b76e3b76b764e174747464747447474864684b0b048b04e07878868602205532268635362e05f2af15552,0x20110011057545455454585e685534433543366377558e0b0303e0033533b93e103e00331313e2b130343ef205b95e53353e143e04337b7b073eb43343e10020,0x2002200220220220e62020e02e1011002520245452e0a2a220202e11b10e12e100232e0622022002202e10e210102020220b22022022002200220b20e020020,0x20e02002e552422011002fd35d2023e12e0a2e0a022002202e30021220e12e10e710102020220485e074726623446e03537e004400550e1202e00e17e1262677,0x2207600870733676730e1c876e116170e0404404078007e14e26676140110766b73e603230323e9676e083435343065653373e253e123a323a76b863e6031313,0x303131303ec0e11414080080e218180ef4070e670e047470ef4010eb10e0a0e020e8bb0e760e030ef202e10e350b40e15e10e5202e10ef8150e02e10e370e07,0xe10e02bb0ee80e220e62e10e680ef11507002e10e370e07e10020eb80e03020e62e10e680e52e10020bb0e320e62e10ef4070e670e07e10ed30e680e53e1030b,0xb2e10efc070e02e10e370e220ef5020020202002200220e6202e066220e2560e05e0fd3616505336633226a226a0620022026230051610e1515100336e04330e,0x260303030e12e1020bb0e52e10ef4070e670e03e10e830ef50bb0ef412e10060e03e10020e330e12e10e57e1080b7e10ef017e10e370e280ef60635350325032,0x53635353e96e2565355635336633526a6a526061515030515130336e043076cf63653366335533663e20e1453428320e83013010e7cfcf00cf60cf30620220ec,0x30e030e1380e1330e270606020e33800330e145342f2a320e877073220e93e50030bb0e330efb07e10070e670e520e380efb057007704747e0010e7c060e1330,0x8c40033b70e02a2a880e4b780e1b70e610e27040e030e2600880e060b71710f2a10e241077010e180e214140b901b71b7080efb047470070e270e210efa07e1,0xe480e2b7e10efc070e07e10ef4080e2c2c806e50880e11414040446464646e21e081186e3110110660e1200200220022022022002040e3520220e02e1011002,0x42024e12e0a2a22020b12e110e12e100232e0622022002202e10e21010202002e1002e042e042e0a2a220021220e12e10e32020220220e72002e201100242024,0xe1022002202e10e21010202202e202212e0a202e00212e00220bb2e302e062e032ef6041142252b42e145452ed42e081812e14e15464e2504250423434343446,0x464e13e04554354364338446526a526a365336635041604134543446443051513033664e023e1122119142612e00101380101331e13811330202e0914543130f,0x2a0322010121121101102201101517001101102121d3c4212133118c41133020200b08fd0b81184b04b08b001b702a2a88110b7101e00b7b9010101e00e010e2,0x70406080e020e4600b7b9170010e081770410f2a0e310b7b706e10e18806e1141404046646464646e60081181e001106611bf700661617660404774040e07e0b,0x76676864e2011076412e8fb72e1c72e002212e832ef40b02e01e12212e08e1202e202e9181e12e1002002002200220220220e62020e02e101100252025e12e0a,0x2a22002e010e12e100232e0622022002202e10e210102020e810e010e0a0e020eb10e010e620eb2e10e310e075750e52e10eb2e1002e052e042e0a2a22002122,0xe12e10e32020220220e32020e02002e2011002bc2023e1022002202e10e210102020eff050e010e1ab10e120eabb0e16b50e13fd3e775750050e270fd3310e1,0x75750e5c0e10e6cd0e13e203230323ee4353432686e08656533fd0e13e253e123a3a32303131303033131330bb3e086863ef20]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10:List (List Nat):=[[yZ,y1,y3,y2t,y0,y2,y4],[y1,y3,y0,y2,y8g,y5,y4],[y1,y3,y0,y2,y8h,y5,y4],[y8i,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y8j,y4],[y8k,y1,y3,y0,y2,y5,y4],[yw,y1,y3,y0,y2,y5,y0r],[yH,y1,y3,y2v,y0,y2,y4],[y1,y3,y8l,y0,y2,y5,y4],[y1,y3,y0,y8m,y2,y5,y4],[y0F,y1,y3,y0,yU,y2,y5,y4],[y1,y3,y7,y0,y07,y2,y5,y4],[y8n,y1,y3,y7,y0,y2,y5,y4],[y1,y3,y0,y07,y2,y5,y4],[y1,y3,y7,y0,y1b,y2,y5,y4],[y1,y3,yY,y0,y2,y1h,y5,y4],[y1,y3,yY,y0,y1h,y5,y4],[y8o,y3,y7,y0,y2,y5,y4],[y1,y3,y3J,y7,y0,y2,y5,y4],[y0F,y0t,y1,y3,y0,y2,y5,y4],[y0F,y0t,y1,y3,y0,y5,y4],[y1,y3,y8p,y0,y2,y5,y4],[y8q,y1,y3,y0,y2,y5,y4],[y0x,y1,y3,y7,y0,y2,y5,yp,y4],[y0x,y1,y3,y7,y0,y2,y5,y4],[y0o,y1,y3,y7,y0,y2,y5,y4],[y1,y3,y8r,y0,y2,y5,y4],[y8s,y1,y3,y0,y2,y5,y4],[y1C,y1,y3,y7,y0,y2,y5,y4],[y1,y3,y0A,y7,y0,y2,y5,y4],[y1,y3,y0,y8t,y2,y5,y4],[y1,y3,y17,y0,y2,y5,y4],[y1,y3,y3T,y0,y2,y5,y4],[y8u,y1,y3,y0,y2,y5,y4],[y8v,y1,y3,y0,y2,y5,y4],[y2l,y1,y3,y0,y2,y5,yp,y4],[y1,y3,y0,y8w,y2,y5,y4],[y2l,y1,y3,y0,y2,y5,y4],[yP,y1,y3,y0,y2,y5,yp,y4],[y2m,y1,y3,y0,y2,y5,yp,y4],[y1,y3,y0,y2,y5,y8x,y4],[y2m,y1,y3,y0,y2,y5,y4],[y1,y3,y3U,y0,y2,y5,y4],[y8y,y1,y3,y0,y2,y5,y4],[y8z,y1,y3,y0,y2,y5,y4],[y1,y8A,y3,y0,y2,y5,y4],[y1,y3,y8B,y0,y2,y5,y4],[y1,y3,yW,y0,y4q,y2,y5,y4],[y1,y3,y0,y4q,y2,y5,y4],[y18,y1,y3,y0,y2,y5,y4],[y1,y3,yW,y0,yg,y2,y5,y4],[yw,y1,y3,yW,y0,y2,y5,y4],[y1,y3,y0,y2,y5,yX,y4r,y4],[y1,y3,y0,y2,y5,y4r,y4],[y19,y1,y3,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y5,yX],[yl,yP,y1,y3,y0,y2,y5,y4],[yl,y1,y3,y0k,y0,y2,y5,y4],[y1,y3,y8C,y0,y2,y5,y4],[y1,y3,y3P,y0,y2,y5,y4],[yP,y1,y3,y0,y2,y1j,y5,y4],[y1,y3,y8D,y0,y2,y5,y4],[y1,y3,y8E,y0,y2,y5,y4],[y8F,y1,y3,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10:LN true stop_T 8 stop_d_8_10:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 4238 40 [0x1e25515615e0d816e01661651e155c01516151516151e26151e0686e0561156e1586653511556e158116e2c0161141414141e204210421e24144b7484114e035,0x443341b0133434388118b7323a32303113e301130121e1311311301e1301e03131010101010e31200120e21015e100110e31e005e20110121a121a0110c0e100,0x1100110e2101001e100131e06110101001212001e051e04121a1a12001e10e11e10e310101010e61017b778011001e003e0c03e0081e0001103e10e310010101,0x635353635353e2503250323e166568665653556353e1536653386863653526a526a366335535051505136863b0305130613e253b46e054320e850e040e0a0e02,0xec10e13c70ef207e10e370e037730e538830e830e1112121e3f7d121e021e93c712101ef208b7b781e63e0b03e0181e53e11e201e0031e75515615e0d816e05,0x581e2661651516151516151e26151e06e2115686e0556a6a551155866528116e28161002002002200220220220e6320220e02e10110026202bd3bd32e0a2a220,0x2e010e12e100232e0322022002202e10e210102020e620ef502e20e01010e510e03e10e0a020e72e10eb10e010e92e262bd2e067262e232e762fd39822332e2,0x3fd1d322b81162e13443060c2c22c22c2c26e1bd2bd26e0c0fd39a6e12006e02b82bd0e06e0b860e0650aa2a662fd3e82aa6fd1d46a662c3c3236e0bdfd3e933,0xc0c0b822c2bd22bd1226e01bd1b8202aa2662c3b8236bd31414c2b84646e4b861e06e0c0116e2fd1d566b8c00efc06aa60e05010e150e270fd39f0e16e10e0a0,0xb1020e86a6a0ec6b10e130eb220202e5662e46fd32962fd3a022332e3662e16406200220232a2a23fd1d62266bd62e133bd32e5060202e16426e62e1626fd3ea,0x2e232e202023fd1d72e53e1022030032ec62ef206e12262e03e12e26fd3eb2e332ed3e12e16e1206460242662c2b82e0c2c223663246e042626626e126e02636,0x63266206121602021212036626262e16e0fd1d826362b8c02366323232ec642e2b8662fd3a422332e06264242202aa2bd6e02e133bd32e01262e2323fd1d92e0,0x6fd3ea022026262e060220232e146642e731132e16e22e33fd1da2e33e1226fd3eb202e002ea32e16e12e53e12ef4062e03e12e906060062006206060e66060e,0x6e100660e06e006e326a6a620061610e161610063616e03066006606e10e26060606202e202212e0a202e00212e00220bb2e302e0320232ef8061162262b42e,0x13e12ef0031312e2304022042b80120fd1dbb82bdfd3ecc9bd0204240202e1aa2e63e1b82020202242e0b822322542fd33c2e0012002202323fd1db22c922b8e,0x2046406042e0aa2622bdb822b8b8c32366304044545b8e0c3fd33db8b8bfce01100110c8cfc8bffd1dcbfc8b8b80efd0504002e10e3cb0e03e10020ef0030e,0x52e10ef5060e040e0a0e020ef1010e030ef2026620e360e036630e526230e9c32bdfd3edc9bd020bc260202e1aa2e63e12c90202c92e1542fd33e2e001200220,0x2323fd1dd22f50f5ec92c920404c3c34545f50fd2e7f50c3fd33fc3f5072256676652e0aa226bd22b8b8c3f50223663f4ef4e01100110f2ae0f4efd1def4ef2a,0xb8b86262e2606b22260226b1c22c22e232322662646e046e326e0263663226a226026262e26e0fd1df263660612e0020616120336e003a2c3c32366323232e20,0x2e002ef305242e3fd0c6fd2e2fd0c6fc522fc72e03e12e10212e00202e202232e83fd1e02e53e12e100440044004b24200424054044004040e3540440e04e100,0x110e014104e324a4a42040b11e0410e11e100434e064401100110fd3ecfd0f7fd1e1fd0f70e21010101002a22002e042e040e221220e12e1002e062e03020200,0x20020e3202008202e301100242024e1022002202e10e21010202004242004e624a4a42001e10e11e10e34040b940440e34030e04004e20110014104e20110011,0x3e10e210101010e1453428320e83013010e6cf00cfcf00cf20220ea30e0302020202002200220e6202242544220e2440e055405454522595a224a4044240022,0x28280041410e1515100535656530e24040505002e10034353e04223a3a220031310e131310e320202020e62022b7cf20cfcf003fd345303e20cf20022022322,0x30e23030030030e125240ea20a2020e028210e1ce20cece00ce60e5220e0230e66030e125240ea20a2020e028210e1ce00cece0e3220e0230e6ce03040404040,0xe74200420404454500440e0554050e04435443304400550525a525a3bfbf30e34100410440440051005103033539564e11002e1002e052e040e221220e12e100,0x2e0a2e03020202020e6202e20cece002fd34620238ce30220e022002e230e2ce0302020040040042004204040e64040e0454501100151054545525a5a5205012,0x151b10e11e1005356565301100110fd3edfd0f8fd1e2fd0f80e21010101002a22002e052e040e221220e12e1002e062e030220b220020020bc0e020020200202,0xe2011002bc2027575022002202e10e210102020032320034353e04323a3a32001e020e11e10e3330b2303030bc0e03003030e030037575011001bc103e201100,0x1103e10e21010101202e002ef705202a2e10212e00202e40bb2e062e032252e075752272e075752ef007e12e13e203230323ee4353430757575753373e253e12,0x3a3a32303131303033131330bb3e07e13ef402e30202e152e152e252e1542ca272e2828225502022722820110022085855252e2502250225252e25252e0552e2,0x5e125e025e2225a205a2ca272e2828505a515020515120535656532552787b02525302e13034353e042033a3a232c730313a30203131202e03232e23232e2323,0x22b7b72fd0cbfd2e3fd0cbfd32b23fd347323e22b72b72e333223323323e123230e74747e005700770e38062020e38080e236630f2a0f152020e180e0880e410,0xe080e0220151712218f1511a12e01f2af151122110110e1101004b048b08fd0ab1188b000801e10011036638081011881101083e10303e053e153e353e1d3d33,0x855b7d333f76730101373e101013e0543e05353300535353535353e2503250323e15e535e0353e255337b0b073553525a525a3f76f7633553505150513f76733,0x5130513e3565430202e202e052e042e10212e00202e202022a2e13c72ef60fd0ccfd2e4fd0ccfd32c22fd3482e038832ec32e138832e10ef807e10050e670e0,0x3e100b90e4b90e23e10eb3bb0e830e92c00e1220e2706002b900220e26030e125240e72f2a21720770e2230e12e1191402012b90202e112b92e31216130202e1,0x5429112e0012002200f2a20122321220040040042004204040e6340430e0454501100151034343323a3a3203012131b10e11e1004e023e1011001103e10e2101,0x1010220b22002a00220020020b20e0200202003202e25242e3011002fd3d52023e10e221220e12e1002e032e03022002202232e00e2101020204404b75e0747,0xe044024266a2527e0055046630202770e17733002726267700330706770bf7036632e202e002ef3052a202252e065652272e0676e082e10212e00202e202e06,0x2e032ed766b82e162525022502e35252e25262e3662265652556256e1226a6a20606a515020515120546a665326262e26262552766ce26250e710e0a0e020e8b,0xb0e730e040ef205e10e350b40e13e10e53e10ec3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11:List (List Nat):=[[y1,y3,y8G,yg,y2,y5,y4],[y1,y3,y8H,y0,y2,y5,y4],[y8I,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y8J,y2,y5,y4],[y8K,y1,y3,y0,y2,y5,y4],[y1,y3,y8L,y0,y2,y5,y4],[y8M,y1,y3,y0,y2,y5,y4],[y8N,y1,y3,y0,y2,y5,y4],[y1,y8O,y3,y0,y2,y5,y4],[y1,y3D,y3,y0,y2,y5,y4],[y1,y3,y0,y8P,y2,y5,y4],[y8Q,y1,y3,y0,y2,y5,y4],[y1,y3,y8R,y0,y2,y5,y4],[y1,y3,y0,y2,y8S,y5,y4],[y8T,y1,y3,y0,y2,y5,y4]]
set_option maxHeartbeats 0 in
theorem stop_l_8_11:LN true stop_T 8 stop_d_8_11:=lSF (nl:=384) (nx:=stop_x_7) (dH stop_P 1085 11 [0xefa07e10e05070e570e03e10e0b9020e380e23e10ea10e330e7400400420042054044004040e3340440e04e10110014104e324a4a42040b11e0410e11e10043,0x424344011001103e10e21010101002a22002e042e040e221220e12e1002e032e0302020020020e63202e301100242024e1022002202e10e210102024242e2502,0x250224242e25262e0642e24e12554254646226a224a2442462e26265041416020515120536a66532452b74642625104242101e0323a3a32301e130330bb1e041,0x403e2033141414141e6414454541144151b411334343b011b03113e211411431313313130030030032003203030e6330330e05e10110015103e323a3a32001e1,0xe11e1003e023e1011001103e10e21010101002a22002e052e040e221220e12e1002e032e0302020020020e3202003202e3011002bc2023e1022002202e10e21,0x102020e810e010e0a0e020eb10e010ef50375750e310e03e10e53e10e9202e002ef7052e0a2e10212e00202e40bb2e062e032252e0656522fd0e12e0686e082,0xed86682e10eff050e010e1ab30e12fd3ee0eabb0e16b10e1375750050e270fd34c0e175750e180e28e10e96252e2502250225252e252622526652e2656525562,0x5665686225b56a226a526b02b062e26265051515020516120536a66532552b766b726250e850e040e1a0e12c70eb60e030ef2027720e370e07e10e220e32b72b,0x70e92e202e002ef305242e3411422b02e048482e10212e00202e202e0620232212ec8818182e1010101010e31200120e21015e100110e31e005e20110121a121,0xa01108e1001100110e2101001e100131e06110101002e1002e052e040e22a220e12e1002e062e03020202020e6202e0c02e00110021202787800220e02202e10,0xe2810110202]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=(((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11))))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa (LNa stop_l_8_0 (LNa stop_l_8_1 stop_l_8_2)) (LNa stop_l_8_3 (LNa stop_l_8_4 stop_l_8_5))) (LNa (LNa stop_l_8_6 (LNa stop_l_8_7 stop_l_8_8)) (LNa stop_l_8_9 (LNa stop_l_8_10 stop_l_8_11))))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:719=stop_d_8.length:=by decide +kernel
def stop_d_9_0:List (List Nat):=[[y8U,y1,y3,y0,y2,y5,y4],[y0O,y1,y3,y0,y2,y5,y4],[yJ,y1,y3,y0,y2,y5,y4],[y8V,y1,y3,y0,y2,y5,y4],[yi,yf,y3,y0,y2,y5,y4],[yd,yi,y3,y0,y2,y5,y4],[yi,yr,y3,y0,y2,y5,y4],[yi,y1,y3,ye,y0,y2,y5,y4],[yo,yi,y1,y3,y0,y2,y5,y4],[yH,yi,y1,y3,y0,y2,y5,y4],[yi,y1,y3,y7,y0,y2,y5,y4],[yi,y1,y3,y0,y2,y5,yp,y4],[yl,yi,y1,y3,y0,y2,y5,y4],[yi,y1,y3,y0,yg,y2,y5,y4],[yw,yi,y1,y3,y0,y2,y5,y4],[yZ,yi,y1,y3,y0,y2,y5,y4],[y1,y3,y22,y0,y2,y5,y4],[y0Z,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y3V,y5,y4],[y10,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y3W,y4],[y04,y1,y3,y0,y2,y5,y4],[yM,y1,y3,y0,y2,y5,y4],[yf,ya,y3,y0,y2,y5,y4],[yh,yf,y3,y0,y2,y5,y4],[yf,yr,y3,y0,y2,y5,y4],[yf,y1,y3,y0,y2,y9,y5,y4],[y8,yf,y1,y3,y0,y2,y5,y4],[yf,y1,y3,y0,y2,y5,y6,y4],[yf,y1,y3,y0,y2,y6,y4],[ym,yf,y1,y3,y0,y2,y4],[yL,yf,y1,y3,y0,y2,y5,y4],[yf,y1,y3,y0,y2,y5,yp,y4],[yl,yf,y1,y3,y0,y2,y5,y4],[yf,y1,y3,y0,yg,y2,y5,y4],[yw,yf,y1,y3,y0,y2,y5,y4],[yZ,yf,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y06,y0,y2,y5,y4],[y1,y3,y06,y0,y2,y5,y4],[y0c,ya,y1,y3,y0,y2,y5,y4],[y0c,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y0,y2,y5,y0B,y4],[y1,y3,y0,y2,y5,y0B,y4],[y1I,y1,y3,y0,y2,y5,y4],[y0i,ya,y1,y3,y0,y2,y5,y4],[y0i,y1,y3,y0,y2,y5,y4],[ya,yr,y3,y0,y2,y5,y4],[yy,ya,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y0,y2,y9,y5,y4],[y8,ya,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y0,y2,y5,y6,y4],[ya,y1,y3,y0,y2,y6,y4],[ym,ya,y1,y3,y0,y2,y4],[yL,ya,y1,y3,y0,y2,y5,y4],[ya,y1,y3,ye,y0,y2,y5,y4],[yo,ya,y1,y3,y0,y2,y5,y4],[yH,ya,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y7,y0,y2,y5,y4],[ya,y1,y3,y0,y2,y5,yp,y4],[yl,ya,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y0,yg,y2,y5,y4],[yw,ya,y1,y3,y0,y2,y5,y4],[yZ,ya,y1,y3,y0,y2,y5,y4],[y1,y3,yS,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0:LN true stop_T 9 stop_d_9_0:=lSF (nl:=719) (nx:=stop_x_8) (dH stop_P 7346 48 [0xb2b25b2b62b1b10b2090b20f6f0bb0b40b20bb0b28b50b58f5d020202020e6b2202b62572011001b610b675750120022028280e210101010b2b24b2b60b24b3,0xb34f700b1b10bb0b40c70bb0b24b50b54f5e04040b2404b60090b20e3b2404b645450b111b1001b610b6454501100110f65f4ffd1e3f4f0e210101010b2b25b,0x2b60b2fd0fdb30b3b2f0e0c7090b20f100b1b10b2b2b50b5b2f2105050b2b10b1b600b60b20e0b100b10b2b10b1b67575011001b410b6757501100110f4dfd0f,0xdfd164fd0fd0e210101010b2b25b2b60b2b9b30b3b9f8a0b2090b20f8b0bb0b40b20bb3b1b103030b2303b60e63037575011001b610b63573011001103b9b930,0xe2101010100b1b3b30b30b15b2b60b1b1b30b3b1b10b20e0b600b60b200b2b10b1b60b15b205b2b1e10090b20e3b2b20b2f8c7575011001b610b675750110011,0xfa3f4ffa3f4f0e2101010100b2b1b60b10b20b14b204b2b10b2b20b2f710b1b10e2b2b20b2f8d4b2904040b20b100b1900b60b20040445450b111b100191094,0x54501100110f5ff0af0afd1e80e2101010100b1b2b60b50b15b2b60b2b10b1b60b20e0b600b60b200b1b1b50b5b1b10b15b205b2b10b2b20b2fcd0090b20e2b1,0xe07575011001b610b6757501100110fd1e9f0af0afd1070e210101010e220e0b20e0b10e0b20e0b10e0b30e020ef1080e0f3e0e370e2b10e0b20e4f3e0ecf3e0,0xe05040027420e370e047470010ebf0a0e0fce0f4f0e62c92c90e6f8e0e220b21e0b1221b1010b2010b221211b100211421140e01e000212100211f0a211f7301,0x12e002140122010101010201010201140114012e14012024001010e31202424e024011001e004e200110f4f002202c92c90e2f6610110101020b21e0b1221b10,0x10b200212100211521140e2112100211211f0a211f8f0112e0021b3012201010101020101020118011cd012e1501202fd1b5001010e31202fd1b52552011001e,0x5e20120e0210f4f02c92c90e21010fd1ea1011bd662e102b2bd46b1606b2242b122bd6e022c5f65bdc5c5f3abdc522bdc5c5f4d2233bd6e0bd3bd62e1620fd,0x281b2242024c5b12fa32e0c5c52c5c5f5f2e23fd1e9232c52465c2f74bd4c5b12526bd2bdc5bdc52c5c5bd2c5bd6bd32f0af0620612160202121203f4fb12626,0x2e16f4ff0afa32f0a3f4f2f75f672366323230e240e040e040ef10b20e0b10e0b20e0b10e040e040e340e240ef504e20e310e3101004e10e810100f75f55fd1e,0xbf550ef6010e010e0c70e0b10e0b10e0b20e2b10e2b20e15f690e14b10e0f4f0e0faa0e6f0a0e0fab0e250e0f150e0f610ef10f610e0f610e350e2f610ecf614,0x5450e310e045450e5f67f15fd1ecf150ef2030e0b90e0f390e0b20e0b10e0b20e0b10ef10b50e030e370e2f390e2b10e0b20eef3947470e05040e570e047430e,0xf4f0fd2880e3f660e23b9b930ea10e3f0a0e610b21e0b11e0b1010b2010b21e2b1001e041e041e0f4f1e0f771e0001e10e31e14011401140101010101010101,0x114011401e24011014001010e311014e2011001e004e40f8e1e0001103b9b930e31100f0a0101010b21e0b11e0b1010b2001e1001e051e041e0f4f1e0fac001,0xe1001e00e11e13011c001180101010101010101011b5011301e2501101fd1b6001010e31101fd1b65e1011001e005355301100fd1ea1e003b9b930e210100110,0xf0a5b255b255b35b15b35b15b15b157575e2fadb15b1b65b2b27b6575cc7575e0b655b675757b65b37b15b17f9059795f015bb5b45b45bb7fae5b57b55f017c,0x2f287cb55c2e2755b07c27b9b95c250b2b20b15faf0b25b12b2f3c0b2f010bb0b40c70bb0b28b50b58f91020202020e6b2202f2d2572011001f7810f60757501,0x20022028280e2101010104909404040b2900b2090b39b30b10b30b1900f010fb0004044c24901100b1191b1090191094c24b90f0111900b61b31b10b30110c2e,0x10b2b20e21010bb090b40bb0fd2931b50b51901010b30b10b10b30b11fd2940f011b10b11b30b31b60b2b20bb0b40c70bb0f011b50b51fd29507070c20c20b20,0xb20e3fb1c20c2f017c27b0011001f9210fd2987c27b00f0111f0100110c2e10e21010101020202020e2b200b200b30b10b30bb0f93202f0125c22011001b410,0xf510b11b41b10f79b958501200f0e22b400b62b32b10bb28280e2f10090c70901010b2b201010f211b50b51b40b2b20b15f940b25b12b2f040b2090b20f950bb,0xb40b20bb3b2f0102f2e0b2202020b20e0f2e00f2e0b2002022572011001f7a10f6a35730120022028230e210101013b33b13b13b33b18fb23f01b1b13b18b53,0xb38b63f0189398fb33bb3b43b43bb3b2b2b13f01b1f8c383c23b2f7b3b23f0133f013f9633b233b23b1c2b18b1f97b1fd2a43fd2a5fd2a6b13fd2a738fd1f3b1,0x3fd2a88c28c238833f0188f0133fd2a9fd2aa33f7c88fd1f333fd11133fd111300b3b2b30b20b30505b2b2b600b290b20b20e2b2b20b2f7b05fb40b250b2b2b3,0xb3b2b20b2b600fb50b200b2b20b2fd2ae75750b611b6001fb610f98757501100110f3cf25fd130f250e2101010100b2b3b30b30bb02fd2b10b2202b2b30b32b,0x20b20e0fd2b20b2b60b2202fd2b305052b2b600fb00b200bb0b200b2bb0b2808f962572011001fb810f5175750120022028280e2101010100b3b2b30b50b305f,0xad0b258b2b60b20e0fb100f930b2008b2b50b58b205fb90b250c2b2b30b38b20b20e0fd2b600fd2b70b20c2b2b67575011001f7f10fd2b97575011001108e10e,0x210101010110115011411401010101001b21e09001b21e0f0101010101011f20011f9701501e1b601e0010e01001b21200121b600101001101b64545050110e3,0x1e00545450110121e02170110f1bf22fd16cf221e00e2101001e100171e071101010e0b20e090e0f010e0b20e0b20e2b60e110e0b30e020eb80e0b90e350e040,0x40ef10f270e0fd2a40050e2b60ef30b645450e250e050f990e145450e5f3df2cfd191f2c0ea110115011521b101010101011c1011b4011b4011c1001b21e0b4,0x1b21e0f01011b5011fd2a502501221b30121010e0101011b6011fb80100221b6001b22201202b6255200110e05011050f510e05e101200b321210b3221fd2b,0xb11221b31b32b32b301010101001100110101e10f51110fd1131e0b91e081e0b3b31b15b61b65b1e11f7819191f921f9a1b41b41fd2bd1f7af81b51b5f81fd2a,0x615b61b65b1b1b31b3b1b11fb61e0b611b61fd2be11f7fb11b1b675757b6115f995b6f5175757117b3fd2bf11b3e31e17171fd2c01fd11310bb0f510bb0f5100,0xb600f515f51b302020e28080d8b60b15b60b65b12b1b10f6009090fd2980f6a8f190f198fd2a702b60b622b1b60d82b10f980e0b60fd2b9202b6257205707575,0xfd117202828080f28330b2665f01335f01660b2350b232352b630655326b3356230613160303131303576e25e1663e05e0b95e0b0335e13e1656c466353fd2a,0x8635e03e06e03355353b9335353353e0b9686e0565653556353565658768636533663355336f2863b93e10e350e040040ef10b20e090e0b20e0f010e0d00e0fd,0x2a90050e2f550ef10b20e4b60e2f5a25420e310e31010045450e81020028280ef6010e010e0c70e0f010e0c70e0b20e0b20e2b60e250e050e1b3b30e12fd2c10,0xe680e0b90e350e0500bc0ef10c40e0fd2aa0050e2f150ef30f8725520e310e05e10e528280ef3070e070030e0b20e0f010e0b20e0f010ef20b5c40e13f7c0070,0xe2b90e4b20e4b60eeb97e10e05070e570e037730e0b3020e380e23b7b730ea10e380e610b21e0f011e09010b200112b612010b21e051e07121b31e021e0001e1,0xe311011b901141140101010101010101011b5011301b901e1b901e0010e0100101001101b94b748011001e00f2848f2843b9081e0001103b7b730e311008010,0x1010b21e0d01e0b4010b2010b22e012b6001e051e05221b31122001e1001e00e111011501152130101010101010101011b501130250122180121010e01001010,0x120282552011001e005355301200822102b7230e210100110080449004b2004b24e2b10544054404405040504054405440040040044004405404404404040e2,0x540440e04e1040b61140e014104e374e0744040b61e041b10e11e100474e074401100110fbafc0f23fc00e210101014b244b244b24b14b24b15fb4454b644949,0x454545fd2c3454b64b2b245454b1b644b14fd2c445b645b645457fd2c54b37b34cc4b6e0494b1b14b15bb4b45b44bb7fd2c64b57b54de7447cb55fc0fd2c7fc0,0xf23fc074547474cb5f2354e0b3040b224244b60024e024e00e211210e1212100244f23244fd2c804404e004e0002b24400b2b202202040bc020b244084402020,0xb2b22002402404020e2b2202424e024041140014104e200120e02202c92c90e210101012b22b12b12b22b14fbb2cc4b12b2b22b14b32b34b62bb2b42b42bb2f,0xbc8b52b58f9b42422b222b224242e2b2fd2cc282fa42f25f3c42fd2cd4e12bcfd2ce42fbd484fbe2f9c42f25f3c2e282824bc2fbf4842bc2bc0e0fd1fa0e040e,0x40e040e040e3b20e0c70e2bb0e040e040e640ef804e20e110e010e3101004e10e510e110100fd2d3fd11ffd1fbfd11f0ef8010e010e0104040fb5404f5a00f5,0xa0fd1fa00b200b200b20b10b20bb0fd2d4404f5a4545011001b410f290b11b41b10fd2d5454501100f2911b400f0e1b31b40b3fd2d6fd11ffd1fbfd11f0f1000,0xc700b6090b10bb01010c7c70f29101b40f211b50b51b40b2b20b15fd2d70b25b10b2b9b30b3b9fd2d80b2f040bb0b40c70bb3b2f5203030b2303f2f0e6303757,0x5011001f9f10f803573011001103b9b930e210101014e0b5040b24e2b6004e8f254e0fd2db001e10e11e10e34404e004e00b2440b94404403040bc04003b2440,0xb2b204040b2404404404040e3b2b24004e3041140014104e4011001103c9c930e3100101014b24b14b14b24b14fd2dc4de4b14fbcb9b34b3b9fd2dd4b14b549,0x4b64bb3b44b43bb3b2b24e1b9fd2ae4b94fa54e134343b243b244b94fd2de4e2bcfd2df43fd2e04f23f5243fd2e1fd2e244b93bcbc33b9b9334bc43fd2e34f23,0xf5243e100b2b2c40b50b205fd2c30b250b2b20b2fd2cc0b2b600fd2d40b200b2b2b50b5b2b205050b2b20b2fd2e400b290b20b20e1b2b2b675750b611b6001fd,0x2e510fd2e6757501100110f52f23f23f520e21010101220b2464f0b224cc560b2202424205e024420451fd2e721550fd2e820212120255f23255fd2e94554645,0x454622446b356242fd2cd2e245e0225546564fd2de4242252e0b622b0452e355252b6245544b64544542554254b654552442472e2c92c9245274742525011011,0x401140114011401e2b1010101010114011401010110140110101001100110e211014e2040110e31e004e20110171e270110fd2eafd124fd201fd1241e0b10e21,0x1001e100171e071101010e0b20e090e0b10e0b10e290e2b20010e040e040e0b10e840e040e44fd2c40e1490e040e040eb40e040e640ed4e20e240e040fd2eb0,0xe14e10e5fd2ecfd126fd202fd1260ea1101150115011b3011bc011011c1011b4011b4011c1001b21e0b4001c71e0fc3011b5011bc010101101bc011010101010,0x101001b211001e0b601101bc4545050b61e00e04011050f290e0454501100cb1e10f9d1fd2ee1e2f25fd2eff9dfd122f9d01010101001fd2f011001e0fd2f101,0x1e10cb110fd1221e0fd2f21e0f231e0991b14b61b64b11f784b31b34fd2ce1b1b11fd2f31b41b41fd2f41f9f4b51b54fd2df14141fb6414b61b19191b11fd2f,0x51e0b61fd2e5414b645454b1b6b611b14fd2eb5b6f2945457117fd2f611f9dfd2f7f9dfd122f9d1fd2f81e0fd2f97171fd2fa1fd12210bb0f290bb0f290e15f2,0x9b60f290f2900f2900f290f190f290990b14b60b64b10f604d80d84fbd0b1b10f804f190f194fd2e004040f98404b60b19090b10fd2e6404b645450b144b1045,0x450440fd2fbf19f19fd2030404330b2464f08434de560b2304e1305e0355f25355fd2fc30451fd2fd41550fd2fe303131304e155464545465546564fbe43e145,0xe043e0446c456443fd2e14e155454b643b04543343435434b64b65455454454455435445544b6744735533b9b9334543447443e10e370e070e0b20e0b30e0b30,0xe0b10e1b3b30e12f9c0eb80e0fd2e20e6b60e0b20e4f3c0edf2d0e05040027420e170e070e047470010ebf230e0fd2ff0f250e62c92c90e6fd3000e11e0f0101,0xb221211900211421140e01e000212100211f23211fd30101101140114021401220220201010201140114020201202402101020e21202424e024041e0001e004,0xe200110f25002202c92c90e2fd30210110101020c71e0dc221b4010b200212100211521140e2112100211211f23211fd30301101150115021b3012202202011b,0x401012c1011bc011bc020201202bc02101020e21202bc2552051e0001e005e20120e0210f2502c92c90e21010f291011c9f3af3ac56fbafd2c7c9f65c56202b2,0xc246fd304c206b2242fbc22c26c262e4fd2d3fd2d6c9c72233c26c2633c52c5220fd305b2242024f2eb62f3c2e0f3c22f2ec9f3a2e33f52232f2e24c25c54252,0xc2c52c5c5fd2eac5c5fd2ec2fd2effd2f7c52fd2fb3c2c532f23f2320c2c21fd30621c2c20fd307202121203f25f252c22c22e1c2f25f23f3c2f233f252fd308,0xfd30923c2c2323230e340e040e040e040ebfd2050e040e040e640ef604e20e110e010e3101004e10e810100fd308fd131fd206fd1310ef6010e010e0c70e0b60,0xe0b10e0bb0e2b60e2b20e050e040e0f250e0fd30a0e6f230e0fd30b0e350e050e0bc0e0bc0e5c70e2c10e0bc0e0bc0e6bc0edbc45450e110e010e045450e5fd3,0x9fd132fd207fd1320ef3070e070e0b90e0fbf0e0b20e0b60e0b50e0b10ecb5c40e13fd2e30e6f2f0e2b60e0b20ef00f5247470e05040e370e070e047430e0f2,0x50fd30c0e3fd3020e23b9b930ea10e3f230e51e0f04010b21e29001e041e041e0f251e0fd30d1e0001e10e311011401140114011401101010101011401140101,0x1101401101010e211014e2041e0001e004e40fd3001e0001103b9b930e31100f230101010c71e0d01e0b4010b2001e1001e051e041e0f251e0fd30e001e1001,0xe00e11101150115011bc011bc01101011b401011c1011b50113010101101bc01101010e21101bc5e1051e0001e005355301100f291e003b9b930e2101001100f,0x234b244b244b24b14b24b15454e2545454544b2b245454b1494b194459fd30ffd31049594545495b34b35cc4b1b14b1499b6494bb5b4495bb495b54b55de7447,0xfd13355fd133fd311f24fd208f2474547474fd1335fd1335]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1:List (List Nat):=[[y1,y3,y02,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y43,y4],[y1,y3,y0,y2,y03,y5,y4],[yh,yd,y3,y0,y2,y5,y4],[yd,yy,y1,y3,y0,y2,y5,y4],[yd,y1,y3,y0,y2,y5,y6,y4],[yd,y1,y3,y0,y2,y6,y4],[yd,ym,y1,y3,y0,y2,y4],[yd,yL,y1,y3,y0,y2,y5,y4],[yd,y1,y3,ye,y0,y2,y5,y4],[yH,yd,y1,y3,y0,y2,y5,y4],[yd,y1,y3,y7,y0,y2,y5,y4],[yl,yd,y1,y3,y0,y2,y5,y4],[yd,y1,y3,y0,yg,y2,y5,y4],[yZ,yd,y1,y3,y0,y2,y5,y4],[yh,y1,y3,y0h,y0,y2,y5,y4],[y1,y3,y0h,y0,y2,y5,y4],[yh,y1,y3,yV,y0,y2,y5,y4],[y1,y3,yV,y0,y2,y5,y4],[yh,y1,y3,y0,y2,y0w,y5,y4],[y1,y3,y0,y2,y0w,y5,y4],[yh,y1,y3,y0,y1e,y2,y5,y4],[y1,y3,y0,y1e,y2,y5,y4],[yh,y1,y3,y0,y2,y5,y0d,y4],[y1,y3,y0,y2,y5,y0d,y4],[yh,yr,y3,y0,y2,y5,y4],[yh,yy,y1,y3,y0,y2,y5,y4],[yh,y1,y3,y0,y2,y9,y5,y4],[yh,y8,y1,y3,y0,y2,y5,y4],[yh,y1,y3,y0,y2,y6,y4],[yh,yL,y1,y3,y0,y2,y5,y4],[yh,y1,y3,ye,y0,y2,y5,y4],[yh,yo,y1,y3,y0,y2,y5,y4],[yh,y1,y3,y7,y0,y2,y5,y4],[yh,y1,y3,y0,yg,y2,y5,y4],[yh,yw,y1,y3,y0,y2,y5,y4],[y1,y3,y3X,y0,y2,y5,y4],[yN,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y49,y5,y4],[y1H,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y3Y,y4],[yy,yr,y1,y3,y0,y2,y5,y4],[yr,y1,y3,y0,y2,y9,y5,y4],[y8,yr,y1,y3,y0,y2,y5,y4],[yr,y1,y3,y0,y2,y5,y6,y4],[yr,y1,y3,y0,y2,y6,y4],[ym,yr,y1,y3,y0,y2,y4],[yr,y1,y3,ye,y0,y2,y5,y4],[yo,yr,y1,y3,y0,y2,y5,y4],[yH,yr,y1,y3,y0,y2,y5,y4],[yr,y1,y3,y0,y2,y5,yp,y4],[yl,yr,y1,y3,y0,y2,y5,y4],[y8W,y1,y3,y0,y2,y5,y4],[y1J,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y40,y5,y4],[y8X,y1,y3,y0,y2,y5,y4],[y1,y3,y1p,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y8Y,y4],[y4s,y1,y3,y0,y2,y5,y4],[y1,y3,y1f,y0,y2,y5,y4],[yy,yL,y1,y0,y2,y5,y4],[yo,yy,y1,y3,y2,y5,y4],[yy,y1,y3,y0,y2,y5,yp,y4],[yl,yy,y1,y3,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1:LN true stop_T 9 stop_d_9_1:=lSF (nl:=719) (nx:=stop_x_8) (dH stop_P 7276 51 [0xb22f2db2f7122b22b12b22b12b222b22b2f1a2b22f3a22f2d2fd3122b22822b1fd313fd3149b12cc2f24929e12fd315fd31692fd317988fd3182b2b22b3992b1,0xf24b32bb2b42b42bb2fd3198b52b58fd31a29929f242e28fd1372fd137829fd31b2fd31c889282805050bc0bc0e2b200b200b20b10c70bb0bc0bc9595011001b,0x410f300b11b41b10fd31d9595011001100f0e1b31b40b3fd31efd13afd20bfd13a0090090bb0b10c70901010b2b201010f211b50b51b4b23f2fb2f8d3b93b93b,0x2f1a3b23f3a3b23b13b23b133f2f3fd31f33b233b239b9b9fd3209e13b1fd321fd3229b13de3fd323fd32493fd3253f0a93fd326b99b93fd319b9b3b9fd3273b,0x33b9cd33b9fd20cb93fd20d3c499f0ab53b139fd3283399f0a393bb3b43b43bb3b2b23e100b2b2c10b20bb05fd3290b250b20b20b20b200b2fd20e0b2b60b20b,0x205050b2b20b2fd3120b2b60bb0b200b2bb0b2b20b2fd31f75750b611b6001fc510f30757501100110fd32bf9efd20ff9e0e21010101202b2556f0b406b2252c,0xc455464545462256462e45545224556465fd320202424205e024420451921550fd32c20212120255f0a255fd32d425452e2452e1b02252525252245544945445,0x42554254954552442472e2c82c824527474252501101e05fd30f01e05b6011b3011fd3150110119011b40119011c1001b21e0b4001b21e0fd32e011b5011fd32,0x30150110101010101101011b6011fc501001e0b6001b21101014545050b61e00e04011050f300e0454501100f301e10fc11fd32f1e2f24fd330fc1fd13bfc101,0x10101001fd33111001e090101e10f30110fd13b1e0fd3321e0f0a1e09b61b1499fd3101949b1b6199b31b39fd3161b1b1191b4191fd333199b51b59fd324149,0x1941414191b11b1911b61fd3341141445454b19b611b14959f3045457117fd33511fc1fd336fc1fd13bfc11fd3371e097171fd3381fd13b10bb0f30090bb09b6,0xb149094b1099d8099fd3170b1b1099f19099fd32500b600f305f3090fd1440f3000900f300f300f300490940404090b10b19040445450b144b1045450440fd3,0x39fd144fd210fd1440404403b2556f08406b2353de455464545464556465fd318433435545334356463e004e1305e0355f24355fd33a30451941550fd33b3031,0x31304e254545454454343b034535434344954554544544554354455449744735533bfbf334543447443e10e370e070e0f010e0b30e020eb80e0fd3260070ef11,0x5040027420e170e070e047470010ebf0a0e0fd33c090e62c82c80e690e220b21e0dc221b4010b200212100211521140e2112100211211f0a211fd33d01101150,0x115021b30122022020101020118011cd0250120202010202100101002022552051e0001e005e20120e0210f2402c92c90e21010f301011c9f3af3cb86b8fd311,0xb8f3ab86202b2c2f3a6fd33eb806b22f3a2fd31922c26b862e4f3afd31eb8f3a2233c26b8633b82f2ec5f5f2202420242e1c9f3a2e1fd11e22f2e2fd32b23232,0x24c25b84252c2b82b8c5b8b8c5b82fd330fd336b82fd3393c2b832f0af0a20b8c21921c2c20fd33f202121203f24f242b82c22e1c2f24f0afd20c2f0a3f242b8,0xfc723b8c2323230e0fd2110e0b20e2b60e250e040e0f240e0fd3410e6f0a0e0fd3420e350e050e0f150e0fd31b0ebc40e0fd3280050ef6045450e110e010e045,0x450e5fc7fd146fd212fd1460ef3070e070e0b90e0fd31c0e0f040ebb50e030070efe047470e05040e370e070e047430e0f240fd3430e390e23bfbf30ea10e390,0xe610b21e0d01e0b4010b2001e1001e051e041e0f241e0fd344001e1001e00e11101150115011c0011801101010101011b5011301501101010101011001010010,0x15e1051e0001e005355301100f301e003b9b930e2101001100f0a022005b2005b22e2b102e002e005020502022b1032203220020020022002202202200205002,0x20220320220e02e101100252b422023e12e5002e010e12e0b122020b6232e0322022002202e10e210102025b225b222b22b12bb2b12fd2b12e0b652b65fd329,0x2e0b122b13fd345232b65b2b22572757525b6b4fd3465b42b635732fd3472b32b32cc7fd34829792fd3492bb2b1b12b42b6bbb63fd34a2b53b52de2f28272e2f,0xd2132325523f287323230220b2220b22e2b3002b222002b20b2020b202022032203220202002bb22002e0b6002b2200220020b20020202203202e25272e30110,0x2b42023e10e221220e12e1002e032e03022002e102232e00e21010202b22b222bb2b12b22b12b222b22b22b22e23fd34b232fd2142b1fd34cfd34dd7b12cc2f,0x9ed72d7fd34ed7fd34f2b4fd350b42fd21538832b2b22fa1fd352929fd353fd3542bb2b42b12bb2fd3553b52b53fd3562f9e2f9e22b42b4228f822f8232b4b42,0x388323230e320e020e020e020e0b20e0b20e2f100e320e020e620e4b20e3b60e0bb0eb2e20e42020e110e043430e42020e32e10ef6020e020e220202020b200b,0x200b20b10bb0b10e22022b04201100b1292b1090191094b04301200fd3572b3290b302202fd216230b2b20090b4001010bb0b10b40bb0fd3582b50b52901010e,0x320e020e020e020e090e0c70e2b20e320e020e620e2b60e0b20e6b20ea2e20e01010e510e03e10e02020e72e10eb10e010ec2020fd2b2202fd2110bb0b1fd211,0xb2fd217c10b10b20fd2110b2fd20e0e3fd359202fd2112b0720b11fd35a1b10fd349011001fd35b10fd2173b0730fa12b32fd35c0b3012002202fd218230c7c,0x70bb0b40b10bb0fd35d1b50b51fd35e00b40c70010101010220b2220b22202e002e00b2020b20202e2b5003b222003b202020220220020b200202022002bb220,0x2e0b6003b22002e3011002b4202e1527223e1022002202eb0e32100220101002200220220220e0b22b222fd2b32e0fd219b22b22e3bb2b12b22b13b223b222b,0x9b92fd156fd35ffd156fd3602b4fd361b42fd21a2b1fd362fd363fd156b12de3f82f8232b92b92e2fd3552b32fd3642b32b9fd21b23fd21c2b4b422fd35dfd36,0x59fd366fd367293f82f8232bb2b42bb2b123b423b43b2b200b2b2c40b50bb03fd3450b230b2303fd34b0b20e0fd3590b2b603b2b50b53b205050b2b20b2fd368,0xfd3690b200bb0b200b2bb3b2b67575011001fd36a10f4b3573011001103cdcd30e21010101202b22e0f0b202b22e0cc2e162e052e852e052e352e062e002e2,0x2252e10212e00202e202e0f822e032eb52e652e6525e12252e05b65e122b02ec787b02e101101150114011f22011fd34e01010101001b21219001b2121fd36b,0x11011f20011fd35f010101101bc001010e0120012010101101101bc4545050110e31e00545450110121e02170110fd36cf20f20fd21e1e00e2101001e100131,0xe071101010e0c70e090e0b20e0fd3490e350e040e0f2c0e0fd34f0ebf270e0fd3600e2b60e2b20010e0f9e0e020ebf820e030e6b60ef00b645450e250e050fd3,0x6d0e145450e5fd36ef27f27fd21f0e91b4b61b15b4b6fd3461b45b4b11b4b4b31b3b4fd3501b419191fd35b1b11b1b11b41b4b4b61b4b4b51b5b4fd36115151f,0xb8b11b1b611b61fc511b41b111b1b41fd36ab11b1b675757b6115fd36d5b6b475757117b411b4fd36ffd157fd157fd2201e17171b41b41303b2323f08303b232,0x3de3e163e053e053e063e053e053eb0323230335323f9e3e0230313130303131303e553e553eb5b65e53353e5537b0b073ebb03e40e320e020e0c70e0fd3700e,0xb20e0fa10e020e020eb20e020e6b60e0b20e420ef0020e0507002e10e370e07e10020ebf820e03020e62e10e6fd3710e32b22e0fd372002b22e090220122012,0x202e002e00102010202201220122020b22e2b6002e052e070e0221002e1002e0f822e030202022022002010020202201202e1b02e00110021202484b00022020,0x2202e10e2fd37310110202e262e0f4d2e002b22e0fd374202b22e0fd3552e6c72e0f3a2e332e032e402b22e002e0b62e7fd32b2e632e45272e3c5fd36cc5fd3,0x6e22fd36f2e03e12e10212e00202e0b42e10c12232e73fd21b2e53e12e10e330e030e030e030e0c70e0fd3750e0b20e0fd35d0eb30e030e630e2b60e0b20ef20,0x37e10e05070e570e03e10e0f9e020e3fd3730e23e10ea10e330e71b2121fd376001b2121901101130114011301130101010101101130113010b212112b6001e0,0x51e07121f9e1e021e0001e10e310101101300101001010110110134b04b0011001e00343b04330fd3711e0001103e10e31100301015b255b255b25b15b55b15f,0xb9b15b1b657575e2b15b15b2b275757575e0b655b67b6575f047fd3775b37b35cc7fd37859795f045bb5b45b45bb7b65b57b15b17c2f287cb55c2e2755b07c27,0xf28cb5c252b52b12b12b22b1b9fd3792ccf06b12b2b22f04b9929b9fd37a2bb2b42b42bb2b18b52b58b6f062f04f06fcd22b222b22b2fd2e42b22f0422f042fd,0x3682c22822c2fd221f062fd37bf06fd37cf06fd37d2fd37efd37ff062fd380f068f06b92fd381c22c2fd2212fd1602e0fd1602f04828f042fd382fd3832b988b,0x9282804909404040b2900b2090b29c40b10b50b1900f040fd369004044c24901100b1191b1090191094c24901100fd3841b3190b30110c2e10b2b20e2f041019,0xbb090b40bb0b61b50b51b101010b50b10b10b20b11fd3850f041b10f041b30b31fd3860b2b20bb0b40c70bb0b11b50b51b607070fd2b6c20c2f040b200b20e3,0xc20c27c27b0011001fd38710fd3887c27b001100110c2e10e2f04101f04010103030fd2b7303f040e2b200b200b20b10b50bb0303f535c25011001b410f4b0b1,0x1b41b10fd38935c23011001100f0e1b31b40b33c2c230e2f10090c70901010b2b20f21101b40b61b50bb1b1220b2665f04225cc660b2250b223253b620655257,0x2061216020212120236b525636e25e16622656b366252fd37b5e095e0b0225e12e2625e02252e0855252b6225252e06e02e056565c265652556256b96e0526f2,0x82f2862e26262552766b9262501101150114011f22011fd37c01010101001b21e09001b21e0f0401010101e0401501101101b6010e01001b211001e0b6001010,0x11b601e04545050110e31e00545450110171e270110f16f20f20f161e00e2101001e100131e071101010e0b20e090e0f040e0b20e0b20e2b60e110e0c20e0f28,0xebb50e030e350e040e0f2c0e0fd37d0ef0040050e5b60ebb60e145450e250e050fd38a0e145450e5f33f27f27f330ea1101150115011b3011fd37e010101010,0x11c1011b4011b4011c1001b21e0b4001b21e0f0411b101501101101b6010e0101011b6011fd36a01001e0b6001b21e1b501e05e100110e05011050f4b0e03553,0x1100f4b1e10fd1621f531e2c23b5b5301010101001100110101e10f4b110b51e13fd38b1e1b5c41e0b5b51b15b61b65b11f7af83b31b3f83fd37f1f9f19191f,0xd3871fd38c1b41b41fd38db1e015b61b651f7fb11b1b61fd2e51e0b611b61fd38e1b1b1b51b5b1b175757b6115fd38a5b6f4b75757117fd38f11fd162d6b5b5f,0xd1621e17171d6fd3901b5d610bb0f4b0bb0f4b00b600f4b5f4bb60cd0cd0e23030f19b60b15b60b65b10f6acdd80d8cdfd3800f8009090fd3883b1b103b60b63,0xfd2b9303b60fd2e60e0b63b1b60f193b17575057035730cdf2803cdcd30f19030e370e070e0b20e0f040e0b20e0f040e1b3b30e12fd3810ef0020070e3b20e4,0xb60e280eb80e45070027720e370e07e10010ebb50e030c20e628280e6b90e220b21e0f042219010b200211b621010b2211521170e01e000212100211b5211301,0x1011f280114021b301220101010102010102e102f28012012028010e01001010228012e0c2f2842f28011001e00f28484b900110c20022028280e2b910110101,0x20b21e0dc221b4010b2010b221211b600211521150e2112100211211b5211301101150115021b301220101010102010102e1025012012028010e01001010228,0x12e0552011001e00535530120e0210c2028230e21010b910110e350e040e0f550e0fd3820ef10b20e090e0b20e0f040040050e5f5a0ecb20e4b600d00e14545,0xe310e31010045430e8101003cdcd30ef6010e010e0c70e0f040e0c70e0b20e0b20e2b60e250e050e0c20e0f530e7b5c40e13fd3910e350e050e0f150e0fd383,0xef00bc0050e5f870ebc40e15e10e310e035530e53cdcd30edb2b20b12b30b32b10b12b10b32b60b2090b20fd3920bb0b40b20bb0b22b50b52fd39302b60b220,0xb2202b60e62022662011001b610b66e10120022026260e210101010b20b10b10b25ccf1b2990ccfc20bb0b40c70bb0cc8b50b58fd394020202020e6202257205,0x7005f1c50f1c7575099290022028280e28090505141414141fd2e711911b21b11b21b11e241446464191494b11b31b14b34191b094646b0f0b11966b61b31b16,0xb3cb116e21991e1b01611bb191b41bb6fd3951b56b519cb1612b22b12b12b249929f1b1992bb2b4292bb298b52b58fd3961212e21212e2121225424114219129,0x4545212b02e28282112b0181212107060b20b10b20b1060fd0f90fd2e800fd32c0e360fd0f90b16b36b10b36e107fc260fc20b0fc260fc26e10b169b30b36fc2,0xb6b60cccc0bb0b40c70bb0f0b6b50b56fd3970f0b699f0b9006b006e10e2609060b01212e21212e3b22b12b22b112122662611521b412f0b2bb1b31b12b36e12,0x1262f0e22b422b62b32b12bb262621122f10191c729b01612b3b421212f211b52b51b42b22b12b12b26ccdf2ccf082cc69296fd3982bb2b42b42bb3ccf0b6252,0xe25252e232322662656525df62df366326262e262325523663232363b133b23b13b23b18363fd2e93fd32d3e7b16b36b13b36e2f0b6f0b3f0bf0b63f0b36f0b6,0x3de3b16b53b36b63f0b89398fd3993bb3b43b43bb3cccc868636833f0b66f0b33fd39afd39b336633fd22833fd228366b3c4b36b56b356566b6b656565656e0f,0xbb56b56f0b5656e0f08b36b36f08565656566b6b656685b95b05e266b986fa68fd39c68656e28558b06fd22a6b9fd39d8665229b6b62b1292e2b149249b14b3,0xb32e28282e1b3e029492b0f0b92e282842424242e2f282824e12b094294984b0fd39c24b02b0fd39e48492828202424205e02442041215020212120220cc4619,0x2219560f0b255d0255fd39a4242e24242e245224522525224554494e12554254645464549545524424c82e346225628282b02552e2b04845e025255cb4656452,0x2c7556f0b506c7252cc552e15e065e2622556b356252fd39f2e05e36565fd3a0202525205e02572051215020212120255c4255fd39b5252e25252e2525225e2,0xf155e125e0255f445e12b0b02b072e282822552b02787b02525]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2:List (List Nat):=[[yy,y1,y3,y0,yg,y2,y5,y4],[yw,yy,y1,y3,y0,y2,y5,y4],[yZ,yy,y1,y3,y0,y2,y5,y4],[yT,y1,y3,y0,y2,y9,y5,y4],[yT,y1,y3,y0,y2,y5,y4],[y8,y1,y0,y2,y9,y5,y4],[y1,y3,ye,y0,y2,y9,y5,y4],[y1,y3,yC,y0,y2,y9,y5,y4],[y1,y3,yC,y0,y2,y5,y4],[yH,y1,y3,y0,y2,y9,y5,y4],[y1,y3,y7,y0,y2,y9,y5,y4],[yl,y1,y3,y0,y2,y9,y5,y4],[y1,y3,y0,yg,y2,y9,y5,y4],[y1,y3,y0,y2,y5,y0g,y4],[yI,y1,y3,y0,y2,y9,y5,y4],[yI,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y4t,y9,y5,y4],[y1,y3,y0,y2,y4t,y5,y4],[y8Z,y1,y3,y0,y2,y5,y4],[yZ,y1,y3,y0,y2,y9,y5,y4],[y0O,y8,y1,y3,y0,y2,y5,y4],[y1S,y1,y3,y0,y2,y5,y4],[y1J,y8,y1,y3,y0,y2,y5,y4],[y1,y90,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y4e,y4],[y0p,y8,y1,y3,y0,y2,y5,y4],[y1K,y8,y1,y3,y0,y2,y5,y4],[y1K,y1,y3,y0,y2,y5,y4],[y1,y3,y91,y0,y2,y5,y4],[y8,y1,y0,y2,y5,y6,y4],[y8,y1,y0,y2,y6,y4],[y8,y1,y3,ye,y0,y2,y5,y4],[yH,y8,y1,y3,y0,y2,y5,y4],[y8,y1,y3,y7,y0,y2,y5,y4],[yl,y8,y1,y3,y0,y2,y5,y4],[y8,y1,y3,y0,yg,y2,y5,y4],[yZ,y8,y1,y3,y0,y2,y5,y4],[yD,y1,y3,y0,y2,y5,y6,y4],[yD,y1,y3,y0,y2,y5,y4],[y1,y3,ye,y0,y2,y5,y6,y4],[yo,y1,y3,y0,y2,y5,y6,y4],[yH,y1,y3,y0,y2,y6,y4],[y1,y3,yb,y0,y2,y5,y6,y4],[y1,y3,yb,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,y6,y4],[y1,y3,y0,y2,y6,yp,y4],[yl,y1,y3,y0,y2,y6,y4],[y1,y3,y0,yk,y2,y5,y6,y4],[y1,y3,y0,yk,y2,y5,y4],[yq,y1,y3,y0,y2,y5,y6,y4],[yq,y1,y3,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y5,y6,y4],[yw,y1,y3,y0,y2,y5,y6,y4],[yZ,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y2,y5,yc,y6,y4],[y1,y3,y0,y2,y5,yc,y4],[yD,y1,y3,y0,y2,y6,y4],[yJ,y1,y3,y0,y2,y6,y4],[y1,y3,ye,y0,y2,y6,y4],[yo,y1,y3,y0,y2,y6,y4],[y1,y3,yb,y0,y2,y6,y4],[y1A,y1,y3,y0,y2,y6,y4],[y1,y3,y7,y0,y2,y6,y4],[y1,y3,y0,yk,y2,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2:LN true stop_T 9 stop_d_9_2:=lSF (nl:=719) (nx:=stop_x_8) (dH stop_P 7315 29 [0x706383606b0b067e020cc66b0f0b82b0cc660f0b706b08b060806b08b060636b56b56367767668757275727e2b078766b9676b067b96675667567676b0b068b0,0x6b96e0b07266b0b382b0fd3a166786b088b0fd39e68686e572b057582b0b097b0786b06e0b0b086684129696f0b4169892cc4542424546454546426646824664,0x2b054582b0e0814e1616b9b94e08941416983618163636b56b5634e18464e284b04b9464e06b944b94e2b094894b96b046b0b9fd39d884e084968686e284b04b,0xb0466b068668212b4656d0616b4252cc552e155665e166226e1225e085e086e02e112323216552582561216b0253c121251b423236b525636252e25252e2526,0x225656586565255625686e0526b02862822522626255286682266226011011401140114011401010101e1b101010101011401140140110110140010101e09001,0xb211010e01011014e2040110e31e004e20110171e270110fd3a2fd167fd22cfd1671e0b10e2101001e100171e071101010b2b20b14b60b24b10b24b30b34fd3a,0x30b2090b10b10bb0b40b20bb0b24b50b54fd3a404b60b240b2404b60090b200b20e0b60b2404b645450b111b1001b610b6454501100110fd3a5fd167fd22cfd1,0x670e210101010e2404099499b30e240404040e21010e2404011071170110fd3a6fd168fd184fd1681990e21010191fd3a707171010104040104010404040e312,0x120e2404047544054747070170e31710747471e007e2fc20701010b0077f20077fd3a8191e007721b312770110f1bc8fd16dc81770e271019001b017007718,0x771b0010114141144114414141e271217121e2414e0554455455455477174747741715745451e0771e17e2b3771e17c17e0f207e0fd3a971e171919121977cbc,0xb11c8cbf1bc8fd16ec81771e171711219171277187719cb1fd16e172722b22b12b22b12e17272e272722b17f1b7b12cc2f22f1b72cc7e12f1cf1c72f1c787f1c,0x2992b3792b17b32bb2b42b42bb2fd3aa8b52b58fd3ab2992972fd22d2e0f1b28282972787928281e851e0411c11e621b41e0912191e0dc1e3f201e0fd3ac1ec2,0x1e021e55e1151e351e35e21e221e021b31e2f221f1bf22fd170f221e921e221cd1e081e0c11e16c5c56fd3ad16461c54f1b66c5fd2eab8b8c5fd3a2fd3a5b82b,0x8f3ac52fd22ec5fd36cc5f1666c5646564656e3df66b8fd3a6b8f3dfd3a66dfdf6dfdf6e2f20f20fd3ae761b8167fd3af27fd3aa6619b8219667fd3b0fd22ec1,0x61fd3b116c16f22f22f1b6b86f1b266b8266f1b6f1b66f22f20f1b6f206f226e0fd22eb8fd3b2b8f1666b8fd22e2b8fd3b3fd3b4fd3b5b82f1636e1b83f1666f,0x160101010101150114011f22011fd3b601e2f3f011011f20011fd3b7010101010e31100110e21014545050110e31e00545450110171e270110fd3b2fd171fd17,0x6fd1711e001010110101001e0911010c7171e0711010104040404010401040e31300130e2404474704754405070170e3171074747077f227fd3b807071190771,0xb01b0770110f16bfbff1607e2fc40701010b01e1770e11190711001b01700731b577130101141414141e6b29f1a1b11b21b19b61414454549114941915949945,0x45b011b0b411b49f0e9f0e1b3199b39b3fd3b3fd172fd1cbfd172191191199b01b011b49b41b4199f21f211b599b5c4191e851e041e0f221e0cb1e8bb1e3f201,0xe0cb1efa04545151e351fd3a71e2545451e271e271e1fd3b4fd174fd22ffd1741ef0091e09171e071e4b21b11b11b21b15c11c75bb1b4b4b31b3b4f0e1c7191b,0x11bb1991b4b4b51b5b4f2115151bc1bc1e6bc1bc75757f44115fd3a751b415c175757117b411b4fd3b5fd174fd22ffd1741191197171b41b41141414141e3441,0x144171317131e241445454771747445544554774171574554557117e1f227fd3b97e11b91977cb11cbf16bfbff167711771e0771e17117117e0b5771e17c11e1,0x31917131199771139cbcb1bfcb17373737373733b23b13b23b13e57b97f177e13b17f167b13de3f17f1773f173f20f1673de7b9973fd3aab9b3b9fd3ba3b33b9,0xcd33b9b933c4797b53b139733997393bb3b43b43bb3993fd23133f1631b21b11b11b249919b9b31b3b9fd3bb1991bb1b4191bb39f16141414141e64144545411,0x44191394543b011b031133b9b931e131b013131e951e041e0f221e0fd3bc1e8b41e091e091e0d01e2c11efa05e1151e351e35e21e281e2c01c11e1f16f20f20f,0x161ef2031e0b51e5f200e0b10e24fd2c40e040e040e0b10e840e040e090e2b20010e040e040e0b10e840e040e640ec4e20e240e040fd3bd0e14e10e5fd3befd1,0x7afd232fd17a0eab2b20b1490b24b10b2b2b30b3b2fd3bf0b10b10b2090bb0b40b20bb0b2b2b50b5b2fd3c00490b2404040b20e0900b60b20040445450b111b1,0x19109454501100110fd3c1fd17bfd233fd17b0e210101010e0b30e75fd3c20040e0fc20e8f270e0fd3c30e7500990e1290eb80e090ef2045450e250e050fd3,0xc40e145450e7f3dc8fd190c80e92b22b12b22b14242e24242e2f282822b149294b129cc2b14b32b3492bb2b4292bb298b52b58fd3c52994294e1299429484929,0x42992e2828249294842828040404040e6b20b10b20b10404454501100191090bb191b1094545011001100f0e1b3190b3fd3c6fd17dfd234fd17d0900c7009090,0xb10bb01010c7c701010f211b50b5190e0bb0e75fd3c70e0f2c0e0fd3c80e0f3f0e3f270e0fd3c90e710e090e090e5c70e090e090e090ef2045450e250e050fd3,0xca0e145450e5fd3cbfd17ffd17ffd2350eeb50e75fd3cc0e0f2c0e0fd3cd0e0fc40e740e750e0b90e090ea990e1390ef2045450e250e050fd3ce0e145450e5f3,0x3bfbff330ecb20b10b10b25def160ccb9b30b3b9fd3cf0defc40bb0b40c70bb399030303030e63037575057005f1750f1735730b99005503b9b930e299039030,0x34e2b24b14b24b1b94b94e2343434344b1494b1494b9494e29943949943949b9b34b3b9fd3d04b14b549494bb3b4493bb39de944b93b9cd33b9b933494394994,0x3e10e29090b6b60f5bbbc1090fd3ca09bb0bb19059c1c109090bc0bc0e2f5b0b60fd36d0b601010bc0bc01100f5b1f0d1fd3d10f0dfd3d211f0dfd3d3f0df0cf,0xd0f5b090fd3d4090fd3d519019fd3d6fd3d701011990f5b1f0c0f0c1fd3d8fd3d91f0c1fd3bd9b69fd3c49f0d99b6b6f5bc19fd3ca9f03fd3ce9f0c9f99b6f0,0xdb6fd2eb99b6fd3dab6fd3dbb6fd38ab6f0cb6fd3dc99f0dfd3ddf0dfd3def0dfd3dff0df0cf0dfd3e0fd3e19fd3ca9fd3e2fd3e39f0c9fd3e4f0cf0cfd3e50e,0x770e0cc0e0b30e0b30e0b10e1b3b30e1290eb80e090efd050fd3c204090047470e270e070fd3dc0e147470040ebf270e0fd3e6090e6f3dc8fd192c80e690e220,0xc755491249050dc00141400145515540e2141400155155f27155fd3e701020201e1025b3055205b0020101020558055cd050505050e6505e2051e0510151fd3d,0x11105e20110e0150f2c0f3df2cfd194f2c0e21010f5b1015fd3bef65b82c52b8fd3c1b8fd3a6f1bfd3e802cc6469606fd3e9b8429f3d26e1b826e0f432b8fd3c,0x6fd3cbc7b82f3336e1b836c5c56fd3ea06460c54f3d66c5fd2ecb8b8c5f43c5fd36ec5f3366c5646564656e3b8fd3a666df6dfdffd3d3fd3df6dff43df6e2f27,0xf27fd3eb064b8460f43065fd3ec5606f2cf2cf3d6b86f436f3d66f2cf27f3d6f276f2cf43b8fd3edb8f3366b8f4366f330e0c70e090e0b10e0bb0e95fd3c70e1,0x490e0f2c0e0fd3ee0e6f270e0fd3ef0e710e090e090e5c70e290e090e090ef2045450e250e050fd3d40e145450e5fd3edfd195fd196fd1950ef7070e0b90e090,0xe0de0e090e0b50e0b10ecb590e1390efa047470e050fd3cc04090e470e070fd3e30e147470e0f2c0fd3f00e390e2f33bfbff330ea40e390e610c755491149050,0xd00014140014551554155f2c155fd3f1001414001550e11030301e1055c0055805b003010103035b50553050505050e6505e2051e0510151fd3d81105e201100,0xf5b1150f33f27f27f330e2101001500f2701101150115011b3011bc01010101011b6011b4011b1011b11e0b1011b5011bc0150110101010e0101011b4011b401,0xe1b4001b21101015e100110e05011050fd2380e05e101100fd2381e10f6d1fd3f21e2f6dfd3f3f6dfd199f6d01010101001100110101e10fd238110fd1991e0f,0xd3f41e0fd199110b2b20b15b60bb5b10b2bcb30b3bcfd3f50b2090b20fd3f60bb0b2b4b60b10b1bb0b2bcb50b5bcfd3f705b60b250b10b10b20e0b600b1b40b2,0xb10b10b17575011001b610b6757501100110fd3f8f6dfd199f6d0e210101010202010b1010b102020e270b0070f3e0022002202020b1757b1052b37200110e0,0x70170b00f370e0787b02110b3b307bbc10b01b4071b40b0bbc100b0fd3f91b01b4001c7b0e0fd3fa0b08b50b58fd3fb1b31210b30b32b32b30b322b0fd3fc1b3,0x22b3e12b32b3070b0070b0001b0001b00b0101fd3fd1770cb1b00cb1b0b0fd3fe18e01b02121212121e05fd3ff21e0b1b621b31e02119211b42119211c122191,0xe0b422191e0fd400211b5211fd4011212e2121221212121e022112212122b3b342b01e324211292f4c2e0484b021e1b312b321212b32211221b32b32b321e221,0xe7fd4021e42f4c112fd1bd1e0fd4031e081e0b41b11b11fd4041b15b4f62fd4051b35b4b1b3b4b31b419191fd4061b11b3b31b31b3e01b4b4b51b5b4fd407151,0x51b31b31e6bc1bcb35b35b0f62115fd3d15d8b4f575f575b311b3b3b41b31b3e41e1b01b01b4fd4081b41b41212212b1212b121221212122f482b42b42d71fd3,0xf2221b42212122b155b3b125255b325b0fc8115fd3d22d721b42f482f482e0d75b552112b01121cab02b3bbb32b31b32b41b12b3bbb3e22fd409b5b52b58fd40,0xa2b012b3b32b32b31b32b31b42b31b31b3221b4b3b32b5b52b5b32f481b41b42f481fd40b1b41b41fd40cb01b511b4b42f481b52b51b4b4fd40d1b5e01b4d72d,0x722b22b12b22b12fd2bb22b32fd2ee2fd32f2e2f532b522b1b3e0b12bb2b3e02ccd7fc8d7fc82b3b3b42f48d7b5b5fc82b4b32fd3f9fd40e929fd40ffd4102bb,0x2b3e02b12b3bb2fd411b5b52b58fd4122fd3fcb32b3b322b3b32b42b32b5b52b5b32b4b42fd413b5b5fd4142f48b528fd41562c52212b1212b12e1fd2ef2fd33,0x22f022c52fd36f2c5fd3f3fd3f822c3f4d2232322b165c0fd4166b1c0b62526626dfdf6dffd3d3262662f022f022e036632b5b52b061216b02f02bbc1261b42,0xfd4171b426bbc122fd409fd411661b4221b466fd418fd4193b3b326262b3262b3262266226e0b3b5b32b53b32f02c3fd41ac3fd41b2f02fd41cfd41dc3fd3b3c,0x3c7fd41efd41f36636e02f0236263d6336e133141414141e6fd4201b1191b11414454549114959b44b19b6191b1499fd4214545b011b0b411b49fd4221b3199b,0x3fd41afd1a2fd23dfd1a219b411c719199b01b011b49b6191b11b4c7b41b419fd4231b59b5191b41b11b11fd4241b15b4f44fd4251b45b4b11b4b4b31b3b4fd4,0x261b4c11b11991b41b4b4b61b4b4b51b5b4fd42715151bc1bc1e6bc1bc75757f44115fd3d45c1b475757117b411b4fd41bfd1a3fd1abfd1a31b419119b47171b,0x41b410101010101011b6011fd428010100100101010100110011010175750b10b61e1050bb001e0050fd3d5070110b00fd23e0e075750b01e10b301100cb1e10,0xcb1fd40b1e2f49fd41cf49f59f49011011c1011b4011b101191e090b0110b51101011b4011b401e1b4001c7110101e10cb110cb1e0fd4291e0f591107070bc0b,0xc0b20b1fd42ab60b2fd42bfd42c0b10fd2f000fd3310e3bc0bc7b07b00b11c11b10bb01f3f10f3f01f3f10f3f7b07b00fd3f91b31fd42d0b301100110fd41df4,0x9f59f490c7c70bb0f3fb4b60b10c7bb0fd42e1b50b51fd42f009b40c70c701010101ea5c11e1b1b61e0b31e0b01e391e0b41e0b11e0c11e0f3f1e0b51e0b01ef,0x145451e351fd3d6141e1b01fd23f1bb145451e2cb1e2cb1fd40c1e2f58fd41ef58f86f581e291e0b41e491e0b41e5cb1e0cb1e0fd4301e0f861e0b21b11b11b,0x21b1499c11bb49b119b0b31b3b0fd4311991bb19b4b61b119bb19b0b51b5b0fd432141414141fd2f11191e34144b04b049191499fd3d74191bb94b04b0b011b0,0xbb11bbfd41ff58f86f58191919b41b01b01bb1bb103030303010b1010b10e270b0070f390013001303037b07b00b1757b10500110e070170b00f380e03b5730b,0xb0b3b0fd4330b30b011fd40200cb1b01b00cbb0fd4131b01b0b0b93b5b530b5b507bbc10b01b4071b40b0bbc100b0fd42e1b01b4001c7b0e0fd4341e0070b00,0x70b0001b0001b011b50b51e0770cb1b50b51b03b03fd4351b5b5b0b5c4131e95fd4361e1b1b61e0b31e0fd4371e391e0b41e091e0c11e091e0b41e091e0fd438,0x11b01efe04b04b01e441e191f541314b5b043b01fd3fd1e2f541e2fa21fd4141e2b93b5b531ef40b51e1d61e0b51e031e0b51e0b41b11b11fd4391b15b4f63fd,0x43a1b45b4b11b4b4b31b3b4fd43b1b419191fd43c1b11b5b51b41b4b4b6b4b4c115151bc1bc1e6b51bcf4a5f4a5b0f63115fd3d85c1b4f4a5b55b011b0b4fd41,0x511b4b4d6b5b5d61e1b01b51b4b41b5b5b4b51131313131e2f321b41b41f3b113b1113b11fd3f4131b413113113f265cd5b0f88115fd3d93f2631b43f323f323,0xb155b5b1353e155b535b011b03f321b41b43f323fd409d3b3d3fd43d3b3b4fd40d1b91b4b4b93b5f14b53f141f321b41b41f323b011b0b01e0fd4291b41b41fd,0x4303b01b5b013bbf32c111b4b43bbb5b511b4b11b4b43f3211b5b43b511b4b4b5e11e2b5b4b5b5113b4f263f883b93b93fd2f23fd3323e3b23b13b23b13fd38b,0x33d63f26b9b9f88f26f88f26f883b4d6b43f323b1f32c1b5b13bb3b5d6b53defd3feb9fd403b93f32b9b4fd40833fd411b9b3b9fd43e3b33b5f14b53f143b4b4,0x33fd42efd43f9fd440fd441393fd435b5b5d633bb3b4f21b63bbb53b133b4b53b53b43b4b41b4b41b15b61b65b11f9abcb31b3bcfd4421fd2f319191fd4431b1,0xb11fd38cbcb51b5bcfd44415b61b651b11b11fd2f51e0b61b1b41b41b11b11b175757b6115fd3da5b6fd23875757117fd44511f6dfd446f6dfd199f6d1e17171,0xfd4471fd19911b4b65b4b6fd3461b4b4b31b3b4fd4481b419191fd4491b1b11b4b4b51b5b4fd44a15151fd2beb11b1b611b61fd33411b41b11b1b41fd38eb11b,0x1b675757b6115fd3db5b6b475757117b411b4fd44bfd11afd164fd11a1e17171b41b417e2f787b17fd44c7b17b37b37e2b07f3e7f3e7f3e7b17f1c7b17f1c7b3,0x7b37f1c7e0fd3dcb0d8f377b07b0b39b37b3b37fd44db0b47b4b0fd44e7fd44ffd1bbb57b5fd450fd451b3e197b3b3fd452b3e57b07b07fd453979fd454fd455,0xb0fd1bbb0191b11b11fd4561b1499fd4571949b1b6b39b31b3b3191b4191fd458199b51b59fd459141414141e64144b3b34b39491149e0f4c4949b391b3e211b,0x3e21e19fd45a1919fd45b1fd1bd1d7e1fd45cf9ad7b1fd45dfd45ed7b1b3fd2bfb3e1fd2f6d7fd335d7fd445b4b4d7fd38fb5b5d7b3b1b3e0b1f48c1b3e2fc8d,0x7fc8fc8d7fc8fd3ddf48e0d7b5b5fc8b3b4b3fd45ffd44dfd4609fd4619fd462fd463b3e0fd464fd465b5e1fd466fd467b3fd452b3e5b4b3e0b5e1b3fd468b4b,0x4fd469fd46ab5b5fd46bfd46cfd46db5b5b4fd46e1b41b11b11fd46f5b4f62fd405b3b4b31b419191fd4701b3b31b4e0b5d61b5b4b4fd471fd47215151b31b31,0xe6bc1bcb35b35b0f62115fd3de5f62b4f575f575b311b3b3b41b3e51e1b01b01b4fd4731b41b46c5c56fd474f7a6b16fd475c5b1b366b3fd2f7c5fd336c5fd44,0x6c5fd44bc5d666c56b16dffd476fd4776b1dfb66df6e2dfdf6dffd3dff02d8f026e2b5b5fd478fd44f69fd47996fd47afd47bfd4656b4fd47cb46fd47d6b3e06,0xb36b36b366b3b5b36b56b3fd47efd47ffd480fd481d666d6d666d617171bc1bc1fd2f31b1fd482b61fd483fd484fd4851b11fd2f811fd3371e3bc1bc7b07b07b,0x1f3fb61f3f1b17c1fd23ec17f3f1f3f17f3ffd3e0fd3e1b0f3ffd23e7b07b07fd44d1b31fd4867b37117fd46811f49fd47ef49f59f491b4b41997fd4871b57b5,0x1fd48819b41b4197171fd4891f591]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3:List (List Nat):=[[y1,y3,y0,y2,y6,y0g,y4],[y0p,y1,y3,y0,y2,y6,y4],[yq,y1,y3,y0,y2,y6,y4],[y1,y3,y0,yg,y2,y6,y4],[yw,y1,y3,y0,y2,y6,y4],[y1,y3,y0,y2,yc,y6,y4],[y1z,y1,y3,y0,y2,y6,y4],[ym,y1,y3,ye,y0,y2,y4],[yo,ym,y1,y3,y0,y2,y4],[ym,y1,y3,y7,y0,y2,y4],[ym,y1,y3,y0,yg,y2,y4],[yw,ym,y1,y3,y0,y2,y4],[y92,y1,y3,y0,y2,y5,y4],[y1,y1g,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y41,y5,y4],[y1,y2s,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y93,y4],[yL,y1,y3,ye,y0,y2,y5,y4],[yo,yL,y1,y3,y0,y2,y5,y4],[yH,yL,y1,y3,y0,y2,y5,y4],[yL,y1,y3,y0,y2,y5,yp,y4],[yl,yL,y1,y3,y0,y2,y5,y4],[yw,yL,y1,y3,y0,y2,y5],[y0Z,y1,y3,ye,y0,y2,y5,y4],[y0G,y1,y3,ye,y0,y2,y5,y4],[y0G,y1,y3,y0,y2,y5,y4],[y1,y3,ye,y0,y1i,y2,y5,y4],[y1,y3,y0,y1i,y2,y5,y4],[y1J,y1,y3,ye,y0,y2,y5,y4],[yo,y1,y3,ye,y2,y5,y4],[y1,y3,ye,y0,y2,y5,y1n,y4],[y1,y3,y0,y2,y5,y1n,y4],[y94,y1,y3,ye,y0,y2,y5,y4],[y1,y3,yY,ye,y0,y2,y5,y4],[y1,y3,yY,y0,y2,y5,y4],[yO,y1,y3,ye,y0,y2,y5,y4],[yO,y1,y3,y0,y2,y5,y4],[y1,y3,ye,y0,y2,y5,yp,y4],[yl,y1,y3,ye,y0,y2,y5,y4],[y1,y3,ye,y0,yg,y2,y5,y4],[y1,y3,ye,y0,yg,y5,y4],[yw,y1,y3,ye,y0,y2,y5,y4],[yw,y1,y3,ye,y0,y5,y4],[yZ,y1,y3,ye,y0,y2,y5,y4],[yo,y1L,y1,y3,y0,y2,y5,y4],[y1L,y1,y3,y0,y2,y5,y4],[y1,y3,y1D,y0,y2,y5,y4],[yo,y1,y3,y0,y2,y5,y4u,y4],[y1,y3,y0,y2,y5,y4u,y4],[y0F,y1,y3,y0,y2,y5,y4],[yo,y1,y3,y0,y2,y0j,y5,y4],[y1,y3,y0,y2,y0j,y5,y4],[yl,yo,y1,y3,y0,y2,y5,y4],[yo,y1,y3,y0,yg,y2,y5,y4],[yo,y1,y3,y0,yg,y5,y4],[yo,yw,y1,y3,y0,y5,y4],[yZ,yo,y1,y3,y0,y2,y5,y4],[y4h,y1,y3,y0,y2,y5,y4],[y1,y3,y2t,y0,y2,y5,y4],[y1,y3,y0,y2,y1Z,y5,y4],[y1,y3,y0,y1o,y2,y5,y4],[y1,y3,y0,y2,y5,y0r,y4],[yH,y1,y3,y0,yg,y2,y5,y4],[yH,yw,y1,y3,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3:LN true stop_T 9 stop_d_9_3:=lSF (nl:=719) (nx:=stop_x_8) (dH stop_P 6615 32 [0x141414141e6fd48a9fd48b1b1191b19b61414454549114959b4499fd4214545b011b0b411b49fd48c9fd48d1b3199b39b3fd47ffd1c7fd1cbfd1c719b4191919,0x9b01b011b49b41b4199fd48efd48f1b599b5d6191b41b11b11fd4905b4f44fd4251b4b4b31b3b4fd4911b4f3f1991b4b4b51b5b4fd49215151bc1bc1e6bc1bc7,0x5757f44115fd3ca5f44b475757117b411b4fd480fd1bffd1cdfd1bf1b41919b47171b41b41191b11b11fd4931b1499f031949b1b619b0b31b3b0fd49419919f3,0xf19b0b51b5b0fd495141414141fd2f91191e34144b04b049191499fd3e2b09fd23f4b04b0b011b0fd46911f58fd481f58f86f58191919b4b01b01fd4961f8617,0xe2f397f397f9f7b17fd4977b17e2b07f397b57f397b07b07b17f177b17f177f177e0fd3e3b0f17f387b57b07fd44ffd1bcb3fd498fd4997b37fd45399fd45a7f,0xd46ab0b0fd1bcd6b5b5fd1bc7b5b57fd487b0b47b4b0fd49a9e07b07b0b59b57b599d6fd49bb5b5d6b0191b11b11fd49c1b1499fd49d1949b1b6199b31b39fd4,0x9e1b5b5191b4191fd49f99d6141414141e64144949491149e0f544b5949e0fd4541199fd46b11fa2d6b5b5fa21e1991b5b59b5d61b51f26f3bf88f26fd2c0f3b,0xf14f3bfd2faf3bfd338f3bfd4a0fd38cf3bb1fd4a1fd4a2f3bb1fd447b4b4f3bd6fd390b5b5d6f3bf26f14f26f88f26f88f88f26f88fd3e4f26b1d6d6b5b1f32,0xc1f32e0f26b5d6b5f08f88fd455f14fd45bf14fd4a3fd465f14b3fd4a4fd4a5f14b3fd46cfd46db4b4fd473f14d6b5f14b5f14f14fd4a6fd487fd4a79fd4a8fd,0x4a9fd4aa9fd489b4b4fd496d6fd49bb5b5d6d6b5e0b4e0b5b4b5e0b4b41b41b11b11fd4ab5b4f63fd43a1b4e0b3b31b3b4b4fd4acfd4ad1b419191fd4ae1b5b5,0xb4b4d615151bc1bc1e6b51bcf4a5f4a5b0f63115fd3e55f63b4f4a5b55b011b0b4fd46e11b4b4d6b5b5fd1c11e1b01b51b4b41b5b5b4b50e1b0f37b30bb0f370,0xbb0f37020200f3700f37080802020f600b10fd4af0b102020e22020b17f1c7b10f1c2b0720770787b02990d8d80fd4b08f190f198fd4b19d89290d828280fd4b,0x2809fd4b32bb2f4c292bb292b12b12fd4b42b149294b129d8499298f19298fd4b52e19f4cb32e24929f4c28284242e24242f282822994294e284929499d89282,0x89fd4b648492e1f02f02b32bb2f022bb2f022e2f022f02232362c522f6a2b12fd4b72b12e1fd2fb2fd339232322b16df6b12df26626df6df36632f19d82fd4b0,0x69296fd4b83d8d826266d8e02f193d836630e1b0f38d60cd0cd0bb0f380bb0f3800f3800f380303030303030f800b10fd4b90b10e23037b07b00b17f177b10f1,0x707703b0730fd4b0cdd8cdfd4ba0d80fd4b299fd4b603cdcd30f19f1939e1f190f19394bb3f54493bb494b14b14fd4bb4b149494b1499d8499fd4bc49939f173,0x4439f5493cd3cd34949f543e14e1f284cd4e2343449494e2994399fd4b344993cdcd33949e0f190b2b20b13b60b53b10b23b30b33fd4bd0b2090b20fd4be0bb0,0xb40b20bb0b13b10b53b603b60b2303030e6b2303b66e1011001b610b636630110011036630e210101012b22b12b22b162f062e2fd2fc2fd33a2e2b92622b16c4,0x2b56b12cccc2f08b9929b9fd4bf2bb2b42b42bb2b16b52b56b626f0862cc6f086f082f08f0862f086e126262fd2442e0fa62f08626f082fd4c0fd4c12b966b92,0x628141414141fd2fd11911b21b11b21b11e241446464191494b11b51b1494191b094646b01166fd4c21b3196b3cb116e21991e1b0f0816191bb191b41bb6b61b,0x56b51b1cb1610b20b10b20b10706060fd0fe0fd2fe00fd33b0e360fd0fe0b16c40b56b10f086b30b36fd4c30dede0bb0b40c70bb0b169b50b56fc4b6b66e107f,0xc460fc40b0fc460fc46e1069006b006e10e2f0869099f08060b0131313131e6b21b11b21b113136e211531b413f083bb1b51b13c43663b011631133f0e1b31b4,0x3b336631e2f10191c71931611b4b43f21131b43b61b53bb1b17062b0260688730cc66b0f08b03b0de660f08626b36b362706b0e060806b0e0606776776757375,0x7376687e2b078766b966756675686e0867676b0b068b067686788b096e073857583736b06c4668b03fd4c466b08b0668686e27b0787b06b06b0b0b9fd4c58668,0x4239696f084269bf93de45434345464545468b0b04664385458343664683b01424261688626b36b362bf94141698261b01624e48464e284b04b9464486b046b0,0x8fd39c4e2b0948944684488b046e0b08686e284b04bfb944644b998668323b4656dc626b4353dc553e155665e1663e05e0b05e0b06e0336e13e0132323165532,0x6b335623561316b0352c131351b43235cd635353635353e6686e0565653556353565658868633663633663355336b063b03b93e05304e1305e0355f55355fd4c,0x3041415030313130330de46194319560f084e45454e234344543454334344954554e255435464546454455449b044b035535cb4645563bfbf33b03554343e04,0x4bf445e03e3465643303c7556f08506c7353de553e15e065e265e06565fd4c63e05e033556c456353fd4c7303535305e0355f15355fd4c130513150303131303,0x57535353535353e65f445e535e03535e2c47b0b0735533cdcd3e0553b033b0b073b03e1439b6b64b1394e2b149449b14b94b949943433443b0c493b93b939494,0xb0f0893e14e1b94b94e2343449b04b0fd39d4e2b09439b0fd4c5449b03b0b0334b040e370e070e0b1002f9c0e0f010e880e080e4f2d0e0b20ef1020e0507002e,0x10e370e07e10020eb80e08020e62e10e680e720e020e0b10e020e020ef1020e020020e3b20e2f2d0e220ef10507002e10e370e07e10020ebf530e0f53020e62e,0x10e6f530e2b2b20b12fd4c80b22b10b22b10b32f2d0b30b10b20b30bb0b40b20bb0b22b50b52fd4c902f2d0b220b2202f2d0b20e0f2d00f2d0b2002022572011,0x1fd44c10fd4af7575012002202f242f240e210101010202050705070202002200220e6202070f1c77050cc2277220e2770e07e007e227997e0b10770705050,0xb0077fd1d6077fd4ca227b3227e0f227270702202828007e10e17b077007e087e0b00e27707fd4cb08085e2f3e5f3e5b25b15b25b157575e2f3e5f3e7f1b575c,0xc5cccc7f1c575fd3c255f1c55f1c75757f1b5b3597b179e17cb55f22f1bf22fd1d6f227b3597b15b35bb5b45b45bb7fd4cc5b57b55de755b07979cb5cb50e770,0xe0b100290e0f0b0e880e080efd050cc070f1c2e10e370e07e100290eb80e08020e62e10e680e222024242b3e01b3b30220282802020ea2020794090110019109,0x484b00b3b30e28080e2fd4cd101901010ef5150b0002e10e3b00e3b0070078780020e3f370e0c70e2bb0e080e08020e620e1202002e10ef1080e780e08020202,0x20e6b20b10b20b1020225f552011001b410f370b11b41b10fd4cefd24558501200f0e22b400f0e2b3290bb28280f1000c700b3090b30bb01010c7c701010f21,0x1b50b51b40e870e070e0bb002fd4cf0e0dc0e48f050e18fd4d00efd0507002e10e370e07e10020e5c70e0f370e080e08020e62e10e680ef917070e2707002e10,0xe370e07e10e0b5002fd4d10e0fc90e780020ea8f050e13fd4d2020e62e10e680e22020b20b10b20b102020e62020b17fd4d37b10cc2b07207700b0fd44f70fd4,0xb038732fd4d4f340fd4d5fc90bb0b40c70bb3fd4d2f050b920022028230e28030303002e100778e0b0778e0b5228b38b322080b38e19f050e18e10e320208030,0xf530302020e6202087fd4ca7f84082872077008fd45070878878b028808b903080803003fd4d288008f0588fa7280802202282280e38fd4d6800880080083b23,0xb13b13b23b18fd4d73de8b1398b53b38f053b38b5398b33bb3b43b43bb3fd4d2f05f843fce383b93fd2ff3fd33c3e68b9b98f84fd3a8f84fd3e63fd3fbfd451f,0x843fd4b138f0583fd4c48b98b938833fa788f0533fd4d8fd4d933fd4da88f0533fd24a33f0530ef51504002c8420e1b00e0b00e3b00700484b00010ebdc0e0d0,0xe0fd4d8090e9b3020028280ec90e780e0b00e870e070e0c70e0b30e0b30e0bb0e1b3b30e12fd4cf0e680e0fd4db0efd05070027720e170e070e07e10010e5c7,0xe2c10e0c40e0fd4d90f150e628280e9fd4dc0efd1707007e10e07070e27070e170e07e10090e0f050e0b30e0b50e0b30ecb5c40e13fd4da0e0b30b3020fd4d1,0xe0b90080fd4cd0e38e10ea90e780e1b9fd4dd0e27070e2b9080e680b907707b07807700b0fd45370fd4b2787b08fd4cdf3400b3c4b30b50b30e28f05b50b58f,0xd4d60b9b3f408fd4de0b308808e10e1b9fd4ddf05080800121200174b01b047c89fd24cfd24c12c8b31b382188001b01b00e34040104010404040fd3000b9090,0xb90e2404047944094c8480919190901910948b04b0b01e00b9b903010103038b50b5831b9118190b901108e108090fd4dc0800b9fd4dd180080101b9e29b99fd,0x4dffd24dfd24c8b9b3b9b388cdb98b9fd4ddf059b9f8eb98b9f5388b9b988b9fd3718b988b98fd4cb988b9b988fd3fdfd45498fd4b3b98f058b9fd4c58998e3b,0x58b58ea002e10017881b087010c78e0d0118b4080d0228b31b32200181b0001880e12020103010302020e620208858b0052882011001b0108e221108c0030101,0x3038b50b583181210808228028280e28101800180082e0b1020b22e292e042e040e0221002e1002e0f532e0f530220122012202e002e0010201020202020201,0x2201220202022022002010e31202e142e001100212024e1002202002202e10e2f53101102020b2b20b12fd4e00b22b10b22b10b32f3c0b20b30b30b10bb0b40b,0x20bb0b22b50b52fd4e102020b2202f3c0090b20e3b2202fa42542011001fd45610fd4b44545012002202f252f250e210101014e2b24b14b24b15454e25454545,0x449949545cc449494459fd3fffd45749594545495b34b15cc4b14b34b3494bb5b4495bb495b54b55deb044b0cb55f2cf3df2cfd1d9f2cb0454b04b04cb5cb52e,0x852e092e212e092e092e2bb2e082e082efc0b02e01e12212e31212248482e312ef2012e312122181e12e712e011212e21212e3b22b12b22b112122592b011521,0xb412f4c2b11b41b12fd4e29585212b02f0e22b422f0e2b32c72bb28282191292bb1b31c72b3b018129921212f211b52b51b42b22b12b12b22b149294b129f051,0x992bb2b4292bb39f341212e21212e212122b94241142191294843212b92e28232112318121212823232f532849284928818b98e0b52328282322398822891212,0xe212121122112e312212e0894284114e088448921912848482818e09228b3228b32e38228898f341188118b32112881181189221e12e312193f73383b93fd301,0x3933b23b13b23b13e3f3433fd24e8b9b989e13b18fd4e38b13de3fd401fd45993fd4b538838b98b93f058b58f343b338833f4088f3433c48b38b53b339fd4e43,0x3898393bb3b43b43bb3993e11e0dc0102020101190114021b301220220110118011fd4e500212100211521170e01e000212100211c4211fd4e4020202020e620,0x22b0b042b0091e0001e009484b000110f1500220282802010120fd4e61011010100131300174b01b0470e0bf9fd24ffc91b9b9001b01b000138b51b583040404,0x4010201020fd3020b9090b90e24044b0b048b00479440909191909019109484bf02bfb3820b3080fd4cd1b90b9001108e1088020101021e008090fd4e608118,0x811b9901018b98f5389898fd4cdf05fd4e7fc9fd24f8e3b58b589b9f66b98b9b98b9e18b9fd3738b988b98b9f40b98fd39eb9fd4e89b98fd402fd45a98fd4b6,0xb988b98b9b38b9b38e6cdb98b9998e111b39b31b51b31e241489f051e289b51b5891e24141b99b31b3891e1b99f34141414141e24144b994894191894894b998,0x118e318121291e0d01e0b42129112e11e281e042211b3b311212fd4e91e82e112121212115211f4a2181e021212121211b521131212e21212e2121228b08281e,0x121e028e221e18128221228282112181e122112280b2b20b12fd4ea0b22b10bb2b10b32c10b2090b20fd4eb0bb0b30b30bb0b22b50b52fd4ec02020b2202dc0e,0x3b40b2002022572011001fd40410dc7575012002202c02c00e210101015e2b25b15b25b15c05d85fd1b55b05e2c05cd5b3b4d8d85c05d8b05b05e0f62b4fd405,0x5b45d8cd5c05c0d85b3c0b15bbb0fd4ed59b095dc5bb5d8b35b35d8bbb6c0fd4ee5b5c0b55dcb0c0d8c0c05d85c0d8c0e255c0b0c0c0cdc0dc5c05fd4ef14141,0x4141e2b21b11b21b11e24144c04b041144b1191b1494191c094c04b0b0dc119c0c0c11b31bbc0b3c011c0e21991191b41b01c011bb1b31b31bbc0fd4f01b5c0b,0x519c01c0107070bc0bc0b20b10b20b10e6bc0bc7c07b00b11fd4f11b10dc011001fd40610dc7c07b00bb1b31c10b30dc11dc00110c0e10c7c70bb0b30b30bb0d,0xc1b50b51fd4f200b40c7001010101f573f8f383c03fd3033fd33d3e3b23b13b23b133fca33fd2518c0c08f57fd3acf57fd3e73b4fd407b43dc3b18fd4f38b13d,0xc3f5788f5738c08c038833bb8b58c13b33dc88dc33b4b433dc898fd4f43938fca83fd4f53bb3b33bb3b333b433b43b4b40013130017c0b01b0c070e120c7c0c0,0xb0dc12b0b40c00dc001b01b0001b0b0138b51b53303030303010201020e63038c0c080b0b05b0b005011001b010b0388302c0b3820b3081180e01b00b9038830,0x88020101021e00e111808110b9101b012191e0dc121b41e091e8cd1e041131ecb5c41e13fd4f51e02121e251e0f57121b31e021e121e2211b01ef208c0c081e6,0xcd38b083b0181e6b9138831e781b91e1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4:List (List Nat):=[[yH,yZ,y1,y3,y0,y2,y4],[y04,y1,y3,y7,y0,y2,y5,y4],[y1M,y1,y3,y7,y0,y2,y5,y4],[y1M,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,yU,y2,y5,y4],[y1,y3,y0,yU,y2,y5,y4],[y4s,y1,y3,y7,y0,y2,y5,y4],[y1,y3,yY,y7,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y1h,y5,y4],[y1,y3,y0,y2,y1h,y5,y4],[y0F,y1,y3,y7,y0,y2,y5,y4],[y0t,y1,y3,y7,y0,y2,y5,y4],[y0t,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,y4v,y4],[y1,y3,y0,y2,y5,y4v,y4],[y1a,y1,y3,y7,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,yp,y4],[yl,y1,y3,y7,y0,y2,y5,y4],[y0x,y1,y3,y0,y2,y5,yp,y4],[y0x,y1,y3,y0,y2,y5,y4],[y0o,y1,y3,y0,y2,y5,y4],[y1,y3,y0J,y0,y2,y5,yp,y4],[y1,y3,y0J,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y5,yp,y4],[y1,y3,y0,y2,y5,y2u,yp,y4],[y1,y3,y0,y2,y5,y2u,y4],[y1C,y1,y3,y0,y2,y5,y4],[y1,y3,y0A,y0,y2,y5,y4],[y1,y3,yW,y0,y2,y5,y4],[y1,y3,y0,y2,y5,yX,y4],[yl,y1,y3,y0,yg,y2,y5,y4],[yl,yw,y1,y3,y0,y2,y5,y4],[y1I,y1,y3,y0,yg,y2,y5,y4],[y1N,y1,y3,y0,yg,y2,y5,y4],[y1N,y1,y3,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y1j,y5,y4],[y1,y3,y0,y2,y1j,y5,y4],[y1K,y1,y3,y0,yg,y2,y5,y4],[y1,y3,yY,y0,yg,y2,y5,y4],[yP,y1,y3,y0,yg,y2,y5,y4],[yP,y1,y3,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y5,y4w,y4],[y1,y3,y0,y2,y5,y4w,y4],[y95,y1,y3,y0,yg,y2,y5,y4],[yw,y1,y3,y0,yg,y2,y5],[yw,y1O,y1,y3,y0,y2,y5,y4],[y1O,y1,y3,y0,y2,y5,y4],[y1,y3,y1F,y0,y2,y5,y4],[yw,y1,y3,y0k,y0,y2,y5,y4],[y1,y3,y0k,y0,y2,y5,y4],[yw,y1,y3,y0,y2,y5,y4x,y4],[y1,y3,y0,y2,y5,y4x,y4],[y4m,y1,y3,y0,y2,y5,y4],[y1,y3,y2v,y0,y2,y5,y4],[y1,y3,y0s,y0,y2,y5,y4],[y1,y3,y0,y2,y96,y5,y4],[y1,y3,y0,y4n,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4:LN true stop_T 9 stop_d_9_4:=lSF (nl:=719) (nx:=stop_x_8) (dH stop_P 5509 90 [0x11b3b4b31b51b31e25fd4ef1b458b4c11e28b4b51b58b41e25fd4f61b4518b4b31b38b41e18b4c115151bc1bc1e2bc1bc85c05b0115b9585811c08e1b01812e3,0xc22e062e0b12e0f042e0c22e0c22e73f012e1fd2812e1f2e202b22e4fd3052ee5272e36fd3ad6fd3ea22fd4742e03e12e10212e00202e202232e73fd1f32e53e,0x12e562e062e2b12e662e062e832e032e402b22e2f2e2ec32e46262e36e12262e03e12e10212e00202e202232e73fd2522e53e12e10b2b20b12fd4f70b22b10b5,0x2b10b32c40b2090b20fd4f80bb0b40b20bb0b32b10b52b302020b2202f2e0e6b2202f2e2662011001fd47510fd4b736630120022026230e210101016626c2225,0x26262c52e16c2226622c22c22e23232262df66262cc22662e26e1266c0fd476662633663326e2b12b0662fd4f9662c02625263662266226626262e16e0fd2532,0x6366fd4fa6e0fd4fb66226e0c022336e1332c0c02366323236df55f746566c55b26b16b25b15c55c55e266c56df6e0cc6cccc656565dffd416fd4776df5df6df,0x6e0de6c46b36b56b1b06fd2536c0656e2b0fd4fc69b096fd3e95bb6b45b46bb6b36b56b16b3c055c0b066fd254c06652e762e0b12e0f082e062e062e73f0b2ef,0xd062cc262df2e16e12262e03e12e362e062e732e73fa62e53e12ee02e002ef30fd4fd262e2b0272e36fd3ae6fd3eb22fd4782e03e12e092e0f342262e73fa72e,0x2fd4fefd4ff2e10fd4d5202e202232e73f052e53e12e16262212421242e1c2c22b8c226c26fd5002266226f2e2e13232246e042626626e926e026366326622fd,0x4fefd4ff22196e2fc92c0212126366226226226622662e16e0fd24c26362e1b8c02336633226e0c022336e1332323141414141fd30611911b29f1a1b11b21b19,0xb61e2414464641144b1191b1494191c0946469fd24c11966c41b31b56b3c0116e21991e19fd24f16191bb191b41bb6b31b56b51b3c01612e8fd5012e062e0f05,0x2e0f052262e73f402efd0fd4f9242e36b86b822fd4792e03e12e41922fd502fd5032e732e73f342e53e12e1662e16c26e89226e12e46c06622336e1336262202,0x6202c22e1c2c22c2c22e2323226e22626626e126e0263663266220fd4d56622fd502fd50320262c0203662262262e16e0fc926362c0c0233663323230b20b10b,0x10b20b16fd5040fd3e96b10b56b30b36c40fd4d5f050bb0b40c70bb0b36b50b56b30706060c20fd30700fd33f0e360c26e107600b0fd47a60fd4b86e10fc96fc,0x9fc9006c006e10e2fd24d60fd24dfd24d060c02ef716262e36e12262e3626223e12e312e062e0f022e0b42e2bb2232ef203fd2552e8626223e12e532e032e031,0x212e212122f0222b422b22b12b22b112122662611521b412f022b11b41b12fd505366321262f0222b422c42b32b52bb262321122f10191c72931612b4b42f021,0x21b42b31b52bb1b32e8c02e062e0bb2e0d02e0c02e0c02e23dc2efd052c02e36fd3b16fd3ec22fd4172e03e12e312e0c02e2b42e0f022232e73fca2e53e12e1b,0x82f752202420242e1fd3082b82e2fd506fd50722b8f3a22323224c05b84252c0b82b8e12c3fd41ab82f02b86b8fd3b3b86b8fd50838b832d0d020b8121c00202,0x12120220fd509b86192219c060fd50a3f55f552b82c02e3b8622c068f55d0fd2562d03f552f022c3c72e23b883c3c7c72323e0b868633c3c72e1c7fd50bc36c7,0xfd50cc3c7c76202c7c0c76fd50dc306c72c72fd50e22c06c362e2c3c7f023386c3633f502f672202bc202bc2e1fd3092fc72e2323227c05c07252c0c02f50fd3,0xb2f50fd3ed2c3fd41bc32f0238832c4c420c0121c00202121203f15f152c02c02e18f15c4c42c43f1522c3c72c72388323230e340e040e040e040ef10b10e040,0xe040e240e240ec90e0b20e44e20e310e3101004e10e810100fd506fd1dbfd257fd1db0ef6010e010b2b20b14fd50f0b24b10b24b30b34fd5100b2090bb0b10bb,0xb40c70bb0b24b50b54fd5110b240490b2404f5a0090b20e0b40b200b2404f5a4545011001fd42010f29454501100110fd507fd1dbfd257fd1db0e210101010b,0x20b10b10b24990cc4b30b34909090bb0b109bbb60909c70bb0de4b50b549040404040e64044545049490059b4fd4214909454504400550fd508fd1dcfd258fd1,0xdc090090040405050ef51504002454420e390e39090045450010ef10b30e0d00e0fd5120ea90902090028280ef6080e0902020b20b10b20b102020e62020b1cb,0xfd5139b10cc29f5599209900b4fd42290f37988cb2990b3090bb0b30bb0b40c70bb0fd5098b50b58fd51409929002b42b4028280e280908080ef214b04b00e05,0x40e3b00e0b00e3b007004bf430e0f550fd5150e390e5b00b0003bfbf30ebd00010e990ebb50e030ef2145450e390e35040e2909004454430e8f550fd5160e2b,0x909003bfbf30efa1b500100990e139030303030e6b20b10b20b103039b9b9cb09900b4fd42390f380b1cbfd5179b10de39cb9930b9900b9b400fd509b9b3b9fd,0x5180b33b9b930e2c4090b50bb0990390bb0b40bb0c703b403b43990c7c70b15fd5190b25b10b2bcb30b3bcfd51a0bb0b10b20c10bb0b40b20bb0b2bcb50b5bcf,0xd51b05f870b250bc0bc0b20e0f8700b40b200bc0bc7575011001fd42410f30757501100110fd50bfd1ddfd259fd1dd0e210101015f4455f6955b25b15b25b15f,0x615f6157575e2f615f615c7c775757f44575fd3c755f44b4fd4255b45c175757fd51c5b37b35cc7c1597b15bb5bb5995b45c1bbb67fd51d5b57b55de7997c155,0xc1fd50cfd1defd25afd1de7595b0c77979c15c15fd1a92faa22b22b12b22b12fd2c122fd25b2fd30a2fd3412e2f532822b1fd51efd51ffd1a9b12cc2f15fd25b,0xf152fd39ffd1a9fd3b6fd1a9fd3ee2b4fd426b42f4cfd1a988fd4c62c7c72bbf15b32b3f4cc12bb2b4292bb2fd50e8b52b58fd5202fd4cff152f15fd25b22b42,0xb4228fd1e02fd1e082b4c72fd52188fd5222828fd1aa3fab3b93b93fd30b3fd3423e3b23b13b23b13fd39133c43fd1aab9b9fd3a0fd1aafd3b7fd1aafd3ef3b4,0xfd427b43f543b1fd523fd524fd1aab13de3c4e03fd4c7fd4dbb9fd4e5b93b9b433fd50eb9b3b9fd5253b33b9c4b93fd25c3b4c733bbc4b5c4c4393fd526c4e03,0x3bb3b43bb3933b433b43c7c70e870e070e0b90e0fd5210e0c70e0c40e0b50e0bb0e7b5c40e13fd5260efa07e10e05070e370e070e037730e0f150fd5270e3fd4,0xe60e23cdcd30e5c70e2c10010e6c40e51e0d00101010101190114011b9011fd522011011011b50113001e1001e051e071e0f151e0fd5281e0001e10e31010101,0xe61014b04b0091e0001e0094b0b043b00fd4dc1e0001103cdcd30101011001100c401010e370e070e0b90e0b90e0b10e0f040e73fd2e30e630e0f2f0e0b20eb,0x7e10e05070e570e03e10e0b90b90e3b90e23e10ea10e330eb30e030e030e030e0b10ef1030e030030e7b20e2f2f0ee37e10e05070e570e03e10e0b90b90e3b90,0xe23e10ea10e330e6b2b20b13fd5290b23b10b23b30b33fd52a0b50b10b20c40bb0b40b20bb0b23b10b53f2f03f2f0b2303030b20e0f2f00f2f0b200b2303f2f7,0x575011001fd49710fd4b93573011001103b9b930e2101010103030303050705070e33300330e23037e1070f1777050de00770e37e007337733077fd25d7fd52b,0x707e0fd4e807e0b07b0770b0b003bfbf307e2b10705050b03799007700770e177f200737007b07700337b5773303035e2f395f3957575b25b15b25b15e2f395,0xf3975757f17575fd3cc5dede55f1755f177f16575de79977fd52c5b35cc7b3cb55cbf16f20f20f167c4595b57b1755b07997995bb5b45b45bb7f165b57b159cb,0x5f2050e770e0b90e0b90e0b10e0f080e7390efa07e10e050de070f170e370e03e10e0b90b90e3b90e23e10ea390e330efd1707007e10e07070e570e03e100b90,0xe0b30e0fd24d0e73fd4da0b90f40020fd4d40e380e23e10ea30e330e73e10077b7b08b0770e0b7b9b9b3080b5b7b9889f340e1b7b08b00033b7b5b7b53303030,0x3030b9020b9020e63037b7b078b00b97fd52b7f850b907700b0fd49870cd3873020fd4d4b7b90b90f40080fd4deb7880e1b780033b7b733088020cd0b9023b9b,0x90e18f348083b903032b22b12b12b22b1b9fd52d2ccb9b12fd4d4f052b5b9b32b3b9c42bb2b42b42bb298b52b58f34f852fd2882e2fd30c2fd3432e2b92822b9,0xf40b92fd3a1f85fd3b8f85fd3f02fd433fd499f852fd4bab988b92fd4d1b92b9f402fd25e2e0f402f34828f342fd515fd5272b988b928280ef217b07b00e050b,0xe5b00e3b007003e10e0cd0cd0e3cd0e5b00b0003e10e3f380e0c70e2bb0010ed30e930e030e03030303030e6b20b10b20b10303fd25f5cd5011001b410f380,0xb11b41b10fd52e35d03011001100f0e1b31b40b33cdcd30f1000c700c4090b50bb01010c7c70f21101b40f211b50bb190e870e070e1b9f400e1b9fd52f0e0bb0,0xe0d00e23fd5260efa07e10e05070e570e03e10e0b90b90e3b90e23e10e5c70e0f380010e330e611014141b91b939c4b31990110040404040e94b04b007940901,0x100191090b9b900fd4dd119001100c490e51e0b1010b21e291e041e041e0b91e0b91e0001e10e311011401140114011401010101010101010114011401010110,0x14001010e311014e2011001e004e40b91e0001103e10e31100301010b2b20b14fd5300b24b10b24b30b34fd5310b2090b50b10bb0b40b20bb0b24b10b54f5204,0x40b2404fa50090b20e3b2404f524545011001fd49c10fd4bb4543011001103b9b930e210101014e2b24b14b24b15454e2545454544994545449494459fd436f,0xd49d495949545de495b34b35cc4b14b549494bb5b4495bb495b54b15deb044b0cb55cbf33f27f27f33b0454b04b04cb5f2751b912121b91b9491b949b7b9b9b3,0x1129b7b911b99188121cd1b9123b9b91414114411441441441e6414e0b7b944894b748411441913948943b91e0889f051e081b5b7b9331e13e1b7b5b7b533881,0xe0819b73113e0b7b7331e13b918898313192f7722b22b12b22b122fa722fd260fd30d292e2b92822b1b9fd532b9b12cc2b9b929e12fd437fd49e92fd4bcb988b,0x92992b3b992b5b9b32bb2b42b42bb2f058b52b58f052b9929b92e2f05828f0529fd5282b988b928281e851e091e0cd1e0cd1e391e091e2bb1131efa04b04b01e,0x63141e2343b04331cd1e631e23e21ef2031e131e231e031e031313131e6b21b11b21b113139595b011531b413f543b11b41b13fd5333593b011b031133f0e1b3,0x1b43b33cdcd31191191bb1b51c71931b011993c4131b43c41b53bb1c70b2b20b13fd5340b23b10b23b30b33fd5350b2090b20fd5360bb0b40b50bb0bb3b10b53,0xc1030303030e3b40b200b2303d07575011001fd43910d035730110011038830e210101015e2b25b15b25b15c0585fd1b65b05e285d05b4b485c05b05b05e0f63,0xb4fd43a5b45d0e0585d08fd5375b38b35ccb0fd53859b095d05bb5f19b55b45d0bbb68c15b58b15bb8c08c08d055fd4f68e3558b088d085f198f195f4a2fac22,0xb22b12b22b122fd26122fd262fd30e2fd3442e2b92822b1b9fd539b9b12cc2f4ac0c0f4a2f4afd3bcf4afd3f12b4fd43bb42d0b988b92b4b42d0b9929b9fd53a,0x2bb2b42b52bb2bb8b52b58c12c0fd2612fd4e9c022b42b422d0828d02b4b42b988b92828141414141e2b21b11b21b11e24144c04841144b1191b149419189484,0xb0811c08fd53b1b3198b38118e21991191b41b0d018191bb1b51b41bb8c11b58b51bb818107070bc0bc0b20b10b20b10e6bc0bc7c0780b11fd53c1b10d001100,0x1fd43c10d0787b00d01b31fd53d0b3011001108e10c7c70bb0b40b50bb0bb1b50b51c100b40c700d0101d00101]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9:List (List Nat):=((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9:LN true stop_T 9 stop_d_9:=(LNa (LNa stop_l_9_0 stop_l_9_1) (LNa stop_l_9_2 (LNa stop_l_9_3 stop_l_9_4)))
def stop_x_9:=t16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:313=stop_d_9.length:=by decide +kernel
def stop_d_10:List (List Nat):=[[yi,y1,y3,y0,y2,y5,y4],[yf,y1,y3,y0,y2,y5,y4],[ya,y1,y3,y0,y2,y5,y4],[yd,y1,y3,y0,y2,y5,y4],[yh,y1,y3,y0,y2,y5,y4],[yr,y1,y3,y0,y2,y5,y4],[yy,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y9,y5,y4],[y8,y1,y3,y0,y2,y5,y4],[y1,y3,y0,y2,y5,y6,y4],[y1,y3,y0,y2,y6,y4],[ym,y1,y3,y0,y2,y4],[yL,y1,y3,y0,y2,y5,y4],[y1,y3,ye,y0,y2,y5,y4],[yo,y1,y3,y0,y2,y5,y4],[yH,y1,y3,y0,y2,y5,y4],[y1,y3,y7,y0,y2,y5,y4],[y1,y3,y0,y2,y5,yp,y4],[yl,y1,y3,y0,y2,y5,y4],[y1,y3,y0,yg,y2,y5,y4],[yw,y1,y3,y0,y2,y5,y4],[yZ,y1,y3,y0,y2,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=313) (nx:=stop_x_9) (dH stop_P 2204 114 [0xb1b6b6b1b6b6b2f6fb1b3b2b3b1b6b2f5db1b6b2f1ab1b6b2c1b1b6b2f70b1b6b2f5eb1b6b2c4b1b6b1b6b1b6b1b6b6b2f65b1b2b1b6b2b1b6b2f4db1b2b1b2b,0x1b2f8ab1b2b1b6b1b6b1b6b1b6b1b6b1b6b6b1b6b6b1b6b1b6f8bfa3f8cfa3fd1eafa3f71fa3f8dfa3fd1e9fa3fd1eaf5ffcdfd1eafcefd1e9fd1e9f8efd1eaf,0xd1e9fd1e9f73b3e0b2b6f01f66b2f6fb6e2b2f8ff01fd281b2f1af01f74b2c1f01f75b2f0ef01c1b2f67f01c4b2c4f01f69b2b6f1db2f65b6b3b6b3e0b6b6b2f,0xaab6b2b6f1db2b6f1db2fabb6b2fd288b6b2b6f1db6b3b3d9b6f77b6facb6fadf90b6f51faeb6fd1f3b6fafd9b3d9b3f51b3d9b3d9b3fd1f3b3f51f91f78f51f,0x60fd1f3fd1f3fb0f51fd1f3f51fd293b2f1af1ab2b6fd294fd295b2f5db6b6b2f8ff3cb3b2b3fb1f92b6e0b2c1fd298f93b2f10f29c1b2f79f52c4b2c4f94f95,0xb2b6b2b6b2faab6b2b6f1db6b6f1db2f1ab6b6b2b6b2b6b2f7ab6b2b6f1db6f3cb6f6ab6b6fb2b6b6fb3b6f7bf96b6f29f97b6f52b6fd2a4fd2a5f3cfd2a6f3c,0xf29f3cfd2a7f3cfd2a8f3cf52f3cf29fd2a9fd2aaf29f7cf52f52fb4f29f52f29fb5b2f1af1db2b69fd2aeb2f1a9b6b2f1af1ab3b2b3f1afb69b6b6b2c1f1af9,0x8b2f1af1ac1b2f1af1ac4b2c4f1afd2b1b2b6f1db2f4d9b2b6b2b6b2f1a9b6e0f3ab2b6f1db2fd2b2b6b2b6b2b69fd2659fd2b39b699b699fb8fb99f30fd2b69,0xfd20c9fd2b7f7f99fd265f30fd265fd2b9f30f99fd20cfd20cfd265f309fd2bb9f9a9fd20c9f30fd20cf30fd2bdb2c1c1b2b6fd2befd2bfb2f70b6b6b2f0efd2,0x66b3b2b3fd2c0fd2c1b2f10fbafd2c3b2f1afd2c4fd2c5b4b6b6b2f21fd21bc4b2c4fd2c6fd2c7b2b6b2b6b2fabb6b2b6f1db2b6f1db2fd2b2b6b2c1b4b6e0c1,0xb2fd2c8b6b2b6f1db6fd266b6fbbb6fbcb6f9bb6b4fd2ccb4c1f03b6fd21bb6fd2cdfd2cefd266fbdfd266c1b4b4c1fbefd21bfd21bfd266c1b4b4c1f9cfd21b,0xfd21bfbfc1b4c1b4b2c4c4b2b6f04fd2d3b2f5eb6b6b2f67f04b3b2b3f04fd2d4b2f79f04fd2d5b2f1af04fd2d6b2c1f04fd2d7b2f21f04c1b6e0b2b6f1db2f8,0xab6b2fd288b6b2b6f1db2f7ab6b2b6f1db2b6f1db2fd2c8b6e0c4b2c4b6e0fd221b6fd2d8b6f9fb6f80b6fd2dbfd2dcb6f4bfd2ddb6c4b6ddfd2defd221fd2df,0xfd221f4bfd221fd2e0f4bddc4c4fd221f4bfd2e1fd2e2f4bddc4c4ddf4bc4c4ddccf6fb6e1f0bfd2e3b3e0b6e0ccfd2e4f0bfd2e5ccfd2e6f0bfd2e7ccc1f0bf,0xd2e8ccf0ef0bc1ccfd2e9f0bc4ccc4f0bfd2eab6e1d9b3b3b6f6ab6fd2b3b6fd268b6fbbb6fd2d8b6fd22ab6e0b3e0b6b3b6d5b6d5b6d5d5b6fd268d5b6d5fd2,0x2ab6d5fd2ebd9b3d9d9fd2ecb3d9b3d9b3d9b3fd22ab3fd268fc3fd2eefd268fd2effd22afd22afd2f0fd268fd22afd22afd2f19b6b69f77b6f1bb6fb299b6fd,0x2f2fd2f39b69f1ab6b6c1b6fbcb6f9fb6f16b69f1b9d59b6d59b69fd2f49d5fd2f49d5d59c1d59f169d5fd2f599f1bfd2f6fd2f79b39fd2e6f1bb3c1f1bfd2f8,0xc1fd2f9f1bf16f1b9b6b6c19fd2fa9fd2fb9f169c1c19fd2fcfd2fdfd2fe9c1fd2fffd3009c4f16c49fd301c1f16c1fd302fd303f5d9b6e09fd3049fd2f4d5fd,0x305fd2e49b3f3db39fd3069b6b6f5bc19fd307fd308f109c1fd309fd30a9c4f33c49fd30b9b6b69facb6f3db6fb399b6f5bb6f9bb6f80b6f33b69f3d9d59b69f,0xd2f49b6d59d5d5fd30cfd30d9d5f5bd59f339d5fd30e99f3df5bf3dfd30ff3dfd310f3df33f3df5b9fd3119fd3129f339f5bf33f33fd313b6e1fadb3b3b6f7bb,0x6fb8b6c1f03b4b6b4fd2ccb6b6fd314fd315b4b6b4f70b6b6fd2dbb6d6b6b6b3b3d5b6d5d5b6d5fd30cb6b6c1b4b6c1f03c1f03c1e0b6d6b6d5fd316b3fd317b,0x3c1f03b3b3b4fd318b3b3fd319fd31ab3b3b4f0eb3b3fd31bb3d6b3c1f03b4fd31cb4fd31dc1f03fd31efd31fb4fd2fcb4f10fd320fd321fd322d6d6fd323b4b,0x6b6c1f03b4d6c1d6b4fd324fd325fd326b4c4d6c4b4f21b6e1f90b3b3b6f96b6fb9b6fd327b6fd328b6fd2dcb6d6b6b6b3b3d5b6d5d5b6d5fd30df03e0b6d6b6,0xd5fd329b3fc5b3fd32bb3fd32cb3fd32db3d6b3fd32efd32ffd330fd331fd332d6d6fd333fd334d6d6fd335c1b6b6f03e0d5c1d8d8f03c1f03c1f03c1f03c1f0,0x3b6e1faeb6d8b6f97b6fd2b6b6fd2ddb6fd26ab6b6d8b6d5b6d5b6d5b6d5b6d5fd336d8fd337d8fd338d8fd26ad8fd339fd26afd26afd33adef5eb6e1f08fd33,0xbc4e0defd2e9f08b3deb3f08fd33cdefd30af08fd33ddefd301f08fd33edec1f08fd33fdef21f08c1b6e4fafb6fa6b6fd2a4b6fd2b7b6fd26bb6fd2cdb6ddb6c,0x4b6b6d5fa6b6d5fd2ebb6d5b6d5b6d5d5b6d5d5b6b6c4c4b6b6c4fc7fa6fd341fa6fd26bfa6fd342fa6ddc4c4fa6fd26bfd343fd344fd26bddc4ddc4ddfd345d,0xdc4c4ddf1cf2df8bf2dfd346f8ff2db6fd347fd348f2db6d9b3b3f2dfd2a5f2df7ff2df37f2dfd2cef2dfd2def2df05f2df1cb6fd349fd34af1cb6fd34bfd2e4,0xf1cb3b3d9f1cfd2f5f1cfd30ef1cfd316fd329f1cf37fd336f1cf05f1cfc7d9fd34cd9b3e0f37c1fd34dfd34efd34ff0ef37c1fd350fa1f05c4f05c4fd352fd3,0x53b3b3d9d9fd34cb3b3f37b3d9b3d9b3f05b3f37fd354fd355f37fd356fd357f05f05fd358fd359f37f05f37fd35a9f1afa4b69b6fd35bfd35c9b69fd35d9fd2,0xe69b6d9fd34cd9b3e09c1fd35efd35f9f0ef4cc19fd360f34c49c4fd361fd3629fa4f8c9d9b3b3fa4fd2a699fa4f4cfa4fbdfa4fd2dffa4f34fa49b3d9b3d9fd,0x2ec9e2fd317fc59f4cfd3379f349fd341d9fd34cb3e1d9f4cb3d9b3d9b3f34b3f4c9fd3639fd364fd3659f349fd366f4cf34f4cfd367b4f0edcb6b4b6dcfd368,0xb4b6dcfd369b4f0edcb6c1e0b4f0edcfd36ab4f0edcfd36bb3e0b4f0edcc4b4c4dcfd36cf62fd26cf71f62d9b3b3d9fd2a7fd26cfd2b9fd26cc1b4b4c1fd2e0f,0xcafcafd26cf62b3b3d9f62fd2f8f62fd30fc1b4fd318b4c1f03f62fcaf62fd342d9b3d9b3c1c1b3e1c1d9b3fcab3c1b4b4c1fd36dfcafcafd36ec1f03b4c1b4f,0xd36fdff2ef8df2efd370f67f2eb6fd371fd372f2eb6d9b3b3f2efd2a8f2ef99f2ef02f2efbef02ddc4c4f2edfb6fd373fd374dfb6fd375fd2e9dfb3b3d9dffd2,0xf9dffd310f02fd31bfd32ddff02fd338dfc4c4ddc4e0fd376fa1fd377fd378fd379fd360fd37afd37bf02c1fd37cfd37dfd37ef0ef02c1b3e0d9b3d9b3f02b3d,0x9b3e0c4d9c4c4b3b3f02fd37ffd380f02ddc4c4ddf02c4c4dd9f5af5f9f91f5afd256f5afd2a999f5ac1b4b4c1fd381fd3829b69f1af5ab6fd2e1f5afd26df5a,0x9fd2569fc39e2b4fd31c9c1f039b69fd2fc9b69fd3839fd26d9fd343fd35499fd256c1b4b4c1fd384fd3859b39f0efd256b3fd37ffd256fd26dfd256c1f03c1b,0x4f109c19c1c1fd3869fd26d9b4f10f10c1b4c1b4fd387fd3889c4fd26dc49f21c7f10f10b6c7b6f10fd389c7b6f10fd38ac7f10f10b6c7f0ef10b3c7b3f10fd3,0x8bc1e0b4f10f03c7f10c4c4c7c4f10fd38cf44f87fcdf87f78f87fd25bf87fd2aaf87fd2bbf87c1b4b4c1fd2e2c4c4f87f44fd25bf44fd2eef44fd2faf44fd31,0x1c1b4fd31db4c1f03f44c4c4fd344fd355fd25bfd363fd25bc1b4b4c1fd380c4c4fd25bc1c1b4f10c7e0fd38dc4c4fd38ec1b4c4b4f17f2ffcef2ff60f2ff40f,0x2ffd38ff79f2fb6fd390fd391f2fb6f7cf2ff9af2ff38f2ff9cf2fddc4c4f2ff17f40f17fd2eff17b6fd392fd393f17b6fd394fd30af17fd2fbf17fd312f17fd,0x322fd332f17f38fd339f17c4c4ddfd395fa1f40b3fd396fd397f40b3fd356fd357f40fd364fd365f40f38f40fd36df38ddc4c4f40c4e0f38c1fd398fd399fd39,0xaf10f38c1ddfd39bddf38fd386fd38df38c4ddc4e0ddfd39bf38c4c4dd9f1afa5b69b6fd39cfd39d9b69fd39e9fd3019b69fd360fa7b39b3fd39ffd3a09c4c49,0xc1fd3a1fd3a29f21f54c1ddfd39bdd9fa5f8e9fb0fa5fa7fa5fb499fa5f54fa5fbffa5ddc4c4fa59fa79fd2f09e2fd323fd3339f54fd33a9c4dd9ddfd345fd35,0x8fd35999fd366fa7f54fa7fd36ef54ddc4c4fa7f549fd38e9ddfd39b9c4c4ddc4f54c4c4ddb4f21d0b6b4b6d0fd3a3b4b6d0fd3a4b4f21d0b6b4f0ed0b3b4b3d,0xfd3a5b4f10d0fd3a6b4f21d0fd3a7b4c4c4c1e0f63fd26ef73f63fd293fd261fd261fd26efb5fd26efd2bdfd26ec1b4b4c1ddc4c4ddf63fd261f63fd2f1f63f,0xd302f63fd313c1b4fd324b4c1f03f63c4c4ddfd35afd261fd367fd261c1f03b4b4fd36fc1ddc4c4fd261c1b4b4c1ddc4c4ddc1c1b4c4c4c1c4]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10:=t16 stop_d_10
theorem stop_n_10:22=stop_d_10.length:=rfl
def stop_d_11:List (List Nat):=[[y1,y3,y0,y2,y5,y4]]
set_option maxHeartbeats 0 in
theorem stop_l_11:LN true stop_T 11 stop_d_11:=lSF (nl:=22) (nx:=stop_x_10) (dH stop_P 62 39 [0xd5f1df6ff1df5df1dd9f1df70f1df5ef1df03f1df65f03f4df1dddf1dd5d9d9f8ad5f8bd5f8cf03f71f8dd5f03f5fd5ddddfcdfced9f8ed9f03d9f73f03f66d9,0xddd9f03f8ffd281f03f74ddddf75f03ddf03f67]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 12:=lSr stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18181275185159593791
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 48) (p2 := 52) (p3 := 53) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127909__k14

theorem PEqualNP.Outside.V_meta_127909__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18181275185159593791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18181275185159593791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127909__k14.upper, PEqualNP.Outside.V_meta_127909__k14.lower⟩
