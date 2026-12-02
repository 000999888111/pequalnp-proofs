import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129072__k13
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


def WD:=[[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0x3333333300000000,0x8888888888888888,0x5050505050505050,0xcc00cc00cc00cc,0xaaaaaaaa00000000,0xcccccccc00000000,0xff88ff88ff88ff88,0xffffffffcccccccc,0xffaaffaaffaaffaa],[3435973836,0xeeeeeeeeeeeeeeee,0xff000000ff00,0xcc88cc88cc88cc88,0xcccc0000cccc,0x4444444444444444,0xffccffccffccffcc,0x2222222222222222,0xcc00cc00cc00cc00,0xff000000ff000000,0xffffff00ffffff00,0xffcc0000ffcc,2863311530,0xffffaaaaffffaaaa,0xff880000ff88,0xcccc0000cccc0000],[0xaaaaaaaa88888888,0xff000000ff0000,0xffaa0000ffaa,0xffffccccffffcccc,0xffffffffffff0000,0xfcfcfcfcfcfcfcfc,0x5500550055005500,0x5555555500000000,0xcccc8888cccc8888,0xffffaaaaffff0000,0xc0c0c0c0c0c0c0c0,0xffaa0000ffaa0000,0xaa00aa00aa00aa,0xcccccccc44444444,0xf000f000f000f00,0x3333000033330000],[0xfafafafac8c8c8c8,0xfffff0f0fffff0f0,0xbbbbbbbb00000000,0x44444444cccccccc,0x5555000055550000,0x7777777700000000,0xff880000ff880000,0xffaaffaaff00ff00,0xa0a0a0a0a0a0a0a,0x88888888aaaaaaaa,0xffffffffff00ff00,0x3300330033003300,0xaaaa0000aaaa,0xaa00aa00aa00aa00,0x7070707070707070,0x7700770077007700],[0xf0f00000f0f00000,0xffff8888ffff8888,0xa0a0a0a0a0a0a0a0,0xf000f000f000f000,0xfff0fff0fff0fff0,0xaaaaaaaaaaaa0000,0x3030303030303030,0xcccc8888cccc0000,0xdddddddd00000000,0x50505050f0f0f0f0,0xf8f8f8f8f8f8f8f8,0xfafafafaf0f0f0f0,0xffffffff44444444,0x88cc88cc88cc88cc,0x30f030f030f030f0,0xf0f00000f0f0000],[0xcccccccccccc0000,0xffaaaaaaffaaaaaa,0x55550000ffff0000,0xcccc00cccccc00cc,0xc0c0c0c0c0c0c0c,0xbabababababababa,0xf0fff0f0f0fff0f0,0xf000f000f000f0,0xeeeeeeeecccccccc,0xffcc0000ffcc0000,0xbafabafabafabafa,0x6666666666666666,0x22222222aaaaaaaa,0xd0d0d0d0d0d0d0d0,0xfc00fc00fc00fc00,0xeeeeaaaaeeeeaaaa],[0x3333ffff00000000,0xcccccc00cccccc,0x5555555544444444,0x55005500ff00ff00,0xffffffffaaaaaaaa,0xeeaaeeaaeeaaeeaa,0xcc88cc88ffaaffaa,0xcc00ff00cc00ff00,0xf0f00000f0f0,0xaaaa0000aaaa0000,0x32fa32fa32fa32fa,0xff888888ff888888,0x3070307030703070,0x33ff33ff00cc00cc,0xeecceecceecceecc,0xfcf8fcf8fcf8fcf8],[0xffaaffaaff88ff88,0xaaaaffaaaaaaffaa,0xcccccccceeeeeeee,0xfcfc0000fcfc0000,0xff33ff00ff33ff00,0xf2f2f2f2f2f2f2f2,0x8c8c8c8c8c8c8c8c,0xffc0ffc0ffc0ffc0,0x22aa22aa22aa22aa,0xffff00ccffff00cc,0xf0f0f0f0c0c0c0c0,0xaa88aa88aa88aa88,0x5544554455445544,0xcc00cc00ff00ff00,0xf0f0f0f000000000,0x8a8a8a8a8a8a8a8a],[0xeaeaeaeaeaeaeaea,0x44cc44cc44cc44cc,0x44004400440044,0xeeeeaaaacccc0000,0xbabababa00000000,0x33333333cccccccc,0x7272727272727272,0xccccffccccccffcc,0xff00ff00cc00cc,0xcccc8888ffffaaaa,0xaaaa8888aaaa8888,0xbbbbbbbbaaaaaaaa,0xff33ff33ff00ff00,0xcccc0000ffff0000,0x3377337700000000,4289396650],[4042322160,0xeeeeeeee00000000,0xffff2222ffff2222,0x3322332233223322,0xcccccccc88888888,0xeeeeee00eeeeee00,0xfff00000fff0,0xff00cc00ff00cc,0x50f050f050f050f0,0xcc00cccccc00cccc,0x3272327232723272,0xcc888888cc888888,0xaaeeaaeeaaeeaaee,0xfafafafaf8f8f8f8,0xfafaaaaafafaaaaa,0xffff000000000000],[0xff00ffccff00ffcc,0xffff0000ffffaaaa,0xcc88cc8800000000,0xffaaffaa00000000,0xccc0ccc0ccc0ccc,0xff00ff0000000000,0x88888888cccccccc,0xfaaafaaafaaafaaa,0xff22ff22ff22ff22,0x3333222233332222,0xcccccccccc00cc00,0xfff0f0f0fff0f0f0,0xfff00000fff00000,0xcfcccfcccfcccfcc,0x444444444444cccc,0xfafa00fafafa00fa],[0xff00ff00ff0000,0xffff0000cccc,0xffff0000ff00,0x3333333333330000,0xffff3333ffff0000,0x55005500ffaaffaa,0xffffffff88888888,0xaafaaafaaafaaafa,0xaaaaaaaa22222222,0xffaaff00ffaaff00,0x5500ff005500ff00,0x3333333333003300,0xdcdcdcdcdcdcdcdc,0xf0f0fff0f0f0fff0,0xf3f0f3f0f3f0f3f0,0xff00aa00ff00aa],[0x32fa32fa00c800c8,0x88c888c888c888c8,0xcccccccc00440044,0x7777000077770000,0x8888888800000000,0x3333ff330000ff00,0x3333777700000000,0xaaaaeeeeaaaaeeee,0xaaaa2222aaaa2222,0x3333333322222222,0xff00ff00ffaaffaa,0xddddddddcccccccc,0x33ff33ff00000000,0x5555444455554444,0xff00ff00ffccffcc,0xffff0000ffffcccc],[0xafafafaf00000000,0xf050f050f050f050,0x5050f0f05050f0f0,0xc4c4c4c4c4c4c4c4,0xfcfff0f0fcfff0f0,0xf3f3f0f0f3f3f0f0,0xccff0000ccff0000,0xffff0f00ffff0f00,0xf0ff0000f0ff0000,0xfc00fc00fc00fc,0xf500f500f500f500,0xecececececececec,0xaaaaaa00aaaaaa,0xcc44cc44cc44cc44,0xffff00aaffff00aa,0xccffccccccffcccc],[0xaaffaaaaaaffaaaa,0xfaf0faf0faf0faf0,0xccccc0c0ccccc0c0,0xc0ccccc0c0ccccc,0x88ff888888ff8888,0x5050505040404040,0xffaaaaaaff888888,0x55445544ffccffcc,0xffaaffaaffaa0000,0xffccccccffcccccc,0x5555555555550000,0xeeeeeeee44444444,0xaaaaaaaa00880088,0xffffffff00cc00cc,0xff33ff3300000000,0xffffffffcc88cc88],[0x33223322ffaaffaa,4294945450,0xcccc888800000000,0xcccc4444cccc4444,0xff00aa00ff0000,0xf0f0f0f050505050,0xeeeeeeeeaaaaaaaa,0xddccddccddccddcc,0xaaffaaff00000000,0x4444cccc4444cccc,0x8888cccc8888cccc,876173328588,0xcccccccc0c0c0c0c,0xffccffcc00000000,0xa2a2a2a2a2a2a2a2,0xe0e0e0e0e0e0e0e0],[0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xcececececececece,0xfc00fcfcfc00fcfc,0xfcfc0000fcfc,0xf0f0f000f0f0f00,0xf0c0f0c0f0c0f0c,0xff00cc00ff00cc00,0xff00f000ff00f000,0xff00f000ff00f0,0x3333330033333300,0xffff3300ffff3300,0xc8c8c8c8c8c8c8c8,0x2a2a2a2a2a2a2a2a,0xaaa0aaa0aaa0aaa,0xa0f0a0f0a0f0a0f0],[0xf5f0f5f0f5f0f5f0,0x88aa88aa88aa88aa,0xcf00cf00cf00cf00,0xfcccfcccfcccfccc,0x3377337700440044,0xbafabafaaafaaafa,0xeeeeaaaacccc8888,0xffaa0000ff88,0xaaaaaaaaeeeeeeee,0xaaaaaaaafafafafa,0x7777777744444444,0xffff0044ffff0044,0xffaaffaacc88cc88,0xaaffaaff88cc88cc,0x7733773355005500,0xffffaaaacccc8888],[0xaaeeaaee00cc00cc,0xcc00cc00cc88cc88,0xff000000ffaa,0xcccc0000cccc8888,0xccffcc00ccffcc,0x3333ffff0000cccc,0xffff3333ff003300,0xffff00ffcccc00cc,0xff000000ffcc,0xdc50dc50dc50dc50,0x5050ff505050ff50,0xccccccccffeeffee,3431517320,0xccddccdd00000000,0xffaaff88ffaaff88,0xf0f0fffaf0f0fffa],[0xf0f00050f0f00050,0x33332222ffffaaaa,0xfafaaaaaf0f00000,0x30f030f000f000f0,3132799674,0x5500550077007700,0xffaa0000ff880000,0xc888c888c888c888,0xc8c88888c8c88888,0xdddddddd88888888,0xffffffff22222222,0xff44ff44ff44ff44,75058848482372,0xaa22aa22aa22aa22,0xffa0ffa0ffa0ffa0,0x55ff55ff00000000],[0xeeeecccceeeecccc,0x5555ffff00000000,0xaaaaffff00000000,0xffffffccffffffcc,0xbbaabbaabbaabbaa,0xccffccff00000000,0xbbbbaaaabbbbaaaa,0xffffff00000000,0xffccffcccccccccc,0xcc00cccccccccc,0xffffffaaffffffaa,0xffffaaaa00000000,0xff00ffaaff00ffaa,0xfcfcfcfccccccccc,0xccccccccfcfcfcfc,0x3f3f3f3f00000000],[0x33003300ffccffcc,4291624908,0xcc0ccc0ccc0ccc0c,0x3ff000003ff0000,0xfcfcfc00fcfcfc00,0xfcfc00fcfcfc00fc,0xf3f00000f3f00000,0xfcf0fff0fcf0fff0,0xccc0fff0ccc0fff0,0xfcfffcfcfcfffcfc,0x3333303033333030,0xaaaaaa00aaaaaa00,0xcccccc00cccccc00,0x5555550055555500,0x4c4c4c4c4c4c4c4c,0x3232323232323232],[0xa8a8a8a8a8a8a8a8,0xffcccc00ffcccc,0x3300ff003300ff00,0xcceecceecceeccee,0xee00ee00ee00ee00,0xaf00af00af00af00,0xc0f0c0f0c0f0c0f0,0xe0a0e0a0e0a0e0a,0xc0ccc0ccc0ccc0cc,0x4400440044004400,0x8800880088008800,0xbb00bb00bb00bb00,0xfa00fa00fa00fa00,0xc000c000c000c00,0xfcf0fcf0fcf0fcf0,0xc0c0ccccc0c0cccc],[0xdd00dd00dd00dd00,0xfafaaafafafaaafa,0xbafabafa88c888c8,0xffbb0000ffbb0000,0xf0f0fff8f0f0fff8,0xf0f00070f0f00070,0xfafafafa00c800c8,0xfa00fa00c800c8,0x3232323200000000,0xffaaaaaacc888888,0x32fa32fa00fa00fa,0xff888888ffaaaaaa,0xcc888888ffaaaaaa,0xcc88cc88cc880000,0x77000000770000,0xf080f080f080f080],[0x44cccc0044cccc,0xff008800ff0088,0xbbbb8888bbbb8888,0xbbbbbbbb88888888,0x7777777777770000,0x8888ff888888ff88,0xfafafafaeaeaeaea,0x3333777700004444,75058848517324,0xbbbbbbbbbbbb0000,0x50505050fafafafa,0xcc00ccaaeeaaee,0xff33ff33ff330000,0xffffff00cccccc,0xff333333ff000000,0x88888800888888],[0xcccc0000cccc00cc,0x888888888888cccc,0xafafafaf8c8c8c8c,0xeeaaeeaacc88cc88,0xcc880000cc88,0x3322332200000000,0xffaacc88ffaacc88,0xffaa3322ffaa3322,0xaaccaaccaaccaacc,0x55550000ffffaaaa,0xccccccccffffeeee,0xcccccccc00004444,0xffffffffcccc8888,3435956360,0xaaffaaaa00ff0000,0x55000000ff0000],[0x33333333aaaaaaaa,0xcccc0000eeeeaaaa,0xf0f00000fafaaaaa,0xff000000ffaaaaaa,0x5050505070707070,0x5070507050705070,0xffffaaaaffff8888,0xff88ff88ffaaffaa,0xeeaaeeaaffaaffaa,0xffff8888ffffaaaa,0xeeeeaaaaffffaaaa,0xcc00cc00cc0000,0x88cc888888cc8888,0xffccff88ffccff88,0xfafafafaaaaaaaaa,0x5555555555005500],[0xeeee0000eeee,0xdddd0000dddd0000,0xaaaaaaaaaa00aa00,0xddddccccddddcccc,0xffffffff0000cccc,0xffff333300000000,0x8888aaaa8888aaaa,0xccccffff00000000,0xffffcccccccccccc,0xcccccccccccc,0x40404040cccccccc,0xffffffff50505050,0xf0c0f0c0f0c0f0c0,0xffccffccff00ff00,0x33003300ff00ff00,0xffffccccffff0000],[0xf0fffff00000000,0xff50ff50ff50ff50,0xaeaeaeaeaeaeaeae,0xaaa0aaa0aaa0aaa0,0xeeee0e00eeee0e00,0xff030000ff030000,0xfcfcfc00fcfcfc,0xfffcf0f0fffcf0f0,0xfff0ccc0fff0ccc0,0xfff0fcf0fff0fcf0,0xf0f0c0c0f0f0c0c,0xfffffff0fffffff0,0xf0000000f0000,0xf0000000f000000,0xf0000000f00,0xff0fff00ff0fff00],[0xf000ff00f000ff00,0xf000f0f0f000f0f0,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0x5454545454545454,0xccee0000ccee0000,0xccee0000ccee,0xfc54fc54fc54fc54,0xff55cc44ff55cc44,0x2aa02aa02aa02aa,0xcfcc0f00cfcc0f00,0xf00cfcc0f00cfcc,0xff550000ff550000,0xff330000ff330000,0xff003300ff003300,0xffaaf0a0ffaaf0a0],[0xfffffcfcfffffcfc,52982716575792,0xf8fcf8fcf8fcf8fc,0xf8f0f8f0f8f0f8f0,0xf300f300f300f300,0xa0aaa0aaa0aaa0aa,0xf3f30000f3f30000,0xfcfcf0f0fcfcf0f0,0xcfcfcccccfcfcccc,0x5f005f005f005f00,0xffffa0a0ffffa0a0,0x5f5f00005f5f0000,0xeeeeeaeaeeeeeaea,0x22222a2a22222a2a,0x3030f0f03030f0f0,0xf0f03030f0f03030],[0xcccc0c0ccccc0c0c,0xff00fff0ff00fff0,0x3333ffbb00000000,0x50505050c8c8c8c8,0x32fa32fa32723272,0xff00fffaff00ffc8,0xff000500ff003700,0xfafa00fac8c800c8,0xbafabafa30703070,0x33773377cc88cc88,0x33773377cccccccc,0x33337777cccc8888,0x33337777cccccccc,0xbafabafab8f8b8f8,0x32fa32fa30f830f8,0xffc80000ffc8],[0x3300ff883300ff88,0x77ffff00000000,0xcccc0044cccc0044,0xffff007700000000,0xf0f0f0f000700070,0xff88ff88ff88,0x77777777cccccccc,0xfafafafa40404040,0xbbbbffff0000cccc,0xfa00fa00c800c800,0xfafa0000c8c80000,0xfafa0000c8c8,0xff8c0000ff8c,0xcc00cc00cc8ccc8c,0xffff00ffffff0050,0xdcd8dcd8dcd8dcd8],[0x88cc88cc00440044,93458488426410,0xffaaaaaaffaa0000,0xcc88cc88eeaaeeaa,0x3377337733770000,0xffbb0000ffaa,0xfcf8fcf8fffafffa,0x3070307000500050,0xcccccc88ffffffaa,0xcc88cc88cc88ffaa,0xcccc0088ffff00aa,0xcccc8888eeeeaaaa,0xcccc8888ccff88aa,0xffeeaaaaffcc0000,0xaaaaffee0000ffcc,0xeeaaffaacc00ff00],[0xc8c88888c0c00000,0x30f030f0b0f0b0f0,0xffff00ccffff0044,0xff330000ffbb0000,0xcccccc00444444,0xcccc00cc44440044,0xcccc0000ffffaaaa,0xffbaffbaff00ff00,0xffffbabaffff0000,0x5050f0d05050f0d0,0xfafafafaf0f8f0f8,0xff220000ffaa,0xff222222ffaaaaaa,0xfaaafaaac888c888,0xaafaaafa88c888c8,0xfafaaaaac8c88888],[0xff880000ffaa,0xc888c888faaafaaa,0x88c888c8aafaaafa,0xc8c88888fafaaaaa,0x88cc8888aaffaaaa,0xffc8ffc8ffc8ffc8,0xff88ff8800000000,4287168392,0x7722772277227722,0xdd88dd88dd88dd88,0x7777222277772222,0xdddd8888dddd8888,0x7777777722222222,0xf888f888f888f888,0xf8f88888f8f88888,0xf8f8f8f888888888],[0x88888888f8f8f8f8,0xff88ff8888888888,0x7777777777007700,0xffff888888888888,0x44444444eeeeeeee,0xeeee2222eeee2222,0x22222222eeeeeeee,0xeeeeeeee22222222,0xffee0000ffee,0xeeeeeeeeee00ee00,0xeeeeeeeeeeee0000,0xf222f222f222f222,0xf2f22222f2f22222,0xf2f2f2f222222222,0x22222222f2f2f2f2,0xff222222ff222222],[0x2222ff222222ff22,0xff22ff2222222222,0xdddddddddd00dd00,0xffff222222222222,0xdddddddddddd0000,0xffbbffbbff00ff00,0xffffbbbbffff0000,0xbbbbbbbbbb00bb00,0x80808080cccccccc,0x50fa50fa50fa50fa,0x5050fafa5050fafa,0xdc00dc00dc00dc,0xdcdcdcdc00000000,0xff8cff8cff8cff8c,0x7373737300000000,0xefccefccefccefcc],[0x40cc40cc40cc40cc,0x50ff50ff00000000,0xcccccccc40404040,0x3333333310101010,0xff00ff00500050,0xefefefefcccccccc,0x88008800cccccccc,0xeecceeccaa00aa00,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xbb33bb33aa00aa00,0xffffcc88ffffcc88,0xffaaffaa33223322,0xffbbffbbffaaffaa,0xcccccc88cccccc88,0xcccc0088cccc0088],[0x44004400cccccccc,0xddccddcc55005500,0x55005500ddccddcc,0x88880000cccccccc,0xeeeeccccaaaa0000,0x5555ffff4444cccc,0xaaaa0000eeeecccc,0xbbbb3333aaaa0000,0xffccaa88ffccaa88,0xff33aa22ff33aa22,0xcc008800cc0088,0x3333222200000000,0xccccdddd00000000,0xffffaaaa33332222,0xffffbbbbffffaaaa,0xffffaaaaff00aa00],[0x44440000cccccccc,0xddddcccc55550000,0xaaaaffff8888cccc,0x55550000ddddcccc,0x7777333355550000,0x40404040c0c0c0c0,0x44440000cccc0000,0xeaeaeaeac0c0c0c0,0xbabababa30303030,0xeeaaeeaacc00cc00,0xbbaabbaa33003300,0x55554444ffffcccc,0xaaaaeeee0000cccc,0xbbbbaaaa33330000,0x55555555cccccccc,0xfaaafaaaf000f000],[0xffaaaaaaff000000,0xaaaaffaa0000ff00,0xffccffccaa88aa88,0xff33ff33aa22aa22,0xffffccccaaaa8888,0xffff3333aaaa2222,0xc0c0c0c040404040,0xcc00cc0044004400,0xcc00cc00440044,0xcccc000044440000,0xcccc00004444,0xc0c0c0c0eaeaeaea,0x30303030babababa,0xcc00cc00eeaaeeaa,0xffccffcc55445544,0x33003300bbaabbaa],[0xffffcccc55554444,0xccccaaaaeeee,0x33330000bbbbaaaa,0xf000f000faaafaaa,0xff00aaaaffaa,0xaa88aa88ffccffcc,0x55dd55dd00cc00cc,0xaaaa8888ffffcccc,0x5555dddd0000cccc,0x3f3f3f3f3f003f00,0xcfcfcfcfcf00cf00,0xf0c0f0cffccffcc,0xffccffcc0f0c0f0c,0xaaaaffeeaaaaffee,0xaaaa0022aaaa0022,0xf0f00030f0f00030],[0xffffffff0000ffcc,0xffff003300000000,0xffccffccffcc0000,0x50d050d050d050d0,0xaaaa0088aaaa0088,0x5555555500440044,0xf0f0f0f000c000c0,0xf0fcf0fc00cc00cc,0xcc00ccf0fcf0fc,0x88880000aaaaaaaa,0x33330000ffffcccc,0xffffccccff00cc00,0x5555dddd00000000,0xd0d0d0d050505050,0xff22ff22ffaaffaa,0xffff2222ffffaaaa],[0xff00cc00ff0000,0xfcccfcccf000f000,0xfcfcccccf0f00000,0xffccccccff000000,0xccccffcc0000ff00,0x5555000077770000,0x505050504040404,0xfff0fff0ccc0ccc,0xf0fffff0c0ccccc,0xf000f000fcccfccc,0xf0f00000fcfccccc,0xff000000ffcccccc,0xff00ccccffcc,0x7070707050505050,0xf333f333f000f000,0xf3f33333f0f00000],[0xccccccccffff0000,0xc000c000cccccccc,0xc0c00000cccccccc,0xc8c8c8c888888888,0x88888888c8c8c8c8,0xcc000000cccccccc,0x8888cc888888cc88,0x8888008888880088,0xcc88cc8888888888,0x4444444444cc44cc,0x8888888888cc88cc,0xcccc888888888888,0x888800008888,0xffeeffeeffeeffee,0xee00ee00ee00ee,0xffffeeeeffffeeee],[4008636142,0x1111111100000000,37529424241186,0x2222222200000000,0xffff4444ffff4444,0x4444444400000000,0x5f5f5f5f00000000,0xcccceeeecccceeee,0xf0f0fafaf0f0fafa,0xf0f05050f0f05050,0xff00ff00aa00aa,0xffff0000aaaa,0xff30ff30ff30ff30,0xcfcfcfcf00000000,0xf030f030f030f030,0x2222aaaa2222aaaa],[0xffffcccc00000000,4294954188,0x30303030f0f0f0f0,0x33330000ffff0000,0xc0c0c0c0f0f0f0f0,0xfff0fff00000000,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xa0aaaaa0a0aaaaa,0xfcfcccccfcfccccc,0xa0a0a0aaaaaaaaa,0xc0c0c0ccccccccc,0xaaaaaaaa0a0a0a0a,0xff00ff00fff0fff0,0xaaaa00aaaaaa00aa,0xaa00aaaaaa00aaaa],[0xffaaffaaaaaaaaaa,0xaa00aaaaaaaaaa,0xffffaaaaaaaaaaaa,0xaaaaaaaaaaaa]]
def WP:=[[18,16,17,21,19,0,20,6,7,5,4,22,3,23,24,2],[26,25,27,28,8,30,32,31,34,29,35,36,33,37,39,41],[43,38,40,44,42,46,47,48,49,50,45,52,51,55,53,54],[59,56,58,60,62,63,66,69,57,61,67,68,70,72,74,73],[75,76,64,71,65,77,80,78,79,83,85,82,86,87,89,84],[91,93,94,95,96,97,98,99,100,103,88,101,105,104,106,90],[107,81,108,110,102,112,113,115,118,114,119,120,111,122,124,109],[121,117,127,129,116,131,123,125,130,133,132,136,126,138,139,140],[141,142,143,135,145,146,148,149,150,151,152,153,154,156,157,158],[159,160,161,163,164,134,144,165,166,167,169,170,171,147,128,173],[174,175,176,177,178,179,180,181,183,185,186,188,168,137,172,190],[92,191,192,193,194,155,195,196,197,198,182,199,200,203,204,187],[205,189,207,208,209,210,211,212,213,214,201,202,217,218,220,221],[222,223,224,227,229,206,230,231,232,233,234,236,239,240,241,242],[243,244,245,246,247,248,249,250,252,253,254,255,256,257,258,259],[260,261,215,184,162,216,263,264,265,266,219,267,225,226,268,269],[270,271,272,273,274,275,276,277,278,279,280]]
def s0T:=0x6e6e6e6e6e6e6e6e
def s0R:=[0,1,2]
def s0E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:=[[0,1,2,3]]
def s0d1:=mD WD WP 6 10 [66980922645]
def s0x1:=t16 s0d1
def s0d2:=mD WD WP 12 22 [0xf10015f02b40d7b1f1d0b1]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 4:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s0C1 s0K1
  have l1:=lSF2 s0d1 0 [] (dH s0P 0 0 []) c (LN0 true s0T 0)
  have n1:2=s0d1.length:=by decide +kernel
  have l2:=lSF2 s0d2 2 s0x1 (dH s0P 2 2 [1]) c l1 n1
  have n2:4=s0d2.length:=by decide +kernel
  have l3:=lSF2 s0d3 4 s0x2 (dH s0P 4 4 [291]) c l2 n2
  exact lSr2 s0B l3

def s1T:=0x2828282828282828
def s1R:=[0,1,2]
def s1E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 12 [0xb3f105f02c35]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 12 20 [0xb3035c3b4f10015f02b4]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s1C1 s1K1
  have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
  have n1:2=s1d1.length:=by decide +kernel
  have l2:=lSF2 s1d2 2 s1x1 (dH s1P 4 4 [257]) c l1 n1
  have n2:4=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2 n2
  exact lSr2 s1B l3

def s2T:=0x2e2e2e2e2e2e2e2e
def s2R:=[0,1,2]
def s2E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:List (List Nat):=[]
def s2d2:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 3:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s2C1 s2K1
  have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
  exact lSr2 s2B l2

def s3T:=0x2c2c2c2c2c2c2c2c
def s3R:=[0,1,2]
def s3E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 10 [136472134453]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 11 19 [0x1c135c31b1f10b4b6b4]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s3C1 s3K1
  have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
  have n1:2=s3d1.length:=by decide +kernel
  have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1 n1
  have n2:4=s3d2.length:=by decide +kernel
  have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2 n2
  exact lSr2 s3B l3

def s4T:=0x2ee02ee02ee02ee0
def s4R:=[0,1,2,3]
def s4E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:=[(43690,4,[2,3,1],false),(21845,4,[1,2,3],false),(61680,3,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[0,1,2],false),(52275,4,[0,1,2],false)]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,2,0)]),(0,[(0,2,1)]),(2,[]),(3,[]),(4,[]),(5,[])]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:=[[0,4,1,6,2,3,8,5,9,7,10]]
def s4d4:=mD WD WP 13 18 [0xd713250c7b101f0ea]
def s4x4:=t16 s4d4
def s4d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 6:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zS 1 s4B s0B s0L (zS 0 s4B s1B s1L (zS 4 s4B s2B s2L (zE 1 2 s4B s3B s3L (zS 8 s4B s2B s2L (zE 1 3 s4B s3B s3L (zN))))))
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [32,64,128,512,1024,2048,8192] [1,2,4,8,16,256,4096,16384,32768] s4C1 s4K1
  have l4:=lSF2 s4d4 0 [] (dH s4P 7 7 [2359889]) c (LN0 true s4T 3)
  have n4:3=s4d4.length:=by decide +kernel
  have l5:=lSF2 s4d5 3 s4x4 (dH s4P 17 19 [0xe120e661178339a131]) c l4 n4
  exact lSr2 s4B l5

def s5T:=0x7e7e7e7e7e7e7e7e
def s5R:=[0,1,2]
def s5E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s5d2:=mD WD WP 51 90 [0xb3c13501f3e501f34501fc750fc815f101b050fc9350f98b10f83b1f5a0b10d7d35fd1d2135fc5b4f20b4f47b4]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 44 65 [0xb3013501c1ac301ac2b4f10b4013b05f020135b6b40d7b1013d35f1d0135f11b4]
def s5x3:=t16 s5d3
def s5d4:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 5:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s5C1 s5K1
  have l2:=lSF2 s5d2 0 [] (dH s5P 0 0 []) c (LN0 true s5T 1)
  have n2:15=s5d2.length:=by decide +kernel
  have l3:=lSF2 s5d3 15 s5x2 (dH s5P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s5d3.length:=by decide +kernel
  have l4:=lSF2 s5d4 12 s5x3 (dH s5P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s5B l4

def s6T:=0x2aec2aec2aec2aec
def s6R:=[0,1,2,3]
def s6E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:=[(43690,5,[1,2,3],false)]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0]]
def s6d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 6:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zS 1 s6B s5B s5L (zN)
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,512,2048,8192] [1,2,16,256,1024,4096,16384,32768] s6C1 s6K1
  have l5:=lSF2 s6d5 0 [] (dH s6P 2 5 [61312]) c (LN0 true s6T 4)
  exact lSr2 s6B l5

def s7T:=0x3e3e3e3e3e3e3e3e
def s7R:=[0,1,2]
def s7E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:List SD:=[]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,1,2,3]]
def s7d1:=mD WD WP 6 10 [134190450997]
def s7x1:=t16 s7d1
def s7d2:=mD WD WP 15 21 [0x1c135c31b113b05f02135]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 4:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zN
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s7C1 s7K1
  have l1:=lSF2 s7d1 0 [] (dH s7P 0 0 []) c (LN0 true s7T 0)
  have n1:2=s7d1.length:=by decide +kernel
  have l2:=lSF2 s7d2 2 s7x1 (dH s7P 2 2 [1]) c l1 n1
  have n2:4=s7d2.length:=by decide +kernel
  have l3:=lSF2 s7d3 4 s7x2 (dH s7P 4 4 [291]) c l2 n2
  exact lSr2 s7B l3

def s8T:=0xee00ee00ee00ee0
def s8R:=[0,1,2,3]
def s8E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:=[(21845,4,[1,2,3],false)]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0]]
def s8d4:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 5:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zS 0 s8B s1B s1L (zN)
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [32,64,128,512,1024,2048] [1,2,4,8,16,256,4096,8192,16384,32768] s8C1 s8K1
  have l4:=lSF2 s8d4 0 [] (dH s8P 2 3 [226]) c (LN0 true s8T 3)
  exact lSr2 s8B l4

def s9T:=0xacacacacacacacac
def s9R:=[0,1,2]
def s9E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:List (List Nat):=[]
def s9d2:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 3:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s9C1 s9K1
  have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
  exact lSr2 s9B l2

def s10T:=0x1a1a1a1a1a1a1a1a
def s10R:=[0,1,2]
def s10E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:List SD:=[]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[0,1,2,3]]
def s10d1:=mD WD WP 6 10 [67786201909]
def s10x1:=t16 s10d1
def s10d2:=mD WD WP 13 21 [0xc135c20b10d7b1f110b1]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 4:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zN
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s10C1 s10K1
  have l1:=lSF2 s10d1 0 [] (dH s10P 0 0 []) c (LN0 true s10T 0)
  have n1:2=s10d1.length:=by decide +kernel
  have l2:=lSF2 s10d2 2 s10x1 (dH s10P 2 2 [1]) c l1 n1
  have n2:4=s10d2.length:=by decide +kernel
  have l3:=lSF2 s10d3 4 s10x2 (dH s10P 4 4 [291]) c l2 n2
  exact lSr2 s10B l3

def s11T:=0x2cc02cc02cc02cc
def s11R:=[0,1,2,3]
def s11E:=[(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(43690,4,[1,2,3],false)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0]]
def s11d4:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 5:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 1 s11B s10B s10L (zN)
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [4,8,64,128,512] [1,2,16,32,256,1024,2048,4096,8192,16384,32768] s11C1 s11K1
  have l4:=lSF2 s11d4 0 [] (dH s11P 2 3 [234]) c (LN0 true s11T 3)
  exact lSr2 s11B l4

def s12T:=0xaec0aec0aec0aec
def s12R:=[0,1,2,3]
def s12E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[2,0,4,6,5,1,3,7,8]]
def s12d3:=mD WD WP 5 9 [67944780581]
def s12x3:=t16 s12d3
def s12d4:=mD WD WP 17 21 [0x32c650132f145d901325]
def s12x4:=t16 s12d4
def s12d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 6:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zS 1 s12B s7B s7L (zS 0 s12B s1B s1L (zE 1 3 s12B s1B s1L (zS 0 s12B s9B s9L (zN))))
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048] [1,2,16,256,1024,4096,8192,16384,32768] s12C1 s12K1
  have l3:=lSF2 s12d3 0 [] (dH s12P 0 0 []) c (LN0 true s12T 2)
  have n3:1=s12d3.length:=by decide +kernel
  have l4:=lSF2 s12d4 1 s12x3 (dH s12P 8 8 [290468192]) c l3 n3
  have n4:3=s12d4.length:=by decide +kernel
  have l5:=lSF2 s12d5 3 s12x4 (dH s12P 23 25 [0x10122122121210e330e04748]) c l4 n4
  exact lSr2 s12B l5

def s13T:=0x1ffa1ffa1ffa1ffa
def s13R:=[0,1,2,3]
def s13E:=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:=[(13107,5,[0,2,3],false)]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0]]
def s13d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 6:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zS 0 s13B s5B s5L (zN)
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 1 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,8,16,32,64,128,256,512,1024,2048,4096] [1,4,8192,16384,32768] s13C1 s13K1
  have l5:=lSF2 s13d5 0 [] (dH s13P 2 5 [61376]) c (LN0 true s13T 4)
  exact lSr2 s13B l5

def s14T:=0x2eefef002eefef0
def s14R:=[0,1,2,3,4]
def s14E:=[(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(252645135,6,[0,1,3,4],false),(858993459,6,[0,2,3,4],false),(855651072,3,[0,2,4],false),(2290649224,4,[2,3,4],false),(4042264335,5,[0,1,2,3],false),(3342387,3,[0,2,4],false),(4278190335,5,[0,2,1,3],false),(1431655765,6,[1,2,3,4],false),(2863311530,6,[2,1,3,4],false),(572662306,5,[2,3,4],false),(251662080,3,[0,1,4],false),(252641280,3,[0,1,3],false),(1145324612,4,[2,3,4],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(0,[(1,0,1),(3,1,3)]),(0,[(1,0,1),(3,1,3),(3,5,2)]),(0,[(1,0,1),(3,1,2),(3,5,3)]),(1,[]),(2,[]),(3,[(1,0,2)]),(4,[(1,0,1)]),(3,[(1,0,1)]),(1,[(1,1,3)]),(3,[]),(5,[]),(0,[(1,0,1),(0,1,2)]),(1,[(0,1,3)]),(0,[(1,0,1),(0,1,3)]),(6,[(1,0,2)]),(7,[(1,2,3),(0,0,4)]),(8,[(1,2,3)]),(8,[(3,2,3),(1,4,0)]),(9,[]),(0,[(2,0,1)]),(6,[(2,0,2)]),(7,[(1,1,3)]),(7,[(1,0,1),(0,4,2)]),(7,[(1,0,1),(0,4,3)]),(0,[(3,1,3),(3,4,2)]),(10,[]),(0,[(0,2,3)]),(11,[]),(4,[]),(0,[(1,0,1),(3,1,2)]),(8,[(1,0,2)]),(8,[(3,0,2)]),(8,[(1,0,3)]),(8,[(3,0,3)]),(1,[(3,1,3)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(8,[(3,2,3)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(7,[(1,0,1)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,1,3)]),(7,[(3,0,3)]),(7,[(0,2,3),(1,1,4)]),(7,[(0,2,3)]),(6,[]),(8,[(0,2,3),(1,2,3)]),(12,[]),(8,[(2,2,3),(1,4,0)]),(7,[(3,2,3),(1,4,1)]),(8,[(3,2,3),(3,4,0)]),(7,[(3,2,3),(3,4,1)]),(0,[]),(0,[(3,1,2)]),(7,[(1,1,2)]),(7,[(3,1,2)]),(7,[(3,1,3)]),(7,[(1,2,3)]),(7,[]),(7,[(2,2,3)]),(7,[(3,2,3)])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,1,2,3,8,16,20,24,26,27,28,29,30,31])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[5,6,4,11,0,10,28,26,22,19,54,27,16,20,29,9],[1,15,17,7,63,18,34,64,65,33,36,47,31,38,68,69],[70,74,37,66,67,71,73,76,77,81,83,85,91,32,8,72],[75,78,79,80,82,90,93,35,43,150,153,154,155,46,51,3],[84,87,89,108,120,152,60,62,2,86,88,101,106,115,131,133],[139,149,158,56,59,61,94,95,100,102,103,105,107,110,112,113],[114,116,117,118,122,123,124,127,130,140,147,148,156,157,159,58],[166,167,13,21,92,97,98,99,104,109,111,119,121,125,126,129],[135,136,137,138,141,142,143,145,151,160,49,57,12,14,25,30],[96,39,40,128,132,134,42,144,146,161,55,169,170,23,24,41],[44,45,48,50,52,53,162,163,164,165,168,171,172,173,174]]
def s14d3:=mD WD WP 15 27 [0xf5c3f2845f5c3f3a25daf5c3c45]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 138 4 [0xc1d3c4f1445f5dc1d329c1f2824f095c1f3ab1fd163c13245c13f284c95c13f3a29cdc13f3a25c1d32f8445f5c3d329c13fd164ac1f85d3ac13fd165ac1f29d3,0xac13fcaac13fd166ac13fd0e4ac1b1d9c1f99b1c13fd167acdf2fc139fd168c1329dac13c4c95daf5c3245dac1f29a1fd1d43a1f5c3c49c1f29fd16929fcb01f,10533]
def s14x4:=t16 s14d4
def s14d5_0:=mD WD WP 378 74 [0xc1d32f1445c1d324f095c13f28245c13f3aac13d3c4ac13d324c95bdc13d3245cdb4c13f9a9f9bc13af05c1324f095f18f05c13245c13f999f2fc13adac132f1,0x49d9dac1327dac1324f095f18dac13245dac13c49dac1324c95bddac13245cdb41c13c4f1471c132f707f5d1c13271c1324f9c51c13f9d245d91c124f095cdd9,0x1c1345fd16ac1324f095f181c1a1c132f84451c13c44c951f5c3245fcc1c1b11c13f8591c13f2991c1ac313c4f149c3132f707f5dc31327c31324f9c5c313f9d,0x245d9c3124f095cdd9c31345f18c3124f095c3132f8445c313c44c95fccc313245c313f859c313f299c31a01d3c4f149f5d01d32701f2824f09501f3aafd1630,0x13245013f284c950132fd1d545bdf9e0137013f3a2c95cd013f3a25fcbcd013701d32f8445]
def s14d5_1:=mD WD WP 196 61 [0xfd1d6013245013fd164901f85d39013fd165901f29d39013fca9fcd0124f0950132fd1d745013fd16627013fd0e4901a013fcef1490132fd1d8701f2924d1501,0x32fd1d945d901f9927013c4f3f7013fd16727cd0f2f1370fd1681327da013c4c95da01f29245f5dd901901f299013c4f9c501f9d24f09501f29ad901c49cdd90,0x19d901fcf9fd119d901901f29c4245fd11a03afd16bfd16c3901f29fd169a]
def s14d5:=(s14d5_0++s14d5_1)
def s14x5:=t16 s14d5
def s14d6_0:=mD WD WP 389 22 [0xc13d3245f05c13adab41c132f149d91c13271c1324f095f181c132451c13c491c1324c95bd1c13245cdb4c3132f147d9c31327c31324f095f18c313245c313c4,0x9c31324c95bdc313245cdb401d32f14701d324f095013f28245f9e0139013f3a9fcb0139013d3c49013d324c95bd013d3245cdb4fcd01370132c64f095f18013,0x2c6450132f218c501327013f9a901324fd11b501f9b3245f0501324f095f18f050132450132f144d15d901327fd1da013245013c424d15cd0139013fce245f5e,0x139013f9990132f3f70f2f1327da0132f147d9da01328da01324f095f18da013245da013c47da01324c95bdda013245cdb4d9012f148013c4a013c47bd01329,0xcd01370132f7090132f708]
def s14d6_1:=mD WD WP 274 19 [0x1324fd1db5f5d0132f1445f5d01328fd1dcb4fd1ddb401324f9c5fd1de013245013f9d9d90124f095d9013c445cdd90137fd16a01324f095f18019013c4acd0,0x139013fcf9013fcf245fd11901324f095fd1190132450132fd1df701fd1e0327f18013c49cdf180137013c42f8480139bd013c47bd01327cd013c49cd013c425,0xcd013245013c424c95013c428013c447fd16b1329fd16db40fd16cb1fd11a0b1fd11a03245fcc01b1bd0132c95cd01347013f85245013c4901324c95cd01f292,0x45013a01acd01fd1e1a]
def s14d6:=(s14d6_0++s14d6_1)
def s14x6:=t16 s14d6
def s14d7:=mD WD WP 87 108 [0x1c13245c31b1013d3a0132c67f050132701324d15da0132450132f147d90132701324f095f18013245013c4901324c95bd013245cdb4]
def s14x7:=t16 s14d7
def s14d8:=mD WD WP 6 6 [78405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 9:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 0 s14B s4B s4L (zS 0 s14B s6B s6L (zS 8 s14B s2B s2L (zS 3 s14B s7B s7L (zE 2 4 s14B s8B s8L (zS 0 s14B s9B s9L (zE 3 4 s14B s11B s11L (zS 0 s14B s12B s12L (zS 1 s14B s13B s13L (zS 1 s14B s5B s5L (zS 8 s14B s2B s2L (zS 16 s14B s2B s2L (zS 2 s14B s7B s7L (zN)))))))))))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 63 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432] [1,2,4,8,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  have n3:3=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 3 s14x3 (dH s14P 22 44 [0x4b5f0db9bcf042b9bc20f04f04101f04f0df0dbde0b8]) c l3 n3
  have n4:29=s14d4.length:=by decide +kernel
  have l5_0:=lSF2 s14d5_0 29 s14x4 (dH s14P 280 19 [0xd30d30d30e02022044b900bc41e2bd11c8112b422100445e035523202f51003bdf51113c9c335e32f372b82f52c8b8b8331b5c4c5ca4b931d4104c3c4cb1c641,0xd53cc41cd0c5505010e022d60050d7d800220150f04f040011010b55e2b51b5ceb5b833b5255d93112255f0df0d3cf1f0513ce1f52b52b8123d03f0e1d0021f0,0x6b5cfb921124bc321f0f13412301041214ca21d0f07b60e0b1d40e1f0eb70f07021c612cc0120bada0e1f06ba0019213300b22f38ba0b924bcbd84c8b841c9c3,0xf6210c4f6311c5d1ca2]) c l4 n4
  have l5_1:=lSF2 s14d5_1 29 s14x4 (dH s14P 57 87 [0xcb22c62d5cc2d1cd1b14400d6d7b8110d8001b80ced91f53cff05d0f0640e03377373b6b87b00e160dab3d1]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:99=s14d5.length:=by decide +kernel
  have l6_0:=lSF2 s14d6_0 99 s14x5 (dH s14P 1386 33 [0x4e154e1154551551515144244b94e2bc4e05bd15155c81515c9c3c4c515010510ca1502e015010d4515155005151513003f54cbf54c63030151e05b55d515b51,0x5515cc2e0b515b5551551551551b5cdb5d6b5d7b5d8ced9cff050c104b94400202020050cdc10c10014e004044d00f0e0f06032213152311d204e03f0f3f073d,0x2443e0d63d24044da43d1b4814bc44b4cbb4d72b42121f3954bee11be14da4e0db4db303044b8221b8152bb11bbdb4300344b2bb44dcc6dcd8bbbb4db443bfc9,0x3232121353e0ce31bf13bf4f1b43d03e00e0f1c300b7c30e1d920202005b70b70f5500105404f3a0f1c0e13023151322311c74f3b3433003c7c43e1cf3c7300b,0x620050022010c240f3cf1d00440e030c2c50e1f05c200d10e0b6c141009002020b20e030e0f100f1e0f1f019312112003e0f3d3f20d2430b20f11b23f21841e0,0x919112121b2f11b2e0f08b2f083030b2b219912112f08b43003b2f37bb4b2f08b2b2bf31913213523213f3eb23f103e00e0f2230b701050090920202005b200f,0x3f0f220e130193121123f233b23300c73300f380901200200f24f2500b2b20e03c200f210e0f38d30b900440020200d3d30e02022044f1200f2611bc1e1441b4,0xb412b421f2711f28112b4221004455bd5e015e03815524542341531354232402f56003f27f5611363f40f0930105244242240e060f410050e170f2955c85e015,0x15524241142f3724b32f57f28b3b3300311f2af2b55151658254e06242243003115e161156e0f42c912f434f1231f2c1c3f6412104f090f2a6f5800112f44431,0x1f2dc43f2921f134010f59c50f2bf42511541140042243737551100f14714f14303030035e015153352121e04f5a4332320e151152112463432230055110050c,0xa005001004040e1510e02442f45060e0508001050e0520020056640460020201050d40e01502020e040f46f470044200201f5bf5b00411010cb211001c6f480f,0x150103117375115411411300342245511656606f2e635e0151552121e0354f4943f483113220630105200247040e02230050e17065b4d5b4b45e0151e04141e0,0xddf4addb33003244200505080010550e2200200570404700f4b02032515155cc5e121124f5c34112032113f533f4c100f5dcdd321173121f4a4d641f57d71121,0x42412b34d81202f4b3ce12f2f3d9f65121f2f021cf022112f30dd0f4cf05004e20044300f16360d0f10f12b04433660066b0b04004400440b00e170e16b04060,0xf0ef1eb11b1121214b043b0b034340e1]) c l5 n5
  have l6_1:=lSF2 s14d6_1 99 s14x5 (dH s14P 895 40 [0xb108001050020202005007060e0604b0b0f160e0b111b121124634364e06300f06f1ff2666f166e0006010b1200207de0e0b000311b121123b03e0733b3b8f,0xff3db1781b1175332721217577404736f4d3747404073e011b12112363e073e0b6f07f20b11b11212133477de4707f0a7740043e1881144b377f0ab307dfded,0xaf11f00f01f3100f32443b04343436f4d3e14343f00b037e04774433007b6d1f21f017412f3911b48811b364e2dbf084e0b3f00763df4b0f010b64b3f31063e1,0x1b1121214b043b03e144063df43f3206010b12002407de0040e04430e3700600b1001002020074047006040343e01b112121334634334034636636340463b340,0x443b34063e04b03f1bf3eb0f66b11b11f43b021213e1b0b33434b044063e04363e0b6311b12112463433003e000b6f17b06b6030e0340e2330010b12002407de,0x440e030e070e0b6f02bf3f33c030e130e3303030c000f1cf226f676e0f2f66776600c06c03300b70500f4e0e1f4f7007060e160e0b7080090e157007060e16,0xe0b10f4e009090e157007060e130e22f4f0f4f001057007060e1601501501010e2101051515001515170077676f33060b111b121120040044734f3af3f00676,0x7303040e860040e47b60f3bf23f686b11b11f44621213e16634434064663e01b1121214b043b03e00e0630e0b10800105202020054047060e1300ba0f030e274,0xe0f170e070e0b6f3cf247baf03bab11b110f130721210070077df7b3400474430baf1df03f2507baf03baf0300baf03baf03ba0f5e070e2f2e0f3070077df7b,0x3f170c000f690f6a0e27de0e0b0007e00070e0b6]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:112=s14d6.length:=by decide +kernel
  have l7:=lSF2 s14d7 112 s14x6 (dH s14P 1002 9 [0x22942b92242e2bc2e2bd459499599595954c84c94c34c4c5cad4cb2925959595959592e9b2c6b2d5b2ccb2cdd6d7d8ce2252b92e141541515151551515151424,0x224e22252e552e04ad94aa4acf4aa5f05155d0155f0e155f0615f0ff07dad12e3515150011505051551512252e652252e130035405045f397db7f1b2e030305f,0x1c055f550515051505252140f3a15042e0150f3b150f3c2252bc2e15151500151512e452e553003f5ff1df5ff1030302e3515151515151151515152eb52256f1,0xe6f1f6e15415145f3df2066f115f2115155f082e015151515252145f3e1554155f22155f3f2e252bd2e15151515151512252e552e052e0ddf23ddf24ddf25ddf,0x12f26f27f28f400c1c8f18c604c1a4f1800c1f1880508c15f18c1f18c14ad904a0e220502050f1e0f2344a447f097af094a4a4e0f41f290f2a0f2bf42f430f2c,0xf58f440f2d38753578323535327f09a4e03f137f593f147f5a3d2c9f50d534d2a43773f50d2f50d24a343e2f1f3f24447f0944a4af454aa3f46737f47b4bec38,0xccb448be8848be8be868be886588be54acfb44ab4dbb4f1db46b4f25b4265b42f4854aa4af4544a446f156af15f2e66f49f4af4b6f2c6f14f5cf4c4e0b3865b3,0x568b3265b35626f15ab3f136f5db3f2d6f2f4e0dcbbc4f34cdbb4bba4f34bbf34bbf3466bb4adc4dcf1bdcf10dc66f124a4a446f1544b3f3066f163bfc5f02d6,0x3b0bff02b038bf5f028353bff023f02bff02bf3f0f3b0323532353e2f203f2634def4db043f133f41f29b03f46b0f2eb0f303f0adff00f01f31f32f17f333f0a,0xf00f010b7caf19d707b7f19b7f1900b7f19b76b7f198f4ef0b0508b75f5e90f07070e260f2702f6b2050205f6cf6d70077676740f2c047f6ef32f17f336f350f,0x360f31f366dff3538c7535f1a832353532346f6f3f14643f0af606f35f613c7d4f1ad836c7f1a63c7f1a3f1a66c73da363e263f283f2a636e13f0a6f35c0e008,0xc2505f0c802050502047f70f71f720f2d7f734a0f36f61f00f01f600c2cbf0cce07c2f0c7f0c00c2f0cc2f0cc20d1070e2f110f4070f2b07f477f497f16f00f0,4550213856]) c l6 n6
  have n7:15=s14d7.length:=by decide +kernel
  have l8:=lSF2 s14d8 15 s14x7 (dH s14P 42 67 [0x29b99bc2a9f0b9f0b9f0b9f0b9f0b92bd2a2c82c92c32c4ac5acaad4acbc6d5cccd]) c l7 n7
  exact lSr2 s14B l8

def s15T:=0x7f207f207f207f2
def s15R:=[0,1,2,3]
def s15E:=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(52428,4,[2,0,3],false),(13107,4,[0,2,3],false),(43690,3,[3,1,2],true),(43605,4,[2,1,0],false),(3855,3,[3,0,1],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,0),(3,3,2)]),(1,[(2,0,1),(1,3,2)]),(0,[(1,1,0)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[]),(3,[]),(0,[(2,1,0)]),(0,[(0,1,2)]),(1,[]),(0,[]),(4,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[2,3,5,4,7,11,0,6,12,13,14,9,10,1,8,15],[16,17]]
def s15d3:=mD WD WP 15 27 [0x13f9f5f0213fd1e25f0213f9f5]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 27 39 [0x13b025f02013af02b1f0a0b40132f145d901325]
def s15x4:=t16 s15d4
def s15d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 6:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 2 s15B s10B s10L (zS 0 s15B s7B s7L (zS 1 s15B s9B s9L (zE 0 3 s15B s10B s10L (zS 0 s15B s2B s2L (zN)))))
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,16,32,64,128,256,512,1024] [1,4,8,2048,4096,8192,16384,32768] s15C1 s15K1
  have l3:=lSF2 s15d3 0 [] (dH s15P 3 4 [27430]) c (LN0 true s15T 2)
  have n3:3=s15d3.length:=by decide +kernel
  have l4:=lSF2 s15d4 3 s15x3 (dH s15P 22 23 [0x11032107834234209a43b3]) c l3 n3
  have n4:6=s15d4.length:=by decide +kernel
  have l5:=lSF2 s15d5 6 s15x4 (dH s15P 30 37 [0x1b000b115289a2b427210b11b0010105b55b6]) c l4 n4
  exact lSr2 s15B l5

def s16T:=0x2effae002effae
def s16R:=[0,1,2,3,4]
def s16E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,7,23)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(50529027,3,[0,3,4],false),(1145324612,3,[4,2,3],true),(2863289685,6,[1,2,3,0],false),(16711680,3,[0,1,2],false),(808464432,3,[0,3,4],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(2,2,3)]),(3,[]),(2,[(1,3,2)]),(4,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[1,2,3,5,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,6,16,20,22,23,24,25,26,27,28,29,30,31])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0,4,1,7,6,2,8,9,10,3,5,11,12,13,14,15]]
def s16d3:=mD WD WP 5 8 [466569285]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 18 29 [0xd712bc45f1db4012f489012fd1e39]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 40 53 [0x132bc45b4d813290d71af1d0b1032c69b50329012f149f1e0129]
def s16x5:=t16 s16d5
def s16d6:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 7:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 0 s16B s2B s2L (zS 2 s16B s9B s9L (zE 0 4 s16B s15B s15L (zS 16 s16B s2B s2L (zS 4 s16B s2B s2L (zN)))))
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 7 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152] [1,16,64,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s16C1 s16K1
  have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
  have n3:1=s16d3.length:=by decide +kernel
  have l4:=lSF2 s16d4 1 s16x3 (dH s16P 4 4 [13056]) c l3 n3
  have n4:4=s16d4.length:=by decide +kernel
  have l5:=lSF2 s16d5 4 s16x4 (dH s16P 67 77 [0x259361e12211a1212e01e02032007020e2800262200212112200220e021e001e10e1410e01e10]) c l4 n4
  have n5:9=s16d5.length:=by decide +kernel
  have l6:=lSF2 s16d6 9 s16x5 (dH s16P 46 52 [0x220042023627125250800b0002b10b22020204b30b4101041e1]) c l5 n5
  exact lSr2 s16B l6

def s17T:=0xac80ac80ac80ac8
def s17R:=[0,1,2,3]
def s17E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0,2,1,3]]
def s17d3:=mD WD WP 8 12 [0xf021325b50b1]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 5:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 1 s17B s2B s2L (zS 2 s17B s2B s2L (zN))
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,64,128,512,2048] [1,2,4,16,32,256,1024,4096,8192,16384,32768] s17C1 s17K1
  have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
  have n3:2=s17d3.length:=by decide +kernel
  have l4:=lSF2 s17d4 2 s17x3 (dH s17P 4 4 [291]) c l3 n3
  exact lSr2 s17B l4

def s18T:=0xa8eca8eca8eca8ec
def s18R:=[0,1,2,3]
def s18E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:List (List Nat):=[]
def s18d3:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s18C1 s18K1
  have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
  exact lSr2 s18B l3

def s19T:=0x1818181818181818
def s19R:=[0,1,2]
def s19E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:List SD:=[]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s19d2:=mD WD WP 52 105 [0xb3c13501f3e501f34501fc750fc8150fd0eb35fd16e0b10fd11cb1fd16f0b1f02b6151f5b35fd11d1b1fd170b4fd1e4b4f1df1105]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 44 65 [0xb3013501c1ac301ac2b4f10b4013b05f020135b6b40d7b1013d35f1d0135f11b4]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 5:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zN
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s19C1 s19K1
  have l2:=lSF2 s19d2 0 [] (dH s19P 0 0 []) c (LN0 true s19T 1)
  have n2:15=s19d2.length:=by decide +kernel
  have l3:=lSF2 s19d3 15 s19x2 (dH s19P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s19d3.length:=by decide +kernel
  have l4:=lSF2 s19d4 12 s19x3 (dH s19P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s19B l4

def s20T:=0x1ad81ad81ad81ad8
def s20R:=[0,1,2,3]
def s20E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(13107,4,[3,2,0],false),(65280,4,[0,1,2],false),(39321,4,[0,2,3],false),(43690,3,[1,3,2],false),(61680,3,[3,0,1],true),(52275,5,[0,1,2],false),(52428,3,[0,2,3],false),(255,3,[1,2,0],false),(61455,5,[0,1,2],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(3,0,2)])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[3,4,6,7,9,11,12],[0,1,2,5,8,10,13,14,15])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0,1,3,5,6,8,2,7,11,12,14,15,17,18,19,13],[16,9,20,21,4,10,22,23,24]]
def s20d3:=mD WD WP 9 18 [0xf021f3425fd11eb61a]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 55 99 [0xf021c132501fc6a01f34ac313b09f02c3139fd16f0a01f0eb0af100139b601f0e9f710139fd11fb4fd170b4f47b4fd11eb4]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 42 62 [0x1c1325c301af10b4013b09f020139b6b4f0ab4d4b4013d39f11013901f0ea]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 7:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 0 s20B s3B s3L (zS 8 s20B s10B s10L (zE 0 1 s20B s0B s0L (zS 1 s20B s2B s2L (zS 4 s20B s9B s9L (zE 1 3 s20B s19B s19L (zS 2 s20B s2B s2L (zS 0 s20B s9B s9L (zE 2 3 s20B s19B s19L (zN)))))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 11 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,64,128,512,2048,4096] [1,2,4,32,256,1024,8192,16384,32768] s20C1 s20K1
  have l3:=lSF2 s20d3 0 [] (dH s20P 0 0 []) c (LN0 true s20T 2)
  have n3:2=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 2 s20x3 (dH s20P 11 11 [34368198937]) c l3 n3
  have n4:14=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 14 s20x4 (dH s20P 215 115 [0x60e02806b909232244121120060636b461140600ab0070733076022511523322a232e10202072b532b1325b6121123b207602231158b032232207202b22115,0x2e03b3ba1105446500533b721e125151e00420232b82121e0bb2620e0303004113622bc30e0471e07440703007052bd2b1b3510404151131e13]) c l4 n4
  have n5:11=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 11 s20x5 (dH s20P 24 33 [0x890b4ab0b5b111b20b30b70104b811b6]) c l5 n5
  exact lSr2 s20B l6

def s21T:=0x1bf01bf01bf01bf0
def s21R:=[0,1,2,3]
def s21E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(52428,4,[0,2,3],false),(13107,4,[2,3,0],false),(21845,3,[2,3,1],false),(42405,4,[0,1,3],false),(65280,3,[2,1,0],true)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2),(1,3,1)]),(1,[(3,2,1),(3,3,0)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(1,[(0,2,1)]),(2,[]),(0,[(3,0,2)]),(3,[]),(1,[(3,2,1)]),(0,[]),(1,[]),(4,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[4,2,5,6,3,8,11,0,12,7,13,14,9,10,1,15],[16,17]]
def s21d3:=mD WD WP 11 22 [0x1fd12025d4b4d4fd11f1a]
def s21x3:=t16 s21d3
def s21d4:=mD WD WP 23 34 [0x13b025f0a139d40b4d4b101f0eb1d901a]
def s21x4:=t16 s21d4
def s21d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 6:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 2 s21B s3B s3L (zS 0 s21B s0B s0L (zS 0 s21B s2B s2L (zE 0 2 s21B s10B s10L (zS 8 s21B s9B s9L (zN)))))
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [16,32,64,128,256,512,2048,4096] [1,2,4,8,1024,8192,16384,32768] s21C1 s21K1
  have l3:=lSF2 s21d3 0 [] (dH s21P 3 4 [30643]) c (LN0 true s21T 2)
  have n3:3=s21d3.length:=by decide +kernel
  have l4:=lSF2 s21d4 3 s21x3 (dH s21P 22 23 [0x1402304018935253ab02453]) c l3 n3
  have n4:6=s21d4.length:=by decide +kernel
  have l5:=lSF2 s21d5 6 s21x4 (dH s21P 30 38 [0x1b110b228292a62b0b401010b2101b1b566b6]) c l4 n4
  exact lSr2 s21B l5

def s22T:=0x3aacf8803aacf88
def s22R:=[0,1,2,3,4]
def s22E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,1,17)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(168430090,5,[1,3,4],false),(4042322160,5,[0,1,3,4],false),(2852170240,3,[4,2,1],true),(3233857728,3,[0,3,4],false),(858980352,3,[0,3,2],false),(1426085120,3,[4,2,1],true),(65535,4,[1,3,0,2],false),(2779096485,7,[0,1,3,4],false),(2863289685,6,[1,2,0,3],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(2,1,3)]),(1,[(2,0,2)]),(0,[(0,0,1)]),(2,[]),(0,[(2,1,2)]),(0,[(1,0,2)]),(3,[]),(4,[]),(0,[(2,0,2)]),(5,[]),(0,[(3,0,1),(1,3,2)]),(0,[(3,0,1),(3,3,2)]),(6,[]),(0,[(2,0,2),(3,3,1)]),(0,[(1,1,0)]),(7,[(2,0,2)]),(0,[]),(1,[]),(0,[(0,0,2)]),(8,[]),(0,[(3,0,2)]),(0,[(3,1,2)])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[3,7,8,9,10,11,14,15,17,19,21,23,24,25],[0,1,2,4,5,6,12,13,16,18,20,22,26,27,28,29,30,31])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0,5,8,9,2,18,1,3,4,19,11,7,6,14,24,28],[30,36,38,10,27,29,31,32,33,35,37,34,39,40,42,44],[25,26,41,13,46,47,43,12,45,48,50,20,52,21,53,56],[57,22,59,60,15,16,17,49,51,54,55,58,61,62,63,23]]
def s22d3:=mD WD WP 5 10 [0xfd1710d325]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 131 93 [0xd81fd1e5325fd1e6d81ad81fd1e7245d8d324d15c0d8d3245d81f28ad8d9c719d8132fd11b5d81f9b325d8fd1721345132fd1e89d81f8629bdd8d9190f2824d1,0x50d3c429c00f28245c0cd0d325fd1e91f28245fa01d3a01fcaa0c7f86a01fd1eaa0cbf86afd17101325fd1eb01245]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 210 63 [0xd81fd1733245d8fd0ed1ad81324fd0ee5d8132fd1ec45d81d327d8c713ad8f05b1d8cbb1d81324d15c0d813245d8dab1d8d919d813c4abdd81390d324d15c00d,0x324501f28a01d3c4acd01d39f40139d90c71a0132f7250132fd1ed5fd121132450132fd11b501f9b325c0f0503245fd17201ad90cb19013c42d15013fce24501,0x3fd1ee9c0d9019c0cd0132501f86245d901c4abdd9019fa01390fa1b10f5fb1]
def s22x5:=t16 s22d5
def s22d6:=mD WD WP 73 93 [0xd81324501d3a0c713a0132c67b501327f05b40cbb101324d15c0013245dab4d9019013c4a01324c95bd013245cdb4]
def s22x6:=t16 s22d6
def s22d7:=mD WD WP 6 6 [78405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 8:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 1 s22B s5B s5L (zS 4 s22B s17B s17L (zS 9 s22B s9B s9L (zS 6 s22B s2B s2L (zS 16 s22B s2B s2L (zS 8 s22B s9B s9L (zS 0 s22B s18B s18L (zE 0 2 s22B s20B s20L (zE 0 4 s22B s21B s21L (zN)))))))))
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 24 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,128,256,512,1024,2048,16384,32768,131072,524288,2097152,8388608,16777216,33554432] [1,2,4,16,32,64,4096,8192,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648] s22C1 s22K1
  have l3:=lSF2 s22d3 0 [] (dH s22P 0 0 []) c (LN0 true s22T 2)
  have n3:1=s22d3.length:=by decide +kernel
  have l4:=lSF2 s22d4 1 s22x3 (dH s22P 7 11 [963871716531]) c l3 n3
  have n4:25=s22d4.length:=by decide +kernel
  have l5:=lSF2 s22d5 25 s22x4 (dH s22P 202 19 [0x70b3c5707c60e1b9b4ba7070b5807bbbc701bd1c0b970b40e2be700b511b6b16b6b0b92b0bf2e000b7342342b0b8b4b83c143c28c78ba0022bfc1400c323b723,0x4cbc200388a00c40ab51131331e3331120e02002ccbb22cc232c8bc2b22e0c8c824b20a042bdcd4c9ab7ca0a20ad9042ce44ca2c2dabe04c42c920e0a60ab600,0xc366a21e02e11e33311]) c l4 n4
  have n5:40=s22d5.length:=by decide +kernel
  have l6:=lSF2 s22d6 40 s22x5 (dH s22P 512 4 [0x1b31c507db7050e01c61b907b4705ba11b5bbbcbdc005707be0707b61bf1302050405055b405030e1323232b73c129c249499434c733c3808083cb08e0ba1103,0x494800203e282112338c41e00102e01e001e00104041911b2131100118014941001e13cd113c911331121e00e220ca110e1209028223ce22b2dc0e0b52021212,0xcf0230a0d0bbb23e003494300311dd22332332d0d13b2b0bcb02d20b00b002b0b7b0b032232e1b020404d33de12132300b83303494300311df2b0b8bdb8334c1,0x433cf3223b8d43d520032b00440211323d6c02e23d62b234050a942f004920e04949a0201051be0a0a0c4112d12d42d71d8160606b2f0106b666c763232d3b20,0x6066d73b11e0331e10103e21121101040419131e1b11b1b10e03b1d2322304403611b1bfb1b13b133b1d831131001e02f02113f03014941001e0611c3f04b2d5,7715]) c l5 n5
  have n6:15=s22d6.length:=by decide +kernel
  have l7:=lSF2 s22d7 15 s22x6 (dH s22P 43 59 [0x5050e25055b30505005c5505c6b9b4bab5bbbcbd05505c00505beb6bfb7]) c l6 n6
  exact lSr2 s22B l7

def s23T:=0x2efe2efe2efe2efe
def s23R:=[0,1,2,3]
def s23E:=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(43605,5,[0,1,2],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[0]]
def s23d4:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 5:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zE 0 3 s23B s5B s5L (zN)
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 1 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,4,8,16,32,64,128,512,1024,2048,8192] [1,256,4096,16384,32768] s23C1 s23K1
  have l4:=lSF2 s23d4 0 [] (dH s23P 2 3 [225]) c (LN0 true s23T 3)
  exact lSr2 s23B l4

def s24T:=0xefa0efa0efa0efa
def s24R:=[0,1,2,3]
def s24E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(21845,4,[1,2,3],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0]]
def s24d4:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 5:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 0 s24B s3B s3L (zN)
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,64,128,512,1024,2048] [1,4,256,4096,8192,16384,32768] s24C1 s24K1
  have l4:=lSF2 s24d4 0 [] (dH s24P 2 3 [229]) c (LN0 true s24T 3)
  exact lSr2 s24B l4

def s25T:=0xaafcec00aafcec
def s25R:=[0,1,2,3,4]
def s25E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(858993459,5,[0,2,3,4],false),(168430090,3,[1,4,3],false),(983055,3,[0,1,4],false),(3435934515,5,[0,2,3,1],false),(808464432,3,[0,3,4],false),(2863289685,5,[1,2,0,3],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,3)]),(0,[(1,1,3)]),(0,[(1,0,2)]),(1,[]),(0,[(2,0,2)]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,19,21,23],[0,1,4,8,9,16,18,20,22,24,25,26,27,28,29,30,31])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[3,0,5,7,4,1,8,10,2,6,11,12,13,14,15,16],[17,18,19,9]]
def s25d3:=mD WD WP 5 9 [5097254725]
def s25x3:=t16 s25d3
def s25d4:=mD WD WP 60 90 [0x32bc4d1512bc4f095cd13bc45d8324d15d8124f095d8134c95024d1f095f30024d15024d1fd1f05fd1f1024d15]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 49 63 [0x132bc45d801329d8b1f350b40324d150124f095f300124501324c95cd013245]
def s25x5:=t16 s25d5
def s25d6:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 7:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 0 s25B s17B s17L (zS 1 s25B s2B s2L (zS 0 s25B s9B s9L (zE 1 4 s25B s17B s17L (zS 4 s25B s2B s2L (zE 0 4 s25B s24B s24L (zN))))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 10 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608] [1,2,16,256,512,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s25C1 s25K1
  have l3:=lSF2 s25d3 0 [] (dH s25P 0 0 []) c (LN0 true s25T 2)
  have n3:1=s25d3.length:=by decide +kernel
  have l4:=lSF2 s25d4 1 s25x3 (dH s25P 3 3 [1813]) c l3 n3
  have n4:10=s25d4.length:=by decide +kernel
  have l5:=lSF2 s25d5 10 s25x4 (dH s25P 62 78 [0x887800a0402b00084e1b1400b22b3291307b1b4b5b6b711ab233b45e03310110502b51b39130b0]) c l4 n4
  have n5:9=s25d5.length:=by decide +kernel
  have l6:=lSF2 s25d6 9 s25x5 (dH s25P 46 55 [0x10610e1207ab00b10b80136106161216b2199020203b30b432b52b6]) c l5 n5
  exact lSr2 s25B l6

def s26T:=0x6a6a6a6a6a6a6a6a
def s26R:=[0,1,2]
def s26E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:List SD:=[]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0,1,2,3,4]]
def s26d1:=mD WD WP 3 4 [3445]
def s26x1:=t16 s26d1
def s26d2:=mD WD WP 19 26 [0xd7150d7350d75f1d015f11035]
def s26x2:=t16 s26d2
def s26d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 4:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zN
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s26C1 s26K1
  have l1:=lSF2 s26d1 0 [] (dH s26P 0 0 []) c (LN0 true s26T 0)
  have n1:1=s26d1.length:=by decide +kernel
  have l2:=lSF2 s26d2 1 s26x1 (dH s26P 2 2 [0]) c l1 n1
  have n2:5=s26d2.length:=by decide +kernel
  have l3:=lSF2 s26d3 5 s26x2 (dH s26P 5 5 [4660]) c l2 n2
  exact lSr2 s26B l3

def s27T:=0x606060606060606
def s27R:=[0,1,2]
def s27E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:List SD:=[]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0,1,2,3]]
def s27d1:=mD WD WP 6 12 [0xb0d35f02f1d5]
def s27x1:=t16 s27d1
def s27d2:=mD WD WP 16 22 [0x13b05f0213503d35f1d035]
def s27x2:=t16 s27d2
def s27d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 4:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zN
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s27C1 s27K1
  have l1:=lSF2 s27d1 0 [] (dH s27P 0 0 []) c (LN0 true s27T 0)
  have n1:2=s27d1.length:=by decide +kernel
  have l2:=lSF2 s27d2 2 s27x1 (dH s27P 4 4 [257]) c l1 n1
  have n2:4=s27d2.length:=by decide +kernel
  have l3:=lSF2 s27d3 4 s27x2 (dH s27P 4 4 [291]) c l2 n2
  exact lSr2 s27B l3

def s28T:=0x6aa06aa06aa06aa
def s28R:=[0,1,2,3]
def s28E:=[(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0,1,2]]
def s28d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 6:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zS 2 s28B s10B s10L (zS 0 s28B s26B s26L (zS 8 s28B s27B s27L (zN)))
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,128,512,1024] [1,4,16,64,256,2048,4096,8192,16384,32768] s28C1 s28K1
  have l5:=lSF2 s28d5 0 [] (dH s28P 17 23 [0xe11e12e10e110020e11e22]) c (LN0 true s28T 4)
  exact lSr2 s28B l5

def s29T:=0x1e1e1e1e1e1e1e1e
def s29R:=[0,1,2]
def s29E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:List SD:=[]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,2,3,4]]
def s29d1:=mD WD WP 3 4 [49461]
def s29x1:=t16 s29d1
def s29d2:=mD WD WP 13 20 [0xc1351b4b4c31b4c20b1]
def s29x2:=t16 s29d2
def s29d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 4:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zN
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s29C1 s29K1
  have l1:=lSF2 s29d1 0 [] (dH s29P 0 0 []) c (LN0 true s29T 0)
  have n1:1=s29d1.length:=by decide +kernel
  have l2:=lSF2 s29d2 1 s29x1 (dH s29P 2 2 [0]) c l1 n1
  have n2:5=s29d2.length:=by decide +kernel
  have l3:=lSF2 s29d3 5 s29x2 (dH s29P 5 5 [4660]) c l2 n2
  exact lSr2 s29B l3

def s30T:=0x1efa1efa1efa1efa
def s30R:=[0,1,2,3]
def s30E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,1,3,2]]
def s30d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 6:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 0 s30B s26B s26L (zS 0 s30B s0B s0L (zS 2 s30B s7B s7L (zS 8 s30B s29B s29L (zN))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 4 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,512,1024,2048,4096] [1,4,256,8192,16384,32768] s30C1 s30K1
  have l5:=lSF2 s30d5 0 [] (dH s30P 7 10 [63114195681]) c (LN0 true s30T 4)
  exact lSr2 s30B l5

def s31T:=0x25e025e025e025e
def s31R:=[0,1,2,3]
def s31E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[1,0,2,4,3,5,6]]
def s31d3:=mD WD WP 10 16 [0xf020d325f9e03d35]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 15 19 [0x13b025f02013903d39]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 6:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 0 s31B s2B s2L (zS 0 s31B s10B s10L (zS 0 s31B s7B s7L (zN)))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,16,64,512] [1,32,128,256,1024,2048,4096,8192,16384,32768] s31C1 s31K1
  have l3:=lSF2 s31d3 0 [] (dH s31P 0 0 []) c (LN0 true s31T 2)
  have n3:2=s31d3.length:=by decide +kernel
  have l4:=lSF2 s31d4 2 s31x3 (dH s31P 9 9 [13204726053]) c l3 n3
  have n4:3=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 3 s31x4 (dH s31P 22 24 [0xe1135124421060010e11412]) c l4 n4
  exact lSr2 s31B l5

def s32T:=0x25eaaee025eaaee
def s32R:=[0,1,2,3,4]
def s32E:=[(0,0,1),(1,0,2),(2,16,20),(3,2,10),(4,4,20)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(2576980377,6,[0,2,3,4],false),(808464432,4,[0,3,4],false),(3342387,4,[0,2,4],false),(858980352,4,[0,3,2],false),(252641280,3,[0,1,3],false),(15728880,4,[1,0,4],false),(2857740885,6,[1,2,0,4],false),(16711680,4,[1,0,2],false),(4294901760,6,[0,1,2,3],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[1,2,3,5,6,7,9,11,13,15,17,18,19,20,22,25],[0,4,8,10,12,14,16,21,23,24,26,27,28,29,30,31])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[1,2,3,4,0,5,7,8,6,9,10,11,12]]
def s32d6:=mD WD WP 19 25 [0x1c13245f1001ab6b40132bc7]
def s32x6:=t16 s32d6
def s32d7:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 8:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zE 0 1 s32B s28B s28L (zS 4 s32B s10B s10L (zS 0 s32B s26B s26L (zS 16 s32B s10B s10L (zS 16 s32B s2B s2L (zS 4 s32B s7B s7L (zE 0 3 s32B s30B s30L (zS 16 s32B s7B s7L (zS 16 s32B s31B s31L (zN)))))))))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 9 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,4,8,32,64,128,512,2048,8192,32768,131072,262144,524288,1048576,4194304,33554432] [1,16,256,1024,4096,16384,65536,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s32C1 s32K1
  have l6:=lSF2 s32d6 0 [] (dH s32P 87 100 [0x4e50e01020e11e12e20e134e00e0301358331132230e030e0330e04004301531322330e0301181e241415130306518166226]) c (LN0 true s32T 5)
  have n6:4=s32d6.length:=by decide +kernel
  have l7:=lSF2 s32d7 4 s32x6 (dH s32P 39 42 [0x944a00b01b18172270e2101020210507702071216]) c l6 n6
  exact lSr2 s32B l7

def s33T:=0x3cec3cec3cec3cec
def s33R:=[0,1,2,3]
def s33E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,3,1,4,2,5,6]]
def s33d4:=mD WD WP 12 14 [0xc713250132c65]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 6:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 1 s33B s0B s0L (zS 0 s33B s26B s26L (zS 4 s33B s7B s7L (zE 1 3 s33B s3B s3L (zN))))
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,1024,2048,4096,8192] [1,2,16,256,512,16384,32768] s33C1 s33K1
  have l4:=lSF2 s33d4 0 [] (dH s33P 5 5 [9218]) c (LN0 true s33T 3)
  have n4:2=s33d4.length:=by decide +kernel
  have l5:=lSF2 s33d5 2 s33x4 (dH s33P 18 22 [0xe120020e5201e156331e3]) c l4 n4
  exact lSr2 s33B l5

def s34T:=0x3fc8c8003fc8c8
def s34R:=[0,1,2,3,4]
def s34E:=[(0,2,3),(1,1,3),(2,2,6),(3,16,24),(4,0,16)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(1145324612,4,[2,3,4],false),(1347440720,4,[1,3,4],false),(2694881440,4,[1,3,4],false),(5570645,4,[4,1,2],false),(16711935,6,[0,4,1,2],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[3,6,7,11,14,15,16,17,18,19,20,21],[0,1,2,4,5,8,9,10,12,13,22,23,24,25,26,27,28,29,30,31])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,1,3,2,4]]
def s34d6:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 7:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 2 s34B s10B s10L (zS 4 s34B s10B s10L (zS 5 s34B s10B s10L (zS 0 s34B s26B s26L (zS 0 s34B s33B s33L (zN)))))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 5 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,64,128,2048,16384,32768,65536,131072,262144,524288,1048576,2097152] [1,2,4,16,32,256,512,1024,4096,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s34C1 s34K1
  have l6:=lSF2 s34d6 0 [] (dH s34P 13 18 [0xe510e630ee1e52e24]) c (LN0 true s34T 5)
  exact lSr2 s34B l6

def s35T:=0xeac8eac8eac8eac8
def s35R:=[0,1,2,3]
def s35E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:List SD:=[]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:List (List Nat):=[]
def s35d3:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 4:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zN
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s35C1 s35K1
  have l3:=lSF2 s35d3 0 [] (dH s35P 0 0 []) c (LN0 true s35T 2)
  exact lSr2 s35B l3

def s36T:=0x24e024e024e024e
def s36R:=[0,1,2,3]
def s36E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0,2,1,3]]
def s36d3:=mD WD WP 10 13 [0xf020125b50135]
def s36x3:=t16 s36d3
def s36d4:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 5:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 0 s36B s2B s2L (zS 0 s36B s2B s2L (zN))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,64,512] [1,16,32,128,256,1024,2048,4096,8192,16384,32768] s36C1 s36K1
  have l3:=lSF2 s36d3 0 [] (dH s36P 0 0 []) c (LN0 true s36T 2)
  have n3:2=s36d3.length:=by decide +kernel
  have l4:=lSF2 s36d4 2 s36x3 (dH s36P 4 4 [291]) c l3 n3
  exact lSr2 s36B l4

def s37T:=0xe8e8e8e8e8e8e8e8
def s37R:=[0,1,2]
def s37E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:List SD:=[]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:List (List Nat):=[]
def s37d3:=mD WD WP 4 4 [309]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 4:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zN
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s37C1 s37K1
  have l3:=lSF2 s37d3 0 [] (dH s37P 0 0 []) c (LN0 true s37T 2)
  exact lSr2 s37B l3

def s38T:=0x17aa17aa17aa17aa
def s38R:=[0,1,2,3]
def s38E:=[(0,0,1),(1,9,11),(2,9,13),(3,0,8)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(13107,4,[0,3,2],false),(65280,4,[0,1,2],true),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(61680,4,[0,1,3],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(0,2,1)]),(4,[(0,1,2)]),(3,[(3,2,1)]),(4,[(3,1,2)]),(0,[(0,2,1)]),(2,[(0,1,2)]),(0,[(3,2,1)]),(2,[(3,1,2)])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[1,3,5,7,8,9,10,12],[0,2,4,6,11,13,14,15])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[1,0,2,3,4,13,5,6,7,8,9,10,11,12,14,15],[16,17,18]]
def s38d4:=mD WD WP 6 9 [57160630581]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 22 33 [0xf0a01325d4b40c7af050b101f0ead901a]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 7:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 0 s38B s0B s0L (zS 8 s38B s37B s37L (zS 2 s38B s10B s10L (zS 0 s38B s0B s0L (zS 4 s38B s10B s10L (zN)))))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 13 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,128,256,512,1024,4096] [1,4,16,64,2048,8192,16384,32768] s38C1 s38K1
  have l4:=lSF2 s38d4 0 [] (dH s38P 1 1 [1]) c (LN0 true s38T 3)
  have n4:1=s38d4.length:=by decide +kernel
  have l5:=lSF2 s38d5 1 s38x4 (dH s38P 76 98 [0x1221344350e150e3122134435050e41e167760e11e30e42e51e089980e7ab0b0a3e10e13e10e4304e5030b1b2b2b10e7]) c l4 n4
  have n5:6=s38d5.length:=by decide +kernel
  have l6:=lSF2 s38d6 6 s38x5 (dH s38P 28 33 [0x12213443500b312121b4012b53b6004b7]) c l5 n5
  exact lSr2 s38B l6

def s39T:=0x35faaee035faaee
def s39R:=[0,1,2,3,4]
def s39E:=[(0,0,1),(1,0,2),(2,17,21),(3,2,10),(4,0,16)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(252645135,5,[0,4,1,3],false),(2863289685,5,[0,1,2,3],false),(3342387,4,[0,4,2],false),(15728880,4,[1,0,4],false),(251662080,3,[0,4,1],false),(3233857728,3,[4,3,0],true),(4294901760,4,[2,3,1,0],true),(84215045,3,[4,1,3],false),(2857740885,6,[1,2,0,4],false),(2576980377,7,[0,2,3,4],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[]),(0,[(2,0,1)]),(3,[]),(4,[]),(5,[]),(0,[]),(6,[]),(7,[]),(8,[(1,2,3)]),(9,[]),(8,[]),(9,[(3,0,3)]),(9,[(1,0,3)]),(9,[(0,1,3)]),(2,[(0,2,1)]),(2,[(3,2,1)])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[1,2,3,5,6,7,9,11,13,15,16,17,18,19,20,22,24,25],[0,4,8,10,12,14,21,23,26,27,28,29,30,31])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[2,4,1,5,0,6,8,7,9,3,18,19,21,22,23,11],[24,25,26,28,17,20,12,27,15,10,13,14,16,29,30,31]]
def s39d5:=mD WD WP 82 123 [0x132bc4cf5f06132bc450132d57f350132d15daf3501325f18f3501245f06da01325f0001f0b245f18f00019f5e0137da01f0b29fd16d01390fa2b10fa1a]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 65 82 [0x132bc45f350132701324cf5f06013245f00b401324d15da01324501f0b9f1801a01324c95cd013245]
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 8:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 0 s39B s23B s23L (zE 0 4 s39B s36B s36L (zS 0 s39B s0B s0L (zS 4 s39B s7B s7L (zS 8 s39B s2B s2L (zS 6 s39B s9B s9L (zS 16 s39B s35B s35L (zS 0 s39B s2B s2L (zE 0 3 s39B s13B s13L (zE 0 1 s39B s38B s38L (zN))))))))))
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 18 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,4,8,32,64,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432] [1,16,256,1024,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648] s39C1 s39K1
  have l5:=lSF2 s39d5 0 [] (dH s39P 23 23 [0x42209224120303005350335]) c (LN0 true s39T 4)
  have n5:14=s39d5.length:=by decide +kernel
  have l6:=lSF2 s39d6 14 s39x5 (dH s39P 292 92 [0x30e0ab00e310437141e0310303ba362e0055041140330228622b1b28b344abe862e10505664671416103032e08225b4220042112247223bb22002699b082e1,0x6b56626252041242320282e1b6b7b16852bf50e350565457141510e35bc005c0285041140e350b2b50e0500b858bd8bd47741331866b647e141331c166b84341,0xe23131ed7b955b91e1b366b71e1b95651e1832c20e131437141e00e0303003c328030c40e1411430e030e0310300]) c l5 n5
  have n6:11=s39d6.length:=by decide +kernel
  have l7:=lSF2 s39d7 11 s39x6 (dH s39P 39 53 [0xb4b4071170abb0b0bab1b201070e2b30b501107b6171b70bc0b8]) c l6 n6
  exact lSr2 s39B l7

def s40T:=0xa8accccca8accccc
def s40R:=[0,1,2,3,4]
def s40E:=[(0,20,21),(1,0,2),(2,17,21),(3,18,26),(4,5,21)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(4026593280,3,[0,1,4],false),(15728880,3,[0,1,4],false),(16711680,3,[0,1,2],false)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[2,3,6,7,10,11,14,15,18,19,21,23,27,29,31],[0,1,4,5,8,9,12,13,16,17,20,22,24,25,26,28,30])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[0,1,2]]
def s40d5:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 6:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zS 12 s40B s9B s9L (zS 4 s40B s9B s9L (zS 16 s40B s9B s9L (zN)))
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 3 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,64,128,1024,2048,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,16,32,256,512,4096,8192,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s40C1 s40K1
  have l5:=lSF2 s40d5 0 [] (dH s40P 11 12 [1245823639568]) c (LN0 true s40T 4)
  exact lSr2 s40B l5

def s41T:=0x1ac81ac81ac81ac8
def s41R:=[0,1,2,3]
def s41E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:=[(13107,4,[3,0,2],false),(61680,4,[1,0,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false),(52428,3,[0,2,3],false),(43690,3,[1,3,2],false)]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,0)]),(2,[]),(3,[(1,0,1)]),(4,[]),(5,[]),(1,[]),(3,[]),(2,[(0,0,2)]),(0,[(0,2,0)])]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[3,6,7,9,11,12],[0,1,2,4,5,8,10,13,14,15])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0,2,1,3,4,5,6,7,13,10,11,12,14,15,17,16],[8,9]]
def s41d4:=mD WD WP 38 67 [0x1fc632501fd174a0fd1751ab601f0e9fd11f013901fd122a0fd1761af0501f0e35]
def s41x4:=t16 s41d4
def s41d5:=mD WD WP 20 32 [0x1c1325b601ad4b4f11b4f05b401f0ea]
def s41x5:=t16 s41d5
def s41d6:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 7:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zS 0 s41B s1B s1L (zS 4 s41B s10B s10L (zS 0 s41B s1B s1L (zS 8 s41B s10B s10L (zS 2 s41B s2B s2L (zS 1 s41B s2B s2L (zN))))))
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,512,2048,4096] [1,2,4,16,32,256,1024,8192,16384,32768] s41C1 s41K1
  have l4:=lSF2 s41d4 0 [] (dH s41P 14 14 [584115840766208]) c (LN0 true s41T 3)
  have n4:8=s41d4.length:=by decide +kernel
  have l5:=lSF2 s41d5 8 s41x4 (dH s41P 114 128 [0x10e02201309224a33422044011533b0121286310440522b11e0551131e054120e0433b204020040154130422b40e0300b37151568b570404b667b3332e0332]) c l4 n4
  have n5:6=s41d5.length:=by decide +kernel
  have l6:=lSF2 s41d6 6 s41x5 (dH s41P 24 27 [0x910161a171b00608070b1b2676]) c l5 n5
  exact lSr2 s41B l6

def s42T:=0x2ec02ec02ec02ec
def s42R:=[0,1,2,3]
def s42E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false)]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:=[[0,1,2]]
def s42d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 6:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zS 1 s42B s29B s29L (zS 0 s42B s1B s1L (zS 0 s42B s3B s3L (zN)))
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,32,64,128,512] [1,2,16,256,1024,2048,4096,8192,16384,32768] s42C1 s42K1
  have l5:=lSF2 s42d5 0 [] (dH s42P 9 13 [0xe110e81e72e1]) c (LN0 true s42T 4)
  exact lSr2 s42B l5

def s43T:=0x6fe06fe06fe06fe
def s43R:=[0,1,2,3]
def s43E:=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s43B:bOK s43T s43R s43E=true:=by decide +kernel
def s43Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
def s43C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
def s43C1:=t16 s43t.cuts
def s43K1:=t16 (s43t.kws.map mK)
def s43P:=[[2,0,1,3,4]]
def s43d4:=mD WD WP 6 7 [1839909]
def s43x4:=t16 s43d4
def s43d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s43L:Lw true s43R s43T 6:=by
  have z:∀ s∈s43Z,SP true s43R s43T s:=zS 0 s43B s2B s2L (zS 0 s43B s2B s2L (zS 0 s43B s0B s0L (zS 8 s43B s27B s27L (zN))))
  have tp:TP true s43R s43T s43t:=mTP2 z
  have c:=mDC2 s43B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,16,32,64,128,512,1024] [1,256,2048,4096,8192,16384,32768] s43C1 s43K1
  have l4:=lSF2 s43d4 0 [] (dH s43P 1 1 [1]) c (LN0 true s43T 3)
  have n4:1=s43d4.length:=by decide +kernel
  have l5:=lSF2 s43d5 1 s43x4 (dH s43P 26 27 [0x1412100100131320020023230e1]) c l4 n4
  exact lSr2 s43B l5

def s44T:=0x2ef02ef02ef02ef0
def s44R:=[0,1,2,3]
def s44E:=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s44B:bOK s44T s44R s44E=true:=by decide +kernel
def s44Z:=[(21845,4,[1,2,3],false),(43690,4,[2,3,1],false),(13107,3,[0,2,3],false),(50115,4,[0,1,3],false),(65280,3,[0,1,2],false)]
def s44C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2),(1,3,1)]),(1,[(3,2,1),(3,3,0)]),(0,[(1,0,1)]),(1,[(0,2,1)]),(0,[(0,0,2)]),(2,[]),(1,[(3,2,1)]),(3,[]),(0,[(3,0,2)]),(1,[]),(0,[]),(4,[])]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
def s44C1:=t16 s44t.cuts
def s44K1:=t16 (s44t.kws.map mK)
def s44P:=[[3,2,5,6,8,11,0,4,12,7,13,14,9,10,1,15],[16,17]]
def s44d3:=mD WD WP 12 23 [0x1f9a25f050b1f050fd176a]
def s44x3:=t16 s44d3
def s44d4:=mD WD WP 25 36 [0x13d3250c739f0501b1f050a01f0eb1d901a]
def s44x4:=t16 s44d4
def s44d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s44L:Lw true s44R s44T 6:=by
  have z:∀ s∈s44Z,SP true s44R s44T s:=zS 0 s44B s3B s3L (zS 1 s44B s0B s0L (zS 0 s44B s9B s9L (zE 1 2 s44B s3B s3L (zS 8 s44B s2B s2L (zN)))))
  have tp:TP true s44R s44T s44t:=mTP2 z
  have c:=mDC2 s44B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [16,32,64,128,512,1024,2048,8192] [1,2,4,8,256,4096,16384,32768] s44C1 s44K1
  have l3:=lSF2 s44d3 0 [] (dH s44P 3 4 [26291]) c (LN0 true s44T 2)
  have n3:3=s44d3.length:=by decide +kernel
  have l4:=lSF2 s44d4 3 s44x3 (dH s44P 22 23 [0x1077023108934243ab02043]) c l3 n3
  have n4:6=s44d4.length:=by decide +kernel
  have l5:=lSF2 s44d5 6 s44x4 (dH s44P 30 38 [0x10b11b2010101b2010b128292a52b0b4b555b6]) c l4 n4
  exact lSr2 s44B l5

def s45T:=0x35a035a035a035a
def s45R:=[0,1,2,3]
def s45E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s45B:bOK s45T s45R s45E=true:=by decide +kernel
def s45Z:=[(52428,4,[0,2,3],false),(52275,4,[0,2,1],false),(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(43605,4,[2,1,0],false),(3855,3,[0,3,1],false)]
def s45C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(1,0,2)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(3,[]),(0,[(1,1,2)]),(4,[]),(0,[]),(2,[]),(5,[])]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
def s45C1:=t16 s45t.cuts
def s45K1:=t16 (s45t.kws.map mK)
def s45P:=[[2,5,3,1,11,12,8,9,10,0,4,6,7,13]]
def s45d3:=mD WD WP 10 15 [88892304039951301]
def s45x3:=t16 s45d3
def s45d4:=mD WD WP 17 21 [0x132bc50132f145d901325]
def s45x4:=t16 s45d4
def s45d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s45L:Lw true s45R s45T 6:=by
  have z:∀ s∈s45Z,SP true s45R s45T s:=zS 2 s45B s27B s27L (zE 1 3 s45B s27B s27L (zS 0 s45B s29B s29L (zS 0 s45B s10B s10L (zE 0 3 s45B s10B s10L (zS 0 s45B s2B s2L (zN))))))
  have tp:TP true s45R s45T s45t:=mTP2 z
  have c:=mDC2 s45B tp 11 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,16,64,256,512] [1,4,32,128,1024,2048,4096,8192,16384,32768] s45C1 s45K1
  have l3:=lSF2 s45d3 0 [] (dH s45P 3 3 [2352]) c (LN0 true s45T 2)
  have n3:2=s45d3.length:=by decide +kernel
  have l4:=lSF2 s45d4 2 s45x3 (dH s45P 20 23 [0x20e1330245a14b002b11035]) c l3 n3
  have n4:3=s45d4.length:=by decide +kernel
  have l5:=lSF2 s45d5 3 s45x4 (dH s45P 25 28 [0x2201e341e0026072072026858b2]) c l4 n4
  exact lSr2 s45B l5

def s46T:=0x2eea2eea2eea2eea
def s46R:=[0,1,2,3]
def s46E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s46B:bOK s46T s46R s46E=true:=by decide +kernel
def s46Z:=[(61680,3,[0,1,3],false),(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s46C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
def s46C1:=t16 s46t.cuts
def s46K1:=t16 (s46t.kws.map mK)
def s46P:=[[1,2,0,4,3]]
def s46d4:=mD WD WP 6 8 [32564005]
def s46x4:=t16 s46d4
def s46d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s46L:Lw true s46R s46T 6:=by
  have z:∀ s∈s46Z,SP true s46R s46T s:=zS 4 s46B s2B s2L (zS 0 s46B s1B s1L (zS 2 s46B s7B s7L (zS 8 s46B s2B s2L (zN))))
  have tp:TP true s46R s46T s46t:=mTP2 z
  have c:=mDC2 s46B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,512,1024,2048,8192] [1,4,16,256,4096,16384,32768] s46C1 s46K1
  have l4:=lSF2 s46d4 0 [] (dH s46P 1 1 [2]) c (LN0 true s46T 3)
  have n4:1=s46d4.length:=by decide +kernel
  have l5:=lSF2 s46d5 1 s46x4 (dH s46P 16 19 [0xe2220e211221e53242]) c l4 n4
  exact lSr2 s46B l5

def s47T:=0x35aceca035aceca
def s47R:=[0,1,2,3,4]
def s47E:=[(0,0,1),(1,4,6),(2,1,5),(3,2,10),(4,4,20)]
theorem s47B:bOK s47T s47R s47E=true:=by decide +kernel
def s47Z:=[(251662080,4,[0,1,4],false),(1431655765,7,[1,2,4,3],false),(858980352,4,[0,3,2],false),(3435921408,4,[0,2,3],false),(3342387,4,[4,0,2],false),(13369548,4,[0,2,4],false),(858993459,6,[4,0,3,2],false),(3435973836,6,[0,2,3,4],false),(16711935,6,[1,4,0,2],false),(4294901760,6,[0,1,2,3],false),(252645135,6,[0,3,1,4],false)]
def s47C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,3),(0,4,2)]),(2,[]),(3,[]),(4,[(0,2,0)]),(5,[(0,1,2)]),(1,[(1,1,3)]),(5,[]),(6,[]),(7,[]),(6,[(1,3,2)]),(8,[]),(9,[]),(1,[(3,1,2)]),(8,[(3,3,1)]),(1,[(3,3,2)]),(1,[]),(10,[])]
def s47t:Tb:=(s47C.map (mC true s47Z),[],[[]],[1,3,6,7,9,10,11,14,15,17,19,20,22,24,25],[0,2,4,5,8,12,13,16,18,21,23,26,27,28,29,30,31])
def s47C1:=t16 s47t.cuts
def s47K1:=t16 (s47t.kws.map mK)
def s47P:=[[0,2,1,3,6,12,13,8,9,11,7,4,5,16,10,18],[19,14,17,15,20]]
def s47d6:=mD WD WP 13 17 [0x132f70450132f705]
def s47x6:=t16 s47d6
def s47d7:=mD WD WP 15 21 [0x132f1445f1801327cdb4]
def s47x7:=t16 s47d7
def s47d8:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s47L:Lw true s47R s47T 9:=by
  have z:∀ s∈s47Z,SP true s47R s47T s:=zS 8 s47B s7B s7L (zS 0 s47B s41B s41L (zS 16 s47B s29B s29L (zS 18 s47B s27B s27L (zS 0 s47B s3B s3L (zS 2 s47B s0B s0L (zS 0 s47B s42B s42L (zS 2 s47B s43B s43L (zS 0 s47B s44B s44L (zS 16 s47B s45B s45L (zS 0 s47B s46B s46L (zN)))))))))))
  have tp:TP true s47R s47T s47t:=mTP2 z
  have c:=mDC2 s47B tp 18 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,64,128,512,1024,2048,16384,32768,131072,524288,1048576,4194304,16777216,33554432] [1,4,16,32,256,4096,8192,65536,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648] s47C1 s47K1
  have l6:=lSF2 s47d6 0 [] (dH s47P 27 44 [0x2e61313b0b1b0b10ef002e10e62e20e5b0b1b0b10e9]) c (LN0 true s47T 5)
  have n6:2=s47d6.length:=by decide +kernel
  have l7:=lSF2 s47d7 2 s47x6 (dH s47P 139 44 [0x24240e64020e24242400a0e51070e2308b3ab3a0ef0090e3b4b50e11500626e22113e11e2b6a0e1b6a0e01331066060065115031010031e10e3110015010e1b8,0xe020e1380e1170eaa13310e6951150e210e11e10ed1]) c l6 n6
  have n7:3=s47d7.length:=by decide +kernel
  have l8:=lSF2 s47d8 3 s47x7 (dH s47P 40 49 [0x48474b24b24b249454b27878787878789b4b79b755b5959b9]) c l7 n7
  exact lSr2 s47B l8

def s48T:=0xfa0ec000fa0ec
def s48R:=[0,1,2,3,4]
def s48E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem s48B:bOK s48T s48R s48E=true:=by decide +kernel
def s48Z:=[(572662306,4,[2,3,4],false)]
def s48C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s48t:Tb:=(s48C.map (mC true s48Z),[],[[]],[2,3,5,6,7,13,15,16,17,18,19],[0,1,4,8,9,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
def s48C1:=t16 s48t.cuts
def s48K1:=t16 (s48t.kws.map mK)
def s48P:=[[0]]
def s48d5:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s48L:Lw true s48R s48T 6:=by
  have z:∀ s∈s48Z,SP true s48R s48T s:=zS 1 s48B s10B s10L (zN)
  have tp:TP true s48R s48T s48t:=mTP2 z
  have c:=mDC2 s48B tp 1 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [4,8,32,64,128,8192,32768,65536,131072,262144,524288] [1,2,16,256,512,1024,2048,4096,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s48C1 s48K1
  have l5:=lSF2 s48d5 0 [] (dH s48P 2 3 [229]) c (LN0 true s48T 4)
  exact lSr2 s48B l5

def s49T:=0x68a068a068a068a
def s49R:=[0,1,2,3]
def s49E:=[(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
theorem s49B:bOK s49T s49R s49E=true:=by decide +kernel
def s49Z:=[(3855,4,[0,1,3],false),(52428,4,[0,2,3],false),(42405,4,[1,0,3],false),(65280,4,[0,1,2],false),(43690,3,[3,2,1],true)]
def s49C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(3,[(2,0,2)]),(3,[(2,1,2)]),(0,[(2,1,2)]),(3,[(1,1,2)]),(0,[]),(1,[]),(3,[(1,0,2)]),(1,[(3,1,2)])]
def s49t:Tb:=(s49C.map (mC true s49Z),[],[[]],[1,3,7,9,10],[0,2,4,5,6,8,11,12,13,14,15])
def s49C1:=t16 s49t.cuts
def s49K1:=t16 (s49t.kws.map mK)
def s49P:=[[0,3,1,4,10,2,9,6,17,13,22,23,15,16,19,20],[21,14,18,25,26,7,27,5,28,29,30,45,24,8,33,34],[35,36,39,40,43,47,50,11,31,32,37,38,41,42,44,46],[48,49,51,52,53,54,55,56,57,58,12]]
def s49d2:=mD WD WP 4 10 [0xfd177b3c75]
def s49x2:=t16 s49d2
def s49d3:=mD WD WP 82 29 [0xb30c7f245f0cb30c75b3c73b05f02f1db325f02b3c735b3c7f36af40b3c7a0fd11cb10f98b1b5f02f1d05f490c73501fd1f225f160c735f40d41a0fd178c7a0c,0x71fd1f35fd1770c715f40fd179135]
def s49x3:=t16 s49d3
def s49d4:=mD WD WP 218 102 [0xb301f2425013a01af0cb301afd17a0139f0db4b313b09f02b3139f1db30ab30c7ab30c735013fc7250fd17b139f02c2b10fd11cb10c713b05b50b1013fd17c25,0xf98139013f9f9f02f1d019f020c7135b5f020af02d90125f490139013fa39f0a0c7135d9f0a0af1601325013fd1209d40c7135fc501325fd17db4013fd1f49b,0x5f1d035f4001325013fd17e9d90c7135fd17ab40c71f369f400c719fd179b40c713fd17e5fd17d0c7135fd1f5013250fd178b1]
def s49x4:=t16 s49d4
def s49d5:=mD WD WP 41 61 [0xb301325c2b4013b09f020139f0ab4d4b4f1db40c7b10c7135b50b1d901325]
def s49x5:=t16 s49d5
def s49d6:=mD WD WP 5 5 [4901]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49L:Lw true s49R s49T 7:=by
  have z:∀ s∈s49Z,SP true s49R s49T s:=zS 0 s49B s26B s26L (zS 2 s49B s10B s10L (zE 0 2 s49B s1B s1L (zS 8 s49B s27B s27L (zS 1 s49B s9B s9L (zN)))))
  have tp:TP true s49R s49T s49t:=mTP2 z
  have c:=mDC2 s49B tp 13 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,512,1024] [1,4,16,32,64,256,2048,4096,8192,16384,32768] s49C1 s49K1
  have l2:=lSF2 s49d2 0 [] (dH s49P 0 0 []) c (LN0 true s49T 1)
  have n2:1=s49d2.length:=by decide +kernel
  have l3:=lSF2 s49d3 1 s49x2 (dH s49P 5 6 [919817]) c l2 n2
  have n3:18=s49d3.length:=by decide +kernel
  have l4:=lSF2 s49d4 18 s49x3 (dH s49P 105 16 [0x92e0b65002b10b280b21013221109b600b7b3b182b4b10b4220b502b2a2b580a1bc2b02b00c102b822b8b9707e122baa2b90c2002bb0b0bd0b7120be12bfb3b,0x8bfc20e0bb7012bb]) c l3 n3
  have n4:46=s49d4.length:=by decide +kernel
  have l5:=lSF2 s49d5 46 s49x4 (dH s49P 254 74 [0x223309b6b15b206811b73223b3b44b54ab04422340c130311b832323b944b333050e03cc22bb232bdbe55bf11300522cd53515ceb4b90550bcbc6c3c4c56c611,0x822cf0d05031e13c711c811322d10d2303131e0c91533d30022c011d4b546c302204747ca83d53a4c711c9110d6c00220021e12010cbd7d8d9da4b022440bdc4,0x1e00dbdc0e024001e341e34224babec5baba244ca2533ddc022de11006c6c81df6cb10101]) c l4 n4
  have n5:11=s49d5.length:=by decide +kernel
  have l6:=lSF2 s49d6 11 s49x5 (dH s49P 26 34 [0x944b66b1b26811b764b36b4b511a4611b0]) c l5 n5
  exact lSr2 s49B l6

def s50T:=0x2c802c802c802c8
def s50R:=[0,1,2,3]
def s50E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s50B:bOK s50T s50R s50E=true:=by decide +kernel
def s50Z:=[(43690,4,[1,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,1,3],false),(3855,4,[0,1,3],false)]
def s50C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[]),(3,[])]
def s50t:Tb:=(s50C.map (mC true s50Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
def s50C1:=t16 s50t.cuts
def s50K1:=t16 (s50t.kws.map mK)
def s50P:=[[0,3,2,5,1,4,6,7]]
def s50d3:=mD WD WP 10 15 [0xfcd0125b5f05035]
def s50x3:=t16 s50d3
def s50d4:=mD WD WP 20 26 [0xc713250132c65b501325f05b4]
def s50x4:=t16 s50d4
def s50d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s50L:Lw true s50R s50T 6:=by
  have z:∀ s∈s50Z,SP true s50R s50T s:=zS 1 s50B s10B s10L (zE 0 3 s50B s19B s19L (zE 1 2 s50B s3B s3L (zS 0 s50B s1B s1L (zN))))
  have tp:TP true s50R s50T s50t:=mTP2 z
  have c:=mDC2 s50B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [8,64,128,512] [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768] s50C1 s50K1
  have l3:=lSF2 s50d3 0 [] (dH s50P 0 0 []) c (LN0 true s50T 2)
  have n3:2=s50d3.length:=by decide +kernel
  have l4:=lSF2 s50d4 2 s50x3 (dH s50P 10 10 [17737721139]) c l3 n3
  have n4:4=s50d4.length:=by decide +kernel
  have l5:=lSF2 s50d5 4 s50x4 (dH s50P 15 18 [0xe510e2112253671e1]) c l4 n4
  exact lSr2 s50B l5

def s51T:=0x28ec28ec28ec28ec
def s51R:=[0,1,2,3]
def s51E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s51B:bOK s51T s51R s51E=true:=by decide +kernel
def s51Z:=[(43690,4,[1,2,3],false),(61455,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false),(65280,4,[0,1,2],false)]
def s51C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(3,[]),(4,[])]
def s51t:Tb:=(s51C.map (mC true s51Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
def s51C1:=t16 s51t.cuts
def s51K1:=t16 (s51t.kws.map mK)
def s51P:=[[0,2,1,4,5,6,3,7,8]]
def s51d3:=mD WD WP 5 9 [67932853029]
def s51x3:=t16 s51d3
def s51d4:=mD WD WP 14 19 [0xd71325f110b10c7135]
def s51x4:=t16 s51d4
def s51d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s51L:Lw true s51R s51T 6:=by
  have z:∀ s∈s51Z,SP true s51R s51T s:=zS 1 s51B s0B s0L (zE 2 3 s51B s3B s3L (zE 1 3 s51B s1B s1L (zS 4 s51B s2B s2L (zS 8 s51B s1B s1L (zN)))))
  have tp:TP true s51R s51T s51t:=mTP2 z
  have c:=mDC2 s51B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,2048,8192] [1,2,16,256,512,1024,4096,16384,32768] s51C1 s51K1
  have l3:=lSF2 s51d3 0 [] (dH s51P 0 0 []) c (LN0 true s51T 2)
  have n3:1=s51d3.length:=by decide +kernel
  have l4:=lSF2 s51d4 1 s51x3 (dH s51P 8 8 [86074897]) c l3 n3
  have n4:3=s51d4.length:=by decide +kernel
  have l5:=lSF2 s51d5 3 s51x4 (dH s51P 15 17 [0xeb53374841e04322]) c l4 n4
  exact lSr2 s51B l5

def s52T:=0x23e023e023e023e
def s52R:=[0,1,2,3]
def s52E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s52B:bOK s52T s52R s52E=true:=by decide +kernel
def s52Z:=[(43690,4,[1,2,3],true),(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(255,4,[0,1,2],false),(3855,3,[0,1,3],false)]
def s52C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s52t:Tb:=(s52C.map (mC true s52Z),[],[[]],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
def s52C1:=t16 s52t.cuts
def s52K1:=t16 (s52t.kws.map mK)
def s52P:=[[0,3,2,1,5,4]]
def s52d3:=mD WD WP 5 7 [262013237]
def s52x3:=t16 s52d3
def s52d4:=mD WD WP 6 7 [1299237]
def s52x4:=t16 s52d4
def s52d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s52L:Lw true s52R s52T 6:=by
  have z:∀ s∈s52Z,SP true s52R s52T s:=zS 1 s52B s37B s37L (zS 0 s52B s27B s27L (zS 0 s52B s2B s2L (zS 0 s52B s7B s7L (zS 0 s52B s2B s2L (zN)))))
  have tp:TP true s52R s52T s52t:=mTP2 z
  have c:=mDC2 s52B tp 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,16,32,512] [1,64,128,256,1024,2048,4096,8192,16384,32768] s52C1 s52K1
  have l3:=lSF2 s52d3 0 [] (dH s52P 0 0 []) c (LN0 true s52T 2)
  have n3:1=s52d3.length:=by decide +kernel
  have l4:=lSF2 s52d4 1 s52x3 (dH s52P 5 5 [12820]) c l3 n3
  have n4:1=s52d4.length:=by decide +kernel
  have l5:=lSF2 s52d5 1 s52x4 (dH s52P 17 21 [0xe130e230e224252121e2]) c l4 n4
  exact lSr2 s52B l5

def s53T:=0x23ec8cc023ec8cc
def s53R:=[0,1,2,3,4]
def s53E:=[(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
theorem s53B:bOK s53T s53R s53E=true:=by decide +kernel
def s53Z:=[(2694881440,4,[1,3,4],false),(1431655765,7,[1,2,3,4],false),(252641280,3,[0,1,3],false),(16711935,6,[0,1,4,2],false),(4278255360,6,[0,1,2,4],false),(858980352,3,[0,2,3],false),(251662080,4,[0,1,4],false),(1145324612,3,[4,3,2],true),(2863311530,7,[1,2,3,4],false),(252645135,6,[0,1,4,3],false),(4294901760,6,[0,1,2,3],false)]
def s53C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,1)]),(2,[]),(3,[(0,1,2)]),(4,[(0,1,3)]),(1,[(1,0,1),(0,4,3)]),(5,[]),(6,[]),(7,[]),(3,[(2,1,3),(3,4,2)]),(1,[(0,0,3),(1,4,1)]),(8,[(0,0,3)]),(8,[(0,0,3),(3,4,3)]),(9,[]),(3,[(1,1,3)]),(10,[(1,1,2)]),(3,[]),(4,[]),(3,[(2,1,3)]),(1,[(0,0,3)]),(9,[(0,1,2)]),(10,[]),(8,[(3,0,3)]),(1,[(3,0,3)]),(3,[(3,1,2)]),(4,[(3,1,3)]),(8,[(3,1,3)]),(3,[(3,3,2)]),(8,[]),(1,[])]
def s53t:Tb:=(s53C.map (mC true s53Z),[],[[]],[2,3,6,7,11,14,15,17,18,19,20,21,25],[0,1,4,5,8,9,10,12,13,16,22,23,24,26,27,28,29,30,31])
def s53C1:=t16 s53t.cuts
def s53K1:=t16 (s53t.kws.map mK)
def s53P:=[[0,6,2,3,4,8,11,7,1,21,13,15,10,12,16,17],[34,14,30,20,31,32,18,19,33,24,25,27,5,9,22,23],[35,36,26,28,29]]
def s53d6:=mD WD WP 42 65 [0xcb13d3245013f3a7013fd1f690cb13fd1f79da0cb132501fd1f832450fd17f1a]
def s53x6:=t16 s53d6
def s53d7:=mD WD WP 20 30 [0x13d3245f1d01390cbb1da0b1f18b4]
def s53x7:=t16 s53d7
def s53d8:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s53L:Lw true s53R s53T 9:=by
  have z:∀ s∈s53Z,SP true s53R s53T s:=zS 5 s53B s10B s10L (zS 0 s53B s49B s49L (zS 16 s53B s2B s2L (zS 0 s53B s33B s33L (zS 8 s53B s50B s50L (zS 16 s53B s2B s2L (zS 8 s53B s1B s1L (zS 2 s53B s9B s9L (zS 1 s53B s38B s38L (zS 0 s53B s51B s51L (zS 16 s53B s52B s52L (zN)))))))))))
  have tp:TP true s53R s53T s53t:=mTP2 z
  have c:=mDC2 s53B tp 30 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [4,8,64,128,2048,16384,32768,131072,262144,524288,1048576,2097152,33554432] [1,2,16,32,256,512,1024,4096,8192,65536,4194304,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648] s53C1 s53K1
  have l6:=lSF2 s53d6 0 [] (dH s53P 86 105 [0x82340e4c180e0103722550e334430e7221e10e3344300c210b16b11021301e1b25110280e620e02e00e33242e20e924232e10022]) c (LN0 true s53T 5)
  have n6:7=s53d6.length:=by decide +kernel
  have l7:=lSF2 s53d7 7 s53x6 (dH s53P 261 86 [0xef90a0e370b6775b75b050ea3b30e14b40e0b90e0b000b67b670e770e340e030e0b00e0ba0ef50a0171bb1e10e2a0e1bb117186066b18bc81016b11b166b1bc,0x63443b11161b0b017bd010b87334e1331b591b71b8344319b01b01b53443b81193434581050181b0b057105017531454131b5615515b2c35c4b25b25b2511b21,0x51515151b51b019b0bebfbfbe911991190e8c50e0c60e340e030070e5c70eaa0e1c077c092290a0e7a9227]) c l6 n6
  have n7:5=s53d7.length:=by decide +kernel
  have l8:=lSF2 s53d8 5 s53x7 (dH s53P 42 59 [0x868686c88c9686868686ab7b9ab3b4b4b3ba99bdab4ab3a9ab5b3b4b3b4]) c l7 n7
  exact lSr2 s53B l8

def s54T:=0x1afc1afc1afc1afc
def s54R:=[0,1,2,3]
def s54E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s54B:bOK s54T s54R s54E=true:=by decide +kernel
def s54Z:=[(13107,4,[2,0,3],false),(21845,3,[2,1,3],false),(3855,3,[0,1,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,2,1],false),(61455,4,[1,0,2],false)]
def s54C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[]),(2,[]),(3,[(1,0,1)]),(3,[(1,2,0)]),(4,[]),(4,[(3,1,2)]),(3,[]),(0,[]),(5,[]),(6,[])]
def s54t:Tb:=(s54C.map (mC true s54Z),[],[[]],[2,3,4,5,6,7,9,11,12],[0,1,8,10,13,14,15])
def s54C1:=t16 s54t.cuts
def s54K1:=t16 (s54t.kws.map mK)
def s54P:=[[2,0,6,3,8,4,1,9,7,5,12,14,15,13,17,20],[21,10,16,18,19,22,30,31,32,33,34,35,36,39,11,23],[24,25,26,27,28,29,37,38,40,41,42,43]]
def s54d3:=mD WD WP 20 42 [0xf413fa325f0afd174f4135f0a13f285f0a1fd12235]
def s54x3:=t16 s54d3
def s54d4:=mD WD WP 143 106 [0x13f3e2501fd1803901fd0eba0b1fd1f901b1f1001d3901fc939013f9f9f0201d39f02f1101901f41390b1013fa3af0a1f4139f0ab1f49f0ab1f0a13fa3af71f,0xa139f0a13d39f11f0a139d413d39f11d4139f0503d3901f0ead901a013f28901fd12239d9f11019013f9a9013fd123901f86390b1]
def s54x4:=t16 s54d4
def s54d5:=mD WD WP 36 60 [0xc301325f10b4f02b4f0ab4f0ab1d4b4013d3af110139f05b401f0ead901a]
def s54x5:=t16 s54d5
def s54d6:=mD WD WP 5 5 [4901]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s54L:Lw true s54R s54T 7:=by
  have z:∀ s∈s54Z,SP true s54R s54T s:=zS 0 s54B s26B s26L (zS 0 s54B s2B s2L (zS 0 s54B s9B s9L (zS 1 s54B s7B s7L (zS 8 s54B s10B s10L (zE 1 3 s54B s3B s3L (zE 2 3 s54B s10B s10L (zN)))))))
  have tp:TP true s54R s54T s54t:=mTP2 z
  have c:=mDC2 s54B tp 12 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,32,64,128,512,2048,4096] [1,2,256,1024,8192,16384,32768] s54C1 s54K1
  have l3:=lSF2 s54d3 0 [] (dH s54P 1 1 [1]) c (LN0 true s54T 2)
  have n3:4=s54d3.length:=by decide +kernel
  have l4:=lSF2 s54d4 4 s54x3 (dH s54P 54 62 [0x60300560160151e10190099101e4a009b21101e106a01b022b1131b0b18188]) c l3 n3
  have n4:32=s54d4.length:=by decide +kernel
  have l5:=lSF2 s54d5 32 s54x4 (dH s54P 249 47 [0x11050a03020b2100140040010b0b1001703020b7030e04b33001b80105020b940e1304b4b50010bac400170c50305140104040200241e0c6c701c80c90ca2421,0xbb1bc112112e2645654542426bd6be6262e255b3b40505bbbd1313e07bf11c0c1cb22b605303711323cc3b5bcbe1313883c20550223cdb631122bf7121205032,0x21ce13c03e12323305501c3cfd0b6c317223322c1c23232]) c l4 n4
  have n5:11=s54d5.length:=by decide +kernel
  have l6:=lSF2 s54d6 11 s54x5 (dH s54P 26 36 [0x74a4b24b04b1b7224b37b87b9722b4b522ba]) c l5 n5
  exact lSr2 s54B l6

def s55T:=0x178a178a178a178a
def s55R:=[0,1,2,3]
def s55E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s55B:bOK s55T s55R s55E=true:=by decide +kernel
def s55Z:=[(52428,4,[0,2,3],false),(43690,3,[3,2,1],true),(61680,5,[0,1,3],false),(13107,3,[3,0,2],false),(3855,4,[0,3,1],false),(65280,4,[0,1,2],true)]
def s55C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(4,[]),(5,[])]
def s55t:Tb:=(s55C.map (mC true s55Z),[],[[]],[1,3,7,8,9,10,12],[0,2,4,5,6,11,13,14,15])
def s55C1:=t16 s55t.cuts
def s55K1:=t16 (s55t.kws.map mK)
def s55P:=[[0,1,2,3,5,4,6,8,7,9,10]]
def s55d3:=mD WD WP 5 8 [4094509365]
def s55x3:=t16 s55d3
def s55d4:=mD WD WP 21 32 [0xf0d013250fd17bb1d40c7135f4001325]
def s55x4:=t16 s55d4
def s55d5:=mD WD WP 15 25 [0xb301325c2b4f0ab4d4b40c7b1]
def s55x5:=t16 s55d5
def s55d6:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s55L:Lw true s55R s55T 7:=by
  have z:∀ s∈s55Z,SP true s55R s55T s:=zS 2 s55B s10B s10L (zS 1 s55B s9B s9L (zS 4 s55B s19B s19L (zS 0 s55B s2B s2L (zS 0 s55B s0B s0L (zS 8 s55B s37B s37L (zN))))))
  have tp:TP true s55R s55T s55t:=mTP2 z
  have c:=mDC2 s55B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,8,128,256,512,1024,4096] [1,4,16,32,64,2048,8192,16384,32768] s55C1 s55K1
  have l3:=lSF2 s55d3 0 [] (dH s55P 0 0 []) c (LN0 true s55T 2)
  have n3:1=s55d3.length:=by decide +kernel
  have l4:=lSF2 s55d4 1 s55x3 (dH s55P 4 4 [1542]) c l3 n3
  have n4:4=s55d4.length:=by decide +kernel
  have l5:=lSF2 s55d5 4 s55x4 (dH s55P 85 93 [0x102e232534360e012030e0101215141810e044300352251e0441e10031215141e0474319130473032250030e030]) c l4 n4
  have n5:5=s55d5.length:=by decide +kernel
  have l6:=lSF2 s55d6 5 s55x5 (dH s55P 24 24 [0x6008522574495020a0405252]) c l5 n5
  exact lSr2 s55B l6

def s56T:=0x1af01af01af01af0
def s56R:=[0,1,2,3]
def s56E:=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s56B:bOK s56T s56R s56E=true:=by decide +kernel
def s56Z:=[(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(65280,4,[0,1,2],false)]
def s56C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(0,3,2)]),(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)])]
def s56t:Tb:=(s56C.map (mC true s56Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
def s56C1:=t16 s56t.cuts
def s56K1:=t16 (s56t.kws.map mK)
def s56P:=[[1,4,2,6,0,3,5,7,8,9]]
def s56d3:=mD WD WP 5 9 [335353797]
def s56x3:=t16 s56d3
def s56d4:=mD WD WP 18 25 [0xf1001325013b09f020139b6b4]
def s56x4:=t16 s56d4
def s56d5:=mD WD WP 5 5 [4901]
set_option maxHeartbeats 0 in
theorem s56L:Lw true s56R s56T 6:=by
  have z:∀ s∈s56Z,SP true s56R s56T s:=zS 2 s56B s3B s3L (zS 0 s56B s26B s26L (zS 8 s56B s10B s10L (zN)))
  have tp:TP true s56R s56T s56t:=mTP2 z
  have c:=mDC2 s56B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,64,128,512,2048,4096] [1,2,4,8,256,1024,8192,16384,32768] s56C1 s56K1
  have l3:=lSF2 s56d3 0 [] (dH s56P 1 1 [4]) c (LN0 true s56T 2)
  have n3:1=s56d3.length:=by decide +kernel
  have l4:=lSF2 s56d4 1 s56x3 (dH s56P 12 12 [2551261963808]) c l3 n3
  have n4:4=s56d4.length:=by decide +kernel
  have l5:=lSF2 s56d5 4 s56x4 (dH s56P 18 23 [0xe2237891e3020e220e11e1]) c l4 n4
  exact lSr2 s56B l5

def s57T:=0x35fa0ec035fa0ec
def s57R:=[0,1,2,3,4]
def s57E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem s57B:bOK s57T s57R s57E=true:=by decide +kernel
def s57Z:=[(2857740885,7,[2,1,4,0],false),(168430090,3,[4,1,3],false),(15728880,4,[1,0,4],false),(808464432,4,[0,3,4],false),(3284386755,6,[0,3,4,1],false),(2576980377,7,[0,2,3,4],false),(2863311530,6,[1,3,2,4],false),(2852170240,4,[2,1,4],false),(858993459,6,[0,3,4,2],false)]
def s57C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,3,0),(1,4,2)]),(1,[]),(2,[]),(3,[]),(4,[(0,0,3)]),(5,[(0,0,1)]),(6,[]),(0,[(0,3,0)]),(4,[]),(7,[]),(8,[])]
def s57t:Tb:=(s57C.map (mC true s57Z),[],[[]],[2,3,5,6,7,13,15,16,17,18,19,20,22,24,25],[0,1,4,8,9,10,11,12,14,21,23,26,27,28,29,30,31])
def s57C1:=t16 s57t.cuts
def s57K1:=t16 (s57t.kws.map mK)
def s57P:=[[1,2,3,6,13,9,0,5,11,12,10,4,7,8]]
def s57d5:=mD WD WP 18 34 [0xf101324fd1fa5fd1fbf1013245f101f0b9]
def s57x5:=t16 s57d5
def s57d6:=mD WD WP 14 21 [0xf101324501f0bb1f3001a]
def s57x6:=t16 s57d6
def s57d7:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s57L:Lw true s57R s57T 8:=by
  have z:∀ s∈s57Z,SP true s57R s57T s:=zE 0 3 s57B s54B s54L (zS 1 s57B s2B s2L (zS 4 s57B s7B s7L (zS 4 s57B s10B s10L (zE 1 2 s57B s21B s21L (zE 0 1 s57B s55B s55L (zS 1 s57B s15B s15L (zS 9 s57B s10B s10L (zS 0 s57B s56B s56L (zN)))))))))
  have tp:TP true s57R s57T s57t:=mTP2 z
  have c:=mDC2 s57B tp 11 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,32,64,128,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432] [1,2,16,256,512,1024,2048,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648] s57C1 s57K1
  have l5:=lSF2 s57d5 0 [] (dH s57P 19 21 [0x6001010e620b000220101]) c (LN0 true s57T 4)
  have n5:3=s57d5.length:=by decide +kernel
  have l6:=lSF2 s57d6 3 s57x5 (dH s57P 82 94 [0x2702203101b1611080901e0021e12e101101104101e30e340e020b22020220e010101010e42020e01010100220e01]) c l5 n5
  have n6:3=s57d6.length:=by decide +kernel
  have l7:=lSF2 s57d7 3 s57x6 (dH s57P 38 40 [0x237238113313313e1211215212a2a1e191411515]) c l6 n6
  exact lSr2 s57B l7

def s58T:=0x2eff0c002eff0c
def s58R:=[0,1,2,3,4]
def s58E:=[(0,16,17),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
theorem s58B:bOK s58T s58R s58E=true:=by decide +kernel
def s58Z:=[(2863311530,6,[1,2,3,4],false)]
def s58C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s58t:Tb:=(s58C.map (mC true s58Z),[],[[]],[2,3,8,9,10,11,12,13,14,15,17,18,19,21],[0,1,4,5,6,7,16,20,22,23,24,25,26,27,28,29,30,31])
def s58C1:=t16 s58t.cuts
def s58K1:=t16 (s58t.kws.map mK)
def s58P:=[[0]]
def s58d6:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s58L:Lw true s58R s58T 7:=by
  have z:∀ s∈s58Z,SP true s58R s58T s:=zS 1 s58B s15B s15L (zN)
  have tp:TP true s58R s58T s58t:=mTP2 z
  have c:=mDC2 s58B tp 1 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152] [1,2,16,32,64,128,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s58C1 s58K1
  have l6:=lSF2 s58d6 0 [] (dH s58P 2 5 [61218]) c (LN0 true s58T 5)
  exact lSr2 s58B l6

def s59T:=0x8faf80008faf8
def s59R:=[0,1,2,3,4]
def s59E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
theorem s59B:bOK s59T s59R s59E=true:=by decide +kernel
def s59Z:=[(168430090,3,[1,3,4],false),(11141290,3,[1,2,4],false)]
def s59C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s59t:Tb:=(s59C.map (mC true s59Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19],[0,1,2,8,10,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s59C1:=t16 s59t.cuts
def s59K1:=t16 (s59t.kws.map mK)
def s59P:=[[0,1]]
def s59d5:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s59L:Lw true s59R s59T 6:=by
  have z:∀ s∈s59Z,SP true s59R s59T s:=zS 1 s59B s2B s2L (zS 1 s59B s2B s2L (zN))
  have tp:TP true s59R s59T s59t:=mTP2 z
  have c:=mDC2 s59B tp 2 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,16,32,64,128,512,2048,4096,8192,16384,32768,524288] [1,2,4,256,1024,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s59C1 s59K1
  have l5:=lSF2 s59d5 0 [] (dH s59P 6 7 [15012096]) c (LN0 true s59T 4)
  exact lSr2 s59B l5

def s60T:=0xafcf8000afcf8
def s60R:=[0,1,2,3,4]
def s60E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s60B:bOK s60T s60R s60E=true:=by decide +kernel
def s60Z:=[(252645135,5,[0,1,3,4],false),(572662306,4,[2,3,4],false),(11141290,4,[1,2,4],false),(202116108,3,[0,3,4],false)]
def s60C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,3)]),(1,[]),(2,[(1,0,2)]),(3,[]),(0,[]),(2,[])]
def s60t:Tb:=(s60C.map (mC true s60Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19],[0,1,2,8,9,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s60C1:=t16 s60t.cuts
def s60K1:=t16 (s60t.kws.map mK)
def s60P:=[[1,0,4,2,5,3,6]]
def s60d5:=mD WD WP 6 7 [3296533]
def s60x5:=t16 s60d5
def s60d6:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s60L:Lw true s60R s60T 7:=by
  have z:∀ s∈s60Z,SP true s60R s60T s:=zS 0 s60B s17B s17L (zS 1 s60B s10B s10L (zS 1 s60B s7B s7L (zS 2 s60B s2B s2L (zN))))
  have tp:TP true s60R s60T s60t:=mTP2 z
  have c:=mDC2 s60B tp 6 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288] [1,2,4,256,512,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s60C1 s60K1
  have l5:=lSF2 s60d5 0 [] (dH s60P 12 13 [299294827558144]) c (LN0 true s60T 4)
  have n5:1=s60d5.length:=by decide +kernel
  have l6:=lSF2 s60d6 1 s60x5 (dH s60P 37 43 [0xe110e0210e140e21020010e360e012213212123434]) c l5 n5
  exact lSr2 s60B l6

def s61T:=0xa33fa000a33fa
def s61R:=[0,1,2,3,4]
def s61E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem s61B:bOK s61T s61R s61E=true:=by decide +kernel
def s61Z:=[(50529027,3,[0,3,4],false),(3342387,3,[0,2,4],false),(21845,3,[2,3,1],false)]
def s61C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s61t:Tb:=(s61C.map (mC true s61Z),[],[[]],[1,3,4,5,6,7,8,9,12,13,17,19],[0,2,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s61C1:=t16 s61t.cuts
def s61K1:=t16 (s61t.kws.map mK)
def s61P:=[[0,1,2]]
def s61d5:=mD WD WP 6 6 [78405]
set_option maxHeartbeats 0 in
theorem s61L:Lw true s61R s61T 6:=by
  have z:∀ s∈s61Z,SP true s61R s61T s:=zS 0 s61B s2B s2L (zS 0 s61B s2B s2L (zS 0 s61B s2B s2L (zN)))
  have tp:TP true s61R s61T s61t:=mTP2 z
  have c:=mDC2 s61B tp 3 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [2,8,16,32,64,128,256,512,4096,8192,131072,524288] [1,4,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s61C1 s61K1
  have l5:=lSF2 s61d5 0 [] (dH s61P 10 10 [285286416]) c (LN0 true s61T 4)
  exact lSr2 s61B l5

def s62T:=0x2ee0ea002ee0ea
def s62R:=[0,1,2,3,4]
def s62E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
theorem s62B:bOK s62T s62R s62E=true:=by decide +kernel
def s62Z:=[(16711935,6,[0,1,2,4],false),(1145324612,4,[2,3,4],false),(16711680,3,[0,1,2],false),(2779096485,6,[0,1,3,4],false),(2290649224,3,[4,3,2],true),(65535,4,[2,0,1,3],false),(15728880,3,[0,1,4],false)]
def s62C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(0,1,3)]),(1,[(3,1,2)]),(2,[]),(0,[(0,1,2),(1,0,4)]),(1,[(1,0,1)]),(3,[(0,1,3)]),(0,[(2,1,2)]),(1,[]),(0,[(0,1,3),(1,0,4)]),(4,[]),(5,[]),(6,[]),(3,[]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[])]
def s62t:Tb:=(s62C.map (mC true s62Z),[],[[]],[1,3,5,6,7,13,14,15,17,18,19,21],[0,2,4,8,9,10,11,12,16,20,22,23,24,25,26,27,28,29,30,31])
def s62C1:=t16 s62t.cuts
def s62K1:=t16 (s62t.kws.map mK)
def s62P:=[[2,1,7,0,10,6,11,9,18,5,17,20,23,24,19,4],[21,22,25,26,12,14,27,28,30,32,16,3,8,13,29,15],[31,33,34,35,36,37,38]]
def s62d3:=mD WD WP 5 10 [0xf30d7f3125]
def s62x3:=t16 s62d3
def s62d4:=mD WD WP 49 89 [0xf8701f0b351f5b3f484501f484f095f3001f4845d7f31329f300d7cb25f301f3139fa4fd1fc3245fd1fdfa4b1]
def s62x4:=t16 s62d4
def s62d5:=mD WD WP 116 53 [0x1f0b32cf5f8701345f30f0001325d71f5b32450d713f4870b10d7cb3290d7124f095f300d71245f30f1d0a1f3139fd1fe01b1f300cb132501fd1ff3245c001f,0xb325fa50132450fa4b10fa4a0fd2001b1013fd20170fd17f1329]
def s62x5:=t16 s62d5
def s62d6:=mD WD WP 53 75 [0x13b024501324cf5f000132450d7b1f1d0b10cbb1c00b101f0ba01324f095f30013245f18b4]
def s62x6:=t16 s62d6
def s62d7:=mD WD WP 6 6 [78405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s62L:Lw true s62R s62T 8:=by
  have z:∀ s∈s62Z,SP true s62R s62T s:=zS 0 s62B s46B s46L (zS 2 s62B s10B s10L (zS 16 s62B s2B s2L (zE 0 2 s62B s28B s28L (zS 3 s62B s9B s9L (zS 0 s62B s18B s18L (zS 4 s62B s2B s2L (zN)))))))
  have tp:TP true s62R s62T s62t:=mTP2 z
  have c:=mDC2 s62B tp 18 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [2,8,32,64,128,8192,16384,32768,131072,262144,524288,2097152] [1,4,16,256,512,1024,2048,4096,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s62C1 s62K1
  have l3:=lSF2 s62d3 0 [] (dH s62P 0 0 []) c (LN0 true s62T 2)
  have n3:1=s62d3.length:=by decide +kernel
  have l4:=lSF2 s62d4 1 s62x3 (dH s62P 4 4 [33672]) c l3 n3
  have n4:9=s62d4.length:=by decide +kernel
  have l5:=lSF2 s62d5 9 s62x4 (dH s62P 44 64 [0x811801b3c0b3b43b4e03b0b59b60b1b0113b5b15b62c17214b23b2b171b7b860]) c l4 n4
  have n5:21=s62d5.length:=by decide +kernel
  have l6:=lSF2 s62d6 21 s62x5 (dH s62P 292 87 [0x221219e02121e0376340072200101020210180b90063050300b311002112967b93c2731e00104b012b5b91229221165113b6bab1baba35400412612bab2233b7,0xb81221621135534004116112556bb124bc12e21100464c33c44311b2210014bd33120102060c530031e10e0110be0e017198441c614be003bf43446004bf4101,0x7b76c70c8101020060e0403030e01701011c904300ca00350e0b0b8bbbd0e260e01771411cb0036434e0060]) c l5 n5
  have n6:11=s62d6.length:=by decide +kernel
  have l7:=lSF2 s62d7 11 s62x6 (dH s62P 37 49 [0x2e282b95a252b32b0b52b6252a5b12b225aa5b7b8bbbc5a5a]) c l6 n6
  exact lSr2 s62B l7

def rT:=0x327277720040ffc8
def rR:=[0,1,2,3,4,5]
def rE:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,3,19),(5,1,33)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0xffff00000000ffff,9,[2,0,3,1,4],false),(0xffffffff00000000,7,[2,3,4,0,1],false),(0xa000a000a000a,4,[5,4,1],false),(0xa000a000a000a000,3,[1,4,5],true),(0x5050000050500000,3,[5,1,3],false),(0xaa55aa55aa55aa55,8,[2,5,4,0,1],false),(0xf000f0000000000,3,[1,4,0],true),(0x4444444400000000,3,[2,3,4],false),(0xa0a00000a0a0,4,[3,1,5],false),(1347440720,3,[1,3,4],false),(0x5050505050505050,5,[5,1,3,4],false),(0xaaaa5555aaaa5555,7,[5,3,2,1,0],false),(0xf0f0f0f00f0f0f0f,8,[2,3,0,4,1],false),(0xf0000000f00000,3,[5,1,0],false),(0xff000000ff,6,[2,0,1,5],false),(0xc0c00000c0c,3,[3,0,5],false),(0xff000000ff0000,5,[2,5,0,1],false),(0xa0a00000a0a,4,[3,1,5],false),(0xcc33cc33cc33cc33,7,[2,5,0,4,1],false),(0xc0c0c0c0c0c0c0c0,4,[0,4,3,5],true),(13369548,3,[2,0,4],false),(1145324612,3,[2,3,4],false),(0xff00000000,3,[2,0,1],false),(0xff000000000000,3,[2,0,1],false),(0xa000a000a000a0,4,[5,4,1],false),(0xf0f0f0f0f0f0f0f0,8,[5,3,0,4,1],false),(0xff00ff00ff00ff00,6,[1,4,0,2,5],true),(0xf0f00f0ff0f00f0f,9,[3,5,2,0,1],false),(0x9999999999999999,6,[2,3,5,4,0],false),(876173328588,3,[2,0,5],false),(0xff00ff0000ff00ff,9,[2,3,0,4,1],false),(0xc3c3c3c3c3c3c3c3,8,[5,3,0,4,1],false),(0xaaaaaaaa55555555,7,[2,3,4,0,1],false),(4294967295,6,[1,2,3,0,4],false),(0xcccc3333cccc3333,7,[2,5,3,0,1],false),(0xf0f00000f0f,6,[3,0,1,5],false),(0xf0f00000000,3,[3,0,1],false),(0xcccccccccccccccc,6,[2,5,3,0,4],false),(0xf00ff00ff00ff00f,8,[2,0,5,4,1],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0),(1,1,2),(0,3,6),(1,3,4),(0,5,8)]),(1,[(1,3,0),(0,1,2),(1,3,6)]),(2,[]),(3,[]),(2,[(2,2,1)]),(4,[]),(5,[(1,3,0),(0,4,3)]),(0,[(0,1,3),(1,5,2),(1,5,4),(1,1,0)]),(6,[]),(7,[]),(8,[(1,1,0)]),(5,[(1,3,0),(2,3,2)]),(9,[]),(10,[(0,2,3)]),(0,[(1,1,0),(1,1,2),(0,3,6),(1,3,4)]),(0,[(1,1,0),(1,1,2),(1,3,4),(0,5,7)]),(11,[(1,4,2),(3,3,0)]),(0,[(1,1,0),(3,1,4),(1,3,4),(0,5,7)]),(0,[(1,1,0),(1,3,4),(0,5,6),(3,1,7)]),(12,[(0,2,4)]),(13,[]),(14,[(0,1,2),(1,1,0)]),(8,[]),(15,[]),(5,[(0,3,4),(2,3,2)]),(16,[]),(17,[(1,1,0)]),(18,[(2,4,3)]),(1,[(1,3,2),(0,4,5)]),(19,[]),(0,[(0,1,3),(1,1,0),(1,3,4),(3,5,7)]),(0,[(0,1,3),(1,1,0),(1,3,4),(0,6,7)]),(20,[]),(0,[(3,1,3),(1,1,0),(1,3,4),(0,6,7)]),(2,[(1,1,0)]),(0,[(1,1,0),(1,1,2),(0,3,6)]),(0,[(1,1,0),(1,1,2),(1,3,4)]),(0,[(1,1,0),(1,1,2),(3,3,4)]),(11,[(1,4,2)]),(21,[]),(0,[(1,1,0),(3,1,4),(1,3,4)]),(0,[(1,1,0),(2,3,2),(3,3,4)]),(0,[(1,1,0),(1,3,4),(0,5,6)]),(10,[(1,1,0)]),(12,[(2,4,1),(3,4,0)]),(1,[(1,3,0),(0,1,2)]),(1,[(1,3,0),(2,1,2)]),(10,[]),(0,[(3,1,0),(2,3,2),(3,3,4)]),(0,[(1,1,2),(3,3,4),(2,5,4)]),(0,[(1,1,2),(0,3,5),(1,3,4)]),(1,[(0,1,2),(1,3,5)]),(0,[(1,1,2),(1,3,4),(2,5,4)]),(11,[(3,3,0)]),(22,[]),(16,[(3,3,1)]),(0,[(1,1,4),(0,3,5),(1,3,4)]),(17,[]),(12,[(0,2,0),(1,5,3)]),(16,[(1,3,1)]),(0,[(3,1,4),(1,3,4)]),(23,[]),(1,[(2,1,2),(1,5,3)]),(1,[]),(24,[]),(14,[(0,1,2),(1,4,0)]),(25,[(0,2,4),(2,4,1)]),(14,[(0,1,2),(3,4,0)]),(5,[]),(14,[(0,1,2)]),(18,[]),(5,[(0,3,4)]),(5,[(0,3,2)]),(5,[(2,3,2)]),(5,[(3,3,1)]),(26,[]),(14,[(0,2,3)]),(27,[(0,3,4),(1,5,0)]),(0,[(0,1,3),(1,5,2)]),(0,[(0,1,3),(1,5,2),(0,6,4)]),(14,[(3,1,0)]),(0,[(0,1,3),(1,5,4)]),(5,[(0,4,2)]),(28,[]),(29,[]),(5,[(1,3,0)]),(0,[(0,1,3),(1,1,0)]),(25,[(0,2,4),(2,4,0)]),(30,[(0,2,4),(1,2,0)]),(25,[(0,2,4),(1,1,0)]),(31,[(2,4,1)]),(32,[]),(25,[(1,4,1),(2,5,3)]),(25,[(2,4,1),(0,4,0)]),(25,[(2,4,1),(3,4,0)]),(12,[(3,2,4)]),(1,[(1,3,0)]),(1,[(3,3,0)]),(32,[(1,3,0)]),(14,[(3,1,2),(3,4,3)]),(30,[(3,2,4),(1,2,0)]),(0,[(3,1,3),(1,1,0)]),(25,[(3,2,4),(0,4,0)]),(25,[(3,2,4),(2,4,0)]),(14,[(3,1,2),(1,1,0)]),(1,[(1,3,1)]),(17,[(1,2,0)]),(1,[(3,3,1)]),(1,[(1,3,2)]),(1,[(3,3,2)]),(33,[]),(0,[(1,1,0),(1,1,2)]),(14,[(1,1,0)]),(0,[(1,1,0),(2,3,2)]),(0,[(1,1,0),(1,3,4)]),(0,[(1,1,0),(3,3,4)]),(12,[(2,4,1)]),(12,[(3,4,0)]),(18,[(1,2,0)]),(25,[(1,4,1),(0,4,0)]),(30,[(1,2,0),(1,1,3)]),(34,[(1,3,0)]),(25,[(1,4,0)]),(30,[(1,2,0),(2,1,3)]),(25,[(3,4,0),(1,3,0)]),(25,[(1,1,0),(0,4,5)]),(25,[(1,3,0),(0,4,5)]),(35,[(0,2,3)]),(0,[(3,1,0)]),(0,[(3,1,0),(2,3,2)]),(0,[(3,1,0),(1,3,4)]),(0,[(3,1,0),(3,3,4)]),(36,[]),(18,[(3,2,0)]),(30,[(3,2,0),(2,1,3)]),(16,[(3,2,0)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,1,2),(3,3,4)]),(11,[]),(5,[(3,1,3)]),(30,[(1,2,3),(0,4,5)]),(0,[(0,3,4)]),(1,[(2,1,2)]),(30,[(2,2,3),(2,1,3)]),(8,[(1,2,0)]),(14,[(0,1,3),(1,4,0)]),(12,[(0,2,0)]),(35,[(0,1,3),(3,4,0)]),(14,[(0,1,3)]),(0,[(0,3,0),(1,3,4)]),(0,[(0,3,0),(3,3,4)]),(30,[(3,4,0),(1,5,2)]),(0,[(3,3,0),(1,5,1)]),(30,[(0,4,1),(3,5,0)]),(0,[(1,3,2),(3,3,4)]),(0,[(2,3,2),(3,3,4)]),(0,[(0,3,4),(1,3,4)]),(0,[(1,1,2),(0,1,4)]),(0,[(0,3,4),(3,3,4)]),(30,[(1,4,3),(3,2,5)]),(0,[(3,3,4),(1,5,2)]),(0,[(1,3,4),(2,0,2)]),(0,[(1,3,4),(0,0,4)]),(0,[(3,3,4),(2,0,2)]),(0,[(3,3,4),(0,0,4)]),(27,[(2,3,1),(3,5,4)]),(37,[]),(27,[(2,3,1),(3,4,1)]),(14,[(3,1,3),(3,4,2)]),(27,[(1,4,1),(0,3,5)]),(1,[(0,1,2)]),(25,[(0,2,4)]),(35,[]),(25,[(3,2,4)]),(30,[(0,2,4),(3,5,0)]),(14,[]),(30,[(0,2,4),(1,5,1)]),(27,[(0,3,4),(3,5,1)]),(31,[]),(25,[(1,4,1)]),(25,[(2,4,1)]),(0,[(0,1,3)]),(25,[(1,4,3)]),(25,[(2,4,3)]),(25,[(0,4,0)]),(25,[(2,4,0)]),(30,[(0,2,4)]),(25,[(3,4,0)]),(25,[(1,1,3)]),(27,[(0,3,4)]),(25,[(1,1,0)]),(25,[(1,3,0)]),(30,[(1,2,4)]),(0,[(1,1,3)]),(30,[(2,2,4),(3,5,0)]),(30,[(2,2,4),(1,5,1)]),(0,[(2,1,3),(1,5,4)]),(27,[(2,3,4),(3,5,1)]),(0,[(2,1,3)]),(27,[(2,3,4)]),(30,[(3,2,4)]),(0,[(3,1,3)]),(14,[(3,1,2)]),(30,[(1,2,0)]),(38,[]),(0,[(1,1,0)]),(12,[]),(30,[(1,2,0),(2,4,3)]),(30,[(3,2,0)]),(35,[(2,2,0)]),(30,[(3,2,0),(2,4,3)]),(0,[(1,1,2)]),(30,[(2,4,3)]),(30,[(1,4,1)]),(30,[(3,2,1)]),(30,[(1,2,3)]),(0,[(1,3,4)]),(0,[(1,2,4)]),(0,[(3,3,4)]),(27,[(1,4,0)]),(27,[(2,4,0)]),(27,[(0,4,1)]),(27,[(1,4,1)]),(27,[(2,4,1)]),(27,[(3,4,1)]),(30,[(2,2,3)]),(27,[(1,0,1)]),(30,[(3,2,3)]),(0,[(3,1,4)]),(27,[(0,3,1),(3,5,4)]),(30,[(0,4,0)]),(0,[(0,3,0)]),(30,[(3,4,0)]),(0,[(3,3,0)]),(30,[(0,4,1)]),(0,[(1,3,2)]),(0,[(2,3,2)]),(30,[(3,4,1)]),(30,[(0,4,3)]),(30,[(1,4,3)]),(30,[(3,4,3)]),(27,[(0,3,1),(1,4,1)]),(27,[(0,3,1),(3,4,1)]),(30,[(0,0,1)]),(0,[(2,0,2)]),(30,[(0,0,3)]),(0,[(0,0,4)]),(30,[(0,1,3)]),(27,[(0,3,1)]),(30,[(2,1,3)]),(30,[(2,2,1)]),(0,[(2,1,4)]),(27,[(2,3,1)]),(14,[(3,1,3)]),(30,[(3,4,0),(3,5,2)]),(30,[(2,4,1)]),(30,[(1,3,1)]),(34,[]),(25,[(1,4,3),(2,5,0)]),(0,[(2,3,4)]),(25,[(3,1,0)]),(25,[(3,3,0)]),(27,[(1,0,1),(0,4,5)]),(25,[]),(30,[(2,2,4)]),(30,[(0,2,0)]),(30,[(1,2,1)]),(30,[]),(0,[(2,1,2)]),(0,[(1,1,4)]),(0,[]),(27,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,22,33,36,37,38,40,41,42,44,45,46,49,52,53,54,57,60,61],[0,1,2,4,5,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,34,35,39,43,47,48,50,51,55,56,58,59,62,63])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[2,9,5,8,3,22,32,47,12,23,10,25,63,20,173,4],[75,110,176,21,57,69,167,54,39,122,61,13,76,29,84,64],[70,68,96,127,97,55,128,264,112,80,19,185,28,27,87,188],[186,172,181,43,184,6,180,92,34,59,94,183,83,132,93,174],[187,189,280,66,149,60,276,26,106,417,86,105,191,277,279,74],[107,273,274,275,282,314,340,90,109,802,278,302,91,762,799,268],[292,351,88,514,851,192,271,1,281,283,286,306,402,407,715,284],[288,290,301,303,322,382,396,73,410,412,494,702,714,139,761,206],[209,285,287,295,297,300,304,305,307,308,312,315,316,319,320,330],[349,352,353,356,361,368,370,372,384,72,419,489,587,599,712,713],[798,204,1090,1598,1631,289,291,293,296,298,299,309,310,313,321,323],[324,325,326,327,331,333,334,339,344,346,354,357,360,362,369,373],[387,390,391,392,393,394,71,413,436,445,446,460,470,502,503,504],[518,601,659,125,126,670,701,788,796,823,854,143,865,866,870,294],[317,328,329,332,38,335,336,338,345,347,355,363,364,367,371,374],[376,380,381,383,385,388,389,395,420,437,441,442,443,444,447,448],[450,451,452,453,455,456,459,461,462,463,466]]
def rd4:=mD WD WP 70 2 [0xcaf32b3165cab3f23acaf60b3acaf600acaf23bfacabf1fd1819f88b3249b3fd182b1b7bff07245b71f072d55f88f042465bdb5b2f0fb05f61f072465c5f23bf,25]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 374 115 [0xdb1b0be45ca0bf1f2465caf0c0bf17caf0d1b0be7dc1b02f017caf251327f32b31be47cab3c71b07cab5b3a1b0f3bbe47fa61b0ab3f231acaf17b3017cab3f73,0x137cb1b0bef267d61b0be471b0f01bef267dc1b0f01be7cadc1b09f2513f019caf25139f60b31be47cab3bf1b07b31b0befd1837caf4ab31b071b0f01f3bbe7c,0xaf33b3017f6001be47ca0bf1b07cab60bf17cab7bf1371f623be47b71f42be45b2b713f01be5cab2b7137cad2bf1365f4b13be45ca0bf1f3765f23bf1be47caf,0x330bf17caf3309ca0bf1fd1849ca0bf1fd1857caf2a013be5cafd202b1ca1fd181be65dc1b02d59f32b3246ba5bbf32b32465f3cb3b0ab3c7f07ab3cbb1c01b0,0x2f3b71b02f3b6d05b3f23246ba5bbb3f232465dfbfb0adf1b02d57b7bfb024ba5b71f072bc45b71b02d5ba5b2b71b02d55bbf60024650bff07a]
def rd5_1:=mD WD WP 368 17 [0x1f072d565ce01f07270d6f07247f00b71f07245fd2030b1fa7b7b1fd204012465f88b4f32ccb1f32f04b1b50b8fd186245b5f8802465f3cf04b0af88b20abdb,0x5b20b0d05b5b2f0fb0245bdb5f0f1b065bdb50f1990cbb8f072451b02fa8465fd187fd18802901f07fd205901f07fd20691f072f1a901fd20729f61b0246ba51,0xb02fd189465bbf61b029fd18af041a1b02fd18b9fd18c1b029b21b02f1ad05b2f0f1b0c425bdb2f0f1b07f741b0c4265bdf741b09ceb2b6b7125b6b7d624ba5b,0x2fa93bc45b7bff3724ba5fd208bf12465fd124b7bf3245c50bf1f3765f23bf1c647c5f330bf17fd209013245fd20a0bfabd0fd18d1365cef4c01325fd125f2d1,0x2465bdb2013faa5fd20b013245fd20c0d6a0f12f1524ba50f12f152dd7f130f12247f130f122dd70f123f08470f123f08dd7f1b0f12327ccf23124650fd182b1,0xf04f23b1ccfd20db1]
def rd5_2:=mD WD WP 52 95 [0xfd20ecc12465bdb5b2f0f0351fd1263f634651f642fa89fd127ccbf137f04fd1251247b2f0ff381325fd20ff8901365]
def rd5:=(rd5_0++(rd5_1++rd5_2))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 383 89 [0x13be4f755b31b0290db13be45b3db1b027c21b0be465c2f4d129ca01f2427d21f24be470bfb401f24f01be8ca01f249f251f24247caf0c0127d2f0c1be47f0c,0xbfb1f0c01f01be8caf0c019f25f0c1247c5f0c0127f0d1b0be47caf0d013be71b02be4f268dc1b02be48dc0132f018cadc01328f25132be48cab31c1328b3c7,0x1b0be48b5b3b1b3bf1b027b31b0c4be7cdb31b09b31b02f01be8b31b02f018cab31b02be7cab31b028cad2b3139f17b301be48cab30c7138b3f7313be48cab5b,0x30138013f3bbe48fa601391c13be4f2681b0ad213b10cb13be70d613be48013f01bef268dc1b0be48dc013f01be7cadc0137f2513be48b31c13f01be7cab31c1,0x37b3bf1b0be48f4ab3b1b3cbb1b31b0f019b31b0f01be8cab31b09fd18eb31b0be47d2b313f01be8cad2b3137]
def rd6_1:=mD WD WP 370 68 [0xf33b301be465cab30bf138b3013befd1838caf4ab30138b31f313be48013f01f3bbe8ca01b028cab6019f1701be47c0013c4be7ca0b81328cab20af2b013be48,0xf1cb11b0be4cf8d21b0be470bfb401b0f01be8ca01b09b6d21be47b60bfb1b601f01be8cab6019b7bf13be47b7cbb1b713be4ba5b2b713be45b713f01be465b,0x713f01be8cab7139d2bf13be47c0d2b1d213f01be8cad213be47cad213be8f2013be470bf1f37af330bf19f330aca0bf139ca0bf1381f313be47fd21001b1f2a,0x13be45ca0cb13be65013f01bed18c0013f01be8cada01370b813f017ca0b8137f2e13be4801f42afd12813ab2013f01be7cab20137ca01fd18f3813f65be47f,0xd12913afd1900b4ca013f018013f01befab7fd190013f01be8fd211b4ca013bef668]
def rd6_2:=mD WD WP 359 87 [0xca01f4e3be65ca0fd21219ca01fd1847ca01fd1859ca013befd21370f8a3be4801fd214afd215013afacb1b3f161b029b5f0db31b07f0db3f16af25f0d137f25,0x1324f267f4d1ab3cb1b029b3d61b0248fd191b3b1f8bdcb1f8c0cb324ba5fd216013245dc1b02bc465f00dc1b027dc0132d58cedc01328f251b0248b6f251af4,0xd124cf7b5f4d01247b31b02d58ceb31b027f4db3c71247b5f4db3ab5b31b09f32b319b3c7b0246ba5bbb3c7b02465b31b02f218c5b31b027b5b3b8b0247b5b2b,0x3ab5b31b04c98bdb5b31b048f2ab31b0245b3cbb0246ba5bbb3cbb02465f5eb31ab31b02f677c0b31b0c428fd1921b0248b31b0f3f9b3f2f1b09fd12a1b029b3,0x1f07af4fb31b0afd193b1b31b02f3b9b4f2bb31b029b31b0c426d05b3f4eb02465b3f1c1b1b3f1cab31f76a]
def rd6_3:=mD WD WP 378 94 [0xb3fa61b02465b3f5fb1fd194b1f77b3b4b31f6239b3b7cb324ba5fd12ab713245b3b71f429b3f4b139b3f2312465f17b30246ba5bbf17b302465f3cb3039b5fd,0x1950137c00132f3b8b31fd1962480132f3b6d05b61f1f24cf6501f1f32d58ce01f1f3280b8132fd12b8b20b1fd124013248fd197b4db1b024f755c21fd217ac5,0x1327db1fd0fb3245f780db1afd198b40dbf12ac50dbac50db13250dbfd21813245c5c21b02465c5c21b028c21b024f727b5c2b8b0248b5b2c2ac0c2b8ac0b2c,0x2ac21f079f78c21b0af79b4fd199b1c21f15f089c21f152dd7c2f1b13f087c0b2c2b73245c5b601265df1b02bc47b7bf1b027b71b02bc4ba5b2b71b02bc45b71,0xb02d565c501b0bc7f600bf1247f600a0bfb0246ba5bb0bfb024650b81b02d58ce0b81b02801f072bc4801b02d56ba5]
def rd6_4:=mD WD WP 420 18 [0xce01b026ba501b02fd12c465bb01b02d58bbce01b0280f2d1b0248b201b02d58ceb201b028f160b8b0248b2f160ac5d401b080fd12d1b0247d401f079fd12e01,0xb090d6b0246ba5bb0d6b0246501f0724cf801b024fd12f80f501b0248dff00b1f00b71b024ba5b2f00b71b0245f0001f072465b2fd19a012450fd1301b02465b,0x5b2b70b0245b701f077b50f3db02465b50dea0fd1311afd13201b0280fd1331b0247b201b024f685fd19b01b02465c8b5b20b0245f320b812465f3201246ba5b,0xbf32012465f32b2b1c50c71b08b50b8b0247ccc71af3c0b10c71f079f04c71b09b5b20af431b02f218c5f431b027c5f441b0247c5f441b028c5b501b047c5b50,0x1b08c501b027b5fad1b0247b50b8b024fae5b501fd1862465b50b8b02faf45b5f511b02465c0bdb501b08b5b20b8b0245b50b8b04c965bdb50b8b048b5cc1b02,0x7b501f079b5f041b09]
def rd6_5:=mD WD WP 371 106 [0xb5f3c0b02465b2b4b5b2f7aab5b2f04ab5b20b04c98bdb5b20b048b5b20b024d05b5fd13401b0465bdb501b06d0501b02fd19c465b5f0f1b027b50f19ab5f7b0,0xa0cbb8b024ba5cccb1b02465fd1350b10cb1f079f04cb1b09c001f07901b024fd1368f4c01b02450b81f079b81b02f1a465f2b0b8b0270f1cb10b81f769cc1b0,0xc49cdcc1b09fa701f079fa7b1fd1880b101fd219b1fd18701a01fd21aafd21b01a01f07c4901f0724c98bd01f07248cdb41b02f1a46ba5fd19d01b0246501f76,0x246ba501b024fd13765bdf4f01b048fd13801b028bb1b02f1a47bb01f7627f7a1b024f7c8f041b02f5248f04f451b027f04f53b1f041b0c49cdf041b09fd18ab,0x201901b02fd19e7b21b02f1a7f2bb20b027b201b0c42d05f8d01b02465b20f1cab201f769bdb201b02d05b2f0f1b0245f611b02465]
def rd6_6:=mD WD WP 405 20 [0x1b02f1a6d05fd19ff2b1b02465f0f1b0c4280f19b4bdf0f1b07bd0f19b10fd1a01b0248f74b1fd1a1b4fd21cb60127b60fd21d1247b6012fd21e8b6b7bf1247b,0x2b6b712bc45ceb6b71265c5b601bc70bf1fd21f247ceb60b8128b60f2d1248ceb2b60128b6f160b8248b2b6f1609c5b6d4018b60fd12d1247b6fd12e0ab6b7d6,0xab6b7124cfba5b2b6b7124cf5b60d6246ba5bbb60d62465b60124fd12f8b60f501248b60fd130ab5b2b6b70245b60fd13112465fd132b60128b2b60124f68501,0xfd139246ba5bb01fd1392465c5b60c7180fd1a2c71247b6ccb1f3cb60ac5b5b6018c0bdb4b5b2b60b8245bdb5b60b8465b2f3cb6027bdb5b2b607f4cb601245b,0x60f1cb82465fd13a01246ba5b60124fd13765bdf4fb60148fd138b60128bbfd13a01247f8db6b1b2b60f1c9bdb2b6012d05bdb60f1912650bff22324801fd1a3,0xace01f22328df0bf3248]
def rd6_7:=mD WD WP 452 33 [0xdf0132d565cedf01328fd220013248b2f7d013245b70bf324ba5b70132d58ceb701328b2b70132d55ceb2b7013251f152bcdd65fd221b7132bc7b2f7d132bc45,0xb7132fd222bc65fa913bc48b2b73bcc645c5b713bc65b7bf132d57ceb7bf1328b7bf1f37248f33b7bf19b7bf1324fb05b7bf324ba5b7bf134c965b2b713bc4c9,0x5b2b7132d5bc5ceb2b713280bff3d324650fd2231ace01f3d3280bfde32480de132d58ce0de1328c8b20132d55c8ceb201325c5d213bc650bf1f37c647f330bf,0x19c50bf137c50bf1380f69132d57ce0f6913280f2d13248f540132d58cef5401328f55f540132450bffd13b324650bff8aa01f37246fb05fd13c01f3724650bf,0xf37246ba5bb0bff372465f23bf19f330f69b1f33f540afd1a4bd0bf1380f691324fb050f69bf324ba5ccbf132465fd13cf54013245bbf540bf9c0bd0bf13650b,0xfb8324ba5fd1240bf32465bd0bf346ba5]
def rd6_8:=mD WD WP 433 42 [0xbbbd0bf3465bd0bf136d05f0fbf1324650fd18db1fd2240b1cefd1a50132801fd13d32d58ce01fd13d328013fd1a6fd13e48bd013fd1a78013bc4fd1367fb101,0x32d58cefb101328ceb20b81325ceb2013265f4c0132bc45ce0b8132ba5ce0b813265ce0b81fd13f7ce0b81fd1407cc132d58cecc1327bd013fd12c47bbceb201,0x325ceb2013f5265ceb20f45138fd225b2013280f2d132d58ce0f2d13280f2d1fd226248fd2270f2d190f2d134c98bd0f2d1348f8d013bc7bdb2013bcd05b2013,0x2d5f6a5f55b20132d550fd228132465ceb20132f6a5f55ceb201325ceb201fd13f265ceb201fd1407b2f0f132bc45b20132faa8bd0f1913bc65bd013faa80f8a,0x132d57ce01fd13b328ce0f8a190fd229132480fd22ab1c5f160138f160de3247c8b2f1603245c50fd1a813650d6f22324701fd126adf0d6ab2fd1a9013245b70,0xd6324ba50d6f3d324650fd22b1a0d6dea0f5032c67]
def rd6_9:=mD WD WP 440 61 [0xb5fd141032465b50f50a0f501afb2f8e0132450d6fd1aa324650d6fd1aba0fb31324fd1ac50fb3d6324ba5ccd6132465fd1adf8e013245bbf8e0d690d6b8324b,0xa5fd1970d632465f4c01324cf50fd22c132465bdb50fb4138f06bdb50b87f06bdb5b207f06b5fd1340170f12f2232480f12f2232dd801f62adf0f123248df0f1,0x232dd8c0b2df032450f121f15246501f1524ddba50f121f152dd6501f152ddba5f130f1212465f130124ddba5f130f1212dd65f13012ddba5fb5f13012dd65c5,0xf130128cd013f08dd7fb5b40fd1ae13f08480cb13f08dd80f1213f0848013f084ddba5fd1af013f08dd650f12b1013f08ddba501f623f08465f2eb713f0845b7,0x1f429f2c013ddba5f1b0f1213265b70f12324ba5f1b0132dd8b70f12af2eb7132dd5b701f429b2fa9032450132fd22d650fd22e1327b5b2b7034c9501f62324,0xba5b201f623245fd135b701901fd22f3465013fd14224ba5b2013fd142245]
def rd6_10:=mD WD WP 377 126 [0xfd230132465fd2310de190de132fd23280de132fd2338b5b20de3245c0b4f170de12465c50de328bdb50de347f6b0de327fd23401af2b0dea0fd2351a0f1cde,0xac501fb628b20fd13313245b20f53132f685b20fd23613245c8f17b2017b5b2fd1b0037c8bdb5b2038b20fd1b11328c8fd143b2017c8f6bb2037b201fd1b29b2,0x13fd1b37c8f2bb2037c8f8d019c8b20f1c9fd144f4b19f4bf2013fd2377f4bf20132fd2385c501f36365cc1f363247f04b40f23b8190f231246ba5bb0f23124,0x65b2b4f27f170af17ccb1f17ccaf17f040b1cc1fd1a339ccc71f649fd1b4ccc719ccc713f637c5fd1b50128c50f73137c5b50b8347c5b50b838c5fd2390127b5,0xfad1fd23a247b5f27b203245b5cc1f642465f3cf04039bdb5b203d05b5b2f0f03245bdb5f0f01365bdb50f197cc1f313247f04b4f2acc13245f270cb324ba5]
def rd6_11:=mD WD WP 355 102 [0xf4c0cbb83245cc1fd12632465cccb1f649cccb13f637cccb132fd1b68013d5fd13ed18fd23b0b813280132fd23c48f27132f1a7f890b83270132fa87cc132f1a,0x7cc1f64c427cdcc1f649fd14513f637cc13c4acc132fd1468fd127cc1327ccbf13f6347cc13fd1469cc13fd146f638fd127cc139cc132fa8470fd1473246ba50,0x13fd23d24650fd23e1390fd1483246ba5013fd23f24650f613246ba50132fd189465bb0fd147327bb0fd148abb0f61a0f4513fd1b77f041fd1b8327fd143f040,0x190f53132fd1b98f041fd1ba3248fd240b2013280132fd18b48b20fd1251270fd241139fd2420b1b2f890a0fd2431a0fd18cb1b20132f1ad05b2f0f013c425b2,0xf38132d05bdb2f0f01325fd2440132465f89013fd2457f74013c428f0ff38137bdf740b1bdfd1bb0f19138fd1bc013fd1bd48]
def rd6:=(((rd6_0++(rd6_1++rd6_2))++(rd6_3++(rd6_4++rd6_5)))++((rd6_6++(rd6_7++rd6_8))++(rd6_9++(rd6_10++rd6_11))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 389 59 [0xb31f1f32465b301324f755b30db13245c2013be465c2b31b027c2b3a0db13245c2b713246501f242be701f249f0d01f24901f2424f26701f24246f7e5dc01f24,0x2465b31c1ad2b31ab5b30b1f0c012be8f0c019f0cf0d019f0c0124f267f0c01246f7e5f0cdc012465f0cb31c19d2f0cb319b5f0cb30af0c012c68b5f0c0127f0,0xc0b8af0c01246ba5bbf0c012465b2b4f0c01246f035f0d013be4650132be4f268dc0132be4b9b31c1ab31b09d2b313ab30c7137b5b30ab30bf1328b3013c4be8,0xcdb30137b30132f01beb9b30132f01b9cab30132be8cab30132b9013be4f268f8b013be48013be46f7e5dc013be465b31c1ab31b09d2b313ab30bfb1f4ab30ab,0x30cbab3013f017b3013f01beb9cab30137fd18eb3013be4801b027b601a]
def rd7_1:=mD WD WP 345 118 [0xb7132be465d2b40c71390bf13270132be4d18c00132be4b90b8b1b20b101f0e37013c49bd0139013f6c9ca0132801c13be4701b09b601a013be4cf7f00013be4,0x8b7b1013be46f395d2013be465d2b10d7b4f110b10bfb10cbb1013be4d18c0013be48dab40b8b1013be46ba5bb013be465b2b401fd18fa01f0ba01f46af5601a,0x13f019013f01be8ca013be47ca013be8013fd246be47fd2470139013bef667013be46d05b3f160132465f0db31b07b5f0db30137f0db3f16af0d01346f7e5f0,0xddc013465f0db31c19f0db31b07d2f0db3139f0d01b07b6f0d019f0d0b8139f0d01346ba5bbf0d013465b2b4dc01324f268b31c1ab31b09d2b313a]
def rd7_2:=mD WD WP 376 45 [0xb30cb132f2665b30d61324b9fd191b30a01b024f26b9b601a0cb13270d6132480b81324f268b20b1f8bdc01324b9f8bb31b07df0139f8c0cbb1f8c01324ba5cd,0xf8c0132465b31b0246f7e5d2b3132465dcb31b09f7f0139dc01b09b6dc019dc0132bc7dc01324cfb9f00dc01324b9dc0d7adc0cbac0dc0abbdc013245f1edc01,0x32465dc01f0b9dc01324c9b9cddc01324b9dc01324d05f250132465b31c1b09b6b31c19f25039f25b31b1f25b1b31f57b1f4d019b31b02bc9d4b31b027b31b02,0x4cf8f00b31b0248b31b0246f395d2b31b02465b5b30b1f4db317b3c71b0ab31b02c67b5b31b027f05b4b3cbb1b31b024d18c0b31b0248dab4b3b8b1b31b0246b,0xa5bbb31b02465b2b4b31b0c49b31b024c98bdb31b0248]
def rd7_3:=mD WD WP 382 84 [0xcdb31b02465b31b0f6c9b31b0246f035b31b02f66465b31b0246d05b6d2b312465b5b6b30afd2480137b30132d58ceb30132801fd2493248fd24a01a01fd24ba,0xb3b7cb1ab3b71324ba5b2b3b713245cdb3b7132465fd24c0a01fd149ad2b4b3b4c0d2b31ad2b31324c9b9b31f5b324b9b30d73246ba5bbb30d732465b3f2019b,0x3f20ab31f36b1b5b301af17b3017b30c73246ba5bbb30c732465b30132f21b9c5b301328b3f7313248b5b30b8ab5b2b309b5b30134c9b9bdb5b30134b9b31f31,0x328f2ab3013245b30cb3246ba5bbb30cb32465f5eb3019b3fb7ab30132f677c0b3013c42b90fd1921324b9b3013f3f7b30f2f137b31fd106327fd12a01af2eb3,0xb1b301f429f4fb30139b3fd128a0fd193b1013fd24d9b313f6d9f6bb30139b3f80a013fd24e9b313f659]
def rd7_4:=mD WD WP 350 64 [0x13fd24f2465b313fd1be9fd2500139b3fd129b1b30132f3b7b4f2bb301327b3013c426d05fd1950132465b3f38b1b30f4eab30f1c1ab30f1c9b3fa601ab30f5,0xfa0132fd2518fd25201327fd1bfb3b101324fd2538fd194013248facb3b1f77b30b1c21f57901f57b09b601f579fd254013901fd0fba01fd255ac00b8c1ac001,0xf579fd256019fd1c00b8b101fd2579fd2580132801f57324c9701fd259324b901fd25aa01f3e2fb8701f3e24fb9801f3e246fd14a501f1ff3e246501f342fb87,0x1f3424fb9801f34246fd14a501f34f1f2465b501f3490b8b1bb0b101f34246f03501b02fb8465b601abd013901f1f324fb9801b09b601a0b813a01fd1c1f1f3,0x24b9c21a01f1fb09b601f1f901f1f32bc701f1f324cfb9f0001f1f324b90d7b1]
def rd7_5:=mD WD WP 397 70 [0xcb1f1f32465c00b1f1eb401f1ff0b901f1f324c9b9cd01f1f324b9c301324f755c30db13245c3c21b02465c3c2b619b5c301b09c3b6124cfb9b5c3b601248c3,0xbf137c30132d5b9cec301328c30d613248bbc30d79c3f17017c3f2a013245bbc30cb32465013fd25b7013fd25c9013fd25d9fd25e01390132fd25f7c3132f1a,0x7fd26001327c30f1ca0132fd261701fd26232701324fd263801fd2643248f77c301ab7132fd14b8c00b40132fd12bb9f4ab713247f4a0b8b1f4ab20afd14c0b8,0xafd14cb20a0db1324f755c21b02468c2b713248c21b090b4b601a0132c69b50132701324d18c001324801324c98c2db1b02465c2b7db13245c2db1b070db1b02,0x465b60db19c00db1390db1324ba5bb0db132450db1324c9650db1324f0350db1324d05]
def rd7_6:=mD WD WP 381 72 [0xdb1b0245b60db19df0db1390db132fd26580db1324fd26650db132c645b50db13280db1324d15c00db132450db1324c95c2b71b02465c8c2b1c21b02c67b5c2,0x1b027c21b024d18c0c21b0248c2b8b1c21b0246ba5bbc21b02465b2b4c21b024c98c21b0246f035c21b0246d05c2b6b712465c21fd0fb39b7b4c2b71f159c2f1,0x3b719c2b713f087c2f2cb7137c2b71324dd8c2b71328c2f1bb71328c0c2b713248c2b71324ba5b2c2b713245c2b71324c965c5c201324b9c5c20132b9c2fd14d,0x13248c201324f728b5c20b8324b9b5b2c209c2fba19c0c20b8ac0b2c209f27c219c2ccb1f78c20b1c2f81a0fd267b1c2fd1c2b1f79c20b10fd199ac2f0fb1b60,0x12c67b5b60127b60b8ab2b60a0b8132fd14e7b20b1fd26801328c5f100132801f41b0248]
def rd7_7:=mD WD WP 381 64 [0xf4901b02465fd269019fd14f01b0ab71b02bc701b0bcc670bf1b027f580b10b81b02bc701b02bc46ba5bb01b02bc465b2b401b0bc46f03501b02d565ce01b027,0x1fbbb0247f1601a0fbcb1d401b0c67d40b81b027d401b0246ba5bbd401b02465b2b4d401b046f03501fd150b02465fbd01afd26a01901b0f8f9f9001b09fd15,0x101b0290d6b1f6e0b10b81b024cf801b024cf6ba5bb01b024cf65b2b401b02cf6d05f06b501b0246501fd1c39fbe01a0fd152b1f00b7b1f000b8b1f0001b0246,0xba5bbf0001b02465b2b4f0001b026d0501f22b02465df01afd19a019f2c01b09f1b01b027b5b701b0247b701b024ba5b2b701b02450f591b02465f910b101f3d,0xa0de1a01b02f92701b024f688c8b501b0248c8b201b024501fbfb02465f7f01a]
def rd7_8:=mD WD WP 414 108 [0xf32012465f9301b0a0c71b0c670c7b81b0270c71b0246ba5bb0c71b02465b2b4f431b02c68f431b027f441b02c69f441b027b501b0c69c001b0290b8ab20b101,0xb02f21c6801b02f21801b024fd1537c501b02c648c501b02c6b9c501b0248c501b028b501b024f727b4fc001b0248b501b0246fae5b501b02faf465b501b024d,0x1b9c0b501b024b9b50b8ab50b89b501b0246ba5bbb501b02465b5b2b1b5b209b501b04c98bdb501b048b501b0246d05fd1541b02465fd121b401fd155b1f2a01,0xaf2a01b02450cb1b02d1650cbb81b02480cb1b0246ba5bb0cb1b02465b2b4f511b024d1b9f511b0248f941b024d17f941b0248c001b02d17f5e01b024801b02f,0x677c001b0246fd1c45c001b024fd1c565c00b81b024b9c001b0246ba5bbc001b02465c0b2b1c001b0c42b9c0bd01b07c001b0246f035]
def rd7_9:=mD WD WP 346 40 [0xfd1561b02465fd1c6b401b0f3f90f2f1b0901fd1c7b029b20b81b02450b81b024ba50b81b0c424650b81b024c9b9bd0b81b024b9cdb4ccaf2eb401f07a01b0c4,0x246ba501b024c98bd01b0248cdb4f4f01b02465f78b401b02f95701b024f968bbb201b0245bb01b0c42465bb01b024c9b9bbbd01b024b9bbcdb1b2f7aab4b2f0,0x4b4b4b201b02f529b20f451b028b201b024f7cb9b20f531b024b9b201b0c47b201b024c9b9bdb201b024b9cdb4b201b024d051b02f1a465fa01b02901b02fab9,0xf2b01b027fd157b401b0c426d0501f4eb024650f1c1a01f769bd01b026d0501fa1b024650f5f1a01b02fd1587fd15901b0270f6fb1f820b1f79b401b024fd1c8,0x8fd1c901b0248f0fb1facb40f19b4f7b0b1f77b4]
def rd7_10:=mD WD WP 399 112 [0xb5f5a0132465bbb4f5a013246f035fd1ca01324650f971324ba5c5b6013265b60f6f13248b5b601f837fd26bb6017b601fd26c9b6012fd26d7b6fd26e0127b5b,0x6f5ab1bbb4b6f5a01246f035b601fd26f2465fd270b6019b6fd271b1b2b60124fd1cb5b60fd27212465fd273b60afd274b4b601fd2759fd1cab6019b60f97124,0xba5b2b60f971245b601f412465f49b6019b6fd14fb1b6b712bc7b601bcc67b60bf127f58b60ab60b812bc7b2b60ab601bc46f035ceb601265b601fbb247b6f16,0x19b60fbcab6d401c67b6d40b8127b6d401246ba5bbb6d4012465b2b4b6d40146f035b6b7124cf65b60d61248f6eb60ab60b8124cf8b60124cf6ba5bbb60124c,0xf65b2b4b6012cf6d05f06b5b6012465b601f227dfb6019b6f2c017b5b6b70129b6b70124ba5b2b6b701245b60f5912465f91b60ab601f3d9]
def rd7_11:=mD WD WP 416 108 [0xb60de12465b6012f927b60124f688c8b2b601245b601fbf2465b6f7f01901fd1399f93b601ab60c71c67b60c7b8127b60c71246ba5bbb60c712465b2b4b5b601,0xc68b60b829b2b60ab6012f21c68b60124fd1538c5b6012c68c5b601248c5b60128b5b60124f727b4fc0b601248b5b60124d18c0b5b60124b9b5b60b89b5b60b8,0x7b5b2b6019b5b2b607b5b6014c98bdb5b60148b601fd15527c0b6012d18f5eb601248b6012f677c0b60b8127bbc0b609c0bdb6012b9c0b601246f035b2b60b81,0x245b60b8124ba5b60b8124c965bdb60b8124b90fd1a29b6ccb1b6f2eb1bdb601246ba5f4fb6012465f78b4b6012f957b60124f968bbb2b601245bbbdb6012465,0xb2b6012f528b2b60f45128b2b60124c9b9bdb2b60124b9b2b60124d05fd13a012465b601f4eab60f1c19bdb60126d05b6012fd158465]
def rd7_12:=mD WD WP 368 36 [0xfd159b6012465b60f6faf82b60af79b4b60f19af7bb60af77b401f413bc70b8f41327f490b8ab2f490af710b819f7101246ba5bbf71012465b2b4fd276013901,0xfd277afd27801afd279b40fd27ab101f2232bc7df01af7d01328b70bfb1b70132bc4ba5b2b70132bc45b70132d565ceb701328b71f152bc48f13b71ab713f089,0xf2cb7139f7db71329f7db71328f7d132bc7b7132bc4dd8b7132bc8f1bb7132bc8b713bcc648f05b713bc7b7bf1329b7bf1328c0b7132bc7b7132bc4ba5b2b713,0x2bc45b713bc4c965bdb713bc48b7132d5bc8ceb71327b7132bc4801f3db10de1ac80bf1328c8b20132bc45c80132d565c8ce01328d213bcc648d2bf13270bf13,0xc67c0013bc90b8ab20b1c5013bc7c5013bc8]
def rd7_13:=mD WD WP 447 4 [0xf580bf1324650f69132bc8f540b10bf132d5b9ce0bf13280bf132f6a48f550bf13280bf1f377f330bf190bf1324fd27b8fd1a40bf1324b90f69b10bf13246fb0,0x5fd13c0bf132465f54b40bf1324d1b9c00bf1324b90bfb8a0bf13246ba50bfabb0bf132465bb0bf9b20bf1a0bf134c9b9bd0bf13480bf13246d05fd1a50132bc,0x46501fd13daf580132d5b9cef5801328bbf5803248f51132bc70132fd1a670132fd1a77c0bd013bc8c0013bc46f035fb10132bc465fb101328b20b8132bc45b2,0x132bc4650b8132bc4ba50b813bc4c965bd0b813bc4b90b8132d5bcb90b8132d5b90b81324fd15a8ce0b8132bcb9ce0b81324b9ce0b8132b9cc132bc48bd013b,0xc46ba50132d58ce013270132fd12c465f81132bc70b8b40132fd27c8bbb20132bc45bbbd013bc465bb0132d5b9bbce01328b2013f52bc48b20f45137b20132fd,10200]
def rd7_14:=mD WD WP 398 92 [0xb20f2d1324650f2d132bc80f2d1328b2013bc4c98bdb2013bc4b9b20132d5bcb9b20132d5b9b201324fd15a8ceb20132bcb9ceb201324b9ceb20132b9b20132f,0x6abc45f55b201328b20132bc4d0501f4e3bc465bd013bc6d05f82013bc465f79b4ce013280132d5f6a7f550132d580fd27e13248ce0132f6a8f55ce01328ce01,0xfd13f7ce01fd140901fd13b32bc470f8a1af0fb10f19b4f7b0b10132faa8b7fd0ed1327c00b40b81fc1701fc1246ba5bb01fc12465b2b40fd27f1390b81324fd,0xee8b20b1d8b71324ba5d8b2b713245c0d8d21324650b8fbb9f16013c67c8f1601327f160b89b2f160afd28001a0fbc1324ba5d40de132465c8b2d40132450fd,0x1a813c6465d40b8ab2d40ac5d4013c68c5d4013801fd28132470fd12d1ad4ccb1fd2820b1d4013f957fd12e01327]
def rd7_15:=mD WD WP 393 86 [0xf82d40134650b8fd150327fbd0b8ab2fbd0afc20b819fc201246ba5bbfc2012465b2b40b813f8f7013f8f46ba5bb013f8f465b2b4f900b8137f9001346ba5bbf,0x90013465b2b4fd28301327fd15101324ba501fd28432465fd28501afd286b40fd287b101f22324cf8df01afd1a901324b9b70d6b1b701324cfba5b2b701324cf,0x501f3d324cf650de1ac80d61324b9c8b201324cf50d6132c64650d6a0b832c64cf8b20b10132fd2884b90132fd2897b50d61327b50d69b5f6e0ab50b8324cf8b,0x5b20af6e0d61324b90fb31324cfb9f8e0b10d61324fd15bb9fb20d61324b90d6132fd1bd8fd28a0d613280fb3b10d613246fd1ac5fd1ad0d6132465f8eb40d6b,0x8a0d613246ba50d6abb0d6132465bb0d69b20d61a0d613246f035fd28b01324cf6501fd28cabbf6e0324b9]
def rd7_16:=mD WD WP 444 47 [0xfd14101324cf65fd14101324b9b20b81324cf5b201324cf650b81324cfba5f870b8132465cc1324cfb901324fd12f80b81324cf801324fd28db9bbb201324cf5,0xb20132f7ccf65b20f531328b201324fd28eb9b20f501324b90f501324cfb90f501324b9f87b20b1b20132cfd05b201324fd15bcf5fb2b201324b90f6f1324cf6,0x5f820b101324fd28fb901fd1aa324cf80fd1ab1ab50fb41324b9bd0fb4132b90b8132fd15c48b20b1f06b50b8328f06b5b209f06bdb5013b9f060b813c428f06,0xbd0b8138f06b2013c48f06bdb20138fbe0b81324b9bbfbe0afd290b10fd1521324ba5dff000132465f00b701324ba5b2f00b7013245f000de132465c8b2f0001,0x324501fd291324650fd2921af00ccb1fd2930b1fd294b4b2f000132d0501f22f152465f1301f22901f223f087f2c01f223701f22324dd801f22328f1b01f2232,0x8df01f15248dff13019df013f087dff2c0137df01324dd8]
def rd7_17:=mD WD WP 435 12 [0xdf0132dd65dff1b013248dff1b0132b9fd295df013248fd296b4fd198b4df01324ba5df0d7132465df0cbac0df0ab2df013245f1edf0132465df01f0b9df0132,0x4c9b9cddf01324b901f152f08801f159f2c01f15901f1524dd701f1527f1b01f1527b701f1524ba5f13012f08465f13019f13f2c019f130124dd7f130127f13b,0x70124ba5f13012c6465b5f1301270132f084dd80132f088f1b0132f088cdb7013f0848013f084ddb9013f087f1b013f0847f1b013f088b70cb13f0847b7013f0,0x84ba5fd1afb7013f08465f2c013ddb9f2cb70134ba5b70cb132dd65b70f121324b9b701324ddba5cdb70132dd65fb5b701324b9b70f12132ddb9b70132ddba5f,0xb5b70132dd65f1bb701324ba5f1bb70132b9b701fbf3245f91b701901fd29732465b70d71324ba5b2b70d7132450fd298132465b7f20b101fd299ab71f36af17,0xb7019fa90139]
def rd7_18:=mD WD WP 403 125 [0xf44b7132465b2b7032c645b70132f2165c5b7013280fd13013248b5b2b703245b5b70134c9650fd29a1324b9b7fd154b1b701f62ab4b70cb1324ba5b2b70cb13,0x245fd29b0132465f94b7b10fd29cb1b70132f677c0b701324ba5c0b2b70132450fd29d132465b7fd156b1b7013f3f7b70f2f137fd29eb7013245f2eb7af1eb70,0x1324ba5b701f0b9b701f42245b701324c9ba5cdb701324b9f1eb2b7013245b2b701f0b7b2b701324c95cdb2b7013245013fd29f2465b713f6d9013fd1429b701,0x3fd15d245b701fd15e370132fd2a0465b7132f1a70fd2a11327b7f38b1b70fd1aeb1b70f5fa0f5932c68c501326f3950132fd2a24650132fd2a37b50f591327b,0x50f599b5f910a01324fd2a4801324fd2a58c00f59132480f591324c9b9b50f3d324b9c0b40fd2a6de1a0fd2a7b1fd2a80b10fd2a9b1fd2aa0b1b20de13245]
def rd7_19:=mD WD WP 419 118 [0xd7de1324650c7b10de32c68b50de1327b50de90cbde1a0de324d1b9c00de13248c00de90de1f0eaf1e0de190de1f0b90de13c470de1324c9b9bd0de1324b9cd,0xb401fb62c68b501fb627f05013f9270fd1311327bd013f927fd132013280fd13313247b201324f6850fd2ab132465c8fd15f013245c8b20d7afd2ac0132465c8,0xf20b10fd2adb1c8f17019c8f93013245c8b20c7a0132fd2ae465c8b2032c645c80132f2165c8c501328fd19b013248c8b5b2013245c8b5b207c8bdb5013465fd,0x2af013280fd1b1b1c8f2a013245c8b20cba01324fd2b065fd2b1013248c8c0b2013245fd2b20132465c8013f3f7c80f2f137b2fd1b0013245c8b20132f528c8b,0x20f45132b9c8b201324f7c5c8b20f5313245c8b201f0e7c8f1eb2017c8b201f0b7c8b2013c48c8b201324c95c8bdb2013245c8cdb101fd2b332465]
def rd7_20:=mD WD WP 369 81 [0xc8f6b013246501fd1b29c8013fd15d245013fd1b32465c8f2b0139fd2b4b1c80f1cb1c0f7f0af7f01324c9b9fd2b501324b9d2f43b1c5d20b1c5d20132b9fd2b,0x6013248fd2b7b4d2f51b1fd2b80b10b81f5babb0b10b8132f488bbfd15f013245c50d713265ccd713248fd2b90b10d7f6fb10f4b13245f4bf20132465f4bf201,0x3245fd144f20132465fd144f2013245b5f20132465f20b8b1bbf20b1f2013246f035b5f47132465f47b8b1bbf47b1f4713246f03501fd2ba3246501f363c670b,0x81f3632701f363246ba5bb01f3632465b2b4b50b89b5b20a0f2319f170b8b1f1701246ba5bbf17012465f17b2b1bbf93013245c50c71365f270c713247ccb4cc,0xb1f3c0b10c713f957f040c71327fd1b5012c68f430132f218c5f4301328c5f44013248c5f440132b9]
def rd7_21:=mD WD WP 412 11 [0xf7313c6465b50b8ac5b50137c5b50138c00b832c647fd160013280b8132f218c50b813248c50b8132b9fd1600b83248fd160032c670b832f21c68c50b832c64,0x8c50b832c6b90b832c648bb0132f218bbc501328b2032c64d05c501fd1cc3265fd2bb013248c501f463280fc332c6480132fd2bc7f56c501328b40132f21fc47,0xfd1610132f218c50132fc448c50132fc4b9fd161c501328c50fd2bdac5fd2be0ac501fd2bf9c501326fd2c05c50132fd2c1650f1932c6480132fd2c27b5fd2c3,0x127b5fd2c40139fc00b8ab5fad0ab5fadab5fd2c5b1b50b8324fae5b501fd2c62465b50b832faf45b5f510132465c0b50b89c0bdb5013b9b5f27013248b5b20,0xb83245b50b8134c965b50b8fd106324b9b5f270b89b50b83fd1cd8b5fd1ce0b837b50b8324fd1cf8b50b834c9b9bdb50b8348b5cc01327b5ccab5f2eb1b501f4,2866337284409]
def rd7_22:=mD WD WP 390 100 [0xb5f3c032465b2b4b5b20f7aab5b2f0409b5b2034c9b9bdb5b20348b5b20324d05013fd2c72465fd2c80139b50fd15eab50fc31ab50fc39b5fd1340137bdb5013,0x6d050132fd19c465b5f0f01327b50f19ab50f199b5f7b0a0b81f31a01f313246ba5bb01f3132465b2b4c00b819f2a01324ba5bbf2a013245f2afd2c9b1f270cb,0x1324650cbb8324ba5cc0cb132465ccb1fd1350b1f810cbb10cb132f96b9f040cb13248013fd13e4d1b9fd2ca01324801324fd2cb80fb7b813248bb0fb7ac0fd2,0xcc0afba013c42b9bdfba01370b8132f6748c0cc1328c0f2eb101324fd1368c00f6f132480b813f3f8bb0b10f2fb8137bb0f2fa0b81fd2cd270b8132fd2ce70b8,0x1324fd2cfb9f27b2013245f2701324ba5f27013c42465cdf270137fd2d00b8af4c0b813245f4c0a0b813f6d2465013fd2d17]
def rd7_23:=mD WD WP 376 84 [0xb83fd1232465f6b0b8390f80b81a0fd162b10b813f657013fd2d27fa50b81390b8132f1a80132fd2d380b832fab7f2b0b83270f38b81a01fd2d490b8f4ea0f1,0xcb8a0fa2b81a0f5fb1cc013c47cdcc0137cc1f647fd1b4cc1acc132f639cc139fd145cc1329fd145cc137cc1324fd1b67fd2d5cc13248cc1f0eaf1ecc1acc1f0,0xbacc13c49cc1324c98bdcc13248cdb4fa7f2e19fd2d6b4f2e1324c97013f6d246ba5fd2d701324650f8013246ba5013f659fd1d001324b9fd2d8013246501fd1,0x9690132f1a46ba5fd15701324b9fd19d01324650f3813246ba501324fd13765bdf4f01348b2f81013245cdf810132465fd1380132b9b201324f96501fd2d9324,0x65bb013f6d9bb0f80137bb0fd162a01fd2da9bb013f659bbfa50137013fd2db7bb0132f1a7fd2dc01328]
def rd7_24:=mD WD WP 319 43 [0xbb0f381324650f7a1324f7cb9f040132f524b9f040f451328f040f53ab2fd2dd017b20132fd1b77b201324fd1b9b9f04013c424b9cdf040137b201fd1b89fd14,0x3b2017b201fd1ba39013fd2de7b2013f6d9f6bb2037b20f801a013fd2df7b2013f6590132fd19e8b20132f1a7f2bb20328b2013c42d05f8d0132465b20f38b1b,0x20f1c9bdb20132d05b20fa2132465b201fd2e03245b2f0f019b20f19a0fd1471324650fd2e1b1f890b10fd148b10fd2e2b10fd2e3b1fd2e40b10f61b10132f1a,0x6d05fd19ff2b01324650fd2e5af0f013c4280f19b1fd2e60132480f381326d05fd2e70f1c132465bdf0f0132b9bd0f19afd1bc0132480fd2e8b1fd2e90b1fd2e,0xab40fd1a0b10fd2ebb1f740b1fd1a1b4fd1bb0f19b1]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++(rd7_9++(rd7_10++rd7_11))))++(((rd7_12++(rd7_13++rd7_14))++(rd7_15++(rd7_16++rd7_17)))++((rd7_18++(rd7_19++rd7_20))++((rd7_21++rd7_22)++(rd7_23++rd7_24)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 336 105 [0xc3b3132465c30b1c2b3b4c2b309c201ab301f249f0cb3019f0cb1b30132be9b30137013290139f0db301329f0db30138f0db1b301324f267b4fd2ec013248f8b,0xb3b4f8cb1b3013246f7e5dcb30132465dcb1b301c1ab30ab31b1b301b09b3b1b6b301ab30132bc7d4b301328b301324cfb9f00b301324b9b3b7ab3013246f395,0xd2b30132465d2b3ab30d7b1b30d79f11b301af11b309b30c71ab30132c68b5b301328f05b4b30cbab301324d1b9c0b301324b9dab4b30b8ab3013246ba5bbb30,0x132465b2b4b301f0e9f1eb3019b301f0b9b301f469f56b3019b3013c47b301324c9b9bdb301324b9cdb4b3013f6c7b3013246f035]
def rd8_1:=mD WD WP 342 125 [0xb30132f66465b3013246d05c30c132465c21b101c1b09b601c19b701c139c8b4b5b4c0b40b8b1bb0b10132fd2ed8fd2ee0132701324fd2ef8fd1c001324801f5,0x7c1a01f579fd2f001c1afd2f101901c1324c9801c13246f03501c13246d05b3013246501c1ac301f3e9c301f349b4c30132fb89b4c301fd180327c301324fb9b,0x9b4fd2f2013248c301fd1c1afd2f3019c3013246fd14a5c301f1f32465b4c3c201ac3c209c3c21ac301b09c3b6019c30132bc7c3d401328c301324cfb9c3f000,0x1324b9c3013246f395c3d20132465c30d7ac30d79c3f110ac30c71ab5c30ac30cbac0c30ac30b8abbc30ac301f0e9f1ec3019c301f0b9c301f469f56c3019]
def rd8_2:=mD WD WP 394 46 [0xc3013c42465c301324c9b9bdc301324b9cdb4c3013f6c7c3013246f035c30132f66465c3013246d050132fd14b465f4a0132701324fd2f48fd14c013248fd2f5,0xb4c2013246f755c201324b9b4c20db132465c20db132450db1324650db13245c201b02465c2b1c2b601ac2b70139c2b7ac8c20b1c2d2ac20132c67b5c201328c,0x201324d1b9c0c201324b9c20b8ac2013246ba5bbc20132465b2b4c201324c9b9c2013246f035c2013246d0501fd0eb32465fd16e01ab60190132fd14e9fd2f60,0x1327f100132c67b5f1001328f100b8af10013246ba5bbf100132465b2b4f10013246f035f0a01b0246501b02bc7d801b027d4b4f35b401b024cf8f0601b0248f,0xb4b7b401b0246f395c801b02465d2b40c7b101b02c67]
def rd8_3:=mD WD WP 377 23 [0xb501b02465f05b40cbb101b024d18c001b0248dab40b8b101b0246ba5bb01b02465b2b401b0c4901b024c98bd01b0248cdb401b0f6c901b0246f03501b02f664,0x6501b0246d0501f8332465f5a01a0132fd1d170f971327b60132c67b5b601328b60b8ab6013246ba5bbb60132465b2b4b6013246f035b601f832465b6f5a019b,0x6012fd1d17b60fd175127b601246fd1cb5b60f9712465b6f0a0ab6012bc7d8b60127b6d4b1b60124cf8f06b601248b6b7b1b601246f395c8b6012465b6d2b1b6,0xc7ab6012c67b5b60127f05b4b60124d18c0b601248b60b8ab601246ba5bbb6012465b2b4b60124c98bdb601248b601f6c9b601246f035b601246d0501f41324,0x65f4901af71019fd14f013a]
def rd8_4:=mD WD WP 393 30 [0xf0a013bc465f0a0b81327f0a013246ba5bbf0a0132465b2b4b70132bc8b7b1c80b4d2b1013bcc67f05013bc70bf13290bf1328f580132bc7f58013280132bc4d,0x18c00132bc4b90b8b10132bc46ba5bb0132bc465b2b4013bc4c9b9bd013bc48013bc46f0350132d5bc650132d5801324fd15a7ce0132bc8ce013248ce0132801,0x32f6abc47f55013270132bc46d0501fd173324650fd0ed1a01fc190132bc901324fd0ee8d8b713248d8d2b1d801324d18c0d801324b9d80b8ad8013246ba5bbd,0x80132465d8b2b1d8013246d0501fbb32465f1601a0fbcb1d4b70b1c8d4b1d4013c68d40b81327d4013246ba5bbd40132465b2b4d401346f035f06013246501fd,0x150afbd01afc2019013f8f9f900139]
def rd8_5:=mD WD WP 392 63 [0xfd1510132465f350132cf8f350b813248f35013246ba5bbf350132465b2b4f060132cfb9b7013247c8b40132c67b5013270d6b10d61324b9f6e01324cf8f6e01,0x324b90b81324cf801324cf6ba5bb01324cf65b2b4f8701324b901324cf6f0350132cf6d0501324fd15bcf65fb201324801fd2f7324b90fb41af0601fd2f89f06,0x1fd2f990132fd15c701324cf8f060132c648f06b501328f060b8af06013246ba5bbf060132465f06b2b1f06013c42b9f06bd0137f06013246f03501fd1c3324,0x65fbe01a0fd152b1f00b70b1c8f00b1f000b8af00013246ba5bbf000132465b2b4f0001326d05b701f2232465b4dfb701adfb1b701f159f13b7019f13b1b7013,0x2f089b70137f2cb701327f2cb70138f2cb1b701324dd7b701328f1bb7013248]
def rd8_6:=mD WD WP 381 27 [0xf1bb7013265f1bb1d2b7013245d20132465b701324f395b70d7132465f11b70ab70c7ab70132c68b5b701328f05b4b70cbab701324d1b9c0b701324b9dab4b70,0x1324ba5b2b7013245b701f0e32465f1eb7019b701f0b9b701f463245f56b7019b7013c42465b701324c9b9bdb701324b9cdb40132c646f395b50132701324d18,0xc00132480f59132465f910b101324c96f395fd2fa0132465fd2fbb4b7b401f3da0de1a01fb690132f92901324f688c80d713248c8f110ac80c7ac80132c68c8b,0x501328c8f05b1c80cbac801324d1b9c8c001324b9c8dab1c8b2013245c801f0e32465c8f1e019c801f0b9c801f463245c8013c42465c801324c9b9c8bd01324b,0x9c8cdb1d201fbf9b4d2f7f01ab4]
def rd8_7:=mD WD WP 368 17 [0xd20132c6465b5d201328d201324d1b9c0d201324b9d201324c9b901f5b324b9fd11d01a0132f487fd15f013270d7132c67b50d713280d7b8a0d713246ba5bb0d,0x7132465b2b40d713246f0350f20132465b4f470b4f47b10132fd2fc901fd2fd327b5f1101af110b8abbf110af11013246f03501f3632465f4001ab5b4f17019f,0x93013a0c713c670c7b813270c713246ba5bb0c7132465b2b4f430132c68f4301328f440132c67f4401328b5013c67c0013290b8b10b8abb01b1b20a01fd1ccb1,0x1f46af5601a0132f21c6b90132f21801324fd1537c50132c648c50132c6b9c5013248c5013280132fc4c647fd161013270132c646d05b50f73132465b4b5fd1,0x4d0b1b4b501fd2fea]
def rd8_8:=mD WD WP 399 61 [0x132c6465b501324f728b4fc0013248b5013246fae5b50132faf465b501324d1b9c0b501324b9b50b8ab50b89b5013246ba5bbb50132465b5b2b1b5b209b501f,0x46af56b5019b50134c9b9bdb501348b5013246d050fd154132465fd1210b101fd155af050b81abbf050a01f319fd2ff01ac0b4f2ab4f2a0132450cb132d1650c,0xbb8132480cb13246ba5bb0cb132465b2b4f5101324d1b9f5101324b9f9401324d18f9401324b9c00132d180b813247bb0b1f5e01324b901324d16f03501324fd,0x300d165fd301013248c00fb71324b9b4c0fba0b1b40132f67701324d18c0013246fd1c45c001324fd1c565c00b81324b9c0013246ba5bbc00132465c0b2b1c00,0x13c42b9c0bd0137c0013246f0350fd156132465fd1c60b1013f3f70f2f139]
def rd8_9:=mD WD WP 357 27 [0x1fd1c732465da0b81abbda0a0b81fd10690b1f270b81af270afd3020b8b10b8132fd1cd8fd1ce0b813280b81324fd1cfb9fd3030b81324b9b20b813245b2013,0x24650b81324ba50b81f0e32465f1e0b8190b81f0b90b813c470b81324c9b9bd0b81324b9cdb4cc0accb1f2e0b4f2eb101f0e3246ba5f1e01a01f0ba01f422465,0x13c4246ba501324c98bd013248cdb4f4f0132465f78b40fd128b1f810b10b8b10132f95701324f968bbb2013245bb01f0e32465bbf1e019bb01f0b9bb013c47,0xbb01324c9b9bbbd01324b9bbcdb1b20f7aab4b2f040b1b4b20fd304b1b20132f528b20f451328b201324f7cb9b20f531324b9b201f0e9f1eb2019b201f0b9b20,0x13c47b201324c9b9bdb201324b9]
def rd8_10:=mD WD WP 274 85 [0xcdb20132465b201324d05013f6d2465fd11e0139013fd1239f6b0139fd305b40f80b1fd3060b101fd307a0fd1621a013f659fd3080139013fd3099fa50139fd1,0xd0b4013fd1be9fd30a0139013fd15d9fd30b01390fd129b1fd30c0b101fd15ea0fc31a0132fd30d70132f1a7fa0013270132fab7f2b01327fd157b4013c426d0,0x50f38132465fd30e0b101f4ea0f1c1abd01326d050fa2132465fd30f0b101fa1a0f5f1a0132fd3107fd311013270132fd1587fd15901327fd1c2b4fd1bfb40f6,0xfb1f820b1f79b401324fd3128fd31301324801324fd1c88fd1c9013248f0fb4facb40f19b1f7b0b1f77b4]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++(rd8_3++rd8_4)))++((rd8_5++(rd8_6++rd8_7))++(rd8_8++(rd8_9++rd8_10))))
def rx8:=t16 rd8
def rd9:=mD WD WP 223 46 [0xb3013246501c1ac301ac2b4f10b401b09b6013ab6019f0a013a0132bc7d801327d4b4f35b401324cf8f06013248f00b4b7b4013246f395c80132465d2b40d7b1,0xf110b10c7b10132c67b501327f05b40cbb101324d18c0013248dab40b8b1013246ba5bb0132465b2b401f0eaf1e01a01f0ba01f46af5601a013c4901324c98bd,0x13248cdb4013f6c9013246f0350132f66465013246d05]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1254501]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zE 4 5 rB s14B s14L (zS 32 rB s16B s16L (zS 1 rB s10B s10L (zS 13 rB s9B s9L (zS 20 rB s2B s2L (zE 0 3 rB s22B s22L (zS 40 rB s9B s9L (zS 34 rB s2B s2L (zS 5 rB s7B s7L (zS 4 rB s2B s2L (zS 4 rB s23B s23L (zE 0 4 rB s25B s25L (zE 2 5 rB s32B s32L (zS 20 rB s2B s2L (zS 0 rB s4B s4L (zS 2 rB s2B s2L (zS 16 rB s17B s17L (zS 1 rB s7B s7L (zE 1 3 rB s34B s34L (zS 6 rB s35B s35L (zS 2 rB s2B s2L (zS 2 rB s2B s2L (zS 32 rB s2B s2L (zS 48 rB s2B s2L (zS 5 rB s10B s10L (zS 4 rB s39B s39L (zS 8 rB s40B s40L (zE 2 4 rB s47B s47L (zE 0 1 rB s48B s48L (zS 2 rB s2B s2L (zE 3 5 rB s53B s53L (zE 1 2 rB s57B s57L (zE 0 5 rB s58B s58L (zS 0 rB s59B s59L (zE 1 4 rB s60B s60L (zS 0 rB s46B s46L (zS 32 rB s2B s2L (zS 2 rB s61B s61L (zE 2 3 rB s62B s62L (zN)))))))))))))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 273 34359738367 29 35 34359738368 (oL [34359738369,35184372089856,0x80000000100000,1073741824,1099511627808,0x4000000008000,33554432,34359738369,35184372089856,0x80000000100000,1073741824,1099511627808,0x4000000008000,33554432,34359738369,35184372089856,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) [8,64,128,256,512,1024,2048,4096,8192,16384,32768,4194304,8589934592,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,562949953421312,4503599627370496,9007199254740992,0x40000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000] [1,2,4,16,32,65536,131072,262144,524288,1048576,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,17179869184,34359738368,549755813888,8796093022208,0x800000000000,281474976710656,0x4000000000000,0x8000000000000,0x80000000000000,72057594037927936,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000] rC1 rK1
  have l4:=lSF2 rd4 0 [] (dH rP 2 8 [4244639532]) c (LN0 true rT 3)
  have n4:14=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 14 rx4 (dH rP 87 37 [0xe144b4b40f16f162da4b4f17b4fd0070f184f1824f170f0b4f0b4331031e0003e0b44041e0044044b4daf12ab4b444b43b4b4f1fb424e0fd00b4e2f13e08c0f,0x70fd00ef2dfd00ff2df19f2cf190fd010f2d]) c l4 n4
  have l5_1:=lSF2 rd5_1 14 rx4 (dH rP 34 75 [0xf19fd0113fd0120f13f2ef2ef34e01f46f2cf46fd010fd010f3401133033030f2ff2f34f074]) c l4 n4
  have l5_2:=lSF2 rd5_2 14 rx4 (dH rP 3 6 [15942580]) c l4 n4
  have l5:=(LNa l5_0 (LNa l5_1 l5_2))
  have n5:136=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 136 rx5 (dH rP 366 70 [0x30e03304e0001010110e1a1e001cf00100100f16004411001010f16001a110e420e0420e11f160e1110044200220e22242424e3b24e12404e00f1744c04e02,0x44224e224e0f174e02b42b4b444b4e22b4b430e023340f183443e02e232442b4e123f18b400b444b4e130da0e0220080e5b8f0bc0f0b0e1f12f125f1ff1f02f1,0x3f07da0f2d0e092f1922f2e22b8244c0e1b8c0c0f12c0e22c0f0b2e3442e3f07f2d2e1b4440da0f46fd0184b2b4fd018f07f4640f2ffd00b4f2f43f2df19420f,0x2e22f472f3502e3f6a2f1902e0fd007822f4710f35f6a20181012e181e081f36f6b81224f36c04f6b211f25f6cf25f6c0e02fa4f48da2f6d180f49f352f4718f,0x192f6ac0244c0c0f6ec0c0b8c0f36c0e12e6c0442e0f0b2f6b22f48f492e1f2ec04343]) c l5 n5
  have l6_1:=lSF2 rd6_1 136 rx5 (dH rP 369 31 [0x4da0f6f44f17f18fd018f48f6f400f6dfd00bf2f4b4f4940f6e22424b424e4b44e2244b44e324b4400da00303e0b2b034b43b00e0f350e44e00202180010e042,0x20e14420e0f4af37c04e1a44c04e22424422424e424e0f374e20e224420f204434242424e424f20423383f38f4b2381331e13e01303f4c03e01033001e53e1,0xf30f4d2c03c0c03c0443f30332e432e344f3833f4d2e140f4e43a440a43a442f4e4e00e23f700e04003340440f71da4f4f00da00303e0f0cf720f0cad2ad2af1,0xaf504e1f37f20f38f4e44b4f71f4fb4f72b4b433804e0a8ae1f5142a3f514d230e220033440e03f4c0e13e12044f304d2f4d34b44b44e124b44e000404030440,0xe020e04e00d2224422442aad2b4b4d2]) c l5 n5
  have l6_2:=lSF2 rd6_2 136 rx5 (dH rP 297 36 [0xd2d2442a43fa5a2424e224f1a4e22342fd00b24b4b423f50b4e0213e1133003033404a02440da00da002e10292902e019f47109f3522d11e4f5222f520ec2902,0x2100c00c00b8c0c0f520e1c002202002020e429090e1f130e0f53f73b80f53f39f748f738441511515122442e3112201f3911b88e1aa8e3b8b88f7522f76001,0x51151e051441511515110e010e41e10e1191e1c21e0c211fd01e1e091e1c21f741f751e2c211fd01f100131181e081189f190c02c00e1b8f760e3f19020b8c0f,0x77b800f77c0002020e11120e12020e5220e0]) c l5 n5
  have l6_3:=lSF2 rd6_3 136 rx5 (dH rP 289 53 [0x9f2e0e02e4f4bf0c001e83001010f4c001e0010110e1f0c113001010f70001e0010110e010e290e0da0da0e5f78fa6b80f780600fa60f396044f76001010e2f7,0x7c004060110e311010e1a1010101e20e3a1154e134b4433b44b44ad114e2b4b44424e5b44114401e131e0c21e2c211fd02121131151e0515dda1424e0022151e,0x1512211224e1b440fa7f54fa70fd0232f79fd024f79fa8f7a0fd0251f7bc0f5430c00c05fa9c0c00e1f7af7b00c0024e024e224e014e000900f4a0e090090e15,0x9faa50f7909fab0faac00fa8fab1fd151facbd1f7ac00fd1510]) c l5 n5
  have l6_4:=lSF2 rd6_4 136 rx5 (dH rP 152 5 [0x20fac0240c02090c0f7b0240e04e0124e4201bd20f7c0f7c11bd12202fd028f1b0fd0101bdf1b10e13e3203fd0291e2fd1551e0fd02afd02a1e200fd156fa811,0xf1bd8100fd15744224e6afd02cf7d0f53fad0f730f7e441b4e044b4e102fadf7d0f39f74c2f7d2f7e14e624e414e124e3b44114e2b414e2114424e4b44e0fae4,326372]) c l5 n5
  have l6_5:=lSF2 rd6_5 136 rx5 (dH rP 183 90 [0xfd15cf55fd15ef55f26f56f264f57f26f7f2518f56f5701f7f1faf18af751bdfaf18fd00f11c21e09c21e3911c211fd00fc21faf1b2a00f5821bd30fd1563003,0x93133c2993e0c233fd0121e0c21e4911c2f808118f8041bdfd166fd167fd00f1f8111bdfd02dc2f59fd02e1bdf82f810fb00f2c2020f590f59024e4b24e0fb11,0x2fd16d8fd16e20fd16d020fb2b2af5af5af83202f5bf261e281e281e1811f56f83f5b0e190da0e2f82fb100b80]) c l5 n5
  have l6_6:=lSF2 rd6_6 136 rx5 (dH rP 182 37 [0xb2b2f2cf5ab2f2cb2f2c5f2cfa9f2ce100c0fb333c0b2fa9c0e3fd02df83c0c022c0afd02d2e2c02e0f5c2e3b2f57fd02ef5b2e2b8f7ffd02e2a2231e071e2bd,0x1fb3f5c0e3220024e2b4404e02233f84202e1020020e03f844e32414022040f8404e21209fb40fb40fb40e02020fd02cfd03020424e0242002b4e14e13223024,0xe0b44433439100220024e1bd43e1240420fa7]) c l5 n5
  have l6_7:=lSF2 rd6_7 136 rx5 (dH rP 205 73 [0xf54002a0fd0311fd032f79300fd033f7a00fd03430e0fd035f7bfd0310f84116566b2b22e1115b2e035b0bc32113e113fd1773e01311313e013fd177113e32e,0x32e23441331b4b4c0330232fb5fd1793e16336e13fb5331fd17a303003363e024004020e04e2214e00fd17bfb60fb74e11e144fd17bfb740440440e1303020c,0xf4fb50e8da0da00fb60e033b80cf30fd018aad2b4f3afb8232f3afb81a1b400fd17a36003]) c l5 n5
  have l6_8:=lSF2 rd6_8 136 rx5 (dH rP 110 25 [0x3f5d322340433f5d40e042b4e14b4e0ab40409fb9fb9c033c032e43afb9044040030fd182400a6f85004a240303caf85f5d332242e2f5d33f850040401a4e311,0xb4b41104e11411290d1fb40e1]) c l5 n5
  have l6_9:=lSF2 rd6_9 136 rx5 (dH rP 168 24 [0x1fbafd038fbbfbafbb0334d18d110d12d1821f86f86b918f871e161e0d81f871e0d81fd03a1123f88f8818f891e3f891e044b4e0322021823f8af8a18fbc1e,0x161fbc1e223030040e0113010e01e00e1361e2de1e221f3bf86f88f8aded1f3baf0af0cf87f89fbcdef3b1e8a1e2ddfd03a1e2f0c1e161e93fd17731e2212e11,0x1caad11f0ca1ca10e0116011]) c l5 n5
  have l6_10:=lSF2 rd6_10 136 rx5 (dH rP 188 6 [0x420044bc02e431331040040044b4e03de3003130e010301101003040e011010e2404401e6a1e351e0561414e21414e00232f78fd18d0fd18e0fa60fd18fb2040,0xfd18d330fd1903363940fd18f62322fd1912323bf4e3b44e014e0141139133b433131344b4e03f55693633663f263f3136f56f314f57f31b03b033b033f7f336,264417]) c l5 n5
  have l6_11:=lSF2 rd6_11 136 rx5 (dH rP 133 103 [0x19fd19318fd19323814400f5824e003fd1942e04da332c033c032e6bf32e03fd1952c03c03342e232e0324fd195322fd19462360032442340e0324f82600fb02,0x40e0fb13b2240fd19604b2fd16e40fd196404040fb240f5afd035fd035f83f32f32f5bf3100fd198fb32e5fd03ef324f5cb2330]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa l6_3 (LNa l6_4 l6_5))) (LNa (LNa l6_6 (LNa l6_7 l6_8)) (LNa l6_9 (LNa l6_10 l6_11))))
  have n6:761=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 761 rx6 (dH rP 1658 22 [0x1e001e4081e02e110e11050e210f160e1151a13310010e0f170010e2a1e001101e10e01050e210f180e1151a10e010e0f0b00110e420e24040201003f16001f1,0x80e0100f120010e011440e6201001f17001f0b10f1f010f120e1151a1e10e5a221e20e170ef3070e070e02e21210ef40a2120ef401e10e5151a0e5a1510ea102,0xe03b1001e00500101100110e14e20407440c444154004e30044a42484144a5442f13484142424e074474e1242427424f07774417f2d441a221e24e124248414,0xaf1942f2e48414a2120e210c4020b2020b201082020200200202020207720e0fd041221e22e182128212e3020225252012e040404042e0182121321212170201,0x81e201818404040422a212e100201e004410440a22122112281e081220011f3400112e11e32e10e114f07411a118045005204c4f080ef20300330e3202030303,0x35b9232f463e200770707020202020202020220202020202027020f2ff47300f0c2211331f0cf3522f6a3e282320ef22fd043221e28212e4020292e10202b9b9,0x2020102032e0182323133220202232323702031303010303228232e0020281e02e00020310033082212e11122010e110f3610912010e111002010e110f2f00b9,0x1330e224f0830ee30e0330335b9232f6b3e20e73032253e10e23003e0081e0020220203303308221e0331331313e103020237132370203013e01303033952323,0x30220200231033032253e013e1130220200233033012251181e1811331313180eb13310e030352320e440c60e22020a03080060e0f250e360e8bab8ba2f6c2b0,0xb88118fa40404520404004400440f486f6df4981f6e05f6f007720270f2500fa477f4877f4a1f371f20100727270707722f3822f4b8118f4cb8f302f4d2f4eb8,0x8118400405f700c540c400f8b2f4a2f71fd1374c600f4f20430f37f720050c5002f20202a00f1a200ac0f3824f50422430f4b43c04bab8f4c2c0c0443c0454c0,0x3b9c0c04f5e4c0b8baa5c0ac033f6d45c04c0c0f30c0e05c0e02c04324f6cb4f4d22b42e844b424f1342b4f46b424f3c42b4b0232f494f6f2422f4e2e2f70b4b,0x4fd137f7222f512e0fa52e20202fd13ef522f532010404f732f1a4042e0182322002021204400442e0a232e3aa2a22113237232370203f1413130104043e2404,0x22a232e012010f142031104400441a221221e28f39112172181e0f74f7581220011f761100f511e02e111f77f7817f1227e1f2522fa527227121f39772217fa6,0x1fa71f54221e27272e2872172f79fa822f7af7b811882121e12e10e014f07410f2f001fd13e1a133100faafab00f2df470f8b2fa62fd151facc6f4f2f7c18400,0xfa7f1b2f5320af0cb8f52afd1552f5418af0c2f1a20b8af73c0af792c0c0443c04f194c03f35afd156c0ac0babac033f744f77c04c0c0fa8c0e0faac0c02eac0,0x2244224f2e422f6a2f6cb0232f754f782422f7a2e2fab22facf1b22f50c043b8f7b70e6da0470e2770e1440ed4040404044a5442fd157484140ef00300440e34,0x40404044a5442f7d43434]) c l6 n6
  have l7_1:=lSF2 rd7_1 761 rx6 (dH rP 1962 118 [0x63232636e00063316036323200226223e60e430440e5404040404e130e360040e070e0fad01020a030800bab2b5b2b00e560e15050e2c5070e0a22a83380010e,0x335004045204040440200b8f7e252044080013e0c1fae0440044063e09fd15c810e3300440e140404040404004e02b00e56001f550af7e0e22040308a2b52b0,0x330e210fd15e0e070e0fd04d0f5e0403080e320e0ba200ba252e030e3300330e330203043e124422b0b4b0b44b04b4b0b44b04b4b0232b02424e0fd15744f7d4,0x4f3c44fd00b2424b444b4b4b044d2b4fae33fd15c4b044b54b44b44b44b44010e340011020e0110e14040a02010304427020f1207747040da20f2627027020f5,0x6770017f57400a221e240402020870170af7f42faf48414a212077020204040202020220204040202027020f58f80400a2211331afd16642fd16743434a23202,0xf260e020e120f530010e14e000420218030e12020e24040202020e22204421212122722723727722722717f143223f81331f5922113f8231fb03232e237237,0x2fb1fd16d22fd16e3e282320e030e1f1410010e14e0004a00220e11010e24040201021010e1f560e0f58404010100170034401010e240401011770440fb2400a,0x1f5a11331040404040404af834f5bfb343434a3380e530040e0403020a030310e23303e00e0f5c0e07040e0403020a03030e130e010e03e00332020e0f57f80f,0x81fb20e0f84474fb40fd17700a22a833800140033b5e0fb5fd17920afd17a2a70aaf59a220440a40fd17b11aa3fd04e3a8fb61221afb72e00202112e0120404f,0x3a2c540422123220022a0440240ba2e03282e0f5a2212fb822002e00440014b541c5c51a1331e3212af5d20201e33304408401a221e03e11331fb9fd1821313f,0x82332370203f853313e01303fba404373e24043bda23233230fbb03273104403403322a3313e413e02002330440044c5122a1e5fb0113e11313f86f8781180e3,0x300440e140404040404004e02f880e0f890070e0200220e1402040202200200320e4370e01bd0080e0403020a04300300330e0f8a0e0701010e0403020a040e0,0x370e23e0aa2020a4a4fb1aa1fbc0af3afb8a040434342244a33842b52f3b4a33fd04fc04c04e0f7f44fd166a4a4e2c0fd16d434f833443afd18dfd18eab544ba,0xfb933f863434e23434b5f3bf3ca33fd18f34342002210a0247420fd04d2a4423282e24242f5bfb5afb722f5d2e0424b52f3b442fd19023224422fd1912f3124f,0xd19342fd194b5f3bf5e232fd1952424e0faf44fd16744f3c44fd00b2fd16e424fb33443b5fd17944d2d2fd18233f874f8844b543434343483202033833038040,0x433a22344334334230c60327331c5031fd1960347430f323e022a4413313e013e0443aa20208aa1bd10404a4fd1984afd190332e0332e332270202fd19931122,0x10404323424232e1320050c60020f3d07010f3d0e420b801080070070f2520e11fd19b0e520b801080e224c40fd19bc600c4002f3e1801081121212170201e00,0x1010202e08212e001081820020110022082212211221122010010f8c1020e0107f257010f3e0e220b801080e02772e2121770017b8221e220208701708212011,0xe1201f140010110ef7070ef30b8221e20e782120efd1ce221e2821201081620201e102208221e5601061e1217020101e30102021716b8212110610200211022,0x122b81e506102002110220122b81e06181e6821a221281fd19e9f512522fd19f2fa4fa52e7fd1a02f0e2012e002022020fd1a22e018212b9fd13e]) c l6 n6
  have l7_2:=lSF2 rd7_2 761 rx6 (dH rP 1507 120 [0x225b9f52b0a2fd1a010050f53002f0e0b240434b2fd1a22522b22e470202e05202012e00202204042e018212e2020252e10202552020104042e018232e055221,0x151fd0511511b8b80ef00a22183380e122d1d1218201251225181a232e11f5f2e00212200202b802282122a2e6f5f22b82e312002e004400440a221013310022,0x1e32b02aa9fd052b8b0a18fbd1e6def0a1e1fd1a51e1fbd1e24b2424040b2a1e08112121e081e2018180100108228212e00110e12001010f140033001101e080,0x101808221221e081f48f391e0f5f212181e081220eb122a23310e5a1e02100127011080010440a221221e08fd1a611fd1a7212181e081220202812e00020310,0x440a2212e111220408001fd1a66fd1a8fd1a9812180012810202e11fd1a720180e050181a1801282211fd1a522112231e06101080402202284414148183112e,0x12e41262e010e210eea2211331010e010e2fd1aa0e0fd1ab0e110101010e6a221e20010fd1aa101020e8b80201010e110e310fd1ab1051201e00eaa221e20ef,0x41a2120e12e1110e015f34110f3601f6ef76110f8c1fd19e151e10011015001f01051f011e2015001605191e20e250501050c30501065116001e6211220e1207,0xe0270e017202902e182122700200f1f0e120fd1ac270202001fd1ad05221e20205010882120070070e070b2b27fd1a60010f200010e720100b8fd1ae002fd1a,0xf0801007010f3d0e420b801080070da0da0e110e22010e020fd1ac20f26002e00e0f0e0010e9202180100202020e6202020020202e0fd1a70e3210010101e00e,0x10010e78002200101010e620102001010f56001a110e52002fd1ad4002779721729292e2821217f1f27727722fd19f2722121fd1b01fd1b119221e292298118,0x82120f2020e0fd1b00f4a00f080e070e0fd1b30e020b801080010e0f8dfbe00b80e019110e0c211010e0b81e0c2010c21f0811b8fd1b6212fd1b71e22f3d0e1f,0x800f0811b822b8811800fd1b1f08f37fd19bf08f080110b8b8fd1b8fbff08f08fc0fc101fd055010e420b80101001010e21011002f0e20aa95f54b8fd1a0b82,0x2b80050b8b80118b81f0f1b88fc255b8b81221f8ef8f55b8b8212e352212e012202022020fc3221212e0022b820020fc4202e0128252e712e0fd1c1211fc5221,0x501b8fc6110fc71b81e4511511b81212115121201e081e3800101808221e0811fd1b81e181e191e3fc8c21f8d1f8e1e4c21c21fd1c601017010fc91bdb8212,0x1121021e000bd0bd10122b81e2d31e1d31fbe1f8f1e2bd1e0fca1e00080f2710122b81e281e1811fbf1e1811800900fd1c90fd1ca2070f380c0c00e01fcb0b8f,0xd1c10e8b801080200f90b8002e7b8fc0b82212e0020220202b820082120202001fcc00fcdfce0e070e0fd1d00e020108002020220e0fc1b820e622b8]) c l6 n6
  have l7_3:=lSF2 rd7_3 761 rx6 (dH rP 1271 80 [0x2fd1d1b82b811fcfb8005220081180095f4bb85e102020080082080e11bd0e720b808010e11fd059112121fd0591e2fd0591fd059010010181b821200aa8e128,0x28e11bd18080880b808112e0112212e772e1fd1d3221e02212e0020f902020fd1d4212e1120e010e2110020010f580051330e22f1cf0840ee200a22a83380e51,0x2010c00e1c0050e2c00f5e0e1a5c0ac033fd1a800c00e0fd1ae00c00e0c002e102e1020e12050e220f3c0e1232fd1a90020e0fd1af0020ea60e410e37070e0a,0x22a83382010ee2e182320e5210ef802e18232219f59fd1d52518f91131e23f8231e0fd1d71e7d8161f911e001fd1d801e0f211011001e46fb01e781163350eda,0x22113220e510e110e410eda22113220101010e3330e11e40e0221210f5a40090050e070e020010e17008005c2c2d82002002e00d3d310e11050e210f5c0e1151,0xa13310e0170e070e01fd1d90e310e3a221e20e070e050e270e02e21210ef81a2120060500f8b0e0b2b2660210e07008050e324040f0800550e3fd1da0e190e1f,0x710fad0e1b8b2b2b86336009060e0fd1dbfd1dcb903f8d60fd1dbfd1dd00836fbefd1dc811443145413b9114b541b8ba151a1331411415fd1b61e15122b42e44,0x4b424dc42b4f6bb424b542b4b02321412422fd1b72e21b4b411f010e050f4f0c50e02008010506010f03336fd1b8fd1dd6df336fbf65051434bafc0fd1de010e,0xc40bab0fc1ba0090050e0fd1550fd17a00aa0200808e7aa88a5a88b988bafb688b8baa58aa58a88fc28e1bdbad1fbdf8ef91a8f0ca2d1f8f0b240434b2fc320,0xe0202022020020434b22040fc42b4ac0b2b4fd1dfb4f7eb4fd1c120201e05fc51e102100440014b5410e02201331e2443145413b9114b541b8ba151a13314114,0x15fc61e15110010c50e41050e11b21a1e10e110e0fc70010e41e1001010101102001012010020310100414500440a221e00e0121e0c2fc81e1fd1d71e2bd0101,0xe370e020e01050e210f850e1151a13310e1a1e10e110f1c0e210fba0e11b91913310010e0fd1e00e01fd1d80e3f0c1e0064014346fc910e01010fbb00330200,0x20e02170201e18fca1e1f2111031004400440122a10031201e080e360e6450e54070e0a424843440e150e090070e0b2b2660e010070e18020e324040f0890e15,0xe070b50e010070080050e2b80520ec250e220e22e0482320e020e02020f8900220e010070e12080]) c l6 n6
  have l7_4:=lSF2 rd7_4 761 rx6 (dH rP 1274 114 [0xe480e180e4850e210e2a22a83240e080e08080880e080010070e11008cf0e81050e4122a24310e4110e110e010f8a001a33010070e020e21950f1a00c0c0fd1,0xc92c00900fd1ca0e560e25fd1df0e3f1a70e0205a52c0248338fd1e150e2250f550fcbb23fd1e1b23b236c03f90c00e62050e22070e022422b0223280e3200fd,0x1deba20e022ba20e020020e02e060020e070e120e02520e020020e02e010020e0fcc0e120e11120e1c40fd15e00202fcd20e32002002e060020e0fce0020e04b,0x2b9f50b20fd1d12040b29c5b202fcf0e330e8370e030a223e0242002041004401004140a22110021e30110e12001010f1400330088202088010104040404a232,0x2112832e00020210044004402e11232e0fd1d3220220e12002050020fd199002232004b2422434b2fd1d4010e11e10e310e61e0200110e5a2210e910e3100113,0x2110e1a2210e311220e5a2210ea110e010e010e310e01122110e5a2210e695202055a020110440044002208338b4b411212818212002300104400440122a2001,0xe4212a21e020201e00301104400440a2210320e2212a0e5232a0ef8013310e9844110e614420e5a4240e11120201e3221104400440022003305664004e004004,0x4100414e1004e0241a4248414252e20202e01a0212e0404b2204042e0182121e032e002081e10118184040404a212e011202011221e0081e004410440a221228,0x10e530e9220305223e22e2020215020220202b4b402032e018232132e002031103022020203038232e01e12020221030110202e003308221220e73032253e10e,0x3003e0020201133022003308221e03313312002310220033032253313e0130e513310e430352320070e840eb44040a42484140eb40e344040a42434340010e1,0x90430e6620024422321a22181252e20202e01a0202e002022b4b404042e018212e20202e102021a020b4b404042e01823221a221a232e11e40011441e1202018,0x22101081e080010440a2212281810202e0112020fd1e21221030110440a2212206408001fd1e3fd1e481fd1e2218001810202e118010418005]) c l6 n6
  have l7_5:=lSF2 rd7_5 761 rx6 (dH rP 1128 14 [0xa13818a9212a1801080402208441414810e11050e5151a133110e210e2a1e001101e10e01050e5151a0110e4110e110fd1aa0010e2151a1e1020e510fd1ab10f,0x1f00110e0220e2220f08f1c20fd1ac002e002fd1e20e39020210fd1ad005020202c00e1c0050e5a5c0ac033fd1e3c00e3c000c002e4020e12050e5232fd1e420,0xe650209220d3090c40e190e4b8b2b2b893360e190e296908e3aa88a5a88b9868b8a58a8e0aa58e196290ec450e6a42484344020ec250e220e22e04823280e980,0xe4850e210e2a22a83240e61050e4122a243110e510ef2020a224833865005050e190aa96009020e0650e62050e5242e032820e22620e020e02e060ef6030a223,0xe0241120201e004004400440a2211002882020a05004040404a23211832e01202022102011044004402e11232624b242243103030110e0302310e1300440b4b4,0xefc0a22afd1e533fd1e60ef20a23206060e23b10050306500303600300108fd1e5c118403fd1e7fd1e69186301081821fd1e81801b10e4100f600e010e21311,0xe5151a001e10e3150e1a115010e31f6001001e50e21fd05f0eaa115a1150e01010e610101e10500101100110e1100f170edf600e7a151e20e7fd1eafd05f0ea,0xa1150f170edc70eba151e20e7c7cf0eaa1150ef20c90eac90e5a15113310e5a3350e530e040e0330e2404044a544bffd1eb434340e7404bf4a43430030040033,0x4401e00101e0a1e304041104045113311001aa0440044011bf33bf55bf5a11abfbfb95b4b40e53004bc4410e440e04040400343401010e21001f60001e10e51,0x51a0e11e10e5a11501fd1ec01b1010e11e00500101e10e1f6000f0b0ee51e10e7151a0e7a1510ee1010e210e21fd062021e00e5122a0e11e10e5a1180ef00231,0x10e1122a001e10e1a11829218118131e3f21010101e1de1e2010404150404a11fd1ed1001e204400440161a113140144b884140e914410e24a4461e2010311a1,0xe3040456040481]) c l6 n6
  have l7_6:=lSF2 rd7_6 761 rx6 (dH rP 1340 3 [0xe1fd06200f0b0eb50e11e10e7151a0e7a1510efd11e10e1151a0e1a1510e11001e204400440a1f3f1e60e740e04064410e4440a4645e11010deca1a1ae011fd,0x1ef1f3f1880404560404110e7114014410040e544a544fd1f0fd1f140e146410e340464a0e1660400401e00101e4a1e1040404045110011fd1f2f3f1aa044004,0x401155a11ab4b40e540144fd06304fd0634410e64040e01020e2101c7001e20010fd0640e1115fd06511a50e11100101e20fd05f0e1151a0e020e21fd0620011,0xe010e24fd0550e340e0110e444a544fd1f3fd1f4414140e7404fd1f54a414bd0f080e6400f92f9300402251e0fc511511a1e3501051040451e20110aa500504,0x4011bd11bd2255115e1a11af94fd1f955b4b40101e0fd0661e2bd0010440a1bd1e0fd06611f921f941e1bd1e031e2fcac21e4c21c21fd1fa0101004041bda11f,0xd1fb1101101e000bd04401bd1a1e131e0fd0671e2bd1e0fc81e000c204401fd0651a1e191e0c211f931fd1f91e1c211bd020ea4fd0684410e840400bd414010e,0x714410e6404a44fd1fc002231e00101011fd1fd51e45150105dd0404a1e051e00e0102002003c90e01fd05f0e11e0011001101010e01fd1ec1e10e511001e300,0x12113313b10e111221511c71e30e014fd1fe410c4115fd1ff11a500115001020e03c90e015001e0011001e1223313f1031e14fd1fe41001e0f0dfd20000110e2,0x10201f150e01001e00c40011001100bf5511221611fd06c1e25fd1ff1e251e161e0221511f1d1151221e0a51e06fd2001e3519116bf5fd2011e13311f211e701,0x1e0fd1d70011001e261e661fd201334012001aa4241bffd1f0fd1f34124414e024e3b04e0d24e03fd1eb441fd1f14e0144fd1f44e114b441104020e3405001,0x42ba0201bf6fd1f510336f921336f936112e1110014541e0b4b41e02f941bffd1f9fd201110014541e0221e1b61e122322363319221e03b1311f21212114541e,0x11012021bcfd1edfd1fb11223313b131001454100110e524140e514240e74020e03b100414050040e112021bc6fd1fc202015fd1fd1e12211044004400220,0x1003130115dda1e02e1332213b131e14541e200115dd0eb40e033044a5442f28434340e740424a43430e040033408102022020330440a221e033133102202002,0x330440122a11811811331313184004403400440320024404400440322a033013e0b444b444b44b44e0f284e0b54e0b0b44b44e4b44010e0470ec110e5a424141,1024]) c l6 n6
  have l7_7:=lSF2 rd7_7 761 rx6 (dH rP 1524 81 [0x40ed424141410170e7110efc1b822113310e582320e141410e542410010ea7fd20330070e0707b2fd06fb250e110fd2040fd205f950e5201005fd2070e0110e3,0x40e0110e010e2110e2470e14e02fd208410f2070e1f200e65fd2040e5fd2090fd20a0f57070e0a22a81180010e0fd20bfd20c0050e31070e7122a1e20e611007,0x4080011fd20dfd20efd20570fd20b1fd20f040fd210fd211bd1fd2120100740100bdfd20c1fd213fd2140740100fd215f951fd216fd2178110e3110040e1410,0xe410e04700420e0fd1ae0ec500fd2070eba55afd20dfd210fd213fd2160ed50e4a5a50e12a2a0e250e12a2a0fd1af0ef70fd20efd211fd214fd2170ed10e1170,0xeaa1e00e5a221e200f3d070e810e2a22a8118f3d0e8100aafd218fd2190050e280e4811bd0e210e2a82f0f28a50e1bd80e0100aa0e010410e14da0e3110e14e0,0x2fd21a4101081fd2184011bd010fd21b70fd21c0400bd10400fd21d1007401fd2191810e010410e4410e14200212121702010152251a1e05001044002201e151,0x1201002e05001044002201e1217211551e051a1e051b4b420e1252120250e02282122020e220020027020501cd0a221e200200a0108a21227020505540402052,0x50270205e00015b8441a221e240402020850150a540e08414a2120ef3070ef30a221e20e7a21220021e1800104400220221e082281e081a10f0e70e1f0e0e5b8,0xe8a22181180e122fd21efd21f0e41070e7122a1e20e622110021800120fd21e1fd22001bd1fd221010100bdfd21f1022a100fd2221812122b22e6112e1b2221,0x2e1722124a24ce202a020e1270e8220e52e11212002070eb2e212820e4220e0220e320e2212bd0e52e350e1bd8002e0102020e22202fd223202022fa9220e1fd,0x224fd2250e121020220211bd0202fd22420fd226010220020220022a18fd225122b2212e112e0122fa92e1112e1122121217020101922c21e0c20010440a2210,0x110c211201002e070010440a22101e1002172117fd20311fd2231171e2bd120e12323202302e10e03722020e2202020020e0330522113c931fd2270203030382,0x320ef5070ef30b8221e20e78212e2a212e2a2a2a2122712152552a2a2121552215b81cd1e2b825285215281184fd228422018340fd071cdfd2291e2d8c91e0fd,0x72fd0721e4d8fd20511fd22410010d81e0d81fd22a1e00e011001e181e48fd2271e0fd073fd0731e28f9511fd225811fd2290170e110e310e8a221e0210e111,0xe41070e7122a112110e811002121217020101922c211fd22b2211c20010440a2211001c2121020102172117112270010440a221e00e011711fd22c221e1bd17,0xe670e040fd22d4410e6440404a5442fd22e40e1252e202022fd22f221c7fd2302e00202204042e01a0024fd23124fd22bfd22cfd07418fd2321e48fd075fd23,0x110e01e181e08811fd23210e1170eca1e10f1c0e6a221e12001070eb122a21e10e510010e1a1e000]) c l6 n6
  have l7_8:=lSF2 rd7_8 761 rx6 (dH rP 1270 50 [0xef70fd1b30ef40b8b2b2b8fd233fd234fd235fd23600cd0e4b8b2b8b20e1411bd0e5a22a0080e68bd0e1b280010e010040e01fd0760e11e0b2fd2370104f038,0xfd2331810f8dfd2390c2fd234fd23afd23b00bd40bd0fbed3fd2351bd0fd23cf27df8fd236104e10e0441040e01140404e2b8fd23e442fd23f414142740e0477,0x4740da24242424c2700170440b8221e20e12020870170040404048212010e2470e140e0110e444a544fd240fd241414140e270efa0a151e20ef40a1150e414e,0x400114e2fd242fd243b82552331e1bd1001e1fd0771bd1f031e5c201100110011331e3c21c21df1e5bd14e4fd23e4e154414e014114e5cd4dc14141fd1b64145,0x4554e114141414554415b8441a151e24e1a4a4554154a4b84b8414a11524e470404044141440404e124dc1414a2fd240fd242cd44cd4514e4fd23f4e1fd24144,0x14e0b44114e5fd24314142002200a200204404421282fd1f32e242422b2fd242cd221242422b44b44bd212244221b4cd2442b444b4212bd2fd1b7424fd1f44f2,0x8dc44fd20844fd21a2424c2dc441dcb4fd23744fd243b41e14e1bddc41dc4b44b44e0a4402fd1f52e202022cd202012e002022440404e02cd821240044b84004,0xe12414824e88fd2450fd2460dffd24701440dffd248b8fd24904040044025fd24a404018fd1b8f92401f6101010f03f0311fd24611fd24833f03f030110f61df,0xf03f03fd24cfd24df27fd24e0dffd24f04004f03401bdfd23a0fd250fbff931f61fd251fd252dfdf1e1fd253fd254dfdf00f61f0333fd229fd232dfdffd255fd,0x256f62fd0290e14e2a4e15fc04e414fd24cfd255440e0fd25810e140e34a4afc10e4cdfd24afd24dfd2560e1f96cd251fd078424fd25afd25b0f62fd25cfd25d,0xf96070efe0a1b21e20ef40a11b2070efd0b8221e20ef40821210e41e040e1110e5a2210e3812002211bd80080440122ae0858e0a8a8e0bdbd88a8a8cdb88a5a8,0x8aa88bd8bd85aa858cd8b8a58a8fc2a8a5a558a8ae255aa55b8bdcdb8a55ab8a5ae3b8b8a1e05112251fd079151151b81a1121811fd25ef8efd25fa1bdfd260f,0xd25efd261a1bd2abdaf8f1bdafd262f0f18212e302212e012e4b222b22212122712102772772b272e2121c272217b21fd2491b8221e2b22b22e2872172b222b2,0x8118821212e272212e01220202204042212120e270efa0a221e20ef40a21221220212e312e0b4b4400401404004e002404148fc34e314e02fc44e304044b24b2,0x404e00404e4240442dc0841422812e012a18f9421fd0241f0f25fd26322512251bdfd2608152fd1f9b4b4aab4b4b2b444fd02db2fd1c1b4e41b4e22b4dc4b4e,0x2b8b4b4244b4fd02e2b41b4e32b4e5fd24ab4e1244fd26452]) c l6 n6
  have l7_9:=lSF2 rd7_9 761 rx6 (dH rP 1572 121 [0x70efe0a151e20ef40a1152712102552a2a2e2121552215b81cd1a221e2b8252e2852152a22a8118a2121fc641454554e114141414554415b8441a151e24e1a4,0xa4554154a4b84b8414a1150e2fc70ef51a51b2fd0791e20e7a11b2112020181e0281e080010440a221e081a1e201e081e28118118811f611e291e1c211fd0241,0x1fd265c21fd25e1e0c21fd26611fd26710180b2a1fd2688441fd24c01081fd2698fd26a182b8fd24d41482712102772772772e2121c272217fd2391fd24e1fd2,0x5f221e27272e2872172fd26b22fd26c811882120e270efe0a151e20ef40a1151fd1c61e0fd1fa1c7c201fd26d0fd26e1fd20f1fd21c1fd2201fd2261fd22a11c,0x71c2be1c21fd26ffd23b1fd24f1fd2611fd26311fd266c711c71c7fd270c2fd271c2fd272c2fd273c2bdbe11c7c2fd274fd275fd276fd277bd11bdbd1c71bdfd,0x2afd2781fd26b0fd27401bd010fd279fd02dab220fd275004b8414c2fd27a010fd27b20fd27600fd27cfd02eb821bd414b2fd26c0fd2770400401404004e124,0xa0140fc94e31c7c74e0fd27c412002212a200204402e012a2fd1fb2e2122b2221bd4e304044bd4bd040bdbd40404e214a5442fd27d404102bd2e002022bd2bd2,0x21bdbd20202204042e01a21211fd2651e2c2bd1e3c21e09c210bd10ab2fd27e1144b80bd10b82d3fd27f1bd4b2141171e000804401fd2801a1e2811811fd2531,0xe18118070ef01a151e20ef40a1181101e02281fd2811fd282122fd2831e2811811fd2541e1811827121027727272e2121c272217fd23c1fd2501fd262221e272,0x72e2872172fd28422fd285811882124fd28114011df0fd2824011df8fd2861fd280212a818afd28321e0880fd2840fd28710b2afd28811fd28918fd28a024014,0x4b8fd2550fd28b011fd28c8fd28d02fd07b02b8fd256fd28e4b241180fd2851e2fd07c1a1e291e1fd28f11fd07c11f6211fd07c1fd28afd28e810e8fd2900e1a,0xb2b2afd267fd278fd27efd2880efa050eeab2fd291a5b2070efb0a221e20ef40a21210e1170e81a1e10e71a521241e1fd292070ec422a8118fcb0e4aafd268fd,0x2890050e2811bd0e548228a50080e2bd80e1a8a8f905335b2fd291b2b2c0b2f97c0b2e0fd02dfd28afd294b2e22288b2b244aa01fcc0e0170ec101212110e510,0x1a412dc1e20e4fcdfce0eba24181180e122fd269fd28c0e0fd1d00efe0b822b8fd26afd27afd27ffd28d0ef20b82b82e3b22e082422f0f2dd2e3fd2952e1b2f,0x96fd02efd28efd2962e5442b8211217020101b244b2144a1b2001044002201e1b212020fcf55b244b200b2044002208118b2b244aab2b2b4b2b4b210e1170e81,0x10e7a221e140eba22a4118bd0e4880020201e0f9844f980010440a2211001f9814411f981210e012744100c20440122a1001e1911c214411c212002212fd2972,0x2044044200a2fd1fc2e5cd2e24421e152170201051a1e25010510404a212151e022002aa50050440122a2118bd5e2aa885527121fd2982772772b2722722fa,0x92121772217b21fd25b15221e0c711fd28fb22b22e2872172b2f9722fd295b2811882120e2fd2990efa0a221e20ef40a212217020101e0f9922f990010440a22,0x1e151e0f9911fd25c2211c711f991fd294fd296210e012722100c20440122a1e49c211fd25d2211c214004414b24004e0042f0f4400140fd1d44e7241]) c l6 n6
  have l7_10:=lSF2 rd7_10 761 rx6 (dH rP 1209 34 [0xe120040f080200220339d302449fd059022002e004400440322a03e10022bd3e09313bd33003093e193e0983e0030034224b444b44e02424e42424e0dc4e1b4,0x44b4b44e2b44b440202f980440020ea40424a43430e1404081e002028c82e0020221030110440a221220090e530e440e24404a5442fd29a434340202882e0002,0x3100440a22a2e1892e00e2f08040202002d339fd0590224490ef40330e1a42434340eb424a43430e5330eb414bd0e1424a0e733118181e0331e09710202e011,0x20202e10440a221e00e0113322133102202002e00440122a1001912e13322330e5414fd29b40442fd29c44a50e6340403132210320237332e037020302233044,0xa223033002202002e00440322a03e1003bd2e133933bd3e0933030031330030933933830880e080e08338811988911833998330ef20110e1a42414340eb4241,0x43410e5110e941410e142410e670e430e070750030fd29d03f9a002030e12fd29f030e44003010e2330470e14e02fd2a0430e1fd2a170e9fd29d0e1f80070e0a,0x22a833810e03350ec122a13310e5334080013c8fd2a240100fd2a3f9a39fd2a4810e3300400410e030e04700420e150e42a2a0e1232a0ef60fd29f0e5fd2a233,0xfd2a40ef40a1e00e1a22113310ec10e2a22a83380e0100aafd2a5fd2a650ee811bd010e2a82cb28a500bd80100aa0e41040e1114e02fd2a74101081fd2a50740,0x1073bd030fd2a870400bd30400fd2a910401fd2a61810e41040041420e020e392202e1520e0fd2aa0fd2abfd2ac002021030ea90e090fd2aa0e4a22183380022,0xfd2adfd2ae0eb122a13310e522110221800102fd2ab20fd2ad11bd3fd2af03002300bdfd2ae1202a100fd2b0fd2ac1812e112e112e111dd2212e1722124a24cd,0x22a091220202212121702019122110440a221033002202002e00440a2210133100712e11e10eff1ce221e282124fd2b1422018fd07440fd081cefd2b2d81c7d,0x8101001331e2fd082fd0821e333fd2ab110010110010e0110e01e081fd07581e7fd083fd0831e1f9a1fd2ac11fd2b20eb10e4a221132100330eb122a13210e93,0x391220202e1020223322330440a2211001]) c l6 n6
  have l7_11:=lSF2 rd7_11 761 rx6 (dH rP 1192 37 [0x710202e10202211220440a221e00e011332213310eb3040fd2b34410440404a5442fd2b440e12e10202e102025f02221c9fd2b504042e03a0021e08fd2271e1f,0xd2b510e13381330e7170010e110e310e3a1e00e1a22113320ef00122a23310e1a1e00efc0ce22ce8fd2b6fd2b780ef2082ce20e5431bd0e1a22a0e78bd00ce80,0xe4401fd085001e09fd2b88c8010431810fd2b630fd2b9fd2ba0fd2bb0bd40bd0fd2b733bd38930e44400334e09fd2bc3131001313e403100310013313e0113e7,0x94e914e014334494f283434e00404e10401414e024f2834349454e914e0b443344fd2bc343402202002200a0440442328224242e14249e0221b44b4492324224,0x244221b49b444b423294dcdc42424e22422424e0fd2a044fd2a72424b4fd2b844fd2bcb41331b44b44e0a4402e10202e1020ce20201440404e02382320440400,0x44ce4e0243434e1ce4040044025f9b404018403f40010303e4f030310f4033fd2bffd2bb3f403fd2c03e100f4033df33fd2b233fd2c13fd0300e34e0a4e154e1,0x14330e090010040e34a4a0e3cef9bfd2bffd2c1330e7113400110e1a2210e181212202212b4b404404004014044024043434e01424e10404e10409450404e224,0x442f2803434212a1821253225392b4f284b4e225244b432b4e01b4e8f9b2449521101181181e281f4091191e3331911fd2c291e0844138c801081fd2c31825f,0xd2bf27202207212123272e2321232323232e2323fd2b9331922113319223e2823227732323232e2323221212372772e2321fd2ba331922113319223e282320ef,0xe1a15113310e5a335fd2c43030fd2c502200fd2c63520440400401404e024a03404e01334fd2c64302202002212a04402e032a2e019223440404e1040bd4bd04,0x334e034a5442fd2c7404302202022020bd2bd2219904042e03a23211fd2c281e29133910bd3032f6333bd1403e04018913140144ce30f6401891f41fd086025,0xfd2c1f33331a1191181e133119f33810efc152258fd2c4f6380e582520ef20101212110e11001a412f28113310ef20a24183380022fd2c3f412e232e032422cb,0x2e7dd33f33fd2cc22442320eb330e1a223e14]) c l6 n6
  have l7_12:=lSF2 rd7_12 761 rx6 (dH rP 1524 76 [0xeb322a43e00e133f98102022020440440a2211001443302202002440440122a100191e0443302202002212f02044044200a2e5ce24423f99102022020220440,0xa221e035311332213c931c8fd2cc02202002e00440122a13319133223304404004414fd08744042cb44003404e22430e91100424300221e300113e1010303313,0x312211001e12200113e11e2811020220203304408221e03313311303020237132370203013e013040439b82323302202002310440322b83313e0130220200233,0x440122b81e33313131820024404400440122a03301e140404e1104004400440a4241004e00400401404004e0500440424103404e31140041004044004401424,0x4304e31140404e3041004400440142410043fd2cd140fd2ce0019fd2cf340bc0010fd203fd2d01fd2d1fd2d20e160bc11fd2d30e52005a52bc2b0a0e760e010,0xbcfd2d40020102fd2ce2bcfd2cdfd2d050f8b0fd0885200fd204fd29d020218fd2d5bcfd089fd205330fd2d510fd2d6fd2d700fd2d4fd08af95f9a11fd2d8fd2,0xd930c09c0fd2d10c0050e2c00f5e0e1ac05f42c0c0a500c00e0fd2070e2c00030fd2d6fd2d800c002e0522b0202202e002fd2cf2fd2d202050e220f3c0e320e2,0xfd29f0e120fd2d7fd2d900660e0660c4656b2fd2dab2500116566502e1115511050e030e0606600306036002030e13630e063fd08c6600316336002e1303e103,0x10e020306e1060c40e160b86b2b0b26b8ba0060660e21025fd2db5030bf502bcbf006e0322bcbc036e03fd08c36e00011660022110e030605bc00303fd2dc0e1,0x3030e030b2b252e006e0b2fd2dab26b266b2b06bf5e1116e2dd2e111fd2ddfd2db115622556656b866b8ba65aa11656655221e2313e013fd2de110013e000331,0x3fd2df0033723e1232fd2e03310030020301010110010110e2503036303fd2e1fd2e26e70e1fd2e3fd2e4f813721fd2e533600133163fd2e63600fd2e763036b,0x226336636e033163fd2e6336303003e163e30033006e8fd2dc6613fd2df316611fd2e86fd2e9fd2ea2e032e3ba00fd2e73213fd2e800323200232010e3203f10,0x202022006052660e12350030e0fd2dd5bc0e030fd2e103fd2e90e130e03050035fd2db5002503a50030e0bf0e030fd2e203fd2ea0e3300350030e060650030,0x60360e12030e133fd2eb104fd2ec0019fd2ed40600103fd2ee1fd2effd2f062fd2ec26fd2ebfd2ee50202383663fd2f1fd2f230393fd2ef03050e5353a0e130e,0x3fd2f100302e202fd2ed2fd2f002050e720220020e03fd2f20e440310e23304f140e34e0afd2f3430e260050fb20f1400330010e03350e21e100fd2f4fd2f50,0xe21e0fd2f6fd2f7ba221313e41313e81303100131313e013fd2df3ecbd22002a4432e1a24242afd2f6aa221b44b44a424a232244221b4ab444b42f3c44b5f5e2,0x32bd2424e0fd20844fd2a04b0b02fd2e0424fd2f3b444b4b5fd2f744d2113314e1b44b443434]) c l6 n6
  have l7_13:=lSF2 rd7_13 761 rx6 (dH rP 1122 87 [0xe15011404013fd2f8f43040100f2263fd2fbfd2fc8fd2fd0e5fd2e10e15050e2b50f5e0e0a55afd2f833fd2fb00b50e05533502a2ae050050e7fd2e20e15050,0xe2b50f3c0e0f4333fd2fc00b50e033b50608038331383e0f8b063f2238fd2fefd2ff505033fd2fd32020e2fd2e350e3f84474c40a22a8fd300fd301850fd2f44,0x4c4fd302fd3035500fd3040e0550e5fd2e40e1fb40fd1770e05b9b95fd30533fd306fd2f50e033b902b9252ab50aa50c502b9225fd3073350c508fd3058fd308,0x8fd309fd2e5fd30a0fd30033fd30838330068fd2ff50c50fd3013e0fd30b3e0068fd30688fd30bfd30c29252a10200ac5029225fd30d80308c8118310fd30e6f,0xd30a0c23363fd1e71fd30e305fd20b3fd2d53fd2e63e00030fd302331fd3093e0fd30f3030033fd310443fd03233063008bd0d33e0613300330e03003443e0fd,0x20c3e0fd30333133fd30c33fd311336891810e155fd2e750e05b90b9aab8b5bab80011330e0c5c50e010e250e560e150e05a5fd307a005fd30dfd310fd311fd3,0x125fd31302323b6f9c22fd3153fd31240f2239fd31603408001fd317fd318810eba55a933fd3170e55533502a2ae050ecfd31633fd3180e53e010e1443e11357,0x7b000b2b2661e12e3115252b088552020651101015b0040404fd3197024225002b0208338552020a0509504040404b42b42fd31a500292083382b4b54b4e02a,0xb4b42b4fd31a32b41b4e72b4fd30db4e04fd31b220483f9dfd31d2002300104400440122a1001e233133108119f6540100f22639f238161fd320fd30e19fd321,0x41e00112ac140fd2f800f9d3f1ec00c00fd20dc83304400440ac1c1a9933c1c19339c1c18001f1ec140f4300fd31d3212a8c8a22a2a2afd323fd3242020fd20e,0xfd2a23304400440f65f2333fd32133f657303700630031fd30a3313232e23e09fd325232fd3263e30620fd310029fd32703a2fd2103fd2d63c03fd3250303093,0xe0930304043539040439a33933bf3fd0343232afd2113fd2d7323fd32602030fd3213e0f23303040435040433fd2123e02370203e110301040404370343fd327,0x33a223033063202063003163362e13e34080013c1f1ebd320208030360404040433a2230330fd3206169fd328bd002323fd311bc300c03c1044004403bc3a33f,0xd2133e0933bc2a3220023f1e0440044033bf3fd2143e0fd3283014631fd329841061fd32a8f22639fd32b81]) c l6 n6
  have l7_14:=lSF2 rd7_14 761 rx6 (dH rP 1321 91 [0x3689811400413fd32cfd32d2020fd215fd2a36601300fd32e454fd32f0e0440a22a8008133133fd330fd3310fd3304bafd2e81fd332010fd3312a69fd333409,0xfd32cfd2e93f23fd334fd335c000c03304400440a99a9c1fd2169fd2d8fd2f1339e03939e140100fd336f2381940fd31600fd32dfd2ea3f9efd3382a218981,0xb50a22acafd0312a2afd339fd33afd031ca20023304400fd3294b54fd32a00f65f1efd217fd2a4fd2d9fd2f233f653fd328340e0631fd334f9e684003fd335fd,0x338fd33b3fd3339cafd33c10e510e010e012121e00c5001412b533002e032242e13232e1fd31233fd333fd33d2e032fd33e2232e0441f8b22001e061133b5b5b,0xd122122f5e44002e0b22e06f0d2b52230e12a2a0050e4232a0ef80f1e33f230ef20fd2f83393fd3340e330e03f5e0e1300a335350e430393fd33f03050e5353a,0xe130e03fd3350030e0350ef00a22183380e1223350232a3a0e5f4333fd3163f9e0e53f3c0e130e12a320e2303fd3403fd34103050e7503a0030e03fd3380e12,0x22a2a0e14402a2a202040040e3202054450440fd323bfbffd339054450545404040e12a2a050e2232a0ef80fd32433fd33a0e93fd2fe104f220019fd340408,0x103fd2ff1fd33ffd3415303b000b23b050031fd31333fd33b2e132323e0232b03340f9c0013e0fd33dc1b040100fd34239b053202055f9c3313fd33c040404,0x370243232fd33e3e0002320033033101010110e020e03b10e1110e01402120201133044004408221e033133113132370203013e0130304043704043952323320,0x2310440044032253313e0132002330440044012251e3331313180eda24183382e01800125100fd343113313e200301331e13130300301101e460033001e5330,0x1e10e1a1e03e10e6110e1a1e3b0fd344262fd2d36fd34550038fd346010301336633600fd218fd2a50e0110aa66c16e00e3aa6613366363fd219fd2a66fd346,0xc36ca620028804400440a22a063360088bdbd866813bdbd336006066166bcf0a6e1880600600aa010fd2d31fd3454001fd2d41fd346100440010e2114e0b0fd3,0x473361ea01100113361161e86a4e1144fd3474e3b44114e114144b224244221b4ab444b4212b04b0b54b014b0fd3444e214b02424e0fd21a44fd2a72424b444b,0x41e1b44b4420201e00301104400440a22110012670203fd21bfd2a833011004400144600a22a03301166bc611336116322322922983387e04da4611221120026,0x804400440a22a0330bdbd336e1114e064434e200664e02b0412002031004400440a22a8008fd21dfd2a911c36]) c l6 n6
  have l7_15:=lSF2 rd7_15 761 rx6 (dH rP 930 98 [0x612244220061161e1221e1a1e03e1115323313312211a1e0c1c111221a113313131e19c3181102022020330330a221e03313311303020235132370203013e013,0x30339a2323302202002310330322a3313e01302202002330330122a1e3331313182020113304408441a221e0331331c1c113132370203513e01303b9404353e,0x43439a2323320023104403443322a3313e013e02002330440144b8122a1e33313139c31801081620201e10220a221e401061e1217020101e30102021519a212,0x1106102002110220122a1e506102002110220122a1e061e6820021104400440122a21331151e7391e121721e2a120201e332110440044002201321c1c1120100,0x21e02100414500440022013321191e29bc200211210440044002202331e420201e3231104400440022013219c329fd3481fd349001bc0010fd34a10e1bc2120e,0x52252e10e7bcfd34b00212fd3492bcfd348fd34a50fd08d0b0520fd2aa18fd34cdebcfd2ab0fd34c100cafd34bfd2acfd34d1a2fd34e00121fd08e0010fd34f1,0x2fd34e2fd08efd34dfd34f5038d11fd073045b00e7660e04e12b04d16101fd3501630ef404a544248434110ef2040a4248434b060e14040e64024d140e040066,0x40e44024140066004006fd3516fd352ca630e021102a100f29ca8fd3548bf31bf8bfe0b03f2938fd355f9f3fd354d10404005b000403bfb01fd3578fd358fd35,0x90fd35738d1d108f9f3fd35ad13d108fd35afd35b803018d111fd35cfd359063fd1e8fd35cd105fd21efd2adfd34cd1d100d10fd3588d18fd35dd10d100d144d,0x1fd03822d1d1300836d100d10e08004422d1d1fd21ffd2ae8d1fd35b8bfd18164464e002af291021800181e00e144221e3]) c l6 n6
  have l7_16:=lSF2 rd7_16 761 rx6 (dH rP 967 73 [0x1282002300104400440122a1001e1fd3511e101812a100f29181161fd35efd35c140402e5fd3592212e162232e018232fd221fd2af992bf70209010104040404,0xa232de11de0330218001bdbd202080606604040404a232110330fd35e16a1211821e08f29810d181a21ca2020fd222fd2b0013004400440a2218008fd350fd35,0x2d1d1caca40401e0ca1e291e2ca66ca1b61120e0ca1182006001100fd35f610e764410e5a442110e1fd3551a2f2900112180010f9f14040b0a4036fd3605b0b0,0x55b0aa2e155aa2b4a4a453fa035b0fd360554084413f1e40144b23f2381f0330fa1df363fa2004aa4b00b0fd360b00330fd3630e9fa1fa2ac0f1e52fa1ac0caf,0x2352cafd0900fa2202018212002392002e004400440a221093360022bdbd899813bd990090991399698809009aa0220022fd223f0af0afd2240e0fd073fd035f,0xd2250202e110fd34b1202022102011044004402e11002e070202e20120044004402e1032021229212e29232e08232e5120026002044004402e10230229921200,0x20210044004402e18002e01e1919681e3c32121217020151122c21e0c24400440a221e10c21e022020221212170201221103305221033021212170201e02261e,0x4406440f0d22113306116010621212170201e022110220b822101102fd3641b652215221de2121217121e161e022fd3651e2b6dd221b2161fa3221e1f0a1e0,0x6122a2122121217121e122119221b8161e3201052e004410440a22101e2521721e061e071e26102202002e0033052210133100112e11e12002e004400441f0d2,0x21013311b6221161e201602002e00220b822101e1006116221e3b65221a221de5fd3671b6]) c l6 n6
  have l7_17:=lSF2 rd7_17 761 rx6 (dH rP 1584 27 [0x2112e0dd221b21615221e1f0a1e0b62211fd3681e2b6a221a221a22a2212112e09221b8161e452e11161e24216100221611aafd3671621def3f31e1de1101e70,0x14010016a12211a16212a16215fd36911fd1a51e4ca1e1611fd369010b240e0220e04b84410414b2064004e2040644164414e300404464248414a42484002742,0x4fd1fe4474474e12424242474416441fd091221e24e1242487417464248414821200c40070106020b2020b2010827020c4200200202020207221fd092221e22e,0x18720e082122522b22e30205221fd36a221fd36bb62e240422b222b20404228212821027121fd1ff22722725fd2da27b22e21217221b2161fd36c221e0fd36d1,0x1b6b22b22e2872172b222b281188212e2a212e2a2a2a2122712152252252a2a212152216161e2525285215281181e2d81e0fd36bfd36d1e56110015d81e0d81f,0xd093010ef103306331020203030352230e37070020202020202020220202020202020206331f0d22113316223e00082320ef22fd094221e28212e40202e3020b,0x9221fd36e221fd36fb6622b902032282120230227272dd21262dd2e2821221212dd262e21216161fd370221e0fd37111b6622fd37281188212d81e001001331e,0x2fd36ffd3711e33310010110eb30e0330335b9232fd3733e20e73032253e10e03003e00622fd374040452250404772726252b2616161616e027262dd2e0622fd,0x37581186225811862f0d2a2a2667727262a2a6161616162729292e08118811a4fd376422430fd374f0d2e4020fd377221fd378221fd379b62e10404622fd37a6,0x4042282128230212122722727262e212172216161fd37b221e0fd37c11b66272e28212622fd37a811882122002f0d21204400442e002322f0d2e3f0d2212e162,0x2f0d8212e2f0d212e262f0d2821227121fd2002272272726212172216161e26272821281182fd37d2f0dfd091f0db8fd377f0d18331e261fd379fd37c1e53310,0x1fd37e61e001fd37f01fd37643b8fd37af0d2b0b0b22b0b211b0b222b2b222b2811821212272272e2121dd221b0221e0fd38011b62e1821282126161e5defd3,0x801e6001011010012fa3255b9fd377b0a18252afd364fd367fd36afd36efd378b0b0fd381218fd382fd36bfd36ffd379de11f0a5fd3821b92b252b2b9fd374b2,0xa0b2402434b2b2f092fa325fd365fd368fd36cfd370fd37bb0fd38118fd3841e5d8fd36d11d8fd371116fd37c116fd3801f0a1e361e2fd385fd3841e0dd1fd38,0x6112b252b2fd372fd375b2f09def0aaf0cf0a1f0a1eb61e2511f0c1b91e001e20101e00e010eba10e010110e3101e0010110e6c20e55142100c20cf0e4a22a0e,0x4c2fd096d80800d80fd09780e2300170e432411010cf0e4122a0e51e00e1301e101050e210fd0980e1115fd09911a50e020e63b101e00e160e461421006050e2,0x6070e0a22a0e1f0906e0050060e06b2b0b25006010660e330e050e06c40e5306996060fd09a0e1b86b2b0b26b8b90060e23066b9020021002044010041401a52,0x12b0104301e03fd2de31e4fd387]) c l6 n6
  have l7_18:=lSF2 rd7_18 761 rx6 (dH rP 1175 83 [0x30200301e0050010b500110011001e5331e5fd3871cafd09b1e23fd2df31e061e0331e13145413b9114b541b8ba115fd38811a5441e133433411512e0fd3892,0x2b02e3121b424dc42b4fd373b424b542b4b044212e03fd2e02243241e1b4b4267020366fd228fd2b133012004400144600a22a03401166c36e233116e1336e2c,0xafd09c66fd229fd2b233fd38a6c343143b0ba4bafd38a0e524110e21070e0122a0e21e101e0050e010e01e0a50020e131100a5b9fd37df09fa35a210fd1d5520,0x205e0f09aab012211fd38bfd38c04400440afa32b021105353a05e06fd38b1fbdfd09df91afd38df0cafd09efd38c1fd09f20021212044004402252e10230226,0x2121102020020122050020fd0a00022b0220011002020292e012a044004402e3503202192434b2244b2b29321defd09ede5b9fd38d1ca5fd369cafd201202011,0x22110440014b54100112b021a03301e201e00500101e0a50020e131100331e13145413b9114b541b8ba115fd0a111a5441e1334334115110010fd38e0e11e101,0x50e111b2b011a50e110e210e21e1001e0010e1100101eb6100b10ef001e10050e2fd37e0e015fd3851a50e5a1510e9fd0a200fd38f1fd0a30e0b101e100fd09,0x30e2fd37f0e01b9fd3861f0cb90fd1d80efa0f0c1b910e9de300de1de0e1fd0a40fd3901fd0a50cafd2e8fd38aca10ca60e46441004cf0e74070e0a4240e1406,0x6050e030060e06b2b0b250060660e632020e6fd391221fd38ffd390002cf0e320e52e0b02240e110101e001e00e010e510e410010114110101e0010ef5061615,0x6e00e3670e1200a62b02540e165995050e060e060a65a50060660e120e13650e120e4212602050e22070e02242e050e26620e2226202620020e022b0220020e6,0x206600254b2b9fd376b2b2502292b2b29b5b2b25180e330e2330e04e1324494e234e1b4414414e5240e530eaa42434240ef20a42434240e14040e64034003004,0x3340e4403400330e140112020110101040404040202132288202022a0500404b4b404040202832e000a21844142236332233fd22b3003e062e0932e032e292,0x421bd100437fd3921bd10010bcfd393fd3941bd4143221bd11aabc1bd21bfca1101e8ca1fd3951fd396]) c l6 n6
  have l7_19:=lSF2 rd7_19 761 rx6 (dH rP 1056 49 [0x1041bd10e010437fd3971bd100113312233103013e013e1232fd3983340401bd4003fd395220102033223e1fd22c3e0031033fd39533fd399a12e01bd11abc2,0xe21221211232e03212a1bd2152fd3962e0152232e13b12e2bf2212bffd396bf2044001fd39a010b240e022002201fd39b0b2a01fd39cbf04b84410322010fd39,0xd1fd39e7fd0a61bd0d22b80fd3992414b21bf0e830e0330e2335b9232fd39f3e20e73032253e10e03003e00e140bc2030e21011bcbc2020fd22dfd2b366440bc,0x454bc0e0bc47410a22a03301441bcbc0010e1bc0430e420bcd2bc200bc252e0324422b02b024b042b0244b2232b02424e0fd22e44fd2b44e124243443b244b2f,0xa033fa04e1343434342020fd22ff022204400440a221abc33bc8522bcfd3a0bcbccafd3a1cafd3a2fd230fd2b51e1cacafd3a0ca110e5312403050e4322a0e11,0xe2300303bd030e0b9300310e1d80e330243103050e4322a0e83001310e130313103050e5353a0e43f210e01310e760bc1240bc050e5a22a0e110e0bc0030c40,0xe130393fd3970e13b23b80e330e03fd3a330e0808bd80e0b2800310e3338fd3a31320203310203104040404a223300431313e3ca3313113313e2131313345433,0xb93443353a4413344331332e51bb221fd398b424dc42b4fd39fb424b542b4b0442e44431331b4b42002012004400440322a4003fd23133136fd395bc33fd3a43,0x633ca33bc33fd23233fd3a56d26fd399c4033fd3a50e124110e5122a0e310e011202055aab012204400440a221aa0058522bcfd3a655aa8e098bd88a5a88b98b,0xc8b8a58a00310088fd3a61bf2e0020211221e0040404042e110022002212a044004402e2008221cafd396bc2002e01104400440122a1001e2221131313133454,0x33b93443353a44133443313310e21e101050e11b21a0e110e41e1001e7ca1e1fd3a43e0138fd3a71caca1fd3a21fd3a11fd3a80fd3a91fd3aa1ca1fd3ab3cafd,0x3ac11fd3ad8fd0a8fd3a5ca10e330344304050e434240e540]) c l6 n6
  have l7_20:=lSF2 rd7_20 761 rx6 (dH rP 1384 15 [0x49249fd39a4038fd3a80e332233fd3a902050e42e040e320e0101e00410e310e410e760bc1fd39b1bcfd3aa0e55a523240e12033292fd39b9fd39c5038fd3ab0,0xe1212fd39d02050e522422b020e52023262fd39d6fd39ec4038fd3ad2001a25144b80fd0a910ed142424340e5110410e32004040f14004301204241a4124e114,0x14e6214e2fd2f34e23b4440eb4050e24241434210e611200201100440044002202231e051a1e222182e1001e04f1441332002100104400440022013221e122a1,0xb4b4c8800140813008403d314004403e2838006331c23b492b49b4b44b44b4e344b4e044b4b43b43144b4b43e0b432c22322c2337223e42293e11223e20e1441,0x30e5a2230e610410e2f2100fd1d90ef201e10050e2b60e015b61a50e150e2a1510eb301e101050e210fd0980e1115fd09911a50e010e63fd3ae001e20e7a1150,0xfd3ae01e10050e2fd3af0e015fd3b01a500fd1d90ef7050e2a1510eb30313103050e5353a0e43fd3ae0e1113310e7a3350fd3ae031310050e4353a0ef6050e2a,0x1510ef60405040464a43430e44040033004010101e33304400440a161e2331c813316630013104400440363a331e0313313313e00ea414410e6404a4460e9303,0x2253e10e03003e0020201133022003308221e03313312002310220033032253313e0130e513310e430352320e51344010e5a2230e310e240011010e2404e0afd,0x3b1608001408c86fd3b203c2363fd2ce02004063008403d330fd3b3200fd2ec68981010303e3f03303106336363e10063df36336360e1fd1da0ef81ab2b2afd3,0xb4fd3b5fd3b6fd3b70050e4ab2ab2fd3b4c80b20b260fd3b80330330b8b2b2b899339339c16fd3b530303033c4fd1db963fd3b93fd3ba0303093e09339030339,0xb833b233033030063603303b23b833fd3b63fd1dc63393360b20b2fd3b79900fd3bb330330b8b2b2b8966fd3a33393939e1668e100b2b23188bdbd1b4b41b4b2,0xb2b4b21b49b4b2b2b4b2119b4b4fd3b1b4b4b01b41b4e0fd237b4b4fd2b81b41b4b0b0d2b4b4b0b4b4b0b41b4b0b41b2b41e1b41b4b20420b202fd3b8180fd2c,0xe20b20f8b02fd3b226fd239fd2ba2fd3b92fd3bc26fd3bdfd3befd3bf63e0627263fd3ba11922983381331bc62002303610600464500440a22a0340fd1dd6fd2,0x3afd2bb6bc13316e1bc6bc644bdbd44661133006b26b2b00fd2ec20b20fd3b32fd23c2fd3bb0ed40e0330449b9442fd3c043434e01414e154e0b94e0b54e0141,0x414344144fd23e4e41142442424424b44e1dc4e0fd3c04e0b54e0b024244244fd23f4e324140120012a4241fd240a4124414e01424e3b04e0d2443414144fd24,94042690908013585]) c l6 n6
  have l7_21:=lSF2 rd7_21 761 rx6 (dH rP 1301 1 [0x10e0401040e0114e0afd3c113303e1131313e1fd3c2fd3c3901044aab2b24b049fd242914149191fd3c293434933b049b04144191193443b033944fd3c14d2,0x4b0e04e23431414e0fd24344fd2bc143434431fd3c3331bb3434339c1200233001104400440122a04301e43131e2414113e0443b8441a1b01e0331c11331212a,0x1189221fd3c2c121291c11924241e333b444b4b444b411331313fd3c313313e31e33311001300133113e41331331313e0c13e19fd3c2c1c1339133131b4b4131,0x3e2fd3c3331331001313e54413134433443363a3313e0132932244231b444b4b444b43e09133113e0133131131331e13e693b444b44b44e5b444b44b4b44334e,0x3b44b44e0b440eda22344330e23e000b492b4b44b44b4e419b4b49b43b4e044b444b4b443b440e5330e0303e20ec30e1a223e044b49b42b444b4b41b41b4e044,0xb444b4e43b4443244221b49b444b4b444b423292424e0dc44f2844b544b02424b444b4b4b044d2b413314e1b44b44b44b4413143413313134343434e0a33b036,0x443441331ba33134433443363a44133133134436232a3892232329391331242413133b431b44b44b44b44e229322442331b0b431b444b4b444b44439133113e0,0x134424e024124424e22424e62424b44e02424b4b42e0b421b424dc42b4fd3c4b424b542b4b02321212e11144b4424b44b44b4e222b4b42b43b4e044b4b42b42b,0x4b4113323239313312e042413131331b44b44b44b4422332323bd9bdb02424229e019199b44b44b44b442213310013e013e3232b0331320201e0020310404040,0x43e0a523243e04330e740424943430e040033400602624040414818060226324040fd24532632363223e12263e1fd3c53363313e160e740464a43430e2400334,0x3113e1633fd2463e1163e160e73036393e10e230033003063e2fd24833636360502524040fd24963e06b269b0d2414954b0c3b063399b011b0e0b4e3fd24af9,0xb66404018340fd3c6661e1336fd3c6f61f4011ca6c361413c301f033fd3c63e31313133661001633c11e3ca631303e3fd24c3e013c33636611663366003366fd,0x24dfd2bfc1fa16e133060226324040fd24e32632363223e12293e1fd3c73363313e160e740464a43430e24003340e83036393e10e2300330030060262340fd25,0]) c l6 n6
  have l7_22:=lSF2 rd7_22 761 rx6 (dH rP 1115 18 [0x36363e260e1fd2513633636336fd3c8336e13e1fd252fd2c06bcbc6bc6fd253663fd3c8df363fd25463bc3e3c33fd2553fd38a3633ca99663366336e1fd256fd,0x2c1c3fa26fd3a5ca3fd3c9363bc3e1c33f623cac3fd3ca3e1cafd3c9630e660e1330e330e3322a33440ed322a44330e530330e33e00e24030e430330e0300330,0x330e4aa4949104499d2fd25899fd363996933b03b033b04b0533b23e14343f963fd3cb3e063fd3c963fd3cc3e1fd25a320200201040404043b0a2243e0446422,0x325184040b0fd25bfd3cafd3cb4040b061c3403e0c36010203e0223e0b133fd25c3031033c33e1b0fd3cc3b23322330033fd25d33b0c88001e09fd3cd0d163fd,0x349020043008f02d10fd3ce200fd34e981212a1821e08989396988bd989fd3cfa8a95998899b9a9a95b89b86a9a9e08aa8e09aa9b866b8a6bca31bdbdaa8a8a1,0x18e298bd88a5a88b98bc8b8a58a882f422aa918fd3d0fbdfd3d0fd25e9e11b13911991991fd3d19e162fd34920a9fd052b8b0a2fd3cd29fd25f9182fd3d229fd,0x3d39fd3d4bcfd3d59223223933611893b1398fd3cf1221962002231a04400440122a985392afd2609fd38dbc119e06992f422aa918bdbd2211bc3f0a361199b8,0xb82fd34e20a9fd3ce2fd262182e04242112e0122424fd3d62fd3194242212322002321104400440122a1231e620201e14104040404a242100220202120022120,0x18c0b4ab4c0b4e04433c0b4e44b4e42b42b42b424f3c4b4322b4e3c3b4b484413312e292e23292e03282e512920110aa044004401163395e1a11abf9b4b4fd26,0x49fd31bb02020a45104040404a2428002214a211414113e0443b8441a1b01e0331c11331344131344334433b03a3313e013101011010d216e0161101a0a1b21e,0x70010610110a101b21a1e366161e320201133022003308221e03313314100413c1fd3d721a021ca1e5ca1e7fd3c61131e0de1e6fd3d01e2a00fd3d820ac0fd3d,0x924b242404140841ec91c2161619161fd3d11e7c219161616191e2c2fd26519fd2c21fd320161fd35e199191616191919c29c29e2c36960c8800114e00401040,0x404e00440a4241004]) c l6 n6
  have l7_23:=lSF2 rd7_23 761 rx6 (dH rP 1416 23 [0x1100330011663e101030339339f03c80e199c16c88010fd3da11408030618b20c8800112e002010201104042b204402e0410022020180fd3d9fd2678001b0ac1,0x11202010301e104040404a2241001e00011a1e033113301030339339fd268c800a66a99c162020208c8f1e2a20201e20301e104400440a4211001221e300221e,0x3131e033122fd269fd2c301030336336006226e08010813418a00fd3db20f5e0ac0fd26b92fd3dc29c0c04b2422bf324040fd26c32712152772772772e2121c,0x272217fd3bd1fd3c71fd3d3221e27272e2872172fd3dd22fd3de8118821227732323232e2323221212372772e2321fd3be331922113319223e282327323273fd,0x3df6334fd3bf331fd30a33132323232e0fd3e0223e39fd3e1232fd3e23e22121227227e0fd3df2e27321f143223fd3e3331fd3d422113313232e23232fd3e4fd,0x3e522fd3e63e282323361163223229229833877273fd3df2361616272622bc81187fd3df761166227622bc811821212272272e21217221bc221e22e182128212,0xe8fd3d52fd3592212e162232e018232e09212e29232e08232e69221272373363193e02232293e12332e17323139332232293e1733793322339332e7322322323,0x2e03232232e1fd3dd92fd3e729fd3e06c0c09191993232e03383383223e02e5bc3bc2212e332e032e03232e31262e072e0fd0aa292e03282e36e02e232232bf3,0x23139322322393e1fd3de33bc32320ef91a15113310e5a3350efa070ef00a151e20e5a1150e84bc4410e64040034343670fd3e8110463fd3e903040040340404,0xe05004404243034044334e09370163fd3ea03004320fd3eb110463fd3ec03013933933bd3e083e003003a3200203202042450044042e003202e03220fd1e00ef,0xd0a151e20ef40a115fd2786fd3dc0fd3ed104363fd3ee030fd0331199339969bd9e0889900aa2002011004400440422a0330fd279969e033620c23363202004f,0xd03efd27bfd2c520206bc01016e1060404650404a234bc336033099116644330e34a4afd27cfd2c6bcbf6e1331e9ca1e2614b2424024422b02b02442244b2232,0xb02424e0fd27d44fd2c744b544b024243443b2b044d2b263364e1343434349e3bd9119e08114040443040330440044034240430440630063fd3ef11300640313,0x8b20339202022302039044004402e0402302330063fd3f011200239bdbd202060806e0996040404406a52324033033063006fd27efd3f11320026008044004,0x4033462b0a0330bde06e433]) c l6 n6
  have l7_24:=lSF2 rd7_24 761 rx6 (dH rP 1182 95 [0x22002d333fd28010121020b643460046fd281260f2240b20fd3f20fd3f32fd28212fd3f42f2920a9fd3f5afd3f62fd28380220200233033012291181e181133,0x1313184fd3f2004f22639fd3f7812fd3f5102f29181a00fd3f820ac0fd2844b24240fd2850fd3f3200f226189810b20b2fd3f9989900fd3f4330330b8b2b2b89,0x66fd3a73393939e10fd3f6200f299814e004004010404e00440a42480044907100fd3fa961813e30e196df96fd3a89e107100fd3fb049fd3fc11812e00200201,0x4042204402e04800202100fd3fd9181fd2879202003010404040499a224800890100fd3feb0afd2886981fd3ff9933939300aa96fd28996fd3ab9e1339cafd2,0x8a9fd3ff9fd400ca99339e069ca2002031004400440142a8008fd28bf64fd33266fd3ac66ca6022002402a689f2381fd4012266002266fd28cf416fd3ad3e1ca,0x6e0fd4016e2998ca336e0cafd28ef33fd3336fd402ca6363fd3c966996ca100fd40381e0b111c3191e7c318961eecab61e28fd28f11fd33b11ca1e0fd3cafd40,0xfd40211511b11e481c319960e560e15050e2f8b070e0a22a83380e1fd3e8fd3ef50202088bd34404400440322a0330330e45050e1fd4040e2a22a83380e250e,0x2aafd3dafd3fc0550e95050e4a22a83380e122fd3ebfd3f0202022bd32204400440322a03e10033930e580e18050e4a22a83280e1880e41050e4122a23310e5a,0x1e0010e290e090e0fd2900060e15050e2f8b070e0a22a83380e1fd3edfd3f150565b2fd291b25b2e165c0b0c05fd033fd3ffb22885b0f42c05aa0050f55002fd,0x292202088bdbd8804400440a22a0933600899833c0fd405c0e05f42c0e044c033c05c0c0f97c0e05c0c03e1fd0abfd40022c0c0fd294c833b0b044c13539b0b0,0x3393fd0ab39b0b00e42050e22070e02e23280e120e02e052e0b22522fd4062e2b2282e1fd03efd401a200c40fd15e00242e2fd4062e2c02e2fd4072e04f3c423,0x22dd22fd2952e032232b0fd3cbfa0fd40222b0e722fd296fd2ccfd33db022b04fd4084c13ba36b0363fd3cc63fa036b0c80e8fd4090e2a22a83380e350e680e1,0x8050e28070e0a22a83280e13340044204400440424104344004e1110e810e2122a23310e5a1e0202022fd297f022204400440a241a63368522660e580e8a2218,0x3280e1882002e004400440022001331002217fd2981e3fd405fd4070eb2e23210e1fd2990e1220b2b061c34133fd408]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa l7_9 (LNa l7_10 l7_11)))) (LNa (LNa (LNa l7_12 (LNa l7_13 l7_14)) (LNa l7_15 (LNa l7_16 l7_17))) (LNa (LNa l7_18 (LNa l7_19 l7_20)) (LNa (LNa l7_21 l7_22) (LNa l7_23 l7_24)))))
  have n7:1594=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1594 rx7 (dH rP 4542 76 [0x277b117bb2277d6272726262e27121f1617f012272272772672e212197221761619221e29292e282129229811882122770e2275be25070b3006c62700252b02b,0x25271b1271b6270e1f010070070e120202020e0220e01605221e20e2202020202050108821200bb0e6201001f17001f1810f0101050e210f0b0e1151a1e10e1,0x1700f120010e6a221e2007b10ef6070e050e270e02e21210e1f1f0ea70ef60a2120e270ef1050e050e1b1b10e1b6f130e3f010e1f040eaf070e9a151e20ef20a,0x115277155277b327e0f2df1927e0c4f2e252f342725271f46271f2f15f4727152277d6272725252e27121f35772217c41f6a15221e27272e2821252258118821,0x2277be0077d607070020020e220202022770e277f36f6b27070f25272f6c272b9271fa4271f4800f6d270e3202027020f4901f6e0b9221e2020b90108821200d,0x6be0cb0b307070e270707077070e2707070700f6ff4a0b9b3b3b9f37f20f38f4b0b30b90f4c0fd0afb9b3b9b3770e074f2d470f3620724770f300e07f4d7ba73,0x3f4e0f707077f7177272720207fd13700f4f1f721f1a10072720202e0f5022f518118fa55fd13e2f522f535811827717f0b27277f1927277f6b77f30b7272f73,0x272f39271f74271f7517f7627172277f77272727272e27121f78772217fa61fa71f54221e27272e28212f79fa822f7af7b811882127070e0faa00fab070c6070,0xc64700470070707fd151030fac04400f7c4b54c50c5b5f1b4b50e1bafd155fd156bafd15733f7d0fad070b50700450045040404044770f7e4b50fae4b50fd15c,0x4b50fd0b14b5bab55b34b0b5b5b0f55453b64b13b14b5ba33fd04e7fd15e7f0b77f2677f567c67c67f577f7f7faff587f80fd166fd16777f81f59b5c5c5f82fb,0xfb1fd16dfd16efb2f5af83f5b7b57fb37fd04d7f5c7f847fb4fd177b5fb5fd179b5fd17ab5fd17bb5fb6fb7fd04efd04e07c60e210f3a0e4205010860e170c4,0xe470f30207b8b2b2b86bc760060e0fb80e360e11f5d0e320ba01087f307c60e210fb90e220ba01082770e2277f2e27070f25272b02b02ba271fd182271f8500,0xfba270e177fbb0707202027020f86002200ba221e20202020282120e2b70b70e2b00b00b70b77070e0f8700f8870b0070700770bab0b0baf89f8afbcf3b0b007,0x707bab0bab02e052e0f342e0f6c22f4df7322b2b022722b02e052bf2fd18d2fd18e2e1fd18f2e20202fd19022fd1912f312010202020fd1932e018212252522,0xfd19422fd195252b22722b0227202b0202525b922b9b2b0b0b25fd19622b05b0f322b02055fd198bfbffd199b22b22e30252025b92b92b222b2b202b020b2b0b,0x2b0b2b02b0b052b05fd0512b0b62b0b0b12b02b07155202b05be252b00b320b2b0b0c62b0b2b00b72b0b02b01b12b01b62121227227252b22e21217221b21b01,0x5221e2b22b22e28212b2b022b0b281188212e0b02002021202200250228212e1a2e052e0b922baf3922b8ba2252e072bc2f3d252e1fd19b2e2522522127717f3,0xe20275be2cf270b32067c6c627670b72527b0cb2b0275b317b6212122722727262e212172216161f8c221e0fd19e11b66272e28212622fd19f811882121e1318,0xf46113fa4113f7431bcfd1821bf1bc2172371e0b61e28fd1a011217212170201f0e81e20102020108228212e011b1127010f0e201e0022001808221221e38f2f,0x118f4811f4ef75116f851fd18d1f3d21712171e28fd1a2112172181e02217101017101b11b11f5f80158cf10801b58b510851b08b0151771e28fbd18fd1a51fd,0x1a6161fd1a71fd1a8171171fd1a91816161fd1aa1fd1ab11b611fd1ac168fd1ad8fd1ae8fd0b2881186fd1af6fd1b0811881fd1b118b610e010fd1b201050e21,0xfd15e0e1151a1e10170e5fd1b30e0f8d0e11010101020e6a221e20e550201010070070fbe0050e270e02e21210ef92a2120e01fd1b6bbfd1b705f4710f6d0f7,0xf7610fba1fd18e151e277015001605191e2007070e250501fd1b8010bb0e250501050c305010651162770e0277fbf0077faaf2627070f87252fd1942725271c,0x7271fbd00fd1b32700f12f1f077070fc0070fc1270fc2270f8e270f8f270fc377001701fc405221e20e12020870170020501088212f12f1ff047fd1c1d67f71f,0x777fb8fbb7fd18f7fd19b7fd1a07fd1a2d6d677d6d6fc5fc6fc7fc8fd1c6fc9fcafd1c9fd1cafcbf90fccd67d67d67d67d6d67d6d67fcdfcefd1d0fd1d1fcffd,0x1d3f27f27fd1d4fd1d5f0ff0f277fd0b3077d60020020e220202022770e277fabf5627070f88252fd1952725271c9271fd1a500f8d270e3202027020f9101fd1,0xd705221e202050108821270e15050e270c60e170fd1d8a55a733fd1a60070e0fc00e55070e010f1a0010e3201005fd1d9002fd1da0801007fd1db0e010f3a0e4,0x205010860e15050e270c60e1ab2b2a6bc760060e0fc10e360e010201020e12050e220f570e12e20fd1dc2bf2fd1a70020e0fc20e020e120e0f310010e5202180,0x1002fd1dd0e02020e62020220e12050e220f7f0e12e2bc2fd1a80020e0f8e0e4220e0212277b1272717f07227227277fd151faf27672e217b12717217bb27172,0x277d62cf2726726722722717f0e7722176161fd1de221e0fd1df11fd1e06272e2872172622fd1e18118821210e11050e210f580e1151a133110fd1e20010e0f8,0xf0e010e1f0e0010010e580022001fd1e30e01010e62010210e11050e210f800e1151a1e10010e3fc30e0f910e11010017001001fd1e4fd1e501bb0bb10070cf0,0xe31011770e18f3510f490fd137f78facfd1661f140f861fd1901511b11b1100180e016051fd1e61e20e280801080fd1e7050108811890e170be2050e370be0e2,0x70fd1670e15b975733fd1a90e0fd1e80070e1970e0d60070020e4205010810e652258f60fd1ea80bd070e070be0e370e470e02e28280e9d60ea70efe070e5825,0x20150e0fd1eb0e07020e4205010110e110f1c0e210f810e11b91513310e0170e0d60010e210e25221e20e150e1fd1ec0ef2070e070f1c0e370e02e21210ee70e,0xf80821260e1f1a0f1b2070e3c40c40e2f4f0f7c0e1b8b2b2b86bcbc60e0fd1ed0070e060e0fc500600f3f0e070e0fd1ef0e020501080010e0fd1f0fd1f1ba011,0xe014db410f6f014b5410b70e01b019133101101c2fc61e1202011001010e0ba1e00202f3f115fd1f2212fd1f31e24276f3ac60e3260fd1f406270e022011522,0x58118660e0f6a4d74f6e0f4a0f724c54f5d0b7bab0b0ba63360660fc4f08fc7f08fd1d7660e0110babafd1f5f92f93f9401c60e210e4205010110e110c40e210,0xc50e11b21b81e10010e0fc80e110e21011952a5f315f3225b00a0aa55a5ab95b9b8f54baf82babab8baafd1915fd19655a5f8cbcbcfd1aa205fd1f92570a59a5,0x5fd1c655fd1de52202200ba5011851fd0b6158fd1fa55baba1221fd1fbfd1fc5ba2e012e0f002e0b322fd155fb022b2b02e352121212e1fc92e0020212212e01,0x20202020fd1fd221212e0b022b3200225220fd1fe02272502200fd1ff202e01282e052e0d92e0b322fd156fb122b2b02e0b02e0b32bf2fd1ab292e1fca2e0fd1,0xe62e112fd200211fd2012002e0022001baf28110fd203151e7a5115b911bafd16d11b8ba151a1e65fd1c91e1511ba12121e121711b12170101e18d0118f3711f,0xd157fd16e116f891fd1981c11e0b11e0b6201fd20421701e28fd1ca1e3022001808221e0811fd1f51e531c2be113f20113fb2316f8a1bf1911fd19e313b11e0f,0xd2051e2c2fcb1e1fd1df112170201f95f601fd1f01fd1fb1e401fd20720217010fd2081bd52121132711f5f300127210fd20901271102200bd1012251e331d3d,0x5113f38113f5a316fbc1bf1bc113b1311fd1ac1e2d3f901e1fd1ea1fd1f11fd1fc1e4fd20a127010bb21102200f051012251e58d4118f4b11f7df83116f3b1fd,0x1991911b61e0b11e38fcc1e1fd1e011811f921e2890e370fd20b2070e170c40e270fad0e1b8b2b2b863360090e1fd20c0070e0d6006001fd20d0e520501080e1,0x20e27c40e1270e0fd20e0e07010c40e2205010890e170c40e270b50e15b2b25733fd1ad0090e0d60070070e57072020e320fd20f2070e12050e220fb30e12e23,0x2fd1ae0020e1fd2100070e0d600200220e7202020e020080e380fd2112070e180be0e280f5c0e18b98583380080e1fd2120070e0d60e0870e01bd0e180e52050,0x20e010e31fd2130e1270e0fd2140e0701010e42080210e110be0e210f840e11b91513310010e0d60e0170e4190e15050e4fd2150fd2162070e1f500f7e0e1c0a,0x5b2c0b2b0a6bcbc60090e0fcd0e560e11fd21705fd2000e4501080200fd2185220e024f06420b3024b5420b02e3724b024b022ba232fd1af0c32022fce2e2020,0x2fd1e700baf93ba2212202020202520082120e12fd2190e1270e0fd21a0e07001fd21b00fd21cfd21d0e070e0fd0be0e02010820e120c40e220fae0e122ba2e0,0xb022bc260020e0fd1d00e320e1f94ba20e222ba425b2fd21eb0455b22b02002511fd21f022022008118950e05454b90b90f514b54ba0b0ab2b2afd19f33fd1b0,0x59055fd1d155fd1e150e020280e180c40e480fd2202070e180fd15c0e18b28b883380080e0fcf0e380e11bd0e5205080100110e014f11410f4c014b5410b71b,0x1bc133121714b124711fd22101101fd059fd1d31e32170201fd222001e10202010181521200]) c l7 n7
  have l8_1:=lSF2 rd8_1 1594 rx7 (dH rP 3469 9 [0x88aa88a5a88b988bafb688b8ba2a588fd2232878a5a58a8e1a58a88fd1d48820208e21bd102020ba08112e0112e112e0f2a2e0b3223fb722b2b02e0b02e0b322,0x3b1221fd1b122722b022b022fd224212e1fd1d52e212270202fd225221e02210202fd2182020fd226212e112070070b10050e42e21210ef92a21200bb0e0b10e,0xf10f010e6a151e20ecfd2270ef60a11500fd1b30e4f040ed70e8a151e20ee50e050e0fd2280e0c70ef60a1150efd0f8d0ec50e370e2a151e20e650e050e0fd22,0x90e0c90e7a115101e20fd22a01050e210fd0c10e1115fd0c211a50e010e1f070e31020110e5502010e010e2101e20fd22b01050e5151a0e010e310e020110e55,0x2010e030e840c60e140464a4146060e3600400660e5ba0b006030401001aa95fd22c044004401161192925e222a11afd22d95225b25c3b25225fd22e5bf5b4b,0x410101e9fd22f04400440a161e361fd22d1e1c81816161c11fd2301e3001e2fd23104400440161a1ed31d336331bc1bf113310ef01bb0a15113310eff05b30e1,0x5fd2320e0b60e0b100a3350e6c50e070eb50e0b00e0b50e0b10efe0b50e056c3563360ebb50e453360eff0a2210bb01e10ef3150a2120b60e0b100250e1252b0,0xa52b0a50025250e1a52b00e22b0a52b0a52020e050050e12002002020022009b00a2b02a5fd2309bf90e2202020200200a0b00b0a2a2010e5fd2270e11e201e0,0xb10e5a1510e75050e110e21fd1b8010fd2271700170e1fd22800fd2290e110101001001b11bb1b1170180016051fd22e1e0bb11b600158cf0e11b58b500851b,0x8b0150e58080010080fd23305010881180e11e20b60e5151a0e010e510110e5505010eabb0ef1050e0500b60bb0efe0a151e20ef20a1180c30e92004c34410e,0x3b00e0b50b802004ba0e14b00e0fd233030e7404006414010e91014410e5bc0b00103004fd2340e14b10e7404a446002121e5010221e33223b233152211331e0,0xfd23502012b00100404560404a1e051e02770e2275be25070b30077c6c627070b7252b02b025271b1271b600bb270e177d607070e1202027020f0e00220e01f3,0xf05221e20e2202020202050108821200bb0ef8070e6a151e20ee50e050e0b60e0b10ef40a115277d6155277b3276fd236276c4252fd2372725271fd238271fd2,0x39271515f0122722725252e212197221761615221e29292e282125225811882122770e0277be006fd23a2700272fd23b272b9271fd23c271fd23d270e1f01007,0x70e120202020e0220e01609221e20e220202020209010882127070e0be00cb0e17070707007700bbfd23e0b9bbb3b9fd23fbbfd240bb0e270707070b30b90f,0xd2410fd0c3b9b3b9b3670e064fd236460fd23a2072470e16c36c363366006772e0020e01100610202e211522581187060e0fd24200fd24307007047004700707,0x6030044004b540bb0e14c56bbc36c3663360e34500450404040447704b50fd244404b50fd0c44654b06b0453b64b13b14b5633660e060c6060c40e5207b8b2b,0x2b86e20e9160e010e5205010820102e052e0fd2372e0fd23b2c32b222722b02e052bf2fd2452e092e20202e01502102029202092e018212252522fd24622fd24,0x7252b22722b0227202b02025259229b29b0b252b025bb55202b09bbfd2489bf9b22b22e302520259292b2b022b0b2b202b020b2b0b2b0b2b02b0b052b05fd0c5,0x29b62b09b12b02b07155202b05be252b00b320b2b02b0b202b0b02b01b12b01b62121227227252b22e21219221b21b015221e2b22b22e28212b222b281188212,0xe1a22b02e052e0b92c32b82252e072bc2fd2492e0520202e152202e0102200250228212522127717bb20275be2cf270b32067c6c627670b72527b0cb2b0275b3,0x17b627121f0122722727262e2121922161619221e29292e282129229811882121e1318fd238113fd23c13361bf1bc2172371e0b61e32e002081e101102020108,0x8212e011f161e1b1118fd239118fd23d16161fd2451fd24921712171e1202011221e0081e0022001808221221f161e0fd24a1710171018f6118fd24c1fd24d16,0x1fd24e1fd24f1711711b11bb1b110fd2501816161fd2511fd2521e0bb11b680158cf10801b58b510851b08b01517768fd2538fd2548fd0c6881186fd2556fd25,0x68118811810fd1b210e11050e5151a1e10e020e6201001f62001fd2580170e3f960e0fd25a0e110101010e6a221e2070fbe070e050e42e21210efb2a2121f01f,0x1fd1b70e15f015f04150f01061019151f011e0fd24a1770e610101f0101f01015001605191e20e250501050c30501065116277d60e0277fd0b3007fd2422700,0x252fd2462725271c7271f61270e1f960770e120202020c27001701fd25b05221e20e12020870170020501088212277fbf2770e27fd2432700252fd2472725271,0xc9271fd24c0770020020e22020202270e1fd25a0e120fd25c270202001fd25d05221e202050108821270e15050e5207070fd1dba55a733fd24d70e9560e010fd,0x25e0010e3201005fd25f002fd2600801060fd1d860e15050e520da0ab2b2a6e10e01060e4205010860e810201020e12050e52e20fd1dd2bf2fd24e20e4fd25c0,0xe020e3fd2610010e52021801020fd1dc20e12050e52e2bc2fd24f0e02020e62020220e52002110e11050e5151a133110fd1e310e310e310010e580022010fd1e,0x210f0e0e01050e5151a1e10e01010e62010210e7100905050e090be0e55995933fd2500e2970e320e4205010810e6522589fd26280c2070050e070be0e52e282,0x80ef2270e582520070be0e270e070e62e21210efd282126060c60e060c40e5b8b2b2b86e10e160e360e070e0fd2630e020501080010e066c30e120020e022011,0x522581186f3f0e064d7460fd23e04406b0b0ba63366006fd25bfd25d0e0110c36e0c369595fd22caa55a5a95b9b8c39b8a55a9bc9fd25120209aa5e02202200c,0x35011851fd0c7158fd264559c312219fd26556225200225022009202e01282e052e0d92e0b32c32b22e2bf2fd2522e092e312921e1fd2311e18d0118fd23f161,0x61fd2481c11e120201e5022001808221e081161e3fd22f2002110220061012251e331d3d5113fd24013361bf1bc1331e4fd262161fd2651e290e390fd2662070,0xe190c40e5b8b2b2b8933690e7190e520501080e120e29c40e1270e21090e2205010890e190c40e55b2b25933fd25390e390e59062020e320fd2672070e12050e,0x52e232fd25420e7220e7202020e020080e380fd2682070e180be0e58985833880e9190e180e5205020e010e31fd2690e1270e21010e42080210e110be0e51915,5151723153]) c l7 n7
  have l8_2:=lSF2 rd8_2 1594 rx7 (dH rP 3811 33 [0x90e15050e490fd26a2070e4a9b2b0b25a5969690e5fd26b0070e3190590e450108020065220e024f06420b3024b5420b02e3724b024b022ba232fd255200c32e,0x2020e0c3e02212202020202520082120e12fd26c0e1270e31bb006fd26d0e070e0fd0c80e02010820e120c40e220fd2440e12e0b02e0ba262620e96620e22264,0x25b29b0455b22b020025119022022008118950e0545490b90440ab2b2a933fd2569005e00e020280e180c40e480fd26e2070e48b28b8833880e9160e52050801,0x110e014f11410fd241014b5410b71b01bc133121714b124711fd26f1001e22020e01e1020201018152120088aa88a5a88b9868b82a588fd2702878a5a58a8e,0x2aa58820208e019102020608112e0112e112e0f2a2e0b3232b22e0b02e0b3232122722b022b022fd2712e012e2020221e0221020262020fd272212e1120efb0f,0xd2730e9c50e1b5070051fd274113310ef01b00e050e0b10e0b5533bd0e2f1b0ec5fd2750e15b30e1b1b10e1b6f050ef10fd2760e7c50e0a55afd27733fd2780e,0xb50e4a3352020e050050e1200200250025002020022001b00a522b01152b02b0151e10e220200250025020200200a002b000a5010b00e0a212152b0152b00e2f,0x320ef0050e1b1b10e1b6cb0efc0a22afd279bfbffd27a0ef20a2a20e2f5f0ef1050e0500b6f130efc0a151e20ef20a1180e010e61010e41fd27b01b60e0100fd,0x27c0e01fd27d0e31f070e21e50e7150e5a115a1150e4f170ef1050e0500fd27bf130e3f010e1fd27e0eafd27d0e9a151e20ea50e5a115f170f620e0fd27f00fd,0x2800e15050b1b10b10b105500fd281fd28205fd283fd2845b1e10e25050b1505b10fd285050b10b15b15b10e01b1010e61010e11fd27b0e11f070e5100fd2860,0xe01fd2870e21e10e5151a001e10e5a1150e2fd27bb100f180ef1050e050fd2870e7f010e1fd2880e91e10e5151a0e5a1510e9170017001010e0fd28900fd28a0,0xe110101b6001f2100171b11b11f3e00851cf0e16b51b50015b6b01b0550e1180016051fd28b11b61fd28c1fd28d1b60e2808001500850fd28e05001fd28f008b,0x6851fd290158b6b60f210f180fd2580e0fd29100fd2920e15050b6fd28cb6f9705500fd294b605fd295b6505500fd296fd29705fd298fd29950e25050fd29a05,0xe270ef1050e050e1c7fd27f0e1fd289fd29100f12f1f0e1f960e950e050e0fd29b0e0fd29c0e9a151e20ef40a115f12f1fd60b30e0f040e25050fd27cfd27e0,0xfd286fd288f04f0400f04f040fd29df9a05fd29ffd2a05fd2a1fd2a2fd2a3fd2a40e15050f04f040f04f0400fd2a5050fd2a60fd0645fd2a75fd0650ea70e850,0xe050e1c9fd2800e1fd28afd2920e0f040ef60fd25a0e6fd2a80e5a151e20e5a11501fd22b0e020e6201001b1001b6101e101050e210fd0c90e1115fd0ca11a50,0xe0170010e0fd29b0e0fd2a80e11010e010e011001fd2a9fd2aa1770e3fd2730fd2760010101fd27db1b10b11fd28711bb1f01105fd2ab5f04150fd2ac06fd2ad,0x10fd2ae1fd2affd2b015fd2b10e1150016051fd2b21e0fd2b311fd2b40e25050010050fd2b5050106511610fd22a10f071e101050e5151a0e220e6201003b100,0x1f210e0100fd29c0010e0110e3b10e3f0e0eeb10e4bb0ef20f070e5a151e20ef20a1150e010e3b70e0c5004c60101003fd281001fd2960e0100fd29d0e510e04,0xe0110e244a544fd2b6fd2b7414140e040b74070e540fd2b80e3404fd2b94a414bd0e0f3f0e4c50e0b70b00ba003fd282006fd2970e0600f9a00600400fd2baf,0xd2bb4011225221b21515221e0fd2011e0fd2831e0fd298212115fd29f1e00101e0a1e30404040451e220091b321b0500150e091fd2bcaa0440044011bd11bd55,0x225225b2fd2745b2512b0215b355bffd28455fd28bfd299252955fd2a055fd2b25a11af9bf40b4b41101011b101011711c818161fd2771c11fd2791e1b11e0b6,0x101011fd2bf01e2fd066fd2a11e304400440a1bd1e1fd2ba1f9b1e531c23633191bf1e03b1311fd28c11fd20a1e2c2fd2a21e1fd2b31e1fd2c0010101e301040,0x41504041bda11fd2c11130011f3e317100110e011fd2c211044004401bd1a1e331d336331bc1bf1e03b1311fd28d1e2fd067fd2a31e7fd20511f0101001e0044,0x4401fd0ca1a1e3918161fd278191fd27a1e1b11e0b61e2c2fd2a41e1fd2b41e0fd2bb1f401e2bd0e020e350e050020b80e14b00e14ba003fd28500fd28efd2,0x9a0e0c300fd2a50e5fd2b5004fd0cb4410e640400bd4140e010e6101003b1001fd28f0e14b10e14fd2c30e0100fd2a60e11004fd2c40e214410e4404a44fd2c5,0x11223223b23315221e03b1311fd29001012b002011fd2c6212115fd2a71e5fd2c7010101e304045dd0404a1e051e1501504500450e150050e110101010e344,0xe0440a151e20045450e1454c400a545a5451b6451b1450e2404040404040404a115450e1450e245450e14c4450045154515451b1451b6150150e05505050e11,0x101010e0440e0440a151e20e2404040404040404a1150bebe07070e250507077070e2505070700f63f6405b3b35f41c9c9f330ce050c90fd0865c95cb0ef41b,0x50e350500a55afd2cc33fd2cd0ef9050e2b50e350e050e050e05a3354cf0e145453bb453fd2ce00454cf0e14c44500453545350e01010e050050e11010150350,0x4400440a15113310e240400400404040404a3380e040400f630e0b50e0b70e1450e145040404040e940e0330e244a5442fd2cf434340e04054050ea40424a43,0x430e040400f640e240404040e24003340110104150104151e28f411fd2cc161c81c11e1202018113304400440a221e033133131313133c93e29393e103043503,0x43513e0132370203013e01303040435040439a2323e00034534530020023104400440322a3e01313133c93e2bf3bc3e113e2131001451451002002330440044,0x122a1e68f331fd2cd1619191e281e1331313180e040400c90e0b50e0b7040404040e1450e1450e714410e4404a4420e5fd2d00e0fd2d10e0fd2d20e3cd0e050,0xe0c70e0fd2d3070efe0b8221e20ef4082120fc00ef30500fd2d40e9fd2d50e1fd2d60e2fd2d7a55afd2d8fd2d9fd2dafd2db0efb050e2fd2dc0e25fd2dd0e15f,0xd2de0e0f660e0c700a5a50e170e070e2fd0cd0e150e070e070e070e070ef0070070eb5221e20ef4082120e3fd2df0e0fd2e00eb50e050e0c70e0fd2e10fc10ef,0xc0fd2e20e0ab2b2afd2e3fd2e4fd2e5fd2e60ef0050e2fd2e70e0ab2ab2255251fd2e8251fd2e9255fd2ea00b85cdfd2eb25050fd2ec0e0251c7251fd2ed2702,0x50550e352500270205e0001501cd0a221e20e12020850150e0200a0108a2120fc20ec50ef30a22a0fd2ee0e2fd2effd2f0fd2f1fd2f2fd2f30ef7150a2fd2f4,0xa520f440e0c70025527152715255b300a5270e227152715270205055005070250e15202055001501fd2f50a221e20e12020850150e0200a0108a2120e3fd2f60,0xe0fd2f70ef0050e0c70e0fd2f80f8e0ee50f430eba22af22fd2fbfd2fcfd2fd0ef60a2fd2fea52277271fd2ff271fd300277fd3010077f66f6627070fd302252,0x7f44f4427275fd3030e027020fd29b07700fd2d407027020f4300c7270077001701fd30405221e0fd30511fd3060e120208701700205010882120f8f0eec70ee,0xa151e20fd3070e2fd3080ef41a118050e25070277271fd309271fd30a277fd0cf007fd30b2700252fd30c27250e027020fd29c0770e12020270e1c777001701f,0xd30d05221e0c711fd30e0e120208701700205010882120e3fd30f0e0fd3100ef1050e050070fc30eb50e7c70e7a151e20ef40a1180e6fc50ef30d70e2be0e2fd,0x3110e3cd0e050e0c70e0fd3120e4fd3130e2b8b2b2b8f9cfd315fd316fd3170edcd0e4b8b2b8b21fc6010fd29d0f63db00fd2d500fd2e247fd318fd319004700,0xfd31afd31b10101010c2db001db0fd31304f9d0e2cd1fd31d11f651e0f230e14db004db00cd0db0bddb01db04d7f9d04040404cdfd3205fd3214f1efd323fd32,0x4fd325fd326451f664c71c74f27bd11bd]) c l7 n7
  have l8_3:=lSF2 rd8_3 1594 rx7 (dH rP 5115 104 [0x470e1470e04d70e14d74f9ddb45fd327fd3284fd329cd54f27fd32ac74c7fd32bf66fc4fc70fd25b0f9a0f64d70e1cd0fd2f50fd3040fd30d0d7d700d7d7004f,0x9d0fd0760cdfd32cfd32dcdfd32efd32ffd330fd331fd332fd3330e1cd0d70d7d70d7d7004fd3340fd33540404cdfd336cdfd0710e2f9e0e2fd33800db0ebcd0,0xe050e0c70e0fd3390fc80efe0fd0760b81b21e20ef40b811b2a5a0a5a05fd1c6a5a5a55b8a5ae25a5a55d9a5a0a0a5a0b8cda5b80a55a5e0c7f44a5e0fd33afd,0x33b55aa55b8cdcdb85fd33c5e0a5fd33dfd33efd33ffd340b8a5ae255a55aa5b8b8cdab8cdb8cda5a52fc9121fd29f2b3b3252b22e27fd341fd342202720fd34,0x3fd3442121c2f00221f00b21fd32c15fd33c52fd345151551e1b22b22e3f00202f0020bdf0021f002b222b2b202f1e20b2fd346b211bd2d9fd34552121f442c7,0x1c72f0f272020275e02d920202d920b2fd3472fd329b202fd345f002f0ffd348c72c7fd349f442fca525fd2a02b3b3252b22e2525d9d922d9d9b2fd31dfd32db,0x2552fd3455fd0795fd34afd34bfd34cfd34db22b22e2d9d92d9d92b2fd34e22fd34fb2b2fd350b2fd0d0525215150fd35110155fd35215f0015a010a510b85cd,0xf2915b850fd354a55151c7151fd3551fd1c91e05a551a1a1a1a1e1551a15b81cd1a5155fd07951e1b8a5ae255115aab8b8ab811bda115171017101fd1ca1e0fd,0x2a18f41d01fd2d81fd2e31fd2f01f221e2c7c78d010801d0801f668f2710851f448f0f151f9fd4d0d0181d0f9c1f65fd32efd32f1fd33d1fd34a11fd357c71c7,0x1f9fd08d08d08d088d011d08fd358fd359fd35afd35b811881181fcb1e0fd2a2bec9be1fd2d91fd2e41fd2f11fd2fb1fd30511c7117c7fd35c101710c7fd35dc,0x2be1c21befd3151fd3301fd33e1fd34b11fd357c71c71c71d4c7bec2bec2bec2bec2bdbe11c7c2c2bec7fd35e101c7c20c7befd35ffd360fa1fa2bd11bdc701c,0x710c7fd363bd1c71bdfd072c751c715c7fd3641c7c7171010171c7d01c7bd010bdd510bdfd3651c7bd015bdfa31c7bd51c7c71f901e0fd2a3d5c9d51fd2da1fd,0x2e51fd2f21fd2fc1e1d5d51d31d5fd3161fd3311fd33f1fd34c11c71c71fd367c7d5d3d5d3d5d3d5d3bdd511c7bdfd368fd369fd36afd36bbd11bdbd11bd171f,0xd36c0fd36d101fd36e7fd36f1c7c71d480108d410fd370f661f27fd371015fd372f441f0ffd37351f9fd01fcc1e0fd2a48f33d41fd2db1fd2e61fd2f31fd2fd1,0xfd30611fd30e1c2d4181d4fd3171f23fd332fd3331fd3401fd34d11f9f1c71fd367c7d48d48d48d488d411d48fd374fd375fd376fd377811881fd37818fd0730,0xfcd0e9fd3790e0fd37a0ef70fd37b0fd37c0e3a5b2b2fd34eafd358fd35ffd368fd3740efb050e0c70e0fd37d0050e5ab2fd37ea5b22fce020fd2a50ceb30050,0x52020470047002020f06f0600f06f060cd44fd3340b822b8b8cd4f1e4fd329b8cdfd359fd360fd369fd3750cd00f06020204cd004f0600f06f060f06f060e05,0x4545504040e0b82b82b8cd4c7b8c74f0f0e8fd37f0e0fd3800e2be0e2fd3810e2cd0e0c70e0f440fd1d00eff0fd3350b8cd22fd34fb8fd35afa1fd36afd376,0xef6050e1b82fd382b8cd2450e14545b2fd38345b2fd384450e14545cd0e045b2c745b2f665fd1d105050550e1a0a050505500550440ab2b2afd35bfa2fd36bf,0xd3770e1a0a0550550e0450050404ab2ab20fcf0ef21fd3850fd3860e3b8b2b2b88bdbd80efa0cd0e0500f270e3c70e18b2b881fd1d3010fd2a60c9f1100fd2dc,0xfd2e71010101047004700f11f11001f110440cd1fd3501e3fd3874c74c71fd3880e1cd0f110c7f1101c704f11004c70e040400c7004f274f27f27c711c7c75,0x4c745c7fd3890e08fd1d4a8a5a558a8aa5a0a5a0ae18a8a55aa55b8bdcdb8a55fd38a5fd38ba5a55a8bdbd8b8a5aa5a0a5a0ae185a85aa0b8cdb80a5ab8b8a8c,0x7b88a5585f0f55c7a5852fd1d5121fd2a72c9b3252b222fd2f422fd2fe212127c7fd38c202720c7fd38df2af2a221f2ab21fd33615221e0c711fd3781fd38e2c,0x72c71fd38fb22b22e2c7f2a21c722f2a202c720b2fd37e22fd382b2b211c7b202c720b2fd39055c7152f0f2f0ff0f1552002002700270e170070e120202020e2,0xbb02270e01605221e2070b3252750e1276b500252b02b0251b6271b1270070b3002020202020501088212270e1270e227525070b3009b52700252b02b025278b,0x1278b620020e177d607070e120202020e02720b3009fd3910522589fd39280e22020b3202702050fd3930882520ef0170e770700522583380e8c60e970e270eb,0xb00e050e070e078232270027002020e070070e12020200200273bb273fd394002752cf070b3003b52700252b02b0250e1b322700330522583fd39538b60070b3,0x202002700c920203030382320e01090e7470e147090903030e0db0e6440e040e0330e5450e14504040404044a5442fd396434340e04074070e94054050e040,0x424a43430e060fd3910e4b00ba03030e0d70e04400400330e240404044088080217010287c81181168c88c18c8881182020188d0183380014584510e0440a22a,0x88c8181339338c88c88c88c8881183c231393e49393e0b13e0fd3950302370302373be3be13d8323702030319393e083e39393e1030435030435040439a2323e,0x32732730020023830034534530e0440322a3e0d3313fd3923e4bf3bc3e2d53d51331d53e093e3f023f023e110082712780020023310084514580e0440a22a,0x8e191181198989898e01b1188b6188d418e09181338393989898988118980e010fd3930e4b00bc03030e1470e1470e0f110e6440fd3974490e240404040e1450,0xe1450e0404a4420e07700b300272770070b30020202022002002700270e320202020e21fd39805221e200277fd3990025272b3251fd39a271c92702050108821,0x2277077d6002700b30e22020b32027270e1270e29fd39b2700252b32725278c9278fd39c20020e32020202009fd39d0522589fd39e802050fd39f0882520e270,0xef0070e270eff070700522583380eb70e050e070e0782320ef42fd3a00e0fd3a10e3ce0e050e0c90e0fd3a20e1522583380e5823207702020e220200c9002727,0x72020e220202002002700270e0330522113c931fd3a31fd3a427271fd3a5020303030027003fd3a682322527252b30e1772770b320270070b300202002700c92,0x70027002020e22020200200273fd3a7273fd3a8003f452700252cb27250e1330522583fd3a938fd3aa0203030382320e0fd0cd0ef70fd3ab0e0fd3ac0e3ce0e0,0x50e0c90e0fd3ad0ef505221e20e582120efe1fd3ae0e3fd3af0e1fd3b00e2fd3b1a55afd3b233fd3b30e250e2fd3b40e25b30e15fd3b50e0f450e0c900a3350e,0xfd2d20e170e070e350e070e070e070ef3170e5522113310e582320ef11fd3b60e0fd3b70e350e050e0c90e0fd3b80ef30fd3b90e0a55afd3bafd3bbfd3bcfd3,0xbd0050e2fd3be0e0a5a50eff0fd25c0e450e5fd3bf0e5a22a0fd3c00e2fd3c1fd3c2fd3c3fd3c4fd3c50ee50a2fd3c6a520cb0e0c900255fd2ea255271527150,0xa5270e22715271505502020e22020202205270e2250e1527020501fd3c70a221e200200a0108a212277fd0cf07702020e2202002002277271fd3c8271fd3c90,0x77f45f4527070fd3ca2527cbcb27275b30e027020fd2a800fd3ae07020fd3bf270e0c9270e01fd3cb05221e0fd3cc11fd3cd0205010882120ef91c90e8a1511,0x3310fd3ce0e2fd3cf0eda338050e25070277fd301277271fd3d0271fd3d1003fd3d22700252fd3d327250e17702020e22020020022020e22020270e1c9033052,0x2113c931fd3d40203030382320ef11fd3d50e0fd3d60e850e050070f910eb50e4c90e1a151e20e5a1180e5fd3d70e0b30efa1f640e3ce0e050e0c90e0fd3d80f,0xd3d90e2cee1fd3dafd3dbfd3dcfd3dd00ce0e4cee10dbdb01090e3470047090903031010e0fd3af00fd3b947004700101010300fd3d904fd3de0e291911fd3df,0x331fd3e04f64fd3de040404049fd3e15b34fd3e29fd3e3fd3e4fd3e5453f454c93c94fd086933bd00474700470e1470e04fd3def6345fd3e6fd3e74fd3e8ce54,0xfd0863c94c93f450d7d70fd3980fd39d0e2fd0d20ce0303fd1d70fd25d0e2ce0fd3c70fd3cb030e04fd3de0fd0850cefd3e9fd3eacefd3ebfd3ec33fd3edfd3e,0xe04fd3ef0fd3f040404ce33fd0810ef00f630e3ce0e050e0c90e0fd3f10ef81fd08509191e20e5911bd2b3f0052125252e302720275212212125252e27202720,0x2121ce1fd3e915b352fd3f2151551e15225ce02fd3e220fd087fd3f3bd11bd2b3fd3f252121cb2c91c92cb20272720272020275e0209fd3f42fd3e8902fd3f2b,0x32cb9c92c99cb2b3d952525252e25252252525252e2525ce9fd3ea9552fd3f25b35fd3f59fd3f695b322fd3f75cefd3f8cefd0d352528d0d080171087c8118c8,0x8c88c88c888118171017101e2fd3b21fd3ba1fd3c21c81e2c9c9801f458fd08610851cb8cb151fd3f9f33fd3da1fd3dffd3ebfd3ec1c81fd3f511fd3fac91c91,0xfd3f9c8fd3fbfd3fcc881188118bebec731393e293933c933fd3a930c9b3373037c9fd3fd1e233fd3bb1fd3c3191fd3cc33c9117c9fd3fe303710c9fd3fffd3d,0xb33191911fd3fac93c91c91f33c993fd4003e303c9303fd40193c93bdfd082953c9359fd4023c9c930373730371030171c9f41303fd4033c93035bdfd4043c9b,0xd53c9c9d5d5c7313fd39e3e2f023f023e11e233fd3bc1fd3c41f021331fd3dc331f021fd3f611c93c91fd405c9f023fd4063e2bd33bd10871780171010171c9c,0x910fd407f451fd086fd4080159cb1cb951fd3f9f418d4d491189898989881fd3a318fd3aa1e2fd3b31fd3bd1fd3c5191fd3cd11fd3d41fd3dd1fd3e0fd3edfd3,0xee191911fd3f91c91fd405c99fd409fd40a9811881fd40b18fd0830b3cd020205005002020047004702022020e0500520204700470020200ce44fd3ef05225ce,0xce4fd3e24fd3e8cecefd3fb33fd409005004545504040e052323ce4c93ce4cb0e2fd40c0e2b30e8fd40d0e0fd40e0e2ce0e0c90e0cb0efd1fd3f005ce22fd3f7,0x5fd3fcfd400fd406fd40a0e350e152fd40f5ce20ef42fd4100fd4110e3cebdcebd83380e3ce0e0500fd0860e3c90e183380f11c7010fd39f0e2f020ce0303004,0x700471010e0fd3b400fd3be101010304700470e0440ce1fd3f8113311fd4124c94c91fd413040400c9004c94fd086c9ce33c9ce54c945c9fd4140e02b3c73232,0x3232e23232202720272121232522fd3c622b3232127202720ce331522113c931fd40b1fd4152c92c91fd4165b322fd40f3e302c9203fd41755c9352c92cbc935,0x51701704700470e1fd2d000fd3ab00fd41800b710101010e2440e0440091911fd4191e0bb0045450e14b54c500954b09b0451b64b11b14b60e24040404040404,0x4911b0470e1470e245450e14b54c500451b04b0154b61b14b11b6170170e0fd2d100fd3ac0e1101010100440e04400ba1b011fd41a1e0fd41b0e24040404040,0x40404611b000be0cb007070e2b00707077070e270b0070700b7b70b9b0b0b9fd41cfd41dfd41efd41f0b00b00b70b7b9b0b9b0470e1474b61bb4b61fd4200045,0x4cf0e14b14b100451b04b0150e01010e0fd2d300fd3ad00b70f140101017017004400440bc1b01e20e2404040404040040048118]) c l7 n7
  have l8_4:=lSF2 rd8_4 1594 rx7 (dH rP 4415 112 [0xe2fd4180e9c60050e2f100efe0a221e20ef40a2121101041fd42101041b61e0fd4191e0fd41a118d0118fd41c161c11c11e120201e061e1044004408221e161,0xe1331e131c2be113fd41d161bc19133101043b103041fd4221e0331e0217020101e301040417040416b82121130014fd42334b110020021104400440122b8113,0x31e131d3d5113fd41e161bc1bc1331e1331e30014fd42414b610020021104400440122b81e4bb1e0fd41b118d4118fd41f161c3191e461e261e28307fd4257fd,0x42605050e270c60e170fd427a75fd0d455a5007060e1fd2d40e0fd3ae0e170e05050e030e010fd428001fd429fd42a0e5201005fd42b002fd42c080106e105fd,0x42d50fd42e003fd42f30fd4300b7fd431fd432fd4335fd434fd43565fd4360e155003fd43730fd438fd439fd43a00fd276656fd43b563fd43c36fd43d0e65050,0x300307703fd43e0fd43f303f100f1035fd44005fd441030b13b10533630f673fd4433fd44403050e5207030f05353a0e730e030fd4450013fd4460e5203005f,0xd447002fd44803030ef70b10e3f670e3fd4490e1fd44a0e1a55a63360ef3050e2f100ecb10a3351010e0fd2d500fd3af0b7b547b50470b510101fd437030fd44,0x90440b5fd44bb500c51b50e0a1fd44c11fd44d331fd44e0e2404040404044c6b5c60470c5ab50ab503030ab54b5e0fd44ffd450434b53f104a33bd0e5b50e6b7,0xe2f100ef30fd4380e6c50e1ba1b01e20ef40bd11b00ebfd4390e15050e2b50c60e1fd4510bba55afd45233fd45300b50b50e5fd451330e350b5005fd454005f,0xd4550fd4560fd4570f1a700fd25e700f1a00fd25e0e1fd2d600fd3b00e15050fd428fd43a0fd4450fd44a0e25fd4585be550fd4590b300b5f59c6c6c570c5055,0xfd45ab0fd45bb055fd45cb6fd45db1fd45eb1fd45fb600550e0b5fd44bb5c5c50c55fd460fd4615fd462fd463fd464fd465fd466fd4670e250505050bafd4680,0xfd46950b50b55fd46a5fd0880eb1070fd4510f1ba55afd46b33fd46c0e760e010b500fd4510e3330e3501005fd46d005fd46e06010170e1170e255150e16c617,0x159b01b0551b61b11b11b610010e1fd2d700fd3b10e110101010e0150e01b56b505191e0bb1fd46f10e250501050b50501065116552b22b2e05b0fd4700505,0x6511fd4601515ab0ae0525204042e1042b502041155b3252b055b0fd47102052b005061155b0fd0d433b05005aa04400b04b54b00025b050020095fd472b05b,0x33fd0d4552b22b2e0fd43b5fd44cb0fd461559ab05a5252e0b42b42fd473fd474b055b3252b05fd0d55bf57070fd2d8fd3b21616e2330440014b541008fd452,0xb61008001fd475fd476ab0b0afd477fd47813fd44d31fd4621fd2771fd47933fd477c88c8811fd47afd47b11fd47cc1fd47dfd47efd47ffd480fd481c18118fd,0x2d9313e063fd4293fd43c3373fd4820303031fd4633fd4643313bbfd4793e0fd4783e2030404353e0fd48333043b5030439fd48433bffd4853e0fd0d63e0b13e,0xfd48603033b10303fd089a33b03e10e037fd4873fd4880440034b5430033b130030033fd4893b03a33fd2da313e063e11fd4653fd4663313fd46f33fd48a3e5,0xfd48b3e0bcfd48c33bffd48d3e270073304400fd48e4b54fd48f001fd46bb6fd49000100fd491fd492fd493ab0b0afd477fd488fd2dbfd3b31616e0fd42a6fd4,0x3dfd446613fd44e31fd4671fd2781fd4773fd48a3989811fd494fd49511fd4969fd497fd498fd499fd49afd49b9fd49c8b61fd49d1b18fd49efd08a2020e0500,0x5055202045ba045052fd43e020504405fd4680055a22aba4b54bab7fd47a33fd494050050040404040404a550250545bac6045053030e1a23234b53f1040e5fd,0x49f0eb500f100ef50fd43f0e6fd4690e1a522fd473afd47bfd483fd48bfd4950ed5b30e6a2fd4a0a521010e0fd2dc00fd3b40f15b510101f10030f1047b50470,0xb50440b5001f0d1fd4741133114b541fd4a10e240404040404b5b50b5b503b5f1003b50b54c6b5c60470b5f1033f10b54b54b5fd4a20efa0fd4400e7b50e0a55,0xa0fd4540e2fd46dfd47c33fd4960ef4050e5b50e150fd4a3a3350fd4a40e0fd4a500fd1d90fd25f0e0fd2dd00b30e15050fd42b0fd447005500b5b505b3b35fd,0x47dfd484fd48cfd4970e250505050bab30b350b50b55b35b30eff0a22a0fd4a60e2bbfd47e33fd4980efe050fd4a3a2320b60e0b10e35a5a0050e450050b3533,0xa0ef30fd4410e7b50e1fd4550e2fd46efd47f33fd4990ef30b50e1fd4a70e0fd4a800250e1252b0a52b0a500255be25050b300a52b00e22b0a52b0a52020e050,0x50e125002500202002200b0b00a52b02b0a5fd480bfbffd49a0e32500250202002b000a50b00b0a52b0a52b05005b05b0505fd4a950fd4aa05b00b05b05fd1d,0xa0fd2600e0fd2de00fd3b50e1fd42c0fd448005500b5b50fd481fd485fd48dfd49b0e25050b50b50e43f670e430e130fd45233fd46bfd4560063fd49c0e93c60,0xe33003b50030b1a3530e05fd4a4005fd4a70e130e530f673fd4ab3fd4ac03050e5307030b6353a0e730e130fd4570013fd49d0e53003b50e05fd4a5005fd4a80,0x30e3532323b23553353fd4ad0303031fd46a3313fd49efd4ae33fd4af32320404223232fd4a033042b5020435b3232b03e4fd4b002032b0030a3e053e00ef117,0xe89191e20ee50e0b00e0b60e0b10ef4091160efb0fd4b10e370ef10b00e050e0b10e0b60e7fd0cb1fd4b21e20ef20bd11bd7070e0be00cb0e17070707007700,0xb5b50b9b3b3b9fd4b3fd4b4fd4b5fd4b60e270707070b50b90b50b5b9b3b9b30ef70f670e7b50e1f1b0e2bba55afd48833fd4780ef7050e2b50e25b30e15fd4a,0x30e0b60e0b100a3350ef815b722b050fd4b70e2bbfd4b8bfbffd4b90ef51b0052b05b720b60e0b1002007b1270027020fd4b100700707f672020200b12700212,0x1027207003720702272270e12200330f0922113fd4ba31fd4bb0e22020020020203030382320e1f140ef30b10ef3070e551fd4bc113310ef2083382e01212e0f,0x2e0b3252e142702042b002021212e2b2227020202112e0120404040422123224b0200200247200225044004402e03282e092fd4b22e0d92e0b3252b42b02b4,0x2b32bf2fd0d52e2b22fd4bc2212b4b4114170104170101e38d0118fd4b31fd4881fd4b81c11e120201e261133044004408221e03313313131313e0be3e0fd4b4,0x3e0bf393e143703043703013e01313fd4ba332370203013e0130304043704043bd52323e047300300347230e0327310440044032253e0131313e0d53e0fd4b53,0xe0bf3bc3e113e013e2134170104170101e58d4118fd4b61fd4781fd4b9191e12002330440044012251e4611fd4bb11331313182e01212e0f2a2e0b3232e0b02e,0xb3232342702042b00202e232e03227020203112210404320404232e1321001001700170e1fd2df00fd3b60e110101010e3150e116005519151fd4bd1e0bb001,0x5e00e11b56c500551b09b0151b61b11b11b60e250501050b0050106511b0f3a70e1670e25e10e16fd4beb56c50b70b755b0e1556b66b16b16b6f3a0060e1fd2e,0xfd3b70e1505060fd4bf0e0550e16fd4be60b7055b0b0556fd4c06e0fd4c10e250505050b0b70b7506065b05b0870087008080e0fd2e100fd3b800c60c6080,0x808008008b66bb8b66fd4c200858cf0e16f15b18b10b60b785b0b6b0cb8b05b65b30e188006605b0b0586fd4c368b60e28080080080b005006f1500f15885b05,0x5806f0500f6701060e42050108606e105050e260c60e1a6b2b0b25a50060e660106600201070fd42760766fd4c405050e520da0ab2b2a0e210fd4bf0e4205030,0x80e360e010bcfd4c50020100b5b50b7106fd4be0e14b7fd4c60a0a01061010e0fd2e200fd3b94704da0101010100440e1a1b011fd4c71e0fd4c8040404040404,0xab74b0b0fd4c9b0fd4ca414f151f154a11b06fd48808061fd4cb01068b6661fd4bd166fd4c0688c8116c16c181186070fd2e3fd3ba1616e00440014fd0d74100,0xab2b2a6616fd4c7616e1c16113361163c2c23119bc69663b1366fd4c306063b103066fd4ccfd2e4fd3bb13136bc76fd4cd06060116e306040465bc611041f150,0x104bc6ab2ab26630066fd4ce36b16007006e00440064fd4cf4600ab2b2a663361163d363116bc6bc6336fd2e5fd3bc1313116e1bc61e00066fd4d016b6600600,0x7660440064fd0d74600ab2b2a6e0fd478661bb166fd4c19889119c369861b1168b6fd2e6fd3bd16166fd4c516fd4c8616e1c3611ca60b5b501060e2b00b00f15,0x106f154b7f151010e0fd2e700fd3be101010104704da00440bc1b01e34f1541fd4d1040404040404611b064b04b0b00e02552b0152b01500255be25050b300a5,0x2b00e22b0152b0152020e050050e1250e152020022001b00a221e20e2202020200200a0108a21217117117101b01015fd2e815b3151515151e25591516161551,0x9151fd4d21e0bb9015e010601b56b510551b09b0101b61b11b11b69595e291155ba65611651161b01010171559015e010ba01b5c3c510501b09b0151b61b11b1,0x1b617117115fd2e915b3151515151e19151ba1c315519151fd4d31e0fd4d49595e291155b3babab75bd11bd511bd00be0cb005050e250505057070e250507070,0xb7b705b3b35fd4d5fd4d6fd4d7fd4d80ba050b70b75b35b37575e0fd2eb55b37575e27575b955b9bab5b5ba5b3b35fd4d9fd4dafd4dbfd4dcb95b95e2b95b95,0x5b3babab75bab5bab55b35b30e2b70b70e2b0050b70b77070e0fd2ec00b35050707005505b0b05fd4ddfd4defd4dffd4e0050505055b05b0]) c l7 n7
  have l8_5:=lSF2 rd8_5 1594 rx7 (dH rP 4649 8 [0x1b01010171b61bb1b61fd4e180158cf10801b58b510801b08b0151551e28fd2ed18b315151515171171b9181616151b31e0fd4e211b668b98585881185bc6581,0x1885115805021210050e250e150f4221fd06c2510eff01e10ef801121511fd4e321511b61e0fd4d21e0fd4d3118d0118fd4d511c1fd4d9116fd4dd1c11e12020,0x1e0c11e102200180a221e1c11e1c1c11e3319be113fd4d6113fd4da316fd4de19113b1311fd4e221513b123511fd4e41e091e1217020151e301b9202159bc010,0xbc19a2121132511fd4e531b112520021102200bd10122a1e531d3d5113fd4d7113fd4db316fd4df1bc1331e1bc1e3bcbc12511fd4e611b612520021102200c31,0x122a1e4bb1e0fd4d4118d4118fd4d811c3fd4dc116fd4e0191e0b11e0b61e091e2c31e19c31805021210050e550b12152b010eff01e10ef80202fd4e72fd4e8,0x2050e220fd0d80e12e0b02e0520fd4e90020e2fd3bf0e020e320fd4ea001fd4ebfd4ec0e720218010202fd4ed2fd4ee02050e52252e0b0220cb0e220e120e0f,0xd4ef001bffd4f00e720218030e790e340e0fd4f10fd4f20010bbfd4f3fd4f40e640e14a5442b0440fd4f50e340b5fd0d84bf410116030e840424a40c50e340fd,0x4f64bf4fd0d80e0b00e2400fd4f70fd4f80060fd4f9fd4fafd4fb0e140e2b00b0b76030e750eba22afd4fc0bbfd4fdbfbffd4fe0e1220e3fd4fcbfbf0e550b05,0xfd4ff0fd5000f31700fd261700f3100fd2610e1fd2ee00fd3c00e15050fd4ea0fd4ef0e35e10e1fd501b5fd502c50055b0e155fd503b6fd504b1fd505b1fd506,0xb600550e0fd4f1fd4f2fd4f7fd4f805b0e15fd507fd508fd509fd50afd50bfd50c0e250505050b0050fd50d0fd08d5b05b00eba22afd4fc0f32fd50ebfbffd50,0xf0e250e522fd4fc0e3bfbf0e510116010170e1170e255150e16b51b500159b01b0551b61b11b11b610010e1fd2ef00fd3c10e110101010e0150e01bb6fd4f905,0x1b09b01e0bb1fd51010e250501050b0050106511b02020fd2f0fd3c21c11c1e0bfbf04400440a12b021a58fd4fdb61008001fd511fd512fd513fd514fd4f3fd4,0xfafd5071fd2791fd515bfbffd513c88c886fd47e6fd5161e18118fd2f1fd3c31919e0fd4ebbf2bffd517020bf0fd508bffd5091bf1bfbbfd515bfe0fd514bf3c,0x23c20bf0404bf56363040411de1fd06c1dea2a2bf6fd0d93bf3b16bfbffd518030bf3b10bf0bfbf2002bffd51904400440a22a3bfb16003006bffd51abfbffd2,0xf2fd3c41bc1bce0fd50abffd50b1bf1bffd510bfbffd51bbf3bf3d363631e163362002bfbf04400440afd51c2b02fd51da51fd50eb6fd51e00100fd51ffd520f,0xd521fd513fd519fd2f3fd3c51919e0fd4ecfd4f0fd4f4fd4fbfd50c1fd27a1fd513bffd51bbf98986fd4986fd52211ca1fd5231cafd5248b61fd5251b180e6c5,0xe0b50eb50e0b00e0b50e0b10ef015b2b25fd51633fd5220ebb00e4533b20e2b00e5fd50d001fd52644fd5270ec4041011a44206fd0da003b1004fd5280e14b1,0xe2212122fd2f422fd3c6252b22f1db0212127b022b02b0dd221b21b01b0221e0fd06c11fd5231221b22b22e2dd212e2b2b022b0b2b211b0b222b2b0b0fd06c2,0x1b02b02b0b0cb22b02b01550e050e7fd4fdbfbffd50efd4ff006bffd5240ef20a2b0b0a552802b0b052bf0b10e2bf0e4bffd529bffd52a0e51a5212b0abf0b60,0xe250e3fd500001bffd5250e91021b012bf0e3151151151015101a51a51a1a1a1a1e2b0551a1b0161a15e01e2a015a51050155b510a510a5151b6151b1155a5ae,0x2511aa55ab0116a115151015101511511a51a51a1a1a1a1e25b0a015a510a01b5a510a515a0151515b1b11515b6fd0db51a1b01fd52b1a15e01e25a5ae2511aa,0x5e0fd52cab011bda1152552b0152b015255b32b0a52b0a52552b0152b01521212252252a2a252525521215221b21b01a221e2b22b22e28212a522b0a8118a212,0x2552b0152b015255be00a52b00e22b0152b0152020e050050e1250e152020022001b00a221e20e2202020200200a0108a2125050e0500505005045004500a0a0,0x5030044004b540b0b2b04545b2b0ab2b2afd52d33fd52e0e3450045040404044b050045005404b50b040e2a55fd4a3453b0453b045a33b20ed50ef10a22a0f32,0xe2bbfd519bfbffd5140ef3150a2b0a520b60e0b1001e3014db410fd0dc014b5410b721b014524b0115001331e2202010091010e0110202b01001a5212b01e22,0x4b0a652b0b0a45b0bab06b0fd52b0b04d74b00fd0dd0440e0b033620020e022011ab02b02b7a58118fd2f5fd3c7b000b00110fd52ffd5300b00b0fd5311121b0,0x11521b01151e38d0118fd0de1fd52d161fd5191e120201e2c11102200180a221e1fd52f1e1fd532fd5331e331c2be113fd0df13361bf11f0a313b1121b013523,0xb01151e2911217020151e301b920215bfbf010bf1bda2121132b011531512b020021102200bd10122a1e531d3d5113fd0e013361bf1331e3bc1e1bfbf21b0115,0x21b01151e58d4118fd0e11fd52e161fd51411b61e0b1120021102200fd0e210122a1e491e0fd5301e1fd534fd53518050c0b0ac0a50050e150e4c0a5c0b0a0ef,0x21fd532bfbffd5340ef7050fd4a30e2b002b0525fd52c00b00e250e225fa02b050ef32fd5310fd533bfbffd5350eb1e3014f11410fd0e3014b5410b700133121,0xb014524b01151e200b020201e102020e010181a152121b0002002002700270e1fd2f600b30e120202020e3220e01605522151e10025250e12b56b500252b02b0,0x251b62b11b12b60e22020202020501065212270e1270e225250e19b52c500252b02b0252b69b12b19b620020e1fd2f700b30e120202020e0220e09c30552255f,0xd5369fd53790e2202020202050b70b75252270027002020e0fd2f800b30e120202002002b66bb2b66fd53800252cf0e16b52b500252f1db02b02b65b30e12200,0x660522586fd53968b60e220200200202050608852f1d55f1d202cb0e02020e62020220292fd53a02050e220fd0e40e12e0f422e050020e0f430e420020fd53bf,0xd53c002120fd4e920292fd53d02050e52252e0fa920e22020e6202020e2220e0bcfd53e0021c1fd51908021fd53f01028b6c111fd536c188c86c1c1611811820,0x20f22c81c11c1bcbc04400440a12fd0e521a599c1c19bcbc9119bf91193993933611993b1396fd53909023b103029fd540fd2fb91919fd53bbc29fd541020909,0xbc9e109040495040491f1d19a2a2bc930062fd54232b16002002bcc104400440a22a99bcbfbc11fd5373d3bc36336116336fd2fcf021bc1bcbc99bc1e00092fd,0x54312b690020029904400440a92fd0e529a59c19fd514911998899c39611891b1198b6fd2fd91919fd53cfd53e9c39e0bc91fd544192b0b05212e25b0252b05f,0x1d212f1d2b3f1d212122fd2fe22b3252521212722fa92dd221b01b71e0f1d11fd5441221b02dd2dd212e2b011bcb022b0155112172171e0f3e11c2fd545119fd,0x546116fd547116fd54811fd549fd54a119fd54b11217212170201f071161e2221e1b6022001605221e1b111006117bb1171bb17bbb1101710bb1c2fd2ff19fd3,0xc81fd425161fd4e7191e2779191616191911b61e0b690159510601b56b510951b09b0151b61b11b1109c29c29e211c29c3696116911611bb127010f072e00220,0x1605221011b11e0b6112171217117fd54c117fd54d116fd54e116fd54f11fd550fd55111fd552fd5531121721e061e6b66117101017177fd5540157510601b5,0x6c510fd55551b0fd556b015101fd557b11b11f97b6f1317117117fd30017fd3c91fd426161fd4e81fd53a1e1fd5581716161fd5591fd55a11b61fd55711fd55b,0xb667fd55c6fd55d7fd0e6761166fd55e6fd55f61166116277271fd545271fd54c277b32767fd560fd5612767c4fd5622527fd563fd56427275fd56515527121f,0xd2ab22722725fd42d2752e115c72715722161615221e0fd56611b66272e2872172522581188212277be00707002020e2202002002277271fd546271fd54d0067,0xfd567fd56827070fd5692727fd56afd56b2727b9b30e027020fd2ac00fd42e0702020e0c9270e0160b9221e0fd56c11b6020b90108821200be0cb007070e2707,0x7077070e2707070700fd56dfd56e0b9b3b3b9b6c9c9b60b30b90c90b6b9c9b9b6336e1064fd560460fd56720724760fd0d70e066fd56ffd57066f09fd571006,0x677273fd42f2376203f6723700330616161616e027202020022622fd572811852258100277271fd547271fd54e27277fd56127277fd56867fd0d7b72727fd573,0xfd5742727fd575fd57617b627121fd2ad22722727fd42f2762e117f10271772216161fd577221e0fd57811b66272e2872172622fd5798118821206c60e0f670e,0x701060e42050108606e1060c40e460fd0d7207b86b2b0b26b8ba0060e3fd4300070e0600160660e420f0901086fd0d77c600fd43000701060e220f090108277,0x271fd548271fd54f00277fd56227070fd5692727b0fd57a2b027bab70e027020fd2ae0070072020e0f15270e0220f09221e0fd57b11b60202002002821200b70,0xb70b70b70e2b00b00f150b67070e0fd30200fd3ca70b0070700770bab0b0bab6f15f15b60b0070707bab0bab02e0fd5492fd5502e0fd5632e0fd56a22fd56ff,0xd57322b2b022722b022fd0e5225252fd2af22fd4342e30202bf22fd57c221fd57d221fd57eb62e10202e0622fd57f020fd5802282128210277271fd54a271fd5,0x5127277fd56427277fd56b2b067fd570fd5742767b0fd57a27fd0e5b317b627121fd2b022722727fd4352762e117fd06c271772216161fd581221e0fd58211b6,0x6272e2872172622fd58381188212e0b02002521202200250220212e192fd5522e052e0b922f09fd57522b8ba22522fd0e52272a252252e35225221fd584b62e3,1378189842]) c l7 n7
  have l8_6:=lSF2 rd8_6 1594 rx7 (dH rP 4473 68 [0x2fd0e57cb2e15212e252528212277271fd54b271fd55327275fd56525277b32767fd571fd5762767bab715527121fd2b122722725fd43627515f1d2715722161,0x61e0fd58511b6627287217281185e2b35b35e2ba5ba5f1d5b67575e0fd30355b375757575b955b9bab7b7bab6f1df1db6b95b95b95b95baf1dbab6007b10e2fd,0x5860ef007021210050e270e0227225070efa0a2210ef00bb0e0f5f0ef1050e050070f0e0ef80b10e5a151e20ef20a11807021210050e270e0227225070f210ef,0xb0a2210e2fd5870ef8030e170fd5882070e0799fd558070be0e270fd0e70e157b9fd0e8775b90e4770e530020e4205001b1008b610e0fd589fd58a0e160e11fd,0x58b0e1270e0fd58c0e07020e42050e010e01301e1010be0e210fd0e90e111b9fd0ea115b90e0170e530e010110e160e160fd58d2070e06e1060c40e260fd0eb0,0xe1b86b2b0b26b8ba0e2fd58e007060e460060e070e0fd58f0e0205001b1008b610e06600f090331e1014db410fd56d014b5410b721714b524711fd59011b0fd0,0xec119b7001e23fd437312170201fd59103301010e01e1fd5920202006115fd593212fd5941e242766fd59546c5627327030fd27620e0220115225861b1168b63,0x36e1064d7460fd56e064b5460b766b0fd0edb06bab70066fd304fd3cb33033001106e1fd59600fd59760e11fd5980e1270e0fd5990e07010e42050101101e101,0xc40e210fd0ee0e111b2b011b8ba0010e2fd4380e110e0101100bc52a5fd59a5fd59b2575a5f8c99fd55955a5ab95b9b8fd577f09fd0effd052f09b8baafd57c,0x5fd08e55a5aa2020fd1de5e1f09a5bca2202200f095011851b1158b61221fd59cfd59d5e062e01212e0f002e0b3226fd0f022b2b02e0b02e0b322722b022b022,0xfd59e21212262e070202fd59f212212e012110202e00206221212e0b022fd5a022b022720022502200fd5a1202e11b1228b62e092fd55a2e0d92e0b322fd0d5f,0xd0d522b2b02e0b02e0b3252fd2b222fd43b22bf2e112fd5a2fd5a3226212511fd5a4115127210fd5a50127220220016fd5a6110fd5a7151e9a5115b9116fd0f1,0x11b8ba115fd0db11a51e351e321211511b1b11fd19e1e0fd5571d8fd5661d8fd56c16fd57816fd57b1fd57efd582fd0d9fd0d91f0afd584fd5851fd5a8b11fd1,0xdf1e0fd2b31d8fd3051d8fd3cc1fd429fd43c1fd4ba61fd4eb1fd53b1b110110b1fd5a9fd5891d816161fd59c1fd5a211b6b16d8fd5aa6fd5abd8fd0f2d8b10b,0x1fd5ac110d8b16fd5ad6fd5ae6116b111b111b6b6f13101b611b60101b61b1b110818016161b61b61b1b11b61b611b6fd55b18b618b616b616b61b6b6fd0dbfd,0xdb1b6e01fd1e01e0fd2b418fd30618fd3cd1fd42afd43d1fd4bb61fd4ec1fd53cfd58a18161fd5926fd5961fd59d1fd5a3168fd5af8fd5b08fd0f386fd5b16f,0xd5b23069960e060fd5b32070e160c40e260fd0f40e1b86b2b0b26b8b90060e1fd5b40070e4300160660e220501080e320e27c40e1270e210c40e220501083079,0x9fd55c070c40e270b50e157b2fd0f5b275b90070e43060fd5aafd5af0e270e162020292fd55d0e020fd5b52070e12050e220fd0f60e12e0fd0f72e050020e820,0x220fd5abfd5b00e4202020e020e27026260070be0e370e470e0227227070efc0fd5b60e470e252250ef9050e5fd5b70ec7021210070cf0e370e0227227070ef,0xa052210e960699605050e460fd5b82070e160fd0f80e1a6b2b0b25a50060e3fd5b90070e460016056e00e6501080200652e0c32fd55e024f06420b3024b5420b,0x2e0b02e0ba22724b024b022ba002fd2b52e03fd43e2e00200320f09fd597f09221fd5adfd5b12202020e0202520082120e12fd5ba0e1270e0fd5bb0e0701060,0xe070e0fd0f90e02001b1008b6202626020c40e220fd0fa0e12e0b02e0ba0020e2fd43f0e3200662660e4226425b2fd5bcb0455b22b02002511fd5bd022022008,0x11833fd19f99fd55f05454b90b90fd5724b54f090b0afd57fb2b0b25a500fd1e15e0330330fd5aefd5b20e02020e630e340e03310fd5be0010bb0e640e14a544,0xbffd5bf4343440fd5c00e340b5900b030e8404bf4a434340c50e340fd5c10e030e240033fd5c20fd5c30060fd5c40e140e2ba00b0301e00102121e1a1e504045,0x2120404b211bd5152121331e0fd5c520010021b0221001aa0440044011833828b050020098fd5c6552bf25e0a11afd5c75595252b4b4b25b2bf5252e01700170,0x10010e1fd30700fd3ce0e110101b1010b10e215850e11b58c500851b08b0151b11b1171b100180e01fd5befd5c2fd5c3051fd5c71e0b11b110e280801080fd5,0xc80501088118170e1170e285150e16b51b500159b01b0551b11b1171b110010e1fd30800fd3cf0e110101fd58701b10e0180e01bb6fd5c405191e0b11b110e28,0x801080c305010881180e630e24bc441fd5c800c30ea4040e3b8002343440ba0e340b020e7c50e0b50eb50e0b00e0b10e070ef50b10e95bdbf583380ef00b10e,0x8338250e1252b0a52b0a50025250e1a52b00e22b0a52b0a52020e050050e1200200202002200b0b00a22a8bdbd80e2202020200200a0b008a2b0a52277271bb,0x271f3e00275be2cf070b30067c6c627070b72527b0cb2b0275b30e027020f0700700700f670702020e0b1270e022001605221e0b111b60e22020020020205010,0x88212171171171017101c2fd30919fd3d01fd443161fd4ed191e277919161bb6fd5c9191bb9fd5ca1e0b11b1190159510601b56b510951b09b0151b1101b11b1,0x9c29c29e211c29c369611691161710171017117117fd30a17fd3d11fd4441fd4c41fd4ee1fd53d1b11e0b1177fd5cb0157510fd5cc01b5fd5cdc510fd5ce51b0,0xfd5cfb0151b11b1e0101fd5d0b1fd5d1171fd5d21fd5d3fd5d4fd5d51fd5d61fd5d7fd5d8fd5d91e0b1b11b11fd5d0fd5da7fd5db7fd5dc7fd0a67bd11bdfd5d,0xdfd5defd5dffd5e0bd11bdbd11bd7070e0be00cb0e17070707007700fd5e1fd5e20b9b3b3b9b1e10e2707070cf0b30b90b10b1b9b1b9b17070e0fd30b00fd3d2,0x700704700470070707b1030b1044004b540fd5e3bcfd5e44b54c5bcbbbcbfbfbcb133b10e34500450404040447704b50fd5e5404b10b14bcb55b34b0bcb5b0f,0xd5e6450e13b14b1bc33bc252522fd30c22fd3d3252b22722b0227202b0202525b922b9b2b0b0b25225b0fd5e72b02b0b0bbb1bcb1bcb1fd5e8b22b22e3025202,0x5b92bc2b222b2b202b020b2b0b2b0b2b02b0b052b05b125520b0b12b030e130fd5e92070e0393fd5d1030be0e53b9350e730e120e4205003b1003fd5ea10e03f,0xd5eb0e130e030fd5ec2070e0303131030be0e53b9350e2fd5ed0e07020e42050e030e030e130e210310e160e1bc0fd5ee2070e0bc66fd5d20bc0c40e5b8b2b2b,0x80e560e130e070e0fd5ef0e0205003b1008fd5f010e0bcfd5f100bc031331bb331fd5d3034db430fd5e1034b5430b723734b524733fd5f23b039001331202030,0x31030e03313fd5f30202003e05fd5f4232fd5f53e224733fd5f623734c536336fd5c933fd5d4fd5d5034d7430fd5e204403b03ba0020020e02203e02253e0b1,0x3e0fd0fbfd30d33003031033fd5f73fd5f8003fd5f90e010fd5fa2070e0101e1010c40e210fd5e30e11b21b80e430e420503010e110e2101100bc52a5bc5fd5f,0xb2575a5bc99fd5d655a5abc5b9b8bcbcb8a55ae0202055bcaa5220220033011853b1358fd5fc1221bcfd5fd5e0bc2e11bb221fd5d72e0f002e0b32bf2b22e372,0x2b022b022fd5fe212e00202e0112e012110202e00203221232e0b022fd5ff22722b02e19fd5ca22fd5d8fd5d92e0d92e0b32bf2b22e25200225022003202e13b,0x1228fd0fc2e2bf2212bffd60022bf221511fd6012171151e5a5115b91bc1b8151a112002e00220013fd602310fd603151331e521211511b1fd6041b1b61b11e0,0xfd5d018b118b11b11b11b1fd5e81b1b11101011b1b11081801fd6051fd6061fd6071fd6081e28fd30e18fd3d41fd4461fd4c51fd4f01fd53efd5eb181fd5f11f,0xd5f3fd5f7fd5f81fd5fd1fd6001fd6098fd60a8fd60b8fd0a88fd60cfd60dfd60efd60f30393fd5da0e030fd6102070e130c40e53b23b80e530e11fd61103fd6,0x90e220503030e320e130c42070e030393fd5db030c40e53b2350e410c40e220503030030e0703fd60a0e270e132020292fd5dc0e020fd6122070e12050e52e1,0xe520e12203fd60b0e4202020e020e2702bd2bd050e070be0e52e10ef80fd6130e470e252250ef7060bc99fd5dd05050e4bc0fd6142070e43a5b23b2b0a0e760,0xe11fd61505bfbcfd60c0e6303080200332e0c32fd5de024f06420b3024b5420b02e3724b024b022ba002e20202003bc3bc2213fd60d2202020e0202320032320,0xe020fd6162070e020262fd5df020c40e220fd5e50e122ba2e0b020e410fd6170e070e0fd0fd0e02003b1008fd0fc0e320e1fd5f9bc2bcfd60e0e422324533b02,0x3b034535393fd5e00345430b904403b23a002002313bf022022003e15330033fd60f0e02020e5101f5f0e610101fd58610e21f0e0e910e3a1e00e11050e2a151,0xe3bb00100bb17bb001700bbb100fd30f00fd3d50e110101fd58601f210e3150e116005519151b61e0b60bb0b3155bb5be0e11b56b500551b09b0151b61b11b11,0x70e250501050c3050106511601bb0e210e91010110f0e0ec151a1e20e810e1a1e170e1170e255150e16b51c500156b01b055171b11b11b610010e1fd31000fd3,0xd60e110101010e0150e11600551fd618151b61e0b60e250501050fd6190501065116]) c l7 n7
  have l8_7:=lSF2 rd8_7 1594 rx7 (dH rP 4160 112 [0xe01010e94b50e14fd61a01010110e2fd4490e04fd61b0e530040e0110e244a544fd61cfd61d414140e040fd61e40c50e040f140e840464a41480e06060e6b00,0xba0660e53040066401e35221b2151522101012b002011fd61f221e151e0fd6200101021211a1e10404040451e220091fd62121b05001001aa044004401181185,0xe095fd6185225b2fd0d55b2522522fd1e65e1fd4bc252bfa11ab4b40e0c30fd6190e620b80e14b00e14ba02fd1e70e250e6304fd0fe4410e640400841400fd1e,0x80edb30eabe0be0e270e050e4a55afd622c2fd623c20e2be0eb50e050e0b60e0b10ec50e5a5a50e150e070e4be0e2b30e650e0b00e070e070e070efe05221e20,0xef2082120ef01db0e4c50e1b50500b9c2b3c2fd62433c20ef50db0e5b90e4b00e050e0b10e0b5b933b3870e1378cf3b18b13be00353cf0e13b53b500853b08b0,0x350e08080e0d400b30e180808b603fd5ea008800330b9c2b3c28b633fd62580e28080030030303030383b338b60ec40e43c40909030310e230e0330e230335b9,0x339fd6263e20e430be4050e330be0e1303fd0d2353e10e640e2c50e0b70b00ba030360e13003303301fd6221c8707088d0c8080c21b101058cf88116fd624c86,0xc1c8c8c18c21b11c28b633015be510e03305c8c8599188133c8c89339663c213f609c23fd589373fd62703030393e49393e3d413e093e093e00303033be03033,0x953393e000730033be3353003c8033be330e03303f02353e0fd62313fd1eafd262d533d33e4bf3bc3e0b13e0fd62513e293e0900799be33100515be003305995,0x9c81c21988c29fd58afd5eb88119c29c29e181181881339e03939c2990ec40e4b00bc03030e14b10e13fd62810e0fd629339030e33be0e0303533f020e4fd1eb,0xfd1ec0e1bb0e4f040e2b30e650e050e0fd58c0e0fd5ed0e170e1bebe0e4be0eb50e050e1b6fd62a0e1b1b10e350e2a151e20ef40a115fd1ebfd1ec0bbf040e0f,0x400b30e15050fd62bfd62c0fd62dfd62e00b355f1c00bbfd62f05bbb35fd630bbfd631bb00f040b30050505050b3050fd6320fd0985b35fd0990e170e050e4b,0xe0e2b30e650e0b00e070e070e070e070e4d60eb70e070e070e070e75221e20ef2082127070e0d600b30e17070707007700bbfd6330b9bbb3b9fd634bbfd635bb,0xe270707070b30b90fd6360fd0ffb9b3b9b30ef21b50e350c500b96c3663360ef90b50e2b50e3b00e050e0b10e0b5633610101700370e1d000b30e1101010301,0xb13be3b11cf0b318f1c00330b91b3113bb31b600353cf0e13b53b500853b08b0350e2d00b30080800300303030303833830c40e730f1c03036353e10e0fd62f0,0xe0fd633040e4b00ba03030e36003003300301e0fd6301e0fd63411d51e0c816161c81c11e20101e133015003305161e38331c813316633d03001310330033036,0x353e11fd631331fd635313e4bf3bc3e11e03e013e013e00e0fd6320e0fd636040e2b50e0b70b00bc03030e14b10e13fd6370e91013310e630353360e0fd1ed0e,0xf50500fd58e0e2f1b0e270e3fd6380e0a55afd639fd63afd63bfd63c0e2be0e2b30e650e050e0b60e0b10ed50e4a5a50e170e070e4be0e2b30e650e0b00e070e,0x70e070ef20b00070e9ba221e20ef208212470e1470e24545004c5b545b0b04b0654c53b14b13b6f3f060e0d700f640e1ba0b0060300440e04c50d20bab0b066,0xfd63d336f680e2404040404b50b740404633b000fd63f0b300c40c40e2b00b90c40c4fd1ef0fd2630e2b90b00fd58f0fd5ef00b7b70b9b0b0b9fd640fd641fd6,0x42fd6430b0b30b3b00b70fd09ab9b0b9b0870e1878c56b18b16f0500858cf0e16b18b10085b0b08b0bc50e08080e0fd31200fd3d80e180808b608fd5f0008800,0x6b76b70bcb0b068b666fd64480e280808080b00b00060088b0b0bc8b000fd63800b71010e0fd31300fd3d91010101010106c5c500b700b76c5e00b0090106019,0xe19191e201090909010c29bb1b09bbb0fd6451e2911b01fd6391660fd6460f9cfd3da08061b101068c566fd63d668d086c8fd640116c16c1861b1168b6660b2,0xb20016fd0eb6100b8b2b2b86616616e1c161fd63a16fd1f06fd315fd3db6bcfd6476fd648060603e06c2bec263fd641119bc696336e0fd64913316e3060b20b2,0x6c4bc60606bc6b8b2b8b266bc00630066f0536b1600660b2b20066fd64a6600b8b2b2b8661fd63b16fd1f16fd316fd3dc3e06d3d5663fd642116bc6bc663b136,0x6fd64413316e1bc6600fd64b66f05660b2b200660b8b2b2b8661fd63c16fd317fd3dd6fd5f166f68968d4869fd643119c369811816616e1c36ca644140e044db,0x440fd64c044b5440b70e0141414344144fd3184e1b54404b54470141040e0110404e1bafd64d442fd64e41414477274bb0e3475be45070b30047c6c647070254,0xb02b045274b1274b620bb270e077fd3190707007c60707202027020fd61b04400440ba221e20e240404040404040482120e01010e3b70e0c5004701010301010,0xfd31a0e1b50e44b510e040e0110e244a544fd64ffd650414140e3c60e070ef1050e050e0b10e0b60e1bb0e2fd31b0ecfd5910e9a151e20ef20a11544fd6514c,0x546c5bb4e2c5b5b1464943431414e0f9d44fd3de4e11414143434431d2d291911fd652331bb4e1343434349b54b59b5fd653fd65443434933610019904400440,0x99ba11b0339fd31d9fd44cb025259b29b2e09119fd65599292b099b095b3292b05fd0d59bf910101e9330440044011fd65691b01e031fd07731613fd6521e0c1,0x1fd655113311bbc8118611c1fd65711fd658fd6591e63fd077f6513fd3df13fd44d36fd4c713311fd4f31c1133131636033101fd65afd65b61611bbbb3e6fd07,0x73c13e2fd63dfd6526363e2c1fd65c3fd65dfd65e3e0b13b136336300131f690440044033f053b039331331133113e013e013e5bcfd66033bffd6613e21e1391,0x3103bb36bb0103b131b1bbb119191bbf693c2f2313fd3e013fd44e36fd4c813311fd4f4191fd59233fd5f313e69393e2f68bb9363e29bb39bb33bb3b13bbb139,0x3fd66236fd09b0ea44040e040e0330e445040404040e04b50e240449b9449fd663434340ec190090030e0330e74b50e13fd6640909040e53be030e0335b9339f,0xd6653e20e31bb001fd6660e74b50e13fd6670909040e930e0330e430335b9339fd6683e21414e0fd32044fd3e144b544b714144fd64d454b545143434436bbba,0x4b51ba91911baba1fd65c331bb4e134344b9454b945343494644b5b534349b7b5fd66993363fd66a4b53fd66b4b5fd1f25bb5e0fd32155b3ba5b55e2fd5935fd,0x5f45b955b9bab5b5ba5bbb35fd657bbfd660bbb95b95e2b95b955baba5bab5bab55b35b32424e0f1e44fd3e244b544b0242447404b04024243443b2b044b5192,0x211bab013314e12424404540453434b24244b0b034342b0b0fd66992323b64b03b14b0100191090440044099544b0339fd3239b5b0292fd64f14149b29b2e091,0x91fd65d992923434b09fd65394b0499b742b049b5fd66c9bf9933b0144191193443b04499b7b5b3b03391414e0fd32444fd3e344b544fd4c94fd64e4b54b54fd,0x65014343443b0bbb04b51b01b0b01fd65e331bb4e2fd6634b54b54dc34344b5b5fd65434343fd66d4b53fd66e4b52b02020272b09bb20952025252020b2b02b0,0xb202b0b02b09b12b09b6292fd2b622fd32522fd3e42b0fd44f2b2b02b72b02b02b72bf2fd61c9229b2b09b0fd653b29b72b02b09bbfd6589bf9b22b222b72b02,0xb02dc9292b2b02b02b0b2b0b2b0b2b09b72b09b72b0b0fd66fb0fd670b0bbb0b7b0dcb0fd671b0e2fd672b0fd673fd1f3bbbbfd2b7fd2cfdcfd326dcfd396fd3,0xe5b0b5fd450b5b0fd4cafd594fd5bffd5f5fd61dfd626dcdcbbb0fd645b5b5fd654b0fd659bbfd661bbb0b5b5b0fd665dcfd668dcb0b5b0b513311030133113e,0x13f693303013e013bb04043e10404334433b193b03443c1fd66a33fd66cfd66d343b5343b53001331bb031f690440044033b63b039441331133113e013e013b,0xb3e3443bcfd66b33bffd66e3343b143b513312321e103013e013e013fd66213fd6743313bb323204043e1040435b3232b03e4fd67542b032b043b593e0b03e04,0xc50e14070e340fd651464a46460060e26060e6ba0b00603004006640e2fd1f40ef70c60e070ef1050e050e0b60e0b10e5fd6510e0a55a6e10eb50e4a5a50e04,0x47040c50e04404e02464148440064044d7440fd676044064b04643464e2041066464770e1274b700475be45070b3004c64700254b02b045274b1274b627020fd,0x2b800700700c60702020202004400440c3221e20e240404040404040482120e34050e140c540464943430e4440040400330e440404040040]) c l7 n7
  have l8_8:=lSF2 rd8_8 1594 rx7 (dH rP 4540 16 [0x1010e0db00f6300b500b7470047001010103004400bb04c50e291911f69331bb0e3450045040404044c5c5040404049b55b34b09b5b0fd669453b64b13b14b59,0x33b026c52b2b2c52266b04b0c542b0b06b056e1fd327fd3e6c3b0fd6770b00b26b0b26b06b006e004044b0b5b0404b0b50b0b74e033633b0262fd2b922fd3282,0x2fd3e72b02b22b722b0227202b0202bf26fd0d2226b2b0b0b2b0b722b0e0b72b020b056e1b22b22e3025202562bf2b22b02b2b0b202b020b2b0b2b0b2b02b0e0,0x2b0b0b72b0b62b0b0b12b04b0404047b0b0ba404545404b0b02b0b04b03b14b03b62424e0fd32944fd3e84e1242424243443b244b2b022b0fd67833c34e12424,0x3434b2b042b043434b02323631363e463643c543b13e0b6fd32a363fd6793fd67a0303fd67b331363fd67c3363b73063f6803fd67d4043d73644040436ba33b0,0x443638363e5b1363643c5343c5fd32b3603063e0d230303363f6863fd67e3304040404364463b0344362552b2b292291152256b0ba6116fd32cfd3e9fd67f0b0,0xb211b26b0e06b0660404b0b0041b501d24b0b0633b024b096b3200545b000c3b0ba0440094c5490b7b0e03362552b2b29229e05b02b0265b3fd0d0bfbfc3fd3,0x2dfd3eab299b2b0b06b0fd680c3b0e1fd68116fd277148c561b141b108066c888611c16fd6786861b1168b660fd6820fd1f566fd2bafd32efd3eb330440014c5,0x410b76b0b0ba6636f033613fd65216c16fd680663366fd683fd6846363636b7b1b13b1603e2fd652f69363633fd67cb13b13fd67e6fd685fd68663f03fd32ff0,0x33fd3ec6336c1fd4fafd52fc163363f0363603fd68736fd68806fd6896c16fd683f683e2f033c13e163fd68a6fd68b3e263363631363e46393e3f05fd330363f,0xd68c3fd68d0303fd68e331363e063f6803fd68f4043d736040436ba33b03e04b133b730034c5300636fd63d0440034c5430b73b0363e0631363e46363e0b13e0,0xfd100fd3313e013e06336e0fd64916fd27816698891196c398118600fd69033044004406b0b0ba66f9266fd2bbfd332fd3ed6fd5f736df3613bb16c36c36e0fd,0x683363c36c366fd691fd69236363e2bbbb363633b13b136fd6936fd6943df636033606c36c36fd683fd63d3dffd333df3fd3ee6336c3fd4fbfd530c36fd59633,0xfd5f863e2df3c33e163fd6956fd6963e263fd69736fd09c0e630fd69840c50e430be03036353e10e6660060300330e2b50e0b70b00ba040e030030e23fd6990e,0x14c50e36fd69a00fd69bfd69c0e4b00ba040e7303bf353e10e2300330e0330445454b0e04b94e0b945b0b54bab55454b544b5bab34343f934c34e0fd33444fd3,0xefba4b04e2fd5974343443bab0b0bae04b54babbbafd684fd68a33c3fd6953434e23434b0b7b5ba33b034346b7fd69d0e26c50d2600b700b7b0b5b50606d20e1,0x60e26d200d2d25b0b0d265d26d26f94060e0fd33500fd3f0bab70b0fd531060fd5f9006c40bab7b0b0fd68166fd68b6e0fd6960b00c40c4066b0fd69ebab7b02,0x5323b23223e22b0235b33e0b13e0fd10143c532b042b033fd69ffd3363b0b7fd6a00303313e0c33fd697fd6a13fd6a23363fd6a304043e0b0fd69e0404b03e0b,0x3e00e4bb0e2f9e0e850e2fd5990e270e0bb0ef1050e050e0b60e0b10e7a151e20ef20a1150e170e070e4be0e2b30e7b7050e0b00e070e070e370e2fd3380ea7,0xe270e9ba221e20ef20821210101700170e1fd33900fd3f10e1101010101b11bb1b11b5018001b76c50bc1b01e0bb11b600158cf0e11b18b100851b08b0150e5,0x80801080b00b00010088ba11ba81e3f0511f69181c8161c11c11e20101e301b2001d20b81b21e361e3fd6561001e00b21006101b21b81e33e0d313161bc1bc13,0x31e53131e10fd1f90ecb30e450e6f320e270e5a55afd6a4fd6a5fd6a6fd6a70ee50e050e0b60e0b10ef40a5a52552b010271520255be25250b320a527a025202,0x5252715271527121525252255b32a527a252e0521215221ba1b71a221e25252e28212a522b7a8118a2122b02020275e02025252020b2b02b0b202b0b02b09b12,0xb09b6252522d922b3252b22e25259229b29b0b2552b05fd0795fd6a89bf9b22b22e29292b2b022b0b2b2b0b2b05252878080878b06b18b16cb80858cf80806b5,0x8b56085bcb08b055855858588fd33a88b3858585858b6858fd5fc85b9886e256b358b66fd6a96fd6aa8b668b9858588b9858b9855bc658ba6b76ba8b685bcb35,0x58b6b655fd6abb6fd6a9b6fd0dbb955b9bab7b6ba5b3b65fd1fa5fd2645e0fd33b55b3ba5b75e2b955b9bab7b7ba5b3b35b95b95e3baba515151e25fd33c15b3,0x15151e59b0b05e2ba5b09b3bbfd10251b316b39151b01611551e1959591159115b0ba11bab0b01161e2fd6a41c1f8cafd6acafd33dc8a85c11b1a15b08b0c1fd,0x6a8c188c86c1c16118c11b11c18b6bcbc9aa9b8c1c1b8a1b0fd08eb01a599c1c11c1c119bcfd6adbc9661fd6a519fd1fb9fd33e9fd59cbcfd6ae9fd6afa9a959,0x93993933611993b1396fd6a999fd6b019919bcfd6ad9e3b9a9a9596b89b8bc99a9a9bc9bcaafd6b13a56bccb3b0b06a5bcc19aa9b8bcbcb8a6b0fd6b2b06a599,0x1fd6a61bcfd1fcfd265fd33ff02bcbf3d3bc36336116bc3b13bc6fd6aa1bcbc1bc99bc669aafd6b399cb9e0aa9b8c39b8a99a9c11fd6a719fd3409fd59dfd5fd,0x9e08899c39611891b1198b69c319919e0bc96992e01212e0f002e0b322b0fd6b422b2b02e30212112e0fd34122b02e2b022b022112e012e2b022b02212122b0b,0x271bb251020275be25270b32077c6c627b070b7252b02b020271b1271b621bb2712277fd342272725fd47027522b02b0227121fd6207221b01fd67f15221e2b,0x272e28212522581188212e01212e2b2252e47121212e0fd3432252e102022b02112e012040404042212120e3bb0e070ef1050e050e0b10e0b60e1bb0e2fd344,0xeb500fd59f0e9a221e20ef20a212e29b0bb2e2b22b22b0b0b12129212122fd34522fd3f22b02b22e21219221b21b011fd079b01e1b22b22e29212b2b022b0b2,0xb211b012122121e89221b21615221e0fd6b511c81161c11e5c81186116fd6a81e221121e0229161b2122511cb1e6bc1e5313d36313bf113314740404b04c5b2b,0x45b20404545404b0b045b2b04b0b204b53b04b13b0fd1fd464e0fd34644fd3f34e1b04b2464343443b24b54b2b0b0b2b2b063364e134343434b24b0b2b04343,0x4b033b21e201021211b01e5040492120404b21e0b01b01521211fd0da313b11e0fd6b624b014b121b01e12121e3b01e79212c8118b211b0b011b01b05212b012,0x211b12e01b0121b021121e22291b01b2122511b6221e4b01e3313fd103b03131b0b0122123b021b022b02002e072a044004402e09292e052e25252e252b22e25,0x252252b4b40e1fd1fe0ef0050e3b30e070ef1050e050e0b60e0b10e7a22afd6b79fd6b890ef20a2a2e0022b02e0b0252e29292e01282e05292e0d92e0b32b02b,0x22e2bf2fd6b9292e312922b0b02510271b320275be25270b3207c627b00252b02b020271b1271b627121fd2bc227227252522b02b0221219221b01c315221e29,0x292e282125fd6ba22fd6bb581188212fd1ff494e0fd34744fd3f444b544b04b040474094b24fd5a14343443b2b044c5b2b2b04b545b209b2b29fd6bc33944b54,0x4b040454045343434344b0b0b2b04b0b2b0b043434b2b004b0b2b0b0fd669453b04b13b04b5933b2212122f0022b3252b22e27202b02021219221b21b015bb52,0xb0151551e1b22b22e302520259212b222b2b202b020b2b0b211b02b0b052121b62b01b12b019b01993993b0339112b0b023b09e0b6fd34892e05259119e25992,0x929b0b29b2b0225252e089b089e0889b09b09e2b128b092b0b0fd34992525229e159e32929b0b2b0b295252e21fd6b7fd279128b091b121b0585c1c1c888c86f,0xd6bcfd678611891b1198b62525fd22df9bfd34afd3f5bfbf9229b2fd0d5fd0d0b2512b0215b399c8c8fd655fd680c111c19bfbf96619bf199399363391196f0a,0x393b19e0cbfd34b9fd5a2bf29fd6bd5259fd6be91199bf9e3b32929d996b29b2bf995252bf932b069b335562b02552bffd6a89229b2bfbfb2562b0265b3991fd,0x6b8bf1bcbc3d3bf3633611693b1396fd104fd34cfd3f6bc11bcbf99bf6699fd6b019fd27a19e088969c391198b6191b1825529e0229b2c39b252259fd6a89f40,0xfd34d9fd5a3fd6009e0c39119e1bf9699b2b0b4b49fd6ba5e0b4b2b2b4b2b0b0b4b2b0b2b0b4b29fd0abb2b09fd200b49b4e0fd34eb4b4b3b4e56b4bfb4b4b2b,0x2b4b49bb9b4b0b49b0b46969b4e6b2b4b2b4b0b0b4b0b4b0b4b0b4b0b42b0b0fd6692b0b4b02b0b4b42fd6bbb0b0bab422b4b4b2b0b02b0b4b02b0fa02b0b0b4,0xe2b0b0bbb4b0e0b4b4b0b4b4b0b4b0b0b4b0b4b02b42b4e0fd34fb4b4fd3f7b4b4fd473b4b4b02b42b4b422b4b4b0e0fd681b46e1b4b0b4b4b3b4b42b42b4b0b,0x4b01001b0bc0440044011b03362b0b094b124b096fd6bffd350fd3f8fd474b02525b011b0fd6c09bf99292b0b0b2b0b2bfb0bf56b3252b0b0b2b20e4bb0e2fd3,0x510e650e2fd5a50e270e0bb0ef1050e050e0b60e0b10e7a151e20ef20a11525527152b01020255be25250b320a527a025202525271527152152712255fd35225,0x252a2a252e052712155221ba1b71a221e25252e28212a22a8118a212f285bb5e0f2955b3ba5b55e2fd5a65fd6025b955b9bab5b5ba5bbb35fd6c1bbfd6c2bbb9,0x5b95e2b95b955baba5bab5bab55b35fd0a10e1fd2030bb0e0fd35400b35050fd5a70fd60300bb0c500b700b30b0050b70b705505b3b0b0fd1025fd6c3bbfd6c4,0xbb050505055b05b0]) c l7 n7
  have l8_9:=lSF2 rd8_9 1594 rx7 (dH rP 4526 84 [0x1e2710171018fd35518b3151515151e2b11cb1b11b0b9181616151b31e0bb11b680158cf10801b58b510851b08b01515568b98585881185bc6581188511581e3,0xcb1e081c8116fd6c1116fd6c31c11e991a1b8161a1b01e161e0c111bb1e1fd6b51e4a19161b81b01a1e53d313113fd6c2316fd6c41bc1331e5bc1e3b610101e9,0x704400440a181e5fd6851e1818181818181e20fd2040ef40b60e2b10e270e5a151e20ee50e050e0b60e070ef40a1181e101e38d0118fd6c51fd6c6161fd6c71c,0x11e12171e0b61e5822181818221e0fd6c81fd6861e12772710271b120275be25270b3207c62770252b02b0252710271b627121fd2bf22722727272e27121b672,0x21fd6461fd6821fd6ac221e0fd6c911fd6c87272e28212fd6ca22fd6cb811882121e351e28181818181e20101133100118b603308181e23313318c81e04141e5,0x3e044316b614c51e006161e1313fd687113f6913b111331611881e06161e8b51e0f691e0b1181c8181c11c11e20101e301b20100116b6b81b21e36fd6881e321,0x21e8b6221b21b611c1b612b01e0511fd0db1fd6891e7c81186e011fd6cc81eab01e281c81c116181eb91a1b81c111a511c1b61e0c11e3661e4b1e01b1b118181,0x61619191b611fd6c81e38f9f18fd3f91fd477161fd513191b1b18181818181fd0db8b61918161bb6fd68319191989898989c369171010171b1b110851cf80106,0xb51b560159b01b0951b6b11e28d418f331fd478161fd514191b611b11918161bb6f68191911b61b11b1b19898989881189c369811881b118b61fd19e11fd6c91,0xe3c2fd35719fd3fa1fd479161fd515191b11e0b11b1b191c21616191fd0d96f0a11fd6cdb1fd6ce919161619fd6ad191bb1b6b19c29c29e2b1119b19c3696116,0x911960701fd6cf16d0c83380014fd6d084b610e04400440b8b2b2b899616fd6d166fd6d213393396c8886c16c181188668c161fd6d3c81080b21c4010b28c4c8,0x11fd6d46688c1c8c8c181187070d0c8330d04c44c80e04405b2b2599663393396886c1c166c8c820201fd6d51c1d0c83380012fd6d682b610e02200330a22a99,0xc11fd6d71339339c1c86c1c168e0118c1c18c1c1860fd6ca0fd358c81fd6d816c1fd532660aa080016fd6d986b610e0660a6b2b0b26a599616fd6da66fd6db16,0xe1966968c886e0c181186c16e12020fd359fd3fbfd47ac11fd47e1c13304400440b822b88b8ba14b084b01b8bac3c3c13fd6843fd68ac11fd6781c333c3c1c8c,0x18c886c16c1e06681181fd6dc6108061fd6dd01068b6661fd6de166fd6df668d086c8fd0de6e0c1861b1168b62020fd35afd3fcfd47b6c1fd5336602200660b8,0x62b026b8ba6e3fd68b6e4c86e0c1661fd6e0c11485b21b0415b28b0c111fd6e1c188c8c1c1668118fd19f0fd6cb0fd35bc83304400440ab2b2a993393396c16c,0x1277271bb271020275be25270b32077c6c627e00b7252b02b025271b12710271bb271fd2c027277fd35c27277fd3fe277fd482277fd4cd272fd517272fd54127,0x1b1271b17221fd6471fd68c1fd6ae221e27272e28212fd6e222fd6e3811882127bb7fd2c077fd6e477fd6e57fd6e6fd6e77fd6e8fd6e97fd6ea7fd6eb7b17b1f,0xd62777bbfd648bbfd68dbbfd6afbbfd6bdbbb1e1fd6ec7fd6ed7fd6ee7fd0aa7b17b17fd6effd6f0fd6f1fd6f2b1e50e3bb0e070e0b30e2be0ea50e050e1b1b1,0xe170f950e0bb0e4fd35d0e2fd3ff0e650e050e1b1fd5a90e1b10e7a151e20ef20a1150bb0f950fd6f300fd6f40e35050b1b10b1fd5a905500bbfd68e05bbfd6,0xbe5b1e10e250505050fd6f5050b10b15b15b13fd6f613be36373fd6ec03030319393e093e39393e103043b103043fd6f73e10304043c439040439b833b23e0fd,0x6f83131393e29393e103033b103033c4be3fd5aa373fd6ed030309393e093e39330304043c439040439533b23e0fd6f913be3fd5ab323fd6ee02030319393e09,0x3e593e0b13e0fd6fa03023b103023fd6fb3e093303020235030339a23233fd2070bb0e0fd6fc00b30e1b90b90b1fd5ac0b1b100bbf1c00bbfd68f0b9bbb3b9b1,0xe10e2b90b90b10cf0b30b90b10b1b9b1b9b1fd35f91fd6fd199bf6bcfd6e29fd6ef0909091919e069e13939090a0a959633993b1396fd6fe09093b103099fd6f,0xf3993090693fd0ab39a95b2ab29b069fd36033bc133bcfd5ad323fd6f00203fd6f5bc3bc331c33e0c33e403b34043f06393e103b04043b5633bcb82323e3ba43,0xb033b143b0331fd70061611636c2bec263fd0df9933633606063b103066fd701fa1fd400fd4836bcbf6bc26fd6f1020606e7990602026c493390606066fd702b,0xc3fa036b86ba2b826b0663bf3131393e493e0b13e0fd0d643533b043533b0fa23fd5ae3fd6e33fd6f20303593e09303b9404353e09040439a33b233474040474,0xc56bb4b560404545404b1b1456b04b0654b13b14b130fd208464e0fd36344fd4014e1bc4bf46434344364b546bbbc6bf66b1336b14e13434343464b56fd70243,0x4b13b1463362b02020272b09cb2b0952025252020b2b02b0b202b0b02b09b12b095292fd2c122fd36422fd4022b02b22e2bc2b19229b29b0b292b029bbb19bc9,0xb22b22e29292b2b022b0b2b2b0b2b092b09b120e1fd2090ef60b100f5f0e070ef1050e050e070e0b10e7a151e20ef20a1152772710271f3e20275be25270b320,0x6c62760252b02b025271b1271027121fd2c222722727fd4872762e21b127172216161fd6b1221e0b111fd7036272e28212622fd70481188212171017101e28d0,0x18f411fd488161fd5191c11e2b1b180158cf10801b58c510851b08b0151b6b1c818161f696fd63d1c11fd6a811b1b11b11b668c88c18c8881186c16c18118811,0x8bd464e0fd36544fd40344b544fd4cf47404740bd4bd4643434436fd64a44c566f054b54c560bc6bf66b1336b14e20454045343434344b1b1646434b13b14bcb,0x55b34b0bcb5b0fd70545304b13b14b16336262bd22fa322fd4042b02b22e27202b0202bd26f02226b2b0b0b2b0fd6b222b0e0cb2b02b0b0566b166fd706b22b2,0x2e3025202562bc2b222b2b202b020b2b0b2b0b2b02b0e02b0b0f0a2b052b0b0b12b01b1bbfd6ce1b11e0fd7031b1b61c219161616fd7061b191e2b1b11919161,0x619191e2c2fd36719fd4051fd48a161fd51b199191616191919c29c29e2c36930063630034fd70734b130e044004403b23b83e0fd70813d533163e093e3bc3bc,0x3e6630033c433b130030073c8034c4430e04403b2353e0fd70931313fd70a3e2bf3bc3e1d5363e093e3bc3e0f0220023c130032fd70b32b130e02200330322a3,0xe0fd70c13d5331fd70d3e093e5bc3e4bc33bc006e00aa030066fd70e36b160e06603a5b23b2b0a99fd368f021fd70f16bcbf61616e09963d336e03363363bc63,0xe020023c104400440322b833b134b034b033ba33fd36933bc133bcbc3bc33133c33e5bc3e163e30066fd71036b1600200266022006603b8ba232b0b8661fd711,0x61611636d3d5663fd0e06633663b1366fd104fd36afd406fd48b6bcbf6e6f02633bc3e04533b033b0345300fd7043c1044004403b23a3e0bf31313bf3e463e1f,0xd36b3e093e1bc11b61001e0711044004401fd7121a1e48fd36c1e1b61e48181fd490161fd51e1911b61e0b111fd6931e280e4bb0e2fd36d0ebb60e370e0b10ef,0x1050e050e1b6f130e170e7a151e20ef20a1181101271e0b61e02281fd7131fd714122fd7151e78d4118fd7161fd717161fd7181911b61e0b11e18fd36e1e1b61,0xe0fd6941e28277271b1271020275be25270b3207c62770252b02b0252710271b621bb2712277fd36f272727272e27121b67221fd64b1fd6901fd6b3221e27272,0xe28212fd71922fd71a811882128008e0533100818b603308989881818e2911811989898988118113383938898644fd7133e044316b614b56e006c36c366fd370,0xfd407fd48e61fd490166fd60513bb31613b163f681636388989811c36889c3698118c36600fd71466b5660b2b20100616b6b8b2b2b8661fd71b16fd371fd408f,0xd48f66fd606661b1166f68968d4869fd71c119c369811816bb616e188c3688ca62fd712929e0229b2c39b219b612b09e059b6fd3729fd51c91fd51e19b6fd607,0x9c31191919e0bf889898969c369118998b6891b1198b69aafd71599b09e0aa9b8c39b81a5919b69c11fd71d19fd3739fd51d9b6fd608911998899c39611891b1,0x198b69c3119e0bc88968998b690073310094fd71e14b690e04400440b8b2b2b8961fd71f19d496fd609919bb99fd720133939399889e1811886989e1010b29c4,0x90b21c41fd721919119e0889e18118900733900494c4004405b2b259c8d49fd5affd60a9933939398869e069e120023310092fd72212b690e02200330a22a9c,0x11fd72319d49fd5b0fd60b91913393939e0c3968e091b1198b6c3989989e000fd719990aa010099fd72419b690e0690a9b2b0b29a596fd37491fd725199fd534,0x6fd60c919bb99fd7261969e2698989699891b1198b669e16fd7279920023304400c34b54c30b0b822b81b8bac34b014b0c3b8bac3c1fd375fd409fd494c31fd4,0x981c3fd5b1fd60dc33c33fd695c31c31c33c339e08986969e066caca811801066fd72806061b61fd72961661bb166fd72a968d4869fd0e1996c3811820026602,0x20066fd0fa6600b862b026b8ba66fd376fd40afd4956c3fd5356fd60e6e1fd6966e39e0669ca6fd72b66]) c l7 n7
  have l8_10:=lSF2 rd8_10 1594 rx7 (dH rP 4673 76 [0x415b29b0495b21b01fd72c91911998899c399891b1198b6900fd71a3304400440ab2b2a9c1fd3779fd5b2fd60f3393939969e01e2b1b119191c31ca1591951fd,0x72db11e2fd07cfd37819fd40b1fd49e1ca1cafd52319fd5441fd72e11b119191ca1fd662c3fd697191911fd72f11b119fd07c9ca9e211b19fd727cacafd72b9c,0xa11cacab6b10fd20c0e9b30ea500fd5b40e6fd7300e2bb0e1a55afd6cffd6f6fd708fd71f0e2be0efa050e050e0b60e0b10e150e4a5a50e170e070e4be0e2c60,0xe650e0b00e070e070e070ef40b00070e95221e20ef2082121010e0db00b34700470e310101010e0440e4440091911fd6d11e0bb0045004500b70b30040404040,0x4b54c500954b09b0451b64b11b14b604040404911b0470e1470e245450e14b54c500459b04b0954b69b14b19b6fd20d090e0d700b30e190b0060fd6110e0440,0xe144009e16fd6d2969fd7200e2404040404b30b3404049b09b0470e1474b63bb4b63fd73100454cf0e14b14b100453b04b0350e08080e0fd10500b30e1808080,0x3004400440bcb0b06833800b70b300404004004040400400483380e1fd20e0e9b30ecfd7320e0bb0e4be0eb50e050e0b60e0b10e150e4ab2b2afd6d3fd6f8fd7,0x9fd7210e850e250050e4ab2ab20e170e070e4be0e2b30e650e0b00e070e070e070ef015221e20ef20821210101700170e1c400c40e110101010e31b20e01c46,0xc4091b21e20015b250e115b2c400b251b0b2b0151b61b11b11c40e2b20b2010b20b20b20106911b2b27009700c4090e0c400c40e190b20c40c40e3b2c45b250c,0x40b300b2c4b2500b25b2b0b2b0b25b2c49b1b2b19b600b2c4b20b3009c4e009b2b29fd6d49fd70a90e2b20b20b3b20b2c40b2b30c4b20c40c49b29b20fd2100e,0x9b30e750eafd7330e2bb0e1a22afd6d5fd6f9fd70cfd7230e2be0ea50ed50e050e0b60e0b10e7a2a20e170e070e4be0e2b30e650e050e070e070e070ef1050ed,0xa221e20ef20a2122020e0f0000b32700270e320202020e0220e31605522151e10025002500b70b3002020202002b5b2b500252b02b0251b62b11b12b6020b201,0x65212270e1270e225250e1b2b52c500252b02b0252b69b12b19b62020e0d900b30e120202020e0220e09c30552255fd6d79fd70d90e22020202020b20b70b75,0x252270e1272b63bb2b63fd73400252cf0e13b52b5002cf2b02b0250e02020e0fd10600b30e12020202002200330522583fd6fa38b600b70b3002020020020203,0x3038523520fd2120e9b30eab60e6500fd7350e2bb0e1a55a8bdbd80e2be0ee50e950e050e1b6be0e170e7a5a80e170e070e4be0e2b10e650e0b00e0cf0e070e,0x70ef3070e95221e20ef2082121010e0be00b31700170e310101fd5b601fd61300bb019f1c0e316091911b61e0b600bbb1150095f1c00be0b300909010c2001b,0x56b500951b09b0151b61b11b11cf0c30901069116bd70e1970e295950e19b56c500959b09b0956cf9b16b19b6bd090e0d500b30e190bd060bd0e0990e09609e1,0x6b6969b60e29090d3060b30906069b3960e1fd2140e9b30e450e7b100fd7360e0bb0e4be0eb50e050e170e1b1b10e7a151e20eacf0e5a1180e170e070e4be0e2,0xb30e650e0b00e070e050e070ef1070e570e65221e20ef20821210101700170e1d400b30e110101fd5b701b10e3180e01bb6fd69a09191e0b11b110015850e11b,0x56b500951b09b0151b1151b11b10e280801080c30901088118170017001010e0d000b30e110101010e315850e11b58c500851b08b0151b11b1151b100180e01f,0xd666fd69bfd69c09191e0b11b110e28080b1108cf0b309010881180ef71b50c500bcbfbfbc83380ef50cf0e6b10e3b00e050e050e0b183380e1fd26b0e2fd379,0xec50e3fd5b90eafd7370e2bba55afd6d8fd6fdfd70ffd7250efc050e65b30e150e0b60e0b100a5fd738a550e170e070e4be0e2b30e650e050e070e070e370e2,0xfd37a0e850e270e9a221e20ef20a2121010e0fd37b00b30e117001700101010100150e0160e25bb519bb151fd6da1e0bb0e315005505050105001b5006c50b00,0x501065bb5b31b09bbb0151b61b11b11b6511b0fd73970e1970e25e10e19b56c500559b09b0556b69b16b19b6fd217090e0fd37c00b30e1505060fd61500550e0,0x96005599556fd6db969fd7260e250505050b0b30b3506065b05b0870e1878b66bb8b66fd73a00858cf0e16b18b10085b0b6b08b05b65b30e08080e0fd37d00b3,0xe180808080088006605b0b0586fd6fe68b60e280808080b00500600885b0b655b68fd2185653b2fd37eb23b3b25fd7385b2b0b233b26335b0fd73b33b053b2b,0x23b2b0b0b2b233b263fd0ab36fd727b0fd73c33b0b03b23b23e9b2b0b0b2b033b0b6b2b0b03e3b033b03550e1fd21a0ef40500fd5bb0e2fd73d0e0bb0e4be0e2,0xb30e750e15fd4a30e0b60e0b10e7a22afd6dcfd700fd711fd7290ef20a2fd73ea520e170e070e4be0e2b30e7b3050e0b00e070e070e070ef40b00070e95221e2,0xef2082121fd21b01bb01700170e1fd37f00fd40d00fd49f00b710101010e21900bb016c5009bb1b09bbb011fd6de1e0bb0015950e0bb0b31b56c5c5009bb51b,0x9bbb0fd669151b61b11b11b60e2909010c20b0090106911b0fd73f7006700fd21cfd21d06fd26d0e0fd38000fd40e0e1ba0b0060fd6170e365c450e16b56c50,0xba5b0e1656b66b16b16b606c40e06600bab0e166fd6df6e0fd72a0e2b00c40c4060b00b006066b0bab022fd73e2b022b02b022b022b0b2b0b02b03b02b0b0b6,0x2b02b022b0b0cb262dd22fd38222fd40f23fd4a02b2b023262fd74022b023223b2b033fd69eb263fa036fd72bb0fd74122b0b03b023b323232e23e2b02b023b0,0xb03bab00ef2050e6fd7420e0bb0ef1050e050e0b60e0b10e7ab2b2afd6e0bfbffd72c0eb50e4ab2ab24552b0452b04500455be45050b300454b00e325452b045,0x2b0452020e050050050b00250205202004400440a221e20e240404040040040404a2121e27101b0101b2fd38315b3151b21b2151e25591b21b21b0e01551b215,0x1e1b2015b2510b201b0b2b010b251b0b2b0101b61b01b11b0b2e5911b2e311b0511b2b2b05097b20fd21f5955b2fd384b25b3b25b0b25b2b25fd5bd5bf5e1b20,0xb25b25b20b20b2b0b2b0b20b20b2b0b2b0b25b2b09b1b2b09b69b2b29b29b0e0b255b2b255fd6e19bf9b2e59b29b2b2b0b2b0b2b0b0b2b2b0b2b05b25b20ef60,0xb60eafd7430e2bba55a83380ef01f100e150e050e0b60e0700a3380e170e070e4be0e2b30e650e0b00e070e070ef5070e9ba22113310ef2082321010e0fd3850,0xfd4100e117003700101010300190e0330e291911b6331b60e335003509090303003b5003c503030303953b09b0353b63b13b13b5933b0370e1670e235350e13,0xb53c50035b0b03b0653c53b13b13b6bd060e0fd38600fd4110e1bd0b00603006c40e03300bab0b066b6336b60e2b00c4030303030303633b0477274bb274fd74,0x400475be45070b30047c6c647070254b02b045274b10e127020fd2c4007007007c60707202020b127004400440f09221e20e240404040404040482120e3bb0e0,0xfd7450ef1050e050e0b10e070fd2220ef60b10e6a151e20ef20a115171017101e2f98fd3871fd397fd4121b5161fd5261c11e2b1b160156510601b56c510651b,0x6b0151b11b1101b1fd6291f98161b56c51c11fd6c01e0b11b116b5b56c1f98fd107c161166b56b561166116171010171b1b110951590106b51b560159b01b09,0x51b11b1101b11e2c2fd38819fd4131b5fd4a116fd4d11fd527191e1919161b56b519191e0b11b119c29c29e211c29b569611691162b02020272b0b0bb2b0b0fd,0x7462025252020b2b02b0b202b0b02b0b0b120b05262fd2c522fd38922fd4142b0fd4a22b2b02b722b022bc26f02226b2b0b0b2b0b722b0b06e1b22b22e262bc2,0xb22b02b2b0b2b0b2b0b02b0b0b120ec50e5b60e9a55a0fd7470e2bb8bdbd80ef3150e25a5fd06ca580b60e07002552715271520255be25250b320a527a025202,0x5252b010271521212252252a2a252e052712155221bf1b71a221e25252e28212a22a8118a2121e25fd38a15b315151515171017101e1915161615519151551b6,0x1e0b69595e29015105591155bf65601b5106b56116551b0159b051b316f0a1b61b11b11b0bd75050975e0905e190609b56c590559b09b0556b09b16b19b6bd59,0x5e0fd38b55b365bd5e265bd5955969695599556b6969b69595e295955bf656e15bf562b0b0271bb271fd74820275be25270b32077c6c627b070b72527b0cb2b0,0x270271b1251027121fd2c72277fd38c272725fd4ad275227b02b02721b12717221b01fd6a015221e0b111fd72eb0272e282125fd73b22fd7405811882120e3bb,0xe0fd7490ef1050e050e0b10e070fd2250e5fd38d0eb50e2b10e6a221e20ef20a212171017101e2f99fd38e1c8fd4151fd4ae1b01b01c11e2b0b0c8015f99510,0xb001b5fd74ac510c151b0e0151b11b1e0151fd72fb1c81f991b01fd674fd6a1fd6a21c11b0e01e0b1e01b11fd72fb0f99c8b0c1b0b0c1b111b1b0fd73cb0b0fd,0x741b0b011b1b111b0171010171b0b010951590106b51b5b00159b01b0951b11b1151b11e2c2fd38f19fd4161fd4af1b01b0191e19191b01bb6fd6a3191b09b01,0xe0b11b119c29b09e211c29b0b09b0116911b04740404b04c5b2b04b5b2b0404545404b0b045b2b0b0cb4b0b2b004b13b04530fd2264fd2724e0fd39044fd4174,0xe1b04b24b14343443b244b2b0b2b2b0b133b14e134343434b2b04b0b2b0b0434b13b04b033b2]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4))) (LNa (LNa l8_5 (LNa l8_6 l8_7)) (LNa l8_8 (LNa l8_9 l8_10))))
  have n8:698=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 698 rx8 (dH rP 4727 44 [0x7f16f17f18f0bf127b37f1fbecc7be7f13b3f077b7f2df19f2ef347c6f46f2fb7f477b3f35f6a7f36f6bb37f25f6cb17b1fa4f48f6df49f6e7f16f18f0b77f6f,0xd6f4a7d67f377f207f387f4b7f4c7f30f4d7f4ef70f71fd13777f4ff72f1af50f51fa5fd13ef52f53f73f39f74f75f76f777f787fa67fd0be7fa77f547f79fa8,0xf7af7bfaafabf05f05fd151facfd0b6fd0b6f6df49f6ebbf7c0f1b0f12f1b00fd15500fd1560e15050fd1570f7d0bbf17f7c05500bbfad05bbf7e5faebbfd15c,0xbb0b30be0be0b30b70f550fd15e0c65b30f265f560b3f57f7f0b1fafb10f580e250505050f80050fd1660fd0c15fd1675fd0c27f16f81bbf7cf597b37f82becc,0x7be7fb0b3fb17b7fd16dfd16e7c6fb2b77b3f5af837f5bfb3b37f5cf84b17b1fb4fd1777f16bbf7cfb5fd179fd17a77fd17b77fb67fb77f3a7fb87f5d7fb97fd,0x182f85fba77bbfbbf86bbf87bbf88bbf89bbf8abbfbcbbf3b7fd18d7fd18e7fd0c87fd18f7fd1907fd191f31fd193fd194fd195fd196fd109fd109f32fd198fd,0xc7fd0c70f1bf59f18f0bf810b30be0be0b30c60fd1990f3d0b70b35fd19b0f3e5b30f8cfd19efd19fb1fd1a00b1f0efd1a2f5ffbdf18f0b0f1bfb5fd179fd17,0xa00fd1a5f04fd1a60f040fd1a70e15050fd1a8fd1a90fd1aa0fd1ab05500fd1acfd1ad05fd1aefd1af5fd1b0fd1b1fd1b2fd1b30e250505050f8d050fbe0fd0c,0x95fd1b65fd0ca0bebe0b35fd1b70b35fd1b80b3b3fbf0b30fc00c60b70b35b30b35b30b35b10b15fc170700ccbe0be0b30e15050707005500fc2f8e05b3b35f8,0xffc3fc4fd1c10e250505050b3050fc50fd10a5b35b3f6ff4afd155fd17bfd1a5fd1a6ccfbfccfc6fc7fc8fd1c6fc9fcafd1c9fd1cafcbf90fccfcdccccbebecc,0xccfcefd1d0fd1d1fcffd1d3fd1d4fd1d5f91fd1d7fd1d8fd1d9fd1daccbeccbeccbeccbeccccbeccccbefd1dbfd1dcfd1ddfd1defd1dffd1e0f66f66fd1e1fd1,0xe2f44f440bebe0b37fd1e30b37fd1e40b3b30c60fd1e50b30b70b35b30b35b30b37b10b17fd1e670700b30ccbecc0ccbe0e1505070700b35cc5cc0b30fd1e7fd,0x1e805b3b35f60fd1eafd1ebfd1ec0b30cc0b30cc0b35b30b35b30b35cc0b35cc0b3050fd1ed0f455b35cbcce0b3f3fb3fd1efb3fd1f0b3fd1f1b3e2fd1f2b3fd,0x1f3f37fd156fb6fd1a7fd1f4fd1f5f92f93b3f94fd1f9b3fd1fafd1fbfd1fcfd1fdfd1fefd1fffd200fd201b3f28fd203b3fd204fd205f95fd207b3fd208fd20,0x9b3fd20afd20bf45f45b3fd20ccbcb0c6c60b7b7fd20d0b7b7fd20e0b30b7becc0be0b7b3fd20f0c6c60b3b0b70b7b0b30b7b7b10b1b7fd2107070e0fc600fd1,0xf40fd211b70c60c670b00707007700b7b70bab0b0bafd212fd213fd214fd2150e2b00707070b00b00b70b7bab0bab0f200fb70e0fc700fd1f50fd211b70c60c6,0xc6c65050fd216fd2170fd2180fd21905500b5fd21ab50fd21bfd21cfd21d0f550f3dfd21efd21f5fd220fd2215fd222fd223fd224fd2250e2b30be0b30be050,0x505050c6c60b5fd2260fd22750b5fd2280fd10bb55fd229b3fd22a0fd22b5fd22cfd22dfd22e0b3fd22ff240b1fd230b10f055fd2315fd0d40c6b77c60fd2327,0xc60fd2330c60c6becc0c60c6b3fd2340c6fd2357c60fd2367c60b37c60b17b10f247070e0fc800f920c60c60c6c670707fd237070fd23807700b5b50b7fd239f,0xd23ab7fd23bfd23cfd23dfd23e0e270707070b50b50b50b5b7fd23fb7fd10d0c6fd2350c6c6fd2400c6c6fd2410c60be0c60b30c6b70c65b70c65b30c6c6b10b,0x1c6fd242f380f3a0e0fd1c600f930c60c60c6c65050fd2430fd244005500b7fd245b70b75b0b05fd246fd247fd248fd2490e250505050b0b70b750b7fd24a0b7,0xb75b05b05b3f615b3b3fd24c5b3b3fd24d5b35b3becc5be5b3b3fd24e5b3bab3b7fd24f5c6bab3b7fd2505b3b35b3b3b15b1b3fd2517575e0fc955b375755fd2,0x52b35b35b37575b955b9bab7b7ba5b3b35fd253fd254fd255fd256b95b95e2b95b955b3babab75bab7bab75b35b3f4b0fb80e0fca00f940e15fd252b35f620b3,0xb3b3fd2580f96005500fd25afd25b05b0b05fd25cfd25d0f260f3efd25efd25ffd260fd261fd262fd2630e25050b30be0b30be05050b0050b70fd22b0c60fd2,0x640fd2650fd0d85f61f625b0fd2665fd10eb0fd267f2b0b1fd268b10cb5b3b3b0f365fd269b0f5b5fd26a5b35fd26bbecc5be5fd26cb3fd110b0b75fd26db0c6,0x5b75f62fd26eb0cb5b1b0b15f2b7575e0fd1c955fd1f9b05755b35f625f42f427575b955b9b0fd26ffd270b05b0b05fd271fd272fd273fd274b05b95e2b95b95,0x5fd275b0b0fd2765b0fd277b0fd0e25b05b00b3fd26e0b3b3fd2780b3b3fd2790b30be0be0b30c60b70b30b75b3b30b3b3b10b1b3fd27af4c0f5d0e0fd1ca00b,0x30e15b30b35f42f42fd27b0fd27c005500b7b705b3b35fd27dfd27efd27ffd2800e250505050ba050b70b75b3fd2815b3b37b1b17f25fd282fd2837f5cfd284f,0xd2857b37fd286becc7be7fd287b3fd2887b7fd289fd28af24f247c6fd28bfd28cb7fd28d7b3fd28efd28ff2bf2b7cbfd290fd291b3fd292b6f97fd2947f30fd1,0x577fd1a8fd1a977fcb77fd1fa7fd216fd2177fd237fd2437fd2587fd27bb1fd295b17b1b6f97fd29677fd297fd298fd299fd29afd29bfd29cfd29df9afd29fb6,0xb1fd2a0b1b6fd2a1fd2a27fd2a37fd2a47fd0f97b6fd2a57b1fd2a67fd2a7fd2a8fd2a9fd2aab6b1b1b6b6b1b1b6f4d0fb90e0f9000fd1fb0e15050b1fd295b1,0xe00b10fd294b105500fd2abfd2ac05fd2adfd2ae5b1e2fd2af0b10b1b1fd2b00e250505050b30b10b10be0fd2b1050b10b10b70b10b10fd2b25b15b15b30b10b,0x15fd2b3b1e07b1fd2b47b1b1fd2b57b1b1fd2b67b17b1becc7b17b1b3fd2b77b1b1fd2b87b1b1b77b1b1fd2b97b1b1b3b1e07f7d7fd1aa77fcc77fd1fc7fd218,0x7fd2447f967fd27c7b1e1f21b1fd2ba77fd2bbfd2bcf9bf40fd2bffd2c0fd2c1fd2c2fd2c3b1e2fd2c4fd2c57fd2c67fd2c77fd0fd7b1f637b1b17f64f41f33f,0xd2ccb1e50b1b10f8cfd2cdfd2ce0f58fd2cffd2d00b30be0be0b30c60f240f050b70b35f2b0cb5b3b6f97fd2b4f4ef700fd1820fd1ab00fcd00fd1fd00fd2190,0xfd23805050b6f970b1b1f21b105500fd2d1fd2d205fd2d3fd2d45b6b1b1b60e250505050fd2d5050b10b65b15b60b30fd2d60fd2d70b3f71fd1370f85fba0e0c,0xc00b30e1b90b90fd2960fd2ba0bee00b3b30b30fd2d80b30b70b3b9b30b3b9b30b3b3b10b1b3fd2d9beccbee00b30fd2dafd2db0b9b3b3b9fd2dcfd2ddfd2def,0xd2df0e2b90b90b3be0becc0b30b90fd2e00fd0e7b9b3b9b30b30b3fd2e1fd2e20b30b3fd2e3fd2e4bee00b3b30b30fd2e50b30b70b3b9b30b3b9b30b3b3b10b1,0xb3fd2e6f4ff720bbfbb0e0cc00b30e1b90b90fd2970fd2bb00b3bebef1ce00bbfd2e70b9bbb3b9fd2e8bbfd2e9bb00cc0b300b90b90be0be0b30b90fd2ea0fd0,0xe9b9b3b9b30b70fd2eb0fd2ec0c6f1a0f860e0fce00fd1fe0e1ba0b00fd2980fd2bc0b7b7fd2ed0b30b7becc0be0b7b3fd2ee0b7b70b3b0b70b7b0b30b7b7b10,0xb1b7fd2ef0c4c40b7fd2f0b7e00b7bab0b0bafd2f1fd2f2fd2f3fd2f40e2b00c40c40c40b0b70b7b00b70b7bab0bab0f50bbbbfd1acfc2dbfd1d0dbfd1e7fd1f,0xfb7b5fd21ab5b7fd245fd2f5fd2f6b5f55b5c6fd2f7fd2f8b7fd25afd26fb7fd299fd2abf9bfd2d1fd2dabbdbbbb7fd2f0b7b5f43bbb7bbb7e0bbf22bbfd2fbf,0xd2fcbbfd2fdbbfd2feb7b5b5b7fd2ffb3b5beb5b3dbbeb7dbfd0dcb7fd300dbfd301dbb5fd2edf43b7b5b7b5b7b5b7b5b7fd302b3fd303b5fd304fd305fd306f,0xd307fd308b5b3fd309f24b5b1fd30ab1b5f05b7fd30bb7fd0ecc5c6fd30cfd30dc5f3dfd30efd30fb7e0c5b3d7bec5befd310b3b5f43fd311c5b3fd312fd313c,0x5f9cb7b3c5f05fd315b1c5b1fd316f24f51fadf87fd1adf8ed7fd1d1d7fd1e8fd200b7b5b5b7b7fd25bfd270b7fd29afd2acf40fd2d2fd2dbd7d7fd2e7b7b7b5,0xf43c5e0b7fd317fd318b7fd319fd31afd31bf9dfd31df65b7b5b5b7b7d7fd0ddb7f23d7fd320d7b7b5fd321b7f1eb5b7b5b7b5b7fd323b7fd0ed0b70fd3240c6,0xfd325bbb7fd3110b30be0be0b30b7b70b3b0b70b7b0b30b7b7b10b1b7fd326fa50bb0e0fcf00fd20100fd21b00b7ba0b00fd29b0fd2bf00c4c400b7bbb7c5e0,0xbab0b0bafd327bbfd328bb0e2b00c40c40c40b00b00b70b7bab0bab05b35fd3295fd32a5b3fd13e5f885e0fd1d355b3ba5b75e2fd29c5fd2c05b3b3fd32b5b35,0xbe5be5b35b3bab75b3bab75b3b35b3e0b1f2b5b1b3b3fd32cfd32db955b9bab7b7bab3fd32eb3e05b3fd32ffd330fd331fd332b95b95e2b95b955b3babab75ba,0xb7bab75b35fd08ef52bbbbfd1aeb3f00fd1d4f00b3f28b0fd220fd239b0b3b0b0b3fd333fd334b0f26b0f5bfd335fd336fd29dfd2adfd2c1fd2d3b3bbf00bbb0,0xbbfd317b0b3fd32eb3b0f9ebbb3bbb3b3fd338bbfd339bbb0f00b3b0b3b0b0b3e0b0beb0b3f00beb3f00b3f00b0e2b7b0fd304b0b7b0fd33ab0fd33bb0fd0f0b,0xfd32bf9eb3b0b3b0fd33cf2bb0b1fd33db1b0cbb0f36fd33efd33fb0f3efd340fd341b3e0b0b3d9beb0beb3b3b0b7b0fd342b0f9cb0b7b0f9efd343b0cbfd34,0x4b1b0b1fd345f2bf53f7ef89fd1afb3d9fd1d5d9b3fd203b0fd221fd23ab0b3b0b0b3f9afd2aefd2c2fd2d4b3d9d9b3b0f22fd318b0b3b3b0f9eb3fd102b3fd3,0x46fd347fd348fd349b0d9b3b0b3b0b0b3b3d9b3d9b0fd34ab0b0fd34bb0b0fd34cb0fd0d5b3b0b3b05b35fd34d5b35fd34ebbb3fd3435b35be5be5b35b3bab3b,0x7fd34f5b3bab3b7fd3505b3b35b3b3b15b1b3fd351f735bb5e0f9155b3ba5b75e2fd29f5fd2c35b955b9babbb7ba5b3bbb3b3fd102b3fd352bbf29bbb95b95e2,0xb95b955baba5bab7bab75b35b3b6f25fd354fd355f9ffd357b6f8cf39faef8afd1b0f8fd0fd1d7d0f60fd204fd212fd222fd23bfd246fd253fd260fd271fd27d,0xb6b1b1b6b1e0b6b3d0beb6befd358b3b6b7fd359f24b6f05fd35ab7b6b3fd35bf2bb6cbfd35cb3b6fd35dfd35efd2dcd0d0fd2e8fd2f1fd2fbfd2fcfd319fd31,0xafd327fd32ffd338fd346fd352b1fd35fb1e0b6fd35dfd360d0fa1d0fa2d0fd0ded0b6b1b1b6fd363fd364fd365fa3b6b1b1b6b6b1b1b6f74bbbbfd1b1fc3bef,0xd1d8befd1eafd205fd213fd223fd23cfd247fd254fd261fd272fd27eb1fd2a0b1e2fd367b1fd368b1e2fd369b1fd36afd2ddbebebbfd2f2bbfd31bbbfd330bbf,0xd347bbb1fd35fb1e3fd35eb1fd36bbefd36cbefd36dbefd0dfbeb1e2b3b1fd36eb1e2beb1ccfd36ffd370fd371fd372b1e2b7b1e2fd373b1e2fd0d9b1b3b1e2f,0xd374b1e3fd375b1e0fd376b1b1fd377b1e0beb1e0b3b1e0fd378b1e0b7b1e0fd379b1e0b3b1e0f75fd15cfbcfd1b2fc4d5fd1d9d5fd1ebf95fd214fd224fd23d,0xfd248fd255fd262fd273fd27fb1e1fd2ded5d5fd2e9fd2f3fd2fdf9dfd328fd331fd339fd348f29b1e2fd37ab1fd37bd5fd37cd5fd37dd5fd0e0d5b1e1fd37ef,0xd37ffd380fd381b1e5b6f5cfd382fd383b6f58fd384fd385b1e0b6b3d4beb6befd386b3b6b7fd387f24b6f05fd388b7b6b3fd389f2bb6cbfd38ab3b6fd35dfd3,0x77f76bbbbfd1b3fd1c1d4fd1dad4fd1ecfd207fd215fd225fd23efd249fd256fd263fd274fd280b6fd2a1b1b1fd2c4b6fd2dfbbd4bbfd2f4bbfd2fefd31df65b,0xbfd332bbfd349bbb6fd35db1e0fd37ab1fd38bd4fd38cd4fd38dd4fd0e1d4b6b1b1b6fd38efd38ffd390fd391b6b1b1b6b6b1fd392b1b6fd0dbf770f3b00b30f,0xd3930fd3940c600cc00b30e1b90b00fd2a20fd2c500b3b3fd395b3fd3960b30c4c400b7b70b9b0b0b9fd360fd36bfd37bfd38b0b3b30bebe0b3b0b30b3b0b30b,0x3b3b10b1b3fd3970beb70b30be0b00b90c40c40b0b30b3b00b70b7b9b0b9b00c60fd3980b30fd3990b3c4fd39a0b3c4fd39b0b3b30bebe0b3b9b30b3b9b30b3c,0x4b10b1c4f24f780fd18d0e0cc00b30e1b90b90fd2a30fd2c600c4ccc40b30b5b50b9b3b3b9fa1fd36cfd37cfd38c0b30be0beb70b3b90b9b30b3c40c4cc0b5b3,0xb3b90b50b5b9b3b9b3fa60fd18e00b30fd39c0fd39d0b300cc00b30e15050fd2a40fd2c700b3b3fd39eb3fd39f0b305500b7b705b3b35fa2fd36dfd37dfd38d,0xb3b30b30b70b30b75bebe0b3b3b10b1b3fd3a000b70b305beb30b35be05050ba050b70b75b35b3fa70fd18f00b30fd3a10fd3a20b300cc00b30e1b90b90b6fd,0x2a50b1f6300b3b3fd3a3b3fd3a40b30b3bebecc00fd300f230b9b3b3b9b6b1b1b60b1b10b30f240b30b70b3b9b30cbb9b3b6bebe00cc0b300b90b9b1beb10b1b,0x6be0b30b90b10b6b9b1b9b60b10fd3a50b10fd3a60b1b1fd3a70b1b1fd3a80b1b30b10fd3a90b10b70b1b9b30b1b9b3b1e0f540fd1900e0cc00b30e1b90b90b1,0xfd2a60b1b100bebe00fd301fd3200b9b3b3b9b1e10e2b90b90b1e0cfe00b30b90b10b1b9b1b9b1f790fd1910e0fd1db00b30b30fd3aa0fd3ab0c60e15b305fd2,0x750fd2a70f64005500b3b3fd3acb3fd3ad0b30b7b705b3b0b0fd34a5fd363fd36ffd37efd38e0b30be0b30be0e250505050b3b75b3b30b3b3b10b1b3fd3aeb0b,0x7b30b35b30b70b75b0fd3af5b3b0fa8f80f31f8db3f06fd1dcf06b3fd208b0b5fd226b5b0b7bab0b0babab7b0fd22bb0c6bab7fd2a8fd2b1f41fd2d5b3f06f06,0xb3b0b7b5b5fd321b0bab0b0babab7b0fd304b0f9cbab7fd364fd370fd37ffd38fb0b3b5b5b3b0bab0b0babab3b0beb0b3babeb3f06b3f06b0b7b3b0b7b0b3b0b,0x3b3b0b5b0b5b0b7b7bab0bab0bab7b0b1bab1b0cb0b70fd3b00c60fd3b10b7b7fd3b20b7b7fd3b30b30b7becc0be0b7b3fd1100b3b3b0b7b70cbb7b10b1b7f2b,0xf7a0fd1930e0fd1dd00fd20900fd22700b7bab70b0fd2760fd2a90f3300c4c400b7e0f1e0bab7b0b0fd34bbafd365fd371fd380fd3900b300b300b00c40c40c4,0xb3b0b7b0b7b30b70b7bab0fd3b4bab7b05c65fd3b55b35fd3b65b3b0fd3b75b3b0fd3b85b35be5be5b3b0b3b75b3b35b3b0b15b1b0f24f7b5fd1945e0fd1de5,0x5b3b05b55e2fd2aa5fd2cc5b955b9b0b5b5b05b0b05fa3fd372fd381fd391b05b95e2b95b955b3b0b3b0b7b3b0b5b0b55b05b0faa0fd1950e0fd1df00fd20a0b,0x70fd3b90fd3ba0c60e1ba0b00b60b100c4c400b7b7fd3bbb7fd3bc0b70b7b70bab0b0bab6b1b1b60b30be0b30be0e2b00c40b10c40b1b10b3b0b70cbb0b3b6b7,0xf050b00b0b1b7b10b1b6b7bab0b1b0fabfd166fd196fbefc5f11fd1e0f11fd1edfd20bb7b5fd228b5b7fd24ab7fd265fd277b7b1e2fd3bdb1e2fd3befd2e0f11,0xf11fd2eab7b5b5b7b7fd33bfd34cb7b1e2fd3bfb1e2fd3c0b7b5b5b7b7f11fd0e3b7b1e2b3b1e2beb7b5b7b5b1b7b1e3f05b1e3b3b1e2fd3c1b1e0fd1515f325,0xe0fd1e155b3ba5b755b35fd3c25fd3c35b35e1b65b15b955b9bab7b7ba5b3b3fd3c4b3fd3c55b35b3b35b6b1b1b6b95b955b35be5b35be5e1b95b955b3bab7ba,0xb75b35baba5bab1b1b65b1b1b6cbcbb1b3b15b1b6cbfacfd167fd198fd1b6b3f2afd1e2f2ab3fd20cb0fd231fd23fb0b3b0fd266b0b3fd281b1e2fd3c6b0b1b0,0xb1b1fd3c7b3f2af2ab3b0fd30bfd323b0b3b0b0b3b1e2fd392b1fd3c8b0b1b0b1b1fd3c9b0f2ab3b0b3b0b0b3b1e2b3b0b1b0b1b1beb0fd3afb0b0fd3b4b0b0b,0x1b0b1b0b7b0b1b0b1b0fd3cab1b3b1e0b0b1b0cbb1e1]) c l8 n8
  have n9:47=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 47 rx9 (dH rP 62 54 [0xf16f17f18f0bf12ccf1fccf13f07f2df19f2ef34f46f2ff47f35f6af36f6bf25f6cccccfa4f48f6df49f6ef6ff4af37f20f38f4bf4cf30f4dccf4eccf70ccfd1,0x10ccf71ccfd137ccf4ff72f1af50f51fa5f24f24fd13ef52f2bf2b]) c l9 n9
  exact lSr2 rB l10

def T_raw:=3635099180755648456
def wit:Circuit:=⟨[⟨.and,[0,1]⟩,⟨.and,[6,5]⟩,⟨.or,[7,4]⟩,⟨.not,[8]⟩,⟨.or,[6,3]⟩,⟨.and,[10,9]⟩,⟨.or,[0,2]⟩,⟨.and,[1,10]⟩,⟨.not,[13]⟩,⟨.and,[14,12]⟩,⟨.or,[1,5]⟩,⟨.and,[15,16]⟩,⟨.or,[17,11]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=8) (p1:=24) (p2:=60) (p3:=62) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_129072__k13
theorem PEqualNP.Outside.V_meta_129072__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3635099180755648456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3635099180755648456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129072__k13.upper, PEqualNP.Outside.V_meta_129072__k13.lower⟩
