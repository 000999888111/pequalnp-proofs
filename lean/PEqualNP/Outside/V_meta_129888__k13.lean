import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129888__k13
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


def WD:=[[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffffff00000000,0xffccffccffccffcc,0xffffffffaaaaaaaa,4042322160,0xffffffffff00ff00,0xf0f0f0f000000000,0x5050505050505050,0xfff0fff0ff00ff00,0xffffffffcccccccc,0xf000f000f000f0,0xfff0fff0fff0fff0],[0xffffccccffffcccc,1347440720,0x5555555555005500,0xaaaaaaaafafafafa,0xfcfcfcfcfcfcfcfc,0xfafafafafafafafa,0x5555555500000000,0xcc00cc00cc00cc,0xffffaaaaffffaaaa,0xf0f00000f0f0,0xffffff00ffffff00,0xfffcfffcffccffcc,0x3333333300000000,0xf0f0f0f0f000f000,0xfffffffff0f0f0f0,0xeeeeeeeeeeeeeeee],[0xffffffff50505050,0xf0f0f0f0a0a0a0a0,0xffffffffffccffcc,0x3333000033330000,0xfafafafaaaaaaaaa,0xff00ff00000000,0xf0f00000f0f00000,0x3300330033003300,0xaaaaaaaaaafaaafa,0xffff5555ffff5500,0x3333222233332222,0x5555555550505050,0xf0f0f0f00000000,0xffaaffaaffaaffaa,0xfffff0f0fffff0f0,0xcccc0000cccc],[0xff00ff00cc00cc,0x3030303030303030,0xbbbbaaaabbbbaaaa,0xfcfcfcfccccccccc,0xa0a0a0a0f0f0f0f0,0xeeee0000eeee,0xaafaaafaaafaaafa,0xff33ff33ff00ff00,0xffffffffffff0000,0xff00ff00aa00aa,4210752250,0xbbbbbbbbaaaaaaaa,0x3333330033333300,0xffffffffffaaffaa,0x33003300000000,0xfffffffffafafafa],[15728880,0xdcdcdcdcdcdcdcdc,0x3330333033303330,0x2222222222222222,0x5555550055555500,0x5500550055005500,0x5555000055550000,0x4444444444444444,0xaaaa0000ffff0000,0x3333333322222222,0xff000000ff0000,0xfffcfffcfffcfffc,0xf0fcf0fc00cc00cc,0xffffffffeeeeeeee,0xff00ff00ee00ee,0x5454545454545454],[0xf0f0c0c0f0f0c0c,0xf0f0f0f0f000f00,0x5555555555445544,0xaaffaaffaaaaaaaa,0xccccfcfcccccfcfc,0xc000c00cc00cc,0x5550555055505550,52982716575792,0xf0f0f0f0a0a0a0a,0x3333333333003300,0xf0f0f0faaaaaaaa,0xffff5555ffff0000,0xffff0000ff00,0x3333303033333030,0xfc00fc00fc00fc,0xaaaa0000aaff0000],[0x5555555544444444,0xccffccffcccccccc,0xffff0000ffcc,0xff55ff55ff00ff00,0xffffffff00f000f0,0xff00cc00ff00cc,0xffffffccffffffcc,0xaaaafafaaaaafafa,0xf0f00000f0f0000,0xaafa0000aafa,0xafafafafaaaaaaaa,0xcccc0000cccc0000,0xc0c0c0ccccccccc,0xaaaa0000fafa,0xffeeffeeffeeffee,0xfafa0000fafa],[0xfffc0000ffcc,0xf000f00ff00ff00,0x3232323232323232,0xf0f0c0c0f0f0c0c0,0xaaffaaffaaeeaaee,0xc0c0c0c0c0c0c0c,0xa0a0a0afafafafa,0xfffcfffcff00ff00,2868554490,0xff0fff0fff00ff00,0xaabbaabbaaaaaaaa,0x5511551155005500,0xff50ff50ff50ff50,0xaaaa0000aafa0000,0xffffffffaafaaafa,4294963440],[0xfffffcfcfffffcfc,0xafafafaf00000000,0xffffffff0000f0f0,0xffff0000eeee,0xff00ff00fa00fa,0xaaaa0000aafa,0x5550555055005500,0xffff0000fffff0f0,0x5555505055555050,0xffff5050ffff5050,0xa0a0a0a0a0f0a0f0,0xf0f0f0ffafafafa,0xf5f5f5f5f0f0f0f0,4244438268,0xff00ff00fff0fff0,0xffffffffffffaaaa],[0xffff0000aaaa,0xddddddddcccccccc,0xee00ee00ee00ee,0xfcfcf0f0fcfcf0f0,0x33002200330022,0xfc00fc00cc00cc,0xfcfcfcfc00000000,0xff00ff00f000f0,0xa0a0a0a0a0a0a0a,0xf000f000f000f00,0xffff00f0ffff00f0,0xfafaaaaafafaaaaa,0xf0c0f0cffccffcc,0x33003300220022,0xff0cff0cffccffcc,0xfff0fff0fff0ff00],[0xfffffffffff0fff0,0xff0fff0f00000000,0xf000f000f0f0f0f0,0x3322332233223322,0xfff0ffc0fff0ffc0,0xf0f0f000f0f0f00,0x33000000330000,0xaaaa0000fafa0000,0xf0f0f0ff0f0f0f0,0xcfcfcfcfcccccccc,0x3333333332323232,0xbbaabbaabbaabbaa,0xbabababababababa,0xfefefefefefefefe,0xf000f000f000f000,0xccfcccfcccfcccfc],[0xff00fc00ff00fc,0xfcfc0000fcfc,0x5554555455545554,0xff00aa00ff00aa,0x8888aaaa8888aaaa,0xfa00fa00fa00fa,0x7373737350505050,0xfcfcfcfca8a8a8a8,0xaa00aa00fa00fa,0x5050505050005000,0xffffffff0000eeee,0xffff0000cccc,0xdddcdddcdddcdddc,0xcccc8888cccc8888,0xaabbaaaaaabbaaaa,0xfff00000ff00],[0xffff0000ffcc0000,0x3333333330303030,0xa0a0a0a0a0a0a0a0,0xddccddccddccddcc,0xf8fcf8fcf8fcf8fc,0xf0f05000f0f0500,0xffdcffdcffdcffdc,0xa0a0f0f0a0a0f0f0,0x5554555455005500,0x5554555455445544,0xf0f0f0f50505050,0xff0fff0faa0aaa0a,0xf050f050f000f000,0xaafa0000aafa0000,0xff50ff50ff00ff00,0xffee0000ffee],[0xfff0fff0aaa0aaa0,0xf0f0f0f0f0f00000,4293984240,0xc0c0c0c0c0c0c0c0,0xffff5500ffff5500,0x2233222222332222,0xfcfc0000fcfc0000,0x2323222223232222,0xc0c0f0f0c0c0f0f0,0xf3f3f0f0f3f3f0f0,0xffff5550ffff5500,0xfffcfffc00000000,0xfffffff0ffffff00,0xfff0fff0ffa0ffa0,0xfffcfffccccccccc,0xddddddddddccddcc],[0xeeee0000eeee0000,0xfffafffaffaaffaa,4294967040,0xffffffffffffff00,0xa0f0a0f0a0a0a0a0,0xe0e0e0e0e0e0e0e0,0xaeaeaeaeaeaeaeae,0x5544554455445544,0x2232223222322232,0xf0f04040f0f0404,0x88cc88cc88cc88cc,0xfcfcf8f8fcfcf8f8,0xababaaaaababaaaa,0xf0f0a0a0f0f0a0a0,0xbb00aa00bb00aa,0xbb00aa00bb00aa00],[0xddddccccddddcccc,0xf000f00aa00aa,0xfffc0000ffcc0000,1414812756,0xff0fff0fff0aff0a,0xf0f0f0f0f0a0f0a0,0x5555555555505550,16384250,0x1111111111001100,0xffafffafaaaaaaaa,0xfafafafa00000000,0x5050505000000000,0xff00ff00500050,0xf0f0f0f0c0c0c0c,0x50ff50ff50505050,0xfff0fff000000000],[0xf3f3f3f3f0f0f0f0,0xf000f000000000,0xf0fff0fff0f0f0f0,0xb0b0b0b0a0a0a0a0,0x8888888888888888,0xbbbabbbabbbabbba,0xff0fcc0cff0fcc0c,0xf0f3c3c0f0f3c3c,0xffff3030ffff3030,0xff00f000ff00f0,0xff00fff0ff00fff0,0xf0f0a0a0f0f0a0a,0xffff4444ffff4444,0x5555444455554444,0xfff0ff00fff0ff00,0xff54ff54ff54ff54],[0xff00aa00ff00aa00,0xfff00000fff00000,0xfcfcccccfcfccccc,0xfffafffafffafffa,0xffffffaaffffffaa,0xf000f000f030f030,0xf030f030f000f000,0xf0f0f0f5a5a5a5a,0xf0f00000f0f05050,0xfcfcfcfcfcccfccc,0xc0c0c0c0ccc0ccc,0x55555555f0f0f0f0,0xf5f5f5f5f5f0f5f0,0x505050505000500,0xff00ff00ff50ff50,0xffafffafff00ff00],[0xafafafafaf00af00,0xffbbffbbffaaffaa,0xf0f0f0f0f0f0a0a0,0xff33ff33ff22ff22,0xffffffffffeeffee,0x5555555500005050,0xf0f00000f0f000f0,0xf0f0f0f0c0c0c0c0,0x1111111100000000,0xf2f2f2f2f2f2f2f2,0xc8c8c8c8c8c8c8c8,0xcfcccfcccfcccfcc,0xee00ee00ee00ee00,0x7350735073507350,0x3333333033333330,0x4444545444445454],[0xf000c000f000c,0x5555545455555454,0xfff00000fff0,0xf0f0f000f0f0f000,0xf0a0f0a0f0a0f0a0,0xccccc0c0ccccc0c0,0xf0000000f0000,0xccffccccccffcccc,0x3333cccc3333cccc,0xff33ff00ff33ff00,0xfffcff00fffcff00,0xfafa0000fafa0000,0xf3f03300f3f03300,0xa0afafa0a0afafa,0x2300230023002300,0x3300220033002200],[0xf0ff0f00f0ff0f0,0xf5f5f0f0f5f5f0f0,0xaaaa0000aaaa0000,0x50005000500050,0x5555555055555500,0xaaaafffaaaaaffaa,0xffffffff00ee00ee,0xcf00cf00cc00cc,0x5073507350505050,16515324,0xfcfcfcfcfc00fc00,0x33003300320032,0xfefefefeaaaaaaaa,0x32003200320032,0xaafaaafa00000000,0x5555555500500050],[4294770684,0xafafafafafaaafaa,0xffddffddffccffcc,0xff00ff000000ee,0xffff0000eeee0000,4294922320,0xffcfffcfffccffcc,0xf0f0f0fcccccccc,0x55005500500050,0xffafffafffaaffaa,0xffffffff54545454,1431328080,842150450,0xfff0fff00f000f00,0xaaffaaffaafaaafa,4294902000],[16711920,0xff00ff000000f0,0xaf00af00aa00aa,0x4040404050505050,0x5000500050505050,0x2222222232323232,4008636142,0xfffffffffcfcfcfc,0xccccccccfcfcfcfc,0xffffffffffffcccc,0xeaeaeaeaeaeaeaea,0xaa00aa00aa00aa00,0x7070707070707070,0xcc00cc00cc00cc00,0xcececececececece,0xeee0eee0eee0eee0],[0xe0e0e0e0e0e0e0e,0x1010101010101010,0x1110111011101110,0xafaaafaaafaaafaa,0x4454445444544454,0x3330330033303300,0xf0f0f0c0f0f0f0c,0xfffffff0fffffff0,0xfffffafafffffafa,0xffff0c0cffff0c0c,75058848482372,0xeeeeaaaaeeeeaaaa,0xffccff00ffccff00,0x5555554455555544,0xccff88aaccff88aa,0xbbbbbbaabbbbbbaa],[0x3333323233333232,0x1111000011110000,0x303000003030000,0xf00ff000f00ff00,0xcfcfcccccfcfcccc,0xf5f50000f5f50000,0x5555f0f05555f0f0,0xf0f05050f0f05050,0xaafeaafeaafeaafe,0xaaffaaaaaaffaaaa,0xafafaaaaafafaaaa,0xffffeeeeffffeeee,0xff000000ff00,0xccc0ccc0ccc0ccc0,0xffdcffdcffccffcc,0xafafafafaf8caf8c],[0xfffcfffcff0cff0c,0xf0c0f0c0fcc0fcc,0xfffcfffc0f0c0f0c,4785147618525184,0x3333333300002222,0xf0f01010f0f01010,0x3333333350505050,0x54005400540054,0x55005500440044,0xfcfcfcfc0c0c0c0c,0x3333333333223322,0xff00ff00ee00ee00,0x3330333033003300,0xf000f000f050f050,0xcfcfcfcfcececece,0xccffccffcceeccee],[0x5505550555005500,4293853166,0xffff0f0fff000f00,0xf0f0f0fff00ff00,0x2233223322222222,0xfbfbfbfbfafafafa,0xb0b0b0b0a0a0a0a,0xfafffafffafafafa,0xa0f0a0f0a0a0a0a,0xffffffffff50ff50,0xc0c0c0c0f0f0f0f0,1431654480,61680,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0x4c4c4c4c4c4c4c4c],[0xffe0ffe0ffe0ffe0,0xfe00fe00fe00fe00,0xfef0fef0fef0fef0,0xf0e0f0e0f0e0f0e0,0xfeeefeeefeeefeee,0x3222322232223222,0x5444544454445444,0x1100110011001100,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0x4544454445444544,0xff00fc00ff00fc00,0xff0fff0cff0fff0c,0xfff0ccc0fff0ccc0,56281251459888,0xffffccfcffffccfc],[0xf0a0f0a0f0a0f0a,0xff30ff30ff30ff30,0xaa00aa00aa00aa,0xffffaeaeffffaeae,0xf3f3a2a2f3f3a2a2,0xaeae0000aeae,0xafafaeaeafafaeae,0x703050007030500,0xff004400ff0044,0xfffcf0f0fffcf0f0,0x7733550077335500,0xc0f0c0c0c0f0c0c,0xffccff88ffccff88,0xfefefafafefefafa,0xfffcfff0fffcfff0,0x505040405050404],[0xf030f000f030f00,0xffcc0000ffcc0000,0x3300ff003300ff00,0xff00cc00ff00cc00,0xcc88cc88cc88cc88,0xfc00fc00fc00fc00,0xddddddccddddddcc,0xdcdc0000dcdc0000,0x2323000023230000,0x7373505073735050,0xffccaa88ffccaa88,0xffcceeccffcceecc,0xf3f3f2f2f3f3f2f2,0x303020203030202,0xccffcceeccffccee,0x3131303031313030],[0x3232222232322222,0xdddddcdcdddddcdc,0x2222323222223232,0x88bb88aa88bb88aa,0xb0b0a0a0b0b0a0a0,0xfbfbfafafbfbfafa,0xb0b0a0a0b0b0a0a,0x4040505040405050,0x1111110011111100,0xdddd0000dddd0000,0xcfcf0000cfcf0000,0xccfeccfeccfeccfe,0x3333332233333322,0xf0fff0f0f0fff0f0,0xa0aaaaa0a0aaaaa,0xcccccc00cccccc00],[0xffff0a0affff0a0a,0xf0f0fafaf0f0fafa,0xff44ff44ff44ff44,0xffc8ffc8ffc8ffc8,0xaaeeaaeeaaeeaaee,0xff0fff0fffaaffaa,0xf0f0f0fffaaffaa,0xf000f00ee00ee,0x5555ffff0000aafa,0xffff5554ffff5500,0xffff0000aafa,0xfafe0000aaee,0x1111ffff0000eeee,0xff0fff0f50005000,0x3030303aaaaaaaa,0xfffcfffcaaa8aaa8],[1431590228,0xf0f0f0feeeeeeee,0xfff0fff0aa00aa00,0xccccfffcccccffcc,0xf000f00fa00fa,0xfffcfffcfffcffcc,0x5555555500f000f0,2868816638,0xaaaaaaaaaafeaafe,0xaaff0000aaee0000,0xaaff0000aaee,0xffff5511ffff5500,0xaaee0000aaff0000,0x88c888c8aafaaafa,0x5511551155105510,0xaaefaaefaaeeaaee],[0xf0f0f0f050005000,0xf0f0000ffff00f0,0xffffaaaaffffaafa,0x330033f0f0f0f0,0xfffefffeaaaaaaaa,0xfafefafeaaeeaaee,0xfffa0000ffaa,0xffeeffeeff00ff00,0xff11ff11ff00ff00,0xf0f0fefe0000eeee,0xffff1111f0f01010,0xf0fefef0000eeee,0xfff0ff10fff0ff10,0xffff111100000000,0xef00ef00ee00ee,0xff32ff32ff32ff32],[0xffffffff00fa00fa,0xfffafffaff00ff00,0xfafafafafa00fa00,0x3333333300003232,0xff00ff000000fa,0xffffffff00500050,0xefefefefcccccccc,0xff0fff0fcc0ccc0c,0x3303330333003300,0xff00ff00fffcfffc,0xfc00fc00fcfcfcfc,5242960,0xfff0fff0ccc0ccc0,858796848,0x5555555554545454,0xccc0ccc0fff0fff0],[0xccccccccfffcfffc,0xf000f000a000a0,0x3333333322322232,0x3333333322223232,0xff00ff00aa00fa,0xffccffccfffcfffc,0x5555000055555050,0xdd00dd00cc00cc,0x55f555f500f000f0,0xffffffff00fc00fc,0x33f333f300f000f0,0xff33ff33ff30ff30,0xaabbaabbaabaaaba,0x5545554555445544,0xffeeffee00000000,0xaaaaaafaaaaaaafa],[0xffffffff000000f0,0xfffc0000fffc,0xfffff0f0ff00f000,0xffff0000ffff00f0,0xff000000ff00f0,0xfffffffff0f0f000,0xf0f0f0f0f0f0f000,0xf0f0f0f0000000f0,0xfafafafafaaafaaa,0xbbbbbbbbbabababa,0xfffafffaaaaaaaaa,0x5151515150505050,0xdddcdddcddccddcc,0x5500550055505550,0xccccccccffffffcc,0x5055505550505050],[0xeeeeeeee00000000,0xffee0000ffee0000,0x1111111110101010,0xefefefefeeeeeeee,0xeeffeeffeeeeeeee,0xffffffff0000fafa,0xffffffffdcdcdcdc,0x3333333310101010,0xafafafaf8c8c8c8c,0x55005500000000,0xfffff0f0aaaaa0a0,0xffffffffaaaafafa,0xffff0f0faaaa0a0a,0x33003300300030,0xf0000000f0,0xa0a0a0a0b0b0b0b0],[858992688,0xbb00bb00aa00aa,0xffffffff55505550,0xfa00fa00aa00aa,0xdddddddddcdcdcdc,0xff55ff55ff50ff50,0x2323232322222222,0xf4f4f4f4f4f4f4f4,0xecececececececec,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0xf8f8f8f8f8f8f8f8,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0x1e1e1e1e1e1e1e1e,0x11ee11ee11ee11ee],[0x1f001f001f001f00,0xfe00fe00fe00fe,0x10f010f010f010f0,0xf0e0f0e0f0e0f0e,0xeee0eee0eee0eee,0xeefeeefeeefeeefe,0xee0eee0eee0eee0e,0xefeeefeeefeeefee,0xe0eee0eee0eee0ee,0xfac8fac8fac8fac8,0xc8fac8fac8fac8fa,0xaf8caf8caf8caf8c,0xfca8fca8fca8fca8,0xcf8acf8acf8acf8a,0xa8fca8fca8fca8fc,0x7530753075307530],[0x2322232223222322,0xf003c000f003c,0x7777445477774454,0xfffffffcfffffffc,0xf003f000f003f00,0xff00ff30ff00ff30,0xf0f0f0c0f0f0f0c0,0xf0fff0fcf0fff0fc,0xf000f030f000f030,0xffff3330ffff3330,0xccfc0000ccfc,0xccffccfcccffccfc,0x3300333033003330,0xcfcfcfcccfcfcfcc,0xaaa0aaa0aaa0aaa0,0x30f030f030f030f0],[0xf0c0f0c0f0c0f0c,0xccc0ccc0ccc0ccc,0x303040403030404,0xf0004000f0004,0xf0f0f8fcf0f0f8fc,0x50f0500050f0500,0xfffcfff8fffcfff8,0x3333444433334444,0x3030c0c03030c0c,0xffff88ccffff88cc,0x88cc000088cc,0xcccc4400cccc4400,0xddcc5500ddcc5500,0xaaff88ccaaff88cc,0x55ff550055ff5500,0x3000f0003000f00],[0xf000c000f000c00,0xaaffaaeeaaffaaee,0xffcc0000ffcc,0xffc0ffc0ffc0ffc0,0xf0c0f0c0f0c0f0c0,0xf3f0f3f0f3f0f3f0,0x303f2f20303f2f2,0xf3f02200f3f02200,0xb0bfafa0b0bfafa,0xfbf0aa00fbf0aa00,0xffdcff00ffdcff00,0xf300f200f300f2,0xaa88aa88aa88aa88,0xab00aa00ab00aa00,0x8caf88aa8caf88aa,0xccccdcdcccccdcdc],[0x2223222222232222,0x2300220023002200,9851770216054818,0xccefcceeccefccee,0xff00ee00ff00ee,0xfefeeeeefefeeeee,0x1111101011111010,0xeeeefefeeeeefefe,0xf2f22222f2f22222,0xddddd0d0ddddd0d0,0x2222f2f22222f2f2,0xc8c8fafac8c8fafa,0xfafa0a0afafa0a0a,0x3332333233323332,0xff00fa00ff00fa,0xccccfefeccccfefe],[0xdc00dc00dc00dc,0x3333101033331010,0xfcfca8a8fcfca8a8,0xff33ff22ff33ff22,0xfff0aaa0fff0aaa0,0xfff0ff50fff0ff50,0x3311330033113300,0xa8a8fcfca8a8fcfc,0x7575303075753030,0xab00ab00ab00ab00,0xfefeaaaafefeaaaa,0xaaaafefeaaaafefe,0x5555101055551010,0x5151505051515050,0x5511550055115500,0x3333f0f03333f0f0],[0x888c888c888c888c,0xfffaaaaafffaaaaa,0x5555555055555550,0xaaafaaaaaaafaaaa,0xbbbbbababbbbbaba,0xaf00aa00af00aa,0x5505550055055500,0x3303330033033300,0x5055505050555050,0x3033303030333030,0xffff2222ffff2222,0xffffa0a0ffffa0a0,0x5f5f00005f5f0000,0x505000005050000,0xafaf0000afaf0000,0x55000000550000],[0xfafaf0f0fafaf0f0,0x5050f0f05050f0f0,0xff55ff00ff55ff00,0xaaaaa0a0aaaaa0a0,0xaaaa0a0aaaaa0a0a,0xff0fff00ff0fff00,0xaaaa0000aaaa,0x44004400440044,0xff0cff0cff0cff0c,0x8c8c8c8c8c8c8c8c,0xfffcfffcaaccaacc,0xcf00cf00ee00ee,0xfffc5550ffcc5500,0xaaac0000aacc,0x1100ff000000ee00,0xaaaaaaaafafababa],[0xfffcfffc50505050,0x303030322222222,0xf000faaaaaaaa,0xff0fff0ffafafafa,0xff0fff0faaaaaaaa,0xfffcfffceecceecc,1357926640,0xc0c0c0cc8c8c8c8,0x303030332323232,0xf000f00fa00fa00,0xcfcfcfcfeeeeeeee,0xf0f0f0f0aaa0aaa,0xf0f0f0f0a0aaaaa,0xaafaaafaaac8aac8,0xaac8aac8aafaaafa,0xaaa8aaa8aafcaafc],[0x4b4b4b4b5a5a5a5a,0xb0b0b0bfafafafa,0xfffcfffccfcccfcc,0xf000ff000f000,0xaaacaaacaaccaacc,0xa0f0a0ffafafafa,0xa5a5a5a5a5f0a5f0,0x5a0f5a0f5a5a5a5a,0xf010f010f010f010,0x1010fefe1010fefe,4042325758,0xfcfcdcdcfcfcdcdc,0xfffffffff0f01010,4042264592,0xf0f0f0f00000e0e0,0xe0e0f0f0f0f0],[0xeeeef0f0fefe,0x3333333300320032,0x5f5f5f5f50505050,0xdfdfdfdfdcdcdcdc,0x8c008c00cc00cc,0x50dc50dc00cc00cc,0xfcfcfcfc50505050,0x50ff50ff50dc50dc,0xaf23af23af00af00,0xffcfffcfcccccccc,0xff33ff33fa32fa32,0xf0f0f0f0aaaaaaaa,0xf0f0f0f0a2a2a2a2,0xccccccccfafafafa,0x3300330033303330,0xff33ff33ff32ff32],[0xcc00cc00c800c8,0xaaaaaaaaf0f0f0f0,0xababababab00ab00,0x54ff54ff54545454,0x5500550055545554,0xffeeffee0f0e0f0e,0xffffffff55545554,0xf0fcf0fcf0fc00cc,4109694196,0xfb00fb00fa00fa,0x7773777355505550,0x1111111150505050,0x4444444455545554,0xfefe0000eeee,0x505050550505050,0xffff1111ffff1010],[0x2233223322322232,0x55005550505050,0xefef0000eeee,0xf0f0f0f0ff00ff0,0x3233323332323232,0xc000c000c00cc,0xf0f0fefef0f0fefe,0xff00ff00ffeeffee,0xffffffff32323232,0xfafafafac8c8c8c8,0xc8c8c8c8fafafafa,0xffff050500000000,0xfefefefecccccccc,0xccccccccfefefefe,0xff00ff00fffafffa,0xfa00fa00fafafafa],[0x2323232300000000,0xaf00af00000000,4283498320,0xffffffff00005050,0xffffffffffff5050,0xffff00005050,0xafafafafafaf0000,0xffaaffaafffafffa,0xccddccddcccccccc,0xf0a0f0a0f0f0f0f0,0xfffff0f0ffffa0a0,0xffff0000fafa,0xffa0ffa0fff0fff0,0x3311331133003300,0xa8a8a8a8fcfcfcfc,0xaaa0aaa0fff0fff0],[0xaaaaa0a0fffff0f0,0x5555f5f50000f0f0,0xabababab00000000,0xffffffff0000fcfc,0xaaaaaaaafefefefe,0xf5f5f5f5f4f4f4f4,0xff55ff55ff44ff44,0xfffff0f0ccccc0c0,0xffff0f0fcccc0c0c,0xafafafafaeaeaeae,0xf0f00000f0f03030,0xccccc0c0fffff0f0,0x3333f3f30000f0f0,0x33333333f0f0f0f0,0xaaafaaaf00000000,0xffffffff33303330],[0xffffffff0000fff0,0xaaaaaaaafffafffa,0xaafaaafaaaaaaaaa,0xff00f000fffff0f0,0xaaaaaaaafffffafa,0xccccccccfffffcfc,0xff00ff00fffffff0,0xffffffffff00fff0,0x3333333300003030,0xfff0ff0000f0f0,0xfefefefeeeeeeeee,0x3232323222222222,0xfffffafaffffaaaa,0xfafa0000aaaa,0xffff5555ffff5050,93823560601680],[0xccffccffccfcccfc,0xffff0000ffff5050,0x3333000033333030,0xff00fff0f0f0f0,0xffffafafffffaaaa,0xafaf0000aaaa,0x4545454544444444,0xbbbbbbbbbbaabbaa,0x4455445544444444,0xfaaafaaafafafafa,0xfafafafafafaaaaa,88304527626320,0xffff0f0f00000000,0xffff0000f0f0,0x5555555555550000,0x3333333333330000],[0xff00ff00ff0000]]
def WP:=[[16,18,20,0,19,17,21,22,5,6,24,23,4,7,25,26],[27,2,3,30,28,33,34,31,35,38,36,39,37,41,42,32],[8,44,29,45,43,40,46,49,51,53,47,54,55,52,50,60],[59,58,63,64,65,62,57,56,68,69,72,73,67,74,61,76],[71,66,75,78,80,79,82,77,70,48,84,86,83,81,85,88],[89,87,90,91,94,95,97,98,96,101,103,92,104,102,99,100],[105,106,108,110,111,109,114,112,117,118,120,121,113,119,107,115],[123,124,125,122,127,128,93,129,130,131,133,134,136,137,139,141],[138,143,116,135,142,147,132,145,126,149,150,148,152,156,157,151],[159,160,146,162,164,165,166,167,161,168,169,144,163,140,172,154],[173,155,174,176,158,179,182,171,175,183,184,185,186,187,188,190],[191,192,193,181,194,195,197,199,200,201,177,178,203,189,205,196],[207,208,209,210,211,170,216,217,218,198,220,221,223,224,225,226],[227,180,212,213,229,206,214,230,153,235,236,237,219,222,240,241],[242,243,244,245,246,247,204,248,250,253,254,255,256,215,231,232],[233,257,258,259,260,261,262,263,239,264,202,266,267,268,269,271],[272,273,274,275,276,277,278,281,283,249,228]]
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
def s0d2:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 3:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s0C1 s0K1
  have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
  exact lSr2 s0B l2

def s1T:=0x1818181818181818
def s1R:=[0,1,2]
def s1E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s1d2:=mD WD WP 52 111 [0xfc9cf1302fd139302fd1bd302fd27730fd1be230fd27813fd1bf0b70fd13ab7f3d0b7f5eb5232fd17a13fd2792b7fd27ab6f1ab6f3fd903]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 44 70 [0xfc9021302cfb1f1102b1f16b6f88b6021c13f5e0213b5b60f95b7021bf3f3f0213d9b6]
def s1x3:=t16 s1d3
def s1d4:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 5:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s1C1 s1K1
  have l2:=lSF2 s1d2 0 [] (dH s1P 0 0 []) c (LN0 true s1T 1)
  have n2:15=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 15 s1x2 (dH s1P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s1d3.length:=by decide +kernel
  have l4:=lSF2 s1d4 12 s1x3 (dH s1P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s1B l4

def s2T:=0xbebebebebebebebe
def s2R:=[0,1,2]
def s2E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 11 [0xb5cf3f16c13]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 15 21 [0xcf13f160b702c13b5023]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 4:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s2C1 s2K1
  have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
  have n1:2=s2d1.length:=by decide +kernel
  have l2:=lSF2 s2d2 2 s2x1 (dH s2P 4 4 [272]) c l1 n1
  have n2:4=s2d2.length:=by decide +kernel
  have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2 n2
  exact lSr2 s2B l3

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
def s3d1:=mD WD WP 6 10 [204686168595]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 11 20 [0x2cf13f112b7f88b6b5b6]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [531]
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

def s4T:=0x8e8e8e8e8e8e8e8e
def s4R:=[0,1,2]
def s4E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:List (List Nat):=[]
def s4d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 4:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s4C1 s4K1
  have l3:=lSF2 s4d3 0 [] (dH s4P 0 0 []) c (LN0 true s4T 2)
  exact lSr2 s4B l3

def s5T:=0xacacacacacacacac
def s5R:=[0,1,2]
def s5E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:List (List Nat):=[]
def s5d2:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 3:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s5C1 s5K1
  have l2:=lSF2 s5d2 0 [] (dH s5P 0 0 []) c (LN0 true s5T 1)
  exact lSr2 s5B l2

def s6T:=0x8afc8afc8afc8afc
def s6R:=[0,1,2,3]
def s6E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(42405,4,[0,1,3],false),(3855,3,[0,1,3],false)]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,2)]),(2,[]),(1,[]),(3,[])]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[2,3,4,5,6,7,9,11,15],[0,1,8,10,12,13,14])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,1,3,5,4,2,6,7]]
def s6d3:=mD WD WP 5 9 [4245926211]
def s6x3:=t16 s6d3
def s6d4:=mD WD WP 17 24 [0xfd17b21430214bc3f5f02143]
def s6x4:=t16 s6d4
def s6d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 6:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zS 1 s6B s2B s2L (zS 0 s6B s3B s3L (zE 0 2 s6B s4B s4L (zS 0 s6B s5B s5L (zN))))
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,32,64,128,512,2048,32768] [1,2,256,1024,4096,8192,16384] s6C1 s6K1
  have l3:=lSF2 s6d3 0 [] (dH s6P 0 0 []) c (LN0 true s6T 2)
  have n3:1=s6d3.length:=by decide +kernel
  have l4:=lSF2 s6d4 1 s6x3 (dH s6P 8 8 [1134641]) c l3 n3
  have n4:3=s6d4.length:=by decide +kernel
  have l5:=lSF2 s6d5 3 s6x4 (dH s6P 19 21 [0xe630e112212212124647]) c l4 n4
  exact lSr2 s6B l5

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
def s7d1:=mD WD WP 6 14 [0xfd1be3fd17a13]
def s7x1:=t16 s7d1
def s7d2:=mD WD WP 13 22 [0xcf13f160b70f95b7d90b7]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 4 4 [531]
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

def s8T:=0x88fa88fa88fa88fa
def s8R:=[0,1,2,3]
def s8E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:List (List Nat):=[]
def s8d3:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 4:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384] s8C1 s8K1
  have l3:=lSF2 s8d3 0 [] (dH s8P 0 0 []) c (LN0 true s8T 2)
  exact lSr2 s8B l3

def s9T:=0x1e1e1e1e1e1e1e1e
def s9R:=[0,1,2]
def s9E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,1,2,3,4]]
def s9d1:=mD WD WP 3 4 [53011]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 13 22 [0xcf132b6b6f112b6f160b7]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 4:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s9C1 s9K1
  have l1:=lSF2 s9d1 0 [] (dH s9P 0 0 []) c (LN0 true s9T 0)
  have n1:1=s9d1.length:=by decide +kernel
  have l2:=lSF2 s9d2 1 s9x1 (dH s9P 2 2 [0]) c l1 n1
  have n2:5=s9d2.length:=by decide +kernel
  have l3:=lSF2 s9d3 5 s9x2 (dH s9P 5 5 [4660]) c l2 n2
  exact lSr2 s9B l3

def s10T:=0xbcbcbcbcbcbcbcbc
def s10R:=[0,1,2]
def s10E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:List SD:=[]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[0,1,2,3]]
def s10d1:=mD WD WP 6 14 [0xfd17c23fd1bf13]
def s10x1:=t16 s10d1
def s10d2:=mD WD WP 10 20 [0xfc9213f16b6f88b6b5b6]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 4:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zN
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s10C1 s10K1
  have l1:=lSF2 s10d1 0 [] (dH s10P 0 0 []) c (LN0 true s10T 0)
  have n1:2=s10d1.length:=by decide +kernel
  have l2:=lSF2 s10d2 2 s10x1 (dH s10P 2 2 [1]) c l1 n1
  have n2:4=s10d2.length:=by decide +kernel
  have l3:=lSF2 s10d3 4 s10x2 (dH s10P 4 4 [291]) c l2 n2
  exact lSr2 s10B l3

def s11T:=0x8bfc8bfc8bfc8bfc
def s11R:=[0,1,2,3]
def s11E:=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[2,1,0],true)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1),(3,0,2)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(2,[]),(3,[]),(1,[(3,0,2)]),(0,[]),(1,[]),(4,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,2,4,10,11,7,8,9,1,3,5,6,12]]
def s11d3:=mD WD WP 8 15 [0xfd17dbf43d10b7]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 13 21 [0x2bf430fd17d21b1d10b7]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 6:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 0 s11B s9B s9L (zS 1 s11B s2B s2L (zS 0 s11B s10B s10L (zE 1 2 s11B s10B s10L (zS 8 s11B s0B s0L (zN)))))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 10 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,16,32,64,128,256,512,2048,32768] [1,2,1024,4096,8192,16384] s11C1 s11K1
  have l3:=lSF2 s11d3 0 [] (dH s11P 3 3 [8]) c (LN0 true s11T 2)
  have n3:2=s11d3.length:=by decide +kernel
  have l4:=lSF2 s11d4 2 s11x3 (dH s11P 20 22 [0xe110101923401a2310b04]) c l3 n3
  have n4:3=s11d4.length:=by decide +kernel
  have l5:=lSF2 s11d5 3 s11x4 (dH s11P 27 30 [0x5101601010510162232e0477b12e1]) c l4 n4
  exact lSr2 s11B l5

def s12T:=0x9e9e9e9e9e9e9e9e
def s12R:=[0,1,2]
def s12E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[1,2,3,4,7],[0,5,6])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s12d1:=mD WD WP 9 22 [0xfd17ccf3b5fd17e3d9fa93]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 32 66 [0x2fd27b3fd17c023fc9cf130fd17eb70fd27cb7f5eb523fa9213fd27db6f3fd903]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 44 70 [0xfc9021302cfb1f1102b1f16b6f88b6021c13f5e0213b5b60f95b7021bf3f3f0213d9b6]
def s12x3:=t16 s12d3
def s12d4:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 5:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 7 5 3 8 4681 32767 [2,4,8,16,128] [1,32,64] s12C1 s12K1
  have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
  have n1:3=s12d1.length:=by decide +kernel
  have l2:=lSF2 s12d2 3 s12x1 (dH s12P 6 6 [1122816]) c l1 n1
  have n2:9=s12d2.length:=by decide +kernel
  have l3:=lSF2 s12d3 9 s12x2 (dH s12P 12 12 [19792655513668]) c l2 n2
  have n3:12=s12d3.length:=by decide +kernel
  have l4:=lSF2 s12d4 12 s12x3 (dH s12P 12 13 [317029647424176]) c l3 n3
  exact lSr2 s12B l4

def s13T:=0x9898989898989898
def s13R:=[0,1,2]
def s13E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:List SD:=[]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,1,2,3]]
def s13d1:=mD WD WP 6 10 [0xf3d03f1a23]
def s13x1:=t16 s13d1
def s13d2:=mD WD WP 16 20 [0x2c13b502302bf3d9023]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 4:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zN
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s13C1 s13K1
  have l1:=lSF2 s13d1 0 [] (dH s13P 0 0 []) c (LN0 true s13T 0)
  have n1:2=s13d1.length:=by decide +kernel
  have l2:=lSF2 s13d2 2 s13x1 (dH s13P 2 2 [1]) c l1 n1
  have n2:4=s13d2.length:=by decide +kernel
  have l3:=lSF2 s13d3 4 s13x2 (dH s13P 4 4 [291]) c l2 n2
  exact lSr2 s13B l3

def s14T:=0x988e988e988e988e
def s14R:=[0,1,2,3]
def s14E:=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(61455,5,[0,1,2],false),(21845,5,[2,3,1],false),(3855,4,[0,1,3],false),(61680,4,[0,1,3],false),(255,4,[0,1,2],false),(65280,4,[0,1,2],false),(13107,5,[2,3,0],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,2,0),(1,3,1)]),(2,[]),(1,[(0,2,0),(3,3,1)]),(1,[(1,2,0),(0,3,1)]),(3,[]),(1,[(1,2,0),(2,3,1)]),(1,[(2,2,0),(3,2,0)]),(1,[(0,2,1),(1,3,0)]),(4,[]),(1,[(0,2,1),(3,3,0)]),(1,[(1,2,1),(0,0,3)]),(5,[]),(1,[(1,2,1),(3,0,3)]),(1,[(2,2,1),(3,2,1)]),(1,[(0,0,1),(1,0,1)]),(6,[]),(6,[(2,0,1),(1,3,2)]),(1,[(2,0,1),(3,3,2)]),(6,[(3,0,1),(1,3,2)]),(1,[(3,0,1),(3,3,2)]),(3,[(1,1,2)]),(5,[(1,0,2)]),(3,[(1,0,2)]),(5,[(1,1,2)]),(1,[(0,2,0)]),(6,[(1,2,0)]),(6,[(3,2,0)]),(1,[(3,2,0)]),(1,[(2,2,0)]),(1,[(1,2,0)]),(1,[(0,2,1)]),(6,[(1,2,1)]),(6,[(3,2,1)]),(1,[(3,2,1)]),(1,[(2,2,1)]),(1,[(1,2,1)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(5,[(3,1,2)]),(3,[(3,1,2)]),(5,[(3,0,2)]),(3,[(3,0,2)]),(6,[(1,0,1)]),(6,[(0,0,1),(1,0,1)]),(6,[(2,0,1)]),(1,[(2,0,1),(1,3,2)]),(6,[(3,0,1)]),(1,[(3,0,1),(1,3,2)]),(1,[]),(6,[(0,0,1)])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[1,2,3,7,11,12,15],[0,4,5,6,8,9,10,13,14])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[2,9,5,0,12,16,1,25,51,65,26,27,32,33,53,54],[38,59,61,62,63,64,67,55,58,21,68,56,57,60,66,28],[30,34,36,71,72,74,15,23,69,41,76,77,42,81,82,83],[86,87,88,90,95,100,45,17,19,22,37,73,39,75,40,78],[79,43,84,89,92,93,94,96,44,99,101,3,24,70,80,85],[91,97,98,102,103,104,105,106,107,108,109,111,113,47,49,4],[6,7,8,10,11,13,14,18,20,29,31,35,110,112,46,114],[115,116,48,117,118,50,119,52]]
def s14d2:=mD WD WP 7 17 [0xf72f12bc3f73f89b7]
def s14x2:=t16 s14d2
def s14d3:=mD WD WP 73 25 [0x2f82fd1c03fd27e024302fa8fd1c1302fd1c2f4d3fd27f021302fd13cfd1c3302fd1c4bc302fd17ff743f72f12143d10f12bc3b5f722b1f73f89143d90f89bc,0x3f13f732b1fd1c50b7fd1c6b6]
def s14x3:=t16 s14d3
def s14d4_0:=mD WD WP 337 86 [0x2cf1fd1c03fd28002cf1302fa8f824302cf1fd1c13fd28102cf13fd180fd181024302cffd1c28fd28202cf802fd13c1f4d302cffd1c343fd28302cf8f58fd1c,0x70213021fd1c443fd284021802cff74bc3f222cf143f0b0b702fd17fb1fd18202b102fd285b102fd286b102fd287b102fd288b1f3d01473b8f3d0243faa21c18,0x21fd28980fd28a21802f75c18d10f121802f124bc30fd28b2143fd13d0b7b5f72b7d1b502bc3f0bb50243f1a214f033f6a01bf43021fd28c802fd28d18f5ff6,0xa021302fd13b1f033d90f8914302f891bc3fd28e02143fd28fb6f13f73b7d9f1302bc3f0bf130213b8f1a02430f0d2bf80f7324bc3d9f220243f5ffaa02130fd,0x18321730f7221bc3d1f220213fd1c50214302fd1c8bc3fd1c60214302fd1c9bc302fab1430fca2b1fac0b7]
def s14d4_1:=mD WD WP 10 24 [0xfd18402143fd290b6fd1cab6]
def s14d4:=(s14d4_0++s14d4_1)
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 264 11 [0x2fa8cf14302cf1f829fd18002cf19fd181b602fd13cb102cf14f4d3f5802cf143fd1c7b602cff74802cf14bc3b802cf143f5fb6d902c19f3d0218021c1473d1,0x21c143b802802f1218b502bf8b5021473d1b502143b5024bc3021bf4f033d90218d10219f6a02143f5f021f03302f89143f13021bf8d9f130219f1302173f13,0x21bc3f1a02143b802bf80f73218d9024bc3faa02143f5f021730f722143d1021bc3021fd1c843021fd1c9802f74bc3f2202143f0bb60f0db702f75b10fd1832,0xb102fd13bb1]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 68 86 [0x2cf143021c18b502180214f033f1302143021bf8d90218021473d10214302f74b10214bc3b802143f5fb6]
def s14x6:=t16 s14d6
def s14d7:=mD WD WP 5 5 [8515]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 8:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zE 2 3 s14B s12B s12L (zS 0 s14B s1B s1L (zS 0 s14B s4B s4L (zS 4 s14B s13B s13L (zS 0 s14B s4B s4L (zS 8 s14B s13B s13L (zS 0 s14B s1B s1L (zN)))))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 53 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,4,8,128,2048,4096,32768] [1,16,32,64,256,512,1024,8192,16384] s14C1 s14K1
  have l2:=lSF2 s14d2 0 [] (dH s14P 0 0 []) c (LN0 true s14T 1)
  have n2:2=s14d2.length:=by decide +kernel
  have l3:=lSF2 s14d3 2 s14x2 (dH s14P 6 11 [4276510307552]) c l2 n2
  have n3:16=s14d3.length:=by decide +kernel
  have l4_0:=lSF2 s14d4_0 16 s14x3 (dH s14P 115 61 [0x6b30f10b4b3bcf24bc2f25b4f26f27c01f28c0c1bdf29bd4f2ac1f2b3b63cbb60c22526633c2dc2f2c0dd2f2d03be3de6be6f10b73b8b8163b7b90b9b863cc3f,0x112cc60ba399063bac30c396c315b905bb00cbdeb6bb33bfb6bf00bebe3e0]) c l3 n3
  have l4_1:=lSF2 s14d4_1 16 s14x3 (dH s14P 2 3 [992]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:67=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 67 s14x4 (dH s14P 740 117 [0x72b3b4bc0ab0c4bc20c0c10f2e2bdac52b00bdf2f4b6c2b71b1b2c6b741b8b91f304bab1c74b21badf09c300214bbb57bf5cd2041f1222c8bb3c93f00f012014,0x3ca3f02f030241660202de0e0522ce60062202601441c4a22cfa2d07f045cfbe2041f0524220123f13d14166d200202002d033c5b062620e1b0d30e061441d40,0x20502f11066002f0641043f07f06200f1410d5720d3541d602d40e2102b5b566f06d62d7007f085d8cc2041f1524241043f09ce206614cc11411544d1611644,0x2201461c6b1d8b14e0f0a66f0b11414114f0a33c7b2646411b2d91102201e06f0c120123f16f0d410f1701f0e741d9520da1415be11466114f0d14f0c110010,0x14b5b566f0dda4f0f1122500602261441b0b022f08c52f18f1900502022f18003300aa00c4f0e622500601441f1a0f1a0020e1102ceda2f1bcedb52004451160,0x2201446b2b2f04c74e0f1cf1d11514144f1c113311b1b1c6d511644502201161f1e1f1e1141001014d1d64f1fd1db54110e111595f31303601f20003163696f3,0x20e111303001f21003113cbbbcbf3300f200e02e100f210e02e13e0225f34c8503361336bfb522442f1b4f1f6f35c862203301331cddb2d74f0f224433dcdc00,0x445c9f36500606221f19033f22f376c96f38d203300440e112213e1dddd22115caf39562200160f1d133f23f3a6ca6f3bf0b13322110220011033]) c l4 n4
  have n5:49=s14d5.length:=by decide +kernel
  have l6:=lSF2 s14d6 49 s14x5 (dH s14P 518 92 [0x5e275e2787878785575e5b30b42bc2c00c11bd4b64c21b7b8b9ba787a070220e2787802e009252e2c3abbabf2e00220cd2212e04230020e0f120e050e3403017,0x87b00e270787800c80e0b0c9b0f0000ca0e0787b17878171441e2b1f02b1cf14e01d0454e2f0414e01f05404243424e01141e0f131e05101213101e0787b2787,0x81e271b2d2b2d311d41e2f071e05e102e00c8272e2f14c5f02c5d2050220e25e12e00220d52212e04230e0d60e070020e3403015e10090e0c4cfc4d30e2505e1,0xd70e05e1c7bbc7c914e01d4474e2f085e1151441e34e01d8404243424e01e0f151e07114101213101e05e1c6bfc6f0011d01e05e11e251e0f091e0dfb7dff3,0xc0e0f0a070e31e10e0f0b050e31e13e3001d93e1b5b8b5db02e00ca14e01f07272e2f0c02e00d714e01f09252e2f16001d93eaf173e073e0f0e3e05330332f01,0xb9f01f2200cd0e0144100d50e014413e7da3e073e0f0f3e05332330f03baf03f23022011f051e0022011d81e03e4]) c l5 n5
  have n6:13=s14d6.length:=by decide +kernel
  have l7:=lSF2 s14d7 13 s14x6 (dH s14P 24 36 [0x5b3858b48bc8c08c15bd5b65c25b7b8b9ba9]) c l6 n6
  exact lSr2 s14B l7

def s15T:=0x888fb8ac888fb8ac
def s15R:=[0,1,2,3,4]
def s15E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(286331153,5,[2,3,4],false),(4026593280,3,[4,1,0],true),(16711935,6,[0,1,4,2],false),(21845,5,[2,3,1],false),(572662306,4,[2,3,4],false),(65280,3,[0,2,1],false),(252645135,4,[1,0,4,3],false),(255,3,[0,1,2],false),(11141290,4,[1,2,4],false),(4027576335,6,[0,1,4,2],false),(2863289685,8,[0,1,2,3],false),(3342387,4,[0,4,2],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(0,0,2),(1,3,1)]),(0,[(2,0,2),(3,0,2)]),(1,[]),(0,[(1,0,2),(3,1,3)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,0,2)]),(3,[(1,0,2)]),(6,[]),(7,[]),(2,[(1,1,2)]),(0,[(1,0,1)]),(8,[(1,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,1,2)]),(0,[(2,0,1)]),(2,[(3,1,2),(1,3,1)]),(2,[(2,3,2),(1,4,1)]),(8,[]),(9,[]),(3,[(3,0,1)]),(10,[(1,1,2),(3,0,4)]),(2,[(1,1,3)]),(0,[(0,0,2)]),(3,[(3,2,0)]),(0,[(3,0,1)]),(2,[(0,1,3)]),(2,[(3,1,3)]),(0,[(3,0,2)]),(11,[]),(9,[(1,1,2)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(0,[(3,1,2)]),(2,[(1,3,2)]),(2,[(2,3,2)]),(10,[(2,2,3),(1,4,0)])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[2,3,5,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,4,6,8,9,10,14,20,21,22,24,25,26,28,29,30])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0,3,6,8,7,5,11,13,14,9,12,19,16,10,23,1],[2,41,34,46,4,22,42,43,47,48,50,27,32,33,28,54],[39,44,45,49,55,58,59,60,63,83,53,61,62,64,67,70],[18,82,52,51,65,66,68,69,71,74,80,81,99,56,72,73],[78,79,85,91,104,109,111,112,57,15,75,76,77,84,31,35],[93,97,98,101,105,106,128,38,36,86,87,88,89,90,96,100],[107,108,115,137,144,146,21,25,26,29,92,94,95,102,103,110],[113,114,116,117,118,119,120,121,122,123,37,131,132,133,135,136],[138,142,143,151,153,17,20,24,30,124,125,126,127,129,130,134],[139,140,141,40,145,147,148,149,150,152,154]]
def s15d3:=mD WD WP 28 57 [0xf244fcb3f2a0f96c430f24b7f1ffd291023fd292f75143f040f24bc3]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 239 64 [0xf1f02bcc33f2a04bcc430f24b7f0401b1fd13e0148c2024fcb3b8f2a04c43b80f24b1f2a0f3eb1f1df2a0b102f96c4da3f1ff1d0243fd13ff2414c430f24f3eb,0x1f1d0f24b1c202f968fd11702453f2df0401c43f0bf22148f1f02bcf2e3f1ffd1400243f1f024fcb3f1fb8f2d023f1f02f96c43fd18501b102f96c4f603fd117,0x2143f7602f3e13fd117024c43f2afd1411b1f76fd141218f2a01fd1cb8f76f2a018f1ff760213f1ff1d0f2443f1ffd117028f1db6f1f024fd1cc3f1ffd18602,0x43cdfd184f751802f24bcc33c2f0402bc3f2a0f24143f7602f2413f040f24143]
def s15x4:=t16 s15d4
def s15d5_0:=mD WD WP 396 104 [0xc2f1a21453f77024bc9f77b80249f760219024bc5fd1183b80248f1f024bc53f1f0214c33d9f2224bc53d902bc5c33f0b0145c43024bcc4da3c2024bcc43021b,0xcc4c330214c4fd1873fd1420214c430214fd1cd53fd1ce021490214f8ac4302145fd1cf30214fcb53b8024c4da3c2b8024c43f2a014c4da3f2a014c4302f3e4c,0x4da3f1d02b1fcc0214c43c20f24b1b60214fd11a8c202f3e49c2f1d028c2f1d0243021f965c4302f3e45f60302f3e14c33f760215c43f1ff1d02453f04014c43,0x2fd143b7f7802b1f2d021c4c33f22214bcc43f0b0b7f0b0149024bcc4f603f1f024bcc43021bcc4f2e30214fd1cdc430214c4fd2933fd1ce0214c43fd140b60,0x214c4fd1cf30214fcbc43b8024c4f603f1fb8024c43b8f2d0219f1f02f3e4902f3e1f969021480218fd29402f3e18f1d02f3e143]
def s15d5_1:=mD WD WP 300 115 [0x2f3e14f60302f3e4c4902f3e14f2e3f2d02f3e143fd141214c4f603f2a0b7f1f02149f1d024c49021fd1cb8f760214c43f76021c4f603f76021c43f1f0f2414,0x80214fd2959f1ff1d02143f1ff1d024c43f1ff1d0243f1f0214f2e3f1ff2d021430214fd1ccc43f04014c4f2e302fd29614c43fd18602b1f2d021c4f2e3021fd,0x2974c4302fd29818cd0f75143f0bf2221453c2b602145fd2993f2a024bc5302f24b1c202bcc33f04021bc53fd13e02149fd1842f75b1fd29a02b1b8f2a028b80,0x2f248c2f2a02143f1fb602f2414da302fd29b1453c2fd13f2b1fd13f2f24b102f2414f60302f2414c33fd29c021453c2f040214302fd29d1453]
def s15d5:=(s15d5_0++s15d5_1)
def s15x5:=t16 s15d5
def s15d6_0:=mD WD WP 394 40 [0x21f03bc5302fd144149fd1d002b1f1a21bf8f1a218d901bfb102bf4bc9b802bf49c2021b10214f18b2f280214902145f603f77021bf453f770219d90214fd1d,0x19b6d902145fd1183b6f1f021453d90214bc9d9028b8d90249d902145da3d902145c330217bc53c202147902145f2e30214bc5c43b8021490214c4da3c20214c,0x4302f3e145902f3e145302145c4f603f1f02145c43f1db6f1d0214530214c4c3302145c4f2e3f2d02145c43f2d0214530214bcc43b80214902f3eb10214c4f60,0x3f1f0214c43f1db60214c4f2e3f2d0214c43cd0214bc3b8cd02143fd29e214bc53f22b6f222149f0b0214bc8f0b0214b2024bc5da3c20214bc53c2028021bc5c,0x3302145fd1873fd14202145302f75b102145f8a3]
def s15d6_1:=mD WD WP 79 115 [0xb80245da3c2b802453f2a02145da3f2a021453c20214da3fcc021453c202f24b1b6c20214fd11a9b6c20214c33f0402145302fd143b1f7802b1]
def s15d6:=(s15d6_0++s15d6_1)
def s15x6:=t16 s15d6
def s15d7:=mD WD WP 87 100 [0x21c1453b502180214f039021bf49d9021802147902145c4302149cd021430214bc53b80214902145da3c202145302145c33]
def s15x7:=t16 s15d7
def s15d8:=mD WD WP 6 6 [136275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 9:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 0 s15B s1B s1L (zS 12 s15B s0B s0L (zS 0 s15B s6B s6L (zS 0 s15B s1B s1L (zS 1 s15B s7B s7L (zS 8 s15B s5B s5L (zS 0 s15B s8B s8L (zS 0 s15B s5B s5L (zS 1 s15B s2B s2L (zE 2 3 s15B s11B s11L (zE 0 4 s15B s14B s14L (zS 0 s15B s3B s3L (zN))))))))))))
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 41 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,32,128,2048,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648] [1,2,16,64,256,512,1024,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s15C1 s15K1
  have l3:=lSF2 s15d3 0 [] (dH s15P 0 0 []) c (LN0 true s15T 2)
  have n3:6=s15d3.length:=by decide +kernel
  have l4:=lSF2 s15d4 6 s15x3 (dH s15P 16 31 [0xb6b6bbbb0bcbcb6bcb4bbb5c6c7b8e0]) c l3 n3
  have n4:45=s15d4.length:=by decide +kernel
  have l5_0:=lSF2 s15d5_0 45 s15x4 (dH s15P 170 126 [0x1b9b911b65b6b621bb2bc11c6b6b4040c70301b4030043135b80bd2beb810e1bbbdc8bfc8d80bfb520900cf00bcbec4c9c40f02b5c9b5b21b5b5113d8f02161f,0xd53f0d0aa0e1c6aacab470ca04cb08cb002288bb7bcccd0c6ccb4027b404c7b934020d00433b937d1bd77bed1cdb9cdc40d2b5d270ab4e2d9b43dad2b40b5]) c l4 n4
  have l5_1:=lSF2 s15d5_1 45 s15x4 (dH s15P 127 106 [0xd3dbc8dadc770d4f0edd0b1d4bff03f040b5de0bfb5f4af0ef03b97b9ddf04deb9e03dbde0c49f0fd3dcc9f10f11f0fb5f05d0b5b57ccf06d0cdf05d50cab47f,0x60cab973e3b0df3f4b4411cb1bbf2bbcf00f00b6a1e3d611ba1c6d60c70df1bdbe0ce0cece004310cf4ce0b5f12f07af00af07d67]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:114=s15d5.length:=by decide +kernel
  have l6_0:=lSF2 s15d6_0 114 s15x5 (dH s15P 1326 56 [0x885101011818188311b31e2301001132144010514110104e01e10e0112161e0b311051004101e00011f4c121414e0110e51010e11e3b21f2c10e54114e20eb1e,0x1b21b61b21f0e10e51001e281141481180101881e1010011bb1e0f2d41001e361b0b01e0bcc02b61e080101041481831e1213104100b0101001e13121b0b0311,0x3101010414b1b2b11e651e1c69129f2c1104400990200251151199bbbc1e161568018010418010883110101e1321316620404b1b1010b1c7b866010151519604,0x40696651156b199bd6e0bec351f2e04166116565f2ef4dc7bd8e044c8488008866bff1350e0544066068115665b86b0b026c1152be611abf1811414185101018,0x31e43010011315611c2311010473a1ea31040d83d7cf1bdc47152c9f022f0d1ca12cbb721cc1d03d1cd1651220202e00b1b10b1d2d9d7d16da6d3227c97db0b1,0xb109602200dc9d4990227ddb7701b199002e1cfcdf0311f04de11f14f0f720021daf03f10604040202c06c0c069561b31655260e0616f1466f11f1404b2c3f1,0x17f0599b2b11c36f0620026f1dd3f041f06041002101e50e0121c1e01e0f1dde220202e00a70d5adfc47f11bef00c9b7d6575ce2205070753a71c25200253ce,0x717041002101e50e0151717731e438e07080404f1248e07080808f07f1e3377b77e0f1ff207b7f217f22f08f2ff1504400b0b0077b77b7f30b7f31b0e1337b77,0x7f23f167f17c0c004040202c0e0f14f0197f24f18f32b7f3377f09c1f19f1af01f09f25f26b2b20b10404f0a4b2b2b1f34d9f1ff23f19f1af0bf0cc1f0c7f357,0xf087f36f27f379f0b0440f389d4f01c07f39b77f0bb19e0c3f20f16f01f0bf3af3bf3cf3df3e04400220f0cb17f4ef157f09c0c1e2f1df09f0cf3af3bf3cd5d5,0x40433d5f4fdff217f25f3df50f08b7f517e0f1b7f1b7704400220b7f52f15f53f1b7e0c2f3ff3f7c27337f17f26f3e7f1b773e073e123233803040434883803,0x8c23e0a3e02332044003b0f4033003a3e2733b0b033c231881418180108831e431e032131ba18101c81ba411f41f1231e431e0331314e21144114e31414e014,0x14e51e131f4213131815108f411e1f07044011011001102f54ca2881e18d8f1e881f1c1e0f1cd731f431e031e221e15113151a2f42631e2f44bd6535a3113c53,0xe0c5cf3e013f283121121e0ba1bfc431f451e23f281e221e12115101010414c93010f551e331044003ca02112511511f0231e1b0b00b00404f5641166113b0b0,0x3f40500501102ccf572b3b33f580404cb30cc033b3365151e05151e0]) c l5 n5
  have l6_1:=lSF2 s15d6_1 114 s15x5 (dH s15P 282 126 [0x1e0211d131f46113125e02f476536511332332cd311260d211f2904401101105115b100b1f599011b1c3d9b1b1f43f46c3f29f2a6212101f291e304100f5a101,0xe43151f1cb91db31e23960f2a2f5bdc1299090404f5c496969f2b9b2d499200251150f5d19900f44f47f2ab2f48b26153321e1c501041c5010f5edd31e635131,0xf48be21e0c51e0c5151f4911f281e50a4e0a001161160110a005a501e1d5adfaaf45aaf49aa01040106f00a1e221e02151e3604100f5f101e555112d6a1e2a]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:78=s15d6.length:=by decide +kernel
  have l7:=lSF2 s15d7 78 s15x6 (dH s15P 642 51 [0xe740040ef111e1212115141ba152212e0122121040e9454ba4e052e50e640e540ef206ba6f0e2e50ed50050efa011b61151bb14141bc21210e0551512e012e0,0x120ef20c6c70ebb800b80ea11bd1be1b21c81151bf1d815b221d7cfc412b21f2d10e6b80e165c9f026b3f13562f0dca6cbc320ef30b80ea6ccd06d1f136cd6c3,0xc3d2f13c30ef2150050e311d91151c21bf1b31c231da10e05151321d33c2120efb1220027dbdc72e0d42dd22f03f04ded7f0fcbf10f112e0f05272275f06d375,0xdff000efd027d6ce7f12f07f1ef1f7f207f210020e1202e50ef20c2f22f08c28e211ba51b615580f2f01410ba4f15f303ba8381bd1ccd051d9155801bf10f31f,0x233dbd683f221551b31515531f16f17f01115b351f24551321f183f321210ba414b0010b3f331b3b001551b35123f091b332b0e1611651153bab0361be16d151,0x153dcceb03f08151b315531f196f1a151512e21122112e30121022b111cdb111f1c22d42e0b101d710f25f2611f161f1912e1f0a1212e0121151f18151f3422f,0xa202e2090f0bf0c6cb902e065f35f366b3c552f0a2ee9c8969da9c522dd2e06f17f016f1ac52e0f0a2e2f272e511251152e20121022d511d2511522f052e0a0,0x1d310af3711f241152212f2711f381f181b31f395e2121525e0]) c l6 n6
  have n7:14=s15d7.length:=by decide +kernel
  have l8:=lSF2 s15d8 14 s15x7 (dH s15P 39 54 [0xe2b60bb0bc0502020c60c70b8050bdbe02c85bfd852d7cf25c452]) c l7 n7
  exact lSr2 s15B l8

def s16T:=0x888fb8bc888fb8bc
def s16R:=[0,1,2,3,4]
def s16E:=[(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(16711935,6,[0,1,4,2],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[2,3,4,5,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,6,8,9,10,14,20,21,22,24,25,26,28,29,30])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0]]
def s16d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 7:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 0 s16B s11B s11L (zN)
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 1 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [4,8,16,32,128,2048,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648] [1,2,64,256,512,1024,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s16C1 s16K1
  have l6:=lSF2 s16d6 0 [] (dH s16P 2 5 [61377]) c (LN0 true s16T 5)
  exact lSr2 s16B l6

def s17T:=0xaee0aee0aee0aee
def s17R:=[0,1,2,3]
def s17E:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:List SD:=[]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:List (List Nat):=[]
def s17d3:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 4:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zN
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,32,64,128,512,2048] [1,16,256,1024,4096,8192,16384,32768] s17C1 s17K1
  have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
  exact lSr2 s17B l3

def s18T:=0x606060606060606
def s18R:=[0,1,2]
def s18E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 12 [0xc1bf3f5ef3f3]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 16 22 [0x21c13f5e21301bf3f3f013]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s18C1 s18K1
  have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
  have n1:2=s18d1.length:=by decide +kernel
  have l2:=lSF2 s18d2 2 s18x1 (dH s18P 4 4 [257]) c l1 n1
  have n2:4=s18d2.length:=by decide +kernel
  have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2 n2
  exact lSr2 s18B l3

def s19T:=0x18a018a018a018a
def s19R:=[0,1,2,3]
def s19E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(39321,4,[0,2,3],false),(13107,4,[0,3,2],false),(42405,5,[0,1,3],false),(3855,4,[0,1,3],false)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(2,0,2)]),(2,[(3,0,2)]),(3,[])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[1,2,0,5,7,6,3,4,8,9]]
def s19d3:=mD WD WP 10 18 [0xf6a0143fd1d2f13213]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 20 33 [0xfd17b021430214f033fd1d202143f13b6]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 6:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zE 0 1 s19B s7B s7L (zS 0 s19B s18B s18L (zE 0 2 s19B s1B s1L (zS 0 s19B s7B s7L (zN))))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 6 4095 4 12 4096 68736258049 0xffffffffffff [2,8,128,256] [1,4,16,32,64,512,1024,2048,4096,8192,16384,32768] s19C1 s19K1
  have l3:=lSF2 s19d3 0 [] (dH s19P 0 0 []) c (LN0 true s19T 2)
  have n3:2=s19d3.length:=by decide +kernel
  have l4:=lSF2 s19d4 2 s19x3 (dH s19P 10 10 [137810483012]) c l3 n3
  have n4:4=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 4 s19x4 (dH s19P 14 17 [0x221e154890e73e1]) c l4 n4
  exact lSr2 s19B l5

def s20T:=0x256025602560256
def s20R:=[0,1,2,3]
def s20E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(13107,4,[0,3,2],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0]]
def s20d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 5:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 0 s20B s7B s7L (zN)
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,16,64,512] [1,8,32,128,256,1024,2048,4096,8192,16384,32768] s20C1 s20K1
  have l4:=lSF2 s20d4 0 [] (dH s20P 2 3 [228]) c (LN0 true s20T 3)
  exact lSr2 s20B l4

def s21T:=0x254025402540254
def s21R:=[0,1,2,3]
def s21E:=[(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(13107,5,[0,3,2],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[2,4,6,9],[0,1,3,5,7,8,10,11,12,13,14,15])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0]]
def s21d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 6:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 0 s21B s1B s1L (zN)
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 1 4095 4 12 4096 68736258049 0xffffffffffff [4,16,64,512] [1,2,8,32,128,256,1024,2048,4096,8192,16384,32768] s21C1 s21K1
  have l5:=lSF2 s21d5 0 [] (dH s21P 2 5 [61360]) c (LN0 true s21T 4)
  exact lSr2 s21B l5

def s22T:=0x3e3e3e3e3e3e3e3e
def s22R:=[0,1,2]
def s22E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:List SD:=[]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0,1,2,3]]
def s22d1:=mD WD WP 6 14 [0x2fd1393fd17e13]
def s22x1:=t16 s22d1
def s22d2:=mD WD WP 15 22 [0x2cf13f112b721c13f5e213]
def s22x2:=t16 s22d2
def s22d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 4:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zN
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s22C1 s22K1
  have l1:=lSF2 s22d1 0 [] (dH s22P 0 0 []) c (LN0 true s22T 0)
  have n1:2=s22d1.length:=by decide +kernel
  have l2:=lSF2 s22d2 2 s22x1 (dH s22P 2 2 [1]) c l1 n1
  have n2:4=s22d2.length:=by decide +kernel
  have l3:=lSF2 s22d3 4 s22x2 (dH s22P 4 4 [291]) c l2 n2
  exact lSr2 s22B l3

def s23T:=0x25e025e025e025e
def s23R:=[0,1,2,3]
def s23E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[1,0,2,4,3,5,6]]
def s23d3:=mD WD WP 10 16 [0xf5e0bf43f2801bf3]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 15 19 [0x21c143f5e021801bf8]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 6:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 0 s23B s0B s0L (zS 0 s23B s7B s7L (zS 0 s23B s22B s22L (zN)))
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,16,64,512] [1,32,128,256,1024,2048,4096,8192,16384,32768] s23C1 s23K1
  have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
  have n3:2=s23d3.length:=by decide +kernel
  have l4:=lSF2 s23d4 2 s23x3 (dH s23P 9 9 [13204726053]) c l3 n3
  have n4:3=s23d4.length:=by decide +kernel
  have l5:=lSF2 s23d5 3 s23x4 (dH s23P 22 24 [0xe1135124421060010e11412]) c l4 n4
  exact lSr2 s23B l5

def s24T:=0x38a038a038a038a
def s24R:=[0,1,2,3]
def s24E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(42405,5,[0,1,3],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0]]
def s24d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 5:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zE 0 2 s24B s1B s1L (zN)
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,256,512] [1,4,16,32,64,1024,2048,4096,8192,16384,32768] s24C1 s24K1
  have l4:=lSF2 s24d4 0 [] (dH s24P 2 3 [225]) c (LN0 true s24T 3)
  exact lSr2 s24B l4

def s25T:=915128681971790
def s25R:=[0,1,2,3,4]
def s25E:=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(1431655765,6,[1,2,3,4],false),(3284386755,5,[1,0,4,3],false),(84215045,4,[1,4,3],false),(3425946675,6,[1,0,4,2],false),(52428,3,[0,3,2],true),(16711935,6,[1,0,4,2],false),(65535,5,[1,2,3,0],false),(983055,4,[0,1,4],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,2),(1,0,3)]),(2,[]),(1,[(1,1,2)]),(3,[(1,1,2)]),(4,[]),(3,[(1,1,2),(2,0,2)]),(5,[(1,1,2),(2,0,2)]),(0,[(1,0,3)]),(6,[(2,0,3)]),(6,[(1,1,2)]),(7,[(1,0,2)]),(5,[(1,1,2),(3,3,4)]),(5,[(2,0,3),(1,4,1)]),(1,[(1,0,3)]),(6,[]),(5,[(1,1,2)]),(5,[(1,0,3)]),(1,[]),(5,[(2,0,3)]),(5,[(1,0,2)]),(0,[(2,0,3)]),(5,[(2,0,2)]),(7,[]),(5,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,2,3,6,14,16,17],[0,4,5,7,8,9,10,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[2,5,0,7,11,15,10,25,4,27,16,28,30,29,23,26],[3,31,38,42,36,37,39,14,40,18,24,1,32,33,34,35],[41,43,20,22,8,19,21,6,9,12,13,17]]
def s25d3:=mD WD WP 25 55 [0x2bc5fd1d33d71fd1d443d7f3fbcca3fd1452b7fd1d52bc53fd1d6b6]
def s25x3:=t16 s25d3
def s25d4:=mD WD WP 105 50 [0x2145fd1d3321fd1d4453d7f3f14ca3f3f2bc58d7f83148d721bc82bccada32bc5cafd1883fd145214ca3fcd24cada3fd1d521453fa92bc802bc5fd1893f3f0bc,0x5c43d7f3f0bc53f1d02b1fd1d62148d702bcda30fd1452bc53]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 115 37 [0xf3f2145ca3d72149f8321458fd18ab621bc8214cada32145cafd1883fcd2145ca3fa92145302145fd1893f3f0145c43d7f3f01453f3f02bc9021bc5c43f1d021,0x453d7021bc9d70214da302bc590fd14521453]
def s25x5:=t16 s25d5
def s25d6:=mD WD WP 44 52 [0x2145ca3021bf453f3f021802145c43d7021453021bc902145da3]
def s25x6:=t16 s25d6
def s25d7:=mD WD WP 6 6 [136275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 8:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 0 s25B s19B s19L (zE 1 2 s25B s20B s20L (zS 0 s25B s18B s18L (zE 1 3 s25B s21B s21L (zS 2 s25B s5B s5L (zS 0 s25B s23B s23L (zS 0 s25B s24B s24L (zS 0 s25B s22B s22L (zN))))))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 25 33554431 7 25 33554432 (oL [0x4000002000001,1099511660544,1073741856]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) [2,4,8,64,16384,65536,131072] [1,16,32,128,256,512,1024,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s25C1 s25K1
  have l3:=lSF2 s25d3 0 [] (dH s25P 0 0 []) c (LN0 true s25T 2)
  have n3:6=s25d3.length:=by decide +kernel
  have l4:=lSF2 s25d4 6 s25x3 (dH s25P 24 37 [0x7b42b49c079c09b0c00b58b0b27b279b1b1b0]) c l3 n3
  have n4:19=s25d4.length:=by decide +kernel
  have l5:=lSF2 s25d5 19 s25x4 (dH s25P 130 56 [0xb5b57b49b01e0b58822191ccb21b1312b2c9cd0b06b10306b600c10460010c2b504b60e0c3014422c1002cec37c40cfb90072bab709bbbc0b90e134babc00b00,0x44b7bbb70bdc52bd0bcb1bbb801b806b60e16b8c6bc646300c2183c6]) c l4 n4
  have n5:19=s25d5.length:=by decide +kernel
  have l6:=lSF2 s25d6 19 s25x5 (dH s25P 220 25 [0x17031881511b4191b0104b203a05b10150b60c115a3153a3a2e000202010e010e01101001031d081e12be0c2002200103ca831c3be100700100c4b90caba001,0x1212c91c41c71e3b7c7010bb318c71121cb21101be03181e0cb1b41e0b91c81e1bdc8c51c810edb20e4ba04b3b346b7bd600a00b80e06b34605b1002020105c5,0xc61be10b3b80e21013b33b300]) c l5 n5
  have n6:7=s25d6.length:=by decide +kernel
  have l7:=lSF2 s25d7 7 s25x6 (dH s25P 31 43 [0x2eb72e00b490abfbfa5b0b250b3b10abf0b6055bfa5]) c l6 n6
  exact lSr2 s25B l7

def s26T:=0x38c038c038c038c
def s26R:=[0,1,2,3]
def s26E:=[(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(21845,4,[1,3,2],false),(43690,4,[1,2,3],false),(50115,4,[0,3,1],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(2,[]),(1,[(0,1,2)]),(0,[(1,2,1)]),(1,[(3,1,2)]),(0,[(3,2,1)])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0,1,4,11,9,10,12,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s26d3:=mD WD WP 17 32 [0xfd29f0243fd2a0b6c0d1013fd2a10143]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 48 66 [0xf952143021bf80fd17d218021473c002143d1b602f74b10214bc3b802143f5fb6]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 6:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 0 s26B s18B s18L (zS 1 s26B s7B s7L (zE 1 2 s26B s3B s3L (zN)))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff [4,8,128,256,512] [1,2,16,32,64,1024,2048,4096,8192,16384,32768] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
  have n3:4=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 4 s26x3 (dH s26P 34 36 [0x178011024012501310310926a010110b0b1]) c l3 n3
  have n4:10=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 10 s26x4 (dH s26P 23 32 [0xe210e210010e0452236b2b3b4b5b6b7]) c l4 n4
  exact lSr2 s26B l5

def s27T:=0x3c803c803c803c8
def s27R:=[0,1,2,3]
def s27E:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(21845,5,[1,2,3],false)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0]]
def s27d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 6:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 0 s27B s1B s1L (zN)
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,64,128,256,512] [1,2,4,16,32,1024,2048,4096,8192,16384,32768] s27C1 s27K1
  have l5:=lSF2 s27d5 0 [] (dH s27P 2 5 [61376]) c (LN0 true s27T 4)
  exact lSr2 s27B l5

def s28T:=0x3c8cc0003c8cc
def s28R:=[0,1,2,3,4]
def s28E:=[(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(252645135,6,[0,1,3,4],false),(11141290,4,[1,2,4],false),(1431655765,6,[1,2,3,4],false),(3425946675,6,[0,1,2,4],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2),(3,4,1)]),(0,[(3,0,2),(3,4,1),(1,5,2)]),(0,[(3,0,2),(1,4,3)]),(0,[(3,0,2),(1,4,3),(2,5,2)]),(1,[(3,1,2)]),(1,[(1,0,1)]),(2,[(1,0,3),(3,2,4)]),(2,[(0,0,3),(1,4,2)]),(3,[(2,1,3),(3,1,3)]),(2,[]),(0,[(3,0,1),(1,4,3)]),(1,[]),(3,[(3,0,1)]),(2,[(3,0,3)]),(2,[(1,0,3)]),(3,[(0,0,1)]),(0,[(3,0,2),(1,1,2)]),(0,[(3,0,2),(3,2,3)]),(0,[(1,0,3)]),(3,[(1,0,3)]),(2,[(0,0,3)]),(0,[(1,0,3),(0,1,4)]),(0,[(0,1,3),(1,0,4)]),(3,[(2,1,3)]),(2,[(2,0,3),(3,0,3)]),(2,[(0,0,3),(1,4,1)]),(0,[(0,1,3),(1,4,2)]),(2,[(0,0,3),(3,4,2)]),(0,[(0,1,3),(3,4,2)]),(3,[(1,1,3)]),(0,[(1,1,3),(3,0,4)]),(2,[(1,0,3),(3,1,4)]),(2,[(1,0,3),(0,2,4)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(2,1,3),(3,1,3)]),(2,[(1,2,3),(3,1,4)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(2,[(1,0,2)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(3,[]),(0,[(1,1,3)]),(2,[(2,0,3)]),(0,[(3,1,3)]),(2,[(1,2,3)]),(0,[(1,2,3)]),(2,[(3,2,3)]),(0,[(3,2,3)]),(3,[(3,1,3)]),(0,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[2,3,6,7,11,14,15,16,17],[0,1,4,5,8,9,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[4,11,0,6,9,18,10,42,54,2,24,53,79,12,13,55],[61,70,75,77,14,20,41,44,52,65,68,84,56,57,5,58],[59,60,63,64,7,66,67,71,76,82,85,90,91,101,109,37],[38,43,62,69,72,78,80,81,86,87,100,25,31,35,46,73],[15,95,96,21,102,107,34,36,39,45,47,48,49,74,83,16],[88,17,92,93,94,99,103,105,106,23,110,122,123,138,40,50],[8,89,97,98,104,112,115,116,117,29,118,119,120,121,124,125],[130,133,134,135,136,1,3,19,22,111,113,114,26,27,28,30],[126,127,128,32,33,129,131,132,137,139,140,108,51]]
def s28d2:=mD WD WP 15 34 [0xd7f17f973d7f9873d7fd1d743d7fd2a2b7]
def s28x2:=t16 s28d2
def s28d3:=mD WD WP 142 55 [0xfcef35243d7fceb7fd1d8fce253fd2a3b62f977b1f9745c43d7f974532f97f18b1f172f97b12fd2a44b1d7f17fad13d717fcf3f982753f98f35243d7f98b7f17,0xf98253fd146b6d7f6bf1313f132fd1d953d7fd1da143fd1d72453f17fd2a52b1fd1dbf13b7fd0fb45c43d7fd0fb4532fd0fbfd1dcb12fd0fbfd2a6b1d7f78073,0x2fd1ddfd1de53fd140fd1df2b1d7fd2a7143d7fd2a80b1d7fd1e0b7]
def s28x3:=t16 s28d3
def s28d4_0:=mD WD WP 331 77 [0xf35214fd11c3d7b6fce2458fce2453fd1d8215fd11c3f162f61453f1df162b1f2df16218d7cdf16143fad2f97453b62145fd2a93fd2aa21453fad145c43d7fad,0x1453f17fad2182175fcf3f352148d7b6fd2ab21453f98245fcf3f982453f17215fcf3f13175c43d7f131753f1321fd1e18f6bf132182fd2ac148f132f61b1f17,0xf13f35213fd2ad21453f1df132b1f2df13218d7cdf13143d7f17f13213fd1da21453f17fd2ae218f132fd147b12f6145ca3f83145c43f1d245ca3f2d21b1d7cd,0x148d7f831453f832fd0fbb1b6f8321fd1dcb1d7017c33d7f6b0143f7802753024fd1d98fd18602482fd18bf61b12fd18b1fd18c8d70f6148d7cd014302f61fd1,0x8c53fd1e202f6182f61fd1dd480f6145c4302f61fd1de53fd2af02f618fd14802143f1d0f3528]
def s28d4_1:=mD WD WP 120 102 [0xf2d0f35213fd14801453f780f35243f1dfd11d2453f2dfd11d218d7f1d0243d7f2d0213f1d02fd1e353f2df1d028fd1dff1d248fd2b0f1d028fd140b6f2dfd2b,0x1218fd18ad7cd143d7fd1480b1cdb6d7cdf06b1d7014fd1493d7f040143d7f78028fd1e002453f17f78028fd146b6fd1db0248]
def s28d4:=(s28d4_0++s28d4_1)
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 346 4 [0x2145fd11c3f16f3521453f162145c43d7f1621453cdb6fadb72145fcf3f1321753f13f352148f132145c43d7f1321453cdb6f17f13219f352145ca32145cac43,0xd72145ca3cdb6f832145301475c43d701475302175c330214fd1e15302145f2e3fd2b2021453f6bb6f352fd18bb1d70f35b10f352f6180b70f3521fd18c8fd1e,0x20f35219cd0f3521430f35214c430f3514590f35214c33f170f352143fd11d2145c43d702149cd01459f1d02b1f1d02453021fd1e35c43f2d021453f2d0215c4,0x3f2d02153fd18ad72148d7cd02143d7cd01453d7cd0143d70214c33d7f1702143cdf06214530214fd1499f0402149f780245c33f7802453f170215c3302fd147,5203]
def s28x5:=t16 s28d5
def s28d6:=mD WD WP 57 72 [0xf1621453f13b62145ca302147530f35214902145c43d7021453cdb602145c33f17021453]
def s28x6:=t16 s28d6
def s28d7:=mD WD WP 6 6 [136275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 8:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zS 0 s28B s26B s26L (zS 1 s28B s7B s7L (zS 0 s28B s19B s19L (zE 1 3 s28B s27B s27L (zN))))
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 53 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [4,8,64,128,2048,16384,32768,65536,131072] [1,2,16,32,256,512,1024,4096,8192,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s28C1 s28K1
  have l2:=lSF2 s28d2 0 [] (dH s28P 0 0 []) c (LN0 true s28T 1)
  have n2:4=s28d2.length:=by decide +kernel
  have l3:=lSF2 s28d3 4 s28x2 (dH s28P 13 23 [0x2b0f3ab0b08898f3bb4b4c1]) c l2 n2
  have n3:33=s28d3.length:=by decide +kernel
  have l4_0:=lSF2 s28d4_0 33 s28x3 (dH s28P 89 25 [0xb080b40c1b080b4c2c322c2c3c4c5c6c3c3b5d70c420c5c73b5c7c8bec990cac8cb0bf0d899be0cacb0bf0bf0c8b6c90ccb60d9b6b6c7f040d9f123b70cdb8da,0xc3cdb8b1c3da0dbb6dbccdcdc]) c l3 n3
  have l4_1:=lSF2 s28d4_1 33 s28x3 (dH s28P 10 21 [0xcecef13c0f25cfdbcf0b7]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:88=s28d4.length:=by decide +kernel
  have l5:=lSF2 s28d5 88 s28x4 (dH s28P 383 100 [0xb08436e2b4c10110c20040b0c46b20b36c50c6038b5b9b500d72c7220f05104c8be220f0510cacb221bfd81b6ccd9be9e4f04f12010b70140b7001f05f1411f0,0x5d8100cdb8f14f14dab1db0b6dc2b20ceca0f13cd2c00cf0beb20cbccb8dddef1500b1ddf261d0b1f16f16001bff161b71ceded15f3c0b3f175f180f194030f0,0x6f07baf0600f27f08f28f08f080f1a10143f17f07f081cd0b8dfd21dff09c9da030f1b2c9302f2933003b1d23f1cf3df1d02f0af1eaf1cf00f0a2d3f1ff00c4f,0x3ef00f00dcd1f00f2af0af3ff40f1dc9f1ed3f410c90f42f1ff432af2bf2cf2df2af2ef2f0f300ce3f44f310f322af20f212a2f01f31f33f34f20f01f45f46f4,0x7f01c5f01c0f18f01f2cf20f480f49f333033cf03f32f0bf34f21f4a3f0bf0b3c6f0b3f193f2df213f078f35f2bab5f2ff06af4bf4caf35f36af02f02f37d2f0,0x2aaddf02f020dff38f39d2def253f3630f372f4d030f382f0c0f22f0c00f4ef0c0e1f0cf090f30f390f2221f2230d02f4f30]) c l4 n4
  have n5:58=s28d5.length:=by decide +kernel
  have l6:=lSF2 s28d6 58 s28x5 (dH s28P 421 45 [0x4e001d4016010e0101b00116d4d4601108b4c1c201d46016d46d4010101101c421d501204401c50112d5d5201c6101b5d7c7c821d52012d52d501101be5e1011,0xcacbbfd81b600110151015e110101501010100104e0f0d11f0d1e1c63f0d40301e0f0d10b20e0ccd9f2312f232f231b2f041f12b7cdb830da13ba40ba8bbbab,0xab5cabab172dbbbdcbbbb250ced6d6b2f1301c0b3cfddb1c0bbe1def15b9b4bcb9b9d7cbb93b94030f261bcbcccf2ecfddd0d1b3d1bcbc2bc5bc2bcf17f180f1,0x91b70f06f07f277d0f0e340f28013b1ba27720d6b20d0b9f0ec177f0ec7bff0e77d9f1eb1d0f1adfd27e1f09f1b3f29010b334d1b92f03f0320f1cb80c0bab3c,0x2f03b3b3c8d8b3c0d1f1adfd2f03f03f0f11f0f1e0f0f3f0f403011f041def09d6b7b2f1df1012f105f102f10f0af50010d31d30031010f1134b2f1fb8d62f24,0xf242d3100f1111f111e1be1f111f51f15f1bf2410d301]) c l5 n5
  have n6:10=s28d6.length:=by decide +kernel
  have l7:=lSF2 s28d7 10 s28x6 (dH s28P 40 61 [0x4e2b044bd4e5844b44e05bdbd51c1d61c2c4c5c61bdbd51bd5bd5bd1b51d7]) c l6 n6
  exact lSr2 s28B l7

def s29T:=0x88bc88bc88bc88bc
def s29R:=[0,1,2,3]
def s29E:=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(42405,4,[0,1,3],false),(61680,3,[3,1,0],true)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(2,[]),(3,[]),(1,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[2,3,4,5,7,11,15],[0,1,6,8,9,10,12,13,14])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,4,3,5,2,6,7]]
def s29d3:=mD WD WP 5 9 [570239795]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 11 18 [0xf1621430f95b6d90b7]
def s29x4:=t16 s29d4
def s29d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 6:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 0 s29B s18B s18L (zS 0 s29B s10B s10L (zE 0 2 s29B s4B s4L (zS 4 s29B s0B s0L (zN))))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,16,32,128,2048,32768] [1,2,64,256,512,1024,4096,8192,16384] s29C1 s29K1
  have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
  have n3:1=s29d3.length:=by decide +kernel
  have l4:=lSF2 s29d4 1 s29x3 (dH s29P 8 8 [1130832]) c l3 n3
  have n4:3=s29d4.length:=by decide +kernel
  have l5:=lSF2 s29d5 3 s29x4 (dH s29P 18 21 [0xe240e563371221132e01]) c l4 n4
  exact lSr2 s29B l5

def s30T:=0x888888bc888888bc
def s30R:=[0,1,2,3,4]
def s30E:=[(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(16711935,6,[0,1,2,4],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[2,3,4,5,7,11,15,19,23,27,31],[0,1,6,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0]]
def s30d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 7:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 0 s30B s29B s29L (zN)
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 1 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [4,8,16,32,128,2048,32768,524288,8388608,134217728,2147483648] [1,2,64,256,512,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s30C1 s30K1
  have l6:=lSF2 s30d6 0 [] (dH s30P 2 5 [61202]) c (LN0 true s30T 5)
  exact lSr2 s30B l6

def s31T:=0x8ffa8ffa8ffa8ffa
def s31R:=[0,1,2,3]
def s31E:=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(42405,4,[1,0,3],false),(43605,4,[1,0,2],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[]),(3,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0,1,6,7,8,2,3,4,5,9,10,11,12,13,14,15]]
def s31d3:=mD WD WP 5 8 [49761219]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 42 58 [0xf8802143021c18fd17b02180214f03302f741430214bc3b802143f5fb6]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 6:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 0 s31B s22B s22L (zS 2 s31B s2B s2L (zE 0 2 s31B s10B s10L (zE 0 3 s31B s10B s10L (zN))))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 8 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,8,16,32,64,128,256,512,1024,2048,32768] [1,4,4096,8192,16384] s31C1 s31K1
  have l3:=lSF2 s31d3 0 [] (dH s31P 0 0 []) c (LN0 true s31T 2)
  have n3:1=s31d3.length:=by decide +kernel
  have l4:=lSF2 s31d4 1 s31x3 (dH s31P 26 26 [0x1560101780101401423103210]) c l3 n3
  have n4:8=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 8 s31x4 (dH s31P 22 30 [0xe1104922ab0330e210e21b1b2b3b4]) c l4 n4
  exact lSr2 s31B l5

def s32T:=0x8ade8ade8ade8ade
def s32R:=[0,1,2,3]
def s32E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(43605,4,[1,0,2],false),(255,4,[1,0,2],false),(13107,4,[0,3,2],false),(61680,3,[3,0,1],true)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(3,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[1,2,3,4,6,7,9,11,15],[0,5,8,10,12,13,14])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[1,2,0,5,3,4,6,7]]
def s32d3:=mD WD WP 5 7 [15802691]
def s32x3:=t16 s32d3
def s32d4:=mD WD WP 13 19 [0xf8802143b5b6021f033]
def s32x4:=t16 s32d4
def s32d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 6:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zE 0 3 s32B s2B s2L (zS 0 s32B s2B s2L (zS 0 s32B s7B s7L (zS 4 s32B s0B s0L (zN))))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,16,64,128,512,2048,32768] [1,32,256,1024,4096,8192,16384] s32C1 s32K1
  have l3:=lSF2 s32d3 0 [] (dH s32P 0 0 []) c (LN0 true s32T 2)
  have n3:1=s32d3.length:=by decide +kernel
  have l4:=lSF2 s32d4 1 s32x3 (dH s32P 8 8 [540090948]) c l3 n3
  have n4:3=s32d4.length:=by decide +kernel
  have l5:=lSF2 s32d5 3 s32x4 (dH s32P 15 19 [0x1e135560072e01e30e5]) c l4 n4
  exact lSr2 s32B l5

def s33T:=0x888bccce888bccce
def s33R:=[0,1,2,3,4]
def s33E:=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(252645135,6,[1,0,4,3],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[1,2,3,6,7,10,11,14,15,16,17,19,23,27,31],[0,4,5,8,9,12,13,18,20,21,22,24,25,26,28,29,30])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0]]
def s33d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 7:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 0 s33B s32B s32L (zN)
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 1 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,4,8,64,128,1024,2048,16384,32768,65536,131072,524288,8388608,134217728,2147483648] [1,16,32,256,512,4096,8192,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s33C1 s33K1
  have l6:=lSF2 s33d6 0 [] (dH s33P 2 5 [61202]) c (LN0 true s33T 5)
  exact lSr2 s33B l6

def s34T:=0x8bda8bda8bda8bda
def s34R:=[0,1,2,3]
def s34E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(255,4,[1,0,2],false),(65280,3,[2,1,0],true),(61680,3,[3,0,1],true),(42405,4,[0,1,3],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(1,[(1,1,0)]),(2,[(3,0,1)]),(1,[(3,1,2)]),(3,[]),(0,[(3,0,1)]),(2,[(3,0,2)]),(0,[]),(4,[]),(5,[]),(2,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,3,4,6,7,8,9,11,15],[0,2,5,10,12,13,14])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[1,0,5,3,9,11,8,2,12,7,10,13,6,14,15,4],[18,19,16,17,20,21,22,23,24,30,31,33,35,36,25,26],[27,28,29,32,34,37,38,39,40,41,42,43]]
def s34d3:=mD WD WP 15 33 [0xf1a21f033f73b6f6af72b7f6a0fd14413]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 143 106 [0xd90cf14302fa8b1d902c18f3d021802f12b10b7b502bfb1d9b5028f6a0218f6a0b102fd144b7021bff033d902180fd1e4b1f6a02b7f6a0b102fd144b7fd1d002,0xb1f13021bf3d9f130213f1a02143b802bf80f73218d9024bc3b8d90243faa021802fd2b4b1f2202b1f0bb6f0b0b10f0d2b702f75b1]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 60 71 [0x2cf143021c18b502180214f0330218f130213021bf43d902180214730214bc3b802143]
def s34x5:=t16 s34d5
def s34d6:=mD WD WP 5 5 [8515]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 7:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 0 s34B s9B s9L (zS 0 s34B s7B s7L (zS 0 s34B s10B s10L (zS 8 s34B s0B s0L (zS 4 s34B s0B s0L (zE 0 2 s34B s13B s13L (zN))))))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 12 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,64,128,256,512,2048,32768] [1,4,32,1024,4096,8192,16384] s34C1 s34K1
  have l3:=lSF2 s34d3 0 [] (dH s34P 1 1 [1]) c (LN0 true s34T 2)
  have n3:4=s34d3.length:=by decide +kernel
  have l4:=lSF2 s34d4 4 s34x3 (dH s34P 53 67 [0x771e331b41b43320108b001e0b121e0b41e2b21e033b32b3278b01190202299220]) c l3 n3
  have n4:32=s34d4.length:=by decide +kernel
  have l5:=lSF2 s34d5 32 s34x4 (dH s34P 241 39 [0x101e00e168b044a32230e0404004b2141b3003223401ab7b8aa16003223040e1b5b6110e13503121512621b92ba5225bb224001100110e351bc1bd1c321c4c5,0xc622c7050353b135350e5b1beb1bf774b5040c8bcbe161464114c032230c9a04611322386b2b6bdbf141699c1c225020ca1313e052cb2241125020cc4c112621,0xcd2ce4323e0220cf201d021332e05c0c2253243]) c l4 n4
  have n5:11=s34d5.length:=by decide +kernel
  have l6:=lSF2 s34d6 11 s34x5 (dH s34P 26 36 [0x8060b00b20b3b705b86b56b66b9655babb5]) c l5 n5
  exact lSr2 s34B l6

def s35T:=0x9a9a9a9a9a9a9a9a
def s35R:=[0,1,2]
def s35E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:List SD:=[]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0,1,2,3,4]]
def s35d1:=mD WD WP 3 4 [55555]
def s35x1:=t16 s35d1
def s35d2:=mD WD WP 19 25 [0xf951302bf3d9023d9013d903]
def s35x2:=t16 s35d2
def s35d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 4:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zN
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s35C1 s35K1
  have l1:=lSF2 s35d1 0 [] (dH s35P 0 0 []) c (LN0 true s35T 0)
  have n1:1=s35d1.length:=by decide +kernel
  have l2:=lSF2 s35d2 1 s35x1 (dH s35P 2 2 [0]) c l1 n1
  have n2:5=s35d2.length:=by decide +kernel
  have l3:=lSF2 s35d3 5 s35x2 (dH s35P 5 5 [4660]) c l2 n2
  exact lSr2 s35B l3

def s36T:=0x889a889a889a889a
def s36R:=[0,1,2,3]
def s36E:=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(13107,4,[0,2,3],false),(61680,4,[3,0,1],true),(255,4,[0,1,2],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[1,3,4,7,11,15],[0,2,5,6,8,9,10,12,13,14])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0,1,2]]
def s36d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 6:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 0 s36B s18B s18L (zS 4 s36B s22B s22L (zS 0 s36B s35B s35L (zN)))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,16,128,2048,32768] [1,4,32,64,256,512,1024,4096,8192,16384] s36C1 s36K1
  have l5:=lSF2 s36d5 0 [] (dH s36P 12 17 [0xe11e12e10e91e121]) c (LN0 true s36T 4)
  exact lSr2 s36B l5

def s37T:=0x8bfa8bfa8bfa8bfa
def s37R:=[0,1,2,3]
def s37E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(65280,3,[2,1,0],true)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(1,[]),(2,[]),(0,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[1,0,2,5,3,4,6]]
def s37d3:=mD WD WP 10 16 [0xd1f72143d10f7413]
def s37x3:=t16 s37d3
def s37d4:=mD WD WP 13 20 [0xd1014302f74b7f5f02b1]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 6:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zS 0 s37B s7B s7L (zS 0 s37B s22B s22L (zS 8 s37B s0B s0L (zN)))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 4 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,256,512,2048,32768] [1,4,1024,4096,8192,16384] s37C1 s37K1
  have l3:=lSF2 s37d3 0 [] (dH s37P 0 0 []) c (LN0 true s37T 2)
  have n3:2=s37d3.length:=by decide +kernel
  have l4:=lSF2 s37d4 2 s37x3 (dH s37P 9 9 [21743342371]) c l3 n3
  have n4:3=s37d4.length:=by decide +kernel
  have l5:=lSF2 s37d5 3 s37x4 (dH s37P 19 20 [0x1010141412140e653226]) c l4 n4
  exact lSr2 s37B l5

def s38T:=0x89b889b889b889b8
def s38R:=[0,1,2,3]
def s38E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(3855,4,[0,1,3],false),(61680,3,[3,1,0],true),(13107,4,[2,0,3],false),(255,3,[0,2,1],false),(21845,4,[2,3,1],false),(65280,4,[2,0,1],true)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,1),(3,0,3)]),(0,[]),(1,[]),(2,[]),(2,[(3,1,2)]),(3,[]),(0,[(1,2,0)]),(4,[]),(0,[(1,1,2)]),(5,[]),(2,[(1,1,0)]),(4,[(1,2,0)]),(5,[(1,2,0)]),(4,[(3,2,0)]),(5,[(3,2,0)]),(4,[(1,2,1)]),(4,[(3,2,1)]),(0,[(3,1,2)])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[3,4,5,7,8,11,15],[0,1,2,6,9,10,12,13,14])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[3,1,2,5,9,7,19,8,18,20,4,22,23,11,16,21],[24,25,12,26,13,27,17,0,6,10,14,15,28,29,30,31]]
def s38d3:=mD WD WP 14 25 [0xf3dd10130f89bf43fd1ca21b1]
def s38x3:=t16 s38d3
def s38d4:=mD WD WP 75 117 [0xf3d02143021c173d1021c1302f89143f1302bf8d9f13028f1a0218f1a02bf802fd1e5b10f72218d10f72213d1021fd2b530fd183214302fd13bb1]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 50 62 [0x2cf143021c18f130218021bf802b1d902b102173d102143d10213f5f02143]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 7:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 0 s38B s13B s13L (zS 4 s38B s0B s0L (zS 0 s38B s7B s7L (zS 0 s38B s5B s5L (zS 0 s38B s18B s18L (zS 8 s38B s22B s22L (zN))))))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 18 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,32,128,256,2048,32768] [1,2,4,64,512,1024,4096,8192,16384] s38C1 s38K1
  have l3:=lSF2 s38d3 0 [] (dH s38P 1 2 [188]) c (LN0 true s38T 2)
  have n3:3=s38d3.length:=by decide +kernel
  have l4:=lSF2 s38d4 3 s38x3 (dH s38P 22 23 [0x112808a6306020bd5923107]) c l3 n3
  have n4:14=s38d4.length:=by decide +kernel
  have l5:=lSF2 s38d5 14 s38x4 (dH s38P 196 114 [0x50e150e1122134435be1121e02102286912213242350b430122133aa3353b0b143341221522b51121e20012121232420e1b222b6b2b7b2b01e00e3b82b721e,0x501e10e1b9bfb9b10e776c074e30e5474743ba353012210034430e1340034433c13b30403c23bb0e1b39b3bb0e32c3252c42021e02143121e0]) c l4 n4
  have n5:10=s38d5.length:=by decide +kernel
  have l6:=lSF2 s38d6 10 s38x5 (dH s38P 28 35 [0x850165154591b4b001b104b50b6b8141ba]) c l5 n5
  exact lSr2 s38B l6

def s39T:=0xabccabccabccabcc
def s39R:=[0,1,2,3]
def s39E:=[(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(21845,4,[1,2,3],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[0]]
def s39d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 5:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 0 s39B s7B s7L (zN)
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,64,128,256,512,2048,8192,32768] [1,2,16,32,1024,4096,16384] s39C1 s39K1
  have l4:=lSF2 s39d4 0 [] (dH s39P 2 3 [229]) c (LN0 true s39T 3)
  exact lSr2 s39B l4

def s40T:=0x888bd8fa888bd8fa
def s40R:=[0,1,2,3,4]
def s40E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(5570645,4,[2,1,4],false),(858993459,6,[2,0,4,3],false),(65280,3,[1,2,0],false),(252641280,3,[3,1,0],true),(4026593280,3,[4,0,1],true),(4027576335,7,[0,1,2,4],false),(3342387,4,[0,2,4],false),(16711680,3,[2,1,0],true),(2779096485,6,[0,1,4,3],false),(286331153,4,[2,3,4],false),(16711935,6,[0,1,2,4],false),(13107,3,[2,0,3],false),(2857740885,7,[1,0,2,4],false),(3284386755,6,[1,0,4,3],false),(2863289685,5,[1,2,3,0],false)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(1,[]),(1,[(1,1,2),(0,0,2),(1,5,3)]),(1,[(1,1,2),(3,3,4)]),(2,[]),(3,[]),(1,[(1,1,2)]),(1,[(1,1,2),(2,0,2)]),(0,[(1,1,0)]),(4,[]),(5,[(2,0,1),(1,1,2)]),(6,[]),(5,[(1,0,2),(1,0,3)]),(5,[(1,0,2),(3,0,3)]),(7,[]),(8,[(1,1,3)]),(8,[(3,1,3)]),(8,[(3,0,1)]),(8,[(1,0,2)]),(1,[(3,1,0)]),(9,[]),(5,[(3,0,2),(3,0,3)]),(5,[(3,0,2),(1,1,2)]),(1,[(3,1,0),(1,3,4)]),(6,[(1,0,2)]),(1,[(1,1,2),(0,0,2)]),(5,[(1,0,3),(1,1,2)]),(0,[]),(9,[(1,0,1)]),(1,[(0,0,2),(1,4,3)]),(1,[(3,0,2),(1,4,1)]),(1,[(0,0,2),(1,1,4)]),(10,[(3,1,3),(1,4,0)]),(10,[(3,1,3),(0,2,3)]),(1,[(1,0,2)]),(11,[]),(5,[(3,0,2),(1,4,1)]),(5,[(2,2,3),(1,4,0)]),(5,[(1,2,3),(3,0,4)]),(5,[(1,0,1)]),(8,[]),(12,[(3,1,3)]),(13,[]),(5,[(2,0,1)]),(13,[(1,1,0)]),(5,[(1,0,2)]),(5,[(1,1,2)]),(8,[(1,1,0)]),(5,[(3,0,2)]),(8,[(3,1,2)]),(8,[(1,0,3)]),(14,[]),(5,[(1,0,3)]),(9,[(3,1,2)]),(13,[(3,1,2)]),(5,[(3,0,3)]),(1,[(2,0,2)]),(12,[(3,0,2),(1,4,1)]),(10,[(3,1,3)]),(10,[(0,2,3)]),(10,[(3,2,3)]),(5,[(3,1,2)]),(5,[(2,2,3)]),(5,[(1,2,3)]),(5,[]),(10,[]),(12,[(1,2,1)]),(12,[(2,2,3)]),(12,[])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[1,3,4,5,6,7,11,12,14,15,16,17,19,23,27,31],[0,2,8,9,10,13,18,20,21,22,24,25,26,28,29,30])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[4,5,0,1,9,20,11,14,35,3,27,6,8,56,40,24],[19,34,15,65,42,69,39,16,7,58,135,71,74,75,191,72],[73,64,77,25,141,59,70,79,84,86,93,97,154,155,82,85],[88,89,94,109,110,29,30,146,169,173,76,78,80,83,87,90],[98,103,104,105,106,107,114,117,118,120,121,136,137,147,168,172],[174,175,60,81,91,92,95,96,100,101,102,108,112,116,119,125],[130,133,134,138,139,140,151,152,153,156,157,158,171,178,179,180],[183,41,46,47,48,212,276,285,321,99,111,113,115,122,123,126],[129,131,132,143,144,145,32,150,160,161,162,163,164,166,170,176],[186,193,196,200,201,202,205,206,208,215,220,243,274,281,296,297],[305,307,309,22,23,124,127,128,142,148,149,33,159,165,167,182],[184,188,192,194,195,197,199,204,207,211,214,216,219,221,222,223],[224,225,226,227,228,233,234,244,245,246,261,262,263,269,270,273],[277,278,279,289,290,302,304,306,308,10,18,28,31,177,181,44],[49,185,187,190,51,198,203,209,217,218,229,230,231,232,235,236],[237,238,239,240,241,247,249,250,251,252,253,254,255,256,260,264],[265,266,267,268,271,272,54,280,55,282,283]]
def s40d3:=mD WD WP 35 74 [0xfd2b6d6043d601fd2b73fd2b8f06243f0621fd2b93c2f0bf0403f040f32bc3c2fd185f0403]
def s40x3:=t16 s40d3
def s40d4_0:=mD WD WP 314 111 [0xf59d60153f11f32bf48f1101fd14a80fab178f11f79b7f11f32b70fd1e6b7f11fd18db7f990b7f11f9ab7f11cdf32143d60d0c18d601fd14b8d1cd0d0c1302fd,0x14cc153f062d0c143f39f06218fd14d02fd11e530f121fd11f8fd14e0fd1e718fd14efd1e80b10f121fd2ba8fd0fcf12148b502fd14a8f0bb5078fd13d01f9b8,0xcdfd13d018d1fd1e9b7d1cdb50d03b502fd14c53b5f062d043c2d60bf8d601f9c8021fd14aca3f040178d601fd1ea53d60d0173c2d60b1cd0fd18e1302fd18ed,0xb1d1cd0fae8d1d60d08021fd14cca3d601fd1eb53d6f061fd1208f7ad6f0618fafd60b1fd14fd6f06b1f59b6d6fb0b7fafd6b7d6f06d0143c2d6f06b1d60d0f,0xd1ec8fd2bbd60153d6fd0fc148c2fd1edd6043fd14fd60d013d6f9a1453f59d6f9a18f59d6fd2bcb1f59d60d013c2f59d608d6014fd1213]
def s40d4_1:=mD WD WP 266 10 [0x2fd1eed013f04fd18f14ca3f6bf04018c20fb1bf43c20fb1173fd1efd10153d1cdfb2013d1f100f248fb3fd0fc1453fd2bdfd0fc218f99f9a148fd1f001780f,0xd1f1b7fd1f20b7fb3b6f99f9ab7cdfd1f3018cdfd1f3f06b1d1f06fb4b1c2d1cdf0613d1f841fb553c2d1cdf8413d1cd01f6c3d1cd0f3213d1f2a0d08fd150d1,0x28fd2be02153fb3d10b1c2fd1f4f06243fd190f061453f062d0fd1f543c2fd1f6f0628f06fd2bf1453fd1f7f062d043fb0f062d013c2fb0f0628c2fafb70fab,0x1f9b53c2f0b02c33f0bf0401530f322bcc33c2f0402bc3c2f0408fd185f040153fd2c00148f0401f6c43f990d018f040f32b1fd2c1fb30153fd2c2b602fd2c3b,134653513905]
def s40d4:=(s40d4_0++s40d4_1)
def s40x4:=t16 s40d4
def s40d5_0:=mD WD WP 354 88 [0xd601453fd2c40218c2fd19102143f0b0cf1453fd18202b1021fd2c58fd2c60218f322cfb102fd2c7b1f040cfb1fd1f802b102d0fd1398c202fd1f9143f11f1a1,0xbf453f110bf45da3c2f110bf453f1101f9c8fd192f11018f11017f189f110d0179f110175da3c2f1101753f2fb6f110175f2e3f6bf1101753cdd60149f11cdf0,0x6b1f1101fb58f11cd0d0143c2f11cd08021fd2c8453f1101fd122802fd2c918f11f2a0b1fd2ca02b1f11f32b7f110f24b1d601c1802d0c14ca3021fd14b8f100,0x2d0c143f39f100219f3902bf45302c1f9c802fd1fac18f3d0179f3dcd014802d0c179f390218d1cd01c19d102d08f2fd102802d0c14c4302f3ec1453f0621b10,0xfd2cb218cd02d0c143f39cd0219f0b02c145302c14fd1219fd14d0214902c1fd1228fd14d02d08fd14d02c18]
def s40d5_1:=mD WD WP 358 88 [0x2d0c1fd11e53fd19302d0c1902d0c149021fd2cc802fd194c18f39f2f0243fd2cd02145302fd1fbb1f5102b1fd190b6fd1900b1fd2ce021802fd2cf148c2021,0xfd195430f12147530f1218d10f1218cd0f1214802f121f9b9fd14e02f12190f121f8249f1a0f1218f10b60f1214f9b90f1218fd2d00f12148fd14e0f12190fd1,0xe7f12148fd1e80b70f1214bc9f170f12149f100214f9d302bf45902178fd2d1021453b5f1002d043b5024f1853f28b50249b502f9c8fd192b5028b5027bc9b50,0x27f189b502d079f2fb5028fd13d0219d1cdb50b1d1b502d09f2fd1b5029fd1e902149b5f06b7cdb502d043f0bb502453b5024fd1219fd146b50249b502fd1228,0xf17b502d043fd1fc021453fd1fc0b1c2f1002143fd196021453d6f100b1f1a2145ca3d601bf453c202bf4ca3]
def s40d5_2:=mD WD WP 372 73 [0x21f9c4ca3021fd2d2453d6014790217cac33f170217ca3f6b02149d601759d60175302d017ca3c202b102fae17530217caf2e3f6b0217ca3021fd1ea59f5902,0x18f590215302fd18eb1d1cd01ca3d1d60153d102d01ca3d102fae153fcdd10280214fd149ca3cdd60149cd02fae143cd021fd120ca3f7acd0219f7a0f83153d6,0x21fd1208f7ad60219fd14fb6f59b6d602d0143c2d6028d6f06145ca3f59d6018d601fd12053f7ad6018d60f06148d6b7fd191d60b7d601fd1ec8fd1edd6018f,0xd14fd6019d6014fd2d38f59d60149f59d6019d6014bc8d60d0143c2d60b10214fd121ca30214fd2d453021fd1224ca3f7a02d01302f2414ca3c2fcd0243c2f7a,0x213f1702fae143f040214ca3f040b1021fd1eb5802fd1ee15302fd197fd2d580fb11bf48]
def s40d5_3:=mD WD WP 301 21 [0xfb11753c202fb1143d902fd151453fd1ef0218d1021fd1519fb202bf49fb202179d1fb20219cdfb202143f17b6fd2d6021453fd2d7b6c2f1002bf43f77f1002,0x19fd2d8021453c2d9f100243c2f1002173d1cdf10013c2d1f10028f100fb42143c2fd1960b1f10b6f1002f248f04f10028f04f1008f1a021fd11f53b6f1a0fd2,0xd9218f5102bf490f32b7f7902180fd198b7021fd2da8021fd14a9fd141021480fd2dbb70fd0fcb7b6fd2dc0b6d9f51028d90f32b1c2f17d90243d902fd1fd453,0xf2202179f0b0b1f0f02b7f040b10fd1992b70fd147b1fd18d021480f9ab7b6f7902178021f6c8f5102180f32b70fd19ab7fd18d0b70f9ab7b6d1cd0f0618d1cd,0xb1d1cdf84b1d1cd01fb58]
def s40d5_4:=mD WD WP 345 71 [0xd1cd0fb4153d1cd0d013c2d1cd08021fd14c53d1021f6c8d102d01da3d1f5102153d1f2a08d10f322b1d10f248c2f2fd10213d10fd19a2153c2fd11d02143021,0xf6c4c430f32218f0621fb5453f06fb4218cdd6f06b1cdfb0f06219c2cdf0621430fb0f062153faf0b7faf0b10f062d0143c20f0628fd1f4f0621453f0621fd1f,0x58fd1f6f06218fd1f7b6fb0f06219fafb6f062d0143f062145da3c2f0621453c2f062143f8421fb5453f84fb4218c2cdf842143f842145da3c2f8421453fd2dd,0xb7fd2deb6cd021f6c43c2fd2df0219cd0f32b10fab14bc53f220fab14902b70b7f22fd2e00b70fca2b1f0b0245da3c2f0b02453f0b0215c33f51024bc530f32,0xb7c202bcc33f04021bc53f040b10214fd2e18fd2e202149fd13eb6fd13e0b10fd2e32b7]
def s40d5_5:=mD WD WP 238 43 [0x21f6cfd11e53fd193021f6c9fd1f002149021f6c4c33f17021f6c43fd1fe021fd11e530f322d049f5102d0143f2ab6fd150028f5102d0453fd150028f0f02d0,0x143f04b6f040b10fd1992b7f2ff5102453c2f510214302fd1f11453c2f2a021430fd2e421453fd1f20b7f2f0f32280f32214c33f170f322143fd13f021453c2f,0xf02143c2f04b7c2f0408fb3021453fb30b1fd2e50218fd2e602148fd2e7b6f0f0fd1ffb1f04f0f0b102fd1e6b10fd18f2b1f17f04019f040fd18f148fd1f8f0,0x40b1f6bf04019f9902148f990b1fd2e802b7fd2e9b6]
def s40d5:=((s40d5_0++(s40d5_1++s40d5_2))++(s40d5_3++(s40d5_4++s40d5_5)))
def s40x5:=t16 s40d5
def s40d6_0:=mD WD WP 379 42 [0x21f824530214f4d902145fd19b3fd19102145302cf14bc902cfd014b202cf145da3c202cf1453f2fb602cf145c33f1702cf1453021fd139902fd1bd1802145f,0xd2ea302fd1f91453f1101bf8f110179f11cd0148f1102d0b1f1102145da3c2f11021453f2fb602145fd2eb3fd2ec021453f8821c18021c145ca3f10021c14530,0x2c1bf9d9021c18d9028f3d021b1f3d0219021c179d1021c19021c145c43cd021c145302c14bcb202d01c14902d08c2021b1f2f0280214fd1239f7b02149021fd,0x14bc18021fd14b902145fd1883f39021c1453f390219fd2edb6021c1802145fd200302149021fd195453021fd19543f5e02d01453c2f5e02802f1280b702145f,0x9d30fd2ee21453b5f100b7b5021bf9b5028d9b5028]
def s40d6_1:=mD WD WP 378 35 [0xb50214753b50219d1b50219cdb502149b50214bcb2b5028b502d049f2fb5028f17b50218d90214f03b2021f037b20214f035c43c20214f035302145fd1243fd2,0xef021453021fd2f08fd2f10218f10b6fd1522145ca3fd15202145da3c2fd152021453f1002145ca3f10b7021bfb10214790218d102180214cac43cd02145ca3c,0xd0214b20f831459d602b7d6021453d60145ca3d6014530214bc5ca302d014b2c202b102fae1453fcd02b10214cac33f170214ca3021fd12059f7a021453f7a02,0x15ca3f7a02153021fd2014802b102fd1971b102fd197802145ca302fb11453f10021fd1518b6f10fb20218b60214fd2f29f10021bf49d9f100219f100217b2d1,0xf100219f100214c43cdf1002143f1002d08]
def s40d6_2:=mD WD WP 354 120 [0xf1002145da3c2f10021453c2f1002143f100214c33f17f1002143f1a021bf453f1a021902d01bf802bf45da3c2021bf453c20280214f189f2802149021f9cbf8,0x21f9c902145f603f77021bf453f770219fd192b60f73b702145fd118302fd1fa1453d90214bc9d90245da3c2d902453f17d902180217bcb2c202147902175c3,0x3f1702175302145f2e3f6b0214530217f4d90217f18902d017902175da3c2021753f2fb602175f2e3f6b021753d1cd019d102d0b1d10215da3c2d102153f2fb6,0xfd11d02149cd0145c430214bc802d014b2c202b102f3e1453f1d02b1f2db6cd0f06b7cdb70b6b6cdf84b6b6cd021fb5b1b6cd0fb4218b60214fd1499]
def s40d6_3:=mD WD WP 385 58 [0xcd02d0143cd02145da3c2cd021453c2cd02143f220214bc53f220214b2f0b0214bc9f0b0214b2024bc5da3c20214bc53c2028021bc5c330214fd1215302145fd,0x1873fd142021453fd146b602d01f6c802b1fd1fe02d018021fd1229c202d08c2021802d01fd11e9fd19302d019f2f02d0143f2f02145302d014da302d045902d,0x14c33f1702d0143fd2f302145da3f51b6f51021453f2a02145da3f2a021453c20214da3f2f02459fcc021453c20f32b7b6c2fd2f40b7c202f248b602d0b1021,0x45da3c2f2f02143c2f2f02453c20214c33c2f17021430fd19a2145302fd194b10214fd2f59f0f02145c33f0f0214530fd1ff145c33f0402b7f04021453f04014,0x5c33f0401453f7802b7f170215c330fd1992145302fd147b1021fd1fd8]
def s40d6:=((s40d6_0++s40d6_1)++(s40d6_2++s40d6_3))
def s40x6:=t16 s40d6
def s40d7:=mD WD WP 134 47 [0x2cf1453f1102b1f88b6021c18f5e0218b5b60214f039fd1520214902145ca3fd2f6021453f10b6021bf8d902180214790218d1021802145c43cd0214530214b,0xc902d014902145da3c2021453f2fb602145c33f17021453]
def s40x7:=t16 s40d7
def s40d8:=mD WD WP 6 6 [136275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 9:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zS 0 s40B s7B s7L (zS 0 s40B s23B s23L (zS 8 s40B s5B s5L (zS 16 s40B s0B s0L (zS 12 s40B s0B s0L (zE 2 3 s40B s34B s34L (zS 0 s40B s22B s22L (zS 16 s40B s0B s0L (zE 0 2 s40B s36B s36L (zS 0 s40B s7B s7L (zS 0 s40B s37B s37L (zS 0 s40B s0B s0L (zE 0 3 s40B s38B s38L (zE 1 2 s40B s32B s32L (zE 0 4 s40B s39B s39L (zN)))))))))))))))
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 69 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,8,16,32,64,128,2048,4096,16384,32768,65536,131072,524288,8388608,134217728,2147483648] [1,4,256,512,1024,8192,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s40C1 s40K1
  have l3:=lSF2 s40d3 0 [] (dH s40P 0 0 []) c (LN0 true s40T 2)
  have n3:7=s40d3.length:=by decide +kernel
  have l4_0:=lSF2 s40d4_0 7 s40x3 (dH s40P 11 18 [0x23fd00229292babacb]) c l3 n3
  have l4_1:=lSF2 s40d4_1 7 s40x3 (dH s40P 24 37 [0x2e09290e1c0c0c4c5c5c10c5c1110c20c2c12]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:116=s40d4.length:=by decide +kernel
  have l5_0:=lSF2 s40d5_0 116 s40x4 (dH s40P 106 33 [0xb022ba119901bd2b103243cb3c012c4b12c5f9e6c122c22dfc72f002e0b022b0313cc10f9e1cbc1cc1f01f181f01fd00c4f1802fd00d44112e04e014e0d307f0,0x2d327409cd0d422cdd3d44744244ce424]) c l4 n4
  have l5_1:=lSF2 s40d5_1 116 s40x4 (dH s40P 142 99 [0xce4421e1414472002204774117001272e16b7b12b1b10b7b1e100b112bc2b70fd011f03b1f9f1b1e2b7b1e0b7b1e1d5d6b51f04b1d5f19b1d62552722fd0155f,0x1a26cf6cf5f68d70bcbcf69e0f1bf1b2f1c007d0f052d02323f1c090b4f3ef3ed0cf21f68290220010412f1df1e1bdf1d44]) c l4 n4
  have l5_2:=lSF2 s40d5_2 116 s40x4 (dH s40P 307 112 [0xc8f1ef1f0332e0b4f0667b462293f07ba2b092e0ba65b4f08f09c8f08fd01a04bdf0944b4f06657b426b46f079699ba0e0922049e079e07f0af2072e47f0ab02,0x5720d872e0ba2e1b0223d97f3ff20d9d82722523d82267a9e411b4292f212927ba9e0f21b42279900c8f08d9bd44bdf1d1f0979f40f0bf0799f4022ba221122b,0xa2f0b91122f4122f22f0cf0df23f0ef0fb05f422f43b01f6a22f1ef242ba2e3f22226f447baf6b2e1f6cf452f0c92f25f467f471f0ec8f421f44f25f011e6f0f,0xbd1f247f4671f471022c8fd01af260e24101271e040047007400412b4f062f2722bf2120121121b46f21699090f267411afa0fa022110f10]) c l4 n4
  have l5_3:=lSF2 s40d5_3 116 s40x4 (dH s40P 200 59 [0x22020f11f10f11f283f282f29f2920f102f112e2302020f29f2af2a0220020102f03b12b1b10bc0b13cbb1023dac04f1af1f0e0da0e0db120dbc9f6d00db04c4,0x302e034cf0e1c232e103f06004040e1b4b43c7922703204002b4292f48b400b404c420c5fa13f49f4a3c13dcdb3f1260c22dfb4f00b42c79b4f6eb40b40042f6,0xf2b0023f4b0f4bf4cf4b0220f2b99b090f2c2e102f2d0e02e10d1f2d037]) c l4 n4
  have l5_4:=lSF2 s40d5_4 116 s40x4 (dH s40P 240 21 [0xf2b370f700f700e23300d20d3d007e1b6f2e7007477f2cd100f02f05f3f80da0dada077d2f2ff30707723f2f7f2e07e3f2a32f302f713f4d09bdbdf2b02f4b2f,0x4b0f2c292292f4100992204c8cdf3e10bd144f4e9f4ff50b409d450f51f7290b4f5209b4e32f0df73f130b49e0f230ddc8f0ef50f52f7300c80bd00bd0e0bdf0,0xff4ef51f13ddbde100f2d0bd0d10323d27ccf2e3fd024b1c4b10b1b1f53b1b1f6920e0f31daf14f3127dede110200f3100f150f1600da0f14f15f54041102200,0x10f160e1220770013fa20]) c l4 n4
  have l5_5:=lSF2 s40d5_5 116 s40x4 (dH s40P 137 72 [0x104110f49f32241101fd0254f2f4f301fd0260740f70f700f32041010e01f330f4a47120dc1f34de71024147f15f341001e047410f1601020dbf12f4dc9dbfa3,0xf7411f350012021c22290210221001f2720220040e022bf004092c72f4822f7522f33727]) c l4 n4
  have l5:=(LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa l5_3 (LNa l5_4 l5_5)))
  have n5:366=s40d5.length:=by decide +kernel
  have l6_0:=lSF2 s40d6_0 366 s40x5 (dH s40P 1233 104 [0xb1b1b5454454420020110226060062210040e39951b0e01ba1e32160201cb110b0b005040120020022050c03c460500c50c15010bb6511c2df51c7151c001013,0xf00500cc0707602e0421453435452244f014200201102421223b51b3311b51e0b5b52e010bb01260110a1e0992e0120b0b011b013113b01ba1e472160201f362,0xe0120223530055004012002e00f1800331b1b111b1b1b9b3b1e2d333f02cdb1b1d4ce23325252652662525252526526625256f03f9e6d5d6f04f196f1a6cf2d7,0xba2e4122f1b2e0f1cce223322d0f052f3e20f01110f1d3d5d0fd02b2212f1ef02d63f1f2f0612f072f0831f18cdf04f0521023ce41f192e0120571531351e201,0x720202e0102310301012002e05122051001001e04b745225f09f0ab34f201b3110a44b3010b3d80d9b1b1b54242434345445433234f3f44f21451422445544fa,0x4f40113355115234e1251244342320020110554454f0b455f415e04e0b74e153434354f0b54e2f224400404f0c044aa2a2a252bce05535355f0d22f23f0e8778,0xf0ff424818114f435fa44040f6a3f41f0df240f44a4a424244a4f6b424244622474e0af6c41f454a44102211f0ad8f25fa4f22f23f0ff24f46f47f264fd02d4f,0x274e0114e0bff10142112f114211454e0bf114f0e4141f28a0a00a303f29220e32a023f2a0304220e4a0a0400bf241402b320f2003830088004124020020e1c9,0x1414731313f6d1f4841e42160201f49114bf04142b3123f4a131e0521020021e0d9f3f1f0c71f4471e2f28140138030420020e08042121e0453435452244bf42,0x201102125212057511531351e101e0212420202e052524212e21251441245425511524121e121245b7212025203530050550041004dc02002e102025252452,0xb7b725202e15445055020502504dc020022002f10bf1042f451dc4b15b1b5242b51e0b9b51b1b5f12f6eb5b5b1f6fb511f4c13322f2b0f370f2c260110b1f2db,0x1d11b3b11b1e211d21b9b51b1f2ef2ff30b1f71f4d11f4e1f4f1b11e1b111f501f51212c9f721f527313f7371e4512012020112120103103210120020e08010c,0x910d250af510f9f1f13b9354641443f38b53355f38f38f72f38b1b12211b5b5ddf53f31f143132321121b5f391e1531131e1b5b5]) c l5 n5
  have l6_1:=lSF2 s40d6_1 366 s40x5 (dH s40P 1522 93 [0xf12360061006adef68dd1443b7b5f6eb7b733b756b70f370b7660f52b70b55b74b74b5b5bcaf15f68f16f542abcfa22bc6bca5ab7aabc53bcb5f6fbcbc3322bc,0x7782bc2bcb5e0f32f33f340fa301f7451f14f4c3060fa5f32f35f4f60624144fd032fd0322f39a262277aa22deaddf751e1fa6f551bf1e15121e321211f13fa7,0x1f16f331f351f39f391e2f7611221f141f551e041e3f54f3407011f55f5060607f762002e06020203230362a22400423302030e12020200214a00730303fd0bd,0xfa801100100f362207380304010022a00a042e042145343545220e120020110241235132e00020110221551550e21350304012002e102005500c300990e01fa,0x9071e0022f77b3c302015f56a02990e01307101101001001b05f783f79f574f38f7a1faa11464b05b473f7bf58f5960601f5a6010b09b0595b45050e0b07b0b0,0x3b03b03b0fabf7cf5bf5cf7d4b74f5dfac6fd0d26060f7ef3a557e0b0772767277fd0d599272757b0e07f7f3b03b03b07f5ef807fad77fae2299512121b0b031,0x31b01e5713323b055b00713d7602b05251e1f81f5a552929002b0b02f7f3b033f5ff82fa5f83f849951e051b01b0b01b0b01ba1e476161171f8511b097f7eb02,0x3b0b0fab71f5fb011f86f872b0e00921e0441f88260f890f3a2312329b052b091f79b012b0f7bf7cb0b02f5eb011d7faffb0fb1b07fb2f5f2b0132121f561e57,0x21f8a1271f8b2e0fb3fb4fb52b01fb6fb712fb8fb9fd0f2f602d712b02f09212e212f562f8c121f8d11f8e121276f8c747160fba1fd0f8010c8c822f0a100fbb,0x1f5bf8011faf1f8d1e0fd034fd0341e6001fbc2112fbd1e07121e05bdbdc31f571f5c711fb01f8e71e2fbe1141fbf2b320b313b931f7dfad1f8211200201201e,0xfc0210231431120020115210414fae1e1fbeb4b4002121f5871e1fc11fc21e3212171e062e17f5a1e122b4b47a00f597e0fc0727627b4b42121a1fd10171f83,0x61611f861f8a71e5771f362e0702370304010e122700790971004040e17f7e7171699a010e01f8491f8519f871f8b1e5070797fd1020f3a904010e19fd035a91,0x4410110949191900fbc11fbf02421242114413431452e04121e120020110252524212e21251441245425511524121e12124242125211535311551552e010bb01,0x2601102a121e1252525212e215255155125e02551152afd10312a1e12127992020e0b0b01b031313b01ba1e472160201f362255212500fc3550f8f0500144120,0x203328f9000100c34f9f212c94f91343fc44fc50e14040200240514124002c302b3123b9130020022110b31fc61fc7fc81f920e11f930a202a0a303fc904100,0x4040e322fc334fc6040fcaf940f610fd113100fcbf911f3b0b0305f8f0033040fc70e355005050500f95002a2a00aa7b03553bcfc58fc82e07270550f968f971,0x13311552255008fcb00303232002050fcc0e0b030030f922e0052f960180e0502040e12020d8f1380080c300fcd00]) c l5 n5
  have l6_2:=lSF2 s40d6_2 366 s40x5 (dH s40P 1490 19 [0xb30c3f7710f62fce22fcffcb0e111f90c04e1f94f3bf95f970e01012e30a00fd11c0f3c0afcd0e262e0002800fcd0e070f932002a00ab93b53246d34e23d1b5b,0x31b1213322fd11e0fd11f0fd120260110b1b5b1b54e1f785b5b5b2b24610b6f024f98114b6343400404034330b24814414f99f38338844b2cdf57f9411b2e10e,0x44044b1b14dd60202fd12306604040e82fd12402360203320e3b1b14f530604003b24146408d4f21f312fd12520f7a038300880030310340e0200fd12600260,0xe1212fd12747b61e2202011b2304142f63123b913133020021e0f61b271b21e0420f64fd12a002501042002008ce4f140800401155115fd03911245334232002,0x11055212fd12bb671b6313b61131302020112120f40131300810301003320020e110106140e11e0fd12cb6b6331e03e00fd12d131131e0b20e01101f3bb2b21,0xb21f9a0701fd12f1f9a6a4de60500f9b60300360f6510e040e0303030e56006100670e144146af580500f9c60300360f66040440040e1303030e2f9d05306f67,0x3040430e133006a60f59060040e110202fd1360660be010110010e320fd137fd13800250604010e12260f5a02062be04006560e0606060a40040e36f034f15,0x60500fd1396060f6540e040e88d50fd13a50f22f16f5b0383080800b20e0f370e060040e2b6d6544fd13b4b674343b6004040e04040b245fd13cb753b2b23006,0x644b2f04f5cf95b2b277b2b20e0440440fd13d053803040e38f194f5480e0406f1af5d0500fd13e6060f66040440040e7fd13ffd140005506f6704040e16cf,0x60fac060be040e12bebe20be2e2be2be27be20be2f3dfd14202fd1430fd1440fd1453e02f0d2f3227f7f20f960fd14677fd1470e02ca8fd1482868ca82fd1492,0xbcf23f33f80838380880fd1467788fd14a77844772727272fd14bb6b67737373b67fd14cfd14a7e087e027722fd14d7237b2fd14e7733787e0b27e2f97b2b277,0xb27fd14777fd14f72f17822fd150823883778800f0ef340087fd14f71135021441200203325511558fd151003e21022012233701818010fd1521f0f118338800,0x1e500fd1531311311311331fd151b21b27b2171e342b321f421183830818811210bb012603301121423103112002013e0104141481e12702360204010e033260,0x7006040e152b0f1bb002d760b03f3d0550b00fd1540fd1550e199b0fd156fd1570b0900b00fd14290900fd1580029b0b02b095f435f74500b40b050221fb3b0b,0xa31441fd159260fd15a0fd15b23123b0b0fd15cfd15d9b0e0fb49fd15efd15ffd160fd161b4fd16200fd163b40b0599b09b090b09b0b09b090b400b40fd164fd,0x165fd166fd1670e35b0050fd1680fd169200200225e002052fd14300500fd16a25252552552e255205e2205025055020020fd16bfd16c02020fd154fd168001f,0xd14403b2b6f1c242fd16d4b6313b64b60e1404020024331413fd155fd1694003b2fd14502b3211fcc3b9130020023113b91b2b20e12e002fd16ef8102062e003,0x60be041004040e13023]) c l5 n5
  have l6_3:=lSF2 s40d6_3 366 s40x5 (dH s40P 1452 97 [0xfd15cfd1640e0130303040e18d0fd16f0f24f353030e080fd1460b200fd165fd16b00b97b2b6fd166fd16c007100fd170b6fd171fa53300fd158fd15dfd167c,0xfd16a110404e0b2f05b2b27b2b27fd14700fd1726a206240e23fd173fd174fd175c5fd17633142e0f390bb0a2011044a0a0f9ba6030e0fd03d2fd177c520034,0x236230fd03d020110c46f6bf756fa04460f6506006fd03dfd178fd179fd17a6704fd17b070fd1780e12420e346200410ca1040114fd17c7120270407070070fd,0x17970e2fd17d0e34110a00fd17a00fd17e0fd17f10e010fd17d10e6bb0e1f6cfa6ca02fd18020fba008383080040610240e0200bb20e5202fd1810730303fd18,0x20fd1830110e220123013102020020010071010e02fd184023803040e14f55f170080040e2102fd185fd186bf110fa1fa1110e13c13fd187fd13afd149fd152f,0xd16f141220020120fd188fd189b3bf1102010fd18a28f1df25fa72c128fbb811008800131388280f3708260330fd18b11031010800710e0fd03e0e32b3123b91,0x30020021e0c3b21b271b20e0110140fd185fd18a0f2611008da0081001fd03e0060010e3800bb002fd18620f27110086010010010e01010e0301004108010021,0x231030120020041080010411fd18c4fd14a1fd18d1e3fd18e0e1101fd18f800700fd03f0e21fd19001fd1880410fd1910ca00fd1920fd19301200260e010100,0xfd194080e0602040e1fd18904f76ca008042002c912211fd195fd196113fd197c231402200201124411f98fd12cfd13bfd14bfd17bfd026fd18cfd18ffd196fd,0x1951034711fd1982fd199c2211340320023113b6f1f447b6b67fd14c11fd18dfd1981e131fd19641471fd19841e1410e3131fd19507012702370304020e22700,0x7040400112fd18b11c311dff071177113c7fd19a3142020022110f99fd12dfd13cfd14dfd153fd171fd17cfd025fd18bfd19bfd19cfd19db3211c31e03171b20,0x1b2b2f082c72fd19efbdfcf1e17b2b27fd14e1e0330200231132b320bf1103830081001200bb00260010e2212c94147313b6001010e020201e1fd18e0014141e,0x414414fd14f0010fd190fd19b11010e310710e0fd19c100211221e061fd19f414711fd1a01fd1a110fd17d01e24174fd19d700227474040411744f9a470e1db,0xdb110013311fd1a2fd1a3321e126010fd1a420120fd13dfd150112128f111001188003113200203301e141202fd1a50f17303fd1a60120010010e420022100fd,0x1a7fd1a8003fd1a9cc3144120020122440011f9cafd191fd19f10500fd1a70660be010110010e56030760082fd1aacc2001441623080231232f0026fc1fd11c1,0x441260f66062be0110fd17e6fd192fd1a0687060310202fd1a8010110012020e0fd1ab2e0fd1acfd1ad214412be00fd1ae2012024212e21fc220f3c20fd17f02,0xbe0fd19311fd1a102be020fd1ab214231430020020116210414f17001e17010e2310a0e080fd1ab010e1b4b470a0e073377fd1affd1b03144172070f3620122f,0x9d7fd194727286fd035780060f6706001441270062303328776242fd1b1744fd12f343fd1b2470e140402002406141211]) c l5 n5
  have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3))
  have n6:256=s40d6.length:=by decide +kernel
  have l7:=lSF2 s40d7 256 s40x6 (dH s40P 1774 51 [0x3e153e25e165565e13353eb5e0ba5e0b3665cb55665e0c05e0c46c5bb6c1c2dfc76f006cc23e053255f01255f18262a2526255d3255f0223353e025252e25253,0x3cd3e0233ad43323e3ce2aa2f03d5d6f042a2a2552355255315b3262a2526251f19251f1a2525e0cf25152e2125155125e02551152a121e1212a5e3cf45b3e25,0x44a5d75f1b54f1c4d0f05534ba43f3ef1d54f1e4af1f5f065f0745544f084fd02d4f09f0a4f204d8464d94f3f46f21f404f0bf41f224f0ca4a42552355255345,0xf0d262a252625e0f23f0e25e0f0ff4225252545b7e02e25255445245425e22442f434f6a42424b3b3f0d13b3b3f24f441b3b5b33315516b3b3c6c61bbab36b81,0xb31f6b1b31f6cb555b515b3b3b7e05a5a511f451f25f46b51f47b5f26f27b5abfb511f101f11f281f39a1f291e0f2aa11c92526242a25625262662a20644f6d2,0xf4802a230cb032a0f496020022a0d90bb2a04f4a025520202a0dc2a0f1225523552553255f6e255f6f262a252605f4c252525252e155f2b2505e22050250550,0x20020f2cf2d02020b0b055b0b01d7517a5755f2b15d1d2d1f4cd21f2eb01b0f2ff30b07f71b01f4d1f4ef4fb03f5031c013f51f72f52f731f13171dd11f5311f,0x311f0b1b31f1471de17f1576f16b81dc167f54fa2f32155255235525532515f33f342515fa3f74262a252615f3525525525212e2515e0fa9155125e02551152a,0x121e12127d1d2f35038f750c4530b3fa6f550f0cfa7f76060fd0bd0f120605e4f1b5f45500a05d1d255fa95fa85c350f770af5608f7850f79a00a0f57f7afaaf,0x7b0e0f5800f593e1cd354f1c4f25f46554ba45f5afab64465f2e5fa83e3b933b93ea4e1f7c4f5bf5cf7d4464f5d4fac46fd0d2f7e4f3afd0d5f7f4f5e646415b,0x9f801b3553b93e116b9c61bb661b91fad1b91fae3e11d0f0551f476f6d56511c33e0b93ea1f811611f5f1f821611f833e1a3544f26660f48056e10cb05660f2f,0x503e86b83363e1460f840f3746460f5d0bb4604f8503e0060f86060f87060f88060f893e1d435f1e5f276faf565f305f773e3b83e16fb0f376fb1fb2f8af8b6f,0xb36fb46a653b836b86b86b86b83e15f1f5bf5f715f563e6fb5fb6fb7fb8fb93e11f06516f495651f4d18f78551c0158fd0f23edf6033f601f8c161f8d11f8e11,0xfba1f3a1b91fd0f86117661f88167fbb3e005fbcfbdfbefbf0c45fc05fc13f6030b9fc2fd1010f5efd102fd103060fc30f89063e4ce35f075f1060060f4ef4f5,0xf793e8befb53e0f603e060060f8ff90f91fc40e26c5a6a4f084f11f286b800fd0426a50d905fc5fc60f13a0644f8160f8406b8630f5d03fc7fc80f8c604c660,0xbb4646604f92f93fc900bbbb00fca0b800f940f610fd1130f3b8c1f03805f95f96f9750b31f09f0af431f29ca00ca01dd10f57038fcc830b91f7c8180fb10caf,0xb601f8d10f8f1f62fce060fcfc6c60bb0fd11c6b80f3cfd11e100ca1fd11ffd1201f620f3c00f9800f99b6c2d5b614417447f2c11f7afd12351f0b15fd124fd1,0x2514f5b41f5f74fb247fb7b611f90b631f3a13fd126fd12714f921fd03f41fd11ffd1201f631f641fd11ef647114461f61164fd12a1fcef6315fd12bfd12c1b3,0xfd12d513f9afd12f1b9b231f62f9b167c61bb761f63f65b2dfd6b21f20f6a17f4afd0437f2d1f531faaf7b1f5cf7db21f827f85f8ab27fb8b21f8e1f91fc41f9,0x3fc91fd03e71f621f631f9cf6671f9d17f67051fd1360f0c15031fd1370f5e131f64f65060fd1380f3b060f3cf9b8c7f04814d841f2af1700f170110144180f8,0xb0f17fb9011010040f3c1f641f9cf660e16f00a61441600601de10f58a50dc05fd139fd13a144160f8606b8011063fd13b30f8803fd13cfd13dfd13efd13f10f,0xca04fd03f0f9811f9d01c60f610bb1fd14006b8060f3d0b8f3d066057fd1420f1275037fd1430f89630bb4fd1440f3b4c60f3db806e0cca6a44c96b800f36607,0xf1570f59644f8360f8706b8076040040f9947f670060f3d06b8]) c l6 n6
  have n7:25=s40d7.length:=by decide +kernel
  have l8:=lSF2 s40d8 25 s40x7 (dH s40P 42 87 [0x3bacb3c0c4c5c1b8c2fd044b8dfc7f00cc3f013f183d3f023b8cd3d43ceb8f03c6c6d5d6f04f19b8f1ab8cf]) c l7 n7
  exact lSr2 s40B l8

def s41T:=0xaafeae00aafeae
def s41R:=[0,1,2,3,4]
def s41E:=[(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,2,18)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:=[(808464432,3,[0,3,4],false),(21845,3,[3,1,2],false),(252645135,4,[0,1,3,4],false),(3233857728,3,[0,3,4],false)]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[1,2,3,5,7,9,10,11,12,13,14,15,17,19,21,23],[0,4,6,8,16,18,20,22,24,25,26,27,28,29,30,31])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0,1,2,3,4,5,10,11,6,7,8,9,12,13,14,15],[16,17]]
def s41d4:=mD WD WP 37 64 [0xcf14f03532c1b7f1a0148f77b60fa9b70145fd1893d7fd19c0143fd19c024da3]
def s41x4:=t16 s41d4
def s41d5:=mD WD WP 75 100 [0xcf1453f160b702c1b1b502b10214f038f130214901bf8f3f01b10145c43d7014530245da3c20245302145c33fd19c021453]
def s41x5:=t16 s41d5
def s41d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 7:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zS 4 s41B s0B s0L (zS 0 s41B s5B s5L (zS 0 s41B s17B s17L (zS 6 s41B s0B s0L (zN))))
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 4 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,4,8,32,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608] [1,16,64,256,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s41C1 s41K1
  have l4:=lSF2 s41d4 0 [] (dH s41P 2 3 [225]) c (LN0 true s41T 3)
  have n4:8=s41d4.length:=by decide +kernel
  have l5:=lSF2 s41d5 8 s41x4 (dH s41P 99 110 [0x1141001e101001001011010510010e1100221e34502080e020209a0e0b000220021e30e110e11010116100110e01700101122001e167]) c l4 n4
  have n5:14=s41d5.length:=by decide +kernel
  have l6:=lSF2 s41d6 14 s41x5 (dH s41P 48 56 [0x341051080291a1b01e1006070030303b10b21202010b32b401b5b61]) c l5 n5
  exact lSr2 s41B l6

def s42T:=0x888fb8fc888fb8fc
def s42R:=[0,1,2,3,4]
def s42E:=[(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:=[(4027576335,6,[0,1,4,2],false),(5570645,4,[1,2,4],false),(3284386755,6,[0,1,4,3],false),(286331153,4,[2,3,4],false),(4026593280,3,[4,1,0],true),(21845,3,[2,1,3],false),(1431655765,6,[2,1,4,3],false),(572662306,4,[2,3,4],false),(11141290,4,[1,2,4],false),(16711935,6,[1,0,2,4],false)]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,1)]),(1,[]),(2,[(3,0,1)]),(3,[]),(0,[(1,1,3)]),(4,[]),(5,[]),(0,[(1,1,2)]),(6,[(1,1,2),(2,0,2)]),(6,[(1,1,2),(3,3,4)]),(7,[(3,1,2)]),(8,[]),(6,[(1,1,2)]),(7,[]),(2,[]),(9,[(1,0,3)]),(9,[(3,0,3)]),(2,[(0,1,2)]),(6,[(2,0,2)]),(0,[]),(6,[(1,0,2)]),(9,[(2,2,3)]),(2,[(3,1,2)]),(6,[]),(9,[])]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[2,3,4,5,6,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,8,9,10,14,20,21,22,24,25,26,28,29,30])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:=[[3,1,5,6,2,11,0,10,14,24,9,25,26,27,28,29],[31,32,15,18,4,30,35,19,21,7,8,12,13,33,34,16],[17,20,36,37,22,23]]
def s42d5:=mD WD WP 74 107 [0xf162d01453f162145da3c2f1621453f2fb602d0bf8f77021802d014c43c202b1f2d02159f2d02153c2cd02143f2a02145302fd194b1]
def s42x5:=t16 s42d5
def s42d6:=mD WD WP 45 58 [0xf1621453021bfb102145c43cd02145302d0b102145da3c2021453f2fb6]
def s42x6:=t16 s42d6
def s42d7:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 8:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zE 2 3 s42B s11B s11L (zS 0 s42B s22B s22L (zE 1 2 s42B s29B s29L (zS 0 s42B s7B s7L (zS 12 s42B s0B s0L (zS 0 s42B s0B s0L (zS 0 s42B s23B s23L (zS 1 s42B s7B s7L (zS 1 s42B s2B s2L (zS 0 s42B s31B s31L (zN))))))))))
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 25 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,16,32,64,128,2048,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648] [1,2,256,512,1024,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s42C1 s42K1
  have l5:=lSF2 s42d5 0 [] (dH s42P 29 32 [0x6140b9423be24bf221aa7a7227131712]) c (LN0 true s42T 4)
  have n5:13=s42d5.length:=by decide +kernel
  have l6:=lSF2 s42d6 13 s42x5 (dH s42P 223 17 [0x1e0004010010e34410010e11566b0b1b2b315150e110101025004e32b9b42122632ba200c00e1101010c150e0303b5b68242b7b71b71212c2c30013050011304,0x22812210e43003bbc433b013130804b4c5b533b8132bc63112e0332e0c6b11217024c72e032e11262b821771084033126122b8b2b6bbbdbd32232213214c8202,0x26221233b32c92e03]) c l5 n5
  have n6:8=s42d6.length:=by decide +kernel
  have l7:=lSF2 s42d7 8 s42x6 (dH s42P 39 50 [0x1ca010b015151e25150b10819010b20b319bc1b4bab5b61919]) c l6 n6
  exact lSr2 s42B l7

def s43T:=0x888e888e888e888e
def s43R:=[0,1,2,3]
def s43E:=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s43B:bOK s43T s43R s43E=true:=by decide +kernel
def s43Z:=[(3855,4,[0,1,3],false)]
def s43C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[1,2,3,7,11,15],[0,4,5,6,8,9,10,12,13,14])
def s43C1:=t16 s43t.cuts
def s43K1:=t16 (s43t.kws.map mK)
def s43P:=[[0]]
def s43d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s43L:Lw true s43R s43T 5:=by
  have z:∀ s∈s43Z,SP true s43R s43T s:=zS 0 s43B s4B s4L (zN)
  have tp:TP true s43R s43T s43t:=mTP2 z
  have c:=mDC2 s43B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,128,2048,32768] [1,16,32,64,256,512,1024,4096,8192,16384] s43C1 s43K1
  have l4:=lSF2 s43d4 0 [] (dH s43P 2 3 [226]) c (LN0 true s43T 3)
  exact lSr2 s43B l4

def s44T:=0xef20ef20ef20ef2
def s44R:=[0,1,2,3]
def s44E:=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s44B:bOK s44T s44R s44E=true:=by decide +kernel
def s44Z:=[(43690,4,[2,3,1],true),(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[3,0,1],false)]
def s44C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,0),(2,3,1)]),(1,[(1,0,1),(0,3,2)]),(0,[(1,2,0)]),(1,[(1,0,1)]),(2,[]),(3,[]),(0,[(2,2,0)]),(1,[(2,0,1)]),(0,[(1,2,1)]),(0,[]),(1,[]),(4,[])]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
def s44C1:=t16 s44t.cuts
def s44K1:=t16 (s44t.kws.map mK)
def s44P:=[[2,3,4,11,0,5,12,13,14,9,10,1,6,7,8,15],[16,17]]
def s44d3:=mD WD WP 14 24 [0xf28021301fd1e5bf3f2801b1]
def s44x3:=t16 s44d3
def s44d4:=mD WD WP 30 38 [0x21bf430b7f3f01b10214730214bc3f5f02143]
def s44x4:=t16 s44d4
def s44d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s44L:Lw true s44R s44T 6:=by
  have z:∀ s∈s44Z,SP true s44R s44T s:=zS 1 s44B s13B s13L (zS 0 s44B s3B s3L (zS 0 s44B s0B s0L (zE 1 3 s44B s22B s22L (zS 0 s44B s5B s5L (zN)))))
  have tp:TP true s44R s44T s44t:=mTP2 z
  have c:=mDC2 s44B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,16,32,64,128,512,1024,2048] [1,4,8,256,4096,8192,16384,32768] s44C1 s44K1
  have l3:=lSF2 s44d3 0 [] (dH s44P 3 4 [19204]) c (LN0 true s44T 2)
  have n3:3=s44d3.length:=by decide +kernel
  have l4:=lSF2 s44d4 3 s44x3 (dH s44P 21 25 [0x101256010122782e00b1b2b3]) c l3 n3
  have n4:6=s44d4.length:=by decide +kernel
  have l5:=lSF2 s44d5 6 s44x4 (dH s44P 30 33 [0x1091a01091a010102672832b4253b53b6]) c l4 n4
  exact lSr2 s44B l5

def s45T:=0x98be98be98be98be
def s45R:=[0,1,2,3]
def s45E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s45B:bOK s45T s45R s45E=true:=by decide +kernel
def s45Z:=[(21845,4,[2,3,1],false),(13107,3,[2,0,3],false),(255,4,[0,1,2],false),(3855,4,[0,1,3],false),(61680,4,[3,1,0],true),(65280,4,[0,1,2],false)]
def s45C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[]),(1,[]),(2,[(1,0,1)]),(3,[]),(4,[]),(2,[]),(5,[]),(2,[(3,0,1)]),(2,[(1,0,2)]),(5,[(1,0,2)]),(2,[(3,0,2)]),(5,[(3,0,2)])]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[1,2,3,4,5,7,11,12,15],[0,6,8,9,10,13,14])
def s45C1:=t16 s45t.cuts
def s45K1:=t16 (s45t.kws.map mK)
def s45P:=[[2,5,0,6,3,8,4,7,14,15,10,11,12,13,1,9],[16,17]]
def s45d4:=mD WD WP 10 18 [0x2fd13ccf13f5802b1]
def s45x4:=t16 s45d4
def s45d5:=mD WD WP 18 25 [0x2cf143f1602b102c18b502b1]
def s45x5:=t16 s45d5
def s45d6:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s45L:Lw true s45R s45T 7:=by
  have z:∀ s∈s45Z,SP true s45R s45T s:=zS 0 s45B s7B s7L (zS 0 s45B s0B s0L (zS 0 s45B s2B s2L (zS 0 s45B s4B s4L (zS 4 s45B s3B s3L (zS 8 s45B s13B s13L (zN))))))
  have tp:TP true s45R s45T s45t:=mTP2 z
  have c:=mDC2 s45B tp 14 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,16,32,128,2048,4096,32768] [1,64,256,512,1024,8192,16384] s45C1 s45K1
  have l4:=lSF2 s45d4 0 [] (dH s45P 2 3 [691]) c (LN0 true s45T 3)
  have n4:2=s45d4.length:=by decide +kernel
  have l5:=lSF2 s45d5 2 s45x4 (dH s45P 78 90 [0x2024040022661331867595564022434145462420e04b42020e0120203e1ab0b0a3e10101e720202020b1b2b2b1]) c l4 n4
  have n5:4=s45d5.length:=by decide +kernel
  have l6:=lSF2 s45d6 4 s45x5 (dH s45P 26 28 [0x80903b501b60507133175571313]) c l5 n5
  exact lSr2 s45B l6

def s46T:=0x88be88be88be88be
def s46R:=[0,1,2,3]
def s46E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s46B:bOK s46T s46R s46E=true:=by decide +kernel
def s46Z:=[(255,4,[0,1,2],false),(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(61680,3,[3,1,0],true)]
def s46C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(3,0,2)]),(0,[(3,0,1),(1,0,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(2,0,2),(2,1,2)]),(1,[]),(0,[(1,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[]),(0,[(1,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,0,2)]),(0,[])]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[1,2,3,4,5,7,11,15],[0,6,8,9,10,12,13,14])
def s46C1:=t16 s46t.cuts
def s46K1:=t16 (s46t.kws.map mK)
def s46P:=[[6,4,8,5,15,12,9,16,27,13,17,21,22,14,1,2],[19,20,23,26,18,7,24,25,10,28,33,35,51,11,29,30],[31,32,34,39,40,41,52,53,0,3,36,37,38,42,43,44],[45,46,47,48,49,50,54,55,56,57,58,59,60,61,62]]
def s46d3:=mD WD WP 93 41 [0xf58b8023f222cf4302fd202bc3f16fd13ac143f3df16b7f1624fd1233f7bf16243f16f0db7021fd203302c1b1faa2c143027fd1233c0f7b02302f6273b5fd204,0x243f2202730fd19d7bc3f0b0b7fca2143fca24bc3]
def s46x3:=t16 s46d3
def s46d4:=mD WD WP 235 117 [0xf162cf1430214f4d3f580214302cf4bc3b802cf430214fd2023fd2f702143f1621c18f162b1f16214f033f16024bc3b8f1602430fd13a218f3d0b7f7bb60fd13,0xa2c18f3d0b702c1473c002c143024fd1233f7b02c143f7b028024f623b502473c0b50243021f03730fd1e42143f6a0b7024f03fd1233fd153024f033f1a02143,0xf28b60fa9b70214fd2f83faa02143c0021730217bc302b10fd2042143f220b70fd19db7f0b0b7f22024bc3f2202430fd19d24bc3f0b0b70f0d243]
def s46x4:=t16 s46d4
def s46d5:=mD WD WP 65 82 [0x2cf143f1602b1021c1802b1b502b10214f033021bf43f3f0218021473c0021430214bc302b1b80243]
def s46x5:=t16 s46d5
def s46d6:=mD WD WP 5 5 [8515]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46L:Lw true s46R s46T 7:=by
  have z:∀ s∈s46Z,SP true s46R s46T s:=zS 0 s46B s2B s2L (zS 0 s46B s18B s18L (zS 0 s46B s4B s4L (zS 4 s46B s0B s0L (zN))))
  have tp:TP true s46R s46T s46t:=mTP2 z
  have c:=mDC2 s46B tp 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,16,32,128,2048,32768] [1,64,256,512,1024,4096,8192,16384] s46C1 s46K1
  have l3:=lSF2 s46d3 0 [] (dH s46P 7 14 [0xcdb3e0b4ceb4b4]) c (LN0 true s46T 2)
  have n3:20=s46d3.length:=by decide +kernel
  have l4:=lSF2 s46d4 20 s46x3 (dH s46P 162 80 [0x117a3371b9001100b5b6b3b3b0b13bab0b93b0bab71bb3201231210b5bc6201b62bd1b88c2be5b0528662200229b1966be5525c3b200c3c41bd81201320b2906,0x52123221233b8100b4b48c533c6bf00c43132302c7132e100a5b25c5b203c62c0530bf2009b76626]) c l3 n3
  have n4:47=s46d4.length:=by decide +kernel
  have l5:=lSF2 s46d5 47 s46x4 (dH s46P 285 122 [0x1e07171e13302203ab93b5b671e002203b0b13171e0b7bb11bc1babab881b71e100100220be22c311020232c431e2bb1101e1c522c66bfc7662c0cfd021010e3,0xd10e01e5b2c8c9b21bc1e2313ca4d2ab1d34402d4c00d5021120121d60020e122032d731d82100203d92320020020bdbdbfc8ca41a1da43c13e0cb4cc4402024,0xc11dbb11330220c14c2c2c7c93c143440220121dc0220cb4dd22de030e03e0005b55b8345352c02dff0034cc434f0122f020e2f030e649b69834933443]) c l4 n4
  have n5:13=s46d5.length:=by decide +kernel
  have l6:=lSF2 s46d6 13 s46x5 (dH s46P 28 38 [0x171a1b9b510b61b0140b1b704bbbc40b880be4]) c l5 n5
  exact lSr2 s46B l6

def s47T:=0x989e989e989e989e
def s47R:=[0,1,2,3]
def s47E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s47B:bOK s47T s47R s47E=true:=by decide +kernel
def s47Z:=[(255,5,[0,1,2],false),(65280,4,[0,1,2],false),(21845,4,[2,3,1],false),(3855,4,[0,1,3],false),(13107,4,[2,3,0],false)]
def s47C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(2,2,1)]),(2,[(1,0,1)]),(3,[]),(1,[(1,0,2)]),(1,[(1,1,2)]),(2,[]),(4,[]),(0,[(1,0,1)]),(4,[(1,0,1)])]
def s47t:Tb:=(s47C.map (mC true s47Z),[],[[]],[1,2,3,4,7,11,12,15],[0,5,6,8,9,10,13,14])
def s47C1:=t16 s47t.cuts
def s47K1:=t16 (s47t.kws.map mK)
def s47P:=[[4,0,1,2,11,8,3,7,14,13,12,6,5,9,15,17],[19,16,18,10]]
def s47d3:=mD WD WP 17 30 [0x2f82bc302fd17f13f3d02bc3f1ab6]
def s47x3:=t16 s47d3
def s47d4:=mD WD WP 50 71 [0x21f8243fd1800218f5802cf1302cf1bc302c1bf43f3d021802c1bc3f1a0214302bfbc3]
def s47x4:=t16 s47d4
def s47d5:=mD WD WP 21 25 [0x2cf143021c18021bf8021bc3]
def s47x5:=t16 s47d5
def s47d6:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s47L:Lw true s47R s47T 7:=by
  have z:∀ s∈s47Z,SP true s47R s47T s:=zS 0 s47B s12B s12L (zS 8 s47B s13B s13L (zS 0 s47B s7B s7L (zS 0 s47B s4B s4L (zS 0 s47B s7B s7L (zN)))))
  have tp:TP true s47R s47T s47t:=mTP2 z
  have c:=mDC2 s47B tp 11 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,16,128,2048,4096,32768] [1,32,64,256,512,1024,8192,16384] s47C1 s47K1
  have l3:=lSF2 s47d3 0 [] (dH s47P 2 2 [17]) c (LN0 true s47T 2)
  have n3:4=s47d3.length:=by decide +kernel
  have l4:=lSF2 s47d4 4 s47x3 (dH s47P 31 34 [0x4121213640a239606b1491184800b0b011]) c l3 n3
  have n4:9=s47d4.length:=by decide +kernel
  have l5:=lSF2 s47d5 9 s47x4 (dH s47P 87 106 [0x37735753304a0b211292218b23030e0b30545b6330b1b4001221b30343b70050e150b0b5001221686b860b46002e100b50e02e11e0]) c l4 n4
  have n5:4=s47d5.length:=by decide +kernel
  have l6:=lSF2 s47d6 4 s47x5 (dH s47P 19 22 [0x74750a701e109501e381e0]) c l5 n5
  exact lSr2 s47B l6

def s48T:=0x988898be988898be
def s48R:=[0,1,2,3,4]
def s48E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
theorem s48B:bOK s48T s48R s48E=true:=by decide +kernel
def s48Z:=[(808464432,3,[0,4,3],true),(1431655765,6,[2,3,4,1],false),(252645135,5,[0,1,3,4],false),(4042322160,6,[4,3,1,0],true),(5570645,4,[1,2,4],false),(983055,4,[0,1,4],false),(65535,7,[0,1,2,3],false),(858993459,5,[2,3,4,0],false),(16711935,7,[0,1,2,4],false),(4027576335,7,[0,1,2,4],false),(4042264335,8,[0,1,2,3],false)]
def s48C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,3,0)]),(2,[]),(3,[(1,3,2)]),(1,[(1,0,3)]),(3,[(2,3,2)]),(4,[]),(5,[]),(6,[]),(6,[(3,0,2),(1,4,1)]),(7,[(3,3,0)]),(3,[]),(6,[(3,0,2),(3,4,1)]),(1,[(3,0,3)]),(6,[(0,1,2),(1,0,4)]),(6,[(3,1,2),(1,4,0)]),(7,[]),(8,[(1,0,1)]),(6,[(1,0,1)]),(8,[(3,0,1)]),(6,[(3,0,1)]),(8,[(1,0,2)]),(6,[(1,0,2)]),(6,[(3,0,2)]),(8,[(3,0,2)]),(6,[(0,1,2)]),(9,[]),(10,[]),(6,[(3,1,2)]),(8,[])]
def s48t:Tb:=(s48C.map (mC true s48Z),[],[[]],[1,2,3,4,5,7,11,12,15,19,23,27,28,31],[0,6,8,9,10,13,14,16,17,18,20,21,22,24,25,26,29,30])
def s48C1:=t16 s48t.cuts
def s48K1:=t16 (s48t.kws.map mK)
def s48P:=[[3,1,0,8,7,4,9,12,17,10,18,2,19,5,24,11],[20,22,15,6,23,30,16,31,21,25,26,32,33,34,35,36],[37,27,28,29,13,14,38]]
def s48d6:=mD WD WP 39 66 [0xd902cf145302fa8b1fd18102b102f128b502f128b5fd2f902802fd17a180f732b1]
def s48x6:=t16 s48d6
def s48d7:=mD WD WP 32 45 [0x2cf1453f1602b102c18b5021b1b50280f9521b1d90b7]
def s48x7:=t16 s48d7
def s48d8:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s48L:Lw true s48R s48T 9:=by
  have z:∀ s∈s48Z,SP true s48R s48T s:=zS 4 s48B s5B s5L (zS 0 s48B s19B s19L (zS 0 s48B s43B s43L (zS 4 s48B s44B s44L (zS 0 s48B s18B s18L (zS 0 s48B s4B s4L (zS 0 s48B s45B s45L (zS 0 s48B s24B s24L (zS 0 s48B s46B s46L (zE 2 3 s48B s47B s47L (zE 2 4 s48B s14B s14L (zN)))))))))))
  have tp:TP true s48R s48T s48t:=mTP2 z
  have c:=mDC2 s48B tp 31 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,4,8,16,32,128,2048,4096,32768,524288,8388608,134217728,268435456,2147483648] [1,64,256,512,1024,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,536870912,1073741824] s48C1 s48K1
  have l6:=lSF2 s48d6 0 [] (dH s48P 160 72 [0x2212b022022502b2205b2b22215b20b00e0b800112b82143346996b80b80330b20e0b40b43090b2b2151b2b0043349e1330b4220b40e017510043349c9b49cab,0x4332e1050e0212150052120b043346b7b7633b02e2b020b032e412e0423262bb2e102033]) c (LN0 true s48T 5)
  have n6:8=s48d6.length:=by decide +kernel
  have l7:=lSF2 s48d7 8 s48x6 (dH s48P 387 99 [0x1e381181ee855bc4a848b18b1c005e1c1044ae144b16b1e2645a5b15b154aa4aa18121120252520248b52844268bd288621181e12121e72e2824282842b52bd2,0xbd24b5b54b5b51e371e575574b6b64b9e1457575754b6b64b6b61010e0c20e081e00e030e040e0b30e061e5071e80e07070043349b3b390e030e040e070e0943,0x34331710c30c403040b3091e94bebe49b3b394b3be49b3210c5012028820272003e1b7bfbfb720520020e03c620e04a20e0bfc720e06627020202323282b7020,0x202023e3b012cb002120520e1230024002c700262bcb02b027200b03b03b0c8b0bb202027023232c82bb0230020270023e3]) c l6 n6
  have n7:7=s48d7.length:=by decide +kernel
  have l8:=lSF2 s48d8 7 s48x7 (dH s48P 37 52 [0x1bc1c017c11c2c31ba1a1616c477c5ababaa6e1a7c676e3ba6e0]) c l7 n7
  exact lSr2 s48B l8

def s49T:=0x888fa8fc888fa8fc
def s49R:=[0,1,2,3,4]
def s49E:=[(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s49B:bOK s49T s49R s49E=true:=by decide +kernel
def s49Z:=[(4027576335,6,[0,1,4,2],false),(3284386755,6,[0,1,4,3],false),(286331153,4,[2,4,3],false),(572662306,4,[2,3,4],false),(858993459,6,[0,2,3,4],false),(252645135,4,[1,0,4,3],false),(16711935,6,[1,0,2,4],false),(4042322160,4,[4,3,1,0],true)]
def s49C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,3,2)]),(1,[(3,1,2)]),(2,[]),(3,[]),(1,[]),(4,[(0,1,3)]),(5,[]),(0,[]),(6,[]),(4,[(3,1,3)]),(6,[(0,2,3)]),(4,[(1,1,3)]),(6,[(1,2,3)]),(7,[]),(4,[(2,1,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(4,[])]
def s49t:Tb:=(s49C.map (mC true s49Z),[],[[]],[2,3,4,5,6,7,11,13,15,16,17,18,19,23,27,31],[0,1,8,9,10,12,14,20,21,22,24,25,26,28,29,30])
def s49C1:=t16 s49t.cuts
def s49K1:=t16 (s49t.kws.map mK)
def s49P:=[[2,6,3,8,7,0,1,5,18,9,13,4,11,12,15,19],[17,10,14,16,20,21]]
def s49d4:=mD WD WP 6 10 [0xfd15002453]
def s49x4:=t16 s49d4
def s49d5:=mD WD WP 14 19 [0x2d045da3c2f2f02453]
def s49x5:=t16 s49d5
def s49d6:=mD WD WP 23 29 [0x2d0145302145da3c2021453f2fb6]
def s49x6:=t16 s49d6
def s49d7:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s49L:Lw true s49R s49T 8:=by
  have z:∀ s∈s49Z,SP true s49R s49T s:=zE 2 3 s49B s6B s6L (zE 1 2 s49B s29B s29L (zS 0 s49B s18B s18L (zS 1 s49B s7B s7L (zS 0 s49B s26B s26L (zS 0 s49B s8B s8L (zS 0 s49B s31B s31L (zS 4 s49B s17B s17L (zN))))))))
  have tp:TP true s49R s49T s49t:=mTP2 z
  have c:=mDC2 s49B tp 18 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [4,8,16,32,64,128,2048,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648] [1,2,256,512,1024,4096,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s49C1 s49K1
  have l4:=lSF2 s49d4 0 [] (dH s49P 0 0 []) c (LN0 true s49T 3)
  have n4:1=s49d4.length:=by decide +kernel
  have l5:=lSF2 s49d5 1 s49x4 (dH s49P 4 4 [22662]) c l4 n4
  have n5:2=s49d5.length:=by decide +kernel
  have l6:=lSF2 s49d6 2 s49x5 (dH s49P 98 121 [0x2020b0067e11e1445133191811b6b602020b16b1b25181a9a4b25b211022001b0b061001714531b1b7b7b31e1b4b3b302206990ab15b8a417961a1b4]) c l5 n5
  have n6:4=s49d6.length:=by decide +kernel
  have l7:=lSF2 s49d7 4 s49x6 (dH s49P 35 44 [0xe2202020202020b50b003030b50b533448b4b9ba3e1]) c l6 n6
  exact lSr2 s49B l7

def rT:=0xaaab0003fafa5032
def rR:=[0,1,2,3,4,5]
def rE:=[(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,3,19),(5,0,32)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0x3000300030003000,3,[5,0,4],true),(0xc3c3c3c3c3c3c3c3,9,[4,0,1,3,5],false),(0xf00ff00ff00ff00f,7,[4,0,2,1,5],false),(0xf000f000f000f0,4,[5,1,0,4],true),(0xffff0000ffff,8,[0,2,3,1,5],false),(0xf000f000f000f,4,[0,4,5,1],false),(0x33000000330000,4,[0,2,5],false),(61680,3,[0,1,3],true),(0x55000000550000,4,[2,1,5],false),(0x5555555555555555,8,[4,2,3,1,5],false),(855651072,3,[4,2,0],false),(65535,5,[2,3,1,0],false),(0x55005500550055,6,[4,2,1,5],false),(0xa5a5a5a5a5a5a5a5,7,[4,0,5,1,3],false),(0x33003300330033,6,[0,4,2,5],false),(0xf0f00f0ff0f00f0f,7,[0,2,1,3,5],false),(13107,3,[2,0,3],false),(3422604288,3,[4,2,0],false),(0xc000c000c000c000,3,[5,0,4],true),(0xcccc3333cccc3333,9,[0,1,2,3,5],false),(365072220245,4,[2,5,1],false),(0xf0f0f0f0f0f0f0f0,7,[5,1,3,0,4],true),(0x1111000011110000,4,[2,3,5],false),(0x303030303030303,4,[0,4,5,3],false),(0x3333333333333333,8,[4,0,2,3,5],false),(219043332147,4,[0,2,5],false),(0xffff00000000ffff,9,[0,4,2,3,1],false),(0xff00ff00ff00ff,8,[4,0,2,1,5],false),(18764712120593,4,[2,3,5],false),(56294136361779,6,[2,0,5,3],false),(93823560602965,6,[2,3,1,5],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,2,3),(2,2,4),(1,6,1),(1,3,4)]),(1,[(1,2,3),(2,2,4),(1,6,1),(1,3,4),(3,1,8)]),(2,[(1,3,2),(0,1,0),(1,1,4)]),(3,[]),(4,[(1,3,2),(2,1,2),(2,6,4),(1,7,0)]),(5,[]),(6,[]),(4,[(1,0,4),(1,3,2),(1,2,4),(0,1,7)]),(7,[]),(8,[]),(4,[(1,0,4),(1,3,2),(2,1,2),(2,1,4)]),(1,[(1,1,4),(1,2,3),(2,2,4)]),(1,[(1,1,4),(1,2,3),(1,3,4),(3,1,7)]),(9,[(1,3,2),(2,1,4),(3,1,4)]),(4,[(1,0,4),(0,1,4),(1,6,2),(1,3,7)]),(4,[(1,0,4),(1,3,2),(2,1,2),(2,7,4)]),(9,[(1,3,2),(1,2,4),(3,6,0)]),(2,[(1,1,4),(1,3,2)]),(10,[]),(9,[(2,3,2),(2,1,4),(3,1,4)]),(1,[(1,1,4),(1,2,5),(2,2,5),(3,3,6)]),(9,[(0,1,4),(1,5,2),(1,1,4)]),(4,[(1,0,4),(2,1,2),(3,6,5),(2,1,4)]),(1,[(1,1,4),(2,2,4),(1,6,1)]),(11,[(3,3,0)]),(12,[(0,1,3),(1,2,4)]),(1,[(1,1,4),(3,2,5),(2,2,5)]),(9,[(2,1,4),(3,1,4),(1,5,6),(2,7,2)]),(9,[(2,1,4),(3,1,4),(1,6,2)]),(1,[(1,1,4),(1,2,4),(3,1,6)]),(4,[(1,0,4),(1,2,4),(0,1,6)]),(4,[(1,3,2),(2,1,2),(1,6,0)]),(2,[(1,3,2),(2,1,0)]),(12,[(0,1,3)]),(9,[(1,3,1),(1,3,4),(2,1,4),(3,2,6)]),(8,[(3,1,2)]),(13,[(1,3,4),(2,1,0)]),(4,[(1,3,2),(2,1,2),(1,6,0),(2,7,4)]),(4,[(1,0,4),(1,3,2),(2,1,2),(1,7,5)]),(14,[(2,2,3),(1,4,0)]),(11,[(1,2,1)]),(1,[(1,2,3),(2,2,4),(1,6,1)]),(1,[(1,2,3),(2,2,4),(1,3,4)]),(1,[(1,2,3),(2,2,4),(1,3,4),(3,1,7)]),(12,[(0,1,3),(2,2,4)]),(1,[(1,2,3),(1,2,4),(3,1,6)]),(1,[(1,2,3),(1,3,0),(3,1,6)]),(1,[(1,2,3),(1,3,4),(3,1,6),(1,7,0)]),(15,[(1,2,3)]),(14,[(3,0,3),(3,4,1)]),(2,[(1,3,2),(0,1,0)]),(1,[(2,2,4),(1,3,4),(3,1,6)]),(1,[(2,2,4),(1,5,1),(1,3,4)]),(1,[(2,2,4),(1,5,1),(1,3,4),(3,1,7)]),(9,[(0,1,4),(1,5,2),(1,3,6),(1,6,0)]),(16,[]),(2,[(0,1,0),(1,1,4)]),(12,[(1,2,3)]),(17,[]),(18,[]),(12,[(0,2,3)]),(12,[(3,2,3)]),(19,[(1,0,4),(3,1,5)]),(4,[(1,0,3),(1,5,4),(3,2,6)]),(9,[(2,3,0),(0,1,4),(1,6,2)]),(9,[(1,3,4),(0,1,4),(3,2,5)]),(9,[(1,3,4),(3,2,5),(2,6,3)]),(12,[(2,1,3)]),(1,[(1,1,2),(1,2,3),(2,5,4)]),(13,[(1,3,4)]),(20,[]),(21,[(2,1,2),(1,5,0)]),(9,[(0,1,4),(1,3,5),(3,5,1)]),(9,[(0,1,4),(1,3,5),(1,5,2)]),(9,[(0,1,4),(2,3,5),(1,5,2)]),(9,[(0,1,4),(3,5,1),(1,5,2)]),(9,[(0,1,4),(1,5,2),(1,3,6)]),(9,[(0,1,4),(1,5,2),(2,3,6)]),(4,[(2,1,2),(2,5,4),(1,6,0)]),(12,[(1,1,3)]),(12,[(3,1,3)]),(22,[]),(21,[(1,3,0),(1,1,0)]),(1,[(3,1,2),(1,5,4),(1,2,3)]),(23,[]),(21,[(1,3,0),(1,2,0)]),(9,[(1,3,1),(0,5,4),(1,6,2)]),(21,[(1,1,2)]),(13,[(1,3,4),(1,1,5)]),(14,[(3,0,2)]),(8,[(1,1,0)]),(1,[(3,1,2),(1,2,3),(1,3,0)]),(1,[(3,1,2),(1,2,3),(1,3,4)]),(9,[(0,1,4),(1,3,5)]),(9,[(0,1,4),(1,5,2)]),(1,[(3,1,2),(1,2,3)]),(4,[(1,0,4),(1,3,2),(2,1,4)]),(4,[(1,0,4),(1,3,2),(1,2,4)]),(4,[(1,0,4),(2,3,2),(2,1,4)]),(4,[(1,0,4),(2,1,4),(0,1,5)]),(21,[(2,3,0)]),(24,[(1,1,4),(0,2,4),(1,6,3)]),(11,[]),(14,[(1,0,3)]),(1,[(1,1,4),(1,2,3),(2,2,3)]),(22,[(3,1,2)]),(1,[(1,1,4),(1,2,3),(1,3,4)]),(25,[(1,0,2)]),(12,[]),(4,[(1,0,4),(1,3,2),(1,2,5)]),(14,[(2,0,3)]),(1,[(1,1,4),(1,2,5),(2,2,5)]),(1,[(1,1,4),(1,2,5),(3,3,6)]),(1,[(1,1,4),(1,2,5),(3,0,6)]),(24,[(1,1,4),(3,3,5),(0,0,5)]),(24,[(1,1,4),(3,3,5)]),(1,[(1,1,4),(0,2,4),(1,6,3)]),(9,[(2,1,2),(3,5,4),(2,1,4)]),(4,[(1,0,4),(2,1,2),(2,1,4)]),(1,[(1,1,4),(1,2,3)]),(9,[(1,1,4),(3,1,4)]),(9,[(2,1,4),(3,1,4)]),(9,[(0,1,4),(1,1,4)]),(1,[(1,1,4),(1,3,4),(3,1,6)]),(1,[(1,1,4),(2,2,4)]),(2,[(1,1,4)]),(21,[(1,3,0)]),(1,[(1,1,4),(2,2,5),(1,6,1)]),(1,[(1,1,4),(2,2,5),(1,3,5)]),(1,[(1,1,4),(2,2,5),(3,3,5)]),(1,[(1,1,4),(1,3,0),(3,1,6)]),(1,[(1,1,4),(3,3,5),(3,6,2)]),(1,[(1,1,4),(3,0,5),(3,6,2)]),(4,[(1,0,4),(2,1,2),(2,6,4)]),(1,[(1,1,4),(3,2,5),(2,2,4)]),(4,[(1,0,4),(2,1,5),(1,6,4)]),(4,[(1,0,4),(1,2,4),(3,2,5)]),(22,[(1,0,1)]),(26,[(1,4,3),(2,2,1),(1,3,1)]),(4,[(1,3,2),(2,1,4),(1,2,4)]),(26,[(1,4,3),(1,3,1),(0,2,6)]),(4,[(1,3,2),(1,2,4),(0,1,6)]),(14,[(3,0,3)]),(13,[(2,1,0)]),(12,[(1,2,1)]),(4,[(1,3,1),(1,3,2),(2,5,2),(1,7,0)]),(1,[(1,2,4),(2,2,4),(1,6,1)]),(14,[(2,2,3)]),(12,[(2,2,3)]),(4,[(1,3,2),(2,1,2),(2,1,4)]),(2,[(1,3,2)]),(14,[(1,0,2)]),(4,[(1,3,2),(2,1,2),(2,6,4)]),(1,[(1,2,3),(1,2,4)]),(27,[(0,2,4),(1,2,4),(3,5,6)]),(1,[(1,2,3),(1,3,0)]),(1,[(1,2,3),(1,3,4),(3,1,6)]),(4,[(1,3,2),(1,1,4),(3,2,6),(1,7,0)]),(27,[(2,2,4),(1,5,1),(0,6,0)]),(27,[(2,2,4),(1,5,1),(2,6,0)]),(27,[(2,2,4),(1,5,1),(3,2,4)]),(9,[(1,3,2),(2,1,4),(3,1,4),(1,7,2)]),(27,[(2,2,4),(3,2,4)]),(1,[(2,2,3),(1,5,1),(2,6,0)]),(2,[(2,1,0)]),(4,[(2,1,2),(1,5,0),(2,6,4)]),(4,[(1,0,4),(2,1,2),(1,6,5)]),(1,[(2,2,3),(2,2,4)]),(1,[(2,2,4),(1,5,1)]),(9,[(0,1,4),(1,5,2),(1,6,0)]),(27,[(0,2,4),(1,3,5)]),(1,[(1,2,4),(3,1,5),(2,6,4)]),(1,[(1,3,4),(3,1,5),(1,6,0)]),(9,[(2,1,4),(1,2,4),(3,1,6)]),(1,[(1,3,4),(3,1,5),(3,6,0)]),(2,[(0,1,0)]),(9,[(1,0,4),(0,1,5),(1,6,2),(1,3,7)]),(4,[(1,3,2),(2,1,2)]),(19,[(1,1,3),(2,2,4)]),(4,[(1,3,2),(1,2,4)]),(1,[(1,1,2),(2,5,0)]),(1,[(1,1,2),(0,5,0)]),(9,[(2,3,0),(2,1,4)]),(9,[(2,3,0),(0,1,4)]),(9,[(2,3,0),(1,1,4)]),(24,[(2,1,0),(2,2,4)]),(9,[(2,3,0),(3,1,4)]),(9,[(1,3,4),(3,3,4)]),(9,[(1,3,4),(0,1,4)]),(24,[(3,1,4),(2,2,4)]),(9,[(1,3,4),(3,2,5)]),(24,[(1,1,4),(2,2,4)]),(24,[(0,2,4),(1,5,3)]),(24,[(1,2,4),(3,1,5)]),(9,[(3,3,1),(2,5,4)]),(9,[(3,3,1),(3,3,4)]),(24,[(1,1,2),(0,2,4)]),(24,[(1,1,2),(2,5,4)]),(1,[(1,1,2),(1,2,3)]),(21,[(2,1,2)]),(1,[(1,1,2),(2,5,4)]),(9,[(1,3,4),(2,1,4)]),(21,[(1,1,0)]),(9,[(1,3,4),(0,1,5)]),(9,[(3,3,4),(3,5,1)]),(9,[(3,3,4),(0,1,4)]),(9,[(3,3,4),(2,1,4)]),(9,[(0,1,4),(2,3,5)]),(9,[(0,1,4),(3,5,1)]),(21,[(1,2,0)]),(13,[]),(9,[(2,1,4),(1,5,3)]),(24,[(3,1,2),(1,5,4)]),(9,[(1,1,4),(1,3,1)]),(1,[(3,1,2),(1,2,4)]),(24,[(3,1,2),(1,5,3)]),(26,[(3,0,2),(1,5,1)]),(1,[(3,1,2),(1,5,0)]),(4,[(3,0,1),(2,5,4)]),(1,[(3,1,2),(1,5,4)]),(13,[(3,1,2)]),(9,[(1,3,4),(1,1,5)]),(9,[(1,1,4),(3,3,5)]),(4,[(3,0,1),(1,5,4)]),(1,[(3,1,2),(2,5,4)]),(13,[(1,1,0)]),(21,[]),(28,[]),(9,[(1,3,1),(1,3,4)]),(9,[(1,3,1),(0,5,4)]),(24,[(3,1,2),(3,2,4)]),(12,[(3,1,2)]),(13,[(1,3,4),(3,1,2)]),(1,[(3,1,2),(1,2,0)]),(9,[(1,3,4),(3,1,5)]),(9,[(3,3,4),(1,5,1)]),(21,[(2,2,0)]),(9,[(0,1,4)]),(1,[(3,1,2),(1,3,0)]),(1,[(3,1,2),(1,3,4)]),(1,[(3,1,2),(3,3,4),(1,6,5)]),(1,[(1,1,3),(1,2,3)]),(14,[]),(1,[(1,1,0),(1,2,3)]),(1,[(1,1,0),(2,2,4),(1,6,1)]),(4,[(1,0,4),(1,3,2)]),(4,[(1,0,4),(2,3,2)]),(4,[(1,0,4),(1,3,4)]),(4,[(1,0,4),(2,1,4)]),(4,[(1,0,4),(0,1,5)]),(9,[(1,1,4)]),(4,[(1,0,4),(2,1,5)]),(4,[(1,0,4),(1,2,4)]),(1,[(1,1,4),(1,2,4)]),(24,[(1,1,4),(0,2,4)]),(4,[(1,0,4),(1,3,2),(2,1,2)]),(4,[(1,0,4),(2,3,2),(3,2,5)]),(29,[(1,1,2)]),(1,[(1,1,4),(1,2,0)]),(29,[(1,1,2),(2,0,2)]),(1,[(1,1,4),(3,2,5)]),(1,[(1,1,4),(1,2,5)]),(1,[(1,1,4),(2,2,5)]),(1,[(1,1,4),(2,2,3)]),(1,[(1,1,4),(0,2,5)]),(4,[(1,0,4),(1,3,5),(3,2,6)]),(1,[(1,1,4),(0,2,4)]),(4,[(1,0,4),(2,1,2),(3,6,5)]),(1,[(1,1,4),(2,2,0)]),(1,[(1,1,4),(1,3,4)]),(9,[(3,1,4),(0,1,4)]),(1,[(1,1,4),(1,3,0)]),(1,[(1,1,4),(1,3,5)]),(1,[(1,1,4),(3,3,5)]),(1,[(1,1,4),(1,0,5)]),(30,[(3,0,3)]),(1,[(1,1,4),(3,0,5)]),(26,[(1,0,1),(1,2,1),(3,0,6)]),(26,[(1,0,1),(1,2,5),(3,4,6)]),(26,[(1,0,1),(1,2,5),(3,3,6)]),(26,[(1,0,1),(2,2,5),(3,2,5)]),(1,[(1,1,4),(3,3,4),(3,6,2)]),(4,[(1,0,4),(1,2,5)]),(9,[(1,1,4),(1,0,4)]),(30,[(1,0,3)]),(26,[(3,0,2),(2,5,1)]),(9,[(2,1,4),(1,0,4)]),(30,[(2,0,3)]),(1,[(3,1,4),(1,2,3)]),(26,[(1,4,3),(2,2,3)]),(26,[(1,4,3),(1,2,1)]),(4,[(1,3,2),(1,1,4)]),(26,[(1,4,3),(2,2,1)]),(4,[(1,3,2),(2,1,4)]),(26,[(1,4,3),(1,3,1)]),(26,[(2,4,3),(1,2,1)]),(4,[(2,3,2),(1,1,4)]),(26,[(2,4,3),(2,2,1)]),(4,[(2,3,2),(2,1,4)]),(26,[(1,4,1),(2,2,1)]),(29,[(2,0,2)]),(4,[(2,1,2),(1,5,0)]),(26,[(2,2,1),(1,3,1)]),(4,[(2,1,4),(1,2,4)]),(9,[(1,1,4),(2,1,4)]),(1,[(3,1,4),(2,2,4),(1,6,5)]),(26,[(1,3,1),(0,2,5)]),(4,[(1,2,4),(0,1,5)]),(25,[]),(27,[(1,3,2),(0,5,4)]),(9,[(1,3,1),(1,3,4),(2,1,4)]),(1,[(1,2,4),(2,2,4)]),(24,[(2,2,4),(1,5,1)]),(4,[(1,3,1),(2,5,2),(1,6,0)]),(24,[(0,2,4),(1,1,5)]),(14,[(0,2,3)]),(1,[(1,2,3),(2,2,3)]),(1,[(1,2,3),(2,2,3),(1,6,1)]),(14,[(1,2,3)]),(14,[(3,2,3),(1,4,0)]),(24,[(3,2,4),(1,5,1)]),(14,[(3,2,3)]),(4,[(1,3,2),(2,1,2),(1,6,4)]),(27,[(0,2,4)]),(27,[(1,2,4)]),(27,[(2,2,4)]),(27,[(3,2,4)]),(4,[(1,3,2),(2,1,2),(1,1,4)]),(1,[(1,2,3),(2,2,4)]),(27,[(0,2,4),(1,2,4)]),(1,[(1,2,3),(1,3,4)]),(4,[(1,3,2),(1,1,4),(3,2,6)]),(27,[(2,2,4),(1,5,1)]),(21,[(1,1,4)]),(1,[(1,2,4),(3,1,5)]),(4,[(2,1,2),(2,1,4)]),(1,[(2,2,3),(1,5,1)]),(2,[]),(1,[(2,2,3),(1,5,0)]),(4,[(2,1,2),(2,5,4)]),(9,[(2,1,0),(1,5,4),(0,1,4)]),(9,[(2,1,0),(1,5,4),(2,1,4)]),(9,[(2,1,0),(0,1,4),(1,6,2)]),(1,[(2,2,4),(1,3,4)]),(1,[(0,2,4),(1,5,3)]),(9,[(0,1,4),(1,1,4),(3,5,6)]),(1,[(1,3,0),(3,1,5)]),(1,[(1,3,4),(3,1,5)]),(21,[(1,2,4)]),(4,[(1,1,4),(3,2,5),(1,6,0)]),(1,[(2,2,4),(1,5,1),(2,6,0)]),(9,[(2,1,4),(2,5,0)]),(1,[(2,2,4),(1,5,1),(0,6,0)]),(1,[(2,2,4),(1,5,1),(3,3,4)]),(9,[(2,1,4),(3,1,4),(1,5,6)]),(9,[(2,1,4),(3,1,4),(1,6,3)]),(1,[(2,2,4),(3,3,4),(1,6,1)]),(1,[(1,3,4),(3,0,5)]),(1,[(1,0,4)]),(9,[(1,0,4),(0,1,5),(1,6,2)]),(1,[(1,2,3)]),(4,[(1,3,2)]),(24,[(3,1,2)]),(9,[(2,1,3)]),(1,[(0,2,3)]),(19,[(2,0,1)]),(1,[(0,0,2)]),(9,[(2,3,0)]),(24,[(2,1,0)]),(1,[(2,2,4)]),(24,[(3,1,4)]),(9,[(3,3,4)]),(9,[(1,3,4)]),(24,[(1,1,4)]),(1,[(0,2,4)]),(26,[]),(4,[(1,1,2)]),(1,[(1,1,2)]),(4,[(2,1,2)]),(24,[(0,2,4)]),(9,[(2,1,4)]),(24,[(1,2,4)]),(4,[(1,1,4)]),(24,[(2,2,4)]),(4,[(2,1,4)]),(9,[(3,1,4)]),(24,[(3,2,4)]),(4,[(1,2,4)]),(24,[(1,1,2)]),(4,[(2,3,2)]),(29,[]),(26,[(1,0,2)]),(4,[(1,0,1)]),(9,[(2,1,0)]),(9,[(1,3,1)]),(1,[(3,2,3)]),(26,[(3,0,2)]),(4,[(3,0,1)]),(21,[(2,3,4)]),(21,[(1,3,4)]),(1,[(1,2,4)]),(1,[(3,2,4)]),(1,[(3,1,2),(3,5,4)]),(1,[(1,2,0)]),(1,[(3,1,2)]),(1,[(3,1,2),(3,3,4)]),(1,[(1,1,3)]),(1,[(1,1,0)]),(1,[(1,1,0),(1,2,4)]),(1,[(1,1,0),(2,2,4)]),(4,[(1,0,4)]),(1,[(1,1,4)]),(4,[(1,0,4),(2,1,2)]),(26,[(1,0,1)]),(26,[(1,0,1),(1,2,1)]),(26,[(1,0,1),(2,2,1)]),(26,[(1,0,1),(0,2,5)]),(26,[(1,0,1),(1,2,5)]),(26,[(1,0,1),(2,2,5)]),(26,[(1,0,1),(3,2,5)]),(1,[(1,1,4),(3,3,4)]),(4,[(1,0,4),(3,2,5)]),(1,[(3,1,4),(3,5,2)]),(9,[(1,0,4)]),(30,[]),(26,[(1,4,2)]),(26,[(1,4,3)]),(26,[(2,4,3)]),(26,[(1,4,1)]),(1,[(3,1,4)]),(26,[(1,2,3)]),(26,[(2,2,3)]),(26,[(1,2,1)]),(26,[(2,2,1)]),(1,[(3,1,4),(2,2,4)]),(26,[(1,3,1)]),(9,[(1,3,1),(2,1,4)]),(9,[(1,3,1),(2,5,4)]),(29,[(1,0,2)]),(1,[(0,1,2)]),(1,[(1,2,4),(3,0,5)]),(1,[(2,2,3)]),(9,[(1,1,2),(3,3,5)]),(1,[(2,1,2)]),(21,[(2,2,4)]),(4,[(2,1,2),(1,5,4)]),(4,[(2,1,2),(1,1,4)]),(9,[(2,1,0),(1,5,4)]),(1,[(2,2,0),(1,5,4)]),(9,[(2,1,0),(0,1,4)]),(1,[(2,2,0)]),(9,[(2,1,0),(2,1,4)]),(1,[(0,2,4),(1,1,5)]),(21,[(2,1,0)]),(1,[(1,3,0)]),(1,[(1,3,4)]),(26,[(1,2,1),(3,0,5)]),(9,[(1,1,4),(3,2,5)]),(4,[(1,1,4),(3,2,5)]),(1,[(1,2,4),(1,0,4)]),(1,[(2,2,4),(1,5,0)]),(1,[(2,2,4),(3,3,4)]),(1,[(2,2,4),(1,0,4)]),(9,[(3,1,4),(1,5,3)]),(1,[(3,3,4),(1,5,1)]),(1,[(3,3,4),(3,5,2)]),(9,[(1,0,4),(0,1,5)]),(9,[]),(24,[]),(1,[]),(4,[]),(26,[(3,0,1)]),(27,[]),(1,[(3,3,4)])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[1,4,5,12,14,17,19,20,21,22,23,25,27,28,29,30,31,32,33,48,49,51,53,55,57,59,61,63],[0,2,3,6,7,8,9,10,11,13,15,16,18,24,26,34,35,36,37,38,39,40,41,42,43,44,45,46,47,50,52,54,56,58,60,62])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[0,7,9,6,10,19,59,4,103,109,71,82,60,88,85,34],[68,56,25,227,243,58,80,62,127,41,81,326,36,104,95,96],[22,211,32,26,148,200,228,362,238,381,90,324,12,309,86,374],[473,373,210,151,70,63,120,101,338,359,384,83,251,372,143,469],[391,116,363,203,94,325,192,77,193,213,371,468,14,125,18,61],[319,27,40,376,106,380,400,5,102,411,152,123,76,401,122,126],[190,209,30,79,180,315,316,145,327,78,313,361,382,386,194,197],[255,249,349,370,495,24,178,189,254,301,334,479,8,494,43,529],[91,108,388,482,485,530,540,288,475,31,536,154,322,412,498,525],[533,538,542,660,667,668,674,696,722,800,171,198,223,250,285,321],[1664,389,478,481,491,534,543,571,601,669,686,716,781,806,848,850],[861,181,202,221,231,378,395,477,483,486,487,489,493,503,522,535],[539,546,548,574,587,590,622,659,665,666,671,672,679,680,691,694],[698,699,712,717,718,721,727,728,811,812,813,817,830,849,899,911],[980,385,387,425,492,496,497,499,501,502,528,480,84,541,565,568],[569,570,572,597,632,642,645,653,658,662,675,676,693,695,713,720],[776,778,779,810,815,816,826,834,842,860,893]]
def rd3:=mD WD WP 10 18 [0xf3af8b1b03bbbdc953]
def rx3:=t16 rd3
def rd4_0:=mD WD WP 315 52 [0xf40bbb4753f63bbb4c18bbb4c17db3bbf29b4c173dc17db63f29dc178f3ab50f488f8b1c95b03f3a01f488d57b958bdb6d54c9b1bdb6bb1b7ba0c95f0c3ba0fd,0x205753bafd2060b1f0f1c95b03d5c87b1bdb6d5f204b1bdb6c0d5b9b1c0bdb7baf000f2053bafb6c008bafd207028d5b9c95b03bdb6f1ed5b9b1f1ebdb7f5abd,0x4b1f3af8c148f3af8c1b98fd1541c958fd155b6baf1efb605301fd2fa5b03bafd2fb0253f14c817b03fd208f0d176301c9fd2098f3af8b018f30b8bd78f4edc1,0xb1f44176f493f41f441763fd20adcb7bb1d2c9530bdc95b33bbbdb4753abb0c9801c9db63bd17b1bd17dbb33bbbdc8753af4417f49301fd19edb63f4417f49b3,0x3fd20b01c963bd2bcdbb33bbbd2b953bbbdf01480c9fd0ea6cb3]
def rd4_1:=mD WD WP 10 20 [0x1fd2fcc963fd2fd01b1]
def rd4:=(rd4_0++rd4_1)
def rx4:=t16 rd4
def rd5_0:=mD WD WP 360 83 [0xa0175fd1563fd2fefd20c02163defd2ff2149f4007b959f4004c98f400b475b33f630c1b9563f0207b1f630b4c15b33f0204c9563f020b475b33f0fb4c17563b,0xbb6bbb4c1753f02dc17563f020c8b1f02f0f1b1f02bbb7bbf64c1b1bbdc1b1bb1c17db9bbf291c179f400f204590f20c1b980f20c1c98f020f2048c0f400b98f,0x2c0b7f5af40048f400b9c98f1ef400b98f40bb2b4453f4fc1c9563f020b9b7f850c1b1f02f1e0b98bb2b4c14db3bbf292b4c143dc214db63f29dc2149f28075,0x6f0e30fd20db7047f9e59047fd30056307b956f0e3f8d0475630f42756f0e30c8b70f204b1c00b9b1c0f8d0456304c956f0e30b9b7f1e0b9b1ba0bf75b33ba0b,0xf45d33bad80bf453ba0f31b1bad80179ba01f058bab8075d33baf08b80753ba07f185b33ba04f185d33]
def rd5_1:=mD WD WP 376 91 [0xba0f427563bad4075b33baf1bb7ba02f05bc53b507f48563b50f5b75b33b50f48c9563d8b50b4753b8f8e07563b50b4f05753fd157b507563b80fd19fb1b8fd1,0x580b1b8b5f45b1b507f9e5b33b50c95c363b50c956b33fd1580b44753b5f45b7b504fb7c963f3ab5048f3ab502b99b50c95f9f9b50b9fb7c99f3ab50b98bb17d,0xb6f0c3bbf29178dc175ca63b8bdb7bd175cab33bec8175b03af280b1fd15901b1017f48801f7c75b33fb801b101fd15a75b03f5a0148a02fd1a08ba02f488baf,0xd20e02453014c95b03f8b21f48801f48c98bb175b0c73d80cc17530fd125175b03f65d8018c6bb1780fd126b70cc1f05753bb175b0d33f25bb175b03f1c175b0,0xb33f2bf1c214b03dc17569b8d5b7b8bdb7ab8bd759f79175b0b33017fd20f59fd210017807b95b0cb3a07b95b03]
def rd5_2:=mD WD WP 391 85 [0xd5b4475b0304c95b0cb3bdb4475b03a04c98af2604753bbb4175b0301c95b0b3301b9c95b03f6301b9807b95b0f0a3ba07b95b0304c95b0f0a3f660475b03ba0,0x4c98baf2604753ba0b475f0c3f0fb4175b0301c95c3901c95b0f0c3d5175b0b330c875b0cb3bd175b0b33abb175b03a0c8b1f09bd1b1adcb7a07fa08a0cc75f0,0xc3a0fb975b03af0f1b1a0fbab1fd1270475630c875b0f0a3fd15b015b0b33ba0fb97563baf21075b33ba0c875b03bb17db69bbf29178f08bb1759bb17dbb0b33,0xbbf29178bbc8175b03f09bbb70c81c98fd1a10c818fbb175b0b33dcb6d8f1c175b03f2bf1c1479d8017f869f2bd801790f2045b0cb3a0f2045b03c00b95b0cb3,0xac00b95b03c0d5b448c0bdb7ac0f26045301f20b95b030f2045b0f0a3ba0f2045b0301f20c98f0001f208]
def rd5_3:=mD WD WP 389 128 [0xc00b95b0f0a3bac00b95b03c0f66048bac0f260453bac0f000b49ac0f000cc9c0fd12704563d801f055b03ba02b95f3b3fd2070215b03f4a021b99bafd211024,0x53baf1902b49af1902cc9baf1502b99bafd3010249ba02b95b03ba04fd0ee8bafd30202453bb21b95b03f1e0b702b95b0f0a3024fd3035b03ba024fd30453bd2,0x4fa1563abd24fa153d524b95b03bdb60b9c95b0cb3a0b9c95b03f1e0b95b0cb3af1e0b95b03d52b1bdb6f020b602b95f0e9f26d52459baf2602453f26bd245b0,0x3bd2f01b1bdb7af5a0b7f5a01b980f01b95b0f0a3ba0f01b95b03f3c0f015b0f0a3baf3c0f015b03baf260f01453f660f0145b0301f67b98f360b95b0f0a3baf,0x360b95b03baf36f260453f36f66045b03baf2602b953f6602b95b03f8c14c98f5a01b1014fb7c99f3a0148ba02b95f0c3baf0002b953bafb60249f0f21b95b03]
def rd5_4:=mD WD WP 371 2 [0xf8c21b95b03f3a021b99f8c1b9c9590b9c95b0f0a3ba0b9c95b0301c95f9f9f8501c95901b9fb7c99f3a01b98f1e0b95b0f0a3baf1e0b95b03f1e01fd2128f1e,0xfb6018babd2b98bafb602b953fd15421b95b03fd155b60fd213b701b9fd3058fd30602b9802fd128b1f3cf66028baf3cf260253fd307f66045b03fd308b6fd30,0x9f66028fd214b6baf26bd2453ba02fd30a8ba024fd2059bafd2060249d52c845b03bdb6afd214028f5002c88fbcfd15b01802f6d5b0f0a3bafd30b02453baf00,0x2c89ba02f6d5b03bafd30c02453fbb2c845b0301fd129b980c81f678fd12a01b9801f6dfd2158be0c8f52753dd017f33b33ddf140179bedd0c8753d8dd018dd,0x1f058f1bdd075b330f8f17f3363a01f347f333f140f8f1763af1401f3473be0c817f333af14147b03f1417b0b33bef140c8173ac0f1414b03af142cc8f142c8,24]
def rd5_5:=mD WD WP 360 97 [0xbe0fd1251753be0fd126b1bef90f0d1763f30beb7f41bef0d1753ab6ab8fd12b08be0c875cb3abe0c8753afd216018abedcb1be0c81c99fd1a1be0c819fd208f,0xd21463be0c81f6753f280bd75630bdbf75b330bdbf45d33abb0bf753fd2170175630fd218b701fd15c75b33f8b017563bb01f5b753f53bb018f280bd45c73d8,0xbdbf453a0fd1a05c73021f48fd20963f8b01c959f3a01f489b80bd75c73d801d27530f4bb418d80bdb1a0f4bb1f650f4b15630fd219f4b179fd21a0b7f43f07,0x1759ab80f07753bbf0717563f43017fd21b9f430fd21c179f430b41753af430b101d2f0580bd1b1fd21d017563b8c60bd753f30fac01763f44dc2b1f4eb6fd21,0xe017590fd21fb70fbd17db9fbe0b7af30b8079b8bdf0d759f30fd15d0179f410f90b1f300fd15eb1f41f300b1f300b4b1]
def rd5_6:=mD WD WP 376 80 [0xaf3001763f41dc1759f410fd220b1f1cf0d1b10fd30db70fd30eb7fd2210b7afd15f01753f440dc1763f4eb6f44b7dc175fd2228f4edc1759f4edc179dc1756f,0x493dc1756df3ab80fd109753af37b80763b8f6e0bd8f37b8b7b80bd75d33f08b80bd753ab8f1c08afd223b8b1ab80f4580bd7f185b330bd4f185d33a07fd1a25,0xb33a04fd1a25d33abb07f1853fd30f017563bb017f9e53fd160bb0179017fd2245b3301d2c98f6301d28bbb41d2753f0f1d27563bbb6bb1d275b330bd7b95630,0xbd4c980bdb475b33a0c98abb0b4753d507b9563bb0b41c953f63bb0b419d504c9563f0f01b10b417db9bb01c9590b417dbb33bb0b417db3bbf290b4173d50c87,0x563017db6cb30bdc87563f09f370179af37017b33abbbd1753f7df6e01763f37f7db7f6e0bd17b33]
def rd5_7:=mD WD WP 359 61 [0xf370bd17b330bdf427563d40bd75b33f0fbd17563bbb6bbbd175b330bdc8b1f1b0bdb1af4e01763dc175f549af44dc179af4eb7adc175f493af6f075b33a017d,0xb63a017dbb33abb0c8753abb017db3abbf290173af27f1b0753f0ff3817563bbb6d4017db90c8b7017db6f683f09017db63f1bb6bbfd1611759bbf45b7f7e017,0xdb9f7ef29017901fd12c7db9fd12d01b1f64b6f64f290179017fd162db9fd1a30178f44dc176b33f4eb6dc175f499f27dc17563f1cf4bb70f4b17f869f2b0f4b,0x179f43f4517590bdf204801fd225c98fd20b01f2049d50f20459c00bdb98c0d50b10bd2b95c730bdf0148fd310024563fd3110f072453f0b0bd25b33bbbd2bc8,0xbd2b98a0fd3128afd31302b1a02bcdb9abb02b953021b9db63f30b8bd249]
def rd5_8:=mD WD WP 257 41 [0xf442146f493f41f4421463fd20adcb7bb1d2f0145301d2f675b33bb21d2b953f5a0bd4563abb0f014530bdf0145b33bb0b41f67530bdb9c9563f1e0bdb98bbbd,0x2b4453fd22601c956301c95fd0ea9021c980b702b9fd0ea6cb3f3af4f021630fd3141c959f4f0c956cb3f4f01fb7c963f3af4f018f3af8c01b99d50b9c959fd1,0x5401b10fd155b7f85f3a01c99f1ed50b959bad502b953fd3150f23249bd214db63bd214dbb33bbbd2c8453af44214f493021fa2db63bb01fd19e59fd3160248f,0x44214f49b33f1bf44dc2463f4ef1bb7fd31702459]
def rd5:=(((rd5_0++rd5_1)++(rd5_2++rd5_3))++((rd5_4++rd5_5)++(rd5_6++(rd5_7++rd5_8))))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 403 18 [0xfd3181756301756fd1563af58017563deb8017b2ade0148de0176b33017fd227563f19017801fd228b1fd31902149af91b6f190215b2a02145fd1563fd20c02,0x1463f1902fa319ade02149def1508def190219fd1a401456fbf302b4145b2a02b1fd16302156b2fd163021563021fd22948de021b9902145fd22ab2fd22b0214,0x5b2fd31ade0214b2de0fd1a51fd31b9de02fd1a51fd22cb2de028de02146fd31c3fd31dde021463defd1a40146fbf3defd1a401463de02b414fbf3ade028de02,0xfd31e1463defd1630216fbf3defd16302163fd31fde02149ade0214fd22d3de021fd229463de021b9b2de0214fd22a9defd3200214b2defd22bb7f19f15015b2,0xf4af150149f1902b4153af19021563af4a0214b2af1902153f19021fd16463f4af190219f65f190159fd22e02b101fd22f78f02b802b1f02b808f400b44b10b4,0xc17b990b70b4c14c98]
def rd6_1:=mD WD WP 365 83 [0xf630b4c14563f020b44790b4c175c3b20b4c1756b330b4c175b201756fd2303fbc017563f390176b33017fd23156301fc075b33fbcf02017563f020175c3b2f0,0x201756b33f020175b2f0f1c17563bbb60c8b701fd232b10b4f20c1480b7c0f400b4b1c00b4c1b99c00b1f02c00b448f0202b445c73f40b6f3c02b4c19f02024f,0x7f53f4002f014563f3c02c1f019f400f01490c1f01b98f3c0c1f018f5a0b4c1480b4c14f679f360c1b99f40024b1f40028f4002b445b330b4c1b9c9563f1e0b4,0xc1b990c14c99f02024b98f4f2c180c1b9c98f1e0c1b98f0202b1f8502c1b1f0202b445b33f0f2b4c14563bbb6bb2b4c1453fd321014563fd233b6fd2340218f3,0x9fd2330149f39fd2340219f02dc21459f0202c88f02f0f218f02bbb7bbf642c18bbdc218bb21c14dbb2]
def rd6_2:=mD WD WP 402 94 [0xbbf2921c146302c1f6d5b2f8e02148fd32202f128b50f70b1b502fd3238c001f6256f0e3b802b1c0d4b50f62563b502f42801756fd2353fd16502145f0e3fd16,0x50f4c21453b502b95f9d63021b101fa275b2c001fa2801fa2fd19e8fd32401fa28fc10175b33fd325014563b8b50756f0e3fc2b5017563b502b956f0e30bf478,0xbf45c490bf456f0ec73f2802456f0e302fd326b1b80278b801b1b80b1047f18b10b4478d40b70175c3901756f0eb33fc201756f0e3fc2017563c00b4456f0e3,0xc0d40b1f0b02b102bc5c3902bc56f0eb33024fd20d56f0e3021b98f8d02145b2024b956b202b1f8d024b1f8d02456302f70456f0e3024f42802c848c001fd12e,0x563ba0bf478ba0bf45c4b2ba0bf456c73ba0bf45b2ba02bf45b33bace02bf453ba01475c73bac6014753ba02175b33]
def rd6_3:=mD WD WP 439 4 [0xba02145d33baf08021453bab807563ba047f188bad40479ba0175c3b2ba01756b33ba0175b2ba01475d33baf08014753bac0d404563bac60145c43bac60145c7,0x3bad4028ba024bc9bafc30249bad8021453fd1a60214563c6fd1a6021453ba0214f05b2bac6024bcb2ba02bc5c363ba02bc56b33ba02bc5b2ba02b9563ba02f7,0x48ba024f429bad40245b33bace0215c33bace0215b33baf25021453baf1b0245b33ba02f311453b50fd236bf4563b501fd12f79b502fd12fbc9b8b50f4c7901,0xfd12f8f28b50b1b50f5b4b1b50bf756b33b50bf456d33f28b50456c73d8b50bf4563b5024f489b5028b502f5b45b33fd10e02bf4563b50f31b1b8b50756c73b5,0xb4475b2d8b5017563f8e0148b501f058b8c6b508c6b50b44753b5027b9563b502b475b33b502b445d33b50f7047563b502f428b5024fd16690fd19f2149fd15,32951]
def rd6_4:=mD WD WP 407 123 [0xb5f45214563b8b507f9b9b501756f473b8b5f0d7563b8b50756f473b8b50f7f7563b8b50756d33f08b8b507563b507f185c3b2b507f1856b33b504f1856d33b5,0x47f9e563b507b99b50b475c39b50b4756b33b50b475b2b50b4475d33f08b50b44753b50f427563b5047fd1668d4b5075c3b2d4b50756b33f7e01b10fd130b7b,0x50c8b1b50c87563f1bb50756b330fd19f147563fd1580b7b5f45b7b50f2049c0b50b98f8e0145c49b502b98f8e01456c73b5024fc45b2b5024fd237563b502b9,0x56c73fd167b5024563fd167b50245c73d8b502b4453fd3270214563f8e024bc9b8f8e02490fd328218b502f05bc9b502b44f0553f0bb50256b33f7e02bc80fd1,0x30b7b502b98b502b9563b5024fd0ee8b50b1b5024fd3298b5d2f0149b52d2b98ba0f0148b50f01b98f3cb50f018f36b50b98b5024c98b50b1b502b95c39]
def rd6_5:=mD WD WP 396 78 [0xb502b9c9563b50b1f1eb50b98b502b95f9f9f25b502b4453b502f318fd157b5024563fd238b6fd10e0215c3b2fd10e02156b33b502f6d563fd1a70178fd1a8b6,0x1fd131b1f791f03b1017fa480b4175f0c3fd168017563a0175fd1249a01756f0c3a0175b201fd1697563bb1756f0c30fba17563f1c1f03b1f45b601f03c98bb,0x214db6f0c3bbf292149a0bf45cac730175ca6f473f090175ca63b8075ca6cb3ab8075ca63017b980b4175cab33f5c0175ca63bd14b1a0175cab3301f4275ca63,0xc81b101f2048c001b98c0bd148bd2145cac73a02bc5cab33dc2145ca63b8bd2b1014c9801b9b1f1e01b9802fd132456cb3bd2145cab33abe1475b03be175b0b,0x33ac0be145b03abe2cc8be2c818a0bf479f2801756b201f5b475b2f5301b101f7c47563fb801b1]
def rd6_6:=mD WD WP 444 127 [0x1bf75b0b3301bf45b0d33a0bf45c4b0301f7c45c463a0bf45b0c7301f7c456b2f2c1bf45b0b2ba0b7f2801b101f7cb1d801bf45b03a02fd1a98af28028a02f7,0xc802bf45f0eb2ba02f5b45b2fd15902180214f4890218fd20e021480214fd2399021f7c45b33ce021f7c45302145fd16ab03fb802145b33fb8ce021453021fd1,0x5a45b030f311bf802f80b1021fd23a80175b0c7b33d801756b03b80175b0c730cc1475b20175b0c7f0c3d80175b0c73d80175b03f650145b0c7301f05756b03c,0x60175b0b33c60145b0d33c601f0575b03b6b8c601b1c60cc14753c60175b0f0c30175b0f3bb33f1901756b0301fd133b1f150175b0b33f150145b0d3301fd133,0x7563f0902175b03021756f493ab80275b030217b9902cc175b3302cc145d33f0802cc1453bb21756b03bb2175b0b330175b0b3d33f250175b0b3302c8175b03]
def rd6_7:=mD WD WP 456 124 [0xf650215b0b33f1c21456b03f1c2145b0d33f250b7d802180214f869f2b02149f1902156b0301756f47b2f0901756b2f090175b201756b0f49301756b2fd23b01,0x756b03b80b4175b2b80756b0cb3ab80175b03ab80756b2ab8075b2b80756b0f0a3bab80756b03b80175b0d33f08b80175b03f7914756b2a047f185b2017f185b,0xb33014f185b0d330147f9e5b03fd160014790147fd20f563fd21001479017b956b030b4475b0cb3a0b4475b030b4175b0b330b417b95b030b70b414c98f630b,0x4149f260b4147530b4475b0f0a3ba0b4475b030b4175c3b20b4175b0f0c3d514756b030cc4756cb30175b0cbb33f5c01756b03bd14b1a0175b0b33abd1475b03,0xf09a018a0cc48af210b1a0175c3b2a0175b0f0c301f42756b03d40175b0b33017fa056b030cc4756f0a30cc175b0b330cc1756f0c3017fa05630cc175c39]
def rd6_8:=mD WD WP 436 127 [0xcc1756b330cc175b20cc1475d33f080cc147530175b0f0ab33f5001756b03fd15b0148baf21047563ba0175b0b33ba01756f0c301fb9756b03f210175b0b33f,0xf1756b030175c3b0d33f080175c3b03bb1756b0b33bb1756b030c8b6f080175b0b33bbb70c8b60c8175b030175b0b3f683f090175b0b33f1bb60175b0b3fd13,0x43f650175b0b33bb1756b0f0c30fba1756b030175b0f0cd33f080175b0f0c3f1c14756b03f080145b0d33f1c1478d801b1f6501480147f869f2b01479f0801f0,0x575b0301f20456b2c001b98c00b445b0cb3ac00b445b030b41f2080b7c00b41b98c00b1c0f260b41453c00b445b0f0a3bac00b445b03c0f000b419c0f000b415,0x3c0d51456b03c00cc456cb3c0bd1456b03ac0f0001563ac0bd145b03ac00cc8ac0f2108ac0f00019ac0f000153c00cc456f0a3c0f000cc1563014fd32a56b03]
def rd6_9:=mD WD WP 436 48 [0xc0f500156b03c001fd12e8bac0f2104563bac0f00019c60cc145c43021b95c4b03f15f2c1456b2af2c2145b2014f055b0c73c60cc145b2d8c60145b03021b95b,0xc73d52148f870b7bd2b702fd32b145b2bb2145b0b2f250b7d80215b0b33f15f2c145b0c73014fd1338f150cc145b2baf150b1d8f150145b030214f925c73fd1,0x6b021490214fd23c5b03fd23d02149d802cc1453f710145b0c73f500218fd16c02145b03baf210245c73fd23e2145b0b202fd32c145b2fd1aa0145b0b2f00d80,0x215b03f1c2145b0c73f08d80145b0302fd125b1c6d52b1c6bbb701fc545b0c73c602ccfc5453014f055b0d33021f05bc5b0302fd12614902cc14f0553f00021f,0x55b030fd23f2149c60214f9253fd16bc60214b202fd32d145b03c6f710b1f50c60219fd1a602149baf21c602453f2c21fd1ab56b03f4af2c2149f19f1501590,0x21b95b0f3b3fd21102145b03ba02b445f3b3f1902b415b03]
def rd6_10:=mD WD WP 429 9 [0xf4a02b414b03a02cc45f3b3af190215b03af4a0214b2f1902cc1563f4a02cc14b2baf190215b2baf4a0214b2f190215b0b33cef190215b03f19021fd1646b2f4,0xaf190219f65f190159f4af150149f15021b95b2baf1502b4453af1502cc9f150f31145b03af0b028f0b0215b0b33a02bc8f09a02bc5b03a024fd16d9a02bc5c3,0xb2a024f925b2ba02bc5b0b33ba024fc45b03021f925c363021f9256b33bb21bc5b0b202c8b1021f928021b98021b95b030214fd0ee80b702fd240148fc60245b,0xf0a3bafc60245b03dc21456b2f09f000215b2afd2410249fd24201456b2f0002156f493fd242014563a024fa15b03ba024fa1563ab6a024fa153b8d52456b03,0xb8bdb7ab8bd245b2ab802f699ab8f00029ab8f000253bab8f0002563fd13521456b03fd2430b7fd2440218fd243014563fd2440218c2021b95b03014c956b202,20289621171]
def rd6_11:=mD WD WP 398 82 [0xa024b95b0301b9c956b2f1e01b9802b95b0cb3a021b95b03a02802b956b0f0a3ba02b956b03d52b445b2f260245b0cb3ba02b445b03bdb7af2602b1af2602453,0xf6602456b03f0202b445b202b445f0eb2baf26024563bb2b4145b03a02f018021f01b99f3c021f019a01f0149a0b101f014b9801f018f3c01f018f2601f01480,0xb4f0145b0f0a3ba0b4f0145b03f5a0b4180b414f679af360149f36014b99f36018f36f260148f360b445b0f0a3baf360b445b030b41b9c99f1e0b41b99f2602b,0x102b4b95b0f0a3ba02b4b95b030214c99014b980148f1e014b98fd1ac02149024b95b0f0a3ba024b95b03021b95c3b2021b95b0f0c3f00021b95b03021b9c990,0xb7f1e01b98fd1ac02b702c8b102b95b0f0a3ba021b95b03ba028021b95f9f9f85021b95b2021fd2128]
def rd6_12:=mD WD WP 442 23 [0xfb6021b95b03021b95b0f553f56021b95b03f3c02b45b0f0a3baf3c02b45b03baf2602b4453f260245b0f0a3f6602b445b03f66028baf26021453babd2b445b0,0x3baf26028baf2602453ba02b445f0c3baf0002b4453f0f2b4145b0302fd1adb4802fd128b1d52cc456b2d52145b0b33ced52145b03d52145b0df3f8d02456b03,0xa02cc45b2f8d02cc456302c845b0cb3f5c0215b0b33bd2cc456b03bd2145b0b33021f698abb2145b03a02c88f09bd218abd2cc80214fd2459fd32e02149021f6,0x95c3b2adc2145b2afd246b7a024fa09a02cc45f0c3af0002cc453af660245b03a02fd1ae8a024fb99af210245f553af56f2102453af0f2145b03a02fba8a02fd,0x1328d40245f0eb202ccb1021fa05b0b33fd12702456b03f0202cc45b2fd12702cc4563fd127028f0202ccb1f0002cc15b3302f80cc45b03ce02cc15c33ce02cc,0x15b33f2502cc145302f31b1]
def rd6_13:=mD WD WP 453 74 [0xce02ccfc7453014fd32f56b03fd16cf710145b2f710145b0b33cef710145b03f710145b0df3f7101456f553f56f7101456302c845b0f0a3f500215b0b33cef50,0x215b03fd330f500156b2fd15bb6fbcf500215b2f500215b0df3f5002156f553f56f5002156302f9345b0f0a302fd132456b2bd2145f0eb03021fd12e5b0b33f,0x210245f0eb03ba02fd1ae4563ba024fb99baf210245b33bacef2102453baf210245df3ba02c845b03baf000215b33ba02f9345b03f2102f808f2102fd1284563,0xf00f0f2156b03cebb215b0b33bb214db6b03bbf292149f00bb215902f3115b0b33bb214db9bbf292149bb2145b0d33f25bb2145b03bb2c8b1f09bb2b1f00bb21,0x5b0b33f1c214802c845b0f6830c81fd12945b03fd12a0c818f0002c819fbb2145b0b33dcb602fd1af18021fc78021f6d5b03a02f5d14f333af1402f5d143a0f5,0xdbf453fd24701756301f5247f339c001f5249f1401f5247b2c0f1401f524b2be01f5275b33]
def rd6_14:=mD WD WP 455 8 [0xbe02c8f52453dd01f347563dd0147f33b2c0dd0149dd0214f33c73dd0214f33b33ddf14014763c0ddf14014b2ddf140214c73ddf140214b33bedd0175b2bedd0,0x2c8453dd0bf45c73dd01478c6dd014753dd02175b33dd02145d33b8dd07563dd0175c39dd01756b33dd0175b2dd01475d33f08dd014753d8dd0214b2dd0214f0,0x5b2dd02bc5b33f25dd021453f1bdd0245b33dd02f31145301f347f336302f8f148a0214f34f333f1401f34763f1402f8f149af140214f343be0f8f17563abe01,0xf347530f8f175630b41f34753a01f347563a01f34753a02f34bc9abe0147f333be017f33b33ac0be014f333be02c88f141476b03abef1401473bef14017b33ac,0xbef140143af14214b03f14214b0b33bef1402c8143d8be01753be01f058be02c818fd248017563bef0db7f09be01753ab8b6ab8be09be017b99be0175cbb33a,3187766706]
def rd6_15:=mD WD WP 401 111 [0xafd12b014753f09abe019abe0175c33be0c817563be0c8175b33be0c81753f1bbe0175b33be01f20453c0be01b99ac0fd12b01490fd3312145c73be02fd12514,0x53be02fd1268bef90f0d21463f30beb7f41bef0d21453ab6ab8fd12b029be014c9b2be01b98f1ebe01b99be02c8b1be02c845cb3abe02c8453afd2160219abed,0xcb1be0c81fd1299fd12abe0c819014756fd16a3f1a01756b330fd332214563fd3330b7f1af23b70bdbf479af2808a0bf75b33a0bf45d330fd1981756301756fd,0x2493fd15901756301fd15c4b1017f48901f5b75b33f5301b1bb01bf756301fd15a8f2b01bf49af2c0bf45c730bdb1a0fd1a9b1af280b1ad80bf453af810bf45c,0x73f280bd245630bd2bf45b33a02fd1a0563abb02bf453a0f23b1a0f318fd21702145630fd218b7021fd15c45b33f8b0214563f8b021f489]
def rd6_16:=mD WD WP 394 70 [0x1f48c9563bb021f5b453fd3340214563f53bb021453f530f23b1af2c0147b20f0d1756c73ab8075b201d24b1d80b41753ad80175630bd1475c73ad801753bb0,0x1756c730f4bb7d80f4b17563b60fd125b70f071f05b10f071fd1318b80f07180f07b414753a0f07b10f071756b33c6f43017563f4301f058f430180fd126b70b,0x41f05753a01f057563a01f05753f2bc601463fd24a01759c60f0db7ab8c60753c601d248c60bd18c6bb017563fac0f0db10f90f0d217b2f300b7f4102175b20d,0xcb7b6b8d502b1b80bdb1021d275b33021d245d33f4f0217563bb02b41753f1c02b414b201fd24b75630fd16e21b10fd24c21490bd2175b330bd2145d33abb021,0x753af2b021463af1c021453a0f45b1fd157017563fd1b002b7fd24d02149bb01756d33]
def rd6_17:=mD WD WP 390 83 [0xf25bb017563bb0fbdb1fbebb0b1bb0217dbb2bbf290217b2f1c01756b33f2b0179f1c0214f8663f2bf1c0214b2f2bf2508f2bd80219f91b801790147fd33559a,0xf910147b2f910176b33017fd24e59fd1b10178f30b801763f41b801759ab80f0d8fd15d0f0d180f90f0d17b2f300b7f300b10fd15ef0d1758f410b7f410b10f0,0xdb4b7a0f0db10f0d1756d33f080f0d17563ab8075f8ab2fd16fb80175b20b4175f8ab2a0b7fd16f0175b2fd24fb701756fd2503ab8075f473fd15f017563c201,0x756f4730b4175b2a017569a0175b201756f47df30dc17563b6f0901756df3b801fd1097563ab80f7f753b801756f573b801d27563b8d508b80756cbdf3b80bd1,0x7563ab80bd8b6ab8075f549ab8075d33af08b80753ab80756df3b8f1c017563f2bb8017b2b80f451759]
def rd6_18:=mD WD WP 422 104 [0xfd1a7f79017563014756fd3363f790175c363f7901756b330bd47f18563a047fd1a29a07f185b33a04f185d33bb017f18563fd2510176b33017f9e59fd160017,0x8f2b014f18630147fd22459fd1700179f4601756b33f460175b20175fd25263fd170f460175901756f57b33fd17101756f573fd1710175630175fd1b26b3301d,0x27b956301d24c99f6301d2490b41d275b3301d27fa456301d275c3b201d2756b3301d275b201d2475d33f0801d247530bdb447563a07b99a04c98a0b475b3301,0xb9c9563f6301b98f4f017807b956cb30b41c95b33f630b418d50b44756304c956cb3f6f047563f0f0b41b101c95c3b2bb0b4175901c956b33bb0b41759bb0b41,0x753fd1b3b6f270b4175b33f1c0b4147530f45b7fd168d5017563d50175c3b2d501756b33f0f01756cb3fa5b6bbb60c8b1f2701b7]
def rd6_19:=mD WD WP 399 71 [0xfd16e17563f5c01756df30fd24c147563f090bd18af7d0b1af370147b2a0bd175b33f7d0bd17563f7d0b1f6e0bd1479f37b6d40bd475b20bd175c3b20bd1756,0xb330bd175b20bd1475d33f080bd14753a0dc17563ab7a0c8b1a0175fd2539f090175f54b2afd2540175b2a0175f54b33af6f047563a0f428ad4075b33af0f017,0x563a01756fa63afa5017563abbb7a0c8756b33af1b0b1a0175b3df3af27017563abb0175b33abb01753a0c875b33af1b0b1af2701b1af2b014763af1c014753a,0xfd223b7a0f45b10f381fd16975630f38175c3b20f381756b33fd1b0017563fd24d014b1d4f0f018d4bbb701756fd2553f1c0175c3630f45b70fd256175b20fd2,0x57b7f6401756b33bb017db9b6bbf290178bb0c817563bb01756f683f09bb017563f1bb6]
def rd6_20:=mD WD WP 365 84 [0xf08bb017563f7eb6bb01fd12c8fd12dbb018bbf64b7b6bb017fd1628fd1a3bb0179bb017dbb2b6bbf290178f270c8175901fd25880c81c98fd1a10c8180c8175,0x6df3fbb01756b33f2701756f6830dc1756b33b6f09f270175630fd1611756b33f27f1b0175630f451756b330fd136b70fd13617563d8f1c0b7f1c0147f86b2f2,0xbf1c0147b2fd1a8f1c0175b20f4b1756d33d8017f8663f2bd80179f2bf0801490f451f057590f451fd1318f08f43018017f6d901f20d248a0f20801f20b9801f,0x20fd225480f20456cb301f20c9563c001d2b98c00bdb449ac00b99c00b956cb3c0d50b44563c0f6f08af37c00149c0f6e0bd8f37c0b7c0d40bd45b2ac0f6f08f,0xd172c00f3819fd172c00801fd33748c001f6d8a0f07145c430fd259145c463f53f2c021453fd338b6ab6]
def rd6_21:=mD WD WP 418 27 [0xd801f055630bd24bc5c73a024fd16d90214fd25a9b80bd249a02b990bd2b44801d2f018021d2b99f3c021d29d8021d2453a0f0145c73fd16701f014530f4b2b4,0x18f81f87014563d40bd245c73af6f0b1af370214b2f6e0bdb1f37b60bd2fd13745b2fc30bd28d80bd21453a0f4bb1fd1b40f4b145630fd219f4b214b2fd21a0b,0x7fd25bf072145b20fc82fc58a0f0721453f43f072145630fc82fd1b58a0fc8f072453f710f07145630f072b4fd1b5453fd3390f0721563f020f0721453fd1b6f,0xd173024563afd1b60f072453fd1730f072b49f22f07214563a0f0724bc53f940f07214b2ab80f0729d5f072145630fc82456cb3bbf07214563f430fbdb1f4302,0x14fd21bb2f430fd21c214b2f4302b41453af43028f2b014f0563a02f05bc53021d24f0590bd218fd33a0214563fd21db6b8c60bd2453afd33b0219f0b0bd2456,0x3af0b025b330bd2bc8a02fd16d8]
def rd6_22:=mD WD WP 396 102 [0xabb02bc5b33a02b99af2702bc8021bcdb6b2bb021b9563f1e0b1fd33c02148af30b8024b2b8bdf0d245b2fac0f90214b2f30fac0b1f410f90b1f300fd15eb1f4,0x1f300b1f3002b48af30028f41dc2145b2f4102fd2208fd2210218afd15f021453f440dc21463f4eb6f44b7dc2145fd2229f4edc2145b2f4edc214b2dc21456f4,0x93dc21456df3ab8024fd10953a0218af37b802463b8f6e0bd8f37b8b7fd13502b41453afd135028ba0d2f014563f5a01d2801d2f0145b3301d24f67563f3601d,0x245b33021d2b9901d2b9c9563f1e01d2b99ba02b1bb2b41d2453fd33d021d2463f0f21d245b2bbb6bb21d245b33f25021d245302f31b1f5a01b9563af5a048bb,0xb41f01453a0f0145b3301f67b95630b41f675b33f36bb0b414530bd2f0145630bdb10bd24b980bd280bd2b445b33a0b9c9563]
def rd6_23:=mD WD WP 402 7 [0xaf1e0b9563abb02b4453bb02b41b9b2fd1b30280fd25c14563f4f0215c39d5024b95b2f0f021801fa4c99f85021fa48fd226021b990fd25cb1021b95fd0ea902,0x1b99f4f021c959f4f0b1f4f02b956cb3f4f0215f9f63f8c021b95b2f85021c99f3a021b99f3a021b9b2f8c01b9c9590b9c956cb301c95f9f63f8501c95901b9f,0xb7c99f3a01b9c959f3a01b9c9b2f1e0b956cb3d502b9563fd154021b10fd155b70fd213b1bad502b4453fd33ef6f02456302b414dbb202b414dbb33bb02b414d,0xb3bbf2902b41430f232b4fd1b7453fd1740f232b49d50214fd33f63d502cc45b2d502c88d5f23218fd21e0b70fd16e215c3b20214db6cb3f27f5c021563fa702,0x456cb3fd3400145630bd2c8b1f09f370214b2af370214b33abbbd21453fd175f6e021463f37fd175b7f7df6eb7f37f7db7f6e0bd214b33f37b60bd2f7045630b,220525609]
def rd6_24:=mD WD WP 414 19 [0xd40bd245b33f0fbd214563bbb6bbbd2145b33f250bd214530bd2c845b33f1b0bd280bd2f311453af8d024563baf6fb7fd25d0215c3b2af4e0214b2dc2145f54b,0x2af44dc214b2af4eb7adc2145f493af6f0245b33a0f23215c33a0fd25e14563a0214dbb2a0214dbb33abb02c8453abb0214db3abbf2902143af27f1b02453afd,0x3410219afa70f2329afd1b8b7fd22e0f3821563fd3420f38214b2f0ff382145b2bbb60fd21fb7d40214dbb2f1bf640245b202c814dbb20214db6f683f090214d,0xb63f1bb6ce021db6b33bbfd16121456302fbd14dbb2f2902fbd14b2fbe0214dbb2fbef290214b2bb021fa25b2f7e02fd12c49f7e0214dbb2f7ef290214b2021f,0xd12c4dbb2fd12df640245b2fd12d0214dbb2f64b6f64f290214b2fbb02c845b2fd34302801fd129b980c81f678fd12a01b98f1b0dc248f44dc2146b33f4eb6dc,0x2145f49b2f1bdc24563]
def rd6_25:=mD WD WP 62 121 [0xf27dc214563f1b02fd1368fd25ff23218fa702fc78f190f23219fa702fd1b749fd3440f2318f500f23219fd1b8fd174024901f6dfd2159fd34501f6d8]
def rd6:=((((rd6_0++(rd6_1++rd6_2))++(rd6_3++(rd6_4++rd6_5)))++((rd6_6++(rd6_7++rd6_8))++((rd6_9++rd6_10)++(rd6_11++rd6_12))))++(((rd6_13++(rd6_14++rd6_15))++(rd6_16++(rd6_17++rd6_18)))++((rd6_19++(rd6_20++rd6_21))++((rd6_22++rd6_23)++(rd6_24++rd6_25)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 439 123 [0xf580175630fa3cf1479de0b7de0b10fd26014759014756f3b3fd1760147563fd138b6b80cf18a0cf1480cf1756b33a0cf145c46302fa31f824c5de02b102fa31,0x4f4db2de02b1a0214f4d5b20214fd261f4dc5f9102149f910214b2021456fd1343fd1b10214563021456fd1563f58021bc563af5802149f58ce021b202fa3146,0xf3b3a02fa3cf1463a02145fd19bc5de02146f3b3defd138021463ade02cf8021456fbf3de02b414563de021456cb3ade0214563ded4b7de021fd3464c5de02fd,0x1a519de02146fbf3de0214fd22d63de0214bcb2deb80214b2de02b48de02146cb3ade021463ded4b7de02146b33dece0214630214fd2275b2f1902cf19f2c214,0x56f3b3f150b702b4145b2a021456b2a02145c5021fd1ab56b2f190214563f1902156f3b3f190215630214fd1646f3b3f4a02149f4a0214630214fd34759]
def rd7_1:=mD WD WP 409 98 [0xfd176021456cb3fd176a02145630214fd228b2afd138021453fd182021456302cf1b99fd2620214902fd263b1fbe02b102fd264b10214fd22f9fd15d02149021,0x456fd3483fd16c0214563f3d01479f3dc60149b802c17902b4c148f7b0219f0202148b80c190b4c14b1f7b018fd15d014b1f390147b201fc04759f0201b101c1,0x75c3b201c1756b33c00b4c14563f39c0014b2c001fc0459f02c001802b4c145c4b2f02021802b4c1456c7302b4c145c5f3902146b2021fc045b2f02021456b2f,0x202145c5021fd34945630fd34a218c602b4c1453f39c6021463f02c6021453fc602c1456302c14f7f9f02b8024902b4c1f0180b7f360b4c18f4002b4802b4c1,0x4b9902b4c1902c14802c18f3c02b4c18f0202b44902b4c145c3b202b4c1456b3302b4c145c5ce02b4c145302fd1fb14563]
def rd7_2:=mD WD WP 455 47 [0x21456fd2303fbc0214563f7bce0219021456fd2653f3902149f390214fd34b63f3902146b33f39ce021463021fd34c45b20214fd2319021fc045b3302fd34d1,0x4563fd16cf0202b10214fd34eb2fbcf0202149f0202145c3c5f02021456b33f0202145c5f02ce021453f0f21c14563bbb602c8b1021fd2328021fd34f802f93c,0x1802f121456f0e3b50f12147563b50f12145c4c5b50f121456c73b50214f9b563b5021456fd2663fd350b50214563b502f124bcb2d4b502f124b20214f6256f0,0xe3b502bf4f62563c0b5019b8b5028d4b50248b5021f625c3c5b5021f6256b33b5021456fd1b93fd351b50214563c001f62b2021f625c39021f6256b33021456f,0xd1b93fd3520214563021456fd2353fd1530217563fd1530b102145f9d6f0e30f4c2145f9d63b502b48d4b5028fd165b502145c502b4145f9dc5a02b1fd165021,0x45c5021456fd35330214fa25630218fc101478c0fc10149]
def rd7_3:=mD WD WP 462 114 [0xfc102145c73fc102145b330f4c21456f0e3b502bf8b501479c0b50149fd267b50214563b5024bc56f0e3b8b50249b50245dab2c2b50245b2b502b48b502b445c,0x5d4b502456b2fc2b5021456302bf456f0e30214780b7c0014802145c49021456f0ec73c6021456f0e3021456f0efd2663fd267021456f0e3024bc9b802148b80,0x28c2021b102b4b102b4145c502b4456b2a021b1a02145c5d402456b202145c39021456f0eb33ce021456f0e3021456f0efd1b93fc2021456f0e3fc2021456302,0x1456f0edf3021456f0efd3543fd355021456f0e30214fd12e563ba02bf49ba021479ba0b1bac00149ba02145c4b2ba021456c73ba02145c5bac60214563bac60,0x21453ba024bc563bab80249ba02b48bad4028ba02145c3b2ba021456b33ba02145c5bace0214563bace021453ba021456df3b502fd23614563]
def rd7_4:=mD WD WP 428 117 [0xb50214fd12f563b50f4c2bf4b2b50f4c147b2c0b50f4c14b2b50f4c24bcb2b8b50f4c24b2b50f4c245dac5c2b50f4c245c5b50f4c2b44530214fd12f5630f4c1,0x479c00f4c149a0f4c21453b50bf47563b50bf45c4b2b50bf456c73f28b5024563b502f5b8b502bf456b33ceb502bf4563b5014756c73c6b50147563b8b5029b5,0x2b448d4b5028b5021756b33b5021456d33f08b50214563b50147f9bb2b8b5017b2b8b508b5047f188b50b4479d4b50b1b50175c3b2b501756b33b5014756d33,0xf08b50147563c0b50b44b2c0d4b508c6b50145c4b2b502b48d4b5028b50fd2682145c5b6c6b501456c73b5024bc9b8b50249b502b48b502b445c5d4b502456b2,0xb502fd1378fc3b5028d8b50214563c6f8eb7b5b6b6c6fd173b6b50214f05b2c6b5024bcb2b8c6b5024b2c6b502b4453f0bb5024563b502bc5c3b2]
def rd7_5:=mD WD WP 431 124 [0xb502bc56b33b5024fc4563b5021456f473b50214f7f563b8b5f0d24b2fc6b50b1b8b502456f473b8b5024f7f563b6b5021456f573b5021b9563b52b4d249b50b,0x4f018f36b50b48b502b4b99b50248b5028f3cb502b48b502b445c3b2b502b4456b33b502b445c5ceb502b4453b502f704563b5024f429d4b50245c3b2d4b5024,0x56b33ceb50215c363f7e021456b33b50fd1302145630fd13021456b330fd130214563f25b50b7b502c8456b33b502c84563f1bb502456b33ceb50219cefd10e0,0x214563b5b6b6cefd174b6b502f318b50fd35628b502f93901bff0379fd1a70214901f03756c73c601f037563a02b7021756f0c301f037f185630b41f037901f0,0x3756cb3a01f037563d4b60175fd124b201756f0c301f03756d33f0801f037563fd1a8021490214fd1319021f03b990214fa4902b4145f0c3fd1680214563]
def rd7_6:=mD WD WP 473 128 [0x214fd357563a021f035c3b2a02145fd124c5a021456f0c3a02145c5afd2690214530214fd169563bb21456f0c3fd1aa021456302fbab1f0002156f0c302fd35,0x81456302fd359b101bf45ca6c73a02bf45ca63f530218b801790b414b101475ca6cb3a01475ca63d4b60175ca6b33c00b4145ca63c00145ca6cb3ac00145ca63,0xc0d4b702b4145cac73a02b1ac602145ca3a024bc5ca63021bc5ca6b33f9402145ca6302145ca6f473f0902145ca63b80245ca6cb3ab80245ca630214b9902180,0x2b4145cab33f8702145ca63f5cb6021456cbf553bd2145ca630214f698a02145cab33ace02145ca3a021456f55302f70145ca630214f42902c814902f80b102f,0xd132145c5be14756b03c0be148be2145b0c73abe2145b03be2cc1456b2babe2b1be2145b0b3301bf4756b0301bf45c4b201bf456b0c7301bf45b2a02bf456b03]
def rd7_7:=mD WD WP 489 122 [0xa02bf45b03ba02bf456b2f280218021f5b45c5f53021456b2f5302145c5021f7c456b2021f7c4563fb8021456b03fb80214563021bf45b0b33ce021bf45b0301,0x4756b0c7301475b2c6014756b03c601475c5014756b0f3b3f15014756b03f150147563b8021756b0302b41475c5a02b102cc147563021756b0b3302175b20217,0x56b0f0c3021456b0d3302145b2f0802145b03021456b0fd1343f65021456b03f650214563b801756b030147f1880b414790b41475c5014756b0cb3a014756b03,0xa01475c5d4014756b20ccb70cc147563014756b0f0a3ba014756b03f21b60175c3b201756b0b330175901756b0f0c3014756b0d3301475b2f08014756b03f080,0x1475c5014756b0fd1343014756c5f65014756b03f650147563c00b41456b03c00b4145c5c001456b0cb3ac001456b03ac00145c5c0d401456b2c00ccb1]
def rd7_8:=mD WD WP 463 10 [0xc00cc14563c001456b0f0a3bac001456b03c0f21b7c0f00019c0f0001563c60145c4b03f150145c46b2f150145c46302b4145c4b03a02b102cc145c463f2c214,0x56b03c60145b0c73f15014569f1501456c502b4145b0b202145b0c7cb3a02145b0c73d4b602cc1456c502145b0c7b33ce02145b0c73d8021456b03f2c2145b0c,0x73f150b70214bc8b80214902ccb102cc145c502145b0c7f0a3ba02145b0c73f21b602fd137b102145b0c7fd1773fc302145b0c7302145b0c7f0c3f0002145b0c,0x7302145b0c7d33d802145b0c73d802145b030214f0556b2c602145b0cb3ac602145b03c602cc14563c602145b0b33c6021fc545b03c60fd1ba219c60214f05b2,0xb6c60214bc9b8c60214b2c602cc8c602cc1453c602145b0f0a3bac602145b03f21b6c602145b0f0c3f00c602145b03f2c21456b0f3b3f150b702b4145b2a02b1,12013819589]
def rd7_9:=mD WD WP 504 71 [0xba021456f3b302145b0f3bb33ce02145b0f3b3021fd1ab56b2f19021456b03f1902156b0f3b3f1902156b030214fd1646b0f3b3f4a02149f4a02146b030214fd,0x13359f1502b4145c5af15028f1502cc14563baf15028f1502145b0b33cef1502145b030214fd133563f1502b41453af150214563af15021453f0b021456b03a0,0x24bc9a024bc5c5ba024bc56b2021bc5c3b2021bc56b0b33021bc5b20214fc45b03f94021456b2f9402145c50214f9256b20214f92563fd16b021456b03fd16b0,0x214563fc602145b03021456f47b2f09021456c5f0902145c5fd241021456b2021456b0f493021456c5fd23b021456b030214fa190214fa1563b802b4145b03b8,0x2456b0cb3ab802145b03ab802456c5ab80245c5b802456b0f0a3bab802456b03b8f000219b8f00021563f5121456b03f460b6f4602145c502145fd26a6b2021,0x45fd26a63fd1bb021456b03fd1bb0214563f3221456b03021456f57b2021456b0fd26b3]
def rd7_10:=mD WD WP 470 121 [0x21456fd26b302145fd26c6b0302145fd26c63c202b4145b03ac20280214b956c5021802b445b0cb3a02b4145b03a02b4902b4456b0f0a3ba02b4456b0302b41,0x45b0b3302b41f0145b030b7f360b41802b414b9902b419021480218f3c02b418f2602b4149f2602b4145302b445b0f0a3ba02b4145b03ba02b4902b4145c3b20,0x2b4145b0f0c3f0002b4145b03f0002b4145302b4145b0f553f5602b4145b03d521456c5f870b602cc456b0cb302cc456c502145b0cbb33ce02145b0cb3f5c021,0x456b0302145b0cbdf3f56021456cb3bd21456b030214f698a02cc49a02cc4563af2102456b03a02145b0b33ace02145b03af000214563a02145b0df3af560214,0x563abd2145b03a02fd178b1a0214f69b2b6f09a02149a02145f54c5fd1bca02145c5a02cc8a02cc9af21028a02145c3b2a02145b0f0c3af0002145b03]
def rd7_11:=mD WD WP 515 74 [0xaf00021453a02145b0f553af5602145b0302f701456c50214f429bad40249d402145b0b33ba02cc456b030214fa0902cc456b0f0a302cc456c502cc145b0b33c,0xe02cc145b0302cc1456f0c3f0002cc1456302cc145b0df302cc1456f553f5602cc145630214fa0b202cc145fd35ab202cc145c3c502cc1456b3302cc145c5ce0,0x2cc14563ce02cc145302cc1456df3f71021456b03f710b102145b0f0ab33ce02145b0f0a3f50021456b03f50021902145b0f0adf3021456f0af553f56021456f,0xa3fd35b02146b03babd214590214fd12e9ba02145f0ec5baf2102456c5baf21024563ba02145b0b33bace02145b03ba021456f0c3baf000214563ba02145b0d,0xf3ba021456f553baf56021456302fd1ae1456b030214fb99f2102145b0b33cef2102145b03f2102145b0df3f21021456f553f56f210214563f0f21456b03ce02,0x15c3b2f000215c36b2f000215c363bb21456b0b33bb21456b03f250b602c8b1ce0215b0b33]
def rd7_12:=mD WD WP 455 31 [0xf0002156b0b33f0002156c5bb2145b0b202145b0b3d33f2502145b0b33f2502145b0302c8145b0b3302c8145b0302145b0b3f683f0902145b0b33f1bb6f00021,0x902f311456b0302f80b1ce02f31145c5b6ce021fc78ce02f8019b6bb21456b0f0c3fd1aa021456b0302fbab1f0002156b0f0c302fd1af1456b0302fd1adb102f,0xd1af1456302fd1adb102f93145b0302fd1321456b202fd128b102fd12814563dd02f5db102f5d14f33c5f1402f5d14b2abe02f5d14530f5d1bf45630f5d14790,0x214fd1629fd2470214902f5db41453a02f5d14563a02f5d1453021f524f3363f14021f524b2be01f52475b2c0be01f524b2be021f5245c73be021f5245b33dd0,0x214f34563dd0214f33c5ddf140214b2bedd01475b2c0bedd014b2bedd02145c73bedd02145b330214fd35c563dd02bf49dd021479dd0b1c0dd0149dd02145c4b,0x2dd021456c73dd02145c5c6dd021453]
def rd7_13:=mD WD WP 487 22 [0xdd024bc563b8dd0249dd02145c3b2dd021456b33dd02145c5cedd0214530214f34f3363f140214f34b2be01f3475b2be02f8f149abe0214f3453021f3475630b,0x7fd35d02148021f34bc902f8f14902b414f3453a0214f34563a0214f3453be0147f3363c0be0149be0214f33c73abe0214f333be0214f33b33bef14014763c0b,0xef14014b2bef140214c73abef1402143bef140214b33fd35e0214563be01bf45c73abe02bf453f53be0219be01475c73c6be014753abe02b1be02175b33be021,0x45d330147fd162563fd1a301479b8be018be0b414753be014756cb3abe0147563abe014753be0175c363be01756b33be0175b2be01475d33f08be014753c0be0,0xb414b2c0be01456cb3ac0be014563ac0be01453abe02145c43be02145c7cb3abe02145c73d8be021453be0214f05b2fd35f0214563abe024bc53be021bc5b33f,0x94be021453fd2480214563]
def rd7_14:=mD WD WP 449 127 [0xbef0d214563f09be021453ab8b6ab8be02b2fd3600214563f46be021453fd3610214563be0214b953be0219be02145cbb33abe02145c5afd12b021453be0214f,0x69b2f09abe0214b2abe02145c33be02c814563f25be021453be02c8145b33be02c81453f1bbe02145b33be02f311453be02f808f1a0214fd11f563b6f1a02145,0x6fd16a3b6f1a0fd362214563f1a0147b2f1a0145c4b2f1a021456b33cef1a0214563a0bf47b2f2801801f5b4b1f5301b101bf75c3b201bf756b3301bf45f2e63,0x1bf456d33a0bf45c463f2801b101bf456fd1793f2c01bf456c73a0b1a0bf45b2f28014569d801bf4563f8101bf456c73f8101bf45630bd2b1a02fd1a98af280,0x28a02bf45b33ace02bf4530fd198214563021456fd2493fd1590214563021456fd3633021fd15c45630214f4890218021f5b45b330fd3642145630214fd2399]
def rd7_15:=mD WD WP 434 60 [0xf5302145b33f53ce021453bb021bf4563021fd15a90f2321bf80f31b102f80b1021fd23a8b80175c4b2a014b10175c46b33f2c0147563b801756c730b41475b2,0xa014756b2a01475c50175c36b201756c7b33d801756c73d8017563c60f0714b1b6c601f058b6c601456d33b8c6017563c60b414753ac60147563ac6014753c60,0x175c363c601756b33c60145f2e63b80f0d2175b2b6b80f75b1021756f473f090217563b802756cb3ab8027563021d2480217b9b202b4175b3302b4145d33d502,0x147563f870b1f5c0218fd26d021490bd21479a0fd178b1a02175c3c5a021756b33a02175c5a02145f2e63a021456d33a02145c5af080214530f3821475630f70,0xb1021f4280214fd1669bb021756b33bb021756301756b3d33f2501756b33]
def rd7_16:=mD WD WP 409 52 [0x2c817563f1c021456d33f1c0214563f2501456d33d802180214f869f2b02149f2b0214630f4521459b8017f4d9a014b1f58018017f4d5c3b2017f4d56b33014,0x7fd261f4d63f9101479f910147b20147fd24e59fd1b101479b80f0d18b6b80175f8a9b6fd26e01759b801756f473b6f09017563b801f7fb1c2b8018b80b4b1b8,0x756cb3ab8017563ab808b80175f2e9b801756d33f08b8017563b801756df3f790147563a047f189017f185c3b2017f1856b33014f185f2e63014f1856d33fd2,0x510147630147f9e59fd16001479fcc0180175da6b33f460147563014756f573c201756b330b41d2475630b7a0b4b10b417b990b70b414c98f630b41490b44756,0xcb30b4175c3630b41756b330b4175b20b41475d33f080b414753]
def rd7_17:=mD WD WP 434 69 [0xd501475630175c36cb301756cbb33f5c017563fd26d014b1014756cbdf3a0bd147563b6f09a018a0147fd2459a01475f54c5ad40475c5a0175c3b2a01756b33a,0x175b2a01475f2e63a014756d33a01475c5af080147563af08014753a014756df30f3814756301f4280147fd1668d40175c3b2d401756b33f0f0175630fd143b,0x70175c36d33f080175c36301756fa63fa501756301756b3f0c3bb01756b33bb0175630c81756b330c81756301756b3f683f0901756b33f1bb60175f2e9f08017,0x5901756b3df301756b3fa63f2701756b33f27017563f080145f2e9f1c014756d33f1c0147563d801756d33f0801480147f869f2b01479f2b014763f080f45147,0x59b6f0801f0580f93148f46c00149c001456f5730b41f2045630b7c00b41d2b1c00b1]
def rd7_18:=mD WD WP 443 115 [0xac00b44563c00b41b99c00b1c00b4456cb3c0d5014563c001456cbdf3ac00bd14563b6ac00145f54b2ac0d4045c5ac001456df3c00f3814563c00f93b10f0714,0x5c4b2014f058ac60145c43021d245c463021b99d502148f870b10bd2b7a021456fd17930f382145c463f250b1f1902156c73f4a02149fd26f021459af2c02145,0xc5f2c021456fd1773f2c021fd3654563f2cfd26f02190214fd366b2f2c02b41453f2c021456cb3af2c0214563af2c021453014f0556c73ac60145b2d8c601456,0x3f22021456c73a024bc5c50214fc49f94021490214fd23c563fd23d021490f0d21456c730214fd237563ab80245c73f46021456b2f4602145c502145fd36763f,0xd27002145b2021456f57c7302145fd36863021d2456c73021b99a02b445b202b41d2802b10b41f01802b41b99f3c02b419fd16702b41453d8b6]
def rd7_19:=mD WD WP 448 25 [0xd5021456c73f870b1f81021456cb30bd21456c73ad40245c5ad80214563a02145c7df3af810214563a0bd2145c73b6a0fd178b1a02145f54b2a02fd13745c5af,0xc3028ad8021453af8102145c730f3821456c5fd23e0b7f81021456fd17730fd36921456c73d80215c363bb021456c73f250b1d802156b330f2321456c73f1c0b,0x7f2b0214b20f4b21459d80f4b214563b6f08d80b102fd36a1456c730f0721fc545630f07fd1ba2190f07214f05b2c60fc8214b2ac60f07214530fc8f07214563,0xf0721fd1b59fd1b60f07219fd173b60f07214fd131b2fd2710f07214b2fd2710b10f07214bc9b80f07214b20f072b414530f0721456cb3a0f07214563a0f072,0x14530f0721456b33c6fd25b0214563c6f43b7f430214f05b2f430214b2014f0556d33021f05bc56302b414f0553a0214f05563a0214f05530fd23f214563c6f2,0x20b7ac6024bc53f94c60214b2]
def rd7_20:=mD WD WP 417 117 [0xfd24a0214563c60f0db7ab8c6024530fd36b214563f46c6021453fd36c0214563c6021d2453c6d50214563afd36d021453c60bdb1c6bb0214563f2202fab8b6f,0x22021456fd2723b6f220fd36e214563f220215c3c50fca2145b2021456fd36f3af0b024563f0b0215c3b2f0b02156b330bd24bc563f09a028a024fd16d9a02bc,0x5c3b2a02bc56b33a02bc5b2021bc56fa63fa5021bc563bb021bc56b3302c88021b98021b9563f27021bc56b33f27021bc563021456fd37030214fd25a5630214,0xfd0ee90b70fd371214802fd240b1f30b80214b2f41b802145b2ab80f0d29fac0f0d2190f90f0d214c5f300b7f300b10fd15ef0d21459f410b7f410b10f0d2b4b,0x1a0f0d28ab80245f8ac5fd16fb802145c502b4145f8ac5a02b1fd16f02145c5fd24fb7021456fd25030fd372214563ab80245f473fd15f0214563]
def rd7_21:=mD WD WP 451 30 [0xc2021456f47302b4145c5a021456b2a02145c5021456f47df30dc214563b6f09021456df3b80214fd109563ab8024f7f530214fd109563a0214f7f53b8021456,0xf573b8021d24563b8d5029b802456cbdf3b80bd214563ab80bd29b6ab802f699ab80245f54b2ab802456df3fd1700214563f46021456b33f4602145c502145fd,0x25263021fd37345b2f46ce0214530fd374214563fd1bbf460b702fd3758fd270f4602b10214fd376b2fd170f4602149021fd11a56b33021456fd3773fd135021,0x456f573fd1350214563fd378021456f57302b4145c5a02b1021456f57b33fd171021456f573fd1710214563c2021d28c2021b9b202145fd1b26b3302145fd1b2,0x63fd37902145b2021d2f0180b7f3601d28a02b7021d24b9b2021d29f3c021d29ba02b4d24902b41d245b33021d2fd37a4563fd37b021d29021d24fa4b2fd2730,0x21d24b2fd2730219021d245fd37cb2]
def rd7_22:=mD WD WP 403 79 [0xfd37d021d24563021d245c3c5021d2456b33021d245c5ce021d2453021f01b9563f3c021f01901f014b9901f018f3c01f018f5a0b41480b41f0145b330b414f6,0x7563f36014b99f36018f360b4145b33a021b95630bd2b449a024b99a028a02b445b3302b41b990b41b9c9563f1e0b41b99f4f02149014b9c99f1e014b99024b9,0x56cb3021b95c363021b9fa45b2f4f021b99021b9c990b7f1e01b98fd1ac02b702c8b102b956cb3021b95f9f63f85021b95b2d502b449f6f028f0f02b41b1bbb6,0xbb02b4145b33bb02b41453f25b6fd1b3b6f2702b4145b330f232b4145302f31b1d502fd27414563b6fd262d502b1d50214fd275b2b6fd168d502149d502145fd,0x37ec5fd37fd502145c5bab6d502145c3c5d5021456b33ced50214563d5021456df30fd259214563]
def rd7_23:=mD WD WP 428 100 [0x214fd24b563f87021456df3f0f021456cb3f5c0215c363fa5021456cb3bbb602c88f5c02156b33f27021456cb30f23b70fd16e21456302fd380b1f5c021456d,0xf3f090bd214563afd1750b1af7db7af370214c5a0bd2145b33fd1750bd214563f7db6f7d0b1f6e0bd214b2f37b6f370b1d40bd24590bd2145c3b20bd21456b33,0xbd2145c5ce0bd21453a02145fd38163ba02145f54c5baad40245c5a021f695b33fd25d0214563021f695c3b2021f6956b33a0dc214563ab7a02c88a02145fd2,0x53b2f0902145f54c5afd24602145c5afd382b7afd254b7a02145f54b33af6f024563a02f708a024f429ad40245b33af0f0214563af04b7ace0215c33a021456f,0xa63afa50214563abbb7af25b7a02c8456b33af1b028ace0215c5a02145b3df3af270214563abb02145b33abb021453af25b7]
def rd7_24:=mD WD WP 380 97 [0xa02c845b33af1b028af270218a0f23214563a02f318afd383021453ace0f23b1ab7a02f3180f382fd26314563fd2760f3828fd2760b10f38214fd1699fd1720f,0x38214b2fd1720b10f382145fd384b2fd3850f382145c50f382145c3c50f3821456b33fd3860214563fd157b6fd1b0b6fd238b6d4f0fb6d4bbb7021456fd25530,0xf23215c36302f31b102fd256145b20fd25eb102fd257b7f64021456b33bb0214dbb2b6bbf2902149bb021456d33f25bb0214563bb02c88bb021456f683f09bb0,0x214563f1bb6cebb02156b33bb02fbd14563b6fbebb02b1f7eb6bb021fd12c9fd12dbb0219bbf64b7b6bb0214dbb2b6bbf2902149f1c021456b33f2b0214b20fd,0x38721456302c8456f683f2702c814563021fd25890c81fd1298fd12a0c81802c81456df3fbb021456b33f27021456f683]
def rd7_25:=mD WD WP 146 128 [0xdc21456b33b6f09f1b024563f09f2702180fd16121456b33f27f1b021456302f31156b3302fd13614802fd136145630f232f31b10f2321fc790f232f8019cef,0xa70280f232fd2648fd1b40f2328fd1b40b1fa70f23b7fa70b10f2321fd1b78fd1b80f23219fd174b6fd3880b1cefd25fb6021fd3899021fd38a80214f6d90218]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++((rd7_9++rd7_10)++(rd7_11++rd7_12))))++(((rd7_13++(rd7_14++rd7_15))++(rd7_16++(rd7_17++rd7_18)))++((rd7_19++(rd7_20++rd7_21))++((rd7_22++rd7_23)++(rd7_24++rd7_25)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 392 37 [0xcf1475630cf145c4b202cf1f8245b202cf14f4db202b1f580214902fa3cf14b202145fd19bb2de02cf14b2de02145b2de0214b202fd260145902cf1456f3b30,0x2b1fd1760214563fd13802cfb1fd13802802cf14bc9b802cf14b202cfb4802cf1456cb3a02cf14563d4b602cf1456b33ce02cf14563f3d028021c14790b7c001,0xc149021c145c4b2021c1456c73c6021c14563b8028c2b602b4b1f7b0218f39b6f390214b2021fc0459f020218021c145c3b2021c1456b33ce021c14563021c14,0x56df3b502f1214563b50214f62b2b6fd15302149b502145f9db2b6fd38b02145b2fc1b6b5021456f0e3b6ba0214563b50f4cb7b6b502bf8b5021479b50b1c0b5,0x149b502145c4b2b5021456c73c6b50214563]
def rd8_1:=mD WD WP 447 64 [0xb5024bc563b8b502149b8b5029b50245dab2c2b502145b2c2b5029b502b418b502b49ab50218d4b5029b502145c3b2b5021456b33ceb50214563b5021456df30,0x21bf4f03563021f037b20b70214f0356c73c60214f0356302b4b10214f0356cb3a0214f03563d4b6021f035c3c502145fd124b2021456f0c3fd2690214563021,0xbf45cab201479c0014802145ca6c73c602145ca630214bc9b80214902b4b102145ca6cb3a02145ca63d4b602145ca6b33ce02145ca63021456f553be21456b03,0x21bfb10214790b7c0014802145c49021456b0c7302145b2c6021456b03c602145c5021456b0f3b3f15021456b03f1502145630214bc56b03b80214902145dab,0x2c202145b202b4b102b4145c5021456b0cb3a021456b03a02145c5d4021456b2]
def rd8_2:=mD WD WP 459 84 [0x2cc1456b0302cc14563021456b0f0a3ba021456b03f21b602145c3b2021456b0b3302145b2ce021456b03ce02145c5021456b0f0c3f00021456b03f00021456,0x3021456b0df302145b2021456b0f553f56021456b03f560214563be02f5db1b6be021f528bedd0219b6be0214f349b6be0214f33b2bef140214b2be021bf45b2,0xbe02147b2be0b1c0be0149be02145c4b2be021456c73be02145c5c6be021453be0214bc563b8be0214b2be02145dac5c2be02145c5be02b41453be021456cb3a,0xbe0214563abe021453be02145c363be021456b33be02145c5cebe021453be02145df3f1a021456301bf47901bf45c4b201bf456c73a02bf4563f280218f77b60,0x21f5b8f530218021bf45c3b2021bf456b33ce021bf4563021bf456df301475c463014756c73c60147563]
def rd8_3:=mD WD WP 455 63 [0xb8021756302b41480214756cb3a02147563d4b602175c3c5021756b3302145f2e63021456d33f0802145630147f4d9b801790147f18801475dab2c201475b20b,0x4b7014756cb3a0147563d4b60175c3b201756b3301475f2e63014756d33f080147563014756df3c00145da63c2c00145b2c00b4b1c001456cb3ac0014563c0d4,0xb7c001456df3c60145c4630214bc8b80214902b4b102145c46cb3a02145c463d4b602145c46b33ce02145c463021456fd1793021456c7f3b3f2c021456c73f2c,0x214563c601456c730214bc8b80214902145dab2c202145b202b4b102b4145c5021456c7cb3a021456c73a02145c5d4021456b202fd137b1021456c7fd1773fc,0x3021456c7302145c3b2021456c7b33ce021456c73021456c7d33d8021456c73]
def rd8_4:=mD WD WP 415 61 [0xd80214563021456c7df3021456c7fd1793f81021456c73f810214563c60f07b7b6c6021fc58c60fd1ba219c60214f05b2b6c60214bc9b8c60214b2c602145dac,0x5c2c602145c5c602b41453c6021456cb3ac60214563ac6021453c602145c363c6021456b33f220214563f0bb6a024bc9021bc5c3b2021bc56b33fd1420214563,0x214fc49f94021490214bc56df3b80f0d214563b6b802f75b1b802145f8ac5b6fd26e02145b2fc6b6b8021456f473b6f090214563b80214f7f9b6c2b802149b8,0x2b48b802456cb3ab80214563ab8029b8021456df3f510214563f2ab6fccb602145da6b33ce02145da63f4602145c50f32b70214fd11a9c2021456f573b6fd1b,0xc0214563c202145fd38cb2c202b4145c5ac2028c2021456b33c2ce0214563]
def rd8_5:=mD WD WP 424 38 [0x2b41d2456302b102b41f0180b7f360b418a02b7a02b49a021802b414b9902b419021480218f3c02b41802b4456cb302b4145c36302b41456b3302b4145c5ce0,0x2b41453d50214563f87b602145c36cb3021456cbb33ce021456cb3f5c0214563021456cbdf3fd38d0214563a0bdb7b6baa0b7a02fd178802b48a0214f699b6f0,0x9a02149a02145f54c5b6fd1bca02145b2ad4029a02145c3b2a021456b33a02145c5ace0214563ace021453a021456df30f3821456302f70b10214f429d402145,0xc3b2d4021456b33f0f0214563f04b602fd143b1ce0215c3b2021456fa63fa50214563021456b3f0c3bb021456b33bb0214563021456b3d33f25021456b33f250,0x21456302c81456b3302c814563021456b3f683]
def rd8_6:=mD WD WP 89 13 [0xf09021456b33f1bb6ce0219021456b3df3021456b3fa63f27021456b33f270214563ce0f23b7b6ce02f31b1b6ce021fc78ce02f8019b6fd38e02b1fd38fb602f,0x93b1fd39002b1]
def rd8:=((rd8_0++(rd8_1++rd8_2))++((rd8_3++rd8_4)++(rd8_5++rd8_6)))
def rx8:=t16 rd8
def rd9:=mD WD WP 167 70 [0x2cf14563021c18b502180214f03902145cab2021456b03be0214563021bf80214790b7c0014802145c49021456c73c602145630214bc9b80214902145dab2c2,0x2145b202b4b1021456cb3a0214563d4b602145c3b2021456b33ce0214563021456df3]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [2180451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 12 rB s0B s0L (zE 1 2 rB s15B s15L (zE 2 3 rB s16B s16L (zS 4 rB s17B s17L (zS 0 rB s25B s25L (zS 0 rB s8B s8L (zS 16 rB s2B s2L (zS 4 rB s5B s5L (zS 16 rB s7B s7L (zS 0 rB s28B s28L (zS 8 rB s5B s5L (zS 0 rB s24B s24L (zS 0 rB s26B s26L (zE 0 2 rB s30B s30L (zS 0 rB s31B s31L (zE 2 4 rB s33B s33L (zS 0 rB s0B s0L (zS 10 rB s5B s5L (zS 14 rB s0B s0L (zE 1 4 rB s40B s40L (zS 0 rB s18B s18L (zS 4 rB s41B s41L (zS 16 rB s7B s7L (zS 0 rB s8B s8L (zS 0 rB s42B s42L (zS 0 rB s22B s22L (zE 4 5 rB s48B s48L (zS 0 rB s49B s49L (zS 0 rB s7B s7L (zS 0 rB s23B s23L (zS 0 rB s19B s19L (zN)))))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 475 68719476735 28 36 68719476736 (oL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) [2,16,32,4096,16384,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,281474976710656,562949953421312,0x8000000000000,9007199254740992,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000] [1,4,8,64,128,256,512,1024,2048,8192,32768,65536,262144,16777216,67108864,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,0x4000000000000,4503599627370496,0x40000000000000,72057594037927936,0x400000000000000,0x1000000000000000,0x4000000000000000] rC1 rK1
  have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
  have n3:2=rd3.length:=by decide +kernel
  have l4_0:=lSF2 rd4_0 2 rx3 (dH rP 10 37 [0xf4df4d0f4dfd001fd002e0fd003fd002fd002]) c l3 n3
  have l4_1:=lSF2 rd4_1 2 rx3 (dH rP 0 0 []) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:66=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 66 rx4 (dH rP 39 80 [0xf4d07fd1dc00700f7cf67f4d00fd1dc0e4f40f1cf40f7cf1cf670f4d0e030330e2f7cf67f40f1c1]) c l4 n4
  have l5_1:=lSF2 rd5_1 66 rx4 (dH rP 14 35 [0xf68131f412e0f48f48f7d4fd00bfd1e4f49]) c l4 n4
  have l5_2:=lSF2 rd5_2 66 rx4 (dH rP 64 53 [0xfd1e4f7ef7ef49f7fd100fd00dfd00d3fd1e4f49f7ef7ff80f11f80f69fa9fd00ffa9fd00df80f81f81f41f420f42f42fd01000700f81f421fd011f41f41fd00,0xd4fd010f41f133f39faa5fabf530f39fabfaaf530f39faafacfac]) c l4 n4
  have l5_3:=lSF2 rd5_3 66 rx4 (dH rP 51 24 [0xfabf53fd1f4fd014facfd1f4fade1fd0152e0fd00dc5fd017fd1e4fabf7ef49f53f7ffaef820fd1f8fd1f90faefd1f822f82fd1f92c522f3af3afd1fa0b72b72,0xb72fd1fbfd1fbf80fd1f4fa9]) c l4 n4
  have l5_4:=lSF2 rd5_4 66 rx4 (dH rP 46 31 [0xfd1fcfaef82f80fd00ffd1fdfd1fefd1fcfd1f8fd1f9fd1ffc8fd1ffb7fd1fffd1fdfd1fe2f16fd01cb7fd015fd01df69f27f81c5f3af4222fd01c2b72b7fd00,0xffd010fd00bf41e2fd010f41f4ef412]) c l4 n4
  have l5_5:=lSF2 rd5_5 66 rx4 (dH rP 38 101 [0xc7f1cfd203fd021b4fd203110fd02300fd204fd2040f48fd2050f680fd205f7d505c11c11e07fd206fd206f1cfd0217fd0211]) c l4 n4
  have l5_6:=lSF2 rd5_6 66 rx4 (dH rP 72 89 [0xfd025403fd026311f1cfd021f1ce3fd027fd026fd021f1ce0fd027f170f1cf83f1700103fd20b3fd20b0bef493fd02afd001f54fd001fd00130f4300f54fd02c,0xfd1e4fd20b0fd02cfd02dfd1dcfd02e30fd02ffd0301fd0300fd00dfd02c1f7cf67f81f42fd025f54f1cfd025]) c l4 n4
  have l5_7:=lSF2 rd5_7 66 rx4 (dH rP 62 56 [0x30faff54f44f4af4afd001fd0254fd213fd02540fd21300faf4f441f4afd02cfd030f4041fd0301fd031fd0324fd0311f40f1cfd032f55fd033fd021f55f13,0x341faaf6af6af39f53fabf84f4ff4ffd001f84f4ffd02cfd030fd206]) c l4 n4
  have l5_8:=lSF2 rd5_8 66 rx4 (dH rP 57 65 [0xfd027fd026f83fd20bfd20bfd1fafd034fd02cfd035fd00103f82fd001fd1f9fd036f54f4ffd0373fd037fd037f563f85f4bf5600f4bf56f850f4b0e0fd1fcfa,0xe30fd1fd3fd1feb6fd1f82faff44f84fd036f4af4ffd213fd030fd030f55fd039]) c l4 n4
  have l5:=(LNa (LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3)) (LNa (LNa l5_4 l5_5) (LNa l5_6 (LNa l5_7 l5_8))))
  have n5:554=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 554 rx5 (dH rP 254 106 [0x30e4303ba55f4d331575110e03f4d11441e166441166166b1114e16b1b161e301f1450e2be0107ba0e41050e1bc0e4107660e2f4d500c16da6e1b166fd04066,0xfd0406b1c1c16b16e0b10610e1706100410011070116161e0461f7c46161e06116b1661b1e011614166b1b1fd041fd0416e21616006b1c1c16b100500fd04250,0x50550e46e0b16e0b100fd0430e0c1050e530e2105b1b177b53110077b5b500f67f400fb03f670f68030e0b4b40e2f480e04f400c80]) c l5 n5
  have l6_1:=lSF2 rd6_1 554 rx5 (dH rP 424 15 [0xf68f7d0f48fd0450f49f7e00f7f07f4930e0b40fd1e8fb000f7d70e0757e117e110e0b5d90e51007b551044040e57003b450e2107b430b40e1707f80fd1ea70,0xe0a0f690070fa9f490fd1eab5300f490e4b50e440e0101440e24f7e0e310f6900f810e0f420d9f39faa0e240f7ffd1e80e4fa90030b4b40e240e0fd1ea03b4b4,0xe2107fabf53c833c8c8fac00c8fd048e0fd1f400fabfad0f530fad0e330e0b4b40e0fae0fd1f4fae0b1b10b1b10e077b1700b120232e1fd0492f40f82b12b12,0x3e1fd04a2e200c8e0233c82e2c8f820e530e0fd04b20e02f67fadf400e023002233f212fd1f8fd1f9b1200fd1fab1fb0073fd1f8c8f680f53fd1f9300c800c8c,0x80e2fd0450e0c80c800f48faefd0450e030e0303300fd1fb0e4330e0f0c0fd1fb00f0cf0c0e2fd1fc0e0fd1fd0c80e530e0f2ef2e0e0fd1fe2300f212fd1fcfd,0x1feb1200b103fd1fdb1f4907b1f7e0b1f7f0fd1fffd200b10e0fd1e800fd1fa00b40e177002200210e122120e2f8000fd045fd1ea200f6900fa9f81fd201f28f,0x42fd201f39fd1ff]) c l5 n5
  have l6_2:=lSF2 rd6_2 554 rx5 (dH rP 181 93 [0xf28faafd20030e024420e22303bbbb5753e11e10e03030e43070e430e23030e13b43e2113e055003e1bf3073e2fd203b0b7e0f00fd20307330bb77fd204bbbb0,0xbb1133fd203fd205fd206fd207fb1fd208fd20934a04f83310bb7bb370e21050bb500fd20bfd20cf54344c53fd2043303fd207fd20cfb1c5c50c5fd20ffaf33f,0xd208f54fd209fb1f83c50e3b3f44f4ab7322b3f0001f00b3b3b7f4afd213f44f4ad3fd2140b3f00f55f6ab3f443d3]) c l5 n5
  have l6_3:=lSF2 rd6_3 554 rx5 (dH rP 177 95 [0x1f4a773b5313bbf84f4fb3fd219f56fd208f85f4b1c730703f4b33b53e0171fd21933fb21f84f56f55f6af4ff54b7b7f00b7fd213f553b7f6af57f57b7332337,0x1d333b7323c5f21b733b3b733b7f85b7b7f4bb7b7fb2fd214b33703e3bb307bf50e4107440011fd203b3b0f6b3fd220f44fd220b3f4a3b03b33fd213f6bb3300,0xb7b7fd057b7fd221b3b7e1fd220b7b7fd21433b3f86033015f55f863700fd223305f6a3f87fd2233b3f87fd225131b7]) c l5 n5
  have l6_4:=lSF2 rd6_4 554 rx5 (dH rP 270 120 [0xb7313733737e037337037e3bb33b2f843fd226a4fd2273fd2284f4ffd059cf44fd219cf4fd229f6bf563f45fd206fd205f6bfd229300fd2073b4b433434fd05,0xc443fd05dbf003e1b4b43e0bff86fd22cfd22df8700fd209f8544fd225433f4b011be37133030fd05d30e1f83300b4b43343e0fb2071fd2263701fd227fd22c0,0xfd228fd22d3c833fd20b3c8c8b33e2b33e0b3b30033fd20c3b4b411b3f860373b7fd22307f573f873713fd05d00c53c5c53e02b73c8b733b73b73e2f09b733b,0x3b73303e2b3b7c3b73e023b7f16b733b3b73e02b73fd04ab73e42b73c8b733b3b700b73fd04bb7b340033fb13c83c8c83b3fd05c3fd05d3c4c4fd05c]) c l5 n5
  have l6_5:=lSF2 rd6_5 554 rx5 (dH rP 236 16 [0xb3b7fd2300033fd20f3f0c3f0cf0c3b3fd2313fd05d3fd232fd233b33b3b30033faf3f2ef2efd231fd225110033b734e133070e110500ba0e11010e0bc0e5104,0xe250cf30e31040b4b40500550070e11050e030305350e0b50e270e7104fd234fb340e24003030e2303030e450e6c10c830e0c850e050e0c805001fd2342fb32,0x71fd23610fd237031703fd2373fb4fb407033220fd236fd2370303fb425fd0615f4155f41fd0624e1fb5544fd063fd064f4e6fb52fb600f6c70fb60b3fb7d10f,0x6c0e17fd23d70f88]) c l5 n5
  have l6_6:=lSF2 rd6_6 554 rx5 (dH rP 168 1 [0xf44fd23df88fd23ff6cf4ad1b0212f002d1152f00f16c8b3f27c8fd2132d1fd241dc7fb600b02b0f16fd242fd2437f6cfb7f1dd1d3fd057fd057fd2452e1fd24,0x6f1d8f1dd3fd2424fd243fd23d7407f88d1fd23fd3d1fd2145fd2470baba0510f27f13b301fd248fd247b0050f13fd24944b6b655fd248f551c21fd043fd0435,0x407f89c1bebe55fd24cf13fd24df6a4411f13fd069b3fd24df14f8954a4b0b0ba0c20407c10bc0e41040116601fd247f89fd062f8afd24ff8a4fd250a411fd24,15]) c l5 n5
  have l6_7:=lSF2 rd6_7 554 rx5 (dH rP 287 57 [0xfd251c1f19141fd251c1f191065f1370fd252705f13e0b4447f13fd010fd0105e1c24b50fd027fd0275e07e21717e1171b57fd252bb7f137b5f13fd253b503f,0x130700fd254035fb8b50b577fd00bfd00b5500fd253c2b53fd254bb0c2f13f84f1341f13f13f4f0fd2560fb6004fd256fd219a4fd257fd258fb7f6cf56d1f450,0xfb70d1f6c0e17fd25770fd2585f6dfd25a03407fd25bf6dfd25cfd25dfd25ad1f115fd260fd06bc230fd25af0cfd2630b4e0be55b4f13fd264fd265f0cf2e44d,0x1f0cc80d1fd26350f11fd25bfd264fd266fd267fd25d4fd265fd268f11fd26ab4fd26bfd26c4fd260fd26dbffd26a0fd253fd25bf8b0fd208f8bfd26f434f13f,0x1370be0fd254fd25dfd2703fd27030f13fd27130fd2720fd25dfd273fd061fb8fd274fd2727fd27300fd2750fd276fd267fd2770740b5fb9004fd271fd2760fd,0x2790f85407b4b4f4bfd275034070fd27a307fd27603030e030e03030a]) c l5 n5
  have l6_8:=lSF2 rd6_8 554 rx5 (dH rP 321 114 [0x4073b43b43e11371fd248fd24df8bfd27bc2fd27ca434b5b570fd27c07fd27afd27dfd27efd2703fd27efd27f70fd26a3fd2770fd27d40734b4fd27e4e101fd,0x26bfb900f46f460044a114e0baf464f464144bef46c1f46be500fd280fd2819404fd260fd27100f8afba4e1fb5407fd26ffd27203f14fbaf41fd283fd284f41f,0xd06254e0fbbfd286f8afba4494fbbfd06bc2373f133b4b4f41f41b4fb5f13f13fd287fd28844fd27bfd27f4fd28943f13fd28a474fd286f1334b4b4fb2fd250a,0x41b01c2fd06e04407fd27903f8ac24e0f14f14fba0fd2500c1fd28bfd28cbafd28bfbcfd28e11fd043c1fbc41fd28cfd28ec11fd06f5fd28ffd290fd0483355f,0xd291fbd0330fd28ff8cfd291f58fd290fbdfd0145fd290fbec85c8e0b655fd297fd298f8dd1c8e000f8efbef2efbd0f1df0cf2ef1de0b4e0b655f59f5ab4bf0f,0xd014fd297f8cf59f6ef584fd298f5afd014f8ff8ebff8f0e050050e1b4500f8cf54b60f5835f58fd0630f90f6e700f900e050e4fd2a10f9070]) c l5 n5
  have l6_9:=lSF2 rd6_9 554 rx5 (dH rP 76 64 [0x770fd2a17f8fc5b6f5bb0f5b5b30f27f270b62f3ab6fd24715f27f00f16fd04300c80fd248f160e0f00f270fd043f5bfd249b72f89b0b7f5bc1f57d1d1fd24c,0xd1fd24df167105fbfb4fc08fd2a5fc0fd2a6fd070fbffd2a6f91fc0fd0716f91]) c l5 n5
  have l6_10:=lSF2 rd6_10 554 rx5 (dH rP 177 109 [0xfd0726fd2a50f920b1f9204b1b10f9260f9161bafd0736f196c2f19f0601d3fd075fd2a9f16f16fd2a906063230f21f21202d1f21dc2002d3f2124fd2acf21fd,0x2ad002f6f74f6ffd06b33c5c52e1f0cf2ec5f21c8c8552e1f00fd2acd1c88c8fd070c5fd2b1b742f16f21fd07620fd252373040077fd2b1f930f930fd2b4fd07,0x607e0fd017fd017776700b7fd2532f93fd25422fd2b4fd077fb82070e272022400220024002e05dbd103fd06bc803fc1f6dfd291fd25c]) c l5 n5
  have l6_11:=lSF2 rd6_11 554 rx5 (dH rP 361 91 [0xf94fd25afbdd10e05fc2f5c03fd06bc8035fd2b9f9503302e1c5e0d3f96fc2fd2b9c5c5f21320e02f21fd2bcf2120c5f212e2f5cf9566002b7f2132c50b7f27b,0x7f27b7b7fd25bf8cb7fc1f96b7e0fd0794fd079f1124f16f21f1122f3a2f3a22fd25df582f94fd2bc2e0f23e0f112dcf1102f11f112660022f11fd01422fd049,0xf21f11b7f20c52e0fd07cfd260f6ff3a6e02e2f3af3af1622f00f162e2d1f126655f0cfd2c5d1fd04afd04a2e1fd2c6fd2c7f0cf2ec8c855c8c82e1f97fc3f00,0xc8fd2cab7fd2c6f97fd2cb2c8fd2c7fc3fd2cac8fd2c4fd2c50f70d10e0f70f2ed1f0cf2e66fd04bfd04b2e1f98f99fd02dfd2cff00b7f98fc42fd02df16f99f,0xd2cff5cc8fd2630fbef950c5c5f9ab7fd2c6f98f5d2c5fd2c7f99f9af1d4fd2c5c8e2dbfd00ffd00f55c8f13dbdbc8fd069dbc8dbc8dbdbf70d1e0fc1fd264f5,0x9fd266f94fd265f5afd268f9bf9cfd2d9b4c5fd2dafd26cf6ffd26df9bd3f24f9cc5fd2dbf1d8fd2dcf0ce2fd2ddfd00ffd00f55fd287f13fd2defd2dff2ef1d,0xfd2e0fd2e1fd26dc8fd2e2fd2e3f1df0cf1df1df2ef2eb6b655fd2e4fd2e5fd2e6fd2e7f0cfd075f1dfd2872e1c5d3f96fd2defd2e4d3e3f21d32d3d3fd2e8f2,0x1fd2bcd3c5b7e1fd2dffd2e5fbffd2a9f9bfd2e98c5fd2eafd2e0fd2ebc5fd2ecf1dfd2e1fd2edf1dfd2e6b4f21]) c l5 n5
  have l6_12:=lSF2 rd6_12 554 rx5 (dH rP 159 67 [0xd3c5fd2e7fd2e98282d3fd2ef8c5b7f97fd2f024f21fc3fd2f12fd2cafd2cff9afd2f14fd079f11fd2cbfc4f5dfd2f0dcfd2f2fd2f3fd2f4fd2f5dcbd2e1fd26,0x7f6e0b5b7fd080fd2e8f23e1dcf23f11fd070f16fd01df23f11b7f11fd014fd081fd26af9bfd2f9fd2d9fd082f8ff9cfd083fd26bfd2dafd0844f24fd0854fd2,0xefb7f8bd3fd2fab72b70fd2faf27fd26fc572f4efd2702fd2fb302fd271fd2fbd1fd272f2100fd2fbb5fd086fd2732e0fd064202fd274022fd27500fd27670f9,0x2bd2fd087fd2fcf1160fd2770720fb90fd27900fd064043c530fd27afd2a10044]) c l5 n5
  have l6_13:=lSF2 rd6_13 554 rx5 (dH rP 134 101 [0xb770f160fd27c72e0fd2fafd070fd27bc5fd2fdfd27cfd2fd707fd2fe70fd2fd7fd2fe2e1b7fd070fd2ff41fd088b54fd27dd3fd27efd2fb4f16fd27ff21f11f,0xd301d3fd30124b7f16fd302f11fd2b1221fd280a2fd281f4efd283fd284f46f8a4f46fd24ff4efd07cfbbf6f4fd086fd286fd0899fd250fd304fd075fd287d1f,0xd306f1dd3fd301fd289fd304f4efd28af2434e12842e0fc5fd08afd2fffd302842e10025ba0e21010e051544545443fd30945]) c l5 n5
  have l6_14:=lSF2 rd6_14 554 rx5 (dH rP 401 35 [0x6fd3092700353155fc62fc62455fc72fc7235fc6fc745fd30c6fd30c22f00225225526652f71fd30e56326773b533b53310355300430353b53e1134b53533fd3,0xf55f71fd30e56f71fd30e223e1223322fd30f244fd31055fd3111e361fd3102fd31124be5be455a55fd31255fd3135e0465fd3122fd31320703fd310fd31245,0xfd311fd313030e43070b40b45007057050500b50020e05fd3115545fc61154e0fd3145446fd31425be5be45a55fd0615e1fd0625e0a55445fd061fd3135445af,0xd0625fc755445be4befd3175fd0632e062e0542e56fd061fd06325fd0642f4e55f4e4f4e55fd0625e122f4e5a522a4f4e6fd31725e0fd31b445ba5f71115e0bc,0x5fd30e441155fd31c544757717717e007bb77055d9d935535e0c7c744fd31dfd31e55fd31f55f5e55445e2b4445f135e07f5e00fd3215775e0b5005e0b455445,0x5b4e05e044b5fd322455fd08bfd08cfd323]) c l5 n5
  have l6_15:=lSF2 rd6_15 554 rx5 (dH rP 361 89 [0xfd321fd324fd325fd32340303fd08dfd08efb54fd322fd3233e05f035fb5b444fd309fd30cfd314fd317b4b455f72fd3274e03b4fd30f5c8550055c8c85e8b4,0x5e1b4b42fd31bc8fd31c2c7f28fd31dfd328fd090fd31eb4fd31ff5efd3215d15e3c8c85c8c85e1c85e0f0c5e3f0cf0c5f0cf725e1be5e4f2e5e1f2ef2e65f72,0x6fd32226fd3232fd3242fd3256f72c8fd32953705f88b307370f17fc8f9df9efc8b3110077fb6500f9df4450e1f9f0e1f9ef4a50eaf2cfd0927717e1117fd32e,0x757e1177100fc90e21007f6c507fca0f6b0fa0fb750e050e2be0501070fd220fca50fd3320e050050706f880e4fd333b3b310f9ffd332fd3330b30b3fd23f60e,0x60e21070b0b060e060050025f002e0f17f172e3522fd334fd0932f9efd3352e05fd3362e05e022fd334b32e15500fd335fd21350e2fd0230e1c912fc8fd334f,0x9df9e22b33300fd2412532252fd33622006f9f02fd21420e52fd32e21fc9fca3012fa060fd33720fd245fd338]) c l5 n5
  have l6_16:=lSF2 rd6_16 554 rx5 (dH rP 317 67 [0xfd2210fd338fd24650e050e0be030e0befd339050fd332fd3330554515fcbb31221052557756500fd33bfd33c050fd33b50f8650e050033b350f17fcb2fd33d,0xfd33df5550e0fa10e215fd247511010b6100b6b633ba1fd0437fd3401fd34111bab0fd33cfa103fd249fd31b0e2303fcc507bcfcc77003fd3430e0fd3435fd34,0x440117fcc11be0e03371fd3451e0fd34617fd347fd3480303fd24cfd31c0e430703fd34950f870fd34750070050703500fcdf6a50e1fd3480e7c155b17577377,0x1707e0fd34b5100fd34cb31177fd343500fd349fcdf17fd34c11fd34441f890fd34d1b617fd34d70e0660010660fd34efd34f0e460f1c0505fcbfd34c010e0f7,0x30e4103017f9dfd0012f9ef9ffd02c606b100fa20e210100fd2250e05011b0f8aa4]) c l5 n5
  have l6_17:=lSF2 rd6_17 554 rx5 (dH rP 590 106 [0x1fd24f0f7404afd3531f74fd35311fd0324140fd25001044040e410e1100104fd2510e110c150e1f1950e050e0140e250040e055070010501044040e510110,0xf140e150110e4fd0951771e0714747e01717fd0217fd021774177fd3540700377fd355775fd096fd3547717fd356c7c7fd0337e0afd31d47174c7c777f4677fd,0x3574e0747e04fd31e7e117fd3567fd3587fd35971e4771e647741e14e11717fd35a7fd35b71e1405b5fd358d947b4fd31ffd357fd3597fceb5d9053b5f7531e1,0x77fd026fd0265b5b553e057b5fd35a7d8f1fd9437f5e3fd35b754fd35e1fd35f7d87c747fd36051177077d817fd099373744331e0077441130031001141e14e1,0xe130303030101010101e141443e1001e171007303737e050077331e1505e0fd362377375373300370737337077fd3627377170e03003f1700f17f1cfd236b5f,0x1c5fd252b553311fd3631fd364117b53003f1700f17f1cfd365fd366fd367fd368f1c5fd369fce50e1f1c0303030f1c0f1705050f1cfd36af1c5fd36a1707700,0x3fd36b007e03fd36b70e0730703037e10011bb3fd253bbd907330c713fb8fd096fd36c05fd355b57733f17f17fd237b5fd254b511fd36dfd36e0b5fd36ffd370,0xfd36ff8400c90e0b2010e4fd3710e1fd3720fd370f4f0e1fd3730e1c907fd35e300fd3710140e415004e00e2510070fd22803fd373]) c l5 n5
  have l6_18:=lSF2 rd6_18 554 rx5 (dH rP 511 55 [0x773701c7a0cf5fd258fa00fd2560f17fc8fd374fd375505fd3763fd377fd374fd21930e0fd37600fd3780e0c90e3fd375f56c90fd3770e1c90e0c90e51fa0fd3,0x7910fd378a4fd37afd37b1004e0040e5700fd229fd37c50fd37a0e050e05705fd2580e4fd37b10e1f4501f4550e250e015007fd37c40e210074470440e440104,0x4e00e2307e010740e2701041003e050307b4b4350303d1fcf53fd37e33fd37ffcffd37e030737b4fd380c710a5fd38104073e1b4beb4fd3823311b47fd33bfd,0x3493fd25dfa3fd02afd385fa3300fd25a5330e1fd02a3e00053d15355305f43305500fd3853005fd38730f4303350303f0c50e030e030300301005f68353fd26,0x353305301301130e03e21311331700f6d50fd3880e330fcf3030fd38930f4330130e23fd37efd02d3f7d35fd38a3e013be35fd25bfd388fd02e0f50f5050fd02,0xe0e0be050e330fd09b55fd09b5e0be554a3fd3804f7efd26bfd02f10fd05cc8c80fd02ffd09c50e050e1300547fd38d3fd3814f7ffd260fd09df03fd3870fd05,0xdfd06b50fd09d0e05f430e6be3037fa4befd38200f0300b47fd390fd391fd37fb4b40fd1e80b4fd387b5fd389fd38a570073373310e0fd22d0e0771c7a04340f,0x8bfd3927a4005315fd3934b500b5fd26ffd3220fd3920e3301fd031]) c l5 n5
  have l6_19:=lSF2 rd6_19 554 rx5 (dH rP 435 71 [0xbbfd09e557e017e2117b57e00e070d94fd394fd273fd099fd395507371fd395fd36cfd3963fd385fd397fd08cfd396d97fd398fd3990b5d90e31070e01fd09,0xfafd398fd36dfd39ac7fd0a01fd399fd36efd39bfd39cfd0a10fd39db5fd39ec71a0fd270fd39fbe10440fd385fd39dfd3943e1f17f17fb4b5b5fd3a03311fd3,0x9afd39b44fd374fd001fd3a1fd3a2f17fd36ffd375fd33dfcdf17fd3703d93b537fd274fd325fd3a373d93b53e000f17f1cfd3a43f1c00fd3a5fd3a6fd3a7fd3,0x2553300500fd39430e1fd272fd323330e13e07fd3a4a07fd09b55fd3a8fd39cf85005fd0a20e1be5fd3a80fd39df4b0e2be33fd39e43fb9300330373fd39f4fd,0x3a93fd271fd38700530033030733be74fd3a04fd3aafd08c0fd3abfd397b5fd387b400fd3acfd3ad00fd378fd02cfd3a1303030fd3ab00f430e350fd3a2fb20e,0x2fd3ae1fd3ae1001550e2fd371500fd3720e0fd37377befd3afc710a5fd3b04303007e017117717e1004afd3af47043fd3b04b4fd3b10ae10a0e61301c7a0bef,0x46c710ac1030341440e43030e0303d93a3aa3e017310530e074043fd011414fd283fd2344e3fa4fd3aafd3b2fd3b3fd3b4fd3b51ecfd0114fd284fb3303fd3b2,0xfd08eb40e0fbbfd09db4fd3abfd3b3b50b5f424fd3b4fd0995fd28643fd3b64b4fd3b50]) c l5 n5
  have l6_20:=lSF2 rd6_20 554 rx5 (dH rP 446 105 [0x11fd3b7411fba0fd09df034a3fd3b8fd3b93fd3ba0e04b53fd3b64a4b4fd3bb3fd3bcfd3bdf420f813b5d9003e011373b5003f031fd3be1fd3b74af14f19fd3b,0xffd2344fd3b8fd3bafd3bbfd3bc1fd3befd3bf1fd01144114f394fd2804fd390fd3ac4e11e54e11e5fd38dfd393fd3a9fd3b11e9441fb3fd011fd3b9fd3bdfd0,0x32fd032fd0114aa4fd011faafd011fd281fd011fd391fd3ad3003be10e030e31040303fd287f720e2303030e33003fd288fd3270e030303074340fd2890fd031,0xfd28a5b500f42be17404d8fd3c0fd3c1fd3c25b500f420e1d80e7f1c00fd3c330fd3c34fd3b64303be311fd3ae5fd3b741010be343443e011073131107fd3c45,0x1fd28b1001040fd28c7fd3c4bafd3c4117fd3c5fd3c6fd3c50e2b6050fbc50e21fd3c60e410fd28e50e210010e3101c150e21fd3c7507bc1fd3c7717fd3c7bc1,0x1030341440e030e230335c83c8fd3c8335fd290553e05533f533fbe50530500350e0fd3c9b6fd3cafd28f5fd048fd3cb500533facb3fd3c95f8d5335533b6550,0x553503b4fd3c8f58fd3ccfd3cc30053e055fbd50e3fd29150fd3cd30fd3cbf8cfd3cd551b6070e1b03b0b6b63b60030e434144032]) c l5 n5
  have l6_21:=lSF2 rd6_21 554 rx5 (dH rP 166 90 [0xf5b500265fd093fcbfd3ceb3220265e02200fd093fd3ceb35b30b35b3fd33bfd093b32e165e02255600b30fd33c22612e0fd0932f17fd335fd33d00fa10fd043,0x6c11b6fd040fd34021c1f19fd3410b7b7002fccfd3d00b7fd3d10fd3d0fd3d120070fd3430b702fd344012fd3451fd032fd346fd347fd348c150e510102f5720,0xe220e0fd349fcd2300fd34bfd34cfd3d203fd3d2330e23e122b5fd3d33322422fd3d2fa5200f433f433e0fd0a3]) c l5 n5
  have l6_22:=lSF2 rd6_22 554 rx5 (dH rP 301 100 [0x72fd3d3fd3d72fd3d8fa5303030fd3d800f430e312fd3d7fd3d9fd3d9220f6ffd09dfd3d80e23f2e5037fd3dafd354fd3dafd355fd34df287fd357fd358fd090,0x7fd359fd0a41fd35afd0a57fd0904fd35b03fd0a6fce30f75fd099fd3621fd3632fd364f28fd090f28e5fd0a7fd0a6fd34efd09ffd365fd09ffd09ffd366fd09,0xf28fd367f28f28fd34ffd0a0fd368fd0a0fd0a0fd0a7fd3690630f28fd3ddfd36a7fd36b001fd36cfd36dfd36e2e0b7f16b73503c83fd3de3fcf03fd3dffd3d,0xf3fd3e0fcf373350303f0cfcf3503f2e20b7f21b7fd3defd37ffd3e000fd38002fd3818fd3820e43fd2c5503fd0a83005355fd0a8500fd3deb1fd034c8fd389f,0xd0353e25fd03450f430355320303f7050e030e2303fd3df3030fd3e430e030130fd3e40f3afd09323e122f3a2f3a2e5fd02afd0a9fd0932fd035233f94fa3fd3,0xccfd02afa523e122f212fd2bc2e2022fd3e5fd3e6fd3ce2fa52fd3e7fd035fd385fa5fd3e53e00053f5c5355305f43305500]) c l5 n5
  have l6_23:=lSF2 rd6_23 554 rx5 (dH rP 331 15 [0xfd3e63005355f95500fd3e7fd034fd387fd3d87fd3e00fd389fd3d857030e16362fc1fd388fd3cdfd02e30fd2dafd02f0f0c30e0f0c50e050e0fd3e805006fd3,0xe8b13f0c6006363fd3e9fd0aa3fd0aafd0aafd3ea3fd3eb33fd3ec30fd3ea0fd3ed003e0fd3ee3fd3e9fd3eb33f5f3f0c0fd1fb03f0cf0cfd3ef3fd3f0fd3f16,0xfd3ec2fd3ef62030fd2db0023060600fd2300fd3edfd2dc50e250530e0fd2ddfd3f20fd3effc250fd3f30e0be050e3300fd231befd0370fd3f4fd2e050e050e,0x13005fd3f53e1b600be3fd1fd3fd2e1bebe3befd3f60fd2320fd3f0fd2e250e050be0e05be0300fd3f6befd3f60be00fd2330fd3f10fd3f2fd2e350e250e0550,0xe0fd2b950fd3f730e0c5c5fd3f83c5b7f96c5c5fd3f3fd3f730fd2eafd3f43fd2ebfd3f5b1363fd2ecbe0e06be32fd0acfd3f8fd0ad1fd38dfd3d91fa41fd1ff,0xfd390fd200fd391b7fd3f90fd2faf27fd392c50012f73bb62fd393b7007767fd2fbf3afd3942fd0904fd3951fd3962fd3e7fd397f28fd398fd090fd399fd39a2,0xfd39b2020fd39c2]) c l5 n5
  have l6_24:=lSF2 rd6_24 554 rx5 (dH rP 164 128 [0x2f11fd39d03fd39e0fd3fafd39ffd3e7fd3fbfd3a0fd3d3fd3fcfd3fcfd035fd3a1fa52fd0aefd3a22e1fd0904fd3a3fd3a4fd3fdfd3a5fd0904fd3a60fd3fdf,0xd3a7b10020fd3a80fd3fa4fd3a9fd3fb1fd3aafd3d7fd3fcfd034fd3abfd3d8fd3acfd3ad2fd3ae0fd3f906160fd3af02fd3b00021fa2fd3b10fd0ad1fd3b2fd,0x3d9fd3b3fd2014fd3b41fd3b5102fd3b6f74fd032fd3531fd3fe2fd09dfd400fd0ad1fd3fe12fd3b8fd031fd0affd0322fd3b9fd3ba4fd400fd0311fd3bbfd20,0x1fd3bcf28fd3bdfd3040e03fd0756030e0303fd306fd3290e4303030e43f1d503fd401fd3c0fd0b0fd402fd3c1fd0a5fd403fd401fd3c2f24300fd402fd40300]) c l5 n5
  have l6_25:=lSF2 rd6_25 554 rx5 (dH rP 33 62 [0xfd3c30b7b706fd404fd4040303befd0b1fc550e030e03030e63b61fd08a503]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa l6_3 (LNa l6_4 l6_5))) (LNa (LNa l6_6 (LNa l6_7 l6_8)) (LNa (LNa l6_9 l6_10) (LNa l6_11 l6_12)))) (LNa (LNa (LNa l6_13 (LNa l6_14 l6_15)) (LNa l6_16 (LNa l6_17 l6_18))) (LNa (LNa l6_19 (LNa l6_20 l6_21)) (LNa (LNa l6_22 l6_23) (LNa l6_24 l6_25)))))
  have n6:1611=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 1611 rx6 (dH rP 1537 92 [0xb0b00110b00e0f4d010e0101101a05fd1dc0b05400b011001141144b0450e1a01050f7c01010101051a1e06a4141e16a64b16b16616e0b0161a6441be66beb1,0x6e216a1e341e041b16b161e161b01e24116e1161161ef504e11141e44e11e1f671e26b1f4061e2fb01e441405f14f1453003750f6805711001511c755f145e1b,0xe5e0bebaba55ba66b13030ba66ba6ba7ba0706f481ba10706c76a1c7161664104300367060b071001c711c76ba6b0b06fd06f6e1b0665bc3003750f7d0571750,0x511551e05c7a5e0bcb155b15e0be5e0c19606b070761e36600b1911300310076c7f3b161f67c756651166363b016f7c3fd0b3f40b1b16b100119669b100f431,0x16bef29161fb0be566566060b066b1b161e52e1b02e0626622f762e112612e1b06b06fd0b6b06b06e2b1616616e144116466446a1e0b12626626621e26a141,0xe24b166b116e230022f490e0410e060e5a001012050011010da0410e850501e1011010011001e20110400410014e10e3101001010e150f4901010ba0eaf0620d,0xa00101504112044030037007211200fd0955e2001ba75e0fd1dc55051505e0ba5f7f30305005750705f0621210e9c410500409090040e15500230013f7f2f7c5,0xe0f060e1100500f190e3104f19540e0b6e16b06e2b0da6da6b1b126216a6166f8066b0262fd0b7b123132fd0b7b068b06e2f696b1b166b11616166fa966b06d,0xac1c16b06e0b16b1166166c1c16e0b1b066b02b1b14144241101e001f81f42f393030711070faafab61e161e43f5313f422f761fac1611a100fd1f4a1b113231,0xa11af3920fad10611a1e0b11b14e11e96b1fae6141b11b1114e111f82f761e6fd1f81fd1f91e16fd1fafd1fb6141e06164e11e5fd1fcfd1fdfd1fefd1fffd200,0xb1fd1fbb11e3fd201fd2021e0616114e11e36b1fd20366fd2041e94e31e561e06616616e11e14e11e3616e14411f671e0611661fd20516fd1fe64fd0b846fd0b,0x8e06166f761616e3fd0b7166fd206661166b16e21b11fd2074b14fd0b966b1b11616e0b16b16e01616fd0b7b11fd208fd1fb14fd0b7fd0b741661661661b1b1f,0xd1fffd204fd0b7fd0b766f40fd0bab1b16e0b1b16b1b11fd209164fd0bb6416616b1166166b1fd0bb6e1b161e14e311fb01e3616b1b166b11e06161e54e11e16,0xb16b161e044116b11611f1404001f14500f680e360e7f14202010207066060baba0ba0e0baba6f19b10066fd040f8066f19fa9656656b15ba15e065b165b6656,0xe1ba1fd0bc66b1b1f166e1f836c1c16da66b1f3c556e4b16e1006006fd20c6630326323f542fd20e66b102b1b0f25b166b1e166b100b1b2b100b1fd20fb1b1ba,0x6baba6e0b13737ba6f06a6a16161660ba070010e81020507ba00ba0e0f4800f060e4ba0ba0505066baba15566f836b1b1060fd0406faf66f196f44660fd0bf0b,0xa0f0600f4a0e3f190fd040050506ba0ba00fd0bfbaf19bafd0405f06ba50e26060505fd0400f1905fd20c0f54fd20f05f19fd0405b6b66e2b1b126266a6e1faf,0xda6166da6dab06e2da6b1b166b11616166f44661ef604e11e14e11ef006b1fd20e61e14001b050eab00520107050]) c l6 n6
  have l7_1:=lSF2 rd7_1 1611 rx6 (dH rP 1737 77 [0x63006320323b160bc700bc00f7d0e410c10e820201020702e2f0b2b10e12e06b1b12e0500363003730c40373311332da36323363c50c50e0b1c3c36c5c56e0f,0xd3003300362866facfd2062266266006630037007261e062da2632f336e1f336b1006e13003671060fd213762da161122ba636b1006ba30037007261e062da2,0x17266c1c16b10066baba3003ba7060f06762da161121ba676b16ba60fd08a010030e1fd2140e410050e4fd08a201020500c4010e61020502600f1f0e2510060e,0x420e3b20e72001604c4342236040637007211200fd0c362266221030e5fd2140e61c701050600f1f0f1f0e4b0062002b22055110220fd0c420e3fd0c42e00e54,0xb140b30e540b10b10b10e2f55b1b1f34b1b10e390e010e7110500640090e44060505002006600101001b2fd045f60b1b1f552fd0450e27070440e274047070,0x7b29b240094e2949010e01ab204b20b20b2b2f6a0a040f1f0f1f0a4a4e033b4e1f84b5f4f0fd2190b4f560fd0c70f854400b4b2e00b2f4b0b4f34fb2b40f57f6,0xbb40e1790d970b20e01010e0107101707fd2200fd2217400b240094e29450e1a04050b20a040505054a40c4010e3fd2140e010c705050f1f0f1f0e4f1f05501e,0x20017100171001e2400470407110014e10100b20e2b20b2001170f8671010104b4435b4b453030b4500750fd22305711001511c7005e0b405f8750e04b5343b5,0x40f4b3b5710fd2250fd22171001c711c700b5e3b2b5f6ab2fd045f4b00b2b2b5f60fd226b50fd227fd228b50e040e040440040fd2290e240e14fb20e34a0011,0xe0a0e01050fd2260e2700a40e090990090fd22a0e240f57f6b0e1fd22b0e4bef29001f86005f8700fd227fd2280e0fd22c0e0fd2210e3470f34fd22dfd22ef3,0x4e0b4f34f344433b4b4fd22fb5fd2300fd2310b44400caca0cafd2320e11101e200170071e101010e2110101400470074e10e1ca0ca070700505e24b443b4530,0x30e07007511b60e2f60f6004b5343b5040fd23237007b611b600f60e0b5f60f60b5e1fd23200caca00b12b142214b6112e0b1b12b10fd233b3b1b1f3cb1f34b1,0xb122fd234b1b1fb300b1b10e11e1b0b04b14b021e0010212b1e00b107070e0f3c565220055225b10e321ba006122fd233b1fd0c92f77b30220b1b1fd23350021,0x1b1f77b12f082b1e022b1e000b1b2004b143fd0cc552250502552230307007211221004223fd0cd2026032040237007211200212b1e02b122fd0ce22b1202002,0xb72e2b1b12e51e32b024212002700700b0211020122002b320202e1fd0cf22b12020b2002b1e02e0b10400f760e3c3200730b420e22b777477b17e247e22fd,0x2360e1270027472b537700fd0c9fd0452e0772fd236b5b5f55b5f6ab5b5b1b1002f342b12fd237b1fb4b102f09c8233f092e0fb52f3422b1fb622c8f6c2e9f56,0xfb7b12b12f342f09fd23df34f3422fd02d33fd0d02e10f8802e000220220e0232e3f262f262fd2372fb522f84fd22ffd23422fd23ffd2402e1b2fd241233b10f,0x4ffd230f56f34fd23f20b40e12c3c523e1c320b12fb602f882fd242fd243b12e0fd2402b42e100220220e030c500b440e0b4b40e0fd21900fd2310e0fd0c70e8,0xfd2450020b4020b4004200b1c50c3c3d7c5c300c3fd2462c3c522c3c3c52c30e3fd2470fd24800b1020b1020e12d702d7020d72fd249020fd24a020b402e1b4e,0x2c3b422433b42fb42f6c22fb32e2772272272322422f262fd0c92fd0c922f4bfd232fd23322fd245fd2492e1b2f892b4fd24cb1fb20e1b4fd24db1f5707f890,0x30e0b40f8ab10e0f6b0e1fd24100b470e4b40e020e43020e020020e220770070e160e77070707]) c l6 n6
  have l7_2:=lSF2 rd7_2 1611 rx6 (dH rP 1233 39 [0x177557fd220770717057fd24f7e20707002770707b227710e1b5c60040e440e310207b5500fd2210e120e0b20010020090e3792002142241101e0012fd250223,0x307110702fd25121e1201e421e021242241101e0012fd2522e00207110702fd2531e021211244211010120202270701e00014e000400f860ec10e1700110100,0x4040e87420e415c84645f0952e155b65223030700721122100c504003b4500fd2230ecb42020102070b430b400f870e970e0422b3fd0d4262662e13003700721,0x12002102fd0c9022b122b14003b520ea202201070207fd254b52fb87002fd22520e11a002b5fd256fd22620e117001b5fd257fd2272f890fb820b5300f890e02,0xe020100b50e2fd2280e3d70e3b2007023002020e0b50e4b20e620040e0101440e3fd2290e44fd24c0e310fd25600fd2580e0f6d0c6fd25afd25b0e1fd22a0e4,0x40fd24df8a0e6fd25740e030b4b400f760e1fd22b0e3c30e0420e3fb84003b4b40e3fd22c0eb20102070204003b520e840e220e22010702024332442b12f7622,0x442e00fd25c02e102121122fb1b06dcb3b3b0602b00d9633b233b33b33133b03316b333f083b3303d9013b3b3b236b35b33b2f0e3b72b3b73b23fd0d6fd0d7fd,0xd7b7fd261fd262bb3303e0070b3b3b2b00b303b33b33003e11343a3fd26135304033433fd2633e3430033fd2623b33bbfd264bbb7fd26314a3043313e0093e2,0xbf33bfbb3b73e0090400fd0d800fd0d800fd0d800fd0a8040a0505300330034e29450e1303030303030303054a404e0040e620e1a0020300595090ea20e1c30e,0x430bb5400bb0e740e32001307231053030037007313200335500bb52745e0fd2655505053e0030e0707021210e090010e7110500640e54060505d9d99044010,0xe0104101d905fd2650d953003400cf4e29450e130303030a040505054a44a1fd0d9fd266a1211a211a2fd2674fd0dafd2684434e03a23a3fd266fd267fd0da1f,0xd26911a313fd0db3223e0132e0440110300370071131e8414422441101013e003070701e33e000370030e0fd26a00fd26b0e1c40010e8303030303030307006c,0x50300330032c3c522c3c520e3fd26c0fd26d00b60205020e130303030303030302e13b433730fd26a0371330c40311331133c7a3553e155335f8b3355053fd26,0xf031353553b433730fd26b0371331133b6a3533]) c l6 n6
  have l7_3:=lSF2 rd7_3 1611 rx6 (dH rP 958 8 [0x5f3c055015b35e3225522553b43e1733713e0553f8b33553e02b733b7b73b3b3b0b7d9d9335fd27033bf3fd271fd261bb33533bf3f0e203b76f0e6b3b33e0b7b,0xb3bffd2623fd270fd0d9a4bb3b7bb3b7fd0dcfd272f783dc3e0b733b2f203e1b3b33e0f783e1b7f780bb073b70bb33fd2713fd0d6fd0d60b2fb1fb1fd273f0ef,0xd274f0efd275f0e00dcfd276b3b7b3b7b0fd277b0b0b7b3b3fd273fb1f0e0606fb9dcfb14101010bbe1404bbe0fd279bbfd27afd27bfb13fd27c3fd27d3bb403,0xfd27dbbf0efd27ebbfd27fbb7bb1070fd280fd2811010c71c7133f0ee0bb0f0e0f0ebbbb404bbe03fba3fd2833bb4030fd2837070b61b6133fd274164b61b61,0xfd27516bafd0dcdcb31630b7b7b3b7b3f0e6fd0debbdcb3b30fb1b706f0ef61b3bbbb0bbe0dcfd284bbdcfbbbbfd286bb773b73b73bb43b7330707fd279dc330,0xfd0dcfb1dcbbb7b7bb77fd287bbbb0bbfb9bbfd27abbbb77332232323fd0dcf0efd288bbbd3b732f203dc30b23e1663e2fd289300b700f20b72b7fd0dcb7fd0d,0xcb7b7fd27cfbab7fd28afd28bb7e2fd28cfbc3322b73033dc323c63e203bb10b2b33e0b1b13e000dc00fd28eb7fd28fb7e1bb4fd079b70b7fd27dfd283b7f78f,0xd27efbb410a0a0fd27ffd2864fd290dc1031007b7b7343bbbbdcbb0337bbb77fd280bb0bb307040e81020507bb0bb500fd2810e2bb054b7b72121324bbb7fd0d,0x91fd26622bb241fd0e00370030e1fd2910ea303303070302200b3e0dc33fbdb3f8cb3b3f58fd295b3b3bdb3b7b7fbefd2970630103001fbd3b3fd298f8db3bd3,0xf8ef59f5a3b53e071030d973001313c73bbb53e2f6efd29e33f8f3b3f9033fd2a1f5b33fbffc00b3303b533730fd2910371313b63bbb33b33b3b33e0fd2a5336,0x1313b6f8cfd2a6610631f58f91b3f923bdb3f770b3b30b3b30b3b311b3f00fd295f00b3fd298b3b3f91fd2a9b3b3fd2aaf59fd2abf0e3b7f91b7b7b3f0e2200b,0x3b3f91b3b7b7f6ff5ab3b3f8db3fd2a6b3fd2afb332773e0bb33bd3fd2a9fd2af33fd2b033fd2b1fd2b23e0b7371733b573373bbb33e1b7b33f6e33b3b33e023,0x343b7f26b7b33fd0e13e1b3b733f933e0b733f78b7fbc22f78b7fd2b4b7fc1b733f11f11f8ffd2a5f92b7f94b7e0011a300af90fd2b0fc2017001fd2a1fd2b13,0xf943bdf5c3b533733773311fbe3f8e3f5b33f59fd2b933fd2b23e0f953f5cbb3b73b7f5c3bb323377f96f5a3b7f5c3fd2973e2fc23123132b73b76506355b3fd,225686195]) c l6 n6
  have l7_4:=lSF2 rd7_4 1611 rx6 (dH rP 1184 124 [0xbf700bf33fd2bdfd2be3bf3dcb3fd0d7b0b7e0bbd953e0bffd2bd3fd2bf3bb5bf3e0bf3bb3fd2be33b73bf3b7bb3fd2bffd0e2b74b723b73323b733b8b733b3,0xb73e74007bf500fd2c00ed20201020704bf405bfbf53003750fd2c005711001511c733bf5335e0be550505e04bf40bf530037007511b63e1233233b2032b1230,0x20e023e22300b0b0b3b311fd273fbd44f2ccfb3b2b3cffd2c1b3b23344fd2c2b2b0e1fd2c3cfb0b0fd2c4cf22b0b0b6b6fd274f8cf45f45b3b0b33b7b7b0f45b,0xe0cb22b0b0b3fd275b3f58fd29555fd0e5fd0e5f08fd2c5b3b7b3b7b3fd0d7f093b7fd2c4fd2c6b0e344b3b333b3b244b7b700b3b3fd276b3b3cffd2c1b3b3f,0x45b3fd2c5b322b0b7b0b7b7b3b7e044fd0e6b7b3b7f09b73fd2c2b3b7b7b3b7e1fd2c7f97b7b744b7b7fc3b7fbefd2c3fd2c4b0d7fc3b3b2fd2cab3fd2cbb0b7,0xb7fd297b715515fd2983635f70f08f983b2f9933fd2cf533b2fc433155f8df9af5d11b3b33b33b3e044003b33b31b3b31fb9b3494b333a44ab3f70b3f9a4c43b,0x3f98f5dfd2d3c43fd2d4fd2d5b7fd2d6b2f9bf9cb7f7906f430015f8ed90fd2c3fd05db0d7fd2d4b3b0605f59300fd2d9fd2c4fd2d53b2a40fd2da03fd2db43b,0x72f5ab7d90301fd2dc3b23b3b303d9707317d9d9373e0b243fd2dd3003e0001313c73fd279353b20b2403b23b2343a3b23b233933139fd2de3493b23cf34434a,0x3fd2df3fd2e0b2e031fd2dc3cf1343a3fd270fd27a3f6efd2bf494cf4e2949a44acffd2e1cffd2e2a4a400fd059fd05911fd0e8b2fd27bfd29ef2ccf44cfe0b2,0xfd2c1fd2e3cffd2e4cf33f45cffd2e5cfb24b244fd2e6b23b43343e2fd27c3e143b43b4b433fd2e73e0c4c433433bf3b3fd2e833fd2e9fd2ea33fd2ebfd2ecb2,0xbb44b2bffd2edbfbffd2eeb2443300bffd0e9fd27df8fbfe0f79fd2efbffd2f0bf00441001441e0a4a34d9030145fd27ef90540404e1fd2e3fd05c4434344fd2,0xe8fd2efa4a4334a00441001be11be35f8bfd27f3fd2a1f5b53fd2f1d9030d9fd2f240409e1fd2e4fd05d443fd2e9fd2ea3fd2f03fd2f3fd2f43fd2f5cfe0b044,0x3310015fbf300fd2f6fd2e1fd2e5fd2eb3b2f99a40fd2f703fd2f843b2fc4105fc0fd2e2fd2ecb33fd2f933b33b3b33b43343e2fba3e143b4b433fd2fa33433b,0xf33f79caf79bfcabb44bfbf443300fd263bffd283fd2a5fd2fb2b7a2fd2a6b74fd0eab7fd2fc43b74465b33b2b0b34b240fd0eb5052030037007211225110535,0xe2b3fd2fd2b732f91b7fd2a9f08fd2fe3b21fd0d73fd2ffb3f70bab3fd0d7b7fd300f79b1b1b3e5f3cf3cb3b3f98b3b7b7b3e0f79fd2d5fd303b7b3b3f926bab,0x363fd0d7b3b2b7b336fd2aa660fd30403e0b260015fd2abfd2c6f99fd3033fd2fdb7e01b3b72b3b33b7b0b320b240660fd0ec340b70370072112f0e11bbb330f,0xd0ecfd0ecf0ef0efd2cff0efd2fbf0efd2fdf0efd305fd306b3b7b3b7f0e3b70b3b701300fd3075f6ffc43fc53b2fd309fd3053fc533b7fd2afb73b71fd3063b,0x3f9ab7b3b7b7fd0ceb7b7b3b7b7fd309b722b7e3f5db3b7e13e043b233433b70033fd2843e0fd08a3fc63004e0a44fbbfd2b044fd08afd08a3e1b7b7334a]) c l6 n6
  have l7_5:=lSF2 rd7_5 1611 rx6 (dH rP 1483 54 [0x443fd2863fd2b1fd2b2fc7fd30c99d7fc63b73b73f71c33b7443e023343e0b73e04b4b733fd30f3fd31033fd2feb733c333b733b733433b7573775fd2ddfd0,0xed33b77bb3773b73737e037e03370337e0b37fd2de773343e243b3c43e1c3433b700b73b4b7337fd0ed3b777fd2df773bb3fd2e077bbb7e244bfbffd0d7b7bfb,0x7bfb7443312323bf33b70e06303e00033fd269323fd288323c30d7c50c3c33b3b33e5d73b73d73b73e3b33fd3123e1b3b73b433fd31333b733b7cdb73e023e0f,0x933fd0e133b73e0f093fd312c833f09b73b33e0fd3153e0fd3163b73b73b733b3b733b33f0933b3b73233b03e0b73e1fd02d3fd0d0b733fd31733b733b73e02,0x3e0c333f9333b73e0c33fd313c533c3b73b33fd315b33fd3173e0b3b73e0b73b73b733003e3fd28a33b4c5334b4b43fd2d33fd2e7b33fd2fa3c43c43e2fd31a3,0xb73f713b7433b7c3d7c33b33b33e2fd2683b73fd272fd28b3f93b7c5c3c5b33c3c53c5c3c5b7c5c3c3c5b7c33fd31bfd31cb3fd31d3b7fd2fcb3b7b7fd300b3b,0x73fd31e3b73f713b7e23e1c33e023343e0b73e143b4b7b33fd31633b3b7433b74fd0effd2e8fd31a43b743fd0f0fd2e9f71bfb7003e5b4b433fd2d43fd2ea33f,0xd2d5fd31f3e0bf3b7b73e0b4b7f5eb733b73003e7b7300fd0d7f79fd0d7f79fd28efd2b444b7b7fd2d6f79b7b7f9cfd32144b7300fd264bfbbbffd28ffc144f9,0xbbffd2edbfbff9cfd322b7e144b73b744fd2efb733f94fd2f0fd3230b7a122fc2b760011a37bffd2f1fc7003e0bf3310133fd2f2fd30c4bf0e1bfbf066030037,0x721122bf11733bfe13e00603b25fd2b9fd31f00300fd0f0fd2f3f713bf00304033003fd29033040b4b4b33c433b33fd2f43e1c333433b7b7330f9500fd2f5f,0xd3240b732f5cb73b7b7fd324413b703e0b73300bb40660bb340b70370072112bb11bb337bbbbfd2cafd0f1bbe13b73b7fd323bbfd324bbbb3b77336006305f96,0xfd2cb3b2f5e134323313e0133b73e0434e1b03c43e3fd32533433b70f2c400f2c70e760040e0f720e2a0105060e11060b0070e8102050200f7200601e1ba54ba,0x45ba55b150601e155450405fd3271e00105161004bc54500b1450fd32805441001511a001e1bc5b155b11e15e0c11106604066b3b1b1b50064090e540605050e,0x210e410e01400f2c70e040400f2c0fd3290e650e140e1f7201050e0f45050aa0014050504b445b4b43355b455b5450fc80544150fd0f2051b9511a003305505e,0xb405f9d50e070e0400bb0e250e4bb0bb0040e1f9e0e1a001b504b5b5455344030d941001a11a0033b5c9b5b5335e0005b5b3f9fb50fd32efc9b50e1bf040e2f,0xca0e040e210a050bf70e550e0bf0540041001141e2414e10e110100a001050f9f0101001001010101e5011a04009400c24e294599fa00e1a0405f9d0fd32efc9,0xfd33200d90a040505001001054a4a010414e010e0ba540400ba0fd3330ea1050040e1fd327050e1a0a0010410e0bcfd33400440e4fd3280e040e010a0110e0,0xbc50e41050c10e050ba0e81020102ba0e0fd3270e2b6bc0e0fd3280e3c10e6201010400b43040e0b450e3fd0f20e450040e120b40205001c5030e0fc80eab420,0x1020400b4b4050e0f9d0e1500550e370e81020502bb0e0f9e0e2bb]) c l6 n6
  have l7_6:=lSF2 rd7_6 1611 rx6 (dH rP 690 24 [0x30eb202a00110202002203002f9f3002fd32e53250e0204b50e2fc90e7b20020200b50ec270e0fca0eb20102040fd336fd33740100fa00e5401060e8201010,0x4060e2c1050e03003030e3fd3320e530303030e130e1190e5440ba00ba10e520e610201020e0b63003030eb30303030e030fd338f092fd338a112441e3071101,0x17fd339fcb4e01e041e03030fd33bfd33c10101151a1fd33d1fd0f41313a53fa1fd33b071fd33fa001fd34041fcb313afd33cf9f3fd341fcc1010a0741e0414e,0x1a010fa1fd341fd343fcb10101e551a1a10101e2fd3441fd3451313aa001fd3464313a010a1fd3471fd33822fd348fd348c33132fd3395771fd3494010afcbfd,0x33b1fcdfd33cfd33dfd345fd0f4130303030c3c3c52c52e0c3c3fd34cfd34d06063030883030c5c52882fa116010060707fd33f70fd34e0a0302e2aa322fd0f5,0xfd340fd346fd34722fcd332233fd34f22b5223030fd34f1fd341fd3482e03032320106fcc7070fd0f41fd343c330303030340343410103e2700731303a3013fd,0x34e35e2befd0f64e11955f735e0be55fa25e09554e15e4b6fd0f74e115f7455954e15e0b6fd0f85ba55225e0622565544542e062e052242e2f362b526f73f742,0x5fd3532f62324fd353bdf01fd0fc3b75e0f4efd0fd4e155fa25e122fd354595224494fd3550fbd4fd3564fd357fd358fd3590fd35a0fd35b07fcef752f8cda8f,0xd35e2b02f00fd35f2f58f00fd3602f09f00fd0e52e1fd0e5fd361f27f27f00e0fd362fd295f00f3dd1f00f00fd363f00fd364f00e0f3df09d1f00fcefd365b0b,0xfd0e5020b32fd35ff128b32]) c l6 n6
  have l7_7:=lSF2 rd7_7 1611 rx6 (dH rP 1447 3 [0x22f12d1fd366bd02e2d1d1fd355f0bf75f0b66bdfd367fd36800bdb2002fd0d60fd362fd36ab3bd48fd36b0707fd356fd363fd3670b370bdfd0e6442e1f098f0,0x98d1fd357f358866b48b580bdfd36a08fd36cfd36d8844dcfd36e002240b3224224dbd1b5b4fd36ffd36b4e002442e1fd358f0b660e1fd364b0fd368bdb3840b,0xdb34802b3b30603fd359b3fd35eb3b3fd360b3b330b313b30bdb3700721122440fd370fd3712fd0de0220630300370072112b3dcfd35ab3e0fd373fd374fd35b,0xfcefbed34fd370fd373fd375fd36b7fd376fd3778fd378fd297fd371fd374545fd379ba51fd37a81541ba40bae0f46554545bafd37bf00f00fd37cfd298dbd1b,0xab0b0bafcfbae1fd37efd37f1c21fd380bababc84e01140fd38144f145fd382bc51fa344d1dbfd384bcfd385bcbcfa3babcbc44b0f14bcbcbebe55bcfd386fd3,0x87f8dbcb0b0bcfd388bcc1c1115fd3896bafd38ac264a4b00fd38b44bc40fd38c6bcfd38d6c21bc503003760fd38e06717600611c711c714406bc6bcb16b1f16,0x6b16e0bc66c1c166b0b0fa4fd3900fd37bfd3860606fd3910b310dbd1f3566fd392dbd10e0dbd1fa4dbd10fd355d1f0bb1b1fd391bdd10e2603b3fd37cfd3870,0x13001fd393fd394fd3955fd396c2fd379c2fd3820606b0810b001494c2fd062fd062559fd397c2fd35bc2fd06b44a44ac2fd389c2fd38cc2fd398c2fd399d3d3,0xfd393f8efd39afa41c21fd39bc284411fd396fcffd3880606b0c20b04154fd39cfa306da41001baf46554ba4fd39dfcec2babac2fd38dbcfd39efd394f59dbd1,0xbafd39ffd3a044fd3a1441141448bad1db8bc448f142e1bcbcc1c1fd395f5a8bcfd39c06f06da4fd0951bc41f06fd38060fd39b0bc0bc010e61020401600bc0e,0x3f06c1050e3bc059944b0c244f13fd3a3f13fd3a4fd3a507fd3a6fd3a70fd3a8d979e0fd1004545e0c2c2fd3a9fd3aafd3abfd3acfd3ad30fd3aeb23fd3aff6e,0xfd3b0fd3b1101044c71c714e0fd3b2fd3b30fd29efd356fd3b407fd3b5a4fd3b6fd3b7fd3b80fd3b905fd3ba4dbc2bffd3bbfd3bcb23fd3bdb45344b4e2be55,0xfd3bcb5fd3beb4fd3bfb4b4fd3c0dbdbd1fd3c144fd3c2bfb4fd3a90fd3c3fd3c40b4f35fd3c5b40fd3c6f9db40e04fd3c7fd3aafd3bbfd3c80fd3c9074fd3ca,0xb54003fd3cb44fd3a43034f73fd3acfd3bc3b2fd3ccb5fd32e34fd3cdb54fd3bcb4b5b5fd3ceb5fd3a5dbd14e00b544b5e0fd061b5f73b5b5fd3abb5fd3adfd3,0xb3d1fd3cf00fd3d0b2b5f0bfd3d1b50fd3d2fc9b50e0fd3d34b4b40f8ffa507fd3d54b440fd3cffd3d63fd3d7fd3d833b403b43b43e0730fd3d903713001313c,0x7343033fd3c833b3fd3da33fd3dbfd3dc33fd3ddfd3defd3c7fd3aefd3c3fd3d60fd3df074fd3e0c2fd3e1a4b53fd3cb4fd3a8bb0fd3affd3c43fd3e2fd3e3fd,0x3e43fd3e544b43fd3d00fd3e2fd3e6074494e3fd3e74e0545a4fd3c5fd3d1fd3da0f900a4a4fd3e8fd3e910104e2aa141414e0a440414aa044bebe45495fa255,0x9e0fd3eafd3ebfd3bdfd3c9fd3ccfa5fd3db0fd2a10fd3ecfd3a4c2fd398c2fd3ed1010c2b0a4a4be1be14e3990904114949494c24fd0624e0fd06299fa24994,0x9fd3eec2fd3b4fd06bc2a44afd3d7fd3dcfd3dffd3e3f5bfd3e6fd3effd3f0fd3f1fd3f2fd3a5fd3f3a44ac21fd3f4c21fd3f5c2fd398c2fd3eda4a4a44a449e,0x4419fd06e4545e09fd3f6fd3ebfd3c6fd3d2fd3d80fd3e40fd3f7fd3a8fd3f8fd3f9c20c20c2b044a4a4e7154fd3fafd398ba01fd37afd3fb10a41001bae0f4,0x6554ba4fd3fcbafd3b0fd3b5c2fd3ddfbfdbd1bac2fd3e8bafd3f8babafd3fdfd37f1c21fd3febcfd3fbfd3ff44fd400441141fd381f145fd3edbc01fd3fb44d,0x1dbfd401bcfd385fd3fbba44fd06ff14bcbcbebe55bcfd3b1fd3defc0bcc2fd3e9bcfd3f9bcc1c111fd3fafd3f40bafd38ac20a4fd09510baba0e9ba0500f480,0xc70a0010150fd38bbc41f06fd3f50bcfd3fe0c20bc010e3fd38e0e010c704010bc0bc0e5f060bc050c105fd402b05fd4034bffd404fd405ca335f35fd406fd4,0x7f35e0b4f35f3544b4e0b655fd405b5fd408b4fd409b4b444fd40abf0fd40bfd40c0b400fd40dfd40e4fd40ffd404fd410070b54003fd41143034f74fd4053c,0xa3fd412f0bf0b4fd413b54fd405b4b5b54e00b544f0be0b5f0bf0bb5fd063b5f74b5b5fd41400fd415cab500fd416fd417b4b40fd2a570b440fd414fd41833fd,1049]) c l6 n6
  have l7_8:=lSF2 rd7_8 1611 rx6 (dH rP 774 38 [0xb303b33b3b33b403b43e07007313b63430fd4103e0b0fd41afd40ffd40bfd4180704fd41ba4b53fd411fd41c4bb0fd40c3fd41d3fd41e4b43fd4150fd41d70f,0x6e10f060f0694e019fd1014545e0fd40dfd416fd4190fd41e044a4a4e000f0600f060f19040e240a05f0605f0609040e240a050440094e2945a0405fd40e0fd,0x412fd417054a4c1e08c18b0b022c1c122fd41ffd2a6c1e3dac11fd102c1c1cbc12e0c1c12c1622c16c1da11c1e1b1f166b1c1e26b4b6fd1036fd42044fd1034e,0xb5fd104f75b1b161fd41f313b62e0552255415e4fd4215fd42255b655baf00f00fd4238b0b0bcba2e155fd424f91fa3fd425c1c1518146fd4216b0225526612,0x6611fd0bc656fd0bc56b1b1f1666c1c1665f3db06fd426bab356fd427f00fd428f3d0bab3b0d1fd429f3db0b3bad1b0fd422fd35fb1b3b1f12b5b1f00f3cdbf9,0x2061fd4245ba3ba30b35fd42bfd379fd42cfd42d014ba85044ba0ba045fd37afd42506fd42d105b65ba55fd3615e1fd42e5e0f2755b655baf00f00fd42ffd380,0xb0b08bafd0bcfd10266fd0bcfd42efd430fd431fd105f16fd38dfd432c1c1fd0bcb0f00f27fd2a9fd433fd434fd435fd4360f3db0f24d1fd37bb30f3db0fd430,0xb44b3b4f3c5f3cb30b30b31f00f00fd37cb3b3fd424b3b350fd394fd437fd427f00b0fd438fd106bafd439cbb00b3b0fd0c3fd429f3db0fd0deb0fd362fd431b,0x3fd43bfd107b5f27f00b3badbfd43b05f3df27f3d50b3f3dd15bafd43cfd428f3d0bab3d1f27f00b0f3cdbf00fd2aa0fd42bfcfb0fd43e044b0fd38044f06fd4,0x3f05bafd440fa3fd42cfd39fcbb0011ba85fd37efd425fd39f044babafd441bcf24fd442fd39fba4e1babab6b655fd365c2c2bafd37fbabac2fd432fd437fd2a,0xbf19babafd43f5fd3814fd423810bc41070f27dbfd443bcb32b32d1b323b003bd3fd4242bcb38fd444fd382fa31f00f27dbfd446b0b3d1b0b3b3fd4238fd384f,0xa3bc44bc855c2bcfd385bcbcbafd447bcbcc1c1fd448bcfd449f24fd44af6fbc8bcfd44b44bcf14dbfd4488fd44cfd2affd44dfd44ed1f24fd108fd386b3d1b0,0xfd109b3fd424b3b0b0fd446b3fd44afd39582fd0ceb300fd387b3fd41fb3e0fd070fd44ffd443b0fd450bcfd4518b0b3fd4522f16b3fd453b0d1b3fd105fd453,0xf14fd444fd388bcf14fd44bf06ba456fd421fd4545b6fd455b0b04fd421fd456dab0b05fd1066fd457fd458fd459b4fd45a8fd45bbab0b0fd422b1fd45cb1f12,0xbdb5fd45df36fd45e60fd45c3fd45ff62fd460]) c l6 n6
  have l7_9:=lSF2 rd7_9 1611 rx6 (dH rP 1039 33 [0x6b0003b0fd4593bd3fd461fd0dbfd4625fd3894fd463a4ba4b0fd09554fd464a4fd454c26f06a4fd095144b00ba07fd38af0606fd463fd464ba0ba045f066fd4,0x56fd465fd466f190f06fd467fd464f190f060bafd0bffd10aba5ba5e0f06f060f06f06606fd456f83fd45afd45dfd45f0fd4610f19f19fd040f19fd040f19bab,0xab6cb6afd4654b0b6dafd455b06da4fd466b014e11414e164644b0b01b01616dadafd45bfd45efd460b1fd462b1441414e0fd38b4fd42f60bc0bc4bc070d1fd1,0x5bdfd10bfd1056f35fd469fd46a4bcf16b1d1bdfd087b1f0bfd46bb13b000bd3b36b0fd4306fd46b0b0f163bdb3f16fd431fd46a4fd39bbc4fd38cfd38dbcbc,0x4fd46c60100bc0e1fd38e0e410c1050e620101040826e2006006fd0ceb1fd0ce66b16e1f356b1663032b0f16322b56b1f0b602f0bb166f0b2b1b16060b200b1f,0xbb166b1fd087b1e0f0b668fd436303006fd46d03fd46e2032fd46fb5832e0b5fd470fd471b402e2b5b5bdfd46d66b5bdfd472b500fd47300bdb22bb0fd474fd,0x4753bd2fd4720fd2b0a8fd47602142d3fd46f0fd2b1d3fd4770c3d392e19fd478d3fd46e443d33fd474fd2b2d3fd479d3d33fd47a3d3d3fd47bc3d3d34497b4b,0x4442e1b4b4fd47d8fd47e8866b4b4b580bdfd4750b48c3b4b48b40044dcbf22303224224fd47ffd436b5b4b5b54e002442e1b5b5660e14fd473bd3fd47ab440b,0x433b403e00603fd433fd44d3e0031330bd37070fd47633fd4773e013234302bb03206303003700731323bb33fd434fd44e33448dbdbd188b58b4c3448bfb4b42,0xe1b4b4fd480fd48145fd3a375b54707fd482407045fd3a4304f24b54dbd1f24b4f24b54e07b544b5fd08655fa4b5fd3a5b5b5d3f13b5fd483b447fd4840355fd,0x3a6b0fd1057fd486bda4b50bbfd0a75e07fd3907fd3a7770717067fd1057e00707e10707b227a77171b57fd482bb7fd3a83054fd4887fd4894b407bf7bf07bff,0xd10c55770607707e0107e0fd48afd48b70707e01727744770b4b577fd108fd3a9b5f240807fd48cfd3aa70b503b5b4f24077fd3abbd0e04fd48d0383fd48a5fd,0x3ac35b58fd48eb5fd48fb50b5f12d1bdb5fd48477fd488fd48bb5fd07755fd391b5fd3adb5b566b500fd490fd491fd48007fd48cfd3ae704b534fd48dbb0fd48,0x13fd489fd3af3fd492bdfd483fd48607fd4900fd49200b20090e24050e590e05fd4912e04422014144b0b0b1b1bdbd004400441144224041224224b0b0b5b44e,0x201412e144b1b10e11142440441402440606b0b0bd4303070704421234414402402206603003700721324e1b0b04e12e51413244b02e03342332e01142424fd4,0x9321412322fd493b0fd1054fd49524e03]) c l6 n6
  have l7_10:=lSF2 rd7_10 1611 rx6 (dH rP 1092 41 [0x2442440212062fd1052230307210702fd4972e1021212e14432414324406023030227070212022122422322442e0fd10dfd4984e12e45fd3bafd403dbb0fd49a,0xfd49b03b4fd47bb483030b443070c3c322c52c5c32822fd49cfd49df1dfd426f1d80606c3d38fd49efd49f8fd4a0d330fd4a1d73fd4a2f9308fd47bb4d330308,0xe12828c5c52e1f20e0bdfd4a3f3d8f3d8f27fd3bbfd4048fd49afd49e88dcfd0798bdf20f20f2632202f12f12fd49fb5dc2e0f26fd4a6f262b5b42f20f262e2f,0x128f128d1fd3bcfd405668fd49bfd4a08e0f23f23552b7fd106fd4a1dcfd4a9f26324f202b7fd107fd4a2f23fd4adfd10ec2fd3bdfd47b430308f12d166f12fd,0x4affd4b066c8f09c8f09e02e18f12f128f12c88fd4b3fd4b488c8fd4b58e2fd4b62fd4b7fd4b82fd3c0fd4b96655f12f09f09fd4baf3566fd02dfd02dfd0d0fd,0xd02e18f128fd4bcfd4bd88b0b08fd4be0fd4bffd4c00e0fd4b3fd4bcfd3befd408fd3c0f35fd49bb48b40e1c5c3c5c3e02e1f1dfd4af8fd4b4f1d8fd4bd8fd4,0xc1fd4c2668fd49ffd4a0b4b48e2fd4c30fd4c4fd4c50e0b4b4c5b4c5b444b4855b4fd392b4fd3bff1db4fd409b4dbfd4c7dbfd4c9fd4cab4d3f24b4b4b5fd4cb,0xfd4ccb48b4fd4cdb48b4fd4ceb4fd4cf44b4bfc5c3c5c3c5d3c3c5c3c3c5c3c5c3c5c3c3c5c38c3c38f1dd3d3fd075f1dfd4d0fd4d1f1dfd4d2fd4d3f1dfd420,0xf1d8f1dfd457f1dfd469fd4d4d3f24b48d3fd498d3c3d3fd4d5fd4d6fd4d7d38fd4d8fd4d98fd4dafd4ceb4fd4db8fd4dc8fd4ddb4e0c3c35544b4b42e1fd4b0,0x8fd4b588668b5448bf7fd4defd4df7f20b42fd4b6fd4bef23fd4c3bfdcfd4e0b2066bfb4dc00fd10f00fd10f8dcfd10f2288fd3c2fd40a8dcf23882e1f20bdfd,0x4a3fd106fd4b7fd106fd4bffd070fd3c3fd40bbdbdfd4c4fd4cbfd4d5fd480fd4dedcfd079fd4e2bdfd4e3bde1f26bd240fd107fd4d6f23bdbdfd4e5f26fd4a6,0xb5b44bdf20b7e1fd107fd4b8fd107fd4c0f16fd3c4fd40cfd459fd46afd4c5fd4ccfd4d7fd481fd4dffd4e0f23f23fd4e8fd4e9b4b4fd4eafd110fd3c5fd4cd4,0x40fd4adfd111fd3c6fd4cebffd4e80b4bfbdfd4ebfd112fd40dfd4cffd4e90b4b40e050e5b40b450e2fd40e50050e0b482fd113fd4dcfd1148244bdfd4ec8fd1,0x15fd4dd42e0f01bb220bb41bdf27fd3c7fd40ffd427fd443bdfd48cbdb7fd4a3bdb7fd4ed00bdfd4eefd4effd4f0fd116bbbbbcd16030fd42806fd4ed80fd4f1,0xf26f203f20f206f27fd3c8fd4100020fd4f3bdfbc33fd4eefd3c9d3fd4f4fd4f54374b58b5fd4ef434b50707fd3cafd4f5702fd4f08442a42100fd0d9a12282e,0x441322f3afd3cbfd411fd42922fd48d22fd4a6223fd4f632fd4f72332e2b52fd4f8b543030fd4f64f203fd353823f263e113e0f20f26f2663e0b3b33e2233fd4,0xa920f23832f11fd4f7fd4f8430b54fd4f9fd3ccfd46f30fd4fa030230830073040320b5fd412550b52424a2e182323122a12b52e0f3a22fd4a62fd4fb22b52e0,0xf3622b522f3afd3cdfd4132fd48efd4fc22d12d1f12d102e0f240fd48fb580e0442e1b5b5dbfd4feb5f24b5b4b5f24fd4ffb54e1fd500b5fd4fa7b5fd4fbf24b,0x50fd3cefd47000242b5fd5012e082e042e04b4b40bdbdfd4fcf26b58bdf26fd064fd064f26fd353f12d1fd3cffd414fd45cfd46bfd502fd484bdf23b2fd503fd,0x504fd505bdfd4e322f110f232fd506bdfd507bdbdf262e1fd3d0fd4150b10b170702fd5082fd509fd4ff440b5b5fd50afd3d1fd4720e044fd4f9fd3d2fd5030f,0xd50bbd044fd4830fd484bdfd416fd490fd50400b5]) c l6 n6
  have l7_11:=lSF2 rd7_11 1611 rx6 (dH rP 791 115 [0x7050b50b50e4b20e0b50e3fd4170e1fd4910b54aaf362fd508fd50cbd4e1f362f36fd509806bad10ba060fd2b4fd3d30fc18704b47070fd4f12fd0790f26d9f1,0x1d3b4b4fa5f947fd4f64f20f20f26f23fd3d5fd50203fd50f30b443070fd4edf200fd510f263f20bdb1b1fd3d6fd418bdbd0020fd512bdfd513bde1f26bdfd3d,0x7fd50f4b443fd5153b44fd5163fd3d807fd5030407bd33fd419040fd504fd515f62b44b42f623a03bd31a0330300300fd3d90ea30e030330303030332fd3da01,0x300afd517fd3db010430073fd518b43b43fd3933fd3dc33fd394fd5193373371373e0fd5180403bd3043fd518fd51afd39543fd51b3fd5183b43b43e277fd517,0x343132bcfd0c36030fd438fd4500606fd51cfd3e1fd450fd51d60f16022f612f612e0bde00bd0fd51efd51f7070fd520fd1172fd5212fd522dcf61fd4eefd3df,0xc2fd51ed3fd5234fd524a4374b5fd480b5fd4efc2fd51f4fd525a43b0fd3e14b50707fd3e0fd41bfd524fd5257070fd526fd527fd525fd528070722bb2bb2e0f,0xd439fd4510606bde00bd0fd529fd1182fd52a2fd52bbbbb2fd4f0b0fd520fd52c4fd529a42a41fd521fd52d01fd52aa1a0302fd0d91fd5221fd52ba122441212,0x4242e044b0b00b10b1bde00bd04470704e0fd4f6fd52efd0fc3fd4e532fd41cfd52f03bb47030fd52ef204b53f783fd5102fd0790f263f11f78bdfd51322f78d,0xcfd531bdfd532bdb7f23bd3f11f11fd3e2fd41dfd43bfd453fd533fd534fd535fd119fd4f7fd52f4bb4fd3e3fd4743fd533fd536fd5373bb2fd4813fd5340470,0x4fd3e4fd4e83bd7403bd3fd41efd492fd4e9fd53724a4afd0fcfd535fd538b521a303a3bd22a1fd0fc06bad10ba03fd5060fd531fd3e5fd5070fd532704b470,0x704d334b4fd3e6fd53374b4fd5393fd534482fd53524f62fd5080a3020fd53a1a4fd5092442244220141b04fd3e744b0b066fd4eafd50a004e000fd53b44a114,0xe0f1984a4a4e028424422fd517fc244a4e0a419fd53ba440a40e520e1a01440040e440058504fd3eafd53c0e02fd53dfd53e28294220441fd3969fd3eb99fd42,0xbfd444fd4adfd4f9009e000fd53f4e1bc410705fd42cfd354dbb0fd3ecc3b443070fd4f4fd4fa0330fd5408d3d34e12e19fd53cfd518f5c4491]) c l6 n6
  have l7_12:=lSF2 rd7_12 1611 rx6 (dH rP 1113 30 [0x8145fd53f040e410e11950090e5440f4efd541fd542f4efd0fd54e0fd3979fd3ee99fd543fd544fd4789fd545fd5469fd5479fd53c4494fd5434fd548fd398fd,0x39efd42da41e048fd544fd399fd39e144fd39ebad1dbbcbc44bcf14bcf4655bcbcc1c1fd519fd2b9fd545fd10ec2fd3effd47b437fd4793fd549f24344b4b4f4,0xef4eb4fd354dbfd54adbfd54bd1fd39ab4fd3f0b4b4f24b5fd4d4b4c3b4b444b4bfd3b4e0fd523fd536b4fd54c4fd54dfd3f1fd549fd4f5743b5fd54e4fd4f87,0x4fd546fd3f2f2434d34b4b4fd3f3d3f957fd54ffd39bd3d344849fd089559fd547fd515fd537fd54cfd483449458064ba0ba04fd5402b5430308308fd54044b6,0xb655bc8fd376c2babac2fd46cdbd1baba4e1fd51af96f19ba8b5d3fd51b4383e0442e1dbd1fd377fd11ab5b58b4b5b54e1b5b5fd516fd539fd11b04fd3f690fd,0x53f4bc46070fd43e60fd3f7b443070fd50b033044fd53f4406f064b00ba07fd54f0babb47030fd4eb300ba700ba0ecf060010205070e2ba0570030eb30307030,0xe0304e22842e0b08dbb0d14e184fd5514e1b4bf44fd52cfd53884f62b4a3a30fd50cfd52d3f621bba303afd4ec3fd53a3243010313e2700731303bb3233133b7,0x220032b12232b356516152e1552e152261551211221125fd552b6524255b6b65654645e02e155225226455425525fd5532262fd552fd55322fd0e52fd0e55323,0x52f09230011202e3fd554252e10ba155ba5ba300357050fd55575110207511c74104ba5225b15e0ba5522ba00ba100ba0e450e5201020100ba010010e8102010,0x2ba0ba0e2fd5550e050e0b66565b1f3c2255225e00e25b155220232e1b152e155b1f25b1f252262fd55426b1b10e1552fd11c422fd11c261216fd556fd5572e0,0x52e312512112e042eef63422f632e065226fd558fd5592e052e14252e0a2e150307fd556fd55855454b5fd55a503fd557fd55954b5b325563fd55a2fd55b4502,0x70020fd55c23252342fd11e212612212512112e3fd11f26fd55dfd55efd55f2252e1fd5602e242fd0db25262e04252ebf4c2e06fd561fd562fd56322522fd564,0x2035fd55c3fd55dfd561454b555fd565035fd55efd5624b55e0fd55ffd56322562535fd560fd5642245fd5652fd5660330030ec303303030302b3303022022b3,0x33662262fd5672e052262063010300163b3fd568fd569523fd56afd56b23b5303e071030d873001313c73034b53b53e2fd56c53353b3fd56d33fd56efd56f33f,0xd570fd5710b303b33b33b3b33b530337007313b63034b53e1533213132e11b153032e05532f77b302205e1f77b362fd56726fd568b3225e1fd56bfd572022b32,0x2fd57322b3002e0b326fd569b32e05]) c l6 n6
  have l7_13:=lSF2 rd7_13 1611 rx6 (dH rP 1677 43 [0x233737330323e02352332332fd5743e02731373b53353e12b5373370353fd56c335533013002fd56d2201043002fd56e235322b53e0733734b5363fd56a3fd56,0xf33fd56bfd57533fd5743e0fd5763273fd5772322323e0772323e22344141454fd57844151522fd5792525fd57a2e41122112655a242a455a454a5e1fd57b5e3,0x22fd57c2525fd57d2e254259500fd55c4415005e04fd57845befd57b44594545fd57e55fd57f5544559445544300703fd579fd57c65fd57e242e050fd57afd57,0xdfd57f2064009090e610e140be05050e510e010120400940909940094e29450fd58000d80e2be0405fd5810fd582fd5830010e01be01410509410be040505054,0xbe47060e8201020700bc00c10e19090e82fd58400c30e0107020070030e0c40010e0fd5800e4c30e030303070e3b40b40b450e0fd5810e15005070e427002fd5,0x82250205002020b50b50e1fd5830e3fd5840e3545fd5565fd55d154fd578441e055154a4e254e055fd585454e05fd5864455441515545e045fd5575fd55e1441,0x54a4e05445fd5874e15b0115fd55f5b655442255225655442242262e052e0fd11ffd5522e0fd57a2e16fd585fd58725545fd5601154e254fd586445522fd5885,0x224e115afd0f65fd5585fd561455fd57b554a5e1445be5be455a4545a55fd58a5e1fd58b5e5b65e24415afd0f75fd5595fd5624554e05b64545455fd58c5e0b6,0x5cbfd0f85e0fd5635e1b655b6454422552256552e142262e052e0f36f36fd5532e0fd57d2e56fd58afd58c25445afd0fd5fd5644e1655a4a4455fd58b5e122fd,0x58f52242b300230300370072112202e0b36e02622f002e1fd5672e262fd0e52e052e0525f0922662e6f1226fd554220e12262662e052242262e052e0f12620e1,0x22665ba5fd56855115e2ba44ba522565e0ba5e1fd5905e02441414045545fd12155fd5915e3445bc5fd5695515515e0bcbc5e1be5c166525b1b10e066f255255,0xc25e2fd56a11554e0645565644544be5e122fd592552445ba5fd56b5e14465e2fd1215e144540ba0ba100ba0ebfd5550ba050050c701040100bc0e3f7d0e1110,0xc7a050bc0e4be050c1075fd59305d8759fd594554455445e1fd59559350b2053fd56c1001551fd12215c7f3b44994545e2fd5965fd59755445b445404500550,0xfd5810500554545b4b45b45b555fd5985e1fd1215544b45e1b407fd123fd124b555fd59945b5bb45fd5823fd125fd126f7355fd59ab5fd59bbb4455b55fd59c5,0xfd5955544f73b500fd57f0fd5830b500fd585fd58ab5e05fd5965fd59755b5f25fd59db554500fd56d1001441e054a4401054a4e4544a45fd59d5454554e4545,0x9500fd56e1001551fd12715bef294e395fa245595fd599fd59a5fd59e5e54be4e29fa295f8bfd55a5fd565fd56f515e0154fd5864befd58b4e194945494e2549,0xf0355f03be44befd59ffd5a055fd595fd5a1be445e2be445445ba5fd57055115e2ba44ba55f03fd1215e1ba55fd5905e044541414145545fd12155fd59155445,0xbc5fd5715515515e0bcbc5e1be5c15e1fd5a25e2b445404500500554545b4b45b555fd5a35544fd128fd129b55b5bbfd12afd12bf745f25f25fd5a4bb445e144,0xf25e2b5f74b50e1fd587fd58c5522422f77265562262fd12cf3e25e0445e025fd5a655445ba5fd5725e1ba565e0fd5905e0b65bc5e0fd57344554455fd5915e3,0xc1522fd5a75224432300230300370073132303223e052332e4b55220fd584020022552552e1d33223fd574332e0429252e052e05c32e342252e052e0b5520e12,0x2550757075070077007271772477077bb57fd5937e5]) c l6 n6
  have l7_14:=lSF2 rd7_14 1611 rx6 (dH rP 1685 25 [0x55c6c63553005e0c7fd12e44fd5a8fd5a955fd5aa5e0fd5945e2fd5ab554455455445e0b422445b55e1fd595552252277fd5abb500fd5962e0fd5ac522775e1,0x225b555005e1fd59755124002603003700722a12322012242244b02e042e242262e042e04b120e121e02443241026030037007220122a2241232242422442e35,0xb45525254455b4b4c555b4445e0fd59855fd5a35e0fd12155b4252b452e05b4244c38c32525228228252522822856c55c52c32c3c3c555c32c3c52522655fd5a,0xe5fd5af52b652fd5b0252e3582b5fd5992fd5b15452252fd12ffd130fd59a2fd5b22e0fd131220b22b10e12fd132fd59bfd5a42fd5ac2b52e34255252e152e2f,0xd5b3fd5b4b5fd5b222fd59c2e040fd59d2300303fd133fd134fd35465fd59e224fd5b1fd5b24e1556552445bc5e0fd5755e1c153e065fd59f525e0fd354b444f,0xd55bfd566fd588fd58f44b4b46fd5b5fd121fd5b66fd592b4fd5a0b4b455fd5b05c3224425524322b4fd576fd5a125ba5e0fd5775e1442e15e0655445b62b52e,0x1422626b5b52e052e05b307b30cf700b20e1fd0d80e160e7cf0520102050b3b32b0b2fd0defd0de204b2fd5b7f0e0606b3b33fd0de4030dc70702121b3b3dc2b,0x3003003b3710b30f7271001c711c75fd5b7fd35a500f2ccfb3b3b0e1fd5b8cfb0b022116622b6b62e1b0f45b0b0015fd373b300fd5b9fd5b80fd5ba0b3fd5bbb,0x2fd374fd5bcfbd55b363131006c9fd35566565fd5bd653350056e0c906fd5be606c906fd5bf6007fd5c00f7270b20e01010e0107101707fd5c10fd5c27b30b2,0xb3fd2c11001f2c11d25fd356f2c5010e01b301050b2b3fd5bd01010101051d21b2fd2c24fd5c3455fd136fd35753051350b350550750fd5c40571150c405151,0x1c7005e0be05fd5c5505be055046fd35a43003671060fd5c271001c711c7006c9fd3586b36006e0c906fd5c660e1b0400b0b010b00e3d20e060e11010e0a0e01,0x5060e270060fd2c3400fd5b8fd35b60fd5c70e46fd5be0e3be01005fd5c5006fd5c60e0fd5c80e0fd5c20e31700b00b0010e460010e0a0050e010060fd2c4fc,0xe60e26fd5bf0e450e1c40e310fd5c9102f8c223b632e0f752262e032e16e022622f4561121e001a0122b1f452133660e1162b0b0211223131e02e01c43100112,0x15220fd361fd5ca52f582e131322fd35ffd1372252e38258322662662e46b32fd5cbb3fd29522fd5ccf08b3262e2b31262f50b322b3c966c92fd338fd1372fd1,0x3766fd5ca62f086fd5cd2e26fd138262826c9266fd5bf66fd5ce262fd5cf212e105fd0a805b1fd2c5fd36352255b15fd5cd3300110e3fd0a80e110600fd2c6b9,0xfd36560e26fd5ce0e050e0b906fd5cf252133120011202b021b02112211221e02b32e0f17f172e20202e102f3a2fd5bcf2f22f2f2fd5cb2e0fd5d022fd5d122,0xb332352e1fd366252833552252fd5cc2e05fd5d22e352e0fd5d0b333220055332e0772fd3675e0fd5bd5565e0fd5cd5500fd5d1fbe035002020fd5d30e1fd5be,0x60e0fd5bf0e1d70e5702fd2970320fd5d40e0fd5d50e920e120e1f2cfd13a70177607007700772a7711727fd5d67f1f7fd5c077f45f45477557fd5c1770717,0x57e3070e0707027710e0fd5d7040e810207fd36b500fd5c20e12142241101e0012e0303070701e001e12e30606fd5c3f2a88f2a83030700721122440fd5d880,0xfd2c7fd05700fd136400fd5d9fd36c50e0fd5c400f0d0e1c40e06050e750020802050201020700660b30d70b3f97fd05700fd5da28fd057228fd36dfd057280e,0x3fd5db0f0d00b680820580820e12020208280208020502e10fc3fd5d850fd5dc50e0fd5c50060e550e350170e0b32e002603003700722a1211220226e0262400,0xfd5ddfd36f20ec20220107020]) c l6 n6
  have l7_15:=lSF2 rd7_15 1611 rx6 (dH rP 1809 72 [0x6fd3730e120e02010fd5de00fd5c60e7702fd3740e1fd5df0e7260b300b3120fd5c7fd5d3fd5dcfd5de0b3400b3fd37560e0c40e2fd5c8006060e560e080e020,0x1020704fd5bb0b3b300b3fd5d48fd5df0fd2cbfd37620e3c40e11020e32fd5d50e020e02020b3fd37720e52020e120020400b3fd37820eb20107020441e021e2,0x1d87071664e011412113030661e0070e051611621313f4662f3eb1324114e221b10106b1b161e00101e021e120011516116010cb1e05ba300357050fd327710,0x1511c741045ba55ba55fd5e05e0ba55fd5e151e0251f50115505d87075b1f70fd37b54645122155b15fd5e230301e007051c7100fd5e35b1f985f2b655b1551,0x551100b1522005e0f2b5005fd5e4500215210031525535b1c9fd5e523fd5e6fd29855b3b1122100b211b1c9b1fd5e0b15b15fd5e225f08525005b1e0c9b100b1,0xfd5e7b1002ba11b0b05464521b115b150fd02f01e421e001021e65d2150101100fd379546455fd5e8225b150f430b15121215801021581251be1e00011550101,0x1fd5e955b11e151e0fd37e556ba55b150601e001051b610e0fd5eafd5eb0fd327ba0d80e0fd5ec010e0101101b605b9011ba00f991001b611b65fd37afd37fba,0x5fd5900e1b60105fd5e40fd5e5fd5e70101011011051b6154fd5edbcbc551bc055bcbcbebe5530037fd5ee0fd3280bc711001c711c71440bcfd5effd5f0fd5f1,0xbcb0b0bcfd5f2bcc1c15fd5ed5bc500b11e1001511be005fd5f3fd3845b155b11e151e0bc00fc4bc0fd3280fd5f4fd5f51001be11be5fd381fd385bc5fd5910f,0xd5f600d80e2be0105fd5f70fd5f8fd5f90010e01be01e00509110101011011051be10e31e0fa355b15e0115fd5fa11075fd5fb05d87fd5fc51e3554fd5ef5435,0xb2053fd13d7001511c700b1f9afd38651155b15fd5fd11fd5f0515100500550fd5f7055005fd5fe5b1f5d5f2b5b1551551b15e1be5be01535fd5f8335e0b1c9,0xb100fd5fff8d55b3b111fd5f1b15050b10fd5f90b1b100b1b1c9b15b15fd5fd55b1e0c9b1c94b054500b11001e401051a00be11b0b05b115b11e85d24fd5f254,0x500b11001511be001e0fd38255fd6005b1b151e5c150e11e151a0051c155b11e450d87d877b3076001f3b1004949b3d9c7c755f1f017fd601701e1fd6021fd60,0x311fd390fd604f1f77fd13e77c744c7f1ffd5e1f1ffd5fc70e4707007700b30e670707070e055665fd390557767756565e10517075775b31e30e0fd605fd6060,0xe110e7110050660fa450e460605050e86600fd6070e060605050e35011fd608b33635122100353525e1665fd39153356565e0fd5e25e0fd5fd0e0606f2afd5e3,0xfd5fe011001fd609fd60a806b400fd2d3c500f2b0fd60bfd39250e810060be05050e450010e120f2b02050010106b40fd60950fd2d40fd60c05030e460be0e15,0xe050150e2fd60a50fd2d50fd60d50e4500550e5660101001b2fd02ef33fd607b2f274060e5fd60e0e61c701010300f15f610e7f15060f1506fd60f0e010e711,0x500660bb0e560605050e2f15050fd610040e61020501060e16050e1f1505f17e00660101001a1fd5bcfd02af2ffd5e6fd5fffd6082f3afd611fd61220b36336,0x33b330b163b1b106fd02f001a066b3b1b122006f43001106f430b10b1b3250b302fd611f8e0b13050e020e1b1b100fd6130e0fd5be0e0f430e0b10b10e3d70e3,0x6030026b16030016b150322fd614fd612f59b1050e02010fd61500fd5bf0ed202f5a20fd6160ea20e12bffd1400660011001f6406400fd2d60f510e6fd6170e0,0x10e210c701030e450e0f51052006600f9b0fd6180e610e160be05050e450010e0101200f9c400fd6190e450e45002010201006601f2951fd3970f03fd61af03f,0xd61bf0300f030fd61cfd61df0301d9b311fd61e1e0fd61f11494900fd3969f03fd5c7f03fd09d44a44af03fd5e8f03fd600fd60cfd613fd39850fd61a400fd62,0xe850e1b90e21be0f290010fd621101010014060e6be0105010e0fd39950fd61b0e6110]) c l6 n6
  have l7_16:=lSF2 rd7_16 1611 rx6 (dH rP 2685 120 [0xb1b400d90b3fd39afd5920e210e5b10b10b10b10e41010e0b3514fd39d00fd622fd6230e0ba6030037007211221126ba0e1fd39cbae0fd60dfd6150e150e01f,0xd39e50e310fd62410e21fd39f5ba0e150e310fd62510fd3a05a00fd6220e250e71011010dafd3a15400fd6230e2500fd6240e5fd625101e1011010011001e201,0x10400410014e300fd5c9010e0101001101fd5fa0e150fd61401010e066bcfd2db002e10ba603003700721121441bcbcc1c18fd6168bc90e4b00e1b210500940e,0x10e2d80e1b2050e040c7f3b001fd6260505010300fd6275f7c0fd0b3fd62800b00e61105040e01010e440acb001b00505010e010410040d20e8140e21a00110,0xe0a0e0105050100540e01095090e840e2bef29001fd629005fd62a005fd62b0e0f680e0b0001100a40e010e7a00cb0504001015050101010a0110e010e8b0010,0x50501e2001e0001e0001e2400410401e00014e10100fd6260e250fd628001e00fd62911010105f144141f145f145303055705f6875105be05fd62a5010105be,0x511c70041143003571050b071001c7115005fd06ffd0955fd06f5e1fd06f05fd62b50e140d9d97e2d87d87c7747d87d87007797fd2dec7c755770b20771100,0x77c7f3b771fd62c757fd62d7d877fd62ed9e04977d9d949494c74e0c749949fd594797e01f1f17fd62f71c7fd630714fd6311fd6327fd6337fd3a7fd634fd635,0x7f1f7d87c7747fd6367fd6377c744c7f1ffd638f1ffd639c74c744747e01717010117e0d87d8774477417e10707fd63a1070e057fd63b74747441e671714e217,0x171f3b7117797717fd63c7fd63d71e3771eb711fd63e70114fd63f01e001a010e01e101fd6400113040341001141e14e10e13030303011011010101e15757e05,0x75757570505d87e1fd2df477557e15fd641707b277101070577100bb77fd2ddbb55f15bbfd339bbfd1435fd3a3bb557fd3a775fd642f15757fd1437fd64375fd,0x6447fd645fd6467797717f155f155e3177155fd647fd14355717515d8d80d8d8fd648fd6490d9b5d80d8d0010e010d8101d85d8f0a3003b500c9b5fcbb5fd099,0x5fd3a4fd3a5b55fd5950e130303030c90c9050505fd64afd0995757e1f0a577507057fd2e07fd64b47707b2779057e15fd64c7001717c7003017371034343e00,0x1003fd64d3543e1171137fd64334341313001b2311fd6363073903d873e05fd63c375fd644373fd64e43b23fd3a9533c0330d8031b9313c700350530e17070e,0x270707070f2db2bb00f15bbfd33bbbfd1485fd3aabb5bb0b20b2fd64ff150f15050500100105fd650fd1485b200b2b2c0b230d8737103fd651343e0001313c70,0xfd6373e1b2fd63d37fd645fd646373b2b53fd3abfd596353b23b23b230b2b205b2003393133fd652fd6533f6eb53153c913fd6543fd096b2e03fd62e3b53535,0x3fd63a3fd09635fd64135fd64cb555c9b5fd33cb5fd0965fd3acfd3adb55fd597c95c95e0fd65555fd6565fd657fd096540e4110e0d80e1b250040140040e3d8,0xe1b205010e110105050fd6380e4b91050e0d80e1b20fd2e1fd3b05400fd6580e45fd65500d80e1b2050e1c70f3b0010fd65910e1b20e0d80fd65a040e0b20e0,0xd80e010c701fd6390e210500fd2e2fd3b150e25fd6560b90e05441e3fd647fd64a071101174e014e011411fd650fd65730301010151e1c71003003cf710fd65b,0xf7271001c711c75fd65cfd3b9500f2c0fd3290cf00fd3b2f2cb2b2cfcffd65dcffd65ecff45cffd65ffd29ec953131fd6605005c9fd3b35e2fd5bd5c905fd66,0x150335c905fd662505e00050fd2e3400fd65df2c10d20e5d20e050e21b90e2101a00110e0a0e010505070050fd2e4400fd65efd3b450fd6630e65fd6610e2b90,0xe05b90e2bef29001fd664005fd665005fd6660e0fd5c40e0fd5c2001700f45010f450e650e010e01010e1a005010050fd2e50b9fd3b550e45fd6620e4b9050e2,0x50e1c40e110fd667101e20017100171001e240404470407110014e10100b20e250b2001170fd6647101010b2fd2e65fd1364fd66845fd3b65b25305135005b25,0x55705fd5c475105be05fd66550105c41505be0550511c70045fd3b943003571050fd5c271001c7115005c9fd3b75b25005e0c905fd66650e1710470b20e0101,0xe010710170710fd66974040441001e24e10e1101050b20101010101e1044004e004010ed100105fd12700fd66afd66b0e0fd66c0e0fd6690704e130031710fd,0x66d0fd66971001e0310041441b2001e10fd66afd66b10e01141414e11fd64d3e00301e1fd66e1711070fd66ffd67010101e00113314141be1001001fd66e1531,0x10301fd6714e014e110013e11e53e254fd672b4fd673fd674b4353b40fd6753e1b4e0be553030b4fd64e7fd6760fc80b4711001c711c75440b4f2afd677b4b4f,0xd678fd679b4b4fd67afd67bfd67c3e013e0553fd3bc533fd67d3e05fd1493e05355335fd67f33553fd672b43f4f353fd3be533fd67d330f65035fd6813313be3,0xbe003305303353005305d03030fd21903fd2e7b400f2b30fc803fd682b4fd33db4be5fd3bafd3bfb45fd5980e2d000d80303030fd6833fd67d0010f6501f0d0b,0xe0f2b050503013103093105bebe53fd673c83f56353fd3c0533fd149330f65033f5f3513be3be00330530355305fd68430550053c43353553fd674fd02d3f853,0x53fd3c153e2fd6813e01313be353e05335335fd685335fd14afd3bb5b2fd68650fd6830550f5005005b2fd6885e0be55b25e0334fd67745fb2fd2e8b4b45fd68,0x9fd3c555fd0b3150fd09c0511511c75501055a003305505e10033554fd67845f57fd2e95fd3bdb455fd68b5c0150fd14b051b9511be0055f2d0535fd67f03350,0x505e0bebe55be3e0fd675fd679b43f8b30f6b03fd2eab400f2bb4fa1b4beb40f9d0fd68dfd68e3fd67fc0310fd68405fd6851b93be3be5fd68ff2d0e13030e2b,0xe0f2b0e2be00fd690fd67a50fd2eb0f2b0fd69150050050150e7f2b00fd5e40e1fd69200510e1b20e1fd5f700fd67b50fd2ec0f2b50050050e3be0be]) c l6 n6
  have l7_17:=lSF2 rd7_17 1611 rx6 (dH rP 2355 47 [0x3003bb710fd6930f9e71001c711c74bb3400bbbbfd3c7bbe0b2bbfd64fb2fd02eb2fd686b2b2bbf33fd694bbfd695bbe00fd696400fd6940e250e970c70010,0xfd69700a0e11fd0b30fd3c9fd599400fd6950fd6980e050e3fd6990e7be0010fd69ac00c070e090e0d8007fd69b0f9e70b20e01010e0107101707f0a0d87bb00,0xb2bb00f15bbfd33fbbfd14c5fd3cabb50e1b20b205b20b2b20f150f15050505fd69cfd14c50fd69d040e3fd60e0e010c705010f15f150e7f15050f1505fd650b,0xe01fd69c07be1be030334fd67cb5fd69e3fd3cd3fd69ffd126fd6a00b5fd652fd6a13e2b5b53fd14df17f17fd340b5fd3cbb53003b5710fd6a20fd6a371001fd,0x6a4c7a1fd6a511c740b54b5b5fd651b5fd653fd65ffd02afd67cfd6a6b5f2ffd6a7b5b5fd6a8fd6a9b5b5fd6aafd6ab3313fd6acfd6ad3e1fd6ae3c9fd6af33f,0xd645fd6463fd69e3b53e000c93fd6b03fd09900fd3cefd59c53300500c903015353b30e11fd6b033c7fd6543fd6b1fd6b2fd6b35fd688fd6a6f8ffd0a350055f,0xd6b45e1335fd0a3f11f115e0be05fd6b550e0be54fd6a7f904551001c711c73aa0301a00b5b5f9ffd6b6fd3d1fd59d55335005c9e0b30033fd6b7fd6b84fd6a8,0xfd2a14551001be11be00311030d89b5fd3ccb5fd59afd32efd6b95535fd67f005fd6b53fd6bafd6ae3fd6bbc90c90c9b3fd08cfd6bcfd08bfd08bfd6b7fd6bd3,0xe0fd6a1fd6a93f5bb53fd67fd03100c913fd6b23fd08c3100c093003b500c9b5fd341b5fd08cb50fc90fd6befd6bf00fd6610f43030300fd6c00e0fd6c1fd08c,0xc90e2fd08c00fd6c21001300f4655f3e00100130015e003b20c9fd5e50fd0b3fd6c3fd6aafbf50c90e0c90e0b2010c90fd6c40e1fd65500fd6620e6c900fd5e,0x70e1f151035fd5f85500c90fd6c50fd6abfc050c90e0fd6c60e4fd5f90e0c90e1fd6560e2c90c91fd64a1be303befd657be3befd6bcfd6b730e1bfe0fd140beb,0xe5530037fd6c70fca0bf711001c711c75443bfb2e0bff64fd6c8bffd6c9bfbf0b20b2fd2ed70fca07fd6cabf00f51befccbfbe5fd3d3bf50100b20e2be0b205b,0x20b2e0fd6b40010e01701710709710be0f51050505bebe50fd2ee0f51400fd6cb0e850e1fd6170f51050050c701050100fd6c8040e410c70e010e0a050fd2efb,0xebf0fd6cc0e250e170050fd6c9040e410be05d000d00fd2f0fa550fd6cd0e05fd6b50e4be701e04d94e111441141419114e3a4e0fd2294e014d2441441e0414e,0xfd3e74e01d2fd02f14114fd689fd696fd6b6fd6cc1e2d21d2414130a03d9300310014a11a44a4a011010a00a130131030fd6ce3a0e0d20d8030131030301a01,0xd201010a1a1ba10d2fd3e85400fd6cf0ec10e11010a001010e05d200a0e11100fd6d0040e511001a0e010e0a01be10d2fd3e950e41b90e4110e15d2400410011,0x41e14e31010140e1101050fd6b700fd6d10010101010100100101e5a145ae04aa5a5fd6d2115a51a1be1e151e04a4a15414a11a44a451551be11be5fd697fd6b,0x851e25d215d2511be119540090fa090ef30a004be001404040e1fd2f100fd6d31001befd6d41fd6d51fd6d6bef2995994114e0009fd3eafd3ee99490fa040fd6,0x8dfd6befd6d7fd6d8fd6d9fd6daf03e0fd61af03fd6dba4a4e09fa09fd6dcd9fd6ddfd6defd6dffd6e0f031fd6e1fd6e2f031a4fd6e31fd6e441afd6e59e0414,0x49fd22a49949494e29fd3eb499f03fd663fd09df03a44afd68bfd68efd698fd6b9fd6bffd6cda44af03fd61af03fd6dba4a4400fd2f10fd2f3fd3effd59fb400,0xfd6d70e2fd14b0e0b9be01005d000110e3fd6bafd6c00e1d80e4fd08e00fd6e63030fd6e703d930fd22b03fd2f4b400f2bb4fd343b4fd08eb4fd3ecfd3f0b4fd,0x59efd5a00d8d8010fd6e800fd6e91301310309310e2303030fd6993fd6ae0fd08e0f2b0f2b0f2b0fd08efd6eafd08dfd08dfd3f150fd6d8400fd6eb0eefd6ecb,0xe0017050c000d800fd6edfd6ee00490e410be05f0a00fd3f25b500fd6d90e1d80e6fd09900fd6ef300fd6f0040e410be0099005d000d00fd2f5fd3f3fd5a10fd,0x6da0e0fd6bbfd6c10e6fd6f170014004e0040e810e210e1100100105fd127005d20e0fd1270e0cb0100fd6f2040e410be011001fd3ed50fd6db0e2be0e05b90e,0x2110414e2114befd6bcfd6eafd64abe0101e20101511be1e5be1be01e20414e000440040ef20100101101050a001414100fd6f310010019151be4e3fd690fd6c,0x2fd6e6fd6ecfd6effd6f11e6f291101101e141e5fd6f41e891e04e11e54e31e5befd69afd6bdbe1ebf291c10e510e1a0101c150e210e0110e15105140fd3fc00,0xfd6f5fd6f6fd6f7003003ba710fd6f80fd32771001c711c7411400ba0fd3330ba00fd3fababafd658fd691fd6c4baf03fd6cfbafd620bafd6f90e41050e01fd3,0xfd5ba00fd6f50e650e1b60fd6fa0010fd6fb1010e210010b9fd3fb50e2be050e110fd6fc100d2fd3ff5a00fd6f60ead20500fd6fa050e1101101010a01fd4005,0x400fd6f70ea100fd6fb010e1fd6fc101e2001e0001e0001e2400410401e00014e30100fd6590e0fd66700150fd6c3001e00fd62111011010fd6fc004fd6fd050,0x1bc100bcfd2f8bc0fd3340bc00bebe5530037fd6fe0fd3280bc711001c711c71441bcfd65afd692fd6c6bcc2fd6d0bcfd6f2bcc1c10fd6fd0bc0e310e010be01,0x10fd6fffd40150e61010be0e0534434343414433730fd7000371330c4031131303be303313be33113be301104e1300370071131001e1440e11e30101414e13e0,0x3070701e00113e0fd701c83fd22d3fd406533fd7023513e0fd7033e0f5f3b63b635353353e0553e0fd048fd22ec83fd2f95fd704c853553c8fd344c8b65fd40,0x2fd407c85fd5a23fd048353e2fd0483b63fd048fd7053fd702535fd706c45fd0a83f5f5b65b65e1353535f5f35f5f5b6b65fd701f2a3e054fd707b4b43b400f2,0xa0f2af2ab4f2af2a3e1b4b65530307007b611b65440b4b4]) c l6 n6
  have l7_18:=lSF2 rd7_18 1611 rx6 (dH rP 1291 88 [0xfd7083e013553fd702335355fd405533fd7093e0533053fd70303f0d353e0553fd707b43fd2303fd408533fd7093313b63b60e0530e1f0d0b40e3f0df650f0d0,0xfd0a80b60b605f0d05f0d30fd23103fd2fa3003b4fd345b4b65fd403fd409b45fd5a30e1303030fd70a3fd7090303030305b6b65e0fd7055e1fd4045cafd70b5,0xfd70a05005cafd70c330f330f33e1bb0030037007b611b64bb3400fd40fbbe0cafd70bcacab60b61b6030334fd708fd413fd12bfd70d0b5f2fb50f2f0f2fe1b,0x5f2ff2f3e3fd346b5fd411b530037007fd70eb6a1fd70f11b640b54b5b5fd708fd710b5b533b6fd7115fd70cfd710fd2a5005e5335fd01400b651b6303b6b63b,0x60f640f64f64bf0e1b6b6553003bf710fd7120fd7137b611b65443caca013fd71403131313344343414433730fd715037131303b63013b632e1c1c12e1c1c122,0xc1c1118fd716c1e521226b11200121e0001a1100162e0fd2a622b62fd7162e2b12e36b1b12b1b4b6618b611b66b6b1fd2fcc56c5b6fd420b6226b60202e23030,0xb6b63030e02b6b6216b611b6f3ffd717622662002200b6da11f616006b10e16621b61b6112e113032e0b632b6b616b611b6c1c1221e00011001da11c1c16b10e,0x116550505f06556ba5650505e1b150605665001e1b06464b061e36166b1b166b11e32105303535055b1fd5ca5fd0c3f255035f250350ba700ba0eb2010201056,0x5250e25e1f3cf3c5e2f255e000fd0c3f2502322b3fd42252255b1e020e1b1b1f25f25fd5e0f2555fd42352e15b12e15005fd71b215001e1002e0f912212e28b1,0x22b12552b1b122050115511510050fd71b0500b95fd42555b15b655615fd4343635fd71cfd2a922b35fd71d50265e12f0825225e0c9005005b1fd2fefd71e565,0x2255050512255b15005e0b60e15fd4340220b1500211652255220e1b133643fd43553e1053803e003053707053533132310035343230037007313200fd43653e,0x1545b615767fd5e17fd2ff764757e0050770707e05707071727100b35fd71fb3655b305e0fd1385e277565e0fd5e25e1002100112b0b00210b15001e0b1b021e,0x120e111b1b04b145b0521e00101303070701e0311004b0642130037007113100b0621e1611302b0212b04211010130302270701e0011035e085ba5ba40b1fd30,0xfd426556c5522550202e055b15fd72030305530302b62500fd721b322b152265e0fd1385e12255fd7205e4b35fd722f2afd723fd724b1b360b3b355b6b655f0,0xf0000fd5e3f2a88b3b350fd60afd725fd7225b1b3655b1fd1385515e1fd7272e1552255fd7235b1b3650505f0d2255225b1fd720550e35e3fd7245fb3b36515,0x1512e15b35b6557760e350e2b305fd7270e35005fd7280e250e2fd72550fd303fd042050e2fd5e40050050b6]) c l6 n6
  have l7_19:=lSF2 rd7_19 1611 rx6 (dH rP 975 74 [0x5b35635fd427f08fd14fb22255200120011fd4286f6166b15005006fd72900100f3e21fd729fd429b61b155062e0fd721fd72afd0a92fd72b5fd72af92220225,0x2585e1f11f11552200b650730603320b36fd5e5b15001b62e0b6b62023121b3225b322fd7212f3efd72c022b3e1f17f17fd347f7700b35fd72dfd72e55f2f2fd,0x5cb2fd093fd5e6f2f22fd71cfd71ffd72ffd730fd612fd7312b32e1b12e0f082e0b1b1226b12b1b112fd72fb3b15b15b15b15e0fd1385e965fd730fd2aa22022,0x52585e2b1552200b6570fd731fd2abb1050fd7320e8c90e0fd5ce0e1fd5e70e2c91fd5cf25e116ba55ba455b35634fd43c66fd14fb2f3efd7295516b055ba43f,0x8f190e710e1da01b61ba0f1950e250010e151b654175fd42bfd5e82252200120011fd42c55b15005110e810e11fd42d5ba0e150e411054516ba1ba41515174f,0xd4406ba1e1b05464561e0010515fd5fa5b150601e00105fd6250055165b611ba47fd5e9004ba00610b61fd5ea00ba0ba0b6b6ba01bafd733603003ba70fd0bf0,0xf067fd7342a1fd7351121bab07c2bafd5ebbabafd728fd732f19ba0010e1fd71b01001050fd0430fd44150e0b60521303535bcfd736fd7370bc0038b0f0b2e03,0x2332dbf0b8bcfd7395101007bcfd5edbc3bc03fd7373bc0b320b328b320fd73a3fd73bfd736fd73a03b0fd73cfd73dbcfd73e8b0b0fd0cf3bc80fd740fd7412,0x3fd740fd742fd739bc07fd5ee70bcf060bc070e810204010bc0e1f06c10e3bc05bcfd743033003fd7448fd74507070370fd5effd7462266fd0cefd0ce22668d,0xcfd73d00fd7420088fd5f0f358e0f0b88bcfd747fd7480bc00b3f0b2230322322b5822028822b1b122b1b1fd73b0fd7410b200f0bf0bfd5f1f0bfd716f0bfd74,0x4fd7465bcfd7491041001fd5f22f0e23fd736fd0ecb7b72b3b72127fd739bc6112fd5f36041800fd5f4bc0e0fd74aba6bc01300370072fd74b1e0fd74c2a2172,0xf03bcfd5f5bcbcc1c1fd74dfd74efd44750e550e0fd71b50e010010fd74f100fc5fd44820e12020e72fd75000c40e01070200fd75150fd3090fd74d50e0fd5,0xf70e3605005070e417001fd5f83b123250020fd752f6f5002020fd74e0e1fd5f90e3b10e0fd7500e53223fd44c2023030037007313200313e0fd75323fd74342,0xfd44e002fd2af2e1fd74422520fd75002202055252252e0002fd44e0022fd7452250e15522]) c l6 n6
  have l7_20:=lSF2 rd7_20 1611 rx6 (dH rP 1494 25 [0x47570750700770072717170057fd5fb7765e07e1277fd75451621fd5fc2200fd755b32e07725522fd7465e00055fd5fd5565422b0b020110300370071131001e,0x3002b00022b02210e11e342b02011030037007101e13021e221228f3cb0b0fd7518b3b32e100fd5fef2a88b3b32bb2b3fd747bbb7b72b3fd44320e0200fd7560,0xe920e022022f7722fd7522b32e0f17f172e00202e2f2ffd5fff2f2e0fd7552121fd749461122fd444fd6003306cf001b23e16e0cf6630037007211226626cf33,0x23bfbbbb204bbe006063e0bb4030dc7070212133bb3300660024a2a442200443e00ec20102050e1fd08a40060ef2020013033fd7573e200323e0002fd46d5335,0xe0305fd75830060e110e0200fd08afd08a10e4530050e120e1fc6fd46e50e25fd7580e01303e32e2727332202b5b52fd757fd71c2b52e0b52fd7592e13e38233,0x2fd0ed23e000fd470223520023e52fd47123363fd14933fd71d2338332332fd75a3e222fd2b0223532002b5fd472225523e12002332e0fd2b1220031322fd46f,0xb52250502320302835832e43e02fd7593fd2b2202303fd75ad73232310029066030032fd348b52b500fd75b00d700fd75806020e130300fd75c0e08200fd75d0,0x421420e220e120e080010205e0323325317002a2a2552112e111fc70fd75e2270fd478fd75bfd75f0fc7fd47950e4110e3300f71fd47b5c500fd75f00fd14b0e,0x85fd75c0e220e120083006c5030c303c330032c3c522c3c3c52c30e3f650f0d00b60205020e13030308380303030302e1fd75d28203e1002724421100112e112,0x2142241101013e003071107021e00113e12e1b4b40606fd71e8303070708b4e02112244056c85b1fd30f4645fd47d532233553e02b652255230305570705b655,0x2112210032f0823fd310355356c8528c8228fd47ec8283e2232323232838235c435fd0a83583823583822b6522552e23e12202503003700722a1211220225e02,0x52422fd761fd47f23e1552e130037007211200211771e07147471717e2fd0a57fd0a577417fd62c7e4fd7620770e0377fd62d7fd763775fd150fd76277fd62e0,0x77fd764fd765fd601c7c7a7e2afd5a8471aa74a7b67fd7647e627fd7667fd6027fd630774e07a47e24fd5a917fd7657e6fd7677fd7687fd6037fd631771e8771,0x71171e5477471174e1177171e0fd6321171e27e1fd7697fd76a77171405b52fd76777fd633c6427b4fd5aafd766fd76877fd6344fd76bb5c605206603b5040fd,0x76c37007211277b5fd0a65b5b55fd604b5fd635b5b53e0537b5722fd76977fd151f1ffd636dd7c643772fd5ab32fd76a77fd637727fd63a077007277fd63bfd1,0x531fd63cdd7377fd154273772fd63d2374e1011030037200171e001774411fd63e1121e0011030033003141e14e10e311fd63f0101010101010e130303030303,0x30301e1414e111fd6401e10101213e0030e070701e07110e133002e106603003700721122447b4b47337037377fd0ed7e0557fd6417e0500770550300370072,0x11225025e1fd6425e0fd76e55]) c l6 n6
  have l7_21:=lSF2 rd7_21 1611 rx6 (dH rP 1124 80 [0x273772fd64373753357fd6447e053730dd0700770e127007fd64523732373007003717fd76e73b37fd6467e0b177fd0ed7e000700fd6472127070e0660300330,0x3b5fd349b5f285fd482b55066030037007fd76f2a1fd77011227b52fd605b5fd648b5b5066030033003f28fd771fd772fd773fd774f285fd775fd76b50e3fd6,0x6fd14dfd6490fd14d0fd14d060605050e130303030303030305fd776f285fd7764120702fd64a7707078f24fd64b03fd7777073370037737e23fd777757fd64,0xc775700772e1bfbf060630308fd7787070bfbf21122440370e137fd77877377b17e00770730e0707fd64d3007073fd64e037e1fd14ff27b2bbb7b70077bb3fd4,0x8cbbfd607bbfd64fbbbb07fd650c6b50707330a1fd6512e032fd48efd150fd77905fd652fd763b577fd0a9f3a2e13e1fcdb5fd48db577fd77afd77b0b5fd608b,0x5fd653b5b5fd71ffd755b5b53323e0003e1fd48f22352001fd6541232fd65704040e8101074400fd6690e217001fd66a0440e110e01010400fd66b0e81044004,0xe000fd66c0ed100310704004420eb103070100170240e140e410e1142e002603003700722a12112201244b0242e04422422b0b0212121e121300370071e10011,0x214004420ec101103070107701fd66d0421420e610e110e01302140040eb100130124224220660300370072411f632a2132e044fd4934e0fd77cfd77d44021,0x232fd1552fd77c3e1263e113320e13e013e003112fd1562fd77d23e02b13e000200fd66e1010077fd66f0104040e87010107104100fd6700e410122323232e01,0x323202303e0003003232232fd157fd49823e000223fd6711032424421101013030337070110011734242011030037007001e13721e0331121b35e1656fd7228b,0x1b35640f09f3c3f09f093fd31233552e0f09f092832f09f093fd77efd0e12f0088f0056c85355328822f09e0c8f002fd673fd77ffd722f00fd7808660606fd78,0x1f2af2a83e12e13030300321122b0fd02d0fd782822303223b503e05fd672fd707fd673f2a0330033007b4fd7838b43c3c33fd3133e12e0c3c3280606fd784fd,0x785fd723830c3c33fd786f930d388d3300328822c3e0c5d30fd783d355b4b47575b4b43e12e11616fd72483737211224472b42b7fd77efd786f26b733fd787fd,0x780fd782fd675fd783b403075f2a608fd78806f2a3fd676b40770b40b4070e810204070b40082812]) c l6 n6
  have l7_22:=lSF2 rd7_22 1611 rx6 (dH rP 1891 100 [0x822818b4b4fd789fd67701a1a00a85b4fd78afd67804b400783e1b48b4fd78bfd609b4fd679b4b4fd60afd78c33d3b477b47b48fd78d8448b43e122b4b433778,0xb45665b1b356c55fd4af53223e15532b652255230305530032b652250035357575e16c85fb4b34645fd4b053223e02b652255237375521122117b1335533553f,0xd4b353e553350f6550fd78e3350c45013e153235323532353232fb623fd3155665355328fd04a228fd4b4fd04a2832323e223232838235f655f0d32b65225523,0x5323532e235353e25f5f35f5f353235f5f32832f6c23fd31656c8528c8228fd4b5c828323232323283822b6522552e2053f5f031353553fd77fc83fb73fd4b95,0x33fd0a8330fd78e033f5f3b63b60e0530e0fd7803b135fd79033fd158003e1f5f353e150fd6840355323fd781fd02d3fd23d353fd4ba53e10fd7920331330c40,0x311313be00330530355305fd79330e3fd79200f0d0e1c40010e1330033003fd4bc50e6300303030303030303006060e3f650f0d00b60205f0d02830f8803fd31,0x7300328fd04b228fd4bdfd04b280e13030308380303030302e10300fd7930e1fd7823030fd79430e030130e4323202303e00033232003223fd49f23223e0b123,0xe2232302d70280033223322f262fd4a62e7fd0a92fd0a922fd67cfd708fd72122fd797fd7982e1fd7992fd7973e4003553fd49b5353fd67d53fd709353fd1493,0x3553e0532305fd75c3028300232fd7983f93232323e22322d785665355328f21228fd4a0f212835fd79a5fd79b32b65225fd720528353235fd75c3282e1fd799,0x3003e15fd79c53fd1583353fd67f335530fd75c033532fd7833030fd79d30e0fd6840e130fd75c30130fd79e0e33fd784f0c3fd242353fd4c1533fd79a33f5f3,0x5fd6813be3be00330530355305fd68430550053fd70353553fd785f2e3fd2433fd4c2533fd79b3313b63b60e0530e336fd79f33013003730c30373311332a317,0x20030c50fd60b3fd68233fd7a030330033003fd4c750e630e1fd78e30303030e0130303030e2fd79200c40e0330033003fd4c950e63003030303030303030c50,0xfd14afd49a50fd7a10e0fd68300fd70a0e0f500e120802050e220e0300fd31a0fd7a0b4b4c500fd7a2fd4cd500fd09c0ea5020e1a0e1203020500c3c50e030c,0x3500fd7a30e850e0fd7a420fd7a502050e136fd7a6330f0d3003e2fd7a7fd7a833283d032c30fd2460330c50c3c3fd7a93fd7aa33fd7ab3fd7ac306600fd31b0,0xfd7a9c500fd7adfd4d050e5f0d0e160be05050e450e0fd7ae0502800fd7affd7b00205030fd24703fd31c30fd7a303fd7aaf0c00fd7b1befd34cf0cbe5fd49cf,0xd4d1f0c5fd5ae0fd6e800d80e2303030fd7b23fd79a00f0df0d30fd7b33fd7b4030fd14b3f5f0befd7b50fd7b6fd7b7050505bebe50f0d0f2e0e2f0df650b60b,0x605f0d05f0d30fd24803fd31d3003b6fd34df2eb65fd49dfd4d2f2e5fd5af0e1303030fd7b83fd79b0303030305b6b653030e0f650e3303030300303fd4d350e,0x430303300303fd4d4fd5b00e0fd15900f0d0e0fd6e80e330303030e3306c50c500fd7ab28c5228fd49ec528c50d70d7fd7b900fd7b20fd7b800b60205020e120,0x802050e22e200228d70fd31e0fd7ac8fd0aac500fd7bafd4d8500fd7b30ea5020e1203020503fd7bb3c5036fd7bc330f0d3003e0003832fd24a3fd7a43fd4d98,0xfd7ae3fd7b433003383300232e0b7e1fd7bd3b7b7f20b7fd4a3b7b7fd14fb7fd14fb7b7fd686fd70bb7fd7a1fd7b9b7e1fd15a2fd7be25262fd09b252e65665f,0xd09b55fd09b2882288255fd6885fd70c52b652255225822552e234a33fd7894fd24cfd4eafd15b1fd689fd7a213473fd7bf223fd78a4fd24dfd4adfd15cf03fd,0x68bfd75f4fd79c37fd7c08fd78b00fd68d40066b470e1fd7c1fd7c2fd787b4b40f8a0b400fd790fd794fd60cb4fd68eb4b4fd79cb5fd79db4060e070e1fd78c5,0xfd31f50e060500557570e1707073e057fd68f773730fd79e07e0fd6901200b4b4002266b4dcfd7c300fd7c40088b4b48b58b48b460fd78d50f5e0050e250e25,0x50b6f33606f33001b26e130037007211226626b100fd7c5f636f33bb070bb700bb0eb20102030770bbfd693f6312e01f6322f203fd7bd101aa00afd694f374,0x34004fd4eefd695d7fd7c7b20bb03fd7c8bbb7b723fd4ef12e0132fd4f0b7b760e0f610e3b20e6201010fd0c30e0fd7170e0]) c l6 n6
  have l7_23:=lSF2 rd7_23 1611 rx6 (dH rP 999 94 [0x6400fd7c90e1fd60e0e4106050e6201010302030607a00400fd696fd7ca0e520e1a01bbe00e47005b100503001fd6972515fd7cb2400b500fd698b5fd4f4fd5,0xb10fd7c700f500e1fd6990e180020e230e510e11fd4f55bb0e7fd7cc70100fd154fd69a21fd7cc4fd7c8fd7cd04003b50070bb0bbfd15e55701776fd7ce07007,0xe0070b2772a7711717b57fd60f7fd69b7e1fd7ca70770eb70707070e07070707fd69c07c6b54fd7cffd4fbfd154fd7d05fd69e23202e002e0027002372fd69f2,0x122142fd090212fd15f12212fd7d012e1fd16022fd15ffd6a0fd70dfd72c22fd7792e1fd7d123fd7992e0fd7d2fd130fd7d102fd6a12022fd7d3fd7d422c637,0xfd14d02fd7d5fd7d6fd6a22200b5c60070e8102070200b50e0fd6a30e1202e112e5fd0db2e0fd09ffd09f22b62fd7d32e2a2fd7d52e3fd161fd6a4fd70efd72d,0x22fd77a22fd7d72e2afd0902e0fd0a0fd0a02212fd7d412e112fd7d612e2fd15ffd6a5fd70ffd72e22fd77b22fd7d821ef6042241e124421ef002e11e12e1fd7,0xd92fd7da2e0b72f23fd0a12e1f112e1022b2fd6a6fd710fd72a2fd7db2e0fd14db5b5fd7dc01a1a002fd6a722fd4f7b5fd7dda1044002fd6a82fd799fd7dbfd7,0xcf223e3fd34fb5b5fd7de3377fd7d7fd7d844fd5d1fd035fd611b5fd6a9b5b5fd612fd7df2b5fd759b52fd7e0fd7e12e172fd7e22e1b53e3223327272e0fd162,0xb5b52b52e13e0132afd7e3dcfd7e42233030e6d70e66303003700731327bb310033fd7e530fd7e52b5fd4ff20e420e1a00103002fd4f820e810e110e02303c63,0xb53272fd500fd5b42fd7e672fd6ac3c63b506303e00033fd7e73f2800fd7e8fd7e9fd7eafd5b463b33fd6ad33b1b13e000500fd7cf330103300300fd4fafd5b2,0x63f1233b33fd6ae33b1b13383e000200213e0172fd6af2fd7e74afd6b03232e0fd5013102212017001fd6b121fd6b22e0fd15a2fd7e425262fd09b252e562522,0x332fd163fd6b3fd711fd72b2fd7eb2e0fd7d9fd2b42e1005fd16422552552855255300b65fd7dafc12e1005fd01d55fd6b45e32e00028200385fd7eb0fd7dbf9,0x402020e3800f110e0fd6b50e483232fd7dc43fd50afd6b63002202fc220e0fd7ec0e82b50030013002fd6b720320310021fd7edb3232fd6b827232fd7dd4fd7e,0xe223fd4f9fd6b9fd79c70013220b150e26fd6ba53020e12033fd6bb0202f5c20e680e4210fd6bc2230037231213fd6bd28274fd7de4fd7effd1300fd6befd75b,0xfd7f022fd7d2b5fd79cb400b1b10e1fd7f1fd7f20e1fd5d3fd034fd613b5fd6bfb5e102fd7dffd2b9500b10e9b10e0]) c l6 n6
  have l7_24:=lSF2 rd7_24 1611 rx6 (dH rP 1071 6 [0xfd7e030303030fd7f000fd1580e1fd6c00e3fd75c0e350fd7e1f9502020e3800fd0ae0e0fd6c10e4fd7f31fd6c2fd75dfd7f32e037322323b5820073022320b1,0x50e137007fd7f47b17070e0737e127273083022728b40e122b1b1fd7f50fd7f60b200fd5d4fd165b5e1fd7ecb5fd7e2f96207050b10e2fd5d50eac90f6460bff,0xd7f78fd7f806f641b2006630037007211224426f64b1f166e0f646e0b17bf07fd6c770bffd7120bf070e810204030bf0e1fd7130e2bf0582812b222818bfbffd,0x7f910a1a00afd6c85bffd7fa1043bf003fd6c9060ea10201020e4fd7fb040010e810201030fd321f510e2fd6170e050e050b6050e067070077007e011772a717,0x200fd6187fd6ca7e2070e8707070700fd322006050e15040afd7f9470fd6cc0403fd7fa4b4fd7fc20fd6cdae1400a0e1fd6ce0ef20200130e0424244226600a2,0xa4244118fd7ec4460b61f1950e220e010e010010e1530030341440e0c40010e2fd6d10e480e030303030e3303c155ac1b1c1a1551c111c15ac15b15b1515a5a1,0xbe11511551551be11be5b1fd7ed51e251551be13a43a3aa050353fd6d233553373003713732310033530e11743004fd6d33fd7fda414fd541fd3364fd6d44e31,0x1fd6d51e3fd75e1fd7c0fd7effd7fefd7fffd800fd8011e0fd8021fd8021e6a44fd542fd337afd6d61d25b0fd543fd61aa46040e04601d25fd544fd61b300303,0xfd7fefd134b40e0fd545fd15cf03fd6d7fd75fb4fd7f0fd7ff2b500fd6d8b5bbf6d4fd800fd1545fd546fd6d90403fd80344b40fd7fdfd80120fd6da4fd80222,0x1fd53cf0360fd804fd805fd61cbaba001ba6e0b1baba6630037007211221126b1004a6f03fd806fd807fd61d00fd15cf03fd80844afd8093fd80afd80bfd6dcf,0xd80903fd80c20e0fd6dd4b53fd8034a4b40fd80dfd80e2fd6de03fd80dfd80ffd810f6d0fd258fd6df33b5c60e163033700731323732b5003b33fd6e033fd336,0x41fd804fd8061fd80afd80cfd80efd80f1441a4a4114fd25a4e0fd53d4fd61e4fd6e344fd7c1fd7f11e14e11e54e11e5fd6e41ef20fd7bffd7cbfd7eefd7fc1e,0x9441fd337afd032fd805fd807fd032fd80b22fd8104a242a42ae14afd25bae0fd53eafd61fafd6e5aafd7c2fd7f2414004fd54800fd62010014e00040e1fd621,0xe050010e1fd6240e610e11060ec20101040e0c10e0fd54950fd8110e5fd8120030300303fd1661fd6e6810e130e4fd6e70e920102040300303fd54afd5b50e1,0x10e0fd1590e030303030e3300fd6e80e1c400fd8140e1300303fd54bfd5b60e2f0d0e030303030e33de1fd6ea23070434004fd54d00fd6ebfd811b2fd154fd6e,13621196]) c l6 n6
  have l7_25:=lSF2 rd7_25 1611 rx6 (dH rP 471 89 [0xfd54e5b500f6da1744004fd6edddfd816fd817fd818fd8195b500f6d00fd6ee0e9dd0e1fd81a050e1f2800fd81b30e0fd8120fd816fd81a0e270e12fd81b42fd,0x6efbffd8031043bf003fd6f0d70a300fd81c121a1fd6f12fd7f3fd54050e220e210e2110fd6f301300a3fd81c344344010313fd6f43e17300371310037323313,0x5060ba40ba4fd81dfd81e0400384b5002300330b5b580403fd81e34730c2604fd81fa406c21bc006ba30037007211214416bcb16e0c1c16e0b16bc0fd8203f,0xd7f53b40e063033700731323437b43e0fd7cd3fd81dfd82003c2fd821fd7c34fd822a44b534b40fd823fd7f6003fd823fd7c40ba0ea10201020e4b60bb03fd81,0xdbbb7b723b70030ee20e32a0011020203e14242e0060644303044700782a14102aa0033003300341440e0fd70000fd7150e1c40010e730030303030303030300,0x64030fd25c03fd32530032811fd168228fd5514280e3fd8240fd8250010105020e13030308380303030302121]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa (LNa l7_9 l7_10) (LNa l7_11 l7_12)))) (LNa (LNa (LNa l7_13 (LNa l7_14 l7_15)) (LNa l7_16 (LNa l7_17 l7_18))) (LNa (LNa l7_19 (LNa l7_20 l7_21)) (LNa (LNa l7_22 l7_23) (LNa l7_24 l7_25)))))
  have n7:1627=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1627 rx7 (dH rP 5355 37 [0x1e04b1491494191416441141144946b1f306b2b1b26c41b01696b09f4d1e0b019694e011afd1dcacc1e0f7c1f676a6f406fb06f686f481966f7d11661a11b16b,0x1fd1e461b0b011b01b0116f49196114141161661a1e14e114414114e1114e4b16f3fb1b0614e114b04114e1b049114e06b06e081441411441146b1f7e61e3411,0x4141414e01414141b0060e0b06f076e1fd16c6e0b06b1b060b06e0c4700762f7f66b0fd1e822662b1616616acb161b06e24040e01e04e0664e2b100661b060b0,0x1e16af80161fd1ea65665b166b16e0b06acb161b06e204644040091001e1411449450e3909004401404105050e2de0b20c40b2a01050f6900b0b010b01b00101,0xafa9acc011f811f420da580f395faa0851a104b0b001e00b0190b0044010b00b20b00fd16d0b090a1101aa0b05fab0b058046440400b010b001b041144b0450,0xe3b09f4d0b00b0014041050500f53009a01050fac0101019010fd1f451a1aab06ab0b0ae1b0e0ab1b1b0a66a6b0a6a6b0e066aab16b16e0fd1dc6b06e2b0e0fd,0x16eab1b1b0a6b06ab06b0a6b1b06f7fb1b06fd0b66a6f806b06a6b06fad6b068b166b16b1fae6e21e14e11e6414e11efc0cb1e2b26b1f8261ef10fd16e1e281e,0xcb1e0414141141b0e0cc1b11b01e2b016141441e24b14b014414b0464e0161611f7c1b011616b1b06fd1e8b1b06f76116fd1ea6b0116b06fd1f86b06fd1f916,0x616b1fd1fa616161e041e041e8b21e0fd16f1ebfd1fb1e081e14e11e241e24e21ef90cb1e2cbfd1fcfd1fdfd1fefd1ff1eacb1e0cb1e04141e2fd2001fd2011e,0x2fd2021fd2031b0414fd1704fd17014414fd1704fd1701fd1711f7611f671fd17111fd1711fd1711fd204fd2051fd206fd207fd208fd2091f831fd20b566524b,0xb0f14421f1422b0f1455f142b0f1422b0b0f142b0215b05124522655f405b052b6b05b0225b052b02b02b22b02f38215fd20c2b0512a21212a2b08f14252e75,0xf1422552e2ba6ba6b06b06f0fbaba6e0b066f02b16b16ba66ba6b0fad66b0fd1f86e0b066b06e086b1b166b11696166f54a6cb1616b066ba6bab0bab1bad6bae,0x2b0bab0bad6ba6d6f0ffd20eb16b16ba6fb06d4bab06b06e3f02fd20fba66bacbb1b0b16fafb1f44f4a6b1de6b26c4b1b2ba6ba6ba6ba6ba1fd21396f39ba16f,0xd214f55f6a6b0cb6cbaf84cc616dab01f4ffd2196b0e046b0b0164616b06461b0b06b2b0b06fd177616f566b061b0a61b016a6b0d6b066b0e366b0e26b0e06b0,0xb06b06e0f686b06b06b06e0b066b0fd06f66fd06fb0e16f85f4b6b06b06e3b0b066b0d466d666d66b16b11661661b016acb66bc565e06e2b0b1226655662866b,0xfd1f9262b06e0b06b188f0258f0f2c42b22b22de215fb228512da281f182128acc2b0b05665bc22f02bc55bc2b0bc228bc2522655f485f0f52b685822552b12,0x52e3822f57225bc22552e24040e0b19464944661616443003679060f53763b060b260b063f6b62fd179161fd20422662b1161e06e2966a116e24964166106b07,0x6f7a06c476b0116e011a6e14040e0b194466f7d6644300370076afd17b161fd2056566516b1166b45b45e04cd46cde06b4b4166f7a16b06e1f1a6e03b066f7a6,0x6b063c43223355362866fd1fcfd2062266faf66286ce166fd2206619611a66b16e2bb0b10e04b14f01b1b166b1e0f311616b100b17007b12fd17fb1b1fd1fdfd,0x20722b1f852b1b1b060b2b10b06b1fd22166b16b16e01616a1b11ceb14cece416613b0b026f7a36c42b0b0661661a11ab1b1b5b3b5b3e0ceceb5b566fd1e4dff,0x7edfb1b132233f69fac3fae2fa6f82fd1fafd1fefd20822b1f44f4af4bb12f576e0b1b16b1b14f3264166106b066f8606b266b06b11661611a66bf060e0b1f32,0x6e2fa7b1006700762866fd1fffd2092266266b164040e09646494466f4966441616b100610016af47161f836566566b060f3960b066fd2236b16b1b166b11616,0xe0a161e04964166106b066f8706866b06b16b16e011a114040e096446644b1006619060fd1f41628161fd20b226626b16f191616640de6c4010b2b20c40b2040,0x1010fd2250fd226016da01610a680fd2276fd2280806fd16c60fd16cb000b8b000f1fb0e16fd16cb0600b20b20e0fd2290f66006060f66606fd22a0e1b80b006,0xb80f1f0b0060606b0cb60b14040e0cf00940090e0b20e0fd0c700100b200100fd2290e1f660e140b10b10b10e3fd22b0e0b200f76004fd22c0e010e0fd22d0e,0x100b200fd2260010ad20011050fd22e0e1b009204020f1f044b204b2e09b270907940094e29490440b20b20b29fd22f0e0b20fd0c70a04e00b2fd2300b20b20,0xb2190b20b29fd23101010b20fd23201ab2acc014b21fd2330ab2fd2340b2b2fb30b209f6670fd23679070fd237790a040f1f0f1f0a4a40b00400ca00f66010ca,0x10f660f66b2040a0f660f66449049ca99ca70074e2949044009090a04e00cafb40ca0ca01090901acaafd186014ca1fb50acafb60cacaf6c0ca70707070a4a4,0xe3b14b14e1b12f3f2b1162f3f1216440202e24e3b104e20fb7b11441b14cb14114b14cb01141104b2b6b1fd23db67070e024cb2bab1bab1f07b1d6d64b14d6b1,0x2f082b11616b1b10202e0babab1e0b0b1f88fd23fb1e1f7a0b10b1b21551b1b6f051b11fd240b6b15fd241b1b1fd242fd2435b15fd24406b2b16fd22805b2707,0x2424002f02242b122f76020b22e0820b220b222fd24570072e100bc2e0f072f0222b112b92162fd22ab1b1220202e1b12e1fd246221251228121fd2472e082e,0xfd248204707400f7a0f7600440b2b20740470fd249707fd24a0b14099b870074e29490e3fd22b9fd22f0909040b10b10b1010e01ab804b80b80b8b8f8907070,0x7070a4a4e0242442b044224a424e02244242e0fd1884e3b84e124e122442b022b04e324422b0b0242422b84cc224242e24422442e2b4cdb4f3424cdb442b8cdb,0x8b4e12cdb422cdcdb42cd2fd24cf7afd24df7af34f8a2f76f3422b8b4fd22cfd230f34fb4b42fb7f3422f88fd23ff342fd2462fd24fb82fd250fd251fd252fd2,0x532fd249b4fd2542242422b2b2b42b822b822b82e0b2b82fb82b22fd256b422fd257fd258b42f6d2e104790971010fd25a0fd22601090b204010b2b20a71017a,0x87fd25b0fd25c78064040097090794e29450e3fd22d9fd23109090406050500b200b2a04050b80707079070fd25d54a41e041e041e8b21e0a1ebfd25e1e081e,0x142241e241e2424421ef90b81e2b22e11eafd1891e0fd1891e04141e2b21b81e2fd25f1fd2601b0414b24b814414fd18a4fd18a1b21f7611fd2331fb511fd240,0x1fd2471b2b81b8b2b8b21fd2611fd26256b45b422b8248cdb4428b455b428b4228cdb4285226215fd263512855fd2345fb652b65225fd241528282b22b824b42,0x52e4b222b2215fd26428512a21212a2b2b225b4225fd2655282e1b542cecec624f6012fd266fd267fd228212b82b8b29242fb88b512fd268fd269fd25c212a21,0x212a2b2b2b5ceb5f60b522b8b5e12f4cb522ceceb52cef602b82fd0c9fd0c9b5fd22efb3f60f6cb52fd23df6022fd242fd243f602fd248b52b8b8f892e3fb82b,0x222b2b8b82fd26ab522fd26bfd26cb52fd26d2e140e04004e1090040f8b0e5fd2360e7f370e040e040040fd2560e1f370e0104a00110e0a00100100a50fd26a0,0x20e1207020a040e090994090090fd26f0e5fd2370e7d70e040fd257fd2580e1fd2700e1b20e2af47001fd261005fd26500fd26bfd26c0e0fd27100b200fd25c,0xb2020e120047009040e3fd2490e0b20e0800b200b200fd2720e02020740e090920ea202f6d0e190e0fd25d0028001fd2620028002fd26d0020e0242e042244,0x224422b0121b0440402e142e3fd2730202b2124122812112e4801121102b270702e5b1b13b0c636c4b0e01b0b0b366cfb3b0b0cb6fd274b36f7bb34b24b3b0b1,0xd9b13e0b3b33c4fd275b3fd276b3fd277b33b3b3b8b0b0343fb9b33a44ab3fd279b3fd27afd27bb3b0b0b3fd27c0e06303e1930c63e01343a3fd27d353040933,0xb243fd27e3e0b33fd27f3fb9b03e2fd2803e093343433fd28133fba3fd2833343a3fd2843fbb06403003309039310b204394e29450e29090fd0d89fd2860010f,0x30010fd18c040605050900dd0090b204013030303009c630fd28739030fd2883903a01310a380fd2893fd28a0854a49c69010de0c4010440c690a4101aa085fd,0x28b0c6580640300330034e29450e3fd28c9fbc0909040605050e1303030303030303054a4c641b0b0144144134c63114a4ac6fd28ec6fd28f4c64e5b0b044b04,0xb044b0443434434e0344afd290fd291443434334fd0d9fd18d4fbd41e14e11e64141e24e21eff0fd18e1e291e2af8cfd18ff58fd18f1ef70fd0d91181e0fd295,0x1e1431e031e031a31313131e1311fbe31181e134433113141e14e1311331e131e53e21313f1b3f1b31313131e288cd3158dede3c4581b938ce3138fd297fd298,0x3838193a281f183128acc28856b453223355328b4228b42322335f8d5f8e32b65225f595283e22323232353235f5a3282e1dcdcc6fd274c6f0ebbe0fd27dc6bb,0xc6fd28ec6fd0e03c6c63c6c6f6ec6f6e8bbdcd9d9f01f014b24b8fd29efd0dcf8ff90b0fd279b0fd2a1f5bfbffc0fd2a53fd2a6f913f923f019b23b2f92b83fd,0x2843fd2a9a4a433bbf01bbf0ebbdcbbc6bbe2f01bbfd0e0bbf01f01bbf01f01bb4dcb2bb4f01b8f0edcfd2aadcfd0dcfd0dcbbfd2abfd2acf0efd2adbbf0ef6f,0xf0efd0e0f0efd2aff0efd2b0f0e1fd2b1f22f0e1fd2b2fd192bbdcf93fd2b4fc1bbfd0e0dcf94dcfc2f5cfd2b9dcf95f96dcfd2bcf019f019dcb2bb4dcb2fd2b,0xcbbfd2bdbbfd0e0bbfd2bebbfd2bfbb1fd2c0fd289bb1fd2c1fd2c2fd0e0fd2c3fd0d9fd0d9fd0e0afd2c41fd0d9afd2c51c6e2ce31b3de3c4b313c6cd313fd2,0xc63c6313ac6131c6ac6c6f01b5ceb5b33bdb533b5b53b5f4cb5fd0dbb5ceb5ce3b3fd2c7b33fd0e13f97fc3b3fd2ca3b3fd2cbb3fd0dbb3f70f98b3f99fd2cf3,0x3fc43f9a33bd3bd3f5dbd3bdfd2d33fd2d43fd0db3fd2d5fd2d63f9bf9cfd0dbfd2d9fd0dbfd11e22c6f6ef015665bfe055bf2fd28fc62328f6e3c6c64b84b2b,0xf2d92f32f32b0fd2dafd27ab0b734b2b7b2b833fd2dbfbb3a44a33fd2dcfd193fd2ddfd2defd2dffd2e0fd2e1fd2e23b7fd2e33b7248b8bf42b25665bf22c6bf,0x55bf28bf228f32bf28215f222851242b22b229215fd2e428512a21212a288522655fd2e55fd2e652b6522552bf252e3822fd2e7225bf22552e2b2e0b01b3b3b0,0x1b0e0b3fd27eb3cfb3b0b0cbb3fd29efd2aab3fd2c7fd2dcb0e24b2b04b3b0f2cb0cfb0e2f7bb0f7bb3c4c4b0cffd2e8b0f07cfb0b0fd2e9b0f07b0b0f07fd2e,0xab0f07f07b3b2b8b3fd2ebb2b3b04b04b2b3fd2ecb2b3b2b8cfb0b0cbcffd2edcffd2eecbb0cbb000301fd2756f3036c4cf0144d9110d90fd28c1311fb90f303,0xc4cf11a11a5fd2abf975494cf40409cf494cf3cfb2fd2e8b2cf3c4b03b0cff073e0a44acffd2efcffd2f0b3cfb3cffd2f13b2cfb83cfc4b244fd2f2fd2f3b0e,0x1fd2f4cfa44acffd2f5cffd2f6b2e03443d919393d99fbc3131fd2f7f303c4cf13a4131aa3f8df8ffd2ac3fc3fd2ddfd2e534b2b244d9349439494cf4e294939,0x393fd2f89fd2f933b2fd2fa3c4b234434a3fd2fbb23b2fd2fccf9f0734fd2fd39439fd2fe399a44acffd2ffcffd300a4a431b3f07b013f074b0b043b3f07b03f,0x7cff079a44ab0f07b0f079ca9344313fd27f9fd2863939193a4131aa3f8ef90fd2ad3fd2cafd2defd2e6349ca44934434e294933939334434a3fd301ca3cafd,0x30234343939a4a4b141fd2766fd1946b011441441411434c6411311cb4cbb6f6ffd2cbb64e0b14e3b0f3ffd2e9b0b044b04e0a4b0fd3034e134e0344b2fd304f,0xd3053434e0cb4cb4b1b11fd2776f226f071b9baba1551b611b6b35f59fd2afb3f70f98535c6fd2796f2236c4fd3065fd307bab1bab1d6d64d64d6f07f08fd2ea,0xf08fd0d7fd2eff07b0f07b0fc5f07fc5fd309fc6b0b0b3fc7fd30cb3f713fd30efd195b23b2fd30fb83fd2f53fd310a4a4b0b023c4fd311fd312fd3132fd27a8,0xfd3143c64f02f024fc5f07b73c4b2b7b2b833fd315fd2f63a44ab0b0221661bcbc15512112b328fd2b0b3f99fd2cf2bc2bc2f02f02f07f07fd2f0f07fd303f07,0xb0fc5b0f07fd316fd317b0b0b3b7fd318b3b7]) c l7 n7
  have l8_1:=lSF2 rd8_1 1627 rx7 (dH rP 4872 76 [0xb2e03fd27b3cf313e01344343a3f5bf933fc4fd2df494cf344334b24434e29493cf9cf933b2b8b23fd319a44acffd309cffd31639b834fd31a39439fd31b3993,0x4434a3fd31cb23b2b8a4a4039739034731379c637493b33b03e243a3fd31d3fd31e0e063033730dd0379313a3fd2b435390b8403b3b33b33fd2f83e2b83e043a,0x3b83b8339e03431349fd31f34943b3fd1953c4b33b8934434a3f5efd3213fd322fd3239b893b33b3313fd2803391343a3fbffc13f9afd2e0494b334434e29493,0xcffd2f19fd2f9b3939a44ab3fc6b3fd31734343939a4a44b24b0e14e8a4fd0e2fc0fd0e2fd2e14ef31b0e24ef40fd18d4e133133933133a334c633493b03b03e,0x443fd3243fd18d323b0313e511332cc3f9432343b843443b0b03e644343b83b833499343434e034e034b03443343434e034434fd18d4b843b03b03e24e034fd1,0x8e43fd2a53fd2e24e134434e734e134e1b0e134343434e232363533833933c63343e4f8c3233fc2f5c33283c63c643933b83b8b43cdcd3b33fd195b03f0733b3,0xb33e0b3b33e2fd3253e09343a3b23e2b83b73b8b833b7b833b8e03b33b3339cd93f5d343e2fd2903b73fd2a6f91fd2b93f5db7fd2e3b4cdb4b334cdf72b44cd3,0x3b4b43b7cdb4b7b7cdcdb4b7cd3b3fd195fd327fd195b3fd3283c43fd2f2fd2fbb3fd3013b7fd304b3b7b7fc7fd30cb3b7fd31833fd329fc8f9d3f5e3f9e3b74,0x34b7b7b8b83f9f3b73fd32efc93b7fcab7e133c633933433833c6c633493b33b033cd3e243a3b2323b33b33e4f583233f95f96332fd2e733b53ceceb33e0b3b3,0x33b83e1b833b8b8f01b74b8b7bf4b7b8fa0b7b8b8b7b8fd332b7b8bfb7b74b74b7b7b8cdb2e0f78fd27cf78f79bffd281f78bfb7fd291f78b7b7f92fd2bcf78f,0xd2d3b7bff32bff79bfe1b7fd114bfb7b7f32bfb7bffd2f3fd2fcf79fd302bfb7fd305f79b7b7f71f79b7b7fd333bfb7b7fd334bfb7e20e0660441fba0fd28704,0x11441e0a4a34a401301a4a5fd2bdfd2d4540404e5b0e04fd2fd44a44af374fd31a4e134e0344af9ffd3333434e1fd33533a4a40e0660441fd2830fd2880919a1,0x1a35f5afd2be3fd2d5fd2d653fd336c6fd2840fd28930c6fd337fd338fd3394040994949fd2edfd0f0fd2f49fd2fe99b0fd2f5b0fcbd79fd31b99443fd32efc9,0x3fd3343fd33bfd33cb23b2fd33db8393fa19fa1a4a433038fd33ffd340fd3410fbb8fcc3c64994b0fd343fd2f6b0b73f5eb2b7b2b83fa19a44a330e066044100,0x12112328fd2bf3f9bf9c2404099fd2eefd1969e1443b7fca3b7fd33593fa139221b0b01441441241e0fd18e282fd2c3fd2d92328411311fd3442842424e5b0b0,0x44b044b04e1b7b734fd34543b24b834344fd18d4e1a40f2c400f2cb00e070e6fd3460e36060e560e3400b200fd347004a0105060e1b020102060046944094009,0x1e14100411411449450b90fd3460fd0f20fd0f201409019b9040440a14041a0b95fd3480b95fd3490900fd28c0e2a01050fcd0041900401401e0040fd34b4901,0x4140101051a1494949949949b94e294949e0fbc4b9fd34cfd0f2b9a44afd34dfd34efd34ff7349949b944fa249449f74499a44ab9fd353b9fd354a4a4ba151e,0xba54ba4565e0fd3485515150505e0ba55ba5b150605e0ba1010b6115e245405f3945405fd3555161004bc545e000b1100124450fd356208544511a00bc151e0,0xbc5e0fd349551515c150505b12525b15e0bc211225524b445b4e0353e0b45055fd19705b95e0fd34d5e6b5150fd357051434450fd358308544511a0032320550,0x5e0b40025b42205fd3595028bb0e070400bb0e1fd34e0ee50e4bb0e120bb020bb0e0400b200400fd35aa001b504b5b54066055100134420fd35b30c6244a11a0,0xb53b53e0b5b566fcdb5fd34fb5e0f69b3b5b1b15532325005b5b5fceb5002f75b5220fd35efd35fb502fd3600bf040e9400fd36100b2004010a050bfbf0e070,0xe0f730ea50e0bf20bf02050044040041e044114e2004e40e3b0004010100400a050500f370044010e250fce04e001404044900404e0040814e01414040011040,0x41001141e2414e10e311fa2010101010101010101010e110100a01010a50f750101001e00101e5a011a01064040094004e394599fd3620e3fd34b9f74090904,0x60505010f39010fd3630e1a0405fd3590fd35efd35f00fd3640b20c60b24040404009fd36554a4aa010a414e0889010fd3660801080b20b20fd3670890a281f,0x180128acc244064040094004244228420e39090040205020e120202802fd360020848020402e1b0b04b04b0b01e021e1fd0f41fd0f41e10101fd3681e0b3010f,0x1bfd3691e5b31a01e201a8f1bfd36a870701121cb14e11141e541e3414e11e1fd36b1e7a1e2afd36cfd36dfd36efd36f1ebfa21e091e1fd3701ef90a1e0a1efb,0x4e11e241e3414e11e6a1e2afd371fd372fd373fd3741ef60a1e0a11ba1e0b61b0b04b04b0fd3681e7818cb11b1fd375fd376fd198f1bfd0f4f1b1eb51cb115a,0x1e16a1e24b0b04818f1b8fd1981e521a1e381a11bc1e021b0b01e6811cb1128fd3771e321814e41e021e40101e0f1b1e03030f1bfd3781f1b117070fd3791e23,0x1a01131101a8f1bfd37a81121a14e11e3f1b1e201a71101171a8fd37bfd37c84e01e041e0fd36b1101011f1b113030fcffd37e70701151a14cd48cdcdb42b42e,0xcd81fd1988fd1981818fd36cfd3715656fd37588f4c18fd37ffd3808811a11a3aa8113118aa883232f1b8e03535fd3818b4b42882bb2bb2e04f014f01f1bfd1,0x99fd36dfd3720b10b11f1b1fd382f1bfcff630f1b0f1b8f1b8e070701f1b1fa3bbbba1a12fd384f632af63a101a0a1f1b1f4cf1b42f4cfd385f4c2441fd198fd,0xf41881fd386fd37c1a11a3aa2113112aaf1bf01b52b52e0f4cf4cfd369fd19afd36efd373b3f82b3f4cfd376fd377fd378fd37e32328f1bf1b83f753f4cfd38,0x7fd388b5b52fd389f4c24fd114841fd38a818f011fd38b81a11a0aa8110118aa88fd114fd114bf2bf2e0fd36ffd3740606fd1140f1b088f1b87070bfbf288241,0xe0414e311fd370110101e2fd3791a010fd381fd387fd38cf1bfd37cf1b10101e08181e351a11aa10110a1e24e11e18f1b8fd38d81e201a1e0011a1a1141e0214,0x4110101a0108fd3881e0010181e121a1e24e11e241e34e1141ef118fd384fd38981fd38e1e2b21ef60a125252e252528282288f1e28e199522655fa45fd39052,0xb65225fd39152856569252e3822fd3922fd3932fd3942258225fd39552895952282282828e09bdf7b4bd4f7b22b02b02e0b0bdb0dbe0fd396d4fd397d4d4fd39,0x8fd399d4d40606b0b0bde0fd39afd39bb30bdb2b3fd39cfd2c704bdfd39d4a44dabd8fd39ebdbdfd39ffd3a08b3fd3a1fd3a20bdb2b3fd3a3fd3a40bdb2fd3a5,0xfd3a67070b0b02121b0b0494c29c2494c2f46f464545e0c2fd396c2dbb04b0c2d44e0a44ac2c2fd3a7fd3a8c2c2fd3a9fd3aa0c216fd3abfb00c216fd3acfd3a,0xdc2fd3aec2bddbc2fd3affd3b0fd3b10f970b0e1c2fd3b2fd3b3c2c210fd3b4fd34b1c210a44da8c2fd3b5fd3b6c2c28fd3b71c210fd3b8f391c210fd3b9fd3b,0xa44a1a14e0949449449494c2494e0fd0f6449449fa499fa449e0fd3bb4c2fd3bcdbc2a44afd3bdfd3befd3bffd3c0fd3c1fd3c2fd3c3fd3c4fd3c5b2fd3c6fc3,0xfd3c7b2c29d444fd3c8494499fd3c9fd3ca49e04199fd3cbf74419e1a44ac2fd3ccfd3cdc2fd3cefd3cfc21fd3d0fd3d1c21fd3d2fd3d3a44a44aa41aa414e1b,0xb04b0d4b0d4c2d49a44ab0d4d4b0d4d4b01d4d4b01d4d449494e294e0fd0f7449449fd39099fd3904994a44afa5fd3d5fd3d6fd3d7fd3d8fd3d9fd3dafd3dbf,0xd3dccafd3ddfd2cafd3deca4e299499419e14199fd3dffd3e0a44a44aa41aa414e694e1fd1024e0b64b6fd397b044b04e0da4b0e08fd3e11b01616fd3e2fd3e3,0xcb44bdfd3e4fd3e5fd3e6b1fd2cbb14e31414e314184e0cb4e1cbcb1414cbcb14144b6b6ba5bad65fd39155459d64d65fd3e7fd398f3dfd3a7d4b08b0d48fd3e,0x81d4b9616fd3e9fd3ea88fd3ebfd3ecfd3edfd3eefd3efb1f70b1f52bddbbdbafd3f0bafd3f115154fd3b54fd3f2cbb0cbb0b61b61a4da4babab0b0959d66d64,0xba4b011bab0bab0bad6bad6bae2fd0f8b0bab0fd0f8d6f0ffd391ba4d6d6ba4d6fd3f3b0d4fd399b0f3df3dbac2fd3a8b0d4bab0e21d4d6b01d4fd3f4d4f02fd,0x3e8bafd3f5fd3f6bacbb0b0cbfd3f7fd3f8fd3f9fd3faf98fd3fbfd3fcf52fd3fdf3ddbfd3febab0bacbbafd3ffbafd400bafd401fd3b6bafd402fd403cbb0cb,0xb0cbb04cbb04d69b99d6ba4b014f02848d68bd8f524fd40484da44ab0e222bc2bc82822fd3a9d488b0d48fd3e8b0816168fd405fd4068fd4072f992bcfd408bc,0x815158b08b02121bce04f028bc4d4fd3e8d68dbfd4098fd40af52bcfd40bfd40c8fd3b7bc8b04b048b0e0bcb0bcb0bcf02bcf02bce28b0bcb08e1b0d4b0d4bcc,0x2fd3aab0d4bcb0b0fd3e1b0d4b0b01d4b01f02bcfd40dfd40ebc8b0b08fd40ffd410fd411fd412fd2cffd413bcb0bc8bcfd414bcfd4158b08b0fd102fd102ba6,0xba6e0d6fd416fd3e7fd3abd4d6d4b0d4d4b06fd417fd20ff02fd417fd418fd419fd41ab1fd41bb1f52bddbbdfd41cfd41dba6ba64fd41e9fd3b84fd41ffd420f,0xd421b0b0cbb0cbb0afd422f1e4da4fd423fd424babab0e214f0284fd417d6dbbdbdf524fd425fd3b94da44af028f029bc44b0e01f02f02fd102fd102bc6bc6e0,0xd4fd105fd3acd4fd3e2dad4fd3e9fd3f4d4f02b06fd417fd20fb0d4d4fd426fd427fd428b1fd429b1fd42afd42bbc6bc6b0b0cbb0cbb0bcbc64f02f0268bc16f,0xd20fd66c4b1b26b2b1de616fd42c6fd3ba616dab0161cba68696461bc6f026b0f02bcb1b1f02bc66bcbcb0bcb06f02bc6b1d46b16fd10566fd3ad6d46b06fd3e,0x3dada6e0fd3ea6d46b166b1cbb1b0b16fd42db1fd42efd42f6bc6bc6e3b0cb6994949224242e099b0bdb0fd430fd3f5fd40d060694bd4e0bde0fd431fd43230b,0xdb23fd433fc409bdfd43499fd435fd436997070a44abd8fd437bdbdfd438fd43983fd43afd43b0bdb23fd43cfd43d0bdb24421214e0994b0f52dbb044bd9a44a,0xf248fd43efd43ff24fd440fd44180fd442dd7fd443fd4440fd445c67fd446fd4479e0fd19d4545e0fd3ae9fd3bb99fd3f6fd40e06064bd94fd448fd449fd44af,0xd44bfd44c30fd44db83fd44ef9a099799070fd44ffd45044a1a14e1224494e1fd4514242e044b044b0e00b10b1bd4e0a4bde00bd04e370704e1212148fd19e44,0xfd452fd45344fd454fd4550414fd456fd4570414e024fd45842494b04b04a4e6fd4594e083412fd45afd45b3412fd45cfd45d4e02fd18a424242e044b0b01b01,0xb044bd4fd45efd45f3232443434e02f1ecc121414e0cd48cdcd22b42b482822b0f528f52b08d48fd3bdfa58fd3ebf35856568ce48fd460fd4618849a44a8e0f3,0x2f32bd8fd462fd4638fd464832fd465b83fd466f5d2b4fd467b4835358e12828b4e0cdb4cdb44cdb448b4bdcdb4cdcdb4e28cdb48e3fd468f52fd469f52f35fd,0x46a8dbf35bdbdfd10bb4fd3affd3bef35fd3d5b48fd3e4f358f35fd418faff35fd426fd42dfd463fd464ceb4fd46bfd46cfd46dfd46e8fd43eb4fd46f884848f,0xd470fd471f32b4bdfd448b48bdfd45e8cdbdb2fd472fd473fd474bdb2b4fd475b48b4fd476fd359b4fd477fd4788fd4798fd47a22bb2bb2e04bd9bd4f01bdfd4,0x7bbdf3dfd3bffd3d6fd3ecfd4050b10b1b0bdb0fd47cbdfd449bd8fd462bd8bdfd47dfd47e0bd0bdb288fd47ffd48070704bd4fd481fd482fd19f2fd3842fd48,0x3a4a4bbbbcebdce9bd9bd0b2404cebdc642cefd484ce249b0f52dbb0884fd485fd4404a44abdbd3442bdb23cec629922b52b5ce2fd39222fd39af12fd3c0fd3d,0x7f0bfd3edf0bfd406b3f44b3fd42efd431fd44bfd4638fd464bdbd83fd486fd487232fd488b8b5fd489b5fd48a3fd35e3fd48bf36fd48cf36fd1a02fd3892fd4,0x8db5e04cefd48eceb5ce4f0bfd48ff52f12dbf0bfd463fd464cdb5fd490fd491fd492fd441b5f36fd4934fd4944f36b54bdb2ceceb899b5ceb5f0bb5bdb5ceb5,0xe2f36f4cb5f36f36cecefd392f0bbdfd39bf12e0b5fd3b0fd3c1f0bfd3d8b5f0bfd3e5f0bf36f0bfd419f4af0bfd427fd42fb5bdfd432fd44afd44cb5f36bdfd,0x45fbdfd495fd496bdb2cebdb2fd497b8b5fd498b5f36b5fd499fd35fb5fd49afd49bf36fd49cf36fd49d4f3284b0fd49e8b08bd4fd49f84a44a88cd8cdcdbdf3,0x222bf2bf2e0fd3c2fd3d9fd3ee8060688bd8bd0bdb2bdfd4a0fd2d30fd4a187070882828bfbf]) c l7 n7
  have l8_2:=lSF2 rd8_2 1627 rx7 (dH rP 5422 3 [0x4cd48cde0f62b4cdb4fd393cdfd393b0f52b0dbfd3c3fd3dafd3f7fd40fb3fd41ab3fd428fd4a2ce4fd4a3fd4424a44acd8cd9b4448bdbdb2cdfd47dfd495fd4,0x86fd496bdfd4a4fd4a53fd4a2c6bdfd4a6fd4a73fd4a83fd4a9fd4aafd1a1f62fd4abf62fd4acb4e0cdb4b334cdcdb44383bdcdb43c63b4b43b4cdb4cdb4cdb4,0xcd31b3deb313c43b3b333fd3b1fd3c4b3fd3db3b3fd3e6b3f62b3fd3effd3f8b3fd407fd4103c6c6313fd4ad3dd313afd4ae131f62a38cd934bdb23e2bd3bd3b,0xdfd47e3fd487bd3fd4af3f623fd4b0fd4b13fd4b2fd4b3f62fd4b4f62fd1a122bb2bb2e0f01bdfd47bbdfd106fd3c5fd3dcfd3f9fd4110b10b1b0bdd4bdb0fd4,0xb5bdfd4b6bdfd44dbdfd465fd472bde0fd4a4fd4a5bd0bdb2bdbdfd4b7fd4b870704bd9bd4fd4b9bdfd4bafd4bbfd1a22fd4bc2fd4bdabdf1e4a4bdfd4bebbbb,0xcebdcecebdc6fd4bfcefd484b0f52dbb0fd4a2cd4fd4c0fd4454a44afd4c1f01f01bdbdb2fd0fcfd0fcb5ceb5fd394cefd394fd39cfd107fd3c6fd3ddfd3fafd,0x412b3fd41bb3fd429fd433fd44efd473fd466fd474cefd4a03fd4a2c6bdbdfd4c2fd4c3fd4c4fd4c53fd4c63fd4c7fd4c8fd1a3fd0dbfd4c9fd0dbfd4cab5b54,0xf3284b0fd4cbbdb0bdbd4fd4ccbd4a44a8bd994bd8cdbdcdcdbdf3222bf2bf2e0fd3c7fd3defd3fbfd4130b10b1bde0fd488fd497bd0bdb2bdfd4c2fd4c3fd4c,0xdfd4ce7070fd4cffd1a42fd4d02fd4d1bfbf4e194e194e1fd4d24e0545b04fd3c844a44ab0b00606fd4344a44afd475fd498fd4af0fd2d404e68fd4d3141010f,0xd4d4fd4d54e2aa14141a4e0a4e1aa0414aa041448845495fd3955549e049fd4d6fd4d7fd3b29fd3c999c2fd3f0c2fd4080606b0fd3b5b0fd4d8fd4359fd467fd,0x47ffd489fd4a1fd4b00fd2d50fd4d9bdfd440bd48498fd4da199010fd4dbfd4dc88a4a4a1a1a4a4e29e109404411494c249494e294e0fd0fd99fd3954499449f,0xd4ddc2fd3a5c2fd10e4c2fd3b39fd3cac2949a44ac2fd41cc2fd42ac2fd4defd3b6c2fd4dffd4e049fd436949a44afd4a6fd4b1fd4b7fd4c4fd2d6fd4cdfd4e1,0xfd4e2fd4e3fd4e4fd441fd4e54e2199419fd4e699fd4daa4a4a44a449e24e014984b0fd4e78b08bd8fd4e889a44a4e22242482822998fd3f1c2806068fd480fd,0x48a8fd4b20f9b088498fd4da481010a4a421214e198448fd4e9fd4ea8fd3b7c28fd43efd4eb8fd4ecfd4ed9fd4da9a4e1a4e194c249494e284e08e1c2fd3a6c2,0xfd1a54c29c294a44ac2fd41dc2fd42b4994a44afd4a7fd4b3fd4b8fd4c5f9cfd4ce44fd4d3494419419a4a49fd11b4545e09fd4eefd4d7fd3b49fd3cb99fd3ff,0xfd4140606b0fd3b8b0fd4effd476fd499fd4a80fd4c60fd4f0bdfd445bd9949940fd4f1fd3659fd4f144a4a4a4a4e514984b0fd4f2fd3b9b0fd442bdbdfd4f3f,0xd4f19a44a98994e319e0fd1a64545e099f069fd3dffd400fd41506069fd44ffd477fd49afd4a90fd4c70fd4d499fd4dbfd4e69940fd4f1fd36549944a4a4e004,0x990841010fd4f40fd3ba010dd0b20b20fd4f50fd36590a4101aa08590441064040094090494e29450e29090f069fd3e00040605050900fd4500a0405fd4780fd,0x48bfd49b040fd4d549040fd4dc49054a442842424428224284e02844b0e11b01b0b044b08fd482fd48c8fd4b42fd2d9284484e11414e384e1288121414e1a482,0x8411411a2a4ecf1e4e484e5b0e14e7b0e14e2b04e5fd4aafd4bbfd4c8fd4cf4fd4f64ef20f1e4e69494e4f1e4e284844844b0b01b01b0b044b0fd479fd49cfd4,0xabfd4bcfd4c9fd4d0fd4f744bd441414e5f1ef1e41414e1a4aa4a4e0f1e4e084b04b04bd4fd4f84e694e0a4aa4e1f1e4e084844b04b0b01b01b0f1e4fd47afd4,0x9dfd4acfd4bdfd4cafd4d14e11414e1f1e441414f1ef1e441e14f181e141e8b21e0fd4f91eb91e0a1e14e11e7414e11ef70f1e1e18fd483fd48d81ebf1e15d62,0x582585e015b15fd4fa5e3b6fd4fb55b6fd4fc55654645e0ba52e15525528522645542442255f0f55245fd4fd55b6556d6ba5f0f516d6ba45f0fbab1bad6ba55b,0xab6b0bab65d6ba558856fd4fe5f0f655fd4ff5f0f55b65b6585e085de6b25b26c4515fd5005fd501515ab6151b6da585b95154ba55bab6b1b0b65fd502b1fd50,0x3fd5045b65ba5e3b6b652bd0b12022820b22e0ce70072e0fd5052e0fd5062e0f01422f0122bb2265226fd507fd508fd5092e15228224252e482e0ce2fd50a2e2,0xb22ce2fd4fa2b32382e083fd50b232e0fd50c2e0fd50d2242ce25262e04252e442e0ce22ce22b5226fd50efd50ffd51022522822fd5112e0342ce3c624312de3,0xc421388313fd5123dd313a21312a342b23b828b5ceb5b332ce23c63b5b532f4cb522ceb5232fd51323fd1a73fd514fd515b3fd51632fd517b322fd518fd519b3,0x2fd51a33fd51b3fd51c332323823283fd51d323fd51efd51f32fd5202e1590550500fd50b2482084e01554fd52145afd522445945494545e0fd5235e522fd524,0x2525fd5252e05528244225594424e006404009409049410904994e29450e3fd5269fd5270909010fd500010fd5280406050500fd5290090fd52a0b20dd0b2a04,0x5fd52b0fd52cfd52d00884040480408aa01410a5809410454a488fd19e215fd4fb2851282fd505282fd50c215fd5212841288cc24e0645422fd1a84e1244224,0x88448522645fd52e5fd52f4244225fd5305284252e3822fd5312244225fd532428224224288f1888f1ef1e285fd4fc285cb282fd506282fd50d2a5fd522285a2,0xaa2a2a2b682582e2582a82282285665a22fa8a55a2a88aa8522655fd5335fd534525fd535528a2522822fd536225fd5375282bd026fd4fe220b9220b2022fd51,0x322820b220b222fd5387007221fd1aa122f052e0f7b422f7b22b0252e062662262fd5392e5fd53a4252e482e0fd53b262e05c250155fd4ff55f48501500fd514,0x150fd526051121150fd500208511551e05ad24e0645594549454556565455f0f4e0544be5e0fd53c5e0fd53d95f032525fd53e5e0b055fd53f552442255fd540,0x5528449fa495f8dfd507b25b2fd50efd515415fd5239fd527594919515fd5415fd542515a4fd52e1fd1ab41befd533acc4e194944944945494e39fa44494955f,0xd5434f0355f03be44be5fd544fd545fd546fd547559f0f44fd548494459fd549fd54a4959be445e0fd54b55fd54c544be44515f0f515f0f4b0545f0f5f0f5f0f,0x9544b655f0f55f0f9fd39095f8efd508ca5cafd50ffd516415959415a4fd52f1fd1ac41b6fd534afd1864e19494e79fd3904494554b644b65fd54dfd54efd54f,0xfd55054e259459544b644b64211b62b681b6b1b6fd5171441441e0b64cb248411211b64cb4e6b64422445242e1b6b628b6242b6fd5514e724e0b64245d615515,0xb15fd5181551551fd1ad15b6f055e1b05d65fd391ba54645225e025528225fd552fd553552625e145455b6b65242455d6fd391d6515e015f59fd5095fd510fd5,0x195e2b6fd5305b6fd5355b0b056ba5bad6bad6ba55bab6b0bab6546ba4556fd5395f0f655fd53c5f0f55b65b6588ba55bab6b0b0b65fd1ae66fd1215b65ba5e0,0xfd54055fd5545b64b65422889242124882bc8458f0f282e0fd1ae25fd55528522424288f0221582581282e0fd51a25252282285665bc22f02bc55bc2b0bc2522,0x655fd53d5f0f52b68582bc252e35bc2290520320b2023fd51b720fd529027923820b220b223fd556221fd1af122fd1792e09422922425e022552242e5fd55752,0xe052fd5582e582e0fd5592e002875fd55a05dd728459fd55b55495e1442e04425285e0fd55c2590550350b8053fd51c7007551fd1b015afd17b44994545e0fd5,0x435e1422455fd55d5fd55e5544240b12020027007221e022cc22820120122fd55f2e0442242242445226b02e6422442e482e0fd560232122fd56132122842424,0x242e04242e242e042241b02132233423221e022cc2e0424224244b02e442e088cd25fd502285228892b224228b22b22825fd52b28522822856b452488b4482b4,0x2cd2cdcdb455b428b4225fd1ae8fd1ae5828522655fd5445fd54d52b65228ce258fd562fd5632858224242b4252e35b422bd0b120200270072e0fd1b12e0fd17,0xf2e1ce22bb2422f0126fd545fd54efd55225226252282e1fd564242252e5ce22f0142ce25262e04252e5ce2fd5032b332233fd52c232e0fd1b22e0fa62e0ce2f,0xd392b5226fd546fd54f2fd553f252252282e1fd565b52e3fd566f01b542ce24f252fd1aefd1b3fd1212288b52fd567fd568fd55c2e04242cefd392ce2fd4fdfd,0x5042f57f2522b22b222fd525fd52d2fd360b522fd53122fd536b5ceb5f25b522ceb5e12f4cb52f252fd53a2fd1b3fd1b3b5fd53efd547f25fd550b52fd551f25,0x2b52fd557fd55dfd55e2e3fd569b52540550500fd51d21102081441e054a24a40120154a4e854454fd548445445e022a2425fd5694242e144284e124e0542459,0x550500fd51e1001551fd1b415af474e395fd39545454955fd5495e7225fd564fd5655fd56a2524245282254a42424e09fd39595e2f5afd50a5fd511fd51f415,0x54154fd5324afd5374e164549494e75449565645fd53f9fd54a5949544655fd54055fd56b45fd558549a44afd56cfd56d55fd55cfd56e4e1588a445442288924,0x212488248425fd56f285282e0fd5705892242428892525282e0fd52021582481228228464542294e12442522645959424424252e3484824842b62b62e2424242,0x42284cc2a4e3224e224e1224e12b622b04e3244224e02b04242e382242244224e024244b2e0b01b3deb3c4b01b39b3b2b01b04b31fd571fd572b3fd347cf1b3a,0xb01b01cbab38fd573fd574b3fd3a4fd5758b0b0f07b0f07b0b0b2b2b0b2b3b0f2cb0cfb0e2f7bb0f7bb0b3b0b3b0cffd576b0f07cfb0b0fd577b0f07b0b0f07b,0xf07b3b2b3b2b3b0b0b2b3b2b3b2cfb0b0cbcffd578cffd579cbb0cbb0b20b20b2fd2e8b240b204b2fd57670fd34607b91001f2c11d26fd396f2c60110b200b2,0xb2100b201b201060b2b2fd57a00b2190b20b2b9fd57b010b2190b20b2c401b2a01e00a6fd57c0b26fd57d0b20cab970fd57e7b9070fd57f7b9010fd5801b90,0x10fd5811b9061d21b02f3f2f3ffd2e9b02f3f2f3ffd57716612112b011b02fd397b021e12612112b1f3fcb11c42cb22f3f2fd582212f3f6fd58312f3fa11f3f2,0xda6f3fcbde11c42da282e081e3fd58011f0516121b9b9212121fd5846f051f082f082f08fd2eaf0822f08fd0e566b92fd368fd0e522fd398fd399fd0e52fd539,0xfd0e566fd5852f50f50b1262e3f082f082f08fd586fd5872b1f08f2226c42f0862f086fd5882e3f08822f08286f08f22de26c42826b92266266fd58166fd5892,0xe26fd5842fd58afd58b6b9b9b32fd58cb3fd2c72b3f38126f12212fd58db8b3262e3b2b2b366b3b322b3c966c92fd369fd1b522fd39afd39bfd1b52fd53a6f12,0xf1266fd57a6df626fd582b3df226dffd586fd5876f382df62b86fd58e2e382b222b2826c9226fd58f62fd5902e1047fd5910fd347740b9190b90fd0a8c401090,0xb201010b2b20a71017a087fd5920fd593780660b30b80b3fd2eb7007f2c11d25fd39df2c50b80e0fd0a800b9b9fd57b0b90b901fd5830b9105fd5880b9500b20,0xb2b301050b8b3fd58e07070707051d21e141e041e8b21e0a1ebfd5941e081e14242441e241e124421efb0b22e11eb5665b32b82b3fd2ec248fd5958428fd0e6,0x55fd136288228fd39e8285226215de8de5182c455fd57c5f1a52b6858225f1a85828282b28b82b8821b3252e4b28282b22158fd596fd5972858192a21212a2b2,0xb2258225fd5985282e1b342fd599b3fd3a424612de6c4212b82b22128612fd59a6fd593212a21212a2b2b2b366b3b322b3c966c92fd36afd1b622fd39ffd3a0f,0xd1b62fd53bb3226e0fd57d6df626b3226df62dfb3262e4b222b226c9226fd59b62fd59c2e10b0400b001b01b000b00e5fd57e0010e1fd58000b9060e4d20e1b2,0x60e0f370e011010e0a00100100a5060010e1107020600fd2ed400fd578fd3a56b000fd59d0e5fd57f006060e1fd58100b90e56fd58f0e4d70e09a01005fd598,0x6fd59b0e0fd59e00b200fd59300b2020e12001700fd59f0b00e0fd5a00e0b90e0b20e0fd5a100800b200b200fd5a20e0102070fd2ee400fd579fd3a620e520,0x20e32fd5900e12010028002fd59c0020e022b0422b021b0221121e02121e121011fd58401b91e02e00101e52e21801e201b27070121e1214e11141e241e541e2,0x4e21e1fd5a31e0f3f1e5d21e2b26b1fd5a461ef10f0511fd5a51eb91e981e5d21e0d211bab1bafd2ef15fd34851b91551ba11d25fd3a7fd3a8ba5fd53c546fb0,0xba45fd5a61b955fd5a7115f0851f08d211b15fd5a8b1fd5a9fd5aa55f306b26c45b21b9b911fd5ab1b9115fd5ac1b9511b95b9115b9fd5adfd5ae1e385115811,0xb995b9115b9851d215a116a1e254fd5affd5b05f48bc45c4b1b25b2b1f30115fd5b1b9fd5b25b91b919115fd5b3b95b91b9195a1e1bea1e0bcb1b1fd2f015fd3,0x4951b91551be11be5fd3a9fd3aabc5fd53d1b955fd5b411551be11be5fd5b5b1fd5b6fd5b751b9b911fd5b81b9115fd5b91b9511fd5ba1b91e05fd5b311b9551,3041]) c l7 n7
  have l8_3:=lSF2 rd8_3 1627 rx7 (dH rP 5418 33 [0xfd5bbfd5bc0fd28c90d81b90fd5bd0d80b91011010b200b81b801101f3b05fd5be0fd5bf5096f7d690b9b30fd22b0b3fd2f11001911f3b5fd3ae950b90b20b2,0xfd13d0990f3b1fd5a30b91f3b0b95fd5a70b95fd5b4010b200b21b301050fd5c0b3fd5c101010101051f3b156b454fd5c245fd22cfd2f25f2bb455f2bfd3af5,0x3155f3005153c436535355f1a3e0565be5e0fd5a85e0fd5b55c9150fd5c3051131150f3030c4511511a00b35323205505e0f2b05fd5c45025f2b2205fd5c550,0x280b1b100f15bb00f15400fd5c60e0b20e0f500e1f310e1b10b10b10b100100b200100fd5c70e1fd5c00e0b200f500050e4f150f150010e1fd5c820f15020f15,0xe0100b200100fd5c9a001c904fd5caf974301fd5cb6f3036c4c90155b3110b30fd5bf131120f3030c4211a11a00b5fd1e4b5c9fcdc9b5f69b5c9fd3b0fd53e3,0x6b2fd57ab263fd149b33b3c9df3e0c9fd5a4c9fd0b3c9b1fd5a9fd5aac9b1fd5b6fd5b7b35b35fd5c1325b835f1225005b3b3fd5ccc90fd5cdfd5cec902fd5cf,0xc9220fd5d0fd5d1c902fd5d20fd5d30400100fd5d400b20010e2fd5d50e0100100fd5d600b2001010a0506600fd2f30f51bf00f510e5fa70e160be05050e650e,0xf510520f5102050011b01401400b010b001e0b01e20101b04b045010fd57e010fd09c01101e001e001101011fd0b301011fd5ab011fd5b800f3700110100d20,0x1050fd5cc01e001101011b900101e001081e5011d20096f49690b9900fd2f41001911f295fd3b2fd3b395fd53f90fd34b0fd5d7fd5d80b90fd57f0b90fd14b0,0x990f291fd5a50b91f290b95fd5ac0b95fd5b901b90fd5d901b9b90fd5da00d700d7f290105fd5c40fd5cdfd5ce00fd5db00fd5bf010101180110801b9b900108,0x51f291f290101e2014101400410401e44010114e200fd580010e0101001101101101101fd5ba0e110100d201010b250fd5cf0101001e00101e58011d20106ba0,0xba00fd2f51001ba11d25fd3b5fd3b6ba5fd540ba40f3904fd5dcfd5dd00fd5810b90e0b90b9001010b9505fd5b30b9fd5de0e1d20105fd5c50fd5d0fd5d100de,0xb20c40b2101010100b9fd5df51d21d2afd5e0cc010da11fd5e1fd5e21e0048fd5e308bc408b90c40b20b20de08b90da11012a1e00660bc00fd2f61001211228,0xfd3b7bc280e3b90b900180810580820e120102802fd5d2010818010818021214009109019141041e2411449450900fd5e40e3f300b20c40b2a01050fd5e5009b,0x909fd5e6f4d10fd5e719010fd5e81900441041401010afd5e9acc011fd5ea1fd5eb0a5fd5ec0fd3d15fd5ed0fd54251a19fd5eefd5efd8fbc9e1d8b9b2d8b9b9,0xd8fd5f0fd5f1d8fd5f2f3bd8fd5f3fd5f4d8fd5f5fd5f69b2fd22fb2fd2f8fd2f99fd5e49b99fd36b9f3b9fd3bb9fd543b9b9b2d8b2b9f3bb2fd5f7b2fd5f8b2,0xfd5f9fd5fafd5fbb2f3bfd5fcb9f3bb9fd5fdb9fd5fef3bfd5fff3bfd122b20b20b2fd2fa70fd34c07b91001b240b204b2fd600f2c11d25fd3bcf2c50b200b20,0xb210b201011b201050b2b2fd60100cab90b9b2fd57b70fd6027b9070fd6037b900c4b210fd6041b9010fd6051b90b2b2acc011b21fd6060a5fd6070b25fd608,0xb251d214040447040711001e34010114e20100b20e21b21e0010a1b20b2001170171001190101011fd60970fd60a71010100101010110101e5fd1ab011fd60b,0x13114311431a311931311fd5f23131e031e3311fd60c311fd1ab34e034314131e341e14e13133fd5f73313131e1fd03113b23b21e031131131fd60d31ed34fd,0x60efd60fb443f8d3b2fd230b43fd2fb35fd34d53d0b455f2bb4fd36cb4be5fd3bdfd3beb45fd5443fd610c0313fd611d0fd6123d03d019315fd613f30f303c45,0xfd6141b93abe131bea5b2b23d033fd5f83353b23b23beb2b2fd6153fd6105b25d0f1a35fd6163d0535d0fd617fd6183d05d0be5f2b5e0fd61955fd61a5bebe5b,0xb00b270fd34e07f0abb00f15bbfd36dbbfd124bbfd3bfbbfd545bb40b204b2fd61b0b20b20b2f0afd5f90e0b20f500b20b20b2b2fd615b2b20b20b2b20caf317,0xfd61c7f0a070fd61d7f0a001b290b2010f0ab2fd61efd1240f150f150f150010b2010fd61ffd124fd620fd123fd123b2a010ab21b2c0b234fd621fd6223fc3b,0x543fd610d03c0193c03fd623c0fd5f53131fd624f303c4c913afd625131fd126ab2e03b2b533b5fd34fb53c0b5fd5e5b5c9b5fd36eb5fd126b5fd3c0fd3c1b5f,0xd546fd5473c03c03fd5fac0fd5fb33b2fd6013fd149b23b23b23fd610b2e1fd626c9c0df3c0fd6273c0fd1263c0c0fd628fd6293c0e0c9fd62ac9fd0b3c9fd62,0xbfd62cc9fd62dfd62efd126fd62ffd125fd12504b2fd6300b2bf40b2b2010b2f2dfd6310b20b219010fd6320b2010abe101bea5b2d0bf0b20b2fd2fc70f7307f,0x2dbf00f51befd36fbfbe5fd3c2bf50b200b20e2be0b205b20b2e0fd6260cafa770fd6337f2d070fd6347f2d0be0f51050505bebe54fd2364fd2fd1fd5e741491,0x19441fa214fd6354fd3c84fd5481fd602fd09c1a11aafd63611fd5f2afd616fd61cfd627fd6331b911b911b911fd0b311fd6371fd638199a1a1a1fd639afd63a,0x19fd2379fd2fe9fd5e89b99fd3709f299fd3c9fd3ca9fd549fd54a9fd63bf749fd63cfd63db9fd603fd14bb9f29fd60afd60df29fd617fd618fd61dfd628fd62,0x9fd634fd63efd63ffd640fd641fd5f5fd642f29fd643b9f29b9b9fd5d9b9b9fd644b9b9fd5d9b9b9fd644f29fd645f29fd127f29fd646fd639f29fd647fd6489,0xe0400410401e00401e44010114e20100fd5fc0e0fd60400110100d201010b250fd62a001e001e00011f0510fd6431101e20101e1010fd6491e5d2011d201ba00,0xfd2ff10fd35301b91001ba11d25fd3ccfd3cdba5fd54bba40fd3d104fd64afd64b0b900fd5fd0e0fd60500b9d20105fd6190fd62bfd62c00f300b20c40b20b9b,0x910fd6371b9010fd5d91b900b9fd64cfd5ae101011b9110fd64d0b9fd64d51d21d2afd64ecc010a11fd64ffd6501e004fd651fd6520fd542bc40c40b20b20f30,0xfd653b9fd5b20fd64db90a1101bea1e0bc00fd30010fd35401b91001be11be5fd3cefd3cfbc5fd54c0b900fd5fe0e2be0105fd61a0fd62dfd62e00b9b910fd6,0x381b9010fd6441b9010fd6491b90110fd64d11b951be14e11141e541e14e3141e241e1fd5ff1e6befd620fd62fbe1fd6541e2b21e8fd6451e5fd6391e091ef20,0xcc1e5a101010e211010101010101010140404470071e24010114e20e11ca1e0010a1ca0ca070700101010170701e5fd1ac011fd6550131e031e03114311431a3,0x1313131e1311fd656311fd1ac1e131131e834e0343113141e14e13e21e1ca13ca3ca31313131e25f1a5b4315f1afd657fd65851f1ab93f1a3b3535f1ad05b65b,0x655f1a55f1a34fd659fd65ab443f8e3cafb4b43fd3013553b4fd371b4b65fa5fd3d5b45fd54d3fd65bc0313fd65cd0fd65d3d03d0193ab6131b6a5caca3e2ca3,0xb6cacafd65e3fd65b5ca353535d035d05b6b650f310bb00ca00f310f31b20f310fd1290f310f31010ca010f31bb00ca7007bbfd372bbfd129bbfd3d6bbfd54eb,0xb40ca04cafd65f00ca0f0a0ca0ca0cacafd65ecaca0ca0caca70707070010ca010f0afd129fd660fd128fd128caa010aca1cac0ca31b3df3dfb3134fd661fd66,0x23fd2cab543fd65bd0313c03c0313afd663131fd12bacae0b5dfb3b53b3dfb33dfc9dfc0b3f3eb3fd12bb3dfdfb3dfdf3cab533b5b53b5fd373b5fd12bb5fd3d,0x7fd3d8b5fd54ffd55033c03c033ca3ca3fd65bcae1fd6643c03fd12b3c0c03c0c0fd12bfd665fd12afd12a010fa7010ca0fa70bf0e2fa7b20b60b6050504cafd,0x6660cabf40caca010f2d0ca010ab6101b6a5cad0bf0ca0cafd3027007b6fd374bfb65fd3d9bf50e1b60ca05ca0cae0fd664707070705b6b651ef904e11e241e1,0x4e3141e241e5b6fd660fd665b61fd6671e2ca1ef00fd1861e5a128fd66828c122f3f28216fd6692812da18128a2da181b68cbcc1e0c122fd3031c1c112112c11,0x1c128fd3e1c12812612112b61122822fd66a21e3fd5ba11f05161218b921212818b6cb81414e411421e22f3f1e10101e121161e03030661611707061e231cb01,0x131101b2b666b60021614e1161fd1941e361e201cb71101171cbb666b6414e011461e0fd5a3110101e1616113030667070e051616b64fd66b4b6fb7fd304b46b,0x4b6fd3e4b61b6b6fd1941b61b6226b65252e1b6b628b6f3e1b66fd66cb6b611b611b63b68b611311b6b6cbb6b63232b1b6e035356b6552b6b62b1f31bbb1b1fd,0x1b74b14fd66d62f3f26b1b10202e21b11616b1fd66e66b10b10b1b6b1b6e07070161600b61b612b1fd1b72b6b1cb101b60b21b11f3eb14fd66ffd2cb4126fd19,0x46211b6b61661b611b63b6cb2113112b6cbb1b1f7ef3eb5f82b5f3efd3e5fd55162fd58226fd5a4f3eb32b32e1b1b12fd66a663232b6b1b1b63fd5cf3f3eb1b1,0xb3b32fd670f3e24fd671b64211b62b681b6b116b61b611b60b6b2b611011b6b6cbb6b66b6b1fd305b666b6226b60202e2b6060b6b6b1b67070e02b6b62414114,0xe461e0fd5a5110101e161e36fd67261b10106b1b166b110101e0b61b6001e1516116cb10110cb1e24e11e12181b6b1b6b1b61e20181e0011b61cb11414114e02,0x1e00101e12b6010b6b11e00101b6110021b61e24e11e54e3141e2411fd5841ef0081e8b6b1fd670b61de1e2b21ef60cb1d66ba5d6bad65fd20e556b16e7fd3ea,0x6b1b166b1b166b1ba6ba616b95156fd673cb66b0b66f051b616fd6746e1b0baba45615515b15fd6751551511b655f0f55115e0455d65fd3f35e0d65fd20eba5d,0x6fd5855e7fd6765fd677fd14f5e3b6b65e0d6fd20ed6515f0f58515c6fd678b25b2fd679fd1b8515fd67a5fd355515ab6151b6a585b951545b0f0fbaf0f5bad6,0xbad6ba55bab6b0bab65d6fd3e7bad655f0f5fd14f55fd5a65f0f55b65b65e1ba55bab6b0b0b65fd67bfd67cfd67dfd67e5b65ba5e3b6b65282822f0828225fd6,0x7f2852e28858b99fd0bc22fc5fd0bc55b9288228fd3e88285665b1252e3822f65252622582255255fd5b355fd6812e2b6825858b9b1fd309ba55fd682fd3f554,0x6452255152f0812f5050202e0b1151e055b15fd68330305e0b9557070b6115e0fd6845e0fd685535fd68605b235fd68705b22121005fd6885ba155f22551b911,0x5e011b65e105dd75f2205c475fd689b1fc6fd3f65464565e0fd5a7550505e015b1155b15fd68a30307070516100b1b0ba11b0e04b14b021e4010212b11e0b61b,0x1e00b101e170701e45fd1ad11fd68bfd68c115fd68d01e06fd68e011001b01ba1e0f221e0b91b61e4fd68f1531e06f2231e05fd690b0e01b0b04b04b021e3212,0x11b11b3b332323131e45fd691ba5f88fc75fd3ebf3c556b45155f2215b95225e025528225df155fd692551b9511b65e1fa7b15b35fd693532325e135355b6b65,0x2b625e16655fd694fd695f3c5f59b3b1fd23fb1b3fd30cf3c55f2bb6fd375f3cb656faf65fd67b515fd69651f1ab9556f085f08655fd5a85f1a55b65b6588b3f,0xd693df55fd69755fd6985b65b65fd699fa7b155b1b6b1b3b656b265b2b65f2b5e0fd5c555fd69a5b6b65fd3ecfd552bbb1b1fd67cbab1bafd69b62f0826b1b10,0x202e01b1b9616b1fd69c55b15b15b15f220b105b255707015152b12fd69db61b6100dfb1df5b1b960b21016b1c4bafd69ef70ba126f22621b9551551b611b6b1,0xb131126b236c425b8f77fd3edf77fd553b5f44b5fd67d62fd58626fd5a9dfb32b3b12f652255b35fd693b1b15fd69f35f382325b8c9b1c9b13fd5d03fd6a0f3e,0xfd6a1fd12cfd12c2fd6702fd6a2b3e0fd6a3fd6a4b3f98f77b31b1fd6a5b1b3df1b3fd693f1ab3b1b1c9b3fd6a6b3f3eb31b1b2b1dfb8b9b8b3b1b1b3b3b1b1b,0x3c9b1b1c9f77fd376f77f3ef77b1f4ab1fd676fd67eb1b1dff08fd587b1f08b1fd138b1b1fd5aab1dfb1b3b1b3b1b1dff65b1b1fd683b1fd68ab1b3b1b3b1b1f,0xd6a7b1b2b1b1b2fd6a8c9b1c9b1e0fd5d1b1b1fd6a9f3eb1b1fd6aa5fd6ab5ba218525815b11551511b655f1a55deb1f71fd3ee5566522550202e055b15fd69f,0x506070702b625005b1ba5b1fd30efd3fc55b1b15155f2215f5055b1f225e861551511b655f1a55115e0b255b15fd6a7b15f2235c4535355b6b65e0fd3fd6fd0d,0xe66fd677ba6bafd6ac22660202e066fd69c6b1b15f22605b25570701515262fd6adb61b610066df66c45fd6ae5ba21f5052581561551511b65e0b9155f1a55de,0xb1fd30ffd3fe55b1b1552f0825e00202e055b15fd6a8505b2b15fd19270702b6250051ba1ba11b0b05464561e0fd5ab1e301051551b111b15b150601e451e001,0x5fd6af1e45d2115d2115a01e05a01100fd3f054645ba55fd6b065e0fd5ac550505e015b95155fd6b15b15b15060b155b115151590105fd6b25e0161b6151001,0x155950b9101e15fd6b35ba218525815b15b15e011b61e2fd3f15464522550202e05b150605b615151010212100fd401556ba5ba55fd6b465e00505e0fd5b355f,0xd6b15b15060b155b115b9105fd5df5e0161b65f051515fd6b5001e35fd6b65ba51b95e0815b15b15e011b6551e2fd0bf5fd402556ba565e0fd5ad550505e0fd6,0x815b150605b655105fd5df15b951b6100]) c l7 n7
  have l8_4:=lSF2 rd8_4 1627 rx7 (dH rP 5196 57 [0x4fd6b7fd6b80fd355ba40b9190b90fd6b98010dd0b20b20fd16d0fd5dfb90a1101b6a085b901e006ba0ba00fd3101fd0bf00fd0bf1b611b65fd3f2fd403ba5f,0xd55400fd5890b90e0b9b9fd5ae0b90b901010b9505fd6810e1b60105fd69a0fd6a0fd6a9010fd6af1b9010fd6b21b9051b61b61b0b64b04b6b611b621e321211,0x81e18b6fd6a1b62de2b611b61e651e0581e6b615181e3b61dab0b6464b6b611b661e3b61b68118b6b1b666b6b611b61e65f051e5b61cbb61da1b01ba1e2b11fd,0x6ba1e451515ab61b054b045fd58a1e551585fd6aa5fd6adfd1b951e451e25f051e241e041e8b21e0fd16f1ebb91e0a1e14e11e241e14e311fd58b1ef2081e55f,0xd69dfd6a251ebf0512bc8288bce048d48fd6bb8fd6bcbcfd6bd8bc8b0b08b0b022662e0f028281661fd6be22fd314155121122f028f02bcb011fd5afd488b08b,0x88fd6bf8e0bcb0d4bcf02b0bcf02bcf02bce28b0bcb08bc8f02bc88bc1d4d6f02f02b01fd6c0fd1b8fd6c1b2fd6c2b2fd6c3c6bc1fd6c4fd356fd6c5fd6c6bc,0x18ab01b018a88f029bc4b01b0d4b0d4bcc2fd5b0b0d4bcb0b0fd668b0d4b0b0d4b08bcfd6c7fd6c8bc8b0b088fd6c9fd6cafd6cbfd6cc8bcb0bc8bcfd6cdbc88,0xb08b02fd6bb2fd0ec2b1f0822820b22e0de70072e100bc22fd6cefd4092261216b1b1220202e152282212512112e082e0df12fd6bc2fd0cd22b22b123c42e083,0xb1232e3bc22fd314fd40a2126122125121122112e0df226b1b12e1b1225228225fd6bd5bc55fd67f500b12182081e1511800bc55fd6cffd40b5e0fd5b155155f,0xd5b315b9565050522b12525b12e211225110660bc00fd3151001bc40fd35604fd6d0fd6d1bc1185fd404fd40cbc5fd5550e3b9b9fd5b20b90b9010b9fd6d201b,0x990b901fd6690b9105fd67f0b9500fd6d300b90fd16d0b20dd0b280105fd6d40fd6d5fd6d6008810101801088a01e00a5809110151812fd6c72425320b2023f3,0x720fd6d3027923820b220b223fd6d72112002fd316bc22fd6d8fd40d25512152202022121e02e1fd6d952e3112e082e0fd6da202c475fd6db05dd7285fd6dc5,0xbc1551e02e011225524fd6c85455350b8053fd1ba7007511a00b1fd317fd40e5e0fd5b455650505122155b15fd6dd2b02421200270071e121810110121fd6de0,0x2b0bc11b0b021e5020121e021221e428112fd6df131e02fd6e031e02812121e221e42122b02421322331131e32b021b021e221e1212e08fd6c928858f1a2288,0xb82b221228b22b22825fd6d42852e1566528fd6e1828b32fd2462b3fd318fd0ce55f2b288221585182522655fd5b55f1a52b6858228df2582582e1b1252e3582,0x2fd6ca2bb2b1228020b2270072e10022defd4052bc22fd6e226b1b12202021216252e31215212122df22f31bc2f99212612212512112e1fd6cb2b52df2382e08,0x33fd6d5232e4fd406fd0cf226fd5b6df2e0b12f65b32252282e082b1c92e3fd6e3f31b32fd6e4b3fd2cf2b312b121288b32b12e3fd6bffd6cc2f57fd0cfb1f65,0xdf282b228b222b1fd6d62fd5d2b12e1b3b1b1b3b322b3c9b1b1c92fd377fd0cf2b12df2b1dfb1b1fd5b7b1dfb12b1fd66ab3df2b12fd6d9b1fd6dd2e3b1c924b,0x5451500b11e002081e221a10110151a0051bc1bc11b0b0511fd5b81e4fd5ba11b91050121b11125b11e421e028115d214fd6cd545e000b121802081511a001e,0xfd4085bc55fd6e555fd5b955650505155fd5b315b95225b1b12521212e1121e0b2e031fd6e6fd6e73f6bcf1393b23134313939313a4131aa38fd6e8fd6e93fd,0x43dfd6ea8494cf3b2b24b233494934e29493b2b233cf9cf93a44acffd682cffd6d83e243a3b23b234fd6eb3943939a4a4340fd6ec3f6b040b2b20c40b2010101,0xb90c4013da01310a380fd6ed3fd68708066030b803fd3193003d211d25fd430fd1bb500b20b20e0b90b90010105050b800b80303030b83fd6ee030fd6ef3b90,0x30fd6f03b9051d2132fd6f13fc4232323c0133fd6f2313fd6f3b832322b2b25665355332232fd378b522fd431fd432b52fd55735c05c0332b823fd6ee265225f,0xd68352fd6d93c0b835fd6f43c0235c0fd6f5fd6f63c02c03232382b232b282e1064040f370f37fd31a40f370f37fd6eb29119240042fd434420e3f3700fd6ef0,0x1010e250201120100f37a00dd0a20f372fd6f402f37a01f370a0f37acc00dd0a280208199212120fd6f75fd6f80066090d70d7fd31b900d72fd379922fd435fd,0x43692fd558900fd6f90e3d700fd6f0060205020e29920202d70d72d7fd6f5fd6f600d7fd6fa00d70d720202d7802d7080d7fd6fbfd6fc00d7082e20fd6f70fd6,0xfdfd6fe5993114311431e031e0313b2313a31313131e1311fd6ff31181e13242343113141e12442311331e131e73e21131b232323113113131e256b4532b823f,0xd31c3553348fd700b443828b4228fd437b428322335d05d03315fd7018fd702518b9382b65225fd6845283e283b2893b8831323232b28382b2313d08fd6fc318,0x3835838235d0838283a21312a2b2b22e1342fd7033fd43d24312fd7043fd687213b83b23138313c03c0313a21312a2b2b25665322335532fd37ab522fd438fd4,0x39b52fd559322335c05c03265225fd68552fd6da3e223232b232b2353235c032c02e244224214221121e30101e021e0223030121121701fd6f771901e12e1318,0x1131101b2121e12104909c67e04f1f7fd1517e2a747dd7dd7007797fd31f009fd12e5507607709077170077afd17b771fd705757fd7067fd5bb7fd5ee7e4fd7,0x799c6494949779c6749497494e0fd12e49949fd55bf1f17f7afd708fd1bc71797b27471717b27971afd709acc714fd70a1fd70b7afd70c87fd444fd70dfd70e,0x78f1f77fd15179fd5bc9fd5ef9979a44af1ffd688f1ffd6dc7e1a747fd70f7fd710774747979a4a4070700b900c40e010e2707070707700b30e3fd5bd006050e,0x5b20e09070707070e2547471717e2fd1bd01dd0117e0add7dd774477417fd5f07707017e40707fd711007070e057fd71271e147474471171e24717114e217717,0x1e0fd5f11171e47171e477fd1bd7711fd17b71177971717afd7137fd7147711711717171717171e68711fd7157101e04fd71601e0490101010101a01e2011fd7,0x17011801103040343003141e14e10e311fd5f201010101010100dd00130303030303030301e1048fd71808b440108dede0c4081b908c008d0fd6fc0a21012a28,0x806b4030fd24903f5e300328b4228fd43eb4280e3d00d000b60205020e13030308380303030302e157575757e2fd0ed575705dd05dd7e087fd321477557fd5f3,0x7707057e45fd719707b87710e070705771005665bb77fd31d7557bbfd37bbbfd1be5fd43fbb5547fd444745fd71a577675fd5bef0afd5f45f0a7f0a56565e217,0xf22715fd19277fd0ed77fd0edfd1be7fd71b75fd71c7fd71dfd71e7797b2717b2757575f0a75f0a717b2717b85fd71ffd1be55a717a515c0dd04ddddfd720fd7,0x210c6b5dd49010de0c4010ddd00ddc00add101dda5ddf0a066030033003b5fd37cb5fd1545fd440fd441b55fd55c0e3fd5bfc0fd5f50c00c00606050500d700f,0x2430303030303030305fd722fd154557575757e4f0a2757028705dd7fd3227fd7234757fd5f6770507e307b877907e05fd7247070e0717a005665bf7fd24a7fd,0x31efd3237557748fd725bf47828bf228bf2577675f2d5f2d7715f2251782b65225527e217b2879897b2272728782fd72687717b8717b2757275f2d7287a21712,0xa2882e130137937130a3434013033730dd0379003fd72735343431313e2711371cc3fd71b32434113fd5f73e4001b833fd70f3b4353503873903c07313e2fd71,0x332375fd71c37283fd72843b83fd4485053fd1ba03b9353fd5f8335533c0730dd0379313a003e10530e170700f220f5000b2b207070870780f2db806607007bb,0xfcfbbfd1bf5fd449bb5bb0b80b8fd72900fd5c0f0afd5f90f0a0f0a060605050e1707070700100105fd72afd1bf5b800b8b8c0b830c03793713083fd72b34063,0x33730dd0379313a003fd7103b53b33b33e2fd7143237fd71dfd71e372fd7263b8b53fd44afd55d3653b33fd5fa33b1b13e0b83e0b83b830b8b805b80033c099,0x31383fd72cfd72d3f9ab53635313fd72e33c013fd72f3fd150b8e03fd7073b535f383f1253b8b83fd7113fd150385fd71935fd724856653553b5fd37eb5fd150,0x5fd44bfd44cb55fd55e35fd5c1c0fd5fb5c03c0565655fd68a55fd6dd353535c035c05fd730fd15054e11e321e22fd71ffd72220187110117184e014e011411f,0xd5ff1101011211fd72afd73030307070151e1a1e34e0b011494e0a44114e111441e14e084e0fd4574414b044144b24e014e1141e14e0fd4514e01b01b0114141,0xe3b01b014414114b8b2b8b21e2414414114011b0010110c4010da0101010101e001e00118011fd68e01011040b00b0b01001e24b04600b2010e0101001101101,0x10e1101060b80101010101e1047104710101010109010a010110171017108710fd73171011040404470071e14e10e311fd60901010101010100b2001101050b,0x8070171070701e1044004e100400fd60a0ea10ec10e110100105fd1b400fd732fd7330e0fd73400100fd7310017004040e810100800100100fd7350704400442,0xe410e410e4110028002fd7360442fd737fd738fd45724112fd739fd73afd68e112b82b22a28112fd73bfd73cfd731112a1e12a1e1b041422b8144121122fd45,0x2fd45342fd560121b811fd60b1fd6551e3fd68bfd68c12fd6df12b812112e0b222b21e2fd732fd73312fd73621121e344144224c6114411241e041224fd45844,0x2112b04411242b2242a1124e0112441e041b824242fd45b2428121b0114141e3b01212412112e21e241221210110304034300331040431141e124420e3101001,0x10101010101010100dd0010b20a013030303001130131030fd73d31031013101310fd73e31081e22121e221e33113112128242142241e5213e02323131e4331,0xb041422fd32414412fd17f11fd1c022fd45942442fd45b24fd73ffd740121fd1c111fd60c1fd6561e3fd68f12112f2211fd741fd19212fd727121122fd74222f,0xd74322cc2b22a2b21e2fd74412112fd73e11fd745fd7462112112a112a1e23114311431e031e031831313131e3fd17f1e132233113141e124e024311331e131e,0x53e2131323231313131e32121e221e42fd17f3112311242124421e52132323e0131e43e0232323233133cc33133a3e42332fd74233283fd74743232fd1c2fd45,0xe23b33fd1c31313e0b323e2fd7483e013311332cc323e02323e3133cc33a331323232313e511332cc32323232323e42332fd743332fd1b2232fd1c4fd45f223e,0xb323e223e02b833141401101a110fd73d0119001fd7441531e00fd73e3011fd749fd74a4e014e311fd60d1e32110013e02323132121e13e00112fd74b31e008,0x1212011012100100121224241e1322321e2332421421e000133113231]) c l7 n7
  have l8_5:=lSF2 rd8_5 1627 rx7 (dH rP 5462 19 [0xb438b48383cdcd3f72332e0cd8288fd74c8fd74df2a8fd74e85656fd60efd659fd69488fd74fb4b44b48fd750fd75188b4fd7528e332cdb83fd753f5d2bd8e03,0x55328822cd8cdb482b2fd7548b4cdb4cdb4cdbdb4c6c68e0b4e28cdb488b48cdb488f2abdbdfd1c5f2a1fd755f7af2a1fd756fd1bcb4fd5c2fd60ff2afd65ab4,0x8fd66bf2a88fd691fd695f2a8fd6e1cdcdbdb2c6c6b44b4bdfd728b48bdfd74788bdfd74f8b41fd757fd358fd758fd759b418afd75a1fd75b18a88cd9b448b2b,0x4fd75cb48b4fd75dfd75eb48fd75f8e156655fd74cf095fd24cb356b45fd468553855f3853c43223e15532b652255fd69655285b3f385515e0fd7605e0fd7615,0xb65b6553232b15e035532b652255f1a552b2553f098fd74df09f093832fd24d23fd3275665355328f09228fd469f092838f38f3858f38b93838fd762fd763383,0x8f5ffd7643828382828832323e22322f088382835fd6135fd76532b65225fd696528353235fd7663282e156565f388de322335fd7675f1a32b65225f1a5283b0,0x8fd74e8b03832f8a23fd3283553288228fd46a82838f383138fd768fd76938381b9382131282883e22322fd1c683828353235fd76a3282e1323232323e223232,0xb23fd74fb533223fd46323b33f38b33f3833223e0b323e0fd76b3e0c0323232b23e223232b83283e02fd76c3f5d232323b8893e22322b8856653883355328822,0x8fd46482835f388f38583835fd6105fd65b32b65225fd693528338fd76dfd76e38383232288353235fd76f3282e1342ce3c624312de3c421388313c03c0313a2,0x1312a2b2b2b5ceb5b332233b5b532f4cb522ceceb52ce32b823f123c9c0b3c032f3eb322dfdfb32df33b83c033232382b22b283c0323c0c032c02e13fd750b43,0xfd250335533553fd46b5053fd76203fd7683353fd61153fd65c3353fd61353f1a35533fd76d33830833d03313838003e505303e0532305fd77030283532305d0,0x302b256653c38fd751c3c33832fd25123fd329355328c3228fd46cc328385fd7608fd7635f0d8fd76938322335fd7715fd77232b65225fd69752838fd76bfd76,0xe38d09382838282883e22322d783828353235fd7703282e106b4030fd25203fc83c30fd3570c33d0340fd358043fd773b4fd37fb485fd460fd46db45fd5620e2,0xf0d0fd5c3d0fd6120f0dd0fd65d0d0010f30fd774f3001fd775b90fd18c060605050d00d70dd0d70d00b20c001303030fd7763fd76d0088380fd7773d008380f,0xd6fb3d0083a01310a3809310b25885c3fd220c3f0dc3d7fd253c3fd325f9dc3fd778c3fd779c3fd380c38c3fd461fd46ec38fd563f0dd7f0dfd159f0dfd77afd,0x77bf0dfd77cfd77d8fd66cf0d88fd692f0d8fd77ed7ddd78d7fd74888d7fd77ffd76bfd76e88fd780fd78188fd6fbd08e2353535d035d03d08fd6fc3e253235d,0x32856b45348fd752b443832fd25423f9e28b4228fd46fb428315fd7618fd764518b93832232b65225fd69852838c03a21312a28832322fd0ed838282e156652,0x882f2055fd14a288228fd462828f202b82b8fd78225f228f22582855fd6155fd65e52b65225525226258fd776fd77f28582e2b2b228b8fd78325822552b82252,0xe68b84fd75c45fd256f9f5d0b4e055fd784fd4755055fd1c70515e0fd6165e6c0150fd7770511511a35a50130155a0022323205503232e100283325524fd75d4,0x5fd257fd32e5fd467b45b455fd785055fd1c805b95e0fd617550505e3c0150fd6fb0519511a0055f2d220535fd76f0323232302822588525283306b403fd754f,0xd75eb43f5a30fd25803fc93003b4fd381b48b40fd3590fd786fd78705fd7660fd76a30e3fd5c4d0fd6180d00d0060600fd5c500fd7883fd76fc0310fd77003d0,0x1938385fd789f2d00d700d73030e0b200b2303008e000fd78a08fd78b08b400fd78c080028890b231008b20b20808d0020206b4038fd75fb43830f6d03fca300,0x328b420580830e3d00d000b60238c03108038132320e13030308380b2e0f331fd78dfd78efd78ffd221f331b89b2e1bb4bb1fd790fd791fd792fd35abb1f63af,0xd7931fd7941f63af018f01f01fd795c6bb4bbf01bbf33bbb2b2bbb2b8bbe2f01bbf01bbf01fd47bbbf01f01f33b2b8b2b8fd14fbbfd5c6fd61bf33fd65fbbf33,0xfd66df33f63f33fd69bf33fd6e2bbb2b8b8fd729bbb8b2b8b2b8b8fd782b2b8b8b2b8bbfd796bbf63bbfd797bbfd798f63fd799f63fd1c9640fd79a6fd221040,0xb2b20c40b20b201010fd79b0fd5c9016da01610a680de6c4010f6166f610f6100b8f6100f15f61fd382f61fd1b76fd47cf61600b20b20e0fd5c70f31006fd66e,0xf31606fd69c0f3160e1b80b806b80b8b80f150f15060606fd79cfd1b760f0abbe000fd79d400fd7960e1fd61c0e9f370e450e220e120e010e1fd79e70a00120,0xfd79f0e0a00100a001c00fd47ffd564400fd797bb00fd7a00e1fd61d0e9d70e050e3fd7a10e1b2020e190e1fd7a200a001200fd7a3c00c070e0900b200c00010,0xfd7a40bb0e380e0b20e12020700c0fd4802400fd7980e820e220e020e1200120c0047fd7a50fd35a74010fd7a60fd5c901090b20b2010b2b20a71017a087f0a0,0xc0710660bb00b87f0a00fd1ca7bbfa3bbfd1cb5fd481bb50e3fd5c8f0afd61e0f0a0f0a0606050500b200b2b80b805b80b8b8070fd79e7f0a070fd7a27f0a05f,0xd7a7fd1cb52fd11cfd4822422fd7992fd384bb22fd1ccfd620fd660121fd79c0b1022fd72a2e580202b2121fd7a770702e38121212e5801121102a1e041e041e,0x8b21e0a1ebfd17f1e0a1e142241e241e124421ef90b22e11e9fd12513b5ce3c6c62e04f2f2fd0a92e0fd76cb52fd7a82e43e322ce2fd48e22b32fd7a92322332,0xfd7aa322fa62e0fd7ab2e1b22e0ce2fd0a9fd621fd661fd6a322fd72c2e1fd7ac2c6e0b5ceb5f2fb5ce22c6c6b5fd14db5e0fd14d2f4cfd385b5ce22cefd484b,0x5ce2f2f12f7afd7adfd1bc212ce2b22428b512fd35bfd7aefd7af212fd7b0acc212fd7b11fd7b22a242b22b828f2f2fd58c2fd0a9fd0a9b5fd5cafd622f2ffd6,0x62b52fd66ff2f22fd69efd6a4f2f2fd6e4b52fd6f1fd72bfd72d2e3fd76c2e0fd7b32fd7b4b522fd7b5fd7b6b52fd7b72e1334323b33b333fd4873e2fd7b8323,0xf95f9633c6c63b5ce3b33b333f5d3e2fd7b93fd0db3bdceceb33e0b3b33e2fd7ba33b32b323b3f3836c42e0122b3262e4b522b3fd48f23e0263f12fd5cbb322b,0x12fd6a522322b8223832b332e4b22e0df262e1b1256b45348cdb443832b823cd355328b4228cdb428315de8de518b93c4322335d05d032b65225f1a52838b831,0x38d0fd6fc3838193a21312a2b2b23e22322b28382b2353235d03282e1323202303e1c030dd3e013232003223fd490223e1223b123e1fd72e3e0b833833002332,0x302fd7bb303232302b2302c0066030033003340fd35b043fd7bc2fd386b522fd485fd491b52fd5670e3c00c00010f30010fd18c060205020c000dd00c00b2080,0x1303030300c0dd30fd7bd3c0030fd7be3c003a01310a310b23b8082e133133fd7bffd7c033b5ce3b33b333fd7c13e0fd7c2323fd71dfd71e3fd7a83b506303e1,0xdd33c03fd7c33fd15400fd492fd56863b33fd62333b1b133fd6f23e00050042fd7b9212fd1cd12212fd7c3132fd1233112e0a22b522fd7c4fd49322fd1cdfd6,0x25fd663b322fd7c5fd6a622fd72f3e0232e2323fd7c6fd7c72332e31e142241e641e2424e0241efd0fa61e2f181e2a2e11ef50fd12311a1e0b81133a32323232,0x3383e2232fd743323232313e51132fa6322fd160fd494223e0b323e22332fd7c88fd783f232fd7b3fd7bafd2d325262fd0a3252e3b2b2282825fd7c928525fd7,0xca2852e2885665f2355fd0a3288228e0f23255fd6265fd66452b65225fd69f528258225fd7cb5282282284fd7b4fd2d44066055120fd7bd0211a11a3aa201301,0x2aa00fcec0b5e0f75b5fd7ccfd498fd56966fd5ccc0fd627c0c0b3fd5cfb3fd7cdb1b125fd6f452323250053232e1002fd7ce332fd7cffd7d024fd7b5fd2d540,0x66055120fd7be0219a11a0031120b230c0299b5fd489b5fd565b5fd35eb5fd7d166fd5cdc0fd628c0c00b10b1b3fd5d0b3fd7d225fd6f55235fd76f005fd7cb3,0xfd7d3fd7c1232fd7d4b832302fd7d522fd130fd7d6fd12ffd12f2fd7cf2fd7d73e0fd7acfd7b63fd2d6b50b1303fd76fd0310fd7bb03c013fd7c73fd130310b2,0xc0b8990b1b1030033003b5fd387b5fd130b50fd35f0fd7d8fd7d900fd58f00fd15800fd5cec0fd6290c00c00b10b100fd5d100fd7da00d7c0fd6f60c00d7303,0xfd7db0b200b2fd7dc30300c0fd7d5fd13000fd7dd22f0a42f9b202602210012112002fd7de2b52fd7df2b32382e0832c02e1332fd48ab5226c0c00b1022532,0x8002822302fd7d532e3fd7e0f0a32fd7b73f9c2023038831003132320fd7e1fd7e20fd360b500fd7e30fd5d20080b208b200fd7d5c002020b1b10300330032fd,0x388b5200fd59000fd1ce00c00c000b10200c00c00303030fd7ce3c0042fd2d9212de12212fd7221221e02282232a2113112282fd11ffd48c22fd389b522fd1cf,0xfd62ffd665fd6a122fd670b322fd7302e1832823228fd7d623fd7cf32e6b2e0bff32bff64bfb2b2bfb2b8bfe28fd114bf88bf8f32bf88f641fd7e4f86fd7e5fd,0x7e6f641bf4b2e1b89bf1fd7e7fd361fd7e8fd7e9bf18afd7ea1fd7eb18a88f329bf488b8b2b2b8bffd5d3fd630f64fd666bf8fd671f6488fd6abf648bfb2b8bf,0x8b2b8b28b8b2b8b8b2bffd7ecbf8bffd7edbf8e20660046f86640fd7eeb80b80b8fa0f5100f51b6fd38afd1d0b65fd49efd1d050b2b200b20b20e0fd5d40fa70,0xb60b6085058010b20b20c4010fd5d60fd7ef010ab6101b6da085b9015c40e1b60b805b80b8e0fd7c90b60f51050505b6b650660bf0b80b8fd3327007740fd36,0x1047fd7f0bffd38bbf85fd49fbf50e3fd5d5f2dfd6310f2d0f2d010fd5d6010fd7f10606050500b200b2010b2090b280b805b80b8e0fd7ca00b2b27070780708,0x7a01710a7809710858850fd7ec040e510e080010a00a00100100a050fd3330f2dbfe000fd7f200fd6330ec5020e1207020500fd7ed040e580e080010a05d000d,0xfd334fd4a15bf00fd7f300fd6340e85fd7cb0e220e12008701e24e0a114a4e0a44114e111441419114e1a4e0a4414b044144f8b4e014e11441e0414e0fd4d2,0x4e01b01b011b04fd63514141e2b01b014414114fd784fd79dfd7ccfd7f21e2414414114011a010110a010a0101010101e001e0011a011a010110400a10a01e34,0xa450e3101001101101010e1101050fd7cd0101010101e10b140340a043a300330034a11a44a4a010d2ade01ab90a00d200d200d2afd6360a0a01010b10b10110,0x10aacc0a0a13a01310a3a0fd7f43a0800f37a0a0a301310303030303030a1a108fd7f508400fd7f6080e0f370800a18028a0a08008acc1e00640400fd3352811,0x92400428fd4d34280e21010e25022010e22802fd7ce018921212a085a80011040041001141e14e3140101140e311fd6390101010101010101010100fd6f70011,0x1050fd7cf00fd7f701010b2101011010801e7a1445ae044115ad2fd7f85a1a1b9aa5b2aa5fd7f9115aacc5a1a1aa1e15a1e16414a4a14414a11a44a45161611,0xd2afd63a1a1a1e25d215d215fd6f851aa11a5fd79ffd7d051e2a5a15a8511a1195409090fd36290e0fd63b0ef5050e3fd4dca004a001404040040e0660fd3360,0xfd7fa1001afd7fb1fd7fc1fd7fdaf4795994114e10e19fd4d6fd4dd99490fd362409fd5d79fd63c99f03fd7fef03fd7fffd6f99fd786fd7d8fd800fd801fd80,0x2fd803494fd8049fd804a4a4e09fd3629f031fd805fd806fd807fd223f031fd808c6fd809b2fd80ab2fd80bfd80c419e0841aa4fd80d1fd80e41afd80facc989,0x9414e094949fd26f499449494e39fd4d7499f03fd59df03fd15c49fd5d89fd63d9949a44af03fd6b0f03fd6e54994a44afd785fd787fd7a0fd7d1fd7d9fd7f34,0xe2949a4a4fd4de5ba00fd7fe400fd8100e1fd5d90e0500b90e0fd5de0ec50e3fd6b2d2001a0f470010fd811101010014060e690e08060105010e01fd4df5bc00,0xfd7ff00fd5da006050e1fd5de00b90e650e1d200110640fd8126fd223040fd5deb90c40b20b20de010b908016da01e00a580911010660bc00fcb1001bc11d25f,0xd4d8fd4e0bc5fd56b0e3b90b9001fd6720b9105fd6b10b950e1d20105fd7880fd7d2fd7da01010101051d21400fd3360fd33bfd4e1fd56cb400fd8000e0fd1c8,0xb90e0fd63e0e8fd6fb0e09a01005d000110e0b200fd6fa0e2fd7d3fd7db00fd81300dd00d00e1fd13400fd814300b1b40340fd815043c630fd27003fd33c30,0x3b4fd38cb4fd134b4fd4d9fd4e2b4fd56afd56d010defd816de01fd817b90c40e3fd5dbd0fd63f0d00d00b10b10b10b10ddc0010fd77ed0fd6fc080d713a013,0x10a3809310b200d7d00d00d7303030fd7a13fd7c1030303030fd134fd818fd133fd133fd4e35bb00fd801400fd81900fd6400edfd8130e0b20e020e3fd7a2200,0xfd81aa0017050c000c0]) c l7 n7
  have l8_6:=lSF2 rd8_6 1627 rx7 (dH rP 1292 111 [0xfd81bfd81c00490e5fd7be010a05f0a00b2fd4e45b500fd80200fd6410e9dd0e0fd81d050e1fd15400fd81e300fd81f040e590e080010a0099005d000d00fd,0x33dfd4e5fd56ebf00fd80300fd6420e5d70e2fd7d4fd7dc0e0b200fd81d020e1200fd82070080800fd821080e0d7080020228808990660900fa1288228fd4da8,0x28900fd8040e2b60205020e120202802fd7d50e22e208088589414e411411fd6451e30101218fd7d6fd8182fd722280101e021211801018151e0881e6a181801,0xe201a414e0004400400fd6460ef5010e1800810f470101101050a00a14140110100fd82210010019151aa4e311fd64711001e1fd6fd1fd78afd7ddfd814fd81a,0xfd81efd820001e081881f47110110f471e241e041e8b21e0fd8231eb91e0a1e14e11e54e31e5fd6481edfd6fe1e48fd7a3fd7d781e881e1f4710480884e18fd8,0x248c28fd8258fd82689a44a440e12e098280660fd82700fcc1001211229894411998fd7e1884848e1494c24949449494484e08489488c21fd828f87fd829fd82,0xac21fd82bfd82cfd82db2fd82eb2fd82fc6419e141aa4141aa88994e01c2fd59fc2fd1d14c29c294a44a8fd6b3c284994a44a8fd78bfd7a4fd7defd7e2844fd7,0xf54944948a4a40fd8240ba0080080e010e3fd821010b6010640fd4e950e420e610205010e0b60e0506ba0046f87ba40fd830ba00fd3431001b611b65fd4e7fd4,0xeaba5fd56f08800fd5a00b90e0b90b9001010850580de0b20b20c4010b90b9010a1101b6da085b901e00e1b60105fd78c0fd7dffd7e3010fd7f61b9010fd8211,0xb9051b610fd8250bb0e3800b20e0c000d7020207400fd831fd4eb20ea280e32010028002c00020e020fd8260b50e3b20080e080e020203400fccfd4ec20eb201,0x11002c00e1280e020e020b1b10340fd832043c6300330032fd38db522fd4e8fd4edb52fd570010de010c400fd5a100fd1d200c00c000b1020b102088010c00,0xc0013a01310a310b23b80800c00c003030380308303030302e11e2442b01128242b2241144241124141f181124428242a24144142241441241e0412248442121,0xb0114141e3b61212412112e21e24122121141e0b01e3c41e0b21ef1081e0da1e3422b01e52b0b042b01ef0081e82e11eab041348fd833443832fd27323fd3453,0x4432811fd1d3228fd4f642831b6de8de118b93c4321331fd6541fd66731e2b6123113138fd834fd8353838193a11312a38283a2b23e211312328382313138322,0x121041104110101010108010b20101101e001e008110a11011040041001141e124e0240e31010010101010e110102020101e001081101e1]) c l7 n7
  have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa (LNa l8_3 l8_4) (LNa l8_5 l8_6)))
  have n8:402=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 402 rx8 (dH rP 2681 80 [0xb09b9b09b0b9b0b9b9b0f10b0f10b09b09b0e2f10b0f10b099b0f04b0f7ab0b9f4db0f049b0b0fd1dcb0f04b0b0f04b0f04b0fd1d6f7cb8b0b8f7adeb09f67f4,0xb0fb099b0f68ccfd1d7b0f48b0f7dfd1e4f49b0ccb0f7ef7ffd1e8b0f80fd1eaf699fa9f819cbb0b0cbf42f39faafab9b0b0cb9f539faccbb0cbb09f109f669,0x9b8b29b8e0f10b89e2fa89fd1899f109f10b8b2b8b2b8f7ab8b9b2b8b2b8b8fd1f49fadfaef66f829f66fd1f8f66fd189f66fd1f9f66fd1fab29e0b2b8b8fd1f,0xbb2b8b2b8b8fd1fcb2b8fd1fdb2b8b2b899b2b8b8fd1feb29b8b8ccfd1d7b2b8e0fd1fffd200b2b8b8fd201b2b8b8fd202b2b89fd2039fd1899fd2049fd205fd,0x189fd206fd188fd188b8e0c6b9fd207fd1d6c6def07b99e2fd208fd209c6f8399c6ccfd20bfd20cc6f54fd18eccc6fd20efd20ffafc6f44f4afd2139f109f079,0x9b8b899c69e2fa89fd18e9f109f10f07b8fd214b8fd195fd1959f55f6af07f849f07f4ff07fd18ef07fd219f07f569b8f85f4bfb29fd18eb8f57f6bfd220b8fd,0x221f86b8fd223b8f879fd2259fd18e9fd2269fd227fd18efd228fd18dfd18d4949494949949494994e2949b9fd229b9fd19749fd22a9fd22b9949499f409b949,0xa44ab9fd22cb9fd22d4994499b89f8349a44afd22efd22ffd230fd23149944fd2324944949494fd233494cc499fd234499fb3a4a41b0414fa84fa8144149cc19,0x4cc4cccc4fa84fa81fd2361fd19811fd2371fb41e3b91f481b91fa81fb51fb61f6cfb71a11aafa81b81f54ab8fd23df88fd23ffd2401e291fd233191fa81fd24,0x11fd242199a1a1af181fd243afa81f189f109d49f109f109e2f1efa89f1ef1e99f1099f10fd244f10f10fd244d4fd245d4f529fd246fd247d4fd2489d4fd249d,0x4f1ed4fd24af89d4fd24cfd24dd4b9f8afd1e8d4b9fd24ffd2509fd251fd2529f1efd253fd254f1efb8fd256fd257fd258f6dfd25afd25bfd25cfd25db8fd25e,0xf44fd25fb89fd2609f1e9fd261fd2629fd263fd26499fd265fd23499fd266fd267f1efd268fd269f1efd19efd19ef1eccfd26afd243f1eccfd26bfd26c9e0f10,0xfd244f108b9fd26df8b8f69f0fb98fd20efd26fb88b8fd270fd27189fd272fd2738fb3998cc8fd274f18f188f188fd275ccfd1d789e0f109f0f9f109f109e18f,0xa89889f10fd24499f10f0ffd276f0ffd1ae9fd277fb9f0ffd27998fd27af0f88fd27bfd27cf0f8fd27d9fd27efd27f98fd280fd28188fbafd283fd284fbb88fd,0x286988fd287fd28898fd28988fd28a88fd1d8b9f04f7bb9b8b2b8b2b8fd214b89b2b8b29b8fd28bb9fd229f7bb9f05fd236f7bf05f7bfd245f7bfd276b8b9b8b,0x2b8e1deb8b9b9fd28cb9f04b9b9f05fbcb9f04f05b9f04fd28eb9f04f04b2b8e0b2b8b2b8b2b8b2b8b2b8b8fd28fb2b89b2b8b8fd290b29b8ccb2b8b8fd291b2,0xb8b8fbdb2b8b8f8cb2b8b9f58b9f05b9fd295b9fbef05fd297f05fd1aa19b9f4d991b99fad9f5519fd22a91b919b9f40991b9911d29fd2469fd2771b9b9fd28c,0x1b9b9f301b991b9b9f04191991b91fd2981b91cc1b9b9f8d1b9b9f8e1b9e0f5911b9b9b8b9de1b8d211d2f5af6efd29ef8f1b9b911f901b911b9fd2a11b9b91b,0x91f5b1b91cc1b9b9fbf1b9b9fc0d21d219fae9f6a99fd22b99d59fd2a59b99fd2379cc9fd2479fb99d5e0fd2a69b9f91f30b9ccf92fd2a9ccfd2aafd2abfd2ac,0xfd2adb9f04f049d5f6f9d5cc9d5fd2af9d5d5b9fd2b0b9ccb9fd2b1b9fd2b2ccf93ccfd1ab9f04b99b9f04b9f04b9f04d5b9f05b9fd186b9f04b9f049f829f84,0x9e2fb49fd1869fd2489fd2799d5d59fd186fd2b4fc1fd186f94fc2f5cfd2b99d59fd1869d59d5fd186f95fd186fd1ac1b0fd1dc41f054fd1f84f4f1441411449,0x1f48194f054fd2494fd27a1f05fbc1f05f0511fd2981f0511b9cc1b91cc1cccc1f05f051f05f961fd2bcfd2bd1cb11cbcbf051b81decbb8fd2befd2bffd2c0fd,0x2c11e291f5b191f051fd2c21fd2c31b9b9cb1cb1cbf181fd2c4cbf051f18b9f04d6b9d6fd1f9d6fd219b9fd22cd6b9d6fb5d6f05d6fd24af89d6fd27bfd27cd6,0x9fd2c5fd1e8d69fd2c6fd2c7b9f04fd28eb9f22f22b9b9f8db9f04b9b9f05b9f05b9b9f04b9b9f04f97f04f04f97b9fc3fd2cab9f05fd2cbf70f05f98f99fd2c,0xffc4f9af5dfd2d3fd1d6fd2d4b8f22defd2d5b8b9fd2d6b9f05b9f9bb9f9cb99fd2d9fbfb99fd2dafd2dbf05fd2dcf05fd1adf05ccfd2ddfd2c4f05ccfd2defd,0x2dfb9e089fd2e0fd2e18f69f029f04f97f048defd2e2b88b8fd2e3fd1d689fd2e4fd2e58fc0b998cc8f188f188cc8b9e0f04f02b9f02fd1faf02f56b9fd22df0,0x2b98fb6f0288fd24cfd24df028fd27db9f04b9fd192b9b9f8eb9f04b98f05f96b9f0488b9f04f97b9b9f04b9fd2e6fd2e7b98fd2e8fd2e988fd2eafd2ebfd2ec,0xfd2ed88fd2eeb988fd2efb98e29fa99b99b2b8b2b8f859e3b2b8b29b8fd2f09f6c9fd1799fd2519fd27eb8b2b2b89b9d5b9d59b8b9b2b8b2b8b8fd2f1b9fd2bc,0xb9fd179b9fc3b9fd2e69b89b8b8b29b299b8b2b8b2b8b2b8b8fd2f2b2b8d5b89d5fd2f39d5fd1799d5fd2f49d5d5b8ccb2b8b8fd2f5b2b8b8fd2f6b2b8b8fd2f,0x7b2b8fd179fd2f8fd179fd1af99fd2f9fd2faddf8399b9b9fd2fbfd1d6dddeb9b99e0b8e0ddccfd2fcfd2fdddfd2fefd17bccddfd2fffd300fd301ddfd302fd3,0x3fd3049f819b99b8fd1fb9f4bfb29e2fb79fd17b9fd2529fd27fb9b8b8fd1ba9b9f59d5fd2a6b9d59d5b9fd2bdb9fd17bb9fd2cab9fd2e799b8b89b89fd17bb,0x8fd305b8fd306b8fd307fc5fd309b89d59fd17b9d59d5fd17bfc6fd17bfd1b01b0414b2b84b8f5714414114491b8194fc74fd2534fd2801b21b811f921fd2b41,0xe3b91b81b81fd30c1fd2cb1fd2e81b2b81b8b8cc1b8b2b8b2b8e0b2b8b21e291b8191f711fd30e1fd30f1fd1d7b8cc1cc1b8f181b8b8fd3101b8194fd3111f54,0x491b91fd1d61de1b9cce0191fd3121fd2fe191b8b81f18fd313fd3141fd315fd316f181b0414b8fd1fc4f6bfd22014414fd18a11fd18a44fd2544fd2811b81fd,0x1c311fd2a91fc11e3f701fd2e91b8fd3051cccc1b8e0ccfd317b8fd318b81e2fd3191fd31acc1cc1cdf42cdf1a89fd31bfd31ccd98fd20ecdb8fd1fdb8fd221f,0x86cdfd22ecdd08fd23dcd88fb8fd256cd8fba8b9fd31dfd1d6fd31efd1d6f1ab9fd31ff048def1ab8b8fd177d0f5afd2aaf1af94d08fd2bef1a88f98f99f1a8f,0xd2eaf5efd321fd32289fd323fd324fd325f728fd2ffd0fd3279d58cc8f188f188cc8b8b8d0b8fd306b88b8fd3178b8b8fd328f5efd3218b88fd329d088fc8f9d,0xd08f9e8e1f01f39f01f31b8b2b2b8f01fd22ff01f0af01f88f01fd17ff01fd257f01fd283b89b2b8b29b8f9fb8b2b8b2b8f22f0af6efd2abf31fc2f0af31fd2b,0xff31fd17ff31fd2cff31fd2ebb8b9b2b8b2b8b8fd32eb8b2b8b8fd307b2b8b2b8b2b8b8fd328b8b8b2b8b2b8b8f0afc9f0afd17ff0afcaf0afa0b89b2b8b29b8,0xfd332fd17ffd333fd17ffd1b1b8ccb2b8b2b8b8fd334b8fd322b8ce9fd335fd336fd337f44ce9dfb9fd338fd1d6f38dedfb9f5efd321fd339c09fcbfd33bfd33,0xcfd302c09fa6ccfd33dfa1fd33ffd315fa6ccb8e0cefaacedfceb8b8fd223c0fd230cec0cefd23fcefa6cefd258f6dcefd284fbbdfb8fd28fb8f38f38c0fd29e,0xfd2acdff5cc0dffd2c0dffa6dffc4f9adffd2ecfd2edc0b8fd2f2fc5fd309b8fa6b8fd318b8f5efd321b8e1fd340c0fd341c0fa6c0fccfd343c0fd344fd345fa,0x6fd346fa6fd1b2b29b8fd347b2b8b89b2b8b8fd348b2b8b8b9b2b8b8b29b8fd349b2b8b89b2b88f18b2b88cc8b8fd339f32fabf32fa7b8b2b8b2b8f87f2dfd23,0x1f32f2d8fd240f3288fd25af328b8b2b2b8f2df8ffd2adfa7fd2b9f2d8fd2c1fa788f5dfa78b8b2b8b28b2b8b28b8b2b8e0fd3408fcdf2d88fd34bf2d8e21b04,0x14fd2034fd22514fd23241d5491194491fd233194fd34c4fd2604fd2861f581fd1c711f90d5f6f1d51d51e2b91f5b1b91fd34d1fd2d61fd2ee1d5fd2f3d51d5a,0x11aafd34e1b81fd2feab8fd329fc9fd341fcd19cc191cc1cccc1d5d51d5fd34f199a1a1af181f73afa21f189f539b99fd2049fd2269e2fd2419f479fd261fd26,0x29fd287fd28899f74fd23499fd353fd354b9fd295b9fd1c89b9fd2a1d5fd2afb9d59d5b9fd2c2b9f47b9f9bb9fd2efb9b9fd355fbfb9b9fd356fd3579d5fd2f4,0xd59d5f47fd30efd319f47fc8f9dfcafccfd343fd34bfd358fd359fd35ab8fd35bfd302fceb89d59f4799d599d5f75d5d5f75f47fd35ef47fd1b4f47ccfd35ff7,0x3f47ccfd360fd3619e089fd362fd3638fb3998b9fd364fd3658fc0b9b98fd2fffd366b88b8fd367fd368d5f75d58cc8f188f188cc89e0fac9b99fd2059fd2279,0xe18fd242988fd263fd26498fd289b9fbeb9fd1da9b9d5b9d598fd2c3b988f9cb989d5d598fd30ffd31a88f9efa0fd344fd34588d5fd34f9d5889d5f7599d58e1,0x1b0414fd2064fd22814414fd1a811fd1a844fd268fd26948fd28a491fd243194fd3691fd2971de11f931f951e3fd2dc181b91fd2c41b91fd36a1fd2f8fc61811,0x88fd333fd34688fd36b1b81fd3158b81e2fd35e18191f73191fd36c8ccf188cc1f181f18f188cccc]) c l8 n8
  have n9:26=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 26 rx9 (dH rP 62 77 [0xf10f4df10f04f10fd1dcf10f7cf10f67f10d5f10f40f10fd1d7f10fb0f10f68f04f48f04fd1d6f04f7dfd1e4f04f49d5f04f7ef04fd1d7f04f7ff04fd1e8d5f8,0xfd1ead5fd1d7f69fa9fd1d7f81f42f39faafd1d7fabd5fd1d7d5f53d5facfd1d7fd1f4f18f18]) c l9 n9
  exact lSr2 rB l10

def T_raw:=12297923224560881714
def wit:Circuit:=⟨[⟨.and,[0,4]⟩,⟨.and,[2,5]⟩,⟨.or,[7,3]⟩,⟨.or,[1,8]⟩,⟨.not,[9]⟩,⟨.or,[6,10]⟩,⟨.or,[0,5]⟩,⟨.not,[12]⟩,⟨.or,[2,12]⟩,⟨.or,[8,4]⟩,⟨.and,[15,13]⟩,⟨.or,[16,11]⟩,⟨.and,[17,14]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=4) (p1:=6) (p2:=22) (p3:=54) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_129888__k13
theorem PEqualNP.Outside.V_meta_129888__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923224560881714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923224560881714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129888__k13.upper, PEqualNP.Outside.V_meta_129888__k13.lower⟩
