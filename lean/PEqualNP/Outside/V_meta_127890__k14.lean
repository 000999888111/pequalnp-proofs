import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127890__k14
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


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xcccccccccccccccc
def y3:=0xff00ff00ff00ff00
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0xff00ff0000000000
def y7:=0xf0f00000f0f0000
def y8:=0xfcfcfcfcfcfcfcfc
def y9:=0x5050505050505050
def ya:=0xafafaaaaafafaaaa
def yb:=0xffffffffcccccccc
def yc:=0xff00ff00000000
def yd:=0xffffccccffffcccc
def ye:=0xfafafafafafafafa
def yf:=0xffffaaaaffffaaaa
def yg:=0xffff000000000000
def yh:=0xfffff0f0fffff0f0
def yi:=0x5500550055005500
def yj:=0xffffcccccccccccc
def yk:=0xf0f0f0f00000000
def yl:=0x3333333300000000
def ym:=0xeeeeeeeeeeeeeeee
def yn:=0xc0c0c0c0c0c0c0c
def yo:=0xf000f000f000f000
def yp:=0x2222222222222222
def yq:=0xffaaffaaffaaffaa
def yr:=0xffff00000000
def yt:=0x3030303030303030
def yu:=0xfff0fff0fff0fff0
def yv:=0xf0f0fffff0f0f0f0
def yw:=0xf0f0c0c0f0f0c0c
def yx:=0x5555000055550000
def yy:=0xf0f00000f0f0
def yz:=0xffff0000cccc
def yA:=0xf0f0f0f0c0c0c0c
def yB:=0xcc00cc00cc00cc
def yC:=0xcfcfcccccfcfcccc
def yD:=0xf0f0ffff00000000
def yE:=0xf000f000f000f00
def yF:=0xa0a0a0a0a0a0a0a0
def yG:=0xf000f000f000f0
def yH:=0xc0c0c0c0c0c0c0c0
def yI:=0x5555555500000000
def yJ:=0xfcfcccccfcfccccc
def yK:=0x5454545454545454
def yL:=0xffff0000cccc0000
def yM:=0xf0f00000f0f00000
def yN:=0x8888888888888888
def yO:=0xffff00f0ffff00f0
def yP:=0xafafaeaeafafaeae
def yQ:=0x3333000033330000
def yR:=0x4444444444444444
def yS:=0xa0a0a0a0a0a0a0a
def yT:=0xffffff00ffffff00
def yU:=0x5050555550505050
def yV:=0xffff2222ffff2222
def yW:=0xf0f0a0a0f0f0a0a
def yX:=0xfffffffff0f0f0f0
def yY:=0xecececececececec
def yZ:=0xffccffccffccffcc
def y00:=0xfffffcfccccccccc
def y01:=0xfcfc0000fcfc
def y02:=0xfcfcfcfccccccccc
def y03:=0xdcdcdcdcdcdcdcdc
def y04:=0x2323222223232222
def y05:=0xafafaaaa00000000
def y06:=4294901760
def y07:=0xcc00cc00cc00cc00
def y08:=0xcc88cc88cc88cc88
def y09:=0xddddccccddddcccc
def y0a:=0xff00aa00ff00aa00
def y0b:=0xff000000ff00
def y0c:=0xf0f0c0c0c0c0c0c
def y0d:=0xffffaaaaaaaaaaaa
def y0e:=0xcccccccccccc
def y0f:=0xcfcfcfcfcccccccc
def y0g:=0xfffff0f000000000
def y0h:=0xffffffff0f0f0000
def y0i:=0xfcfc0000fcfc0000
def y0j:=0xffffffffffff0000
def y0k:=0xfffff0f0f0f0f0f0
def y0l:=0x3300330033003300
def y0m:=0xffff5050ffff5050
def y0n:=0xddddddddcccccccc
def y0o:=0xf0f0ffffc0c0cccc
def y0p:=0xfffffcfcfffffcfc
def y0q:=0xfcfcfcfc00000000
def y0r:=0xa0a0aaaaa0a0aaaa
def y0s:=0xaeaeaeaeaeaeaeae
def y0t:=0xaaeeaaeeaaeeaaee
def y0u:=0xff0cff0cff0cff0c
def y0v:=0xaa00aa00aa00aa00
def y0w:=0xafafaeaeaeaeaeae
def y0x:=0xffffaaaa00000000
def y0y:=0xfcfcffffcccccccc
def y0z:=0x3333303033333030
def y0A:=0xffff0f0fffff0000
def y0B:=0xaa00aa00aa00aa
def y0C:=0xf0fcf0fcf0fcf0fc
def y0D:=0x4c4c4c4c4c4c4c4c
def y0E:=0xafaaafaaafaaafaa
def y0F:=0xffaa0000ffaa
def y0G:=0xffff5500ffff5500
def y0H:=0x5050ffff50505050
def y0I:=0x3333222233332222
def y0J:=0xf0f0fffff0f0fcfc
def y0K:=0xccccfcfcccccfcfc
def y0L:=0xafaf0000afaf0000
def y0M:=0xf0f00000ffff0000
def y0N:=0xffffcccc00000000
def y0O:=0xf3f3f0f0f3f3f0f0
def y0P:=0xafafafafaaaaaaaa
def y0Q:=0xf0f0f0f000000000
def y0R:=0xeaeaeaeaeaeaeaea
def y0S:=0x7070707070707070
def y0T:=0x44004400440044
def y0U:=0xc8c8c8c8c8c8c8c8
def y0V:=0xf0a0f0a0f0a0f0a
def y0W:=0xaafaaafaaafaaafa
def y0X:=0xe0e0e0e0e0e0e0e0
def y0Y:=0xfefefefefefefefe
def y0Z:=0xaaa0aaa0aaa0aaa
def y10:=0xf300f300f300f300
def y11:=93458488382720
def y12:=0x5050555550505454
def y13:=0xf0f0f0f0fffff0f0
def y14:=0x303030300000000
def y15:=0xf0ff0f00f0ff0f0
def y16:=0x5555505050505050
def y17:=0xccccffffcccccccc
def y18:=0xf0f0c0c0f0f0c0c0
def y19:=0xffff3030ffff3030
def y1a:=0x5555555550505050
def y1b:=0xffffffffaaaaaaaa
def y1c:=0xb0b0b0b0b0b0b0b0
def y1d:=0xcececececececece
def y1e:=0xfc00fc00fc00fc00
def y1f:=0xf0a0f0a0f0a0f0a0
def y1g:=0xeeaaeeaaeeaaeeaa
def y1h:=0xf030f030f030f030
def y1i:=0xf4f4f4f4f4f4f4f4
def y1j:=0x5550555055505550
def y1k:=0x3232323232323232
def y1l:=0xff30ff30ff30ff30
def y1m:=0xa8fca8fca8fca8fc
def y1n:=0xfa00fa00fa00fa00
def y1o:=0x500050005000500
def y1p:=0xf5f0f5f0f5f0f5f0
def y1q:=0xfaaafaaafaaafaaa
def y1r:=0xfcccfcccfcccfccc
def y1s:=0x5000500050005000
def y1t:=0x5504550455045504
def y1u:=0xfaf0faf0faf0faf0
def y1v:=0xffffffaaffffffaa
def y1w:=0xff00aa00ff00aa
def y1x:=0x5555550055555500
def y1y:=0xff00f000ff00f0
def y1z:=0xf0f000f0f0f000f0
def y1A:=0x5555505055555050
def y1B:=0xff000000ff000000
def y1C:=0xffffaaaacccc8888
def y1D:=0xafaf8c8cafaf8c8c
def y1E:=0xffffeeeeeeeeeeee
def y1F:=0xf0fffff0c0ccccc
def y1G:=0xa0a0a2a2a0a0a2a2
def y1H:=0xff00fff00000f0f0
def y1I:=0xf0f0f0f0f0f0000
def y1J:=2947525290
def y1K:=0xffff0000f0f0
def y1L:=0xa0a0aaaaa0a0a0a0
def y1M:=0xfcfcfffffcfcfcfc
def y1N:=0x3030333330303030
def y1O:=0xccccffff00000000
def y1P:=0xcfcf0000cfcf0000
def y1Q:=0xfffff0f0ffff0000
def y1R:=0xf0f0f0f0f0f0
def y1S:=0x3322332233223322
def y1T:=0xf2f2f2f2f2f2f2f2
def y1U:=0xf8f8f8f8f8f8f8f8
def y1V:=0xc4c4c4c4c4c4c4c4
def y1W:=0xa2a2a2a2a2a2a2a2
def y1X:=0x300030003000300
def y1Y:=0x8c8c8c8c8c8c8c8c
def y1Z:=0xc4c0c4c0c4c0c4c
def y20:=0x88cc88cc88cc88cc
def y21:=0x5054505450545054
def y22:=0xffa0ffa0ffa0ffa0
def y23:=0xfa00fa00fa00fa
def y24:=0xd0d0d0d0d0d0d0d0
def y25:=0xddccddccddccddcc
def y26:=0x8a8a8a8a8a8a8a8a
def y27:=0xf3a2f3a2f3a2f3a2
def y28:=0xfcf0fcf0fcf0fcf0
def y29:=0xff00ffaaff00ffaa
def y2a:=0xffffaa00ffffaa00
def y2b:=0xaaaa0000aaaa
def y2c:=0xaaaaffaaaaaaffaa
def y2d:=0xffff22f2ffff22f2
def y2e:=0xaaaafaaaaaaafaaa
def y2f:=0x22f222f222f222f2
def y2g:=0xf0f0f0a0f0f0f0a0
def y2h:=0xf0000000f000
def y2i:=0xff00f000ff00f000
def y2j:=0xffffaafaffffaafa
def y2k:=0xf050f000f050f0
def y2l:=0xaf00af00af00af00
def y2m:=88304527626320
def y2n:=0xa0f0a0f0a0f0a0f0
def y2o:=0xf0f0a0a0f0f0a0a0
def y2p:=0xaaaa0000aaaa0000
def y2q:=0xffc0ffc0ffc0ffc0
def y2r:=0xcccccc00cccccc
def y2s:=0xffccccccffcccccc
def y2t:=0xafafaaaaaeaeaaaa
def y2u:=0xffffeeeecccccccc
def y2v:=0xafafafaf8c8c8c8c
def y2w:=0xffffaaaaeeeeaaaa
def y2x:=0xd0d0c0c0d0d0c0c
def y2y:=0xd0d0d0d0c0c0c0c
def y2z:=0xfcfcfcfcfcfc
def y2A:=0xf0f00000c0c0000
def y2B:=0xf0f0f3f300000000
def y2C:=0xf0f0f3f3f0f0f0f0
def y2D:=0xafafaaaa8c8c8888
def y2E:=0x3030333300000000
def y2F:=0xfffffffffcfccccc
def y2G:=0x303333300000000
def y2H:=0xcfcfffffcccccccc
def y2I:=0xfcfc0000cccc
def y2J:=0xdcdcdddd00000000
def y2K:=0xefefeeeecccccccc
def y2L:=0xfafafffffafafafa
def y2M:=0xf0f0c0c0c0c0c0c0
def y2N:=0xffffeeeeffffeeee
def y2O:=0xfffffafafffffafa
def y2P:=0xffff5555ffff0000
def y2Q:=0xf5f5f0f0f5f5f0f0
def y2R:=0xf0f0ffffa0a0aaaa
def y2S:=0xfffffcfcfcfcfcfc
def y2T:=0x5555444455554444
def y2U:=0xbbbbaaaabbbbaaaa
def y2V:=0xffff0f0f00000000
def y2W:=0xfffff0f0fcfcf0f0
def y2X:=0xf0fffff00000000
def y2Y:=0xffff0000f0f00000
def y2Z:=4294963440
def y30:=0xf0f0000ffff0000
def y31:=0xaaaaffffaaaaaaaa
def y32:=0xf050f050f050f050
def y33:=0xf3f0f3f0f3f0f3f0
def y34:=0xcfcccfcccfcccfcc
def y35:=0x4040404040404040
def y36:=0x404040404040404
def y37:=0x4400440044004400
def y38:=0xccc0ccc0ccc0ccc0
def y39:=0xcc0ccc0ccc0ccc0c
def y3a:=0xff88ff88ff88ff88
def y3b:=0xe0e0e0e0e0e0e0e
def y3c:=0xee00ee00ee00ee
def y3d:=0x2a2a2a2a2a2a2a2a
def y3e:=0xa8a8a8a8a8a8a8a8
def y3f:=0xccc0ccc0ccc0ccc
def y3g:=0xfdfcfdfcfdfcfdfc
def y3h:=0xd0c0d0c0d0c0d0c
def y3i:=0xeccceccceccceccc
def y3j:=0x3222322232223222
def y3k:=0xa000a000a000a000
def y3l:=0x3000300030003000
def y3m:=0xfbf0fbf0fbf0fbf0
def y3n:=0xfca8fca8fca8fca8
def y3o:=0xfcf8fcf8fcf8fcf8
def y3p:=0xff44ff44ff44ff44
def y3q:=0xbb00bb00bb00bb00
def y3r:=0xfffafffafffafffa
def y3s:=0x5f005f005f005f00
def y3t:=0x50f050f050f050f0
def y3u:=0xaa0aaa0aaa0aaa0a
def y3v:=0xa0aaa0aaa0aaa0aa
def y3w:=0x55aa55aa55aa55aa
def y3x:=0x5500ffaa5500ffaa
def y3y:=0xffff00aaffff00aa
def y3z:=0xff005500ff005500
def y3A:=0xaaaaaa00aaaaaa00
def y3B:=0xc0f0c0f0c0f0c0f0
def y3C:=0xff0f2202ff0f2202
def y3D:=0xf0d0f000f0d0f0
def y3E:=0xf0f0f020f0f0f020
def y3F:=38422777438962
def y3G:=0xf2f222f2f2f222f2
def y3H:=0xff55aa00ff55aa
def y3I:=0xf0f02020f0f02020
def y3J:=0xd0d00000d0d0
def y3K:=0xff002200ff002200
def y3L:=0xffffff22ffffff22
def y3M:=0xdd000000dd00
def y3N:=0xff002200ff0022
def y3O:=0xffff5000ffff5000
def y3P:=0xffffaf00ffffaf00
def y3Q:=0xffffa0f0ffffa0f0
def y3R:=0xff0faa0aff0faa0a
def y3S:=0xaafa0000aafa
def y3T:=0xffffccfcffffccfc
def y3U:=0xfafaaafafafaaafa
def y3V:=0x7777000077770000
def y3W:=0x5554555455545554
def y3X:=0xfffcfffcfffcfffc
def y3Y:=0xfc00fc00fc00fc
def y3Z:=0xf0c0f0c0f0c0f0c
def y40:=0x3330333033303330
def y41:=0xccfcccfcccfcccfc
def y42:=0x33cc33cc33cc33cc
def y43:=0xafafaeae8c8c8c8c
def y44:=0xffa0ffaaa0a0a0a0
def y45:=0x5050ffff4040cccc
def y46:=0xf0f0a0a0c0c0808
def y47:=0xf0f0e0e0c0c0c0c
def y48:=0xd0d0ddddc0c0cccc
def y49:=0xff00fffc0000fcfc
def y4a:=0xf0f3f3f0c0c0c0c
def y4b:=0x5050515150505050
def y4c:=0xcfcfcccccccccccc
def y4d:=0xf0f0a0a0e0e0a0a
def y4e:=0xfcfcccccfcfcfcfc
def y4f:=0x2323222200000000
def y4g:=0xf0ff0f000000000
def y4h:=0xf0f00f0f00000000
def y4i:=0xafafaaaaa0a0a0a0
def y4j:=0xf0f0e0e0e0e0e0e
def y4k:=0x5454555554545454
def y4l:=0xcdcdcdcdcccccccc
def y4m:=0xefefefefcccccccc
def y4n:=0xffff505050505050
def y4o:=0xafafafafafaf0000
def y4p:=0x50505050ffff5050
def y4q:=0xfcfca8a8fcfca8a8
def y4r:=0x303020203030202
def y4s:=0xffffaaaaf0f0a0a0
def y4t:=0xf0f0a0a0ffffaaaa
def y4u:=0xfffffafaf0f0f0f0
def y4v:=0xeeeeffffcccccccc
def y4w:=0xfafafffff0f0f0f0
def y4x:=0xfffff0f0aaaaa0a0
def y4y:=0xfffff0f0fafaf0f0
def y4z:=0xf0f0fffff0f0fafa
def y4A:=0xf0f05050f0f0000
def y4B:=0xfafaf0f0fffff0f0
def y4C:=0x5f5f55550f0f0000
def y4D:=0xababaaaaababaaaa
def y4E:=0xfcfc0000fcfcfcfc
def y4F:=0xffff303030303030
def y4G:=0x3030ffff30303030
def y4H:=0xf0f0c0cffffcccc
def y4I:=0xf0f0c0c0ffffcccc
def y4J:=0xfffffcfcf0f0f0f0
def y4K:=0xfcfcfffff0f0f0f0
def y4L:=0xfffff0f0ccccc0c0
def y4M:=0xffff0f0fcccc0c0c
def y4N:=0xf0f00000c0c
def y4O:=0xf0f03030f0f0
def y4P:=0xf0f00000f0f03030
def y4Q:=0xfcfccccc00000000
def y4R:=4244425932
def y4S:=0xf0fffff0f0f0000
def y4T:=0xf0f0fffff0f00000
def y4U:=0xf0f0fffff0f0
def y4V:=0xfffff0f00000f0f0
def y4W:=0xffffcfcfcccccccc
def y4X:=0xfff0ff0000f0f0
def y4Y:=0xfcfc0000cccc0000
def y4Z:=0xfffffcfcffffcccc
def y50:=0x303000033330000
def y51:=0x2323232322222222
def y52:=0xcfcf0000cccc0000
def y53:=0xcfcf0000cccc
def y54:=0x3333222222222222
def y55:=0x5555444444444444
def y56:=52983525027888
def y57:=0x3333303030303030
def y58:=0xffffffff0000
def y59:=0x1111111100000000
def y5a:=0x505050500000000
def y5b:=0xafafafaf00000000
def y5c:=4294945450
def y5d:=93823560581120
def y5e:=0xaaaaffff00000000
def y5f:=0xf0f0f0f0a0a0a0a
def y5g:=0xffff0000aaaa0000
def y5h:=0xffff0000aaaa
def y5i:=0xf5f5f5f5f0f0f0f0
def y5j:=0xaaaa0000ffff0000
def y5k:=0x303000003030000
def y5l:=0xcfcfcfcf00000000
def y5m:=56294136348672
def y5n:=0x5555555544444444
def y5o:=0xf0f00000000
def y5p:=0xf0f000000000000
def y5q:=0xffff0000fffff0f0
def y5r:=0xffff00000f0f0000
def y5s:=0x5555555555550000
def y5t:=0xaaaaaaaaffffaaaa
def y5u:=0xf0f00000f0f0f0f0
def y5v:=4042322160
def s0_T:=0xe8e8e8e8e8e8e8e8
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[8,32,64,128]
def s0_QM:List Nat:=[1,2,4,16]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[]
def s0_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=lSr s0_B s0_l_3 (by decide +kernel)

def s1_T:=0x1a1a1a1a1a1a1a1a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,8,16]
def s1_QM:List Nat:=[1,4,32,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0,1,2,3]]
def s1_d_1:List (List Nat):=[[y1,y1c],[y0R,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[y1,ym,y0],[yR,y1,y0],[y1,yH,y0],[yt,y1,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 2 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=4) (nx:=s1_x_2) (dH s1_P 4 4 [291]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[]
def s2_d_2:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 3:=lSr s2_B s2_l_2 (by decide +kernel)

def s3_T:=0x8282828282828282
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,128]
def s3_QM:List Nat:=[1,4,8,16,32,64]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0,1,2,3]]
def s3_d_1:List (List Nat):=[[yS,yN],[yp,yF]]
set_option maxHeartbeats 0 in
theorem s3_l_1:LN true s3_T 1 s3_d_1:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1:=t16 s3_d_1
theorem s3_n_1:2=s3_d_1.length:=rfl
def s3_d_2:List (List Nat):=[[yN,y1,y0],[yp,y1,y0],[yF,y1,y2],[yS,y1,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=2) (nx:=s3_x_1) (dH s3_P 4 4 [272]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2:=t16 s3_d_2
theorem s3_n_2:4=s3_d_2.length:=rfl
def s3_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=4) (nx:=s3_x_2) (dH s3_P 4 4 [291]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0xacacacacacacacac
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[4,8,32,128]
def s4_QM:List Nat:=[1,2,16,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[]
def s4_d_2:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_2:LN true s4_T 2 s4_d_2:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 3:=lSr s4_B s4_l_2 (by decide +kernel)

def s5_T:=0xa8d8a8d8a8d8a8d8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0:SP true s5_R s5_T (13107,4,[2,0,3],false):=mS (w:=0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1:SP true s5_R s5_T (61680,4,[3,1,0],true):=mS (w:=4) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2:SP true s5_R s5_T (255,3,[1,2,0],false):=mS (w:=0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z:List SD:=[(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(255,3,[1,2,0],false)]
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,2,1)]),(1,[]),(2,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[8,16,64,128,2048,8192,32768]
def s5_QM:List Nat:=[1,2,4,32,256,512,1024,4096,16384]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 4 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0,1,2,4,5,3,6]]
def s5_d_3:List (List Nat):=[[y1S,y1,y0,y3],[y1,y2,y32,y3]]
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3:=t16 s5_d_3
theorem s5_n_3:2=s5_d_3.length:=rfl
def s5_d_4:List (List Nat):=[[yp,y1,y0,y3],[y1,y2,y0,y3,yq],[y0B,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s5_l_4:LN true s5_T 4 s5_d_4:=lSF (nl:=2) (nx:=s5_x_3) (dH s5_P 8 8 [1114900]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4:=t16 s5_d_4
theorem s5_n_4:3=s5_d_4.length:=rfl
def s5_d_5:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s5_l_5:LN true s5_T 5 s5_d_5:=lSF (nl:=3) (nx:=s5_x_4) (dH s5_P 20 22 [0xe130211254650e5221221]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 6:=lSr s5_B s5_l_5 (by decide +kernel)

def s6_T:=0x3e3e3e3e3e3e3e3e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,16,32]
def s6_QM:List Nat:=[1,64,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0,1,2,3]]
def s6_d_1:List (List Nat):=[[y2,y1T],[y1d,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_1:LN true s6_T 1 s6_d_1:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1:=t16 s6_d_1
theorem s6_n_1:2=s6_d_1.length:=rfl
def s6_d_2:List (List Nat):=[[y2,ym,y0],[yp,y2,y0],[y2,y0,ye],[yS,y2,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=2) (nx:=s6_x_1) (dH s6_P 2 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2:=t16 s6_d_2
theorem s6_n_2:4=s6_d_2.length:=rfl
def s6_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=4) (nx:=s6_x_2) (dH s6_P 4 4 [291]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x6a6a6a6a6a6a6a6a
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,8,32,64]
def s7_QM:List Nat:=[1,4,16,128]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0,1,2,3,4]]
def s7_d_1:List (List Nat):=[[y1,yH]]
set_option maxHeartbeats 0 in
theorem s7_l_1:LN true s7_T 1 s7_d_1:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1:=t16 s7_d_1
theorem s7_n_1:1=s7_d_1.length:=rfl
def s7_d_2:List (List Nat):=[[y1,yH,y2],[y1,yH,y0],[y1,yH],[yn,y1,y2],[yt,y1,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_2:LN true s7_T 2 s7_d_2:=lSF (nl:=1) (nx:=s7_x_1) (dH s7_P 2 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2:=t16 s7_d_2
theorem s7_n_2:5=s7_d_2.length:=rfl
def s7_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=5) (nx:=s7_x_2) (dH s7_P 5 5 [4660]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=lSr s7_B s7_l_3 (by decide +kernel)

def s8_T:=0x2828282828282828
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[8,32]
def s8_QM:List Nat:=[1,2,4,16,64,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,2,3]]
def s8_d_1:List (List Nat):=[[yN,yF],[yS,yp]]
set_option maxHeartbeats 0 in
theorem s8_l_1:LN true s8_T 1 s8_d_1:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1:=t16 s8_d_1
theorem s8_n_1:2=s8_d_1.length:=rfl
def s8_d_2:List (List Nat):=[[yN,y1,y0],[yp,y1,y0],[yF,y1,y2],[yS,y1,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_2:LN true s8_T 2 s8_d_2:=lSF (nl:=2) (nx:=s8_x_1) (dH s8_P 4 4 [257]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2:=t16 s8_d_2
theorem s8_n_2:4=s8_d_2.length:=rfl
def s8_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=4) (nx:=s8_x_2) (dH s8_P 4 4 [291]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0x9e9e9e9e9e9e9e9e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,2,3,4,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,4,8,16,128]
def s9_QM:List Nat:=[1,32,64]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s9_d_1:List (List Nat):=[[y0S,ym],[y9,y1d],[yt,y0s]]
set_option maxHeartbeats 0 in
theorem s9_l_1:LN true s9_T 1 s9_d_1:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1:=t16 s9_d_1
theorem s9_n_1:3=s9_d_1.length:=rfl
def s9_d_2:List (List Nat):=[[y1,y2,y1U],[y0S,y1,y2],[yN,ym,y0],[y1,y1d,y0],[y1,y1V,y0],[yS,y9,y2],[y0s,y2,y0],[y1W,y2,y0],[yn,yt,y1]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=3) (nx:=s9_x_1) (dH s9_P 6 6 [1122816]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:9=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[yN,y1,y2,y0],[y1,y2,ym,y0],[yp,y1,y2,y0],[yR,y1,y2,y0],[yF,y1,y2,y0],[y1,y2,y0,ye],[yS,y1,y2,y0],[y9,y1,y2,y0],[y1,yH,y2,y0],[y1,y2,y0,y8],[yn,y1,y2,y0],[yt,y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=9) (nx:=s9_x_2) (dH s9_P 12 12 [19792655513668]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3:=t16 s9_d_3
theorem s9_n_3:12=s9_d_3.length:=rfl
def s9_d_4:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s9_l_4:LN true s9_T 4 s9_d_4:=lSF (nl:=12) (nx:=s9_x_3) (dH s9_P 12 13 [317029647424176]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 5:=lSr s9_B s9_l_4 (by decide +kernel)

def s10_T:=0x82a882a882a882a8
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0:SP true s10_R s10_T (13107,4,[0,2,3],false):=mS (w:=0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1:SP true s10_R s10_T (3855,4,[0,1,3],false):=mS (w:=0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2:SP true s10_R s10_T (65280,4,[0,1,2],false):=mS (w:=8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3:SP true s10_R s10_T (43690,5,[1,2,3],false):=mS (w:=1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z:List SD:=[(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false),(43690,5,[1,2,3],false)]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(1,0,1)]),(3,[(3,0,2)]),(3,[(3,1,2)]),(3,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[3,5,7,9,15],[0,1,2,4,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[8,32,128,512,32768]
def s10_QM:List Nat:=[1,2,4,16,64,256,1024,2048,4096,8192,16384]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 7 7 2047 5 11 2048 17600780175361 0x7fffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0,1,2,3,6,7,4,5,8,10,9,12,11,13]]
def s10_d_3:List (List Nat):=[[yE,y0l,y1,y8]]
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=0) (nx:=[]) (dH s10_P 3 3 [1]) s10_cfg (LN0 true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3:=t16 s10_d_3
theorem s10_n_3:1=s10_d_3.length:=rfl
def s10_d_4:List (List Nat):=[[y0l,y1,y0,y8,y3],[yE,y1,y2,y8,y3],[y1,y2,y0,y1e,y3],[y1X,y1,y2,y0,y3],[y1,y2,y0,y33,y3],[yE,y0l,y1,y2,y0],[y1,y2,y34,y0,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_4:LN true s10_T 4 s10_d_4:=lSF (nl:=1) (nx:=s10_x_3) (dH s10_P 12 12 [19043890364437]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4:=t16 s10_d_4
theorem s10_n_4:7=s10_d_4.length:=rfl
def s10_d_5:List (List Nat):=[[y1,y2,y0,y8,y3],[y0l,y1,y2,y0,y3],[yE,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_5:LN true s10_T 5 s10_d_5:=lSF (nl:=7) (nx:=s10_x_4) (dH s10_P 68 79 [0x313e40e1101050018a2296336201b1910e06e1250020e02b073370b29021e0771772812b0121e0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5:=t16 s10_d_5
theorem s10_n_5:3=s10_d_5.length:=rfl
def s10_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_6:LN true s10_T 6 s10_d_6:=lSF (nl:=3) (nx:=s10_x_5) (dH s10_P 30 30 [0x4344014344144224305010208121a]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 7:=lSr s10_B s10_l_6 (by decide +kernel)

def s11_T:=0xbebebebebebebebe
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,4,8,16,32,128]
def s11_QM:List Nat:=[1,64]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 0 0 3 6 2 4 1365 4095 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0,1,2,3]]
def s11_d_1:List (List Nat):=[[y9,ym],[yR,ye]]
set_option maxHeartbeats 0 in
theorem s11_l_1:LN true s11_T 1 s11_d_1:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1:=t16 s11_d_1
theorem s11_n_1:2=s11_d_1.length:=rfl
def s11_d_2:List (List Nat):=[[y1,ym,y0],[yR,y1,y0],[y1,y2,ye],[y9,y1,y2]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=2) (nx:=s11_x_1) (dH s11_P 4 4 [272]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:4=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=4) (nx:=s11_x_2) (dH s11_P 4 4 [291]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=lSr s11_B s11_l_3 (by decide +kernel)

def s12_T:=0xace8ace8ace8ace8
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0:SP true s12_R s12_T (52428,4,[0,2,3],false):=mS (w:=2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1:SP true s12_R s12_T (21845,4,[1,2,3],false):=mS (w:=0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2:SP true s12_R s12_T (255,4,[0,1,2],false):=mS (w:=0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3:SP true s12_R s12_T (65280,3,[0,1,2],false):=mS (w:=8) s12_B s4_B s4_L (by decide +kernel)
def s12_Z:List SD:=[(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(65280,3,[0,1,2],false)]
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,1),(1,0,2)]),(1,[(2,0,1),(2,0,2)]),(0,[(1,0,1),(2,2,0)]),(1,[(0,0,1),(0,0,2)]),(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(1,[(0,0,1)])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[8,32,64,128,1024,2048,8192,32768]
def s12_QM:List Nat:=[1,2,4,16,256,512,4096,16384]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 16 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[5,4,6,7,8,9,16,10,11,17,18,22,25,0,1,23],[24,27,12,13,19,20,21,26,28,30,31,32,33,47,14,15],[29,34,35,37,38,44,45,49,50,2,3,36,39,40,41,42],[43,46,48,51,52,53,54,55,56,57,58,59,60,61,62]]
def s12_d_3:List (List Nat):=[[y0T,y9,y2,y0],[y0T,yn,y1,y0],[y1,y0U,y07,y0],[y0t,y2,y0,ye],[yB,y1Y,y1,y0],[y9,y08,y2,y0],[y9,y2,y1f,yq],[y0V,y9,y2,yq],[y9,y2,y1g,y0],[y1Z,y1,y0,y3],[y1,yH,y08,y0],[y0s,y2,y0,yq],[y1Z,y1,y0,yq],[yn,y20,y1,y0],[yi,y2,y0R,y0],[yn,y1,y0t,y0],[yB,yn,y1,y0C],[yB,yn,y1,y1h],[y21,y2,y0,y3],[yB,y21,y2,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=lSF (nl:=0) (nx:=[]) (dH s12_P 8 16 [0xb2b3ceb2b2cfb3b3]) s12_cfg (LN0 true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3:=t16 s12_d_3
theorem s12_n_3:20=s12_d_3.length:=rfl
def s12_d_4:List (List Nat):=[[y35,y1,y2,y0,y3],[y1,y2,y0,y1i,y3],[y36,y1,y2,y0,y3],[y1,y1c,y2,y0,y3],[y37,yR,y1,y2,y0],[y0T,yR,y1,y2,y0],[y0T,y1,y2,y0],[yR,y9,y2,y0,y3],[yn,yR,y1,y0,y3],[y9,y2,y0,ye,y3],[y1,y0U,y2,y0,y3],[y1,y07,y2,y0,ye],[yB,y1,y2,y0,ye],[y1Y,y1,y2,y0,y3],[y9,y2,y0,y3,yq],[y9,y2,y0,yq],[y9,y1,y07,y2,y0],[yB,y9,y1,y2,y0],[y1,y08,y2,y0,y3],[y1,y2,y1f,y0,y3],[y0V,y1,y2,y0,y3],[y1,yH,y2,y0,yq],[yn,y1,y2,y0,yq],[y1,y08,y2,y0,yq],[y1,y08,y2,y0],[y1,y2,y1f,y0,yq],[y0V,y1,y2,y0,yq],[y20,y1,y2,y0],[yi,y1,yH,y2,y0],[yn,yi,y1,y2,y0],[y1,y2,y0R,y0,y3],[yn,y1,yH,y0,y3],[y1,y0s,y2,y0,y3],[yB,yn,y1,y0,y3],[yB,yn,y1,y0],[y1,y2,y1g,y0],[y1,y0t,y2,y0,y3],[y1,y2,y0,y0C,y3],[y1,y2,y1h,y0,y3],[yB,y1,y0t,y2,y0],[y1,y0t,y2,y0],[yB,y1,y2,y0,y0C],[yB,y1,y2,y1h,y0],[y1j,y1,y2,y0,y3],[y1,y38,y2,y0,y3],[y1,y0W,y2,y0,y3],[y1,y39,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=20) (nx:=s12_x_3) (dH s12_P 160 74 [0x1023202450782524564916b739b813aa1b9c33ba003300b2b2bb6b0b4b561bab71221b122022c4bcb63b89200488bb22bc430b04bd203b425200557c5be3c5be,0x11b610e1bf9c0c111b3b344008b5422103c621012e157b95007bf25c7c010210c102122012]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4:=t16 s12_d_4
theorem s12_n_4:47=s12_d_4.length:=rfl
def s12_d_5:List (List Nat):=[[yR,y1,y2,y0,y3],[y1,y2,y0,ye,y3],[y9,y1,y2,y0,y3],[y1,y2,y0,y3,yq],[y1,y2,y0,yq],[yi,y1,y2,y0],[y1,yH,y2,y0,y3],[yn,y1,y2,y0,y3],[y1,y07,y2,y0],[yB,y1,y2,y0,y3],[yB,y1,y2,y0],[y1,y2,y0,y3,yu],[yG,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=47) (nx:=s12_x_4) (dH s12_P 279 122 [0x113169ab9ba002bb2b0031e03b4331b5113e0b13b133c3c3bc1a1b6bd330220b13611c53302203b43b13e0bebf33b7b7c0c13be0020e3220c61210220c722d00,0x23e6bf0e0c84c94d1d222b04d322d40030e2d50e13e5ca7cb73d636c4c4c8cac21e0022011c21e03d7a3c21e002201b5b8b8c9cbc21e3cccd00d80e01e18b68c,0x1010e11e12d923012da2db1102201cc1001e002202dcdd2b051012de2df1e15bd5c11e1cd120322f0002f011210020e122f0223211f03002020020200]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5:=t16 s12_d_5
theorem s12_n_5:13=s12_d_5.length:=rfl
def s12_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_6:LN true s12_T 6 s12_d_6:=lSF (nl:=13) (nx:=s12_x_5) (dH s12_P 28 38 [0x3116393a0b9ba30bbb01b410b51b1bc10b6bd0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 7:=lSr s12_B s12_l_6 (by decide +kernel)

def s13_T:=0xaae8aae8aae8aae8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0:SP true s13_R s13_T (255,4,[0,1,2],false):=mS (w:=0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z:List SD:=[(255,4,[0,1,2],false)]
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[8,32,64,128,512,2048,8192,32768]
def s13_QM:List Nat:=[1,2,4,16,256,1024,4096,16384]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s13_d_3:List (List Nat):=[[y1,y2,y1U,y3],[y0S,y1,y2,y3],[y1,y2,y0,y3a],[y1,y2,y0X,y3],[y3b,y1,y2,y3],[y3c,y1,y2,y0],[y1,yY,y0,y3],[y0D,y1,y0,y3],[y1,y2,y0,y22],[y1,y0U,y0,y3],[y1k,y1,y0,y3],[y23,y1,y2,y0],[y1,yH,y8,y3],[y1,y2,y0,y0u],[y1,y2,y0,y1l]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3:=t16 s13_d_3
theorem s13_n_3:15=s13_d_3.length:=rfl
def s13_d_4:List (List Nat):=[[yN,y1,y2,y0,y3],[y1,y2,ym,y0,y3],[yp,y1,y2,y0,y3],[yR,y1,y2,y0,y3],[yF,y1,y2,y0,y3],[y1,y2,y0,ye,y3],[yS,y1,y2,y0,y3],[y9,y1,y2,y0,y3],[y1,yH,y2,y0,y3],[y1,y2,y0,y8,y3],[yn,y1,y2,y0,y3],[yt,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=15) (nx:=s13_x_3) (dH s13_P 22 28 [0x123045067890ab00b1b2b2b30b40]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4:=t16 s13_d_4
theorem s13_n_4:12=s13_d_4.length:=rfl
def s13_d_5:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s13_l_5:LN true s13_T 5 s13_d_5:=lSF (nl:=12) (nx:=s13_x_4) (dH s13_P 16 20 [0x123456780e19ab0b10e9]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 6:=lSr s13_B s13_l_5 (by decide +kernel)

def s14_T:=0x1818181818181818
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[]
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=fun _ h=>by cases h
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[8,16]
def s14_QM:List Nat:=[1,2,4,32,64,128]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 0 0 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s14_d_2:List (List Nat):=[[yN,ym,y0],[y1,y2,y1T],[y1,y2,y24],[y1,y2,y1i],[y1,y1c,y2],[y1,yY,y0],[y0D,y1,y0],[y1,y0U,y0],[y1k,y1,y0],[yS,y9,y2],[y2,y0R,y0],[y3d,y2,y0],[y3e,y2,y0],[yK,y2,y0],[yn,yt,y1]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:15=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[yN,y1,y2,y0],[y1,y2,ym,y0],[yp,y1,y2,y0],[yR,y1,y2,y0],[yF,y1,y2,y0],[y1,y2,y0,ye],[yS,y1,y2,y0],[y9,y1,y2,y0],[y1,yH,y2,y0],[y1,y2,y0,y8],[yn,y1,y2,y0],[yt,y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=15) (nx:=s14_x_2) (dH s14_P 18 23 [0x2345678911ab0b2b3b1b1]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3:=t16 s14_d_3
theorem s14_n_3:12=s14_d_3.length:=rfl
def s14_d_4:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=12) (nx:=s14_x_3) (dH s14_P 12 13 [38780996754096]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 5:=lSr s14_B s14_l_4 (by decide +kernel)

def s15_T:=0xbcbcbcbcbcbcbcbc
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=fun _ h=>by cases h
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[4,8,16,32,128]
def s15_QM:List Nat:=[1,2,64]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 0 0 7 5 3 8 4681 32767 s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0,1,2,3]]
def s15_d_1:List (List Nat):=[[y0S,y2],[y0D,y0]]
set_option maxHeartbeats 0 in
theorem s15_l_1:LN true s15_T 1 s15_d_1:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1:=t16 s15_d_1
theorem s15_n_1:2=s15_d_1.length:=rfl
def s15_d_2:List (List Nat):=[[yN,y2,y0],[yR,y2,y0],[yF,y2,y0],[y9,y2,y0]]
set_option maxHeartbeats 0 in
theorem s15_l_2:LN true s15_T 2 s15_d_2:=lSF (nl:=2) (nx:=s15_x_1) (dH s15_P 2 2 [1]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2:=t16 s15_d_2
theorem s15_n_2:4=s15_d_2.length:=rfl
def s15_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=4) (nx:=s15_x_2) (dH s15_P 4 4 [291]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0xace0ace0ace0ace0
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0:SP true s16_R s16_T (21845,4,[1,2,3],false):=mS (w:=0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1:SP true s16_R s16_T (52428,4,[0,2,3],false):=mS (w:=2) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2:SP true s16_R s16_T (43605,4,[0,1,2],false):=mEq (src:=0) (dst:=3) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3:SP true s16_R s16_T (65280,3,[0,1,2],false):=mS (w:=8) s16_B s4_B s4_L (by decide +kernel)
def s16_Z:List SD:=[(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false),(65280,3,[0,1,2],false)]
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(2,[]),(1,[]),(3,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[32,64,128,1024,2048,8192,32768]
def s16_QM:List Nat:=[1,2,4,8,16,256,512,4096,16384]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 5 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0,1,3,5,4,2,6,7]]
def s16_d_3:List (List Nat):=[[y3f,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3:=t16 s16_d_3
theorem s16_n_3:1=s16_d_3.length:=rfl
def s16_d_4:List (List Nat):=[[y9,y2,y0,y3],[y1,y2,yo,y0,y3],[yE,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=lSF (nl:=1) (nx:=s16_x_3) (dH s16_P 7 8 [1966928]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4:=t16 s16_d_4
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=3) (nx:=s16_x_4) (dH s16_P 19 21 [0xe630e121212212216447]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 6:=lSr s16_B s16_l_5 (by decide +kernel)

def s17_T:=0x9898989898989898
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[]
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=fun _ h=>by cases h
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[8,16,128]
def s17_QM:List Nat:=[1,2,4,32,64]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[0,1,2,3]]
def s17_d_1:List (List Nat):=[[y1k,y1],[yK,y2]]
set_option maxHeartbeats 0 in
theorem s17_l_1:LN true s17_T 1 s17_d_1:=lSF (nl:=0) (nx:=[]) (dH s17_P 0 0 []) s17_cfg (LN0 true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1:=t16 s17_d_1
theorem s17_n_1:2=s17_d_1.length:=rfl
def s17_d_2:List (List Nat):=[[y1,y2,ye],[y9,y1,y2],[y1,y2,y8],[yt,y1,y2]]
set_option maxHeartbeats 0 in
theorem s17_l_2:LN true s17_T 2 s17_d_2:=lSF (nl:=2) (nx:=s17_x_1) (dH s17_P 2 2 [1]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2:=t16 s17_d_2
theorem s17_n_2:4=s17_d_2.length:=rfl
def s17_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=4) (nx:=s17_x_2) (dH s17_P 4 4 [291]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 4:=lSr s17_B s17_l_3 (by decide +kernel)

def s18_T:=0x8782878287828782
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0:SP true s18_R s18_T (65280,4,[2,0,1],true):=mS (w:=8) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1:SP true s18_R s18_T (255,4,[0,1,2],false):=mS (w:=0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2:SP true s18_R s18_T (52428,4,[0,2,3],false):=mS (w:=2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3:SP true s18_R s18_T (39321,4,[0,2,3],false):=mEq (src:=0) (dst:=1) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4:SP true s18_R s18_T (3855,3,[3,0,1],false):=mS (w:=0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z:List SD:=[(65280,4,[2,0,1],true),(255,4,[0,1,2],false),(52428,4,[0,2,3],false),(39321,4,[0,2,3],false),(3855,3,[3,0,1],false)]
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  exact absurd hs (by simp)
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1),(2,0,2)]),(2,[]),(1,[(0,0,1)]),(3,[]),(1,[(2,0,2)]),(4,[]),(0,[]),(1,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,128,256,512,1024,32768]
def s18_QM:List Nat:=[1,4,8,16,32,64,2048,4096,8192,16384]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[0,2,3,9,10,6,7,8,1,4,5,11]]
def s18_d_3:List (List Nat):=[[yN,y0,ye,y3],[yS,yN,y0,y3]]
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 3 3 [8]) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=t16 s18_d_3
theorem s18_n_3:2=s18_d_3.length:=rfl
def s18_d_4:List (List Nat):=[[yN,y1,y0,y3],[y1,y2,y0,ye,y3],[yS,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s18_l_4:LN true s18_T 4 s18_d_4:=lSF (nl:=2) (nx:=s18_x_3) (dH s18_P 20 21 [0x1102340e120239102024a]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=t16 s18_d_4
theorem s18_n_4:3=s18_d_4.length:=rfl
def s18_d_5:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=3) (nx:=s18_x_4) (dH s18_P 25 28 [0x131e154b052060271e2001206027]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 6:=lSr s18_B s18_l_5 (by decide +kernel)

def s19_T:=0xadfeadfeadfeadfe
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0:SP true s19_R s19_T (65280,4,[2,1,0],true):=mS (w:=8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1:SP true s19_R s19_T (13107,5,[0,2,3],false):=mS (w:=0) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2:SP true s19_R s19_T (3855,4,[1,0,3],false):=mS (w:=0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3:SP true s19_R s19_T (21845,4,[1,2,3],false):=mS (w:=0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4:SP true s19_R s19_T (52275,4,[0,1,2],false):=mEq (src:=1) (dst:=3) s19_B s11_B s11_L (by decide +kernel)
def s19_Z:List SD:=[(65280,4,[2,1,0],true),(13107,5,[0,2,3],false),(3855,4,[1,0,3],false),(21845,4,[1,2,3],false),(52275,4,[0,1,2],false)]
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,0,1)]),(2,[]),(3,[(1,0,1)]),(4,[]),(0,[(2,2,1)]),(2,[(1,1,0)]),(1,[(2,0,1)]),(0,[(1,1,0)]),(1,[(1,1,2)]),(2,[(3,0,2)]),(3,[]),(1,[(1,0,1)]),(1,[(3,0,2)]),(1,[(3,1,2)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,2,3,4,5,6,7,8,10,11,13,15],[0,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,4,8,16,32,64,128,256,1024,2048,8192,32768]
def s19_QM:List Nat:=[1,512,4096,16384]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 16 16 15 12 4 16 18764998447377 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[3,1,0,4,16,17,20,18,24,9,12,14,19,21,25,2],[5,26,13,22,23,28,15,6,7,8,10,11,27,29,30,31]]
def s19_d_2:List (List Nat):=[[y1m,ye,y3],[yE,y1m,y1]]
set_option maxHeartbeats 0 in
theorem s19_l_2:LN true s19_T 2 s19_d_2:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2:=t16 s19_d_2
theorem s19_n_2:2=s19_d_2.length:=rfl
def s19_d_3:List (List Nat):=[[yi,ye,y8,y3],[yE,yi,y2,ye],[yK,ye,y8,y3],[y1,y1n,y8,y3],[y1o,y1,y8,y3],[y1,y0,y3g,y3],[y3h,y1,y0,y3],[y1m,y1,y0,y3],[yE,yi,y1,y8],[y1,y0E,y8,y3],[yE,y1,y1e,y8]]
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=2) (nx:=s19_x_2) (dH s19_P 7 7 [69276757]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3:=t16 s19_d_3
theorem s19_n_3:11=s19_d_3.length:=rfl
def s19_d_4:List (List Nat):=[[yi,y2,y0,ye,y3],[y1,ye,y8,y3],[yE,y1,y2,ye,y3],[y1,y2,y0,y1n,y3],[y1o,y1,y2,y0,y3],[yi,y1,y25,y0,y3],[y1,y25,y0,y3],[y1,y2,y0,y1p,y3],[yi,y1,y0,y8,y3],[yE,yi,y1,y2,y0],[y1,y0,y8,y0Y,y3],[yK,y1,y0,y8,y3],[yE,y1,y8,y3],[y1,y0,y1e,y8,y3],[y1X,y1,y0,y8,y3],[y1,y0E,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=11) (nx:=s19_x_3) (dH s19_P 58 77 [0x2452b40373411b1625b1b5161bcb2b8b2106b2b94380358bdbeb417b36110098b6901b6bfc0b3]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4:=t16 s19_d_4
theorem s19_n_4:16=s19_d_4.length:=rfl
def s19_d_5:List (List Nat):=[[y1,y2,y0,ye,y3],[yi,y1,y2,y0,y3],[y1,y0,y8,y3],[yE,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_5:LN true s19_T 5 s19_d_5:=lSF (nl:=16) (nx:=s19_x_4) (dH s19_P 99 3 [0x30b40a4b705001b71b70307b1226221b2b0b8b5b0110b96032b0a4a32e18b02b02b30050e03b63c139381e00e2bac299c33c4631bbb512202702b3bb0ba0e0,736]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5:=t16 s19_d_5
theorem s19_n_5:4=s19_d_5.length:=rfl
def s19_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_6:LN true s19_T 6 s19_d_6:=lSF (nl:=4) (nx:=s19_x_5) (dH s19_P 22 25 [0x1e104a0a2251171e1221022b1]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 7:=lSr s19_B s19_l_6 (by decide +kernel)

def s20_T:=0x9a9a9a9a9a9a9a9a
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[]
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=fun _ h=>by cases h
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,8,16,128]
def s20_QM:List Nat:=[1,4,32,64]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 0 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[0,1,2,3,4]]
def s20_d_1:List (List Nat):=[[yt,y1]]
set_option maxHeartbeats 0 in
theorem s20_l_1:LN true s20_T 1 s20_d_1:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1:=t16 s20_d_1
theorem s20_n_1:1=s20_d_1.length:=rfl
def s20_d_2:List (List Nat):=[[y1,yH,y0],[y1,y2,y8],[yt,y1,y2],[yt,y1,y0],[yt,y1]]
set_option maxHeartbeats 0 in
theorem s20_l_2:LN true s20_T 2 s20_d_2:=lSF (nl:=1) (nx:=s20_x_1) (dH s20_P 2 2 [0]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2:=t16 s20_d_2
theorem s20_n_2:5=s20_d_2.length:=rfl
def s20_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=5) (nx:=s20_x_2) (dH s20_P 5 5 [4660]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 4:=lSr s20_B s20_l_3 (by decide +kernel)

def s21_T:=0xeaeaffeeeaeaffee
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[]
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=fun _ h=>by cases h
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,4,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s21_QM:List Nat:=[1,16,65536,262144,1048576,16777216,67108864,268435456]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 0 0 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[]
def s21_d_4:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_4:LN true s21_T 4 s21_d_4:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 5:=lSr s21_B s21_l_4 (by decide +kernel)

def s22_T:=0x18a818a818a818a8
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0:SP true s22_R s22_T (13107,4,[2,0,3],false):=mS (w:=0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1:SP true s22_R s22_T (65280,5,[0,1,2],false):=mS (w:=8) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2:SP true s22_R s22_T (61680,4,[0,1,3],false):=mS (w:=4) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3:SP true s22_R s22_T (39321,4,[0,2,3],false):=mEq (src:=0) (dst:=1) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4:SP true s22_R s22_T (43690,3,[1,2,3],false):=mS (w:=1) s22_B s2_B s2_L (by decide +kernel)
def s22_Z:List SD:=[(13107,4,[2,0,3],false),(65280,5,[0,1,2],false),(61680,4,[0,1,3],false),(39321,4,[0,2,3],false),(43690,3,[1,2,3],false)]
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,0),(0,0,2)]),(1,[(0,0,2),(1,3,1)]),(2,[(1,0,1)]),(1,[(2,0,1),(3,3,2)]),(3,[(0,1,2)]),(0,[]),(0,[(0,1,0)]),(1,[]),(0,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(2,[(3,1,2)]),(3,[]),(4,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[]),(0,[(3,1,0)]),(1,[(3,1,2)])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[8,32,128,2048,4096]
def s22_QM:List Nat:=[1,2,4,16,64,256,512,1024,8192,16384,32768]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 20 20 2047 5 11 2048 17600780175361 0x7fffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[2,5,1,7,17,14,8,21,13,0,4,10,20,23,24,9],[22,25,29,6,26,27,28,30,32,16,19,31,15,33,3,11],[12,18,34,35,36,37,38,39]]
def s22_d_2:List (List Nat):=[[yY,yo,y1q],[y0Z,yY,yo]]
set_option maxHeartbeats 0 in
theorem s22_l_2:LN true s22_T 2 s22_d_2:=lSF (nl:=0) (nx:=[]) (dH s22_P 1 1 [9]) s22_cfg (LN0 true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2:=t16 s22_d_2
theorem s22_n_2:2=s22_d_2.length:=rfl
def s22_d_3:List (List Nat):=[[y1,y2,y0X,yo],[yp,yt,y1,yo],[yF,y1,yY,yo],[y1,y2,yY,yo],[y1,yY,yo],[y0D,yF,y1,yo],[yF,y2,yo,y1q],[y0Z,yF,y2,yo],[y26,y1,y2,yo],[yt,y1,yo,y1r],[y1,y3i,yo,y0],[y3j,y1,yo,y0],[y0Z,y1s,y2,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=2) (nx:=s22_x_2) (dH s22_P 11 13 [731216864260503]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3:=t16 s22_d_3
theorem s22_n_3:13=s22_d_3.length:=rfl
def s22_d_4:List (List Nat):=[[y1,y2,y0X,y0,y3],[y1,y2,ym,yo,y0],[y1,y2,y24,y0,y3],[yp,yt,y1,y0,y3],[yp,y1,y2,yo,y0],[yF,y1,yY,y0,y3],[y1,y2,yY,y0,y3],[y1,yY,y0,y3],[y0D,yF,y1,y0,y3],[yt,yF,y1,y2,y3],[yF,y1,y2,yo],[y1,y2,y03,y0,y3],[y26,y1,y2,y0,y3],[yt,y1,y2,yo],[y3k,y1,y2,yo,y0],[y1,y2,yo,y0,y1q],[y0Z,y1,y2,yo,y0],[y1s,y1,y2,yo,y0],[y1,y2,yo,y0,y1r],[y3l,y1,y2,yo,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=13) (nx:=s22_x_3) (dH s22_P 70 99 [0x2b10b10c307a071b5a0b20a02b32e0b61b800b5b2b3ab63299b9ba0bbabb003267b76bc6b4b96c03020bdbab0bdb702c4c5]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4:=t16 s22_d_4
theorem s22_n_4:20=s22_d_4.length:=rfl
def s22_d_5:List (List Nat):=[[y1,y2,ym,y0,y3],[yp,y1,y2,y0,y3],[yF,y1,y2,y0,y3],[y9,y1,y2,y0,y3],[yt,y1,y2,y0,y3],[y1,y2,yo,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=lSF (nl:=20) (nx:=s22_x_4) (dH s22_P 140 59 [0x1181e1800b1005c12257c11181800b5822be18aa1b21beb3be001b6b9ba8bb115b4b022b0b8b850054b74b0bcb0b0001c0515b0b422b4c6550504b4855bd0011,0xbf22bf1b2b7410104bfc24467b36c7c8c9ca4bc00446cb6cc60404c23e0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5:=t16 s22_d_5
theorem s22_n_5:6=s22_d_5.length:=rfl
def s22_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=lSF (nl:=6) (nx:=s22_x_5) (dH s22_P 22 29 [0x1b171b544b23e1141b313133b63e1]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 7:=lSr s22_B s22_l_6 (by decide +kernel)

def s23_T:=0x2c2c2c2c2c2c2c2c
def s23_R:List Nat:=[0,1,2]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[]
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=fun _ h=>by cases h
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[4,8,32]
def s23_QM:List Nat:=[1,2,16,64,128]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 0 0 31 3 5 32 1057 32767 s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,2,3]]
def s23_d_1:List (List Nat):=[[y2,y0X],[y03,y0]]
set_option maxHeartbeats 0 in
theorem s23_l_1:LN true s23_T 1 s23_d_1:=lSF (nl:=0) (nx:=[]) (dH s23_P 0 0 []) s23_cfg (LN0 true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1:=t16 s23_d_1
theorem s23_n_1:2=s23_d_1.length:=rfl
def s23_d_2:List (List Nat):=[[y2,ym,y0],[yp,y2,y0],[yF,y2,y0],[y9,y2,y0]]
set_option maxHeartbeats 0 in
theorem s23_l_2:LN true s23_T 2 s23_d_2:=lSF (nl:=2) (nx:=s23_x_1) (dH s23_P 2 2 [1]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2:=t16 s23_d_2
theorem s23_n_2:4=s23_d_2.length:=rfl
def s23_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=4) (nx:=s23_x_2) (dH s23_P 4 4 [291]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 4:=lSr s23_B s23_l_3 (by decide +kernel)

def s24_T:=0x87a887a887a887a8
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0:SP true s24_R s24_T (43690,5,[1,2,3],false):=mS (w:=1) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1:SP true s24_R s24_T (13107,4,[0,3,2],false):=mS (w:=0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2:SP true s24_R s24_T (52428,4,[0,2,3],false):=mS (w:=2) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3:SP true s24_R s24_T (65280,4,[2,0,1],true):=mS (w:=8) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4:SP true s24_R s24_T (3855,4,[3,0,1],false):=mS (w:=0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z:List SD:=[(43690,5,[1,2,3],false),(13107,4,[0,3,2],false),(52428,4,[0,2,3],false),(65280,4,[2,0,1],true),(3855,4,[3,0,1],false)]
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  exact absurd hs (by simp)
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,1,2)]),(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[3,5,7,8,9,10,15],[0,1,2,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[8,32,128,256,512,1024,32768]
def s24_QM:List Nat:=[1,2,4,16,64,2048,4096,8192,16384]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 7 7 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0,3,1,2,4,6,5,7]]
def s24_d_5:List (List Nat):=[[yE,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=lSF (nl:=0) (nx:=[]) (dH s24_P 19 22 [0xe1233211410e3641641e1]) s24_cfg (LN0 true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5:=t16 s24_d_5
theorem s24_n_5:1=s24_d_5.length:=rfl
def s24_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=lSF (nl:=1) (nx:=s24_x_5) (dH s24_P 26 26 [0x25035040505010232323234117]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 7:=lSr s24_B s24_l_6 (by decide +kernel)

def s25_T:=0x6e6e6e6e6e6e6e6e
def s25_R:List Nat:=[0,1,2]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[]
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[2,4,8,32,64]
def s25_QM:List Nat:=[1,16,128]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 0 0 7 5 3 8 4681 32767 s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[0,1,2,3]]
def s25_d_1:List (List Nat):=[[y1,y1V],[y1W,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_1:LN true s25_T 1 s25_d_1:=lSF (nl:=0) (nx:=[]) (dH s25_P 0 0 []) s25_cfg (LN0 true s25_T 0) rfl rfl (by decide +kernel)
def s25_x_1:=t16 s25_d_1
theorem s25_n_1:2=s25_d_1.length:=rfl
def s25_d_2:List (List Nat):=[[yF,y1,y2],[yS,y1,y2],[y1,yH,y2],[yn,y1,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_2:LN true s25_T 2 s25_d_2:=lSF (nl:=2) (nx:=s25_x_1) (dH s25_P 2 2 [1]) s25_cfg s25_l_1 s25_n_1 rfl (by decide +kernel)
def s25_x_2:=t16 s25_d_2
theorem s25_n_2:4=s25_d_2.length:=rfl
def s25_d_3:List (List Nat):=[[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=4) (nx:=s25_x_2) (dH s25_P 4 4 [291]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 4:=lSr s25_B s25_l_3 (by decide +kernel)

def s26_T:=0x3cec3cec3cec3cec
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0:SP true s26_R s26_T (43690,4,[1,2,3],false):=mS (w:=1) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1:SP true s26_R s26_T (21845,4,[1,2,3],false):=mS (w:=0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2:SP true s26_R s26_T (61680,4,[0,1,3],false):=mS (w:=4) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3:SP true s26_R s26_T (52275,4,[0,1,2],false):=mEq (src:=1) (dst:=3) s26_B s23_B s23_L (by decide +kernel)
def s26_Z:List SD:=[(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  exact absurd hs (by simp)
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[4,8,32,64,128,1024,2048,4096,8192]
def s26_QM:List Nat:=[1,2,16,256,512,16384,32768]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 5 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[0,3,1,4,2,5,6]]
def s26_d_4:List (List Nat):=[[y1,y07,y2,y0,y3],[y1,y2,y0,y3,yZ]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=0) (nx:=[]) (dH s26_P 5 5 [9218]) s26_cfg (LN0 true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:2=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=2) (nx:=s26_x_4) (dH s26_P 18 22 [0xe120020e5201e156331e3]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 6:=lSr s26_B s26_l_5 (by decide +kernel)

def s27_T:=0xaef8aef8aef8aef8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0:SP true s27_R s27_T (13107,3,[0,2,3],false):=mS (w:=0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1:SP true s27_R s27_T (52428,4,[0,2,3],false):=mS (w:=2) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2:SP true s27_R s27_T (3855,4,[0,1,3],false):=mS (w:=0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3:SP true s27_R s27_T (21845,4,[1,2,3],false):=mS (w:=0) s27_B s23_B s23_L (by decide +kernel)
def s27_Z:List SD:=[(13107,3,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(21845,4,[1,2,3],false)]
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  exact absurd hs (by simp)
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(3,0,2)]),(1,[(1,0,1)]),(3,[(1,0,1)]),(3,[(0,0,2)]),(1,[(2,1,0)]),(3,[(2,0,1)]),(3,[]),(1,[(1,0,2)])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,4,5,6,7,9,10,11,13,15],[0,1,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[8,16,32,64,128,512,1024,2048,8192,32768]
def s27_QM:List Nat:=[1,2,4,256,4096,16384]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[0,2,1,5,9,12,14,17,19,22,11,13,20,21,4,15],[16,8,24,49,3,18,23,25,7,10,28,29,32,33,34,35],[39,43,6,26,27,30,31,36,37,38,40,41,42,44,45,46],[47,48,50]]
def s27_d_2:List (List Nat):=[[y1,y27,yu],[yn,y1t,yu]]
set_option maxHeartbeats 0 in
theorem s27_l_2:LN true s27_T 2 s27_d_2:=lSF (nl:=0) (nx:=[]) (dH s27_P 0 0 []) s27_cfg (LN0 true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2:=t16 s27_d_2
theorem s27_n_2:2=s27_d_2.length:=rfl
def s27_d_3:List (List Nat):=[[y1,y2,y3m,y3],[yi,ye,y8,y3],[yi,y2,ye,yu],[yi,y08,y0,y3],[y1,y0,y3n,y3],[y1,y0,y27,y3],[yn,y1,yq,yu],[y1,y0,y3o,y3],[yn,y1,y1p,y3],[yn,yi,y1,yu],[y1t,y2,y0,y3],[y1,y2,y10,yu],[yn,y1t,y0,y3],[yn,y1,y0u,yu],[yn,y1,y10,yu]]
set_option maxHeartbeats 0 in
theorem s27_l_3:LN true s27_T 3 s27_d_3:=lSF (nl:=2) (nx:=s27_x_2) (dH s27_P 4 4 [43605]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3:=t16 s27_d_3
theorem s27_n_3:15=s27_d_3.length:=rfl
def s27_d_4:List (List Nat):=[[y1,y2,y0,y1i,y3],[y1,y2,y0,y3,y3p],[y1,y3q,y2,y0,y3],[yR,yi,y2,y0,y3],[yi,y2,y0,ye,y3],[y1,ye,y8,y3],[y1,y2,ye,y3,yu],[y1,y2,y0,y1n,y3],[y1,y2,y0,y3,y3r],[y23,y1,y2,y0,y3],[y1o,y1,y2,y0,y3],[yi,y2,y0,y3,yq],[y1,y0,y8,y3,yq],[yn,y1,y0,y3,yq],[y1,y08,y0,y3,yq],[y1,y08,y0,y3],[y1S,y1,y0,y3,yq],[y1,y2,y0,yq,yu],[yE,y1,y2,y0,yq],[y0V,y1,y2,y0,y3],[y1,y2,y0,y1p,y3],[yi,y1,y0,y8,y3],[yn,yi,y1,y0,y3],[yi,y1,y2,y0,yu],[yE,yi,y1,y2,y0],[y1,y0s,y2,y0,y3],[y1,y2,y0,y3,y0u],[y1,y2,y0,y10,y3],[yn,y1,y2,y3,yu],[yn,y1,y0s,y0,y3],[yn,y1,y0,y3,y0u],[yn,y1,y0,y10,y3],[yn,y1,y3,yu],[y1,y2,y1g,y0,y3],[y1,y2,y0,y28,y3],[y1,y0t,y2,y0,y3],[y1,y2,y0,y0C,y3],[y1j,y1,y2,y0,y3],[yE,y1,y2,y3,yu],[y1,y0E,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=15) (nx:=s27_x_3) (dH s27_P 94 119 [0x220a12b915b011b3b335b30b0320302106b420b5762c76ba0e1371028581b1b0b11100bd3b20e0299220bd0b6bbb72121bcb7bc227b11100202002]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:40=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[yR,y1,y2,y0,y3],[y1,y2,y0,ye,y3],[y1,y2,y0,y3,yq],[yi,y1,y2,y0,y3],[y1,y0,y8,y3],[yn,y1,y2,y0,y3],[yn,y1,y0,y3],[y1,y07,y2,y0,y3],[yB,y1,y2,y0,y3],[y1,y2,y0,y3,yu],[yE,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=40) (nx:=s27_x_4) (dH s27_P 239 60 [0x20e0a01050b000204620201131e04b4b31b51102021371ba8b1b2343949bbb7bebe0bcc8202c92bfc0181ca339402201cbb213346b443934c1c2b9b9c3c411b,0x51e02e13bb3c12121e12e10cc030e020cd0ce0220e022020202c510cf0b62e00d00d11e1b6b7b6c211c61e00d230020e0d3010220020e0d4030e0d501022020e,0x1271bfc3383d611c51c602021e0b81b8113d7b230220b81e0c0c41e0b811]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5:=t16 s27_d_5
theorem s27_n_5:11=s27_d_5.length:=rfl
def s27_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=11) (nx:=s27_x_5) (dH s27_P 26 32 [0x422a15414b04612b4b572ba2821b11b2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=lSr s27_B s27_l_6 (by decide +kernel)

def s28_T:=0xadddf8e8adddf8e8
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0:SP true s28_R s28_T (858993459,7,[2,3,0,4],false):=mS (w:=0) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1:SP true s28_R s28_T (4042260480,4,[3,1,0],true):=mS (w:=20) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2:SP true s28_R s28_T (4042322160,7,[0,1,3,4],false):=mS (w:=4) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3:SP true s28_R s28_T (286331153,4,[4,2,3],false):=mS (w:=0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4:SP true s28_R s28_T (255,4,[0,1,2],false):=mS (w:=0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5:SP true s28_R s28_T (4278190080,4,[2,1,0],true):=mS (w:=24) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6:SP true s28_R s28_T (1431655765,6,[1,4,2,3],false):=mS (w:=0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7:SP true s28_R s28_T (16711935,7,[1,2,4,0],false):=mS (w:=0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z:List SD:=[(858993459,7,[2,3,0,4],false),(4042260480,4,[3,1,0],true),(4042322160,7,[0,1,3,4],false),(286331153,4,[4,2,3],false),(255,4,[0,1,2],false),(4278190080,4,[2,1,0],true),(1431655765,6,[1,4,2,3],false),(16711935,7,[1,2,4,0],false)]
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  exact absurd hs (by simp)
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,3)]),(1,[(2,2,1)]),(2,[(3,0,3),(1,4,1)]),(3,[]),(4,[]),(2,[(1,0,3)]),(5,[]),(0,[(1,2,3)]),(2,[(3,0,3)]),(0,[]),(2,[]),(6,[]),(7,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[3,5,6,7,11,12,13,14,15,16,18,19,20,22,23,24,26,27,29,31],[0,1,2,4,8,9,10,17,21,25,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[8,32,64,128,2048,4096,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,16777216,67108864,134217728,536870912,2147483648]
def s28_QM:List Nat:=[1,2,4,16,256,512,1024,131072,2097152,33554432,268435456,1073741824]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 13 13 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[4,0,1,3,2,5,6,10,9,12,8,11,7,13,14]]
def s28_d_6:List (List Nat):=[[y1,y09,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s28_l_6:LN true s28_T 6 s28_d_6:=lSF (nl:=0) (nx:=[]) (dH s28_P 36 39 [0x121142243030322142240e11e03442442e20220]) s28_cfg (LN0 true s28_T 5) rfl rfl (by decide +kernel)
def s28_x_6:=t16 s28_d_6
theorem s28_n_6:1=s28_d_6.length:=rfl
def s28_d_7:List (List Nat):=[[y1,y2,y0,y3,y4,yf],[yx,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s28_l_7:LN true s28_T 7 s28_d_7:=lSF (nl:=1) (nx:=s28_x_6) (dH s28_P 130 15 [0x3e22253630330230e0103225363032620b13126216b105255225225225242524026206002620662330051e001b21e3004e10a0e53e01e1344a303033003301eb,0x40a40040a40e3]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7:=t16 s28_d_7
theorem s28_n_7:2=s28_d_7.length:=rfl
def s28_d_8:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s28_l_8:LN true s28_T 8 s28_d_8:=lSF (nl:=2) (nx:=s28_x_7) (dH s28_P 40 47 [0x18817557b09b09b0b2b0b315181818181877577575759e1]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 9:=lSr s28_B s28_l_8 (by decide +kernel)

def s29_T:=0xaff2aff2aff2aff2
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0:SP true s29_R s29_T (52428,4,[0,2,3],false):=mS (w:=2) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1:SP true s29_R s29_T (13107,4,[0,2,3],false):=mS (w:=0) s29_B s11_B s11_L (by decide +kernel)
def s29_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false)]
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(0,0,2)]),(1,[(1,0,2)]),(0,[(3,0,2)]),(1,[(3,0,2)])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,4,5,6,7,8,9,10,11,13,15],[0,2,3,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,16,32,64,128,256,512,1024,2048,8192,32768]
def s29_QM:List Nat:=[1,4,8,4096,16384]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 12 12 31 11 5 32 0x4210842108421 0x7fffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[2,3,16,12,13,14,15,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s29_d_3:List (List Nat):=[[y1,y2,y0,y22],[y3s,y1,y2,y0],[y1,y2,y1u,y3],[y3t,y1,y2,y3],[y1,y2,yo,yu],[y0W,y2,y0,y3],[y3u,y2,y0,y3],[y0E,y2,y0,y3],[y3v,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s29_l_3:LN true s29_T 3 s29_d_3:=lSF (nl:=0) (nx:=[]) (dH s29_P 2 4 [45233]) s29_cfg (LN0 true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3:=t16 s29_d_3
theorem s29_n_3:9=s29_d_3.length:=rfl
def s29_d_4:List (List Nat):=[[yF,y1,y2,y0,y3],[y1,y2,y0,ye,y3],[yS,y1,y2,y0,y3],[y9,y1,y2,y0,y3],[y0v,y1,y2,y0,y3],[y1,y2,y0,y3,yq],[y0B,y1,y2,y0,y3],[yi,y1,y2,y0,y3],[y1,y2,yo,y0,y3],[y1,y2,y0,y3,yu],[yG,y1,y2,y0,y3],[yE,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s29_l_4:LN true s29_T 4 s29_d_4:=lSF (nl:=9) (nx:=s29_x_3) (dH s29_P 42 50 [0x134b2b3101001b4b50156b6b7101001b8b901201278019a01]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4:=t16 s29_d_4
theorem s29_n_4:12=s29_d_4.length:=rfl
def s29_d_5:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s29_l_5:LN true s29_T 5 s29_d_5:=lSF (nl:=12) (nx:=s29_x_4) (dH s29_P 23 29 [0x10e1345627890e110e210ababbbc]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 6:=lSr s29_B s29_l_5 (by decide +kernel)

def s30_T:=0xaafcfe08aafcfe08
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0:SP true s30_R s30_T (11141290,3,[4,1,2],false):=mS (w:=1) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1:SP true s30_R s30_T (84215045,4,[1,3,4],false):=mS (w:=0) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2:SP true s30_R s30_T (252645135,7,[0,1,3,4],false):=mS (w:=0) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3:SP true s30_R s30_T (858980352,3,[0,2,3],false):=mS (w:=16) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4:SP true s30_R s30_T (3233857728,4,[0,3,4],false):=mS (w:=6) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5:SP true s30_R s30_T (65535,6,[3,0,1,2],false):=mS (w:=0) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6:SP true s30_R s30_T (286331153,4,[2,3,4],false):=mS (w:=0) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7:SP true s30_R s30_T (3435973836,6,[0,2,3,4],false):=mS (w:=2) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8:SP true s30_R s30_T (858993459,6,[0,2,3,4],false):=mS (w:=0) s30_B s16_B s16_L (by decide +kernel)
def s30_Z:List SD:=[(11141290,3,[4,1,2],false),(84215045,4,[1,3,4],false),(252645135,7,[0,1,3,4],false),(858980352,3,[0,2,3],false),(3233857728,4,[0,3,4],false),(65535,6,[3,0,1,2],false),(286331153,4,[2,3,4],false),(3435973836,6,[0,2,3,4],false),(858993459,6,[0,2,3,4],false)]
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  exact absurd hs (by simp)
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,3),(1,2,3),(0,2,4)]),(3,[]),(4,[]),(5,[(0,1,0),(1,4,3)]),(5,[(0,1,0)]),(6,[]),(7,[(1,2,3)]),(2,[(1,2,3)]),(5,[(3,1,0)]),(2,[(1,0,2),(3,0,2)]),(2,[(1,0,2),(1,4,3)]),(2,[(1,0,2),(2,4,3)]),(5,[(1,1,0)]),(2,[(3,0,2),(1,4,3)]),(2,[(3,0,2),(2,4,3)]),(2,[(3,0,2),(1,0,3)]),(2,[(1,0,3),(1,2,3)]),(2,[(1,0,3),(0,2,4)]),(2,[(1,0,3),(3,2,4)]),(2,[(1,2,3),(3,0,4)]),(2,[(1,2,3),(2,2,3)]),(7,[(2,2,3),(1,4,0)]),(2,[(2,2,3),(1,4,0)]),(7,[]),(8,[]),(2,[(3,0,2)]),(5,[]),(7,[(1,0,2)]),(2,[(1,0,2)]),(5,[(2,1,0)]),(7,[(3,0,2)]),(8,[(3,0,2)]),(2,[(1,0,3)]),(7,[(1,0,3)]),(2,[(2,2,3)]),(7,[(2,2,3)]),(2,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[3,9,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,2,4,5,6,7,8,16,17,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[8,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s30_QM:List Nat:=[1,2,4,16,32,64,128,256,65536,131072,16777216,67108864,268435456,1073741824]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 39 39 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0,1,3,4,6,7,9,5,28,27,25,26,8,45,30,38],[42,44,36,10,14,22,34,39,40,41,43,29,67,11,17,21],[24,46,47,32,55,2,19,20,51,52,33,56,57,58,59,37],[12,13,15,16,18,23,48,49,50,31,53,54,35,60,61,62],[63,64,65,66,68]]
def s30_d_5:List (List Nat):=[[y1,y2,y1u,y3,y4,yT],[y3w,y2,y0,y3,y4],[y0F,y0v,y2,y0,y3,y4],[y0F,yi,y2,y0,y3,y4],[yi,y3x,y2,y0,y3,y4],[yi,y2,y0,y3,y29,y4],[y1,y2,y0,y0a,yT]]
set_option maxHeartbeats 0 in
theorem s30_l_5:LN true s30_T 5 s30_d_5:=lSF (nl:=0) (nx:=[]) (dH s30_P 8 12 [2064986541602]) s30_cfg (LN0 true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5:=t16 s30_d_5
theorem s30_n_5:7=s30_d_5.length:=rfl
def s30_d_6:List (List Nat):=[[y1,y2,y1u,y3,y4],[y1,y2,y0,y3,y4,y2a],[y1,y2,y0,y3,y2a],[y0v,y2,y0,y3,yq,y4],[y0v,y2,y0,y3,y4,yf],[y0v,y1,y2,y0,y3,y4,yT],[yi,y2,y0,y3,yq,y4],[y1,y2,y0,y3,yq,y4,yT],[y1,y2,y0,y3,y4,y1v],[y0F,y1,y2,y0,y3,yq,y4],[y0F,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,y3y],[y0B,yi,y2,y0,y3,y4],[y0B,y1,y2,y0,y3,y4,yT],[yi,y1,y2,y0,y3,y4,y0G],[y1,y2,y0,y3,y4,y0G],[y11,y1,y2,y0,y3,y4],[yi,y2,y0,y3,y4,yf],[y2b,yi,y2,y0,y3,y4],[yi,y1,y2,y0,y3,y4,yT],[y1,y2,y0,y3,yf,yT],[y1,y2,y0,y0a,y3,y4],[y1w,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y29,y4],[y1,y2,y0,y3z,y3,y4],[y3A,y1,y2,y0,y3,y4,yT],[y1x,y1,y2,y0,y3,y4,yT],[y1x,y1,y2,y0,y3,y4],[y0b,y1,y2,y0,y3,yT],[y1,y2c,y2,y0,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6:LN true s30_T 6 s30_d_6:=lSF (nl:=7) (nx:=s30_x_5) (dH s30_P 494 75 [0x10101010e210101e303303e101101e10bc0710101010112e51e5020402070010101010e210101e305202e101101e102040e5bd001150010e0be0e67400115011,0x10e110b12bc624b80010e21c2c2500c20e0b510421010e2d52205002031010030300207b50010012e113210110e0beb500d622b90e51120021e00010e310e0b,0xd10010e01001100101010e17001001010d72e212130e02070e220203010e02d820e470e14c3c350110c30e3101bf1511b61001177110040010e2200d921100b2,0xe020210e5cbcb0303205003031010e21100702b20e240e020301030e07010e2cccc201e0b61e0010b6001123231e32200270e31103200110e12072020022100,0x10020e030203010e2201200c40e02c4c40e221ba2020e0da0c50e0220301030e21020c5c500]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6:=t16 s30_d_6
theorem s30_n_6:30=s30_d_6.length:=rfl
def s30_d_7:List (List Nat):=[[y0v,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yq,y4],[y0B,y1,y2,y0,y3,y4],[yi,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yf],[y2b,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yT],[y0b,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_7:LN true s30_T 7 s30_d_7:=lSF (nl:=30) (nx:=s30_x_6) (dH s30_P 544 45 [0x1101e03a01e05b001e1bc01e1601901e0bdbe01e048110105101e0001b5010110bf1101e30550455401101e10b6041010101001b5010b209b210101c0b35b31,0xc050550305c035c05b90b310110301b331b31b90110c60b9b940c7dbdc0401e10311051101e00101b3110dd110410101010010101cd10101e305505e101101e,0x10ce0de0b2b305c8303550193031101104dff000c9b841cf010cf109190010b201cd10d01d101995910c8505c85b80910191b80d20b8101010100bf0e0d01141,0x1040441bbbb2bb10f01202e250305230bb10112114110301bb302d30480f020c70c90f031e631e051e8f041e0f051181ead11e341e325252e11e542242b1b126,0xe1b6c6ced242d3248f0612c721f07f082b1626b12b12b12e252325236e14224612321634842c14e228c1010f090c9010523032501b7303ba10442c1620d40ba0,0xb70e240202b7b72b7ba0d4202e10b7ba04224042c1484]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7:=t16 s30_d_7
theorem s30_n_7:8=s30_d_7.length:=rfl
def s30_d_8:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_8:LN true s30_T 8 s30_d_8:=lSF (nl:=8) (nx:=s30_x_7) (dH s30_P 42 64 [0xb0aab06b4b46bcbdbeb58bfb686ab4b0b46b0ab0ab0ab0a6b46b46b4688b2c68]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 9:=lSr s30_B s30_l_8 (by decide +kernel)

def s31_T:=0xa8eca8eca8eca8ec
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[]
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=fun _ h=>by cases h
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[4,8,32,64,128,2048,8192,32768]
def s31_QM:List Nat:=[1,2,16,256,512,1024,4096,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[]
def s31_d_3:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_3:LN true s31_T 3 s31_d_3:=lSF (nl:=0) (nx:=[]) (dH s31_P 0 0 []) s31_cfg (LN0 true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 4:=lSr s31_B s31_l_3 (by decide +kernel)

def s32_T:=0x98ac98ac98ac98ac
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0:SP true s32_R s32_T (65280,4,[0,1,2],false):=mS (w:=8) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1:SP true s32_R s32_T (13107,4,[2,0,3],false):=mS (w:=0) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2:SP true s32_R s32_T (21845,5,[2,3,1],false):=mS (w:=0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3:SP true s32_R s32_T (61680,4,[0,1,3],false):=mS (w:=4) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4:SP true s32_R s32_T (255,3,[0,1,2],false):=mS (w:=0) s32_B s4_B s4_L (by decide +kernel)
def s32_Z:List SD:=[(65280,4,[0,1,2],false),(13107,4,[2,0,3],false),(21845,5,[2,3,1],false),(61680,4,[0,1,3],false),(255,3,[0,1,2],false)]
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  exact absurd hs (by simp)
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(2,[(3,2,0)]),(3,[]),(4,[]),(0,[(3,1,2)]),(2,[(3,2,1)]),(3,[(3,1,2)]),(2,[(0,0,1)])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[2,3,5,7,11,12,15],[0,1,4,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[4,8,32,128,2048,4096,32768]
def s32_QM:List Nat:=[1,2,16,64,256,512,1024,8192,16384]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 11 11 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0,1,3,5,6,4,2,11,12,7,8,9,10,13]]
def s32_d_4:List (List Nat):=[[y1,y3B,y2,y0,y3],[y1,y2,y0,y1r,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=0) (nx:=[]) (dH s32_P 3 3 [22]) s32_cfg (LN0 true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4:=t16 s32_d_4
theorem s32_n_4:2=s32_d_4.length:=rfl
def s32_d_5:List (List Nat):=[[yt,y1,y2,y0,y3],[y0l,y1,y2,y0,y3],[y1,y2,yo,y0,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_5:LN true s32_T 5 s32_d_5:=lSF (nl:=2) (nx:=s32_x_4) (dH s32_P 56 62 [0x255231e04004551311392a420043371004b0110e142b12404181460e030e13]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5:=t16 s32_d_5
theorem s32_n_5:3=s32_d_5.length:=rfl
def s32_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_6:LN true s32_T 6 s32_d_6:=lSF (nl:=3) (nx:=s32_x_5) (dH s32_P 21 23 [0x12212e200213171008b2003]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 7:=lSr s32_B s32_l_6 (by decide +kernel)

def s33_T:=0xaaafd8a8aaafd8a8
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0:SP true s33_R s33_T (4026593280,4,[4,1,0],true):=mS (w:=12) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1:SP true s33_R s33_T (65535,6,[1,2,0,3],false):=mS (w:=0) s33_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2:SP true s33_R s33_T (286331153,5,[2,3,4],false):=mS (w:=0) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3:SP true s33_R s33_T (61680,4,[1,0,3],false):=mS (w:=4) s33_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4:SP true s33_R s33_T (1145324612,5,[2,3,4],false):=mS (w:=2) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5:SP true s33_R s33_T (3342387,3,[0,4,2],false):=mS (w:=0) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6:SP true s33_R s33_T (252645135,4,[0,4,1,3],false):=mS (w:=0) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7:SP true s33_R s33_T (65280,3,[1,2,0],false):=mS (w:=8) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8:SP true s33_R s33_T (13107,4,[2,0,3],false):=mS (w:=0) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9:SP true s33_R s33_T (858993459,7,[0,4,2,3],false):=mS (w:=0) s33_B s32_B s32_L (by decide +kernel)
def s33_Z:List SD:=[(4026593280,4,[4,1,0],true),(65535,6,[1,2,0,3],false),(286331153,5,[2,3,4],false),(61680,4,[1,0,3],false),(1145324612,5,[2,3,4],false),(3342387,3,[0,4,2],false),(252645135,4,[0,4,1,3],false),(65280,3,[1,2,0],false),(13107,4,[2,0,3],false),(858993459,7,[0,4,2,3],false)]
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  exact absurd hs (by simp)
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,2,0)]),(2,[(1,0,2)]),(3,[(2,1,0)]),(2,[(2,1,2)]),(2,[(1,1,2)]),(0,[(2,2,1)]),(2,[(2,0,1),(1,3,2)]),(2,[(1,0,2),(0,1,3)]),(2,[(1,0,2),(3,1,3)]),(4,[]),(4,[(3,0,1),(1,3,2)]),(3,[]),(5,[]),(4,[(2,0,1),(1,3,2)]),(6,[]),(4,[(1,0,2),(3,1,3)]),(4,[(2,0,1),(3,3,2)]),(4,[(0,1,2),(2,0,3)]),(4,[(1,1,2),(0,0,3)]),(2,[(1,1,2),(0,0,3)]),(4,[(2,1,2),(3,1,2)]),(0,[(1,1,0)]),(1,[(2,1,3),(1,0,4)]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(2,0,2)]),(4,[(0,0,1)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(2,[(3,0,2)]),(7,[]),(4,[(2,1,2)]),(4,[(1,1,2)]),(1,[(3,2,3)]),(4,[(2,0,2)]),(2,[(3,1,2)]),(4,[(0,0,2)]),(2,[(0,0,2)]),(4,[(0,1,2)]),(1,[(0,3,2)]),(4,[(3,1,2)]),(8,[]),(9,[(1,2,3),(3,0,4)]),(9,[(2,2,3),(1,4,1)]),(9,[(2,2,3),(2,2,1)]),(9,[(1,2,1),(3,0,4)]),(9,[(1,2,1),(0,3,4)]),(9,[(1,2,1),(3,3,4)]),(9,[(2,3,1),(3,4,2)]),(9,[]),(2,[]),(1,[]),(9,[(0,2,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(9,[(3,2,3)]),(9,[(1,2,1)]),(9,[(2,2,1)]),(9,[(1,3,1)]),(9,[(2,3,1)])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[3,5,7,11,12,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,2,4,6,8,9,10,13,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[8,32,128,2048,4096,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s33_QM:List Nat:=[1,2,4,16,64,256,512,1024,8192,1048576,4194304,16777216,67108864,268435456,1073741824]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 65 65 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0,2,10,1,12,3,13,4,6,15,5,7,26,14,25,22],[28,56,33,35,54,9,24,29,37,27,66,73,8,75,77,36],[55,65,70,72,74,76,79,67,68,69,71,18,38,91,92,95],[43,78,80,31,83,84,85,39,93,94,97,41,48,109,81,30],[82,86,87,89,90,96,98,99,102,103,106,107,108,19,32,88],[40,100,101,45,104,105,57,59,114,11,16,17,20,21,23,34],[42,44,46,47,49,50,51,52,53,58,110,111,112,113,115,60],[61,116,117,118,62,63,119,120,121,64]]
def s33_d_4:List (List Nat):=[[y1,y0,y3,yO,yV],[y1,y0,y3,y4,y2d],[y1,y0,y3,y3C,y4],[y3D,y1,y3,y4,yV],[y1,y3E,y3,y4,yV],[yp,y2e,y0,y3,y4],[y3F,y1,y0,y3,y4],[yy,y2f,y1,y3,y4],[y1,y0,y3,yO,y2d],[y1,y0,y3G,y3,y4],[y1,y2,y0,y0a,yO],[y1,y2,y2g,y0a,y4],[y3H,y1,y2,y0,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_4:LN true s33_T 4 s33_d_4:=lSF (nl:=0) (nx:=[]) (dH s33_P 1 1 [0]) s33_cfg (LN0 true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4:=t16 s33_d_4
theorem s33_n_4:13=s33_d_4.length:=rfl
def s33_d_5:List (List Nat):=[[y1,yo,y0,y3,y4,yV],[yG,y1,y0,y3,y4,yV],[y1,y3I,y0,y3,y4,yV],[y3J,y1,y0,y3,y4,yV],[y1,y0,y3K,y3,y4,yV],[y1,y0,y3,y4,yV,y3L],[y3M,y1,y0,y3,y4,yV],[y3N,y1,y0,y3,y4,yV],[y2h,yp,y1,y0,y3,y4],[y2f,y1,y0,y3,y4],[yp,y1,y0,y3,y4,yO],[yp,y1,y0,y3,yO],[yy,yG,yp,y1,y3,y4],[yp,y1,y0,y2i,y4],[y1y,yp,y1,y0,y4],[yp,y1,y1z,y0,y3,y4],[y1,y2,y0,y3,y4,y3O],[y1,y2,y0,y3,y4,y3P],[yG,y1,y2,y3,y4,y0m],[y0b,y1,y2,y0,y3,y0m],[y9,y1,y2,y3,y4,yO],[y9,y1,y2,y3,yO],[y1y,y9,y1,y2,y4],[y1,y2,y0,y3,y4,y3Q],[yy,y1,y2,y0,y3,y0G],[yi,y1,y2,y0,y4,yO],[yi,y1,y2,y0,yO],[yy,yG,yi,y1,y2,y4],[yi,y1,y2,y1z,y0,y4],[y1,y2,y0,y3,yO,yf],[y1,y2,y0,y3,y4,y2j],[y1,y2,y0,y3,y3R,y4],[yG,y1,y2,y0,y0a,y4],[y2k,y1,y2,y3,y4,yf],[y1,y2,y0,y0a,y4,y1v],[y2k,y1,y2,y3,y4],[y1,y2,y2g,y3,y4,yf],[y11,y1w,y1,y2,y0,y4],[y1,y0,y3,yO,yd],[y1,y2e,y2,y0,y3,y4],[y3S,y1,y2,y0,y3,y4],[yy,y1,y0W,y2,y3,y4],[y1,y2,y0,y3,yO,y2j],[y1,y0,y3,yO,y3T],[y1,y2,y0,y3U,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5:LN true s33_T 5 s33_d_5:=lSF (nl:=13) (nx:=s33_x_4) (dH s33_P 193 51 [0xc63bfcc15cdce57ac71e0bfcf8c8c6b0bf15e0b0b08b08b0c0b08b08b05e083c8c1c15e08e15baba5ba5e0bac913821f1e4604b2b0240e1b2b009b0b00b0b2b0,0x40e6f1fbae04bab2005e0b2b0200b2b00054b0b00b0b2b055202b0b2c200b212012f2060c20d06d0cac396996d0d06d06f12f21f12ca0c3f224b2e2b0b05e04b,0x2b21b2b01c71212b2b0b2c20b2e3b0b0b4b4f23b4b2b2b0b012]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5:=t16 s33_d_5
theorem s33_n_5:45=s33_d_5.length:=rfl
def s33_d_6:List (List Nat):=[[y1,y0,y3,y4,yV],[yp,y1,yo,y0,y3,y4],[yp,y1,y0,y3,yu,y4],[yG,yp,y1,y0,y3,y4],[yE,yp,y1,y0,y3,y4],[yp,y1,y0,y3,y4,yh],[yy,yp,y1,y0,y3,y4],[yp,y1,y0,y3,y4,yT],[y0b,yp,y1,y0,y3,y4],[y1s,y1,y2,y0,y3,y4],[y9,y1,y2l,y2,y0,y3,y4],[y1,y2l,y2,y0,y3,y4],[y9,y1,y2,y0,y3,y4,y0m],[y1,y2,y0,y3,y4,y0m],[y2m,y1,y2,y0,y3,y4],[y9,y1,y2,y3,yu,y4],[yG,y9,y1,y2,y3,y4],[y9,y1,y2,y3,y4,yh],[yy,y9,y1,y2,y3,y4],[y0b,y9,y1,y2,y0,y3,y4],[y0b,y1,y2,y0,yq,y4],[y0F,y1,y2,y0,y3,y4],[yi,y2n,y1,y2,y0,y3,y4],[y2n,y1,y2,y0,y3,y4],[yi,y1,y2,y0,y3,y4,y0G],[y1,y2,y0,y3,y4,y0G],[y11,y1,y2,y0,y3,y4],[yi,y1,y2,yo,y0,y4],[yG,yi,y1,y2,y0,y4],[yy,yi,y1,y2,y0,y3,y4],[yi,y1,y2,y0,y4,yT],[y0b,yi,y1,y2,y0,y4],[y1,y2,yo,y0,y3,y4,yf],[yG,y1,y2,y0,y3,y4,yf],[y1,y2,y2o,y0,y3,y4,yf],[y1,y2,y2o,y0,y3,y4],[y2m,y1,y2,y0,y3,y4,yf],[y1,y2,y0,y0a,y3,y4,yf],[y1,y2,y0,y0a,y3,y4],[y1,y2,y0,y3,y4,yf,y1v],[y11,y1,y2,y0,y3,y4,yf],[y1w,y1,y2,y0,y3,y4,yf],[y1,yo,y0,y3,y4,yd],[yG,y1,y0,y3,y4,yd],[y2h,y1,y2,y0,y3,y4],[y1j,y1,y2,y0,y3,y4],[y1,y0W,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yO],[y1,y2,y0,y3,yO],[yy,yG,y1,y2,y3,y4],[y1,y0E,y2,y0,y3,y4],[y1A,y1,y2,y0,y3,y4],[y1,y2,y0,y2i,y4],[y1y,y1,y2,y0,y4],[y1x,y1,y2,y0,y3,y4],[y1,y2c,y2,y0,y3,y4],[y1,y2,y1z,y0,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6:LN true s33_T 6 s33_d_6:=lSF (nl:=45) (nx:=s33_x_5) (dH s33_P 1296 69 [0x151212123e113e1113c65bf53e1cc5cd53e1cec7cfc833166181bb8bbc6bb181bb8bb885538c035885e0b3b35b3151b35e0b3151b3585e385e0355318b1c9881,0xe0b181885538c2ca8833b1b18b18b1bfb18b18b185588c3551be511be515e083553665e28551e1331e7583353e1885d65585cb3515b5115b5133c058553b5b55,0xb5335b55c33533ae1331a1ae01a1a5585853383e1817711771c055d733837e133775583383300162e061160603f03636bbbc60e0f046600190e16be0612210e1,0x601603f0563f0460e26d8149321901e2303041e0d821e14d94410104da60604955192e091194600691b5b54e0900f13b300be044b3b31002440e04040110e210,0x220e2dbf060e1990090d99b1b10b1b7b140e0d810033f2401e0041010e3f0740313131551220e3990039433b5b5446b86909c4706da340117700b80e07e00e0b,0x870e13037737117b87210e77e1b870e2b7b1601060e1122160e23f1493b1b109b7b10e09bda66321601ae13030bda1abd21a1ad1f08909066101076671672771,0x160096e0a77c4700660e110e16556bb10e12bc60e060b3010220e2f09d20e1b7b160e055b1b10b1b7b10d3659560dcb509f083d300bda0033f150aa10bda0a00,0x70313131671776dd0e167003663377c4700bc6bc6060906021de30d40f0ab7b1b709df0f00f25f00049f00f00030349121244946006011094e052110dcb5dc94,0xd56d54f0b0f0c66d50303d561212d56606096f1606df670110f266d1bdabd12f174f0c077b821a0c47c46f0d6f18f15f180f0d1b41bcb4bcbc4bbbbb44553443,0xbc22b454b45e0bcb4461b7b41b44553b44f0e4433b4b42e0b4b7f274b7b4b7b74b1b1b4554e055b7b44b11f196112216050e06c006440e350e01f132e0b3110e,0x53443b3b3f28b3b30e14e10e040400b1b10e1b1112b72210e53d4f1a3b7b10f0ff01c20db0f09b0deb041d41b8b0b24f0eb04f01412b821b8120e8540e350e4b,0xf01b0b0cab00e2f060e2d2b0f10b0b80e5b0b2f11b0f01b20e840e130300490050e0f0f0e53f29c30d34450e0bebe0e1be112f042210e53443440e24001d812,0x1e10e5314311f2a1100414100c1f2bc1c1d6c10e554c150e5544c1450ef01baf2cbabacbba0e2f0754ba50e1544ba450e31bda2aa110e53a73aa00d1abda767e,0x6b877117b8721900930033003b87f2dd71f0219090dd129219124460e24030ea4050]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6:=t16 s33_d_6
theorem s33_n_6:57=s33_d_6.length:=rfl
def s33_d_7:List (List Nat):=[[yp,y1,y0,y3,y4],[y1,y2,y0,ye,y3,y4],[y9,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yq,y4],[yi,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yf],[y1,y0,y3,y4,yd],[y1,y2,yo,y0,y3,y4],[y1,y2,y0,y3,yu,y4],[yG,y1,y2,y0,y3,y4],[yE,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yh],[yy,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yT],[y0b,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_7:LN true s33_T 7 s33_d_7:=lSF (nl:=57) (nx:=s33_x_6) (dH s33_P 796 77 [0x1221212121232c6123121212123213bfcccdce3c7cf33c8c03121121010e320e212150e22010b90e22020e11221450ea40e730e040e6112e31c51b91e09c90e1,0xc2ca43c3d69cb43121121e00e0101002121210202210021221c5200d70f03040f054d9040da01211210e210e32012120e62010b90e22021221c520ef70db0030,0xe0f060e2112e31c51b96c90e1f07f141e063f08f096d2d131211211002110e010121210021020221221c520d300dd0d10de060d46f0a01211211212121231311,0x3e21212121232e11c53211c5b922112e1df4f0b43443f0cf1640f17cb403b6b63f0df0ef190f1ad2f0f01e02e532e032e4f104f11434432e13b6b632e2b926f1,0xbbbbbbf6010e2c90e6d34dfbb4010e220e54bcf106f1b40e430e0f020eb40e1b3f2eb3b3ccb30e2d70e210e2f2f54450e610e2254e150eb40e540030e040e2f3,0xe010e1220e11b90e7f31f320e13b6b1f1cb1b1cdb10e2f030e2dd4f0bb140e54b7f11b1f1c40e8f1d0040e4f330e010e020e010e640e036f34bebece60e554,0x450e554e150ec401f3511c710e2f050e13413010e2f360e5344143010e220e530edf370e4f3804041544cb51415242513e04f020e1540e0b5f39b5b5cfb54040,0x4d9b500de34434004b500dc34e130040f1d0330e133040af3aaac8a0e6d43b6a3010e2f3b0e53bdb6ab63010e220ef2030e5b6071b8f3c6d271716262716f020,0xe1b8f3d3e00e07f3e77c07700da70db06f0a3b673700c470063c4b67b63004004300400330e13]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7:=t16 s33_d_7
theorem s33_n_7:15=s33_d_7.length:=rfl
def s33_d_8:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_8:LN true s33_T 8 s33_d_8:=lSF (nl:=15) (nx:=s33_x_7) (dH s33_P 44 72 [0x2b922c622bf2cc2cd2ce2c72b6b92b92b92b92b92cfb9b92c8c0c9c2b6cac3b6b6d6cbb6]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 9:=lSr s33_B s33_l_8 (by decide +kernel)

def s34_T:=0xa8d8f8e8a8d8f8e8
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0:SP true s34_R s34_T (1347440720,4,[1,3,4],false):=mS (w:=4) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1:SP true s34_R s34_T (858993459,7,[2,0,3,4],false):=mS (w:=0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2:SP true s34_R s34_T (255,4,[0,1,2],false):=mS (w:=0) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3:SP true s34_R s34_T (3435934515,7,[0,2,1,3],false):=mEq (src:=1) (dst:=4) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4:SP true s34_R s34_T (4042322160,7,[0,1,3,4],false):=mS (w:=4) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5:SP true s34_R s34_T (16711935,7,[1,2,0,4],false):=mS (w:=0) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6:SP true s34_R s34_T (4294901760,6,[0,1,2,3],false):=mS (w:=16) s34_B s5_B s5_L (by decide +kernel)
def s34_Z:List SD:=[(1347440720,4,[1,3,4],false),(858993459,7,[2,0,3,4],false),(255,4,[0,1,2],false),(3435934515,7,[0,2,1,3],false),(4042322160,7,[0,1,3,4],false),(16711935,7,[1,2,0,4],false),(4294901760,6,[0,1,2,3],false)]
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  exact absurd hs (by simp)
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,3)]),(2,[]),(1,[(1,1,3)]),(1,[(3,1,3)]),(3,[]),(4,[(3,0,3)]),(1,[]),(4,[]),(5,[]),(6,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[3,5,6,7,11,12,13,14,15,19,20,22,23,27,29,31],[0,1,2,4,8,9,10,16,17,18,21,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[8,32,64,128,2048,4096,8192,16384,32768,524288,1048576,4194304,8388608,134217728,536870912,2147483648]
def s34_QM:List Nat:=[1,2,4,16,256,512,1024,65536,131072,262144,2097152,16777216,33554432,67108864,268435456,1073741824]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 11 11 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[0,2,1,6,8,9,4,7,5,10,3,11,12]]
def s34_d_7:List (List Nat):=[[y2p,y1,y2,y0,y3,y4],[yx,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_7:LN true s34_T 7 s34_d_7:=lSF (nl:=0) (nx:=[]) (dH s34_P 83 100 [0xe320e020e810e010010eb10e52e50e91e3a1211681e122110e1131e50e16060e2101001100160061e361e201301101301e3]) s34_cfg (LN0 true s34_T 6) rfl rfl (by decide +kernel)
def s34_x_7:=t16 s34_d_7
theorem s34_n_7:2=s34_d_7.length:=rfl
def s34_d_8:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_8:LN true s34_T 8 s34_d_8:=lSF (nl:=2) (nx:=s34_x_7) (dH s34_P 40 44 [0x277243345e1b099b12327272727284434434434435e1]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 9:=lSr s34_B s34_l_8 (by decide +kernel)

def s35_T:=0x88fa88fa88fa88fa
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[]
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=fun _ h=>by cases h
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s35_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[]
def s35_d_3:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s35_l_3:LN true s35_T 3 s35_d_3:=lSF (nl:=0) (nx:=[]) (dH s35_P 0 0 []) s35_cfg (LN0 true s35_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 4:=lSr s35_B s35_l_3 (by decide +kernel)

def s36_T:=0x98acdcac98acdcac
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0:SP true s36_R s36_T (4294901760,7,[0,1,2,3],false):=mS (w:=16) s36_B s32_B s32_L (by decide +kernel)
def s36_Z:List SD:=[(4294901760,7,[0,1,2,3],false)]
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[2,3,5,7,10,11,12,14,15,18,19,21,23,27,28,31],[0,1,4,6,8,9,13,16,17,20,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[4,8,32,128,1024,2048,4096,16384,32768,262144,524288,2097152,8388608,134217728,268435456,2147483648]
def s36_QM:List Nat:=[1,2,16,64,256,512,8192,65536,131072,1048576,4194304,16777216,33554432,67108864,536870912,1073741824]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 1 1 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[0]]
def s36_d_7:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s36_l_7:LN true s36_T 7 s36_d_7:=lSF (nl:=0) (nx:=[]) (dH s36_P 2 5 [61377]) s36_cfg (LN0 true s36_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 8:=lSr s36_B s36_l_7 (by decide +kernel)

def s37_T:=0x8782f0a88782f0a8
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0:SP true s37_R s37_T (3435921408,4,[0,2,3],false):=mS (w:=18) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1:SP true s37_R s37_T (1145324612,4,[3,2,4],false):=mS (w:=2) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2:SP true s37_R s37_T (202116108,5,[3,4,0],false):=mS (w:=2) s37_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3:SP true s37_R s37_T (252645135,7,[4,3,0,1],false):=mS (w:=0) s37_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4:SP true s37_R s37_T (11141290,5,[1,2,4],false):=mS (w:=1) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5:SP true s37_R s37_T (4294901760,6,[0,1,2,3],false):=mS (w:=16) s37_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6:SP true s37_R s37_T (4278190335,7,[0,1,2,3],false):=mEq (src:=3) (dst:=4) s37_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7:SP true s37_R s37_T (3435973836,7,[2,0,3,4],false):=mS (w:=2) s37_B s32_B s32_L (by decide +kernel)
def s37_Z:List SD:=[(3435921408,4,[0,2,3],false),(1145324612,4,[3,2,4],false),(202116108,5,[3,4,0],false),(252645135,7,[4,3,0,1],false),(11141290,5,[1,2,4],false),(4294901760,6,[0,1,2,3],false),(4278190335,7,[0,1,2,3],false),(3435973836,7,[2,0,3,4],false)]
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  exact absurd hs (by simp)
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(0,2,3),(3,4,0)]),(4,[]),(4,[(3,0,2)]),(3,[(0,2,3)]),(5,[(0,0,1)]),(3,[(0,2,0)]),(6,[]),(7,[]),(3,[]),(5,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[3,5,7,12,13,14,15,17,23,24,25,26,31],[0,1,2,4,6,8,9,10,11,16,18,19,20,21,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[8,32,128,4096,8192,16384,32768,131072,8388608,16777216,33554432,67108864,2147483648]
def s37_QM:List Nat:=[1,2,4,16,64,256,512,1024,2048,65536,262144,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 13 13 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[1,4,0,2,5,3,10,11,6,8,13,9,12,7,14]]
def s37_d_6:List (List Nat):=[[y3V,yN,y1,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_6:LN true s37_T 6 s37_d_6:=lSF (nl:=0) (nx:=[]) (dH s37_P 32 34 [0x2e10035531441002250400202040e05544]) s37_cfg (LN0 true s37_T 5) rfl rfl (by decide +kernel)
def s37_x_6:=t16 s37_d_6
theorem s37_n_6:1=s37_d_6.length:=rfl
def s37_d_7:List (List Nat):=[[yN,y1,y0,y3,y4],[y2p,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_7:LN true s37_T 7 s37_d_7:=lSF (nl:=1) (nx:=s37_x_6) (dH s37_P 97 112 [0x33080301010b20a01030110110101313138381e12e0002e10e290e030e11b00e11100100220e510e0202e00e02020202e21e19229112211]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7:=t16 s37_d_7
theorem s37_n_7:2=s37_d_7.length:=rfl
def s37_d_8:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_8:LN true s37_T 8 s37_d_8:=lSF (nl:=2) (nx:=s37_x_7) (dH s37_P 38 44 [0x6a336131731e1b31b113e113636363373137371b11b0]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 9:=lSr s37_B s37_l_8 (by decide +kernel)

def s38_T:=0xaaa8dad8aaa8dad8
def s38_R:List Nat:=[0,1,2,3,4]
def s38_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0:SP true s38_R s38_T (16711935,6,[0,1,2,4],false):=mS (w:=0) s38_B s5_B s5_L (by decide +kernel)
def s38_Z:List SD:=[(16711935,6,[0,1,2,4],false)]
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[3,4,6,7,9,11,12,14,15,19,21,23,25,27,29,31],[0,1,2,5,8,10,13,16,17,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[8,16,64,128,512,2048,4096,16384,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s38_QM:List Nat:=[1,2,4,32,256,1024,8192,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 1 1 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[0]]
def s38_d_6:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s38_l_6:LN true s38_T 6 s38_d_6:=lSF (nl:=0) (nx:=[]) (dH s38_P 2 5 [61186]) s38_cfg (LN0 true s38_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 7:=lSr s38_B s38_l_6 (by decide +kernel)

def s39_T:=0xabe8abe8abe8abe8
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0:SP true s39_R s39_T (21845,5,[1,2,3],false):=mS (w:=0) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1:SP true s39_R s39_T (50115,4,[0,1,3],false):=mEq (src:=1) (dst:=2) s39_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2:SP true s39_R s39_T (13107,3,[0,3,2],false):=mS (w:=0) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3:SP true s39_R s39_T (255,4,[0,1,2],false):=mS (w:=0) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4:SP true s39_R s39_T (3855,3,[0,3,1],false):=mS (w:=0) s39_B s4_B s4_L (by decide +kernel)
def s39_Z:List SD:=[(21845,5,[1,2,3],false),(50115,4,[0,1,3],false),(13107,3,[0,3,2],false),(255,4,[0,1,2],false),(3855,3,[0,3,1],false)]
theorem s39_Z_ok:∀ s∈s39_Z,SP true s39_R s39_T s:=by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  exact absurd hs (by simp)
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(1,0,1)]),(1,[]),(2,[]),(0,[(2,0,1),(1,3,2)]),(3,[]),(0,[(3,0,1),(1,3,2)]),(0,[(0,0,1)]),(4,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[3,5,6,7,8,9,11,13,15],[0,1,2,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s39_tp:TP true s39_R s39_T s39_t:=mTP (cG s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:List Nat:=[8,32,64,128,256,512,2048,8192,32768]
def s39_QM:List Nat:=[1,2,4,16,1024,4096,16384]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s39_cfg:DC true s39_R s39_T s39_E s39_t 16 16 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s39_PM s39_QM s39_C16 s39_K16:=mDC s39_B s39_tp (by decide +kernel)
def s39_P:List (List Nat):=[[1,4,2,0,7,8,17,16,6,22,23,20,21,11,13,15],[18,19,24,5,9,28,10,31,32,12,35,14,3,25,26,27],[29,30,33,34,36,37]]
def s39_d_2:List (List Nat):=[[yG,yK,yZ],[yB,yK,yu]]
set_option maxHeartbeats 0 in
theorem s39_l_2:LN true s39_T 2 s39_d_2:=lSF (nl:=0) (nx:=[]) (dH s39_P 0 0 []) s39_cfg (LN0 true s39_T 1) rfl rfl (by decide +kernel)
def s39_x_2:=t16 s39_d_2
theorem s39_n_2:2=s39_d_2.length:=rfl
def s39_d_3:List (List Nat):=[[y1,y8,y3,y2q],[yK,yH,y8,y3],[yK,y0,y3,yZ],[yB,yK,y0,y3],[yK,y2,y3,yu],[yG,yK,y2,y3],[yG,y1,y8,yZ],[yB,y1,y8,yu],[y3W,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s39_l_3:LN true s39_T 3 s39_d_3:=lSF (nl:=2) (nx:=s39_x_2) (dH s39_P 6 6 [7759734]) s39_cfg s39_l_2 s39_n_2 rfl (by decide +kernel)
def s39_x_3:=t16 s39_d_3
theorem s39_n_3:9=s39_d_3.length:=rfl
def s39_d_4:List (List Nat):=[[y1,y2,y0,y3,y2q],[y1,yH,y8,y3],[yK,y2,y0,y8,y3],[yK,y2,y0,y3],[y1,y0,y8,y3,yZ],[yB,y1,y0,y8,y3],[y1,y2,y8,y3,yu],[yG,y1,y2,y8,y3],[y1,y2,y0,y3,y3X],[y3Y,y1,y2,y0,y3],[y1,y2,y0,y3,y0u],[y1,y2,y0,y0u],[yn,y1,y0,y3,yZ],[y1,y2,y0,y3,y1l],[y1,y2,y0,y1l],[yt,y1,y2,y3,yu],[yG,y1,y2,y0,yZ],[y3Z,y1,y2,y0,y3],[y1,y2,y0,y0C,y3],[yB,y1,y2,y0,yu],[y40,y1,y2,y0,y3],[y1,y2,y41,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4:LN true s39_T 4 s39_d_4:=lSF (nl:=9) (nx:=s39_x_3) (dH s39_P 46 59 [0x73e06007236b5b6b0b1b59002b6ab0a002b193b7c12001b8b80010900a0]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4:=t16 s39_d_4
theorem s39_n_4:22=s39_d_4.length:=rfl
def s39_d_5:List (List Nat):=[[y1,yH,y2,y0,y3],[y1,y2,y0,y8,y3],[yn,y1,y2,y0,y3],[yt,y1,y2,y0,y3],[y1,y2,y0,y3,yZ],[yB,y1,y2,y0,y3],[y1,y2,y0,y3,yu],[yG,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s39_l_5:LN true s39_T 5 s39_d_5:=lSF (nl:=22) (nx:=s39_x_4) (dH s39_P 167 90 [0x38320e12721246005e1358535b5b62460e1b0b1009a1b7c213b903020500c3c40011b920e1ba23bb03050200c5c60011bb40e1bc4b2e013b23b2b0ba2121e1bd,0x4b70c7223be232e0c80421be2b12e11bf1b3e013b33b39bc1bf2b70c91141e143c0432ca021141c04a4bd11411]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5:=t16 s39_d_5
theorem s39_n_5:8=s39_d_5.length:=rfl
def s39_d_6:List (List Nat):=[[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s39_l_6:LN true s39_T 6 s39_d_6:=lSF (nl:=8) (nx:=s39_x_5) (dH s39_P 24 33 [0x8b48b48b48b41b48176b5b61b0b1119a1]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 7:=lSr s39_B s39_l_6 (by decide +kernel)

def s40_T:=0xabe8eee8abe8eee8
def s40_R:List Nat:=[0,1,2,3,4]
def s40_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s40_B:bOK s40_T s40_R s40_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0:SP true s40_R s40_T (1431655765,7,[1,2,3,4],false):=mS (w:=0) s40_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1:SP true s40_R s40_T (255,4,[0,1,2],false):=mS (w:=0) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2:SP true s40_R s40_T (252645135,7,[0,3,1,4],false):=mS (w:=0) s40_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3:SP true s40_R s40_T (1426085120,4,[1,2,4],false):=mS (w:=8) s40_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4:SP true s40_R s40_T (1431633920,5,[1,2,3],false):=mS (w:=16) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5:SP true s40_R s40_T (4278190335,7,[0,1,2,3],false):=mEq (src:=3) (dst:=4) s40_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6:SP true s40_R s40_T (4294901760,7,[0,1,2,3],false):=mS (w:=16) s40_B s39_B s39_L (by decide +kernel)
def s40_Z:List SD:=[(1431655765,7,[1,2,3,4],false),(255,4,[0,1,2],false),(252645135,7,[0,3,1,4],false),(1426085120,4,[1,2,4],false),(1431633920,5,[1,2,3],false),(4278190335,7,[0,1,2,3],false),(4294901760,7,[0,1,2,3],false)]
theorem s40_Z_ok:∀ s∈s40_Z,SP true s40_R s40_T s:=by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  exact absurd hs (by simp)
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2),(1,0,2),(3,4,5)]),(0,[(0,2,3)]),(1,[]),(0,[(0,0,2),(1,4,1)]),(2,[(0,2,1)]),(3,[(1,0,1)]),(0,[(0,0,2),(1,0,2)]),(3,[]),(2,[(0,2,1),(1,2,1)]),(2,[(2,2,1),(3,2,1)]),(0,[(0,2,3),(1,0,4)]),(2,[(0,1,3),(1,2,4)]),(0,[(0,2,3),(2,0,4)]),(2,[(0,1,3),(2,2,4)]),(0,[(0,0,2)]),(2,[(1,2,1)]),(4,[(1,0,2)]),(5,[]),(4,[]),(2,[(2,2,1)]),(4,[(2,0,2)]),(0,[(3,0,2)]),(2,[(3,2,1)]),(2,[(0,1,3)]),(0,[]),(2,[]),(6,[])]
def s40_t:Tb:=(s40_C.map (mC true s40_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15,19,21,22,23,24,25,27,29,31],[0,1,2,4,8,12,16,17,18,20,26,28,30])
set_option maxHeartbeats 0 in
theorem s40_tp:TP true s40_R s40_T s40_t:=mTP (cG s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM:List Nat:=[8,32,64,128,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,16777216,33554432,134217728,536870912,2147483648]
def s40_QM:List Nat:=[1,2,4,16,256,4096,65536,131072,262144,1048576,67108864,268435456,1073741824]
def s40_C16:=t16 s40_t.cuts
def s40_K16:=t16 (s40_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s40_cfg:DC true s40_R s40_T s40_E s40_t 27 27 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s40_PM s40_QM s40_C16 s40_K16:=mDC s40_B s40_tp (by decide +kernel)
def s40_P:List (List Nat):=[[2,7,1,5,4,3,11,18,9,28,17,24,13,21,10,12],[19,23,25,6,27,8,14,15,16,29,22,26,0,20,30,31]]
def s40_d_5:List (List Nat):=[[y42,y1,y2,y0,y4],[y2r,y1,y2,y0,y3,y2s]]
set_option maxHeartbeats 0 in
theorem s40_l_5:LN true s40_T 5 s40_d_5:=lSF (nl:=0) (nx:=[]) (dH s40_P 4 6 [12697888]) s40_cfg (LN0 true s40_T 4) rfl rfl (by decide +kernel)
def s40_x_5:=t16 s40_d_5
theorem s40_n_5:2=s40_d_5.length:=rfl
def s40_d_6:List (List Nat):=[[y1,y2,y28,y3,y4],[y1,y07,y2,y0,yZ,y4],[yB,y0l,y1,y2,y0,y4],[y1,y2,y0,y1B,y3,y2s],[y2r,y1,y2,y0,y1B,y3]]
set_option maxHeartbeats 0 in
theorem s40_l_6:LN true s40_T 6 s40_d_6:=lSF (nl:=2) (nx:=s40_x_5) (dH s40_P 95 1 [0x5e50e350e044340ef40b80b8e00030e01b9001ba0110b9110010038010b3e002b32b3660090e2606e10e090e12b4b42006b1b1690e2b4e00b1b1090e2b10b10e,0]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_x_6:=t16 s40_d_6
theorem s40_n_6:5=s40_d_6.length:=rfl
def s40_d_7:List (List Nat):=[[y1,y07,y2,y0,y3,y4],[y1,y2,y0,y3,yZ,y4],[yB,y1,y2,y0,y3,y4],[y0l,y1,y2,y0,y3,y4],[y1,y2,y0,y1B,y3]]
set_option maxHeartbeats 0 in
theorem s40_l_7:LN true s40_T 7 s40_d_7:=lSF (nl:=5) (nx:=s40_x_6) (dH s40_P 275 84 [0x20bb02005bb5bb54540e3bb0e210e14b90e1440e84e1090e840ea311311313103130132313231011301babcbcba090310e3bdbd003301431341bc0bcba03110,0x10010010a31e0bd700323131320e0341b531143110011bd731010a311311313103300113018b5b5800310be00c2c2003130b50b580010010020b20e020010e0b,0xf0e040e81b21b21b21800b20e2b20e08bfbf80e2be0ef102ef006b6b660c3c4001100b66001b610b60aa]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_x_7:=t16 s40_d_7
theorem s40_n_7:5=s40_d_7.length:=rfl
def s40_d_8:List (List Nat):=[[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s40_l_8:LN true s40_T 8 s40_d_8:=lSF (nl:=5) (nx:=s40_x_7) (dH s40_P 43 63 [0x2b02b02b0242b02b027b027b04b7b74b99bec3c077c04b74b7474b7c0c47ae0]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L:Lw true s40_R s40_T 9:=lSr s40_B s40_l_8 (by decide +kernel)

def stop_T:=0xf0aff3f2acace0e0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,32,40),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SP true stop_R stop_T (219043332147,4,[0,2,5],false):=mS (w:=0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SP true stop_R stop_T (0x505050500000000,4,[4,1,3],false):=mS (w:=32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SP true stop_R stop_T (0xa0a00000a0a0000,3,[1,5,3],false):=mS (w:=17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SP true stop_R stop_T (0x3333000033330000,6,[2,0,5,3],false):=mS (w:=16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SP true stop_R stop_T (0xcccc000000000000,4,[3,0,2],true):=mS (w:=50) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SP true stop_R stop_T (0x303030300000000,4,[0,3,4],false):=mS (w:=32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SP true stop_R stop_T (0x4444000044440000,4,[2,3,5],true):=mS (w:=18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SP true stop_R stop_T (5570645,4,[1,2,4],false):=mS (w:=0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SP true stop_R stop_T (0x1111111111111111,7,[5,2,3,4],false):=mS (w:=0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SP true stop_R stop_T (0x33003300330033,7,[0,5,2,4],false):=mS (w:=0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SP true stop_R stop_T (0xff000000ff,6,[2,0,5,1],false):=mS (w:=0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SP true stop_R stop_T (0xa000a000a000a00,5,[1,4,5],false):=mS (w:=9) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SP true stop_R stop_T (16711935,6,[0,1,2,4],false):=mS (w:=0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SP true stop_R stop_T (13369548,4,[0,2,4],false):=mS (w:=2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SP true stop_R stop_T (0x5555000055550000,6,[5,3,2,1],false):=mS (w:=16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SP true stop_R stop_T (93458488382720,3,[2,5,1],false):=mS (w:=8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SP true stop_R stop_T (0x3333333300000000,7,[2,0,3,4],false):=mS (w:=32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SP true stop_R stop_T (0x4400440044004400,4,[2,5,4],false):=mS (w:=10) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SP true stop_R stop_T (0xf0f0f0f0f0f0f0f0,5,[0,5,3,1,4],false):=mS (w:=4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SP true stop_R stop_T (16711680,3,[0,1,2],false):=mS (w:=16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SP true stop_R stop_T (0x505050505050505,7,[4,1,5,3],false):=mS (w:=0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SP true stop_R stop_T (0xcccc3333cccc3333,9,[2,0,5,3,1],false):=mEq (src:=1) (dst:=4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SP true stop_R stop_T (0xff00ff00ff00ff,9,[0,5,1,2,4],false):=mS (w:=0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SP true stop_R stop_T (4278255360,6,[0,1,2,4],false):=mS (w:=8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SP true stop_R stop_T (0xff00ff00ff00ff00,9,[2,0,1,4,5],false):=mS (w:=8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SP true stop_R stop_T (0x1111000011110000,4,[5,2,3],false):=mS (w:=16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SP true stop_R stop_T (0x3333333333333333,9,[2,0,5,3,4],false):=mS (w:=0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SP true stop_R stop_T (0xff00ff00000000,6,[0,1,2,4],false):=mS (w:=32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SP true stop_R stop_T (0x5050505050505050,4,[5,3,1,4],false):=mS (w:=4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SP true stop_R stop_T (0xa0a0a0a00000000,3,[3,1,4],true):=mS (w:=33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SP true stop_R stop_T (0xaaaaaaaa55555555,8,[2,0,1,4,3],false):=mEq (src:=0) (dst:=5) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SP true stop_R stop_T (0x5555555555555555,9,[5,3,2,1,4],false):=mS (w:=0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SP true stop_R stop_T (0xffff00000000ffff,7,[2,0,4,1,3],false):=mEq (src:=4) (dst:=5) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SP true stop_R stop_T (0xaaaa5555aaaa5555,9,[2,0,1,5,3],false):=mEq (src:=0) (dst:=4) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SP true stop_R stop_T (0x1111111100000000,5,[2,3,4],false):=mS (w:=32) stop_B s9_B s9_L (by decide +kernel)
def stop_Z:List SD:=[(219043332147,4,[0,2,5],false),(0x505050500000000,4,[4,1,3],false),(0xa0a00000a0a0000,3,[1,5,3],false),(0x3333000033330000,6,[2,0,5,3],false),(0xcccc000000000000,4,[3,0,2],true),(0x303030300000000,4,[0,3,4],false),(0x4444000044440000,4,[2,3,5],true),(5570645,4,[1,2,4],false),(0x1111111111111111,7,[5,2,3,4],false),(0x33003300330033,7,[0,5,2,4],false),(0xff000000ff,6,[2,0,5,1],false),(0xa000a000a000a00,5,[1,4,5],false),(16711935,6,[0,1,2,4],false),(13369548,4,[0,2,4],false),(0x5555000055550000,6,[5,3,2,1],false),(93458488382720,3,[2,5,1],false),(0x3333333300000000,7,[2,0,3,4],false),(0x4400440044004400,4,[2,5,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,5,3,1,4],false),(16711680,3,[0,1,2],false),(0x505050505050505,7,[4,1,5,3],false),(0xcccc3333cccc3333,9,[2,0,5,3,1],false),(0xff00ff00ff00ff,9,[0,5,1,2,4],false),(4278255360,6,[0,1,2,4],false),(0xff00ff00ff00ff00,9,[2,0,1,4,5],false),(0x1111000011110000,4,[5,2,3],false),(0x3333333333333333,9,[2,0,5,3,4],false),(0xff00ff00000000,6,[0,1,2,4],false),(0x5050505050505050,4,[5,3,1,4],false),(0xa0a0a0a00000000,3,[3,1,4],true),(0xaaaaaaaa55555555,8,[2,0,1,4,3],false),(0x5555555555555555,9,[5,3,2,1,4],false),(0xffff00000000ffff,7,[2,0,4,1,3],false),(0xaaaa5555aaaa5555,9,[2,0,1,5,3],false),(0x1111111100000000,5,[2,3,4],false)]
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  exact absurd hs (by simp)
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(3,1,0)]),(4,[(3,1,2)]),(1,[(1,1,0)]),(5,[(1,2,0)]),(6,[]),(3,[(0,3,2),(0,1,0),(1,5,4)]),(6,[(0,1,2)]),(7,[]),(5,[]),(8,[(0,3,0)]),(8,[(3,3,0),(1,4,1)]),(4,[]),(9,[(1,0,2)]),(9,[(3,0,2)]),(3,[(3,1,0),(0,3,2)]),(9,[(3,0,2),(1,0,3)]),(10,[(3,1,0)]),(11,[]),(11,[(0,1,2),(1,0,3)]),(11,[(1,1,0)]),(12,[(3,0,2)]),(11,[(1,0,2)]),(3,[]),(9,[(1,0,3),(3,2,4)]),(10,[(3,0,1)]),(11,[(3,0,2)]),(9,[(3,3,1)]),(11,[(1,0,2),(3,1,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(13,[]),(14,[(0,1,0)]),(15,[]),(13,[(2,1,0)]),(16,[(3,0,3),(1,4,1)]),(16,[(3,0,3)]),(17,[]),(18,[]),(9,[(3,3,1),(1,4,2),(3,0,5)]),(19,[]),(10,[(0,0,2),(1,3,4)]),(10,[]),(11,[(3,1,2)]),(12,[(3,2,3),(1,4,0)]),(8,[(0,2,0)]),(8,[(3,2,0)]),(14,[(3,1,0)]),(11,[(0,1,2),(2,0,3)]),(20,[(0,0,2),(1,1,4)]),(20,[(1,1,0),(0,3,2)]),(16,[(1,1,0)]),(20,[(3,1,0),(0,3,2)]),(20,[(3,1,0),(3,3,2)]),(17,[(0,2,1)]),(3,[(1,1,0)]),(14,[]),(9,[(1,0,2),(0,3,1)]),(21,[(1,1,0)]),(20,[(3,1,2),(0,3,2)]),(22,[(1,0,3),(1,5,4)]),(12,[]),(10,[(1,1,0)]),(20,[(0,0,2),(2,1,4)]),(22,[(3,0,3),(1,5,4)]),(20,[(3,3,2)]),(22,[(3,0,3),(1,0,4)]),(20,[(0,0,2)]),(3,[(0,3,2)]),(3,[(3,3,2)]),(22,[(3,0,3),(1,2,1),(3,5,6)]),(23,[(3,0,2)]),(24,[(3,1,0),(1,2,4),(0,3,6)]),(21,[(3,1,0)]),(24,[(3,1,0),(1,2,4),(3,3,6)]),(20,[(3,0,2)]),(22,[(1,0,4),(3,3,5)]),(22,[(1,0,4),(1,2,1)]),(22,[(1,0,4),(3,2,1)]),(22,[(1,0,4),(1,3,4)]),(8,[(3,3,0)]),(25,[]),(20,[(0,1,2)]),(20,[(3,1,0)]),(10,[(3,1,2)]),(22,[(1,2,3),(1,2,1)]),(16,[]),(26,[(3,0,4),(1,5,1)]),(20,[(1,1,0)]),(21,[(2,0,4)]),(24,[(1,2,0),(2,5,3)]),(27,[]),(21,[(1,0,4)]),(22,[(1,2,4),(1,2,1)]),(24,[(1,2,3),(3,0,3)]),(28,[]),(24,[(1,2,3),(3,0,5)]),(24,[(3,2,3),(1,5,0)]),(21,[(2,2,4)]),(24,[(1,2,4),(1,0,3),(0,6,5)]),(22,[(1,2,1),(1,3,4),(0,6,5)]),(24,[(1,2,4),(0,3,5)]),(24,[(3,0,3),(3,5,1)]),(24,[(1,2,4),(3,0,3),(3,6,5)]),(24,[(1,2,4),(3,0,3),(3,3,5)]),(24,[(1,2,4),(0,3,4),(3,3,5)]),(24,[(1,2,4),(3,3,5),(1,6,0)]),(22,[(1,2,1),(3,4,5),(1,6,3)]),(16,[(1,0,3)]),(16,[(3,0,3),(3,4,1)]),(10,[(0,0,2)]),(24,[(1,0,3),(0,5,4),(1,2,6)]),(22,[(2,3,4)]),(20,[(0,3,2)]),(23,[]),(12,[(3,2,3)]),(20,[]),(10,[(0,1,2)]),(10,[(3,0,2)]),(29,[]),(30,[]),(24,[(3,0,3),(1,5,2)]),(24,[(2,3,4)]),(31,[(0,4,0),(1,3,5)]),(32,[]),(8,[]),(8,[(3,1,3)]),(8,[(3,1,0)]),(22,[(1,0,2)]),(33,[(1,2,3)]),(22,[(1,0,3)]),(20,[(3,1,2)]),(33,[(3,2,3)]),(24,[(1,1,0),(0,3,4)]),(33,[]),(21,[]),(24,[(3,1,0),(1,2,3)]),(24,[(3,1,0),(3,2,3)]),(24,[(3,1,0),(1,2,4)]),(22,[(3,0,3)]),(24,[(3,1,0),(1,3,4)]),(24,[(3,1,0),(2,3,4)]),(22,[(1,0,4)]),(16,[(1,1,3)]),(31,[(0,1,0)]),(31,[(3,1,0)]),(31,[(3,0,4)]),(31,[(0,4,0)]),(16,[(3,1,3)]),(14,[(3,2,0)]),(22,[(1,3,4)]),(24,[(1,0,3)]),(24,[(3,0,3)]),(34,[]),(26,[(3,0,4)]),(20,[(0,1,0)]),(24,[(1,2,0)]),(22,[(1,2,3)]),(21,[(3,3,2)]),(22,[(3,2,3)]),(26,[(0,0,4)]),(22,[(1,2,4)]),(24,[(1,2,3)]),(24,[(3,2,3)]),(24,[(1,2,4),(1,0,3)]),(24,[(1,2,4)]),(24,[(1,2,4),(3,0,3)]),(24,[(1,2,4),(3,0,5)]),(22,[(1,2,1)]),(24,[(1,2,4),(3,3,5)]),(24,[(3,2,4),(1,0,3)]),(24,[(3,2,4),(3,0,3)]),(22,[(3,2,1)]),(24,[(1,0,3),(0,5,4)]),(24,[(1,0,3),(2,5,4)]),(22,[(3,3,4),(1,3,1)]),(24,[(1,0,4),(3,3,5)]),(24,[(1,3,4),(3,0,5)]),(24,[(2,3,4),(1,5,0)]),(24,[(3,1,0)]),(31,[]),(24,[(1,1,4)]),(22,[]),(24,[]),(26,[]),(24,[(1,0,4)]),(24,[(1,3,4)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[5,6,7,13,14,15,18,19,21,23,26,27,29,31,33,36,37,38,39,40,41,44,45,46,47,48,49,50,51,53,55,60,61,62,63],[0,1,2,3,4,8,9,10,11,12,16,17,20,22,24,25,28,30,32,34,35,42,43,52,54,56,57,58,59])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[32,64,128,8192,16384,32768,262144,524288,2097152,8388608,67108864,134217728,536870912,2147483648,8589934592,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,0x8000000000000,9007199254740992,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,256,512,1024,2048,4096,65536,131072,1048576,4194304,16777216,33554432,268435456,1073741824,4294967296,17179869184,34359738368,4398046511104,8796093022208,4503599627370496,0x40000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 189 189 536870911 35 29 536870912 (oL [0x400000020000001,72057594172145664,0x40000002000000,4503599635759104,0x4000000200000,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,0x800000040000002,0x200000010000000,67108864]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[0,1,7,20,4,14,2,3,10,11,44,25,88,38,6,12],[5,9,63,33,15,58,118,37,39,22,16,31,35,67,40,47],[23,115,69,24,114,127,19,124,116,21,51,34,93,28,29,53],[90,85,137,48,77,32,45,155,42,152,184,186,185,117,156,73],[136,18,54,163,182,60,89,150,153,154,159,27,46,144,17,71],[192,36,26,30,83,158,189,194,195,49,132,141,13,190,193,201],[86,146,147,164,191,196,199,64,203,206,197,198,200,207,210,75],[246,247,256,95,323,327,356,360,170,174,202,204,208,209,212,213],[214,215,221,227,239,241,242,87,251,252,284,300,110,312,344,120],[361,125,52,205,211,217,218,219,220,223,225,228,234,84,240,244],[255,259,260,261,268,273,274,286,287,293,297,321,334,335,341,342],[354,355,357,363,372,373,130,149,160,161,165,171,222,224,226,229],[230,232,233,235,238,243,245,248,249,250,253,254,257,91,258,263],[264,265,266,267,271,272,282,285,289,290,291,296,298,299,306,310],[311,314,315,316,320,332,333,343,347,348,353,359,362,364,365,366],[367,368,371,374,375,129,133,379,162,434,167,517,530,66,216,79],[82,236,237,262,270,275,276,277,278,279,281]]
def stop_d_6:List (List Nat):=[[ya,y0,y8,y6,y4,yb],[yz,ya,y0,y8,y3,y5],[yz,y12,y0,y8,y3,y5],[yA,ya,y0,y3,y4,yd,y5],[y43,yP,y0,y3,y4,yd,y5],[yA,yP,y0,y3,y4,yd,y5],[yA,y2t,y0,y3,y4,yd,y5],[yA,y0w,y0,y3,y4,yd,y5],[ya,y0,y3,y4,y00,y5],[y0c,y0w,y0,y3,y4,y00,y5],[y0w,y0,y3,y4,y00,y5],[y2,y0,yv,y44,y4,y5],[yc,y0w,y0,y4,yj,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_6:LN true stop_T 6 stop_d_6:=lSF (nl:=0) (nx:=[]) (dH stop_P 51 81 [0xe1110011010110e01e0617114e07b5b324e2fd008b6fd008b61b61fd008fd0081e08e11e588180e1]) stop_cfg (LN0 true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6:=t16 stop_d_6
theorem stop_n_6:13=stop_d_6.length:=rfl
def stop_d_7_0:List (List Nat):=[[y9,ym,y0,y3,y4,yj,y5],[y0H,y2,ym,y0,y3,y4,y5],[y0c,y1,ym,y0,y3,y4,y5],[y1,y0,ye,y6,y4,yd,yb],[y1,y0,ye,y6,y4,yj,y5],[yc,y1,y0,ye,y4,yj,y5],[y1,y03,y0,y6,y4,yb],[yz,y1,y03,y0,y3,y5],[y45,y1,y2,y0,y3,y4,y5],[y0I,y9,y2,y0,y6,y4,y5],[y9,y2,y0,y6,y4,yf,yb],[y9,y2,y0,y3,yL,yf,y5],[y9,y2,y0,y3,y4,y0x,yb],[y9,y2,y0,y3,y4,y1C,y5],[yl,y9,y2,y0,y6,y4,yf],[y9,y0,y3,y4,yf,yj,y5],[y9,y2,y0,y3,y4,y2u,y5],[y9,y0n,y0,y3,y4,yd,y5],[y1,y1D,y0,y3,y4,y5,yb],[yc,y1,y1D,y2,y0,y4,y5],[y1,y2v,y0,y3,y4,yd,y5],[y9,y1,y0,y6,y4,yd,yb],[y9,y2,y0,y3,yL,y2w,y5],[y9,y1,y0,y6,y4,yj,y5],[y0H,y1,y2,y0,y6,y4,y5],[yc,y9,y1,y0,y4,yj,y5],[yc,y0H,y1,y2,y0,y4,y5],[y9,y0,y3,y4,y0d,yj,y5],[y0e,y9,y0,y3,y4,y0d,y5],[y9,y0,y3,y4,yj,y1E,y5],[yU,y0H,y2,y0,y3,y4,y5],[y1,y2,y0,y0o,y3,yf,y5],[y7,y1,y2,y0,y6,yf,yb],[y7,y1,y2,y0,y3,y1C,y5],[y46,y1,y2,y0,y3,y4,y5],[yW,yA,y1,y2,y3,y4,y5],[yW,y1,y2,y0,y6,y4,yb],[yW,y1,y2,y0,y3,yL,y5],[y7,yl,y1,y2,y0,y6,yf],[yW,yl,y1,y2,y0,y6,y4],[yW,y1,y0,y3,y4,yj,y5],[yW,y1,y2,y13,y3,y4,y5],[y47,y1,y2,y0,y3,y4,y5],[y2x,y1,y0,y3,y4,y5,yb],[yA,y1,y09,y0,y3,y4,y5],[y1,y09,y0,y6,y4,yb],[yx,y1,y2,y0,y0o,y3,y5],[y2y,y1,y0,y3,y4,yd,y5],[yw,y1,y0n,y0,y3,y4,y5],[y1,y2,y48,y0,y3,y4,y5],[ya,y0,y8,y3,y4,yd,y5],[yP,y0,y8,y3,y4,yd,y5],[y7,ya,y0,y8,y3,y4,y5,yb],[ya,y0,y8,y3,y4,y5,yb],[y1,y0,y0o,y8,y3,y4,y5],[y7,y1,y0,y8,y6,y4,yb],[yz,y7,y1,y0,y8,y3,y5],[y1,y0,y6,y4,y0p,yb],[y01,y1,y0,y6,y4,yb],[y2z,y1,y0,y3,y4,yb],[yz,y1,y0,y8,y3,yg],[yz,y1,y0,y0J,y8,y3,y5],[ya,yC,y0,y8,y3,y4,y5],[ya,y2,y0,yD,y8,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=13) (nx:=stop_x_6) (dH stop_P 1617 102 [0x4900220e04904e094b44747b41414e194e1006e11100116e2f216646440e0110e0104002900b5b500b5b505b5e3b9b5e20b9b5004400440b544b5b6b9b9b5b6,0xb6b5e78b5e008b5004400440b5b584b545b58e0b5b59b5b6b5b6b588b58b5e604400440b544b5b591e7bf1ee01b34b34e0b64b641ef00b644b61bf1e864641e1,0x62621e221ef40b34b341ef400e11e10e41010e41010010100b34e0b34f1341144b3b3f06b3004e1f0641e1f061011001100114e21e344f06f061e80110047e01,0xe277cb1e97e01e261771e47e11e1431e7b34e0b3b3f06b304b3004b3004b34e0b344b344f06112207cb007cb007cb77ce77cb447747744747b3b34b347e14744,0xb3434e066776e64646e0864466460e170e1b50b50e1b50b50e0b50e0be80be0e130310e84010e2108b50b5b54b50e3b5b5b3b3b5e10bfb5004400b54b64b500b,0x544b5e2bfb54e1b5e1b6bfbfb5b3b3b5e1110110011004e11e244cb1e3b5e108b5004400440b544b5e28b54e1b5b58e0b5b5b3b5b6b5b61e0c513104401e1088,0x110011041e08141e1b68e01b588b5b588b5e204400440b544b5e24e1b5e0b388081881e1c513104401e101101e0041e041e022880e0480e14e1844844774e2,0x74e5b3b38b30e04b3004e1b3448447e1220e04ce004ce004ce44ce44ce4e2774b44e071176e0c561668676716616368116e0118c5c51e1001e9610e0110e0101,0x1e00e11001e00e01e1c81e02b071e4001e2c80e011044041033001101001e0221e361c811441e46221e0c80e0110440410c8f17001101e5c81e0b6e0141e0f1,0x71e1f100e0110440710f10f10001101e52241e00e01b6040110e0b3b30e311004b3b341d20e0b310440440f17f1700410113b6b3b6b6b3f17b6b6f1744b5ce0e,0x2b5770cece00770044084482e0ce775522f1010610e11e361e1c80e0b31044044033006608006b3b34422550e040e0b50b5660e1b50b50e0b5006600440e1b5,0xb544b5b344b5b50e1b5e10e7b544b500b60ef00b60e5b544b50e3b60e2b6010e010e011001e0011016b5460e36e3b5b56e1366b56e086e0b56e0b560066b5b50,0x101e004061e3036001101001e06e00e210e060e110440400106e20e260e060e1604404006017b316b360616001e17741e04131101f1b01e0001161f22001e300,0x116b31e30b36110e11f1b001101004b600b390e41010010e2101100b309110e0101e4616b310161f221e1617646d36f1861e10011b5e10b6c0b5b600440b544b,0x6b544b50c0b500440e1b544b500b600c0040b6b6c0b64b6b60b6404b64b64e0b64b64b64b390e1b6b640b64b6b64b64e0b6b3b6b6b30b6dab6b600440b644b60,0x9b3004b6409b344b30e1b6dab60b6404b642424b30e0994090440474e02b322b302200440244209b300440b3244b320e22402202404216611661646402601e56,0x1606100610e2b81004100420042450e21e161e06b3161e36f29161764676f186d31e360660e010e110010e260440440676b306]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y01,y7,ya,y2,y0,y3,y5],[y7,ya,y2,y0,y0q,y3,y4,y5],[ya,y2,y0,y0q,y3,y4,y5],[y14,ya,y2,y0,y3,y4,y5],[ya,y2,y0,y8,y6,y4,y5],[y1,y2,y0,y49,y4,y5],[y1F,y1,y0,y3,y4,yd,y5],[ya,y0,y3,y4,yd,y5,yb],[y7,yA,y1,y0,y3,y4,yd,y5],[y4a,y1,y0,y3,y4,yd,y5],[yP,y0,y3,y4,yd,y5,yb],[yw,yA,y1,y0,y3,y4,yd,y5],[yw,y1,yP,y0,y3,y4,y5,yb],[yw,yP,y0,y3,y4,y5,yb],[yw,y1G,y0,y3,y4,y5,yb],[yw,y1,y0,y6,y4,yb],[y2A,yA,y1,y0,y3,y4,yd,y5],[y0c,yA,y1,y0,y3,y4,yd,y5],[y04,ya,y0,y3,y4,yd,y5],[y05,ya,y2,y0,y3,y4,yd,y5],[yk,ya,y2,y0,y3,y4,yd,y5],[yc,ya,y2,y0,y4,yd,y5],[y04,yP,y0,y3,y4,yd,y5],[yc,yP,y2,y0,y4,yd,y5],[yP,y2,y0,y2B,y3,y4,y5],[yc,yw,yP,y2,y0,y4,y5],[yP,y2,y0,y6,y4,y5],[yc,yw,y1G,y2,y0,y4,y5],[yw,y1,y0,y0y,y3,y4,y5],[yw,y1,y0f,y0,y3,y4,y5],[y4b,y2,y0,y2C,y3,y4,y5],[y1,y0,yJ,y6,y4,yb],[y1F,y1,y2,y0,y6,y4],[yA,y1,y2,y0,y3,y4,y0g],[y1,y0K,y0,y6,y4,yb],[y1,y2,y0,y1H,y4,yb],[ya,yC,y0,y3,y4,y5,yb],[ya,y2,y0,y0o,y3,y4,y5],[yz,y7,ya,y2,y0,y3,y5],[y1,y2D,y2,y0,y3,y4,y5],[y1,ya,y2,y0,y6,y4,yb],[y2D,ya,y2,y0,y3,y4,y5],[yA,ya,y2,y0,y3,y4,y5],[ya,y2,y0,y6,y4,yb],[yz,ya,y2,y0,y3,y5],[y0r,y2,y0,y0o,y3,y4,y5],[yA,y1,yC,y0,y3,y4,y5],[y1,yC,y0,y6,y4,yb],[yA,y2t,y2,y0,y3,y4,y5],[yA,y1,y4c,y0,y3,y4,y5],[yz,y1,y0,y3,yg,yj],[y4d,y1,y2,y0,y3,yL,y5],[y12,y2,y0,y0J,y3,y4,y5],[yz,y12,y2,y0,y0J,y3,y5],[yz,y12,y2,y0,y3,y5],[yz,y1,y0,y4e,y3,y5],[yl,y1,y0,yJ,y6,y4],[y0z,yl,y1,y0,y6,y4],[yl,y1,y2,y0,y1H,y4],[y2E,ya,y2,y0,y3,y4,y5],[yl,y1,ya,y2,y0,y6,y4],[y4f,ya,y2,y0,y3,y4,y5],[yl,ya,y2,y0,y6,y4],[y1,y0,yJ,y6,y4,y2F]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=13) (nx:=stop_x_6) (dH stop_P 1533 109 [0x60660060060e060e06b300b3106066b36460443011411410104b304b3006604e266b3114b30b340066044114e00b344b30e21010e21f1b0e94114040440b39b6,0xb3b6d0b6d00440b64490404040400900904b604b6b390e049409b344b304409844980940494b500b50e1b50e0b50b50e2b50e4b5c14704f150e14040e470e070,0xe170e1f15b5b30b54b50e7b50e47f234704f1c0e14040e470e070e170e1f1cb50b500b5070e0f160bc0e3bc0bc0e0bc0e0b50b50e2b50b5b50b50b5e10e3b50b,0x50e0b50e7b60ecb2b5e10e7b5e10e9b5e10e5b20e2b2f1db54b3b50f2ab54b50e066060e060e044660e060e0400400610400160400440e14041040e4400410e1,0x1040066060e060e044660e060e06040060400440e14044040e4400440e14046e30060e1f1606e30e8f160e0be30be0e1be10e240e240f1600bc0e4b343b30e73,0x4430ef80b344b30e330e2bd80bde00e1be30e2bd0e2108bd0bd0e0b50e36060e060e060e0500c3b5e04e1b5b50044b5b56e11766776c5766c56e1863686e2468,0xc5c51e10eb1e10010e81e10ee10e310e21e20e21001e10e710e21e10e910ef1010e4141e061711412e0941e601da11001101e40e14b3004b64b601e301100110,0x1e10e11da101101101101e501101e1011011040400b60b601b61e00e01e001e204401e3011011c1470e340e144c30e14040e3400116e0060e21616010e46070e,0x3bc001016110e0110e260e2106600bc10c8011041e204401e103300110100122110e31e10e51e10e11e10e51e20e110101e0044014c81033006103006441e1c1,0xc1bcc8c81610140110130016010011c841f15b31e10e114c810e7bc11c800f1b0ecbc0e51e10e3bc0e2bc11660760166107606170e1670166106f180bc11607f,0x220710e21070f18101e10bc10f18bc1e20101e00e21e10010e51010e310e1440e1b5e0b344b5b50e1b5e10e7b544b500b60ef00b60e5b544b50e5b60e2b6c816,0x10140110130016010011c841f1db31e1b5e10440440b5ce00440b500b5e044b5b344b5b5727272720e220e22e10ef4020ed1f100e0110440410f10f10001101e,0x52241e466776e01616636c31e06676611bce0616161e0661e06e0776e1f186fd029611bce06611676716616767617177676716616f186f18611bc17f297717e2,0x1171f181f181e1bcbc11f18bc1e5646462621e221efc0b34b341e8b3411b3410010ec1e10ef6144b64144b64b64b60e0b6c04b6004404b64b64b64b60b640044,0xb6e10b6c0b6b6004400c0900440e0b600c01b341e2b3414b34b3044004101e2b61b60410040104040e1190e04b6109044016e1016610e74004004b34b34b34b,0x310e6b3d2b6b30e914b610e74b3441d2410340061044b34e1b34b30bc04b34b30ebb34d2b30ef211e10eb1e10010e81e10e910e310e21]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y2G,y1,y0,yJ,y6,y4],[y1,y2,y2H,y0,y6,y4],[y4g,y15,y1,y2,y3,y4,y5],[y15,y1,y2,y4h,y3,y4,y5],[yc,y15,y1,y2,y4,y5],[ya,y2,y0,y3,y4,y0g,y5],[y7,y1,y0,y3,y4,y00,y5],[y0c,y1,y0,y3,y4,y00,y5],[y1,y0,y3,yL,y00,y5],[y2I,y1,y0,y3,y00,y5],[yU,y2,y0,yv,y3,y4,y5],[y1,y05,y2,y0,y3,y4,y0h],[y04,ya,yC,y0,y3,y4,y5],[y05,ya,y2,yC,y0,y3,y4,y5],[yk,ya,y2,yC,y0,y3,y4,y5],[yc,ya,y2,yC,y0,y4,y5],[y05,ya,y2,y0,y3,y4,y0h],[yk,ya,y2,y0,y3,y4,y0h],[y1I,ya,y2,y0,y3,y4,y5],[y04,ya,y2,y0,yD,y3,y4,y5],[y05,ya,y2,y0,yD,y3,y4],[y1J,ya,y2,y0,yD,y3,y4],[ya,y2,y0,yD,y0y,y3,y4,y5],[ya,y2,y0,y0y,y3,y4,y5],[ya,y2,y0,yv,y3,y4,y5],[ya,y2,y0,yD,y3,y4,yX],[yk,ya,y2,y0,yD,y3,y4],[yc,ya,y2,y0,yD,y4,y5],[y7,ya,y2,y2J,y0,y3,y4,y5],[y7,ya,y2,y2K,y0,y3,y4,y5],[y7,y4i,y2,y0,y3,y4,y5],[y1K,y7,ya,y2,y0,y3,y5],[y7,ya,y2,y0f,y0,y3,y4,y5],[y7,ya,y2,y0,y3,y0A,y5],[ya,y2,y2J,y0,y3,y4,y5],[y04,ya,y2,y0,y6,y4,y5],[ya,y2,y2K,y0,y3,y4,y5],[y05,ya,y2,y0,y6,y4,y5],[ya,y2,y0f,y0,y3,y4,y5],[yk,ya,y2,y0,y6,y4,y5],[yr,yc,ya,y2,y0,y4,y5],[y1L,y2,y0,yv,y6,y4,y5],[y1,y2,y0,yv,y2L,y6,y4,y5],[yU,y1,y2,y0,yv,y6,y4,y5],[yU,y2,y0,yv,y6,y4,y5],[yU,y2,y0,y6,y4,y5],[yc,y1,y2M,y0,y4,yj,y5],[yc,y0c,y1,y0,y4,yj,y5],[yc,y1L,y2,y0,yv,y4,y5],[yc,yU,y2,y0,yv,y4,y5],[y16,y1,y0,y3,y4,yj,y5],[y0c,y1,y0,y3,y4,y1E,y5],[y4j,y1,y0,y3,y4,yj,y5],[y1,y0w,y0,y3,y4,yj,y5],[y0w,y0,y3,y4,yj,y5],[y0e,y16,y1,y0,y3,y4,y5],[yU,y2,y0,y1M,y3,y4,y5],[y1N,yU,y2,y0,y3,y4,y5],[y4k,y2,y0,yv,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=13) (nx:=stop_x_6) (dH stop_P 1376 51 [0x1b3411b341010e81e10efa11e50e910010ea1e10e710ea1e0dd636dd1205424dd0e033006106e011655116161161604060360016065e03e1133104400440e113,0x31044004105115041004101e10e21040104c1611074f2f0707e010104c304034406016e1b5fd02b2f2f22b52778cece8b5b52442844822b57b575522b5f302f2,0xb22b52448cece8277b5e084782e1b54b54e0552e1900b5e22b52b5442b5442b544b5b5b8b5b8b5442b5442b544b5244224425544554224e57227227b37b37227,0x22422742742b322b32e24422442b39b39b342429b344b3244299449944771e06776e386368116e0118c5c561e600c11e00e060e0660600440600660e24400610,0x400160400440e140410e040e04004010e2104116600c16116116e11e0001e061e1616101701101300160100161e3b34660c16e030e0606c106e3c16e0c16c1c1,0x116e0c106006c114640060e0417170e44070e34001e16e070706e3bc036001600110bcbc1668866116bc6bce00066bc610e0101101616163a0e111c13c1c10,0x404001bc14bcdb0140e22010624bc060686c171e1b344b344833811861bc1688c11361414bc31e06001176e011bcbc14b30106116161e16001e10106b34c1404,0x6441771043001604e0f114400401f13410e541140400b340e64c84c8010b34e1c84e114c810430066040064411044014310330041033113f113113bcbc3e1bc,0xf11c811641e044110110013001601001e0314101401101300140113f11131b3f111e2311f114a00114c104401bc41e0004a004401011c5318f311e3c4b6c4b61,0xb61b6b61e08e11e58e0113c5b61e031e1c5c5b34b34bcc54e18e033811438118c5e1b344b3134183c53381143811814b31b34b34e31bc14c5131814131e1844c,0x583341140ce80e1b5b50040e440b5b50e3b88050e2cef2400b58040e440850e0b50e2b50118e211c531e1d8bdd8bd18f1e1e88c58c5e01e0b34b34e288114381,0x1844b500b50880077004402442ce8e04e18e1550e0b52040b52ce0e1b5b5050e02b5e0ce0e02b5440cece00770044084482e0cee04e15e122002ce2ce0e9244c,0xeb542b50e984480ce0024cece0e9f1644ce0e9ce44f160eaf240ec20558585844700b3088007708442fd0328e0448e1f214b46e177843447176774114e066166,0x71661636816e11146e347446676e0116776e35636b86e2465e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=(stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:187=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y0L,y2,ym,y0,y3,y4,y5],[y9,y2,ym,y0,y6,y4,y5],[y9,y2,ym,y0,y3,yg,y4,y5],[yr,y9,y2,ym,y0,y3,y4,y5],[yx,y2,ym,y0,y6,y4,y5],[y1,ym,y0,y8,y6,y4,y5],[y1,y2,y0,y0Y,y6,y4,y5],[y1,y2,y0,y6,y4,y2N,y5],[y7,y1,y2,ym,y0,y6,y4,y5],[y1,y2,ym,y0M,y0,y3,y4,y5],[y1,ym,y0,y3,y4,yj,y5],[y1,y2,ym,y0,yv,y3,y4,y5],[y1,y0,ye,y3,y4,yd,y5,yb],[y1,y2,y0,ye,y6,y4,yd,y5],[yc,y1,y2,y0,ye,y4,yd,y5],[y1,y2,y0,ye,y3,y4,y0N,y5],[y1,y2,y1O,y0,ye,y3,y4,y5],[yQ,y1,y2,y0,ye,y6,y4,y5],[yc,yQ,y1,y2,y0,ye,y4,y5],[y1,y2,y0,ye,y6,y4,yb],[y1,y2,y0,ye,y3,yg,y4,yb],[y1,y2,y0,ye,y3,yL,y4,y5],[y1,y2,y0,ye,y3,yL,y5],[yz,y1,y2,y0,ye,y3,y5],[yl,y1,y2,y0,ye,y6,y4],[yl,y1,y2,y0,ye,y3,yg,y4],[y1,y2,y0,y6,y4,y2O,y5],[y1,y2,y4l,y0,y3,y4,y5],[y1,y2,y0,ye,y6,yg,y4,y5],[yr,y1,y2,y0,ye,y6,y4,y5],[yc,y1,y2,y0,ye,yg,y4,y5],[yr,yc,y1,y2,y0,ye,y4,y5],[y1,y2,y0,ye,y3,yg,y4,yj,y5],[y1,y2,y0,ye,y3,y4,yj,y5],[y1,y0,ye,y3,yg,y4,yj,y5],[y1,y0,ye,y3,y4,yj,y5],[y0e,y1,y0,ye,y3,yg,y4,y5],[y1,y2,y17,y0,ye,y3,y4,y5],[y1,y03,y0,y3,y4,yd,y5],[y1,y03,y0,y3,y4,y5,yb],[y1,y2,y03,y0,y6,y4,y5],[yc,y1,y2,y03,y0,y4,y5],[y1,y2,y0,y6,y4,y0m,y5],[yc,y1,y2,y0,y4,y0m,y5],[y1,y0L,y2,y0,y3,y4,y5,yb],[yl,y1,y0L,y2,y0,y3,y4,y5],[yc,y1,y0L,y2,y0,y4,y5],[y1,y2,y4m,y0,y3,y4,y5],[y0I,y9,y2,y0,y3,y4,y5],[y9,y2,y0,y3,y4,yf,y5,yb],[yl,y9,y2,y0,y3,y4,yf,y5],[y9,y2,y0,y6,y4,yf,y5],[y9,y2,y0,y3,yg,y4,yf,y5],[y06,y9,y2,y0,y3,y4,yf,y5],[y9,y2,y0,y3,y4,y0x,y5],[y9,y2,y0n,y0,y3,y4,y5],[y9,y2,y0,y3,y4,y2P,y5],[y9,yI,y2,y0,y3,y4,yd,y5],[yQ,y9,yI,y2,y0,y3,y4,y5],[y9,yI,y2,y0,y6,y4,y5],[y1,y1D,y2,y0,y3,y4,y5],[y9,y1,y0,y3,y4,yd,y5,yb],[y9,y1,y2,y0,y6,y4,yd,y5],[yc,y9,y1,y2,y0,y4,yd,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4018 24 [0xea70e290ea30030ec6e10e746460e59064690e630e110491b3901049199b9b919919bf1991041901e549b391b34b34e31914919499391bf4bfe04e034c44491,0x149191914191e1bf44bf9bf94114049004900221419001149744f1b7494e594b4464344b464747b4441419bf44344116e0116166f22661967676676e07616616,0x36bf1164066006e076600116676e3f166e17464461610ec5b90e290ec50050ee54540e85004e10e350e054450e350e1b699191e09119411b691331b8b91541b6,0x51e25145511459c441e15455b84e0545441e149b95131b914151e19494e311454455354114141b6191e09b6991b9b91b9b9141b61e2491e19494e31b614b6535,0x1b91b914151e150455b94040454540481e14854455b9541140440b633b633033b6b80e0440e2b64450450340e545504b604b6033004405145415354450e34500,0x5b85354550404484141480033001c40e5450e15c4040e41080010e0990e050e1150e015310e551150010e150010e3110e0110e010e110e1602b40b40e01e10e5,0x1e101010e41011001010e02e2f1b0220e0440e0104410024422b4422b44200422b40e02042422b40e020b4424120048424b4420cece0044004240f2984480e65,0x4085020e02040404041716e2162616636611660406166166b466266b466286f216e28116e3803600160611055b5e90bdb5007700770b544b5b544b5b9b5f15b5,0xe12e0b52b5e02b5e02b5cfb5e1b69b69e0b9b91313f57b90404b9b99b99d0b9d0b6b5f15b5b6e01d01f570b9b900440100345141300b844b8b9b98b98b9b9be9,0x98118bee38be8beb9b9be9be9e01313bebe04049d89bde0b5b5bebe1be1be0440101345141303b844be9981182829891616040499128cf1b522b5b52e01c3180,0x88007701006451416008448e41616e216162829791216040499221c3817114657674118e211b42e1088007708448e1d41331d0b91f07f071010f1333030f1311,0x8b9b98998118b69b69e0b9b904049d09b9b6e10b9b900440b844b8b9e0bd8bd8bdb8bdb8bdb9b91331bdbe1fd037bd1011bd33035bd11998118c19c19e004049,0xbd9d8c1c10440b844b81edb91ef0001b610119b69b6e0f15b6b9b61b91ee01b91e00101b61e001e5b9b6b6b91b91ec04012e0b4b42e21e00fd03810041007101,0xe1b9b91e1fd0391e061ba1eb04012e0cf62e4b421e70c1101001421e1001001721e1001e18223fd03b22bd1ef9101210119292e0f0a2b421ef2001bd1e001012,0x1e001e5fd03b22bd1e9ba1e062621e4ba17116f186ba1e2ba1efd02171192921ef00bd1e0d31ecb6b61e29b611b699b6b619b68b9b6b98b6e11b61b61b691b61,0x919918b91b981b61b61b69110b6b6901b68b6b99b9b6e21b6b61b9181b61fd03d10b9b91b98010b6b61b6d208b6b6b911424228b4622662e192904042e082e10,0x88004400770881e041b6131e031331d03141b6b6351e24515454e3045404541b614b6131314155351e154455045405fd03e5351e04114458b71e051b2481e401,0xef7021e42842424424241e401e401e0310101e07101e201eb24421ed81e204018d48f2398b9899181e308101001451e10e04101181e0518e41e081e1818131e1,0x8d4891e48134181e08e11181e4810401991b61e1081004101e18e0181e18818e41e804018bd8f1c98d8899181e4011451e10804101e381e18e218131e18bd891,0xe48134181e28118818e01e5491991e041a1e181e004048b42b4b4220440041091916b52b52e19291616b52b4b50b504220b404b5282b42e3b42e08b5b52e0121,0xc30bdbd0077010064214160084488223d4bd12161628116282cf8cfb58b5822b5cfb580880b500ce45b54580e044004408448e4b5b58b4b422f2cb42b5b52e0b,0x52cfb52b5cfb5cfcfb58b58b52b52b52b52b5e222b5ceb58b52b5cfb52b5cfb5e20cebdb5bd80b5022b52ce0b5022b52ce0b58b55b55b58822ce822ce8f23b5b,0x58f1c2f0a2b52b48b5b528b5b520b40b4b48b48cf99b48e19898e4fd041980880800fd03245fd0414580e07708448e5988d48e016162e0979662d40404262682,0x12c317114627674118232e0121128112e00bdbd007708448d4bd227646e22626e4266226466427062424420662404203661404424546be6bf6e2166166469266,0x2266255445562246464614161ef01b34b34e02424121e42131ef5024421bf1f1d1e921e721f2a1e1451b39104511b391e2bfbf1bfbf141b61e64b311b345b394,0xe0549441b61f1d114b61149b3011b3045b394040454940481e148191914191e154459bf941141331b3454b39b384548b39199154459bf91451b39114511b391e,0x24151e64b31144549441e141149b391149454945481e14814191e14114141b61e23fc21d0cb1451b63104511b631e24919494e3045404541b614b61fc21cb114,0x115114511501e154545fc25045405fc25351e04114481e14813319449133154455845485353514191e245153114511531e24914e294549454114114115114511,0x531e44114481e148010bc10e110e01e10e020e0901010e41010e1110e11f2f10e310101e20e110e3130e51ba0016610e0b3094020e01019210e820bc10e120e5,0x7010e4108010e010e19001331083e0803033013310330e213e111a030331c201e103e01a031e10905050901350311011081101a809010e21090131101e1010a1,0xefb021e4b34b34e024241ec01e0310101e07101e201eb24421e77e137e537e237e2177c57e5b322b33b3f06707e00b344b37ef00b33b3f067e1b344b37e1f06f,0x3044337e11e101100117bc1e37e21e071e371e17c8f061f2b11f061fd04411313117171f311161771f241171f3f116171e0b341e1b3414b34b3766747c56767e,0x1b3b307b3007b37bc7e01717b377b377d2f064f2d44117e04c577141b313313fd04413f0610431cb30104313e0a1e24b31b34b34e4344f3041f2b14f2d131f06,0x1431cb3134313e01e1f0644cbf064343fd0443e01e041144c5114322141cb07cb007cb00774f407e7141cb7cb77c77f0644cb7cb441e266116116471e27171e3,0xcb311f06fd0441717c71e101100110077171e277cb1e361e1417188131817131431831e247174747e24f5874c571f2414c5131817131431831e187738434838c,0x511834771e041717e21efa091e4b394b34344f2e4941ed31e271ef1034431ef517e26671e271ef4076671e33131e471ea6656e31616646e04f2e6e3be6e11616,0x6716266b36e096b5b51616e08663996681161991671e07676619918338b3b381189554922944944f169e0f16f167722b36b369e11e1b21eac51ef1091ea31e23,0x1e5b39b38b39b391e291eb8c58c5131e20e0303010e66e10e726260e870e010ef1010e080ebf320e869690e6f410e1b5e10bdb5007700b5727b50f32b544b5e0,0x424b5b5f42b5e1bdb57e1b5e5bfb5f33b5e1b3b32b52b5e02b5e02b5cfb5b5779b909454900b6b60bf900440100945141900944944b69b69bfbf44134314139e,0x1bf9b39b3cb9cbb6b5f33b5b61919bfbf8bf8bfbf9b3b381189bebe9bee098be8bebf99be0945490b299044010194514190f4194494499be944134314139e1b3,0x9b3bd9bdb5b51919b3b38118]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[y9,y1,y2,y0,y3,y4,y0N,y5],[y9,y1,y2,y1O,y0,y3,y4,y5],[yQ,y9,y1,y2,y0,y6,y4,y5],[yc,yQ,y9,y1,y2,y0,y4,y5],[y1,y2v,y2,y0,y3,y4,y5],[y9,y1,y2,y0,y6,y4,yb],[y9,y1,y2,y0,y3,yg,y4,yb],[y9,y1,y2,y0,y3,yL,y4,y5],[y9,y1,y2,y0,y3,yL,y5],[yz,y9,y1,y2,y0,y3,y5],[yl,y9,y1,y2,y0,y6,y4],[yl,y9,y1,y2,y0,y3,yg,y4],[y9,y1,y2,y0,y6,yg,y4,y5],[yr,y9,y1,y2,y0,y6,y4,y5],[yc,y9,y1,y2,y0,yg,y4,y5],[yr,yc,y9,y1,y2,y0,y4,y5],[y1,y2,y0,y3,y4,y4n,y5],[y9,y2,y0,y3,yg,y4,y0d,y5],[y9,y1,y2,y0,y3,yg,y4,yj,y5],[y9,y1,y2,y0,y3,y4,yj,y5],[y9,y1,y0,y3,yg,y4,yj,y5],[y9,y1,y0,y3,y4,yj,y5],[y0e,y9,y1,y0,y3,yg,y4,y5],[y1,y4o,y2,y0,y3,y4,y5],[y4p,y1,y2,y0,y3,y4,y5],[y0H,y1,y2,y0,y3,y4,y5],[y9,y1,y2,y17,y0,y3,y4,y5],[y1,y2,y0,y4q,y3,y4,y5],[y4r,y1,y2,y0,y3,y4,y5],[y0I,y1,y2,y0,y6,y4,y5],[yc,y0I,y1,y2,y0,y4,y5],[y7,y1,y2,y0,y3,yf,y5,yb],[yW,y1,y2,y0,y3,y4,y5,yb],[yA,y1,y2,y0,y3,y4,yf,y5],[y1,y2,y0,y6,y4,yf,yb],[y1,y2,y0,y3,yL,yf,y5],[y1,y2,y0,y3,y4,y0x,yb],[y1,y2,y0,y3,y4,y1C,y5],[y7,yl,y1,y2,y0,y3,yf,y5],[yW,yl,y1,y2,y0,y3,y4,y5],[yl,y1,y2,y0,y6,y4,yf],[y1,y2,y0,y6,yf,yh,y5],[y1,y2,y0,yD,y3,y4,yf,y5],[y7,y1,y2,y0,y3,y4,y0x,y5],[y7,y1,y2,yC,y0,y3,yf,y5],[y7,y1,y2,y0,y3,yf,y5,y0h],[y7,y1,y2,y0,yD,y3,yf,y5],[y7,y1,y2,y0,y6,yf,y5],[yW,y1,y2,y0,y6,y4,y5],[yW,y1,y2,y0,y3,yg,y4,y5],[y06,yW,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y4s,y5],[y1,y2,y4t,y0,y3,y4,y5],[yk,y1,y2,y0,y6,y4,yf,y5],[y1,y0,y3,y4,yf,yj,y5],[y1,y2,y0,y13,y3,y4,yf,y5],[y1,y2,y0,y3,y4,y2u,y5],[y1,y2,y0,y3,y4,y4u,y5],[y1,y09,y0,y8,y3,y4,y5],[y1,y09,y0,y3,y4,y5,yb],[y2x,y1,y2,y0,y3,y4,y5],[y1,y2,y09,y0,y6,y4,y5],[yc,y1,y2,y09,y0,y4,y5],[y1,y2,y0,y2Q,y6,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4779 14 [0x98044022088007701009451418008448442928e0771643141688b3b3128cf1b522b5b521918e41616e29807701719751717e0220880077084487717161677292,0x8e0778817167e1197178787117728877010f139fd04609091e0f1333cbf1311cb919918bfbf8b3b381189b90440b6b60bf900440944944b69b69bfbf4499b3cb,0xb39b6b6bfe098bd8bd9bdb89f16f16bf9011bd9f1409591e0bd3e0bd11bd91991b3b381189bd044099044094494499c194499b3bdb391e791ef4001e02101e60,0x1e0310101e07101e201e3b32b32b32f42b3921edfd04822c81eb011b6f1d1e10b91e101bf1e00101b61e001e791e9bf1e2f2b1ecb3b6b3b6b3b6f33b39b6191e,0xabfb6b6bf1bf1e601421100110fd03810041007101e141e2f0414171e272799b32b3221bfbf1e171e061ba110410110cb101001421e1001001721e1001e141e2,0xcb1e0431e37f311e3722cf622b322b32921e5822cbcb22cb1ed0121e001e101bd1e0010121e001e791e9fd04a1e2f591eab32b32b32f34b3921edcb22cb1eaba,0x171e37167671e16f186ba1e2ba1e42f2a1e17b01e3bd1e0d31e791e9fd04c1ec72721ef10b6b39b3b61919b3b691e2b3b31b6b39b6bfb3b6b3b6b319b910b3b6,0x1b6b301b6b6109bf198010b6b61b6901b6919b31b6191b6918bf1bf81b6f2d1c4b61b3b31b3b6bfb39b6b3b6b3b619181b6198b6b6bf42424411b38967b366b3,0x9204402208800440077044292282447e0278b3b3881e104101108101001451e10e04101e141e281e0431e141e0b398f43b3898b3b3181e18e41e081e181e081f,0x444181e44131b398b31e18e11181e0041011081004101e051e0841e28141e0b3b31b6118e0181e188118e51e004101e0011451e10804101e141e4431e141e0b3,0x98f45b3898b3b3181e381e18e21e081f464181e44131b398b31e381188118e11e14191e041a1e141e241e0b3b381e14191e28f041c78141510451153151e0514,0x918494e3042404241141c7181415114511801e1844580454053851185404710114114481e1478e11004180e248004e2fc344f5a4e414184484844848441e2667,0x16116470440044004104e21892992271b31692b500242b542900220bd9007701002421419008448b524f1bb54cf22922bd2771643141629b529b58292b322b32,0x92e08b5b521219822399121616b38116cf8220880b500cf45b54580e0440044084482cf28e0b584fc3b54cf84e188b5cfb58e4b5b589922cb92b5b52e0b5cfcf,0xb522b50cebdb5bd80b5022b52cb0b5022b52cf0b58b55b55b58b52b5cfb52cfb58f04b5cf8b52f40b5cf2b52f5bb5cf2b5c5b5e0c5b5ceb58b52b5cbb52b5cfb,0x5e1822cb822ce8f43b5b58f452f342b5298b5b528b5b520909989898cfb3b39898e00880b300945b34980e07708448898e34f5a84b487788b39b38e4b3b37e0b,0x3b371e791ea71e501e02101e601e0310101e07101e201e3727276671edba66ba1e801e40121e001e201e00131e0010171e001efe0b39b39b39b391edcbe11e87,0x1636f5c331160226270116b0671160db3638010116760681e18016f221ba611d91ba116f041ba61671761c51e0c512717272766771121db1816161e1866db8f4,0x4118f46811692027277071712721717e0220bd900770844877171616772922bd2772966277676721271727277171177112997e042472b322b3b314241b302e27,0x72244274747042237024174747727277474b31427170b39b39b372729b344b3b3042b3940407e01404841414227729944994747412e03402214227e040234220,0x407e014042414148742472e332e277224427474747477272774743e1277254452772554455474741b630e1455415fd0464551005b8450e145410048414148045,0x403b6c43b63f3003b8b6b80e04400b644504040e3505004b604b60b830044054450e15350404485358453e1545453e2544553541534551455415345514545414,0x948414148545453e455445e04455454e05454e2544554454e11c81e02b071e001a1061f5d11001e3010121e401f470101a103132121f8111613001c81bc01104,0x40710c8c8001101e1c81f5e1e36131e72271e02171e031e1f82c81f5f11c81fd04e113132121f831161b01e231e02014011013010a1167012f5e1e1671e201e0,0x21e22124122b32b321e52f8211c822c81e504101b61e0f2b0b6fc41b60010110e21e104b60c410e3b60b60e04b6004b64b6b60fc41004b610f47114b611b6f5f,0x1e10e34b600b6fc4b6fc4b61e00b6104b64b61e14b60410121e0f310210014110e11e104010e32020e072007201040c11004210a1172112f831e10e372002bd0,0x510551e001074b41e1721417121e0f241212171214121121121427b4174747727277047044221c818171214181e1277280440822112240710142171772b07e01,0x417121e0f3f1212117112114211201e247174747727277042704271141c81c817212f811142112f5e1e1277220424023551155402b477101e04117481e007706,0x61d2212771e0661e1d2210320266200b3b30e0101e005f48052e0426b39d2b396421d22bc0b310440770d2d20071081181661e1d221232f17266277b322b371,0x7177f175f6055224b64b64b6b64b64b60b634b6004404b64b64b64b60440b6e2f2d0b6fd050b6b600b604b60e340400b60c40e44b6004b60fd050d2004b640f4,0x8b694b64b6b6f600e34b600b6fd0504b6b6141b6131e031331d03b635115411b651e24515454e71b614b613131154115e0351e154545fd0515445535455c441e,0x1411441146616161010e14065606051616e01616e0086001166031e366766b20e0608e0110101688161b2613e1c1187447e08338110806450101e08615168833,0x53101066550202e017171513050355065b00116116e00e0620e46060610660e160062006010e26010106e005161e061e0010161e0001e101021e701a10313616,0x1160016618a6e01e101016616160e0206161611660360116600adb66013301a1c40e15e00e11e0010a0510131e030331a0e11e105010e250501f4705f4803101,0x151131e105303a3e05115113e0a30131305e1305e0303e0fd04e3030551e00381e1381513131311331331fd04e315131e2531f175f175e31f5f15f6013131551,0x531e1f1755f103e051151f100e0c110440770f10f100f10006451e10e07108118c1e0c71616725f8475b0255221545145f1077f1755355116e01160101630101,0xc181e22171e0f851e03113311f17fd04e151e0f100e0110440710f10f10001101e6271e2611415131e031313154155115b4451150511511314515454e3042404,0x241141313145153114511581e1544550454053551155404710114114481e1471e801ef10012101e3b39b38b39b391ea0131e0010171e001ef4085831ea31e0d0,0x14011018001401881e1481e481e151511b35b351881e88e21e181e28182e2f400220020720e344024420cece007270a2cf72722f84044084480e372002bd0e2,0x54085722020e020707007242004872457204071e121e131010e140105050e0110a1e35f8511031001671101e1671e1881e1050dd1e77244272e2f582e2772214,0x2412024427427b4474747727274227847428c8c8827722142412fd0e78448277220424023854485402b477407724747484170771415131e0318181415115b445,0x1153511511314518454e304240424114131814158e0181e08844580454053851185404710114114481e147042402e34242202200440244200140041002340041,0xe320200410140e1330044054450420e044004424540e25405504040440b5e102b500440b544b5b5424b520420f8640e32020e08400420023400420c8b500440,0xb544b5b5424b5f870e35f6140055024022004004002400420e4330e11b40e720ef1010e080030e023230e525230edf860e835530e630e350e350100b63b630e7,0xb64450e250ef005f610e450e010ef1010e080e554450e350e13e104540308454803e20440e24540301454103e204405445055045034050e05045054014503410,0x5050901084101480440544504040b61011311311b6511b630331d000b6101e10b60100b6500b650e61b60b6b60e1310e0b61001e100b6d0330e1b651100381e1,0xb680e13e0010b6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y1,y2,y4v,y0,y3,y4,y5],[y1,y2,y0,y4w,y3,y4,y5],[yx,y1,y2,y0,y0q,y3,y4,y5],[yx,y1,y2,y0,y8,y6,y4,y5],[y7,yx,y1,y2,y0,y3,y5,yb],[yA,yx,y1,y2,y0,y3,y4,y5],[yx,y1,y2,y0,y6,y4,yb],[y7,yl,yx,y1,y2,y0,y3,y5],[yl,yx,y1,y2,y0,y6,y4],[yx,y1,y2,y0,y6,yh,y5],[yk,yx,y1,y2,y0,y6,y4,y5],[y1,y2,y0,y3,y4,y4x,y5],[y7,y1,y2,y0,y2R,y3,y4,y5],[y1,y2,y0,y2R,y3,y4,y5],[y1,y2,y0,y3,y4,y4y,y5],[y1,y2,y0,y4z,y3,y4,y5],[y1,y0n,y0,y8,y3,y4,y5],[y1,y0n,y0,y3,y4,yd,y5],[y2y,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0n,y0,y3,y4,y5],[y4A,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y4B,y3,y4,y5],[yI,y1,y2,y0,y0i,y3,y4,y5],[yw,yI,y1,y2,y0,y3,y4,y5],[yI,y1,y2,y0,y0O,y3,y4,y5],[yI,y1,y2,y0,y6,y4,yh,y5],[y7,y4C,y1,y2,y0,y3,y4,y5],[y7,yI,y1,y2,y0,y6,y4,y5],[yK,y1,y2,y0,y6,y4,y5],[yK,y1,y2,y0,y3,yg,y4,y5],[y7,y1,y0,y8,y3,y4,yd,y5],[y1,y18,y8,y3,y4,yd,y5],[yw,y1,y0,y8,y3,y4,yd,y5],[yw,y1,y8,y3,y4,yd,y5],[y1,y0,y0i,y8,y3,yd,y5],[y01,y1,y0,y8,y3,yd,y5],[y1,y0,y8,y6,y4,yd,y5],[yc,y1,y0,y8,y4,yd,y5],[y7,y1,y0,y8,y3,y4,y5,yb],[y1,y0,y3,y4,y0p,y5,yb],[y01,y1,y0,y3,y4,y5,yb],[y1,y0,y0q,y8,y3,y4,yb],[y1,y0,y8,y6,y4,yb],[y1,y0,y8,y3,yg,y4,yb],[yz,y1,y0,y8,y3,y4,y5],[yz,y1,y0,y8,y3,y5],[y0z,y1,y0,y8,y3,y4,y5],[y1,y2,y0,y0i,y3,yh,y5],[y7,ya,y2,y0,y8,y3,y4,y5],[ya,y2,y0,y8,y3,y4,y5],[y7,y1,yC,y0,y8,y3,y4,y5],[y1,yC,y0,y8,y3,y4,y5],[y7,y1,y2,y0,yD,y8,y3,y4,y5],[y01,y7,y1,y2,y0,y3,y5],[y7,y1,y2,y0,y0q,y3,y4,y5],[y14,y7,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,y8,y6,y4,y5],[yc,y7,y1,y2,y0,y8,y4,y5],[y1,y0f,y0,y8,y3,y4,y5],[y1,y2,y0,y0i,y3,y0p,y5],[yc,y1,y2,y0,y0i,y4,y5],[yr,y1,y2,y0,y0i,y3,y5],[y1,y2,y0,y6,y4,y0p,y5],[yc,y1,y2,y0,y4,y0p,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4617 52 [0x440214241272e10220044024424220420fc540e3202008404221422f19410042230e02041427b00048410e2c8c80044084480e25408500400412121e3bab433,0x113e11818121211311312f211f21022f2102282f212e28112e113181213181e08803e180101127c30881e18082238b71183811244b344b312f6210b302420402,0xb3282821181124416451426141402e0011211210102f6258088006602288040e050e090b6010e1450e1b390e410b6b605001b61b60e110e11010e21b60e1b60e,0x6811b6050010e210e010e31f88010e210e31ba001e20e1101e20e110e313001001e1221001e1012011013010011620100121b322f8722b3912121e1c82c821e3,0x21e121121221e300b60e2f610e2b90e0b60e010eb10e0b60e31e10e8101e100b60ecb60e3b60e01e10e3b60e2b60e320e21020e11661101d2210e420e010e010,0xe3d20e0b60b600b6e10b60b6e10e9b60e8b60e0b60eeb6e10e8b60ef30b60e4b6550e21b601100d00301e0010b60b651501e10331d0011b611b61e10b6010e2b,0x60b601b60b6b60310e11e10b60d03e0511b61001e1b681001e101b6011018001b601151b355b31e18e11e48185181151e2881e4811816161e268186168168116,0x81168181e08149184844664406260424114181816161165116011511886688068608e11188606710114116481e167166366189656e01e08636118116060606e0,0x366b26020616161616e0036001600110b2316161e38b46810688168186168168181e081991608280628e19665811811631167181816161131186088688010116,0x760681e1808668e0118e011606101e10610065103116511631e104010e762004201040310e0610e21e10e3650053051085006700110106481e16716161e3bab4,0x631063e016161631631e22716022706272727667711267713181671761e16033638010116760681e18086638b2118381161ef1021ef40231ea21e621e9284242,0x4424241e324421e7b5646626e0f2eb56b56e42662b5646642b5fc662424420662404203662404424046be6be6e3266fc7646b526622866225544556224646486,0x462101e5b4101e02101e101e0310101e07101e201efc021e09292e0fc62d421ed32231e83131e12642462b40101e001061f894183381e50101e261e032661e30,0x130100116b001001141e201e5b4101e02101e101e0310101e07101e201efc0727276671e771e436631e701101e9011001e001e20101001200110e61010e1110e,0x11001e10013110e11711001e50e2110110101440440b399b360014164210e0b8b80077022b3b31616242421216612662121929e08292e081129e02060611010,0x6681663661e062166863616618116e0062fc766006e10be600660626e2926b5b56e1b8be9902209c3b896b881716771f1910b8b80077022991f191616f193292,0x92216126622f19f19d6b88338b41198118b8b81101401e1013001401581e1481e431e6531e195951b61e0515115dd858dd31e461816131e1f256f2566136361e,0x301e10e01201e2001133001601001e561e30101e001031813131e19559518f25f2581e501501e1013001501e131e5b2151e1f25f2531b695b30b391e0011b39b,0x3011b30b6bfb39b60b30b65b39b60b381e1b381b6919b31191911bfbf1bfbf1b6515b6191e091b3b31b3b6b3b6b3b6b3b6b31b61b3b619191b6191e1bfb6b6bf,0x9bf9911b64404101001029060024264920e077081124492b8216451426772972e07992b3b3221919bf55399116e0116006f490062060e060e060e5906066060e,0x260e010e160e11025050010e226460e926460070ef5020e2104e10ea50ea6f630062060e060ea10606e30ec60264650060e16025050060e920ec26460e720e02,0x6460e520e2204e10ea50e620e0b322b30440b344b30220044024420440e29b30e04400b344b34220e2220404042b390e04400494e020e29409904046e5422622,0x622626e0264646e1b36462626e226467e06969626e02646b3b34b3442664244249426629944994646b6f57b69b644b60b8b8b6b800440045403b64450e1b8900,0x4400104410094490459b800904490e090a4410044545400500b800500b85b850990404041014bee19bebe994549b8544554545b85b859bebe994495445545453,0x54459b259445915441559449495449454953441454454544994e314141f4a1f4b1e141b324249b39b9c8c8b91e861f8a1e100141e3b32b32921e02131101f640,0x1e0001161f8b00b5e22b52b5772b5772b544b5b544b5b5b8b5c0b57722b22b544b5b544b5277227725c05f35445e022442272242742742747242874272422b77,0x42727e12727b3972b372272272272427428b7724742b322b32e277224422442b39b39b372729b344b3b344b327729da9f36449e0224422429742724274727e01,0xe241b3141b3121214121e241b3b39219191412121e021e0b394b345424e02492b34b34e3211422442e011224211421e2b61b61f4cf4c1f4cb91b61b61e19b9b9,0x1f4c1b91b61f641b11e0b19b69b6e0f35b6f36b6b6b111b6b7b9b6b6f4cb8f4cb1b6b111b6b11e24120210041004101e10e1b81004100410121e020420024242,0x5f8c0024242204211420b90050e32102201145202120422f8d162621e0661162464262621e06121b111421e26161616116211621e17e01bd1d31162116f8b1e1,0x24244262624241142d362622bd551155425f8d1e0216212211f8e212e2bd2d321b115f8d1e22121bd1d31e19b0b01bd1d31e192929112d3b111b8b1472427417,0x7477141774772b44747e027174714172e2442e377224427e09b89c0277294492424427e0274454e02277255445547470440b322b304240202202772244204040,0x2020e372072040401471009b30e1b344b30e1422040407020940994974720220e0f4d0e0f0b070e1770e1b3f0b0e440f4e60363630e160600f4a0e2b30e6b30,0xf8f0f90bcbcc303043403b373b3b337743b3303300770344300300434330e3f490f0b004f4b0f0b40e13b300770b344b30043b330e17e1004f654bc4bc4f370e,0x2f9140330707006f4d0062009060e060e060e46066060e110e110010e260e16025050626026e1264606200660264600160061002b4600610e320200610160e1b,0xe60066064690420020662004424540e2540550606f4ed96610606002062690669d566369607606160e1996096b36b306f8f06ba0020206770e29606906206e10,0x62026b360b3060e2b3909b309606b36b309b30991f90f62f65f62f6218b344b3440b306450406b388bdbd811811816165f620293011211210101414990590066,0x2299400b369467b3001661e02909200b3696b300291c32f372212b344b3448d2d28118118221e041499003f91001c40e050e09040e1450e1b390e4109501519,0x50e11010e21f640e310e6b309091190e093e15995590013e1c21bdb354549b39440b395450459b39119119591519530101e05911001414b3095b399091191e,0xf212b41ea21e621e9b34b34e02424121e324421e70440b322b304400220277224420404002020e27220404047009b30e1b344b30e1422f920404070209409949,0x7472b8c1b8c10440b399b3084548090440e2440b399b3014541090440944904040909930990100950909040401494109049409b344b309508410148094049727,0x207272072972b34220270e2440b322b3044002202442040407020720e3404047009b30b344b30e2410140940990440b6d0b690c0c0b6c000440b614541b63b64,0x4504040050c00e245504b65f35054b60c0900440e1944900500c00045005c05c05499040448414148bee194549b89bebe954455845485b85c0594499bebe9544,0x55145415354459494e35544545494455b2594494994e28414148]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[y01,y1,y2,y0,y6,y4,y5],[y01,yc,y1,y2,y0,y4,y5],[y01,y1,y2,y0,y3,yg,y5],[y4D,y2,y0,y8,y3,y4,y5],[y1,y0,y8,y3,y4,yj,y5],[y1,y2,y0,y3,y4,y2S,y5],[y2z,y1,y2,y0,y3,y4,y5],[y1,y17,y0,y8,y3,y4,y5],[y1,y2,y0,yv,y8,y3,y4,y5],[y1,y2,y0,y1M,y3,y4,y5],[y1,y2,y0,y4E,y3,y4,y5],[y1,y2,y0,y6,y4,y19,y5],[yc,y1,y2,y0,y4,y19,y5],[y1,y2,y0,y3,yg,y19,y5],[yc,y1,y2,y1P,y0,y4,y5],[yr,y1,y2,y1P,y0,y3,y5],[y1,y2,y0,y3,y4,y4F,y5],[yt,y1,y0,y3,y4,yj,y5],[y4G,y1,y2,y0,y3,y4,y5],[y2T,y1,y2,y0,y6,y4,y5],[y1,yM,y0,y3,y4,yd,y5,yb],[y7,y1,y0,y3,y4,yd,y5,yb],[y1,y18,y0,y3,y4,yd,y5,yb],[yw,y1,y0,y3,y4,yd,y5,yb],[yw,y1,y0,y3,y4,y5,yb],[yA,y1,y0,y3,y4,yd,y5],[y1,y0,y6,y4,yd,yb],[y1,y0,y3,yg,y4,yd,yb],[y1,y0,y3,y4,y0N,yd,yb],[yc,y1,y2,yM,y0,y4,yd,y5],[ya,y2,y0,y3,y4,yd,y5],[y7,yk,y1,y2,y0,y3,y4,yd,y5],[yc,y7,y1,y2,y0,y4,yd,y5],[yc,y1,y2,y18,y0,y4,yd,y5],[yP,y2,y0,y3,y4,yd,y5],[yc,yw,y1,y2,y0,y4,yd,y5],[yw,y1,yP,y2,y0,y3,y4,y5],[yw,yP,y2,y0,y3,y4,y5],[yP,y2,y0,y3,y4,y5],[yw,y1G,y2,y0,y3,y4,y5],[yw,y1,y2,y0,y2B,y3,y4,y5],[yw,yk,y1,y2,y0,y3,y4,y5],[yw,y1,y2,y0,y6,y4,y5],[yc,yw,y1,y2,y0,y4,y5],[y1,y0,y02,y3,y4,yd,y5],[y4H,y1,y2,y0,y3,y4,y5],[y1,y0P,y2,y0,y3,y4,yd,y5],[y1,y0f,y0,y3,y4,yd,y5],[y1,y2,y4I,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y4J,y5],[y1,y2,y0,y2C,y3,y4,y5],[y1,y2U,y2,y0,y6,y4,y5],[yk,y1,y2,y0,y0O,y3,y4,y5],[y1,y2,y0,y0O,y6,y4,y5],[yc,y1,y2,y0,y0O,y4,y5],[y1,y2,y0,y4K,y3,y4,y5],[yQ,y1,y0,y02,y3,y4,y5],[yQ,y1,y0P,y2,y0,y3,y4,y5],[y1,y0,yJ,y3,y4,y5,yb],[y1F,y1,y2,y0,y3,y4,y5],[y1,y2,yM,y0,y6,y4,yb],[yz,y1,y2,yM,y0,y3,y5],[yA,y1,y2,y0,y3,y4,yh,y5],[y1,y2,y0,y6,y4,yh,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4834 7 [0x41b6349b610049410041b390e399daf9349090b9495484141480440b39b6b30dadab6da00440b64490404005090e0900904b69f36094b609b30049409b344b30,0xe19da90940494899fd05cd149e083419349914949414941b3949b3149548414148b8bdb8bdb3454b39b399b354459da9b344b3b399b354459449b34b34e09449,0x449494b349499b344b3494e0972720077007b30e0997094957417140440b392b30b8200440244904040e325f9209020429094209b30049409b344b30e2940997,0xe0042402b372b3b327742b3202200770244200300424220e320200420540e13b300770b344b30042b330e17e100454245420e25405507072e34242e002200440,0x4240224420e1b890044001044100944900422b80e02042422f920e02034241200484245420e654055020200220404041014042402e2022004402142412e0442,0xcf40420e320204220420540b8900440e194490e3420023054055002b2470047204044841414741934921090b4424910041b390e3993349090b9004747004741,0x4148045409b392b30b820044024490940490e350900429f8c094209b300440b344b30e2940990404742472e3442e377224427714774177234774174747271722,0xb177417147e09b89d3277294492424427e0274484e0227725544554274276612e012c3316167171069404621166117e3996b3924267e00e0330017091108292b,0x3296b369281129974472e212b442412e032e277224427474422747477272774747e09b89b8277294492042234042071727b04048414140277255445547477447,0xb322b3b314241b32e3772244274747042704174747727277474b31427170b39b39b3772b344b3b3042b3940407e0140404141422772994499474704101e103c0,0x1c00045103114511b631e10450c010e350050045004501b604b60c01001411011450e11e100500c00045005c05351e0051045481e14813319449133153445e08,0x45485353514191e245153114511531e245931445445494549454114114115114511531e4451145481e14804101e10b81004510317121e10450b010e325fd05e0,0x5020070070120420b81001411017001e100500307050510551e07e041e1713310440084548031331034450e2410014511031e10451031e109050905040100500,0x5010401450311011081101480141101e10510451626210726201e26611023620e261006101e106101e107007004010e210406010e2110160b8101e1051055041,0x1e10b8100410114511531e10450c710e7425005b4420120420b810041011450e11e10e3450053051055004700110104481e14742b5242b520e22b8420e1422f,0xd05e42020e042242020a42454248b5e102b5004400440b544b50ceb500440e04240cf0b544b50e654055020e02040404041162621160426270116b0671060236,0x22010116760621e14016161e261616161e2427b017474766771141b81b816161e1266255115541160050e830e010ef1010e080e3b63b630e9b65b630030ef703,0x5530e330e2b5b50070e5b2040b5004200b5f66b50e0b50b5b50e1b50b50e5b50e0b50e1b50e12f6700b52070e5904050e040e0220e0b50202f680e15020e420e,0x20e120e0b5b50070e7b2040b5004200b5fc800b50e0b5b50e1b50b50e4b50e0b50e1b50e12f9400b52070e84050e040e0202b50e1202b502f950e55020e420e,0xb50e020e0b50020e0f96f970b5f982e00e3202008b50b880b2b50b2b2b5e10bdb5002b50b5e50bdb50022b520b5e50e3b2f69b500b8b20b2b50b8b200b50020,0xb2b502b20e0b5e222b8b5bdb5fd10d0b52b50fc90b52b50b5b55b50b5b52b5b52b5b5bdb5b8b52b52b52b52b5e2bdb5b8b52b5f68b52b5f95b5b55b55b5b822b,0xdb822b8b8b1b5b5b8b12995b5b525b5b52b6f15b6f330f38f38b6f3800b6b600b6b60b6e10f38f3800b6b600b6f35b60f69b1b6b6b100f3800f380e1b8f38b10,0xb9b90b1b60b6b10b1b60b6b72e10ed24420eb20e024420ef1020e3b20070e520e22e20ed24420eb20e024420ef1020eb20e270e22500bebe00550e1bebe00510,0xe1500b2090e4b50040e1b2040990e1910e11090e1f9906e10e870700f9a64600f490ef10f670eb70700646f6a0eef6b0e770e070606f6ad595b366206001600f,0xd060be0500550e2bef6b00bdbd00b20e050040e19040550051050e450e0900510e1105500bebe00550e1bebe00510e1500b200950e5b50040e3b204090090510,0x10e11090e1fca06e10e870700f1664600f630ef10f940eb70700646f160eefcb0e770e070b8be0500550e2befcb00bdbd00b20e050040e31040505500550e550,0xe15059050e09050e46ba0610e260e66060e36e10e5ba6bc60e16e10e5b869600f960e1be00bab40e770ef10bc0e0fcc0e16e10e5fd0616bc60edf970ea6bc6c3,0xe6fcd0e23303733033007703e103030e6bc0bc033007703e10e2fce3033070700ba30e720ef1010e0800ba0e06e100ba0e2ba0e06ba6ba0edf980ea6c36c30e,0x6fd1180e36fcc00680e260610e860e06e10e16fcf0e1b806e100660e8b80e0806110106871c33e0c31e099159833819b31861e068826620b52f9b2b5009909be,0x660669c36699b5b5596969e00e13fce0e11c40e750ef1010e080e19f57d090e7b899b80ef10b2f690ed9e10e5b20e28fd062d1be80d1bee105fd06250b29be,0xbe90550e21befcd3303bdfd1181d8090505015e003050901089101b8805509bebe90550b899be0950950e29b20b290559509e109056e126462626e3162616226,0x466426206be6be6e2162616d56469242442066240420362614204424042662286262235544556224646486141620e030e010e0b40e770e010ef1010e080e16e1,0xe5b869600b80ecb80e869690e6b80e16e046e0be66166316169606406e106be006606001616671009646e0b36e096b5b51616866399668116b544b5e32b52b5,0x442b5442b544b5b542b5b14242442044240420a44240442404b5b8b5b8b5442b54242f9bb544b5244224425544554224e284e020e4101001e10e51e10e710ef0,0x10e010ef1010e010e51e10e610e24408c3890880044081454153844804040e74200420450540c3900440e18844880e345005305408500470047040448414147,0x7626e0ba66ba61bab4636163fd11b32626e22626622762602270627272766772b27b026776bdbd6bd866767668968860bd363806067676068916180866b08b28,0xe0b286960e1b65b650b633b633033b6a0e0b6b600b65b6300b65b6500b61f133b63f13100f133b6a0e1b65b6100b6851b61f1380b60b60e6b6b60b6b603300b6,0xb6035530e13e00b60b629b8202209980017187719109b8007709e0c313139b8991919b89959c39e18338911b3b888191189905509f07f079f071f133f131fd04,0x630c0e100550b899b8095095005500550e3a0c0009c009c00e1c090e059009e100f13c0e00e1559100b889191f13800c000c0e0f140905b8bdb8bd95599fd063,0xb89b88f14f14b88f14d1b855ac0e095599fd037bd9bd1f143bd1f143bd55ab899b89959959155995595f149f1459e15e09a59aa9e1ab2559199b889191b88599,0x574478c389815b4454153538e2775844874747042704274747e24747e08c398977588448e0045534040717740484141408775854485474741224221412d64221,0x4147242472342234228422424141482e2442e3442244224429b89b824429449242442474274e224425544554e11b8636b8110807110107876619918338b3b381,0x18b894499b8b844990440249709b8007709449b36b36991e10110011001101e901e001011001101e90e32020e0110011001311001210e31f4f10011001a11001,0x313001001001e000121fd0640e01e5010b41e12001e5001e030e0101e17b0001e10e21101e1011001101e10110110e3f66090011011011001e001e20e31f9c10,0x110010010e4101001e10e71e10e2f4f0e0b90e110ec10010ec1b20e11f9c0e210e21e10e310e21e207601b01e40b0601e00e111001e201e201101e101021fd0,0x64071b0010110110e2101e1010bd010d301e001e001101e101101e3014011013001e061011001e1671e201e64122b32b321e021211b822c81e121f6c1e204101,0xe10b6c01b6004b610b6114b611b6b61e104b60c010e3b60b60e04b6b6f3500b6b94b64b6b60c010010110e21e100b600c0004b600b6c0b6c0b61e00b6104b64b,102634678]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y1,y2,y0,y3,yL,yh,y5],[y1,y2,y0,y3,y4,y0g,yb],[y1,y2,y0,y3,y4,y4L,y5],[y1,y0K,y0,y3,y4,y5,yb],[y1,y2,y0,y3,y4,y2V,yb],[y1,y2,y0,y3,y4,y4M,y5],[yy,y1,y2,y0,y6,y4,yb],[yy,y1,y2,y0,y3,yL,y5],[y7,y1,ya,y2,y0,y3,y4,y5,yb],[y7,ya,y2,y0,y3,y4,y5,yb],[y1,ya,y2,y0,y3,y4,y5,yb],[ya,y2,y0,y3,y4,y5,yb],[y7,y0r,y2,y0,y3,y4,y5,yb],[y7,y1,yC,y0,y3,y4,y5,yb],[y1,yC,y0,y3,y4,y5,yb],[y7,y1,y2,y0,y0o,y3,y4,y5],[y1,y2,y0,y0o,y3,y4,y5],[y7,yA,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,y6,y4,yb],[yz,y7,y1,y2,y0,y3,y5],[y2A,yA,y1,y2,y0,y3,y4,y5],[y4N,yA,y1,y2,y0,y3,y4,y5],[y1,y0,y3,yg,y4,yj,yb],[yz,y1,y2,y0,y3,yg],[y1,y2,y0,y3,y4,y2W,y5],[y1,y2,y0,y3,yL,y2w,y5],[y1,y2,y0,y3,yL,y2W,y5],[y4O,y1,y2,y0,y3,yL,y5],[y1,y2,y0,y0J,y3,y4,y5],[yz,y1,y2,y0,y0J,y3,y5],[yz,y1,y2,y4P,y0,y3,y5],[yl,y1,y0,yJ,y3,y4,y5],[yl,y1,y2,yM,y0,y6,y4],[y0z,yl,y1,y0,y3,y4,y5],[yl,y1,y2,y0,y6,y4,yh],[yy,yl,y1,y2,y0,y6,y4],[y7,y2E,y1,y2,y0,y3,y4,y5],[y7,yl,y1,ya,y2,y0,y3,y4,y5],[y7,yl,ya,y2,y0,y3,y4,y5],[yl,y1,ya,y2,y0,y3,y4,y5],[yl,ya,y2,y0,y3,y4,y5],[y7,yl,y0r,y2,y0,y3,y4,y5],[y7,yl,y1,y2,y0,y6,y4],[y1,y2,y0,yJ,y6,y4,y5],[yc,y1,y2,y0,yJ,y4,y5],[y1,y0,y4Q,yJ,y3,y4,y5],[y1,y0,yJ,y3,y4,y5,y2F],[y4R,y1,y0,yJ,y3,y4,y5],[y2G,y1,y0,yJ,y3,y4,y5],[y1,y0,yJ,y6,y4,y5],[yc,y1,y0,yJ,y4,y5],[y1,y0,yJ,y3,y4,y5,y0j],[yr,y1,y0,yJ,y3,y4,y5],[y1,y2,y2H,y0,y3,y4,y5],[y2X,y1,y2,y0,y6,y4],[y15,y1,y2,y3,y4,y5],[yc,y1,y2,yM,y4,yh,y5],[yr,yc,y1,y2,yM,y0,y4,y5],[y4S,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y4T,y3,y4,y5],[y1A,y1,y2,y0,y6,y4,y5],[y0z,y1,y2,y0,y6,y4,y5],[yc,y0z,y1,y2,y0,y4,y5],[ya,y2,y0,y3,y4,yh,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4511 79 [0x4101e10210042102117211221e104010e32020e072007201040a10014110e11e10e372002bd0510551e00107451e17214171e2212171214121e2427b0174747,0x727277042705b444221b8181712141811211f6c277280440822112240710142171772b07e014171e2212172122114211221e2427b01747477272770422b77024,0x27511421fd0651fd066117112114211201e1277220424023551155402b477101e04117481e00771efe07474772727171e47131ef5027721da1f6d1e921e771b0,0x1ef117474772727101e001e021ef102772101b91101e601101e471b01ef117474772727101e00121ec01e72772101b91e0013131e401b41e00171e701e70011b,0x6f6d11010b90e211dafd12011010b911b61e501101e101da11001101e10110110e3b60b601b610110e0110101e10e11da101101e70012110e411bdfd06711010,0xa1121e501101e1011001101e101010e320200101011001e001e20e211011010100112bc0106c80c16c1610c1116003060110e0f9d0e0bc070e410bc0e11bc0e1,0xbcf9ec80c16c16f4a0e3bc0bc00106bc6c30e1bc0e3bc30e5bcf9f0e24101e10c81007101e3ba11311bc11304401e10c8c8001101e1c81fd1241e36131122010,0x121e201f6e0101a103130e01a1061ba0e044017c810c8c800710bc11c8bcfd126131bcc8304f4b0bc10e3f670bc0e0bc004bc4bcbc0c81007101e231bc131fd1,0x270e3bcfa0100c8bc00bca1300c83bc300100700bca170077bcf6f0e11bc0e020e0b4010e41010e1110e11fa110101e40e310100101e10e110e31fd0680e51ba,0xe12f9d00b52009040e44050e040e022020e320e1200b502c30e15020e320e0440b5e102b500440b544b5b544b50420b240e32020e0840042002a400420b8b50,0x440b544b5b5424b5fa20e35f5040055024022004004002a400420e26f9e001fa10e260110e31010616166060e216160010e660b00e3b20e06101e3631163061,0x6f5d10f881e102f8a0b21002200620e6102116b011670fd069100161101e100fd0693630e010116b27b00068110e6b210b2b20010060101e00106171c31fd1,0x271e1b3c32fa229b3921b8c8c8b81e7012011013001e061001001e221f689121e30e1f6efa00e11c40e2f500e2b900b60eb10e0b20e11e10e5f470e01e100f64,0xecb20e6101e10e5b20e2b21e16363107601166110b06061b00e116f9fbaf6f0ba1ba1ba070202076770d30bd0bd0d30b811016b806101e106101e102f8b0b01,0xe21020fd06a101e10b210b2b22171c31fd12d1e1b3c32fd12e29b39212b8c8c8b81e701201101c101e021001001e221fd10d91e32101e1b322b321b22c82b81,0xe421f6c1e17141e0c31c3121eb41221e32e10ed24420eb20e024420ef1020e3b4002b00ec2fd12f002727207707b07b00b0705b0b402202ba2ba0ba20052002f,0x8d0b020e3fd12f0b000fd06bfd06b00550e34101e10210042102114211221e104010e32020e042004201040c3100104110e21e10e3420023051055002b247001,0xe00104481e1470410121e0f590210010110e21e104010e32020e042004201040c11004210a1142112fd1301e10e342002bd0510551e001044b41e14204101e10,0x210042102114211221e104010e32020e042004201040a10010110e21e10e342002bd0510551e00104451e1421e50012110e411bdfd06711010a1121e501101e1,0x11001101e101010e3202001010110e0110101e10e211011010116161e3bab4631163fd1313161616b016ba1e2271602270627272766771126771c31c3116711,0x761e160c3363c30110116b07b060681e1b20b066b0b2b211b2b2511616ba6b016767171671e26b06b061b015b016161e3baba6ba116bafa3fd13316161e22f8e,0x7b0167227762727271126771fd06c1fd06d1e16d3fd06cbd6bdfd06dd36b81e1b2b8b2b211b2b21e167671b01e3716b06b01e2b01ef9021fd134171b01e57272,0x1e7bd1e0d31ef60b32421e1b394211001e042020300b39420e142420e21e10410021004101e10410091004101e10e71100140e39fd135100990010041b3b6101,0xe190b20b60b7001b3b310eefd03d0b6001e10ecfd1350e0b90ef00b60ed90e64772b04177474747474747e247714177424242f51422424247e147e02e677224,0x429b89c02772944927725c05fa4445e04274274b64b64b6b64b64b60b6c04b6004404b64b64b64b60440b6e10b6c0b6b6004b640b6e04b64b6e0040400b60c00,0xe4b6b94b6004b6b6fa40c0900904b60e4b600c0004b600b6c04b6b61b64b61b64b61b61b61b61b6004b61b60e4b6b6dafa51b60b60b94b6b61b341e2b3410b39,0x4b60044004101e10b6da1b600410040100b6090e3910e04b6090e369006f5200620e260e460616616016610e76020e060050e06060021c166c12669d2020e3b3,0xbc0e14f520220e270e440bcc166c1bc06bcc360e7d200bc0e1b30e2bc0041bab363463b31bc422b369462b3d291e0d22103200660e3440b3d22b30d220077024,0x4d2044017210d2d200710811801010bcfd1390d2004fa6b3343b3bc4bcbc43b3bc4f37b3300b33430e17e10e3440b37d2b30d2d200770bc44d204040e74bc00b,0xc0d2b300770b344b30e3bcfa7400d2bc0070070e12fd06f0e12202bc0e220e41081221101c3210e720202022010e110e2fd06f0e290e0b60e1fd139fa70e1b6c,0x40e7b60e8b6e10b20b69b690ebb6fd03db690e5f480ef8090e7501001e10e05010e91e10e090e010ef501f4f0e19fd1350e09010e71e10ef201b20e18b70e390,0xe11331094545091991084548090440e214511091e10145110904101e10149091101109050905091101490149110904101e1090509050811014801041e10e0501,0xeb1e10e09010eb1e10ef3020e710ea90e11e10110011001101e901e001011001101e90e32020e01001e0210e31fa810011001a11001313001001001a1100121,0xfd0640e310e010e010e010e530e2a0e71e20e91e10010e81e10ed10e610e111b32421e1b39421e200b39420e142420e21e10410021004101e10410091004101e,0x10e7110010e39fd13d100990010041e1051003a1a005101e109100a1005101e10e61fa809fd13d0e13e001051331133195593553e0a1e251915131e291915131,0xe19595911951151e10110011001101e90110011001101e90e6101001100120e211011001a11001313001001e0210e01162621e16d962110042620e12362001e0,0xe01e10610061006101e104100b81006101e10e22002001040e251055001100101101e9011001101e2210110110e3202001101e7001e030e0101e17b0001e10e,0x211001101e10e31fd13e10011001001e201fd13e8b701e101a830018003101e108a1a0031009010e6a100a10e22332022003300770fd13f55fa9022003200770,0x25230e62020e2a503f70070713310440033004540354450e14100110041014151e1005030e34040104035535f700101e1010441145a001e1099051b21e3001db,0x815a001e241591b21b3b31e051e24110101e7001e02001e5001e030e11e07001e10e21101e1011001101e101010e610101100171101e10e21101100100106101,0xe3631163061006101e10201002200620e6102116b011670a100671701e100a3630e111670068110e6b210b2b2001006b655b60b65b65b6011b63cb011cb0b6d0,0x33b60b60b651e00381e1b681b6515b61131311331d0cb1b6515b61d01e031b631cbb6fd046b6e251b61b6b6131cb1b61cb1e1cbb6b6cb3e0511b641b6345b614,0x55415c00e35c0450e1454100484141480440b6f07b690c0c0b6c000440b64450450c040e35050054b604b65fa40c0900440944900500c05c050404485b85845b,0x8e194499b8b8954455c0541534551455415f144591454541494841414894499bdbd9544554459459f144e05454454e05944594494e1067062667606300676036,0x3676763364607060e767007707070360030670e264630e36700730a403367706067fd142677bc67]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[y1,y2,y0,yD,y3,y4,yh,y5],[y7,yk,y1,y2,y3,y4,yh,y5],[yc,y7,y1,y2,y0,y4,yh,y5],[y7,y1,y2,y0,y3,y4,y0g,y5],[yc,y7,y1,y2,y4,yh,y5],[y1a,y2,y0,y3,y4,yh,y5],[y1,y2,y0,y3,y2Y,yh,y5],[y1,y2,y0,y3,y4,y0g,yX],[y1,y2,y0,y3,y4,y0k,y5],[y1,y2,y0M,y0,y3,yh,y5],[y1,y2,y0,y13,y3,y4,yh,y5],[yk,y1,y2,y0,y6,y4,yh,y5],[yc,yk,y1,y2,y0,y4,yh,y5],[yk,y1,y2,y0,y3,y4,y0g,yh],[y2Z,yk,y1,y2,y0,y3,y4,yh],[y1,y0,y3,y4,yj,yh,y5],[y4U,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y4V,y5],[y1,y0,y3,y4,yh,y00,y5],[y1,y2,y0,y3,y4,y00,y5],[y1,y0,y3,y4,y00,y5],[y1,y2,y0,yv,y3,y4,y5],[y1,y2,y0K,y0,y6,y4,y5],[yc,y1,y2,y0K,y0,y4,y5],[y1,y2,y0,y3,y4,y4W,y5],[yy,yc,y7,y1,y2,y4,y5],[y1,y2,y0,y1H,y4,y5],[y4X,y1,y2,y0,y4,y5],[yy,y1,y0,y3,y4,yj,y5],[y1,ya,y2,yC,y0,y3,y4,y5],[y1,ya,y2,y0,y3,y4,y5,y0h],[y1,ya,y2,y0,yD,y3,y4,y5],[y7,y04,y1,y2,y0,y3,y4,y5],[y7,y1,y05,y2,y0,y3,y4,y5],[ya,y2,yC,y0,y3,y4,y5],[ya,y2,y0,y3,y4,y5,y0h],[ya,y2,y0,yD,y3,y4,y5],[y7,y04,ya,y2,y0,y3,y4,y5],[y7,y05,ya,y2,y0,y3,y4,y5],[y1J,y7,ya,y2,y0,y3,y4,y5],[y7,ya,y2,y0,y3,y4,y5,yX],[y7,yk,ya,y2,y0,y3,y4,y5],[yc,y7,ya,y2,y0,y4,y5],[y04,y1,y2,y0,y3,y4,y5],[y1,ya,y2,y0,y6,y4,y5],[y04,ya,y2,y0,y3,y4,y5],[y05,ya,y2,y0,y3,y4,y5],[y1J,ya,y2,y0,y3,y4,y5],[ya,y2,y0,y3,y4,y5,yX],[yk,ya,y2,y0,y3,y4,y5],[ya,y2,y0,y6,y4,y5],[yc,ya,y2,y0,y4,y5],[ya,y2,y0,y3,y4,y5,y0j],[yr,ya,y2,y0,y3,y4,y5],[y0r,y2,yC,y0,y3,y4,y5],[y0r,y2,y0,yD,y3,y4,y5],[yc,y7,y0r,y2,y0,y4,y5],[y7,yk,y1,y2,yC,y0,y3,y4,y5],[yc,y7,y1,y2,yC,y0,y4,y5],[y1,y2,yC,y0,y6,y4,y5],[yc,y1,y2,yC,y0,y4,y5],[y7,yk,y1,y2,y0,y3,y4,y0h],[y7,y1I,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,yD,y0y,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4557 96 [0x1616e016160406060516671661010e06466036001601e36676630e060dd551100688161b260617016c3c31e261162662044003300167610e0166100665366551,0x151513e65530013e1a1f1e94491e051153e15315130404050510314554451e051151fd070bafd142baba187447e08f04f048110806450101e0861516885ba161,0x6025f390502e017171040140544c305035506016e10c1303e10440044054450e13a0c1a0e235535304050440045403544554450e240404044550404e26161e26,0x1616316516311651e449194944664496569454114131311511656351e15665536565535511551e04116451e16504101e10a1004510314151e104010e35050e04,0x401040c310014110e11e10e24050510551e0010441e1414191e28181415145183151e0514918494e454544121421c318141511411818e04458448851155441,0x141714745504101e108100410114511531e104010e742004201040c310e0410e2181e080e3450053051085004700110104481e147011001e001e201101e50e21,0x10e290901010110110e111c701010110e11e1050dd01101ef0004010909001010e1110310101e10e11e1050dd1e9014011013001e041011001e1481e2dd1e6b,0x39b3919dd1e15151e15dd858dd31e155181e2311331858331e29141e051e041e1581e1481eab39b391e05151e35181e24e11676117761816786715c766151c75,0x5959515151414c35858dd1ed58141e261e3671e4b39b391e0515dd55dd112e102200727020440227272e14420aa00a0720e0440e154450e772002bd054055020,0xe027220707007200420407487245721e5001211001e10e3113311010b9001711001e501101e1011001101e101010e6110120110e011001e10e21101101101704,0x101e10a100710114511531e104010e74200420120420a10e0710011450e11e10e345005305105500770011017077481e1772e67272e17272e14422442ddfd071,0xcfdd2cf272e1f3922442544527722872722bd244255445572242747247474272427248724572447e02424272e77722142412e04427b0427b04278427b0427272,0x7272422784275428b8982772214241208448277220424023854485402b477407724747484170772cf2cf28282e68288bdbd8cf22f39cf22fd1448558822bd822,0xb88b78e0b72fd1452e0fd1468252825216161e3bab4631163f3a3161616161e2271602270627272766771126771c318167176181e0860c33638010116760681e,0x180866b08b2118b28116045109114511b391e103da1da004101e4014011005090e0509001b61f6d014b611490e345b390e1454900481e148091004101e10e193,0x901041331b3454b39b384548b39199154459391451b39114511b391e24151e64b31144549441e141149b391149454945481e14814191e141141ef01747477272,0x7121ed01e72772101b91e0013131e401b41e00171e701e05515e1af701e104104551e10330133104400440e23301a0e2110105041004101e10e2104010415191,0xe231315131e29919595959591fd12019fa51c91da15c61ac61e1da55ac6b7113351151331955913313553e0113b915191e25131e29919595911915131e151157,0x2b5272b520e222bdcd72020a7220042720072457248b5e102b5007700440b544b50ceb50e0720a00440b544b50e654055020e02070704070e660310ba0e06e10,0xe526460e16020e16021010e06e10e5b86460060e02006010e61060be0e06101e1061006101e3ba11311bc11306401e106a0011061fd1481e261ba1e361801021,0xe501a103130e01060e26d906e116ba66316ba66306a00660f116bc606501661e466b266806a00610688161b2602061616e003600160e0adb0e32ba0e14100230,0x220e020e0f0b070e44050e46017210e220b00e12115060023020e4200513e1c1180806c1ba0101e0c1b8b8bcc13833811861fd148168810301c103e163c1602,0x20153103300c16b01100661c113f0230e1fd1490e130ba006e10e5fd14a6460e2f4d0ecf9d0e370e030ef10bc0e0f520e5646fd14b0e6faa0e2640166106a006,0x10bcfab11bc66bb131bc6304010e6104001bc004bc0a10061011bc11f711317131f720e2bc10bcbc00bca1300bc3bc3001006001700670e16fd15006e2ba636b,0xb6306a00660f11fd1516bcfd15260f4e0600fd153fd154006f520e6bc0bc636f7363670a6006606bcf746f11fac00a3630e167670e7abc0af530060060e1c1f0,0xb0e14ba0220e0fd1490e0f0b070e440fd150006067360e2c10bb0e1c1bcc1fd159060023030e430030c106c1bb0c106c1bac138c1fd14ac1bcc13e4c16bcfabc,0x16f11fd151c130fd15ac10633603300c16bb6c100663e163c163c133fd0773100c16bb16bcc100c130bcc10633603e1c10e0c16bb6c100661e0b344b3443e111,0xc161bc16bcfd1523e01c16631414bc31e0b344b3443e111bc61bc16bcf740bc06170106bcf7331663bcfad636330bc0bc1414636bc3bcbc30bc0303e00bc0606,0xbcfae660c3061f720106c371e0b3fd14bc3b3c33e211c361f7116f11fac36630fd15dc30bc30330016fd15e61006631661c3136bc63f54303e203e203303e103,0x30e13a3d80bc0faa0a0bc3a30330abcbc0bcaf5303303e103e003e203030e2bc0bc033a3e40bc0a412e030e2422417742210023420e17e010042414148004240,0x202e230220e07700244204040e3202004040330077054450e25405507070e2331c6001313131300331a0e1331a001c6131bc130035350011353311003e0a0e13,0x51100381e13803010e61f6e0bcfd139031003101e10e13e0010d00e0433437743e00033430e17e1004fa64bc4bc4fd15f00430302273e00330e0770034430404,0xe3f990f0b004040330077034430e2fd160403307073bc3c10fd079fafc1fa6bc03e603e20c10c17c17c103e583edbc3e7c1f9abcc1bce13eef753e1c1bcc1f1,0x13bc3104bc1bc4013131313103e1133bc0a10471740133b344b314313e44113bc13e114b31b34b34e3114131314131e134433bc11334114b344b314313e24113,0x1313e1bcfd07a1713e214b31b34b34e3114401bc104bc13131413133131bc13bc34433bc113e00bca13103e141144017104713e1133713b301f76b3f37101bc3,0x3013e010c3017c3710133b333b313313e3113131331b3b31b33b33b3f6ab3f54b311b313131313131bc13e4f3b1133f1111f1103fd16003e103ae0003a0f753b,0xc30f91030e6bcfa00bcfa70a300a303bc3f3b0e13e00bc0a3ef00a3ef20bcf6bbcabce13e5abcbcf770670166106a00610bc1166bb17176307010e6107001700,0x770a1006101e2317171f720e2bc10bcbc007a1700737300bc00676770e06763676bb00776700676f736763007367006770e16706e106a00660f1164607060e27,0x7007070a600660646f110e2a40af77006700bc0020e3201006e10020e220e062620e220ec20e320e010ef1010e020e56d56d50e6bd0e28101e368116808810,0x80681081181180d901008200620e6108116ba11620810061011d91180088680e111620e78108800100608c1fd068380a1c1c23c210fd0683013310c130e13e10,0xa0bd0bd0d8aaf1e011081101a80c2101e103310a1e10c2010e210fd06f01aa11a1e1010a0606fd14bd595b366200160600fd07bbe0500550e2befaa00bdbd00b,0x20050e09040e0405051050e050e05005010e21050090e550100b6f57b690e7b64450e250ef005f500e450e010ef1010e080e594490e550e1bee104540b808454,0x80b89bebe90440e2440014541039bebe9044054450550450b24050e0504505401450b241050509010841014804409449040401010101161f711e1b369661c36c,0x361161811011001e461e5617161f721e17626617c36c361e701201101301e061001001e161e3fd153866401060e06006]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6:List (List Nat):=[[y7,y1,y2,y0,y0y,y3,y4,y5],[y7,y1,y2,y0,yv,y3,y4,y5],[y7,y1,y2,y0,yD,y3,y4,yX],[y7,yk,y1,y2,y0,yD,y3,y4],[yc,y7,y1,y2,y0,yD,y4,y5],[y1,y2,y0,y0y,y3,y4,y5],[y1,y2,y0,yD,y3,y4,yX],[y7,y1a,y2,y0,y3,y4,y5],[y1K,y7,y1,y2,y0,y3,y5],[y7,y1,y2,y0f,y0,y3,y4,y5],[y7,y1,y2,y0,y3,y0A,y5],[y7,yk,y1,y2,y0,y6,y4,y5],[yc,y7,yk,y1,y2,y0,y4,y5],[yr,yc,y7,y1,y2,y0,y4,y5],[y1,y0,y4Y,y02,y3,y4,y5],[y1,y0,y02,y3,y4,y4Z,y5],[y2I,y1,y0,y02,y3,y4,y5],[y50,y1,y0,y02,y3,y4,y5],[y1,y0,y02,y6,y4,y5],[yc,y1,y0,y02,y4,y5],[y1,y2,y0,y6,y4,y1Q,y5],[yc,y1,y2,y0,y4,y1Q,y5],[yc,y30,y1,y2,y0,y4,y5],[y51,y1,y2,y0,y3,y4,y5],[y1,y0P,y2,y0,y6,y4,y5],[yk,y1,y2,y52,y0,y3,y4,y5],[y53,yk,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y6,y4,y0A,y5],[yc,y1,y2,y0,y4,y0A,y5],[yc,y1,y2,y0M,y0,y4,y5],[y1,y2,y0,y6,y4,y0d,y5],[y1,y0,y6,y4,yj,y5],[y1,y2,y0,y6,y4,y0k,y5],[y1,y31,y2,y0,y6,y4,y5],[y1,y2,y0,yv,y6,y4,y5],[yc,y1,y0,y4,yj,y5],[yc,y1,y2,y0,y4,y0k,y5],[yc,y1,y2,y0,yv,y4,y5],[y1,y0,y3,y4,y0d,yj,y5],[y0e,y1,y0,y3,y4,y0d,y5],[y54,y1,y2,y0,y3,y4,y5],[y0c,y1,y2,y0,y3,y4,y5],[y1,y0,y3,y4,yj,y0k,y5],[y1R,y1,y0,y3,y4,yj,y5],[y1,y0,y3,y4,yj,y1E,y5],[y55,y1,y0,y3,y4,yj,y5],[y1,y2M,y0,y3,y4,yj,y5],[y1,y0,y3,y4,yj,y2S,y5],[y56,y1,y0,y3,y4,yj,y5],[y0c,y1,y0,y3,y4,yj,y5],[y0e,y1,y0,y3,y4,y0k,y5],[y0e,y1R,y1,y0,y3,y4,y5],[y16,y1,y2,y0,y3,yg,y4,y5],[y16,y1,y2,y0,y3,y4,y0k,y5],[y57,y1,y2,y0,y3,y4,y5],[y58,y1,y2,y0,y3,y4],[yr,yU,y2,y0,yv,y3,y4,y5],[yr,yU,y2,y0,y3,y4,y5],[y1L,y2,y0,yv,y3,y4,y5],[y1,y2,y0,yv,y2L,y3,y4,y5],[yU,y1,y2,y0,yv,y3,y4,y5],[yU,y2,y0,yv,y3,y4,y5],[yU,y2,y0,y3,y4,y5],[y1,y2,y0,yv,y1M,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6:LN true stop_T 8 stop_d_8_6:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 4801 13 [0x2fd15400220e020e0b2040e1410e12b20e440816162020060e0212170020e620b00e3500166f73661ba7626e071e086c3611811616ba61663660206e016166,0xb20360100166b00110b2b2166f74661d99656e01e086c361108010106e2b26161616166b26b2e00b200608010106166fac661896b86e01e086c3611b2610e010,0x11006e1161616168f028a3a0e11adbf53aa189559551e2088101b21313dba0505001b2151515b2f020150e34402e214241220220044024420420b244220e3202,0x84042214241270b890044084480042230e02041427b00048410e65408500400416161e263163161616161b21e0b2199165968598966591191161161c318161,0x618868681166b2b7b2866db8b211b2b2501106631ba1ba1163e09965e0696553363e0631e0b2c51e16c56161e26161631631e399195959665911913131165115,0x1e136633b2113351161e16363167671166106b06b0611516fae61ba776267677c36c36b21e1616161e26161e2271727271121c31c31e1b2b211b2b21fd15d1f7,0x61e1b324249b390101e0010617418c8c881e921e022110110013001601001141e3fd15e1e07626171c36c361d91eff072721ea01ef600101e00105181f541f3b,0x1e1b399b3518f02f0281e4f02181e1019011013001e0510011f021e39f021151e3f02f02311f028383311031310181e001151813131e1b399b351e5f02181e10,0x1901101e05101e551e35a001e135105501b251e0008d18a5a001adbf77aa189449441181185a9914140101b322b3b314241b32b344b32e24422442b314241b39,0xb344b3b39b39b342429b344b3422b3842b394242248414142b34b3442242424e12442994499494e026e126462626e3162616226466426276be6be6e2162616d5,0x64692424422624242244247426622862622355445562246464861416261622362621c26169626142262e03362e08b762262421b161428b76e1b36462626e2264,0x66426b376969662669646b3b34b344262422442474266299449949646241224221412d6422142242234228422424141482e2442e3442244224429b89b8244294,0x49242442424224e124425544554e11e251918b71b7815131e29191b718151c611b111b78598959581b118b7858b78338118188113818589858383b71e2519151,0x31e291915131e1959581188118141b61e28b71d081451b63114511b631e24918494e3045404541b614b61b7181141151145115011511b784545b78045405b783,0x51e0481148481e00481881844913818844858845485383514191e245153114511531e24914e294549454114114115114511531e4481148481e14808338803188,0x105801381085880e2133031109050509015503110110811018805101e10531031e109010e21080151101e108108811b3242101e2b39421140b3842b304047474,0x421e1481421b321e221214121e24b31b34b34e31e14181814121e1244288118841141e291e881e231e701e08101e601e0810101e08101e9b38b38b39b391e28,0x1e98e1181e601401001e1471001101b8001e041001e7b3858b39895991e185381e95b81e16171e205101e1b388b31e183581e45181e17141e0b81b8151e061e8,0x991e35b81ebb71ef50b34b34e2101e00191e2b61e801e78445101b91e001b71cc1b71181e901e3b344b31e1844518131e2a1a1b71efb04e1191e291ef5081ef1,0x980011b71801e20580e211001e201e201101e10109090101010e210101e001e001801e001e001e001e20110110410181e03088180e0410e2181e0804010e74,0x5004801504808100410114511881e10e348008e2004500110104481e1488f238f4308a8a0058005808e10aa005500550855800a00a0e18ab70a0e0b205a08a05,0xb108b704101e108a1a00410114511531e104010e74500450150450a10e0410e2181e0800500a004500538a500450011015045481e148b6881b6518b611318118,0x81881b6518b6181e08b60b65b68b601183b6811b6088b68801011b68b60b681e1801b6318b68b6e281b61b6b618181b6131131188b6b68e211b615191e3fd166,0xc4fb0311f3c3f55fb118b71b78151d01e2991905590558598959581b218b28e01b71815515b2181e0880b7e0380101155b20881e18085b78b7b78b7b28118e3b,0x78b7858a858b88aa8f1c8f45858a858bd8e1a55af7855fb285585b15e0b285588558188184491b78184458845485b78a514191e2415114511531e24914e29454,0x94541141541558e0181e0845451e14114481e148188185891db8188b7b788b7b7858b78b7b215191e3fb3d8db311db3fb43151db1e29919955995595958118e1,0x15515b2181e081e155b23881e18e011828828fc3088280e0440e444002844880880044088454588044084480e34800880e28408800420042050e0b4040400424,0x20048484242040408b40880b40b400b40080e34b4004804b4048e3f5a08e10e0440e2884488088004408845498e04480e3480088084088004700470404484848,0x4741220e1422412342210028420e147410042414147042402e330220e04400244204040e64040880044084480e28408804040e1330e11b40e2a0e420ef1010e0,0x800f290e02c3290e5292b80e4cf0e9b20e89e10e6b20e18cf8cf0880044004408245425fb584480aa0e0440e1440e28844880e745005bd054085050e05004200,0x4204040042004204044845454242b5cf45b520e255bdcd45050a0042420e142420042454548b5e108b5004400440b544b50ceb50e0440e14400b5844b580e654,0x85050e09040404042e2f5b0220e0440e020420e224420cece0044004240fb62cf42422fd17184480e742002b8054085020e02002a4200422b40404422040448,0x424b4420020e020e020ef4020e02e20ea202e10e720e085580eabd0eecf0200b5e10e9b5e10020ef4050e080e6cf0e2b5e10eaf780eb2e102200440042402e04,0x242e14420b8b8004400cf0420e254450e742002b805405502020022002a4200422f9204044220420544842454242b5242b520e222b8cd42020a00422fd05e420,0x20a42242454248b5e102b5004400440b544b50ceb500440e0420cf0b544b50e654055020e02040404040e1fd172fb70e12f560020ef4050e082cf2cf0e7fb60e,0x252b80eacf0b855b80eafb20ebb20e15080950950050050e34500450450458fd04189088004408845485f7984480a90e0440e28844880e345005a0540850047,0x470404484949470049004909080b390b390090090e249049489fd04149880e299acd49090b90047470047494948b398b308800440844809b30e04400b3844b,0x380e2940890404e00440100108806005451e10e0710811244c78e016451456448e058fb558f7985e081518e4116e01164404401c3010f04f04004101e0811844,0xc3c3f04c7441645145e68e25835e0611811641224221422412a0e323420e14741004241414704402e10220044024420420f5140e64040b890044094490e25405,0x504042ba5202205fd07e5fd07e0a50077002202ba2ba0a20077002020e6aa00770e26e27676676676e036c56c56e0c5662677676e386c5686e2468c5c56e0c56,0x76f5c676367e067e0676f3a67636773677c567e1c567676e2c5686e246867767e3667e36c5686e246876678c5448c57767e0c512121e16baf3a318ba18ba16ba,0x16ba11ba11ba12f2116b422f21b46282f212266281126221c318162126181e0868c3bd6bd881e1626ba681e18e066ba8fd166118fb3811616ba166366f3a62f2,0x1676626e126e081e06368116e011886db611668116fb0db6e02671661e16db68116e011876ba6e216ba66316bac56db6e2c56bc66276e386368116e0118f3cdb,0x6fd061676e2babab46db6c56e2bc6c56c37667c3f7a776fb87db7c576677bc7c56776c36c56676766c5bc6c5c56c5c3363c5c5636767636c5bc363c5e066dbc5,0xf55c5e0fb4c56bc673373373e3773e2737373737e2bc7c53e2773e37733fb13e1c57bc72e3c3f7a12ba6162fb976b074626e17e455770b8e12772544582b82e0,0x9126b02811255]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7:List (List Nat):=[[y1N,y1,y2,y0,yv,y3,y4,y5],[y1N,y1,y2,y0,y3,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_8_7:LN true stop_T 8 stop_d_8_7:=lSF (nl:=187) (nx:=stop_x_7) (dH stop_P 156 47 [0x16616216616606b86816e11186626e1fb86e046276b066256e256b86b86e2465e061626261422616b067606023622060676760624161407646e22626e2264664,0x27b0674747266727427546b86b86e246926625544554646]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=(((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa (LNa stop_l_8_0 stop_l_8_1) (LNa stop_l_8_2 stop_l_8_3)) (LNa (LNa stop_l_8_4 stop_l_8_5) (LNa stop_l_8_6 stop_l_8_7)))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:450=stop_d_8.length:=by decide +kernel
def stop_d_9_0:List (List Nat):=[[y9,y2,ym,y0,y3,y4,y5],[yx,y2,ym,y0,y3,y4,y5],[y1,ym,y0,y8,y3,y4,y5],[y1,y2,y0,y0Y,y3,y4,y5],[y1,y2,y0,y3,y4,y2N,y5],[y59,y1,y2,y0,y3,y4,y5],[y1,y2,ym,y0,y3,y4,yh,y5],[y7,y1,y2,ym,y0,y3,y4,y5],[yk,y1,y2,ym,y0,y3,y4,y5],[y1,y2,ym,y0,y6,y4,y5],[yc,y1,y2,ym,y0,y4,y5],[y1,y2,ym,y0,y3,yg,y4,y5],[yr,y1,y2,ym,y0,y3,y4,y5],[y1,y2,y0,ye,y3,y4,yd,y5],[yQ,y1,y2,y0,ye,y3,y4,y5],[y1,y2,y0,ye,y3,y4,y5,yb],[yl,y1,y2,y0,ye,y3,y4,y5],[y1,y2,y0,y3,y4,y2O,y5],[y5a,y1,y2,y0,y3,y4,y5],[y1,y2,y0,ye,y6,y4,y5],[yc,y1,y2,y0,ye,y4,y5],[y1,y2,y0,ye,y3,yg,y4,y5],[y1,y2,y0,ye,y3,y4,y5,y0j],[y06,y1,y2,y0,ye,y3,y4,y5],[yr,y1,y2,y0,ye,y3,y4,y5],[y1,y2,y03,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y0m,y5],[y1,y0L,y2,y0,y3,y4,y5],[y1,y5b,y2,y0,y3,y4,y5],[y9,y2,y0,y3,y4,yf,y5],[y9,yI,y2,y0,y3,y4,y5],[y9,y1,y2,y0,y3,y4,yd,y5],[yQ,y9,y1,y2,y0,y3,y4,y5],[y9,y1,y2,y0,y3,y4,y5,yb],[yl,y9,y1,y2,y0,y3,y4,y5],[y9,y1,y2,y0,y6,y4,y5],[yc,y9,y1,y2,y0,y4,y5],[y9,y1,y2,y0,y3,yg,y4,y5],[y9,y1,y2,y0,y3,y4,y5,y0j],[y06,y9,y1,y2,y0,y3,y4,y5],[yr,y9,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y8,y3,y4,yf,y5],[y0I,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,yf,y5,yb],[yl,y1,y2,y0,y3,y4,yf,y5],[y1,y2,y0,y3,yf,yh,y5],[y7,y1,y2,y0,y3,y4,yf,y5],[y7,y1,y2,y0,y3,yf,y5],[yW,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,yf,y5,yX],[yk,y1,y2,y0,y3,y4,yf,y5],[y1,y2,y0,y6,y4,yf,y5],[yc,y1,y2,y0,y4,yf,y5],[y1,y2,y0,y3,yg,y4,yf,y5],[y06,y1,y2,y0,y3,y4,yf,y5],[y1,y2,y0,y3,y4,y0x,yf,y5],[y1,y2,y0,y3,y4,y0x,y5],[y5c,y1,y2,y0,y3,y4,yf,y5],[y5d,y1,y2,y0,y3,y4,y5],[y1,y2,y09,y0,y3,y4,y5],[y1,y2,y0,y2Q,y3,y4,y5],[y1,y5e,y2,y0,y3,y4,y5],[yx,y1,y2,y0,y8,y3,y4,y5],[yx,y1,y2,y0,y3,y4,y5,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0:LN true stop_T 9 stop_d_9_0:=lSF (nl:=450) (nx:=stop_x_8) (dH stop_P 7584 110 [0x9b493993b49b4339b43b4b19b4b4939bf93393f1b9e1b4c239939399bf9bf9ca9ca9e2b433b4b439b433b43bfb433b4ca3b4ca9933939bf93939e1bf3bf3bff2,0x29933f2999f150b403003b40b423023b4b10320230e2b4b402022ba30230320e6202b42b4202b400b4232b4b00b42b42033002320335530e2f23503302022332,0x332332b4bb22b42323232bb2e032523b4b432b4b4232b4bbbb22b423b42b42e032ca2b423b4b12b4e03e222335533232e2525232233f1c55335252e333233233,0x232b92e2523b42b422c23b42b42e2b42b42b4e0b933b932233553b9b923e02b92a232b0235b7235b223b9223b9f1d55335252722723323323232b07723233252,0x372373272727e2b0372723e2773e07373e155337733b9737b93e0f2a55337b4b457575b7735b27323323b123e023e02b983238b9232b0232a8b4b42e23323328,0x282e2828b42b4282b42e282b4283383223855882238b78e0382527274267677626e032626626266223622b462626223264642264273674747667726262727474,0x636263622362236262676762622b46273627b462234562456263636326262632646526622b96262235544556224646456245620263e0036bb2b40b402020b400,0xb4b4632300236fd080b4b46220b903030b90330b865056b8030230e2636e030620e0636030326262ba30230360e6202636363630063e00e1636b0005fd080635,0xb2630360036263265630e2f2f5033060612193313192b48b412821b488b4b41123882311b4b41558b913831b98b812821f30133119119e2191e0918181bb5133,0x1131131e193931859895958118131bb53e1fba118853e0885fba535fba53881e18813181513131513585838b811838118b9c4b95c4b9e23c43e0f22b93f7bc4c,0x4b9c4c4553f23b85535c4c4b95f1cb9c45b95b95e4c455c43c45f1d3c45c6b9b95f7bb8c45b95a5f2a5c45a5c45b25b25b7b9f7b3b9355f2f355b8b955f7b3e0,0x5e13e2553e05353e5553e0c433b253ead8553e05535d83353e05e63353e0535d8535d8535d8535b253355335535e1080480e22b4b42b4f290820024b4420b400,0x440024484880450b440e2b4025f2b0b4e0020b400b40042042b4b445b4b4450045b4b40e0b40b442534b4e002030b40b4454b4e00048454b4480b8b800345450,0xb8044084480b90505030e254085055422425054262622362622b462726272672b462236723622b4626f3162636223622b962242b47274267677626e0f1526266,0x26e0226464226427b06747472662774746d9626fc56228622b862622fc567627b062486245626b8686e246826628544854262425262662ba626d56bad52626e3,0x1636163262662d5b4d56b40626022b42b422b4ba6b42ba2f0abab42f24b4ca26226be6b96e216ba616d56d46d5b906bdbebd6060676760610c26373617b06303,0xf57b865f5756b8b966beb9b9636b9be3b9f3fbeb9bef2d6b4b4ba6d46baf4061d416ba212323212baba21fd039d62f0af071201afd0397332033f0771b02b9bd,0x323b9b92b4b42f0ad4121fd039f582e3d622f07d6f07f34d62bd2b92e2d42d6b42b42b4022b4022b42b422b42ba2b4bab42b42e1b9bdbdb9f0722f2cf07d4d4d,0x6b90bde1b90f0702727f2c0f07b8d45d45d6b8b922bdb9f2ebdb9bdf32f2c2d421ef91219119292e0f242d421b41e3d41ef90bd1e0b91e021e0fd0831e8c21e0,0x31e0b21e03b922c81b91f411e3b91f1f1e23131f421e2f331f591e2ba1f431e223231e49d42fbb1e021b799332233191b22b983238b92f0a2d42ba2d48b4b412,0x121291219199181812121e2291192299128292e28b41e0b411221d218121fbb1e28d2bd1bd881fbb2212d2fd08618191918822d28b9d4f4411b98d48f4511d42,0x7227233233232327722332523727272727e2b4737b47b072723e2773e255337733b9737b93e0f4655337b0357575b7735b2731338b41fc3831b41338b913831b,0x9831b0831a13b71313131e03181813131e23318338d4b8d4b88118131813131e183838b711838118131b91c4c61c41c61c6c613f1f1c6b913131e2c6b911b93f,0x1db9b91c6b9e2f3fb9f2eb91f411d4f441c4c41c61b91c61c61e2b93f1f1c6b9b91a3f461c63a1b71b21b21b7b9f1fb9f1f3e0f5a11f5b13313e1133113e213e,0x4c61313133131313313131e23311b23e11c2d8f2dd8f32d811d413313131e2c2331c2331b7131b213f5c11f5d1b41b418c7181c71c7c71818118311831ba1ba1,0xe2c7b4110c75b40158fd087b488b4f47f81f5ef82b4b4f5fca8f0ab4b4bab4b4f2c81f4218f451881c71811c7c7118c71ba1f2c1e20c7f041c780110ac735311,0x5c2830310ba515f2c0181515188b9838b9838ba8f2c8f5a118f5c1e08baba1ba1e08ba1ef7121711929226621e2b41e2d41ef80cd1e0a1e071e0a1e8c21e031e,0xb01e03ba66ba1e4b91f1f1e23131ba1e3ba1ecd41e0b41e601b21e0310131e0c21e1331e1b9f1f11c71ef0101510119d49d49d49d41e2d41ed01cd1e0010151,0xe001e5f2cbabaf2c1e8ba1e06ba33631ba1c26b42f836ba2b4116d96ba1e071b06ba3367331ba1c26b983638b91e08bac7161612ba121d91bad9161616161e22,0xd411762671282db22d466d4281121221db1816161e286f041f04681a67176a18151518866db8f5b118f5d8ba1e0ba12232232b4232b4232329232bf2e2923233,0x9329239292e0f482ca292f609ca2932b19b42b49b923932b92a2b02b02a9b72b29b22b7939bf922bb9e1bf223bff84993f8552927227232323232737232b4737,0xb4232523727272727e2b47b07b47b072723e3773b0337b07b4b0a355bbb0773b0b9737b933fc2fd0e7553f8673357575b77b05b27b00b433af05ab4a0303f1bb,0xabb03e10330033ae003ba3ba30b40d70a0b40b4ab00a330b903030b90330aab20b2ab70bb030e6f870f61033003a3303bb3bb0e2a303f880a0a1b4131b413131,0x91e281813131131138b41fc68b71b41b41b21b7138b913831b98a1b08b01a133199183989b89b8811813181bb1bb13113183838b7118b7811873373e673733a3,0x37373e0f053e1737373737e3377fc77f897f493e27373e17373e577337373e0f633e17c23f4a7f4b73f8a73731133b11313191913313131313113b2131391f64,0x331e0331313313e0131f8b33113c2199193939f359f36911913131313113113e3f8c1133c511c56d5ba602d52f48627d50b062260bebd6bdbf06067676061036,0xba7b061736d50f8d6b895659b876ca2ba6626d562ba26fd08a2ba6e07676616373617c2632ba626f3562d57d56727279ba697ba7f34ba72f8e7ca26be6bf6e21,0x6ba616d56969bf66bebfbf636bfbe3bff4d99bef4e699ba696baf8f61916ba201377d6b020f34a771321773323771c27baba217d62f34712bf73237bf7992f34,0x71217f90f07d6f0a702e1702e090bdbd9bdbf0907e1cb09b895959b872ca2d6722f07d622d62bdfd08b2d6bf27e122d692d6f3672727272797ba79ba72729bd9,0xbf977cb9e1bf77cbbff6599bdf37cb7971e42f601e19b21e3bd1e0b91e021e0f871e831e0b21e031e0f911191e9fd08c1e2f891e9c21e431e3b32b32b32f8eb3,0x92191e391ef30bf22c81bf1f931e3bf1f201e23131f661e2f671f681e2ba1fc81e1213b399b2b329b71913191c2b3929331e4b39b39112bfb3923b392f34b392,0xbab39b39919d419b3212b39122189bd19881922129f611819191812919b3121912918f041f04812f491ca2191e091b3b31b32b32b32b32b391e091191812191e,0x1822d28bf9f94119898f9511921c6c61b99f841c69b91c4c41b9c6f201c6bfb91ac6fd0e71c6c6a1b71b21b21b713f221c691c41c61c4c613f201c6bf13f631c,0x631c61e0f8c19919bf9bf9f4d9f6591f9319f941c61bf1c61c61e1bff20bff203e0f9611f9713e21313e11933913313e3c6133139f85139b2133133f86133f88,0x131b2131b71331c2913131331331c231c21e0319919f4e9f37911913131e1f9811f691c7c71095159018810c7f041c7801103c7c75fd10d11538c70a10ba515c,0xb0181515181b4f291c79181c718c718f041c781183fc9311c7c2831baf4a1c7cb1c51e0c519918f049889f99f9af6af6b99fcaca8f3499ba99cb81f6618f951c,0x71811c7c7118c71ba1cb1e18bf838bf838cb8cb8f96118f981e08baba1ba1e08ba1e321e071e3cd1e0a1e071e0a1e831e0b01e031e0fcb1191e9fd08e1e271e9,0xc21e431e1727276671e291e291ef20ba66ba1e4bf1f201e23131ba1e3ba1e20131e0fcc101b21e031e231e2c21e091e091e9331e1bff2011c71e40191e001e10,0x1cd1e0010151e001e791e9fd08f1e2f4b1eab39b39b39b391e291e9cbe11e8ba117136bad9fcd67bab01ba13171c263673311697fce6ba79116d96ba116bf836,0x38bf1e08bac71d9ba1722127712218dbf041f04881a67176a1815151816f151ba6121d912ba16f041ba61671761c51e0c51271727279669771121db1816161e1,0x866db8f97118f698ba1e0ba1742472e332e0ba4242e132e472e4442773774242274747727277272237223727427547e03e127272329727223544523422342427,0xe142422fd11872737273422fcf4542454227722b97272235544557224747457249722b473237b4733237b02fcf732b973237b97b07b07b47b42b77b02b27b072,0x32732ca323fc723232b0772b025237272727277b07b0772723e277b0355b8b0773b8f9b553fd11b57571417121e0f891212112112e21e221212121427b017474,0x7727277272727277517424221c81c817212f4f1172112f9c1e2312121f6c27722b972722bd5fc45f6d115e02a2f12121223231e0421127422fd1201712772b04,0x25f9d1e021b272422f9e1713121b2772317742e042e0422422fd09142234223422a427e142422b772737273422b27e14472e2f492e472e4442747474747e2272,0x727277427758d2d2827272f9f2972722fd124844827722872722bd8fd0505f6e44585722427427428b772429b272722723323323232332b4b077b42325237272,0x72727e62723e4773e2b03553377337733fd126553373b0bb77b473575757570263e0036a2ba07020207677030303030336a3c20a65056fd1270620636e030620,0x306303030e0262602060e2b00b00b00b00063007b00202036003637b063763636363656303030303006300330a50336b030a6b00a6b05fa0635b2633b43e1bb,0xb4bbb0f6fab03b03e3c23afa1afa23eff0b0f4fb0f9f3ef10f503e6b43e0f053e1b43b43e0fcf3b43e1b93e2b93a3e0b43e0b73e0b23ef01b0e2f9cb0fd1243e,0x3b03e9fd12d3e1fd12eb0fd12fb01415131e031313115115e035115113125ba1512135314515454e394549454114471217421313145153114511531351515135,0x54455345455355115e035f12151553531e0411445171547451e145455fd1301713151b247531551213e0131bb2ba87128217155831383138a17871a883b71173,0x8873113fd1311331513131e03181811bb113e2113113153185385e2953595b8811813181531331153113313151358583885388338fa311831e08118e01e188d0,0x5533f263e0f63d03f12d0f123d0c4a5c43a3aad055335c45a5c45e3b95f2a5b95f9b55f6d55f6e3f123a35fd1265af503c65f465c63fd12d355fa3a55aab95f1,0x25b9f12f123e05c4c45e2b75b25b25b73e2553e3553e05353e2f123553e6f2753e45533535e3b253535fd11b5e135353e15353e15535d835e2b7535b25304402,0xbaba2baf4a082002454203080780e2244804040e27025fd133075b0020b400b40e07500750420420c1c100345450a07570a5c775755fd12e84480a0505030e37,0x5005a054085055455fd0947e1887750577487545780213051207020207051fd13405130505330505af12055455f7c17704101ba1e0f4b0c110010110e21e1040,0x10e77500750120420c11007510a1175115fd12f1e10e375005a0510551e00517e05451e17574472332332828285782522454283235245483747474747e342774,0x27b4757b475742742833857575383454583537575538448877583454583887578538544854577457e088477477455b27e2534577838b48b48f7c383f8a8e2583,0x8b4838b483883883b45b4585b48b45b458b45fd135b4b48b785f9db48b78338355fa0835fa4538b7855885838b9838b9838b78e0b78a5b05b28b485b058b0833,0x12131512174212771513151315e03315e03f1215771745455b71771417131e0313131151125235115113147174747e297579757121421313175153117511531e,0x15775537575535511551e041717745171377532337b47b0737b473e073e07b983738b973b083b77227233233282827722828727272727e227283383773855887,0x738b78e0387570232030b4232b403232303200220252303302fa50ca20e2a0e0a02f520ca2032ba0fd139230b903030b90a0b00b40b40b72b20b22ba03300220,0x355b80e2fa6503fa70202e3332332b4232b42323232e232332322b42ba2b4233232e2f192f1923e6223a3e2b923e02b9232b0232b4332b2332ba32233fa83e1a,0x2a22b4232b4232e232328282e2832832b42fd13d2ba2b423bafd13e2ba332b983238b92b42b02b02a83e02fc528232e282b828338322a8b73882238b78e0b78a,0x2aa2e102022fa502022b10922032200232e0ba00232e0ba0b90203020220322092202e032202ea022002e7003002e20e320200220ca20e133002e0033553002e,0x30e12e1002fd13f2e0f0c220e2fa950330202e102022f5202022b201220fd083110b9020bd020110b81101220023121b200132e0ba0221201e1021001221121,0xe221212120220ca10e32020e0ca002e20c81002210f701e2312121fd1420e3f0cf39100c8f0c002a12002323001002002a12002e0ba0e0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1:List (List Nat):=[[yl,yx,y1,y2,y0,y3,y4,y5],[yx,y1,y2,y0,y3,yh,y5],[y7,yx,y1,y2,y0,y3,y5],[yx,y1,y2,y0,y3,y4,y5,yX],[yk,yx,y1,y2,y0,y3,y4,y5],[yx,y1,y2,y0,y6,y4,y5],[yc,yx,y1,y2,y0,y4,y5],[y1,y2,y0,y3,y4,yh,y5,y1b],[y7,y1,y2,y0,y3,y4,y5,y1b],[yk,y1,y2,y0,y3,y4,y1b],[y5f,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y5g,y4,y5],[y5h,y1,y2,y0,y3,y4,y5],[y1,y2,y0n,y0,y3,y4,y5],[y1,y2,y0,y5i,y3,y4,y5],[y1,y2,y0,y3,y4,y2P,y5],[y5j,y1,y2,y0,y3,y4,y5],[yI,y1,y2,y0,y8,y3,y4,y5],[yI,y1,y2,y0,y3,y4,yd,y5],[yQ,yI,y1,y2,y0,y3,y4,y5],[yI,y1,y2,y0,y3,y4,yh,y5],[y7,yI,y1,y2,y0,y3,y4,y5],[yI,y1,y2,y0,y3,y4,yX],[yk,yI,y1,y2,y0,y3,y4],[yI,y1,y2,y0,y6,y4,y5],[yc,yI,y1,y2,y0,y4,y5],[y1,y2,y0,y8,y0Y,y3,y4,y5],[yK,y1,y2,y0,y8,y3,y4,y5],[yK,y1,y2,y0,y3,y4,y5],[y1,y0,y8,y3,y4,yd,y5],[y1,y0,y8,y3,y4,y5,yb],[y1,y2,y0,y8,y3,y4,yh,y5],[y7,y1,y2,y0,y8,y3,y4,y5],[yk,y1,y2,y0,y8,y3,y4,y5],[y1,y2,y0,y0i,y8,y3,y4,y5],[y1,y2,y0,y0i,y3,y4,y5],[y1,y2,y0,y8,y3,y4,y0p,y5],[y1,y2,y0,y3,y4,y0p,y5],[y01,y1,y2,y0,y8,y3,y4,y5],[y01,y1,y2,y0,y3,y4,y5],[y5k,y1,y2,y0,y8,y3,y4,y5],[y1,y2,y0,y0q,y8,y3,y4,y5],[y1,y2,y0,y0q,y3,y4,y5],[y14,y1,y2,y0,y8,y3,y4,y5],[y14,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y8,y6,y4,y5],[yc,y1,y2,y0,y8,y4,y5],[y1,y2,y0,y8,y3,yg,y4,y5],[yr,y1,y2,y0,y8,y3,y4,y5],[y1,y2,y0,y3,y4,y19,y5],[y1,y2,y1P,y0,y3,y4,y5],[y1,y2,y5l,y0,y3,y4,y5],[yt,y1,y2,y0,y6,y4,y5],[yc,yt,y1,y2,y0,y4,y5],[yt,y1,y2,y0,y3,yg,y4,y5],[yr,yt,y1,y2,y0,y3,y4,y5],[y2T,y1,y2,y0,y3,y4,y5],[y1,y0,y3,y4,yd,y5,yb],[y1,y2,yM,y0,y3,y4,yd,y5],[y7,y1,y2,y0,y3,y4,yd,y5],[y1,y2,y18,y0,y3,y4,yd,y5],[yw,y1,y2,y0,y3,y4,yd,y5],[yw,y1,y2,y0,y3,y4,y5],[y1,y2,y0Q,y0,y3,y4,yd,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1:LN true stop_T 9 stop_d_9_1:=lSF (nl:=450) (nx:=stop_x_8) (dH stop_P 7629 71 [0x2032e0b22e0ba02032ebf0c2e030023220e12e10e22e00202020209220fd0862208020bd020220822092202e102e1022002e702020e72200ca0d2d2002e00fd,0x14485580e3f0cfd1458008f0c0020022332e1332323323223ba3232e032ba2232323232b422b42232332323232e2b02b023e3a3e22233fd1463e1ba2ba200a3b,0xb0b4030b43303ab40e13a30e2a0a3e00e23e003e00e230303e0bb03e103303e103030e2f700fd14403303e10a30335e0395e139113e1113e51e0331e13b73033,0x121b2101332f0cba1551531e2313115511511311312bbba131213e015313535e3115501210521313153133133131f0c13f0c35533f0c113e00f0ca13103e1511,0x5501210521338803112ba882ba110312131312801282101f0c3801383108012821013e393b83e09113e111883e1881e0881e1881331bb31e2818113311bb1131,0x1313318338f54fd097fbaf5481181318133133131f0c13383838f3a118381183af120b90fa60a0b90a3fa80a3c60b90a0a0b90aa0ad0b20b2d0b703f23d0f260,0x3e103ad0a00a3ad0c4ad03d030fa9030e6f0cf390f0cfd1450a300d0fd14630a3f0c3f3a0e13e00d00d03ef80a3e3fa73e0b23e7d83e0b23e0b73e1f273e8f27,0x3e5af1ed8ad8f0cd8f0c3e7af1eaf1e16161e2631361651631165116312512151351491949446644965694541144712174213131151165635115113131515135,0x6655865685355115e035de1515535f0d1e0411665171567481e168658fd14817131513678b01221163e0631bb1bb9965e0696553863e0681e0b281e168608a13,0x1310136fd1498fd14a16161e26313616316313b2131313319919595966591199013109b2131311651151131131313131336633b2113e003a13103e0f0e511660,0x13106b01b231b41e0b481811b23818181811c2313191e2831381313133199183989b19b1811813181313131131838383118381181b413131b48b4138b11b4133,0x8b913831b98a138b0131b7131b4131319113113181813131e2399b2183989b19b181181318131311b213183838b1118381180b480838308800b4838b40305380,0x38e105050e2b40b10b40a0b400b4005080330035fd14b530a055085580b9030b9030e2a808b10330a8b20b48b005b20b287b423732b47b47b07b07b473b0faa7,0xb0337b983738b97337b08b27b48a7227232328282737232828727272727b077b0772728338377b0855887738b18e0b187b05b271231231b4131b4131ca1e0f64,0x131312121e123312fabb4b11b4b72b42b722f712b12b4b7112b7131dc1f7213b8b913e01b92a1b02b01a1b71b21b41b41313121fd1501e1b8223b8b1113b1511,0x21313131311331b43131b4133b1131313131e23313b41dc1b43e3dce1b711b713313131313131e0b73b913e01b9331b0331a131b2131b43e2dc1133b711b7121,0x71ba1e0f8b13131731231b4131b4131e227172727e2b41b01b47b071121313171b0131b0131fd1511e1b0773b0b9b0c9131b933b0ccb7dc113dc7335b7117b01,0xb71b01b21b40b413031b40b40d70a0b4031fd1520a130b903030b90330b41b00b21b703101e103100331031e10dc010e610b703100a101e10e2a103dc0a10ab7,0x19e1112fab22119b1191313199893112dc2823119dc3b913e01b93312e01dc122123123191e09119bb231123931313121212191291b419b41e29292e0b82b129,0x1e129b4b413131213113113982393282fd1532b82ba2b8981e12832233b811335112655602b82f7162b4b80b06b86dc6b86d560beb86b8be0606767606803617,0xb06873610dc2e16266ba6e0f352626e31636163226522562b8b4b16b42b422b4ba6b42b82b8b8b42b8b4b826be6be6e216b8616fd15465b16b8e066beb886368,0xbe3b8b855beb86b4b45656586151682083b871b0201ab8783212323212b8b821b8f732b8b8128b8323b882b4b4285121585e0b402e1b40b8e0dcb8e0d6b80b8e,0x20b802727b802e5cad62d6f362b82b82e355225b42b42b42b422b42b82b4bab42b42b8e1d622f25b85b15b8e022b8e055b8b8525215567126217131313136313,0x63136317671a6833117b0687311badc1221616131e03161616316311babb631163e012151251231323226622b46b86b42b851121313113116ba63ba113113366,0x33863683e0f7411331e05116581e16860831fac1dc101a63831163e0631bb1bbb2b46b8f25b86b46ba33863e0681e0f2581e168133601fd15063101313131360,0x136310601b0631013ba1616131e031616163163131313b213313e1b266f25b211b21313116ba11311311336633f531133f2511613e0131131e033131313113c2,0x1313131e03131313131b4b1bb11b41313313e1b2b1b2b1b211b21313131313b73e2b11133b111b111b73bb1b4131b41311b7b481811b73818181811338181131,0x31133818181811313131e031818131313318338b1b8b1b81318131383831b2b28b91b18b71b91b71dc1b71c68b91b78b71b98a1dc8b71a1c4c413131f261e0f8,0xc18b71b7813131c41b21c4b21b8b218b8b88b2b8b2b881b118b71b7181f741f5311b111b78b78b783381188313138318381383831381838383b7133831b1831b,0x213131313831dc831dc13d81313131e031313131313b21331b2b8b2b881181313113113811824242e492e0bb42e132e54422442e032242422422c22424e02424,0xe024542b422b42b4939b924429449422b42b942234242424242454245422b9422342424242424542494224425544554e12e0b3223b32b3223b32b39b32b39b32,0xb322b4b3922b3922b32e0b32e0b39b32b39b32b32e0322b32b32922b3b32e132e0bb2232e8b3b329b329b32b32b322b32b32b322b322b3b32b39b3b392b39b39,0xb32b32b3e2922b3922b32e0b32e0b39b32b39b32e299b3b3992b3b322332b42bb232b493239b42b49b923932b9232b0232a932b2932b72232bb223323923323b,0xf2232bb22bb923392929292e29292939bf92239e1bf223bffd1599933fd15a2922d52d52e2bd2b82e33223252b8b0e0b8bdbdb8d522fadd53fae223fd15dfd15,0xeb855b8b82b822fd15fa22fd1602a2bbd7bb2232a52b15b12b822bdb822b8b8faf55b8f752b1b1525252b15b121e22121bd1b812121e331139b2b21bd1b8121f,0x761e23b11131b19292e0f3b2f7729fd166b711b12b72bbb1bb1132b7b822bdb8f4cb1fb011f4cb8b1b8b111b8b15f3c11b122b11b112f55b1fb11b1b1742472e,0x44242e57272e17272e144277377424227474772727722b17272722f787427547e0939329272e1bb294492c0422342422fb27e027b042422b1727b0727b4422a4,0x542454227722b9727223554455722474745724972023fb33fb4032bb2bb090fb52fb6020f039b12e0009b42b02b0002a9f039b10b903030b90990b89909fd171,0xb802320323292ba232ba230320023203292300300232330e3fad0f03002f760f0320e1390092e0929e10023930e090a2b029b0fd172009fb72b29b22f790e2f7,0xa903fb8020212191312b39112fb9b32119b1199b389b4112b2b382b7119b19b91993199b81292191991931b391e39311b3913131513119113191b391e2b39b39,0xb39b8b399b31e1b3b399191919191919199b3893b3998b399b8b399b8b398b71e091b1b38b855399119e0119042402b322b302424202b324242b320220044024,0x42009004202022bb022b1024220e322fd15f0202042094094242090e19b30042409b344b3422b009020902022094209420042b3900422fd17842020a49424942,0xe29409909404202202fd09d290b4232b4030a200220292fd15302020b40bbabb0b4a030e3d7a0a0a0202032b1230b40a9002fb220a9e10b903030b90aa0a2b2,0xb22b70e2a90afd1790a202fd17a742472e44242e5772e07272e144277b077424227474772727722f787427547e09b89c027722f032f0394492c0422b842422f,0xd178727b042422a4542454227722b972722355445572247474572497272272ba2ba2bd2c027722b4737b423252b8727272727e2b0b072f3b7b02c0bdbdc0b077,0xb0b0f03b0b855b8b077b0b0b9737b9b03c0fbc55b8fd17c7b0b057575b77b05b27b072e072e0722b17272237272b3972b39422a72e03f1a72e0b9f0f72272497,0x249742472b322b3b324242b32e37722442779774242274747722fd16072727427947e0b39b39b372729b344b3b3942b394242727b0422f924942494227729944,0x994974727b423732b47b47b0737b4739b17b4937b9b0b03cc73b0b0b9c97b0b07b09b27b09b772272ba292ba2da2772292ba7272727277b077b072f777b029fd,0x5c9da97b07b0fd1729e1b077b0dafd17d99fd05cfd17e5fd17f797b002e1fd18002e1bb022fb622b0b0422b00203020b902202490245042402e44242e002200,0x440244200d600424220e320200420540e1b8900440944900422b80e020a42422f92454245420e2540550404b3454b39b392b3b324542b39b384548b392b82b82,0x4422449b399b394949429bb499b142499b34b34e05494e029fd1664942b394949b39b399b39b39b3449b3494b39499b2b3945b394549424245422b3845b39484,0x9454945429b149428b754459944994e185898f62898b4838b4838e258fd13f8e19e18b49b1b7bb9b4b7838598959589b1b79b78b7839b1938b48b798959fb789,0xb198b78b983838b98a5b08b05a8b7b7858b78b78e0b7899842b3242b32422fb9b329b2422b242b3942b3942424242429b3424b32b322b3b324242b32e3442244,0x2b329b3242422b34b34e02424e02494b392b39b39b3442b344b3b3842b394242424242428b742429b124429944994e12b423232b42b7b19b2b22b983238b92a2,0xb02b02a8b7b72e2fbb2928282e282892928292e282b79b728bd98922f798998822bd8b78e0b7829295f1c59b19c6c499c45f1d5c49fd159b9f0ff0fc4f0fb9c4,0x55fa9b899b89b9b19b99c69b1c695f0f9b1595faf9b1599b1b1fb09b19b19b9b99f0f9b9959f7a9e2b95f0f9f0f5b99a5fbc9fd17d5a9b79b29b29b7b955f0fb,0x8f1ab159953e195f1a59b19339935d1539d1355f1ab8f1ab195359393399d8535d893bd553b89939b239b29393395f759b1599b19b199b2b2959fb89e2fd1795,0xfd17c9fd17e5f7d9b79b29b29b7599504540b12c7292845482fd15a0b820024542030440244500c700454550e29025fd181095b1020905095b100425f3c05420,0xe1b8900945490b80440944900459b80e090a425fd182495fd183020a090a45495fd17f00484545480b90505030e254055099422429094272e072e072722fd184,0x72722b1722fd1857229772b0422fd186772b0422fd1877223722b9722425742472e44242e5772244277b0774242274747272722b177427547e09b89d32772944,0x928422b842422fd17a7e027b04248424542277255445542724297227232323232737232b4737b423252372bb7b02727277b077b07b47b07b47b072723e3773b0,0x337b07b4b0a355bbb073733b0b9737b933c0fd188553fd1897335fd18a757b05b77b05b27b002200b4232b4032323032002320325230b40d70b40a02020e3d70,0xa02020b42b00a230b903030b90330a2b20b22b70330032230355bb0030030a503fd18b0a202fd18c15191b4131b4131e281815131131138b41b11b48b719918,0x598959581b118b71b41b21b7138b913831b98a1b08b01a1331318151bb13113185838b7118b781181c41c61c61c49c6b11b9b91b9b8f7e1c6b9b91a5fd1881c6,0x5a1b71b21b21b715191e23f7e1c6b915131e2b99c69b9b19595959591b119b11c61b9151c61e1b955f7e3e0511513e2131331955913313553e0b11313131393b,0x1133135fd189135fd18b131b2131b715191e25131e23939b239595911915131e15115181c715184550e25b8150e0103455fd18d1153050a00455fd18a15050a1,0x815151804101e10b8100145110304101e1004500c70e29025fd18e095b1020900900120420b8100145110b804101e10b90505030e25105501142212101421713,0x622fd18f672b012131162621162726272116d962116223622b91e042512121212422177122b8122812627b017622fd18c1215121816161e261616161e274277b,0x747472662771141b81d316161e12662551155421e0212330b40ba030b4032303230b903030b9030b00b40b4032b2032ba0232ba0232303200232b0023230230,0x320e6202033002203e10e2fd190303302022f242f8e2bd2b82e652b82e1b8bdbdb8fd19122fd192fd1932f3b2fd194fd195b855b8b12b12b1fd196b822bdb822,0xb8b8f38b1fd19755b1b8b1b8b122b8b12b2b25fd19825b122ab122a2b15fd199b725b12b72d7b1d722a2b75b0b00e4ba02006e10e83010026260e2d70e0b00e1,0xd50ef10fd1910e270ebf030e050e0b80e2b00e5b0010069690eefd19a0e710e0b00e1bafd19b0e12ba0e0b00e2a0e170ebfbd0e050e0b80e16e10e3b00e330b0,0x262600fad0ef10fd1920e9b00e1b00300656fd19c0eefd19d0e7b00e0b00e4ba02006e10e83010026260e2d70e0b00e2d5fae0ef20fd1930e270ef10f030e0,0x50e0b80e8b00b001030069690eefd19e0e710e0b00e1bafd19f0e12ba0e0b00e2a0e170ef1030e050e0b80e16e10e8b00b00026260e0fd15dfd15e0ef20fd194,0xedb00b00b00b0656b80eefd1a00e7b00e0b00b4fd1a1fd1a23fd1a303bafd1a4b4bb0b40d70a0b4b0e00b903030b90a0b00b4030b7b2b20b2fd1a5b70fd080b,0xa0bad5bad50fd062ba00b0b00bab2b2fd1540f03f030d5f030e6b2fd1950f03b20fd062d500b0e10d5b2b2fd1a60e2fd1a7b20fd062fd1a80b00b09656626d56,0x26b86e1be6be6e31636163b86966092b8fd1a990b8b06269b89b16959599b1695b85b8b899b89b8965560beb86b8be06067676061036b87b061736b80fd1aa9b,0x8b86be6be6e216b8616d59b15659b8b866beb886368be3b8b899beb8699569658619168]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2:List (List Nat):=[[yk,y1,y2,y0,y3,y4,yd,y5],[y1,y2,y0,y6,y4,yd,y5],[yc,y1,y2,y0,y4,yd,y5],[y1,y2,y0,y3,yg,y4,yd,y5],[y1,y2,y0,y3,y4,y0N,yd,y5],[y1,y2,y0,y3,y4,y0N,y5],[y5m,y1,y2,y0,y3,y4,y5],[y1,y2U,y2,y0,y3,y4,y5],[y1,y2,y0,y0O,y3,y4,y5],[y1,y2,y1O,y0,y3,y4,y5],[yQ,y1,y2,y0Q,y0,y3,y4,y5],[yk,yQ,y1,y2,y0,y3,y4,y5],[yQ,y1,y2,y0,y6,y4,y5],[yc,yQ,y1,y2,y0,y4,y5],[y5n,y1,y2,y0,y3,y4,y5],[y1,y2,yM,y0,y3,y4,y5,yb],[y1,y2,y0,y3,y4,yh,y5,yb],[yy,y1,y2,y0,y3,y4,y5,yb],[y7,y1,y2,y0,y3,y4,y5,yb],[yA,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y6,y4,yb],[y1,y2,y0,y3,yg,y4,yb],[y1,y2,y0,y3,yL,y4,y5],[y1,y2,y0,y3,yL,y5],[yz,y1,y2,y0,y3,y4,y5],[yz,y1,y2,y0,y3,y5],[yl,y1,y2,yM,y0,y3,y4,y5],[yl,y1,y2,y0,y3,y4,yh,y5],[yy,yl,y1,y2,y0,y3,y4,y5],[y7,yl,y1,y2,y0,y3,y4,y5],[yl,y1,y2,y0,y6,y4],[yl,y1,y2,y0,y3,yg,y4],[y1,y2,y0,yJ,y3,y4,y5],[y1,y0,yJ,y3,y4,y5],[y7,y1,y2,y0,y3,y4,y5],[y2X,y1,y2,y0,y3,y4,y5],[y1,y2,yM,y3,y4,yh,y5],[y1,y2,yM,y0,y6,y4,y5],[yc,y1,y2,yM,y0,y4,y5],[y1,y2,yM,y0,y3,y4,y5,y0j],[yr,y1,y2,yM,y0,y3,y4,y5],[y1A,y1,y2,y0,y3,y4,y5],[y0z,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,y3,y4,yh,y5],[y7,y1,y2,y3,y4,yh,y5],[y1,y2,y0,y3,y4,yh,y5,yX],[yk,y1,y2,y0,y3,y4,yh,y5],[y1,y2,y0,y6,y4,yh,y5],[yc,y1,y2,y0,y4,yh,y5],[y1,y2,y0,y3,yg,y4,yh,y5],[y06,y1,y2,y0,y3,y4,yh,y5],[y1,y2,y0,y3,y4,y0g,yh,y5],[y1,y2,y0,y3,y4,y0g,y5],[y2Z,y1,y2,y0,y3,y4,yh,y5],[y5o,y1,y2,y0,y3,y4,y5],[y1,y2,y0K,y0,y3,y4,y5],[y1,y2,y0,y3,y4,yh,y5],[y1,y2,y0,y3,y4,y2V,y5],[yy,y7,y1,y2,y3,y4,y5],[yy,y1,y2,y0,y6,y4,y5],[yy,yc,y1,y2,y0,y4,y5],[yy,y1,y2,y0,y3,yg,y4,y5],[y06,yy,y1,y2,y0,y3,y4,y5],[y7,y1,ya,y2,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2:LN true stop_T 9 stop_d_9_2:=lSF (nl:=450) (nx:=stop_x_8) (dH stop_P 7229 60 [0xb829fd1abb8b892909b82fd1ac929b80b0955b809b8e090b80975790b880b7917b0587b0910fd1ad9b8b895599d5d59b8e1d555fd097b815351b83b89b19b8b8,0x99b89b19959599b1995b85b8b899b89b899b89b8959fd19c915b891b8fd1a69b8959b15b855b8b885358b83b8b899b8b89e05995589191580550d0f3fd0f4d0f,0x8f08d0f08005500c45f2a5c40fd190b855b805faf0b1500f080b100b9a0b90a0aa05b1b1fd1970b15b10f08f08005500c65fbc5c60fd1a7b855b800f0800f08,0xb90f080b90f08b8f08b10b9b905050b75b20b25b7b8bdb8bdb85f285b8b1b8f28b8f28b855f28b835d153b8d1b8f08b1b255b2bdf2dbdf4ebd55f1ebdd8535d,0x8bd3b855b8b25f75b2b155b2b15b25f7d5b1f7d55b15b15fd19a55fd19dfd19e35fd17c53fd1a0fd1a8b855b85b2b25e2b75b25b25b70e12ba2ba0e45020e650,0x80024450050e9d70e0b00ec5fd1980e85050e65050054450ef7050e3b20070e0b40050e55b00e18b00e12ba2ba0e85020e25080024450050ef10d70e0b00e55f,0xd1990ec5050e25050054450ef7050e8b40e6b2007005b00e18b00b4808f408f8f088005800b4838b4038e105050e2b400b400b40b1b7d70b4b70a05b1b70b78b,0x70b7b700550035fd1ae530b785580e2b9030b9030b7808b70a0b00b20b405b008b08b0b07b423732b47b0b073b0fd1af7b0b037b983738b97b0b08b0b772272b,0xa2ba282827722828727272727b077b0772b77b028bdbd8b077b08558877b08b78e0b78b075b072337232b0723323323232b0772323237b4737b07b4237323732,0xb973237b97b0737b47b42b7732b273727272727e22723e2773e37733fd1b03e1b07b077b0b07f19d6f19d6b0b4737b4b03c0fd063f19c0b077b0f19f51f19f73,0x7b0b07b0b07b47b07b47b07b07b077b07b077b07b0b0ab0c0fd063d6c0b0b077b0b0d6f51d6fd1b1b0b973b037b97b07b0737b4b0b77b0b0b27b0b077b0c0fbe,0xfd063c0fd063fd1b3b07b0775877b4838b4738f588f908e277b08e17b47b07b47b0757575787b077b0775b078b0735fd1b47b0537b983738b97b47b07b07b08b,0xa8b7b78b077b08558877b08b78e0b78b075b0751b8353b815b8b89013b87b8b050b8a971391b8d65b89158b8353b889e058919158955992b8d6b829b89f07f0,0x79b8e1f0755d6b899b89092b8fd1b590b8b0929e2595995b899b19e25590b8b89b8b80905797b809b8b89b89b8959d69d65959b8b855b8e099b8b85995580a91,0x7b0b887b0910ab829fd1b6b8b89290929290955b809b8e090b809757909b8b851b8353b815b8b891b8fd1b15b89158b8353b889e05891915895599d6d69b8e1d,0x655f54b89b19b8b89e2595995b899b19e2b89b8959f549b8959d65b855b8e099b8b859950aafd1b00aac40ab10aafbe0aac60b90a0a0b90b9b90a5b20b25b705,0x50c4f2ec4f650ae100550b855b805050e2b90a0b9a05b105b10aa00550b855b800a00ab8ab1050553b8d1b835d1b8bdb8bdb855b8b8f7fb8f7fb855ab8aa5d8b,0xd353bdd85f7db153f14fd1b35f7df1435b2b25b75b25b25b7b255b2bdf32bdf37bd55ab855b8b25b255b25f7d5b2b15e1a55ab855b85e11332b41b1231b41313,0x13133b913e01b9231b0231a131b21b41b41231b12131e03131312121131b21123b431b42b42e2b4112131312131e132233b11133b1112011001e201e20110011,0x1e901021fd1b7091b2010110110e3fd191090e01001e091e1010bd010b901b201e001e000131e0b200131e0fd1b801101121101ea0e31fd1b910011001a1100,0x1313001001001a11001b01fd1ba0e014171e2212172122117211221e221212121427b01747477272772722f3b722b27277517424221fd0a61c0112112e0b221e,0x2312121fd1bb27722b972722bd5c05fd1bc115e02c02de1212232f0d1e0421127422fd1bd1712772b0425fd1be1e021b272422fd1bf171b0121b2772b01771e9,0x2fd1c01e12b21e4bdfbf1e1b9d11121e2b21e2fd1c11e031e0b21e031e0fd1c21ef017474772727171e321e821e927721da1fd1c31e3da1c91e2313121e221fd,0x1c41e271b01e001fd1c5fd1c6fd1c7fd1c80fd0831fd1c91ca090fd1ca2fd1cb020b29b22e00b90bd0bd0b90110b81101b2b800b2a1b21b2001b2b2fd1ccb2fd,0x1cd02101e10fd0a81002f4f10f701e2ba131b21302f760b210e3fd1920b20e0b2002b22b2b20fd0a81001221121e231b2131fd1ce0e3b2fd1cf100b2b200b2a1,0x300b23b2f0e00100200b2a1b0002b0b2fd1d00e01b413131b49b41b19b71b41b2b2d1b913fd0a931b9fd1d1a1b0fd1d2b01a1b71b21b4131b1191fba11fba11f,0xd0a91d11f6c1fd1421e29b191b19b19b19b1fd1969b1b191191fd0a91d11fd1bb1fd1ce11b21b21d1fd0a9d1fd0a9b1b111b1e011b1b9c4c4b9c4f41c4f93b9f,0x3df3dc4f3db9c4f6dc4f39c4b2b2b1b9b1fb0b9b1b1b9e2b1fd197b9b1b1b2b1b1b9f3df3db9fd1b9fd1bcfd1c3fd1cfb1b2b2b1b9f3db9f3db1f3db1e0b2b2b,0x1b102202f422f660cd20052002202e102f3c0b120e2b40fd1d30b4b1b100b40fd1980b4b102b7b70cdcd005500220b122b10b900b90e3b120b8b10b2b25b0b00,0xb12b002b0b1fd1d402202f332f670a200b4232b4030b42fd1202b40a252b102020e2b40b1ad70b4a0a0b40b1a0b4af0a0a02020aa0032fd1d5230a0a2fd1bd2f,0xd1c40ab155b10b9030b9030a0a0a0a0a50ab10b2b20a2b20b42b00a2b20b22b1b4e2f59b4f68b4fd067b4ab4fd1d6b4ab4b2b4b1b4b1b4b1b4b1b4ab4b1d7b4f,0xaab4b2b4b2afd067fd067aafd1d7fd1d8ab1b2b2b1ae2b1b2b2b1b1ab2b4b17b423732b47b47b07b07b473b0fd1d97b0b037b9b0373b0b97b0b07b05b0b2b17,0xb45b0a72272ba2ba2ba2d32ba7b07b02ba252ba72f557b0272727b07b07b07b07272d3f80f80d3b0fd1ba7b07b0b0fd1d0b155b1b0d37b07b0b0f80d3b155b1b,0x15b0b1fd1d47b05b0b27b0b0bab0bab0e2fd1dab0fd1dbb0f80b0d3b0b2b1b0b1fd1d4b0fc5bab0baf43bafc8d3f80bad3bab2b2b1b0b1fb1b0b1b1b0d3b0d3b,0xb2b0b2d3f80f80d3b1b2b2b1d3b1b2d3b1b111b39231e20203b399b2b329b7090311b39b391100b39230e1b392b00e3210021fbb12091e10d21002101e10902,0x9fd1dc099b2020b3010e711001122080bd090809b208190918091029212091e10e39fd1dd1009900100242e042e0422422f5142234223422c0427e142422b772,0x7b0727b0422b27e14472e67272e17272e1442747474747e222b27272722fd1de77427759fd0ac9c029272e1b22944927722872722bd5c05fd1df445e07224274,0x27428b772429b2721123422b21123422b7121212121272127212912e0bdcd12e08b772212129b212128b711b32421e4b39421142b3942b39427e1427e014171e,0x221217121e247174747e31e071191912722921e127729da9fd1e0119e0421127002a9b29b2009b22fd1e12b702fd1e2fd1e3fd1e4fd1e50fd0862fd1e62ca090,0x202092e0080bd0bd08099089909b282ba23232b22b2b2239b22f79930093230e12b02b00e32202fbb290fd0ad2002f9f20fd144292b202020e72b200b20fd0ad,0x90092e0929e10e3b2fd1e7900b2b2002002c4b2b7b2b2b1b1b7b2b7b2b9b2b1b7ccb9b7b2b7b2b9c4c4b9c4f44c4f94b9f3ef3ec4f3eb9c4f6ec4fd145b9b1b9,0xb1b9b9f3eb9b1b9b9b1b9b1b9f3ef3eb9fd1ddfd1dffd1e0fd1e7b9f3eb9f3e2e2b7b12b22b2082008b2b7b12b00b402b2b02b00b202202f452f950820082002,0x2002020e2b40b70b4b700b400b400b7b70055002200b900b90e3b2b20c2232c20323290b4232b403032002202923032bb0bb230330a03030a0a0d70f0a0a0fbd,0x2fd1b70fbd2fd1dc032b1230b4039002209e10b903030b90a0b00b40a0b72b20b22b70e2fd1e8903fd1e902023e1c23c23e2a3c23c23c233bb3bb3e2bb3a3bb3,0xbba33aad7f0aafd1eafd1ebfd1ecfd1eda3a3afd1ee3a3fd1efafd1f0afd1f10b43a3f0503aab4bb0b40d70a0b4b0e00b903030b90330ab2b20b2ab703ba03e1,0x330033b003ba3b230bb030e6b20b2033003b0b033b03b23bb0e2a303f0e0b00b01b413131b48b41fd1f28b71b4131b21b7138b913831b98a1b08b01a1331319,0x1e28181313113113199183989b89b8811813181bb1a13113183838ab7fd1f311a8b78a11a802200320032007702772252300a0b00e770702020e2ab0b0ab0fd1,0xf4050a0e27030a503fd1f57330707575703100a1c61c40a1e103a1a003101e10b90fd1e8afd1ee0b9ab10a09010e61fd1b909fd1dd1ac90b90a0a0b90aa0a1ab,0x2b10b21ab7fd1f30a10ac6a1a0a1e10e13e0010a1331933913e21313313e3a1319131313131e23131e239fd1e93fd1ef9b23b11319919fd19a9a911913e1f0e1,0x31b2131b733fd1f513e01e1a11fd1f6011001e201e2011001101e901021fd1f0071b00101010e6101001100191e0010a010a01b001e001e3fd1f701101171101,0xea0e211011001a11001313001001e0b010e011636311007b06b0006b0afd1f8116d96b01100b0363001e00e1610021ba120a1e1061006101e10702afd1f107b0,0xb00202010e2900900102177080a0a080ab0081505180a106b07170a1e10e2a10afd1f600110012332b42ba232b43323e02b43b923e02b9232b0232b4332b2332,0xba2232ba22332332332332232b022ba323e02323232e2b02b023e2223e32233fd1f93e1ba2ba22b473237b47b0b0237b02a7b42b973237b97b07b0737b42b77b,0x2b27b072272d62d62bd2c02772252b872f787b02727277b07b077b0272fd1dec0bdbdc0b077b0b855b8b077b0c0fd1fa55b8fd1fb5757026a3fd1fc036a2ba0,0x70202070c003030c003e00a65056fd1fd0620626ba626ba06200636036ba636b0632626002200620e76b0007b00202003a6a0e030a637b06bb5565c3fd1fe0e3,0x6300330a503fd1ff63e006065fd2006b05b26b00aa02a0e6ab0b0ab0b1050a02200a2007b070a2772252ba0e670702020e270b00a50afd2017b0b00707575714,0x191e231314515311451153115113125ba1512135fd20214919494e394549454114471217421313115115e0b2513515151bb554455b745455355115e0c05de151,0x5535f0d1e04114455fd2031715475b0455fd2041e051b245455fc0171b0151b2475b01551213131297129217155c3c013e01c0c3a117b05711afd206c38aa117,0xb0587b011fd207b113315191e231315313311531133113113199195959595995b8995b89119131311bb11c3fd1fec3bbfd1fe1315135dd553dd8535833ddfd20,0x8113fd2091e051155fd20a8b71e0fd20b1b158c055c0d0c6d0c6c0deded0dec0d05fd1265d0fd146d0c45f465c4d0fd1f9d055f74c05c05c05c05e3b95fbc5b9,0x5fd1fa55fd1bc55fd1dfc0dec6c0ac6a5c6ae2c655fd208c05de5adec0b95de5b9dee1f0d5c9c65e2b75b25b25b73e255f143e255f0d335d153f0dd1dee0f1e5,0x53e2f1e53533f1ed8535d833f1e55335f145e3b25fd17c5b25fd1fb5e133fd1f553fd1fffd201fd1fff0efd201355fd2095335e2b75b25b25b704402ba2ba0a2,0x245420307570a2875782ba244504040e27025fd20c075b002050050e07500750420420aa00345450a0a0750e254450c00505030e375005a054055055455fd2,0xd7e1557750577487545780213051207020207051fd207051305053f0d0505c0de055455fd20e17704101e10a1007510a1175112ba1e104010e7750075012042,0xa10010110e21e100500a0075005a0510551e00517e05451e17574472ba2ba2ba2dd27572ba224542532875782ba2445747474747e3425fd20f775b042757575,0x75742742ddfd0afc7dd5c7575e1345455a5fd200554545fd20a57755c04545535875785f045544554577457e055477477455b27e25b045778b0858b08c78c78e,0x258ba8b4838b4838e1b05b0585b085e18b45fd210b7fd2115b4b7b18b785fd1be58b78b7b78c755fd200835fc0538a85fd20458b7858b78b9838b9838b78e0b7,0x8a5b05b28385b058b08b0b01213151217421277151fd207151315e03f0d15e0c0de15771745455b717714171e2ba1dd17512ba1175112ba1e247174747e29757,0x9757121421fd0b01dd115115e0b2511511fd20b57755d175755fd0b05511551e041717745171b0775b07b423732b47b47b07b07b4b0b0fc17b983738b97b0b08,0xb0b772272ba2ba282827722828727272727e22728b7b78b077b08558877b08b78e0b787577232737b4232b4732329232327722923733732723727277b07b0772,0xfd1c07b02732b17b4237b923732b97b47b07b07b07b02b27b02b79393977b09e1b0773dafd213993fd21457977227232323232737232b4737b42325237272727,0x27e2b47b07b47b072723e3b073b0e0ab0355bbb0773b0b9737b933c0de553f0d73357575b77b05b27b015191e281815131b4131b4131131131991859895958b4,0x1fd2151b48b781fd1c118b71318151bb131b2131b713113185838b9b7c9131b983b7cc8b7118b78a1b01b28b081b018b0133b0b0afd1f47272077003b070b07b,0xb0757503a02a0e633050a02200320077025230e62020e2a503fd21607071c41c61c61c41b99fd2131c69b91aa1b9c9c6c9fd2171c9dac9b9c95c6de1b71b21b,0x21b715191e23c91c9315131e29919595959591fd1c319fd1e01c91da1a5c6ac6a1e1da55a3e0511513e1fd21813e1cc13131313139fd214139b213353f0d131b,0x2131b71331955913313553e0c915191e25131e2991959591191353e0fd2161e15115181ba15180075150e455acd15050a455fd20e7551815151804101e10a100,0x145110307101e104010e27025fd219075b0020900900120420a100145110a00750a01e10da0505030e2510550117e017101771e0fd20d01e001e00102010701e,0x1e00101330101dac90151e80019110e411acc11010a1151e501101e1011001101e101010e6110120110e0110101e10e21101101e171003a00336a3bb6a3b40,0xa0fd21a0a0f0b6a3030303030330a6fd21b0a6fd21c0e2633bb00636363630063e00e163e06a03033bb633bb6300633fd21d00636363630063e00e163e06b003,0x33fd21e633b26303060e6fd1c50fd1e20360036a63363630e2a30330606]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3:List (List Nat):=[[y7,ya,y2,y0,y3,y4,y5],[y1,ya,y2,y0,y3,y4,y5],[ya,y2,y0,y3,y4,y5],[y7,y0r,y2,y0,y3,y4,y5],[y7,y1,y2,yC,y0,y3,y4,y5],[y1,y2,yC,y0,y3,y4,y5],[y5p,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,y3,y4,y5,y0h],[y7,y1,y2,y0,yD,y3,y4,y5],[y1,y2,y0,yD,y3,y4,y5],[y7,y1,y2,y0,y3,y4,y5,yX],[y7,yk,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,y6,y4,y5],[yc,y7,y1,y2,y0,y4,y5],[y7,y1,y2,y0,y3,y4,y5,y0j],[yr,y7,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y02,y3,y4,y5],[y1,y0,y02,y3,y4,y5],[y1,y2,y0,y3,y4,y1Q,y5],[y30,y1,y2,y0,y3,y4,y5],[yk,y1,y2,y0,y3,y4,y5],[y1,y2,y0Q,y0,y6,y4,y5],[yc,y1,y2,y0Q,y0,y4,y5],[y1a,y1,y2,y0,y3,y4,y5],[y1a,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y2Y,y4,y5],[y1K,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5q,y5],[y1,y2,y0,y3,y5r,y4,y5],[yk,y1,y0P,y2,y0,y3,y4,y5],[y1,y0P,y2,y0,y3,y4,y5],[yk,y1,y2,y0f,y0,y3,y4,y5],[y1,y2,y0f,y0,y3,y4,y5],[yk,y1,y2,y0,y3,y4,y0A,y5],[y1,y2,y0,y3,y4,y0A,y5],[yk,y1,y2,y0M,y0,y3,y4,y5],[y1,y2,y0M,y0,y3,y4,y5],[yk,y1,y2,y0,y6,y4,y5],[yc,yk,y1,y2,y0,y4,y5],[y1,y2,y0,y6,yg,y4,y5],[yr,y1,y2,y0,y6,y4,y5],[yc,y1,y2,y0,yg,y4,y5],[yr,yc,y1,y2,y0,y4,y5],[y1,y2,y0,y3,yg,y4,y0d,y5],[y1,y2,y0,y3,y4,y0d,y5],[y1,y2,y0,y3,yg,y4,yj,y5],[y1,y2,y0,y3,y4,yj,y5],[y1,y0,y3,yg,y4,yj,y5],[y1,y0,y3,y4,yj,y5],[y0e,y1,y0,y3,yg,y4,y5],[y1,y2,y0,y3,yg,y4,y0k,y5],[y1,y2,y0,y3,y4,y0k,y5],[y1R,y1,y2,y0,y3,yg,y4,y5],[yr,y1,y2,y0,y3,yg,y4],[yr,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,yg,y4,y0j],[y5s,y1,y2,y0,y3,y4,y5],[y1I,y1,y2,y0,y3,y4,y5],[y1,y5t,y2,y0,y3,y4,y5],[y1,y2,y0,y13,y3,y4,y5],[y1,y2,y0,y3,yg,y4,y5],[y06,yr,y1,y2,y0,y3,y4],[y1,y31,y2,y0,y3,y4,y5],[y1,y2,y17,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3:LN true stop_T 9 stop_d_9_3:=lSF (nl:=450) (nx:=stop_x_8) (dH stop_P 6555 76 [0xaabbbb0a0fd21f0a0f0baafd1fc0a03030a0330aafd2200aafd22103fd22203e10330033a03fd2233fd22430fb3030e6fd1c60fd1e3033003aa33a3fd2253fd2,0x260e2a303fd2270a0a3e1f0b3e0bb3ef10a3e0bb3e0bb3e0bb3e0b43e0fd2283b43b43e4b93e2b93a3e0b43e0b73e0b23e7ababaaf0bfd1c7f0bfd1e43eefd22,0x93e1abaabaf0b3fd22a3e6a3bb3fd22b3fd22c33fb4f0b3a33aafd19bf0baf0bfd1c8f0bfd1e53e2fd1fc3a3fd22d3fd22ea3a3afd22f3a3fd230afd231afd23,0x2aabbf050b40fd2330a0b4aaba0a0a0a0a0aa0aadc0aafd2340bbba0bac2bac20abba0a0abba0ababbbabb0bb0c20e6fd1c90fd1e60aa00ae1c2ac2bbc2bb0e2,0xaa0afd2350a0a0e1fd21afd21f0e12fd2330e0a0e0a0e2b40020eb50e0b80e430ba006e10e3f6f0e026260e2fb50ecfd1ca0e3b00e030ef10b20e0fd1e10e6d5,0x656fd2360e6fd2370e22200b4232b4032d52d50bd200220252b80aa02fb60f0320e2a0e0a02fd1cb0f0320b42b00f03230b903030b90a0b00b4030b72b20b22,0xb70bdbd00220b855b80e2fd23850b8fd23902020b48a3f05038ab4bb0b40ad7d70a0ab4b1aafc00b903030b90aa8ab70b8808c78c708800a808e10b80b80e6b8,0x80aa00aa08b2b280e2a808b70b208016afd21bfd2200a1a1dc090505096550a0a0a0a01100b2a001b26b26ab2b706101e1061006fa110a1e2ba131b21309010,0xe6109001b2009b20a10016511511b211fd23a131b0131fd23b0e2b210b2b200b2a1300b23b2f0e001006001b0006b00e186afd21cfd2210a6a8fd2340b20b80b,0x80b26afd1fd6b2e0080a0a080aa008a6b200b2a06d906e2ba636ba6306a006fa260ad96b260fd1710600fd23cfd23d006fd1e10e6b20b2636fd23e636b00a600,0xa6a6d9a6b2fd23f6f02fd24000a3630e16b06b00e7ab20afd2410060068b88b28d98d98b4838b4838e2fd1278a8e1b2b8b2b88b4b8fd242b8b48b78b8b88b2b8,0xb2b88b8b8883b7fc1b238b08b7b78afd1fdd9a8b2fd243b28b78b983838b983b2b08b0aa8aa8a8a8b78e0b78ab2b2a8113fd2253fd22d331bb1bb995e1995e0c,0x3b73e1fd0b1b71e0b2b21b21b211b2fd23fb2fd243b20b2a1b01b0101b2b2fd23eb2fc115191e23131531331131131bab2bb131b213b2fd24419919595959591,0x19901b2109b21313115511513b2131b21bbb2fd0b1553b2b2113b2b20b2a131033b2f0e511550b2a1b0105b0b2fd245133c308a1fd23b1b1101b2c3b08b0113f,0xd2263fd22e331bb1bb99fd236b8c3b899c3fd1febbc383e1f0281e0c381fd23a1b111f02fd2408b71ba13131ba901fd2469f79101b2b2c3013e010c3011b0fd2,0x47c3b0110a13313191e23131331331131131991939f029fd19c9f549119131311c3fd1fe11bb131b213b2f023f023f02fd248113fd249f0211f020ae0fd229fd,0x22f0ae0c4f260b90fd2380a0b9aade0b90a0a0b90aa0ab2b20b2ab70f2fc60c6e10ae100af50a0ac6b2b2f530f7a0c60e6b2fd1cf0b2fd1e70aa00ae1c6ac6b2,0xb2fd24800a00ae0f0e0b20a33f0ed133ad13e2f0e3b23e2f0e3ae2d83fd2273fd23033c2fd235d8f27b2b2fd237fd239af7db2b2fd1fffd201f0d3e0ab7b2e1f,0xd241b7b23c23e2a33c233c23b233fb8b23b2fd19db2ab2e133fd1fffd20133fd2163b23fd249ab2b2fd24a016abafd2310a1a1ba070202076770a0a0a0a0110b,0x211016b26ab0fd1f806101e1061006b010a1e2ba131b01302010e6102001b0007b00a1001671171e231b0131fd23b00b000a0b210b2b200b0a1300b03b0f0e00,0xb2006b06b0b00e06b0afd1f76b063636ba007b06b000636fd23e6b06300b0363006b0b00e126abafd2320a6a2ba07020207677080a0a080ab00865056806206e,0x1062006b060a262602060e2b000b0002020a600a676b07656f020e2a50afd24a006b000b22c2232c22323292b4232b42323232e2923932bb9b1232339b723932,0xb72b12fd1a92b12fd1b59b72b19b12b7932b1239b49393922bb9e2b923932b92a2b02b02a9b72b29b42b7b8223b8b1993b152923e1c23c23e2c23c23b73c233b,0xb3b13e2bb3bb3b13b7b733b7fd24bfd24cfd24dfd24eb7b1b1b7b73b73b7fd24f3b73fd250b7b1b1b77227232323232737232b4737b4232523727272727e2b47,0xb07b47b072723e3773b0337b073b0a355b7b073733b0b9737b933b7fd251553fd2527335b7757b05b77b05b27b00b43303ab40b40d70a0b403ab00a330b90303,0xb90330ab2b00b2ab703c203e10330033a03b73b230bb030e6b20b2033003a3303b23b70030030a303fd2530ab20ab71b413131b48b41b18b71b41b2b28b9138,0x31b98a1b08b01a13313191e28181313113113199183989b89b8811813181bb1bb131b213b283838b7118b7811813191c41c61c41b71e28b71b7813131e2b99b1,0xb7fd24f9b9b7b11b719918b8989b89b881b118b71b2b21b98b71b78b91ab7fd2511b7b7a1b7b71b7b71b781c61c61b1b21b21b78b78b78338118188183891383,0x8313133813838383b71319131313131e23131e239b13fd2509b23b11319919b89b88118133133fd252133fd25313b7131313b21313811813e0b41b1331b41313,0x131b43b913e01b9331b0331a131b2131b41b2331b1331313131313e013e01bb331bb331b1131b21313313e1b2b1b2b1b211b2131313131e13e2b11133b111b13,0xb13b23e6dc3dc3b23b13b1b23b233b1b2b1b2b1b2e13e2fd2023fd2443b23b1d13d13b1b13b23b1b1b2b2b10550c7e10aa00b4535b4030550c755b105050e2b4,0xb1ad70b4ab10a0b200b2005050aa0035fc0530a05fd20350ac755b10b9030b9030e2a50ab10b2b20a5b2035b005b20b257b423732b47b47b07b07b473b0fc17,0xb0b037b9b0373b0b97b0b07b05b2735a72272ba2ba2ba2ba2772252ba727272727b077b077272d9fd0b2d9d1b07b07b0fd245d955b1b077b0b1b155b1b157b05,0xb277227232323232737232b4737b4232523727272727b077b077b47b07b47b072723e3773b0337b073b0a355b1b0773b0b9737b933b1b1553b173357b05b275a,0x7b05b27b005503e103300b4535b403053503c255305050e2b40b10b40a0b200b2005050330035b0530a035530355b10b9030b9030e2a503b10330a5b20b25b00,0x5b20b251e0b71e031e2b4181e081e381e081e081e081e791e881e231e83181e081e881e081e081e081e431e231e1b38b38b39b391ef108e11e8331331bb91131,0x311831381331bb31b71e038b4138fd2541b41b41313138b913831b98a138b0131b7131b413199183989fd1ab9fd1b68118131813131e183838fd255118381181,0xe79b7112b71e2b41e1b81e0b81e0b81e021ef2181e4b39b38b39b8b3991ec81e031e0fd2561e0fd2571ef70858b81e82121b4131b4131e2bd1b812121e12b7b7,0x12fb99b119292e0fd1ac2b129b7112b71b41b21b113b8b913b831b92a1b02b01a1b71b21b4131bd1b8121fd2461e1b822bdb8b111b8b151121e671e021e3b71e,0xb71e1b7b7117b01e2a1ef31b39b38b39b39191e291efb0858dd181b71e231cd1e481ed2171e2ba1ba17121b4131b4131e227172727e2b41b01b47b071121cd1,0xb717b01b0fd247131b0131b11e1b077b0b0b9b0c9131b9b03b0ccb7fd25811b7fd2597b0b05b7117b01b71b01b2131e601e09101e0b01e101e0b710110a1e1b7,0xb71ef219191e3b39b38b39b391ec31e081181ef708dd8dd1e90f30100b4131b4031e10a100a101e10b40d70b40a09010e6109031b10b2130b903030b90aa031b,0xb21b70a100afd20610a1e10e2a10afd25a0a10ab71c41fd2551b71c48b91b18b71b91b2b28b91b78b71b98a1fd2588b71a1b7b71b8191e28b71b781fa31f3a,0x11b111b719918b8989b89b881b118b71b7b71b781fd2081fd2481b71b21b1b28b78b78b7b781b118b7831b7138b718818b88913b781b78b78b78b7b71d813131,0xd88b21b18b71b21b2b28b71fd2598b71fd25a13313191e231311311319919b89b881181fd2091fd249131b213b2811805808f5a8f9608a8a00a8fd25b8c40a05,0x808e105050e2b90b1afd25c0b9ab10a0b200b2005b108b70aa00a5fd25d5c60a055085580b90a0b90a00a00a8ab70b2b28ab75ab20b28a8c48fd25e8b78c48b9,0x5b18b75b98b7b7fd25f8b7b7c68b98b78b78b95b2b28aa858d38f5b8f9788b78b78858d08e1d35d3585d385d355d3585b158b78b7b78a55a85b158b785b78ab7,0x8b7b78a5b25ab28e258b88b78b7838b7838b785b78ab78aa858b28f5c8f988d8838d883858a8e1b25b258b25b1b7fd2605b2b7b18b75b255b2585b158b7835fd,0x261538b7a55a85585b2b28b7b75b1b25b28b7838b78b7838d883838d88b25b18b75b283b7fd2628b7b735b2b28b7b78e258b88b78b785b78b7b78b7b7858b28f,0x5d8f69858f1e8e1b25b255b255b258558fd1f655fd24a85588b75b25b1b204408e2fc908e10080a48080300440e288448804040e28058fd2630b48fd264080b4,0xb40e045004804504808800845450804408845458e0448080808080e3480088084088085488b4488004500484580848484848488b48b48338338838388a5833,0x8338b78e03b45b4585b48b45b458b453b4b48fd26585b488338355383535383855885838b9838b9838fd25b8e038a53538b485588b7838b4830e0508002f472f,0x990e45020e65080024480e050e050e8a0e0b10e0a0e0a0e2b10e65fd1d30e18b70e45050e65050084480ef7050e3b40020e0a0e4b40050e55b10e18b00b12f2b,0x2f560b12f812f9a0bd2002200b4232b403252b80b12fd1810b12fd18e0a0cd0b10a0b4a0d70b4f0af0a0a0aa0b72b10b12b70bdbd00220032fd182230fd266b8,0x55b80e2b9030b9030b150b8b10ab1b10b00b20b4b402020b72b20b42b08f5e8f6a08800a8fd2638f560a058005808e10aa00a5fd2675fd2680a0550055085580,0xa0a0a0a0e6a808b70aa0ab1b18ab70a0e0b15ab70a8a05fd1d308b7f56f82f56f6bacdcdaafd133f56af56fd269f56fd26ab7b1b1b7acdcdaafd20cfd219afd2,0x6bfd26cfd26dfd26eb7b1b1b7ae2cdacdafd25cb7ab7fd260ad7d7af0af0aab1ab7b7b1b1b70b4080b80b800b100a0b1ad70b400b4005b108b78f5f8fca08800,0xb48fd2648b40a05808e10aa00a5fd26f5fd2700a055085580b90a0b90a0e2a808b70b2b28b0b05b0b20b28b004408c78c708800a45450a04408845485fd27184,0x4804040e25055fd267055fd26f05050050e04500450450450aa00a0a450a0a00440e28844880a05050a0e345005a054085055455345500450045455054548454,0x548c755f51c7e1acdc7aa55ac7b4535b4fd2723b755b7c75f515a5f515e3b45fd1825b45fd2735e1acdc7ae055ae2b7b755b7b7a55aab9535b9cd3afd25d55b7,0xfd2615a5b05b2535e2b75b2535b0181c715180045150e455acd15050a455fc0004515001815151804101e108100145110304101e104010e29055fd268095fd27,0x50900900150450a100103450a0a004100181e080a0505030e2510850114551510145727207b07b007b07b008708b0ab17b0b002202ba2ba082008200770020,0x20e3a0b000b000b000aa005500770e7ab07b423732b47b47b07b07b473b0fc17b0b037b983738b97b0b08b0a72272ba2ba282827722828727272727b077b0772,0x728b7b78b077b08558877b08b78e0b78b07b05b0b202202ba2ba0a2005200770277202020e3a0b00e37b007b00aa005500770b077b00e6b070b0b00b2b05ab0f,0xd2747b0b01332b41ba231b4131313133b913e01b9231b0231b4131b2131b41231ba2131e0313131231b021131b2112313232e2b0112131312131e132233b1113,0x3ba1121b413131b49b41b19b11b41b0b0d1b913fd0b331b9fd23ba1b0e0131b71b21b2131b1191e2fd0b31d11b01ba1e29919b19b19b09b091191fd0b31d11b0,0xb01b0fd23b11b21b21d1b0b0fd0b3b1b111b1e011b01331313131e0313131a31331131b211b4331b13b4131313131b933133b91a331b4331b4131b21313313e1,0xb2bab2ab211b2131313131e13e2b11133a11ba1b1191e2b4131b4131fd0b41a1fd1341a1e29911b49b19b41b19b19a9b19a91191b2b21fd0b41a1afd2071aa11,0xb21b211b9fd0b4313ab91afd207b013aa131b01b21b7ae2b111b1b1a11b10b4808c78c708800b4838b40305808e105050e2b40b1ad70b4ab10a0b400b4005b10,0x8b70aa0035fc0530a055085580b9030b9030e2a808b70b2b28b0b05b0b20b28b05ab0fd2740a020e2a0a00a00a0ab0727207b07b007b07b00b0707b0b002202b,0xa2ba0a20077002020e6aa00770e22332232ba22332332832382232b022ba82832b4232ba2b423e023e02b983238b92b4232b0232ba832b48332328232e282b02,0x83383223833882238fd25e8e0382ba272277b4232b4732f832fce2bd2d32772252b87b0b072fd1847b0272727b07b07b0b077b0272b7732fd1867b0237b92373,0x2b97b0b47b07b0b0b17b07b02b27b42ad3bdbdd3b077b0b855b8b077b0d3b155b8b15b075b07]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4:List (List Nat):=[[yr,y1,y2,y0,yv,y3,y4,y5],[y1,y2,y0,yv,y3,y4,y5],[yr,y1,y2,y5u,y0,y3,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_9_4:LN true stop_T 9 stop_d_9_4:=lSF (nl:=450) (nx:=stop_x_8) (dH stop_P 405 116 [0x6b06ba6b06ba6b07b06b07b067b0b067b0b06d96b0d936b08b76b08b76b0b08b0b77626e32baba6ba626bafd275fd2762626e2262662766722776272727b066b,0x772726776b76866767668568868b7b76b7886b067676b06855658e066b08b78e0b78b06b05b0b2b0f31bab0bad9bad9bab4fd277bbfd2783bab4fd2793fd27a,0xfd27bbacdbab7bab0b0babab2b2b7b0fd185b0d9b0b4fd27cfd186b0b4fd27dfd27eb0cdb0b7b0e2b2b0b2b0e0b7cdd9b7d9b0e1fd23eb7b7b2b2b7e0b9cd3cd,0x3b7b9d93b0e1fd23eab7b7b2e03b7ab7b0b0cdb7fd25fb2b2b7fd262b7b0b2b011636311697b06b0796b0d9fc117136d967b0b06b083638b71e08b0b71616121,0xba121ba1e261616161e2722771212717272796697711217718dbb71b7881b067176b0181515181db18167176181e08866b08b7118b78b01e0b01]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9:List (List Nat):=((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9:LN true stop_T 9 stop_d_9:=(LNa (LNa stop_l_9_0 stop_l_9_1) (LNa stop_l_9_2 (LNa stop_l_9_3 stop_l_9_4)))
def stop_x_9:=t16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:259=stop_d_9.length:=by decide +kernel
def stop_d_10:List (List Nat):=[[y1,y2,ym,y0,y3,y4,y5],[y1,y2,y0,ye,y3,y4,y5],[y9,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,yf,y5],[yx,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y1b],[yI,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y8,y3,y4,y5],[yt,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,yd,y5],[yQ,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,yb],[yl,y1,y2,y0,y3,y4,y5],[y1,y2,yM,y0,y3,y4,y5],[y1,y2,y0,y3,y4,yh,y5],[yy,y1,y2,y0,y3,y4,y5],[y7,y1,y2,y0,y3,y4,y5],[y1,y2,y0Q,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,yX],[y5v,y1,y2,y0,y3,y4,y5],[yk,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y6,y4,y5],[yc,y1,y2,y0,y4,y5],[y1,y2,y0,y3,yg,y4,y5],[y1,y2,y0,y3,y4,y5,y0j],[y06,y1,y2,y0,y3,y4,y5],[yr,y1,y2,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=259) (nx:=stop_x_9) (dH stop_P 2663 9 [0xb4bbb1b4bbb4b1b4b1b1b4ca3b43f1bb43b43b4ca3b43f22b43b43b4bbbbb4caf29b4ca3b43b4cab4cab4cab4b1b4b1b4bb3f15b4ca3bbb4c93ccb4cc3c9b4ca,0x3f23b4ca3f05b4ca3b1b4b13f1c3e2f1d3f2a3b13f2ff7b3f7b3f7bf303b13f2bf31b1b1f24c23c233bbbb3bb3bb3bbbb3e1c23c23c23c233bbbb3c2b13f153b,0x1c2bbca33f1fcaf3fcaf2dcaf40caf583bbbb3e2bb3bb3bb3bb3c93cc3bb3c9c2bb3f2ec2bb3f05c2bb3b1c2b13f32f1f3f1f3f1ff413f1f3f42f33f59f43f44,0x3bbbb3b1bbf453bbbbb13bbbb3c93cc3bb3c93bbbbf463bbbbfc33bbbbb13b1bbf5ac23f1bc2bb33bb3bb3bbbb33fd0b53bb3c23f5bc2bb3c2bb3c23f5c3bbbb,0x3ca33f20caf5dcaf47caf81caf5e3e2bb3bb3bb3bbf203f203f20f823f203f5ff83f48f60f84b03ba33f093e0f5b3e1babbf09b0bb3f053f05f05ba3ba33f85b,0x3b033f12b0e2b13f233b1b0fd0e7b0f86b0f873e2b0f613f88fc63bb3f2e3bb3fc73f893f49f123b033c93cc3c93ccf12f633f123f4ab0bbbbf4bb0f8ab0f64,0xf8b3b1f35b13f363f05f093b1baf8c3f05bab13bb3f8d3f053bb3c93cc3cc3c9abbbb3f05bab13b1baf8eba3f22baf093e6abb3f05babbfd083ba3ba33f4dca3,0xa33aababaacaf4ecaf8f3e2baf903af653f373f91a3a3af933a3f66abaabab23b13e4fd0b73f093bb3bb3b1bbb1b2b13b13f09b13b1b23b233b1b2b1b2b1b2e2,0xb13b13b1b2b13e2f673f683b2b13b1fc83bb3b13b13f94d13d13b1b13b23b13c9b1df3b13b13ccb1f01b1b2b2b1b1f953b13b1b1f96b2b1b13b1b13b1dcf973f,0x1cb1b13bb3f983f323bb3c93cc3cc3c93f05dcf693f36dcfd10db7bbbbb13bb33f093e0f5c3e1bb3bb3b7bb3b1b1bbb13fc9b13b733b7b1f99b1f9ab7b1b1b73,0xe2f6a3f6b3b1fca3b7fcbb73b73b7fcc3b73fcdb7b1b1b7b1caf29bbb1f00bbe3fcef15bbbbfd118fcfbbf1abbf0fbbf85bbf4dbbb1b1fc9b1b1bbb1b1bbe2b1,0xf1ab1f0fb1f00f9bb1f00f00b1b1fd11bb1f00b1e1bbf1abbf0fbbf4fbbf9cbbb1b1f6cf0fc9f1accf1accf0fc9f6dfd120f9df9ef9ffd124f6ed7fd126fd127,0xb1e1fa0f6ff0ff1af0ff1af0ffa1b1b1f1afa2f50b1b1fd12d3bb3bb3bb3bbe0f003b1b13c93cc3bb3c93bbbbfd12e3bbbbfd12f3bbb1b13b1bbfd130c23c23e,0x6c23c23c23c233b1bbbbb1b1bbb133f7eb1f00b1f00b1e13e2bb3bb3b13bbf7e3f7e3f7efd1313b13fa3fd133b1b1fd134b0cabab0baf3fbaf5dbaf28baf08ba,0xb0b0bababbb0f23b0bbbafd135bab1baf99b0f00f9bb0f00f00b0f28b0f08b0b1f00b0b1b0d7b0d7d7b0b1fa4b0f00b1f08f28f28f08fa5b0b0f52fd139bbb0f,0x9eb0bbfa6fa7fa8b1b1fd13df08b0b0f28f08c9b0ccb0c9f28ccf08fd13eb1b1f28fd13fb0b1b1fa9b0b1b0f70fd142b0b1e0b0f39abbb0fd144af05b0bbb0d7,0xf00abbb0fd145ad7b0bbac9b0ccaccb0c9b0b1b1ad7b0b1ab1b0fd146b0cacab0caf2dcaf47af7fcaaab0b0acab1b1f9ab0f00b0f00b0f7fb0ab0b1b0d7b0f0a,0xf0ab0b1b0b1af7ff7faab0b0af3ab1b1fd148ab0b0aafd149b1af7ffd14aab0ab0b2b1b1b2caf40caf81d1fbfcad1caf86caf4eb1b2b2b1b1bbb2b1b2b1b1fd1,0x4bb2b1fd11bb2b1b1b2b1b2b1b2b1fa4b2b1b1b2b1b1b2b1b2b1b2b1b1d1fbffbfd1faafabf71f72b1b2b2b1b1bbb2b1b2b1b1fd150d1fbfd1fbfb1f3db1fd15,0x1b2b2b1e1c9b1dfb2b1b2b1b1ccb1f01b1fd152b2b2b1e0fd153b1fd154b2b1b2b1b1f73b1f74b2b1b1b7bbb2b1b7f1cb2b1b2b1b1b7bbb2b1b7f6fb2b1b7c9b,0x2b1b7ccb2b1b7d7b2b1b7f39b2b1b2b1b1b2b1b1b2caf58caf5eb7cdcdb7caf87caf8fb7b2b2b7b2b1b2b1b2b1b2b7b2b1b2b1b2b1b2b1b2b1b1b7cdcdb7facf,0x53fd159fd15ab7b2b2b7b7cdb7cdb7f3eb1fadb2b2b1b7b1b7faeb2b2b1b7c23c233bb3bb3bb3bb3e5a3c23c23c233b1bbfd15dbbfd15ebbb1bbf003bb3bbbb3,0xa33aafa5fbdafbdfaafbdfac3bbbb3c93cc3bb3c9abbfd15f3bbbbb13b1bbfd1603e1bbbbfaf3bbabb3bb3bba3a3af753a3f76af3baf77b0f1dbab0babbbabbb,0xaf0dbadebab0f61b0baf90babbb0f2eb0bbbafd166baf67baf6ab0f4fb0bbb0f0db0deb0e2b1b0f9eb0b1b0fb0b0fabb0f53bbf0dbbdebbbbfafb0bbf3cf55f3,0xcfd15ff55bbfb1bbf78deb0b0f0ddec9b0ccb0c9f0dccdefb2f0ddef0dfb3b0bbbbfb4b0fb5b0fb6fd171b0b1fd172b1b0fb73bb3bb3bb3bb3b1b0f793bbb0b1,0x3bbbb3c93bbccf013bb3bbc9dfb0bbf7a3bbbbb13b1bbfb8b03ba3e6ba3b03ba3ba33bbb03b033c9b0e2f71b0fd1593e2bbb0bbe0fb93bb3bbc93b03c9fd1783,0xc93fd179fd17ab0fbcb0abbfd17cfd17dfd17efd17faf05bbfd180bbf09ab1fd181fd182ad7f03b1f3cf55f7aac9accaccac9abbbbafd183fd184b1ab1fd185f,0xd186bbf2abbf03bbe1af0ebbaaf88fc6bbaf65bbf68bbf6bbbf9cf03bbaf0ef0eaaf52f03af03f72f03fd15aaf0ebbaabbf3cf55bbbbfb9bbfd187bbfd188ae2,0xfd189f0eaf0efd18aafd18bafd18cc23c233bb3bb3bb3bb3e5c23c23b73c233b1bbfd18dbbfd18eb1b1bbf003bb3bbb13b733b7b1fa8b1f3ab7b1b1b73b1b13c,0x93cc3bb3c93bbbbfd18f3bbbbfd190b7bbfd1913e2bb3bbb1bbb13b1b7bbb73b73b7fd1923b73fd193b7b1b1b7b2b1b1b2bbe1d1fd0bbbbd1bbf89bbf37b1b2b,0x1b2b1fcab1bbb1f09b2b1b2b1b1fd194b1fd195b2b1b2b1b2b1b2b1b2b1b2b1b2e2b1b2b1b2b1b2b1d1fd0bbbbd1bbfb1bbfd187b1bbb1b2b1e1fd191b1d1fd0,0xbbd1fd0bbb1b1b2b2b1e0c9b1dfb2b1b2b1b1ccb1f01b1b2b2b1b1fd196b2b1b2b1b1fd197b2b1b13b13bb3b13bb3b1b2b13b1b2b13b1bb3b13b1ccf013b13b1,0xc9df3b1b1fd1983b1b1fd199b2b1b1b23c23e6c23c23c23b233b1b23b233b1b2b1b2b1b2e13e2bb3bb3b1b2b1b1bbb1d13d13b1b13b23b1b1b2b2b1b7bbfd19a,0xfd19bb7f32bbbbb7b1fd19cfd19db7f6fb1e2b7c9b7ccb7ccb7c9b7fd183fd19efd19fb7fb7fd1a0fd1a1b7bbbbb1f2fbbb1bbe1b7cdcdb7bbf49bbf91b7b1fc,0x8b1b7fcbb1f6cb1bbb7cdb1b7b1fd13db1fd148b7b1b1b7b7cdcdb7bbf78bbfd188b7bbb1e0bbb1b7cdb7cdb7fd1a2b7e0fd1a3b7b1b1b7b1f30f26b1f26f41f,0x26f82c9dfdff26dfc9f26f63f26f93f26b1b1fccb1fa1b1fd131b1dfb1c9b1fd13eb1fd149b1b1fd151b1b1fadc9dfdfc9f75fb2fd178fd189fd192b1b1fd1a2,0xc9dfc9dfe0f01fd1a4b1b1fd1a5ccf01ccf27b1f01ccb1ccf01ccf01ccf01ccf01dfe0b1f2bf27b1f27f42f27f5ff27f4af27f66f27b1b1fcdb1fa2b1fa3b1fd,0x13fb1fd14ab1e1f76fb3fd179fd18afd193b1b1fd1a3fd1a6b1b1fd1a7b1f31f7cb1f7cf33f7cf83acdcdaabbfd1a8fd1a9f7cbbaf05af4bf7cab7b1b1b7b1f5,0xb1fd133acdb1aab1fd1aafd1abfd1acfd1adb1b1fd1aef00ad7ab1fa9b1b1ab7b1fd152b1b7faeacdcdaabbfd1affd1b0fd1b1bbafd183afb4fd17aab7b1b1b,0x7ac9accac9accae2fd1a4b7ab7fd1a6ab1b1b7fbefd1b3b1fd1b4b1ab1b7fbeb0b1bab0baf59baf48bafd0bcbad1bab0b0babab2b2b1babbb0b1b0b1bafd1b5b,0xb1b0b1b0b1b0b1b0e2b2b0b2b0b1b0b1b0b1b0b1d1fd0bcfd0bcd1f3bb0b0fd18bb1b2b2b1b1bbb0b1b0b1b1fd1b6d1b0b0fd0bcb1b1b2b2b1e0c9b1dfb0b1b,0xb1b1ccb1f01b1fd1b4b1b2b1b0b1b0fd1b3b1b2b1b1b2b1b1fd1b7b2b1b1bbb2b1b2b1b2b1b2b1b2b1b1fd1b8b2b1b1bbb2b1ab1ccf01b2b1ab1c9dfab1fd1b,0x9b2b1b1b2b1b1b2fd094f43fd094f60accccaaf8afd094ab1b2b2b1b2b1b2b1b2b1b2ab2b1b2ab2b2b1b2b2b1accccaafb5fbcab1b2b2b1ae2b1b2b2b1b1ab1b,0x2b1b1fd1bab1b0bbbafd1bbb0f36babbb0b1b0fd1bcb0f39b0b1b0bbfd1bdfd1beb0fb7fd1bfbbb0c9b7ccb0ccb7c9b0b1b1b7fbefd1b9b0f24bab0baf44baf8,0x4bacdbab7bab0b0babab1bab7b0fd12db0fd134b0cdb0b7b0b1b0b0b1b0b0b1b0b7b7cdcdb7f77b0b0fd18cb7b1b1b7b7b0b0cdb7fd1a5b7e0fd1a7b7fbeb0b1,47778478769]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10:=t16 stop_d_10
theorem stop_n_10:27=stop_d_10.length:=rfl
def stop_d_11:List (List Nat):=[[y1,y2,y0,y3,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_11:LN true stop_T 11 stop_d_11:=lSF (nl:=27) (nx:=stop_x_10) (dH stop_P 62 49 [0xf09f1bf09f00f09f22f09f29f09f01f09dff09f15f09f23f09f1cf09f1df00f2af00f2fdff01f01dff00f30f00f2bf00f31f00f24dff01f01dff3ff2df40f58f,0x2ef32f41f42dff01dff01dff33f01dff01f59f43f44f45f46]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 12:=lSr stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 17343348913631715552
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [14, 4]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 12]⟩, ⟨.and, [17, 9]⟩, ⟨.or, [18, 13]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 33) (p1 := 35) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127890__k14

theorem PEqualNP.Outside.V_meta_127890__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343348913631715552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343348913631715552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127890__k14.upper, PEqualNP.Outside.V_meta_127890__k14.lower⟩
