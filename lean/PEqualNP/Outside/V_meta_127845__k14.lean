import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127845__k14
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



abbrev L1:=List Nat
abbrev L2:=List (List Nat)
abbrev L3:=List (Nat×Nat×Nat)
def K0:List (List KwM):=[]

def y0:=0xcccccccccccccccc
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xf0f0f0f0f0f0f0f0
def y3:=0xffff0000ffff0000
def y4:=0xff00ff00ff00ff00
def y5:=0xffffffff00000000
def y6:=0xcccc0000cccc
def y7:=0xc0c0c0c0c0c0c0c0
def y8:=0xf0f00000f0f0000
def y9:=0xcc00cc00cc00cc00
def ya:=0x2a2a2a2a2a2a2a2a
def yb:=0xff000000ff000000
def yc:=0xffffff00ffffff00
def yd:=0xff000000ff0000
def ye:=0xcccc0000cccc0000
def yf:=0xa0a0a0a0a0a0a0a0
def yg:=0x8888888888888888
def yh:=0xa0a0a0a0a0a0a0a
def yi:=0xc0c0c0c0c0c0c0c
def yj:=0xf0f03030f0f03030
def yk:=0xf000f000f000f000
def yl:=0x3030f0f03030f0f0
def ym:=0xf0f0fcfcf0f0fcfc
def yn:=0xf030f030f030f030
def yo:=0xf0f00000f0f0
def yp:=0x5555000055550000
def yq:=0xffffffffa0a0aaaa
def yr:=0x4444444444444444
def ys:=0xff000000ff00
def yt:=0xc0c00000c0c0
def yu:=0xcc00cc00cc00cc
def yv:=0xf000f000f000f00
def yw:=0xf0f00000f0f00000
def yx:=0x4444cccc4444cccc
def yy:=0xcccccc00cccccc00
def yz:=0xcc0ccc0ccc0ccc0c
def yA:=0xfff0fff0fff0fff0
def yB:=0x3030303030303030
def yC:=0xeaeaeaeaeaeaeaea
def yD:=0xffaaffaaffaaffaa
def yE:=0x2222222222222222
def yF:=0xcccc0c0ccccc0c0c
def yG:=0xff00ffccff00ffcc
def yH:=0xc0ccccc0c0ccccc
def yI:=0xf4f4f4f4f4f4f4f4
def yJ:=0xc000c000c000c000
def yK:=0xafafaaaaafafaaaa
def yL:=0xaaaa0000aaaa0000
def yM:=0xffc0ffc0ffc0ffc0
def yN:=0xf000f0f0f000f0f0
def yO:=0x30f030f030f030f0
def yP:=0xffff2a2affff2a2a
def yQ:=0xcc00cccccc00cccc
def yR:=0xffffaaaaffffaaaa
def yS:=0xff444444ff444444
def yT:=0x5050505050505050
def yU:=0x22aa22aa22aa22aa
def yV:=0xaa00aa00aa00aa00
def yW:=0x4f4f44444f4f4444
def yX:=0x3f003f003f003f00
def yY:=0xff003300ff003300
def yZ:=0xfffff0f0fffff0f0
def y00:=0xfafafafafafafafa
def y01:=0xeeaaeeaaeeaaeeaa
def y02:=0xff2aff2aff2aff2a
def y03:=0x5500550055005500
def y04:=0xccccc0c0ccccc0c0
def y05:=0x44ff444444ff4444
def y06:=876173328588
def y07:=0xffffc0c0ffffc0c0
def y08:=0xeeeeaaaaeeeeaaaa
def y09:=0xcccccc00cccccc
def y0a:=0xf0f0a0a0f0f0a0a
def y0b:=0xf0000000f000000
def y0c:=0x2222aaaa2222aaaa
def y0d:=0xf0000000f0000
def y0e:=0xf020f020f020f020
def y0f:=0xd500d500d500d500
def y0g:=0xaaffaaaaaaffaaaa
def y0h:=0x8080808080808080
def y0i:=0xaaaa0000aaaa
def y0j:=0xf0fff0f0f0fff0f0
def y0k:=0x3300330033003300
def y0l:=0xffffcc00ffffcc00
def y0m:=0xf4f4fcfcf4f4fcfc
def y0n:=0xc0c0ccccc0c0cccc
def y0o:=0xc000c0c0c000c0c0
def y0p:=0xa2a2a2a2a2a2a2a2
def y0q:=0xa0a0aaaaa0a0aaaa
def y0r:=0xaa00aa00aa00aa
def y0s:=0xf0303030f0303030
def y0t:=0xcccc00cccccc00cc
def y0u:=0xccc0ccc0ccc0ccc0
def y0v:=0x3f3f00003f3f0000
def y0w:=0xf0f0f000f0f0f0
def y0x:=0xfcfcfcfcfcfcfcfc
def y0y:=0xa8a8a8a8a8a8a8a8
def y0z:=0x3300ff003300ff00
def y0A:=1330594884
def y0B:=0xccc0ccc0ccc0ccc
def y0C:=0xf000f000f000f0
def y0D:=0xffff3f00ffff3f00
def y0E:=0xff44ff44ff44ff44
def y0F:=0xf0f0f000f0f0f000
def y0G:=0xeeeeeeeeeeeeeeee
def y0H:=0xaaeeaaeeaaeeaaee
def y0I:=0xaaaaeeeeaaaaeeee
def y0J:=0xffffffff0000aaaa
def y0K:=0xc000ff00c000ff00
def y0L:=0x4c4c4c4c4c4c4c4c
def y0M:=0x3030f0303030f030
def y0N:=0xc0ccc0c0c0ccc0c
def y0O:=0xf000ff00f000ff00
def y0P:=0xce0ace0ace0ace0a
def y0Q:=0xcc88cc88cc88cc88
def y0R:=0xaf00aa00af00aa00
def y0S:=0x44004400440044
def y0T:=0xf0f0f000f0f0f00
def y0U:=0xa0acece0a0acece
def y0V:=0xffccff00ffccff00
def y0W:=0xff440000ff440000
def y0X:=0xfcf0fcf0fcf0fcf0
def y0Y:=0xf0ff0000f0ff0000
def y0Z:=0xf0fcf0fcf0fcf0fc
def y10:=0xf0f0f030f0f0f030
def y11:=0x22222a2a22222a2a
def y12:=0x505000005050000
def y13:=0xffff00ccffff00cc
def y14:=0xff3fff00ff3fff00
def y15:=0xff0fff00ff0fff00
def y16:=0xff0aff0aff0aff0a
def y17:=0xff00ffaaff00ffaa
def y18:=0xf5f50000f5f50000
def y19:=0xcc44cc44cc44cc44
def y1a:=0x5555505055555050
def y1b:=0x3f3fc0c03f3fc0c0
def y1c:=0x30f030fc30f030fc
def y1d:=0xffff0000ffff00
def y1e:=0xff00aa00ff00aa
def y1f:=0xffffffffff444444
def y1g:=0xffffffffff00ff00
def y1h:=0xfffffffff0f0f0f0
def y1i:=0xffffffff44ff4444
def y1j:=0xffaaaaaaffaaaaaa
def y1k:=0xff00ff00a000aa00
def y1l:=0xfcfcf0f0fcfcf0f0
def y1m:=0xf0f030f0f0f030f0
def y1n:=0xee2aee2aee2aee2a
def y1o:=0xc0c0ffc0c0c0ffc0
def y1p:=0xaaaa2a2aaaaa2a2a
def y1q:=0xff00f000ff00f0
def y1r:=0xaaaaaa00aaaaaa
def y1s:=0xffff0a0affff0a0a
def y1t:=0xff00aa00ff00aa00
def y1u:=0xf000fcccf000fccc
def y1v:=0xf000f0c0f000f0c0
def y1w:=0xcc0c0c0ccc0c0c0c
def y1x:=0xc0ccc0ccc0ccc0cc
def y1y:=0xbb00bb00bb00bb00
def y1z:=0xaf00aaaaaf00aaaa
def y1A:=0xaaaa2222aaaa2222
def y1B:=0x8a8a8a8a8a8a8a8a
def y1C:=0x2a2aeaea2a2aeaea
def y1D:=0xc0cc0000c0cc
def y1E:=0xf0a0f0a0f0a0f0a
def y1F:=4282664004
def y1G:=4278255360
def y1H:=1157579844
def y1I:=0xff44ffccff44ffcc
def y1J:=0xff0cff0cff0cff0c
def y1K:=0xff00fff0ff00fff0
def y1L:=0xff00ff00b000bb00
def y1M:=0xff00f000ff00f000
def y1N:=0xf0f0fafaf0f0fafa
def y1O:=0xf0f000f0f0f000f0
def y1P:=0xf0a0f0a0f0a0f0a0
def y1Q:=0xd5d50000d5d50000
def y1R:=0xc4c4c4c4c4c4c4c4
def y1S:=0xc0c000c0c0c000c0
def y1T:=0xaa2aaa2aaa2aaa2a
def y1U:=0xaa00aaaaaa00aaaa
def y1V:=0x7070707070707070
def y1W:=0xf00cfcc0f00cfcc
def y1X:=0xc0c0ccc0c0c0ccc
def y1Y:=0xc0c0c000c0c0c0
def y1Z:=0xafaaaa00afaaaa
def y20:=0xaf00aa00af00aa
def y21:=0x88008800880088
def y22:=0xffffff2affffff2a
def y23:=0xffaa0000ffaa0000
def y24:=0xff30fff0ff30fff0
def y25:=0xff30ff30ff30ff30
def y26:=0xff00aaaaff00aaaa
def y27:=0xf0f0fff0f0f0fff0
def y28:=0xeeee2a2aeeee2a2a
def y29:=0xd0d0d0d0d0d0d0d0
def y2a:=0xcccccc0ccccccc0c
def y2b:=0xcccccc08cccccc08
def y2c:=0xc0c00000c0c00000
def y2d:=0xc000f0f0c000f0f0
def y2e:=0xc000cc00c000cc00
def y2f:=0xbb003300bb003300
def y2g:=0xaaff0000aaff0000
def y2h:=0xaaaaeaeaaaaaeaea
def y2i:=0xaaaaa0a0aaaaa0a0
def y2j:=0x4f0044004f004400
def y2k:=0x30f0fcfc30f0fcfc
def y2l:=0x303030f0303030f0
def y2m:=0x2a2aaa2a2a2aaa2a
def y2n:=252641280
def y2o:=0xb0b00000b0b0000
def y2p:=0xa0a00000a0a0000
def y2q:=0xffcc0000ffcc
def y2r:=0xffffffffffa0ffaa
def y2s:=0xffffffffffa0aaaa
def y2t:=0xffffffffff440000
def y2u:=0xffffffffa0a0a8a8
def y2v:=0xfff0fffcfff0fffc
def y2w:=0xfff0ff00fff0ff00
def y2x:=0xff88ff88ff88ff88
def y2y:=0xfcf0fc30fcf0fc30
def y2z:=0xf5f5f0f0f5f5f0f0
def y2A:=0xf050f050f050f050
def y2B:=0xf000fc00f000fc00
def y2C:=0xf0003000f0003000
def y2D:=0xf00000f0f00000f0
def y2E:=0xd5d5d500d5d5d500
def y2F:=0xcf00cf00cf00cf00
def y2G:=0xcecece0acecece0a
def y2H:=0xcece0a0acece0a0a
def y2I:=0xcc00fcf0cc00fcf0
def y2J:=0xcc00ccc0cc00ccc0
def y2K:=0xaaaaffaaaaaaffaa
def y2L:=0xaa00eeccaa00eecc
def y2M:=0xa0aaa0aaa0aaa0aa
def y2N:=0xa0a0a8a8a0a0a8a8
def y2O:=0x8888cccc8888cccc
def y2P:=0x55ff000055ff0000
def y2Q:=0x44ff000044ff0000
def y2R:=0x3f3f3f003f3f3f00
def y2S:=0x33ff000033ff0000
def y2T:=0x2222eaea2222eaea
def y2U:=0xc0cff0c0c0cff0c
def y2V:=0xa0aff0a0a0aff0a
def y2W:=1593857280
def y2X:=0xffaaaa00ffaaaa
def y2Y:=0xff00ff00a000aa
def y2Z:=0xf0000000f0
def y30:=0xfff00000fff0
def y31:=0xffc00000ffc0
def y32:=0xcc000000cc00
def y33:=53807350296816
def y34:=0xffffffffff000000
def y35:=0xfffffffff4f4fcfc
def y36:=0xffffffff00afaaaa
def y37:=0xffffffc0ffffffc0
def y38:=0xffff4444ffff4444
def y39:=0xffff0f00ffff0f00
def y3a:=0xffff00f0ffff00f0
def y3b:=0xffff00aaffff00aa
def y3c:=0xffff0000a0a00000
def y3d:=0xfffafffafffafffa
def y3e:=0xfff4fff4fff4fff4
def y3f:=0xfff4f4f4fff4f4f4
def y3g:=0xffccffccffccffcc
def y3h:=0xffc0c0c0ffc0c0c0
def y3i:=0xff550000ff550000
def y3j:=0xff2a2a2aff2a2a2a
def y3k:=0xff22ff22ff22ff22
def y3l:=0xff00ffc0ff00ffc0
def y3m:=0xff002a00ff002a00
def y3n:=0xf500f500f500f500
def y3o:=0xf4f40000f4f40000
def y3p:=0xf0f0c0c0f0f0c0c0
def y3q:=0xf0f05050f0f05050
def y3r:=0xeeeaeeeaeeeaeeea
def y3s:=0xea2aea2aea2aea2a
def y3t:=0xcfcfcccccfcfcccc
def y3u:=0xcf0fcc00cf0fcc00
def y3v:=0xccccfcfcccccfcfc
def y3w:=0xcccc8888cccc8888
def y3x:=0xcccc00c0cccc00c0
def y3y:=0xccc8ccc8ccc8ccc8
def y3z:=0xcc08cc08cc08cc08
def y3A:=0xc0ffc0c0c0ffc0c0
def y3B:=0xc0f0c0f0c0f0c0f0
def y3C:=0xc0c0c000c0c0c000
def y3D:=0xbbbb0000bbbb0000
def y3E:=0xb0b0b0b0b0b0b0b0
def y3F:=0xafaaafaaafaaafaa
def y3G:=0xababaaaaababaaaa
def y3H:=0xaaeaaaeaaaeaaaea
def y3I:=0xa0f0a0f0a0f0a0f0
def y3J:=0x8f8f88888f8f8888
def y3K:=0x88cc88cc88cc88cc
def y3L:=0x5555550055555500
def y3M:=0x5550555055505550
def y3N:=0x50f050f050f050f0
def y3O:=0x5050f0f05050f0f0
def y3P:=0x3330fff03330fff0
def y3Q:=0x30f0303030f03030
def y3R:=0x3030ff303030ff30
def y3S:=0x2e2a2e2a2e2a2e2a
def y3T:=0x2a2aff2a2a2aff2a
def y3U:=0x2a2aaaaa2a2aaaaa
def y3V:=0x2020f0f02020f0f0
def y3W:=0xc0c00000c0c
def y3X:=0xfcf00cc0fcf00cc
def y3Y:=0xf0faaaa0f0faaaa
def y3Z:=0xf0a00000f0a0000
def y40:=0xf0404040f040404
def y41:=0xf00ff000f00ff00
def y42:=0xf00cf000f00cf00
def y43:=0xc0c00000c0c0000
def y44:=0x303000003030000
def y45:=0xc000c000c000c0
def y46:=0x50005000500050
def y47:=0xc000c000c000c
def y48:=0xff2a0000ff2a
def y49:=0xffffffffbb003300
def y4a:=0xffffffffaf00aaaa
def y4b:=0xffffffffa0ffaaaa
def y4c:=0xffffffff44ff0000
def y4d:=0xffffffff00ff0000
def y4e:=0xffffce0affffce0a
def y4f:=0xffffccccffffcccc
def y4g:=0xffff3f2affff3f2a
def y4h:=0xffff30f0ffff30f0
def y4i:=0xffff3030ffff3030
def y4j:=0xffff2222ffff2222
def y4k:=0xffff0000ffa00000
def y4l:=0xffff0000a0ff0000
def y4m:=0xffcc3f00ffcc3f00
def y4n:=0xffc0ff00ffc0ff00
def y4o:=0xffaaff00ffaaff00
def y4p:=0xffa0ffa0ffa0ffa0
def y4q:=0xffa0aaaaffa0aaaa
def y4r:=0xff888888ff888888
def y4s:=0xff80ff80ff80ff80
def y4t:=0xff440000f0400000
def y4u:=0xff0cffccff0cffcc
def y4v:=0xff00ffffa000aaaa
def y4w:=0xff00ff00ff4fff44
def y4x:=0xff005500ff005500
def y4y:=0xfcf0fcfcfcf0fcfc
def y4z:=0xfcf03030fcf03030
def y4A:=0xfcccfcfcfcccfcfc
def y4B:=0xfc3cfc3cfc3cfc3c
def y4C:=0xfc00fcfcfc00fcfc
def y4D:=0xf300f3c0f300f3c0
def y4E:=0xf2f2f2f2f2f2f2f2
def y4F:=0xf222f222f222f222
def y4G:=0xf0f0fffaf0f0fffa
def y4H:=0xf0f0f020f0f0f020
def y4I:=0xf0f0ccccf0f0cccc
def y4J:=0xf0f0a0a0f0f0a0a0
def y4K:=0xf0c0f0c0f0c0f0c0
def y4L:=0xf0a0ffaaf0a0ffaa
def y4M:=0xf0202020f0202020
def y4N:=0xf000f0a0f000f0a0
def y4O:=0xeeaaffaaeeaaffaa
def y4P:=0xe0a0eca8e0a0eca8
def y4Q:=0xdd00dd00dd00dd00
def y4R:=0xce000a00ce000a00
def y4S:=0xccffccccccffcccc
def y4T:=0xcceecceecceeccee
def y4U:=0xccee00aaccee00aa
def y4V:=0xccccf0f0ccccf0f0
def y4W:=0xcccc4444cccc4444
def y4X:=0xcccc0808cccc0808
def y4Y:=0xcc0ccc00cc0ccc00
def y4Z:=0xcc00ff00cc00ff00
def y50:=0xcc00cc88cc00cc88
def y51:=0xcc00cc0ccc00cc0c
def y52:=0xcc00c000cc00c000
def y53:=0xcc000c0ccc000c0c
def y54:=0xcc000c00cc000c00
def y55:=0xc8c8c8c8c8c8c8c8
def y56:=0xc4c4ccccc4c4cccc
def y57:=0xc0c0f0f0c0c0f0f0
def y58:=0xc000ff2ac000ff2a
def y59:=0xbb00bbbbb000b0b0
def y5a:=0xaf0faa00af0faa00
def y5b:=0xaeaeaeaeaeaeaeae
def y5c:=0xaafaaafaaafaaafa
def y5d:=0xa8a0a8a8a8a0a8a8
def y5e:=0xa0ffaaaaa0ffaaaa
def y5f:=0xa0aaa0a0a0aaa0a0
def y5g:=0x8c8c8c8c8c8c8c8c
def y5h:=0x8a8a0a0a8a8a0a0a
def y5i:=0x88ff888888ff8888
def y5j:=0x5555aaaa5555aaaa
def y5k:=0x5054505450545054
def y5l:=0x4f4f44444f004400
def y5m:=0x4f4f4444004f0044
def y5n:=0x44cc44cc44cc44cc
def y5o:=0x3f2a3f2a3f2a3f2a
def y5p:=0x3f00ffcc3f00ffcc
def y5q:=0x3333330033333300
def y5r:=0x3302ff0a3302ff0a
def y5s:=0x33003f0033003f00
def y5t:=0x22f2f2f222f2f2f2
def y5u:=0x2020a0a02020a0a0
def y5v:=0xf0fff000f0fff00
def y5w:=0xf0f04040f0f0404
def y5x:=0xf0f000c0f0f000c
def y5y:=0xf0f0000000f0000
def y5z:=0xf0300000f030000
def y5A:=0xf0003000f000300
def y5B:=0xccccc0c0ccccc0c
def y5C:=0xccc0c0c0ccc0c0c
def y5D:=0xc4c0c4c0c4c0c4c
def y5E:=0xc00cccc0c00cccc
def y5F:=0xc000c0c0c000c0c
def y5G:=0xb000b000b000b00
def y5H:=0xb0003000b000300
def y5I:=0xaff0a0a0aff0a0a
def y5J:=0xacecece0acecece
def y5K:=0xace0ace0ace0ace
def y5L:=0xa0aaa0a0a0aaa0a
def y5M:=0xa0a8a8a0a0a8a8a
def y5N:=0x808cccc0808cccc
def y5O:=0x404040404040404
def y5P:=4294919236
def y5Q:=1325417472

def q0_T:=0x1e1e1e1e1e1e1e1e
def q0_R:L1:=[0,1,2]
def q0_E:L3:=[(0,0,1),(1,0,2),(2,0,4)]
theorem q0_B:bOK q0_T q0_R q0_E=true:=by decide +kernel
def q0_Z:List SD:=[]
theorem q0_Z_ok:∀ s∈q0_Z,SP true q0_R q0_T s:=zN
def q0_C:List (Nat×L3):=[]
def q0_t:Tb:=(q0_C.map (mC true q0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
theorem q0_tp:TP true q0_R q0_T q0_t:=mTP (cG q0_Z_ok (by decide +kernel)) (by decide +kernel)
def q0_PM:L1:=[2,4,8,16]
def q0_QM:L1:=[1,32,64,128]
def q0_C16:=t16 q0_t.cuts
theorem q0_cfg:DC true q0_R q0_T q0_E q0_t 0 0 15 4 4 16 4369 65535 q0_PM q0_QM q0_C16 K0:=mDC q0_B q0_tp (by decide +kernel)
def q0_P:L2:=[[0,1,4,2,3]]
def q0_d1:L2:=[[y0G,y2]]
set_option maxHeartbeats 0 in
theorem q0_l1:LN true q0_T 1 q0_d1:=lSF (nl:=0) (nx:=[]) (dH q0_P 0 0 []) q0_cfg (LN0 true q0_T 0) rfl rfl (by decide +kernel)
def q0_x1:=t16 q0_d1
theorem q0_n1:1=q0_d1.length:=rfl
def q0_d2:L2:=[[yE,y0,y2],[y1,y0G,y2],[y0G,y2]]
set_option maxHeartbeats 0 in
theorem q0_l2:LN true q0_T 2 q0_d2:=lSF (nl:=1) (nx:=q0_x1) (dH q0_P 1 1 [0]) q0_cfg q0_l1 q0_n1 rfl (by decide +kernel)
def q0_x2:=t16 q0_d2
theorem q0_n2:3=q0_d2.length:=rfl
def q0_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q0_l3:LN true q0_T 3 q0_d3:=lSF (nl:=3) (nx:=q0_x2) (dH q0_P 5 5 [0x12304]) q0_cfg q0_l2 q0_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q0_L:Lw true q0_R q0_T 4:=lSr q0_B q0_l3 (by decide +kernel)
def q1_T:=0x2828282828282828
def q1_R:L1:=[0,1,2]
def q1_E:L3:=[(0,2,3),(1,1,3),(2,1,5)]
theorem q1_B:bOK q1_T q1_R q1_E=true:=by decide +kernel
def q1_Z:List SD:=[]
theorem q1_Z_ok:∀ s∈q1_Z,SP true q1_R q1_T s:=zN
def q1_C:List (Nat×L3):=[]
def q1_t:Tb:=(q1_C.map (mC true q1_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
theorem q1_tp:TP true q1_R q1_T q1_t:=mTP (cG q1_Z_ok (by decide +kernel)) (by decide +kernel)
def q1_PM:L1:=[8,32]
def q1_QM:L1:=[1,2,4,16,64,128]
def q1_C16:=t16 q1_t.cuts
theorem q1_cfg:DC true q1_R q1_T q1_E q1_t 0 0 63 2 6 64 65 4095 q1_PM q1_QM q1_C16 K0:=mDC q1_B q1_tp (by decide +kernel)
def q1_P:L2:=[[0,1,2,3]]
def q1_d1:L2:=[[yh,yE],[yg,yf]]
set_option maxHeartbeats 0 in
theorem q1_l1:LN true q1_T 1 q1_d1:=lSF (nl:=0) (nx:=[]) (dH q1_P 0 0 []) q1_cfg (LN0 true q1_T 0) rfl rfl (by decide +kernel)
def q1_x1:=t16 q1_d1
theorem q1_n1:2=q1_d1.length:=rfl
def q1_d2:L2:=[[yh,y1,y0],[yg,y1,y2]]
set_option maxHeartbeats 0 in
theorem q1_l2:LN true q1_T 2 q1_d2:=lSF (nl:=2) (nx:=q1_x1) (dH q1_P 2 2 [1]) q1_cfg q1_l1 q1_n1 rfl (by decide +kernel)
def q1_x2:=t16 q1_d2
theorem q1_n2:2=q1_d2.length:=rfl
def q1_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q1_l3:LN true q1_T 3 q1_d3:=lSF (nl:=2) (nx:=q1_x2) (dH q1_P 4 4 [4656]) q1_cfg q1_l2 q1_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q1_L:Lw true q1_R q1_T 4:=lSr q1_B q1_l3 (by decide +kernel)
def q2_T:=0x2c2c2c2c2c2c2c2c
def q2_R:L1:=[0,1,2]
def q2_E:L3:=[(0,4,5),(1,0,2),(2,1,5)]
theorem q2_B:bOK q2_T q2_R q2_E=true:=by decide +kernel
def q2_Z:List SD:=[]
theorem q2_Z_ok:∀ s∈q2_Z,SP true q2_R q2_T s:=zN
def q2_C:List (Nat×L3):=[]
def q2_t:Tb:=(q2_C.map (mC true q2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem q2_tp:TP true q2_R q2_T q2_t:=mTP (cG q2_Z_ok (by decide +kernel)) (by decide +kernel)
def q2_PM:L1:=[4,8,32]
def q2_QM:L1:=[1,2,16,64,128]
def q2_C16:=t16 q2_t.cuts
theorem q2_cfg:DC true q2_R q2_T q2_E q2_t 0 0 31 3 5 32 1057 32767 q2_PM q2_QM q2_C16 K0:=mDC q2_B q2_tp (by decide +kernel)
def q2_P:L2:=[[1,0,3,2]]
def q2_d1:L2:=[[y0,0xe0e0e0e0e0e0e0e0],[0xdcdcdcdcdcdcdcdc,y2]]
set_option maxHeartbeats 0 in
theorem q2_l1:LN true q2_T 1 q2_d1:=lSF (nl:=0) (nx:=[]) (dH q2_P 0 0 []) q2_cfg (LN0 true q2_T 0) rfl rfl (by decide +kernel)
def q2_x1:=t16 q2_d1
theorem q2_n1:2=q2_d1.length:=rfl
def q2_d2:L2:=[[yE,y0,y2],[yT,y0,y2],[yf,y0,y2],[y0,y0G,y2]]
set_option maxHeartbeats 0 in
theorem q2_l2:LN true q2_T 2 q2_d2:=lSF (nl:=2) (nx:=q2_x1) (dH q2_P 2 2 [1]) q2_cfg q2_l1 q2_n1 rfl (by decide +kernel)
def q2_x2:=t16 q2_d2
theorem q2_n2:4=q2_d2.length:=rfl
def q2_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q2_l3:LN true q2_T 3 q2_d3:=lSF (nl:=4) (nx:=q2_x2) (dH q2_P 4 4 [8496]) q2_cfg q2_l2 q2_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q2_L:Lw true q2_R q2_T 4:=lSr q2_B q2_l3 (by decide +kernel)
def q3_T:=0x3e3e3e3e3e3e3e3e
def q3_R:L1:=[0,1,2]
def q3_E:L3:=[(0,0,1),(1,0,2),(2,0,4)]
theorem q3_B:bOK q3_T q3_R q3_E=true:=by decide +kernel
def q3_Z:List SD:=[]
theorem q3_Z_ok:∀ s∈q3_Z,SP true q3_R q3_T s:=zN
def q3_C:List (Nat×L3):=[]
def q3_t:Tb:=(q3_C.map (mC true q3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
theorem q3_tp:TP true q3_R q3_T q3_t:=mTP (cG q3_Z_ok (by decide +kernel)) (by decide +kernel)
def q3_PM:L1:=[2,4,8,16,32]
def q3_QM:L1:=[1,64,128]
def q3_C16:=t16 q3_t.cuts
theorem q3_cfg:DC true q3_R q3_T q3_E q3_t 0 0 7 5 3 8 4681 32767 q3_PM q3_QM q3_C16 K0:=mDC q3_B q3_tp (by decide +kernel)
def q3_P:L2:=[[1,2,3,0]]
def q3_d1:L2:=[[y0,y4E]]
set_option maxHeartbeats 0 in
theorem q3_l1:LN true q3_T 1 q3_d1:=lSF (nl:=0) (nx:=[]) (dH q3_P 0 0 []) q3_cfg (LN0 true q3_T 0) rfl rfl (by decide +kernel)
def q3_x1:=t16 q3_d1
theorem q3_n1:1=q3_d1.length:=rfl
def q3_d2:L2:=[[yh,y0,y2],[y0,y0G,y2]]
set_option maxHeartbeats 0 in
theorem q3_l2:LN true q3_T 2 q3_d2:=lSF (nl:=1) (nx:=q3_x1) (dH q3_P 1 1 [0]) q3_cfg q3_l1 q3_n1 rfl (by decide +kernel)
def q3_x2:=t16 q3_d2
theorem q3_n2:2=q3_d2.length:=rfl
def q3_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q3_l3:LN true q3_T 3 q3_d3:=lSF (nl:=2) (nx:=q3_x2) (dH q3_P 4 4 [291]) q3_cfg q3_l2 q3_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q3_L:Lw true q3_R q3_T 4:=lSr q3_B q3_l3 (by decide +kernel)
def q4_T:=0x6e6e6e6e6e6e6e6e
def q4_R:L1:=[0,1,2]
def q4_E:L3:=[(0,0,1),(1,0,2),(2,3,7)]
theorem q4_B:bOK q4_T q4_R q4_E=true:=by decide +kernel
def q4_Z:List SD:=[]
theorem q4_Z_ok:∀ s∈q4_Z,SP true q4_R q4_T s:=zN
def q4_C:List (Nat×L3):=[]
def q4_t:Tb:=(q4_C.map (mC true q4_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
theorem q4_tp:TP true q4_R q4_T q4_t:=mTP (cG q4_Z_ok (by decide +kernel)) (by decide +kernel)
def q4_PM:L1:=[2,4,8,32,64]
def q4_QM:L1:=[1,16,128]
def q4_C16:=t16 q4_t.cuts
theorem q4_cfg:DC true q4_R q4_T q4_E q4_t 0 0 7 5 3 8 4681 32767 q4_PM q4_QM q4_C16 K0:=mDC q4_B q4_tp (by decide +kernel)
def q4_P:L2:=[[1,0,3,2]]
def q4_d1:L2:=[[y0p,y0]]
set_option maxHeartbeats 0 in
theorem q4_l1:LN true q4_T 1 q4_d1:=lSF (nl:=0) (nx:=[]) (dH q4_P 0 0 []) q4_cfg (LN0 true q4_T 0) rfl rfl (by decide +kernel)
def q4_x1:=t16 q4_d1
theorem q4_n1:1=q4_d1.length:=rfl
def q4_d2:L2:=[[yh,y1,y0],[yf,y1,y0]]
set_option maxHeartbeats 0 in
theorem q4_l2:LN true q4_T 2 q4_d2:=lSF (nl:=1) (nx:=q4_x1) (dH q4_P 1 1 [0]) q4_cfg q4_l1 q4_n1 rfl (by decide +kernel)
def q4_x2:=t16 q4_d2
theorem q4_n2:2=q4_d2.length:=rfl
def q4_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q4_l3:LN true q4_T 3 q4_d3:=lSF (nl:=2) (nx:=q4_x2) (dH q4_P 4 4 [291]) q4_cfg q4_l2 q4_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q4_L:Lw true q4_R q4_T 4:=lSr q4_B q4_l3 (by decide +kernel)
def q5_T:=0x7e7e7e7e7e7e7e7e
def q5_R:L1:=[0,1,2]
def q5_E:L3:=[(0,0,1),(1,0,2),(2,0,4)]
theorem q5_B:bOK q5_T q5_R q5_E=true:=by decide +kernel
def q5_Z:List SD:=[]
theorem q5_Z_ok:∀ s∈q5_Z,SP true q5_R q5_T s:=zN
def q5_C:List (Nat×L3):=[]
def q5_t:Tb:=(q5_C.map (mC true q5_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
theorem q5_tp:TP true q5_R q5_T q5_t:=mTP (cG q5_Z_ok (by decide +kernel)) (by decide +kernel)
def q5_PM:L1:=[2,4,8,16,32,64]
def q5_QM:L1:=[1,128]
def q5_C16:=t16 q5_t.cuts
theorem q5_cfg:DC true q5_R q5_T q5_E q5_t 0 0 3 6 2 4 1365 4095 q5_PM q5_QM q5_C16 K0:=mDC q5_B q5_tp (by decide +kernel)
def q5_P:L2:=[[0,11,7,1,2,9,6,10,15,8,3,12]]
def q5_d2:L2:=[[yg,y0G,y2],[y1B,y0,y2],[y1,y0,y4E]]
set_option maxHeartbeats 0 in
theorem q5_l2:LN true q5_T 2 q5_d2:=lSF (nl:=0) (nx:=[]) (dH q5_P 0 0 []) q5_cfg (LN0 true q5_T 1) rfl rfl (by decide +kernel)
def q5_x2:=t16 q5_d2
theorem q5_n2:3=q5_d2.length:=rfl
def q5_d3:L2:=[[yh,y1,y0,y2],[yg,y1,y0,y2],[y1,y0,y0G,y2]]
set_option maxHeartbeats 0 in
theorem q5_l3:LN true q5_T 3 q5_d3:=lSF (nl:=3) (nx:=q5_x2) (dH q5_P 4 4 [4608]) q5_cfg q5_l2 q5_n2 rfl (by decide +kernel)
def q5_x3:=t16 q5_d3
theorem q5_n3:3=q5_d3.length:=rfl
def q5_d4:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q5_l4:LN true q5_T 4 q5_d4:=lSF (nl:=3) (nx:=q5_x3) (dH q5_P 12 13 [0x3456710829ab0]) q5_cfg q5_l3 q5_n3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q5_L:Lw true q5_R q5_T 5:=lSr q5_B q5_l4 (by decide +kernel)
def q6_T:=0x8282828282828282
def q6_R:L1:=[0,1,2]
def q6_E:L3:=[(0,0,1),(1,1,3),(2,1,5)]
theorem q6_B:bOK q6_T q6_R q6_E=true:=by decide +kernel
def q6_Z:List SD:=[]
theorem q6_Z_ok:∀ s∈q6_Z,SP true q6_R q6_T s:=zN
def q6_C:List (Nat×L3):=[]
def q6_t:Tb:=(q6_C.map (mC true q6_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
theorem q6_tp:TP true q6_R q6_T q6_t:=mTP (cG q6_Z_ok (by decide +kernel)) (by decide +kernel)
def q6_PM:L1:=[2,128]
def q6_QM:L1:=[1,4,8,16,32,64]
def q6_C16:=t16 q6_t.cuts
theorem q6_cfg:DC true q6_R q6_T q6_E q6_t 0 0 63 2 6 64 65 4095 q6_PM q6_QM q6_C16 K0:=mDC q6_B q6_tp (by decide +kernel)
def q6_P:L2:=[[0,1,2,3]]
def q6_d1:L2:=[[yh,yg]]
set_option maxHeartbeats 0 in
theorem q6_l1:LN true q6_T 1 q6_d1:=lSF (nl:=0) (nx:=[]) (dH q6_P 0 0 []) q6_cfg (LN0 true q6_T 0) rfl rfl (by decide +kernel)
def q6_x1:=t16 q6_d1
theorem q6_n1:1=q6_d1.length:=rfl
def q6_d2:L2:=[[yh,y1,y0],[yg,y1,y2]]
set_option maxHeartbeats 0 in
theorem q6_l2:LN true q6_T 2 q6_d2:=lSF (nl:=1) (nx:=q6_x1) (dH q6_P 2 2 [0]) q6_cfg q6_l1 q6_n1 rfl (by decide +kernel)
def q6_x2:=t16 q6_d2
theorem q6_n2:2=q6_d2.length:=rfl
def q6_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q6_l3:LN true q6_T 3 q6_d3:=lSF (nl:=2) (nx:=q6_x2) (dH q6_P 4 4 [4656]) q6_cfg q6_l2 q6_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q6_L:Lw true q6_R q6_T 4:=lSr q6_B q6_l3 (by decide +kernel)
def q7_T:=0xbcbcbcbcbcbcbcbc
def q7_R:L1:=[0,1,2]
def q7_E:L3:=[(0,6,7),(1,0,2),(2,0,4)]
theorem q7_B:bOK q7_T q7_R q7_E=true:=by decide +kernel
def q7_Z:List SD:=[]
theorem q7_Z_ok:∀ s∈q7_Z,SP true q7_R q7_T s:=zN
def q7_C:List (Nat×L3):=[]
def q7_t:Tb:=(q7_C.map (mC true q7_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
theorem q7_tp:TP true q7_R q7_T q7_t:=mTP (cG q7_Z_ok (by decide +kernel)) (by decide +kernel)
def q7_PM:L1:=[4,8,16,32,128]
def q7_QM:L1:=[1,2,64]
def q7_C16:=t16 q7_t.cuts
theorem q7_cfg:DC true q7_R q7_T q7_E q7_t 0 0 7 5 3 8 4681 32767 q7_PM q7_QM q7_C16 K0:=mDC q7_B q7_tp (by decide +kernel)
def q7_P:L2:=[[1,0,3,2]]
def q7_d1:L2:=[[y0L,y2]]
set_option maxHeartbeats 0 in
theorem q7_l1:LN true q7_T 1 q7_d1:=lSF (nl:=0) (nx:=[]) (dH q7_P 0 0 []) q7_cfg (LN0 true q7_T 0) rfl rfl (by decide +kernel)
def q7_x1:=t16 q7_d1
theorem q7_n1:1=q7_d1.length:=rfl
def q7_d2:L2:=[[yr,y0,y2],[yg,y0,y2]]
set_option maxHeartbeats 0 in
theorem q7_l2:LN true q7_T 2 q7_d2:=lSF (nl:=1) (nx:=q7_x1) (dH q7_P 1 1 [0]) q7_cfg q7_l1 q7_n1 rfl (by decide +kernel)
def q7_x2:=t16 q7_d2
theorem q7_n2:2=q7_d2.length:=rfl
def q7_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q7_l3:LN true q7_T 3 q7_d3:=lSF (nl:=2) (nx:=q7_x2) (dH q7_P 4 4 [291]) q7_cfg q7_l2 q7_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q7_L:Lw true q7_R q7_T 4:=lSr q7_B q7_l3 (by decide +kernel)
def q8_T:=0xbebebebebebebebe
def q8_R:L1:=[0,1,2]
def q8_E:L3:=[(0,0,1),(1,0,2),(2,0,4)]
theorem q8_B:bOK q8_T q8_R q8_E=true:=by decide +kernel
def q8_Z:List SD:=[]
theorem q8_Z_ok:∀ s∈q8_Z,SP true q8_R q8_T s:=zN
def q8_C:List (Nat×L3):=[]
def q8_t:Tb:=(q8_C.map (mC true q8_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
theorem q8_tp:TP true q8_R q8_T q8_t:=mTP (cG q8_Z_ok (by decide +kernel)) (by decide +kernel)
def q8_PM:L1:=[2,4,8,16,32,128]
def q8_QM:L1:=[1,64]
def q8_C16:=t16 q8_t.cuts
theorem q8_cfg:DC true q8_R q8_T q8_E q8_t 0 0 3 6 2 4 1365 4095 q8_PM q8_QM q8_C16 K0:=mDC q8_B q8_tp (by decide +kernel)
def q8_P:L2:=[[0,3,1,2]]
def q8_d1:L2:=[[yr,y00]]
set_option maxHeartbeats 0 in
theorem q8_l1:LN true q8_T 1 q8_d1:=lSF (nl:=0) (nx:=[]) (dH q8_P 0 0 []) q8_cfg (LN0 true q8_T 0) rfl rfl (by decide +kernel)
def q8_x1:=t16 q8_d1
theorem q8_n1:1=q8_d1.length:=rfl
def q8_d2:L2:=[[yr,y1,y2],[y1,y0,y00]]
set_option maxHeartbeats 0 in
theorem q8_l2:LN true q8_T 2 q8_d2:=lSF (nl:=1) (nx:=q8_x1) (dH q8_P 2 2 [0]) q8_cfg q8_l1 q8_n1 rfl (by decide +kernel)
def q8_x2:=t16 q8_d2
theorem q8_n2:2=q8_d2.length:=rfl
def q8_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q8_l3:LN true q8_T 3 q8_d3:=lSF (nl:=2) (nx:=q8_x2) (dH q8_P 4 4 [4131]) q8_cfg q8_l2 q8_n2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q8_L:Lw true q8_R q8_T 4:=lSr q8_B q8_l3 (by decide +kernel)
def q9_T:=0xe8e8e8e8e8e8e8e8
def q9_R:L1:=[0,1,2]
def q9_E:L3:=[(0,2,3),(1,1,3),(2,1,5)]
theorem q9_B:bOK q9_T q9_R q9_E=true:=by decide +kernel
def q9_Z:List SD:=[]
theorem q9_Z_ok:∀ s∈q9_Z,SP true q9_R q9_T s:=zN
def q9_C:List (Nat×L3):=[]
def q9_t:Tb:=(q9_C.map (mC true q9_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[3,5,6,7],[0,1,2,4])
theorem q9_tp:TP true q9_R q9_T q9_t:=mTP (cG q9_Z_ok (by decide +kernel)) (by decide +kernel)
def q9_PM:L1:=[8,32,64,128]
def q9_QM:L1:=[1,2,4,16]
def q9_C16:=t16 q9_t.cuts
theorem q9_cfg:DC true q9_R q9_T q9_E q9_t 0 0 15 4 4 16 4369 65535 q9_PM q9_QM q9_C16 K0:=mDC q9_B q9_tp (by decide +kernel)
def q9_P:L2:=[]
def q9_d3:L2:=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem q9_l3:LN true q9_T 3 q9_d3:=lSF (nl:=0) (nx:=[]) (dH q9_P 0 0 []) q9_cfg (LN0 true q9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem q9_L:Lw true q9_R q9_T 4:=lSr q9_B q9_l3 (by decide +kernel)
def qa_T:=0xaf80af80af80af8
def qa_R:L1:=[0,1,2,3]
def qa_E:L3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem qa_B:bOK qa_T qa_R qa_E=true:=by decide +kernel
def qa_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem qa_Z_ok:∀ s∈qa_Z,SP true qa_R qa_T s:=zC (mS (w:=1) qa_B q3_B q3_L (by decide +kernel)) ((zN))
def qa_C:List (Nat×L3):=[(0,[])]
def qa_t:Tb:=(qa_C.map (mC true qa_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem qa_tp:TP true qa_R qa_T qa_t:=mTP (cG qa_Z_ok (by decide +kernel)) (by decide +kernel)
def qa_PM:L1:=[8,16,32,64,128,512,2048]
def qa_QM:L1:=[1,2,4,256,1024,4096,8192,16384,32768]
def qa_C16:=t16 qa_t.cuts
theorem qa_cfg:DC true qa_R qa_T qa_E qa_t 1 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) qa_PM qa_QM qa_C16 K0:=mDC qa_B qa_tp (by decide +kernel)
def qa_P:L2:=[[0]]
def qa_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qa_l4:LN true qa_T 4 qa_d4:=lSF (nl:=0) (nx:=[]) (dH qa_P 1 2 [230]) qa_cfg (LN0 true qa_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qa_L:Lw true qa_R qa_T 5:=lSr qa_B qa_l4 (by decide +kernel)
def qb_T:=0x1bee1bee1bee1bee
def qb_R:L1:=[0,1,2,3]
def qb_E:L3:=[(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
theorem qb_B:bOK qb_T qb_R qb_E=true:=by decide +kernel
def qb_Z:List SD:=[(0x3333333333333333,4,[3,0,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem qb_Z_ok:∀ s∈qb_Z,SP true qb_R qb_T s:=zC (mS (w:=0) qb_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=0) qb_B q8_B q8_L (by decide +kernel)) (zC (mS (w:=4) qb_B q0_B q0_L (by decide +kernel)) ((zN))))
def qb_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(1,[(3,0,2)]),(2,[(1,0,1)]),(1,[(1,0,2)]),(1,[(1,0,1)])]
def qb_t:Tb:=(qb_C.map (mC true qb_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
theorem qb_tp:TP true qb_R qb_T qb_t:=mTP (cG qb_Z_ok (by decide +kernel)) (by decide +kernel)
def qb_PM:L1:=[2,4,8,32,64,128,256,512,2048,4096]
def qb_QM:L1:=[1,16,1024,8192,16384,32768]
def qb_C16:=t16 qb_t.cuts
theorem qb_cfg:DC true qb_R qb_T qb_E qb_t 7 7 63 10 6 64 0x41041041041041 0xfffffffffffffff qb_PM qb_QM qb_C16 K0:=mDC qb_B qb_tp (by decide +kernel)
def qb_P:L2:=[[0,1,4,2,6,7,8,9,10,3,5,11]]
def qb_d2:L2:=[[y03,y0G,yk]]
set_option maxHeartbeats 0 in
theorem qb_l2:LN true qb_T 2 qb_d2:=lSF (nl:=0) (nx:=[]) (dH qb_P 1 1 [2]) qb_cfg (LN0 true qb_T 1) rfl rfl (by decide +kernel)
def qb_x2:=t16 qb_d2
theorem qb_n2:1=qb_d2.length:=rfl
def qb_d3:L2:=[[y03,y0G,y2,y4],[yV,y0G,y2,y4],[y1,y4T,y2,y4],[y1,0xeecceecceecceecc,y2,y4]]
set_option maxHeartbeats 0 in
theorem qb_l3:LN true qb_T 3 qb_d3:=lSF (nl:=1) (nx:=qb_x2) (dH qb_P 3 3 [594]) qb_cfg qb_l2 qb_n2 rfl (by decide +kernel)
def qb_x3:=t16 qb_d3
theorem qb_n3:4=qb_d3.length:=rfl
def qb_d4:L2:=[[y0r,y1,y0,y2,y4],[y03,y1,y0,y2,y4],[yV,y1,y0,y2,y4],[y1,y0,y2,y4,yD],[y1,y0G,y2,y4]]
set_option maxHeartbeats 0 in
theorem qb_l4:LN true qb_T 4 qb_d4:=lSF (nl:=4) (nx:=qb_x3) (dH qb_P 29 29 [0x7031315980136a130044242654242]) qb_cfg qb_l3 qb_n3 rfl (by decide +kernel)
def qb_x4:=t16 qb_d4
theorem qb_n4:5=qb_d4.length:=rfl
def qb_d5:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qb_l5:LN true qb_T 5 qb_d5:=lSF (nl:=5) (nx:=qb_x4) (dH qb_P 19 23 [0xb00001e13178560e51e23]) qb_cfg qb_l4 qb_n4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qb_L:Lw true qb_R qb_T 6:=lSr qb_B qb_l5 (by decide +kernel)
def qc_T:=0x1ffa1ffa1ffa1ffa
def qc_R:L1:=[0,1,2,3]
def qc_E:L3:=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem qc_B:bOK qc_T qc_R qc_E=true:=by decide +kernel
def qc_Z:List SD:=[(0x3333333333333333,5,[0,2,3],false)]
theorem qc_Z_ok:∀ s∈qc_Z,SP true qc_R qc_T s:=zC (mS (w:=0) qc_B q5_B q5_L (by decide +kernel)) ((zN))
def qc_C:List (Nat×L3):=[(0,[])]
def qc_t:Tb:=(qc_C.map (mC true qc_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
theorem qc_tp:TP true qc_R qc_T qc_t:=mTP (cG qc_Z_ok (by decide +kernel)) (by decide +kernel)
def qc_PM:L1:=[2,8,16,32,64,128,256,512,1024,2048,4096]
def qc_QM:L1:=[1,4,8192,16384,32768]
def qc_C16:=t16 qc_t.cuts
theorem qc_cfg:DC true qc_R qc_T qc_E qc_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff qc_PM qc_QM qc_C16 K0:=mDC qc_B qc_tp (by decide +kernel)
def qc_P:L2:=[[0]]
def qc_d5:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qc_l5:LN true qc_T 5 qc_d5:=lSF (nl:=0) (nx:=[]) (dH qc_P 1 4 [0xefd0]) qc_cfg (LN0 true qc_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qc_L:Lw true qc_R qc_T 6:=lSr qc_B qc_l5 (by decide +kernel)
def qd_T:=0x2aec2aec2aec2aec
def qd_R:L1:=[0,1,2,3]
def qd_E:L3:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem qd_B:bOK qd_T qd_R qd_E=true:=by decide +kernel
def qd_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
theorem qd_Z_ok:∀ s∈qd_Z,SP true qd_R qd_T s:=zC (mS (w:=1) qd_B q5_B q5_L (by decide +kernel)) ((zN))
def qd_C:List (Nat×L3):=[(0,[])]
def qd_t:Tb:=(qd_C.map (mC true qd_Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
theorem qd_tp:TP true qd_R qd_T qd_t:=mTP (cG qd_Z_ok (by decide +kernel)) (by decide +kernel)
def qd_PM:L1:=[4,8,32,64,128,512,2048,8192]
def qd_QM:L1:=[1,2,16,256,1024,4096,16384,32768]
def qd_C16:=t16 qd_t.cuts
theorem qd_cfg:DC true qd_R qd_T qd_E qd_t 1 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) qd_PM qd_QM qd_C16 K0:=mDC qd_B qd_tp (by decide +kernel)
def qd_P:L2:=[[0]]
def qd_d5:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qd_l5:LN true qd_T 5 qd_d5:=lSF (nl:=0) (nx:=[]) (dH qd_P 1 4 [0xef90]) qd_cfg (LN0 true qd_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qd_L:Lw true qd_R qd_T 6:=lSr qd_B qd_l5 (by decide +kernel)
def qe_T:=0x2cec2cec2cec2cec
def qe_R:L1:=[0,1,2,3]
def qe_E:L3:=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem qe_B:bOK qe_T qe_R qe_E=true:=by decide +kernel
def qe_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem qe_Z_ok:∀ s∈qe_Z,SP true qe_R qe_T s:=zC (mS (w:=1) qe_B q4_B q4_L (by decide +kernel)) ((zN))
def qe_C:List (Nat×L3):=[(0,[])]
def qe_t:Tb:=(qe_C.map (mC true qe_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
theorem qe_tp:TP true qe_R qe_T qe_t:=mTP (cG qe_Z_ok (by decide +kernel)) (by decide +kernel)
def qe_PM:L1:=[4,8,32,64,128,1024,2048,8192]
def qe_QM:L1:=[1,2,16,256,512,4096,16384,32768]
def qe_C16:=t16 qe_t.cuts
theorem qe_cfg:DC true qe_R qe_T qe_E qe_t 1 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) qe_PM qe_QM qe_C16 K0:=mDC qe_B qe_tp (by decide +kernel)
def qe_P:L2:=[[0]]
def qe_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qe_l4:LN true qe_T 4 qe_d4:=lSF (nl:=0) (nx:=[]) (dH qe_P 1 2 [230]) qe_cfg (LN0 true qe_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qe_L:Lw true qe_R qe_T 5:=lSr qe_B qe_l4 (by decide +kernel)
def qf_T:=0x2ee22ee22ee22ee2
def qf_R:L1:=[0,1,2,3]
def qf_E:L3:=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem qf_B:bOK qf_T qf_R qf_E=true:=by decide +kernel
def qf_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0x5555555555555555,4,[1,2,3],false)]
theorem qf_Z_ok:∀ s∈qf_Z,SP true qf_R qf_T s:=zC (mS (w:=1) qf_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=0) qf_B q1_B q1_L (by decide +kernel)) ((zN)))
def qf_C:List (Nat×L3):=[(0,[]),(1,[]),(0,[(0,0,1)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(1,[(0,0,1)])]
def qf_t:Tb:=(qf_C.map (mC true qf_Z),[],[[],[2]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
theorem qf_tp:TP true qf_R qf_T qf_t:=mTP (cG qf_Z_ok (by decide +kernel)) (by decide +kernel)
def qf_PM:L1:=[2,32,64,128,512,1024,2048,8192]
def qf_QM:L1:=[1,4,8,16,256,4096,16384,32768]
def qf_C16:=t16 qf_t.cuts
theorem qf_cfg:DC true qf_R qf_T qf_E qf_t 8 8 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) qf_PM qf_QM qf_C16 K0:=mDC qf_B qf_tp (by decide +kernel)
def qf_P:L2:=[[0,10,9,8,11,1,2,20,15,3,4,17,24,7,6,13],[12,5,26,18,21,22,14,16,19]]
def qf_d1:L2:=[[yu,0x2e2e2e2e2e2e2e2e],[y7,0xee22ee22ee22ee22]]
set_option maxHeartbeats 0 in
theorem qf_l1:LN true qf_T 1 qf_d1:=lSF (nl:=0) (nx:=[]) (dH qf_P 0 0 []) qf_cfg (LN0 true qf_T 0) rfl rfl (by decide +kernel)
def qf_x1:=t16 qf_d1
theorem qf_n1:2=qf_d1.length:=rfl
def qf_d2:L2:=[[yu,yi,yE],[yu,y7,y0G],[0xff00ff00ff00ff0,y1,y0],[yE,y7,y9]]
set_option maxHeartbeats 0 in
theorem qf_l2:LN true qf_T 2 qf_d2:=lSF (nl:=2) (nx:=qf_x1) (dH qf_P 6 6 [0x132342]) qf_cfg qf_l1 qf_n1 rfl (by decide +kernel)
def qf_x2:=t16 qf_d2
theorem qf_n2:4=qf_d2.length:=rfl
def qf_d3:L2:=[[yu,yi,y1,y0],[yu,y1,y7,y0],[yu,y1,y9,y2],[y0C,yv,y1,y0],[0xfc00fc00fc00fc,y1,y0,y2],[y1,y7,y9,y0],[y1,y3B,y0,y4],[y1,y0,yk,yA],[y1,y0,y4K,y4],[y1,y0,y2,y25]]
set_option maxHeartbeats 0 in
theorem qf_l3:LN true qf_T 3 qf_d3:=lSF (nl:=4) (nx:=qf_x2) (dH qf_P 5 5 [0x32141]) qf_cfg qf_l2 qf_n2 rfl (by decide +kernel)
def qf_x3:=t16 qf_d3
theorem qf_n3:10=qf_d3.length:=rfl
def qf_d4:L2:=[[yu,y1,y0,y2],[yu,y1,y0,y2,y4],[y0C,y1,y0,y2,y4],[yB,y1,y0,y2,y4],[y1,y7,y0,y2,y4],[y1,y7,y0,y4],[y1,y0,yk,y2,y4],[y1,y0,y2,y0x,y4],[y1,y0,y2,y4,yA]]
set_option maxHeartbeats 0 in
theorem qf_l4:LN true qf_T 4 qf_d4:=lSF (nl:=10) (nx:=qf_x3) (dH qf_P 31 41 [0x9a1b69a2305146b0b10576b26b27b3b428b3b7b58]) qf_cfg qf_l3 qf_n3 rfl (by decide +kernel)
def qf_x4:=t16 qf_d4
theorem qf_n4:9=qf_d4.length:=rfl
def qf_d5:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qf_l5:LN true qf_T 5 qf_d5:=lSF (nl:=9) (nx:=qf_x4) (dH qf_P 20 32 [0xe250e6b5b48b8b04b9bab1237bbbc1bd]) qf_cfg qf_l4 qf_n4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qf_L:Lw true qf_R qf_T 6:=lSr qf_B qf_l5 (by decide +kernel)
def qg_T:=0x2ff22ff22ff22ff2
def qg_R:L1:=[0,1,2,3]
def qg_E:L3:=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem qg_B:bOK qg_T qg_R qg_E=true:=by decide +kernel
def qg_Z:List SD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem qg_Z_ok:∀ s∈qg_Z,SP true qg_R qg_T s:=zC (mS (w:=0) qg_B q8_B q8_L (by decide +kernel)) ((zN))
def qg_C:List (Nat×L3):=[(0,[])]
def qg_t:Tb:=(qg_C.map (mC true qg_Z),[],[[],[2]],[1,4,5,6,7,8,9,10,11,13],[0,2,3,12,14,15])
theorem qg_tp:TP true qg_R qg_T qg_t:=mTP (cG qg_Z_ok (by decide +kernel)) (by decide +kernel)
def qg_PM:L1:=[2,16,32,64,128,256,512,1024,2048,8192]
def qg_QM:L1:=[1,4,8,4096,16384,32768]
def qg_C16:=t16 qg_t.cuts
theorem qg_cfg:DC true qg_R qg_T qg_E qg_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff qg_PM qg_QM qg_C16 K0:=mDC qg_B qg_tp (by decide +kernel)
def qg_P:L2:=[[0]]
def qg_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qg_l4:LN true qg_T 4 qg_d4:=lSF (nl:=0) (nx:=[]) (dH qg_P 1 2 [227]) qg_cfg (LN0 true qg_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qg_L:Lw true qg_R qg_T 5:=lSr qg_B qg_l4 (by decide +kernel)
def qh_T:=0x3cfe3cfe3cfe3cfe
def qh_R:L1:=[0,1,2,3]
def qh_E:L3:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem qh_B:bOK qh_T qh_R qh_E=true:=by decide +kernel
def qh_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true)]
theorem qh_Z_ok:∀ s∈qh_Z,SP true qh_R qh_T s:=zC (mS (w:=0) qh_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=1) qh_B q6_B q6_L (by decide +kernel)) ((zN)))
def qh_C:List (Nat×L3):=[(0,[]),(1,[]),(1,[(2,0,2)]),(0,[(2,0,2)]),(1,[(0,0,1)]),(0,[(0,0,2)])]
def qh_t:Tb:=(qh_C.map (mC true qh_Z),[],[[],[1]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
theorem qh_tp:TP true qh_R qh_T qh_t:=mTP (cG qh_Z_ok (by decide +kernel)) (by decide +kernel)
def qh_PM:L1:=[2,4,8,16,32,64,128,1024,2048,4096,8192]
def qh_QM:L1:=[1,256,512,16384,32768]
def qh_C16:=t16 qh_t.cuts
theorem qh_cfg:DC true qh_R qh_T qh_E qh_t 6 6 31 11 5 32 0x4210842108421 0x7fffffffffffff qh_PM qh_QM qh_C16 K0:=mDC qh_B qh_tp (by decide +kernel)
def qh_P:L2:=[[0,1,6,10,12,9,13,3,2,4,5,11,7,14,15,17],[19,8]]
def qh_d2:L2:=[[y0r,yz,y2]]
set_option maxHeartbeats 0 in
theorem qh_l2:LN true qh_T 2 qh_d2:=lSF (nl:=0) (nx:=[]) (dH qh_P 0 0 []) qh_cfg (LN0 true qh_T 1) rfl rfl (by decide +kernel)
def qh_x2:=t16 qh_d2
theorem qh_n2:1=qh_d2.length:=rfl
def qh_d3:L2:=[[y1,y7,y0x,y4],[y1,yz,y2,y4],[y1,y0,y2F,y2],[y1,y0,y2,y1J],[y1,y0,y0Z,y4]]
set_option maxHeartbeats 0 in
theorem qh_l3:LN true qh_T 3 qh_d3:=lSF (nl:=1) (nx:=qh_x2) (dH qh_P 1 1 [2]) qh_cfg qh_l2 qh_n2 rfl (by decide +kernel)
def qh_x3:=t16 qh_d3
theorem qh_n3:5=qh_d3.length:=rfl
def qh_d4:L2:=[[yu,y1,y0,y2,y4],[yi,y1,y0,y2,y4],[yv,y1,y0,y2,y4],[y1,y7,y0,y2,y4],[y1,y9,y0,y2,y4],[y1,y0,y2,y0x,y4],[y1,y0,y2,y4,y3g]]
set_option maxHeartbeats 0 in
theorem qh_l4:LN true qh_T 4 qh_d4:=lSF (nl:=5) (nx:=qh_x3) (dH qh_P 24 24 [0x103471056108102109a10210]) qh_cfg qh_l3 qh_n3 rfl (by decide +kernel)
def qh_x4:=t16 qh_d4
theorem qh_n4:7=qh_d4.length:=rfl
def qh_d5:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qh_l5:LN true qh_T 5 qh_d5:=lSF (nl:=7) (nx:=qh_x4) (dH qh_P 24 33 [0x10e210e210005b0b1b2342b3b4b56b6]) qh_cfg qh_l4 qh_n4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qh_L:Lw true qh_R qh_T 6:=lSr qh_B qh_l5 (by decide +kernel)
def qi_T:=0x3efe3efe3efe3efe
def qi_R:L1:=[0,1,2,3]
def qi_E:L3:=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem qi_B:bOK qi_T qi_R qi_E=true:=by decide +kernel
def qi_Z:List SD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem qi_Z_ok:∀ s∈qi_Z,SP true qi_R qi_T s:=zC (mS (w:=8) qi_B q3_B q3_L (by decide +kernel)) ((zN))
def qi_C:List (Nat×L3):=[(0,[])]
def qi_t:Tb:=(qi_C.map (mC true qi_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem qi_tp:TP true qi_R qi_T qi_t:=mTP (cG qi_Z_ok (by decide +kernel)) (by decide +kernel)
def qi_PM:L1:=[2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def qi_QM:L1:=[1,256,16384,32768]
def qi_C16:=t16 qi_t.cuts
theorem qi_cfg:DC true qi_R qi_T qi_E qi_t 1 1 15 12 4 16 18764998447377 0xffffffffffff qi_PM qi_QM qi_C16 K0:=mDC qi_B qi_tp (by decide +kernel)
def qi_P:L2:=[[0]]
def qi_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qi_l4:LN true qi_T 4 qi_d4:=lSF (nl:=0) (nx:=[]) (dH qi_P 1 2 [230]) qi_cfg (LN0 true qi_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qi_L:Lw true qi_R qi_T 5:=lSr qi_B qi_l4 (by decide +kernel)
def qj_T:=0x6ee66ee66ee66ee6
def qj_R:L1:=[0,1,2,3]
def qj_E:L3:=[(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem qj_B:bOK qj_T qj_R qj_E=true:=by decide +kernel
def qj_Z:List SD:=[(0xcccccccccccccccc,4,[0,2,3],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff,4,[2,0,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem qj_Z_ok:∀ s∈qj_Z,SP true qj_R qj_T s:=zC (mS (w:=2) qj_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=1) qj_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=0) qj_B q7_B q7_L (by decide +kernel)) (zC (mS (w:=4) qj_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=0) qj_B q7_B q7_L (by decide +kernel)) (zC (mS (w:=8) qj_B q4_B q4_L (by decide +kernel)) ((zN)))))))
def qj_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(3,0,1)]),(0,[(2,0,2)]),(3,[(2,0,2)]),(4,[(3,0,2)]),(1,[(2,0,1)]),(5,[(2,1,2)]),(4,[(0,0,2)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(4,[(0,0,1)]),(5,[(0,0,2)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,1)])]
def qj_t:Tb:=(qj_C.map (mC true qj_Z),[],[[],[0],[0,2],[2]],[1,2,5,6,7,9,10,11,13,14],[0,3,4,8,12,15])
set_option maxHeartbeats 0 in
theorem qj_tp:TP true qj_R qj_T qj_t:=mTP (cG qj_Z_ok (by decide +kernel)) (by decide +kernel)
def qj_PM:L1:=[2,4,32,64,128,512,1024,2048,8192,16384]
def qj_QM:L1:=[1,8,16,256,4096,32768]
def qj_C16:=t16 qj_t.cuts
theorem qj_cfg:DC true qj_R qj_T qj_E qj_t 21 21 63 10 6 64 0x41041041041041 0xfffffffffffffff qj_PM qj_QM qj_C16 K0:=mDC qj_B qj_tp (by decide +kernel)
def qj_P:L2:=[[1,2,0,5,7,3,4,22,23,18,10,14,15,21,24,26],[25,8,6,17,29,30,16,35,32,12,27,39,61,48,57,59],[53,28,68,55,42,19,9,11,37,13,20,41,38]]
def qj_d1:L2:=[[y21,0x6e6e6e6e6e6e6e6e],[yU,y0L],[y0h,0xee66ee66ee66ee66],[y0p,y19]]
set_option maxHeartbeats 0 in
theorem qj_l1:LN true qj_T 1 qj_d1:=lSF (nl:=0) (nx:=[]) (dH qj_P 0 0 []) qj_cfg (LN0 true qj_T 0) rfl rfl (by decide +kernel)
def qj_x1:=t16 qj_d1
theorem qj_n1:4=qj_d1.length:=rfl
def qj_d2:L2:=[[y21,y0h,y0G],[y21,y0p,y0],[y0r,y0p,y19],[y0r,y0p,y4T],[yU,y0L],[yU,y0L,yf],[yU,y0L,y1],[yU,y0L,y2],[yU,y0h,y0],[yU,yf,0xecececececececec],[y0p,y1,y19],[y0p,y19],[y0p,y19,y2]]
set_option maxHeartbeats 0 in
theorem qj_l2:LN true qj_T 2 qj_d2:=lSF (nl:=4) (nx:=qj_x1) (dH qj_P 6 9 [0x8b2b3b377]) qj_cfg qj_l1 qj_n1 rfl (by decide +kernel)
def qj_x2:=t16 qj_d2
theorem qj_n2:13=qj_d2.length:=rfl
def qj_d3:L2:=[[y21,0x808080808080808,y1,y0],[y21,y0h,y1,y0],[y0r,y0p,y0],[y0r,y0p,y0,y4],[yU,yf,y0],[yU,yf,y0,y2],[y0h,0x8800880088008800,y1,y0]]
set_option maxHeartbeats 0 in
theorem qj_l3:LN true qj_T 3 qj_d3:=lSF (nl:=13) (nx:=qj_x2) (dH qj_P 21 39 [0xc1c27bcb27b38c3bdc4b9bab4c5b5c6c7c8b9c9]) qj_cfg qj_l2 qj_n2 rfl (by decide +kernel)
def qj_x3:=t16 qj_d3
theorem qj_n3:7=qj_d3.length:=rfl
def qj_d4:L2:=[[y21,yg,y1,y0,y2],[y0r,yi,y1,y0],[y0r,y1,y7,y0],[yU,y1,y0,y2],[y0h,yg,y1,y0,y4],[yf,y1,y9,y0],[y0p,y1,y0,y4]]
set_option maxHeartbeats 0 in
theorem qj_l4:LN true qj_T 4 qj_d4:=lSF (nl:=7) (nx:=qj_x3) (dH qj_P 72 106 [0x6ca97b24cba44cc4cdb6e0a8b74bebe44b7ceb746633449b4b599445cfabf7b0b89b8e0b0c0b1b19b1b5b1bb5511b0b0aaab38b0b0]) qj_cfg qj_l3 qj_n3 rfl (by decide +kernel)
def qj_x4:=t16 qj_d4
theorem qj_n4:7=qj_d4.length:=rfl
def qj_d5:L2:=[[y0r,y1,y0,y2],[yg,y1,y0,y2,y4],[yf,y1,y0,y4]]
set_option maxHeartbeats 0 in
theorem qj_l5:LN true qj_T 5 qj_d5:=lSF (nl:=7) (nx:=qj_x4) (dH qj_P 58 81 [0x603e2d03e10e7b784b6742202b5115bc551c0663b23362e10e22e10101e2d11e10e7b1b4bbbbbab1]) qj_cfg qj_l4 qj_n4 rfl (by decide +kernel)
def qj_x5:=t16 qj_d5
theorem qj_n5:3=qj_d5.length:=rfl
def qj_d6:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qj_l6:LN true qj_T 6 qj_d6:=lSF (nl:=3) (nx:=qj_x5) (dH qj_P 32 39 [0x72201805ba06bd03b201b425bf26b923b321515]) qj_cfg qj_l5 qj_n5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qj_L:Lw true qj_R qj_T 7:=lSr qj_B qj_l6 (by decide +kernel)
def qk_T:=0x6ffa6ffa6ffa6ffa
def qk_R:L1:=[0,1,2,3]
def qk_E:L3:=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem qk_B:bOK qk_T qk_R qk_E=true:=by decide +kernel
def qk_Z:List SD:=[(0xcccccccccccccccc,5,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xff00ff00ff00ff00,4,[2,0,1],true),(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem qk_Z_ok:∀ s∈qk_Z,SP true qk_R qk_T s:=zC (mS (w:=2) qk_B q5_B q5_L (by decide +kernel)) (zC (mS (w:=0) qk_B q7_B q7_L (by decide +kernel)) (zC (mS (w:=4) qk_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=8) qk_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=0) qk_B q8_B q8_L (by decide +kernel)) ((zN))))))
def qk_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,1,2)]),(3,[(2,0,2)]),(2,[(2,0,2)]),(3,[(0,0,2)]),(3,[(2,0,1)]),(4,[(3,0,1)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(0,[(3,0,1)])]
def qk_t:Tb:=(qk_C.map (mC true qk_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,13,14],[0,2,12,15])
set_option maxHeartbeats 0 in
theorem qk_tp:TP true qk_R qk_T qk_t:=mTP (cG qk_Z_ok (by decide +kernel)) (by decide +kernel)
def qk_PM:L1:=[2,8,16,32,64,128,256,512,1024,2048,8192,16384]
def qk_QM:L1:=[1,4,4096,32768]
def qk_C16:=t16 qk_t.cuts
theorem qk_cfg:DC true qk_R qk_T qk_E qk_t 14 14 15 12 4 16 18764998447377 0xffffffffffff qk_PM qk_QM qk_C16 K0:=mDC qk_B qk_tp (by decide +kernel)
def qk_P:L2:=[[2,0,4,1,3,17,16,11,15,10,18,14,6,9,12,8],[19,7,27,13,25,22,21,26,20,5]]
def qk_d1:L2:=[[yO,0x5f0a5f0a5f0a5f0a],[0x3afa3afa3afa3afa,y03]]
set_option maxHeartbeats 0 in
theorem qk_l1:LN true qk_T 1 qk_d1:=lSF (nl:=0) (nx:=[]) (dH qk_P 0 0 []) qk_cfg (LN0 true qk_T 0) rfl rfl (by decide +kernel)
def qk_x1:=t16 qk_d1
theorem qk_n1:2=qk_d1.length:=rfl
def qk_d2:L2:=[[y0r,yX,yT],[yO,yf,yD],[yT,yJ,yD],[y3I,y1,y2F]]
set_option maxHeartbeats 0 in
theorem qk_l2:LN true qk_T 2 qk_d2:=lSF (nl:=2) (nx:=qk_x1) (dH qk_P 4 5 [0x56b05]) qk_cfg qk_l1 qk_n1 rfl (by decide +kernel)
def qk_x2:=t16 qk_d2
theorem qk_n2:4=qk_d2.length:=rfl
def qk_d3:L2:=[[yB,y3I,y1,y4],[yO,y03,y1,y2],[yO,yf,y1,y4],[yT,y7,y4,yD]]
set_option maxHeartbeats 0 in
theorem qk_l3:LN true qk_T 3 qk_d3:=lSF (nl:=4) (nx:=qk_x2) (dH qk_P 4 4 [0x5a86]) qk_cfg qk_l2 qk_n2 rfl (by decide +kernel)
def qk_x3:=t16 qk_d3
theorem qk_n3:4=qk_d3.length:=rfl
def qk_d4:L2:=[[yO,y1,y2,y4],[0x5000500050005000,y1,y0,y2,y4],[yT,y1,y7,y4],[yT,y1,y9,y2,y4],[yT,y1,y0,yk,y4],[y3I,y1,y0,y2,y4],[y1,yJ,yk,y2,y4],[y1,y0,y2,0xfaaafaaafaaafaaa,y4]]
set_option maxHeartbeats 0 in
theorem qk_l4:LN true qk_T 4 qk_d4:=lSF (nl:=4) (nx:=qk_x3) (dH qk_P 34 45 [0x22116b3b18b1b3001197579b5b2934b294b01b1b6b421]) qk_cfg qk_l3 qk_n3 rfl (by decide +kernel)
def qk_x4:=t16 qk_d4
theorem qk_n4:8=qk_d4.length:=rfl
def qk_d5:L2:=[[yT,y1,y0,y2,y4],[y1,y7,y2,y4],[y1,y0,yk,y2,y4]]
set_option maxHeartbeats 0 in
theorem qk_l5:LN true qk_T 5 qk_d5:=lSF (nl:=8) (nx:=qk_x4) (dH qk_P 71 85 [0x3211233844b73033b23906005b8a072720e267b47b91112e2ba0e13bb380a4bc2bd2121be1004440e340]) qk_cfg qk_l4 qk_n4 rfl (by decide +kernel)
def qk_x5:=t16 qk_d5
theorem qk_n5:3=qk_d5.length:=rfl
def qk_d6:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qk_l6:LN true qk_T 6 qk_d6:=lSF (nl:=3) (nx:=qk_x5) (dH qk_P 20 24 [0xe2303b03435181e2a1e16040]) qk_cfg qk_l5 qk_n5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qk_L:Lw true qk_R qk_T 7:=lSr qk_B qk_l6 (by decide +kernel)
def ql_T:=0xace0ace0ace0ace0
def ql_R:L1:=[0,1,2,3]
def ql_E:L3:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem ql_B:bOK ql_T ql_R ql_E=true:=by decide +kernel
def ql_Z:List SD:=[(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem ql_Z_ok:∀ s∈ql_Z,SP true ql_R ql_T s:=zC (mS (w:=2) ql_B q7_B q7_L (by decide +kernel)) (zC (mS (w:=0) ql_B q1_B q1_L (by decide +kernel)) ((zN)))
def ql_C:List (Nat×L3):=[(0,[]),(1,[]),(0,[(3,0,1)])]
def ql_t:Tb:=(ql_C.map (mC true ql_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
theorem ql_tp:TP true ql_R ql_T ql_t:=mTP (cG ql_Z_ok (by decide +kernel)) (by decide +kernel)
def ql_PM:L1:=[32,64,128,1024,2048,8192,32768]
def ql_QM:L1:=[1,2,4,8,16,256,512,4096,16384]
def ql_C16:=t16 ql_t.cuts
theorem ql_cfg:DC true ql_R ql_T ql_E ql_t 3 3 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) ql_PM ql_QM ql_C16 K0:=mDC ql_B ql_tp (by decide +kernel)
def ql_P:L2:=[[0,1,6,2,3,4,5,7]]
def ql_d3:L2:=[[y0B,y1,y2,y4],[y3M,y0,y2,y4],[y1,y0u,y2,y4],[y3F,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem ql_l3:LN true ql_T 3 ql_d3:=lSF (nl:=0) (nx:=[]) (dH ql_P 0 0 []) ql_cfg (LN0 true ql_T 2) rfl rfl (by decide +kernel)
def ql_x3:=t16 ql_d3
theorem ql_n3:4=ql_d3.length:=rfl
def ql_d4:L2:=[[y0C,y1,y0,y2,y4],[yv,y1,y0,y2,y4],[yT,y0,y2,y4],[y1,y0,yk,y2,y4],[y1,y0,y2,y4,yA]]
set_option maxHeartbeats 0 in
theorem ql_l4:LN true ql_T 4 ql_d4:=lSF (nl:=4) (nx:=ql_x3) (dH ql_P 12 12 [0x211133041560]) ql_cfg ql_l3 ql_n3 rfl (by decide +kernel)
def ql_x4:=t16 ql_d4
theorem ql_n4:5=ql_d4.length:=rfl
def ql_d5:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem ql_l5:LN true ql_T 5 ql_d5:=lSF (nl:=5) (nx:=ql_x4) (dH ql_P 12 16 [0xe21e261e10e72745]) ql_cfg ql_l4 ql_n4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ql_L:Lw true ql_R ql_T 6:=lSr ql_B ql_l5 (by decide +kernel)
def qm_T:=0xace8ace8ace8ace8
def qm_R:L1:=[0,1,2,3]
def qm_E:L3:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem qm_B:bOK qm_T qm_R qm_E=true:=by decide +kernel
def qm_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem qm_Z_ok:∀ s∈qm_Z,SP true qm_R qm_T s:=zC (mS (w:=0) qm_B q1_B q1_L (by decide +kernel)) (zC (mS (w:=2) qm_B q8_B q8_L (by decide +kernel)) (zC (mS (w:=0) qm_B q9_B q9_L (by decide +kernel)) ((zN))))
def qm_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(0,[(2,0,2)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(1,[(3,0,2)]),(1,[(1,0,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(0,0,1)])]
def qm_t:Tb:=(qm_C.map (mC true qm_Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem qm_tp:TP true qm_R qm_T qm_t:=mTP (cG qm_Z_ok (by decide +kernel)) (by decide +kernel)
def qm_PM:L1:=[8,32,64,128,1024,2048,8192,32768]
def qm_QM:L1:=[1,2,4,16,256,512,4096,16384]
def qm_C16:=t16 qm_t.cuts
theorem qm_cfg:DC true qm_R qm_T qm_E qm_t 11 11 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) qm_PM qm_QM qm_C16 K0:=mDC qm_B qm_tp (by decide +kernel)
def qm_P:L2:=[[0,2,1,7,12,3,6,13,24,15,11,16,14,21,23,22],[17,18,25,8,38,4,9,20,35,42,33,46,19,26,54,55],[29,32,48,31,37,39,43,44,45,49,53,5,28,56,36,10],[50,30,47,77,27,52,40,51,34,41,58,60,78,71,68,61],[73,72,57,74,75,66,76,67,59,63,69,65,64,62,70,79]]
def qm_d1:L2:=[[y0S,0xacacacacacacacac],[yi,0xa0e4a0e4a0e4a0e4],[yT,0xfcb8fcb8fcb8fcb8]]
set_option maxHeartbeats 0 in
theorem qm_l1:LN true qm_T 1 qm_d1:=lSF (nl:=0) (nx:=[]) (dH qm_P 0 0 []) qm_cfg (LN0 true qm_T 0) rfl rfl (by decide +kernel)
def qm_x1:=t16 qm_d1
theorem qm_n1:3=qm_d1.length:=rfl
def qm_d2:L2:=[[y0S,yi,yf],[y0S,yT,y0x],[yu,yi,0xa0a8a0a8a0a8a0a8],[yh,yi,y0H],[yi,0xa0eca0eca0eca0ec,y1],[0xf5a0f5a0f5a0f5a,y1,y0],[yB,yT,y0Q],[yT,y0,0xfca8fca8fca8fca8],[yT,0xfcecfcecfcecfcec,yD],[yf,y7,y0Q],[y1,y3y,y1P],[y1,y0,0xf03cf03cf03cf03c],[y3H,y0,y0Z],[y0H,y0Q,y2],[y0H,y00,y0x]]
set_option maxHeartbeats 0 in
theorem qm_l2:LN true qm_T 2 qm_d2:=lSF (nl:=3) (nx:=qm_x1) (dH qm_P 6 6 [0x4a7a47]) qm_cfg qm_l1 qm_n1 rfl (by decide +kernel)
def qm_x2:=t16 qm_d2
theorem qm_n2:15=qm_d2.length:=rfl
def qm_d3:L2:=[[y47,y1,y0,yn],[y0S,yi,y1,y2],[y0S,yT,y0,y2],[y0S,y1,y0Q,y2],[y0S,y0H,y0,y2],[y46,y1E,y1,y0],[y45,y1,y0,y0Z],[yu,yh,yi,y1],[yu,yi,yf,y1],[yu,yi,y1,yn],[yu,yi,y1,y0Z],[yu,y5k,y0,y2],[yu,y5g,y1,y2],[yu,y1,yz,y2],[yu,y1,y0Q,y2],[yu,y1,y0u,y2],[yu,y3H,y0,y2],[y0C,y1E,y1,y0],[y0C,y1,y0,y0Z],[0xf400f400f400f4,y1,y0,y2],[yi,y3K,y1,y2],[yi,y1,y0H,y2],[y5D,y1,y2,y4],[y5D,y1,y2,yD],[y1E,yT,y0,yD],[yB,yT,y0,yD],[yT,y0Q,y0,y2],[yT,y0,y01,y2],[yT,y0,y1P,yD],[yT,y0,y0x,yD],[y5k,y0,y2,y4],[y03,y0,yC,y2],[y3M,y0,y2,yD],[y1,y7,y0Q,y2],[y1,y55,y9,y2],[y1,y3y,y2,y4],[y1,y3y,y2,yD],[y1,y0,yn,yA],[y1,y0,y1P,yA],[y1,y0,y1P,y3d],[y1,y0,y2,0xffb0ffb0ffb0ffb0],[y3H,y0,y2,y4],[y0H,y0,y2,y00],[y0H,y0,y2,yD],[y5c,y0,y2,yD],[y5b,y0,y2,yD]]
set_option maxHeartbeats 0 in
theorem qm_l3:LN true qm_T 3 qm_d3:=lSF (nl:=15) (nx:=qm_x2) (dH qm_P 28 46 [0xb4a488b0b3b4b19aba78b3b1b5b5c1bb4b6bcb2b2b0b78]) qm_cfg qm_l2 qm_n2 rfl (by decide +kernel)
def qm_x3:=t16 qm_d3
theorem qm_n3:46=qm_d3.length:=rfl
def qm_d4:L2:=[[y47,yu,y1,y0,y2],[y47,y1,y0,y2,y4],[y0S,yu,y1,y0,y2],[y0S,yr,y1,y0,y2],[y0S,y1,y0,y2],[y0S,y1,y0,y2,y4],[y0S,y1,y0,y2,yD],[y46,y1,y0,y2,y4],[y46,y1,y0,y2,yD],[y45,yu,y1,y0,y2],[y45,y1,y0,y2,y4],[yu,y0C,y1,y0,y2],[yu,yi,y1,y2],[yu,yi,y1,y2,y4],[yu,yT,y1,y0,y2],[yu,y1,y0H,y0,y2],[yu,y1,y0,yn,y2],[yu,y1,y0,y2,y0Z],[yu,y1,y0,y2,y00],[yu,y1,y0,y2,yD],[yu,y1,y0,y2,yA],[y0C,y1,y0,y2,yD],[y0C,y1,y0,y2,yA],[0xfa00fa00fa00fa,y1,y0,y2,y4],[y5O,y1,y0,y2,y4],[yi,yr,y1,y2,y4],[yi,y03,y1,y0,y2],[yi,y1,y7,y2,y4],[yi,y1,y0,y2,yD],[y1E,y1,y0,y2,y4],[y1E,y1,y0,y2,yD],[0x4040404040404040,y1,y0,y2,y4],[0x4400440044004400,yr,y1,y0,y2],[yr,yT,y0,y2,y4],[yT,y1,y9,y0,y2],[yT,y0,y2,y00,y4],[yT,y0,y2,y4,yD],[yT,y0,y2,yD],[y03,y1,y7,y0,y2],[y3M,y1,y0,y2,y4],[y3K,y1,y0,y2],[y5g,y1,y0,y2,y4],[y1,y0H,y0,y2],[y1,y0H,y0,y2,y4],[y1,y5c,y0,y2,y4],[y1,y5b,y0,y2,y4],[y1,y3E,y0,y2,y4],[y1,y7,y0,y2,yD],[y1,y55,y0,y2,y4],[y1,y9,y0,y2,y00],[y1,yz,y0,y2,y4],[y1,y0Q,y0,y2],[y1,y0Q,y0,y2,y4],[y1,y0Q,y0,y2,yD],[y1,y0u,y0,y2,y4],[y1,y0,yC,y2,y4],[y1,y0,y01,y2],[y1,y0,yn,y2,y4],[y1,y0,y1P,y2,y4],[y1,y0,y1P,y2,yD],[y1,y0,y2,y0Z,y4],[y1,y0,y2,yI,y4],[y1,y0,y2,y4,y1J],[y1,y0,y2,y4,y0E],[y1,y0,y2,y4,0xff50ff50ff50ff50],[y1,y0,y2,y4,yM],[y1,y0,y2,y4,y3d],[y1,y0,y2,yD,yA],[y1,y0,y2,yD,y3d]]
set_option maxHeartbeats 0 in
theorem qm_l4:LN true qm_T 4 qm_d4:=lSF (nl:=46) (nx:=qm_x3) (dH qm_P 204 33 [0xc2ab7916b896b135734c3b1c4b0d958b5da02c52811c64b2bc22c1b61172b3ba9a21bcb55b4b221cfd0c330b7c72c2c40d1004bbc80d20bb410d110bdb033527,0xbab90110011dbd3c97cabdbe00cb6311656c80b33966cf5116c6c320c40d220dc1d4cc0cdcd228113b8b8c9b13cc320b7b12c2be23311b8b93312c72bf0ce01c,0xa3ddd50dec5221d63c020cbce0cbd73d5]) qm_cfg qm_l3 qm_n3 rfl (by decide +kernel)
def qm_x4:=t16 qm_d4
set_option maxHeartbeats 0 in
theorem qm_n4:69=qm_d4.length:=by decide +kernel
def qm_d5:L2:=[[yu,y1,y0,y2],[yu,y1,y0,y2,y4],[y0C,y1,y0,y2,y4],[yi,y1,y0,y2,y4],[yr,y1,y0,y2,y4],[yT,y1,y0,y2,y4],[y03,y1,y0,y2],[y1,y7,y0,y2,y4],[y1,y9,y0,y2],[y1,y0,y2,y00,y4],[y1,y0,y2,y4,yD],[y1,y0,y2,y4,yA],[y1,y0,y2,yD]]
set_option maxHeartbeats 0 in
theorem qm_l5:LN true qm_T 5 qm_d5:=lSF (nl:=69) (nx:=qm_x4) (dH qm_P 290 54 [0x5c2cf795212bcd1ad92e15c55b72e1b320c3b0012b2f024f03221d651282112221c8b410c4b60b222f0411bf1c611b41bf110d2bd0b92221f05412d3bbbbcac9,0xb92e38b32000bef06bdf07cb11f08b1b09102000cc002d322c00be22da001f09b610cc0c0000d7c700babacdb70101e2dc1e10e5ce6c960f0a0bed4d4dfceb92,0x221f0bb2122b922211f0c1112e1b8f00b8cd2121e12e1000c00c000d0d0f0d2bd2f00c5001d8dd10d70e1110113d61f0e2b021f01c61f0fd8b6db00f0110d80d,0x51c8f1024211bf1e1bf0e6c7001df3ca3f11f123b593f13f14c1de]) qm_cfg qm_l4 qm_n4 rfl (by decide +kernel)
def qm_x5:=t16 qm_d5
theorem qm_n5:13=qm_d5.length:=rfl
def qm_d6:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qm_l6:LN true qm_T 6 qm_d6:=lSF (nl:=13) (nx:=qm_x5) (dH qm_P 28 37 [0x2090bc0b00b2b301b5b62b121c124a21b471]) qm_cfg qm_l5 qm_n5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qm_L:Lw true qm_R qm_T 7:=lSr qm_B qm_l6 (by decide +kernel)
def qn_T:=0xeae8eae8eae8eae8
def qn_R:L1:=[0,1,2,3]
def qn_E:L3:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem qn_B:bOK qn_T qn_R qn_E=true:=by decide +kernel
def qn_Z:List SD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem qn_Z_ok:∀ s∈qn_Z,SP true qn_R qn_T s:=zC (mS (w:=0) qn_B q9_B q9_L (by decide +kernel)) ((zN))
def qn_C:List (Nat×L3):=[(0,[])]
def qn_t:Tb:=(qn_C.map (mC true qn_Z),[],[[],[1]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
theorem qn_tp:TP true qn_R qn_T qn_t:=mTP (cG qn_Z_ok (by decide +kernel)) (by decide +kernel)
def qn_PM:L1:=[8,32,64,128,512,2048,8192,16384,32768]
def qn_QM:L1:=[1,2,4,16,256,1024,4096]
def qn_C16:=t16 qn_t.cuts
theorem qn_cfg:DC true qn_R qn_T qn_E qn_t 1 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) qn_PM qn_QM qn_C16 K0:=mDC qn_B qn_tp (by decide +kernel)
def qn_P:L2:=[[0]]
def qn_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qn_l4:LN true qn_T 4 qn_d4:=lSF (nl:=0) (nx:=[]) (dH qn_P 1 2 [228]) qn_cfg (LN0 true qn_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qn_L:Lw true qn_R qn_T 5:=lSr qn_B qn_l4 (by decide +kernel)
def qo_T:=0xeffaeffaeffaeffa
def qo_R:L1:=[0,1,2,3]
def qo_E:L3:=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem qo_B:bOK qo_T qo_R qo_E=true:=by decide +kernel
def qo_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
theorem qo_Z_ok:∀ s∈qo_Z,SP true qo_R qo_T s:=zC (mS (w:=0) qo_B q7_B q7_L (by decide +kernel)) ((zN))
def qo_C:List (Nat×L3):=[(0,[])]
def qo_t:Tb:=(qo_C.map (mC true qo_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,13,14,15],[0,2,12])
theorem qo_tp:TP true qo_R qo_T qo_t:=mTP (cG qo_Z_ok (by decide +kernel)) (by decide +kernel)
def qo_PM:L1:=[2,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def qo_QM:L1:=[1,4,4096]
def qo_C16:=t16 qo_t.cuts
theorem qo_cfg:DC true qo_R qo_T qo_E qo_t 1 1 7 13 3 8 78536544841 549755813887 qo_PM qo_QM qo_C16 K0:=mDC qo_B qo_tp (by decide +kernel)
def qo_P:L2:=[[0]]
def qo_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qo_l4:LN true qo_T 4 qo_d4:=lSF (nl:=0) (nx:=[]) (dH qo_P 1 2 [232]) qo_cfg (LN0 true qo_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qo_L:Lw true qo_R qo_T 5:=lSr qo_B qo_l4 (by decide +kernel)
def qp_T:=0xeffeeffeeffeeffe
def qp_R:L1:=[0,1,2,3]
def qp_E:L3:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem qp_B:bOK qp_T qp_R qp_E=true:=by decide +kernel
def qp_Z:List SD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem qp_Z_ok:∀ s∈qp_Z,SP true qp_R qp_T s:=zC (mS (w:=0) qp_B q8_B q8_L (by decide +kernel)) ((zN))
def qp_C:List (Nat×L3):=[(0,[])]
def qp_t:Tb:=(qp_C.map (mC true qp_Z),[],[[],[0],[0,2],[2]],[1,2,3,4,5,6,7,8,9,10,11,13,14,15],[0,12])
theorem qp_tp:TP true qp_R qp_T qp_t:=mTP (cG qp_Z_ok (by decide +kernel)) (by decide +kernel)
def qp_PM:L1:=[2,4,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def qp_QM:L1:=[1,4096]
def qp_C16:=t16 qp_t.cuts
theorem qp_cfg:DC true qp_R qp_T qp_E qp_t 1 1 3 14 2 4 89478485 268435455 qp_PM qp_QM qp_C16 K0:=mDC qp_B qp_tp (by decide +kernel)
def qp_P:L2:=[[0]]
def qp_d4:L2:=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qp_l4:LN true qp_T 4 qp_d4:=lSF (nl:=0) (nx:=[]) (dH qp_P 1 2 [235]) qp_cfg (LN0 true qp_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qp_L:Lw true qp_R qp_T 5:=lSr qp_B qp_l4 (by decide +kernel)
def qq_T:=0x3aaefa003aaefa0
def qq_R:L1:=[0,1,2,3,4]
def qq_E:L3:=[(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem qq_B:bOK qq_T qq_R qq_E=true:=by decide +kernel
def qq_Z:List SD:=[(0x3333333333333333,6,[0,3,4,2],false),(0xaaaaaaaaaaaaaaaa,6,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,3,4,1],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem qq_Z_ok:∀ s∈qq_Z,SP true qq_R qq_T s:=zC (mS (w:=0) qq_B qd_B qd_L (by decide +kernel)) (zC (mS (w:=1) qq_B qc_B qc_L (by decide +kernel)) (zC (mS (w:=0) qq_B qe_B qe_L (by decide +kernel)) (zC (mS (w:=2) qq_B qa_B qa_L (by decide +kernel)) (zC (mS (w:=2) qq_B q2_B q2_L (by decide +kernel)) ((zN))))))
def qq_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(1,[(3,2,3)]),(3,[]),(0,[(3,1,2)]),(0,[(1,1,2)]),(1,[(0,2,3)]),(2,[(2,1,3)]),(4,[]),(0,[(3,1,2),(2,3,4)]),(0,[(3,1,2),(1,3,4)]),(1,[(3,2,3),(1,0,4)]),(1,[(2,2,3)]),(0,[(2,1,2)]),(1,[(1,2,3)]),(0,[(0,1,2)]),(1,[(3,1,2)]),(0,[(0,1,2),(2,0,4)]),(1,[(3,0,3)]),(0,[(2,2,3)]),(1,[(1,0,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,0,4)]),(4,[(0,0,2)]),(1,[(3,0,2)]),(0,[(2,1,3)]),(4,[(2,0,1)]),(0,[(2,1,3),(2,0,4)]),(1,[(1,0,2)]),(0,[(1,1,3)])]
def qq_t:Tb:=(qq_C.map (mC true qq_Z),[],[[]],[5,7,8,9,10,11,13,14,15,17,19,21,23,24,25],[0,1,2,3,4,6,12,16,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem qq_tp:TP true qq_R qq_T qq_t:=mTP (cG qq_Z_ok (by decide +kernel)) (by decide +kernel)
def qq_PM:L1:=[32,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432]
def qq_QM:L1:=[1,2,4,8,16,64,4096,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def qq_C16:=t16 qq_t.cuts
set_option maxHeartbeats 0 in
theorem qq_cfg:DC true qq_R qq_T qq_E qq_t 31 31 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) qq_PM qq_QM qq_C16 K0:=mDC qq_B qq_tp (by decide +kernel)
def qq_P:L2:=[[0,2,1,4,17,9,36,11,38,8,45,7,31,46,35,32],[33,6,37,5,34,23,40,13,25,52,55,43,24,42,39,14],[50,75,21,18,41,27,28,44,3,53,19,54,57,58,67,68],[69,29,30,22,15,10,12,64,48,47,66,76,51,60,74,65],[26,71,63,20,16,73,72,62,61,70,49,59,56]]
def qq_d4:L2:=[[ys,y2i,y0,y2,y4],[ys,y1,y0,y0j,y4],[y1r,y0k,y2,y4,y3],[y1r,0xcceeeeeecceeeeee,y2,y4,y3],[y1d,y1,y0,y2,y4],[y1d,y1,y0,y2,y3],[yv,y2i,y0,y4,y3],[y0k,y1,y0j,y4,y3],[y5f,y0,y2,y4,y3],[y5f,y0,y0j,y4,y3],[0xa0aaaaaaa0aaaaaa,y0,y2,y4,y3],[y2i,y0,y2,yb,y4],[0xaaaaa0aaaaaaa0aa,y0,y2,y4,y3],[0xaaaaaaa0aaaaaaa0,y0,y2,y4,y3],[y1,y0,y0j,yb,y4],[y1,y4S,y0j,y4,y3]]
set_option maxHeartbeats 0 in
theorem qq_l4:LN true qq_T 4 qq_d4:=lSF (nl:=0) (nx:=[]) (dH qq_P 0 0 []) qq_cfg (LN0 true qq_T 3) rfl rfl (by decide +kernel)
def qq_x4:=t16 qq_d4
theorem qq_n4:16=qq_d4.length:=rfl
def qq_d5:L2:=[[0xf0000000f00,y1,y0,y2,y4,y3],[ys,yd,y1,y0,y2,y4],[ys,yd,y1,y0,y2,y3],[ys,y8,y1,y0,y2,y4],[ys,y0k,y1,y2,y4,y3],[ys,y1,y0,y2,yb,y3],[ys,y1,y0,y2,y4,yZ],[ys,y1,y0,y2,y4,yc],[y30,y1,y0,y2,y4,y3],[y0d,y1,y0,y2,y4,y3],[y1r,y0,y2,yb,y4,y3],[y1r,y0,y2,y4,y3],[yd,y0k,y1,y2,y4,y3],[yd,y1,y0,yN,y4,y3],[yd,y1,y0,y2,yb,y4],[yd,y1,y0,y2,y3,yc],[yd,y1,y0,y0j,y4,y3],[yd,y1,y4S,y2,y4,y3],[y1q,y1,y0,y2,y4,y3],[y0b,y1,y0,y2,y4,y3],[yv,y2M,y0,y2,y4,y3],[yv,y1,y0,y4,yA,y3],[yv,y1,y0,y4,y3,yZ],[y8,y1,y0,y2,yb,y4],[y8,y1,y0,y4,y3,yZ],[y0T,y1,y0,y2,y4,y3],[y0k,y1,y2,yb,y4,y3],[y0k,y1,y2,y4,y3,yc],[y5q,y1,y2,y4,y3,yc],[y2M,y0,y2,y4,y3],[y2i,y0,y2,y4,y3],[y2i,y0,y2,y4,y3,yZ],[y1,y0,y0O,y2,y4,y3],[y1,y0,y2,y27,y4,y3],[y1,y0,y2,y0Y,y4,y3],[y1,y0,y2,y0j,y4,y3],[y1,y0,y2,yb,y4,yZ],[y1,y0,y2,yb,y4,yc],[y1,y0,y2,yb,y3,yc],[y1,y0,y2,y1M,y4,y3],[y1,y0,y2,y4,y15,y3],[y1,y0,y2,y4,0xfff00000fff00000,y3],[y1,y0,y2,y4,0xfff0f0f0fff0f0f0,y3],[y1,y0,y2,y4,y3,y39],[y1,y0,y2,y4,y3,0xfffffff0fffffff0],[y1,y0,y0j,y4,y3]]
set_option maxHeartbeats 0 in
theorem qq_l5:LN true qq_T 5 qq_d5:=lSF (nl:=16) (nx:=qq_x4) (dH qq_P 90 126 [0x2c030b3b4601b103072b9c8c8b5b6895da7a00b271a0b2530712c9207b7104b5b80cacbcbcabae0c1c1b7c2b12bac1307c32c2b360303103cc203bbdb78ab4]) qq_cfg qq_l4 qq_n4 rfl (by decide +kernel)
def qq_x5:=t16 qq_d5
theorem qq_n5:46=qq_d5.length:=rfl
def qq_d6:L2:=[[ys,y1,y0,y2,y4,y3],[yd,y1,y0,y2,y4,y3],[yv,y1,y0,y2,y4,y3],[y8,y1,y0,y2,y4,y3],[y0k,y1,y2,y4,y3],[y1,y0,y2,yb,y4,y3],[y1,y0,y2,y4,yA,y3],[y1,y0,y2,y4,y3,yZ],[y1,y0,y2,y4,y3,yc]]
set_option maxHeartbeats 0 in
theorem qq_l6:LN true qq_T 6 qq_d6:=lSF (nl:=46) (nx:=qq_x5) (dH qq_P 255 9 [0xbc22bc03301dcb116b08b6bcbcc4b3b7b968b4b5cd22cd0dd333b8001dedff00bbcc11b2b6ab0b8c0ab2b4b5bdbd222f01bdf020330be111c5f03b1f041bdf05,0x51be11ce1cf22cf0330bf1c5f06bbf0711f0851bf11d0b94e193390003e14e995959595d1d2b3c0b02b02b0c9c22b0b00303f09d11f0a1c5d3d06c4ab8d4d56a,0xd62d6251d750d7030353111be1be11f0bc6c3bbc7f0cf0d2c72c7251d850d80303531ce111bf1bfd3b7f0ec6b1f0f11d92d92b6d20b60303f1031c61f11d4d58,0xb2b8b2c48]) qq_cfg qq_l5 qq_n5 rfl (by decide +kernel)
def qq_x6:=t16 qq_d6
theorem qq_n6:9=qq_d6.length:=rfl
def qq_d7:L2:=[[y1,y0,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem qq_l7:LN true qq_T 7 qq_d7:=lSF (nl:=9) (nx:=qq_x6) (dH qq_P 20 31 [0xe22e90e6b30e11b71b5181b96c3b1b4]) qq_cfg qq_l6 qq_n6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qq_L:Lw true qq_R qq_T 8:=lSr qq_B qq_l7 (by decide +kernel)
def qr_T:=0x1effffaa1effffaa
def qr_R:L1:=[0,1,2,3,4]
def qr_E:L3:=[(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem qr_B:bOK qr_T qr_R qr_E=true:=by decide +kernel
def qr_Z:List SD:=[(0x5555555555555555,7,[3,4,1,2],false),(0x3333333333333333,7,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff000000ff000000,4,[0,1,2],false),(0x3300330033003300,4,[4,0,2],true),(0xcccccccccccccccc,5,[0,3,4,2],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x3333000033330000,4,[3,0,2],true),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0x5555000055550000,4,[3,1,2],true)]
set_option maxHeartbeats 0 in
theorem qr_Z_ok:∀ s∈qr_Z,SP true qr_R qr_T s:=zC (mS (w:=0) qr_B qj_B qj_L (by decide +kernel)) (zC (mS (w:=0) qr_B qk_B qk_L (by decide +kernel)) (zC (mS (w:=4) qr_B qc_B qc_L (by decide +kernel)) (zC (mS (w:=24) qr_B q0_B q0_L (by decide +kernel)) (zC (mS (w:=8) qr_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=2) qr_B qi_B qi_L (by decide +kernel)) (zC (mS (w:=0) qr_B qo_B qo_L (by decide +kernel)) (zC (mS (w:=16) qr_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=6) qr_B q3_B q3_L (by decide +kernel)) (zC (mS (w:=16) qr_B q6_B q6_L (by decide +kernel)) ((zN)))))))))))
def qr_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(3,0,1),(2,3,4)]),(8,[]),(9,[]),(0,[(1,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(0,0,1)]),(0,[(0,0,1),(3,2,4)]),(1,[(0,2,3)]),(4,[(0,0,2)]),(0,[(0,0,1),(0,3,4)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(2,0,3),(2,1,2)]),(1,[(3,1,2)]),(0,[(2,1,3),(2,0,4),(2,0,2)]),(2,[(3,1,2)]),(0,[(2,1,3),(2,0,4)]),(1,[(3,1,3),(2,2,4)]),(0,[(3,1,3)]),(0,[(0,1,3)]),(0,[(0,0,3),(2,0,2)]),(1,[(0,1,2)]),(0,[(0,1,3),(2,0,4)]),(1,[(0,1,3),(2,2,4)]),(0,[(0,1,3),(2,0,2)]),(0,[(2,0,2)]),(0,[(2,1,2),(2,0,4)]),(8,[(1,0,1)]),(3,[(1,0,1)]),(5,[(1,0,2)])]
def qr_t:Tb:=(qr_C.map (mC true qr_Z),[],[[],[3]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28],[0,2,4,6,24,29,30,31])
set_option maxHeartbeats 0 in
theorem qr_tp:TP true qr_R qr_T qr_t:=mTP (cG qr_Z_ok (by decide +kernel)) (by decide +kernel)
def qr_PM:L1:=[2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456]
def qr_QM:L1:=[1,4,16,64,16777216,536870912,1073741824,2147483648]
def qr_C16:=t16 qr_t.cuts
set_option maxHeartbeats 0 in
theorem qr_cfg:DC true qr_R qr_T qr_E qr_t 40 40 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) qr_PM qr_QM qr_C16 K0:=mDC qr_B qr_tp (by decide +kernel)
def qr_P:L2:=[[3,5,10,2,6,25,1,8,7,0,32,35,30,20,34,18],[36,24,13,31,15,4,19,26,38,37,11,41,33,16,40,21],[12,42,22,28,45,46,47,52,9,27,23,48,49,17,56,50],[39,14,57,29,59,58,73,74,71,61,68,63,69,62,64,55],[43,51,44,53]]
def qr_d4:L2:=[[0x1000505010005050,0xeeffaaaaeeffaaaa,y2,y4,y3],[0xe0a0f0a0e0a0f0a0,y4O,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem qr_l4:LN true qr_T 4 qr_d4:=lSF (nl:=0) (nx:=[]) (dH qr_P 2 4 [0xbdd5]) qr_cfg (LN0 true qr_T 3) rfl rfl (by decide +kernel)
def qr_x4:=t16 qr_d4
theorem qr_n4:2=qr_d4.length:=rfl
def qr_d5:L2:=[[y0k,y1,y0O,y3],[y4O,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem qr_l5:LN true qr_T 5 qr_d5:=lSF (nl:=2) (nx:=qr_x4) (dH qr_P 33 53 [0x22b62225552e30b6e10e5c0bebec6b5e0be7e1bdbdbebdbebd7e9]) qr_cfg qr_l4 qr_n4 rfl (by decide +kernel)
def qr_x5:=t16 qr_d5
theorem qr_n5:2=qr_d5.length:=rfl
def qr_d6:L2:=[[yv,y0k,y1,y4,y3],[yv,0x3333000033330000,y1,y4,y3],[y41,y1,y0,yw,y4,y3],[y41,y1,y0,y2,y4,y3],[y41,y1,y0,y4,y3],[0x3300000033000000,y1,y2,y4,y3],[y0k,y1,yk,y2,y4,y3],[y0k,y1,yk,y4,y3],[y0k,y1,yw,y2,y4,y3],[y0k,y1,yw,y4,y3],[y5q,y1,y2,y4,y3],[y1,y4Z,y2,y4,y3],[y1,y0,0xf0000000f0000000,y4,y3],[y1,y0,yN,y4,y3],[y1,y0,y0O,y4,y3],[y1,y0,y0F,y4,y3],[y1,y0,y2,yb,yc],[y1,y3v,y2,y4,y3],[y1,0xccccffccccccffcc,y2,y4,y3],[y2K,y0,y2,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qr_l6:LN true qr_T 6 qr_d6:=lSF (nl:=2) (nx:=qr_x5) (dH qr_P 616 16 [0x5e715e202212e212e21e20e11e12e702e40c622c72e502210110e3101b3aab3722700803003aa8aa80ab4c1b480e180800080009aa964460003033000803113a,0xa8aa80ab4c1b480e18080e7ae1b4c1c1b4080030003b4aaab4a0e6a0ef0044c24e604412e10110e2202e202e1010112464625522121b0b1b0b1b155b11b11555,0xe15515550505102112b112151e1201211b1e11e2b10e15550e31e101b32424225522020b0b3b0b3b355b30b30501105505055505552b3b32b3b32b42b407020,0x200b3e10e6b30e35550e14414e5644464644462e11e10e1212e202e11e1b5e07c0b5e222b50110e27227444161006002120002020001010b4bbe0b4bb8e10e2,0xbb0e2bbb48b480ea80080e211cd1118e11e2cd0e11ec01311130e31e1b62bc2bcbcb6bcb6bc0e2bc0e1ce2ce200220220c30020203330e911d61118e11e10e11,0xec01311130300031e3b7111b7e10e11e2b71e601e30e31e4014e272e10e54e204e264446202e202e10e14e272e10110e24e204e264446202e202e1010177bf77,0x7bfe10e57e10efc0]) qr_cfg qr_l5 qr_n5 rfl (by decide +kernel)
def qr_x6:=t16 qr_d6
theorem qr_n6:20=qr_d6.length:=rfl
def qr_d7:L2:=[[yo,y1,y0,y2,y4,y3],[ys,y1,y0,y2,y4,y3],[yv,y1,y0,y4,y3],[y0k,y1,y2,y4,y3],[y1,y0,yk,y2,y4,y3],[y1,y0,yk,y4,y3],[y1,y0,y2,yb,y4,y3],[y1,y0,y2,y4,y3,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qr_l7:LN true qr_T 7 qr_d7:=lSF (nl:=20) (nx:=qr_x6) (dH qr_P 479 111 [0x90c8000906204d7240066303d80001010033372c82773e10e6c83e1002020002020303e203e20e2900bad90e19916004da0410660e13303008db0001e17ba71,0x7bae10110e3ba171710111010010e1110e71e103e7b23e2dc12c421c4c711c4c700c41cf212c31cf212c00101b0e345426664c9141ddb0e9cacb515c3d0d1505,0xde010112b221b2b19b2b2b19b2b23b13e2b2b11b21b2b2b100b216241624313e2b81b8212ca1b8212df313e1880e18f003e113e2833303301011b2b2b11b2b1b,0x2b1b2b11b21b2b2b100b21b81b81b8111cb1b801b8f013338cc00f02f0301011b9b9c21b9c2b9c2b90900090b901010b90e2b91d21d216060416040c91011101,0x100080cc0300030300110e81e20d3001e1c5111b7c5b7c51e10e11911191c51ec016161416141d41e30e3181f0413111313110d31e501]) qr_cfg qr_l6 qr_n6 rfl (by decide +kernel)
def qr_x7:=t16 qr_d7
theorem qr_n7:8=qr_d7.length:=rfl
def qr_d8:L2:=[[y1,y0,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem qr_l8:LN true qr_T 8 qr_d8:=lSF (nl:=8) (nx:=qr_x7) (dH qr_P 23 46 [0xef106e6f056e2f06f07c93d03c6ccf083c33d4cacbc0d1]) qr_cfg qr_l7 qr_n7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qr_L:Lw true qr_R qr_T 9:=lSr qr_B qr_l8 (by decide +kernel)
def qs_T:=0x2aecee282aecee28
def qs_R:L1:=[0,1,2,3,4]
def qs_E:L3:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem qs_B:bOK qs_T qs_R qs_E=true:=by decide +kernel
def qs_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,7,[3,4,1,2],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false),(0xff00ff00ff00ff,6,[4,0,1,2],false),(0xffff0000ffff,7,[3,0,1,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xcccccccccccccccc,5,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem qs_Z_ok:∀ s∈qs_Z,SP true qs_R qs_T s:=zC (mS (w:=1) qs_B qk_B qk_L (by decide +kernel)) (zC (mS (w:=0) qs_B qm_B qm_L (by decide +kernel)) (zC (mS (w:=0) qs_B ql_B ql_L (by decide +kernel)) (zC (mS (w:=0) qs_B qm_B qm_L (by decide +kernel)) (zC (mS (w:=16) qs_B qd_B qd_L (by decide +kernel)) (zC (mS (w:=2) qs_B qg_B qg_L (by decide +kernel)) ((zN)))))))
def qs_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,1,2)]),(1,[(2,1,3)]),(2,[(3,0,2)]),(4,[]),(5,[]),(3,[(3,0,2)]),(4,[(2,1,3)]),(0,[(3,1,2),(3,0,2)]),(1,[(2,1,3),(2,1,2)]),(0,[(3,0,2)]),(1,[(2,1,2)]),(0,[(1,0,2)]),(1,[(1,1,2)])]
def qs_t:Tb:=(qs_C.map (mC true qs_Z),[],[[]],[3,5,9,10,11,13,14,15,18,19,21,22,23,25,27,29],[0,1,2,4,6,7,8,12,16,17,20,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem qs_tp:TP true qs_R qs_T qs_t:=mTP (cG qs_Z_ok (by decide +kernel)) (by decide +kernel)
def qs_PM:L1:=[8,32,512,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def qs_QM:L1:=[1,2,4,16,64,128,256,4096,65536,131072,1048576,16777216,67108864,268435456,1073741824,2147483648]
def qs_C16:=t16 qs_t.cuts
set_option maxHeartbeats 0 in
theorem qs_cfg:DC true qs_R qs_T qs_E qs_t 17 17 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) qs_PM qs_QM qs_C16 K0:=mDC qs_B qs_tp (by decide +kernel)
def qs_P:L2:=[[2,8,0,4,3,9,1,6,5,11,15,13,12,7,14,16],[17,10,19,18]]
def qs_d6:L2:=[[y6,yu,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem qs_l6:LN true qs_T 6 qs_d6:=lSF (nl:=0) (nx:=[]) (dH qs_P 34 39 [0x747451b679339778b1b1817919979b117177b17]) qs_cfg (LN0 true qs_T 5) rfl rfl (by decide +kernel)
def qs_x6:=t16 qs_d6
theorem qs_n6:1=qs_d6.length:=rfl
def qs_d7:L2:=[[y6,y1,y0,y2,y4],[yu,y1,y0,y2,y4,y3],[y1,y0,y2,y4,y3g,y3]]
set_option maxHeartbeats 0 in
theorem qs_l7:LN true qs_T 7 qs_d7:=lSF (nl:=1) (nx:=qs_x6) (dH qs_P 145 64 [0x3e14448e17b2b273eb8e171b578e1b0b09292b0b0000b16b3e1b16010545b25b254b0119b1b09b0b090e1b005e1b11b3100010005515b5100b30005e10e11e1a,0xe30e11a121112ae11e10e110e21e30e11611161b4e20010e111441b211b2b214]) qs_cfg qs_l6 qs_n6 rfl (by decide +kernel)
def qs_x7:=t16 qs_d7
theorem qs_n7:3=qs_d7.length:=rfl
def qs_d8:L2:=[[y1,y0,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem qs_l8:LN true qs_T 8 qs_d8:=lSF (nl:=3) (nx:=qs_x7) (dH qs_P 17 26 [0xef106e10b7b804e1b546e50404]) qs_cfg qs_l7 qs_n7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qs_L:Lw true qs_R qs_T 9:=lSr qs_B qs_l8 (by decide +kernel)
def qt_T:=0x2cecec282cecec28
def qt_R:L1:=[0,1,2,3,4]
def qt_E:L3:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem qt_B:bOK qt_T qt_R qt_E=true:=by decide +kernel
def qt_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xff00ff00ff00ff,6,[4,0,1,2],false),(0xcccccccccccccccc,6,[0,3,4,2],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xff000000ff,4,[0,1,2],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xffff0000ffff,6,[3,0,1,2],false),(0xff000000ff000000,4,[0,1,2],false),(0xaaaa0000aaaa,4,[3,1,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],true),(0x5050505050505050,4,[1,3,4],false),(0x8888888888888888,4,[2,3,4],true),(0x4444444444444444,4,[3,4,2],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xaa00aa00aa00aa,4,[4,1,2],false)]
set_option maxHeartbeats 0 in
theorem qt_Z_ok:∀ s∈qt_Z,SP true qt_R qt_T s:=zC (mS (w:=1) qt_B qj_B qj_L (by decide +kernel)) (zC (mS (w:=0) qt_B ql_B ql_L (by decide +kernel)) (zC (mS (w:=2) qt_B qh_B qh_L (by decide +kernel)) (zC (mS (w:=4) qt_B qf_B qf_L (by decide +kernel)) (zC (mS (w:=17) qt_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=0) qt_B q1_B q1_L (by decide +kernel)) (zC (mS (w:=16) qt_B qe_B qe_L (by decide +kernel)) (zC (mS (w:=0) qt_B ql_B ql_L (by decide +kernel)) (zC (mS (w:=24) qt_B q2_B q2_L (by decide +kernel)) (zC (mS (w:=1) qt_B q7_B q7_L (by decide +kernel)) (zC (mS (w:=5) qt_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=4) qt_B q1_B q1_L (by decide +kernel)) (zC (mS (w:=3) qt_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=2) qt_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=9) qt_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=1) qt_B q7_B q7_L (by decide +kernel)) ((zN)))))))))))))))))
def qt_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(2,0,1)]),(9,[]),(0,[(2,1,3),(2,0,4)]),(3,[(2,1,3)]),(3,[(3,2,3)]),(4,[(0,0,2)]),(3,[(0,1,2),(1,0,4)]),(10,[(0,0,1)]),(11,[(0,0,1)]),(0,[(2,1,2),(2,0,4),(2,0,3)]),(12,[(2,0,2)]),(3,[(0,1,3),(1,0,4)]),(6,[(1,0,1)]),(1,[(2,2,3)]),(1,[(0,2,3)]),(1,[(3,0,2)]),(0,[(2,0,3),(0,1,4)]),(13,[]),(2,[(2,1,2)]),(11,[(2,0,2)]),(2,[(2,1,2),(2,3,4)]),(0,[(0,0,3),(2,1,4)]),(3,[(0,1,3)]),(0,[(0,0,2),(2,1,4),(2,0,3)]),(3,[(2,1,3),(0,1,2)]),(7,[(3,2,3),(1,0,4)]),(0,[(0,0,2)]),(5,[(2,0,2)]),(10,[(0,0,2)]),(11,[(0,0,2)]),(5,[(0,0,2)]),(12,[]),(5,[(0,0,1)]),(2,[(3,1,2),(2,3,4)]),(2,[(3,1,2)]),(3,[(2,1,2)]),(10,[(2,0,2)]),(0,[(2,0,2),(2,1,4)]),(1,[(3,2,3)]),(7,[(3,2,3)]),(2,[(1,1,2)]),(3,[(2,2,3)]),(7,[(1,2,3)]),(14,[(0,0,2)]),(7,[(0,2,3)]),(0,[(0,0,2),(2,0,1)]),(3,[(1,2,3)]),(7,[(2,2,3)]),(15,[(3,0,1)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,1,4)]),(7,[(1,2,3),(0,1,4)]),(1,[(1,2,3),(3,0,4)]),(2,[(1,1,2),(0,1,2)]),(0,[(0,0,1),(0,2,4)]),(2,[(2,1,2),(1,3,4)]),(1,[(0,2,3),(2,1,4)]),(3,[(0,1,3),(2,0,1)]),(7,[(0,2,3),(2,1,4)]),(0,[(0,0,2),(0,0,1)]),(0,[(0,0,1),(3,2,4)]),(0,[(2,0,2),(0,1,4),(2,0,3)]),(14,[]),(1,[(2,1,3)]),(6,[(2,0,1)]),(1,[(2,1,3),(2,1,2)]),(0,[(2,1,2),(2,0,4)]),(10,[]),(1,[(0,1,3)]),(1,[(0,1,3),(0,1,2)]),(8,[(0,0,2)]),(1,[(2,1,2)]),(9,[(3,0,1)]),(1,[(0,1,2)]),(7,[(3,0,2)]),(1,[(3,2,3),(1,0,4)]),(4,[(0,1,2)]),(15,[(3,0,2)]),(3,[(0,2,3),(1,2,3)]),(4,[(2,0,2)]),(9,[(0,0,1)]),(5,[(2,0,2),(2,0,1)]),(5,[(2,0,1)]),(7,[(0,1,2),(0,0,2)]),(3,[(0,1,2)]),(0,[(2,0,3),(0,1,2)]),(5,[(0,0,1),(0,0,2)]),(15,[]),(11,[]),(3,[(0,2,3)]),(2,[(0,1,2)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(3,[(2,1,2),(2,1,3)]),(2,[(2,1,3)]),(13,[(2,0,2)]),(13,[(2,1,2),(2,0,3)]),(13,[(2,0,2),(2,1,3)]),(3,[(1,1,3)]),(3,[(1,1,2),(3,3,4)]),(2,[(2,2,3)]),(13,[(2,1,2)]),(0,[(0,0,3)]),(2,[(0,2,3)]),(0,[(0,0,2),(2,0,3)]),(2,[(2,2,3),(1,1,4)]),(11,[(2,0,2),(2,0,1)]),(2,[(2,2,3),(2,1,4)]),(0,[(2,1,3)]),(2,[(0,1,3)]),(2,[(3,2,3)]),(0,[(2,1,3),(2,0,2)]),(13,[(0,0,2)]),(3,[(0,1,3),(2,1,3)]),(2,[(3,1,3)]),(0,[(2,0,3),(2,1,2)]),(0,[(0,0,3),(2,1,4),(0,0,2)]),(0,[(2,1,3),(0,0,2)]),(14,[(2,0,2)]),(8,[(1,0,1)]),(2,[(1,0,1)]),(0,[(2,1,3),(2,0,4),(2,0,2)]),(0,[(2,1,3),(2,0,4),(0,0,2)]),(3,[(0,1,3),(0,1,2)]),(13,[(0,1,2)]),(3,[(3,1,3)]),(3,[(3,1,2)]),(2,[(1,2,3)]),(2,[(1,1,3)]),(11,[(0,0,2),(0,0,1)]),(0,[(1,1,3),(2,0,2)]),(0,[(0,0,2),(1,1,4)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,0,4),(2,0,3)]),(0,[(0,0,2),(0,1,3)]),(12,[(0,0,2)]),(14,[(0,1,2)]),(12,[(0,0,1)]),(3,[(2,0,1),(2,1,2)]),(0,[(0,1,3),(2,0,4)]),(0,[(2,0,2),(2,1,4),(2,0,3)]),(2,[(3,1,3),(1,0,1)]),(0,[(2,0,3),(2,1,4),(0,0,2)]),(0,[(0,0,1),(0,0,3)]),(3,[(2,1,2),(0,1,3)]),(7,[(2,1,3),(3,0,2)]),(0,[(2,0,3),(2,1,4)]),(7,[(0,1,3),(3,0,2)]),(3,[(0,1,2),(2,1,2)]),(4,[(2,1,2)]),(3,[(1,1,3),(3,2,4)]),(3,[(1,1,2)]),(0,[(0,0,3),(0,0,2)]),(2,[(1,0,2),(3,2,3)]),(0,[(0,0,3),(2,1,4),(2,0,1)]),(0,[(0,0,3),(2,1,4),(0,0,1)]),(15,[(0,0,1)]),(0,[(0,0,1),(3,3,4)]),(2,[(1,0,1),(3,3,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(0,0,3),(2,1,4),(0,1,2)]),(0,[(0,0,2),(2,3,4)]),(0,[(0,0,1)]),(2,[(2,1,3),(1,2,4)]),(0,[(0,0,1),(0,3,4)]),(3,[(3,1,3),(2,2,4)]),(3,[(3,1,2),(1,3,4)])]
def qt_t:Tb:=(qt_C.map (mC true qt_Z),[],[[],[3]],[3,5,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,4,6,7,8,9,12,16,17,20,24,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qt_tp:TP true qt_R qt_T qt_t:=mTP (cG qt_Z_ok (by decide +kernel)) (by decide +kernel)
def qt_PM:L1:=[8,32,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912]
def qt_QM:L1:=[1,2,4,16,64,128,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648]
def qt_C16:=t16 qt_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qt_cfg:DC true qt_R qt_T qt_E qt_t 176 176 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) qt_PM qt_QM qt_C16 K0:=mDC qt_B qt_tp (by decide +kernel)
def qt_P:L2:=[[5,26,2,1,8,17,14,10,9,21,0,24,6,4,52,12],[28,25,35,57,7,23,15,97,20,65,63,3,40,121,71,93],[22,119,66,30,38,53,11,118,133,39,49,48,77,100,27,36],[47,129,51,55,62,112,99,32,56,69,75,72,76,31,33,171],[42,46,16,54,18,44,123,73,67,113,50,111,137,161,82,98],[60,87,125,41,68,109,110,122,70,104,162,101,85,86,102,89],[105,183,215,79,43,132,166,141,13,190,201,223,29,45,94,178],[181,186,189,187,182,144,207,177,179,128,200,209,260,127,227,337],[276,136,176,188,192,348,83,226,164,92,120,180,184,286,191,243],[316,344,313,315,103,193,185,283,264,309,324,198,405,253,259,208],[288,214,218,219,320,322,239,224,314,225,362,279,254,261,280,291],[359,625,456,80,620,631,96,58,88,194,275,202,345,332,249,255],[284,441,475,203,195,197,196,440,212,216,220,237,233,222,292,331],[247,232,350,246,361,248,265,341,263,295,293,354,146,329,242,244],[480,258,347,346,360,37,59,461,199,380,386,285,308,311,490,492],[206,116,462,210,114,204,205,217,221,326,250,290,229,230,317,330],[240,241,91,278,282,252,351,272,277,262,274]]
def qt_d3:L2:=[[y1D,ya,y0,yn],[y6,yO,y0,y4P],[y09,ya,yy,y2],[yi,y1,yy,y0s],[y5B,yB,y1,yc],[yE,y2G,y2,yb],[ya,y2b,y0e,y3],[ya,y2b,y2,yb],[ya,y2b,y2,y3m],[ya,y0,y4M,yc],[ya,y0,y0e,y0D],[ya,y0,y0e,y4g],[ya,y0,y0s,yc],[ya,y0,yn,y0D],[y0y,y0,y2D,yc],[y0,0xd515d500d515d500,y2,yP],[y0,y2E,y2,y3j],[y0,0xea2aff2aea2aff2a,y2,yP]]
set_option maxHeartbeats 0 in
theorem qt_l3:LN true qt_T 3 qt_d3:=lSF (nl:=0) (nx:=[]) (dH qt_P 1 5 [0xfd05a]) qt_cfg (LN0 true qt_T 2) rfl rfl (by decide +kernel)
def qt_x3:=t16 qt_d3
theorem qt_n3:18=qt_d3.length:=rfl
def qt_d4:L2:=[[y06,ya,y0,yn,y3],[y06,ya,y0,y2,yb],[y06,ya,y0,y2,yY],[y06,yl,y1,y0,yn],[y06,y2k,y1,y0,y2],[0xace00000ace,y1,y0,y2,0xf5310000f5310000],[yt,ya,y0,y2,y14],[yt,y0,yC,y2,y14],[y1D,yu,ya,y0,y2],[y1D,y1,y7,y0,yn],[y6,y5C,y1,y9,y2],[y6,y0B,ya,y2,y4],[y6,0x1050105410501054,y1c,y0,y2],[y6,0x20a020a820a020a8,y1c,y0,y2],[y6,y11,y9,y04,y2],[y6,yU,y1c,y0,y2],[y6,yU,y9,yF,y2],[y6,yU,y9,y04,y2],[y6,ya,y2e,y0,y2],[y6,ya,y0K,y0,y2],[y6,ya,ye,yj,y4],[y6,ya,ye,ym,y4],[y6,ya,y0t,y2,y4],[y6,ya,yF,y2,y4],[y6,ya,yy,y2,y4],[y6,ya,y0,y1m,y4],[y6,ya,y0,y10,y4],[y6,ya,y0,y2,y14],[y6,y2m,y0t,y2,y4],[y6,y2m,y0,y1m,y4],[y6,0x2a2aee2a2a2aee2a,y0,y2,y4],[y6,yO,y0,y01,yj],[y6,yO,y0,y01,ym],[y6,y1c,y1,ye,y2],[y6,y1c,y0,y01,y2],[y6,0x3fc03fc03fc03fc0,y1,y0,y2],[y6,0xa8a8a0a8a8a8a0a8,y0t,y2,y4],[y6,y9,y0,y4P,y2],[yo,y0B,yB,y1,yc],[yo,ya,y0,y2,y14],[ys,ya,y0,y0e,y3],[ys,ya,y0,yn,y3],[y48,ya,y0,y0e,y3],[y1Y,ya,y0,y2,yc],[y1Y,y0,yC,y2,yc],[y09,yh,y1,yy,y2],[y09,yi,y1,yy,y2],[y09,ya,y0,y2,yc],[y09,yg,y1,yy,y2],[y09,yf,y1,yy,y2],[y09,y1,y7,yy,y2],[y0w,yE,y1,yy,y2],[y0w,ya,y0,y2,yc],[y0w,yg,y1,yy,y2],[y1d,ya,y0,y2,yc],[y1d,y0y,y0,y2,yc],[yh,yE,yy,y2,yb],[yh,y1,y0,y0s,yc],[y0U,y1,y0,y1v,y4],[y0U,y1,y0,yN,y4],[y2V,y1,y0,yn,y3],[y5J,y1,y0,y2,yc],[yi,y1,yy,yn,y3],[yi,y1,y0,y0s,yc],[yH,y1,0xcccc0088cccc0088,y2,y4],[yH,y1,y3x,y2,y4],[y5B,y1,y0,y2,yc],[0xcffff0c0cffff0c,y1,y0,y2,yc],[0xfcfcf000fcfcf00,y1,y0,y0s,y2],[0xfcfff000fcfff00,y1,y0,yn,y2],[y3V,y7,y0,y4,yP],[yE,y2G,y2,y4,y3],[y2T,y7,y0,y1l,y4],[y2T,y04,y0,y2,y4],[y5t,y1,y0,y2,yc],[ya,yX,y0,y0e,y3],[ya,yX,y0,yn,y3],[ya,y5p,y0,y2,y4],[ya,y5o,y0,y0e,y3],[ya,y1b,y0,y2,y4],[ya,0xc000d500c000d500,y0,y2,yP],[ya,y0K,y0,y2,yP],[ya,y58,y0,y2,y3],[ya,y0n,y0,yj,y4],[ya,y9,yF,y2,y3],[ya,yy,y0,y2,yb],[ya,y2b,y2,y4,y3],[ya,y2b,y2,y4,yP],[ya,y2a,y2,y4,y3],[ya,y0,y2E,y2,yb],[ya,y0,y4M,y4,y3],[ya,y0,y0e,y3,yc],[ya,y0,y0e,y3,y22],[ya,y0,0xf020f0f0f020f0f0,y02,y3],[ya,y0,y0s,y4,y3],[ya,y0,yn,y3,y13],[ya,y0,yn,y3,yc],[ya,y0,y4H,y4,y3],[ya,y0,y4H,y4,yP],[ya,y0,y10,y4,y3],[ya,y0,y2,yb,y22],[ya,y0,y2,y3m,y22],[ya,y0,y2,y4,y4m],[ya,y0,y2,y4,0xffd53f00ffd53f00],[ya,y0,y2,y3j,yc],[ya,y0,y2,y02,y0D],[ya,y0,y2,y02,y4g],[0x2a2a2aea2a2a2aea,y0,y2,y4,y3],[y1C,y0,y0f,y2,y3],[y1C,y0,y2,y4,yP],[y1C,y0,y2,y4,y07],[y1C,y0,y2,y02,y3],[y3T,y0,y2,y4,yP],[y3S,yO,y7,y0,y3],[yB,y1,y1w,y2,yc],[yB,y1,yz,yw,yc],[yB,y1,y0,y2D,yc],[yl,y1,y0,yn,y0V],[yl,y1,y0,yn,yc],[yl,y7,yF,y08,y4],[yl,y7,y0,y28,y4],[yl,y0,y28,y2,y4],[yl,y0,y08,yn,y4],[y3R,y1,yz,y2,y3],[0x30f0f03030f0f030,y1,y0,y2,yc],[y2k,y1,y0,y2,y0l],[0x30ffff3030ffff30,y1,y0,y2,yc],[y0z,y0,y28,y2,y4],[0x3c3ccc3c3c3ccc3c,y1,y2,y4,y3],[0x3c3cf03c3c3cf03c,y1,y0,y4,y3],[yX,y1T,y0,yn,y3],[yX,y0,y28,y2,y4],[y1b,y1p,y0,y2,y4],[y1b,y1,y9,y0,y2],[y1b,y2h,y0,y2,y4],[y1b,y0,yC,y2,y4],[0x3f3fffc03f3fffc0,y1,y0,y2,y4],[yg,yf,yy,y2,yb],[yf,y1,y0,y0s,yc],[y5d,y0o,y0,y4,y3],[y1,0xc00000c0c00000c0,y0,y2,yc],[y1,y2d,y0,y0P,y3],[y1,y0K,y0,y2,yP],[y1,y58,y0,y2,y3],[y1,y7,y1w,y2,yc],[y1,y7,yz,y2,y0D],[y1,y7,y0,y0s,yc],[y1,y7,y0,yn,y0D],[y1,y9,yQ,yF,y2],[y1,y1w,yy,y0,y2],[y1,yy,y0,y0s,y2],[y1,y0,y4R,y2,0xffceff0affceff0a],[y1,y0,y0P,yN,y3],[y1,y0,y0P,yw,y4e],[y1,y0,y2G,y2,yb],[y1,y0,y2D,y0x,yc],[y1,y0,0xf00030ccf00030cc,yj,y2],[y1,y0,yn,0xf5f500c4f5f500c4,y3],[y1,y0,y2,0xfc0000fcfc0000fc,yc],[yJ,y0,y28,y2,y4],[y7,y0,0xe020e020e020e020,y1n,y3],[y7,y0,y1n,y0X,y3],[y0u,y0,0xeeee222aeeee222a,y2,y4],[y0,0xd000d000d000d000,y0e,y02,y3],[y0,y0f,0xeaea2a2aeaea2a2a,y2,y3],[y0,y0f,y0e,y02,y3],[y0,y2E,y2,y4,yP],[y0,y3s,y2,y4,yP],[y0,y1n,yw,y2,y3]]
set_option maxHeartbeats 0 in
theorem qt_l4:LN true qt_T 4 qt_d4:=lSF (nl:=18) (nx:=qt_x3) (dH qt_P 86 94 [0x7f3bf0df47f47f7df1dfd073fd073f3bf3cf3c7f48be0f3df48f34f7df34f2ef35f248d4f3dcd00f503b6fd05afd05af35f36f37f38f5af25f5af25f7ef3e9f3,0x4f26f3ff51f49f5bf39f48f26f51f49f5bf40f36f40f380f50b68f24ce3f25f48f3700f3df35d4f2e0f1d516f3e5c2]) qt_cfg qt_l3 qt_n3 rfl (by decide +kernel)
def qt_x4:=t16 qt_d4
set_option maxHeartbeats 0 in
theorem qt_n4:169=qt_d4.length:=by decide +kernel
def qt_d5_0:L2:=[[824633721024,ya,y0,y2,y4,y3],[y06,y6,y0B,y1,y0,y2],[y06,y6,ya,y0,y2,y4],[y06,y6,yO,y1,y0,y2],[y06,yi,y1,y0,yn,y3],[y06,yi,y1,y0,y2,yb],[y06,yi,y1,y0,y2,yY],[y06,yH,y1,y0,y2,y4],[y06,ya,y0,y2,y4,y3],[y06,y0M,y1,y0,y2,y4],[y06,yl,y1,y0,y2,y4],[y06,y1,y0o,y0,y2,y3],[y06,y1,y7,y0,yn,y3],[y06,y1,y7,y0,y2,yb],[y06,y1,y7,y0,y2,yY],[y06,y1,y9,y0,yj,y2],[y06,y1,y0,y2C,yj,y2],[y06,y1,y0,yk,yj,y2],[y2Z,ya,y0,y2,y4,y3],[0xfc000000fc,y1,y0,y2,y4C,y3],[9672266352844,0x8cc08cc08cc08cc,y1,y0,y2,y3],[0xace00000ace,y5K,y1,y0,y2,y3],[y3W,y6,yU,y9,y0,y2],[y33,yO,y0,y01,y2,y3],[yt,y6,yU,y9,y0,y2],[yt,y6,ya,y0,y2,y4],[yt,yu,ya,y0,y2,y3],[yt,yu,y0v,y1,y0,y2],[yt,yd,ya,y0,y2,y4],[yt,yi,yl,y1,ye,y4],[yt,y11,y04,y0,y2,y4],[yt,yU,y9,y0,y2,y3],[yt,ya,y0v,y0,y2,y4],[yt,ya,y9,y0,y2,y3],[yt,ya,ye,y0,y2,y4],[yt,ya,yF,y2,y4,y3],[yt,ya,y0,y0f,y2,y3],[yt,ya,y0,y1Q,y2,y4],[yt,ya,y0,yj,y4,y3],[yt,ya,y0,y2,y4,y3],[yt,ya,y0,y2,y4,yP],[yt,ya,y0,y2,y4,y07],[yt,ya,y0,y2,y4,yc],[yt,ya,y0,y2,y02,y3],[yt,y1C,y0,y2,y4,y3],[yt,0x2aaa2aaa2aaa2aaa,y0,y2,y4,y3],[yt,yl,y0,y08,y2,y4],[yt,y2S,y1,y9,y0,y2],[yt,y0v,y1p,y0,y2,y4],[yt,y0v,y1,y9,y0,y2],[yt,y0v,y1,yF,y2,y4],[yt,y0v,y1,y0,yj,y4],[yt,y0v,y2h,y0,y2,y4],[yt,y0v,y0,yC,y2,y4],[yt,y2R,y1,y0,y2,y4],[yt,y1b,y1,y0,y2,y4],[yt,y1,yJ,y0,y2,yc],[yt,y1,y7,y0,y2,y14],[yt,y1,y3A,y0,y2,y4],[yt,y1,y9,yQ,y0,y2],[yt,y1,y9,y04,y0,y2],[yt,y1,y0,y0f,y2,y3],[y1D,yu,y1,y7,y0,y2],[y1D,yu,y1,y1x,y0,y2],[y1D,yf,y1,y1x,y0,y4],[y32,y6,ya,y0,y2,y4],[y6,yo,yU,y9,y0,y2],[y6,yo,ya,y0,y2,y4],[y6,ys,ya,y0,y2,y4],[y6,y0C,ya,y0,y2,y4],[y6,yd,ya,y0,y2,y4],[y6,yh,y1,y0,y1v,y4],[y6,yh,y1,y0,yN,y4],[y6,yh,y1,y0,y1u,y4],[y6,y5I,y1,y0,y2,y4],[y6,0xc0c000c0c0c000c,y1,y0t,y2,y4],[y6,yi,y1,y2c,yj,y4],[y6,yi,y1,ye,yj,y4],[y6,yi,y1,y0t,y2,y4],[y6,yi,y1,yy,y2,y4],[y6,yi,y1,y0,y1m,y4],[y6,yi,y1,y0,y10,y4],[y6,y1X,y1,y0,y2,y4],[y6,y0N,y1,y0,y1m,y4],[y6,y0N,y1,y0,y2,y4],[y6,yH,y1,y7,yj,y4],[y6,y2U,y1,y0,y2,y4],[y6,0xccc00cc0ccc00cc,y1,y0,y2],[y6,y5C,y1,y0,y2,y4],[y6,y0B,yg,y1,y2,y4],[y6,y0B,y1,y7,y2,y4],[y6,y0B,y1,y0,y2,yc],[y6,0xcff0c0c0cff0c0c,y1,y0,y2,y4],[y6,y1W,yf,y1,y0,y4],[y6,y3X,y1,y0,y2],[y6,y11,y04,y0,y2,y4],[y6,y11,y04,y2,y4],[y6,y0c,y0,yj,y2,y4],[y6,0x222a222a222a222a,y0u,y0,y2,y4],[y6,yU,y9,y0,yj,y2],[y6,yU,y9,y0,y2,ym],[y6,yU,y9,y0,y2,yZ],[y6,yU,y0,yj,y2,y4],[y6,ya,yX,y0,y2,y4],[y6,ya,y0v,y0,y2,y4],[y6,ya,yJ,y0,y2,y4],[y6,ya,y2c,y0,y2,y4],[y6,ya,y7,ye,y2,y4],[y6,ya,y7,y0,yj,y4],[y6,ya,y7,y0,ym,y4],[y6,ya,y0n,y0,y2,y4],[y6,ya,ye,y2,y4],[y6,ya,y0,yk,y2,y4],[y6,ya,y0,yw,y2,y4],[y6,ya,y0,yj,y2,y4],[y6,ya,y0,yj,y4],[y6,ya,y0,yj,y4,y3],[y6,ya,y0,y2,yb,y4],[y6,ya,y0,y2,yY,y4],[y6,ya,y0,y2,y4,yG],[y6,ya,y0,y2,y4,yM],[y6,ya,y0,y2,y4,y07],[y6,ya,y0,y2,y4,yc],[y6,ya,y0,ym,y4],[y6,ya,y0,ym,y4,y3],[y6,y3U,y0,yj,y2,y4],[y6,y2l,y1,y0,y2,y4],[y6,y0M,y1,y0t,y2,y4],[y6,y0M,y1,y0,y2,y4],[y6,yl,y1,yF,y2,y4],[y6,yl,y1,y0,yj,y4],[y6,yl,y1,y0,ym,y4],[y6,y3Q,y1,y9,y0,y2],[y6,y3Q,y1,y0,y2,y4],[y6,yO,y1,y9,y0,yj],[y6,yO,y1,y9,y0,ym],[y6,yO,y1,y0,yj,y4],[y6,yO,y1,y0,y2,y0l],[y6,yO,y1,y0,y2,yc],[y6,yO,y1,y0,ym,y4],[y6,yO,y0,y01,y2],[y6,yO,y0,y01,y2,y3],[y6,y1c,y1,y9,y0,y2],[y6,y1c,y1,y0,y2],[y6,y1c,y1,y0,y2,y4],[y6,y1c,y1,y0,y2,y3],[y6,y2k,y1,y9,y0,y2],[y6,y2k,y1,y0,y2,y4],[y6,0x33ff30f033ff30f0,y1,y9,y0,y2],[y6,0x3f003f0c3f003f0c,y1,y0,y2,y4],[y6,y3N,y1,y0,yj,y4],[y6,0xa000e0c0a000e0c0,y1,y0,y2,y4],[y6,yf,y1,y0,y1v,y4],[y6,yf,y1,y0,yN,y4],[y6,yf,y1,y0,y2B],[y6,yf,y1,y0,y1u,y4],[y6,yf,y1,y0,y0O],[y6,y2N,ye,y2,y4],[y6,0xa0aa20aaa0aa20aa,y0,yj,y2,y4],[y6,y1,yJ,y0,y2,yM],[y6,y1,y0o,y9,y0,y2],[y6,y1,y0o,y0,y2,y4],[y6,y1,y2e,y7,y0,y2],[y6,y1,y2e,y0n,y0,y2],[y6,y1,y2d,y9,y0,y2],[y6,y1,y0K,y7,y0,y2],[y6,y1,y1S,y0t,y2,y4],[y6,y1,y1S,y0,y1m,y4],[y6,y1,y1S,y0,y2,y4],[y6,y1,y7,yz,y2,y4],[y6,y1,y7,ye,yj,y4],[y6,y1,y7,ye,ym,y4],[y6,y1,y7,y0t,y2,y4],[y6,y1,y7,yF,y2,y4],[y6,y1,y7,yy,y2,y4],[y6,y1,y7,y0,y1m,y4],[y6,y1,y7,y0,y10,y4],[y6,y1,y7,y0,y2,y14],[y6,y1,y1o,y0,y2,y4],[y6,y1,y3A,y0,y2,y4],[y6,y1,y9,y51,y0,y2],[y6,y1,y9,y2J,y0,y2],[y6,y1,y9,y2I,y0,y2],[y6,y1,y9,ye,yj,y2],[y6,y1,y9,ye,y2,ym],[y6,y1,y9,yF,y2],[y6,y1,y9,y04,y2],[y6,y1,y9,y0,y1v,y2],[y6,y1,y9,y0,yN,y2],[y6,y1,y9,y0,yj,y0X],[y6,y1,y9,y0,y10,y2],[y6,y1,y9,y0,y2,y4z],[y6,y1,y9,y0,y2,y2y],[y6,y1,y4Y,y0,y2],[y6,y1,y0t,y2,0xfcfcf0fcfcfcf0fc,y4],[y6,y1,y0,y3u,y2],[y6,y1,y0,0xf000cc00f000cc00,y4I,y2],[y6,y1,y0,0xf030fc30f030fc30,y2],[y6,y1,y0,yj,0xfcfc3c3cfcfc3c3c,y4],[y6,y1,y0,y2,y4D,y4],[y6,y1,y0,y2,0xf500f5c4f500f5c4,y4],[y6,y1,y0,y2,y2y,y4],[y6,y7,ye,yC,y2,y4],[y6,y7,y0,yC,yj,y4],[y6,y7,y0,yC,ym,y4],[y6,y0n,y0,yC,y2,y4],[y6,y9,y0,y01,yj,y2],[y6,y9,y0,y01,y2,ym],[y6,y0u,y0,y3r,y2,y4],[0xce0a0000ce0a,y1,y0,y0P,y2,y3],[0xd5000000d500,ya,y0,y2,y4,yP],[yo,yd,ya,y0,y2,y4],[yo,y0B,yB,y1,y4,y3],[yo,y0B,y1,y0,y2,yc],[yo,0x22ff222222ff2222,y1,y0,y2,y4],[yo,ya,y0v,y0,y2,y4],[yo,ya,y9,y0,y2,y3],[yo,ya,ye,y0,y2,y4],[yo,ya,y0,y2,y4,y07],[yo,ya,y0,y2,y4,yc],[yo,yB,y1,y0,yk,yc],[yo,yO,y1,y0,y2,y0l],[yo,yO,y1,y0,y2,yc],[yo,yO,y0,y01,y2,y3],[yo,0x30ff303030ff3030,y1,y0,y2,y4],[yo,0x33fff0f033fff0f0,y1,y9,y0,y2],[yo,yg,y1,y9,ye,y2],[yo,y1,y7,y0,y2,y14],[yo,y1,y3A,y0,y2,y4],[yo,y1,y9,yQ,y0,y2],[yo,y1,y9,y0,y4V,y2],[ys,yh,y1,y0,yn,y3],[ys,y5K,y1,y0,y2,y3],[ys,yi,y1,y0,yn,y3],[ys,0xfcf00000fcf0000,y1,y0,yn,y2],[ys,0x22f222f222f222f2,y1,y0,y2,y3],[ys,ya,ye,y0,y2,y4],[ys,ya,y0,y1Q,y2,y4],[ys,ya,y0,y2,y4,yP],[ys,ya,y0,y2,y02,y3],[ys,yB,y1,yz,y2,y3],[ys,yf,y1,y0,yn,y3],[ys,y1,y7,yz,y2,y3],[ys,y1,y7,y0,yn,y3],[ys,y1,yz,ye,y0,y2],[ys,y1,ye,y0,yn,y2],[ys,y1,y0,y2H,y2,y4],[y48,ya,y0,y2,y4,y3],[y48,ya,y0,y2,y02,y3],[y31,ya,y0,y2,y4,y3],[y31,y0v,y1,y0,y2,y4],[y31,y1,yJ,y0,y2,y3],[y1Y,ya,y0,y2,y4,y3],[y1Y,y1,y7,y0,y2,yc],[y1Y,y0,yC,y2,y4,y3],[y09,yh,y1,y0,y2,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l5_0:LN true qt_T 5 qt_d5_0:=lSF (nl:=169) (nx:=qt_x4) (dH qt_P 667 75 [0xf5cf5df7f0b0f3fb5f80f81f34f030f50f4afd0ee8808000c7f7ff3cbd0bd000f4786f3c086f34080f4af828081f5d3d900f35f5a00b81f497fadcdfd051cdfa,0xe87faf0bdf83c7c7b6b857f84fd1a5f39f24f41cdf3e7cdb6c7f85cd7cdc77cdfb0cdf52c77f86bebefd11fcdc7f5275c8fd129d09fb1f878f5e88f878fd1368,0xfb2f0df26fd1388fd136fb1330fb3fb4f26f393f5f82f2a6bf5fd09980f5bf7df510e1c9c96b8b8fb51f60b5f2f5f49c7fad1f60faffd0ea8fd0eb8b88b5b6f6,0x1080b5990800fd1979800b50e1fd073fb6f25f23e00f05f360c22f3830b5b800b00f25f23c7b6f2e811f0cf0c69b5b5b6181b80f531f5af62b5fd1a5f88f89f4,0x2f38c7b6c76b5f631c71c7f63b5f7efd1611c7f8af8b91e1f38c7b5cdcdf8bcdb5b5f8cf81cde1c7f8bf3cf34f8cc7b5f86bebef3fb5b5f8ac7cdb5e2f1bf1bb,0x5b5cdf8a2928020292902f4a0f3bf640f4a0fd12dfb700d7fd1cf0e2f64f3bf1df09dcdc00fd096fd096dcdcbbfd1d30001dcfb8f53f40f2af03f03f37f4880f,0xb9f031b6b52f40f501dcf03f501b6b58600b6b60b5b8cec9b5b5b8b5b5b8b8b5b8f25b8b6b5b577c9b57b577b5b8f251bdf151fd0d3dc1f36b61b8f7ef2308f4,0xbf367f89f236fba086fbbb61f092f8b92f8a196f60008bdbd6fad26f3f9086f2f2f80280fb47f88f0303688dc188866160f40f5f622666f496822666f5a6f2e6,0x8f36f36004f0300fb9f2408f03f03f8d60800f03f03000884fb688f25f230b0fb6f2348cd9fd1f6b602761cdb6b517b8f42f3bf640fb8fd0d5dc1dcf1df3edc5,0xbbf00f655fd1b6f66d738f660c7f271f41f3e9c7bec70fd1cc8f66303030300fd1d4680fb37f273f5f82fd0ecf0a871fd194fd0f5f099f655f8efd12bbbf06f0,0xa7fbcfd1edfd0220bdfd1f1d45f67fd138b37fd10ef683f69f6af8ff68bef8ff908f9180fbd]) qt_cfg qt_l4 qt_n4 rfl (by decide +kernel)
def qt_d5_1:L2:=[[y09,yi,y1,y0,y2,yc],[y09,ya,y0,y2,y4,y3],[y09,yg,y1,y0,y2,yc],[y09,yf,y1,y0,y2,yc],[y09,y1,y7,y0,y2,yc],[y09,y1,yy,y0,y2],[y09,y1,yy,y2],[y0w,yE,y1,y0,y2,yc],[y0w,ya,y0,y2,y4,y3],[y0w,yB,y1,y0,y2,yc],[y0w,yg,y1,y0,y2,yc],[y0w,yf,y1,y0,y2,yc],[y0w,y1,y7,y0,y2,yc],[y0w,y1,yy,y0,y2],[y1d,yi,y1,y0,y2,yc],[y1d,yB,y1,y0,y2,yc],[y1d,y1,y7,y0,y2,yc],[y1d,y1,y0,y2,y0x,yc],[0x808cc080808cc08,y1,y0,y2,y4,y3],[y5N,y1,y0,y2,y4,0xff08ffccff08ffcc],[0xa00ce000a00ce00,y0U,y1,y0,y2,y4],[yh,y1X,y1,y0,y4,y3],[yh,y0N,y1,y0,y4,y3],[yh,yH,y1,y0,y4,yc],[yh,yE,yy,y2,y4,y3],[yh,yE,y0,yk,y3,yc],[yh,yE,y0,yN,y4,y3],[yh,yE,y0,y0F,y4,y3],[yh,yE,y0,y2,yb,yc],[yh,y1,y0o,y0,y4,y3],[yh,y1,y2d,y9,y0,y3],[yh,y1,y0K,y7,y0,y3],[yh,y1,y7,y0,yb,yc],[yh,y1,y7,y0,y4,y0D],[yh,y1,y1o,y0,y4,y3],[yh,y1,y9,y0,yN,y3],[yh,y1,yy,y0,y2,yb],[yh,y1,y0,y1u,y4,y3],[yh,y1,y0,y0s,y4,y3],[yh,y1,y0,yn,y3,y13],[y5L,yf,y0,y1O,y4,y3],[0xa0acaca0a0acaca,y1,y7,y0,y4,y3],[y0U,y1,y0,y2,0xf5003100f5003100,y4],[y0U,y1,y0,y2,yb,y4],[y0U,y1,y0,y2,yY,y4],[y0U,y1,y0,y2,y4,yG],[y0U,y1,y0,y2,y4,0xff0affceff0affce],[y2V,yE,y0,y2,y4,y3],[y2V,y1,ye,y0,y2,y4],[y5J,y1,y0,y2,y4,y3],[y5F,y3Q,y1,y0,y4,y3],[y5E,yf,y1,y0,y4],[yi,y2l,y1,y0,y4,y3],[yi,y0M,y1,y0,y4,y3],[yi,yl,y1,y0,y4,y0V],[yi,yl,y1,y0,y4,yc],[yi,yl,y0,y08,y4],[yi,yf,y1,y0,yb,yc],[yi,y1,yy,y0,y2,yb],[yi,y1,y0,y0s,y4,y3],[yi,y1,y0,yn,y3,y13],[yi,y1,y0,yn,y3,yc],[yi,y1,y0,y10,y4,y3],[y1X,yB,y1,y2,y4,y3],[y1X,yf,y1,y0,y4,y3],[y1X,y1,y7,y2,y4,y3],[y0N,0x3030003030300030,y1,y2,y4,y3],[y0N,yB,y1,y1O,y4,y3],[y0N,yB,y1,y2,y4,y3],[y0N,yf,y1,y0,y4,y3],[y0N,y1,y1S,y2,y4,y3],[y0N,y1,y7,y2,y4,y3],[y0N,y1,ye,y0,y2,y4],[0xc0ccc4c0c0ccc4c,y1,y0,y2,y4,y3],[yH,ya,y7,y2,y4,y3],[yH,ya,y0,y2,y4,y3],[yH,yB,y1,y2,y4,yc],[yH,yf,y1,y7,y4,y3],[yH,yf,y1,y0,y4,yc],[yH,y1p,y0,y2,y4,y3],[yH,y1,y7,y9,y2,y3],[yH,y1,y7,yj,y4,y3],[yH,y1,y7,y2,y4,y07],[yH,y1,y7,y2,y4,yc],[yH,y1,y19,y2,y4,y3],[yH,y1,y0,y2,y4,yG],[yH,y1,y0,y2,y4,y3b],[yH,y1,y0,y2,y4,y3a],[yH,y1,y0,y2,y4,y07],[yH,y1,y0,y2,y4u,yc],[yH,y7,yC,y2,y4,y3],[y2U,yf,y1,y0,y4,y3],[y2U,y1,ye,y0,y2,y4],[y42,y1,y0,yj,y2,yG],[y1W,yf,y1,y0,y4],[y1W,yf,y1,y0,y4,y3],[0xf0fcf000f0fcf00,y1,y0,yj,y2,y4],[0x2020f0202020f020,y1,y0,y2,y4,y3],[y3V,ya,y7,y0,y1Q,y4],[y3V,ya,y7,y0,y4,y3],[yE,y1,yy,y2,yb],[yE,y0,yk,y16,y3],[y11,y5s,y0,y2,y4,y3],[y11,y52,y0,y2,y4,y3],[y11,y9,y04,y0,y2,y3],[y11,ye,y04,y0,y2,y4],[0x2222aa2a2222aa2a,y3x,y0,y2,y4,y3],[y0c,yz,ye,y0,y2,y4],[y0c,yz,y0,y2,y4,y3],[y0c,y0u,ye,y0,y2,y4],[y0c,ye,y0,yn,y2,y4],[y0c,ye,y0,y2,y4,y1J],[y0c,ye,y0,y2,y4,yM],[y0c,y0,yn,y2,y4,y3],[y2T,y7,ye,y0,y2,y4],[y2T,y7,y0,y2,y4,y3],[0x22a2aaaa22a2aaaa,yz,y0,y2,y4,y3],[y5t,y1,y0,y2,y4,y3],[0x2a00ff002a00ff00,ya,y0,y1Q,y2,y4],[ya,y1C,y0,y2,y4,y3],[ya,y3T,y0,y2,y4,y3],[ya,yl,y7,ye,y0,y4],[ya,yl,y7,y0,y4,y3],[ya,yl,ye,y0,y2,y4],[ya,yl,y0,y2,y4,y3],[ya,y0z,ye,y0,y2,y4],[ya,yX,ye,y0,y2,y4],[ya,yX,y0,y1Q,y2,y4],[ya,yX,y0,y2,y4,yP],[ya,yX,y0,y2,y02,y3],[ya,y5o,y0,y2,y02,y3],[ya,y2R,y0,y2,y4,y3],[ya,y1,y0K,y0,y2,y3],[ya,y1,y0,y2,yb,yc],[ya,y1,y0,y2,y4,y0D],[ya,yJ,ye,y0,y2,y4],[ya,yJ,y0,y1Q,y2,y4],[ya,yJ,y0,y2,y4,yP],[ya,yJ,y0,y2,y02,y3],[ya,yJ,y0,y2,yM,y3],[ya,yJ,y0,y2,y3,yc],[ya,y0o,y0,y2,y4,y3],[ya,y0K,y7,y0,y2,y3],[ya,y0K,y0,y2,y3],[ya,y3C,y0,y2,y4,y3],[ya,y7,y9,y0,y0X,y3],[ya,y7,yz,y2,y4,y3],[ya,y7,y0,y0e,y4,y3],[ya,y7,y0,y0e,y02,y3],[ya,y7,y0,yn,y4,y3],[ya,y7,y0,y2,yb,yc],[ya,y7,y0,y2,y4,y0D],[ya,y1o,y0,y2,y4,y3],[ya,y9,y0u,y0,y2,y3],[ya,y9,y0,yw,y2,y3],[ya,y9,y0,y2,yM,y3],[ya,y9,y0,y2,y3,y07],[ya,y9,y0,y2,y3,y0l],[ya,y9,y0,y2,y3,yc],[ya,yQ,y0,y2,y4,y3],[ya,yz,y0,y2,y4,y3],[ya,yy,y0,y2,y4,y3],[ya,y0,y0f,0xd5c0d5c0d5c0d5c0,y2,y3],[ya,y0,y0f,y2,yM,y3],[ya,y0,y0f,y2,y3,y07],[ya,y0,y0f,y2,y3,0xffffd500ffffd500],[ya,y0,y0f,y2,y3,yc],[ya,y0,y2E,y2,y4,y3],[ya,y0,y3s,y2,y4,y3],[ya,y0,yk,y2,yM,y3],[ya,y0,yk,y2,y3,yc],[ya,y0,yN,y2,y4,y3],[ya,y0,y0e,y4,y02,y3],[ya,y0,y0e,y4,y3],[ya,y0,y0e,y02,y3],[ya,y0,yn,y2,y4,y3],[ya,y0,yn,y4,y3],[ya,y0,y0F,y2,y4,y3],[ya,y0,y2,yb,y4,yP],[ya,y0,y2,yb,yc],[ya,y0,y2,y3m,y4,yP],[ya,y0,y2,y4,y3l,y3],[ya,y0,y2,y4,yG,y3],[ya,y0,y2,y4,y1K,y3],[ya,y0,y2,y4,y3j,y3],[ya,y0,y2,y4,y14,y3],[ya,y0,y2,y4,y3h,y3],[ya,y0,y2,y4,y4n,y3],[ya,y0,y2,y4,yM,y3],[ya,y0,y2,y4,yM,yP],[ya,y0,y2,y4,y0V,y3],[ya,y0,y2,y4,0xffd5ff00ffd5ff00,y3],[ya,y0,y2,y4,y2w,y3],[ya,y0,y2,y4,y3,yc],[ya,y0,y2,y4,y3,y22],[ya,y0,y2,y4,y3,y37],[ya,y0,y2,y4,yP,y07],[ya,y0,y2,y4,yP,yc],[ya,y0,y2,y4,yP,y22],[ya,y0,y2,y4,y0D],[y2m,y1S,y0,y2,y4,y3],[y2m,y0t,y0,y2,y4,y3],[y2m,y0,y1O,y2,y4,y3],[y3U,y0,y2,y4,yM,y3],[y1C,y7,y0,y2,y4,y3],[y3T,y1,y0,y2,y4,y3],[y3S,y7,y9,y0,y2,y3],[y3S,y9,y0,y2,y3],[yB,y1,y1w,y2,y4,y3],[yB,y1,yz,yw,y4,y3],[yB,y1,yz,y2,y3,yc],[yB,y1,y2a,y2,y4,y3],[y2l,y1,y7,y0,y4,y3],[y2l,y1,y0,y2,y4,y4h],[y0M,y1,y1S,y0,y4,y3],[y0M,y1,y7,y0,y4,y3],[y0M,y1,ye,y0,y2,y4],[y0M,y1,y0,0xcfcf0000cfcf0000,y2,y4],[y0M,y1,y0,y2,y4,0xfffff030fffff030],[y0M,y1,y0,y2,y25,y3],[0x3030f0703030f070,y1,y0,y2,y4,y3],[yl,yg,y1,y9,ye,y2],[yl,y1p,ye,y0,y2,y4],[yl,y1p,y0,y2,y4,y3],[yl,y1,y7,ye,yF,y4],[yl,y1,y7,yF,y4,y3],[yl,y1,y7,y04,y0,y4],[yl,y1,y7,y0,y4,y0V],[yl,y1,y7,y0,y4,y07],[yl,y1,y7,y0,y4,yc],[yl,y1,ye,y0,yn,y4],[yl,y1,ye,y0,y2A,y4],[yl,y1,y0,y4U,y2,y4],[yl,y1,y0,0xccfc00f0ccfc00f0,y2,y4],[yl,y1,y0,yn,y4,y3],[yl,y1,y0,y2A,y4,y3],[yl,y1,y0,y2,y4,yG],[yl,y1,y0,y2,y4,y3b],[yl,y1,y0,y2,y4,y3a],[yl,y1,y0,y2,y4,y07],[yl,y1,y0,y2,y24,y0V],[yl,y1,y0,y2,y24,yc],[yl,y7,ye,y0,yC,y4],[yl,y7,y0,yC,y4,y3],[yl,y7,y0,y08,y2,y4],[yl,y7,y0,y08,y4],[yl,y9,y0,y08,y2],[yl,yF,y0,y08,y2,y4],[yl,y0,y08,y2,y4,y24],[y3R,y1,y0,y2,y4,0xffffff30ffffff30],[y2k,y1,y9,y0,y2,y3],[0x3100f5003100f500,y1,y0,y2H,y2,y4],[0x3300f7003300f700,y1,y4X,y0,y2,y4],[y0z,y1,yz,ye,y0,y2],[y0z,y1,ye,y0,yn,y2],[y0z,y1,ye,y0,y2,y16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l5_1:LN true qt_T 5 qt_d5_1:=lSF (nl:=169) (nx:=qt_x4) (dH qt_P 716 105 [0x3baf6bd9f92c7fd10e11bef0df30f6cf6df6eba3f6a7f30f4c00b00004fbe00f6cf7dd9f7d0b0f4cd9f92d984840e184840e3f6ef7dfbdf7d0e1fbf880f43fd0,0xe43bafc080f16fc17ba3f697fd0e4004fd1450e1fc1f430b0f54009fd12e0f93900f556fc290f940fd14efd0e7609a3bd0b21b5b26b8d4f95fd05afd05af96fd,0x5a788f0cbe8f0cf967afc307f25676b87fd1480fc4040f96fbdd48bdb888f918fd14dfd09af0af28b2f971b3180fd0eafd0eab5c7fd04a0bdd422f90fd1dab5,0x77c9b57b577b5b8fd06af3100bdd7bdf1fbdfd0a300fd0a3bdf1ff1f740d9f92f6b8fd0eeafd130aa0f31fd1639c7cd1fd164f0d0fd17fc1f32b87ce9b6f0d3f,0x240cd000cdfc5fc6b5b53000af82b5b87c9b5b58b5b5b8b8b5b8fd06a5b8b5b2d0442217f98bff98d9b266d9848f24b2fc7b2f9688f24fc7f24f43b3b38c2c28,0xc7c7f0c1b3fd1fbb71f2eb2c8f0cac9f0c0f9908b3c70f6f111c7f837f9a1c7f0c708fbffd11ff85fb075bef65de5fd128c7c7fd129c7fd12ffd133fc8c7f70f,0xdf1ef2bfd1abf1dfd119fd1aafd0fbf1df1ebfdefc9fd1a9f71f0dbef1d37fd13e0f25f25839083b60b3fd14ffd1fdfd157c2dec2bfb3fd1a8b3beb37f25deb,0xff25f25fd101f0dbefd093f25f25f0df896f44f1ec7bffd0fbb31def71c7fca6bef686befcbbec3b7befd093f56b3f3ef3ebeb3bef191fd16ff0df19fd170fd1,0xad9c7f19c7fd171f3ff72debfbfbebefd1fffd156bf5f9bdedebefd157fd1fdc2defd093bef9cc7c2e65fd10bf8eb38c2fd153c2f9cc2e35defd10cf671fd093,0xc2e6fd093fccfbcf45f73bef45f9bbef30f72f3cbefd0e4befc2fcd1bef0dfd10ac7def735f0d1f0d5befcebffd111c7f45f2bc7fd156fd1b4bebefd156f9d1f,0xd1b5fcf5fcdfd119bef2bfd0adbefd174c7b5befd180a1c9befbaac7f527bef1d0b7debfdefd0a7fd121debedebebffd0a7f1955befd0a7bfbebe5fd0a7e1fc0,0xf74f74b39a82aa22fd0542221f17f17fd129c9bdf9ef4dbd000fd12af9f0fd0a9c9bd02b30fd1260bd5bdb3220030c8f4dab60bdc8c7f1fbd00f1ff9ef4df4db,0xdf1ff4df4dfd1caf4d00f1fe1f17f17000f1f0e1f17f1fe0f17f179f1f0f1ff9e0e1fd02225b7bb2fd12dc8fd1e6d4fd1edfd0220]) qt_cfg qt_l4 qt_n4 rfl (by decide +kernel)
def qt_d5_2:L2:=[[y0z,y1,ye,y0,y2,y1J],[y0z,y1,y0,y2H,y2,y4],[0x3300ff0c3300ff0c,y1,ye,y0,y2,y4],[0x3300ffc03300ffc0,y1,ye,y0,y2,y4],[y5r,y1,ye,y0,y2,y4],[y5r,y1,ye,y0,y2,y16],[0x3320ffa03320ffa0,y1,ye,y0,y2,y4],[y3P,y0,y08,y2,y4],[0x3b0aff0a3b0aff0a,y1,ye,y0,y2,y4],[yX,y1p,y0,y2,y4,y3],[yX,y1,y7,yz,y2,y3],[yX,y1,y7,y0,yn,y3],[yX,y1,y0,y2,y4,yP],[yX,y1,y0,y2,y02,y3],[0x3f003f2a3f003f2a,y1,y0,y2,y4,y3],[0x3f00ffc03f00ffc0,y1,y0,y2,y4,y3],[y5p,y1,y7,y0,y2,y4],[0x3f0cff0c3f0cff0c,y1,ye,y0,y2,y4],[y2R,y0,yC,y2,y4,y3],[y1b,y1,y7,y0,y2,y4],[y1b,y1,y0,y2,y4],[y1b,y1,y0,y2,y4,y07],[yx,y1,yz,y2,y4,y3],[y0L,y1,yQ,y2,y4,y3],[y0L,y1,y0,y2,yb,yc],[y3O,y1,y0,yn,y4,y3],[y1V,y1,y0,yN,y4,y3],[y1V,y1,y0,y2,yb,yc],[y0h,y1,y0K,y0,y2,y3],[y0h,y1,y0,y2,yb,yc],[y0h,y1,y0,y2,y4,y0D],[0x8080ff808080ff80,y1,y0,y2,y4,y3],[yg,yf,yy,y2,y4,y3],[yg,yf,y0,yk,y3,yc],[yg,yf,y0,yN,y4,y3],[yg,yf,y0,y0F,y4,y3],[yg,yf,y0,y2,yb,yc],[yg,y1,y9,yF,y2,y3],[yg,y1,yy,y0,y2,yb],[yg,y1,yy,y2,yb],[y1B,y1,y0,yN,y4,y3],[y1B,y1,y0,y2,yb,yc],[0xa020aaaaa020aaaa,y0,yn,y2,y4,y3],[yf,y1,y0o,y0,y4,y3],[yf,y1,y2e,y0n,y0,y3],[yf,y1,y2d,y9,y0,y3],[yf,y1,y0K,y7,y0,y3],[yf,y1,y7,yz,y4,y3],[yf,y1,y7,y0,yb,yc],[yf,y1,y7,y0,y4,y0D],[yf,y1,y1o,y0,y4,y3],[yf,y1,y9,y0,yN,y3],[yf,y1,yy,y0,y2,yb],[yf,y1,y0,y1u,y4,y3],[yf,y1,y0,y0s,y4,y3],[yf,y1,y0,yn,y3,y13],[yf,y0,yk,y17,y3],[yf,y0,yk,y2x,y3],[y0p,y1,y0,y2,yb,yc],[y5d,yQ,y0,y2,y4,y3],[y0y,y1,y0,yN,y4,y3],[y0y,y1,y0,y2,yb,yc],[y0y,y0,yN,y4,y3],[y0y,y0,y2,yb,yc],[y2L,y1,y0,yj,y2,y4],[y1T,y2c,y0,y2,y4,y3],[y1T,y7,yz,y2,y4,y3],[y1T,y7,y0,yn,y4,y3],[y1,yJ,ye,y0,y2,yM],[y1,yJ,y0,y2,y4,yP],[y1,yJ,y0,y2,y3l,y3],[y1,yJ,y0,y2,y02,y3],[y1,yJ,y0,y2,y4s,y3],[y1,yJ,y0,y2,y3,y37],[y1,0xc000c080c000c080,y0,y2,y4,y3],[y1,y0o,y9,y0,y2,y3],[y1,y0o,y0,y4y,y4,y3],[y1,y0o,y2,y4A,y4,y3],[y1,0xc000e0a0c000e0a0,y9,y0,y2,y3],[y1,y7,y0n,y0,yj,y4],[y1,y7,0xca0aca0aca0aca0a,y0,y4,y3],[y1,y7,y9,yF,y2,y3],[y1,y7,y1w,y2,y4,y3],[y1,y7,yz,yn,y4,y3],[y1,y7,yz,y2,yM,y3],[y1,y7,yz,y2,y3,yc],[y1,y7,yy,y0,y2,yb],[y1,y7,y2a,y2,y4,y3],[y1,y7,y0,y0e,y02,y3],[y1,y7,y0,y0s,y4,y3],[y1,y7,y0,yn,yM,y3],[y1,y7,y0,yn,y3,y13],[y1,y7,y0,yn,y3,yc],[y1,y7,y0,y10,y4,y3],[y1,y7,y0,y2,y4,y4m],[y1,y1o,ye,y0,y2,y4],[y1,0xc400c4c4c400c4c4,y0,y2,y4,y3],[y1,y1R,y0,y2,yb,yc],[y1,0xcc0000cccc0000cc,y0,y2,yc],[y1,0xcc000800cc000800,y4X,y0,y2,y4],[y1,y54,yF,y0,y2,yc],[y1,y53,yQ,y0,y2,y4],[y1,y53,yF,y0,y2,y4],[y1,y9,y2J,y0,y2,y3],[y1,y9,yQ,y0,yj,y2],[y1,y9,0xcccc000ccccc000c,y0,y2,y3],[y1,y9,y3x,y0,y2,y3],[y1,y9,yF,y0,y2,y0l],[y1,y9,yF,y0,y2,yc],[y1,y9,y2a,y0,y2,y3],[y1,y9,y0,y4N,y2,y3],[y1,y9,y0,y1v,y2,y3],[y1,y9,y0,yw,y2,y07],[y1,y9,y0,yw,y1s],[y1,y9,y0,0xf0f000c0f0f000c0,y2,y3],[y1,y9,y0,yj,y2,yG],[y1,y9,y0,yj,y2,y0l],[y1,y9,y0,yj,y2,yc],[y1,y9,y0,yj,y0X,y3],[y1,y9,y0,y10,y2,y3],[y1,y9,y0,y2,0xf3ffc0c0f3ffc0c0,y3],[y1,y9,y0,y2,y4z,y3],[y1,y9,y0,y2,y2y,y3],[y1,y50,y0,yk,y2,y3],[y1,y2J,y0,yk,y2,y3],[y1,yQ,yF,y0,y2,y4],[y1,yQ,yF,y2,y4],[y1,yQ,y0,yj,y2,y4],[y1,y1w,y0,y2,yc],[y1,yz,yy,y0,y2,y3],[y1,yz,y0,0xccf0ccf0ccf0ccf0,y2,y3],[y1,yz,y0,yw,y2,yc],[y1,yz,y2,y4B,y4,y3],[y1,yy,y0,yn,y2,y3],[y1,y0,y4R,y2H,y2,y4],[y1,y0,y0P,yw,y3],[y1,y0,y0P,y2,y3,y0l],[y1,y0,y0P,y2,y3,y4e],[y1,y0,y0P,y2,y3,yc],[y1,y0,0xce0acecece0acece,y2,y4,y3],[y1,y0,y2G,y2,y4,y3],[y1,y0,0xcf00cfc0cf00cfc0,y2,y4,y3],[y1,y0,0xd000d0d0d000d0d0,y2,y4,y3],[y1,y0,y29,y2,yb,yc],[y1,y0,y0f,y2,y3,y07],[y1,y0,y2D,y2,yc],[y1,y0,y2C,yj,y2,yc],[y1,y0,yk,yj,y2,yc],[y1,y0,y1u,yj,y2,y4],[y1,y0,y0s,y2,yc],[y1,y0,yn,0xf030f0fcf030f0fc,y2,y3],[y1,y0,yn,0xf0ccf0ccf0ccf0cc,y2,y3],[y1,y0,yn,y4B,y4,y3],[y1,y0,y2,y4F,y3,yc],[y1,y0,y2,0xf222f2f2f222f2f2,y4,y3],[y1,y0,y2,0xf2f2f222f2f2f222,y4,y3],[y1,y0,y2,y4D,y4,y3],[y1,y0,y2,0xfcccfc0cfcccfc0c,y4,y3],[y1,y0,y2,y2y,y4,y3],[y2h,y7,yF,y2,y4,y3],[y2h,y7,y0,yj,y4,y3],[yJ,y0,yC,y2,yM,y3],[y0o,y0,0xeaaaeaeaeaaaeaea,y2,y4,y3],[y0o,y0,yC,y2,y4,y3],[y0K,y7,y0,yC,y2,y3],[y3C,y0,yC,y2,y4,y3],[y7,y9,y0,0xe2eae2eae2eae2ea,y2,y3],[y7,y9,y0,yC,y0X,y3],[y7,y9,y0,y1n,y2,y3],[y7,yz,yC,y2,y4,y3],[y7,y0,y0f,y2,y02,y3],[y7,y0,y3s,y2,y4,y3],[y7,y0,yC,yn,y4,y3],[y7,y0,yC,y2,yb,yc],[y7,y0,yC,y2,y4,y0D],[y7,y0,y1n,y2,y4,y3],[y7,y0,y1n,y2,y3],[y1o,y0,yC,y2,y4,y3],[y9,y0u,y0,yC,y2,y3],[y9,y0u,y0,y3r,y2,y3],[y9,yF,y0,y01,y2,y3],[y9,y04,y0,y01,y2,y3],[y9,y04,y0,0xeeeeeaeaeeeeeaea,y2,y3],[y9,y0,y1n,y2,y3],[y9,y0,y01,yj,y2,y3],[y0,y0f,y2,y02,y3],[y0,yC,y2,y4,y3h,y3],[y0,y1n,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l5_2:LN true qt_T 5 qt_d5_2:=lSF (nl:=169) (nx:=qt_x4) (dH qt_P 583 25 [0xbdfd1e6d4b3bdd4d4b39bdc9bd000b3b3bd00bd00bdd49f0dfd141fd143fcab6fd1e8f1ef1d8fd1e79b63f1e3b8f62b36fb2f84b5bdf5efae0b3000bee0afd05,0xffd05ff57c3fd05f7f15f15f577b72d9f4ef6cd9b2b1988b2f18f57b2f4ef18f4efc11af055b8f0ab8ceb77fb6f25c1f076d976fd0acb8fd0407b7f57f6ecea5,0xb8af6df06fd09cf0acef07cec2e0cec255b8cef07f07c2e0b8c2c255c3f28f58bdbb1fd17df15f05e1f15f05f15f15d9d9f15d9e0f15f16f15fd0e706bedec2d,0xefd132fd1deb65c2f1d5c2bb5fd1e1a5b75f58fd1dafd1d93f63b5fa0c2f413af69b2f7204d9f4cf5dab3c21f1dfa1fd10eaf6afd10ffcc8f7fafd0a5fc80805,0x3b6be38096000f55fd12c03b03000b0060cbc98488648b75b340026b7526306306b326f036d46cd886d4bbbb003fb73fd1cf323c2fd199f18b8fd19af5f4f5f6,0x408ba3300f69fc0fd1454f090043bb300f74f0bf060fd0ee404c8c97bdfd147cdcdd4cdcdd4d4cdd4cdb8f00fa2d4bbbb00d4d4bbfd1f0fa2d4dc00d4d4bba3,0x2f95aa32d4d4fc4a535be38f21f21f220f55fa3f94f9304003403304008fd19e43820f6df9133f6af6bfbe48ba04fa40088f0644434c2fc700323acdafd1c7fa,0x55f0dbef5cbefd1a1bec3debeb7f19f44fd1d1adef1dbfbffd19fac7b3bec2abe7f8fbeb8fd160ac7beb3debe55bef1ddede11fd1f8f3ef3efd1dc155111fd15,0xde7b3fd1a2b7bef1db3fd1a2befd082d663b3b75d665f1766beb3be5be5befd1d2bef3ebefd1d811c3c3fd1d3d6def1d11bebcbfdef9cbc1f1ddee0551e4c3c,0x3f1ddee0c3b3f3eb3f565f3e5]) qt_cfg qt_l4 qt_n4 rfl (by decide +kernel)
def qt_d5:L2:=(qt_d5_0 ++ (qt_d5_1 ++ qt_d5_2))
theorem qt_l5:LN true qt_T 5 qt_d5:=(LNa qt_l5_0 (LNa qt_l5_1 qt_l5_2))
def qt_x5:=t16 qt_d5
set_option maxHeartbeats 0 in
theorem qt_n5:700=qt_d5.length:=by decide +kernel
def qt_d6_0:L2:=[[824633721024,y1,y7,y0,y2,y4,y3],[y06,y6,yi,y1,y0,y2,y4],[y06,y6,y1,y7,y0,y2,y4],[y06,y6,y1,y9,y0,y2],[y06,y6,y1,y0,yk,y2],[y06,yi,y1,y0,y2,y4,y3],[y06,y1,y7,y0,y2,y4,y3],[y06,y1,y9,y0,y2,y3],[y06,y1,yQ,y0,y2,y3],[y06,y1,y0,yk,y2,y3],[y06,y1,y0,yn,y2,y3],[y06,y1,y0,y2,yb],[y06,y1,y0,y2,yY],[y2Z,yB,y1,y0,y2,y4,y3],[y2Z,y1,y7,y0,y2,y4,y3],[y2Z,y1,y9,y0,y2,y3],[y3W,y6,y1,y9,y0,y2],[0xccc00000ccc,y0B,y1,y0,y2,y4,y3],[y33,yO,y1,y9,y0,y2,y3],[y33,yO,y1,y0,y2,y4,y3],[y33,y1,y9,y0,y2,y3],[y0i,y0B,y1,y0,y2,y4,y3],[y0i,yO,y1,y9,y0,y2,y3],[y0i,yO,y1,y0,y2,y4,y3],[y0i,yf,y0,yk,y4,y3],[yt,y6,y1,y7,y0,y2,y4],[yt,y6,y1,y9,y0,y2],[yt,yu,y1,y7,y0,y2,y3],[yt,yd,y1,y7,y0,y2,y4],[yt,yh,y1,y7,y0,y4,y3],[yt,yH,y1,y0,y2,y4,y3],[yt,ya,y1,y0,y2,y4,y3],[yt,ya,y7,y0,y2,y4,y3],[yt,ya,y0,y2,y4,y3],[yt,yl,y1,ye,y0,y2,y4],[yt,yl,y1,y0,y2,y4,y3],[yt,yX,y1,y0,y2,y4,y3],[yt,y0v,y1,y7,y0,y2,y4],[yt,y0v,y1,y0,y2,y4],[yt,y0h,y1,y0,y2,y4,y3],[yt,yf,y1,y7,y0,y4,y3],[yt,y1p,y7,y0,y2,y4,y3],[yt,y1,yJ,y0,y2,y4,y3],[yt,y1,y7,y9,y0,y2,y3],[yt,y1,y7,ye,y0,y2,y4],[yt,y1,y7,yF,y2,y4,y3],[yt,y1,y7,y0,yj,y4,y3],[yt,y1,y7,y0,y2,y4,y3],[yt,y1,y7,y0,y2,y4,y07],[yt,y1,y7,y0,y2,y4,yc],[yt,y1,y9,y0,y2,y3],[yt,y1,ye,y0,y2,y4],[yt,y1,y04,y0,y2,y4],[yt,y2h,y7,y0,y2,y4,y3],[yt,y7,y0,yC,y2,y4,y3],[y1D,y1,y1x,y0,y2,y4],[y1D,y1,y1x,y0,y2,y4,y3],[y1D,y1,y0,y2,y4],[0xc0f00000c0f0,y1,y3B,y0,y2,y4,y3],[0xc4c40000c4c4,y1,y0,y2,y4],[y32,y6,yi,y1,y0,y2,y4],[y32,y6,y1,y7,y0,y2,y4],[y6,yo,y1,y7,y0,y2,y4],[y6,yo,y1,y9,y0,y2],[y6,ys,yi,y1,y0,y2,y4],[y6,ys,y1,y7,y0,y2,y4],[y6,yu,yv,y1,y0,y2],[y6,yu,y1,y9,y2],[y6,yu,y1,y0,yk,y2],[y6,yu,y1,y0,yn,y2],[y6,yu,y1,y0,y2,ym],[y6,y0C,yg,y1,y0,y2,y4],[y6,y0C,yf,y1,y0,y2,y4],[y6,y0C,y1,y7,y0,y2,y4],[y6,y0C,y1,y9,y0,y2],[y6,0xf000fc00f000fc,y1,y0,y2],[y6,yd,yh,y1,y0,y2,y4],[y6,yd,yi,y1,y0,y2,y4],[y6,yd,yg,y1,y0,y2,y4],[y6,yd,yf,y1,y0,y2,y4],[y6,yd,y1,y7,y0,y2,y4],[y6,yd,y1,y9,y0,y2],[y6,yh,y1,ye,y2,y4],[y6,yh,y1,y0,yk,y4],[y6,yh,y1,y0,yk,y4,y3],[y6,yh,y1,y0,yw,y4],[y6,yh,y1,y0,yj,y4],[y6,yh,y1,y0,y2,yb,y4],[y6,yh,y1,y0,y2,yY,y4],[y6,yh,y1,y0,y2,y4,yG],[y6,y5M,y1,y0,yj,y2,y4],[y6,y0U,y1,y0,y2,y4],[y6,yi,y1,ye,y2,y4],[y6,yi,y1,y0,yj,y4],[y6,yi,y1,y0,yj,y4,y3],[y6,yi,y1,y0,y2,yb,y4],[y6,yi,y1,y0,y2,yY,y4],[y6,yi,y1,y0,y2,y4,yG],[y6,yi,y1,y0,y2,y4,yc],[y6,yH,y1,y0,yj,y2,y4],[y6,yH,y1,y0,y2,y4],[y6,y0B,y1,y0,y2,y4],[y6,y0B,y1,y0,y2,y4,y3],[y6,yv,yf,y1,y0,y4],[y6,yv,yf,y1,y0,y4,y3],[y6,y42,y1,y0,yj,y2,y4],[y6,y1W,y1,y0,y2,y4],[y6,y8,yf,y1,y0,y4],[y6,y8,y1,y9,y0,y2],[y6,0xf0fcccc0f0fcccc,y1,y0,y2,y4],[y6,y0c,y0,y2,y4],[y6,yU,y9,y0,y2],[y6,yU,y9,y0,y2,y3],[y6,yU,y0,y2,y4],[y6,yU,y0,y2,y4,y3],[y6,ya,y7,y0,y2,y4],[y6,ya,y7,y0,y2,y4,y3],[y6,ya,y0,y2,y4],[y6,ya,y0,y2,y4,y3],[y6,yl,y1,y0,y2,y4],[y6,yO,y1,y9,y0,y2],[y6,yO,y1,y9,y0,y2,y3],[y6,yO,y1,y0,y2,y4],[y6,yO,y1,y0,y2,y4,y3],[y6,y2S,y1,y9,y0,y2],[y6,yX,y1,y7,y0,y2,y4],[y6,y0v,y1,y7,y0,y2,y4],[y6,y3N,y1,y0,y2,y4],[y6,y3N,y1,y0,y2,y4,y3],[y6,yg,y1,ye,y2,y4],[y6,yg,y1,y0,yk,y2,y4],[y6,yg,y1,y0,yw,y2,y4],[y6,yg,y1,y0,yj,y2,y4],[y6,yg,y1,y0,y2,yb,y4],[y6,yg,y1,y0,y2,yY,y4],[y6,yg,y1,y0,y2,y4,yG],[y6,0xa0a02020a0a02020,y1,y0,yj,y2,y4],[y6,yf,y1,ye,y2,y4],[y6,yf,y1,y0,yk,y2,y4],[y6,yf,y1,y0,yk,y4],[y6,yf,y1,y0,yk,y4,y3],[y6,yf,y1,y0,yw,y2,y4],[y6,yf,y1,y0,yw,y4],[y6,yf,y1,y0,yj,y2,y4],[y6,yf,y1,y0,yj,y4],[y6,yf,y1,y0,y2,yb,y4],[y6,yf,y1,y0,y2,yY,y4],[y6,yf,y1,y0,y2,y4,yG],[y6,yf,y1,y0,ym,y4],[y6,y2N,y0,y2,y4],[y6,y2N,y0,y2,y4,y3],[y6,y0q,y0,y2,y4],[y6,0xa0a0ececa0a0ecec,y1,y0,y2,y4],[y6,y2M,y0,y2,y4],[y6,y2M,y0,y2,y4,y3],[y6,yV,y1,y0,yj,y2,y4],[y6,y2L,y1,y0,y2,y4],[y6,y1A,y1,y0,yk,y2,y4],[y6,0xaaaa22aaaaaa22aa,y0,y2,y4],[y6,y1p,y0,y2,y4],[y6,y1,yJ,y7,y0,y2,y4],[y6,y1,y2c,y7,y0,y2,y4],[y6,y1,y2c,y0,yj,y2,y4],[y6,y1,y7,y0n,y0,y2,y4],[y6,y1,y7,ye,y2,y4],[y6,y1,y7,y0,yk,y2,y4],[y6,y1,y7,y0,yw,y2,y4],[y6,y1,y7,y0,yj,y2,y4],[y6,y1,y7,y0,yj,y4],[y6,y1,y7,y0,yj,y4,y3],[y6,y1,y7,y0,y2,yb,y4],[y6,y1,y7,y0,y2,yY,y4],[y6,y1,y7,y0,y2,y4,yG],[y6,y1,y7,y0,y2,y4,yM],[y6,y1,y7,y0,y2,y4,y07],[y6,y1,y7,y0,y2,y4,yc],[y6,y1,y7,y0,ym,y4],[y6,y1,y7,y0,ym,y4,y3],[y6,y1,y0n,y0,y2,y4],[y6,y1,y1x,y0,y2,y4],[y6,y1,y1x,y0,y2,y4,y3],[y6,y1,y9,yQ,y0,y2],[y6,y1,y9,yQ,y0,y2,y3],[y6,y1,y9,ye,y2],[y6,y1,y9,y0,yw,y2],[y6,y1,y9,y0,yj,y2],[y6,y1,y9,y0,yj,y2,y4],[y6,y1,y9,y0,yj,y2,y3],[y6,y1,y9,y0,y2,ym],[y6,y1,y9,y0,y2,ym,y4],[y6,y1,y9,y0,y2,ym,y3],[y6,y1,y9,y0,y2,y0X],[y6,y1,y9,y0,y2,y0X,y3],[y6,y1,y9,y0,y2,yG],[y6,y1,y9,y0,y2,yA],[y6,y1,y9,y0,y2,y0l],[y6,y1,y9,y0,y2,yZ],[y6,y1,y9,y0,y2,yc],[y6,y1,yQ,y0,y2,y4],[y6,y1,yz,y0,y2,y4],[y6,y1,y0u,y0,y2,y4],[y6,y1,ye,y0,yj,y2,y4],[y6,y1,ye,y0,y2,ym,y4],[y6,y1,ye,yj,y2,y4],[y6,y1,ye,y2,ym,y4],[y6,y1,y0t,y0,y2,y4],[y6,y1,y0t,y2,y4],[y6,y1,yF,y0,y2,y4],[y6,y1,yF,y2,y4],[y6,y1,y4W,y2,y4],[y6,y1,y04,y0,y2,y4],[y6,y1,y04,y2,y4],[y6,y1,yy,y0,y2,y4],[y6,y1,yy,y2,y4],[y6,y1,y0,y2C,yj,y2,y4],[y6,y1,y0,yk,yj,y2,y4],[y6,y1,y0,yk,y2,yc],[y6,y1,y0,y1v,y2,y4],[y6,y1,y0,yN,y2,y4],[y6,y1,y0,y2B,y2],[y6,y1,y0,y2B,y2,y3],[y6,y1,y0,y1u,y2,y4],[y6,y1,y0,y0O,y2],[y6,y1,y0,yn,y2,y4],[y6,y1,y0,y2A,y2,y4],[y6,y1,y0,yw,yj,y2,y4],[y6,y1,y0,y1O,y2,y4],[y6,y1,y0,yj,y2,y4],[y6,y1,y0,y1m,y2,y4],[y6,y1,y0,y1m,y4],[y6,y1,y0,y3q,y2,y4],[y6,y1,y0,0xf0f07070f0f07070,y2,y4],[y6,y1,y0,y4I,y2,y4],[y6,y1,y0,y0F,y2,y4],[y6,y1,y0,y10,y2,y4],[y6,y1,y0,y2,y3n],[y6,y1,y0,y2,y3n,y3],[y6,y1,y0,y2,y16],[y6,y1,y0,y2,y15],[y6,y1,y0,0xf0f0fcf0f0f0fcf0,y4],[y6,y7,y0,yC,y2,y4],[y6,y7,y0,yC,y2,y4,y3],[y6,y9,y0,y01,y2],[y6,y9,y0,y01,y2,y3],[yo,yd,yE,y1,y0,y2,y4],[yo,yd,yB,y1,y0,y2,y4],[yo,yd,yg,y1,y0,y2,y4],[yo,yd,yf,y1,y0,y2,y4],[yo,yd,y1,y7,y0,y2,y4],[yo,yd,y1,y9,y0,y2],[yo,y0B,y1,y0,y2,y4,y3],[yo,yU,y1,y9,y0,y2,y3],[yo,yU,y9,y0,y2,y3],[yo,yU,y0,y2,y4,y3],[yo,ya,y7,y0,y2,y4,y3],[yo,ya,y0,y2,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l6_0:LN true qt_T 6 qt_d6_0:=lSF (nl:=700) (nx:=qt_x5) (dH qt_P 5499 49 [0xbf10fd307fd30d6f479fa690f84b5fd101f269fd370f398b09b490f97b4fd16090fd378f2e6f34b08006dcdc66b00006f036fd16e06b00b00006f53b0e08b0f3,0xd00b8b80004b0b5b50004b00b04f5af21f21b0f3cb08bd090bdfd1eeb3090f3590bd0b4fd30d6f510b309f376b7b7660006bbbbfd32760e1b30fd37600b00e2b,0x60030006600f38fd375b00b060f4b0f4b60f4b6b8b80040bdbd40c3c30fd3730b00b300b00004f0644fd3354fd346b3f0ab3444c3c30fd373f48f50fd37b4,0xb3b3fd37c0f4b40fd37d848496960009b19b1b0b1b0b26b26b26b260b0b00f37d9f35d90b0e0400b0e04096960009b19b1b0b1b0b26b26b26b260b0b00f2ed9f,0x39d90b0e0400b0e04020922fd283b309092202fd3076f7e6b7b7660622fd31d0060e1b306e1dcdc60fd164606f46f6f6f036f2a666f036f6088003fd3738900b,0xfd555060fad00fd55a30906b7b7660622fd31d0060e1806009797ccfd4c0fd4c23a5d2c206f246f24fd5543c4fd5535b7fd0a89797c4fd557fd55935a0ceb4,0xc2c27ce7ce7c2cefd2e8ceceb8b8aac2cec2cecec2cec2cec25577cecec110fd15ddab49b4b6f2f6e1dcf0edc6610fd165606c6f996da66fd0eb66c66f03666f,0x3f88c110fd415daf7df808f880fd45efd45ffd0ea8b2fbafd1d9bf17f02b627fd1ffddfd2089b5b6ca75bfbf5cd8f90b6caf2bf2bfd27cf0dfd4fefd501b6fbc,0xf64f8ffd2277fd0d3fd50cf66fd51bfd51cbefd265f47befbcfd528f68f8df8efd0d5f40f80fb8f2fb5b5f67fba2c8fd28ef02d0b5f1cb1f92fbb2c8fd28fd0f,0xd29f99cafd2bfb8fd2b99cafd2c30fd576fd5779f91fc1f64fd0e7cafd2c4fd0e4f6cf4cddf43d0b6b6b5b49b5ca848caf6ef88b6bfa0bf5cdf279cabf1bf17f,0xd59bb6c6f2bbff0dfd5aefd5afb6f279f6cbffd5ad3ca93fd2f63b6fbd9caf96f1910fd301da6f406f6efd09810f02dab2fb8f2bb1b5f1cb4fd34ffd5ae2fd5b,0xffd5c06fd0d3b69f4cfd350fd5affd5bf2fd5c66f66b69f43bf10f02dab6f279cacafd5c0fd5c626fbcca0fd5c1fd5c8baba6f67f9689fc266b7e06613fd3176,0x36c66da666f3b66886f30c666f03c9b1c8e0b1c91b1cab1ddb1d00b3b30b6cab6cab69b6b5b588f1cf1cc64b1b1caca2b1f02f02b1b4b6b2b6fb5b699b5b588b,0x5b5fd0ec417fd34ffd350b6f279fd0e47fd615fd617fd618f276fc10e3b56b56fc5b400b4b5b5b4b00b0b0f6bb040b5b5b00b0f6b0b0b40008090096960009b5,0x9b10b090b56b56b56b560b0b00b4b5b5b40b0e0400b0e0400090b6e211b1cbb6e1b1b19898b6e11b6b61b6e51e74b58b50f410b5c11f71b5fd10080c110b40f5,0x6f4ab4fcb6fc6082b9bdb4b62202fd15d6f5462626bb266f616006bbbb66dcdc60fd1666066226c6f99006fa38820fce0b5f718020fa00f56f4a6fa408b04b0f,0xd3ca8b04b0004b0004f23b0b0f1dc1f1db011b022f59b08f1ef1eb0e00001b8810b04b00b084841b88122284840b0e101b81b80b00b0b0000b048b0b8b8004b0,0xb5b5b0f1d1f1dc2c2b02cc2b08444ccb048488fd09544cc4f238f23841f1d1f1dc2c2b02cc2cccc884f1a848f234f234f0388844484f23fd175f1bf1b1f231f1,0xd1f1df23c1f1ae02f1a2881c1818b01b6b60b61b88b0f2882202f81f42fd0f58b06464b0800441dcdc14b0422f0b00f09b0fd07cb0f09b08b5b08e1b548b544f,0x284b5b54b4b548b584484fd1718b5b54b5fb9b5fd09eb5e1b4b5b5b4fd4548fd4530fbf01b5f9a8008fd4550fd10c0b50c101fd45d0f3201b61b5fa280fd45f,0xfd1630f447f98400393004fd4610dc010e2202b00f030fd16c00089b29171b6c8b2b2110710660184110071166777d4f1cb4b4b8c2d4d4f83b8b8f21b4b8b4b,0x8b4848b8b8c2b6b6b8e0c2b8c2b5b5b8c2fd1d5b8b8c38d477f21b8b4b27e1b277b27fd091b2b4766b4b47cdb6b67b4cdcd7b89b49b2b1b2b2fd09bb2e0cdb5b,0x5fd493b2b4b2b4cdb66b4848b4b2cdcdb6b6b27b4cdcdb8b8f878b208108077fd1dc8b2081080b8b5fd1dd8fd4938b0181fd178f95b5b4b1fd09bb69b21b2cd1,0xe3b21b2b5b5b4b2fd1ddb2fd1dc1b6b611220b6e0b108801e190dd09f1c022f1cf1cf62f1c16610f1cddb19dd0220880dddd11dde0f1c9b59b5f3af3af62dab5,0xb5fd4a8fd370b4cdb4dab4fd1768811fca22b4dada99bd99f62f3508b50f3908b50fd2058fd4a8b580fd17709fd4a9c52800990f84d0d0b529b40b4f72007700,0xb5b5fd205f261b6b6100b622b10880cdb4e0dada9b00e1b0f3c1b6b61008224b002cc220f9bccc2c2fd08eb0fd10accb00b0cc0f23b003303fd3732099000fd,0x10bb0fd10db5fd20eb5e0b8cec9b5e0b6e0b5b5f1eb5b8b5b58b5b5b8b8b5b8f1efd20f55b8b677b8b5ceb4b1fd20db2fd14e88b104400b5b8b8b5004b5b5b40,0xb0b001b6b61b0220b6b5b5b10b090fd10db4b04b0b0b27b577c9667b6e077f1b777b8f82b57b577b5f1bf1bda000f03f0300dcf0e0011000fd173000b0022f1a,0x600f1bf03040e17700b5b54b11b6b61b9220b622b10880b2b2da411f101c81000f0cb5f0cfd11108f0c01e701101e101e100b5801e10b0b00e1f3ff45f60f7f,0xb0f0ed61f0e1e3b0b010b00b01e15115300300f3b55fd4da10f0ed60110010e41000fcdfa301e10008b5b5fc80b0b001f0e1e30b0f0eb00b01e10b0e0100b0b0,0x511500855fd4dd300310f0e00110010001000b580e211f2ff52b5fc9f5c1fb0f851c1b61e1b5111fd119fd128fd386f7011b5111f27bcc7f0dbcfd501b6fc9f,0xd129f2ff73f5c1e4fd11f1f2fb5fd12bb5fc0f74fc6f9ef34fd1261ef60f65b5fd0f5b5c7115f0d1f27fd12cc7bcc7f93fd51bfd51cbefd266f51be1e8f0dfd1,0x1f111fd121b5f54b5f9ffd12afa4f98b62c629bd2c8c800fd133bdbdfd132fd29cf361b6b61b6f1c22fd131b1b1000880c6f1cc6f1cc6c6006f6a6fb1b0f3d00,0xfb2fd1361dcdc1f03b0422f0b00dcb0f55b0dcb0f0b0f030b0f0bf0b6fd2aa6fd5443fd376c4fd5520660fc3f57b00009fd1439f5e00f58fd138b0f3d1b6b618,0x224002f03b0e022dcdcf0bf0bb0f0b0f03b009d79d0c4fd5563fd37620990e1f6db0db0036300f30fd56a0dc010e2202b00f030fd1540004fd2c0b48b8f700fd,0x387ca0fd5779b5fd161f9c7f739b59f4200b5fbe1b6b611221000b0b0011f09b0b0f09b0100959b35fd5850990090c809c807c8c8122b2f18220b67b69b601f1,0xc1c10810b671b6170c11040c22f9b0770c110cdf3ab1f3a0c11c1cdb41b6cdb20810f18b20810180b8f32fd09bb66b21cd9b29117b6c8b2b2110710660810716,0x7167177cece0b61040b61b4f32b5c2b8cecef94b8b8f21b4b8b6b8b68b6c288b8c2b8b6b8b8b6b8b8f33b8e0c2b8c2b5b5c2b8fd2e5b8b8c3b6f28b8c2ce77f2,0x1b8f07b1750b690b61b4cdb2b27e3b27fd091b2b47b67b69b6cd7b677b67cd7cde07b8f32b1fd09bb51b6e11b49cd9b2e2fd09bb2cdb5b5fd5a3b2b4b2cdcdb6,0xb1b69b688cdb2b6b2cdb6b2cd7cde0b8b8b20810b6177b20810b61b8b5fd5a3181f321b6fd148b599b5b2b2c9b2b5e1f1b668b5b5b2b5b6b6b5b6b2b5f1b7f1b,0xf1bb5b8fc4b5b51e2fd14d1b2b5b5b4b2f28b2f281ef60b4b5b4b55115b21b2bdbdb4b2f28b2f281e8b2fd14d111b4b5b2b5f28b2b2f281e1000b2b5b5b40f28,0xb201e501101e101e100b5b401e1b21b21b2f32111b6b2b611220b6b59b6088011b21b21e6000b4b5b5b40b0b001e50b0b001e10b0e0100b0b00511500b4bdbdb,0x43003100110010001000b5b40e2fd2f0b10f420f42b4fbe001100b2fd2f0001b6b61b0220fd147b5b5f420b090b0e01061040b61c2496960009b59b10b090161,0x616160b0b001e10b0e0100b0b009b6b69161b119b5b19b1b198981b6161b61616161e74b58b5c11b8fd1198fd10af0bfd14f00bdf02c117fc9b6b4c6ddb4bdb2,0xfd12d2fd132d70fcab40cafd2fffd17df529b5b5b42fd152fd3aa90ca09bd022fa7bdbdfa816fd17a71f5cfd11f6caca110b4cab19b50220880cab5b5cab8f65,0x282402fd10a0bdb47fd12102b622b4b4b5b4b4b2fc00b622b4e0f3af3a9fd2ff9b4fa8dab4b4fd5c7fd378cdfd17bcdf85f7411b4b42b1292882b4f722dada9,0x9b4f93299fa8f377f9f0880f2eb8fd126088080fd5c7b2f9ef4480fd145f42fd128fd14f809cafd5c626fd1290b490fd5c8ba26fd12a080990f979b49f02fa7f,0x1adab4b5faeb5fb0fd12b1b411b4b5b5f46b4882b5b52f1af1ab4b49bddafd12c199fa70e2b4b41b61b6f1bb4002b592fd1530b08fd3ab840b5b5f1af1a9b0e0,0xe31b61b6f1eb4002b5b52b002f59220b5b5b00b0f590b0b403302099000b0060e3fd0ebfd318b0b01dc1dcb06b044000fd150f03f03fb1063086b0002006166,0x610e32226fa96f750e916160ebf3af3a0e1f1a0bbbb000dc10cdcd040e42da206fd097fd097fd318f53f75daf03f036f036f03fd17ef7f1dc1dccdcd440fd170,0xfb1fd16dfd13602da2dada66fd32fb1fd323f53b2fc80fd1790f5eb4fd1384044044bb66f75022066fa9f2a6f036f03daf03fd17ff45f1bf031f031dc1dcf03,0xf0e44f03fb20f03b0f030fd13ef03fd13ff1af03f1a20266b2b51f0eb5f580b50f6944404406bbda1f0e0fd141fa966022000f03fd16d6f036fd16fb0b01dc1d,0xcb0f110b00f03b0f03f11e024200bbfd3266bbbbfd3290e16609090004fd32300b0b01dc1dcb08b04b02b00002fd16b44f0300446464b0b01dc1dcb08b0f03b0,0x4f112420036033006fd324032b0233000dc60080f570e22b020066000666f0366262626fcd6dc6dc88060f5ff466f6f26260036033006fd325032b0233000dc6,0x80f6d0e22b0200660e34fd32fb00601b61b600f44b5b5f5eb022b0692b0b04b049b9904f0b4e11b61b6f09e188022b0f0b2284b52f81f0bf0b84844f039b99,0x4f11441b6fd180b61fcf1b6b5b52b002f11228482b5b5f118484b44bdb1b1b2fd1110202b4fd1320202fa8f62f754b1bdd0b2b517b5fd1330202fa7f1c0202f,0xa9404b1d0d7f1c9f1c9b1d0d01616b2b20202d0d099088088b5bd9b19f1cd0f1cd7d7b2b21f1cfd14d616b27d7d702029988f1c00848409b0020200b1b0e01b6,0x1b6b26b2600f56b5b5fd130b0024220f4ad3f71d3b00b0b04b040b0496969b020029b19b10b0b190b0b26b26b26b260b0b00fd156fd172fd0fbfd12f0b0e0400,0xb0e040cbcb9bdb62dd2ddddb1bdbdb14b11b61b6b26b269b6022b90880fd15df1cf1cc6c64f998484496969b129dd29b1b19b1b19898b26b26b26b26b2686ddf,0x1cf1cfd131488448849679619129129b59b1989816111611616716161e54b58b5b6b192ca2cacab1e0b41b6b2b61fd10f1b6b56b56992b9020880b4b5b5b4f46,0x4f6f8484496969b129ca29b5b19b1b19898b56b2b5fcc6b56b56b56b56b4b5b5b448844b58b500920200b1fd5f10b10e1b60b61010b26b26090b50fd12e02200,0x2f97cff84cf0e140400496960020029b19b100b10e6b26b260ef0040fd344f498840fd344b1f5a0b10884000340334fd34303b03f21f21b800fd10b000b0008,0xb504fd5deb6b0904e11b61b6fd148f95f442f5d2f05f05fd16b48808908800b6494e21b61b6fa2f9af442f5d2f05f05fd16c400089088b5b8b8b50e1b0b004,0xb5b5b4b5b8b5b80b0b00b5fc4b5b5b4b50b0e0f9d0b4b5b5b40b0b00b0b05b8b850030034bdbdb440f21b40b8b500f4b00040e6b540e24fd344b00b0401b61b6,0xf94f83b0202b044b598b00b0b0490b0b0b577b50e1b0b004b5b5b4b57b570b0b00b5f827b5b470b0e0f9d0b4b5b5b40b00b04cc049488441b61b6c2c24fd0950,0x2b02cce048804222f230488f234c99b59b80b6b0b61e22121e10b6b60b58fd603bd29009b19b1e0b0b01b61b6b2b2f562f412f31f31b04000b0b0000b2b1d0d0,0xb5b59b59b54b11b61b6b2b202b92dab4da49b6088088009b59b19b19b1b0b01b61b6b26b26f562f412fcbf31fd100f31b04000b0b000b0b0096960009b19b10b,0xb09b00b26b26b26b260b0b00fd157f31f63f310b0e0400b0b00117c9b6b5b670b61b611121211990b57011b1c9b6b5b6b1991b61b61112121e19b60b580b580,0xe1b1fd6031b61b6b2b2b9202f1a42b592fd1740b084840e1b1900b610b2b202fa6204090e3b1fd5e30b59b1991b61b6b2b202fa62fd160fd101fd16e49908808,0x81e1000b4b5b5b40b0b001e50b0b001e10b0e0100b0b00511500b4bdbdb43003100110010001000b5b40e21f094f09111418b54b5448e11f09111f0911f091f0,0x9b41f091f091e744f098b54b577b500084b5b54b40880b57b57b57b5707b50b4b5b5b40fd17188400b58096960009b59b10b090b56b56b56b560b0b00b4b5b5b,0x40b0e0400b0e040b6fd17d67fd17afd098faefd17bf32c11e2b8f42f42b81c1f321c1e01b6767f01fd618176b67fd17a0b0b00d60d6f0edcdcf0e6fd17f6fd17,0xed6b0d6b0b0f0e0b0b00b0f55d6e5f0ef0edcf0ef0edc30030d6f0eb7b7f0e6bbbbfd368d6d60d60f0e0fc30e1d600d6e0f0ef0e0dcf0e00660fd4578fd1860c,0xb8008fd45cfd1900b480fd01307f070cb580fd45efd19407fd18340334fd4600060e1f61bb0e189d79ddfd4c338f4f09fd1840fd1856b8655b7b75606f2205b8,0xb853003f3b11fd4d7005060f22008000fa305005b885811fd4d80030035060800808050e1f2711f0d1fd4fecbfd18afd1875bcbc5f2711fd50cf0dbcbefd267f,0x7ebec7c7bce1fd188fd3b1fd189f54f0dc7c7bcfd18bfd183]) qt_cfg qt_l5 qt_n5 rfl (by decide +kernel)
def qt_d6_1:L2:=[[yo,yB,y1,yF,y2,y4,y3],[yo,yB,y1,y0,yk,y4,y3],[yo,yB,y1,y0,y2,y4,yc],[yo,yO,y1,y9,y0,y2,y3],[yo,yO,y1,y0,y2,y4,y3],[yo,y2S,y1,y9,y0,y2],[yo,y0v,y1,y7,y0,y2,y4],[yo,y5n,y1,y0,y2,y4,y3],[yo,yg,y1,y9,y0,y2,y3],[yo,yg,y1,ye,y0,y2,y4],[yo,yf,y1,y7,y0,y4,y3],[yo,yf,y1,y9,y0,y2,y3],[yo,yf,y1,ye,y0,y2,y4],[yo,yf,y1,y0,yk,y4,y3],[yo,y1,y7,y9,y0,y2,y3],[yo,y1,y7,ye,y0,y2,y4],[yo,y1,y7,yF,y2,y4,y3],[yo,y1,y7,y0,y2,y4,y07],[yo,y1,y7,y0,y2,y4,yc],[yo,y1,y7,y3v,y2,y4,y3],[yo,y1,y3B,y0,y2,y4,y3],[yo,y1,y9,y2I,y0,y2,y3],[yo,y1,y9,ye,y0,y2],[yo,y1,y9,yF,y0,y2,y3],[yo,y1,y9,y0,y2,y3],[yo,y1,y9,y0,y2,y0l],[yo,y1,y9,y0,y2,yc],[yo,y1,yQ,y0,y2,y4],[yo,y1,0xcc00fc00cc00fc00,y0,y2,y3],[yo,y1,ye,yF,y0,y2,y4],[yo,y1,yy,y0,y2,y4],[yo,y1,y0,y4V,y2,y4],[yo,y1,y0,y2F,y2,y3],[yo,y1,y0,y4Q,y2,y3],[yo,y1,y0,yk,y2,yc],[yo,y7,y0,yC,y2,y4,y3],[yo,y9,y0,y01,y2,y3],[0xfcf00000fcf0,y1,y9,y0,y2,y3],[ys,yh,yE,y0,y2,y4,y3],[ys,yh,y1,y7,y0,y4,y3],[ys,yh,y1,ye,y0,y2,y4],[ys,yi,yf,y1,y0,y4,y3],[ys,yi,y1,ye,y0,y2,y4],[ys,ya,y1,y0,y2,y4,y3],[ys,ya,y7,y0,y2,y4,y3],[ys,ya,y0,y2,y4,y3],[ys,y0L,y1,y0,y2,y4,y3],[ys,y1V,y1,y0,y2,y4,y3],[ys,y0h,y1,y0,y2,y4,y3],[ys,yg,yf,y0,y2,y4,y3],[ys,yg,y1,ye,y0,y2,y4],[ys,y1B,y1,y0,y2,y4,y3],[ys,yf,y1,y7,y0,y4,y3],[ys,yf,y1,ye,y0,y2,y4],[ys,y0p,y1,y0,y2,y4,y3],[ys,y0y,y1,y0,y2,y4,y3],[ys,y0y,y0,y2,y4,y3],[ys,y1,y7,ye,y0,y2,y4],[ys,y1,y1R,y0,y2,y4,y3],[ys,y1,yz,y0,y2,y3],[ys,y1,y0,y29,y2,y4,y3],[ys,y1,y0,yn,y2,y3],[ys,y7,y0,yC,y2,y4,y3],[y31,y1,y7,y0,y2,y4,y3],[y2q,y8,y1,y0,y2,y4],[y2q,y1,y0,yw,y2,y4],[y2q,y1,y0,0xf0f00030f0f00030,y2,y4],[y2q,y1,y0,y2,0xf0f0fffcf0f0fffc,y4],[y30,y1,y9,y0,y2,y3],[y30,y1,ye,y0,y2,y4],[y1Y,y1,y7,y0,y2,y4,y3],[y09,yh,y1,y0,y2,y4,y3],[y09,yi,y1,y0,y2,y4,y3],[y09,yg,y1,y0,y2,y4,y3],[y09,yf,y1,y0,y2,y4,y3],[y09,y1,y7,y0,y2,y4,y3],[y09,y1,y0,y2,yc],[y0w,yE,y1,y0,y2,y4,y3],[y0w,yB,y1,y0,y2,y4,y3],[y0w,yg,y1,y0,y2,y4,y3],[y0w,yf,y1,y0,y2,y4,y3],[y0w,y1,y7,y0,y2,y4,y3],[y0w,y1,y0,y2,yc],[y1d,y1,y0,y2,yc],[0x808888808088888,yH,y1,y0,y2,y4,y3],[y5N,y1,y0,y2,y4],[yh,yH,y1,y0,y4,y3],[yh,yE,y0,yk,y4,y3],[yh,yE,y0,y2,yb,y4,y3],[yh,yE,y0,y2,y4,y3,yc],[yh,y0z,y1,ye,y0,y2,y4],[yh,yX,y1,y7,y0,y4,y3],[yh,y1,yJ,y7,y0,y4,y3],[yh,y1,y7,y0,yb,y4,y3],[yh,y1,y7,y0,y4,yM,y3],[yh,y1,y7,y0,y4,y3,yc],[yh,y1,y9,y0,yw,y3],[yh,y1,y9,y0,y2,y3,y0l],[yh,y1,y9,y0,y2,y3,yc],[yh,y1,yQ,y0,y2,y4,y3],[yh,y1,yy,y0,y2,y4,y3],[yh,y1,y0,yk,y3,yc],[yh,y1,y0,yN,y4,y3],[yh,y1,y0,yn,y4,y3],[yh,y1,y0,y0F,y4,y3],[yh,y1,y0,y2,yb,yc],[y5M,y1,y0,yj,y2,y4,y3],[y5L,y1,y0,y1O,y2,y4,y3],[y0U,y1,y0,y2,y4],[y0U,y1,y0,y2,y4,y3],[y2V,y1,y0,y2,y4,y3],[y5F,y1,yQ,y0,y2,y4,y3],[y5E,y1,y0,y2,y4],[yi,y0c,ye,y0,y2,y4],[yi,yl,y1,ye,y0,y4],[yi,yl,y1,y0,y4,y3],[yi,y0z,y1,ye,y0,y2,y4],[yi,yf,y1,y0,yb,y4,y3],[yi,yf,y1,y0,y4,y3,yc],[yi,y1,y9,y0,y2,y3,y0l],[yi,y1,y9,y0,y2,y3,yc],[yi,y1,yQ,y0,y2,y4,y3],[yi,y1,yy,y0,y2,y4,y3],[yi,y1,y0,yn,y4,y3],[yi,y1,y0,y2,yb,yc],[yi,y1,y0,y2,y4,yG,y3],[yi,y1,y0,y2,y4,y0V,y3],[yi,y9,y0,y01,y2,y3],[y1X,y1,y0,y2,y4,y3],[y0N,y1,y0,y1O,y2,y4,y3],[y0N,y1,y0,y2,y4,y3],[yH,yB,y1,y2,y4,y3],[yH,yg,y1,y0,y2,y4,y3],[yH,yf,y1,y0,y2,y4,y3],[yH,yf,y1,y0,y4,y3],[yH,0xa2a22222a2a22222,y1,y0,y2,y4,y3],[yH,y1,y7,y0,y2,y4,y3],[yH,y1,y7,y2,y4,y3],[yH,y1,y9,y0,y2,y3],[yH,y1,y0,yj,y2,y4,y3],[yH,y1,y0,y2,y4,y4u,y3],[yH,y1,y0,y2,y4,yc],[y2U,y1,y0,y2,y4,y3],[yv,yf,y1,ye,y0,y4],[0xf003f000f003f00,y1,y0,y3p,y2,y4,y3],[y42,y1,y0,yj,y2,y4,y3],[y1W,y1,y0,y2,y4],[y1W,y1,y0,y2,y4,y3],[0xf0cffcc0f0cffcc,y1,y0,y2,y4,y3],[y5u,yl,y1,ye,y0,y2,y4],[y5u,yl,y1,y0,y2,y4,y3],[yE,y1,yy,y2,y4,y3],[yE,y1,y0,yk,y2,y3,yc],[yE,y1,y0,yN,y2,y4,y3],[yE,y1,y0,y0F,y2,y4,y3],[yE,y1,y0,y2,yb,yc],[yE,y0,y2,y4,y17,y3],[yE,y0,y2,y4,y16,y3],[yE,y0,y2,y4,y1s],[0x222222aa222222aa,y0,y2,y4,y3],[y11,y04,y0,y2,y4,y3],[y11,y0,y2,y4,y3],[0x2222a2a22222a2a2,y1,yF,y0,y2,y4,y3],[0x2222aa222222aa22,y1,y0t,y0,y2,y4,y3],[y0c,y7,ye,y0,y2,y4],[y0c,y7,y0,y2,y4,y3],[y0c,y9,ye,y0,y2],[y0c,y9,y0,y2,y3],[y0c,ye,y0,y2,y4,yA],[0x2222f2f22222f2f2,y1,y0,y2,y4,y3],[0x2222ff222222ff22,y1,y0,y2,y4,y3],[ya,yX,y1,y0,y2,y4,y3],[ya,yX,y7,y0,y2,y4,y3],[ya,yX,y0,y2,y4,y3],[ya,y1,yJ,y0,y2,y4,y3],[ya,y1,y0,y2,yb,y4,y3],[ya,y1,y0,y2,y4,yM,y3],[ya,y1,y0,y2,y4,y3,yc],[ya,yJ,y7,y0,y2,y4,y3],[ya,yJ,y0,y2,y4,y3],[ya,y7,y9,y0,y2,y4,y3],[ya,y7,y9,y0,y2,y3],[ya,y7,y0,y0f,y2,y4,y3],[ya,y7,y0,y0f,y2,y3],[ya,y7,y0,yk,y2,y4,y3],[ya,y7,y0,y2,yb,y4,y3],[ya,y7,y0,y2,y4,y02,y3],[ya,y7,y0,y2,y4,yM,y3],[ya,y7,y0,y2,y4,y3],[ya,y7,y0,y2,y4,y3,yc],[ya,y7,y0,y2,y4,yP],[ya,y9,y0,y2,y4,y3],[ya,y9,y0,y2,y3],[ya,y0,y0f,y2,y4,y3],[ya,y0,y0f,y2,y3],[ya,y0,yk,y2,y4,y3],[ya,y0,y2,yb,y4,y3],[ya,y0,y2,y4,y02,y3],[ya,y0,y2,y4,yM,y3],[ya,y0,y2,y4,y3],[ya,y0,y2,y4,y3,yc],[ya,y0,y2,y4,yP],[y3U,y7,y0,y2,y4,y3],[0x3000303030003030,y1,y0,yN,y2,y4,y3],[yB,y1,yz,y2,y4,y3],[yB,y1,y0,yk,y2,y3,yc],[yB,y1,y0,yN,y2,y4,y3],[yB,y1,y0,yN,y4,y3],[yB,y1,y0,y0F,y2,y4,y3],[yB,y1,y0,y2,yb,yc],[yB,y1,y0,y2,y4,y1K,y3],[yB,y1,y0,y2,y4,y2w,y3],[y2l,y1,y0,y2,y4,y3],[y0M,y1,y0t,y0,y2,y4,y3],[y0M,y1,y0,y2,y4,y3],[yl,yg,y1,ye,y0,y2,y4],[yl,yg,y1,y0,y2,y4,y3],[yl,y5h,y1,ye,y0,y2,y4],[yl,y5h,y1,y0,y2,y4,y3],[yl,yf,y1,ye,y0,y2,y4],[yl,yf,y1,y0,y2,y4,y3],[yl,y1,y7,ye,y0,y2,y4],[yl,y1,y7,ye,y0,y4],[yl,y1,y7,y0,y2,y4,y3],[yl,y1,y7,y0,y4,y3],[yl,y1,y9,ye,y0,y2],[yl,y1,y9,y0,y2,y3],[yl,y1,ye,yF,y0,y2,y4],[yl,y1,ye,y0,y2,y4,y24],[yl,y1,yF,y0,y2,y4,y3],[yl,y1,y0,y2,y4,y24,y3],[yl,y1,y0,y2,y4,y0V],[yl,y1,y0,y2,y4,yc],[yl,y0,y08,y2,y4],[y3R,y1,y0,y2,y4,y3],[y5s,y1,y04,y0,y2,y4,y3],[0x3300f3003300f300,y1,yF,y0,y2,y4,y3],[0x3300f3f03300f3f0,y1,y0,y2,y4,y3],[y0z,yg,y1,ye,y0,y2,y4],[y0z,yf,y1,ye,y0,y2,y4],[y0z,y1,y7,ye,y0,y2,y4],[y3P,y1,ye,y0,y2,y4],[y3P,y1,y0,y2,y4,y3],[yX,y0h,y1,y0,y2,y4,y3],[yX,yf,y1,y7,y0,y4,y3],[yX,y1,y7,ye,y0,y2,y4],[yX,y1,y0,y2,y4,y3,y07],[yX,y7,y0,yC,y2,y4,y3],[y2R,y1,y7,y0,y2,y4,y3],[0x4040c0c04040c0c0,y1,y7,y0,y2,y4,y3],[y0L,y1,y0,y2,yb,y4,y3],[y0L,y1,y0,y2,y4,y3,yc],[y3O,y1,y9,y0,y2,y3],[y1V,y1,y0,y2,yb,y4,y3],[y1V,y1,y0,y2,y4,y3,yc],[y0h,y1,yJ,y0,y2,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l6_1:LN true qt_T 6 qt_d6_1:=lSF (nl:=700) (nx:=qt_x5) (dH qt_P 4737 89 [0x992bd90fd53dd08fd184fd18c09fd53ed5b48090fd18c0330fd5553060fd18ffd18d03300fd55a3090fd18efd191033f30fd5690060e1f61bb0e14f02ca0fd57,0x69fd1937fd187919b31fd582f4f0906c1652fd2d560fd192c9c1b1c9cb0cbfd192bfbf117fd59bcbc6f016b7b70b75ce60f07c90c80c8c97f070cb0c277b8cbf,0x28f22f2162202fd3016fd18860ca2202f027fd189f01b10b4992bd099cafd5c026fd18a090fd5c1baba6fd18b089092f02903309006306bb01f17f1710e1fd19,0x60c622c60e160fd07e00fd192c6000406bb0266f2a0bb66b7b763003622c600bb000600f4f00060bb00360336fd31b003bb0330060080fd18d00060bb0036033,0x6fd31c003bb0330060080fd18e00060bb00444fd315444fd32dfd32e0e1cbcb00bdbdf61869f6184846e13003622c60060600f4f00060600fd5ee2b1cbbd90b1,0xb1fd5ed000b1000cb0cb00b2b209bd0e440404b1fd5ee00200cbcbb1bdfd1964bd0885b8b85c622c6300300bb000f2200f4f0c6000bb006b7b76622c63003,0x6000600f4f060006004fd5ef3b9033003bd033f21f21f2200fd185d8fd18c0408000bd00b6767c1fd615bc6730036d6d6fd3646b7b7600bb00f4f060fd18f0,0x6e100bb006b7b763003622fd3190033300bb00060080c400060bb00fd1dfc7c7fd486be8f0cfd04afd1d2fd4896b80fa50bdbdfd48ffd1a6040d4fd20b5f08,0x5b80fd20c0bd403fd27d35bebfbf58390befd248befd4f96befd388befd228be5be1befd50bbec7c7fd517bee0f76fd19fbefd19efd19dbefd3b2fd19cfa4bef,0xd43fbee0f0d313f071fd583353c15fd5863fd2cf35bec155fd58ed3fd04e0c10c9b2f183c1355fd594bf1fd2e2fd5976d3b80faa0c9c8c9c9fd59fce3f0735f0,0x853c1355c1c155fd5a85c1c15d322d3f0ff0fbdb4bdfabf0ffd5aaf15f15fabcfd3e3f0ff0ff15fabfabf150fd30f0fd5b77fd19c04313fd5ccbe3809f09f09c,0x5e0fd5d2c5e0fd5e9fd5eabbbbc548ba3300fd1a2fd1a0fd1a44bf5353fd5fabe38f0644fd5eb4f0af0a444f0a4e1fd1a1fd19733fd1a3fd199fd1a548ba04fd,0x19a00886fd3616fd60fbeb8c3b6ba306fd1a9fd1ab89fd1aab1000b1fd06c006b20011022f1a090004000b0b2b2047700b10bdbd000610b2b202da204090e1b2,0xb1b1dab1fd06c9fd06c9b14b11616b2b202da2da4990b3b30b5bd9b19fd06cb1fd06cb2b21fd06c1616b2b2f1a202f1a499fd06c0b0b34b3406b7b763003622f,0xd3190330bb00060080c40006bb0c9c8c8c9b10b122f020e560b20009bd0e1404bf13fd302fd309fd1aefd1acfd1adbdfd1e18bda5bdfd1d6d2b68380f007fd1a,0xfbd3ba3bdfd1eb22dbc5ddfd1b05aa3a522f137fd1b25f07855a5fd2e6d2b6d17fd1b3ba3bd3b4fd309227fd1b1bacafd1b4877433384484fd34504088400fd1,0xb27d97fd1b37fd1af70780fd1b4d9fd1b0d90fd1b50fd1b68840008802fd22582a58380fd1b723ba32fd2808380f14f865c185fd1ba5aa3a57fd1bbba3232fd3,0x27f8cfd1bc877484484fd330333008800fd1ba7fd1b77fd1bb7f1670780fd1bcf16f16f860fd1bd884000880e8fd3120e2fd341333b26b26b26b26007000fd1,0xc0fd1c1fd1befd1bf0e1b1000b1000a7f3a0751cd71e1000b4b5b5b40fd1c3fd38001e501101e101e100b5b40b2b6b47b4e277aacd77b8b87bdb477cd77cdcd7,0x77b47fd1c77c2e2c3c28fd2158c2e0b8b8c2e9c7c777fd1c9fd04abe8c7887c7fd1ccf768f0cf0cc7f771fd1c9fd485fd1cbc7fd1cc0fd2b8bd0fd2b10fd2af0,0xbdfd48ad4fd1d1fd48bb8f1eb8fd300bf1bfc2f0ab8777fd1d0b3b86d47d4d4fd1d0cdcecdd4fd337d4d466cd6fd3216d4e0cdcdb7b7cdd4d4cdb8b8d4e0cdd4,0xcdbbbbfd33836006bb0d4f00d4d4bbfd33a36006bb0d47d4d4bbbdfd33bbdfd3104040a5facbdb7b6c3770fd33cbd040b10a5f77d4bdb7c8c3b2d4d4fd1d4d8c,0xeb3b3f21d4c3d4c3fd1c9b8b8d4fd483d4f21d4c3b877b87d4d4b8b8f2d7f05f05b3b3c3b34b3f2d0f2d7007fd1caaafacfd482fd1d3c37f9ab8bd7e1c2f06c2,0xc2deb3c2b34b3c2c2848c2f06c2c2aaf06e0bff00c2f06c2c2b8c2f0abd77c3fd197d8b266c3b34b3d4b29b19d4b2fd1cbaad4fd1c5d4c3d4b2b8bd7bdf167f1,0x6d9d9fd311663f167477330b29b19f16007fd1ccf16667fd1d0f167fd1affd1d4b2777f167b2b27b2a9b2b1d05b2cd1a3b243b105b2fd1d81e60b2b5b5b4fd1c,0x4fd1defd381fd1da1ef60b4b5b4b55aa50220b6aad03b3b3310121221001e9b4b5b2b5f87b2b2fd4545aa5fd1c222fd5cc3aa33f0fdfdfbdf0030b299f0f00b2,0xfd1dff0fb2f00fd3b6fa5b2f00b8f00f0fb8b2b2f00b2caca40bdfd1e2bbb5fd3b7ddb577b5000b4b5b5b40b0b00b57b57b5fd1e37b5b470b0b00b4b5b5b40b0,0xe0fd3c300b0b00c9e10ddc90c91c9d70fd21fc90c9bdc9c9dd1c9ddc9c91c911dad7bd0bd0f02ca00c9c9bdbdfbb2c62fd0a3ddfd1e8ddfd0a3ddc6fd1e6ddc6,0xc6dad7f02ca00bd0bd05522bdddfd0a3fd0a3c6c6ddc6fd1e7dd0fd2c1bd0fd2b0057f085fd1e9ce75cef085fd1e9436006bb0fd4a2c5436006bb0fd4a3c5bd0,0xca40bdfd4a122fd3badd0b1bd040b10f085bdfd1e422cffd3bbf84fb3c2c2f0accf0bfd348f0ab3f0ab38855fa1fa122cce2f0afd1edfd199f1666fd2eaf16b,0xad9d73f16c54c5c5330990fd1e9f16f16d9d9f16c5fd1b0fb3f35c5f16c5fd1bebd00fd34c802b300b3bd080dd23bbc5dfbbbb33bbd6bbb7b7f08d6d606bb0c5,0xd655bbbbc5bbfd4a4bbd6e2f08bb5aa500922b130030e1fd1f0fd1c5fd1f1fd1ef0fd3be0fa62f313fd1f6fd1f2fd1f35aa5fd1f6ba3f3122c5333c5bd30990f,0xd1f5fd1c6fd1f7f31f31fd1f4c5fd3c4fd1f8f41c5c5d7da22d0b4dacadada0b4d000f3ad0b4fd440b5d0fd1fcd05aa0a52f3a0cdfd3c57b6c1f0855a5b2b6f3,0x20b4f32fd1fd77cdf08cda7a77b8b875cd7b47cd7cd77cd77fd09477cdcd777cd7fd1fe7a571da0cdfd0947b6202da27fd1fbfd2080b4dafd200fd3c6cab402a,0x20b422fd201b5b4fd20afd1fafd1fdb4f32cadad00fd202ca0b5b5fd203ca5b7b75300300622da002da22000daf24cdcdf3a00da0e1fd200da000da0f03029b4,0xd0b10d0fd201d0b400b3380fd2090da009b13fd20903300f260fd1fefd1c770fd203fd1fc0fd3c7000f2600fd441b50005aa5c533ba32233c5bd30990fd20bf0,0xff31f31c5fd3c8fd20cfcec5c5c9e0c8e0c9e177c9f1ec9cebdbdcec9b3c9cec9c9f1ecec9ceb5cef1eb3b1ca34b2fd596b38b1b1d03444fd456b5b8b8b5b0e0,0x4b5b5b40b0b00b5b8b5b8b5fd20eb5b5b4b50b0b00b4b5b5b40b0e0fd3ca00b0e105aa50330b6bdbdd030030342b022033fd20fb40b8b500404b00e1b540e,0x25aa50330922b130030024220cdcd4004044000c8faa7c8c97c8a7faa0c857c9c8cfb266cfb34b3cfb29b19cfab2afc7ab2f7788f0cf0ccff24cfb2fc7c3fc7b,0x2c3b2fd214b2b2fd34934040fd1c9f33fc772fd34a2fd33ef05f054040a5fd1ca2fd34b2040b10a5fd1cbd9766d9f16d9fd33f3d97477330b29b19d900d96677,0xfd1cc777f0c7d9d9b2fd214b2b27fd1b77b2b3b31bc1e9bc8c7c75577aadfdf1bc5151eabc8fd215c78c788aa8ac7c78e1f0cf0ccbe051c7c75bc51151151151,0x11c7c71eabcc78c7bcfd4d1cbf0cc7bc8f0cf0c851515e10010e2100015510e110e210eab2b2abce1c7c71c7c71fd21788fd216fd21911f0cfb5f0c1c7c7fd21,0x8fd3cefd219f0cfd10ff0cfccbcbcc71515c7c755115115115111c7c71eabcc78c7bcc7f0cc78f0cf0c8ab1dd5cbcbc9b2a43b305b21c9f78b2c91fd6127c91e,0x1fd098110caca0c9c91d00fd220fd38b0ca1caca1c9c911151f01751e4551d008800f0cf0c01551e20e4f12011f121e40e310e310e11e10e35f12515e100f120,0xe210e515510e110e2c90c9e10b50e2fd3d1fd21dc9c9100c90e1c9cbaacbb6aacb02203b3b3325bd9c622cbe0f0ccbc6e0b255b2fd4575aa53aa3fd211bdbdfd,0x5fa3d3222fd05132b399d322f0cf0cd3e0b2f78fd442b2b3b3b23bf5ab8fd2bd3fd2bc0bebfbf5fd236fd4f0f1ef1eb8f79fd247fd4faf1ebefd38cbef045bff,0x1ef1efd231befd230fd22fc71bebcbec7c71bee1fd525f7abebef0dfd4fbf1ef1ebefd3d4fd22ef70befd443debffd2f73fd2f50bebf5bfc2c2bfbf38538380b,0xebf5bffd235b3ba3a5bf8fd5fc5bf5bfb339009905bf5bffd235fd35bbffd393fd4b6fd4e6c2fd23bbefd258bec3c2c2fd23abefd239fd238befd4b7befd4e8b,0xee0fd527bef0dc2c2befd3d6fd237fd1195befd23cbeb7fd35f1bebcfd393c7befd24bfd38ebebcfd4e6fd3d7f19f19b71fd358fd3601e3befd249fd38ebe551,0x1fd4f3fd24cf40fd4eafd3d71fd241fd4e5155111bffd35abef04fd393bfbefd253fd391bebcfd4cfbfe01fd35a1e155befd252fd391bf11fd4f4fd254f8dfd4,0xeb11155111bcfd4ceb8be1fd393bec2fd259be1fd4b67befd26afd1acbefd246de1fd35afd23afd530fd394fd231bebffd393f04fd243bcb3fd23bfd395bebfb,0xfa1e3c7c711bef79fd393bef0dfd528f27f0d1c7c71e26fd23cfd396fd4f8f67fd240fd273f47fd233fd2461f2bb61e3bc111fd6165511fd239fd26dfd397fd2,0x30fd4f6f2bf8efd4ee1551e2fd500bcc71bec35be1bebe15be11be1bec7c7fd4e8bee0fd52abef0d1be1befd3dbbe11be5fd445bebefd24ebefd458be11fd367,0xfd36b51be15f19515f19555115111fd3db1be5befd4e7befd24dbefd4e91551e4fd24a5fd18851bebe1befd3695be11be11bfbe11be11bec7c7bcbee0fd52bbe,0xf0dbe5bcbebefd256befd4595bf5111fd3695bf55511511be1e1bf1551e4be5bfbcbefd255befd4e2bc5bc5bebc5bec2c2bcbebcbcbe1fd4b7bec2c2befd3ddf,0xd506f65bebcc7c7befd52cbef0dc7bebec7fd25abebefd2685befd51ebefd262f0dbe1fd1b1bebefd3e1f0df9fbec7f8cc7bee0f0dbef0dfd263bebede11bc5b,0xe51befd369bebe1e4bf1e1bc5bc5bcfd25cfd25dc7bcc7bcbc55fd51efd531fd19ffd45af0dfd272fd1a7f0dfd530fd253bebf5f04fd26dfd510fd24bfd3e5bc,0x1c7befd508fd128fd259fd4461c71c7fd393fd395f0dfd273fd1a9f0dc7bf515c7c75be115be15115111c7c71be1e1be1e3bec7bcc7bcc7bcc7bef76bef0dfd5,0x31fd256fd275fd5125fd2725fd257fd24efd3e6fd50afd12afd2511f511fd25afd447fd516fd18bfd261c7f7ec7bef0dfd263bef0de0bebe51b651151555bc51,0x151e1fd6251551eabc5bc5bcfd51a5bc5bcfd264fd276faffd46451bfa51e4551d00fd27bfd39900caca01551e2caca40402fd4aef0bfd334f0bc4f0bb34b3f0,0xbe0f07f0722f0bbbe0fd281c4fd282fd1a0434040fd4b8d0fd18c202ca40402fd4b0f05f05fd2d8f05d7d0000f05f05b3b3f050f05d00f05e0fd4aff05f05d0f,0x5d0d02b12040b102fd1efd8d966fd2d9d9d7d9ba3d9d04d0d0330d99b19d900d9e0f16d0d9e0d0f86d0fd1bfb30202fd33d80d0b302b320805aa5922b1003fd,0x541000332fd28500022fd284fd1e40fd3ea0fd12e0e1bd43b10fd286fd49efd3f1fd288f5bd5fd12f5aa53223fd286ba3fd28b222d532fd28a99fd28922fd287,0xfd1e5d5fd3f1fd288fd130d5d5c9c1c1c9c9c8c80c8fd28db6c1c1cb5a2fd0130c8c9c87c80c8a5c87c9f020c80c80c8c97faa0c8c8aa0a57c9faa0c8ca202f0,0x2c8fd22bfd2a4f020f02cac6f021102220f02cac622fd290fd2a2fd229f4dcafd2a5caf4d0fd292ca0f02dd00cac6fd293cac6c6b6202f022c8fd22cfd29f0c6,0xf02f02ca1102a20c622fd291f02cafd2a3fd22af4df4df02dd000fd294ca0c6c6cac6fd295ca1f17f1710e1f2a0c622c60e1f170fd2a600fd28dc6000c6000c6,0xf2a00c6c65b7b753003622c6002f2a0002200f1700c60e1c6c60c60f2a00bd2b1c6fd2a7bdfd1310ddfd2900b30fd2a8fd2a0bd0e129c6bddd0dd0bdfd291fd,0x1310b330e1fd2a1bd084000fd2a00e1bd000c80fd293fd1e60fd3f50f36000fd44900bd0e19b1003fd2a10330bd000c80fd295fd1e70fd3f60f36000fd44a00b,0xd0e1f92b6f1ff1ffd2a7cbc8e30e1fd2a8fd3830c8f1fc8f1ffd2a4fd2a5f1fbdfd1e8f1f0fd2a6f1ffd3f9fd3f80c8e30c8c8000bdfd44b005aa53223d533ba,0x3d3222d532fd2a999d322d5d3e0d5fd44cd5e0fd022b3b1cab8fd2163404b3b1dd34045aa5b622cb033030033400033f220040440e1b30c9b22f180faa0c9c8c,0x9c9fd599ce0fd5e40fd5b77fd22d0fd39bc9c8c8c9bd0b122f020e5b30fd2b70004bd0e1fd40000f0205aa5922b1033030032bd00022b3004040040bd000b3fd,0x2cefd588bebf1fd2e1fd59ab8f59f1eb8b3fd30ecafd0a5fd22e0fd39d9ca393ca3fd466b3fd35efd610beb8fd3a19cabafd2c2fd2330fd3a20fc2bf1051b613,0x183fd2c80990fd2c86b7b763003622500b700b7006660e1f4f06003583fd2cb0990fd2cbbe3bfdeafd2f83bf5]) qt_cfg qt_l5 qt_n5 rfl (by decide +kernel)
def qt_d6_2:L2:=[[y0h,y1,y0,y2,yb,y4,y3],[y0h,y1,y0,y2,y4,yM,y3],[y0h,y1,y0,y2,y4,y3,yc],[0x8800888888008888,y1,yQ,y0,y2,y4,y3],[0x8808880888088808,y1,yz,y0,y2,y4,y3],[yg,yf,y0,yk,y4,y3],[yg,yf,y0,y2,yb,y4,y3],[yg,yf,y0,y2,y4,y3,yc],[yg,y1,y9,ye,y2],[yg,y1,y9,ye,y2,y4],[yg,y1,y9,y0,yw,y2,y3],[yg,y1,y9,y0,y2,y3,y0l],[yg,y1,y9,y0,y2,y3,yc],[yg,y1,yQ,y0,y2,y4,y3],[yg,y1,yz,y0,y2,y4,y3],[yg,y1,yy,y0,y2,y4,y3],[yg,y1,yy,y2,y4,y3],[yg,y1,y0,yk,y2,y3,yc],[yg,y1,y0,yN,y2,y4,y3],[yg,y1,y0,yn,y2,y4,y3],[yg,y1,y0,y0F,y2,y4,y3],[yg,y1,y0,y2,yb,yc],[y1B,y1,y0,y2,yb,y4,y3],[y1B,y1,y0,y2,y4,y3,yc],[0xa000a0a0a000a0a0,y1,y0,yN,y2,y4,y3],[0xa020a020a020a020,y1,y0,yn,y2,y4,y3],[yf,y1,yJ,y7,y0,y4,y3],[yf,y1,y7,y0,yk,y4,y3],[yf,y1,y7,y0,yb,y4,y3],[yf,y1,y7,y0,y4,yM,y3],[yf,y1,y7,y0,y4,y3,yc],[yf,y1,y0n,y0,y4,y3],[yf,y1,y9,y0,yw,y2,y3],[yf,y1,y9,y0,yw,y3],[yf,y1,y9,y0,y2,y3,y0l],[yf,y1,y9,y0,y2,y3,yc],[yf,y1,yQ,y0,y2,y4,y3],[yf,y1,yz,y0,y2,y4,y3],[yf,y1,yy,y0,y2,y4,y3],[yf,y1,y0,yk,y2,y3,yc],[yf,y1,y0,yk,y3,yc],[yf,y1,y0,yN,y2,y4,y3],[yf,y1,y0,yN,y4,y3],[yf,y1,y0,y0O,y3],[yf,y1,y0,yn,y2,y4,y3],[yf,y1,y0,yn,y4,y3],[yf,y1,y0,y0F,y2,y4,y3],[yf,y1,y0,y0F,y4,y3],[yf,y1,y0,y2,yb,yc],[yf,y0,y2,y4,y17,y3],[yf,y0,y2,y4,y2x,y3],[y0q,y9,y0,y2,y3],[y0p,y1,y0,y2,yb,y4,y3],[y0p,y1,y0,y2,y4,y3,yc],[y0y,y1,y0,y2,yb,y4,y3],[y0y,y1,y0,y2,y4,y3,yc],[y0y,y0,y2,yb,y4,y3],[y0y,y0,y2,y4,y3,yc],[yV,y1,yF,y0,y2,y4,y3],[yV,y1,y0,yj,y2,y4,y3],[y1T,y7,y0,y2,y4,y3],[y1T,y0,y2,y4,y3],[y1,yJ,y7,ye,y0,y2,y4],[y1,yJ,y7,y0,y2,yM,y3],[y1,yJ,y7,y0,y2,y3,yc],[y1,yJ,y0,y2,y4,y3,y07],[y1,yJ,y0,y2,yM,y3],[y1,y0o,y7,y0,y2,y4,y3],[y1,y0o,yQ,y0,y2,y4,y3],[y1,y0o,y0,yN,y2,y4,y3],[y1,y0o,y0,y2,y4,y3],[y1,y2e,y0n,y0,y2,y3],[y1,y2d,y9,y0,y2,y3],[y1,y0K,y7,y0,y2,y3],[y1,0xc040c040c040c040,y7,y0,y2,y4,y3],[y1,y3C,y7,y0,y2,y4,y3],[y1,y7,0xc0c0eaeac0c0eaea,y0,y2,y4,y3],[y1,y7,y1o,y0,y2,y4,y3],[y1,y7,y9,y0u,y0,y2,y3],[y1,y7,y9,y0,yw,y2,y3],[y1,y7,y9,y0,y2,yM,y3],[y1,y7,y9,y0,y2,y3,y07],[y1,y7,y9,y0,y2,y3,y0l],[y1,y7,y9,y0,y2,y3,yc],[y1,y7,y9,y0,y0X,y3],[y1,y7,yQ,y0,y2,y4,y3],[y1,y7,yz,y0,y2,y4,y3],[y1,y7,yz,y2,y4,y3],[y1,y7,yy,y0,y2,y4,y3],[y1,y7,y0,y0f,y2,y3],[y1,y7,y0,0xeac0eac0eac0eac0,y2,y4,y3],[y1,y7,y0,yk,y2,yM,y3],[y1,y7,y0,yk,y2,y3,yc],[y1,y7,y0,yN,y2,y4,y3],[y1,y7,y0,yn,y2,y4,y3],[y1,y7,y0,yn,y4,y3],[y1,y7,y0,y0F,y2,y4,y3],[y1,y7,y0,y2,yb,yc],[y1,y7,y0,y2,y4,y17,y3],[y1,y7,y0,y2,y4,y3l,y3],[y1,y7,y0,y2,y4,yG,y3],[y1,y7,y0,y2,y4,y1K,y3],[y1,y7,y0,y2,y4,y02,y3],[y1,y7,y0,y2,y4,y14,y3],[y1,y7,y0,y2,y4,y4s,y3],[y1,y7,y0,y2,y4,y4o,y3],[y1,y7,y0,y2,y4,y3h,y3],[y1,y7,y0,y2,y4,y4n,y3],[y1,y7,y0,y2,y4,yM,y3],[y1,y7,y0,y2,y4,y0V,y3],[y1,y7,y0,y2,y4,y2w,y3],[y1,y7,y0,y2,y4,y3,yc],[y1,y7,y0,y2,y4,y3,y37],[y1,y7,y0,y2,y4,yP],[y1,y7,y0,y2,y4,y0D],[y1,y0n,y9,y0,y2,y3],[y1,y0n,y0,y2,y4,0xffc0ffccffc0ffcc,y3],[y1,y57,y0,y2,y4,0xffc0fff0ffc0fff0,y3],[y1,y1o,y0,y2,y4,y3],[y1,y1R,y0,y2,yb,y4,y3],[y1,y1R,y0,y2,y4,y3,yc],[y1,y54,yF,y0,y2,y4,y3],[y1,y52,y04,y0,y2,y4,y3],[y1,y9,yQ,y0,y2,y3],[y1,y9,0xcc00eeaacc00eeaa,y0,y2,y3],[y1,y9,y2I,y0,y2,y3],[y1,y9,yz,y0,y2,y3],[y1,y9,y0u,y0,y2,y3],[y1,y9,ye,y0,y2,y0X],[y1,y9,ye,y0,y2,yA],[y1,y9,yF,y0,y2,y4,y3],[y1,y9,yF,y0,y2,y3],[y1,y9,y04,y0,y2,y4,y3],[y1,y9,y04,y0,y2,y3],[y1,y9,y0,y0P,y2,y3],[y1,y9,y0,0xeca0eca0eca0eca0,y2,y3],[y1,y9,y0,yN,y2,y3],[y1,y9,y0,yn,y2,y3],[y1,y9,y0,yj,y2,y4,y3],[y1,y9,y0,yj,y2,y3],[y1,y9,y0,y3q,y2,y4,y3],[y1,y9,y0,y3q,y2,y3],[y1,y9,y0,y2,y18],[y1,y9,y0,y2,y4,y1s],[y1,y9,y0,y2,y17,y3],[y1,y9,y0,y2,yG,y3],[y1,y9,y0,y2,y1K,y3],[y1,y9,y0,y2,y16,y3],[y1,y9,y0,y2,y1J,y3],[y1,y9,y0,y2,y4p,y3],[y1,y9,y0,y2,yM,y3],[y1,y9,y0,y2,y3,y13],[y1,y9,y0,y2,y3,y3a],[y1,y9,y0,y2,y3,y1s],[y1,y9,y0,y2,y3,0xffff0c0cffff0c0c],[y1,y9,y0,y2,y3,y4h],[y1,y9,y0,y2,y3,0xffffa0a0ffffa0a0],[y1,y9,y0,y2,y3,y07],[y1,y9,y0,y2,y1s],[y1,y51,y0,y2,y4,y3],[y1,y50,y0,y2,y4,y3],[y1,y2J,y0,y2,y4,y3],[y1,yQ,y0,y2,y4y,y4,y3],[y1,y2I,y0,y2,y4,y3],[y1,y3z,y0,y2,y4,y3],[y1,y3z,y0,y2,y16,y3],[y1,y3z,y0,y2,y3],[y1,y1w,y0,y2,y4,y3],[y1,y4Y,y0,y2,y3],[y1,yz,y0,yw,y2,y4,y3],[y1,yz,y0,y2,y4,y3],[y1,yz,y0,y2,y3,yc],[y1,y19,y0,yw,y2,y4,y3],[y1,0xcc80cc80cc80cc80,y0,y2,y4,y3],[y1,0xccc0fff0ccc0fff0,y0,y2,y4,y3],[y1,yy,y0,y2,yb],[y1,y2a,y0,y2,y4,y3],[y1,y0,y0P,y2,y4,y3],[y1,y0,y0P,y2,y3],[y1,y0,y3u,y2,y3],[y1,y0,y29,y2,yb,y4,y3],[y1,y0,y29,y2,y4,y3,yc],[y1,y0,y2C,yj,y2,y4,y3],[y1,y0,0xf000c000f000c000,y3p,y2,y4,y3],[y1,y0,yk,yj,y2,y4,y3],[y1,y0,yk,y3p,y2,y4,y3],[y1,y0,yk,y2,y4,y4j],[y1,y0,yk,y2,y4,y4i],[y1,y0,yk,y2,y17,y3],[y1,y0,yk,y2,y1K,y3],[y1,y0,yk,y2,y3k,y3],[y1,y0,yk,y2,y25,y3],[y1,y0,yk,y2,y2x,y3],[y1,y0,yk,y2,yM,y3],[y1,y0,yk,y2,y3,y13],[y1,y0,yk,y16,y3],[y1,y0,0xf000f030f000f030,y2,y4,y3],[y1,y0,y4N,y2,y4,y3],[y1,y0,y1v,y2,y4,y3],[y1,y0,yN,y2,y4A,y4,y3],[y1,y0,yN,y0x,y4,y3],[y1,y0,y1u,y2,y4,y3],[y1,y0,y0e,y2,y4,y3],[y1,y0,y0e,y2,y3k,y3],[y1,y0,y0s,y2,y4,y3],[y1,y0,yn,y2,y4,y3],[y1,y0,yn,y2,y25,y3],[y1,y0,yn,y2,y3,y13],[y1,y0,yn,y2,y3,yc],[y1,y0,0xf080f080f080f080,y2,y4,y3],[y1,y0,0xf0c0ffccf0c0ffcc,y2,y4,y3],[y1,y0,y10,y2,y4,y3],[y1,y0,y2,y4F,y4,y3],[y1,y0,y2,y4C,y4,y3],[y1,y0,y2,y0x,yb,yc],[y1,y0,y2,y4,yP],[yJ,y7,y0,yC,y2,y4,y3],[y7,y9,y0,yC,y2,y4,y3],[y7,y9,y0,yC,y2,y3],[y7,y9,y0,y01,y2,y3],[y7,y0,yC,yk,y2,y4,y3],[y7,y0,yC,y2,yb,y4,y3],[y7,y0,yC,y2,y4,yM,y3],[y7,y0,yC,y2,y4,y3,yc],[y9,ye,y0,y01,y2],[y9,y0,y01,y2,y3,yZ],[y0u,y0,y3r,y2,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l6_2:LN true qt_T 6 qt_d6_2:=lSF (nl:=700) (nx:=qt_x5) (dH qt_P 4939 84 [0xbe3853fd2cdf79b8f760990fd2cdab37551c37ab34c5df55c3c2b4b8b8c1fd04ec2c1c2c3fd2e9c2c2f28c2e0aac2e55577fd2d1fd04ef15c1575fd2d4cfb25f,0xd2d01fd2d1fd58dfd2d35fd2d4222f12e011f17f12e011f171e1f12f17f12f121f17f12f17f12f121f17f121f17f12f17f12f4ef18f18f4ef18fd08af18fd549,0xf4efd08af4efd28d22c8f12c8b3c8f121f121b31b311c8f121c8f1211f12f12f17f12f17f18b222f4ef18f4ef18f18fd08afd44ef180c150f3a0cdf4e0660f13,0xf18f18206607f18f1825a0aa5b72c375adea4c5a5b7c3fd5910a9aa5cfb72f18c3f18b2fd2d6cfb2ab1a9ab3b399ab2f18afd2d0b2f18f4ef18b2f18c3f18b2f,0x18b2fd2d7b2b240fd2d1f1875c15c1f2dfd2cafd2d23c15c1c2c24d55ac220c150fd2d3d9766fd2cdf16f16fd2cb3773099067d96fd2d477fd1b2fd2d6b2fd2d,0x7b2b27fd1ba7b23853fd2d90990fd2d9ab375ab34d5f065c2f061bf1bfccbf1c2bffd4b9b8b8ccbfc2bf1f01bf1b8fd4b97dbbf177fd2e0b3f11bf1b86cfbf1c,0xe7cecefd2e0b47b26f1be0aa7af1b77f1b7755fd2dcb8d1fd3acb877f1b7f1bf1b777f1b70b76b7f070b75cdf075cdd4ceceb7ceb76b7cd66cee0cdcdb7ceceb,0x7cdcefd08fcee0cdb8b8cee0cdcecd550660b75ced1cece50660b75ce7cece55f075f07f29fd2c75afd2db5b7b6c3773c15c54c55adfbf5b7fd2dfc30f0750a5,0xfd2d0ce5b7c8c3b2cecefd2e440d8f077cef215d8d44b3f07cefd2d1c3cee1b8cef33ceb8cefd4bacef21cec3b877b87ceceb8b85a0aa57f2df2d7f05f05a0a0,0xab3b300fd2d27a7fd494a7c377fd2dbfd4b1fd2e3c37fa2b857e15b475f075f075d15b857575bc75775775d17577577b8d1e0fd49fb87e1f827e25adea4d5a5c,0x2f061f0ac2f06c2c2a4ab3ac2b3b3c288c2f06af06c2af06e0c2f06f06c2bfd1c2f06c2c2b8c2f0a577c3fd1a10a9aa5d8d8b2ab1a9ab3b399fd2d3b2ab2ceab,0x2ceb2b2cefd1f0cec3ceb2b8575f167fd2cdd9d9fd2c86637730990fd2d4767f166777b2fd2e0fd1e97fd1b3fd2e4b2777fd1bb7b2b27b211b3b3551e7bccefd,0x2e8c3ce7bdbd7b4775577aad6d6b3b3551e3aa11bcc3fd2e9c3c3c1bdbdc1b4f28f28d25b2b20e351515bbbb50e310e51bbbb10e110e23853f085fd2ea0990f0,0x85fd2ea38535c15f15fd2ed09905c15c1fd2ed5c15f15dbdbf152db2dbdbf15dbf15bdf14bdf15d3f15f15fabf15fd2eff15f155c15c1cfe42cf2d8e2bdd8bdf,0xabf15fd2effabf15e0d3fab3b33b3c6fd582b1dd0b23b33b3b4fd585b1d01bedebfa511b3111de5511beb3b3befd2f188fd5751551e25de5b35de55beb315ded,0xe5b35b31551be1b3b31be1e3be5b3be4585beb3beb3fd0981fd0a5fd237b3fd4bcf0bfd2f40fd351fd23bb3fd4befd550fd57f3f7bfd23cb3fd4bffd551ba0f9,0x6fd2f906fd537fd57bfd2f93bababfbfbafd4c4bafd55bbafd581fd580babbfd2f4fd14f33fd2f9fd1abbf1fd353fd23d0fd4b3fd543f057fd535bddd04fd2fc,0xfd542fd2fbf38f44fd412ca7fd5362d0fd2fdfd4b25afd352a5fd5341afd2dbfacfd4b2ddfd542d03b39339b63f05f05fd2fbfd414caf44caca005b85b8fd2dc,0xc40f0a40f0af0a0e1babbbbc4000fd1530b00bbbb000fd15300c45b75b700fd2ddfb73003fd2fb22fd4b40030030f4b0e1f05f050fd15400fd2cc7fd3547fd23,0x4fd23efd23f7fd2defd1cf3ba3babaf0afd0aec5fb6d00caca0fb6fd0aefd0aefb6caf9cbfbabf1de51bf1fd355fd2409fd1f1fd28471bf19fd361fd2483fd04,0xbafd3a6bafd362fd249f191ba43bbf0afd54ebbba2fd08ffd24a0262fd32002fd200dac3fd24bbab33fd550bb6fd24cfd5b0606fd24d38060660fd54fba6fd2,0x4e3b3060660fd551bafd357fd241baba11ba3f0a3bbbbf59c400baf11bac42bbbb2f11f117fd24fca00bd04b4fd54322fd418cadffd2503ba24c52ba2f0bf0bc,0x4fd419fd5bdf81fd359fd242fd2dfc4f07f072c5ab32f0bf0bfd304b3b3fd2baf0b22fd54dc4bbe0fd305fd1a2b2fd251bf10b190040b1b4fd28422cffd41af9,0x7fd306bfe211bfbfbabfbf553bfba3110fd340f900bf1155111bfbab31bf3c3fd259bab33fd4bef0ac3fd25a3b30440fd4bfba7fd25bca202d02fd4b3f06fd25,0xf3ba24d52baccf0a2f0af0ac2fd35cc2fd245fd26011fa1fa1f0acc24ab32fd30ab3b3fd2bb882ccfd4bd2cce2f0afd30cfd1a3b2fd26102922fd1f1d8fd2cd6,0xfd35d7fd235fd246fd2636fd2e0fd1d0f16c5d9d0ba33bafd1adba430990d9f16f16d9bafd1b4fd306f37bafd1bcbafd1c0b3110b3fd2fab3b3fd2beb3fd265f,0xd2f6b3caba03b3fd266ca00fd087082b3fd2670b3ca00f59de11de1fd2f7b3defd2bd3ababfccbfb3fd2690b3b3039ba008b31fd2f8b3bfbaa3610b30660fd36,0xafd26a3b3fd26b0b30ba93b3f79bab33b3fd26e0b30b39008ca2b3fd2700b30b3906f763b3090990ba6fd273fd2f9b3fd5b5905b6f2bb6511b61e3f2b1f2b551,0x1fd2f588fd2bcfd5b3b6b6f2b1551e2fd5c4f2bfd2ce6fd35eb2fd236fd247f7a6fd2e1fd1d1fd0afc5fd0acd5ba33bafd3a5ba430990fd0acfd0affd0affd0a,0xcbafd41df02b4bafd44f5b75b700f1bf1b0330f0a043002bbbb2002f1a2200f1a00bbbb000f1a00c40b33080f0a0f1a0b335a5afd2e2fd1d2ba33bd2332ba33b,0xafd3a6ba30990fd040fd040bafd41ffd30ffa0bafd450be31833808fd311f763b3090990fd311cbfd4e0b38b1dd4304fd314b2bcb8fd217b384304005b75b706,0x440e3fd2fbbbbbfd544032b0223000b000f61005010303003111fd0aa0006010fd554001221fd2febbbbf243b7b7301005b75b706040fd55500fd3172240330,0x30030fd16600f09c5dfc5f095b75b7bbbbc544bbbb4c54ba32230660c4f0be0baba5b7fd363b75fd4d51b7ba4ba44bac4bbbb23320660bbbbf11f110e1fd08af,0xd08a1f171f170f11000f2a0f2a0b00e3f11e02f1120e3fd08afd08a1f171f170b30f2a0f2a0b00e1f112f11200cbfd4d83b13b3b1dd3443244fd31cfd460fd36,0x4fd4d75b75b7fd2d5c6fd083fd0833fd31d3444fd31bfd569660220c6226f2abb2fd301c6c66c66f99f2af2ab2bcb713b13b33443244fd365fd4d95b7fd366b7,0x5fd2181b7553c43444bbbb2002f46226fd0ec62bbbbf466f466f6fc4c45dcf00fd0a8511dc1153f0035131c4f001bbbbb8c4f00bbb8bbc4f00fd338f00fd56d1,0x2121e1b83b7c4b7b730660d4d45d151e153d13bbbb3bbbbfd08c1d1155b8d1b8f0712121e1d1b7b73b83b70660cece005b75b7fd2e3fd1d3043030e2fd2fb2fd,0x4b42f05f050fd16c00300300f06d5f06d5f065b75b7c2c24432cc23d52d5f0ad5d54432cc3d532cce0fd09dcccc4ba066044b2fd4dd3fd34e3d0b4fd556b1d04,0x3443244fd325fd461fd368fd4da5b75b7cdcdfd097fd097443fd32a3fd544fd326fd552fd324fd56a0202dae1660da222f030f0366f037535375fd55743543fd,0x8f50b70b75e141353f245fd553125211660b7b70660e351515bbbb50e310e51bbbb10e110e25cbf22cb511cb111f2256568f4ff22bdbdc411f2299411184111,0xf22bb4bb4f22f2266400501e1f2403030b30fd5590100121201fd31ebb4bb3b7b73005b75b70b3040e23030b0fd31fbb4bb04032b0223005b75b70b30fd55a04,0xfd31724204030330035f09f00df511f09111c45353b3b3c4bdbdc41148841212113b8b73b74b70660b3c5c3c5c55b75b7c5b3bdbdc548c5c53ba3f0b432320,0x6605d151153bb3b3b3d1f0711121211b74b73b73b80660baba5b75b7bab3bafd55bba4ba3bb3f11423230660006b76b7080fd5580e1302326200603032320fd3,0x22bb6bb06006b76b70800303006fd31a26206303006616116e3b76b78f4ff2266fd56b363fd57016611262c46fd321bb6bb606b70b76b7bbbb6fd4db666b76b7,0x886fd56c363fd56ec66c6262bbbb0202bbbb006b76b70800303006fd31a262006030303000661666b7bbb78fd08b363fd572161262f07666b76b70b706e1fd4d,0xc6b76b788363fd56ff466f462bb2fd320620206656fd07e51656151651bbbb6c46e114f4ff22bbbbc4f2266fd5711bbbb1116611c4fd321bb6bbc45a5a66b3b3,0x3bdbd3c433b3bbbd33993c4b34b34fd5d54bbbbc44665a7a51a111755b3b3fd2fabdbdfd548133b369339b631b31b3417711fd32b4665ac3a5fd4d61ab3b3ca3,0x3d0fd31733b36933993fd317b34b34fd5d64fd32c466fd2eb7fd2fcbdd0bbb5fd42ed704045a5a422b30330033060330030404040e15adfa51adf11df5f095f0,0x9b3de3bdbd31331b31bbbd13099011b31b34111c4bbdfbb4e15f09dfdf511f09df11df5f095f09b3b3c4bdbdc41148841b31b34111c44f09dfbbdfdf4e15f09d,0xf51f095f09df51f0951f09bbf09df5f095f0914dec4bbbbc4fd5cf44fd5681bbbb1e4c4bb4bb5a5a8ba32233c5bd309bd0fd302fd280c54dd4c5ddfd330c5c50,0xe35fb95f075bbbb50e340e5c4bbbbfb90e1fd1710e2c403fd609c50e1b1fd28144c5fd3335a5af09f09b3ba3223c533c5bbbd30990c4f0bc5c54c54f0b4bbbb4,0xc5f09f09b3b333fd5d00040c400bb0fd305fd282fd5d84fd3314fd3334bbbbc5c50cd01b80b4cd00b11fd20445ac3a511a55b3b3bf33c1133b35de309901b31b,0x3411f0145a5aba22bd233203304030e2404040e3fd2d6fd2d7b2d9fd214b2fd2e4b2fd1d4b20e3b00e9fd306d9fb3d90e2fd1b50fd1b60e2fd1bd05a5ab2b299,0x220fd31d33b34b33fd5d9229b192fd307fd283fd31db34b34fd5d99b19b1115af00a51a1c45dc5dcdf2de21e5b83ac4aa31331dfdfbbbd130990c4b8f00bbc4,0xbbb8d4d4f00fd33af00fd4625dc151dc5dcfd0a851dc51dcbbdcc45dc5dc1df11debb11bbbb1e5c4f00dcbbc4c4fd5f2fd339fd181fd567c4fd337bbc4bbc45f,0xb95f070e35bbbb50e540c4bbbbfb90e1fd1730eac40bebf53583fd33ff76bf53b3090990fd33fb38b1d0434fd342b38433b13b38b1d0434fd343323b3435b65b,0x6b8e22cc2b84008855b899458854b81616c2b44f32cc2cc2cc40088b5b54994b588b544c3bc05c2bcfd2e8c2c3330fd4c2fd32b4040b30500bdbd00b8b80fd4c,0x3fd32c4040b3040033005d25d2c2c233cc2cc233cc4b3b3554884bdbd441b31b3c2c2b8b8d52cc233cc4b3b3d5448843344c3bc55c2bcfd2e9c2c333f13fa1f1,0x3b8fa14b3b355bdbd44b8b8bafd4c4babdfd5dc4bab3ba4f0a3344f21f21b8b80fd4c10433080e1f4b0004f4bbdbd04c2b3c3c2fd215b3b8b3b8b3e24b38b3b8,0xf00f00b84b3b344fd5dd88444b4dfb88848b38b35a5ac2c24c33232cc4cc4b3b334222fd09f339934b3b3fd09f445a5a77fd2fa2fd4b52c2c2fd31e474b3b33b,0x39339cb3b3b37e15a5ac3c3ca3dd3f05f05fd31f4fd5de4b3b33b3933993b3b344fd2fd2f05ddd700404fd2ecf05fd2eef05e1d0f05e0d7f05ddf05f05b3f05b,0x34d700f050d7d75a5afd2e5fd1d50303040b04bdbdb30330403032b022300040e1b05a5af06f064f063232cce04cc4b3de342225309905b3b3588445d25d2f06,0xf064f06cc2cc2cce04cc4b3b35548845b3b3588445a5afd2e6fd1d63232fd309fd1ebd54d048ba34222d5304222d0088d0d04d0fd345d0d05a5af06f064f0632,0x32ccccd54cc4b3ba34222d5309904b3b3d588441b31b3c2c24f06d52cc2ccccd54cc4b3b3d5448844b3b3d58844fd2e7fd1d74f060fd4c1fd30bfb4fd5df4fd5,0xeb48804fd4c90f4b04f0a4f0a8844f0a444c3c34f0633fd30cfd1edfd5e14fd3354b3b3fd5fe004004fd4cc0fd5ff84844b3b3f0a445a5ac1c1bf3f083c1e04c,0x14b3b33b3de30990b3b35a5af1bf1b030304042bdbd2033040430024220045a5ab2b20202fd30dfd1eefd3274fd5e3b1993b3b330990b3b399c2c25a5afd08ef,0xd08e3a3acce142de2553cc222530990fd349f785a5a0202f29f29d7f290bd0bdd7f2df2933b3f8993d732f29223d7d7fd03dd7fd2edd9fd2ef6d96d97d9f16d9,0xd9d0d9d7d9e0c5d9d7f16d733d7d9d743d9009d99b10d7fd1c1b6e11b6b61b6e61b6e11551e5cbb6e14585b1b1b6e18998defd4c6fd538fd55fbefd351b8bfc3,0xdeb8beb8c3c3b8bffd4dff01fd55ffd436b8fd362c3b8f07f081f19111f2466f24fd436c1f19fd4defd357fd55e1c1f071c1c1f19f19bf33badebade3bbd6f19,0xf19b7e0fd27ef19fd27fd6d60660bad6baf19bfbabafd560fd561d6d6bbd6e0f19f19bebfc1de1c3b8c1fd4c6be7fd36afd1ae7fd35df79fd351b3b8f76f7bb3,0x76fd35566fd2c2fd35d0e1d60d600f120e2fd562d60d60e7d6f12d6e5f12f12f17f12f12f170fd08b060bb303030bbfd57306fd365d6bbd66bb6b7bbb700bb0e,0x1bbb3b3bcc31bffd08cb8c1fd363b7b7b3c3dedeb87667f07f07fd363b3c3b3c3fd622fd180c3e1f01c3]) qt_cfg qt_l5 qt_n5 rfl (by decide +kernel)
def qt_d6:L2:=(qt_d6_0 ++ (qt_d6_1 ++ qt_d6_2))
theorem qt_l6:LN true qt_T 6 qt_d6:=(LNa qt_l6_0 (LNa qt_l6_1 qt_l6_2))
def qt_x6:=t16 qt_d6
set_option maxHeartbeats 0 in
theorem qt_n6:739=qt_d6.length:=by decide +kernel
def qt_d7:L2:=[[730144440490,y1,y0,y2,y4,y3],[y06,y6,y1,y0,y2,y4],[y06,y1,y0,y2,y4,y3],[y2Z,y1,y0,y2,y4,y3],[y3W,y6,y1,y0,y2,y4],[0x888800008888,y6,y1,y0,y2,y4],[0x888800008888,y1,y0,y2,y4,y3],[0xa0a00000a0a0,y1,y0,y2,y4,y3],[y0i,y6,y1,y0,y2,y4],[y0i,yu,y1,y0,y2,y3],[y0i,yE,y0,y2,y4,y3],[y0i,yf,y0,y2,y4,y3],[y0i,y1,y7,y0,y2,y4,y3],[y0i,y1,y9,y0,y2,y4,y3],[y0i,y1,y9,y0,y2,y3],[y0i,y1,ye,y0,y2,y4],[y0i,y1,y0,yk,y2,y4,y3],[yt,y6,y1,y0,y2,y4],[yt,y1,y7,y0,y2,y4,y3],[yt,y1,y0,y2,y4,y3],[y32,y6,y1,y0,y2,y4],[y6,yo,y1,y0,y2,y4],[y6,ys,y1,y0,y2,y4],[y6,yu,y1,y0,y2],[y6,yu,y1,y0,y2,y4],[y6,y0C,y1,y0,y2,y4],[y6,yd,y1,y0,y2,y4],[y6,yh,y1,y0,y2,y4],[y6,yh,y1,y0,y2,y4,y3],[y6,yi,y1,y0,y2,y4],[y6,yi,y1,y0,y2,y4,y3],[y6,yv,y1,y0,y2,y4],[y6,yv,y1,y0,y2,y4,y3],[y6,y8,y1,y0,y2,y4],[y6,yg,y1,y0,y2,y4],[y6,yg,y1,y0,y2,y4,y3],[y6,yf,y1,y0,y2,y4],[y6,yf,y1,y0,y2,y4,y3],[y6,yV,y1,y0,y2,y4],[y6,yV,y1,y0,y2,y4,y3],[y6,yL,y1,y0,y2,y4],[y6,y1A,y1,y0,y2,y4],[y6,y1,y7,y0,y2,y4],[y6,y1,y7,y0,y2,y4,y3],[y6,y1,y9,y0,y2],[y6,y1,y9,y0,y2,y4],[y6,y1,y9,y0,y2,y4,y3],[y6,y1,y9,y0,y2,y3],[y6,y1,ye,y0,y2,y4],[y6,y1,ye,y2,y4],[y6,y1,y0,yk,y2,y4],[y6,y1,y0,yk,y2,y4,y3],[y6,y1,y0,yw,y2,y4],[y6,y1,y0,yj,y2,y4],[y6,y1,y0,yj,y2,y4,y3],[y6,y1,y0,y2,ym,y4],[y6,y1,y0,y2,ym,y4,y3],[y6,y1,y0,y2,yb,y4],[y6,y1,y0,y2,yY,y4],[y6,y1,y0,y2,y4],[y6,y1,y0,y2,y4,yG],[y6,y1,y0,y2,y4,yA],[y6,y1,y0,y2,y4,y3],[y6,y1,y0,y2,y4,yZ],[y6,y1,y0,y2,y4,yc],[yo,yd,y1,y0,y2,y4],[yo,yE,y1,y0,y2,y4,y3],[yo,yB,y1,y0,y2,y4,y3],[yo,y0k,y1,y0,y2,y4,y3],[yo,yg,y1,y0,y2,y4,y3],[yo,yf,y1,y0,y2,y4,y3],[yo,yV,y1,y0,y2,y4,y3],[yo,y1,y7,y0,y2,y4,y3],[yo,y1,y9,y0,y2,y4,y3],[yo,y1,y9,y0,y2,y3],[yo,y1,ye,y0,y2,y4],[yo,y1,yF,y0,y2,y4,y3],[yo,y1,y0,y3v,y2,y4,y3],[yo,y1,y0,yk,y2,y4,y3],[yo,y1,y0,y2,y4,y3],[yo,y1,y0,y2,y4,yc],[0xfcfc0000fcfc,y1,y0,y2,y4],[0xfcfc0000fcfc,y1,y0,y2,y4,y3],[ys,yh,y1,y0,y2,y4,y3],[ys,yi,y1,y0,y2,y4,y3],[ys,yE,y1,y0,y2,y4,y3],[ys,yB,y1,y0,y2,y4,y3],[ys,yg,y1,y0,y2,y4,y3],[ys,yf,y1,y0,y2,y4,y3],[ys,y1,y7,y0,y2,y4,y3],[ys,y1,ye,y0,y2,y4],[ys,y1,y0,y2,y0x,y4,y3],[y2q,y1,y0,y2,y4],[y2q,y1,y0,y2,y4,y3],[y30,y1,y0,y2,y4,y3],[y1r,y1,y0,y2,y4,y3],[y09,y1,y0,y2,y4,y3],[y0w,y1,y0,y2,y4,y3],[yh,yE,y0,y2,y4,y3],[yh,y1,y7,y0,y4,y3],[yh,y1,y9,y0,y2,y4,y3],[yh,y1,y9,y0,y2,y3],[yh,y1,y0,yk,y4,y3],[yh,y1,y0,y2,yb,y4,y3],[yh,y1,y0,y2,y4,y3,yc],[0xa0aaaaa0a0aaaaa,y1,y0,y2,y4,y3],[yi,yf,y1,y0,y4,y3],[yi,y1,y9,y0,y2,y4,y3],[yi,y1,y9,y0,y2,y3],[yi,y1,y0,y2,yb,y4,y3],[yi,y1,y0,y2,y4,y3,yc],[yH,y1,y0,y2,y4,y3],[yv,yf,y1,y0,y4,y3],[yv,y1,ye,y0,y2,y4],[yv,y1,y0,y2,y4,y3,y4f],[yE,y1,y0,yk,y2,y4,y3],[yE,y1,y0,y2,yb,y4,y3],[yE,y1,y0,y2,y4,y3,yc],[y0c,y1,ye,y0,y2,y4],[y0c,y1,y0,y2,y4,y3],[y0c,ye,y0,y2,y4],[y0c,y0,y2,y4,y3],[ya,y1,y7,y0,y2,y4,y3],[ya,y1,y0,y2,y4,y3],[ya,y7,y0,y2,y4,y3],[ya,y0,y2,y4,y3],[yB,y1,y0,yk,y2,y4,y3],[yB,y1,y0,y2,yb,y4,y3],[yB,y1,y0,y2,y4,y3,yc],[yl,y1,ye,y0,y2,y4],[yl,y1,y0,y2,y4,y3],[y0k,y1,y0,y2,y4,y3,yZ],[y0z,y1,ye,y0,y2,y4],[yX,y1,y7,y0,y2,y4,y3],[yx,y1,y0,y2,y4,y3],[y0L,y1,y0,y2,y4,y3],[y3O,y1,y0,y2,y4,y3],[y1V,y1,y0,y2,y4,y3],[y0h,y1,y7,y0,y2,y4,y3],[y0h,y1,y0,y2,y4,y3],[yg,yf,y0,y2,y4,y3],[yg,y1,y7,y0,y2,y4,y3],[yg,y1,y9,y0,y2,y4,y3],[yg,y1,y9,y0,y2,y3],[yg,y1,y0,yk,y2,y4,y3],[yg,y1,y0,y2,yb,y4,y3],[yg,y1,y0,y2,y4,y3,yc],[0x8888aaaa8888aaaa,y1,y0,y2,y4,y3],[y1B,y1,y0,y2,y4,y3],[yf,y1,y7,y0,y2,y4,y3],[yf,y1,y7,y0,y4,y3],[yf,y1,y9,y0,y2,y4,y3],[yf,y1,y9,y0,y2,y3],[yf,y1,y0,yk,y2,y4,y3],[yf,y1,y0,yk,y4,y3],[yf,y1,y0,y2,yb,y4,y3],[yf,y1,y0,y2,y4,y3,yc],[y0q,y1,y0,y2,y4,y3],[y0q,y0,y2,y4,y3],[y0p,y1,y0,y2,y4,y3],[y0y,y1,y0,y2,y4,y3],[y0y,y0,y2,y4,y3],[yV,y1,y7,y0,y2,y4,y3],[yV,y1,ye,y0,y2,y4],[y1U,y1,y0,y2,y4,y3],[0xaa0aaa0aaa0aaa0a,y1,y0,y2,y4,y3],[0xaa22aa22aa22aa22,y1,y0,y2,y4,y3],[0xaa88aa88aa88aa88,y1,y0,y2,y4,y3],[0xaaa0aaa0aaa0aaa0,y1,y0,y2,y4,y3],[0xaaaaaa00aaaaaa00,y1,y0,y2,y4,y3],[y1,yJ,y7,y0,y2,y4,y3],[y1,y7,y9,y0,y2,y4,y3],[y1,y7,y9,y0,y2,y3],[y1,y7,y0,yk,y2,y4,y3],[y1,y7,y0,y2,yb,y4,y3],[y1,y7,y0,y2,y4,yM,y3],[y1,y7,y0,y2,y4,y3],[y1,y7,y0,y2,y4,y3,yc],[y1,y0n,y0,y2,y4,y3],[y1,y57,y0,y2,y4,y3],[y1,y1R,y0,y2,y4,y3],[y1,y9,ye,y0,y2],[y1,y9,ye,y0,y2,y4],[y1,y9,y0,yw,y2,y3],[y1,y9,y0,y2,y0X,y3],[y1,y9,y0,y2,y4,y3,yZ],[y1,y9,y0,y2,yA,y3],[y1,y9,y0,y2,y3],[y1,y9,y0,y2,y3,y0l],[y1,y9,y0,y2,y3,yZ],[y1,y9,y0,y2,y3,yc],[y1,yQ,y0,y2,y4,y3],[y1,y4Z,y0,y2,y3],[y1,yz,y0,y2,y4,y3],[y1,y19,y0,y2,y4,y3],[y1,y0u,y0,y2,y4,y3],[y1,yy,y0,y2,y4,y3],[y1,y0,y2F,y2,y3],[y1,y0,y29,y2,y4,y3],[y1,y0,y4Q,y2,y3],[y1,y0,yk,y2,y4,y3,y4f],[y1,y0,yk,y2,y3,yc],[y1,y0,yN,y2,y4,y3],[y1,y0,y0O,y2,y3],[y1,y0,yn,y2,y4,y3],[y1,y0,y2A,y2,y4,y3],[y1,y0,y4K,y2,y4,y3],[y1,y0,y0F,y2,y4,y3],[y1,y0,y2,y3n,y3],[y1,y0,y2,0xfc00fc00fc00fc00,y3],[y1,y0,y2,y0x,yb,y4,y3],[y1,y0,y2,y0x,y4,y3,yc],[y1,y0,y2,yb,yc],[y1,y0,y2,0xff00cc00ff00cc00,y3],[y1,y0,y2,y4,y17,y3],[y1,y0,y2,y4,yG,y3],[y1,y0,y2,y4,y1K,y3],[y1,y0,y2,y4,y16,y3],[y1,y0,y2,y4,y1J,y3],[y1,y0,y2,y4,y15,y3],[y1,y0,y2,y4,y3k,y3],[y1,y0,y2,y4,y25,y3],[y1,y0,y2,y4,0xff33ff00ff33ff00,y3],[y1,y0,y2,y4,y2x,y3],[y1,y0,y2,y4,y4p,y3],[y1,y0,y2,y4,y4o,y3],[y1,y0,y2,y4,yM,y3],[y1,y0,y2,y4,y0V,y3],[y1,y0,y2,y4,y2w,y3],[y1,y0,y2,y4,y3,yc],[y1,y0,y2,y4,y1s],[y1,y0,y2,y4,y39],[y1,y0,y2,y4,y4j],[y1,y0,y2,y4,y4i],[y1,y0,y2,y4,0xffff3300ffff3300],[y7,y0,yC,y2,y4,y3],[y9,y0,y01,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l7:LN true qt_T 7 qt_d7:=lSF (nl:=739) (nx:=qt_x6) (dH qt_P 16120 76 [0x91129211915b4915bcb31791b156151651656b206500990155101b3b31001991005b300990e29b0b0916b69b661b1b1fd184fd1859b1b1b49b1b1fd19a8b1,0x49696b1b1fd39a9b1b19b1fd39d9b08b1b0b1b0f48b26b26b26b26b068b0f34cff3ccfb0f3d884b0b0f50884b0916a9a610009b1b1b49b1b1fd383b3b149b1b1,0xb26b26b26b2606b300990f39cff35cf0f26b3b3400fd39a99b100f5bb3b3400fd39c99b100b0b1f3800b00b1916a9a619b1b1292b1fd360000b3b149b1b1b26b,0x26b26b2606b300990f2ed8d8f370f53b3b3400fd3a299b100b3b300990e29b1b1916b69b661b1b1faffd183b5b1b49b0849b18b09696b1b1f029b1b5b1e0b498,0x98b56b56b56b56b56b56b4b5b5b44f4988444b58b5b6e061e2fd181911b4911fd1979b014911b0b6b1b6e0611b119b59b198981b6111b611b61b6b21b61b61e7,0x4b58b561e1f10915b4915bc9314911391b15b6151b651b65b6b25b65b66b6b69b6b61551e69911458579957997611911292115179314911391b15cb5cb5cb5cb,0x5cb5cb6cbcb9cbcb1551e6991145857799577997919a2a92b6ab66119111292111fd181911b4911fd1969b014911b09b6b1ab6a6117f109b59b198981b6111b6,0x11b61b6b21b61b61e74b58b511141114d21d21112121e2f0a111fd473d2e5114b784848e1d2e11d2d21d2e21d2e21e748845511b951505111511155bc51551fd,0x24c511ae351555bc511511501151101551eabc58575f0c57f0cf0c75511b95150511511551b4515151fd2e1511aaa511511aaa51515011511011551ebbcf3f5f,0x285bc775b2577b2b27119111fd2fc79111fd5dd712211b41bcbafd3121babfbf5af04a511a1e3bc1bfbfca5511088009901551e20b703310790103312211c41f,0xd33c03310fd340601033b7e0ab7ab701ab711b7e20b7e00d2050fad0e3101040010540e2b70b7031fd32c610361126211615c4615fd33db7e41b7e21b7b71b7e,0x20b7e214d2050f600e115510166100660e1117c9112c92f10f10c91c97c91c970017c91000c8af10ac910ac9c8f10c91c8c91c8c9c8f100c8c901710c9070e11,0xc9c9101e100c940004cc4fd63f0337079010334b44bc340fd36c0033b80f2cbc0a5ac2bcf3fc2bc400b80001f8a00404080e350e29b1b191b6b1b6f20b6b66b1,0x1fd14fb1b1fd17ffd180b1b1fd1939b0849b18b09b6e16b1b1f43b1b1b49b1e09849b18b2b6b2b6b2b6b2b6b2b68b6f2fb4b4c64f80884448841fc1bff04bffb,0xc1fd5cfcaca0fbdfd5e9fd5eaf92fd5f1fd5f2bafd313f47baf6cfd5fff27b6fc2b2f3bf64f40b6f8efbbf2bf2bb4b4c6c6f6788f8dcaf6c9b1fd0d5caf66c6b,0x4b4c6f68f88f8ff2fb4b4f6efba91b6b1aab6a6b11fd5d0b1b1fd63db1b1fd66093849b1839b1b1b2b6b2b6b2b6b2b6b2b68b66b6b69b6b6f30b4b4c64f4c884,0x4caf4399b1ca4884ca9b19cab489b19849b0b10b0e0b6f200b6b0b01fd14eb0b0fd17dfd17e0b0e0b4fd19f0b0e0fd194f610b0b096960009b19b1b0b1b09b00,0xb0b26b26b26b260b0b00f90d3fd0ecd30b0e0400b0e0409b192b129b1b19296cb9cb6b9e09b1b1b49b1e09849b18916b69b6619b1e0292b1b1fd17ffd180b9e0,0x9b0849b18b0b26b26b26b26b2686fd0eeb4b4c64f6b884448840b092b029b1b00296960009b19b10b0b1b09b00b00b0b0b60b6b010b0e0202b0b0fd17dfd17e0,0xb0b0b40b0b0fd1920b0b0b26b26b26b260b0b00fc6d3fc5d30b0e0400b0e0404e11c1412fd3d624f984fd3d81c1412f5424fd3d94fd0f52e11c11c12e18b184b,0xb08b914812428484b048484b04114b68b6112b02844b4844fd18f2e41c11c1b018411b0c12e3b0f542e2b0fa48484b0fa38b1848b184848444fd4ab844844b0,0x4884b0814b68b6418442824fd177b0e0844f95f0bf0bf42f9ab4b4f42b0848b0fd07cf83b4b4f0bb0fbf884b0e084b0b4b0b94b9877b200084484fd4d00b1388,0xb103017b60b6710b9b9202b9fd1760b9b9b40b9b9fd18a0b9b1f717f297f847fca70780fd100f29f62f290fd10188400880111fd10b1fd21c1b11fd0eb111b6f,0x20b6111fa6f10b2b5b4b5b4fceb2f9bb2f5d1e321211b6e01b0114fd19d1e1b0fd19b1b6111b611b6e1b41b61b61e9b4f63b5b4b5b49bd1b21fd21d91b11bd15,0xb2aaa1517f10b2b2bdb4bdb2b4fd4fab2c3b2f001e2221b6b60184110fd19c10119b119110b9111b6b6b21b61b61e27fa6111f41b4b47f72b5b2b57b4f9db2b2,0xfcab5b1b4f45b4b1b5b91c1c112fd10c2b4b5b4b5b4fd10dfd0ecfd111f3cfcc11b5b6b5b6112b42e1b5b0b44b54b4b02e111b511b51c11c12b42e8b4b5b4b59,0xbdb1b9b4b99b4b10bd05f08f085dd2b4b4bdb4bdfd10eb4fd50ec5fd22df35c5221b6b61b42220880b50b9b49b1b59b1b40b9111c11c1b42e3ddfd10c222b4b5,0xb4b5fd10ffcffc5f620b0b0fc9b0fd242b0b1b0f910b0b5b8b8b50004b5b5b40b0b000b0e0b6f200b6b0b01fa20b0b0202b0fd163b0b040b0b0b5b8b5b8b5f70,0xb5b5b4b50b0b00b4b5b5b40b0e0fa300b0e1b4b003340fd24390b10335b8b85004bdbdb430034000b6b2001fc4022fd164080e1b000b100b000b9f73b40b8b50,0x400040e1400b540e2b9fb0b9b577b5000b1b4b5b5b4b404b10017b9b6f200b67b91fd1470b9b9202b9fa0b9b9b10b00b94fd19e0b90b9b0fd18eb57b57b5f5c,0x7b5b4707b50b4b5b5b40f8544fd3d500b540111c1b6b6111b6c1b6112fd1312b2b5b5fb1b2fb2b2fd1362e1b62111b4111c11b014111b02e3b611b61b6c11b61,0xb62e7fd132b5f95b5951b9aab6aa0505b2aaa15172b255fd5a6b2c3b2f132e1b621b41c1081010119b119110b9222b61b21b61b62227fd131222fd133b5b2b5f,0x5eb2b2f71111fd1481b11e1b6b6f2011f57f10b2b5f5fb5fd13ff69b2fd143b2f6a1e321211b6e01b014111b011b61b61b6b6b411b6b61b6f2011b61e9f6df58,0xb5f9ab5f70951b21f0191b1151151ab2aa57f10b2b25c05b2fd5bffd5c0b2c3b2d11e2221b6b6081010119b119110b911b6b21b6b211b6b2f20111b61e27f571,0x11f55f73fc37fd13eb5b2b57f5cfd141b2b2f840b0b0f82b0b10b01b6b61000b2b5b5f940b0b00b0b010b0b0202b010b0b0b40b0b0fd12f0b6b61b61b61b61b6,0xe0b0e00b61e10b0e0100b0b00033b20c390b10335aa500b255fd2eb3003100102210b40fd1300e1b000b100b000b9b60e1b610010001000b5b20e26b216b6ab6,0xa60006b56b20b26061101620261016b2016b20b00b2010b01b61b61b61b60b6101e101e100b540b6e061b6e0b1b61b216b56b26b26b261e1b621261116b2116b,0x21b06b2116b011b61b611b6b211b61b6b211b61e7fd14db54b51c1c11f2fb1fd153fa0b4b1f44b92fd1542f2fb4fd160b4fd157f56f90f4af34fa711c1b6fd1a,0xf2011f74f9fc1b62e111b411c11c11c12b42e1fd150b0fd15d4fd3ae4fd12db02e1b42e5f9cb4f83b41bfbf19f30b1b9c0b99b4b10ca0ca2f30fd161b4c0b4f,0x81fd5f1fd5f2bafd314f39ba221b6fd1a1b21f93fd126b6111c11c1b42220880f440b9f979b1f2f9b1fd12e0b922b42e1cafd154222fd156b4fd0eeb4fa8fcbf,0xc6fd1001f0ef0e1b0fd165f3db02f752f80fd16cf49f99b0f0efd1a21fd11fb02e11f0e1f0e2f542b0fd16fb0fd1282e11f0ef0e10b0b0fd176b0b10b02024fd,0x16d4f6f0b0b0fd171b0f3d0b00b0b0b6b0f20b01b0fd1210b62e11f0e1f0e0b0b0f0eb010b02b020b0b0b40b0b0fd12a2e9b0f54220b0b0fd172b0fbf0b01b7b,0x71033b90b990b1033024c44fd33a03340fd34160f26033220b60b210fc000f0e100f0e10020b40fd12b2200b000b100b000b92220422002220440044000b000f,0xd17500b000fd10161f0eb7f0eb76103fd166fd32b6f26032026f4cfd16ec46c4fd16bfd33b2220f0efd1a31f6502e11f0e1f0e01f0ef0e610f0e2420fd1700fd,0x1290b00fd1730b00fd12c2e30f752e20fa96fd1746f6b0f85117c87c811b1f43fd17af02b1f02fd179fd61c004fd62ab1fd39a00017b6b9f2011b9f520b62fd1,0x312e27171707100b9b9b40b9b9f9e0b0040b90b02fd154222fd10c2e10f752e14fd3d6220440b177b2222b1faeb1fd17b04b1007b97b90f577fa6707400b90b9,0xe24404b8b8fd14d0e1b0b0fd18db0b10b04b44fd1870b0e0f500fd132b8ccb80b0b0b6b010b6f6df58b8b4f63b80b0f33b00b00b0b02b0fcd02f9cb4b4cc0b0,0xe0fa40b0b040b0e0b4b0e00b04b8b8bc0003340fd37990b10334b44fd368033040f5b3400b610f55f41400b84002fc8204000400080e1b000b100b000b940e14,0x40e1fd18800b00b17e1b2000b9fd198b9b1b4b4b1b4fd19104fd655b1fd39c0fd1337da7017b6710b6fc3fd13e7b4f72707400b9b92b9f4502fd156b4b4da0fa,0x944fd3d70b9b9b10b0040b90b00440b1b2fd09bb1fd09bb2fd179fd17bfd61cb4e0b1b1b4b4b1b1b4b14fd662b1fd39d4fb1b2dab2fd1381b2b6fd10a1b2b6fd,0x13ff69b2b4fceb2f94b24b2fd152b9b42f7ff45da2fd157f56b4b4fd10ddaf6ff9944fd3d8dab1e0fd186b04e1fd119b0fd1874e1b4b1b2b1b2d0d0b1b4b49b1,0xb1b49b1e04b14b1b11b61b6b2e0b1b1b202b92f81fd10efd16b4fd179d0fd17bb1dad0990880fd1910b9b122b122b40b988fd191b19b1b19b1b44b1b14b5b2b1,0xb5fd17afaef02b1b1b4b5b1b4e0fd193b4b14b14b5b2b5b2b5f5fb5b5b4b5b51b4fd145b5b6b51b5b6b4f20b5b2b5b2b4fd160b5b5b4e0fa0b52b5b9b42fd16d,0xfd16c44f98f1ab5b1b1b4b5444b5b4b4b0fd18bb544b44fd0fbb5b05b2b15d7d79b1b19bdb1b4b1b4fd660b14b14b1b1b2b21b4fbeb61b6b2b2b5b1b5b2fd161,0xb4b9202fd16e4fd17ad7faeb1f1ad79988b4b59b1b19b1b5b40fd18c84840b40b9b522b122b50b94b1b14877b20008484b04b00b0e1b1b0f380f5e7db7fd1417,0xf9d70b0b0b6b010b60b0b00fa8dbfd10fdb0b0b02b04020b0e0400b0b04b040b00b0b000b0b08b88b20008484b04b00b0e1b1b0f48fd136b8dbb8f6ab8f5db80,0xb0b0b6b010b60b0b00fa7dbfccdb0b0b02b04020b0e0400b0b04b040b00b0b000b0b01b6b612b92b1b4b1fd193b04b1b02e11b61b6b0b61b62e7b044b08b28b2,0x44fd62a84484fd662b0b1b08b1b0e2fb2b2f29b2fd143b2f9bb2b088b0418b681b2b6f4af29fd111f29b0fd171884b04fd176828b9b02b088b04fd18984844b4,0x8b1b1b548b544f028b54b544b088b08b1b54b5b184b5f11b5f32b5e1b08b5b0b51b5b6b51b5b6b4b5b5b4b0fd172884b04fd178b52b5442b0b4b084b0e284491,0xb6ab6a612029b1b1b49b1b1fd66003849b1032e41b61b60b61001b6b6910b62e90b92e208800b99b19b10b90b00b10b00b99696b9e09b1b5b19b1b1b498989b1,0xb1929b192b12b56b56b56b56b56b56619b6916b6b4b5b5b44fd1748844b1fafb1fd183929b1b12b14b58b5b9e08b09b19b08496960009b1b19b1fd663038b190,0xb1330b03929b10233b26b26b26b260680019b6910b6fcbcffcfcf0fd17588400fd1840fd185929b10200fd18888400fd1999b19b10b40b9e04b9877b284484fd,0x4ce0e13880307cb0cb70b9b90b9fd1cb0b9b40b9b90b9b1fd1a67fd1a47fd1a77f2d70780fd1a8f2df2dfd1a50fd1a988400880922b2c6fd2599b2b1b2225b2a,0xaab251b222c677b2c3b2f7855c6b2cbcbc6b4b4bc0c6848c60fd1d10b29b19c60b9c6cbcbb2b2bc88cbf0cfd075f0ccbc6e0b27557b2fd1a4922b9c6b99c6b10,0x221c1c11c6c6222fd1b0c6fd55fd0d0d5fd282f37d5b4b4c6cbcbbcb4b4c6c00c6848c60fd1d00c69b19c60b9fd013fd013c6b4c6b4c6e1fd1b1c0d0b4b4d0fd,0x1b2fd1a503340fd29d90b10331b8b81422c6003003400cb0bc080b40fd1c400f77000b1000b9f220004004040e1951b2c1c19b2b1b2515aa5b222fd5a177b2c3,0xb2f1355c6b2cbcbbcb4b4bc08800b29b19bc0b9cbb2c6cbbcb2cbcbf8cfd3daf86b27557b2fd1a6951b9aacbaa0505b2aaab251b211fd5b8777b2c3b2d155b4b,0x2bcc6c6f01cbcb08800b29b19f070b9bcb2cbb2b4cbb2f28cbb2fd075b2cbfd1bac0fd1bbfd3dbfd1bcb2fd1bdc07557b2fd1a7033b20c390b10335aa5b211fd,0x2ea00300350080c60fd1b70b40bc0e2b1000b9cb000cb0040b2050e11bfbf19f30b1b9229220ca0f30fd1c3222fd1c0fd5e9fd5eacacabafd315f2ebab4b4bcc,0xbfd1d3b2bcfd1aefd1afcbfd1bac0f01f01b4b4c6c608800fd1c19b19fd1b60b9c6b4b4c6fd1befd3dcfd1bffd0eecab4b4cafd1c2fd1a81b7b7103340fd3539,0xb1033422fd3320003340fd34260f53033400cb0b2bc0fd1ad00640f220080b40fd1b40e2b1000b9404040040440040e2fd1ca000fd1a9616b76b76103fd1c5f,0xd32d6f8b036f4cc6262fd1c7fd3330006c4c406fd1d4fd1abfd1ac0f8c6c66fd1bb6c4606fd07e60fd07e4440c40fd1b300fd1c900fd1b5fd1bec6c4c60fd1c6,0x66f6b0006c40c40b117c87c8b21b9fd1cfb9b1f43c62b12facfd6110e24fd62bb1fd3a20007cbb9fd0757b90cbf867c67fd1bc7f0270740b9b9b10b9b40b9b90,0x40b90fd1bfc6f02c60fd1c644fd3dd00440b1cbcbb2b1c629b1b1c69b1b1ddddb14b14b1b1f02b2cbb2cbe0990b4b4b90880fac0b99b19b10fd1c0fd1b0fd1c,0x74fac9b19b1ddb1f02ddb141b2b119b1b1922c6b1c6fd63dd7d7b14b14b1b1b2cbb2cbb1b299fd1c3c6c64c69b19b1b9b4b40c60fd1cc84840c60b99b19b10d7,0xb1fd086d7b144b8b8bc4cc4fd63c033b90b990b103300340fd36d0033400cbbc0fd1bdc040f2200c6fd1aa0c0fd1b10404080e2b1000b940e140e1fd1d20091c,0xbacba619b1b1292b1fd63d0e13849b1039b1b9b2cbb2cbb2cbb2cb0cb800cbcb90cbc0b4b4c60f7788400b999b100880009b10b9000b100b996969b1b19b1fd6,0x3e0e138b190b133039b190b133b26b26b26b26068009cb90cbfd1c2d8d8fd1b20fd1ca88400fb799b100fd1d28840009b190b400b9b91b2b112e3b1b4b1c0b14,0xb142e11b21b21b21b22e7c044b4916a9a612e59b9b1b49b1d7093849b1832e416161616d719b191d7b22ef004884d7c09b19b1d7b4d749b19b1d743bd3b2f0ff,0xd21e3b23b2bd15aa5b211fd4f6b2b2bdb4bdb2f0ffd4f977b2b2f0fb2f0fd3d3fb3663f0f848f00330b29b19f0f00b2fd1d6f0f66b2fd1d7f0ff00fd3dffd1d8,0xb2f00b8f00f0fb8777b2f0073bd3c5f0ffd23e3c53c5bdb45f08c55c522fd50cc5bdbdf0fc5e0d8f0f66fd1e6f0fbad3d33f0fc54c5c5330990fd1d9f0ff0fd3,0xd3f0fc5fd3e0fd1dafc5c5f0fc5e0dd323b2d3fd25a3b23b2225b2aaab251b222d3b255fd52c77b2b2d3b266d3f0fd3fb43d3848d3330b29b19d300d366b2b2f,0xd1d688f0cf0cd3e0b2f78fd4877b2c37323d5d3fd29a3d53d5221c1c11d522d3d5d5b4c0b4d5fd561fd562d0d0d5cfd366fd1e3d3e0ba3d3848d5330d39b19d3,0xd3e0f0fd5d3e0d5fd488d0d5d5d0353b2c1c13b23b2515aa5b222fd5a0b255fd5a577b2b2d3b266fa5f0ff0ffd1df388309906b2d36fd1e1b2f13fd3e1fd1e,0x2b2f13fd4897b2f137353b2f07f013b23b2515b2aaab251b211fd5b7b2b25c05b2fd5bcfd5bd77b2b2f0fb2fa5d3d3fd1de6638830990fd1e1b26b2f0f6b2d1b,0x2b2fd1e4fd1d9d1fd3e2fd1e5b2d1b8d1fd48ab8777b2d17babfbf13ba3bafd2fdfd3263ba3bafd5d6fd5d9ba22fd5e8bab4bafd5f0bae0fd31ffa56fd1eeb2f,0x87fd1dcfd1dd6fd1e4fd1d7f0fc5d3d5ba33bafd3afba430990d3f0ff0fd3bafd3e3fd1e9fc6bafd48bbae0ca000c800010e32020fd60e000f02000fd61b0e6f,0xd1e27d37fd1e57fd1d870e3b00e9fd1e9d3fd1dad30e1fd3e40e2fd48c05c1c15d322d3f0ff0fbdb4bdf7cf0ffd65b3d33d322323f7cd3fd668d7d7f7ccffd1e,0x7d3fd1e86d36d3b2d3f0fd3d3d5d3e2c5d3f0ff0fd3338d3843d3009d39b10d7f7cf7cd71b2b112e3b1fd1f3b1fd1f2b04b1b02e11b21b2b0b21b02e7b044b09,0x16a9a61222323229b1b1b49b1b1fd65703849b1032e416160610019b1910b22ef0008800fd1f19b19b10fd1f00b00b10b004916a9a619b1b1292b1fd6329b9b1,0x3030003849b1039b1b1b26b26b26b26068009b190b2c0b4b4c00fd1f488400fd1f599b100c0884009b190b400b10043335112521151575157333a3a33001a5a0,0x5115115155573e300150015513e11301e103e105703e1817a7a41333844b4844fd37c3e3432330b90b92b942200fd1f97db7fd1fa7fd1f773e10770fd1fbdbf,0xd1f8db3e34330b90b9e04003e10b9b90333b9fd1fc3e1817a7a418442824fd3573e800b9e100fd1ff7fd1fd7fd2007f1473e10770fd201f14f14fd1fe3e1430b,0x9e0403e300b9b900333b9fd2023e1c7511f7ac7151c7111c7111aaac711fd24dfd531c7111c711fd530fd24ec7111aaa51c71c751bc51151151151e1c7c71ebb,0xcfd207c7bcc7bcbcfd4eac7bcc7bcfd208fd209fd1d6fd4b91e2c1112121ebbfaf04a11bfa1bf111bf1bf1bf1bf1bf1b41fd20cf00fd20efd3b0fd20bf00fd4e,0xf7fd4f1fbbfd4ee71e9fd20dfd20ffd1d7fd4ba1b7bd331f00fd361bd111331221b7b7bb3314fd343bb11133014fd33f1100b7ab7ab711ab711b7e4f00d2b8c4,0xf00bdb8bdb4c4117b2b271e2f00fd3e5111c4b8f00bbc4bbb8c4d4d4f00fd212f00fd4bbb71b7bb311fd336fd362bb11133bb112bb211b7e0bb011fd349fd34e,0xbb1110fd33eb7e11b7e21b7b71b7e61fd3e5d2c4f00bbbbc4c4f00fd211f00fd4ed11bbbb1e5c4fd210bbc4bbc4c2c0d1b4c2b4c2f00c3f00b8f00c04fd373b4,0x4b8f00d4c0c0b4d4c0c2b8f2cc2fd207b8e0ab8b8ab8b8f33b8b8f00d4b8c2b8b8f00e0fd4e9b8b8f00e0fd3e8b8d4fd4f3c2f41f63d4b8b4b4b87d4b8d47b8d,0x4fd215b8f00d4f147f14dbdbfd32777bd33f1474bd717333f14848f00330f147477007fd208f147775a5afd20df1471fd1f71f00fd3ea7f9d777bdf14bd77b8b,0x8777b277f007fd21977d8b2d8cfcffd328663c3b34b3d8330b29b19d800bd00b29b1bd91d800b2fd209d866b25a5afd20fd8fd212c3fd4f5b2fd2141b21d8d4f,0xd215c3d4d87fd4f8b27d8b2fd218bdb2bdb2b4f007fd219b2777b2b200051125211515a5a57031751030011a5a010b9511511515557015000115010155101e10,0x1e1005bc00570e25c11515a5b4a51c015d1c05c0d157c05c075115125215151515151f085f0815f08f0151f085f08f0151f081e9fd225fd226fd1d9fd4bc1b7,0xb71bd33c4c5fd35abdc54c533c4222bb33c4c5fd344bbc5c4c53304405f08c5f015c5bcc5115f085c5c52c5c5bdb4bdc5c4fd50622c5fd511c5ddc42e3c5fd3e,0xf222c5bbc4bbc5fd228c5fd4bdbb15b7bbb751bb3c4fd32ebbc4c532c42e1bb0c4fd34abbc4c405f08fd22f5fd504c52e151bbbb155f085f082fd3ef2c5bbc4b,0xbc4fd505c5fd227c5fd5072c42e8c4bbc4bbf1477fd2e4f14badbd7bd33f14c54bdc54c5333c5c530880fd225f145f085c5f14dbdbf14c52fd1f82c5fd3f2ddf,0xd10fc5bdf14bdc5e0ddc5ddfd22cc5c5d866fd2e5d8fd31fcfcf3d8b34b3d8330d89b19d800bd00d89b1bd9b1d800fd226d85f085f08d8cfcfd8fd228fd3f5fd,0x50bfcffd22a2f352d8e2bdd8bdc5ddfd22cc5dde0c5c5fd20417a7afd2371000fb5b1b42b42fd23bfd66003fd23c4fd3a44030b90b92b9f452200fd2347da7fd,0x235fd2367b4fd206707fd3a8007fd09470b9fd238fd239b4b4dafd2330fd23adafd3f9fd3f800b90b9e0f45000b4fd48d00b9b4b90b900fd23d00b95d1c355d1,0xaa5a5d15d1d15d1fd5b2b8d1d157ced15ced17fd5be5b4b45f075f075d1454b85f075ce5bcb85b8f015b8d15d1b85b8f015bcb8b8d1e0fd3feb8cefd23ff1ef7,0x3f70ceb8ceb8ce0e1c8f100e11fd5c60e2fd6460e2b90002020fd60600f020e6c9faac9faac9fd23fbdbdf02c90e3b00e7f02bdbdf020e1fd3ff0e3f020006b2,0x11022f59080e2b1000b930302232304fd665f1ef1e5b85b8040040e240fd06bbd4bd3030304fd4d304b0ccf13b8b8233ccf78fd3842cc2cc33ccb4b4bc3cc4,0xfd36e4cc330cc4fd36a4cc00ccb8b8cc5af78a5bc1ac2bcc2bcfd207f33f78f2cbcf33f2cbccc2cc2cce1c3f0b557b2b275c3c35fd248f78db777dbf14dbfd36,0x4233db742727333db848db330db747700db7e1fd2085a7a571a787772db2dbdb7db75fd1fd57b277c37fd24b77cfb266cfd8cffd3653cfb34b3cf330b29b19cf,0x202b29b1292cf00cf66b2b2fd20988f0cf0c5af0ca5f0c1acfe0b2cfb2fd2472b22b22fd248c3fd52bb2fd24a5b25c37fd24bb2777b2b2000c8e0c91c82c92,0xf10f10c91c97c91c970017c910e1c8c8f10f100c80c91c8f10c91c8f10c91c8f10c91c8f1000c8f10c91001710c9070e11c9c9101e100c9fd48e0e151c8a5af1,0xf10515751570317510302c8c8a5a0f102251c8f1051c8f1051c8f1051c8f1000c8f10510e1c8c8f10f10510c80155101e100f10111005bc00570e2f10e01f10,0x1117170710b9b9f520b90b90e1fd2541fd22110fd2561fd403fd40200fd258fd48f01f1011171707100f10f1010b9fd2551bc10fd2571fd405fd40400b91b9f5,0x200bcfd49000b9b90e211bfbfa1221122bf1112ba1fd316fd60411bafd30911fd5f9fd32111cafd5ec511bff04f04bff04f041e4bc111bc1f041f041f041f045,0x511fd25efd260fd3b2fd25bfd541fd543f3bfd53e1551e251151bfa5a1152bfa5a5253114fd66a5111335011b1fd38751110b951bf151bf151bfbc51bfbc51bf,0xf0451bff0451bff0451bff041551eabc5bc5bc5bc5fd25ffd261f87fd4bef04e0a1e3bc11bc1fd26afd5511fd266fd2671fd54dfd26e1fd549fd54abce0111fd,0x262fd263fd26bfd276fd3b3fd3b4fd25cfd25dfd545fd546fd54efd559f64f40fd53ffd54011bce011fd264fd2651fd407fd4061fd547fd5481f93f741fd268b,0xcfd491bcfd54bbcfd1aebcfd269fd26dfd1dcfd4bf1e2bc1bc1fd275fd55c1f76fd2721fd558fd2791fd554fd555f791bc1fd26ffd2701fd409fd4081fd552fd,0x5531fd126f9f1fd273bcfd492bcfd556bcfd1afbcfd274fd278fd1ddfd4c0ccb8b8bcb4b4233ccd5fd37d242d533ccba3cc4fd36f4d5330cc4fd36b4cc001c11,0xc1c2c2fa1d5d52d52ccd5fd5162ccb4ccb4d5cce0d5f0bb4b4d0fd566d5d0b4d5d5b4c0fd1b1fd27dd5db77fd2c6dbd7dbba233dbd042d02d0333db848d5330d,0xbd04d0d000d0c11d0dbe0f14d02db2d5dbd0dbd0b4fd1fed0d0d5d0d0d5d0fd281d0d0cf66fd2c7cfe0fd31f3cfb34b3cf330cf9b19cf00202cf9b1292cf001c,0x11c1cfe0d8cfe22cf2fd27dfd495fd560fd1b2fd280b4f37b4d5d0fd281d5d0e0d5d5fd2451c8e1fd2891b9f02b9fb8f43c62c62fd293fd6110e2fd294fd62ef,0xd3a5fd3a7000c8c8b9fd2997b90c8fd287c8c6c8fd28bc8f02c80c8fd3a90b9b9f9e00b9f0200b900fd2970b90fd28dfd28ec6f02fd222c60fd291c6fd40cfd4,0xb000f02fd49600fd2461c8ac8afd28a1fd0d3b1c62c62fd295fd63d0e13fd2964fd3a640302b9f02b9e00b922fd288c8c6c8fd28cc8f02c80c8fd3aa00c8c87,0xc8fd28ffd290c6f02fd223c60fd292c6fd40efd40d00b9e0f9e000f02fd4970e1b9f02b90b9000fd29800b90605080bd0fd08700c4000b1000b93030bdb1303,0x4fd6411b81b8004004f46242004000303004000c800010e32020fd60e000f02000fd5db0e6fd29e7d37fd29f7fd20a70e3b00e8fd2a0d3fd224d30e1fd40f0e,0x2fd4980babfbf1bafd31c4ba22c02b4ba2bae1fd5fafd322babacafd5dcfd2a3b8fd2a7f7bfd25bfd25cfd25db8fd2a4fd20bfd087c5f59d5ba33bafd3b8bafd,0x3b90fd2a6f8d0f59fd087fd087f59bafd411fd2a5fd12dbafd49961b6ab6a610006b2116b21103116b2030b6a6261220a11b611b61b61b60b6100b6b660b61e1,0x1e10010b9661000bcfd49a00660e211f08af08a1e2f08a12121a1311141310111b11011f0811f081f081f081f081f081f081f081f011edf01f07f01f07f01f0,0x7f01f07fd2aafd2abfd1defd4c161cbacba616b252625bc0e13546b2030a6b96b90a5cb5cb51cb51cb0cb500cbcbb96b90cbbc5510fd2ac1fd413fd41200b966,0xb2005bc000660e3525a5a52c1a52125a511c1354c1453c105b1c1b15051515155155c15c15c15c1e055c11c1c11c1c11c1c11c1c11bc5bc5bc5bc5fd2adfd2ae,0xfd1dffd4c211f79bfbfa11f011c1c1bafd3181ba1fd5fb1cabff04f04511bf115511fd2affd2b1fd3bafd2a3fd592fd594f27fd5861551e2511f7a11151c1531,0x45113501b151105bf5bf5bf5bf5bf5bf5bf5bf1551eabc5bc5bc5bc5fd2b0fd2b2fa5fd4c3552125152aaa551b4515151fd2e251151fd5c551151125211aaa51,0x51515111551ebbcfd2b55bc5bcbcfd5985bc5bcfd2b6fd2b7fd1e1fd4c422511ac1a511abfabf211b4c111c1c1bac11ba1c11ca5ac1a511a222bf1e1c15222f1,0x3c3c3f137b2b272252e3b7b733ab7ad21d2a3ab7b71c41c1b73314c15111330410b7ab7ab711ab7b72b71b7e2f132f1355fd56b227b2b27222f13fd41422f18f,0xd2b922f135fd49c5f13fd2bcf13fd4c5b72b7b73b7b751b73b7e0515c4515c1501c15110b7e11b7e22b7e01b7e52fd4142f1355fd56af13fd2bbf13fd5812e3f,0xd59cfd2b82e2fd2ba5f8c5ccccb8b8533c1f13c15f131c133bcb4b4bc3bc4fd3704f13330440b8ccccb85a5ac2bcfd2b5c2bcf33f13f132fd5172f13fd416fd5,0x9dfd132f13c3557b2b275f13f135fd2c1f13db777fd2b0f14f14fd2ad533c1745717333883077077db7fd2b675a5a72fd1f92f13fd4187f5e75fd1ff57b277f1,0x37fd2c577cfb266fd2b2d8d8fd2ae3b3b330990500b29b1591c1006b2cf6fd2b7b25a5afd2bcc3fd59fb2fd2bfb2fd2c02b22b22fd2c1c3fd5a4b2fd2c45b25f,0x137fd2c5b2777b2b22e1a2e2a5157515703175103001a5a002e351555701500015002ed05bc00570e22e1a2e2a515a5a5c153145113501b151102e351555c151,0x5151512ef00bc5bc5bc5bc5fd2c6fd2c7fd1e3fd4c611511a2a522abfa1122211f01bfbfbaf011ba1f011ca5af04a511a11bfb4c0111bff041f0415511d1c3c3,0xd17b2b271515c01e2fd2cbc0fd49dc0fd5aec0fd1bac01e2a2a12bfa11122121e8bfaf0411bfa11bf1bf11bff0411bf1bff0411bf1c01fd2cad1fd2cdfd3bbfd,0x2a4d1fd5ad7fd5b0f8efd58771e9fd2ccfd2cefd1e4fd4c71b75331d1f015111331221b7b753314fd3455111330410b7ab7ab711a1b7e01b7e311b7b71d1d2b8,0xd1d15b85d1fd56f117b2b271e2d1fd41c111d1b8d15fd49f5b8d1ceced1fd2d3d1fd4c8b71b7531fd337511351125211b7e0501fd34c5110b7e11b7b71b7e51b,0x7e31b71fd41cd2d1d155d1fd56ed1fd2d2d1fd58211551e5fd2d0fd2d15fd1bb5fd522b4b4bcccccf01533ad1a541a3ab8b83f074f014d1330440bcf2c5ad1a5,0xd11ab8b4c2b4c0b8f07d1f2cd1d1f2cbcd11fd5181fd2cbc2c0c2d1fd420fd5b3f6dd1c3557b2b275d1d15b8d1cec0fd1bdcefd2d7d1c2c0f00c2e1b8d1ad1ad,0x14b8ab8d1f014d14b8d1cef01c2cec2fd2b5b8c2b8f2cb8b8ad1b8d1b8ab8b8f33d1f2cb8d1b8d1ceb8f2cc2f3fb8b8d1e0fd519b8b8d1e0fd421b8cefd5b4c2,0xf55f58ceb8d1d1b87ceb8ce7b8cefd2d8b8d1cef147fd2b0dbdbfd2aa77533f077457173338830770fd2b6777f1475a7a571a7d177fd2ccfd22571fd1fa1d1fd,0x4247fd1417775fd200577b8b8777b277d17fd2e077d8b2fd2b2cfcffd2ab663b3b330990500b29b1591f0700fd2b7b26b2d86b2c3b2b25ab2a5b21afd2cefd22,0x6fd2d3c3fd5b6b2fd2d61b21fd2d7cefd2d8c3cefd5ba7fd5bbb27fd2deb2fd2df5b25b2c0d17fd2e0b2777b2b2000511252115a57515a03175103001a5a0051,0x115111515751570017510e1175100155101e1001e1005c000570e21e271707100710c01b410fd2e31fd42dfd42c00b91b9fd14700b4c000b9b90e251151f08a5,0xa115a52525a53145113501b1511051f085f08155b45155f08f0151f085f08f0151f081551eac05c05c05c05fd2e4fd2e5fd1e6fd4c92e1a2e2a5a5b4515a5314,0x5113501b151102e5515b4515c1511c1511c1511c1511c12ef00c05c05c05c05fd2e6fd2e7fd1e7fd4ca2e11b41c11c11c11c11c12ef00c0b4c0b4c0b4c0b4fd2,0xe8fd2e9fd1e8fd4cbba13ba3bafd30ac33ba3bafd58cc3ba221bab4babcbfbfbafd5fcbaca5af04a511a11bfbababf55113baba30b2b201551ba11100f100e82,0x201000f02000fd58f0e6c9c8c9c8c9c8c9c80c80e4b00e51c9c910e110e551b3252b31515751570ab37510a03b3a5a035b3151b35155570b3751000b3500155,0x101b3b31001e1005b300570e251151b3252b31535a5a535ab314c051dfdfa50b3b151b305df151df51555c35dfdf451dfdf5df5df155111b3b31e5f00f005b35,0xf00bc5454b34b3d21d253d2ad2ad23515b4515c3d2ad2d22252d2d2a50b3b151b30d21d2e51d2e31d2e31d2155111b3d2d21e4c35b35bc5454b34b32e1a23232,0xa515b4515c15ab345d2b3a50b3b151b302e351555c15b3451b35b35b32edf135b35bc5454b34b351151b3252b315a53535a5ab3451b3a50b3b151b3051b35b31,0x55b45155b3451b35b3451b3155111b3b31e5d1d15b35d1c05454b34b300100020201000b2000b20a0e2a0a03030a565656560e915510e110e210eababfbaf041,0xbafd55dbffd2afbffd388f7bfd25efd262fd263bffd2cafd20cbfbfbafd3c24bafd51bfd51cbafd572fd573bae0fd5febacac4c5ccd5fd2efbafd2f2baba330f,0xd2f1f670ccc4c4ccbafd434fd2eefd150c4bafd2f0ba1b7fd389b71fd264fd26fb7babfbaf041bafd538bf11baf191baba33c0bac0fd3c2ba4ba33c4222ba33f,0xd300bafd346fd3bfbafd3c6ba330440ba2babab4c0babafd572fd57322bafd600baca22c42e1bafd437222bac4fd4a2babafd303bafd4cc11f19b7fd38ab711f,0xd265fd270f19b7baf19fd38b1fd537ba2e111f1911f191f191f19ba3fd2fefd32ffd3bffd3c6ba32c42e1fd5d10fd301fd34df68f4cfd58802fd4372bac4fd30,0x4bafd570fd571bafd302bafd5832e1c42e5fd2ffc4fd1bec4bcb8fd38cf2cbcfd268fd273b8babf1bffd2cbc0f01bab4c5ba332ba2fd3c2ba4233ccd53fd30bb,0xafd371baba330440ba2ba2fd51bbafd51c2ccb4b4ccbafd439fd5e2f9cbac0bae0fd601bacab4bae0fd30cbafd2b07fd38d7fd25ffd269fd2747fd2ccfd20dba,0xbf1bff14c5dbd0ba33fd31aba4fd1f6ba4ba333baba30880dbf14f14dbba2fd1fb2bafd43dcafa8bab4fd201bae1cabacafd311babafd2b1b3fd38ec3fd260fd,0x26bfd276b3fd2cdfd20e1bf1bffd0a0fd0a0f11f11fd2efbafd2f2fd3c3b34bae03fd5d488fd589f11fd0a0fd0a0f11fd300fd441c02b42fd5e4fd15dfd30bfd,0x4a42b42bafd3c2fd3c3cafd320fd1efca11bfaf04a11f79f7abfa2e111bf11bfbabf1bf1bf1bf2b42e1ba3fd31c4fd3c24ba3ca0fd5ffb1f30b1ca02e1b42ebb,0xab4c0bacab4c0cabafd31fbacafd2b26fd38fb2fd261fd26dfd2786fd2cefd20f1bf1bfd8d8cfcffd2f033b3fd3c4b343fd5d3009f6e9b10fd2fb00fd3209b1f,0x479b1fd2a800cfd8d8cffd303fd442fd5e6fcbfd3082f392fd30cfd4a5fd5effd1c2fd310b4f2eb4bacafd311bacae0bababc17abc17abc7f1a7c0fd2cf7b4c0,0x707bc00770e1c02b4e0b1f1a20fd2f733fd3244fd3cbfd3ca4fd3cc030b90b92b9fa02200c0b4e1f1a0fd323f1afd447fd44600b90b9e0fa0000b4c000b9e0c0,0xe2117a117a2e1117117071007102e803fd3254fd3cd40300b9e1002ef000fd086fd4a7000b9b90e311bfa1e1f7abfa11bf1e1bf11bf1bfc01bf1bf1bf1bf1e1,0x21abfa1211331e14fd3ce13110b91e1b1fd0eb101e1b41eac0b4c0b4c0b4c0b4fd327fd328fb3fd4cd0f12fd3901fd53900f12fd6731fd25602fd2b82e11f121,0xf120e12fd44a20fd3300fd5742f7520fd6130fd2912e1000c80f10010fd53a0e52fd2b92e11f121f12000f12010e7202000f02000fd5752e1020e92e60fd44a2,0x2000fd3310fd4a90e5fd2badadafd08f000b7010b7fd2d0fd2d1c4c4fd210fd08f00fd08f0e2f4b0300030ee20fd23a02fd2ffdac4da0e1fa9000f770e1c40e2,0x3e35f115fd08c5bbbb551bbb7bb15b70fd08c5033f0a3e3c433c43e1c4fd304bbbbc4f11c4fd32fbb2bbc4f1120fd330f11fd170fd16f033300bbc40e1bbc4c4,0xfd1d500060b250bc006501b71b7080bd0c40e33030bdb130304fd58540404004fd3342420bb400040e43030bbc430304fd4d8043e35f115f075bbbb551bbb7bb,0x15b704503343e2c433c43e1c4bbbbf11c4fd32fbb2bbc4f1120fd33144fd17203330bb4000bbc44fd1f4003e3b7e93323e52e70c4f7703e3fd2bb6cf6fd2d26f,0xd21160e4b7010b73343e2fd57a3e40330fd302cffd227cf0e1fd1730e120f26020e1fd1c90e1c40f8b0033306fd3915fd53b056565bbbb6066061bbb7bb16b74,0x440bb0c40e23bbc403c4fd584c4bbbbf460fd61466fd1740c4fd335bb2bbc4f4620c406c40e26f77c43e3fd2bc6cf6fd2d36fd21260e4b7010b73343e2fd57b3,0xe50330fd303cffd228cf0e1fd1750e120f26020e1fd1ca0e1c40f5300333fd2b317afd53617afd2bd7f297fd2d47fd213707400770e1fd2f4fd2f6fd352b4fd2,0x1fb4fd568fd5690fd32b33444f51b1030b03b92b9fd1762203fd305f29fd229f290fd32b444fd4604fd46100b90b9e0fd1760004400b9e0fd1cb00b00b90b0b9,0x3e12e1171707103e223e52e70b9b90fd2b41dfafd5351dfafd2bedff0bdffd2d5dfc4dfc5dfdf4c5dffd5cddf4df444c53f0b2c42fd5783c5fd32e33444c44c,0x53fd60c04b14b1fd57f0fd306fd307f0bc4f0bfd27cc5fd32e444fd4624fd463c5fd615fd61644fd177f0bc54c44c5c4fd35944c4c54fd35bc5fd1eb4b73b7ab,0x7b7313b7ab7e31b7b71b7eb11d21f7b111b411b7b733b7ab7b7a1310111b1101e1b7b71e14fd4641e4b844b8fd35c44bcb84b84bc1c3afd392abc1fd533fd534,0xc3abcf11f11c3c0b4b4c3ba44babc44c3444c02b43ba3f112bafd32f33444fd3c74ba3fd60d04b14b1fd57e0c0b4e1f11bafd32f444fd4654fd466bafd617fd6,0x1844fd178f11bac044c0bac044b4ba4ba4000a0a010fd24f0afd2bffd2c0b2cffd247b2fd2d6b2fd214b20e7b1000b4000fd28400330e3300220300302fd308c,0xffd22acf0e2fd4670fd4680e3fd1840fd1850e2fd4b10e2fb70e1fd35f0e22e13e31c41c10c1103e1232e73e50c4fd1d002e351bfabc51bcf7abfa51bfbc51bc,0xbf5bff045bcbf5bff045bcbf222a222a2ef30bc354bc453bc05b1bcb150bc5bc5bc5bc5fd364fd365fb4fd4cfb7e13e3b7e53e1232e73e50bcfd1d100610c2c2,0x40bcb84b802cc2040040e180e330302232304fd5274000fd36944b4003030304fd4d404b0fd2c1c3fd248c33e1fd2d7fd2d8c3d8fd215c30e3f330003e1fd520,0x3fd30cd8d8fd27d0e1fd1880e2f5b03343e50330e2fd1d2000b4000333fd2c27fd2497fd2c817afd4fe17afd2d9fd2da7f2dfd216707400770fd2f5fd2f6fd37,0x72fd514fd515fd27b2fd30df2dfd378f2dfd27efd27f0fd33844fd47500b9e0fd18a0e23444b10303b9e10304e1000b9b90e1b90b90bc7bc73e1c0fd2db7b4c0,0x707703e1fd5033c0b4b4c00b9e0fd18e03e50b9b90fd2c3f06ccf06fd2c91f06afd4fd1f06afd2dcfd2ddf06f0afd217f06d54f064f06f06fd5ce44f06d53cc2,0xfd51e3cc2fd30efd30fccf0afd22bccd5fd33944fd476d5fd61dfd61e44fd18fcc444d534fd37e2242d5f0a3fd64904b14b1fd5240d54f0a444d5f0afd64b4e1,0xf0a44fd3804fd1ed45151535a535a5155155b8f335b8f335b85b8b8f7b525bc12bc551b8f7b14fd4791fd61ffd62014fd1901511b835ab8a53b805b1b8b150b8,0x54445bc545b84b842e111c1a11c1a11c111c1ba41ba141c1222322232ef30ba34e1ba3fd64a04b14b1fd5230ba4e1bafd64c44fd0a0ba4ba4fd2c4b2fd24ab20,0xa010afd2defd2dfb2d8fd218b20e820fd23002fd310d8d8fd2800e1fd47c0e2fd199000b1030e230003030ef001e2b41f333e10f3310c01b413e1fd4e830fd,0x6211fd19cfd19b03e10b4c003e12e11b41c13e10c1102e13e1232e33e10b4c003e1fd2e6dbfd2e87db7db7d7c15d7dbf14dbdbd0dbd72db2dbdbd7dbc5dbd7bd,0xf14bdd7332d72dbd74233db338db843d700d7dbd740d7d3d7d7f7cd7fd386d7d7fd2e7cffd2e96cf6cfb25c15c1cfd8cfe62cf2d8cfd8e2bdd8bdcf33b3cfb34,0x3cf009cf9b10cf00292cf9b1202f7cd7fd386f7cd7e0d3f7cfd2c57fd24b7fd2e07fd21973e107b10fd311fd386fd22cfd2813e1fd1fc30fd35fb1b1f3803e1f,0xd20230b1b1033fd2032e11b21b23e10b1102e13e1232e33e10b1b103e11b371fd24cb31fd2e1b31b3701b3b310b31b3a000a0b310fd3121bc10fd340b3b3407f,0xd350b32b37120717400fd36cb3b3407fd375b37b377b40770b31100707003b3a7a03c3b3c3b3c3b3c3b30b3b30b31b3ab31b3a0b380fd314f29fd22df290fd34,0x1b3b3404b9b3300030fd62a88400b3b304fd376b34b344b40fd6558840b3b1b10b00b10b0b100b03b32842203c3b3c3b3c3b3c3b30b3b30b31b3ab31b3a0b380,0xfd315f2df2dfd2820fd342b3b3404fd351b32b34420fd62b88400fd36db3b3404b9b3300030880b3b1b100b10b1003b3b18b1031dfc31fd24ddf1c0df1dfc3b3,0x1dfdfb31dfdfb31dfab31dfa1df1dfc01b414fd343b31b34114fd354b32b34124fd62c18414c04fd373b34b344b44434dfab334a4a4884b31184b3484b3480b3,0xb18b1b30c3b3f0bb3c3b3b4b3c5b34b3c5c3b31b3ab31b3a4b38b3c0b4b4f0bc5fd344b3b34c54fd35ab33b34c534fd62d8844c5b34b3c5b4c53b32b33424884,0xb344c5b34c54b380b3b18b1b30c3b3c3b3c3b3b4b30007040e2a010a0e1c0b4b4c00004040e2204020e140e140400030b1030e340ec303002e1d2ecad2e0ad2e,0x12ea32a232a2e34fd36eb34b344bc4fd37ab34b344b4488422284b3484b3480b3b18b1b302e11b31b3b31b34b31b3c1b31b3ab31b3a1b31b32ea322232e54fd3,0x6fb34b344f0a4fd37db33b3443488422284b3484b3480b3b18b1b302e11b31b30007010e2a010a0e12ea322232e50004040e24040e32220e8303001d6e1b31fd,0x2e2b31b3c1b31b3b31b3b32b3ad62b3a1b31b3c1d6c1d64c1d6b34d64ad63b3ad634c1d684d64fd370b3b3444fd381b34b344b44884b3d218b38b380b3b18b1b,0x301b31b31b31b3b31b3b31b3b31b3ab31b3a1b31b3f011f0714fd345b3b3414fd35db32b34124fd62f18414f014b3b34e1a4ab33b3a4344884b3118b38b380b3,0xb18b1b30161616160e110e1a010a0e1fd3191bc10e140e120b2020e1b20e240e1b20b20eda03030ac3b3f11b3c3b3c3b3bab3b3bab31b3ab31b3a4b38b3fd31c,0xf11fd0a0f11bafd346b3b34ba4c0b33b34ba34fd6308844bafd371b3b34ba42b33b32ba34884b344bab3bab380b3b18b1b30c3b3cfb3c3b3c3b30e4a010a0e1f,0xd31dcffd22ecf0e140e130b1030e140e240e14040e340e4b90e4220300302c3b3c3b3c3b3c3b30e4a010a0e1fd31ed8d8fd2830e140e1204020e140e240e130b,0x1030ed30300b26b26b26b263e10e4a010afd31fcfd8cf3e1430e1b10e120b1023e1430e1b10e1b10b1003e403303331cbfd0751fd24ecb1c0cb1cbc01cb1cb1c,0xb1cbc01b41fd33ffd34e14fd4801fd638fd6391b1fd0eb1c044b4c0fd656cbb1b4c04b1b14bcb2bcb2c0b2b4b23e10b1b10c0b4b4c03e1fd48130fd63bb1b1f9,0x103e1c030b1b103e12e11b61b61b61b61b61b62edfd36a44bcfd65eb1b1bc4b1b142e11b21b21b21b21b11b22edfd36b44b4fd661b1b1b44b1b142e11b21b23e,0x10b1102e13e1232e33e10b1b103e1f01e0f04f79f04f7ac1e0fd388f7bfd38ec3fd3c9c3fd2a7f7bfd66b7fd671b2fc2b2fd58a7c1bfbfc1e0f01e0c1c1fd389,0xfd38ac1fd484fd483c1fd66cfd66dc1fd1a1fd1a0c1f04f04bff04f04bff04bff04bff04bff04bffd38cf01fd4b6f01fd66ff01fd1d3f01fd38dfd38ffd1eefd,0x4d133d233b73e2fd57c3e1b7e1fd38bd6fd22fd60fd390d6fd1a3fd1a2d6b7e70fd391fd1d40]) qt_cfg qt_l6 qt_n6 rfl (by decide +kernel)
def qt_x7:=t16 qt_d7
set_option maxHeartbeats 0 in
theorem qt_n7:237=qt_d7.length:=by decide +kernel
def qt_d8:L2:=[[y0i,y1,y0,y2,y4,y3],[y6,y1,y0,y2,y4],[y6,y1,y0,y2,y4,y3],[yo,y1,y0,y2,y4,y3],[ys,y1,y0,y2,y4,y3],[yh,y1,y0,y2,y4,y3],[yi,y1,y0,y2,y4,y3],[yv,y1,y0,y2,y4,y3],[yE,y1,y0,y2,y4,y3],[yB,y1,y0,y2,y4,y3],[y0k,y1,y0,y2,y4,y3],[yg,y1,y0,y2,y4,y3],[yf,y1,y0,y2,y4,y3],[yV,y1,y0,y2,y4,y3],[y1,y7,y0,y2,y4,y3],[y1,y9,y0,y2,y4,y3],[y1,y9,y0,y2,y3],[y1,y0,yk,y2,y4,y3],[y1,y0,y2,y0x,y4,y3],[y1,y0,y2,yb,y4,y3],[y1,y0,y2,y4,y3g,y3],[y1,y0,y2,y4,yA,y3],[y1,y0,y2,y4,y3,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt_l8:LN true qt_T 8 qt_d8:=lSF (nl:=237) (nx:=qt_x7) (dH qt_P 1570 88 [0xab9a1f3912121fd25f1f267c01c07fd26a137fd1861f4773ae4f36aaf38ae6b9ae2f481bc1f37f2e14f5b17f531b1f511f4944bc7b1b177b1b17f35f20f20fbc,0xf6cf6efd258f5afd0e7f50fc1f8bfd0ecf3cfd0eafb822f20f8df20f88f20f66f20fd1a6f20f672fbb2fbdf8f2f3ffad2f4cf90f2ff3bb1f39b2ab1ab2fd243b,0x9e0b1f89f96c0b1c0fc2fd269b134fd187b1f3443222fd0d322b2fd0d5b2fbab2f27b24b2b9f8eb1f20b1f51b9f20f682fb52f92f3024fd1b52b9f6cb9f6e2e1,0xb9f4344f64b9fd0e4b1f6bb1f8ab9f40b9f91b1fc5b1f60b9f80b1f26b2ab1ab2fd242b1f89f622b12fcafd25eb9e0b134fd188b1f3d43b1c0c0fd0f5b2fa3b2,0xf98b2c0b2f95b24b2b9b1fd075b1b9fd075f9ac0c0f54f83fbf44fd1b6fa4b9fd0fbb1b1f8ab9f7144c0b9b9b1c0b9c0b9b9b1fd100b1b9fc6333a3a3fd24133,0x32333fd25c333c0333fd2673e2f61f9db2f72b2f5db2f63b23e10b1b10f9bfd10bf41fce3e1fd1b730fd10ab1b1f6003e1fd1de30b1b103e3b9ac0a1c012121f,0xd164aaa13c0c0fd189fd2831c0e03fd1801b9c0c0fd276fd1961c0e0b9fd26dae1fcfaac0aeac0f7f1b4c01f45fcd1f86f8c1fd201fd2021fbaf881c0fc8b4c0,0xb4c0c0fd203b4c0b4c0f70f73f63fd1f0b4c0c0ab4ac0fd14fc0c0fd160222b43c0fd18ab4c0c03b4b9c0f7ab4c0c0b9bc22f01c0fc9b4b4c0c0bcf01bcf01bc,0xf01bcf01c0c02e1c0f5cf852fd1bbfd1ba2fd208fd2092fb5fbb2c0b4c0b4c0b4c0b4fb0f52f41fd1f13e1aa3a33fd23afd23b3332333fd24f33c03e4fd278fd,0x1973e1b9fd268bcf01bcf01c0f65b4b4c0c03e10f01bc0c0b4b4c03e1fd1be30fd121fc0f64f3b03e2c030b4c003e1a2ae1222c0222fd1762322fd18cfd2852e,0x13fd1772e1fd279fd1982e1b9fd264a2ae6fcfae2fd1a7ae2f36a2edf74bcfd1dfbcfd210bcfa3bcf93f9ff72fd1f2222a2a2f5f2e2fd1602322fd18dfd2862e,0x13fd1752e1fd27afd1992e1b9fd2622e11c11c11c11c11c11c12e3c02e9fd12ec0fa5c0fd21bc0f54c0fd12ffd130fcefd1f3333a3a3fd230332333c0333fd25,0x333fd16b3e1fd27bfd19a3e1b9fd25d2e11c11c13e10c1102e13e2232e33e10fd133fa403e1a2ae11f58c1c01c0c1f5713c1fd18f1fd1a3c131b9c1fd27c1f3,0x9c1b9ae12aaaf55ae9fc32bc2fd13efd13f2fd1c0fd1bf2fd22bfd22c2fd0d3fb82f69bcfd1e2bcfd22dbcfd0f5bcfd141f6af9dfd1f4ac0a1f5812121fb2aaa,0x13f01fd1901fd1a4f0131b9f01fd27d1f26f01b9af55ae5c0ae3fd1a8ae2f38afd145fbe1c0fc91fd147fd1481fd1c2fd1c11fd234fd2351fd0d5f8d1fa2fc4c,0xfd1e3c0f65fd236fd237c0f98c0fd20df94f82f5dfd1f5a3a3332333fd223333c0333fd225aaa333fd27e333b9ae93ae3fd1521bc13e1fd1c530fd1531f27f6,0x603e10bcf9503e1f6df58f04afd19bafd12afd12bfd12cfd12df04afc322f04fd145fbec0c0f7ff04fd152f04fd1a9f04fd23ff04f48f04c0e0222fa83fcbfd1,0x92fd1affd1b0f5e3fd247b9fd24cfd27ff7ef89fd222b922c0e022fa7f4a2f77fd1c72fd248fd2492f68f672fd15dc0fd1e5c0fd24ac0f9ac0f97fd161f9bfd1,0xf6333a3a3fd2143fd2163afd13eb72b7fd147b7f45b7333b73fd1ac330b7f37b733f87333c0333fd21f3e3fd280333b9fa72f5c23233fac3fb7330fd1662f92f,0xbd2333f6f3fd1e8330f99f830333fd16e333fd1f73b7fd19cfd213fd2153fd13fb72b7fd148b7fcdb7fd240b7f2eb7facfb7fd1d83fa93fd21e3fd16c3fd221f,0x4a2f852fd253fd1652f30f8f2f75fd16dfbffd20ef69f2cf74f2c333a3fd2063afa2fc4c0c0fc8f2c33f2c3330f2cf49033323fd20c33fd15dc0c0fd12e3e1fd,0x1d130fd254fd178f43f4c033fb43e3fd281333b93c03e20c0f71033fd1793332e11b41c12fd1502f442a222a2a1c11c11c11c122c02ef20c02c0b4c0b4c0b4c0,0xb4223fd1812e1fd1effd1ee2322b9fd26e2e1fa6fd10122faffd183fd10bfd1f8fd1417f937f947f707333a3fd10f3a3e10770f97faffb0fd12f33323fcc3e3f,0xd1d630b9e0f910333c03fd1113e30b9b903e2b933b9fd1843e12e11c11c134132fd1572a222a141c12e1323223e22e334432fd17e2e2c0fd26544fd20f2f872f,0xd1d8343422b9fd2722e1fd10dfd10c22bcc3bcc3c0b4b4c33443c3f564a4c0c3abc44c3c0b4b4c03f6f44fd1dc3c0fd173424c0c02fd256fd25a44f90fd2203c,0x34c03e2c044b44fb4c034344b94c04fd10e4b9f6ab2f9fb2f82b2f73b23b2430b1b100f81b1ab1f470afd161fd183f52fd1303fd16e44fd1dd30fd25bb1b1fc,0x500fd174b12b1f34023fd17944fd1ed30fd266b1b1fd10000fd17fb1c0b1f3d0c033b9fd184330b90b9b9333]) qt_cfg qt_l7 qt_n7 rfl (by decide +kernel)
def qt_x8:=t16 qt_d8
theorem qt_n8:23=qt_d8.length:=rfl
def qt_d9:L2:=[[y1,y0,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem qt_l9:LN true qt_T 9 qt_d9:=lSF (nl:=23) (nx:=qt_x8) (dH qt_P 44 116 [0xf38af51af48af35af37afadaf8daf47af2ef7ef39f5bf53f49f8bf2ff3ff36f66f27f68f34f3cf40f5af8af80f26f8ef8ff3dfb5f89f60f50f88]) qt_cfg qt_l8 qt_n8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem qt_L:Lw true qt_R qt_T 10:=lSr qt_B qt_l9 (by decide +kernel)
def z_T:=0x54ffcccc5ff48888
def z_R:L1:=[0,1,2,3,4,5]
def z_E:L3:=[(0,2,3),(1,1,3),(2,16,20),(3,16,24),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem z_B:bOK z_T z_R z_E=true:=by decide +kernel
def z_Z:List SD:=[(0xcccccccccccccccc,9,[5,2,3,0,4],false),(0xf0f0f0f0f0f0f0f,9,[1,4,0,5,3],false),(4294967295,10,[1,4,0,3,2],false),(0xff00ff00ff00ff00,8,[1,2,5,4,0],false),(0x3333000033330000,6,[2,5,0,3],false),(0x505000005050000,4,[1,3,5],false),(0xf0f00000f0f0000,5,[1,0,3,5],false),(0x505050505050505,7,[1,4,5,3],false),(0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false),(0xc000c000c000c00,5,[0,4,5],false),(0x5555000055550000,5,[1,2,3,5],false),(0xf000f000f000f,7,[5,1,4,0],false),(0x2222000022220000,4,[5,2,3],false),(4294901760,6,[1,3,2,0],false),(0xf000f000f000f000,5,[1,5,4,0],false),(0xc0c00000c0c0000,4,[0,3,5],true),(4026593280,4,[1,4,0],false),(0x55005500550055,5,[4,1,5,2],false),(0x1111000011110000,4,[2,3,5],false),(2863311530,6,[1,4,2,3],false),(0x8888000088880000,4,[5,2,3],false),(0x5000500050005,4,[1,4,5],false),(3435973836,7,[0,4,2,3],false),(0xc000c000c000c000,4,[5,0,4],false),(16711935,6,[2,1,4,0],false),(0xc0c0c0c0c0c0c0c,7,[5,3,0,4],false),(858980352,4,[2,3,0],false),(2290649224,4,[4,2,3],true),(3233857728,4,[4,0,3],false),(983055,4,[1,0,4],false),(0x202020202020202,4,[4,3,5],false),(72340172838076673,4,[4,3,5],false),(572662306,4,[4,2,3],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_Z_ok:∀ s∈z_Z,SP true z_R z_T s:=zC (mS (w:=2) z_B qr_B qr_L (by decide +kernel)) (zC (mS (w:=0) z_B qs_B qs_L (by decide +kernel)) (zC (mS (w:=0) z_B qt_B qt_L (by decide +kernel)) (zC (mS (w:=8) z_B qq_B qq_L (by decide +kernel)) (zC (mS (w:=16) z_B qb_B qb_L (by decide +kernel)) (zC (mS (w:=16) z_B q8_B q8_L (by decide +kernel)) (zC (mS (w:=16) z_B qg_B qg_L (by decide +kernel)) (zC (mS (w:=0) z_B qm_B qm_L (by decide +kernel)) (zC (mS (w:=1) z_B qf_B qf_L (by decide +kernel)) (zC (mS (w:=10) z_B q5_B q5_L (by decide +kernel)) (zC (mS (w:=16) z_B qp_B qp_L (by decide +kernel)) (zC (mS (w:=0) z_B qm_B qm_L (by decide +kernel)) (zC (mS (w:=17) z_B q0_B q0_L (by decide +kernel)) (zC (mS (w:=16) z_B qh_B qh_L (by decide +kernel)) (zC (mS (w:=12) z_B qa_B qa_L (by decide +kernel)) (zC (mS (w:=18) z_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=12) z_B q2_B q2_L (by decide +kernel)) (zC (mS (w:=0) z_B qn_B qn_L (by decide +kernel)) (zC (mS (w:=16) z_B q8_B q8_L (by decide +kernel)) (zC (mS (w:=1) z_B qf_B qf_L (by decide +kernel)) (zC (mS (w:=19) z_B q0_B q0_L (by decide +kernel)) (zC (mS (w:=0) z_B q9_B q9_L (by decide +kernel)) (zC (mS (w:=2) z_B qj_B qj_L (by decide +kernel)) (zC (mS (w:=14) z_B q3_B q3_L (by decide +kernel)) (zC (mS (w:=0) z_B ql_B ql_L (by decide +kernel)) (zC (mS (w:=2) z_B qk_B qk_L (by decide +kernel)) (zC (mS (w:=16) z_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=3) z_B q6_B q6_L (by decide +kernel)) (zC (mS (w:=6) z_B q4_B q4_L (by decide +kernel)) (zC (mS (w:=0) z_B q1_B q1_L (by decide +kernel)) (zC (mS (w:=1) z_B q1_B q1_L (by decide +kernel)) (zC (mS (w:=0) z_B q1_B q1_L (by decide +kernel)) (zC (mS (w:=1) z_B q1_B q1_L (by decide +kernel)) ((zN))))))))))))))))))))))))))))))))))
def z_C:List (Nat×L3):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,2,4)]),(1,[(2,1,4)]),(2,[(0,1,3)]),(2,[(0,1,4),(2,1,3)]),(2,[(2,1,3)]),(3,[(3,1,3)]),(4,[]),(0,[(3,1,4),(3,2,4)]),(2,[(0,1,3),(2,1,4)]),(2,[(2,1,3),(2,1,4)]),(5,[]),(6,[]),(7,[(2,1,3)]),(8,[(2,1,2)]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(7,[(0,1,3)]),(11,[(2,2,3)]),(7,[(2,1,3),(0,1,3)]),(11,[(0,2,3)]),(15,[]),(4,[(0,0,2)]),(16,[]),(2,[(2,1,3),(2,1,4),(2,2,6)]),(4,[(0,0,2),(1,1,4)]),(11,[(1,2,3)]),(3,[(3,1,3),(1,3,4)]),(2,[(0,1,3),(2,1,4),(3,2,6)]),(4,[(2,0,2)]),(2,[(2,1,3),(2,1,4),(1,2,6)]),(17,[(2,0,3)]),(2,[(2,1,3),(0,1,3),(2,1,4)]),(2,[(2,1,3),(2,1,4),(1,2,5)]),(0,[(3,2,4),(2,3,5),(3,1,4)]),(2,[(2,1,3),(2,1,4),(2,2,5)]),(4,[(0,2,3)]),(4,[(3,2,3)]),(4,[(3,0,3)]),(3,[(0,1,3)]),(0,[(0,1,4),(3,2,4)]),(2,[(2,1,3),(0,1,4),(1,2,5)]),(2,[(2,1,2),(0,1,4),(2,1,3)]),(0,[(0,2,4)]),(0,[(0,1,4),(0,2,4)]),(11,[(2,1,2)]),(18,[]),(2,[(0,0,1),(2,1,3)]),(19,[(2,1,3)]),(11,[(0,1,2)]),(2,[(2,1,3),(0,1,3),(0,0,1)]),(20,[]),(3,[(2,3,4)]),(2,[(0,1,3),(2,1,2)]),(2,[(2,1,2),(2,1,3)]),(3,[(3,1,3),(2,3,4)]),(2,[(2,1,3),(0,1,3),(2,1,2)]),(8,[(0,1,2)]),(2,[(0,1,4),(0,1,3),(2,1,2)]),(2,[(2,1,3),(2,1,2),(1,4,5)]),(2,[(2,1,3),(2,1,2),(2,2,5)]),(2,[(2,1,3),(2,1,2),(1,2,5)]),(2,[(0,2,3),(2,1,5),(2,1,3)]),(17,[]),(3,[(1,3,4)]),(21,[]),(13,[(2,1,2)]),(2,[(0,1,2),(2,1,3)]),(3,[(0,3,4)]),(3,[(0,3,4),(2,0,5)]),(2,[(0,1,2),(2,0,5),(2,1,3)]),(3,[(0,3,4),(2,0,5),(3,1,3)]),(3,[(3,1,3),(0,3,4)]),(2,[(2,1,3),(0,1,3),(0,1,2)]),(2,[(2,1,3),(0,1,2),(1,2,5)]),(2,[(3,2,3),(2,1,5),(2,1,3)]),(2,[(2,1,3),(2,2,4)]),(0,[(3,1,3),(3,2,4)]),(4,[(3,0,2)]),(2,[(2,1,3),(1,2,4)]),(2,[(2,0,2),(2,1,3)]),(2,[(2,1,3),(0,1,3),(2,0,2)]),(11,[(2,1,3)]),(0,[(3,2,4),(2,3,5),(3,1,3)]),(0,[(3,2,4),(2,3,5)]),(2,[(2,1,3),(2,0,2),(2,2,5)]),(2,[(2,1,3),(2,0,2),(1,2,5)]),(22,[(2,1,3),(2,0,4)]),(23,[]),(7,[(2,1,3),(1,0,4)]),(12,[(1,0,1)]),(4,[(1,0,1)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(11,[(2,1,3),(1,2,4)]),(4,[(1,0,3)]),(24,[(3,0,2)]),(3,[(1,2,4),(2,0,5)]),(23,[(1,0,1)]),(3,[(2,0,4),(1,2,5)]),(2,[(0,0,2),(2,1,3)]),(2,[(2,1,3),(0,1,3),(0,0,2)]),(11,[(0,1,3)]),(11,[(3,0,2),(0,1,3)]),(3,[(3,2,4),(0,0,5)]),(2,[(2,1,3),(0,1,3)]),(2,[(0,1,4),(0,1,3)]),(2,[(0,1,3),(1,2,5),(2,1,3)]),(19,[(0,1,3)]),(2,[(2,1,3),(1,4,5)]),(2,[(2,1,3),(2,2,5)]),(2,[(2,1,3),(1,2,5)]),(7,[]),(0,[(3,1,4)]),(2,[(2,1,4)]),(8,[]),(2,[(2,1,3),(2,1,4),(3,2,3)]),(2,[(2,1,3),(2,1,4),(0,2,3)]),(0,[(3,1,4),(0,2,4),(1,3,5)]),(0,[(0,1,4)]),(2,[(0,1,4)]),(2,[(2,1,3),(2,3,4)]),(2,[(2,1,3),(2,1,2),(2,3,4)]),(1,[(2,0,1)]),(3,[(2,0,3),(1,4,5)]),(3,[(0,0,3),(1,4,5)]),(19,[(2,1,2)]),(0,[(3,3,4),(0,1,4)]),(3,[(3,3,4)]),(11,[(3,2,3),(1,0,4)]),(2,[(0,1,4),(1,1,2)]),(2,[(0,1,2),(2,0,5),(2,1,4)]),(2,[(2,1,3),(3,2,3)]),(0,[(0,2,3),(3,1,4)]),(2,[(2,1,3),(0,2,3)]),(2,[(2,1,3),(0,2,3),(2,0,2)]),(25,[(3,2,3),(0,1,3)]),(2,[(0,1,4),(2,0,2)]),(0,[(3,1,3),(0,4,5)]),(26,[]),(2,[(0,0,2),(2,1,4),(1,2,6)]),(27,[]),(2,[(3,1,3)]),(0,[(2,2,4)]),(0,[(2,2,4),(1,1,5)]),(2,[(3,1,3),(1,4,5)]),(2,[(3,1,3),(2,0,5)]),(19,[]),(2,[(1,1,3)]),(2,[(1,1,3),(3,4,5)]),(0,[(0,2,4),(3,1,4)]),(2,[(2,1,4),(0,1,3),(2,2,6)]),(0,[(0,2,4),(2,3,5),(3,1,4)]),(2,[(0,1,3),(2,1,4),(1,2,5)]),(2,[(2,1,4),(0,1,3),(2,5,6)]),(2,[(2,1,4),(0,1,3),(1,5,6)]),(2,[(2,1,4),(0,1,3),(2,2,5)]),(4,[(1,0,2)]),(2,[(0,1,3),(2,1,4),(1,2,6)]),(4,[(2,0,2),(1,3,4)]),(13,[(2,2,3),(1,1,4)]),(2,[(2,1,4),(0,1,3),(0,2,5)]),(0,[(3,1,3),(0,4,5),(0,2,4)]),(0,[(3,1,4),(0,2,4),(0,3,5)]),(2,[(2,1,4),(0,1,3),(2,2,4)]),(2,[(1,2,4),(0,1,3),(2,1,4)]),(2,[(0,1,3),(0,0,1)]),(2,[(0,0,1),(1,4,5),(0,1,3)]),(2,[(0,1,3),(2,0,5)]),(11,[(1,1,3)]),(25,[(0,1,3)]),(2,[(2,1,2),(0,1,3),(2,2,6)]),(2,[(2,2,3),(2,1,5),(0,1,3)]),(2,[(0,1,3),(0,1,2)]),(2,[(0,1,2),(2,0,5),(0,1,3)]),(2,[(0,1,3),(2,2,5)]),(0,[(0,2,4),(2,3,5)]),(2,[(0,1,3),(1,2,5)]),(2,[(0,1,3),(2,2,4)]),(0,[(0,2,4),(3,1,3)]),(2,[(1,2,4),(0,1,3)]),(2,[(0,1,3),(2,0,2)]),(22,[(0,1,3),(2,0,4)]),(24,[(2,1,3)]),(11,[(2,1,3),(1,0,4)]),(7,[(0,1,3),(1,0,4)]),(0,[(0,2,4),(2,3,5),(1,0,1)]),(11,[(1,0,3),(2,1,4)]),(2,[(2,0,2),(1,4,5),(0,1,3)]),(2,[(0,1,3),(0,0,2)]),(2,[(1,2,3),(0,1,5),(2,1,4)]),(2,[(2,1,4),(0,1,3),(2,2,3)]),(2,[(2,1,4),(0,1,3),(1,2,3)]),(2,[(2,1,4),(0,1,3),(1,3,5)]),(3,[(3,3,4),(3,1,3)]),(2,[(0,1,3),(2,0,3)]),(2,[(0,1,3),(2,2,3)]),(2,[(0,1,3),(1,2,3)]),(9,[(2,0,1),(1,2,3)]),(25,[]),(28,[]),(1,[(0,0,1)]),(2,[(0,0,1),(2,1,4)]),(2,[(2,1,4),(2,0,3)]),(2,[(0,0,3),(2,1,4)]),(2,[(2,1,4),(3,2,5)]),(2,[(2,1,2),(2,1,4)]),(2,[(2,1,4),(2,1,2),(3,3,5)]),(2,[(2,1,4),(2,1,2),(0,3,5)]),(2,[(2,1,4),(2,1,2),(2,2,5)]),(8,[(2,1,3)]),(13,[(1,1,2)]),(2,[(2,1,4),(1,1,2),(3,3,5)]),(2,[(0,1,2),(2,1,4)]),(13,[(2,0,3),(2,2,3)]),(7,[(2,1,2),(2,1,3)]),(13,[(2,0,3),(0,2,3)]),(2,[(2,1,4),(0,1,2),(3,3,5)]),(2,[(2,1,4),(0,1,2),(0,3,5)]),(2,[(0,1,2),(2,1,4),(1,2,6)]),(2,[(3,2,3),(2,1,4)]),(2,[(1,2,3),(2,1,4)]),(2,[(3,2,3),(2,1,5),(2,1,4)]),(2,[(2,1,4),(2,2,3)]),(0,[(3,2,3),(3,1,4)]),(2,[(2,2,3),(2,1,5),(2,1,4)]),(2,[(0,2,3),(2,1,4)]),(2,[(2,1,4),(0,2,3),(2,0,2)]),(4,[(0,2,3),(1,0,3)]),(28,[(0,1,2)]),(2,[(0,2,3),(2,1,5),(2,1,4)]),(2,[(2,1,4),(0,2,3),(3,3,5)]),(2,[(2,0,2),(2,1,4)]),(2,[(2,0,2),(2,3,5),(2,1,4)]),(2,[(2,1,4),(2,0,2),(2,3,5)]),(4,[(2,0,3)]),(2,[(2,1,4),(2,0,2),(1,3,5)]),(2,[(2,1,4),(2,0,2),(0,3,5)]),(0,[(3,1,4),(2,3,5)]),(1,[(2,0,2)]),(2,[(2,1,4),(2,0,2),(2,2,5)]),(2,[(0,0,2),(2,1,4)]),(2,[(2,1,4),(0,0,2),(0,3,5)]),(2,[(2,1,4),(2,3,5)]),(2,[(2,1,4),(3,3,5)]),(2,[(2,1,4),(1,3,5)]),(2,[(2,1,4),(0,3,5)]),(2,[(2,3,4),(2,1,5),(2,1,4)]),(2,[(2,1,4),(2,0,5)]),(2,[(2,1,4),(0,0,5)]),(2,[(2,1,4),(1,2,5)]),(2,[(2,1,4),(2,2,5)]),(7,[(2,2,3)]),(7,[(1,2,3)]),(29,[]),(1,[(2,1,3),(2,1,4)]),(2,[(2,1,4),(0,2,5)]),(2,[(2,2,4),(2,1,5),(2,1,4)]),(2,[(2,1,4),(2,3,4)]),(2,[(2,1,4),(2,1,2),(2,3,4)]),(2,[(2,1,4),(1,3,4)]),(2,[(0,1,4),(2,0,3)]),(2,[(1,1,2),(3,4,5)]),(2,[(2,1,4),(2,2,4)]),(2,[(1,2,4),(2,1,4)]),(2,[(1,1,4)]),(2,[(1,1,4),(3,3,5)]),(2,[(1,1,4),(0,3,5)]),(2,[(1,1,4),(0,0,5)]),(2,[(0,0,1),(0,1,4)]),(2,[(0,1,4),(2,1,2)]),(2,[(0,1,4),(1,2,3)]),(2,[(1,2,3),(0,1,5),(0,1,4)]),(2,[(2,3,4)]),(2,[(2,3,4),(2,0,2)]),(2,[(2,3,4),(2,0,1)]),(30,[]),(2,[(2,0,1),(2,0,2),(2,3,4)]),(31,[]),(2,[(2,3,4),(0,0,1)]),(2,[(2,1,2),(2,3,4)]),(0,[(3,1,2),(3,3,4)]),(2,[(2,1,2),(2,0,5),(2,3,4)]),(3,[(2,3,4),(2,0,5)]),(3,[(2,3,4),(0,1,3)]),(2,[(2,3,4),(2,1,5),(2,1,2)]),(2,[(1,1,2),(2,3,4)]),(3,[(1,3,4),(0,0,5)]),(2,[(1,1,2),(0,0,5),(2,3,4)]),(3,[(1,3,4),(0,1,3)]),(3,[(2,0,4),(2,3,5)]),(2,[(2,0,2),(2,1,5),(2,3,4)]),(2,[(2,3,4),(2,1,5)]),(2,[(2,3,4),(2,0,5)]),(2,[(1,3,4)]),(2,[(1,3,4),(2,0,2)]),(2,[(1,3,4),(2,0,1)]),(2,[(2,0,1),(2,0,2),(1,3,4)]),(2,[(1,3,4),(0,0,1)]),(2,[(1,3,4),(2,1,2)]),(0,[(3,3,4),(1,1,2)]),(2,[(2,1,2),(2,0,5),(1,3,4)]),(2,[(1,3,4),(1,1,2)]),(2,[(1,1,2),(0,0,5),(1,3,4)]),(2,[(2,0,2),(2,1,5),(1,3,4)]),(2,[(2,0,1)]),(2,[(0,0,1),(1,4,5),(2,0,1)]),(32,[]),(0,[(0,3,4)]),(0,[(3,3,4)]),(2,[(3,2,3),(2,0,1)]),(8,[(2,0,1)]),(2,[(2,0,1),(2,0,2),(3,2,3)]),(2,[(2,2,3),(2,0,1)]),(2,[(1,2,3),(2,0,1)]),(2,[(0,2,3),(2,0,1)]),(2,[(2,0,1),(2,0,2),(0,2,3)]),(2,[(2,0,1),(1,4,5),(0,2,3)]),(2,[(2,2,4),(2,0,1)]),(0,[(3,1,3)]),(2,[(1,2,4),(2,0,1)]),(2,[(2,0,1),(2,0,2)]),(2,[(2,0,2),(1,4,5),(2,0,1)]),(2,[(2,0,1),(2,3,5)]),(2,[(2,0,1),(1,3,5)]),(2,[(2,0,1),(1,4,5)]),(2,[(0,0,1)]),(2,[(0,0,1),(2,3,5)]),(2,[(0,0,1),(1,3,5)]),(2,[(0,0,1),(1,4,5)]),(2,[(0,1,2),(0,0,1)]),(2,[(0,0,1),(3,2,3)]),(2,[(0,0,1),(2,2,3)]),(2,[(0,0,1),(1,2,3)]),(2,[(0,0,1),(0,2,3)]),(2,[(0,0,1),(2,2,4)]),(2,[(0,0,1),(1,2,4)]),(0,[(1,3,4)]),(2,[(2,0,3)]),(2,[(0,1,2),(2,0,3)]),(2,[(2,0,3),(2,1,5)]),(2,[(2,0,3),(1,4,5)]),(2,[(0,0,3)]),(2,[(0,1,2),(0,0,3)]),(2,[(2,0,4)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(2,1,2),(0,0,2)]),(0,[(3,3,4),(1,1,5)]),(2,[(2,1,2),(1,4,5)]),(2,[(2,1,2),(2,0,5)]),(2,[(3,1,2)]),(0,[(2,3,4)]),(0,[(2,3,4),(1,0,5)]),(2,[(3,1,2),(2,3,5)]),(0,[(2,3,4),(1,1,5)]),(2,[(3,1,2),(1,4,5)]),(2,[(3,1,2),(2,0,5)]),(2,[(1,1,2),(3,3,5)]),(2,[(1,1,2),(0,3,5)]),(0,[(1,3,4),(3,1,5)]),(2,[(1,1,2),(0,0,5)]),(2,[(0,1,2)]),(2,[(0,1,2),(2,0,2)]),(2,[(0,1,2),(2,0,5)]),(7,[(3,0,3)]),(7,[(1,0,3)]),(7,[(1,0,3),(3,2,4)]),(7,[(1,2,3),(1,0,4)]),(7,[(1,2,3),(3,0,4)]),(7,[(3,0,2)]),(2,[(3,2,3)]),(0,[(2,2,3)]),(2,[(3,2,3),(0,0,2)]),(2,[(3,2,3),(2,1,5)]),(2,[(3,2,3),(2,0,5)]),(2,[(2,2,3)]),(0,[(3,2,3)]),(0,[(3,2,3),(2,4,5)]),(2,[(2,2,3),(2,1,5)]),(2,[(1,2,3)]),(2,[(1,2,3),(0,1,5)]),(2,[(1,2,3),(3,4,5)]),(2,[(0,2,3)]),(0,[(0,2,3)]),(2,[(0,2,3),(2,0,2)]),(2,[(0,2,3),(2,1,5),(2,0,2)]),(2,[(0,2,3),(2,1,5)]),(0,[(0,2,3),(2,4,5)]),(2,[(0,2,3),(2,0,5)]),(2,[(2,2,4)]),(0,[(3,1,3),(2,4,5)]),(2,[(2,2,4),(2,1,5)]),(2,[(2,2,4),(2,0,5)]),(2,[(1,2,4)]),(2,[(2,0,2)]),(2,[(2,0,2),(2,1,5)]),(2,[(2,0,2),(2,3,5)]),(11,[(3,0,2)]),(11,[(1,0,2)]),(2,[(2,0,2),(1,3,5)]),(22,[(2,0,3),(2,1,4)]),(2,[(2,0,2),(1,4,5)]),(22,[(2,0,2),(2,1,4)]),(11,[(0,1,2),(3,3,4)]),(8,[(2,2,3)]),(8,[(1,2,3)]),(2,[(0,0,2)]),(2,[(0,0,2),(2,1,5)])]
def z_t:Tb:=(z_C.map (mC true z_Z),[],[[]],[3,7,11,15,18,20,21,22,23,24,25,26,27,28,30,34,35,38,39,42,43,46,47,48,49,50,51,52,53,54,55,58,60,62],[0,1,2,4,5,6,8,9,10,12,13,14,16,17,19,29,31,32,33,36,37,40,41,44,45,56,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem z_tp:TP true z_R z_T z_t:=mTP (cG z_Z_ok (by decide +kernel)) (by decide +kernel)
def z_PM:L1:=[8,128,2048,32768,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,1073741824,17179869184,34359738368,274877906944,549755813888,4398046511104,8796093022208,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def z_QM:L1:=[1,2,4,16,32,64,256,512,1024,4096,8192,16384,65536,131072,524288,536870912,2147483648,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,72057594037927936,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def z_C16:=t16 z_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem z_cfg:DC true z_R z_T z_E z_t 416 416 1073741823 34 30 1073741824 (oL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) z_PM z_QM z_C16 K0:=mDC z_B z_tp (by decide +kernel)
def z_P:L2:=[[10,20,119,18,16,24,22,17,15,23,122,19,30,25,89,28],[33,21,44,1,0,14,46,52,56,53,51,64,9,2,121,38],[26,36,7,95,126,3,27,133,100,99,5,130,13,58,113,120],[208,45,70,115,43,47,12,29,102,154,72,103,207,73,65,76],[205,40,228,94,78,146,285,314,157,197,136,109,206,85,165,127],[50,97,49,59,164,144,61,35,8,134,137,163,218,373,62,213],[138,145,34,48,268,55,283,257,212,190,101,79,217,125,195,4],[60,6,427,260,98,71,110,75,221,425,429,494,246,353,419,422],[32,431,433,531,481,484,495,478,329,423,420,426,166,430,499,492],[498,479,483,254,160,269,220,277,428,439,518,487,474,488,497,522],[521,527,39,279,118,116,227,276,424,417,418,421,432,434,436,502],[453,143,457,463,467,471,485,514,159,148,11,140,315,112,239,332],[333,416,105,438,486,449,512,461,458,459,460,507,466,504,476,517],[513,528,491,505,500,503,515,519,191,526,529,469,326,533,542,565],[316,253,233,369,440,435,444,443,441,442,445,450,462,318,468,508],[482,509,489,454,510,480,523,475,88,544,147,569,561,596,74,185],[608,281,248,371,180,409,187,352,312,437,451]]
def z_d5:L2:=[[y2n,yx,yK,y4,0xffff0000f0f00000,y5],[y2n,y1,y1z,y0,y3,y4a],[y1H,y1,y59,y0,y2,y3],[y0A,y0b,y1,y0,y1L,y3],[y0A,yv,y1,y0,y1L,y3],[y0A,y2j,y1,y0,y1L,y3],[y0A,y2j,y1,y0,y4w,y3],[y0A,y5m,y1,y0,y4,y3],[y0A,y5l,y1,y0,y4,y3],[y2W,y3G,y0,y4,y3,yq],[y1F,0xbbbbbb00b0b0b0,y1,y0,y2,y3],[0xff00ff5fa055aa,y8,y1,y0,y3,yq],[y5y,yp,y0,y4,y3,yq],[y8,yp,y0,y4,y4l,yq],[y8,yp,y0,y4,y4k,yq],[yx,y1,y0m,y4,0xffff0000fff40000,y5],[y1,y0,0xcfcfcccc80cf88cc,y4,y3,yq],[y1,y0,y2,y4t,y3,y2t],[y3G,y0,y1k,y4,y3,yq]]
set_option maxHeartbeats 0 in
theorem z_l5:LN true z_T 5 z_d5:=lSF (nl:=0) (nx:=[]) (dH z_P 5 10 [0xbab1b1b4be]) z_cfg (LN0 true z_T 4) rfl rfl (by decide +kernel)
def z_x5:=t16 z_d5
theorem z_n5:19=z_d5.length:=rfl
def z_d6_0:L2:=[[5177412,y0A,yW,y1,y0,y4,y3],[11512490,y1Z,y8,y1,y0,y3,y5],[11512490,y8,y1,y0,yb,y3,y5],[11512490,y8,y1,y0,y4,y3,y5],[251921412,y1,y0,y2,yS,y3,y5],[y2n,y0b,yx,y1,y4,y3,y5],[y2n,yx,yK,y4,y3,y5],[y2n,yg,y0R,y0,y3,y5],[y2n,y1,y1z,y0,y3,y5],[1157562368,y2Q,y1,y0,y2,y3,y4c],[y1H,y1G,y05,y1,y0,y2,y3],[y1H,yd,y1,y0,y2,y3,y1i],[y1H,y05,y1,y0,y2,y3,y4d],[y1H,y05,y1,y0,y2,y3,y1i],[y1H,y05,y1,y0,y2,y3,y1h],[y1H,y1,y0,y2,y4,y3,y1i],[y5Q,y0A,y8,y1,y0,y4,y3],[y5Q,y0A,yW,y1,y0,y4,y3],[y5Q,y0A,y1,y0,y2,y4,y3],[y0A,y1G,y8,y1,y0,y4,y3],[y0A,y1G,yW,y1,y0,y4,y3],[y0A,y1G,y1,y0,y2,y4,y3],[y0A,y0b,y1,y0,y4,y3],[y0A,yv,y1,y0,y4,y3],[y0A,y8,y1,y0,y1L,y4,y3],[y0A,y2j,y1,y0,y4,y3],[y0A,y2j,y1,y0,y4,y3,y5],[y0A,yW,y1,y0,y1L,y4,y3],[y0A,yW,y1,y0,y4,y4w,y3],[y0A,yW,y1,y0,y4,y3,y1g],[y0A,y1,y0,y2,y1L,y4,y3],[y2W,yd,y8,y1,y0,y3,yq],[y2W,y2Y,y8,y1,y0,y3,yq],[y2W,y44,y1,y0,y4,y3,yq],[y2W,y8,yp,y0,y4,y3,yq],[y2W,y1,y0,y3t,y4,y3,yq],[1593857792,y1,y0,ym,y4,y3,y2u],[1600061440,y8,y1,y0,y4,y3c,yq],[3138108160,y8,y1,y0,y4,y3,y5],[4110415092,y05,y1,y0,y2,y3,y5],[y1G,y8,yx,yK,y4,y3,y5],[4282646528,y1,y0,y2,y0W,y3,y2t],[y1F,y1,y0,y2,yb,y3,y1f],[y1F,y1,y0,y2,y4,y3,y1f],[y1F,y1,y0,y2,yS,y3,y1h],[y1F,y1,y0,y2,yS,y3,y34],[y1F,y1,y0,y2,yS,y3,y1g],[y1F,y1,y0,y2,yS,y3,y1f],[4294243572,y1,y0,y2,yS,y3,y5],[4294246396,yx,y1,y0m,y4,y3,y5],[y0d,y8,y1,y0,y1k,y3,yq],[y1Z,y8,y1,y0,y3,y5,y36],[y1Z,y8,y1,y0,y3,y5,y34],[0xbbbbbb00b0b0b0,y1,y0,y2,yS,y3,y5],[0xbbffff00b0f0f0,y1,y0,y2,y0W,y3,y5],[yd,y8,y1,y0,yb,yq],[yd,y8,y1,y0,y1k,y3,yq],[yd,y8,y1,y0,y4v,y3,yq],[yd,y8,y1,y0,y3,yq,y4b],[0xff00005fff0000,y8,y1,y0,y4,y3,yq],[y2Y,y8,yp,y0,y4,y3,yq],[y2Y,y8,y1,y0,yb,y3,yq],[0xff00ff00f400fc,yx,y1,y0m,y4,y3,y5],[0xffffff00a0aaaa,y8,y1,y0,yb,y3,yq]]
set_option maxHeartbeats 0 in
theorem z_l6_0:LN true z_T 6 z_d6_0:=lSF (nl:=19) (nx:=z_x5) (dH z_P 234 88 [0xf6d2c0b3b30f3df16fd0def16f16fd0dfb4f86b4e0f16e1b4e5c8b4e0bab4babab4b4f3bccb4e19898b4b488bab188f6eb1b1b488f00101007f6fb98f01f31ba,0xb4f16f4ef31bab4f16f31bab4f16f0183f018f4ebbf01ccccf87f43babab4b488f058baba8e1f05f01f05f4fbabab4b48e1baba8e1cc8f43ccccf44f70babab4,0xb48e1baba8e1c8cccc8f70f44cc8baf318f6d88f01f4f8b1b14b4f45f37b1f16b1e0b4f45f3e8f5db1b1b4f458f3fb1bab4f458f71b1b1b4f45b182b101b9f16,0xb3f50000f0ff51b4dbc0bed8b3f5095545c5c58b144b1e084b1f45b44c48ccb0f318f20f205f0a8f20f205c4]) z_cfg z_l5 z_n5 rfl (by decide +kernel)
def z_d6_1:L2:=[[0xffffff00a0aaaa,y8,y1,y0,y4,y3,yq],[y44,y1,y0,y1k,y4,y3,yq],[y5H,yx,y1,y4,y3,y5,y35],[0xb0b03030b000300,yx,y1,y0m,y4,y3,y5],[y40,y1,y0,yS,y3f,y3,y5],[y40,y1,y0,yS,y3,y5,y1h],[y5y,y1,y0,y4,y3,yq],[y8,yx,y1,y4,y3,y5,0xffffffff000f0000],[y8,yx,y1,y4,y3,y5,0xffffffff0f000000],[y8,yx,yK,y4,y3,y5,y1g],[y8,yp,y0,y1k,y4,y3,yq],[y8,yp,y0,y4,y3c,yq],[y8,yp,y0,y4,y3,yq,y2r],[y8,y1,y1z,y0,y3,y5,y4a],[y8,y1,y0,yb,y3,y5,y36],[y8,y1,y0,yb,y3,y5,0xffffffffff0a0000],[y8,y1,y0,yb,y3,y5,y2s],[y8,y1,y0,yb,y3,yq,y2s],[y8,y1,y0,yb,y3,yq,y2r],[y8,y1,y0,0xff000000ff5f0000,y4,y3,yq],[y8,y1,y0,y1k,y3,yq,y2r],[y8,y1,y0,y4,y4v,y3,yq],[y8,y1,y0,y4,y4l,y3,yq],[y8,y1,y0,y4,y4k,y3,yq],[y8,y1,y0,y4,y3,y5,y36],[y8,y1,y0,y4,y3,y5,0xffffffffbb0bbb00],[y8,y1,y0,y4,y3,y5,y2s],[y8,y1,y0,y4,y3,yq,0xffffffffa0afaaaa],[y8,y1,y0,y4,y3,yq,y4b],[y8,y1,y0,y4,y3,yq,0xffffffffafa0aaaa],[y8,y1,y0,y4,y3,yq,y2s],[0xf0f0f0f0f040404,y1,y0,y2,yS,y3,y5],[yx,y1,y0m,0xf4f4fcfcfff4fffc,y4,y3,y5],[yx,y1,y0m,y4,y3,y5,0xffffffff0b000300],[yx,y1,y0m,y4,y3,y5,0xfffffffffff4fffc],[0x44ff444440f04040,y05,y1,y0,y2,y3,y5],[y05,y1,y59,y0,y2,y3,y5],[y05,y1,y0,y2,y3,y5,0xffffffff040f0404],[y5m,yW,y1,y0,y4,y3,y5],[y5l,yW,y1,y0,y4,y3,y5],[yW,y1,y0,y4,y3,y5,0xffffffff004f0044],[yW,y1,y0,y4,y3,y5,0xffffffff4f004400],[y1,0xbbbb3333b0b03030,y0m,y4,y3,y5,y35],[y1,y0,y3t,y1k,y4,y3,yq],[y1,y0,y2,0xf0f0f0f0fff4f4f4,yS,y3,y5],[y1,y0,y2,y4t,y0W,y3,y5],[y1,y0,y2,y0W,y3,y1h,y2t],[y1,y0,y2,0xff444444f0404040,yS,y3,y5],[y1,y0,y2,yS,y3,y5,0xffffffff0f040404],[y1,y0,y2,yS,y3,y5,0xfffffffffff4f4f4],[y1,y0,ym,0xff00ff00a000a800,y4,y3,y2u],[y3G,y0,y4,y3,yq]]
set_option maxHeartbeats 0 in
theorem z_l6_1:LN true z_T 6 z_d6_1:=lSF (nl:=19) (nx:=z_x5) (dH z_P 155 39 [0x8b1b128c4f72f16f0afd177b620d8c4b1b4b1b1f0fc4f5dc4b1c4b1228822b0b0b4b488f528f6e038c4b122f315b1f378b1b122b1f3f4c4f525b1037011b12b1,0xf45b4b18b182b1f45b4b18c48c48dfdf2b6fd1782b6f4607330c8f6f78f4e8f6df0cf0bf0c2f0b93f47f473b3c0bec0b4e1f31f31b1b1f31f31b4e3f31f31b1b,0x1b4b1b1b4e5beb4e3b1b4b1b4f72b1f3eb1b4e1]) z_cfg z_l5 z_n5 rfl (by decide +kernel)
def z_d6:L2:=(z_d6_0 ++ z_d6_1)
theorem z_l6:LN true z_T 6 z_d6:=(LNa z_l6_0 z_l6_1)
def z_x6:=t16 z_d6
set_option maxHeartbeats 0 in
theorem z_n6:116=z_d6.length:=by decide +kernel
def z_d7_0:L2:=[[y2n,y8,y1,y0R,y0,y3,y5],[y2n,yW,y1,y0,y4,y3,y5],[y2n,y3J,y1,y0,y4,y3,y5],[y2n,y1,y0R,y0,y3,y5],[y2n,y1,y5a,y0,y4,y3,y5],[1157562368,y2Q,y1,y0,y2,y3,y5],[y1H,yd,y05,y1,y0,y2,y3,y5],[y1H,yd,y1,y0,y2,y3,y5],[y1H,y05,y1,y0,y2,y4,y3,y5],[y1H,y05,y1,y0,y2,y3,y5],[y1H,y1,y0,y2,y4,y3,y5],[y0A,y8,y1,y0,y4,y3],[y0A,y8,y1,y0,y4,y3,y5],[y0A,yW,y1,y0,y4,y3],[y0A,yW,y1,y0,y4,y3,y5],[y0A,y1,y0,y2,y4,y3],[y0A,y1,y0,y2,y4,y3,y5],[y2W,y8,y1,y0,y4,y3,yq],[1594840320,y8,y1,y0,y4,y3,y5],[1600061440,y8,y1,y0,y4,y3,yq],[2298448008,yd,y1,y0,y2,y3,y5],[2408548488,y8,y1,y0,y4,y3,y5],[2937039360,y8,y1,y0,y4,y3,y5],[3473918976,y8,y1,y0,y4,y3,y5],[y1G,y8,yW,y1,y0,y4,y3,y5],[y1G,y8,y3J,y1,y0,y4,y3,y5],[y1G,yx,y1,y2,y1I,y3,y5],[y1G,yx,y1,y0m,y4,y3,y5],[y1G,y05,y1,y0,y2,y3,y5],[y1G,yW,y1,y0,y4,y3,y5],[y1G,y1,y0,y3o,y4,y3,y5],[4282646528,y1,y0,y2,y0W,y3,y5],[y1F,y1,y0,y2,yb,yS,y3,y5],[y1F,y1,y0,y2,yb,y3,y5],[y1F,y1,y0,y2,y4,yS,y3,y5],[y1F,y1,y0,y2,y4,y3,y5],[y1F,y1,y0,y2,yS,y3,y5],[4282712012,yx,y1,y2,y4,y3,y5],[4282712012,yx,y1,y2,y1I,y3,y5],[4294901760,y20,y8,y1,y0,y3,y5],[4294901760,y8,y1,y0R,y0,y3,y5],[y5P,yv,y1,y0,y2,y4,y3],[y5P,y1,y0,y2,y4,yA,y3],[y6,y5G,y1,yI,y4,y3,y5],[y6,yv,y1,yI,y4,y3,y5],[y6,y1,yI,y4,yA,y3,y5],[y6,y1,yI,y4,y3e,y3,y5],[y0d,y8,yr,yV,y0,y3,y5],[y0d,y8,yx,y1,y4,y3,y5],[y0d,y8,y1,y0,y4,y3,y0J],[y0d,y8,y1,y0,y4,y3,yq],[y0d,y3Y,y1,y0,y4,y3,y5],[y0d,yW,y1,y0,y4,y3,y5],[0xf000a000f000a,y0a,y1,y0,yb,y3,y5],[0xf0a0a000f0a0a,y0a,y1,y0,yb,y3,y5],[0xfaaaa000faaaa,y8,y1,y0,y4,y3,y5],[0xfcccc000fcccc,y8,y1,y0,y4,y3,y5],[0x4f0044004f0044,yW,y1,y0,y4,y3,y5],[y20,y8,y1,y0R,y0,y3,y5],[y1Z,y8,y1,y0,yb,y3,y5],[y1Z,y8,y1,y0,y4,y3,y5],[y1Z,y8,y1,y0,y3,y5],[yd,y8,yp,y1,y0,yb,y5],[yd,y8,y0q,y1,y0,yb,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l7_0:LN true z_T 7 z_d7_0:=lSF (nl:=116) (nx:=z_x6) (dH z_P 2206 83 [0x9957751f00919b49b498fd10598989898989898989988988b4b4bab188f00b1b1b488c88ba77ba0b4b40c8e28e1ba99c88e1c3c38c388babab4b48e1c882200c,0x88889e1c8888c388c3b4ba88babab4b48e19f319ba9f009f009b49c8fd105e0888baf0099baf4eb4b4f31ccba88bab1f00f31bab1f00f00b4b4f00e088f00fd1,0x6b1f00e0b1f00b488b4b1f00b4f00f16b1b188f0088229811989899b4b4bab18b489f009988c388c3b1b48988f00f00be77be0d2d201fd195fd1951f00e0f3e,0xcdf00e0f3ef2af00cece3003c7f5df08f37f08c7ce000f08c747740bbbb01991ce00f00f37cdfd068cef08fd068f08f08cee1f87f87cecec20330cecef46f08f,0x8f50f08f08377303307c8c87ce00cef3fcdcecef08f3ff08f08cee1f52f08cece27720b9b90b899b81fd068bbbbce11f0000f00f46cdcee1f87f87cecef08f0,0x8fd068f08cece8e2ccbae1b4e1f71f87f87fa98e5ba8e2b488f888e4b4e1bae18e3b4e18e7c38000ccc32772033013318008e1ba8b4f018e1cccc8e3bae1b4e1,0x88ccf87faacc8e2cc8bae1b4e1f47fabf86fac8e5ba8e2b488fad8e7b4e1bae18e3b4e18e7cc8ba77ba0b4b40f2fc8c8f2f8008e1ba8b4fae8e1cccc8e2bae1b,0x4e188ccfaff73cc8e1bae1b4e188f0a888f72f05f05fd1be8e1b4e188ba888bae18e5b4888b4e18e6f5e8e927720b9b90b8f01668b8b81bbbb1800888ba888ba,0xe1b48b4e18f018e4cccc88ccf05fcecc8e1b1c4888c4b1f892b1e0c4c422c4c4b4b4c4c4f45bec4e088f74b1b1c4c4fcff8af0ff0fc4fb0c4fd1bfc4b1b1fd1c,0xc38111b1c32772033013318118e1b18b1b1888b18e1bab1b1b488b1b18882282b0b02b4e1c4b1b1c4f758e1b08b48e3b0b0b4b488f75888c700c74bbbb40bbb,0xb01991d200f00d2d2fd06fd2fd06ffd06fd2e1c322c32772033013318228e6babab4b48e1c322c3277203301331822888b18e2bab1b1b48e1c311c3277203301,0x33181183e388bab133833388c888c8181b1c3faa181b1f3200cdcd0beb6b6bed7dfd7dfd7f04cd00cdf09f09cdcdc4c4d7f04cde1f3df3d0cdcd02b6b62dff8b,0xdff0bdfdfcd00cddff38cddfcdcdc8cddff0ccde1dfe0f0a06f0af2f600be77be03307337f2f00cd3311f08c2f50c2cdcd3cdf2f88f5fba77ba0b4b40ccccf2f,0xcdc8c811ccf73cdccf2fcdccc8c8ccba77b10b1f7607b1fd19b7b1b1cd00b199fd19acde099fd19cb1cdb1b199b1bec0c0be0fd198333cd003993b1e2f77ce,0xcdcdb1e0f77d8b1b30b300b3d3f2ef2ed8f8cd8f8dd81c0c010f2e111cd019911cd000d81cd00b1f8dcef2ed8cde1fd0c2d8f2ecdd8f2ed8d8cdcdb30b300b3c,0x2f2ef2ed8cdcdfb1d8f8ed827720f2eb9e0cd0b899b81cd000f2e1b100b1f8ecef2ed8cde1fd0c2d8cdcdd8f05f05d8cdcdb3c0c0b30fd0bdb3e0cd00b3fd20c,0xf4fb3d8d8cd00cdf78cef2ed8cde1f8fd8cdcdd8f78d8d8cdcd0cdc402b6b622fd176fd1762c4cd000f0ac4cd00cdf09f09cde5fd176f0acdcdf0af09f09f04c,0xdcd0cdcd0beb6b6bedffd176fd176dff0af04cd00cdf09f09cde0f04cdcdf04f04cdcdfd176f0acdcdf0af09f09f04cdcd3b1b5394494774f5133f51b18e2b1b,0x18e1bab1b1f51b1888f009f001811957751f00f001b4e1b18e5f008b4b4baba88f00f00b4b4b1888f026f0568f02b0babab00b4b40f058e1008baba888f058e3,0xf216f056babab0bab0ba880b40b4888f058f058e40080d60d6e233bac8b6b63e3c8c8d600d6c8f01c8f013c8fb2c8c83c83d6d6c8f01d6d6030bae03ba33ba33,0xba33303d6033ba003c83c8333ba3c83bae03baba3ba030ba3e1ba3ba3ba33ba3c83030d6baba33ba3ba003f013f013dddd3dd030dd3e1fb23ba3ba33b63b6c83,0x33d63dddd33dd3dd003f013f013b35fd0eb33433d233b355bac8b443ba443444fd0ecfd0eb4ba3bac450dddd02f094b64422b4b4f0955f3df60f09f3dbaddb44,0xc4b4b4c444dddd44ba4c4524420b4b4088f0f556f21f216c48884e2884b152442b1b4b1b488b155b1f90b1f20448b1b188844b18444884f91b1c4524420b4b40,0x8b5b556f21f21617b51114447b54c88ba77ba0b4b4088c88c8f01c8cc18811188baba8e1b555b5950b49045b55556b196b544bbb5bb44b54b555b5950b49045b,0x55556b196b544b5e044b5414222b5124b22033028b544221422b511c3f21f21c3b58b5b54e48b54130c90312772133113338111300311c3f01f01c3833383e1b,0xaba3833383c88ba77ba0b4b40888008c8fd208c8ccc88883788baba8e115511b5b21459b49b415519b19b19aaab5444b5b589474b5b4a8ab53b5f51b5444b5b1,0xb5b115511b5b210330451551dbf40f6fdbb5444b5b54c04b588b5b4f51b5b54b5fb3b5fd0a7122124b220330428b54e1221221c3f92f43c3b584b54e48b5b4f5,0x1b5b58b54b5fd0c9b5fd0a7444b54e1f51b4b4f514144b51fd0a7f79f6efd0a74e18e14448e14e684e18e1f51b4f51b48e155b21513515b6b050005b2191884b,0x20e314b24b2b216e100b2b24b26600551b51945b5c59c59989449903301f27c516c5b1f7ac5c566c5dc]) z_cfg z_l6 z_n6 rfl (by decide +kernel)
def z_d7_1:L2:=[[yd,y8,y5e,y1,y0,y3,y5],[yd,y8,yL,y1,y0,yb,y5],[yd,y8,y1,y1z,y0,y3,y5],[yd,y8,y1,yK,y0,yb,y5],[yd,y8,y1,y0,y18,y5],[yd,y8,y1,y0,y4,y3,yq],[yd,y8,y1,y0,y3,yq],[yd,y0a,y1,y0,yb,y5],[yd,yx,y1,y2,yb,y5],[yd,yx,y0g,y2,y3,y5],[yd,y05,y1,y0,y2,y3,y5,y1i],[yd,y1U,y0,yI,y3,y5],[yd,y1,y0I,y0,y2,yb,y5],[yd,y1,y1z,y0,y2,y3,y5],[yd,y1,y0,y08,y2,yb,y5],[yd,y1,y0,y2,yb,y0J],[yd,y1,y0,y2,y3,y5,y1i],[yd,y1,y0,y1N,yb,y5],[yd,y1,y0,ym,yb,y5],[yd,y1,y0,yI,yb,y5],[yd,y0g,y0,yI,y3,y5],[y2Y,y8,y1,y0,y4,y3,yq],[y44,y1,y0,y4,y3,yq],[0x40f0404040f0404,y05,y1,y0,y2,y3,y5],[y5H,yx,y1,y0m,y4,y3,y5],[y2o,y0q,y0,y4,y3,y5],[y0b,y8,yx,y1,y4,y3,y5],[y0b,y8,y1,y0,y4,y3,y0J],[y0b,y8,y1,y0,y4,y3,yq],[y0b,yW,y1,y0,y4,y3,y5],[yv,yW,y1,y0,y4,y3,y5],[0xf00aaaa0f00aaaa,y8,y1,y0,y4,y3,y5],[0xf0400000f040000,y1,y0,y2,y0W,y3,y5],[y40,y1,y0,y2,yS,y3,y5],[y3Z,y8,y1,y0,yb,y3,y5],[y8,yr,y0R,y0,y3,y5],[y8,yx,yK,y4,y3,y5],[y8,0x444f4444444f4444,y1,y0,y4,y3,y5],[y8,0x4f4444444f444444,y1,y0,y4,y3,y5],[y8,yp,y1,y0,y0Y,y4,y5],[y8,yp,y0,y4,y3,yq],[y8,yg,y0R,y0,y3,y5],[y8,0xa0afaaaaa0afaaaa,y1,y0,y4,y3,y5],[y8,y5e,y1,y0,y4,y3,y5],[y8,0xa5a5aaaaa5a5aaaa,y0,y4,y3,y5],[y8,y1,y1z,y0,y4,y3,y5],[y8,y1,y1z,y0,y3,y5],[y8,y1,0xafa0aaaaafa0aaaa,y0,y4,y3,y5],[y8,y1,yK,y0,y0Y,y4,y5],[y8,y1,0xbb0bbb00bb0bbb00,y0,y4,y3,y5],[y8,y1,y0,0xf00fff00f00fff00,y3,y5],[y8,y1,y0,y0Y,y4,yR,y5],[y8,y1,y0,0xf0ffaaaaf0ffaaaa,y4,y3,y5],[y8,y1,y0,y18,yb,y5],[y8,y1,y0,yb,y4,y3,yq],[y8,y1,y0,yb,0xff0a0000ff0a0000,y3,y5],[y8,y1,y0,yb,y4q,y3,y5],[y8,y1,y0,yb,y3,yq],[y8,y1,y0,y1k,y4,y3,yq],[y8,y1,y0,y4,y4q,y3,y5],[y8,y1,y0,y4,0xfff0aaaafff0aaaa,y3,y5],[y8,y1,y0,y4,y3c,y3,yq],[y8,y1,y0,y4,y3,yq,y2r],[y8,yK,y56,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l7_1:LN true z_T 7 z_d7_1:=lSF (nl:=116) (nx:=z_x6) (dH z_P 2336 62 [0x4e3b5b514144944144103301001d1b1b1d14b4485531c51b2c51b6c5e00591b218c544000c5030e11c5333716e1007cbc576695e1775459b49b4959b19b19914,0x1477894141b4b48803301001d1b1b1d1551b51945999c59c54489b29c6c603301b5b5168b1644b2b24474449e14414b219e14474449e14414b219e14e1b24e47,0xe1b1e17e142252442b1b4b1b488b15b1fb4b1fd1f5448b188484e48b4b1b1b4b18f7a888fd1d8b1fd1bfb144484e1b1b4b1b48f7a5b1f61b1fd1d94e38e1b484,0x448e14e684e18e1b4e18e1b5e099b5990e356e1b5b59b50e1b5e16e10e1b5e16e10e5b5e10e1c5c5f04c5e4005f09f04f09f040ef00c5ef20c4d7c4d7b7e34e4,0xb7f04b7f09f04f09f04b7e144b7444b7e54e4b7b6e14e2b74e1b7e1f2af08f37c74b743e1fd05a3e17393373353e14e674e93e1ba3e27d997997979b1e1b6b0b,0xbb6b2b00e3b6b0660e1199113316e15775459b49b45775959b19b14141c5777c570dada017711001c7b1b1c77997b40bbb5bbc40e7b4019911f27be16b4be6c5,0xe10e1c5e10056e10e1c5e56e10e9c5e16e5fd06acdf08f08fd06af2acdcd4da4da0da0dacdcd19191010cef379e10e19e10056e10e19e1c5e16e10e99e16e53e,0x10e13e10003e10e19e1bce16e10e93e16e53e30030003e10053e10e1b3b33b3e4c5b1c5b10e3b30e4b3e19e1b3e1444b7b73b7e07e1b73b73e1b7e17e3b7b74b,0x77e1b7b744b7ed7e1b7e1b1b1888b1b1f202b1f20f20b1b122b1b4b1f45b1e088f53b1c4fd103b1f05b1e1f05fd103f93fd1ddb1e1fd1c0b1b4b4bef48b1b4e0,0x888b1e1b4e0b1b4b1b4e2bab1b1beb4b488b4b4babeb1b1b4b1b1b4b48e1b4b4beb4e388b1b4f49b1f8ab1b48b487e30330c87700ddc8f94c8f08777c8777ddd,0xd77dddfd6f222dfb6e0df22dfdddfdfd600d6dff95dff0ad6dfd6e1dff0bdfe1f0bdfd6d6fb5f0bd6d6aaa9e7aaa9e1dce19e1aadcdcb1b1b4b1e09e1dce3b1e,0x19dc9e5b1e1c440d6c402c45b65522c4e044c4f62c4f3dbad6b45b4c4e055baf70d6c4555bac4425520b4c4088c4446f02c4688c48558f02555858b142552b1b,0x4b1b488b144b1fb6b1f20558b188b18558b1555858c4b1c88ba77ba0b4b4088c88c8f01c8cc833811888f01f88baba8e2300038a77a0b4b40778008c8f01c8cc,0x8bbbb8b8b8888f01f5eaa8a8815222c412112033015222711522c411c3f02c4c388c48558f025e28589c09c00330933bb3bbbb9b19b1c0c039333c19333b3c0b,0x3b30b3b30f4ab3e0c000d6d8f96f4fd8b3e1d6c0b3f4ab3e0d6f7bb3993b25115033015513b2b2dbb19db55335355b1955337ae17b3e05b4e3555b4e1ccb47b3,0xa7b3b35557a7a7a7ab3e45b33b3e1b4ebc6e3222b4e1222b4e1f44b4c6ef00b4e32e1b4e1c6e3f3dfb7fd1c8f3dc6e110dd01c8033c8377277223321333dd111,0x1c3f01f01c3fd0603dde0330d603c80c8b3e2f01c8277221121d6000b313003c3f01f01c3b3e0c8b3d6d6b3d6b214174228b274737bab221212417b23b2b21,0x17ba7b1472724b2474b242e38e1b48e22228e1b0e5222b0e1b4e18e1b4e18e3fd1eaf54fb0f938f978e15e3b45b4e1555b4e1f4eb45e3b35e5c4b4c4b45e1b44,0xc4f10c4ccb4e91212499b54424b22033042b544421221c3b1b1c34b44448b541212499b54424b22033042040021221c3b1b1c34b44448b542e19e52229e1b4e1,0x9e12e1b1e19e18e1b1e1989e58e15912125999558921215b45e28033051152252711221c3b1b1c3c499c45989b19b195e195559598985559889f6d85e6b45e28,0x5e1c4b4c4b4515581b1fd1edc4b18e1b1b4b4b18e159121299558921215b45558033051125211221c3b1b1c359447444229b5b274744b473714c41b511b54441,0xb17b1744b4b40c80101b43b4b43e227272332fd0f2113331a117c3f98fb8c33b4b439e23391e49e1b433b49e18e1b1e193938383b13b131e39e18e1228b54422,0x44b27b477344c451b51b51444b17f02714212428b54b5448f02242b24e28030342040024112421c3f02f02c3b54558555989855155155b2598985edb0e1b2e1b,0x1f76f12b1555b2b25b1b0b0b1b2e1558b452425888552525e38c4b4b4c4c4b4b4c488b14c4fb9c4fba888b18f7ac4f55c4fd1dd5351b215e21510303553e1b2b,0x2dbf4bc4db551515e315158030355f2781551dbfd1f0c4db5e38e1b485585e18e15ea85e1c4b4b4c48e1b4e18f7a4c4f63c4f568e1c4c4fbbf49b18b18c4f91f,0xff0f2c42b1c4fd1eac4b4f45c4e188fbcb1b1c4fd1d8b1f99c4b18812125e121215803031512125581221c3fd1fac4c3588815212525e121215558030315121,0x25585112521c3f21f21c38b08b482828e12b02b188b08f97b0b0b4e3c4b1c4b188f758e2f758f38b1f05b1b1f05b18b18f38f542b12f31f45b1b1b4f55b1b1f9,0x9b1e1f9a8b18c4b12229e52229e1c6e19b49e12e1b1e19e1c6e59c69e5c6e1]) z_cfg z_l6 z_n6 rfl (by decide +kernel)
def z_d7_2:L2:=[[y0a,y1,y0,y0Y,y4,y3,y5],[yx,0x5454545454545454,y0m,y4,y3,y5],[yx,0x5544554455445544,y2,y1I,y3,y5],[yx,y1,y2f,y2,y3,y5,y49],[yx,y1,y2f,y2,y3,y5,y1g],[yx,y1,y2,y4,y3,y5,y49],[yx,y1,y0m,y4,0xfff4fffcfff4fffc,y3,y5],[yx,y1,y0m,y4,y3,y5,y35],[yx,y1,y0m,y4,y3,y5,y1g],[yx,y0g,y2,y4,y3,y5],[y2Q,y1,y0,y2,y3,y5,y4c],[y05,y1,y0,y2,0xf4fff4f4f4fff4f4,y3,y5],[y05,y1,y0,y2,y4,y3,y5,y1i],[y05,y1,y0,y2,y3,y5,y4d],[y05,y1,y0,y2,y3,y5,y1i],[y05,y1,y0,y2,y3,y5,y1h],[y2j,yW,y1,y0,y4,y3,y5],[0x4f4f444400000000,yW,y1,y0,y4,y3],[yW,y1,y0,y4,yA,y3,y5],[yW,y1,y0,y4,y3,y5,y1h],[yW,y1,y0,y4,y3,y5,y1g],[yV,y0,yI,y0E,y3,y5],[y2L,y0,y2,y4,y3,y5,0xffffffffaaaaaaaa],[y1,y0R,y0,y3,y5,0xffffffff0f0f0000],[y1,0xaf00ab00af00ab00,y0,ym,y3,y5],[y1,y2f,y2,y1I,y3,y5],[y1,y0,y3t,y4,y3,yq],[y1,y0,y2,y0j,y26,y3,y5],[y1,y0,y2,yb,yS,y3,y5,y1f],[y1,y0,y2,yb,y3,y5,y1f],[y1,y0,y2,y4,yS,y3,y5,y1f],[y1,y0,y2,y4,y3,y5,0xffffffff00aaccee],[y1,y0,y2,y4,y3,y5,y1i],[y1,y0,y2,y4,y3,y5,0xffffffffaa00eecc],[y1,y0,y2,y4,y3,y5,y1f],[y1,y0,y2,y0W,0xfff4f0f0fff4f0f0,y3,y5],[y1,y0,y2,y0W,y3,y5,y1h],[y1,y0,y2,y0W,y3,y5,y2t],[y1,y0,y2,yS,y3f,y3,y5],[y1,y0,y2,yS,y3,y5,y1h],[y1,y0,y2,yS,y3,y5,y34],[y1,y0,y2,yS,y3,y5,y1g],[y1,y0,y2,yS,y3,y5,y1f],[y1,y0,ym,yb,0xfff0fcfcfff0fcfc,y3,y5],[y1,y0,ym,yb,y2v,y3,y5],[y1,y0,ym,yY,y2v,y3,y5],[y1,y0,ym,y4,y3,y5,y2u],[y1,y0,ym,y4,y3,y2u],[y1,y0,ym,0xff50ff54ff50ff54,y3,y5],[y1,y0,y3o,y4,y3,y5,y1g],[y1,y0,yI,0xf4ff0000f4ff0000,y4,y3,y5],[y1,y0,yI,yb,y3f,y3,y5],[y1,y0,yI,yb,y3e,y3,y5],[y1,y0,yI,y4,0xfff40000fff40000,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l7_2:LN true z_T 7 z_d7_2:=lSF (nl:=116) (nx:=z_x6) (dH z_P 1808 69 [0x412521b87bb4b541141792424e20b40b44204002b556b1b16b5e142e4c6ed222b6e3c6e1b6e1f0be1c6e3f0ce3c6e3f0ce1c6e1b7e9f04b7e5b6e3d9b7e1b6e1,0xf04f09f09f04b7e3f22e1b7e3f04f09f04f09b7e1ced7cee10ce0cec4b6c4b6cecec4d7c4f0ad7f0acecedfe3cee00ce0c4c4f09f09cece0ce0cec4b6c4b6cec,0xef3df3dd7f04cecedff04f04dfce0ce0c4c4cee30f090ce2b62b6cecedfdf2df2dfcecec4d7c4f0a0ce0f380f3df0acee00ce0c4c4dddfdde0dfdfddddf22f0b,0xf22f222f222b62b6f2bb6f0bdff0bdfd6dfddddfd0f2f0bdde000ddf0af7cfd1d1f0af39f0bf39f39c8c8f16f16f39f64fd179f0bf16f16f0cf0cf16f162f0b2,0xb62b6f0cb6f0bfb5f39f39f0af0af0bf0ae0f39f39dff7cdff4cf16f16f390f390f0af0bf38f38cecec8c80ce0cef38f0c2b62b6cecef0bf7cf0bf57cecedff0,0xadff0afd103f0ace0ce0cddfb7e144b7444b7eb4e3b74e3b7b6e14e6b74e1b7e144d7f09d7f09b7e1f00f00f2af00f3ef00e0be7be70d20d2cdcdfd196f2a1fd,0x1961fd196cdcd1010cef3e7e1c87e1d67337e2d6703037c87d6c87700d6f08c8fd1c7c8cdcdf08f46c2f2f0f2f0cdf00f08c7f5dc70c70cd0f08c7cdcdbe7be7,0x3033cd337373cde00f2f033cdcdf08f08f3ff08e0cdcdbe7be70303cdcd7c87c8cd0f2f0cef3fc8711f08f52f9bc8c8fd20477fd0607e4373303037c8777c87,0xc8f16f16f390c8077c88ba77ba0b4b40888008ccf65f2fcc88c8811888faefadbaba8e2cc8bae1b4e1cce18e2cc8ef00b4e1bae18e3b4e18e718818108011b8b,0x888aaa7a78a0b40b477888008ccc8f01c8773311b8b88c2c28c28c8080808a77a7a7b4b40b40b488c8e18880807711ccfaff9c8c88ceccba7ba70b40b4cec8c8,0xccc8e1ce0c80ccc8b3e177b3b37e1b7b3e57b3a7b3b33b33e1d93e27b37b37aa7a97a7a3e5b1e17b0b0722c2c2b1b1b6e1babab0b0babab0e3babab1b1b4e38e,0x1b1babab18e1b4e18e3b1f00f00b18e5b1b4b4b18e8188188f008bce1b4e38998e2b1babab1bcea3bce39bc88bc8b1b4b4b1bc19bcbc189f0c8898e1c4e2b6c4,0xb6c4d7b6c4b6f040e1c4b6c4b6c4d7c4d70e4c4d7c4d7f04f09f09f040e3dfe10e1f04f09f04f090e1b4e2ba8e2bae28e3bae18b48b4e18e3b4e18e2288828e9,0xfbbf05fcff058e1575744c570b40b47f271df1778f027155101575556f02f02611f9df9dd8bec0d8d8f8dd3f9dd8cece5f2ebf5bfd8bf5bf5bfcece1919f9dce,0xd8e1bb0bb0cdf8df9df9dd8bec0cece0ce0d8d8f8ec227270b90b9b0b0b89b89b0b01bb1bbb1b9b1b9b0b0cdcd2b92b92b92b9cdcdb89b89cdcdf08f081f2a01,0xcd01010cef4627270b90b9b0b0b89b89b0b01bb1bbb0b9b0b9b0b0f9dd8cece2f2eb92b9d8b92b92b9ceceb89b89ceced8d81ce1bb1bbd8bb0bb0cdf8ec0e09,0x9c00303e1939393e1bb00bbb19b1993c0b1c099c03e10303393933393937f9eb1fd20d99fd1d6f16b1f3909033bec0bec00303cecef9ed83939b1b1d8b1f77b1,0xe0cecebb0bb0cdf77b3e4c0b3e1ddc00b30b3e1f4ab3f4ab3ddb3b399c000ddd8f9ffd1d0d8c0b3e0fd0c0c0e1fd0c0bec0e2fd0c1b3f16f160f7d0f7db3f7bb,0x3f39b3e0d8b3d837d8f8ff66f9ff4ffa0f16f16f390f390b3e1cecebef2ebec0bec0d80f7d0f7db3ceb3e3ceb1d8d3f8cd30d30ce0d8d3cee00ce0b3e1cecebe,0xf2ebec0bec0d80f7d0f7db3ceb3e1bbbbd8c2fb1c2060ce0f2e6ce0ce0b3b3f9dd8cecebef2ebec0bec0d8c00f7d0f7dceceb3f9fb3fd1ffceced8d8f78d8e0c,0xe0ce0cdf78bcbab033ba0303e2bc333bc333bc00363b13bcbab033ba03033bb33bc3bb3bc333bc00363b13bcbab033ba0303e2bc333bc333bc00363f213b1888,0xb1b0b0b1969622b1b4b4b10303228e268688b1e1bc3bc38e208088b0e188b0888b0b1b1b08e3b0b0b1b1882882b4b1b1b48e1b4e18e2288828e7fd212b1fd1c4,0xb18e13e19e13e18e1b1e13ef30bb333a9e13bc3e58e1ba797c8cec8ce090f7699fd19db1797fd19dce99b19e1ce090b197727277703c830d603d6d607070797b,0x37e299977707007b3b3b1e1b3e17b3e0c05b3535b3e25b35b3ddddb3b39b3e0c09b39b39c0003b19b19b3e0c05b3535b3e25b35b33dd7b37b3e0c09b33b37c00,0x3b13b1333c0327270b33b30dd0b33dd93330c00b30b39c09e15c057073c03e27b1e1]) z_cfg z_l6 z_n6 rfl (by decide +kernel)
def z_d7:L2:=(z_d7_0 ++ (z_d7_1 ++ z_d7_2))
theorem z_l7:LN true z_T 7 z_d7:=(LNa z_l7_0 (LNa z_l7_1 z_l7_2))
def z_x7:=t16 z_d7
set_option maxHeartbeats 0 in
theorem z_n7:182=z_d7.length:=by decide +kernel
def z_d8_0:L2:=[[4278211840,y1,y0,y2,y4,y3,y0J],[y5P,y1,y0,y2,y4,y3],[y0i,y0d,y8,y1,y0,y4,y3,y5],[y0i,yd,y1,y0,y2,yb,y5],[y0i,y0b,y8,y1,y0,y4,y3,y5],[y6,y0d,y8,y1,y0,y4,y3,y5],[y6,yd,y1,y0,y2,yb,y5],[y6,y0b,y8,y1,y0,y4,y3,y5],[y6,y5A,y1,y0,ym,y4,y3,y5],[y6,yv,y8,y1,y0,y4,y3,y5],[y6,yv,yr,y1,y2,y4,y3,y5],[y6,yv,y1,ye,y2,y4,y3,y5],[y6,yv,y1,y0,ym,y4,y3,y5],[y6,y8,y1,y0,y4,yA,y3,y5],[y6,yr,y03,y2,y4,y3,y5],[y6,yr,yV,y2,y4,y3,y5],[y6,yr,y1,y2,y4,yA,y3,y5],[y6,y1,ye,y2,y4,yA,y3,y5],[y6,y1,y0,ym,y4,yA,y3,y5],[y6,y1,y0,ym,y4,y2v,y3,y5],[y6,y1,y08,y2,y4,y3,y5],[y6,y1,y2,yI,y4,y3,y5],[y6,y1,y2,y1l,y4,y3,y5],[y6,y1,yI,y4,y3,y5],[y0d,y8,yr,y1,y0,y4,y3,y5],[y0d,y8,yp,y1,y0,y4,y3,y5],[y0d,y8,yg,y1,y0,y4,y3,y5],[y0d,y8,y0q,y1,y0,y4,y3,y5],[y0d,y8,yV,y1,y0,y3,y5],[y0d,y8,yL,y1,y0,y4,y3,y5],[y0d,y8,y1,yK,y0,y4,y3,y5],[y0d,y8,y1,ye,y0,y4,y3,y5],[y0d,y8,y1,y0,y0O,y3,y5],[y0d,y8,y1,y0,yb,y3,y5],[y0d,y8,y1,y0,y4,y3,yR,y5],[y0d,y1,yK,y0,y2,y4,y3,y5],[0xf000a000f000a,y0a,y1,y0,y4,y3,y5],[y0r,y0b,y8,y1,y0,y3,y5],[y0r,y8,y1,y0,yb,y3,y5],[y0r,y1,y0,ym,y4,y3,y5],[y1r,y8,y1,y0,yb,y3,y5],[y1r,yp,y0,y2,yb,y3,y5],[0xaaccee00aaccee,y1,y0,y2,y4,y3,y5],[y20,y8,y1,yK,y0,y4,y3,y5],[y20,y8,y1,yK,y0,y3,y5],[y20,y8,y1,y0,y2,y3,y5],[y20,y8,y1,y0,y3,y5],[0xf000fc00f000fc,y1,y0,ym,y4,y3,y5],[yd,y2X,y1,y0,y2,y3,y5],[yd,0xffcccc00ffcccc,y1,y0,y2,y3,y5],[yd,y12,y8,y1,y0,y3,y5],[yd,y12,y1,y0,y2,y3,y5],[yd,y2p,y8,y1,y0,y3,y5],[yd,yh,y8,y1,y0,y3,y5],[yd,yh,y0g,y0,y2,y3,y5],[yd,0xa0f0a0a0a0f0a0a,y1,y0,y2,y3,y5],[yd,y5I,y1,y0,y2,y3,y5],[yd,y0b,y8,y1,y0,y3,y5],[yd,yv,y8,y1,y0,y3,y5],[yd,yv,yp,y1,y0,y2,y3,y5],[yd,yv,y1,y0,y2,y3,yR,y5],[yd,y8,0xfff00000fff0000,y1,y0,y3,y5],[yd,y8,y03,y1,y0,y3,y5],[yd,y8,yp,y1,y0,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_0:LN true z_T 8 z_d8_0:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4328 13 [0xc42c4b6c4b6c42c40f0ff0fb4fd168c4b4f0ff0f00c42f0ff0fc4f0ff0f26e3060666f0f6c4d7c4cdc4f0fc4f0fc4e16e7f0fe1c4f0ff0fc46e5c4f0ff0fc46e,0xf10f0f6e80e16e50e58bab08b0b6b0b60ef008f8d8f770e94fd0c9f7a48f7944434b4143344114844f21fd1d144b1b1c4524420b4b4088fd0c9556f21fd0c96c,0x48884e488400b500c50e61009f630e11100d70e16f4b0e16f67c5e30e1c5e10056e10e1c5e37c5c576e10e9c5e16e55c4fd1ff5b5b555535b4153c155115b555,0xf02f9055b1b1c4425520b4c4088c4446f02c4688c48558f025e285883fd1d83334ba848313e1811338f018b13bc3ba3b00330333bcbc3f0136833383e1baba38,0x333830bf3000f54000c50e11003f550e111003000600063e100bf0bf03e100bf3e10030003e1bce16e10030ea3e56e13e35ba858bd183c13bc11338f028b133b,0xcbabcb00330bcbc3336f02bc688833bc338c8b4babcba8338bc83338ba8ba8b4331bc8393bce0338f028b1bcbabcb0033033bce00036f02bc6b4babcbabc8833,0x8bc3833bcc88bc8011333030bc113332aa28313e1bc11338f028b1bc300033bc3bc3033033bc30033363bc383e1bc338c83babc38333bc3030baba222ba2baba,0x2ba33ba3303d60b0333ba3e4ba003f3d3fd11c333d63f8f333d6babad6ba33ba3ba33baba3e2bafd11c3ba3030833b8833833b03ba303b403e1800363f023b4b,0xaba3e78f02383030333030bc3bc8ba8ba8333b83e2bc3bc338f028b1bc3bc30330033bc30033bc00363bc33babc3388333bc3e2c88bc3e12aa28313e1bc11011,0x333030bc11338f018b18333bc3bc303030333babc3bc33bc030383e2bc33bcbc030363bc3b7b72b72b7e1b6b7ef70b9b7b7b9b7ef4033b6b633b0e0b7e3b6e13,0xe1b7e33fb23f7eb7e3f7e3fd13f3b7e1b0b02b02b0e43b0e03b0b03b03b0b0333b0e13e1bad9ba3bab63d93d9d9b0e2d9b6d9b6d933b0b033b0b0b7b0e733ba3,0x3ba3b0b03b0b03ba3bab0b03b03b0fd1433fd1433b0e1ba222ba2baba2ba33ba030ba3e1dd3f8c333dd030ddbabaddba33ba3ba33b03b033ba3b6baba3e4ba33,0xba3ba003f3d3fd130333b88338030833b4baba3b033ba33030b43e683383800363f2138ba8ba8333b83e2bc3bc030333030bc3bc338f018b13babc3bc33bc380,0x3038333bc33303030bc3e2bc3bc00363bc38ba8ba83e683fd24dbc3bc338f018b13baba3b033ba38030383338333bc3e283bc00363f0130e5b900b90ef40b0e5,0xe3b0e1b4e70b9000b9b4e50e3b4e10e3f7ef0cf0cf7e0ef113ba3f11bae13ba3e1b9babab9f11b9ba33ba0e1bae10003ba3f8c3ba3f8f0e53babaf4d3babaf4,0xdc833c80e3f01c8f01c80e3f013f4d30edb900b90ea3888ba3b4e2baba33ba0e1bae10003e10e338fd139388b433b40b9000b9b4e10e3f013fd13930ef90baf1,0x1b6bab6fa1bab6bab60e1bab6bab6fb2fb1fb2f8e0e3fb2f4dfb2f4d0e3f4de10e1b3b33003ddf943e100237a7322033d4330033b3e03f013cc98ddfb39dd98b,0x4b43bab33b4b344334413e1dd11dd88ddb1f01ddb143434b3f784b3dddd3badd3b2b237a1224221b212f237a7ba220b4b4088b2e06fd0d6f236914188b288b2e,0x88dd33ba1ba333ba1144b1bafd0d6b1badd444848fd0d6bae03542234d2343422234b644220330333553f013cc4894b4433b434e231341484ba4f014b1434e3,0x34baba49594f6424429b49dc999559b19b194449489e2449844434b441134441184144b1f9144b1b14b44448841e1c114e333d23c131e13c13c11181114e1933,0xba1119b19b11141e6ba1e14e2f784e3fd0ee444ba3ba3b13fd0ee3b1babab1cb542214134a1222f304b644220b4b4088cb556fd0e0f306419184cb88cb4e3334,0x4ddfd1d0411344414ba4fd0e04b14dd444844fd0e04ba4b5b5277298f669f329c699b5e09b19b1949444b599b5448999b4b44488b4338811393311841b18b188,0x93bd3b63b03001d41333101033d43300333bdbd3f01363131383383334b44ddba383133133b1b4ddb13383b431113c13c13e11c11fd2121e13c13c19e2339131,0xe19e28b433b41e1418e1b1e11e18383b13b131e2cf1e18e111135c1b63c1c15303f0d3f0d301cf1e23dbc1fd0a13c1c1db98989338111cf1e49898ba33dd1e14,0x1ba88bab1fd0a1bab11e1b4383b13fd0a1311cf1e1b18fd0a18b5b527720b4f27088b5e0f278fd21c6fd0dbf276b588b54e5848ba8b4383881813138344b18fd,0xdb824429559f329c6949b5b559b19b1b27474e47b47374147491b511bb44411441b17b17444b54994b54b5e0427e142909b49990777999242b5b5969b199964,0x774a7a7b5b577b57b5a37444a7a7474744744b547474747b599b5b488b4b1e1b5fa09b599b59b59b18b181515595551115e6ba5e11141151e231e2441e15e193,0x3911199b19995e9ba3ba3b13b13b1e15558555ba111555f0d55501515550555b0555fd0c6555db5e1933ba1e141e19b19b15e11151115e5113111b03b03b13b6,0x31141e1b1b0b0b133bc303e20333933393e30303b0333b133363e19e13e2b03b0e1b1e13ef5093233329e13b03e5b1e15558555ba111555f0d55501515550555,0xb0555fd09e555db5e1bae11e141e1bae15e111151115e2b05e111f7d111b0e1b6fd09eb6fd09e1141e1b0e155b05e205e3b255505e3fd0b2555b0e15e315b245,0x1555b0e15e1b2b2beb2e0b0e1b6beb6be5e8b05e1b2b24b2e1b0e22b00b00b02303b93b9303b83e2b83133bb3bb3b011323b93b932b0c2b0fd23fb0e0c23eab0,0xe63efb0b03e2b03e5b0e1922b52772b5b519f329c677922b59b19b194a4449e14489aab4a47478ab4a3aab5f617aa7b5a3a44b1ab1ab499b48989b19b1999494,0x774af61a19b49b49884889b19b14947a4e298984449889cc87aa4b4747a48747a4747ab47aa37aa87a4e1ab17aacc7a8e1b1b4b4b18e14e3b5b54e13e1444343,0x444144b513e14e53e5494e1999899984ef50343443e54e294e3944498e13c14c14aa43e2cfc14c113c13c14aa4933844498984a4a4a4a4a4ab4383b13b63b18f,0xd1c78333ba333b0303e2033bc3e30303d0333b133363e19e13e18e1b1e13ef30933bb3e19e1383e58e10004e50e54e50b506e5414e210e5414e210e3b5116c76,0xe2c70e14e10e3404e10ef004e10e3bf333b6333b0000bf0bf003e503bf33363336b04b67b67b04010e21313e210e33116c76e2c70030003e10e16e10030ef303,0xe10e1739944719949479749e4f1c9e1444798709373904e17d19b1799d144794949e144499b1999474747474747b488b4b1e28b18444144b214474449e1b244b,0x2e059e1474707da7da70474e17c77b1777c74e1b24e1b24e5b244b2b488b4b1e1b244b249b249b244b18b184449434144494494449e359e14494e10443f7f4e1,0x44b0f4a444b1444d1494e299ba9994449e14e9b088b0b1e28b184449434e1114494443e111139394e10040449111404344404e104044b0f4a444b1444d1449,0x4e293e191119e14e9b0383b13b13b18b184e1bb4e13e14e1b5e03e14474e2b74e574474447e1414441444b57e14434443e54e294e1b1e14144414e53e1443444,0xb5e03e1414e21707da7da70474414040b517c777797c74ef2034443e54e294e29b1e14e63e14e3b5e03e1414e21707da7da70414e21414040b517c777797c74e,0xf203e54e294e1b1e11cf1e535c13c153e11113c13c111cf111b611141113111011cfcf111b1111d19e23391e199b1999ba33d6ba88bab1e1b4383b13b13b18b1,0x8131e1b811b814233423e11113e11e1001e1cf11131114111311101e101e1cfcf1113111d149943e111199b19994343484ba4b14b13e5b18b188b2b212242212,0x7422b22f232b251b21b2731b21b244b24b240b4b20b2e0004b2fd081b2f1774737ba1b2b21447ba7b147474474b2bafd081b28b52242f272b55d7554e10b4b50,0xb54b50041b51b500101444b5f02b564447b27b47734814141479f02444b17f027cfe01e44c1343e11e13c13c1111499493391e199899944989944903e1901e19,0xd198999d1434b448484b14b18383b13b138e11e2c11427742b733b71113c13c1111819114774b733b71119b19b1113111311101110111b6111fd07b111d14b77,0x4b7b74b74747b64fd07b7b7e23b73b1b7b6b7ba22b237a1224221b212b67a7b0220e3b206e1914188ba8ba8b20e4711b033733b01140d166d10047474000660e,0x3b20f4c0006e1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_1:L2:=[[yd,y8,yp,y1,y0,y3,y5],[yd,y8,y0q,y1,y0,y4,y3,y5],[yd,y8,y0q,y1,y0,y3,y5],[yd,y8,yV,y1,y0,y3,y5],[yd,y8,y1U,y1,y0,y3,y5],[yd,y8,yL,y1,y0,y4,y3,y5],[yd,y8,yL,y1,y0,y3,y5],[yd,y8,y1,y0g,y0,y2,y3,y5],[yd,y8,y1,y0g,y0,y3,y5],[yd,y8,y1,yK,y0,y4,y3,y5],[yd,y8,y1,yK,y0,y3,y5],[yd,y8,y1,y0,y0O,y3,y5],[yd,y8,y1,y0,y0j,y3,y5],[yd,y8,y1,y0,y00,y3,y5],[yd,y8,y1,y0,yb,y3,y5],[yd,y8,y1,y0,yb,y5],[yd,y0a,y1,y0,y2,y3,y5],[yd,y0a,y1,y0,y4,y3,y5],[yd,y0a,y1,y0,y3,y5],[yd,yr,y03,y0,y2,y3,y5],[yd,yr,yV,y0,y2,y3,y5],[yd,yr,y1U,y0,y2,y3,y5],[yd,yr,y1,y0,y2,yb,y5],[yd,yr,y0g,y0,y2,y3,y5],[yd,yx,y1,y2,y4,y3,y5],[yd,yx,y1,y2,y3,y5],[yd,y05,y1,y0,y2,y3,y5],[yd,y03,yg,y0,y2,y3,y5],[yd,yp,y1U,y0,y2,y3,y5],[yd,yp,y1,y0,yw,y4,y3,y5],[yd,yp,y1,y0,yw,y3,y5],[yd,yp,y1,y0,y2,y0j,y3,y5],[yd,yp,y1,y0,y2,yb,y3,y5],[yd,yp,y1,y0,y2,yb,y5],[yd,yp,y0g,y0,y2,y3,y5],[yd,y1a,y1,y0,y2,y4,y3,y5],[yd,y1a,y1,y0,y2,y3,y5],[yd,y2P,y1,y0,y2,y3,y5],[yd,yg,y1,y0,y2,yb,y5],[yd,yg,y0g,y0,y2,y3,y5],[yd,y5i,y1,y0,y2,y3,y5],[yd,yL,y1,y0,y2,yb,y3,y5],[yd,yL,y1,y0,y2,yb,y5],[yd,yL,y0g,y0,y2,y3,y5],[yd,y1,y0I,y0,y2,y4,y3,y5],[yd,y1,y0I,y0,y2,y3,y5],[yd,y1,y2K,y0,y2,y3,y5],[yd,y1,y2g,y0,y2,y3,y5],[yd,y1,y0g,y0,yw,y3,y5],[yd,y1,yK,y0,y2,y4,y3,y5],[yd,y1,yK,y0,y2,y3,y5],[yd,y1,ye,y0,y2,yb,y5],[yd,y1,y0,y08,y2,y4,y3,y5],[yd,y1,y0,y08,y2,y3,y5],[yd,y1,y0,y2,ym,y3,y5],[yd,y1,y0,y2,y0j,y3,yR,y5],[yd,y1,y0,y2,yI,y3,y5],[yd,y1,y0,y2,y18,y4,y3,y5],[yd,y1,y0,y2,y18,y3,y5],[yd,y1,y0,y2,y2z,y3,y5],[yd,y1,y0,y2,0xfafffafafafffafa,y3,y5],[yd,y1,y0,y2,y1l,y3,y5],[yd,y1,y0,y2,yb,yR,y5],[yd,y1,y0,y2,y26,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_1:LN true z_T 8 z_d8_1:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4796 95 [0xba84ba73b0b0447147b674b00e2f4c06e1798cf44414787480e2406e10e9407d166766d10e440e24764670eb422512b894fbb14142224429b49dc99959b19b19,0x444948999494e103404114334e111100144b1f7b44d1d14dc4e28dc99b498f56998b19b194449414fba4cf4e39b49dc8f5659b19b1484e3949889b4844498984,0xe104344404140404cf4e1fd01ff894e1d1d14e2dc4e284e18e1b1b4dcb18e11e4c114e333be3c131113c13c1111819114e1933ba1119b19b1114111311101110,0x111b0111fd07c111d14e2d94e3fd07c444b03b03b13b63b1b0b0b14e1c154f064e33433fd0293c13c1c153c13c14148494e394933ba4449b19b14e1043444041,0x40404b0444fd02a444d14e2d94e2b044fd02a444b03b03b13b63b1b0b0b1422542214134a1222b64b644220e3cb56e1419184ba84840e14030e14114334e1114,0x464d1004e10004640e1cb0f490006e1444ba444b6434144b64440e2f4956e1444cf49414484440e2406e10e340f7f0e4404446444d10e944464440e9444b544,0x74e1334b5b54e174741414441b51444b733b7b7444f28f06f06f28474b744494494477407304117497494111001d17f06d143b74e1b7444f064f063c14c14347,0x34e2b733b7c1c1b6f06e149779499787144b733b7444f06e17334b774b7b74b6b747b647f064f067b707333b70b6b6b704071f06d17f06e07d1b7e2f06b7f06f,0x6b7f06b7922b5277219192212b898fd20d9f329c699b5b59b19b19494449e1448999c6c647478803308117339337111001d18b1d1c699b4b58f579b58b19b19,0x994947749cf8cf78418fb58f9e9b49c68f5789b19b1494794e298984449889fd02587994c6747c64874784747807383708cf7040418d1788fd0257d18e1c6b4c,0x6b18e11e53c13c13e11c11e13c13c19e2339131e1998999b433b4111914118e1b1e1111310118383b13b131e201e1cf1119111d18e1cfbbcfcf1e14433443e11,0xe33e149943e1cfcfbbcf01e699b1999434344394433484ba4b14b13033303e7cfe201e23d139333d1b18b1844114494443e144494344111393944494e193394e,0x1049404011199b19994e11114e60434044b4383b13b134e20440494449444d1b18b181e535c1b63c1c150e53db66366db98980e1111cf1cf1e36e10e1111b614,0x110f490e2f4c6e1111010110e91116111d1060006001e33c13c103301013c1369f579f56033011cf1116f679603301e16f67f6761e103031e1414441794e10e1,0x444949440b556e1414e210e910e217c777767c70e14e50e14e10ef60444644460e199724299427e1420e9b506e547740e1b597799b5701000167670e1447744b,0x570e147470eeb50f600e2b5666b56660e1974947740e2f6006e147740e6167670e547470e9b7e3737b7b73b7e04774b7b3b73e1b7b7dabbbbb7bbb7da4e1b7e0,0x4b7e4f2ab7e27dab7dab7b7447744b7e37e14b7b74b7e74b7b74b7b74747b7e173d93374b743e1f803e14e3b3b353e1434e3d94447b07b67d9fd08e7d9d944da,0x4ebd94e53e1b03e24e2d94e1d9b0d9b07bb3d93bb3bb74b743e1fd05b3e14e33353e1434e3d94f974e17d9b07b6d97d9fd05c7d9d9444da4ecd94e53e1b03e24,0xe2d94e1d9b0d9b000030bb003e3003000b3e10053e10030e1100b3f530e111010b30001000fbd00060e230b3e9c5b6c5b60e3b30e4b3e9b7bbb7e0bbb7b7444b,0x7b73b7e04774b73b73e1b7bbb7dab7b7dabbbb4e1b7b77f99b7b74b7e6fd05db7e3dab77dab7447744b7e04b7b77e14b7b74b7e74b7b74b7b74747b7e10e5424,0xf044fd2294e122424e220e1d75f09f25f04fd04df09f04f04f250ef804e90e14e90e34e10d70f620e2d7fd04df09f04d7fd04df09f040e744fb74e40f625f04f,0xd04df04fd04d0ef004e10e14e10e34e10e4337e13be0e5773e177030333fd22d333f08347da7da340e5713e171010e21f08c7fd1eafd1f0f44f4ef08c70e17e1,0xe3be7be70ef0073730e133b04e1b7e14e1b7353e1434b7b7dab7dab74e3b7e1447b67b644b74e7d24e4b7e54e2b74e1b7e14e375474b6bee1b64e3b0f185f23,0xf18f23f184b047d9b07b0b04e67b0b07fd043b04044404e40440444fd0434e4b0e1b6beb6be4e2b04e1b0e1b2e01224221512747b24220e12b2b2200b25f03f1,0x7f17f030e31b2b21b2117b2bb4b24b21140c7f177c700b2e044b2400074b20e2b2e20b2e00b2000b2f17b2f17444144b214474440e1b244b20b25f17e10e8b21,0x4e1b210407c77f17777c70e3b24e1b2040e24474440040e940b244b2440e141414441474e1b2f23b2e274737ba14414e111b2114e27ba7b1474e2744740b40b4,0x4f234bafd0424400b2f17fd042fd042f17b2e0151bb551515b6b0c0b2b0550e15b2b25f0366f030e31b2b21b2114b244b24b211c50c56e100b27b274b24b2c50,0xe3660e5b2e20b200b20f4cb26b2f176060b2e0151c5bb5b21c55b6f18b2c5f1850d2d20b2e10056f18f2360e2b03b6300b21b2e21b21b24b24b2e1166b0fd03f,0xb6fd03f6600b6c500b2e64b2b26b6fd03fc5fd03f60b20b20b20b20d206b2e97bb774447444b7b6b6b74774b6f18c0f23f18f23f187bbb7074041b7b777b7b74,0x7e14e177fd044777b7077b70477477b704407e2fd044747b74b7e2b6b7b647b747b64747b6b7b6b7b2e01224221512747b24220e12b2b2200b256e10e31b2b21,0xb2117b2bb4b24b2110110c767c700b2e044b200740e1b2e100b20b2000b26b26444144b214474440e1b244b20b256e10e8b214e1b21000101007c776777c70e3,0xb24e1b20e34474440ef00b24b240e11114e3b6bee1b61e7f23f18f23f1844404044b00b0dab0dab001e8b0c7b0e0fd045b0c74e2d91e14e5fd0454441e1b0e1b,0x6beb6be1e2b01e1b0e100030bb003e30e13e10053e10030e11030001010f100001000fd06c0006030e23e3c5e2f3bc5e10e93e5c4f10c4f104e1bb4e1b7e14e1,0xb73b73e144344b74e8b744d2444b7b7dab7dab74e7b7b7b67b674e1b7e54e2b74e1b7e10004e30e34e10303e14e50e5414e21010e21d2c7d2e0f73d2c7004000,0x4e10e34e10ef004e10e1bb551c51b2c5b21515b6c5b6c5c5550e15c5c556e1000c5030e11991411c5bbbb4bb4711c50b26e10047cbb64c5470e3c5660e54c54c,0x5c50c500c50f496e2060c5bbc51c51c5b2c5c51c5c5f3cc5e20d2d20c5e10056f3cf3060e2c5c533c530c50f62c51c59c59c51c51c5c5bbbbc5bbc57166c5fd0,0x50c5c56600c5c500c5e37cbc5e076c5fd050c5c560c50c50cb0cb0d206c5e16c5c566cbcb64e2bb4e2b7b6b6b74e1b6f3cb6f30f3cf30f3c44b64e4b7fb74e57,0x44b6444b707b6b704e404077b67b6b6fd05174e1b7e2b6b7b64e2b64e1b6b7b6b77e2b07b0472777b27b2b07b00e17e100fd08306e10e17e100760e117717117,0xbbbb7bbbb7110e1c776c70e17e100fd0830f540006e17e2b07477747b00e17e10f5406e10e67e10e37e1670e5717e210e57c777767c70ef007e10e17e2b07477,0x747b00e11e46e11110e31e10e37e1670e51e50e57c777767c71e10e51e201e10e14e3111b7b6b6b71e5f30f3cf30f3c4044404e4b71e14e5b6444b70b6dab6da,0xb701e8b6c7b6e0fd052b6c71e1b7e2b6b7b61e2b61e1b6b7b6b74e1bb4e2bbe14e1bbbbb5bbe144bb4e2b74e87447444b707da7dab70414e21414040b517c777,0x7f287c74e3b7e2f28b7f2844f064e3f28b7f28b7244214142212b89559f329c624429b5b559b19b1b27474e670dada04107001b5117bbbb444b5111001c77b1c,0x7b599b54e2994b5e09b5e09b594e214144417fd1ed559b49c64e1b5b559b19b14474e274ea74e1707da7da7044140470041414040417c7777fd0257c74e18e1c,0x6b4c6b14e2844fd0254448e13e10001bf10bbbf01003bf0bf003e100bf3e1000f400c50e33e1bde16b6be60e110300010100bbbb0e11000fd03900060e430e53,0xe56bdbd67e10b40b40e1bb7bbb57b5bb7b9be7be7e100fd0840ccf2af2acc0e17e10e917717117bbbb7bbbb7110e1c77bec77e100fd0840f40000f2ae17e100b,0x40007bb777bb7be7e10f400f2ae10e67e10e37e10ef40717e210e57c7777be7c70e37e10e13e10e13e613331330303e10e133393933949794970e16e10e81000,0x10ef1033363336010e216c76e2c70e14e1f27444b5b5f3a7fd23b4e47470b40b4b47734f274814141479f024400b51414001019796f02f02644b17f027447444,0x3000444343447bb737bb770b353e10e144434e514e11447da0e14e10e8100010ef30444944490e57c779777c70e12747b24229f769f122b2b22b2e01224221,0x519b2b259b19b14b21010b244b2449b20da0dab299b21b21b21b27b2e499b2117b2bb4b24b21144c7b17c7b2e09b2e09b294474449b49f12b244b2444144b21b,0x2b259b19b14e1b2444b24b214041404e7b24be4b24707da707dab088b0b1b4f12b1b214144b21447b2444b244b0f4ab24b24e17c77b0777c7b18b084474449e1,0xb244b2444144b21b2b259e14e1b2444b24b214041404e5b2494b24707da707dab088b0b1e1447b244b249b24b24e11b21447c779777c7b18b184e33e14e4b5e0,0x3e14e774e9707da707da3e54474e294494e114040b517c7777b17c7b1e13e10030003e2bb313bb310303e10e13e193949794970e1b1e10e6100010ef10339333,0x101009c7999b19c70e1c55b5f27c550e1b5e10050d756e10e1b5e24b5b54b50b206e10ef20b5e1010100010b50f60b5e10b50b5e106000600c557e1c550e5,0x75f3afd23bf27f3a750050d756e50e17e1c5471c54710c50e367670ef2071df971d790e376760d7110e26c76e2c70e1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_2:L2:=[[yd,y1,y0,y2,y4,y3,y0J],[yd,y1,y0,y2,y1j,y3,y5],[yd,y1,y0,y2,y3,y0J],[yd,y1,y0,y1N,y4,y3,y5],[yd,y1,y0,y1N,y3,y5],[yd,y1,y0,ym,y4,y3,y5],[yd,y1,y0,ym,y3,y5],[yd,y1,y0,y27,y3,y5],[yd,y1,y0,yI,y4,y3,y5],[yd,y1,y0,yI,y3,y5],[yd,y0g,y0,y2,y00,y3,y5],[y1e,y8,y1,y0,y2,y3,y5],[y1e,y8,y1,y0,y3,y5],[y1e,y0a,y1,y0,y4,y3,y5],[y1e,y0a,y1,y0,y3,y5],[y1e,y1,y0,yw,y3,y5],[y1e,y1,y0,y4J,y3,y5],[y1e,y1,y0,y2,y1t,y3,y5],[y1q,y8,y1,y0,y3,y5],[y1q,yp,y1,y0,y2,y3,y5],[y1q,y1a,y1,y0,y2,y4,y3,y5],[y1q,y1a,y1,y0,y2,y3,y5],[y2X,y1,y0,y2,yb,y3,y5],[y2X,y1,y0,y2,y4,y3,y5],[y2X,y1,y0,y2,y3,y5],[y1d,y1,y0,y2,y3,y5],[0x30f0000030f0000,y8,y1,y0,y4,y3,y5],[y12,y8,y0q,y0,y4,y3,y5],[y12,y8,y1,y0,yb,y4,y3,y5],[y12,y8,y1,y0,yb,y3,y5],[y12,y8,yK,y0,y4,y3,y5],[y12,y1,y0,y2,yb,y3,y5],[0x505050005050500,y0T,y1,y0,y4,y3,y5],[0x50f0000050f0000,y8,y1,y0,y4,y3,y5],[0x707000007070000,y8,y1,y0,y4,y3,y5],[y2p,y8,y1,y0,yb,y4,y3,y5],[y2p,y8,y1,y0,yb,y3,y5],[y2p,y8,yK,y0,y4,y3,y5],[0xa0a02020a0a0202,y1,y0,ym,y4,y3,y5],[0xa0a0a000a0a0a00,y0T,y1,y0,y4,y3,y5],[yh,y8,y1,y0,yb,y3,y5],[yh,y8,yK,y0,y4,y3,y5],[yh,y0T,y1,y0,y4,y3,y5],[yh,y1,y0,y2,yG,y3,y5],[yh,y1,y0,ym,y4,y3,y5],[yh,y1,y0,y0Z,y4,y3,y5],[yh,y1,y0,y1l,y4,y3,y5],[0xa0f00000a0f0000,y8,y1,y0,y4,y3,y5],[y5G,y1,y0,yI,y4,y3,y5],[y2o,y8,y1,y0,y4,y3,y5],[y2o,y1,y0,y2,y4,y3,y5],[y2o,y1,y0,yI,y4,y3,y5],[y2o,y1,y0,y4,y3,y5],[y0b,y8,yr,y1,y0,y4,y3,y5],[y0b,y8,yp,y1,y0,y4,y3,y5],[y0b,y8,yg,y1,y0,y4,y3,y5],[y0b,y8,y0q,y1,y0,y4,y3,y5],[y0b,y8,yL,y1,y0,y4,y3,y5],[y0b,y8,y1,yK,y0,y4,y3,y5],[y0b,y8,y1,ye,y0,y4,y3,y5],[y0b,y8,y1,y0,y4,y3,yR,y5],[y0b,y8,y1,y0,y15,y3,y5],[y5A,y1,y0,ym,y4,y3,y5],[0xf000a000f000a00,y0a,y1,y0,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_2:LN true z_T 8 z_d8_2:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4161 79 [0x424e220e5424e220e1f0f56e50e14e90e34e10ef204e50e34e10f0f0f4b0e26e50e1757e1f3a5f27b6f27b61e174570747055111f27f3af27f3a7e11e477b67e,0x61e1707da707dab6b0b0b6e21eab61e177bbbb70770747c7777fd0727c7b6b0b6b04e10e14e10f4b56e10e14e10e34e10ef004e10e1424e220e5424e220e1956,0xe50e14e90e14e10ef204e50100014e1090f630e26e50e14e10e14e10f6356e10e14e10e14e10ea10e14e10e1333b6333b00e53339333d00e130333633360e19e,0x13b03e2b60e16e10ef20393e290100016e1030f550e2363336330e13b63b00e139390f55036360e189980e16e10ea10e16e10e13c13c10e11e436360e11e10e1,0x6e11e10e51e201e10e142737a77432200030f260e3773933770e1b30333b1333b10e14b37473447744770e147470ef40773377b390e379790b30f530e2b3b133,0xb3b1330e147f9974f9700fd05400079370f5303b13b10e143747fd0540e147470ef2079790e14443e14e6bb44b5e03e17e144144741441144bb41444b57e14e5,0xb743e54e594494e57447444b1e14e3b5b54e10e1444343440100013e14e50e9406e50e14e50e14e10ee4040e2444644460e13c14c14aa40e6136364aa40e2406,0xe10e54a4a0e9aa7242b5b5427e1420eb202006e547740e1b5a77aab570e3a7a70e1447744b570e147470ef60b5666b56660e1a74a47740e76e147740e7a7a70e,0x547470e94e10e14e1010001bbe10e14e10e14e10040e9404e30e14e10e14e10100013e10e14e10e14e10ef004e30e1b51b5b57b2b510e5b51b5e210050105050,0x16e50e1b5e24b57b54b5b50a0e3a7a70ef20b54b5e04b5b50e3b5e10e5b5e06b5e060e1cfcf114c1340e4111363648940e11116e10e546460e9444144b214e10,0xe1b244b20e256e10e8b214e1b21040777677760e3b244b2040e24474440ef00b24b240e1b2e01224221512747b24220e12b2b220002256e10e31b2b21b2117b2,0xbb4b24b2110110767600b2e044b200740e1b2e10e3b26b26444144b214474440e1b244b20e256e10e8b214e1b2100010100777677760e3b24e1b20e34474440e,0xf00b24b240e1b51b5b5c0b2b51000bf0bf00b51b5e210050b511050056d36e2d30e1b5e24b5c0b54b5b50c50e36e10ef20b54b5e04b5b50e3b5e10b50b5e06b5,0xe060e142444b242000b90b9004b84e2b80020e622010202016c26e2c20e14e90e34e10ef204e50e34e10e5b5e06b5e060e14e10e14e10100016e10e14e10e34e,0x10ef004e10e1b0b6b6b00e11e76e10e11e10e16e11e10e51e201e10e1111323a3a320e51e93c33b1333c39e2be0e31e699b19990e11e10e1b1e11e10e51e201e,0x10e12e192fd20ca99a9dca9a92e1a9a92a29e52229e12ef009e18e1b1e1989e58e1559b50330b2112b227b2a212b2119b2c19b2c1b211555dbb19db5995b2292,0xb299b255b19272b2595b2b2b4f19b2b299b2e19b2b1b2b1b29b2b299b29b2955588890b4f0d9f0df190b21baba9c1515e19dbb1f1c9f1cb1db55885859898b28,0x95e198f1c9f1c85c05c05c05b2585b05f1c5b1b2b4f19b2b488b4b1f1cf1cb1999b2f1cb2b1b18f1c82e3b87aa7ac67a7a2e17a7a2229e5222998999a7a7aa7a,0xa7a722a7a79e18e1b1e1989e58e158590f76bf9bfc005b055155b2b2515559d3b1f1c9f1cb1d35ef80b2e1b488f76b1f1cf1cb15e6f1c55f1c555b2b24b2e1b1,0x8f1c8393e203e20b213bb3bbb219991b219ba969b19996393e6b233b23a3b2e03e193e2b233b2b088b0b1e1b233b23e5b2ba3b233b23b23b18b182e890939390,0x1e52e19c39b1999c32e39e11e322299b19992ed1e1bab0b0bab1e11e291e1b1e12e392e40e5919393912e19c39b1999c322292e10e39e122299b19992ed0ef00,0x9e10e15b25e13f0d55002125c1c125251151153c15e1115b2b25b15db9555fd0a9952425999552525e2cbfd0aaf12cbcb99cb8994b1e1998999b19b1955f1c5e,0x4f0df0d5e100515fd217555155b0fa2555fd0a8555db585e298fd0a99fd0a985595e198985edcbfd0aaf12cbb088b0b1fd0a8fd0a8b1994b1fd0a8fd0a8b1b18,0xb0822a228fd20c2e4c6fd21f2e3aa2e49e52229e18a8a98a99a2e18a8a9e18e1b1e1989e58e199890993d49399009e1bc93939bc9990909b0969b19996b0e19e,0x2b09e2b088b0b1e19929929e1b088b0b1e19e2299929e2b09e5b18b18393e203e20313bb3bb319991919b0969b199963e193ea233323e9b088b0b1e13eab03e5,0xb18b185e1005e1f1c111555f0d55501e55e105e1b0fa2555fd0ab555db5585e298fd0a99fd0a981e498985e11e15e51e1b088b0b1b4f12b11141e1b18b082e4a,0x22a2e2a2e8aa2e49e1b599b52229e1a7a7b5a7aab52e1a7a7b599b58e1b1e1b589b599b59b598e133370030373111303e201e59990909b0969b199963337373e,0x51e2b8111b83e51e1b088b0b1e11e13e51e231e1b18b183e103da3da30393e1bb3bb339990909b0969b199963e493e6b088b0b1e13ef9093e2133313e1b18b18,0x33390393d43399090979e1700bcbc3e1bcbc9990909b0969b19996b033b099979979bc33bcb088b0b1e1d03b893b83e1b03d03b13b13bc33bc3b83d0d0b89e1b,0xcb03bc39bc3bc3b18b181113033303037337001e39e2be99b19993e4733731e1b6f12f12b6b1e111b811b81e13e51e13e293e11e231e1b1e1333903390909799,0x700bd33bd9e2be99b1999f1233f1299979979bd33bdbaf12f12bab1e1d53b893b83e1d53baf12ba3b13b13bd33bdd5e03339e1bdbe3bd39bd3bd3b1e111142ae,0x14290939390121e221e19c39b1999c34ae1499c89991e69e2b14a4a1e1414a4a4a4a1e1b6babab6b1e11e291e1b1e1b327b37a77b3b322b32b33b3e02b3b3a77,0x7b3e00b30b3fd252b3e0b1b3e0b1a7a77b3777b3e07b3a7a7a7a7a77b3a7b3e1d63c8d6f8e3b13b1377b3b377b37aa7a97a97aab3e29b3e1b1e100092a9ad4aa,0x99202090e222919393910a0a9c39b1999c399a9aaa99bef9800090f260e39e50a0999b1999b10e19a9a0e1b1ab1a0ef209e10e1a27ab9b97b9a920209b90b900,0x22000919bb9bb910709c29b1999c20e17a7a7a7aa7a70e1a7a70ef407aa97aa90e57aa97aa90e39e10e1a27a7a77a92202090f260e1220009b393939b3070999,0xb1999b10e17aa7a7a7aaf26a7a70e1a7a70ef407aa97aa9070a0e27aa97aa90e39e10e19af26abef9800f260009e10a09b19b10e1bea9a0e1b1abea0ef20b19b,0x190e1b33101b3d6f5f1b31b3002b37a7b3220b33d4b3b300b3e033b3fd0f4b3cc98d6fb69d698b4b4babab4b3e055fd0f4c833551d6b3c1b3b311d688d6b1fd0,0xf4d6b153535b3b35b3d6d6babab3d6b2ba1b21b222122b27a2b27ab2b2220b4b20b2e0baf9cb2fd0d7b26b2151888b2e055bafd0d78b5d633ba1bab2c1b2b211,0x55b1bafd0d7b1bad6555858fd0d7bab2ba34122c45d21515222c45b655220330c4c4344c4fd0f9c4cc5895b45b433c455bac8555b31351585ba5fd0f95b1535e,0x3c45ba5ba9495f6625529b49dc999449b19b1b55559589e2558955535b4511355511b55155b1fb455b1b15b4555859cb4122cb5b61515222cb5b655220b4cb08,0x8cb446fd0e1cb651b21858cbcb855bafd0e15e13c855d6fd1fa511355515b25fd0e15b15d6555855fd0e155bab5927b52b58f64b5f32b5c6b5e08f96b5b1b5b1,0x9595559b5e05589b29b4b45588b4338b511b59b5c111b551b18b18b5933bdb6bdb0101bdd4d41313000bd3d43bd00bdbd3336f01bd6bd13188833bd33b4c85b4,0x5d6bdba8bc133133b1b4d6b13883bdb4b5827b520b4b50b5e08f48b58fd214b5f02b568b5e05e28f02555858b28b4383b581b51b51b58c155b18f0281131e7c1,0xfd21211331e19e23391e39e1b433b4c15335c18e1b1e13e18383b13b131e3c13c138e1bce0b6bce0b0bc03e1bc0333bce303033bc6bcb1bce06ba33d69e1bcbc,0x339bcba88bab1e1bc393e2b43bc3b13b13bcbc33393313bcbc19e1b19bcbc3bc39bc3bc3b18b18b5b5a52b57b5b552b50b5b4b5e00b5e3252b5fbeb5e0b1b5e0,0x65b575a7a7b57b5e31b5551a7aa97575755b555b55b5575757b5e1b488b4b1e1b5e29b5e1b18b18]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_3:L2:=[[yv,y8,yr,y1,y0,y4,y3,y5],[yv,y8,yp,y1,y0,y4,y3,y5],[yv,y8,y1,yK,y0,y4,y3,y5],[yv,y8,y1,ye,y0,y4,y3,y5],[yv,y8,y1,y0,y4,y3,yR,y5],[yv,y8,y1,y0,y15,y3,y5],[yv,y0a,y1,y0,y4,y3,y5],[yv,y2O,y1,y0,y2,y4,y3,y5],[yv,y1,y3D,y0,y2,y4,y3,y5],[yv,y1,y3w,y0,y2,y4,y3,y5],[yv,y1,y0,y2,y4,y3,y38,y5],[yv,y1,y0,ym,y4,y3,y5],[yv,y1,y0,yI,y4,y3,y5],[y5z,y8,y1,y0,y4,y3,y5],[y5z,y1,y0,y2,y4,y3,y5],[0xf0500000f050000,y8,y1,y0,y4,y3,y5],[y3Z,y8,y1,y0,y4,y3,y5],[y3Z,y1,y0,y2,y4,y3,y5],[y1E,y8,y1,y0,y4,y3,y5],[y8,y0a,y1,y0,y4,y3,y5],[y8,y0T,y1,y0,y4,y3,y5],[y8,y3Y,y1,y0,y4,y3,y5],[y8,y5v,y1,y0,y4,y3,y5],[y8,0xfaf00aa0faf00aa,y1,y0,y4,y3,y5],[y8,y3X,y1,y0,y4,y3,y5],[y8,yr,y03,y0,y4,y3,y5],[y8,yr,y0q,y0,y4,y3,y5],[y8,yr,yV,y0,y4,y3,y5],[y8,yr,y1,y0,y0O,y4,y3,y5],[y8,yr,y1,y0,y4,y15,y3,y5],[y8,yr,y1,y0,y4,yA,y3,y5],[y8,yr,yK,y0,y4,y3,y5],[y8,yx,y1,y4,y3,y5],[y8,yW,y1,y0,y4,y3,y5],[y8,y03,yg,y0,y4,y3,y5],[y8,0x5505550055055500,y1,y0,y4,y3,y5],[y8,yp,y0q,y0,y4,y3,y5],[y8,yp,y1,y0,yb,y4,y3,y5],[y8,yp,y1,y0,yb,y3,y5],[y8,yp,y1,y0,y4,yA,y3,y5],[y8,yp,yK,y0,y4,y3,y5],[y8,y1a,y1,y0,y4,y3,y5],[y8,y3L,y1,y0,y4,y3,y5],[y8,y2P,y1,y0,y4,y3,y5],[y8,0x5f0f55005f0f5500,y1,y0,y4,y3,y5],[y8,yg,yK,y0,y4,y3,y5],[y8,y3J,y1,y0,y4,y3,y5],[y8,y0q,y1,y0,yb,y4,y3,y5],[y8,y0q,y1,y0,yb,y3,y5],[y8,yL,y1,y0,yb,y4,y3,y5],[y8,yL,y1,y0,yb,y3,y5],[y8,yL,yK,y0,y4,y3,y5],[y8,y1,y0I,y0,y4,y3,y5],[y8,y1,y2K,y0,y4,y3,y5],[y8,y1,0xaaafaaaaaaafaaaa,y0,y4,y3,y5],[y8,y1,y0H,y0,y4,y3,y5],[y8,y1,y2g,y0,y4,y3,y5],[y8,y1,y0g,y0,y4,y3,y5],[y8,y1,0xaeaeaaaaaeaeaaaa,y0,y4,y3,y5],[y8,y1,y0R,yK,y0,y4,y3,y5],[y8,y1,y0R,yK,y0,y3,y5],[y8,y1,y0R,y0,y3,y5],[y8,y1,y5a,y0,y4,y3,y5],[y8,y1,0xafaaaaaaafaaaaaa,y0,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_3:LN true z_T 8 z_d8_3:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4851 19 [0xb3b3000b33101b3a31b31b3002b32a2e103b3022b3b300b333b33b33a8afb99a9aa23ba3b3e022f01c8a2221ab33b3b311a8ad6af01ab12a2e3b32a3bab33b2b,0x2000b2ba1b21b2a31b21b27a2e10b4b2022b2b200b2baf9cb2fd10ab262b82b8a28b2e022bafd10aa2a3aba1ab23b2b21122abaab12a222a22a2b2bab5b598b5,0xb592e11b51b57a1b51b5a3b5f32b5c622b5b58b5b58f96b5b1b5b122a2229b5e022892a2a222ab4a3ab511b5ab531b822b8b1ab1ab59bd300033bd3bd3101333,0x1bd1300033033bd30033363bd33b83b838333bd33b4c82a2abd383133133b1b4d6b13383bd3b5b5000b582e10b4b5022b5b500b58f481b51b500101b5a3b5f02,0xb568b5e02e28f022e2a2ab4aa3b581b51b51b5a322b1af02a1e431e73cf1e4331e19e13e11e39e13e2233238e1b1e13e91b8111b83e18e1b5e0bb00b50b5bba2,0xe5b50b5b4b5e00222b5e00b50b5fbeb5e0b1b5e062e1a7a7b5b57bbb5bbb5b52b8222b8a7aa972ef00b5e1b488b4b1e1b5e29b5e1b18b181013ba31ba1300a77,0xa0f1ef1e0fd122a77ba00baccfd121fd121cc277277b8aab81bbbb12332b1fd121bab177ae1baba7fd1227aabafd121ababaa77a1d613001013d630b4b40fd12,0x9a77d600d6ccfd12afd12acc2727aa772ba33d622ab8b8ad6a9b8d611bbd6bbbb177b1d6fd12ab1d6bad6ba7fd1297aad6fd12aad6e0fd12aa77a1013b431b41,0x3000b4b40fd126a77b400b46fd127fd1276272777aab4a77b8aab81bbbb13223b1b4d6b188d6b47fd1267aab4fd127ab4b4a77a0b4b40f2fa778008181300101,0x3836f02f026aa877a28727aab4823237f2f7aa8b8ab8ab8a89f02a88181bb1bb8bb778f028b1b188f02f7783bc333bc33303e20303bb33bc3bb003e1bc303033,0x36333bc3e39e13bc3e1ba88bab1e13eebc3bb33bb33b8333b89e1b193bc3e5b18b18222b32e4b30b33b3e0070b3bbab3b37bb00222b3e00b30b33b3e03b3e032,0xe6b32ef00b3e13e1f8f3e277b3bb77bbb37aa7a97a97aab3e23b3e1b1e1000929a9a92010e21c113e1c1103039c39b1999c39e2be0e3c13e1c103099b19990e1,0xc133c10e1b1e10ef00c13c130e192979792010b90b901000313b93b9310309c29b1999c20e13e193e20e1b1e10ef003e30e33393330e33e10e12e8903e190b21,0x333ab212e19c39b1999c32e39339b23e1b222299b19992edb233b2ba3b03b13b13b2ba3b23c1b23b23b1e1aaa52a1a152903e190c113252c11ae19c39b1999c3,0x5ae1593e19c13e1c155599b19995a5a55a55a5a5a5a5a3e1b63ba3b13b13c1f7c3c13c1c13c13b1e152515152303b93b9305955152523177b29c29b1999c25ef,0x8035553e95535e5c15595e23e5b1e1ac17bb00a07bba2b82e2b8a07aa3702b82e2b8ac1770a077aaac37aa97c32e33e31e322299b19992ef001e13e51e231e1b,0x1e12e80e5b5b59e1b5b52226e52b82e2b80e5b517aa3b512e4b8b8ac37aa67c32ed0ef00b56b560e1111999899980e51e86e5323a3a320e51b81e2b81e4b8b83,0xc333363c30e11e10e16e11e10e51e201e10e12e80e5b5b5888f79b5b52226e52b82e2b80e5b517aa3b512e4b8b8ac37aa67c32ec02e10ef00b56b560e11119b0,0x889ba880e51e86e5323a3a320e51b81e2b81e4b8b83c333363c30e11e10e16e11e10e51e401e10e12e69339b59333c13b52229989992e5903e190b5913a3c13c,0x1b512b82e2b89c398999c32edb533b58383b13b13b583b53c1b53b538e10009e280e3c13e1c10309989e129a9a92010e21c113e1c110b80e2b89c398999c30e1,0xc133c10e1b1e10ef00c13c130e1b7e37b3b4b37b3b7b7d2b7e0b3e1222c8ccc8ccb7e0b3d4b7e1222b7e0b3b7e7ccb7e2b3b7e2222b7e37b37b3b7ef20b3e1b7,0xe1a9dce09dcf98a2a2dcdcb4dcfd0f5dce1b4e1222b4e12dc2e1adcdcadcdcadcdcadcdcadcadc22232e6b32e2f412e3dcef20ccc8fd0f7c8dce1abad9e0a22b,0x4222b63ba3babab3e1f78b3222c8bac8ba232e1b3b3d9b3c1b3e1ab0ab6ad9fd0eaad9d92232e2b72e2d92e1b3b3d9b3e0b63b0e03b63b63b3e2d9b3e1d9b0d9,0xb098b489c898b4e13b3e0b4b3e0b4c833c4c4011c8b390b30b3111c8b3c1b3b311b488b4b1fd0f1fd0f1b1c43c432b32727b3e1b4b4030b3b4b4b3b32002b3c8,0xb3c8b3b498b489c898b4b43b4b4b33b3e233ba313e1fd0f211030333030fd0f23f9fb488b4b1fd0f3fd0f2b1ba333b3b32327273ab4b403033b433b432002cc3,0xfd0f33a8afd2329a9aa23bab33b3e1030b3022a2221ab33b3b311011ab330b30b311a8addaf01ab12a2e3b32e3b3b32a030b33ba22b33b3e00b303b33b337ae1,0x9a7222c6c6b4c6e0b4e1222b4e1ccb47a7a77aad42227aa7aa7aa7ac67a7aaa7aaa37aab3f9b7aa7b3af417222a7a7c6ef20ccc8ccc8c6e10e322fd204222fd1,0xfabafd1d0ba222f25baf25ba2e10eb2e90e3f25e10e48baae1880e58fb6888fb3880a08cc888f6e8882ae182020e22818383810b80e2b888c3c38e1f5df378c3,0xe1baabaa0e3baabaa0ef00ccc8fa9c80e1abab4b6ab42e1b7e1c433c4222c8bac8ba232b7e3222b7e3ab6ab622b72232e6d2222b7ef00c43c43b7e172a1a2b2,0x1a7a7a89338b233b2e198987aa70a37aa0b22a37ab2272a1b21a27c3aba7aac3aba7a7ab27aa3b2a7aa87a7aaba7b233b2b4383b13b63b2ba3b23c1b23b23b18,0xba82e6a28e1b48e22228e12b02adcb0adcdcab0ab0222ab0ab02e202e402e4fd0d8fd2082e1dcb4dcb48e1dcb4dcb48e3ccfd0d8fd0d8cc8e1b215188b22ba2b,0x28bab2550e3b2112b227b2a212b211b0b2c1b0b2c1b21155db66db0027b2a2b22b25b05b25050660e9b20b26b26000b20f4cb26b26b0f1c815551588b0580e1b,0x28ba5e16e10e8b21b0e0c1515556db6e2db5005005b0b65b0b255005505665660ecf4c0b26b260e12b82b8a2b28b2e10ba0b2022a2a3aba1ab23b2b211b211ab,0x237b2ab21122abaab12a2e4a22a20b40b222b2bab2e00b20bab2f23b267aaa2e48e52228e1cc87a702e1b87aa7ac67a7a2227a7aa07a70aa7aa7aa702e1a7aac,0xc7c6b4c6b48e1c6b4c6b48e3cce18e1222b8222b822a2220e1b299b22226e12020e5b21a37ab21222b82b8227c3a67aac32e202e302e2a2220ef00b26b260e17,0x2a1a2b21a7a7a80e1b233b20b206e10e8b22a37ab22020101027c3a67aac30e3b27aa3b20e3a7aa670ef00b23b230e1222b8222b82e1bae11e1ba1222bae12e5,0xb00b03b03b001e3b01011222b0c3b0e0fd0edb0c32e2d92ebfd0ed22211be111b0beb0e1b6beb6be1e5b01e1b0e11119ae189889b481e69f00898892ae182808,0x38380121e221b81e2b88c3888f728c3b4b4ab4ab41e18a8ab1abaa1e18e1b1b4b4b11e281e18e12e192e1c6e1b4e1222b4e1fbfb422b422a2e6c62e1c6a3c63a,0xb4b4f10f65ab4b4ab42e3b4ab4ac6ef00ccc8fbfc8c6e12e60e38e12228e1f6f82e50e5818383812b82e2b88c3888fce8c32ec02e10ef00f01c8fadc80e1b555,0x5958b4524258885e235021b85c4fd21b25251151153c15e111105155f20fd21655dbdb5dc2525e38dcb4dcc4dcb4dcc48894b1f20c4b198898f56c4f20c4f205,0x85e3858e1b485585e18e15e3f0d5550515fd2185551515055515e1f20fd2195e1dbdb5e2dc5e685e1dcb4dcc48e1dcb4dcb48f564c4f20c4f208e151b2185524,0x258ba85e30f0d55002125c1f0e25251151153c15e11150565db5025cbb62525e3055650e7cb06e1000cb0f496e155515f1c515585550e155ba5e16e15e40f0d5,0xe100515b655515505556555db5e2055b65e205e365550eaf4906e10e12e2a2e28e52228e1fd0e282282e4c6fd2042e3a2e180a8a088a88a2e58a88fd0e2ac6b4,0xc6b48e1c6b4c6b48e3ccfd0e2fd0e2cc8e1a7a7a8a27a72a80e1ba8ba80706e10e6a7a70e3a7aa6700020200a17aa371020e22ac37aa67c30ef006e10e1a7a7a,0x8a27a72a80e11e46e11110e31e30e3a7aa670e511121211020e22ac37aa67c31e10e51e201e10e14977a4a172b5142933bab533b54449b19b17aa4b6747a447a,0x443b54b6747a47a4cc7a07aa3704427aaa3c1b52a17242b51ac37aacc7c3b533b5b63ba3b13b63b5b63b53c1b53b53b1bab6b1a77aa97a7aa80e1c133c10709b,0x19b10e6a7aa370e1a7aabe701020201a27aa3720e5ac37aabe7c30ef00c13c130e14aa4111b8111b8b7bab6b71e4f00bafd0e5ba42af0642aa4b7a4b7b71e141,0x4b7a4aa4ab64fd0e5ab70b63b63b70112111b61012111b6c3b6e0fd0e5b6c31e1b7e2b6b7b61e5b61e1b6b7b6b74977a4a172b5142b733b7b533b5444f06e17a,0xa4b774b7b7447a443b54b6b747a47f064f067b707aa3b70442b70aa00b52a1b7242b51f06c37f06e07c3b53b7b5b7e2f06b7f06b5b6b7b5f06f06b5f06b5f06f,0x6b7f06b7a977aaad4727aa200b40009e10709b19b10e6a7a70e3a7a700020200a17aa37100020200ac37aabe7c30ef20b19b190e195a5b529255b588b5558cc,0x272b5b2ab4a575b58ab5a3b5f32b5c6b5e0228b5ccb5b1b4ab4a7b5aab5f61b5111b551b1accab5b4b4b5b58b58b5ccb5cc5857a55b5885e18e15558e1cc8575,0xb57aa5b4757a58757a5757af61ac1b5b4b5b4b588588b5ccb5ccab47aab47aa17a5551af007aacc7a8e1b4e18e15aa51e1b48b48111f008fd237f86f4381e15f,0x65a5af9b5a5a5a5a1e6cf1e1b488b4b6b4b6b4f008fd1c882e698981e28112229889f4f82eab42e9808383801e481112b82e2b88c3888f888c31e18e1b1b4b4b,0x11e281e18e15977a5ac1727a529ba9ba1e49b1cc9ccb11115b6757a1e25115b6757a5b1757aa07aa3701e2215211ab672527aac37aacc7c31e1b6babab6b1b6b,0x6b11e2b61e1b1bab6b1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_4:L2:=[[y8,y1,y3F,y0,y4,y3,y5],[y8,y1,yK,y0,yb,y4,y3,y5],[y8,y1,yK,y0,yb,y3,y5],[y8,y1,yK,y0,y4,yA,y3,y5],[y8,y1,y1y,y0,y3,y5],[y8,y1,y56,y4,y3,y5],[y8,y1,ye,y0,y4,yA,y3,y5],[y8,y1,y0,y3u,y4,y3,y5],[y8,y1,y0,0xeaeaeeeeeaeaeeee,y4,y3,y5],[y8,y1,y0,y01,y4,y3,y5],[y8,y1,y0,y08,y4,y3,y5],[y8,y1,y0,y4L,y4,y3,y5],[y8,y1,y0,y2,y4,y23,y3,y5],[y8,y1,y0,y2,yG,y3,y5],[y8,y1,y0,y2,y0E,y3,y5],[y8,y1,y0,y0Z,y4,y3,y5],[y8,y1,y0,y0Y,y4,y3,y5],[y8,y1,y0,y0Y,y4,y5],[y8,y1,y0,y0j,y4,y3,y5],[y8,y1,y0,yI,y4,y3,y5],[y8,y1,y0,y18,y4,y3,y5],[y8,y1,y0,y18,y4,y5],[y8,y1,y0,y2z,y4,y3,y5],[y8,y1,y0,0xfaaaffaafaaaffaa,y4,y3,y5],[y8,y1,y0,y00,yb,y3,y5],[y8,y1,y0,y1l,y4,y3,y5],[y8,y1,y0,yb,0xff0f0000ff0f0000,y3,y5],[y8,y1,y0,yb,y15,y3,y5],[y8,y1,y0,yb,y1j,y3,y5],[y8,y1,y0,yb,yD,y3,y5],[y8,y1,y0,yY,y3,y5],[y8,y1,y0,y4x,y3,y5],[y8,y1,y0,y1t,y3,y5],[y8,y1,y0,y1M,y3,y5],[y8,y1,y0,y4,y3i,y3,y5],[y8,y1,y0,y4,y23,y3,y5],[y8,y1,y0,y4,y1j,y3,y5],[y8,y1,y0,y4,yA,y3,yR,y5],[y8,y1,y0,y4,y3,y0J],[y8,y1,y0,y4,y3,yq],[y8,y1,y0,y17,y3,y5],[y8,y1,y0,yG,y3,y5],[y8,y1,y0,y0E,y3,y5],[y8,yK,y0,y00,y4,y3,y5],[0xf0f000a0f0f000a,y1,y0,y4,y3,y5],[y5x,y1,y0,y2,y4,y3,y5],[y5x,y1,y0,y4,y3,y5],[y5w,y1,y0,y2,y4,y3,y5],[y5w,y1,y0,y4,y3,y5],[0xf0f05000f0f0500,y1,y0,y4,y3,y5],[0xf0f08080f0f0808,y1,y0,y4,y3,y5],[0xf0f0a000f0f0a00,y1,y0,y4,y3,y5],[y0a,y1,y0,y2,yb,y3,y5],[y0a,y1,y0,yb,y4,y3,y5],[y0a,y1,y0,yb,y3,y5],[y0a,y1,y0,y1t,y4,y3,y5],[y0a,y1,y0,y1t,y3,y5],[y0a,y1,y0,y4,yA,y3,y5],[0xf0f0c000f0f0c00,y1,y0,y4,y3,y5],[y0T,yp,y1,y0,y4,y3,y5],[y0T,yL,y1,y0,y4,y3,y5],[y0T,y1,y0,y00,y4,y3,y5],[y0T,y1,y0,yb,y3,y5],[y3Y,y1,y0,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_4:LN true z_T 8 z_d8_4:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4031 5 [0x2e1ac17a7aa83e11e12229b1cc9ccb12212e2a2e412e5a07aa37022b8b82e3b8ab670a07aac37aacc7c31e13e51e231e1b1bab6b1959555b5292b588b5558f13,0xb29c6c6272b55c05b5880330b5112b528b5f9321b8b5118b5c18b5c1b5111051db8f13dbb5f32c6b5b5f32c6b5e19b5f13b5b1b58b5b58f57b5f13b5f1358588,0x5e28e1b5885e18e1f1388f1c85c6f325c6c65c05b55885885f135f13808f0d8f0d80b58118e1fbcfd1dd51818055518db888f138dbb5f32c6b58e1c6f13c6f13,0x8f578b5f13b5f138e122a222b59b5e199b5e022892a2a2e4ab4a3ab511b5ab531b5117b50ab53b511b822b8b1ab1ab599b522b59b5e09b5b59b59b59beaabe1e,0x10e1111f00fd0f0fd0f0f001e10e5beabea1e601e10e922fd21f2220e39e12229b19b12ed0ef00b19b190e13b83b83833bd3bd303030332a2abd3bd33bd83133,0x1011333030bd1133b1b4ddb10303338333bd33bdbd030363bd39ba89880e31e99889c880e1323a323a1e10e1b1babab10e51e10e51e6b81e2b83c3333f5e3c31,0xe201e10e1a7a7a80e1a27a72ad4ba8ba8070ba8ba80e6a7a70e1a7a7000200020e9a17aa371020e22ac37aaba7c30e3c8e10e1a77a0e1a97a7aa81e4c8e10e31,0xe60e1a7a7000200021e10e5111212110e5ac37aabe7c31e201e10e1a77a00b4000ad4727aa2b4e1070b4e10e6a7a70e3a7a7000200020eba17aa37100020200a,0xc37aabe7c30e3cce10e19ae1993e19aaac13e1c1aaa998999c4a3a92a192a1c1a3a8a8ab1ab1a9033903e38383b13b13c113232c11ab8a0c10c1b89c399989c3,0xc183c13c1c13c138e15e13e1955bbbb3555b85b8b2bbb2b85b855f0ee15e3212155533503035353b85b8599b85b85c1c15559555f0e5f0e151212553e17b2c3f,0xef0ec3999899980e8333bb3bb330306e50e13339393e30e16e10ef203e503030e2333633360100013e10e1aa7e1aa0e8333bb3bb33070999b1999b10e17a7a7,0xa7ab3b37a7a0e1a7a70ef207aa37aa3070a0e27aa97aa90e33e10e19e2be0ee1e699b19990e1323a323a1e10e1b1e1111b8111b81e10e51b81e2b803030e43c3,0x39333c31e201e10e148943e11e3b81b81131e598f589f5884343423a423a1e141448f4844baf9c4f584b1303330331e13e911b8111cf101b81113c33f58333c3,0x1e7cfcf1e1b1b18f58e08b14f96943e111b811b81131119b19b1434343431e1414f584b13e11e13e11e1cf13e11e149943e11e1b8111b81b91131e599b199943,0x43423a423a1e141484ba4b14b1303330331e13e511b8111cf101b81e2b811b8113c339333c31e2cf1e1b18b18222a2e400090f260ef20b3b33e1b3b3222999b1,0x999b12e2b82e1b822f41f412ecb8222b80eb71a37ab31070a0e47c3a97aac30e3b33b330e122a2e298ba9be82e3b82b8b299b222298982e2b8222b82ef0070a3,0xa07ab299b2b0be8b08b0b0c8b1b4f12b1b21a37ab212227c3ab07aac3b2b2b0fa299b2b299b0f4ab29b29b1b18b0b0fd1088b122a2229ba9ba22b822b8b299b2,0x9b19b12ed7aa7b299b2b1c8beb1b2a7b27a7ab29b2922a2e299ba9992e1b8222b82b9b299b22229e12e2b8222b82eb70a3a07ab299b2b088b0b1e1b21a37ab21,0x2e2b822b8227c3a97aac3b2b09b299b29b29b18b18a7a7a9e2a27a72ac11e499b1999a7a71e6a7a7a7a7a07a70a31e1b488b4b1e111121211a270a072ac37aab,0x17c31e291e1b18b1855585e198985e105f1c5e11e498ba9fd0ac85e11e45e8f0d50551e1b488b4b1b4f19b11e55e205e1f1c555b6555db1141e1b18ba89e2b40,0x90e5b8000b80b9bd33bd03099b19990e1929a929abd33bd0e1b1e1000b8000b80ebbd13e1bd10d50d50b800b8009c3999b19c30e3bd3bd30e158858e11e1cf,0x1e68e15b45b41e15588558ba58585ba5ba1e1808f0d808f0d8e1b4e111cf11cfcf1e58db888fd0a28db8e1989893381e231e59898b433b41e1c153c135c1ba8e,0x1b1babab11e1303f0d303f0d8383b13b4311c11131ecc1db3c1c1fd0c83db8e15c0c05b6bab6ba1e1c4f7cc08c0c155111f59baf59ba5c05c01e151e25b6b05b,0xb65c05c01e1c40c0f0dc00c4f0db6b0b0b6e211511b61e1c4b6b0055c0c1c4dbc0b6c4f59c0dbb6b0b6b05c095933ba1e1c1f7c3c13c1c181119b19b1535c01,0x21121e15b05b05c05b11e1303f0d303f0db63b03b13b6311c11131e1c1b630c103c1c1db3c1c1fd0c73dbb1b0b6b1b08ba80e11e46e10e11e10e16e11e10e51e,0x201e10e12e10e11e12226e12ed1e10e51e201e10e15aa50e11e46e150501e150505a5a1e10e51e201e10e158950e11e46e150501e1505056561e10e51e201e10,0xe12e1933bab2ba33c1b2222b8222b82229b19b12efa0b23c13b2beb0033b0033b033b033b13b63b21b0133b213ac1b2b033b233c1c1b23b23222b1c3b0e0fd0e,0x8b1c3b1b0b0b15aa5933bac133c1e1b8aa5b8555f0ee15a5a55a55a52a152a15aa5aa5a5a3e1c4033b6033b63b03f0e3f0e3c11b6132c11525c1b633c133c1c1,0xf0e3f0e3aaaf0ec3f0ee2c3f0ee15775b6bab6ba1e1ac1727a52111f59baf59ba57571e251e25b6757a57571e1a07a70a3b6b0b0b6e21e22111251e2b61e1af0,0xe72527aac37aaf597c3b6b0b6b0b58b5e1080b502eba2a0f270b5b4aa322b581b51b51b5a3b5e00b5081b51b500101b5a3b5f27b5622b1af21a2e10e1f908fd1,0xd182226e12ea02e10ef006e10e12e3b48fd23ab4f748fb48f918222f208fd10282eafd2082e1beb4beb4b488b4beb4beb4fd216fd21988f7bf89fd21afa3f47f,0xd1f5fd21d8faa82e10e1c133c12226e12ed0ea10e163630e198980e1c133c10306e10e1c133c10e16e10ea10e163630e19aabe0e1c133c10a09b19b10e1c1c1a,0x3ac10e1b1abea0ef00c13c130e12229e12e2a22b599b5222998999a7a722b8b822a2b8b5a7aab52e1a7a72e1a2b599b58e1b1e12e9a2e1b589b599b59b598e12,0xe10e1b533b52b8222b86e12ed0ef00b53b530e192979792010b90b901000313bb3bb310b80e2b86c26e2c20e13339393e30e16e10ef203e50e5333633360e33e,0x10e198980e1c133c10b8000b86e10e1c133c10e16e10ef0063630e1a27e1a2020b90b902000919bb9bb910b80e2b86c26e2c20e17a7a7a7aa7a70e1a7a70ef20,0x7aa97aa90e57aa67aa60e36e10e19aa80e19e10b8000b86e10e1b0a9a0e16a6a0ef006e10e19aa80e11e2b8111b86e10e11e10e16a6a1e10e51e201e10e12e10,0xe19e12b8222b86e12ed0ef006e10e12e10e11e12b8222b86e12ed1e10e51e201e10e1515e21000bf0bf005055155b5b551515e216d36e2d35ef90050550e9555,0xb5555b555505550555655560b50b5e10e15b5950e1b5e02b5952b5e08b5fa0b5b50105516e1505052b5752b5b555b5c055b5b5505056560efa0b50b5e06b5e06,0xe3b50f60b5e06b5e060e158c050e1b58fd1d650105516e150505c05b5505056560eaf600b56b560e15b5750e1b5e02b5a52b5e07b5ab5b5010551a7a7505052,0xb5752b5b555b5755b5b5505057570efc025200b5e06b5e060e5b5e06b5e060e157750e1b57a5010551a7a75050575b5505057570ec500b56b560e12e1a7a7b51,0xb57b5e01b5b51b50b5ab50112b8222b8a7a72ef80b5e20b59b50b5b5b488b4b1e1222b5e29b5e40b50b59b5e09b5e06b18b183e10e11e2b8111b83e10e11e10e,0x16e11e10e51e201e10e1b0981b09b21b08b080e1b28bab20200026e10e8b21b0bbb0bbb210b006e50e3b2b0b0b20b00e26e30ef00b26b260e1b0981b0981b08b,0x80e1cb8ba80200026e10e3b0030e3b01b0bbb0bbb010b006e50e3b0e10e3b06e30ef006e10e1323e223e32303330221e2b8111b83e193e21e4b088b0b1e1303,0x330331e13e51e59ba90909996999b1961e231e1b18b18b03ba30e11e763630e11e10e16e11e10e51101e10e12e10e1b57ab52b8222b8a7a72ea02e10ef00b56b,0x560e1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_5:L2:=[[y5v,y1,y0,y4,y3,y5],[y3X,y1,y0,y2,y4,y3,y5],[0x3322ffaa3322ffaa,y1,y0,y2,y4,y3,y5],[yr,y2P,y0,y2,y4,y3,y5],[yr,yV,y0,y2,y0E,y3,y5],[yr,yV,y0,yI,y4,y3,y5],[yr,y2g,y0,y2,y4,y3,y5],[yx,y1,y2f,y2,y4,y3,y5],[yx,y1,y2f,y2,y3,y5],[yx,y1,y2,yb,y4,y3,y5],[yx,y1,y2,yb,y3,y5],[yx,y1,y2,y4,y1I,y3,y5],[yx,y1,y2,y1I,y3,y5],[yx,y1,y0m,y4,y3,y5],[y2Q,y1,y0,y2,y3,y5],[y05,y1,y0,y2,y4,y3,y5],[y05,y1,y0,y2,y3,y5],[yW,y1,y0,y2,y4,y3,y5],[yW,y1,y0,y4,y3,y5],[0x5050545450505454,y1,y0,ym,y4,y3,y5],[y03,y1,y0,ym,y4,y3,y5],[0x5500ddcc5500ddcc,y1,y0,y2,y4,y3,y5],[yp,y5j,y0,y2,y4,y3,y5],[yp,y1,y0,yw,yb,y3,y5],[yp,y1,y0,y2,y0Y,y4,y3,y5],[yp,y1,y0,y2,y0j,y4,y3,y5],[yp,y1,y0,y2,yY,y3,y5],[yp,y1,y0,y2,y1M,y3,y5],[yp,y1,y0,y2,yG,y3,y5],[yp,y1,y0,ym,y4,y3,y5],[yp,y1,y0,y27,y4,y3,y5],[yp,y0,0xdddd8888dddd8888,y2,y4,y3,y5],[yp,y0,y2,yb,y1j,y3,y5],[yp,y0,y2,y4,y3,y0J],[y1a,y1,y0,y2,yb,y3,y5],[y1a,y1,y0,y2,y1M,y3,y5],[y3L,y1,y0,y2,yb,y3,y5],[y5j,y0,y2,y4,y3,y5],[0x5555ff005555ff00,y1,y0,y2,y4,y3,y5],[0x55dd00cc55dd00cc,y1,y0,y2,y4,y3,y5],[yg,y2g,y0,y2,y4,y3,y5],[yg,y0g,y0,y2,y4,y3,y5],[y2O,y1,y0,y2,y4,yA,y3,y5],[y5i,y1,y0,y2,y4,y3,y5],[y2N,y1,y0,ym,y4,y3,y5],[yV,y1,y0,ym,y4,y3,y5],[y2L,y1,y0,y2,y4,y3,y5],[yL,y1,y0,y2,yY,y3,y5],[yL,y1,y0,y2,yG,y3,y5],[yL,y1,y0,ym,y4,y3,y5],[yL,y1,y0,y27,y4,y3,y5],[yL,y0g,y0,y2,y4,y3,y5],[yL,y0,y08,y2,y4,y3,y5],[yL,y0,y2,yb,y1j,y3,y5],[yL,y0,y2,y4,y1j,y3,y5],[y1A,y1,y0,y2,yY,y3,y5],[y1A,y1,y0,y2,y4,yG,y3,y5],[y1A,y1,y0,y2,yG,y3,y5],[y1A,y1,y0,ym,y4,y3,y5],[y1,y0I,y0,y2,yb,y4,y3,y5],[y1,y0I,y0,y2,yb,y3,y5],[y1,y0I,y0,y2,yY,y4,y3,y5],[y1,y0I,y0,y2,yY,y3,y5],[y1,y0I,y0,y2,y4,yG,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_5:LN true z_T 8 z_d8_5:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4048 54 [0x3e10e11e2b8111b83e10e11e10e16e11e10e51e201e10e192979792010b90b90100b80e4b8313b93b9310b80e2b89c298999c20e13e193e20e1b1e10ef003e30,0xe33393330e33e10e1c42c41c41c42303b93b9303b83e2b8313232313b930303b9c4c2b4b6c4b4b4c23e6b63e1c4b4c4b4c4b6c4b63ef70b43e2b43e5b4e17b03,0x7d932e2d92227b3d97b3b37b0d97b6d97d9fd1897d9d9b6b0b0b9d9b9b0b02e377b7b3b3d9b3b3222beb0beb02e1b3b3d9b3e0b6b0e1b6b6d9b6d92e8d92e1b3,0xe5d9b3e1d9b0d9b0b3ab3aa37b37ab3fa47b37b3e37aad97aad97aade7aab1b3b33b3e077b3b37e1b7b3e2d9b3e17b3b37b3e03b3b33e1d93e27b3b37b3b37b3,0xb37b3d97b37b33d93e5d9b6d9b62a2e47b3ab3fa47b3e07ad97aa7ade7aa2232e5722b72e2d92e5b3b3d9b3e0b63d9b6d93b63b637b3a7b3b37aa7ad97a7ab3e,0x2d9b3e1d9b6d9b6b7e34e1b7e04b7eadeb7e2b6b9b9b7b9b7b742b3b342442b7e12b77b7b6e14b7b74b7eb4b34b34b7b74b7b74b34b3b7b3b7b3b7e2b3e1b7e1,0xe3d70e7d7fc00e8c42c4b6c42c4b6c4b6c4b6c4bec4b6c4bec4b60e1c4b6c4b6c42d7dfc4d7d720e8c4f25d7fd225c4d7d7f25c4d7d7dfd7dfc4d70e3dfe10e,0x5c4d7d7fd224c4d7d7f0a0e7fc00ebbeb6beb6beb6beb60e1beb6beb6d7dfd7df0e3d7fd223d7f0a0e3dffd174dffd1740e15e305550ef605e2255525ef10255,0x525ec05e10e1d70c4f25d7fd0b5c4d7d7f250e3d70f62c4d7d7fd0b5c4d7d7fd0b50e15e305550eb5ef7005e10f620d7fd0b5d7fd0b50ef30d7fc000d70e5beb,0x6beb6bebeb6b6bebeb6b6be2f042b6b6be2b6b6f04f810e1beb6beb6d7f22f09f04f09f04d7f22f042f09f04f092f04f220e3dff22dff220e8d7f0af09f04d7f,0xaef09f040e5f04f25f09f04f04f75f09f250edfc00e5beb6beb6bef22b6beb6fd2220e1beb6beb6f22f04f04f220e3f22e10e3f0af04fb8f040e12e40ed2e2fd,0x2212e9f0bfd226f0bf920e3f0afd227f0bf0a0e3f0afd228facf0a0e1be77be0e11e4f2afd22af70f2a0e11e10e1be7be71e10e51e201e10e1327b97b932020b,0x90b9027b83e17b80010e611010e21f08c2fd22cfd240f6df50f08c20e17e13be7733770e3be7be70ef20773377330e373730e53f08333fab330e1377be0e17fd,0x22bf9a7010001f08fd22ef3ef080e17e10e3be7be70ef007fd22f7f080e1a27b97b9a2020b90b90200b80e6b8b8818bb8bb810b80e2b888c2c28e1f71f468c20,0xe17a7a7a7aa7a70e3a7a70ef207aafd2327aafb90e57aafd2337aacc0e3ccc8f2fc80e1baaa80e1fd2308fd1d980b8000b8ccfc18f52f3f80e1baabaa0e3baab,0xaa0ef00ccfd234fafcc0e1999808383808e1bc983fd2509388bcfd2388380808d0868f0c8886c6c6f32b0c6c688999b09b099ba8e3b1bab0b18998c699f328e1,0xc6f32c6b19e187989a89f0c889889898b19b198e1333b703e1b70bce09bce08bce2b70b70bcb6bc6bcf0cbce06b7b733b7b7b099babcbc333b03b0b7b7b0b1b6,0xb6b0f0cb1b73b73b73b73b7e23b73bc33bc32b7b7bc2b19b19bcbcb7b73b6bc3bc3b1b7b6b7b72b6bbb6bbb02b70bcb9bcb9b70bcb8bce2b8bc2bcb600b70bcb,0xc2bc1b7b9b7b9bc1b6c2b6f0cb6e0c2b7b7b6b6b0b7b6b7bce5b0bcb0b7b7b0b0b6b6b0f0cb6b7bcb7bcb7bcb7bcb7e2b6b7b6bce3b7b7bcb6bce3b7b7bcb6bc,0xe1b6b7b6b72220e52e57aab07aab02227aa67aa60e32e1b0e12e46e32e10e92e602e10e36e10e1505000bf0bf00515e215155b2b251555f03d3f03e2d35e205e,0x5b25e305e2f035e60e95e305e30b20b2e10e174737ba1b2b21b2e021251124217b2bbb2b211447ba7b1472477242b2b244744740f1e0f1e2b22b22b2fd123b2e,0x4baf9cfd124b2b2204002b25f03fd124fd124f03b2e1474737ba1b2b21b2e021251124217b2bbb2b211447ba7b147242b2b244744740f1e0f1eb2f23b2e2bafd,0x42b2b2204002b2225f03fd042fd042f03b240e3bf0bf00b21b2e21b21b2e210b006e50e3b2e70b00e26e30edb2e10e3b2e1050e1b2e10e15050e5515e215155,0xb2b2515556e55e205e805e265e40e95e605e500b2e10ec83b09b0983b0bcb0bbb0bbb0b00b006e50e38b0b08b0e2b60b00e26e30ed8ba8ba0e36e1050e16e10e,0xc83b09b098d0b0bcb03b03b0bc0b006e50e388b0b088b0e10b00e26e30ed8ba8ba0200026e10e36e10ecb21b2e21b21b2e210b006e50e3b2e50b00e26e30edb2,0xe1020002b2e10e3b2e10e72e47a7a2e17a7a0e32e10e92e1b0e12e3b0e1b6b02e602e10e3ccdedecc0e1c0b0c0b05b2b25b21b2b0b2551b21b00b25511555c0b,0xc0b05b2b25b2e1c00c0c00c0b6b0b0b6e25b25b25b25b25b2b25b2b65b25b2555b2b27b2e1c0c0b00555b2c0e1d8c0b6b0b6b00e12e1b6b0b6b02226e12e10e,0x92e602e10e36e10e1505000bf0bf00515e215155b2b251555151556d36e2d35e205e5b25e205e265e40e95e605e10b20b2e10e15050e5515e215155b2b251555,0x151556e55e205e5b25e205e265e40e95e605e500b2e10e7bf0bf00b21b2e21b21b2e21050101056d36e2d30e3b2e70e36e30edb2e10e3b2e10b20b2e10e52e1b,0x6b0b6b02e16e12e10e92e602e10e36e10e220e22000b90b900b2b8b2e2b8b22b2e22020101026c26e2c20e3b2e50e36e30edb2e10e3b2e10e3b2e10e220e2201,0xb90b901b0b8b09b09b0b8b01b0b9b0b9b01020e22b0c2b0e0b6b0c20e3b0e50e1b0b0b6b0e00ef00bae10e3bae10e3f18f23f18f230e14e5b74edd2444b7b7b,0x9b7b9b7424442442b74442b7a5b6e14e1b7e94e6b74e1b7f3bb7f10b7e044f3bf10f3bf10b7e144a44b74e5bb4e5b744d2444b7b7b9b7b9b7424442442b74442,0x4e1b75a7a74e1b7e94e6b74e1b7e1443e1b7e1277277b8aab81bbbb1011babbbb0bb0ba112332b1fd134bab177aaa7a7aa0f1e0f1ebaba7a7fd122afd122aba7,0x7bae000baccfd134fd134cc4b9444b24b9000b90b9004b84e2b80020e4201020201d2c2d2e0f7ed2c20040004e70e34e10ef004e10e34e10e33e10e199980838,0x3808e1bc93938bc8380808d08688fd24efd24f8e166dcdcb0b0dcdc9b099988b099b08e3b1b0b0b1892982dc99b48e1b1b4dcb19e18298928989889898b19b19,0x8e1333bc03e1bc0bce09bce08bce30bc0bcb0bc6bcfd144bce06b0b033b0d9b099b03b0333bcbcb0e1b1b0fd144b0b0b1bc39333be33bcb03bc3b13b63bc3ba3,0xbcbc323bcbc2b19b19bcbc3bc3b0bc3bc3b1b0b0b1b02b00b00b02bc0bcb9bcb9b00bcb8bce2b8bc1bcb000bc0bcbc1bc2b0b9bcb9bc2b0c2b0fd241b0e0c2b0,0xe2d9bce3b0bce0b0e3fd236b0e0bce3bebce0b0b0bcb0b6beb6bebce8b0bce6b0bce1b0e10e3b0bfbf0bf0e181b0cbb0b081b01b0cbb03b010b006e50e38b0b0,0x8b0b0cbb0e00e3b06e30ed8cb8cb0e36e1050e16e10e7b00da0e383b09b0983b0bcb0bbb0bbb0b60b006e50e38b0b08b0e2b60e3b06e30ed8ba8ba0e36e1050e,0x16e10e7b00d40e383b09b098d0b0bcb03b03b0bc0b006e50e388b0b088b0e10e3b06e30ed8ba8ba0200026e10e36e10e7b00fd0970e381b09b0981b01b03b03b,0x10b006e50e38b0b08b0e10e3b06e30ed8cb8cb0200026e10e36e10e144a4e4b7fd2294e6bb4e3744b6444b707ab704e3b74e22427a7aafd05174e1b7b6b7b6b,0x7e2b6b7b64e6b64e1b6b6b7b744ccf30d7ccb6b7b6b7000b40e57aa7b0b6b0b6070b0b6b0b60ef807e1a7a700020207a7aabe77a7a0e37a7a0e3ccdedecc0e15,0xe915e1155b655b25e5cbe1c40c0c00c4b6b0b0b6e25eab65e4cbcbb6cbe15e3c0c0c4c0b6c4d7c0b6b0b6b05e915e1155a55b25e5cbe1a0770ab6b0b0b6e25ea,0xb65e475e1b0b0cbb6cbe1552527a7aad77b6b0b6b00e3b0bf0bf0e181b0bab0b081b01b0b6b03b01000bf0bf006e5000b00e18b0b08b0b0b6b0e00e36e30ed8b,0xa8c40e36e1050e16e10e4b00e23993b0bcbcb0bbbbb0bbbbb0bcbc2bc2b0bbbb2bb2b0bcbc0e16e10b000b0e12b02b02b0b6b600660e58ba8ba2ba2ba0e56e15,0x6e10e3b00e483b09b0983b0bcb0bbb0bbb0b60e56e5000b00e18b0b08b0e2b60e36e30ed8ba8ba0e36e1050e16e10e7b00e483b09b098d0b0bcb03b03b0bc,0xe56e5000b00e188b0b088b0e10e36e30ed8ba8ba0200026e10e36e10e5b07c07b0e07b0e1006605501991b012737b033711b011b0bbbbb0bbbbb0115bfbf5d3,0x66d30e57c07c08c08c00e1fd08306e1000fd0830f546e10e68b0b08b0b0c0b0e00e36e30005050081b0c0b0b081b01b03b0e01050bf0bf056d36e2d30ed8c08c,0xe36e10f5406e10e5b07b67b0e07b0e100660bfbf01bab01b01273bbb033711b011b033b033b0110bfbf06e10e57ba7ba8ba8ba0e56e10e16e10e68b0b08b0b,0xb6b0e00e36e3000bf0bf0081b0bab0b081b01b03b0e01000bf0bf006e50ed8ba8ba0e36e10e36e10e5b0e47b07b6700660e13993b0bcbcb0bbbbb0bbbbb0bcb,0xcb0bcbc7bbbbb0bb27bc10e16e10e58ba8ba7ba7ba0e56e10e16e1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_6:L2:=[[y1,y0I,y0,y2,yG,y3,y5],[y1,y0I,y0,ym,y4,y3,y5],[y1,0xaaaaff00aaaaff00,y0,y2,y4,y3,y5],[y1,0xaaee0000aaee0000,y0,y2,y4,y3,y5],[y1,0xaaee00ccaaee00cc,y0,y2,y4,y3,y5],[y1,y0H,y0,y2,yb,y3,y5],[y1,0xaaeeeeeeaaeeeeee,y0,y2,yb,y3,y5],[y1,y0g,y0,y2,yb,y3,y5],[y1,0xafaa0000afaa0000,y0,y2,y4,y3,y5],[y1,yK,y0,y2,yb,y3,y5],[y1,y3E,y0,y0E,y3,y5],[y1,y1y,y0,y2,y0E,y3,y5],[y1,y1y,y0,yI,y4,y3,y5],[y1,y1y,y0,yI,y3,y5],[y1,y3D,y0,y2,y4,yA,y3,y5],[y1,y3w,y0,y2,y4,yA,y3,y5],[y1,y0,y4U,y2,y4,y3,y5],[y1,y0,0xddcc5500ddcc5500,y2,y4,y3,y5],[y1,y0,0xeeaa0000eeaa0000,y2,y4,y3,y5],[y1,y0,0xeeccaa00eeccaa00,y2,y4,y3,y5],[y1,y0,y08,y2,yb,y4,y3,y5],[y1,y0,y08,y2,yb,y3,y5],[y1,y0,y2B,ym,y4,y3,y5],[y1,y0,y4L,y2,y4,y3,y5],[y1,y0,yw,y4,y23,y3,y5],[y1,y0,yw,yG,y3,y5],[y1,y0,yw,y0E,y3,y5],[y1,y0,yj,yG,y3,y5],[y1,y0,y2,ym,yb,y3,y5],[y1,y0,y2,ym,yY,y3,y5],[y1,y0,y2,ym,yG,y3,y5],[y1,y0,y2,y4G,y4,y3,y5],[y1,y0,y2,y0Y,y4,y3,yR,y5],[y1,y0,y2,y0j,y4,y3,yR,y5],[y1,y0,y2,yI,yb,y3,y5],[y1,y0,y2,y18,yb,y3,y5],[y1,y0,y2,y2z,yb,y3,y5],[y1,y0,y2,0xf8f8fcfcf8f8fcfc,y4,y3,y5],[y1,y0,y2,y00,yG,y3,y5],[y1,y0,y2,y1l,yb,y3,y5],[y1,y0,y2,0xfcfcf8f8fcfcf8f8,y4,y3,y5],[y1,y0,y2,yb,y26,y3,y5],[y1,y0,y2,yb,0xff00ccccff00cccc,y3,y5],[y1,y0,y2,yb,y4,y3,y0J],[y1,y0,y2,yb,yS,y3,y5],[y1,y0,y2,yb,y3i,y3,y5],[y1,y0,y2,yb,y4r,y3,y5],[y1,y0,y2,yb,y23,y3,y5],[y1,y0,y2,yb,y3,y0J],[y1,y0,y2,yY,yG,y3,y5],[y1,y0,y2,y26,y4,y3,y5],[y1,y0,y2,y26,y3,y5],[y1,y0,y2,y4,yS,y3,y5],[y1,y0,y2,y4,y4r,y3,y5],[y1,y0,y2,y4,0xffaa3322ffaa3322,y3,y5],[y1,y0,y2,y4,0xffaaf0a0ffaaf0a0,y3,y5],[y1,y0,y2,y4,yA,y3,y38,y5],[y1,y0,y2,y4,0xfffaf0f0fffaf0f0,y3,y5],[y1,y0,y2,y4,y3,y0J,0xffffffffff00ffaa],[y1,y0,y2,y4,y3,0xffffffff44440000],[y1,y0,y2,y0W,y3,y5],[y1,y0,y2,yS,y3,y5],[y1,y0,0xf0f0f4f4f0f0f4f4,y4,y3,y5],[y1,y0,y1N,yb,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_6:LN true z_T 8 z_d8_6:=lSF (nl:=182) (nx:=z_x7) (dH z_P 4094 106 [0xe68b0b08b0e2b60e36e30e583b09b0983b0e0bbb0bbb0bc0e56e50ed8ba8ba0e36e10e36e10ea88b0b088b0e10e36e30e58d0b09b0983b0bcb03b03b0bc0e56,0xe50ed8ba8ba0e36e10e36e10e220102010e38b0b08b0e10e36e3000b90b9008b8b09b098b8b01b02b02b01020101026c26e2c20ed8cb8cb0e36e10e36e10e220,0x20e57e1a7a70e27a7aabe7000b6b9b90b90007b8ae17b8b62b6bbb6bbb62070b6c2b6e0beb6c20ed7a7a0e37a7a0e3ccf30f3ccc0e2200020e5b6e50e1b6e1,0xbeb6010b6b9b90b9001b6b8b69b69b6b8b62b6b9b6b9b620e5b6c2b6e0beb6c20e6d20e5d7f30f30d70e3dff0bdff0a0e3d7f30d7f300ea3c0c03c0e1bec00e1,0xc0e1bec00105050131c0e131c01c0e0bec010e5c0d3c0e0bec0d30ed3c03c00e33c03c00bb0d7d8d7d80eac0e5bec00e1c0e1bec001050501c01c0e21c01c0bf,0xc0bfc01000bf0bf00c0d3c0e0bec0d30edc0e10e3c0e10fd0b00d7d8d7d80e1bbb2bbb7b733b7b7b5e44b5e04b5b5c5c5b6b5b7c5b0c0c5c0c0c5d8c0b703bf3,0xbfb70b51b5e21b541b55b5400b51b5b511b55b7c55b51c0d3c0e0d8c0d3b5e5b7e23b73b5e6b6b5e1bbbb4b5e1b6b7b6b7525152515e2a5ef20303b93b9305b8,0x5e2b85511525523177b2c4c2b6b6c4d7b6c25e13e95e6b655de5e23e5b6bab6ba5585e2c65ee85e1808bf8bf8055155585051551155b54b5451515e218d3888f,0x138d35e1b5e18e1c6f13c6f135e6855f13555b5b54b5e18e17e10e1b3b37a7a0e1a7a70e17a7a0e37aa7aa0ef003e10e1b3bbb3bb77b3bb77b30e2a007b3777b,0x3b31b377b3177b3b30e3a7a70e577b3e1770e8b3e0deb3e0b10e4100010e771b3b371b3b30e37b37b30e53f00333de330e1b3277b32770e17b3777b3e077b3a7,0x70e1a7a7020e2272b3ab3b3720e8b3e0deb3e0b10ef4077b3a77b3b30e37a7a0e5b3e0deb3e0cc0e1b37a70e17b3777a0e1a7a70e17ab370e3b3deb3cc0ef207,0xa7a0e12727aaa7a7772ba33dd22ab8b8adda9b8dd11bbddbbbb1dd110bb0ddbbbb01177b1ddfd137b10b40b4ddbaddba7a7fd129afd129add77dde000ddccfd1,0x37fd137ccddfd137272777aaa7a7b4a77b8aab81bbbb1011b4bbbb0bb0b4113223b1b4ddb10b40b488ddb47a7fd126afd126ab477b4e000b46fd126fd13663e1,0xb02b40b02b403e5b0e2b6b0b6303b9303b93e9b03e3b83e2b8313bb3bb313b932323b9b4c2b4e0beb4c23e6b43e2b43e5b4b0b4b0b7b7b4b4b7e02b4bbb42b4b,0xbbde5b6bdb4b7b7b4b6e1b70bdb9b70bdb9b7bdb7bdb7bdb7bdb7e2b4b7b4bdb8bde2b8bd2bd0b70bd2bdb9b71b71b4b9b4c2b4e0b6b4c2bde3b7b7bdb4bde3b,0x7b7bdb4bde1b4b7b4b70e420102017e1a7a70e27a7a7000b93b90e1b90ed7b8ae17b831323231070c4c2b6b6c4beb6c27a7a0e37a7a0e33e10e1b0b4b4b0b4b4,0xb02b40b02b40bde5b0e2b6b0b6bd0bdb9b00bdb9bde6b0e1b4e2bdb8bde2b8bd1bd0bd0bd1bdb9bd2bd2b4b9b4c2b4e0beb4c2bde6b4bde6b4bde1b4b0b4b00e,0x1b07b07b0c0b0c000050500b4b40e71991c0117c07c0bebe71b9c011c0bbbbc0bbbbc011bf55bfd3c0bed37c07c0e20e1fd0840ccd8d8cc000fd0840f40d8e10,0xe6b0c0b0c0b0c0b0c00e3b0c0b0c0000500050e3b40eac01c0e21c01c0e0bec010bf05050bfc0d3c0e0bec0d3c0e10e3c0e10f400d8e10e1b433b4bce09bc9bc,0xbc9e1bc33bc8e1b1e1bc033bc033bc393e283bc3b13b13e1bce03330bc0bcd0bc6bc9bce0639333bcbc313bcbc19e189bcbc3bc39bc3bc38e1a7a7a271a27177,0xa77aa7a7a7a7a7a7303b9303b97a3a7a3e97b8ac100a07ab8313232317b870a0ab89c299989c27a37aa7aa7ac17a97aa383e58e15ec25152515edbbe1303c930,0x3c93e55e2b8555b85e1f0e5e415152bb152555bbeab2f68f14f68e2f14f68e10e13e1bbe10e16e100da0ecbbe10303e3010001bbe10e57e1bbe30e1a7a700a0e,0xcbbe10a07aa7aa0e3bbe10e53e50e16e100da0ec3e10e33e30100013e10e53bcbcbabcb03bc859c09588bce10e16e10e8100010ec3bce03bce00e53666366631,0x33bce01010bf0bf016d36e2d30306e10e53bcbcbabcb03bc888ba8b088bce10e16e10e8100010ec3bce03bce00e5366636663133bce01010bf0bf016e50e36e1,0xe533393933989e283e10e16e10efd03e50e533363336333bb3bb330e56e50e33e10e57a7a7a7aa271a271a7a70e1a7a70e8b9000b90ec7aa37aa30e57aa67aa,0x6313232310b80e2b86c26e2c20e33e10e12424e37b270b40b4b4773242424fd1284b54e28f481414147fbef0244204002b55d755f1ff02f02f1fb5e141b51bb1,0x4e2b17f0272424e37b270b40b4b47734f274b5444814141479f0244204002422514142212b8955f1ff02f02f1fb541b51bb14e2b17f0275e4b35e515e1155b3b,0xf5ec0505e21555100b30ea550555b3555b355505550555f33555f33b31b3e210e5b1d39f33b1c09d30b30b3e10e15e8155515ef00be555b00b0bfb00b0bfb2e1,0xb088b0f12f76f12f765151555155b05e8b0fa25e2155b2b251555b0d3b0e0c0b0d3b2b24b2e1b08b085e8155515edbe555b009bf90b0bfb2e1b088b0b1f76f12,0xb155b05e6b05e2155b2b25155515155b1d39b0b1c09d3b2b24b2e1b18b080e17a77a7ab99b977ab977aa7a70e1a7a70e6b9000b90ec7a7a0e37a97aa919bb9bb,0x91020b90b9029c2999b19c20e39e10e13e593e8b088b0b1e13e203da303da3eb93e693393e3bb3bb339ba90909996999b1963133313e1b18b180e13bde0be3b4,0x59c095b4c0bde10e1b1b6bab10e61000100bd0ed3bd3bd0e33bdfd0ae3bde01bdbd33310bf01010bfb1d39b4b1fd0ae9d3030bde10e57a77a7ab99b977ab977a,0xa7a70e1a7a70e6b9000b90ee7a7a0e37a97aa919bb9bb910b902020b99c2999b19c20e39e10e15ef10155515e405e50e8bf000bf0e55e6155515e405e40d706e,0x55e20d7116d36e2d30e330003e1bce0b6bcb0bcbc3533353c00e16e10030eb100010e93e613331330e33e10bf00306e500bf0bf03113d333363d30e15e625552,0x5ec05e50ef605255525ec05e10e1f0f06e50e3f0f0f4b6e50e5b3e6c0b3beb3e11b3c0bfb31b3bfb3bf0e3bec0bec00ea50105010e5b3e61b3e01b3b30e3b3e1,0xe1b30b3e0fd248b3e0d80e5d8d3fd23cfd23dfd1c0f8ad8d30e15ec155515edb2b23b2e0b003bfb003bfb03b03b63b635e4155515e4b05e1b2b24b2b244b2e1,0x555b0d3b0e0fd0b3b0d3b0e15eef3b5e215551f3b5e205e50e6100010e55e2155515e405e40f100c4f10c4f105e300c4d3d2d2c4d7d2d30e15ee155515ebcb3c,0xb3c403bfb603bfb63b03b63b635e2155515e4b65e4bbe1cbe1bbbbb2c4d3b6b6c4d7b6d3b6b0b6b05ee05e50e95e605e10f4b06e10e330003e1bce0b6bcb0bcb,0xc3b03e2b60e16e10030eb100010e93e613331330e33e10bf0e66e5010bf0bf01363336330e15e625152515ea05e5000b9000b90ed5b8555b85ec05e311552255,0x2001515252016c26e2c2550e36e50e15ee05e50e95e605e2155016e10e5b3e6c0b3beb3e12b3c0b9b32b3b9b3b90e3bec0bec00ea20b9020b90e5b3e6b8b3e0b,0x8b3b30e3b3e101010e210e9b3e0fd249b3e0d80e5d8c2fd23efd242fb0fcfd8c20e15eef3b5b95b9515b951f3b5e205e50e6b9000b90e55e2b8555b85e405e21,0x515201525550e1c4f10c4f1055525200c4c2d2d2c4d7d2c20e13e2b63e2b03e1b02c41b02c41b0e2b6b0b63e603b9303b93eab8333b83e4b63e21b6132313233,0xb63e653b93b93b2c4c2b6b6c4d7b6c2b6b0b6b05ec25152515e93e203b9303b93e55e2b8555b85e495e21515231525553e5555b85b87b29c2999b19c2b1e1aaa,0x7a7877a28727aa0b40b4b4823237a7f2faf2fa8b8ab8ab8a897788181bb1bb8bb8008181bb00101bb8bb6f21f216778f218b1b188f21f8d85ec25152515e93e2,0x3b9303b93e55e395e295e21515231525553e5555b85b87b29c2999b19c2b1e1f38f05f05f38f05f38f38f05f0ff05f05f0f6e7f382f05b6f052f38b6f05e56e,0x5f050f05b4f050f05b4f05e16e7f052f05f38f052f05f386e7f0f6e90666066f0f0e17e1a7a70e1a7a70ed7a7a0e37a7a0e3ccdedecc0e53c0c03bec0bec00e1,0xbec0bec00ed3fd2433f8b0e33fd2443d80bb0d8fd245fd1bfd80e5b3c0c0b3e0c0bec0fd0b70e3bec0bec00edb3fd246b3f950e3b3fd247b3d80e3d8fd24afd1,0xc4d80e57e1a7a70e1a7a70ed7a7a0b8000b87a7a0e36e10e15e6255525ef400ef605255525e8155515e10e1906e50e390f636e50e1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8_7:L2:=[[y1,y0,y1N,yb,y3,y5],[y1,y0,ym,y00,y4,y3,y5],[y1,y0,ym,0xfafafefefafafefe,y4,y3,y5],[y1,y0,ym,yb,y4,y3,y5],[y1,y0,ym,yb,y3,y5],[y1,y0,ym,yY,y4,y3,y5],[y1,y0,ym,yY,y3,y5],[y1,y0,ym,y4,yG,y3,y5],[y1,y0,ym,y4,yD,y3,y5],[y1,y0,ym,y4,yA,y3,y5],[y1,y0,ym,y4,y2v,y3,y5],[y1,y0,ym,yG,y3,y5],[y1,y0,y4G,y4,y3,y5],[y1,y0,y3o,y4,y3,y5],[y1,y0,0xf4f44444f4f44444,y4,y3,y5],[y1,y0,0xf4f4f0f0f4f4f0f0,y4,y3,y5],[y1,y0,yI,yb,y4,y3,y5],[y1,y0,yI,yb,y3,y5],[y1,y0,yI,y4,y0E,y3,y5],[y1,y0,yI,y4,yA,y3,y5],[y1,y0,yI,y4,y3e,y3,y5],[y1,y0,yI,y0E,y3,y5],[y1,y0,y0m,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l8_7:LN true z_T 8 z_d8_7:=lSF (nl:=182) (nx:=z_x7) (dH z_P 1273 33 [0x5ef600e95e2155515e10f6306e10e1b033f1992999299333bc33bcb088b0b1e1d03939033903e3b43d03b13b1390229990992bc33bc3b83d0d0b89e1b19bcbc3,0xe1bcbc9ba90909996999b196bcba3bc39bc3bc3b18b18b0b4b0f199b09e389e2b088b0b1e19e209390939e1b488b4b1e19e57999a9e1b199bc93939bc9ba9090,0x9996999b1969ba9e5b18b180e18998bce0b6bcb0bce13b63b0bcbc0e16e10efa03e1bcd0bce13fd24c38bcbc0100016e10e1306e50e330f55663666360e58bab,0x8bcb6b0bc0e16e10edbcfd24b8bc0100016e10f5506e10e58bab08bce0b6bcb0bce13b63b0bcbc0e16e10efa03e1bcd0bce13fd24d38bcbc0100016e10e86e5,0xe5663666360e58bab08bcb6b0bc0e16e10edbcfd24d8bc0100016e10e36e10e59e13b03e2b63b03e2b60e16e10efa0393e293d03e2bc0e36e10e8363336330e,0x5363336330e13e19e13b03e3bc3b0e1b1e13e6033303ec93e293233329e13e1b63e6b630303336333b133b1e13e19e13bc3e2bc3e2bcba88bab1e13e6033303e,0x8bc13e11301133303bc13b8333b89e13e1bc3e6bc30303336333bc33b18b183e19e13ba3e2b03e2b6ba88bab1e13e6033303e893e3bc33bb3e19e13e1fd24c3e,0x6bc30303336333b133b18b180e18998b033b60e16e10ed93390e36e10e363630e58a9ac1a3a0e16a6a0edc133c10b8000b86e10e363630e57e1a7a70e1a7a700,0xa0ee7a7a0a07aa7aa0e3fd19afd251fd1befd19a0e12e8f412e2b32e202e70eb7a7b30e37a7a0e3b33b330e57e1a7a70e1a7a70ef007a7a0e37a7a0e3b19b190,0xe150505b335b3b352b3752b3755b3c055b3b350505c05b100550e1b3f260ef60b37b39b37b3e2fc2b3c0b3b30e3b19b190e1b30b3e0f33b3e0b10e3b30f53b3e,0xf33b3e0f330e150505b3fd0a95c0fd0ba5c05b350505c05c0005500fd0ba0eab3fd253c0b30e3c0f33c0f330f530b3f33b3f330e57b3777ab3ab3fa477aa77b,0x3b32b377a277aa0e1a7a70ea200020e977aa77b3a72aa72b3b30e37a7a0e8b3b133b3b1330e53b1333b1330e12e6b32edb32e9b3e20b33b30b3b33e1f8c3e277,0x1b377b317011b3a70b3b317aa7a97a7a222b3e23b3e40b30b33b3e03b3e03b1e1a7a77b3777ab3a7aa7b32b3277a277aaa7a7a7a77aa7b333b3323332b3b33e1,0xfb13e277b377b3e27aa7a97a7a777b3fc23b333b33b333fd2553030333b1333b133b1e10e17a777aafa47a7a0e1a7a70ef007a7a0e37a7a0e3b13b130e12e6f2,0x62ef000eb9e10e3b19b190e3b19b190e1]) z_cfg z_l7 z_n7 rfl (by decide +kernel)
def z_d8:L2:=(((z_d8_0 ++ z_d8_1) ++ (z_d8_2 ++ z_d8_3)) ++ ((z_d8_4 ++ z_d8_5) ++ (z_d8_6 ++ z_d8_7)))
theorem z_l8:LN true z_T 8 z_d8:=(LNa (LNa (LNa z_l8_0 z_l8_1) (LNa z_l8_2 z_l8_3)) (LNa (LNa z_l8_4 z_l8_5) (LNa z_l8_6 z_l8_7)))
def z_x8:=t16 z_d8
set_option maxHeartbeats 0 in
theorem z_n8:471=z_d8.length:=by decide +kernel
def z_d9_0:L2:=[[y3W,y1,y0,y2,y4,y3,y5],[75058848482372,y1,y0,y2,y4,y3,y5],[y0i,yd,y1,y0,y2,y4,y3,y5],[y0i,yd,y1,y0,y2,y3,y5],[y0i,y8,y1,y0,y4,y3,y5],[y0i,yp,y0,y2,y4,y3,y5],[y0i,y1,y0,y2,yb,y4,y3,y5],[y0i,y1,y0,y2,yb,y3,y5],[y6,y0r,y1,y0,y2,y4,y3,y5],[y6,yd,y1,y0,y2,y4,y3,y5],[y6,yd,y1,y0,y2,y3,y5],[y6,yh,y1,y0,y2,y4,y3,y5],[y6,yi,y1,y2,y4,y3,y5],[y6,yv,y1,y0,y2,y4,y3,y5],[y6,y8,y1,y0,y2,y4,y3,y5],[y6,y8,y1,y0,y4,y3,y5],[y6,yr,y1,y2,y4,y3,y5],[y6,y03,y1,y0,y2,y4,y3,y5],[y6,yp,y1,y0,y2,y4,y3,y5],[y6,yV,y1,y0,y2,y4,y3,y5],[y6,yL,y1,y0,y2,y4,y3,y5],[y6,y1A,y1,y0,y2,y4,y3,y5],[y6,y1,y0I,y0,y2,y4,y3,y5],[y6,y1,ye,y2,y4,y3,y5],[y6,y1,y0,yw,y4,y3,y5],[y6,y1,y0,yj,y4,y3,y5],[y6,y1,y0,y2,ym,y4,y3,y5],[y6,y1,y0,y2,y00,y4,y3,y5],[y6,y1,y0,y2,yb,y4,y3,y5],[y6,y1,y0,y2,yb,y3,y5],[y6,y1,y0,y2,yY,y4,y3,y5],[y6,y1,y0,y2,yY,y3,y5],[y6,y1,y0,y2,y4,yG,y3,y5],[y6,y1,y0,y2,y4,yD,y3,y5],[y6,y1,y0,y2,y4,yA,y3,y5],[y6,y1,y0,y2,yG,y3,y5],[y6,y1,y0,ym,y4,y3,y5],[ys,yd,y1,y0,y2,y3,y5],[ys,y8,y1,y0,y4,y3,y5],[ys,yp,y1,y0,y2,y4,y3,y5],[ys,yL,y1,y0,y2,y4,y3,y5],[0xffaa0000ffaa,y1,y0,y2,y4,y3,y5],[y0d,y8,y1,y0,y2,y4,y3,y5],[y0d,y8,y1,y0,y4,y3,y5],[y0r,y8,y1,y0,y4,y3,y5],[y0r,y1,ye,y0,y2,y4,y3,y5],[y0r,y1,y0,y2,yb,y3,y5],[y1r,y1,y0,y2,yb,y3,y5],[yu,yh,y1,y0,y2,y4,y3,y5],[yu,y8,y1,y0,y2,y4,y3,y5],[yu,y8,y1,y0,y4,y3,y5],[yu,yp,y1,y0,y2,y4,y3,y5],[yu,yL,y1,y0,y2,y4,y3,y5],[yu,y1,y0,yw,y4,y3,y5],[yu,y1,y0,y2,y00,y4,y3,y5],[yu,y1,y0,y2,yb,y3,y5],[y09,y1,y0,y2,yb,y3,y5],[y09,y1,y0,y2,y4,y3,y5],[yd,yh,y1,y0,y2,y4,y3,y5],[yd,yh,y1,y0,y2,y3,y5],[yd,yi,y1,y0,y2,y3,y5],[yd,yv,y1,y0,y2,y3,y5],[yd,y8,y1,y0,y2,y4,y3,y5],[yd,y8,y1,y0,y2,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l9_0:LN true z_T 9 z_d9_0:=lSF (nl:=471) (nx:=z_x8) (dH z_P 6000 44 [0x20a00020e2d0d40100bbca0e1110e1c206000c20e13d0d03bc33bc0e16e10ed3e10e336360e363630e3a0e1b800afd35e0e1b8b80100bbca0e1110e1c206000,0xc20e17e1a7a70e3a7a70ed7a7a0e37a7a0e36e10e3fd087fd2370040e61004fd2230e111001100bbbb0e3110e46fbe0e1c7c7424e220e5424e220e1d756e50e1,0x4e90e2404e10ef204e50e34e10d70f430e26e50e3fd1d0fd2380040e61004fd2240e11cf0e46fd2220e1c7c74e10e14e10f4356e10e14e10e2404e10ef004e10,0xe122fd275fd2df2e3022202e1c1fd2c82e11fd2bf2202e16fd2c62e1c3c32e10e1f4f8f6f82226e12eb02e10ef006e10e122fd2f6fd3052e202eb02226fd3012,0xe10e12e1ab0ab0222a6a62e10e92e602e10e36e10e15e3bf555051555fd35f5e11155d7fd352551155bbca5e3115505e16fd34b5e1d3d35e6255525ed05e50ef,0x605255525ec05e10e1d706e50e3d70f436e50e15e3bf555051555fd3605e11155fd349fd3535505e16fd3505e1d3d35ef0005e50e95e605e10f4306e10e13022,0x3b03f8d30303322b02b0ab0ab023b03323b03fd1c73e1223133bbbb3bb3b011333b0b1b0fd140b0e0b133bc3033b9b93b933003eb0303b0333fd14033363e2b0,0x3e6b03b0e53eab03ef20b03e2b03e5b0e1003f15000fd20c00040e11003fd2250e111001100bbbb0e3110e36000c7333b6333b0000b90b9003e50e1303336333,0x60030003e2b03e2b60e16e10030ef403e50e33e1030f440e2363336330e3fd1d1f15000fd20d00040e1100fd216fd2260e11cf0e36000c73b63b00e13e10f440,0x363600f340003bab030e16e100f340ef2036360e18022b0b07a8070b0b02282b0787b02b0b0d53b8d0b0d0fd24cd0d03d0b8b8bc13b03fd24b33bcb0113338b1,0xb0fd1458b0b0b1333b003b0b9b93b9b0b000d0b0d0bcbc3e1bcbcb0b08080b0e06b0fd145b0e06b03b03b0b033d0b03d03bc33bcb088b0e233f26d0fa13d03d0,0x3e1b0b03e1b0f123f123e3d0d03d0b03d03d0bcb03bc3b0bc3bc3b08b08000b8b80b80e4b80e2b80e3b9e00e3f11000b9e00ed3d0d03bc33bc0e1bab6bab63e1,0xe33d03d00e3bc3bc30e130113e20303bc1182baa8aba23f3733b83f5d3fd26b3e1b8b83133bb33bb3bc113338b1f02fd11a8fd11af02b13bc333bc33303b93b,0x9303e4bc30303336333bc3e4f503e2bc3e1ba88babaf2bbaf023e8f373ef30f3e33fd11a3e1bc3e5f028f0280c93c9020a00020e2b8b800d0d40e3b8b801003f,0xd2ad0e1110e1c306000c38b0888ba880e2b90d4b9b90e2bcbc3e1bcbc03c96e500d40003d0d0bad0b03d0bc33bc0e16e10e1d0d40ef303d03f3f3d03f3e030d0,0xe2366636660e363630e2c9f11c9020fd29400020e1100c1fd2c90e11fd2be0e1c306000c3b08ba80e1d40f4e8f7080d0c96e100d4000b0b6b0b60e16e10ef30,0x6e10e4220200020e220e9b9e00e1b9e0000fcef5e0ef40b0f11bab0baf11b0f46b6b0b6f520e3b0b6b0b6baf71baf500e3bafd148baf4d0e3f4dfd148fd148f4,0xd0e1b7011bcb6bcfd2f5b70bc0bcbc11b72b07b77b02b7b6bdb72bcb6bcfd2f4b7bc3bc22b713b6bbcab7bbbcbc11b733b7b6b6fd13db7b6b6f00333b703b93b,0x9b7033bce133bce2b70b70bcb6bc6bcfd13dbce06b7b73b63b7b6b7f523bcbc3bcbc333b03b0b7b7b0b0b6b6b0fd13db6b73bcb7bc3b73b73b7b6b73b73b6b73,0xb73e3bcb7b7bcb63bc3bce0b7b73b6bc3bc3b6b7b6b700b0f810022070e220e1200bafd2fd0e1220e1f18fd2fc0e1b2fd2fa0e36000f030e5b90b0b9b90083b0,0xe0ba83b0bcb03b03b0bc0b006e5000b00e28b0b08b0e10b00e26e300ba0ef008ba8ba0e36e10e36e10e1bc022bcb0bcfd30ebc0bc0bcbc22b02b0ab0ab02b0b0,0xbd32bcb0bcfd30dbcbc3bc22bc13b0bbca3bbbcbc11333b0e0fd142b0e0f00333bc03bcb9b93b9bcbc0033bce133bce30bc0bcb0bc6bcfd142bce06b0b03b03b,0xb0d9f463bcbc33b0333bcbcb0e3fd142b0e033bc3bc333be33bcb0b03e1b0b63b6333bc33bc3bcbc3bcb03bc3bce03bc3b0bc3bc3b0e100b0fa500220a0e220,0xe1200bafd3110e1220e1f3cfd3100e1cbfd30f0e3600060e3b0b9b90b90e183b0bab0b083b0bcb03b03b0bc0b006e5000b00e28b0b08b0e10e3b06e300ba0ef0,0x8ba8ba0e36e10e36e10e3b0a00220b00e5200bafd31a0e1220e1fd318fd3190e1d7fd3170e3600060e3b0b9b90b90e183b0bab0b083b0bcb03b03b0bc000b90,0xb9006e5000b00e28b0b08b0e10e36e300ba0ef008ba8ba0e36e10e36e10eab000b020e4bafd3210e17a0e1fd31ffd3200e1fd31dfd31e0e3600060e3b00e28b0,0xb08b0e10e36e3000b0b9b90b90e183b0bab0b083b0bcb03b03b0bc000b90b9006e500ba0ef008ba8ba0e36e10e36e10e5b9e10e9b9e00e3f730008bab08b0b6b,0xb60e16e100f880e4b9e00e18f478f370e36e10e36e10e220a0002c90c900d0d40100bbfd3390e111c9e00f1406000f14c9e203d0d03bc33bc0e16e1c9e10c9e,0x30c9e63e10d0036d03660e363630e220a0002c90c900d0d401003fd33b0e111c9e000060006c9e203d0d03bc33bc0e16e1c9e10c9e30c9e63e1c9e10036d0366,0xe363630e4ba000ba0ea3d00c93b80e13fd33e0e1bcfd33d0e36000600d40003d0d0bad0b03d0888ba8b088bc33bc0e16e10e1d0d40e6b9d0b90e2b90ef003d0,0x3f723d03f5d0e536663666bcbc3e1bcbc0c90b90b9006e50e363630e182b0787b02b4bad53b8d0bad0fd361d0d03d0b8b88022baba7a8070baba22bc13ba3fd3,0x4633bcba113338b1bafd1478babab1b03ba3f19ba3d03d0b03e2bc33bcb088b0b0bab0ba33d03d03f1903b9bab9f190ba03b93e1b4ba3e1baf193f193d0d0b03,0xe2d0d03d0ba3d0fd1473d0d0bcbc3e1bcbcbaba8080bae06bab6bae06bcba3bc3babc3bc3ba8ba8050fd31b00050e1100bcfd3630e1110033001100bbca0e311,0xbfe00006000d30bff15bf003bcbc3bce0b6bcb0bce13b63b0bcbc0e16e10bfbc00bf00bfb900bfb900bfbf00bfbf00bfe100bf0bf33bcbc33bcbc3bc3bc3bc3b,0xc0e336360e1306e50e330f44663666360e250fd31c00050e1100fd33cfd3640e11100fd34af34bfe00006000d30bff15bf00bcbab0bcbcb6b0bc0e16e10bff15,0xbf0bf0bf00bfe100bf0bfbce10e36e10f4406e10e4fd31d000d70e1100bcfd3650e111003bb0011003fd3510e1bfe0000600060bff15bf003bcbc3bce0b6bc,0xb0bce13b63b0bcbc0e16e10bfbc00bf00bfb900bfb900bfbf00bfbf00bfe100bf0bf33bcbc33bcbc3bc3bc3bc3bc0e336360e3b9bfb9006e50e5663666360e4f,0xd31e000fd3170e1100fd33dfd3660e11100fd351cabfe0000600060bff15bf00bcbab0bcbcb6b0bc0e16e10bff1500bf0bf0bf00bfe100bf0bfbce10e36e1000,0xbf006e10e4fd31f000fd3180e43fd3670e1330e73fd35100310e3600060030003e2b03e2b63b03e2b60e16e10030ebb9000b90e83ed0e33e10e836333633000b,0x90b900363336330e1b02b07b07b023b63323b63fd3683e1223133bbbb3bb3b611303033bbbb30bb03b63fd356333b0f07b6fd141b0b6b6f073e2b63e2b03e3bc,0x3b0e2b6b0b63e803b9303b93b63ef80b63e5b63e6b630303336333fd14133b6b0b6b082baa8aba23f4733b83f723fd3693e1b8b83133bbbb3bb3bc11301133bb,0xbb30bb03bc113338b1f21fd12f8fd12ff01b13e2f713e2bc3e2bc3e2bcba88babaf2bbaf013e803b9303b93f473ef60f3f3e5bc3e6bc30303336333bc33f018f,0x218000fd320000fd3190e4fd33efd36b0e13fd33b00fd35110e36000600f340003bab03b033b60e16e100f340ef003e10e336360e363630e4fd321000fd31a0e,0x1c9d0b80e1fd367fd36b0e1fd365fd3660e36000600d40008bab08b0b6b0b60e16e100d40ef008faa8f6d0c90e16e10e36e10e111cafc0111f9e111411101110,0x1e2fd2271e2cf1101116111c7bbb6bbb00e11e4bb6bb60e11e10e16e11e10e51e201e10e111fd276fd2e0121fd295111211101110111db1101116111c3b08ba8,0xe11e46e10e11e10e16e11e10e51e301e10e3b0fd306020700020e6200b2fd2fe0e12200b2f350e36000f030e8b21b2e21b21b2e210b006e50e3b2e50b00e26e,0x30edb2e10e3b2e10e2b20b2e10e3b0fd322020a00020e6200cbfd3120e12200550e3600060e3b00fd0960e381b0cbb0b081b01b0bbb0bbb010b006e50e38b0b0,0x8b0e10e3b06e30ed8cb8cb0e36e10e2cb06e10e22010102000b90b9000b800fd33ffd36c0e1b8b80100220200110e1c206000c20e1ae1b0bbbba0e2a6a6a0eda,0xbbbb30e3a6a60e3bb06bb6bb0e11e1423a3a42303e20131fd2b2131e23c33b1333c3449fcf99443e5191e131bb1e4999b1999b143431119191e341484ba4b14b,0x11113131e33e5111cf1e2cf1e491e3911191e2cf1e1b18b1811132c1fd2963c1c12303d43d4303c1c11e13c3c1fd0fb3c1c1c39fd1be9fac933c8113c11fd1c0,0x1e19b19b1fae33fa91fab33c11faffb0f6ffadb1fd0fbfd0fbb11331fd1bf3f703b13f0131f8a313c11313b1fd0fbfd0fbb1222fd277222fd26f2e3d4222022f,0x72220222fd2c2222fd0e6222c32e1933ba1f7533c112229b19b12e712e513c131fd0e7be3b03b13be31fb8313c11313b1b0fd0e6b133bd320233b4fd3303232,0x3300303b93b9303eb0303be333fd1533336b02b6ab02b6a3eab63b0e2b6b0b63b03323e223133bbbb3bb3be11333b6b1befd153b6bebeb13ebb03eebe3e2be3e,0x5beb0beb0111555bf55501e6515550555fd34d555fd0cb555d35e11e351115e51e33111be3b03be3be31e8fb81e341e1fd0c6b0fd0cbb0111555bf55501e6515,0x550555fd34d555fd0b6555d35e11e451115e2f775e11e3fd0b7111beb0b0befd09efd0b7befd09e1e8fd1c81e341e1fd09eb0fd0b6b03022337a307033223237,0x37321e1b8131fd24d1e1b8b8131333b0333be333b1333b1111303b93b930191e69990909be9f299b1999f293e111191e4b6f12f12b6b1e11131e331113e51e69,0x1e631e1b1e10e39fd2e10e39fd26e020a00021e2b8b8101fd2af101011b8b81010e6c30b1000c3999b6999be000b90b900101e8c99f299b1999f290e11119191,0xe30e1b1e11110101e201110e51ea01e3911191e201e10e4fd278000fd26d020fd297000211100d40e6c30fd0d2000c39b69be0e1133111c99b19b10e113310e1,0xb1b6beb111001010e510010013130e7b0fd3070e37a020700020e120f2b000200f1e0e8f0c000f030e3b90b900b21b69b69b21b21b6bbb6bbb210b60b6f29b6b,0xeb6e0f290e3b2b6b6b2b2b6b6b20b60e2b6e1beb60e7b20e5b2e10e3b2f0cb2f7e0e3b2f23b2f230e32200b6fd3240e322020a00020e120f0b000200d20e8fd1,0x5a00060e3b6b9b90b90e1cb1b69b69cb1cb1b6bbb6bbcb10b60b6f29b6e0beb6f290e3cbb6b6cbcbb6b6cb0e3b6e2beb60e7cb0e5cbe10e3cbf0bcbf0a0e3cbf,0x30cbf300e220a0002c91c91b81e2b8c9e00e6f140f29000f14c9e11e50e1f29e1c9e11c9c91c9ea1e301e801e10e1323737321e1b81e2b83022337a307033221,0x31333ba333b6333b1333b13e11e191e6b6f19f19b6b1e11e1303b9303b911131113e51191e691191e89b69090999f29999b19f291e231e1b1e1050fd32500051,0xe9010e8fd0ca000d30bfbf01e50e1beb6beb61e3b911b90bf0bf0bf0bf1e601e301e10e250fd32600051e9bf100bfbf0e4fd0af000d30bff15bf001e50e1beb6,0xbeb61e6bf11100bf0bf000bf0bff151e601e301e10e220a00021e1b81e2b8111bfb91b91e100bfb90b9000c20fd0af000c20bff15bf001e50e1beb6beb61e6bf,0x1e100bf0bf000bf0bff151e601e601e10e14422434a4bb4bb442242434a4e1223e51b81e2b8131e1333b1333b1111404da4440141e341bb14141e14440404fd2,0x194c74b1444c74e111141e3414114e51131e3313113e51ea91e631e331113b1e1444fd1d84bb4e1fd1d64443e11441e13b13b1111404da44404e30404fd21a4c,0x74fd053444c74e111441414e514fd054414be3b03b13be314414fa01414b1b0fd053b100030bb0043340030001cfcf1e13e10003000411100da0e83000c70e11,0x4410e14b64b111001010e71001001cf1cf0e1131423bb42bb3bb311b811bb1b8111bb3bb311131114111da11101e30111cf1113111c743431e14f934fbc4fd08,0x4b11e13e51e2f6111fd080111b1fd080fd080b11e3b8b811b8b81e1423a3a42003e10011b8b8131fd2b2131c111b8b8101e1d1c3d1e2c3449f9f9944003da3d,0xa00101e331bb1cf1bb1e4d1c7d1e2c703401119191e231411400ba4d14d11113101e2310110e2d10d1111cf111c1111cf111f611e201e3d1111d11e201e3d111,0x1d1d10d10cfbbcfcf1e14f603403301cfcff54cfc11cf111d1e1448fd2129f7944003da3da0e2111d1c7d1e2c703401cf4fd1ed4fa01cf400ba4d14d110cff7f,0x1cf0e2d10d111cfcf001101cfcfd11cfcfd1d10d10]) z_cfg z_l8 z_n8 rfl (by decide +kernel)
def z_d9_1:L2:=[[yd,y8,y1,y0,y4,y3,y5],[yd,y8,y1,y0,y3,y5],[yd,yr,y1,y0,y2,y4,y3,y5],[yd,yr,y1,y0,y2,y3,y5],[yd,y03,y1,y0,y2,y3,y5],[yd,yp,y1,y0,y2,y4,y3,y5],[yd,yp,y1,y0,y2,y3,y5],[yd,yg,y1,y0,y2,y4,y3,y5],[yd,yg,y1,y0,y2,y3,y5],[yd,yV,y1,y0,y2,y3,y5],[yd,y1U,y1,y0,y2,y3,y5],[yd,yL,y1,y0,y2,y4,y3,y5],[yd,yL,y1,y0,y2,y3,y5],[yd,y1,y0g,y0,y2,y3,y5],[yd,y1,y9,y0,y2,y3,y5],[yd,y1,yQ,y0,y2,y3,y5],[yd,y1,ye,y0,y2,y4,y3,y5],[yd,y1,ye,y0,y2,y3,y5],[yd,y1,y0,yw,y4,y3,y5],[yd,y1,y0,yw,y3,y5],[yd,y1,y0,y2,y0j,y3,y5],[yd,y1,y0,y2,y00,y4,y3,y5],[yd,y1,y0,y2,y00,y3,y5],[yd,y1,y0,y2,yb,y3,y5],[yd,y1,y0,y2,yb,y5],[yd,y1,y0,y2,y4,y3,yR,y5],[yd,y1,y0,y2,y4,y3,yZ,y5],[yd,y1,y0,y2,y3,yR,y5],[yd,y1,y0,y2,y3,yZ,y5],[y1e,y1,y0,y2,y4,y3,yR,y5],[y1e,y1,y0,y2,y3,yR,y5],[y1e,y1,y0,y2,y3,y5],[y1q,y1,y0,y2,y4,y3,yZ,y5],[y1q,y1,y0,y2,y3,yZ,y5],[y1q,y1,y0,y2,y3,y5],[y5O,y1,y0,y2,y4,y3,y5],[y12,y8,y1,y0,y2,y4,y3,y5],[y12,y8,y1,y0,y4,y3,y5],[y12,y1,y0,y2,y4,y3,y5],[y2p,y8,y1,y0,y4,y3,y5],[yh,y8,y1,y0,y4,y3,y5],[yh,y1,ye,y0,y2,y4,y3,y5],[yh,y1,y0,y2,yb,y3,y5],[yh,y1,y0,y2,y4,y3,yc,y5],[y43,y8,y1,y0,y2,y4,y3,y5],[y43,y8,y1,y0,y4,y3,y5],[y43,y1,y0,y2,y4,y3,y5],[yi,y8,y1,y0,y4,y3,y5],[yi,yp,y1,y0,y2,y4,y3,y5],[yi,y1,y0,y2,yb,y3,y5],[y0b,y8,y1,y0,y4,y3,y5],[yv,y8,y1,y0,y4,y3,y5],[yv,yr,y1,y0,y2,y4,y3,y5],[yv,yp,y1,y0,y2,y4,y3,y5],[yv,y1,ye,y0,y2,y4,y3,y5],[yv,y1,y0,y2,y4,y3,yR,y5],[y1E,y1,y0,y2,y4,y3,y5],[y8,yr,y1,y0,y2,y4,y3,y5],[y8,yr,y1,y0,y4,y3,y5],[y8,y03,y1,y0,y4,y3,y5],[y8,yp,y1,y0,y2,y4,y3,y5],[y8,yp,y1,y0,y4,y3,y5],[y8,yg,y1,y0,y4,y3,y5],[y8,y0q,y1,y0,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l9_1:LN true z_T 9 z_d9_1:=lSF (nl:=471) (nx:=z_x8) (dH z_P 5844 12 [0x3c1c1b81b81132c1fd2993c1c12003d43d40e2111d1c3d1e2c39fb79f4903301fd1d93c13c11f97111d1e103301f573c13c11f4cf7b00f56d1e1103c1001f7f0,0xe2d10d111f40f4b001101d1e01d1e10d10c1fd1ddcffd1d9c1f62c1f4a0f7fc10f40f4bdbd1e1fb3fd1eaf91fb50f7ff7f0cfcfc7d1e10f7ff7f0f8900fbad1e,0x10e2d10d1d10d10e330fd2ef0bb0bb0e142737a7743220003b9b90b90e1423e1420e1b303f1a3fd057333f1a00da0e11003fd2280e111001100bbbb0e3110e8f,0xd057000c70e2404b3444b344b3f99774477b3f530e347470ef4044b3344b330e343430b30f740e2b3fbd33b3fd057330e4fd1fa0fd2f00bb0ca0047f9a74fd1f,0x500f3400043340f7403fd0573fbd00da0e1100fd218fd2290e11cf0e8fd057000c70e2404344430e347470ef204fd0574fbd0e11ca1427bb42bb3bb31e4bbcab,0xbfd07b11bb111da11101e80111f66111fd08b111c74f90747f531e1474747fd08b4fd08b71e1b63b63b63b631e2f4c1e1fd07bb6fd08bb67bb7bbb01224422b2,0x1b21427f187a774f182200d2f1ed2f1e00b22f18fd2f9f23f18b22000b2e0f17f03f1bf1bf23f1bf17f030e2b0da7da00b217979b21b2711b0b0bbbb77bbbbb2,0xb0114447c7b0f1b7f1bf17c7007400b244b2b247744b27440004047f1b4f1b70d20b200d2d200b2d20e2d20f17b24b2f18b24b2fbcb2fb600baf56b2f1bb2f17,0xb2b2f8bf95000b20b2f17f23f1bb2f1bf17e00607bbb0f94447147f7c74fb40d2d204fd1fff184f8bf95f35f17f1bf1bf170e2b0da7da00417fd21b7f7941444,0x7c7b0f1b7f1bf17c70074004e30004047f1b4f1b70d2040e2d20f174fb900bafba4f1b4f17f170600022030fd30b0bb0bb002242434fd3094e122000b90b9004,0x24e220e135333fd06b333fbf0040e11040001001100bbbb0e3110e8fd06b000c7040e24ed3f900e34e10ef204e50e34e1030f5f0e23fd06c333fd06b330e4fd2,0x80bb0044f9c4440e14e10f5f53fd06b3fd06c0040e110400010e8fd06b000c7040e24e30e34e10ef004e10e11ca14e3bb3f80bbf8031e6bbcabbfd07c114111,0xda11101e80111f94111fd08d111c74e2f991e14e3fd08d4441e1be3b03be3be31e2f571e1fd07cb0fd08db04ca4e3bb4bb3fd05bbbca34e3caca5bbcabbfd02a,0x4e104da4440414e214140404f944c74fd075444c74e2fd1f54e8fb444fd0754e4be3b03fd02a3be34e2f4a4e1fd02ab0fd075b0442241414bb4bb4122424f3c4,0xfd3134e12200d2e100424e22000cbcb566f3cfc3f30f3c660e244da344040f92414e21441144bbbb4e31144f1b4c74fc3444c70044004e9040004e1fc3444040,0x400d2d200cbd20e2d2064e7004f7b4e1cbcbf65f64000cb066f30f3ccbfc3666060444f664bb4144fbb4440d2d204e1f65f6456fc3f3c60e244daf3444040f98,0x414e2144f1b4c74fc3444c70044004e1040004e1fc344404040e2d20644004f894e160604bb4bbbb4e2bb3bb343bb4cacafd327bbcabbf28bbe04f9c747f9a44,0xfd22a4fd1d644fbb747f7c47f694f697b607da3da70417fd21c7f7a41b6f66704071f28c77f69e07c74334b63b63f283b6f284f96b64f60f624f694f28f28b6f,0x69f28bb3bb313100b90b901e4bb3bb3111314110e11e10e1beb6beb61101e8011101113111c71e10e51e201e10e1bb3bb30da0e3bb0bb3bb3030bb3bb3000304,0xe130003e10e1beb6beb60e11030001010e63000c70030e830e63e10e1333b6333be0e21b9b90bbb9b901010003b9b90b90e13e50e130333fd0363336000fd21,0x4040e33e2be3e2b60e16b6be60e11030001001100bbbb0e3110e3fd036000c70ef503e50e33e1030f480e236333fd036330e13b63be000f340bb0100f340003e,0x10f4803fd03636000fa2040e33b6be30e16b6be60e110fd21d00010e3fd036000c70ef303fd036360e142bbabbbb4200bbc9bbc9001b81e2b8101e1c7f14c7e2,0xf140da401e4bb1411400fb6c7e11e6bb10110e2c70c71e7d11e801e3c7111c7c70c704f96bb40dabb01cfbb1e1c7e10da401441400fb9c7e11dacf0cf10e2c70,0xc7cfcfd11c7cf1c7e00c70443bb44bb3bb31bb1bbbb1e5bb3bb343431441443fd21c44334fd2174fd1ff4f6a4b11cfcf1303da303da3e5bbe01cfcf1cff541cf,0xf6a1cfe201e13c73f6a333c7b1f6af6ab142434a4e1223e51b81e2b84422434a4bb4bb4422131e1333b1333b14e11e141e5414114e51e1404da4044111313113,0xe51141ea91191e541bb14141e1444040494c749444c71e231e331113b1e144fd22a4443e11441444fd21c4bb441113b13b14e1141441e24e51441404da4044b6,0x3ba3b13b6344414414fd1ed14fd05614e20404f794c74fd056444c7b1bafd056b1bb5cafd327bbcaca5003bfbbbf001e5bbd3caf82bbca6d303301e4fd221141,0x1f65f640fa30f43f8bf956f82f8261e4da10110f48030f440303031ef00f40f4b1e4f82111c76f670f826f820f67bbcabbcabb3bb31e2c71bbcabbf67f5f33f7,0x41e5f67f82f82f671e5f673f8231e9427e1420e542f3afd341f27f3a420e1b500f3a0fd3526f1f6e2f1f0e14e37744b57040e3f1b047470efa044b5f3a44b5f9,0x30e41010001090f6346460b50fa30e31010e21010bb0bbb5666b56660e5c7000600423a3a420e51b81e2b8101e5333633360e11e4314110e240e2f9b46461e40,0x10110ed1eb0110d11e601e6001e30bb111311131110e2c700060047740e14fd217f3a40fa300fd21f0fd3536e10e14e1040e3f1b047470ef9010cf00010fd1f0,0xf5546460e5c70006004b6340e11cfcf1e536360e114410e240e2fd204464610010ed11011000cf0d11cf1cf1110e2c7000600427e1420e542ae1420e3202000,0xb5016f1f6e2f1f0e14e37744b57040e3a047470efa044b5a44b5a0e44030e2a0fd22d4a4a0e6b50fc10e5b5666b56660e5600060047740e14aa40e4fc1016e10,0xe14e1040e3a047470ef9040fd2300e2a0fd22e4a4a0e560006004abb403bb043bb4bbc700ca1bbcabb60a404e200a4a4a03040e23034fd22f00fd22bfd22c4fd,0x16d466060423a3a420e51b81e2b8101e1b81b81e3333633360e11e4314110e240e2fd23446461e4010110ed1eb0110c11e4011101e3001e4311131110e260006,0x4b6340e11cfcf10001e436360e114410e240e2fa4464610010ed11011000cf0fd2321cf1cf1110e260006004cabb403bb01cfbb1bbc70111bbcabb60340144,0x1400fd2334fd111461cf010e23031cf01cffd2321cf1cf6060202e202fa10100bbca0e1110e6c20de000c22ef800eb2e602e10e3b33b330e12e2a270a37aa02a,0x2fd2b6b21a37ab212e17c3ab17aac3222a2a2e1999ba999ba292b2b29e1b2b2222999b1999b12ef9092922b299b2b488b4b1e1222922292e292e392229b2ba9b,0x299b29b29b18b18222afd23ef2ca0bad4ad4ba0a19c1ac1912e1ac3b1f2daf2db1c322afd23e2fd23b29ba9ba9e12229b1f2d9f2db12a2a2a2a2a2a2a2ab699c,0x8b6babab6b1f2db6b1fd23cfd23d9ba9f91b19b19b1baf2db12a270ab97b9a02a2b21abb7bbb212227c2af2d7aac22ef80b299b2b6babab6b1f2db6b12e6f2d2,0x2f2d222b2fd23f9b29f79b29b29b1baf2db122f2d2e4d4d42e10fd2a5222c1222122fd2b4fd2b5222fd107222c32fd2452e29baf269f26ba9e12229b19b12edc,0x899c8beb0b0c8b1fd107fd107b1fd243fd2449b09fb3b19b19b1b0fd107b12e1fd273f5a2e1f2db8e0222d42220222c122212e102e1fd2b4fd2b5222fd10e222,0xc322fd2492e29baf269f26ba1991b8e09b19b12ed1991beb0b0c8b1c8beb11fd248919fa01919b1b0fd10eb1333b0202b47b4ab02b42f12700b003b93b9f120d,0x5b6d5bdbd3e1bdbdb0beb00b00b0beb06befd156b0bebe6b02b47b02f127b033f1233d5b63d53bd33bdb0e2b6b0b6b0b0d03b8d5bed5fd24ed5d53d5b8b8bd13,0xe1bd1333f12b1b4fd156f12beb4b133f2633d53e3b0e033f123f123e3d5d53d5be3d53d5bdbe3bd3bebd3bd3beb0beb0111555bf5550151e65550555fd343555,0xfc4555d35e111151e45e511fd0ba1e4beb0b0bebefd0babefd0ba1e6fd2481e341e1fc4b0fc4b0111303e20191e69990909b0323237003202373a969b199963e,0x111191e4b088b032373237b1e11131e43ed1e691b81b8111b8113fd24a1e7311341e4b18b183b1333b133003b9020a00020e2d5fd2b90103000100030c30b100,0xc3999b4999b40d40d40e6bdbd3e1bdbd030999b1999b10e13d5d59d593d5bd33bd0e1b1e10ef403d5393d539030d50e23d5d593d5d590e3bd3bd30e3d4020fd,0x29a00020e110c10001000f110c30fd100000c39b49b40d40e29e10d509b19b10e1be99b60e1b1b6beb10ef20b19b190e220a00020e2d5010bb000100c90c20fd,0x100000c20e13d5d53bd33bd0e1b1b6beb10ef203e10e33d53d50e3bd3bd30e4b9d4b9000b9d4220f110022b8e0110c100110e7f110c30f11000c32b49200d4b9,0xb9001331b8e09b19b12020232120202b62b110010e710010013130e7a30e37a2e902000f18000b20e8f0c000f03202000ab9b90b90e12b82e2b8b21a37ab212,0x227aabe7aab12e202e802e2a2e302220eb2e602e10e3b2f0cb2f7e0e1550fd0b100551e1bf1e60e8fd0b1000d35bf501e550505b65b6111bf1e60bf000bf0bf0,0xbf1e601e301e10e111c1121fd29f1112111d411101e2fd2b0fd2b1111fa6111c39fd25a9fd2589c89c81fd25d1e59b1fa69fa6b1fd257c8c8fd2551e1f751fd2,0x59fd25cf4ffd256b1fa6fa6b11e1fd25bc8f4ec8b1c8fa6b11e2fd1d91e1b1fa6fa6b11e1fd274ca1e1c1221fd2a01122111d41110b8e01e101e1fd2b0fd2b11,0x11fd109111c32fd26292933c811fd2651e2b8e09b1fd1099fd109b1232fc52212212fd2642fd2612fd1092b11e1fd2633f3e3b13f0131e2f611e1b1fd109fd10,0x9b17101b3b3a3b31b317b300222b32a2e3b30b3b9b3b9b302b32e1b3e00b30b33b3f1ab33b3e0f1a2a2e2b82a2fd26c2e1b8b871b3abb37bbb3b3117aafd26a7,0xaafd2687aafc67aab1222a2eeb32e2a2e5b3e13e1f503e2222b32e5fc522fc6222b3e23b3e1f01d6fc6d6b21b21b2b2a3b21b21b2b27a2e5b20b2f1eb2e002b2,0x2e1b2e00b20b2fd2f8b2e0fd11fb2e0f032a27aa37aafd2672b82e2b8b21b2ab23b2e1112227aafd11f7aab12e2a2eaa2e2a2e4b2e1f2bbabafd120f2bfd11ff,0x2bfd121222b22e5fd26122fd11f222b2e2fbcb2e1fd121bafd11fba3bd333bd3331013e21bd13300303b93b9303e4bd30303336333bd33d62b4ab42d6a3e6bd3,0xe1f0bb4b4f2bf01f2bf0bf013f3733b83e2b8313bb3bb31333d6b1b4fd11ed6fd11eb4b13e9f373ef00fd26333fd11e3e1bd3e5f01b4fd11eb42e5b50b5b4b5e,0x2b52e1b5e00b50b5fd340b51b51b5b500b5101b5b5a3b5e0fd125b5e0f1f2ef20a22a2e5b5e1b488b4afd2697a7aa3d6b4d6b4222b52e5fd2642b82b8222b8,0x22afd26622fd125222b5e2f93b51b51b5bbb51b5bba3b5e1222f028f028ab17aafd1257a2b82e2b8a07b9ab9702bb22b82e2b8afd27170a07aac27aafd1857c2,0x2ef8032221e13e52212e5fd27222fd1852221e231e1b1fd185fd185b10e280fd2f1090fd2520e1222a2a2e3000d4b9b90b90e1202b3b33e1b3b3222c8f1ab4f8,0x3c8f83b4f1a202e3b8b8202fd2b3202022b8b801003fd2ae0e1110e6c30f83000c322202e3f412e4f412e2b32e202e4020220eb222fd27e222fc52e202e3f832,0x22cc0e3b33b330e4fd2810fd2f20fd2510fc2002afd27fa2fd27a00d4000fd255fd27dfa9fd27c222ccf83f83cc00d42220100c1fd2ca0e11fd2a40e6c30f830,0xc322002202fd27ba2afd2792002002a2a0ef20ccf83f83cc0e1111fd28c1fd24f112aa2b6d2d2b61e1222f00f6bf6bf0011f07111d411102221110111fd298,0x111f6b111c32fd282a2afd27922112212a2a2af6b2f6ba1e1b6e2d2b6f001e2f4c1e1f00b6f6bb62e2b82b82e2b82b8222a2a2e3008f1eb4f1e00202b2b28bab,0xaf18b2b22226f03f24e16f0320200a37a0022b8b82a2fd2b62a2f2d22b8b8b21a37ab212227c3af247aac32e202ec02e2a2e3d220220b40b20e2f2406222fd28,0x7222fd2612e202e3f242226b2ba00babab2f24b266060af2db0b8222b82afd288a2fd2840bad20fd256bafadba2226f24f2460e2b0d4ad400a1b0c1ac1b01222,0xac3f24f24af246c320a2002a2a22002202af242f24a0d20d20e2f2406fd285fd28600f56fba6f24f2466060222fd28e2fd2422e1fd28d2220e1fd257bafaeba2,0x22fbfbafc7ba2e20222c1222122202220222fc7222c32202e6fd2822e202e10ef00fbffc7fc7fbf0e12f2c2e3fd23b2b48fd0f5b4fd0f58fd2588fac8222f208,0xfd10282e3d42220222c122212b820222b82e1fd102fd2c72e1c3c32e2fd27a2e6fd2842e1beb4beb4b488b4f20b4beb4fd28ffd29088f49fb5f20fd102fd102f,0x20f208fd1028]) z_cfg z_l8 z_n8 rfl (by decide +kernel)
def z_d9_2:L2:=[[y8,yV,y1,y0,y4,y3,y5],[y8,yL,y1,y0,y4,y3,y5],[y8,y1,yK,y0,y2,y4,y3,y5],[y8,y1,yK,y0,y4,y3,y5],[y8,y1,y0n,y0,y2,y4,y3,y5],[y8,y1,y0n,y0,y4,y3,y5],[y8,y1,y9,y0,y4,y3,y5],[y8,y1,ye,y0,y2,y4,y3,y5],[y8,y1,ye,y0,y4,y3,y5],[y8,y1,y0,y0O,y4,y3,y5],[y8,y1,y0,y2,yb,y3,y5],[y8,y1,y0,y2,y4,y15,y3,y5],[y8,y1,y0,y2,y4,yD,y3,y5],[y8,y1,y0,y2,y4,y3,yR,y5],[y8,y1,y0,y2,y4,y3,yc,y5],[y8,y1,y0,y00,y4,y3,y5],[y8,y1,y0,yb,y4,y3,y5],[y8,y1,y0,yb,y3,y5],[y8,y1,y0,y4,y15,y3,y5],[y8,y1,y0,y4,yD,y3,y5],[y8,y1,y0,y4,yA,y3,y5],[y8,y1,y0,y4,y3,yR,y5],[y8,y1,y0,y4,y3,yZ,y5],[y8,y1,y0,y4,y3,yc,y5],[y0a,y1,y0,y2,y4,y3,y5],[y0a,y1,y0,y4,y3,yR,y5],[y0a,y1,y0,y4,y3,y5],[y0T,y1,y0,y2,y4,y3,y5],[y0T,y1,y0,y4,y3,y5],[y0c,y1,ye,y0,y2,y4,y3,y5],[y0z,y1,ye,y0,y2,y4,y3,y5],[y2S,y1,y0,y2,y4,y3,y5],[0x4444000044440000,y1,y0,y2,y4,y3,y5],[yr,y03,y0,y2,y4,y3,y5],[yr,yp,y0,y2,y4,y3,y5],[yr,yV,y0,y2,y4,y3,y5],[yr,yL,y0,y2,y4,y3,y5],[yr,y1,y3E,y0,y4,y3,y5],[yr,y1,y1y,y0,y2,y4,y3,y5],[yr,y1,y1y,y0,y2,y3,y5],[yr,y1,y0,yw,y4,y3,y5],[yr,y1,y0,y2,yb,y4,y3,y5],[yr,y1,y0,y2,yb,y3,y5],[yr,y1,y0,y2,y4,y0E,y3,y5],[yr,y1,y0,y2,y4,yA,y3,y5],[yr,y1,y0,y2,y0E,y3,y5],[yr,y1,y0,yI,y4,y3,y5],[yx,y1,y0,y2,y4,y3,y5],[yx,y1,y2,y4,y3,y5],[y5n,y1,y0,y2,y4,y3,y5],[y03,yg,y0,y2,y4,y3,y5],[y03,y1,ye,y0,y2,y4,y3,y5],[yp,yg,y0,y2,y4,y3,y5],[yp,y2O,y1,y0,y2,y4,y3,y5],[yp,0xaa00ff00aa00ff00,y1,y0,y2,y4,y3,y5],[yp,y1,y9,y0,y2,y4,y3,y5],[yp,y1,ye,y0,y2,y4,y3,y5],[yp,y1,y0,yw,y4,y3,y5],[yp,y1,y0,y2,yb,y4,y3,y5],[yp,y1,y0,y2,yb,y3,y5],[yp,y1,y0,y2,y4,0xff55ff00ff55ff00,y3,y5],[yp,y1,y0,y2,y4,yA,y3,y5],[yp,y1,y0,y2,y4,y3,yZ,y5],[yp,y1,y0,y2,y4,y3,yc,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l9_2:LN true z_T 9 z_d9_2:=lSF (nl:=471) (nx:=z_x8) (dH z_P 5826 117 [0x222fd29e2fd2412e3bebaf80ba1e1fab1222f00bafa7ba2e3d422202212220222fd28b222fa7222c32e2fd27b2212e7fa722211f80111beb0b0bebef80bef001,0xe2f571e1f00b0fa7b0222b82f2d2b822fd2932220bad20fd259bafafba2226baf5b62e4d4d42e10fd280222c1222122f24222f5b222c32e202e302e3f5b2220d,0x20d20e2d206fd291fd29200f7bf896f5bf5b660602e2a2a2e39b4889b488282b5b5989fcfb5b52229f13889f2c8822a2e2a2e2fd2cb222fd2492e8a2e1a07aa3,0x7022b8b82a202a2fd27322b8b8b5a117aaa3f8cb512b82e2b8ac37aaf2c7c3222b42b422b599b58e1b1b4b4b1222fd2a3222fd2622e282e3f2c222f13b589b59,0x8b59b598e12fd2452afd23e2e2b48b48fd25a8fd1be8222f138f2ce08af2dfd23e2fd28da2afd27f2a2a2fd293a2afd2882a2ab40ad4b4d4a0fd29bfd29c1fd2,0x9dac1f8ef8fc1fb1a18b8a0222b8f13c3af2ce0ac3b6b4b6b4b488b4f13b4b6f13fd2a1fd2a288fb7fd1eaf13f2cf2cf13f138f2c89ba889ba88030b90e4d40d,0x4000bcbc3e1bcbc0309c8889c888020a020e1d40003d0d0bad0ba3d0bc33bc0e1b1babab10e2b8b800d0d40e3b8b8010300010b80e2b80c30c8000c30e1d0d40,0xef203d03c83d03c8030d00e23d0d0c83d0d0c80e3bc3bc30e1ba8ba80d40e3d40c88c880d00c88c88020fd2a8020e1d4000bab6bab60e1bab6bab60e110c1000,0x10b80e2b80c30fd0ff000c30ef20fd0ffc8fd0ffc80e1c8b6b6be111fd2a71fd23a110e11e3c9c8fd0d3c8f00121fd2a912110e11e10e1beb6beb61101e30111,0x111fd0d3111c3101e20e51e201e10e1b4be8b4b4b68b40e2b8b9b903b9b90b8c9b8000d4b9b90b90e4bdbd3e1bdbd03c9668b4b4fd0d166020a020e33d5d5b6,0xd5be3d5bd33bd0e16b6ba60e2b8b800d5fd2b90e3b8b8010300010e1c30b4000c30ef503d53fd2a63d53fd263030d50e236d5fd0d13d5660e363bd30e1beb4b6,0xb4000b80d40b800d4000fd25bb4fd1bfb40d5c96b4fd0d16020fd2aa020e3beb6beb60e16b6be60e110c100010e1c30fd0d1000c30ef306fd0d1fd0d160e1989,0x898981c11e3fd1c01e198fd0fa9fd0fa8bab4b4fd27c121fd2b7121e3ba88bab1fd0fabab1111d4101e3b488b4b1b4fd0fab11e1b810111b8111fd0fa111c31e,0x2f971e1b18fd0fa8558fd329bafd23f5500f0dbff0dbf00101e9dbd3dbe2d35f0d50111fd2b81fd2481e3505ba5db5db111f0d101e30e2db0db1ea01e3db111d,0xb11cf1e1db0db0999899983e5191e331bb1e6999899983e11119191e3323a323a8e1b1e11113131e33033303e71e2c11e2fd2651b81b811301b81b8113fd2741,0xe291e3911191131e231e2b81e2b83c3333b13c38e12e53e52921e5a9afd2717abbbb7abbbba9afd337222f07e52ef0012212e8323221e1a07a70a3e622212221,0x2b82b822ac12b82b822afd2722e292e3f07222f072221e231e1afd2ac70a07aac37aaf077c3f07e12e50e5202b5b5888f3ab5b52e46f1f6e2f1f2ef4002202e4,0x20220ef20222fd2c5222fd2642e202e1b82b822002b82b8220fd273222622260e41010001030fd22bb56b562220e2c300060c3999899980e5101ed6e50e1111,0x9191e30e2200020a6e11110101e30ed1ea01e1b81b811001b81b8110fd274111611161e30110cf1e40e2c300060c3222fd2cb2e19ba9ba2e102f2d2e11991b8e,0x9b1fd10f9fd10fb12e1b8e02ecd420221991b6babab6b1c8b6b1222c122212e202e1f2d222fd10f222c31fd2b8919fd1ed1919b1bafd10fb1fd243fd2a1fd23,0xcfd28f0f0df0d0111b81c11b8111fd2bb1f8a1e2dbe10f0df0d0121fd2c4121e2fd2bd1fb811fd29100fd285dbe1111d4101e2f0d10110e2db0db1e2d1111db1,0x11c31101e1f40f4b111db111dbdb0db0fd244fd2a2fd23dfd2900f0df0d01fd2baf8a1e1dbe10f0df0d01fd2bcfd1c81fd29200fd286dbe11f0d010e2db0dbf4,0xf4bd11db1dbdb0db0989893381fd25d13c11e59898ba33fd27d1331c123c132c1fd283ba88bab1fd0fcbab11331303d4303d4b4383b13fd0fc33c1c11fd2bb3,0x13c11313c1b830111b8c1c33c1c1fd0fc3c3b18fd0fc82aa2933b61331c1fd270ac1ac1c1fd2ab222f07e12a2a221221e22a2a2a2a133130ad4a03d4b63b63f0,0x73f0732221fd2bd313c11313c1fd2c3a0c10ac1f07c3af07e0ac3f07e12fd2a392933c8111c11e501c11e1b8e09b19b1232fd27e221221221c122112fd2c52fd,0x2872fd10b2b11e4d41011fd2a63f3f3b13f013b8e01e2c11e601e1c1111c1111c3b1fd10bfd10bb12aa20e1fd25c8fb082e46e120202a2a22022000f2402a2a0,0xef9010fd2c000010c10fd22c6e12220e2c300060c328920e11991b8e3b96e12020292120202200220fd289262610010ed100100110fd2c100110c10fd2321616,0xb8e00e2c300060c398980e11331e56e10e113310e2200020fd28a6e110010ed11011000d10d113131110e2c300060c32b82e2b8007b9ab900202b517bbabbb51,0x2b82e2b8ac27aaf5a7c22ef90fd16f2022090b50e2b406222fd2d9222fd2662220222fd273222f5a2226b5fd2d4009fd1f0b59b56606027720e1a7a70002e3b8,0xa7a72020272722022000a027270ef90fd2d70fd2d80e2fd22d0fd22e6e12220e260006002aa20afd16f0fd25fafd1c4afd273b8022b86af5aa2a202a2a202a2a,0x2a0fd16f0fd16f0e2f5a06fd2d5fd2d600f63f556f5af5a66060323a3a32003b93b9001011b81e2b81b81e2b83c2333fd09c3c20330111fd2dd1fd24a1e3ba00,0xba6fd09cba61113101e30e23031e80111fd274111fd09c11161e231e16060fd2473fd240303301bbbb1fd274b8011b863fd09c303301bbbb1fd2dc00fd2db6fd,0x9cfd09c61bb010e23031fd2de01bbca1bb1bb6060e2b40a000b90b900b03b4b4b0b4b43b0bdb43b03b4bd0b90e2b9b06b4b6b0b4b4602020b40e7b0b4b0b4b0,0xb6b0b60e3b0b6b0b60e120b40002000b4000b40e3b4000b40ef10b4e10e3b4e10e3f0af0cf0cf0a0e1bde0b6bde0be030bb000b90b90033bde1330e1b90e2b9b,0xd6bdfd14ebde06000b40b40e33bdbd3bdbd33bebd0e1beb6beb60e110bd00010011030e7b4000b40ef303e10e33bd3bd0e3bd3bd30e22000a02000b90b9001b8,0x1e2b811b911101c71b91110c200030c20e11e50e1beb6beb61e301110e71e601e901e10e3a0e1b800afd36f0e1b8b80100bbca0e1110e1c200defd35b0e1c2c2,0xe17e1a7a70e1a7a70ef007a7a0e37a7a0e3ccdedecc0e1b77b9b3b9b7bb7b92e17ab72b3b7b3abbb7bbb3b3b7e2adeb7aab7b3b3b97b9b7b322772e27b3b7b7,0xb3fd2e67b37b32b3b72b7b3b7b3b7b7fd17bb7f52b7b73b732b32b32b3b72b3fd2792b32b3e0b7b7b3f53b3e1ccb7deb700b9ab9000b92e100020eede0e2ab90,0xb9002277227b3a7ab32227a7a20020eb2a2a2002002a2a0e3ccdedecc0e1232e3fd2e5222b3b3fd2e4bbcab3bbb3b3ad9ad9adefd188afd188fd0ea22b92b92e,0x6b32e2fd2e32e5b3b3f80b3e0d93fd187d9f463d93d932e8fd27b2e1b3e2f99b3e1fd0ead9fd188d9202e302220ebfd172000222b9b92b92eab32202e50eb2e6,0x2e10e3defd172fd172de0e1202202fa122201003fd32a0e1110e8de000de2e602e5b32e202ee02e30ef20b33b330e3a00b3bb0e1100b3fd32c0e111001100b3,0xfd32b0ecde000f00b32b327b9b327b9b3b90e2a07b3777b3e277b3a77b3b30e3a7a7020b90b90272b3e1720e8b3f1ab3deb3e0f1a0ef4077b3b377b3b30e37b3,0x7b30e5b3e0deb3e0cc0e3a00fd32bca0e1100afd32d0e1110e8de000fd0f0b3b37a7b30e2a07b3777b30e3a7a70e17b3b370e3b3deb3cc0ef207a7a0e12c92e2,0xb8202fd36e2e1b8b80100bbfd33a0e1110e6f140f1a000f14222c92ebb32e202e7c9e50c9e22e302e30e3f1ae10e1bfe05e1100b3fd370005011001100b3fd35,0x40e311001100bbca0e3110e8fd0bc000d355bfbf55bf5b3555b352b32b3752b37b3b355b3e0c055b3e15005005c05c05bf0500bfb9b3b90e1bfb900bfbf00bfb,0xf0bf000bf0bf0bf52b3b352b3b355b3b355b3b35005005b35b30e1b30b3f1ab3fd0bcb3e0f1a0e3b30f74b3e0fd0bcb3e0fbd0e1bfe05e1100fd342fd3710050,0x110100fd34cfd35d0e1110e8fd0bc000d355bfbf55bf5b3555b35b3c05b3b35005005c05c05bf050bff1500bf0bf000bf0bf0bf5b35b35005005fd0bc5fbd0f7,0x40b3fd0bcb3fbd0e3a0e4afd3720e1b330e7b3fd32b00b310e8de000b10e2a07b3777b3b3ab3fd2e477aa77b3ab32b327b9a27b9ab90e3a7a70ea20b9020b90e,0x777b3a77b3a72aa72aa0e37a7a0e8b3cc33b3de330e53f1a333de3f1a0e12a2e2b82a2fd3732e1b8b871b3abbbb7bbb3b3117011b3abbbb70bb0b3b3117aafd3,0x587aafd32e7aafd12e7aab1222a2eeb32e7b3b32e2a2e5b3e20b3b9b30b3b93e1f713e22e3b322b32e2fd27e2e4b3e23b3e40b30b33b3f1ab33b3e0f1af01ddf,0xd12edd00a0e4afd3750e1afd32a00fd32b10e8de000de0e2a07a777aafd2e47a7a0e3a7a70ef007a7a0e37a7a0e3cc3de30e3a2e3b80e1fd372fd3750e1fd32c,0xfd32d0e8de000f3322002202f41727a2fd2e5727a200200272700220eb7a7a0e37a7a0e3ccdedecc0e1222b92b92e3b8202fd3762e1b8b80100bbca0e111000b,0x90b9000c20fc8000c22efe0000f81000f810e8f81000f252e602e10e3f25fc8fc8f250e12e3fd2ed2220fd2ebfd2ec0fd2e7fd2e80e2fc80f252ef70fd2802e1,0xfd2e9fd2ea00f92f98f25fc8fc8f25f250fc80222b92b92e3b82e2b81110b91b91e10e6c20fd18c000c22ef8011101e10e72e602e11e201e10e1232b73b9ab9b,0x72e6af10b7b7b6fd308af10af1022b32e3bb2e6fd17c2e4b73b73b7e23b732e6fd2822e1f3bf10b7b73f90f3b3f3b3fd17cb7fd17cb7333b7101bdbdb4fd331b,0xd1bd1b7bd00b703b93b9b7033bde133bde2b70b70bdb6bd6bdfd152bde06b72b67b62b77b7b733b7b73bdbd3bdbd333b63b6b7b7b6e2fd152b6b7b6bcb72bdbd,0xb7bd32b713bbb7bbbd1b733b7b6b6d2b7b6b6f00b73b73b73b73b73b6b7b6b73b73b73e3bdb7b7bdb63bd3bde0b7b73b6bd3bd3b6b7b6b72fd2ff200b90b902e,0x3af10b0ab0f10222ab0ab02202e702e2fd1622e40e92e602e10e3fd162e10e2a0b90e770a7a7a7a7a7aab07aab00a07aab07aab00022070e220e120a0002000d,0x2000b2020e22000d2000f0300070e27e1a7a70a0e2a7aab0700a0ee7a7a0e37a7a0e3ccdedecc0e1b2ab2bb7ab57aab07aab0b21b2e21b2b211b2e07b2aaab07,0xaab07aab0b22b27b20b22b20b2f1eb2e00b22b2e22b2e12b20b20b22b2e0deb2e0f03ab07a7ab2e37b2e0aa7aaab0a7aab07b2e3beb2e0b0e1b6beb6beb2e8b0,0xb2e6b0b2e1b0e10e2110b003070a0011000b90b900b21b2e21b21b2e210b60b6e0beb6e0be0207020e5b2e50b60e2b6e1beb60e120b2000200b20e8f0c000f03,0xe3b20e9b2e10e3b2e10e3b2e10e92b9b907b9b90202000b0b9b90b90e1b43b0bebab6b03b6bdb03b63b0bd0b6066b0beb6b66602070a02020e5b0bab0b4b0b6,0xb0b60b60e26b6b6b0be60e120d20002000d2000b20e3d2000f030ef10b4f2bb4f2b0e36f0cb460e36f0cf0c60e120200ac97c9002b82e2b8b21abb7bbb21222f,0x3f14af5c7af03f142e202ea02e2a2e60f1e0b20e2f5c0f032e3f242e3b2fd2f700fb6fb9b2f5cb2f03f03060e3b0bfc0bf0051b2e151b2b211b22b22b27b2bb,0x5212b2b211b2b0b2cab2c0b2cab2b211555f03d3b0f35c0f35f03d350c05005e22b27b2a52b22b2b255b2c055b2b255005505c0f355f35f035b20500b2f1e00b,0x2b200b2d200b2b20e2d20f0352b2b252b2b255b2b255b2b25b205b2fd2855b25b2000b2b2f1bb2e0f35b2e0f030b2000b2b2f8bf95b2e0f35b2e0f03f03060e3,0xb0bfc0bf0051b0fd344c0fd23f51b21b0fd34dc0ca51555f03d3b0f35c0f35f03d350c05005e2c0fd3005f77b255005505c0f355f35f035d2050d20b20e2d20f,0x35b25b25fd2f705bafd2865f355f03f8bf95f1bb2f35b2f03f030607aa7aa37aab0b2b27a7ab2e07b2a77bbbbb2e21aab07aab07aab1ab07a7ab277b2b277ab,0x27b2270a277aa7aaab0a7aab07b2aab2b2bebeb6b2beb00b0f1eb00b0f1eb0e1b6beb6beb2b2ab2b2ab22aab22aab2aab2ab0b2ab2a777b2b0b0b2b0b0b2f23b,0x2ccb02b00b20b02b0f03b0e0deb0f03b0e12a27aa37aafd30a2b82e2b8b21b2ab2bbb2e111b2b211b2ab2bbb27b2bbb2b2112227aafd1327aab12e2a2ef30a2e,0x2a2e4b2e20b2f1eb20b2b2f2bbabafd133f2bfd132f2bfd1342e3b222b22e2fd2872e4b2e2f18b2e40b20b2f18b2e0f18b2e0f03fd134bafd132ba2020e52b82,0xe2b8b21a37ab212e47aa67aa62e202e802eaa2e40ef202e70220f242e10e4b20fd2fb0e2f180fd233b26b262220e2f0300060eab21b09b09b21b21b0bbb0bbb2,0x10b000b00fd3226e50e3b2b0b0b2b2b0b0b20b00e320002076e30ef60b2e10e420200020ba0fd2dbb26b260b20e3f1b0f1bb26b260e5f03000600]) z_cfg z_l8 z_n8 rfl (by decide +kernel)
def z_d9_3:L2:=[[yp,y0,y2,y4,y3,yR,y5],[y1a,y1,y0,y2,y4,y3,yZ,y5],[y1a,y1,y0,y2,y4,y3,y5],[y3L,y1,y0,y2,y4,y3,y5],[y2P,y1,y0,y2,y4,y3,y5],[0x7777000077770000,y1,y0,y2,y4,y3,y5],[yg,y1,y0,y2,yb,y4,y3,y5],[yg,y1,y0,y2,yb,y3,y5],[y2O,y1,y0,y2,y4,y3,y5],[y3K,y1,y0,y2,y4,y3,y5],[yV,y1,ye,y0,y2,y4,y3,y5],[yL,y1,y9,y0,y2,y4,y3,y5],[yL,y1,ye,y0,y2,y4,y3,y5],[yL,y1,y0,y2,yb,y4,y3,y5],[yL,y1,y0,y2,yb,y3,y5],[yL,y1,y0,y2,y4,y3,yc,y5],[yL,y0,y2,y4,y3,yR,y5],[y1,y0I,y0,y2,y4,y3,y5],[y1,y2K,y0,y2,y4,y3,y5],[y1,y0H,y0,y2,y4,y3,y5],[y1,y2g,y0,y2,y4,y3,y5],[y1,y0g,y0,y2,y4,y3,y5],[y1,y3F,y0,y2,y4,y3,y5],[y1,yK,y0,y2,y4,y3,y5],[y1,y1y,y0,y2,y3,y5],[y1,y3D,y0,y2,y4,y3,y5],[y1,y0n,y0,y2,y4,y3,y5],[y1,y1x,y0,y2,y4,y3,y5],[y1,y1R,y0,y2,y4,y3,y5],[y1,yQ,y0,y2,y4,y3,y5],[y1,y19,y0,y2,y4,y3,y5],[y1,y0Q,y0,y2,y4,y3,y5],[y1,ye,y0,y08,y2,y4,y3,y5],[y1,ye,y0,yw,y4,y3,y5],[y1,ye,y0,y2,y00,y4,y3,y5],[y1,ye,y0,y2,y1l,y4,y3,y5],[y1,ye,y0,y2,yb,y4,y3,y5],[y1,ye,y0,y2,yb,y3,y5],[y1,ye,y0,y2,y4,yD,y3,y5],[y1,ye,y0,y2,y4,y0V,y3,y5],[y1,ye,y0,y2,y4,yA,y3,y5],[y1,y0t,y0,y2,y4,y3,y5],[y1,y4W,y0,y2,y4,y3,y5],[y1,y3w,y0,y2,y4,y3,y5],[y1,y04,y0,y2,y4,y3,y5],[y1,yy,y0,y2,y4,y3,y5],[y1,y0,y01,y2,y4,y3,y5],[y1,y0,y08,y2,y4,y3,y5],[y1,y0,yw,yb,y3,y5],[y1,y0,yw,y4,yD,y3,y5],[y1,y0,yw,y4,y3,yR,y5],[y1,y0,yw,y4,y3,yc,y5],[y1,y0,y4J,y4,y3,yR,y5],[y1,y0,y2,ym,y4,y3,y5],[y1,y0,y2,y0Z,y4,y3,y5],[y1,y0,y2,y0Y,y4,y3,y5],[y1,y0,y2,y0j,y4,y3,y5],[y1,y0,y2,yI,y4,y3,y5],[y1,y0,y2,y18,y4,y3,y5],[y1,y0,y2,y2z,y4,y3,y5],[y1,y0,y2,y00,yb,y3,y5],[y1,y0,y2,y00,y4,y3,yc,y5],[y1,y0,y2,y1l,y4,y3,y5],[y1,y0,y2,yb,y4,y3,yR,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l9_3:LN true z_T 9 z_d9_3:=lSF (nl:=471) (nx:=z_x8) (dH z_P 5436 54 [0xe127727a7a2e3b97a7a20020ef002a2a2002002002002a2a0e96e12220e5602020e52b82e2b8b21a37ab21222b82b82e37aa67aa62e202e902e4002e3a2e40e,0xf202e70220fd2892e10e4b20fd3030e2fd2340fa4b26b262220e2600060020200ab97b9002b82e2b8b21abb7bbb21222b82b8227c2ade7aac22e202e902e2a2e,0x40d20b20e2d2062e6fd2892e1b2fd30200f9bfd204b2deb266060e3ab97b900b2b87a7ab2b8b22bbe1b22720101a27c2ade7aac2007a00b277b2b2bbe1b2a0e1,0x7a7aade70a0b20bb0b20e2303b2e2a00afd28ab2ab2ab2fd30400bbcab2bbb2bb60602e5be0b0b9beb9b002b82e2b81e3f941c711222fd0edc2b0fd18ae0b0c2,0x2e2fd2e32ef00fd18a2e411fd18b111beb0b0bebefd18abefd0ed2e8fd28b2e11e5f941e1fd0edb0fd18ab02b92e2b9000b90b9002b82e2b801000bb012220c2,0xfd19f0c22ef800eb2e602e10e3fd19fe10e15e20515e21521255f10fd35552525511551155bbca5e31155505550555fd0c4555d355bf5e8252555255f3bf1,0x5e7f3bf105e205e500bfb900bfb900bfbf00bfbf0bf0bf0bf0bf5255525ec05e10e130c4f10f10fd0c4c4f10f10fbf0e330f5fc4f103fd0c4c4f103fd06c0e1,0x5e20515e21515fd34e555155505550555fd0c4555d355bf5ecf105e205e50bf0bf0bf0bf0bf0bf5e605e10f5f0f10fd0c4f10fd06c0e2b90a000b90e1b80fd34,0x5000b8010bb0001020b90b9020c20fd165000c200a000ae1b0ab0a0e1b0ab0a00fa50eeafd30aafd2670e3afd165ade0e3defd165fd165de0e2b90a000b91e1b,0x81e2b8121b91b9120e6c20fd17e000c200a0001e50e1beabea1e70e6de1e601e601e10e1333bd202bdbdb4fd333bd2bd2bdbd00bd03b93b9bd033bde133bde30,0xbd0bdbebd6bdfd155bde06b02b6ab02b6ab0d933b6d93bdbd33b6333bdbdb0e2b6fd155b0beb6b0b0bc32bde132bd13bebbca3bbbdbd11333b6bebefd155b6be,0xbef003e3be33bd33b0e033b63b6333bd33bd3bdbd3bdbe3bd3bde03bd3bebd3bd3beb0beb00e12120b60302020011000b6b9b90b90e1cb1cbe21cb1cbbbcbbbc,0xb10b60c4beb6b6c4beb6b6020a020e5cbe50e3b6c4b6b6c4beb60e120cb000200cb0e8fd15e00060e3cb0e9cbe10e3cbe10e3cbe10e52020b6b9b902b9b90e4b,0x6b9b90b90e1b03bab6b0beb43b0bdb63b03b6bd0b6066b6b6b0be66020a0fd31402020e5b0bab0b4b0b6b0b60e3b66b6b6b0be60e120d20002000d2000cb0e3d,0x200060ef10b4f0bb4f0b0e36f0bb460e36fd151fd15160e15e4bff155e10fd2e9515e21521255cbca52525511551155bbca5e31155b2555fc9555d35e205e225,0x5cbfd31652525e905e3fc95e400cbd200cbcb00cbd200cbcb0e2d2065255525ecfd2915e1000cbcb466cbfc9cbcb660cb000cbcbf65f6466cbfc9cbcb6660605,0xe4bff155e10fd2ea515e21515fd34f555155f35555fc9555d35e205e3fd3155e205e3fc95e40d20cb0e2d2065e6fd2925e1f65f6446fc9cb66060e4b0030e381,0xb09b0981b01b0bbb0bbb010b000b00fd3066e50e38b0b08b0e10e3b00200020a6e30ef608cb8cb0e420200020ba0fd2dc6e10cb0e34046e10e560006002ed022,0xfd3052e50ef202e602e202e10e96e12220e560e37a007e1a7a7a0e17a7aade7007b9ab9007b87a7a7b8a17bbabb71a20b90b972ac27aade7c20a070f1e0f1e0,0xe2f1e067a7a7a00afd2947a7afd31bfd31c00fd20cfd20d6dede66060111007a001e7a0e17a7aade7007b9ab9001b81e2b811121211a20e172ac27aade7c21e5,0xe2d2061e6fd2951e6f9e1e16060e37a007e1abbe17a007a7aade7017b9ab9017b87a7a7b8a2bbb9bbb972afd3230e17aac27aade7c20a070bb030e23037bbbb,0xa7a00afd2977a7acafd32500bbcaccbbcabbcc0de042aa42abb4fd308a4afd2e61e5414aa4aa4afd17d4fd17dab60b6b9b6b9b601b81e2b8112111f661c71211,0x1fd0e5c2b6fd17de0b6c21e5b6e2d2b6d21e6fd2981e9f661e1fd0e5b6fd17db6bbe04fd309747a44a4a444bbbb44bbb54fd313747a47a4f697a07b9ab9704b8,0x7a7a4b8442bb0bbabbcab52a17242b51f28c27aaf697c24aa4b5bbbbb5b63b63f283b6f284bb4b54aa4afd2994a4f28b5fd327bbb5bbcab5bbb5bbf28b6f69f2,0x82212e2a2ea12e5a07b9ab9702b82e2b822b8b82e3b8afd32870a07aac27aade7c22e11e13e52e6fd2a022de2221e231e1ccb6deb622a2e2a2eea2e1a07b9ab9,0x7022b8222a2f5a2b8b5a117bbaabbcab512b82e2b8ac27aaf2c7c22e1b5b4b6b5b488b4f13b4b6f132e6f2c22f2c222b5fd3298b5f9ffd212b5f2cb5f13f138f,0x2c81e10af8001e1fd17400afd0f0adea1eafd2ee1e50e2f800fd0f01e2fd2a41e1fd0f00fd1940020b9020b90e1ae1beabea0e2abeabea0200b90b9002200b8b,0x80e1fd252fc20b800110e1bbca010e1c2000fd1930c20ef20afd32eafd2680e3afd193ade0e3defd193fd193de0e1fd1930020a020e1d40003d0d03bc33bc0e1,0xbab6bab60e1b900d0d40e1b9010bb00010b80b90b90b80c20fd0ff000c2000d00ef003e10e33d03d00e3bc3bc30e220a020e31e50e1beb6beb61e1b91e2b91b8,0x1b91b91b80e6c20fd12c000c21e90e51e601e601e10e12b82b92b82b92efa0b9202fa12e1b9010bb00010e6c20fd190000c22202e20eb2e602e10e3b33b330e2,0x20a020e130003e2bbbb30e1beb6beb60e1b803000b80b900bbca0e1b9010b90b9010c203000c20030e3bb0e930003bbbb30e33e10e33bb3bb0e1222b9222b92e,0xcb32e9b82e2b80b900bbca0e1b90e6c203000c22e1000bb0eb2e602e10e3b3bbb3bb0e2b9010b90100a000ae133bbbba30e1beabea0e1b803000b80b902020b9,0xe6c203000c20e3bb0e8abbbb30e3a3a30e33bb3bb0e6b40eab4e1b6e10e3b6e1000f7300b42000b40007000b4000b40e3b4000b4000b9000b90ef10b43b4e23,0xb4bdb43b43b4bd0b90e2b9b46b4e0beb46b4e10e3b4e10e3f7ef0cf0cf7e0e220a0200c9e13d5d53bd33bd0e16f6cf6c6c90c9c9b8c9c900c9b8010bb0001c9e,0xf140f6c000f14c9e10c9e60c9e33e10d503d5d536d50e363bd30e1f192b47b42f197f1933f193d53d5b63e2bd33bdbab4b4babab6bab6b4bad03b8d5e13b8f,0x19022b4b47af19070b4b422bd13e1bd1333f19b1b4d2f19b6b4b13e1f1903b9f1903b93e3bab4ba33f193f193d5d5b63e2d5d53d5b63d5fd1573d5d5bdbd3e1b,0xdbdbab6b40b40bab6ba6b6b6bafd157b66bdb63bd3b6bd3bd3b6b4b6b4000b40b40e33d5e0be3b4beb4e2b6bd33bd0e1beb6beb6000f880e63003b80003000bd,0xe3b4000b10e6b9000b90ef003e10e33d5fd1503d5d5bdbd3e1bdbd0b90e2b9b46b4e0f0bb460e3bd3bd30e250fd33405000bfbf03bdbd3bde0b6bdbebde13b6,0x3bebdbd0e16b6be60e110bd000100110b9bdb90e1bfb91b9001100bbca0e311bfe0000fd0ad000d30bf0bf00bfb9bdb90e1bfb900bfbf00bfe1000bfbf0bf0bf,0x33bdbd33bdbd3bd3bd3bd3bd0e33bd360e13066bdfd0adbdbd660e330f48663fd0adbdbd360e250fd33505000bfbf0bdb6bebdbdb6bebd0e16b6be60e110fd34,0x70001010f1500bf1bfe0000fd0ad000d30bf0bf0bff1500bfe0000bfbf0bf0bfbde10e36fd0adbd60f4806fd0adbd60e1b62b67b62b673e6b63e3bd3b6e53b63,0x323e22313bb3bb31303033bbbb30bb03b43fd2e2333b6f07b6d2b6e0f073e603b9303b93e1b63ef50b63e5b63e6b630303336333fd15433b6e1000b40b40e33e,0x2be3e2be3e2b60e1beb6beb60e3300030e6300310e3b4000b10eab9000b90e83e90e33e10e63e10b90e2b936333fd14f330e1dd2b4ab42dda3e6bd3e2bd3e2bd,0xf0bb4b4f2bf01f2bf0bf013f4733b83e2b8313bb3bb31301133bbbb30bb03bd11333ddb1b4fd131ddfd131b4b13e603b9303b93e1f473ef30fd2a63e5bd3e6bd,0x30303336333bd33f01b4fd131b4020a020e31e50e16b6be61e1b81e2b8111b91b9110b90e2b90c20fd099000c21e70e71e601e601e10e1222b9222b92ef1002e,0x5b82e2b8010bb00010b90e2b90c20fd16c000c22e10eb2e602e10e36fd16cfd16c60e2b90a0b90e1a000ae1beabea0e36abea0e1b80fd348000b8010bb00010b,0x902020b90c20fd170000c20ef106afd32fafd2690e3afd170a60e36fd170fd17060e220a020e33d5d53bd33bd0e16b6be60e1b90d5000b9010bb00010b90b80b,0x80b90c20fd113000c200d50ee3e10e33d5360e363bd30e220a020e33e2bbbb30e16b6be60e1b803000b80b90bb000b90b901010b90c203000c20e3bb0ea3bbbb,0x30e33e10e33bb3bb0e37a001eaa007a7a7007b900ab91e50e23031b81e2b81b912121b9afd3320e17aac27aade7c21e6fd2a91e631e1cc0de0007a0e27e1a7a7,0xafd314007aa7a7007b900ab90a070b40b400fd1580f7300b40b47b87a7a7b8a17bbabb71ab902027b9ac27aade7c27a7a7a00afd2aa7a7afd334fd33500fd214,0xfa2ccdedecccc0de05bf501e5505fd2f75d35d31e70bf0bf0bf0bf1e3db1e5c71e1d30d302eb12212eb1e1bb0bbc9bb0bbc93e52e2b8222b82e1f072e61e2bb1,0xe1bbfd338bb0bb0bbe0f14bbe0fd116bbf14fd116e12ef0002202e70e8c9000c90e12e30220fd2df2e30e410100010bb0fd22fb5f1fb5f1f2220e2f14000f1f0,0xf140e11e50e2200020a6e11e70e4c9000c90e11e30110fd2e01e90110c71e40e2f1400060f142ef0002202e50ef202e60220f5a2e30e41010001030fd230b56b,0x562220e2600060003303d0d0fd361d0fd24c3d0829a928abc33bcba00ba6f2bba6003d4003d0003b9003b903030e23030003d03fd3693d03fd26b3d00e1d0d43,0x6d0f843d066bc13bb3bbbc13b80b90b9d0b86c29f848f846c2bcfd33c003fd21663bc3606003301e1fd24d1323a323a1e1f0b00f2bb1f2bf0bb11e101e1b9111,0xb91e10e23031101e8fd2af11fd15c1e1b81b91b91b8330e13fd26e3c23fd15c333c21e231e1b10fd15c043431e1423a423a1e1414fd3404fd2f84fd12b4f581e,0x1303b9303b91e13e51b81b8111b811bb1ecfd2b0fd2b111fd12b1e2b8111cf1c71b81113c23fd12b333c21e5cf1e1f58fd12bfd12bf5843431e1423a423a1e14,0x14fd3414fd2f94f6a4b11e1303b9303b91e13e511bb1eafd2b211f6a1e2b8111cf1cf1b8111b81b8113c23f6a333c21e2cf1e1b1f6af6ab12e4f412e5b822b92,0xb82b9f41b92ecf26202e2b9222b9030b300f110fce00303220222fd373222fd26c2220222fd2b3222fca222f3371abb7bbb317a0e1afd2527c2afca7aac2b3fd,0x342003fd218b33b33b10fca02e8b8222b82ef00fd18e22270ab9a07b9b2fd18ebeb2beb0b0bebefd18ebefd1082b82b8222b822a2e8fd2b4fd2b52e1b21abb7b,0xbb212227c2afd18f7aac2b2fd343b0b2fd219fd21ab2fd18fb2fd108fd108b0fd18fb02e8b8222b82edfd16322270ab9a07b9b299b2beb0b0c8b1c8beb122a2e,0x6fd2b62e1b21abb7bbb21222b82b8227c2afd1647aac2b2fd3449b29fd21bb29b29b1b0fd164b15e11e151e65e51e1555bf50551e1b6babab6b6d2b6d21151e6,0xfd2b811fcb1e85550555fd23f555fcb555d31141e1d8bafcbba3e11e191e6b088b032373237b1e11e1303330331e13ed1191e691b81b8111b8113fd2dd1191e8,0x9ba909099323237003202373a96999b1961e3311341e4b18b183b1333b13303303d5e0fd24e3d229a92d2abd33bdd200d2b1d2f0bb1003003003b9003b903030,0xf110f88003030003e2d500d5fd2b93d5fd1503d5d5bd13bb3bbbd1d5b90b80b83b9b1c29fd150b1fd1509c2bdfd347003fd21dbd3bd3b10fd150050505e22b5,0x752b5b555b5c055b5b555055000b20565650050ef50bf000bf0e152b5b552b5b555b5b555b5b5500500510100510b50fd2d55b55b50e1b500b50fd237b5e06b5,0xe0f1f0e3b50fa301010e21010bb0cab5e06b5e065550e2d3000600]) z_cfg z_l8 z_n8 rfl (by decide +kernel)
def z_d9_4:L2:=[[y1,y0,y2,yb,y1j,y3,y5],[y1,y0,y2,yb,yD,y3,y5],[y1,y0,y2,yb,y3,yR,y5],[y1,y0,y2,yb,y3,yZ,y5],[y1,y0,y2,yb,y3,yc,y5],[y1,y0,y2,yY,y3,y5],[y1,y0,y2,y4x,y3,y5],[y1,y0,y2,y1t,y4,y3,yR,y5],[y1,y0,y2,y1t,y3,yR,y5],[y1,y0,y2,y1t,y3,y5],[y1,y0,y2,y1M,y3,yZ,y5],[y1,y0,y2,y1M,y3,y5],[y1,y0,y2,y4,0xff330000ff330000,y3,y5],[y1,y0,y2,y4,y3i,y3,y5],[y1,y0,y2,y4,y23,y3,y5],[y1,y0,y2,y4,y1j,y3,y5],[y1,y0,y2,y4,yD,y3,yZ,y5],[y1,y0,y2,y4,yA,y3,yR,y5],[y1,y0,y2,y4,y3,y3b,y5],[y1,y0,y2,y4,y3,y13,y5],[y1,y0,y2,y4,y3,y1s,y5],[y1,y0,y2,y4,y3,y39,y5],[y1,y0,y2,y4,y3,y38,y5],[y1,y0,y2,y4,y3,0xffff5500ffff5500,y5],[y1,y0,y2,y4,y3,0xffff8888ffff8888,y5],[y1,y0,y2,y4,y3,0xffffaa00ffffaa00,y5],[y1,y0,y2,y4,y3,y0l,y5],[y1,y0,y2,y4,y3,0xfffffafafffffafa,y5],[y1,y0,y2,y4,y3,y0J],[y1,y0,y2,y17,y3,y5],[y1,y0,y2,yG,y3,y5],[y1,y0,y2,y0E,y3,y5],[y1,y0,y1N,y4,y3,y5],[y1,y0,ym,y4,y3,y5],[y1,y0,y27,y4,y3,y5],[y1,y0,yI,y4,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l9_4:LN true z_T 9 z_d9_4:=lSF (nl:=471) (nx:=z_x8) (dH z_P 2336 85 [0x5c05c01e551e25fd315c05c0fd3005c05c01e5b60c0bfc00b6bfb6e2d2b6f591eefd2bc1e3511fd2211e1b6fd34fc0055c0caf59d3c0fd0b8d7fd0b8c0d3f59b,0x6fd0b8b6535c01e221121e15c05c05c05c01e530bbbfbb03bfb63b63b63b631eefd2bd1e3ca11bb1e1b6fd34fbb0b60bbcafd0c7d3bbcacafd0ccbbd3fd0c7b6,0xfd0ccb650505e2c05b555055000f350565650050e8bf000bf0e15b55b5500500510100510fd2d40fd2d656560fa300fd2360fd238b56b565550e2d3000600505,0x1e550505500550fd30256561e50e4bf000bf0e11e70110db1e30110cf1e40e2d300060e31e50e2500050fd3046e11e50e4bf000bf0e11e601e70fd2de1e3011,0xfc01e40e2d30006000bfbf01e5fd30f00fd2fa6fd14afd14a61e50bf0bf0bf0bf1e6fd2be1e6c71e160602ef601e10e2fd169062e6fd2bf2e11e2c71e160605,0x505e22b5752b5b555b5755b5b555055000b20575750050efe052b5b552b5b555b5b555b5b5500500510100510b50fd2d75b55b50e3252000b50bbb5e06b5e0f,0x1f0ea1010b50fc1b5e06b5e065550e2600060050505e275b555055000a0575750050ef205b55b5500500510100510a0fd2d85a5a0005000fc10cab56b565550e,0x260006005a501e5505a5a5a1e50e2fd16e061e6fd2c01e6c71e1606050501e550505500550fd30356561e50ed1e70110fd2c11e60110cf1e40e260006005fd0b,0x1501e5505fd2fb5fd112561e50e2fd0b1061e6fd2c11e6c71e160600bfbf03b6be3bebbbbb60200020a0e1beb6beb60bf0bf0bfbf0bfbf01bfb901bfb900bf00,0xbf0bf0bf3bbbb30b8000b80fd26e0e33fd15b3f0a01010b901bfb9bf0e3bb0cacabbcabb0e1c2000fd15b0c20e1fd15b02ef21b2bbcabbb2fd181be03b9b003b,0x9be3b03be3be32e4b8222b82e4fd2c22e1b21fd34d1bbbbb21bbbbcab2fd34dbbbbb2bbbbcacab2bbb2bb222fd0e8c2b0fd182e0b0c2fd0e8b0fd182b05a5a5e,0x3bb55a52a152a15aa5aa5a5a53353bbbb3b603b9b603b9b63b63f0e3b635bb535b8b6fd3595b8d7fd2715fd338b65fd2acfd2c35fd1845f0ecb1fd34f1bb2cb1,0x525cbfd34fbbbbcbbbbbcacaf0ebbcbbbe1f0ec2b6fd184d7fd184f0ec2f0eb6fd184f0e57571e651e25fd316757a57571e5a07b970ab9b6e2d2b6f591e2b811,0x1b81e4fd2c41e62111251e2fd2211e1aca72527bbac27aafd0b87c2f59b6fd0b8b62eb12212ef201e1a07a70a3ee2e2b8222b82e59229f072e41e231e73bb1e1,0xab670a07aaa9fd3577bb00aa007bbabba67aab17a222b1e19f07999b19f072efa0a22a2e5b5e20b5b4b50b5b5b488b4afd32f7a7aa3ddb4ddb42e3b522b52e2f,0xd2c52b82b8222b822afd2d92e4b5e2f3ab51b51b5bbb51b5bbabbb5e40b50b5f3ab51b51b5bb00b5101b5bbabbb5e0f3ab5e0f1f222f218f218ab17aafd1357a,0x2ef010e8b9000b90e12e602b82b8222b8220fd2cc2e10e3bb0010100010bb0cab5bbb5bb2220e2c200060c20e13bab03b0bbbbb60e2200020a6e10ec10b9010b,0x90e13bbbb30e4b80b8000b80fd2cd0fd2ce36360e3bb001010b9010b90b96bb6bb0e4600c200060c22ef10b8222b82e70e8b9000b90e12e802b82b8222b8220f,0x5a2e10e410100010bb0cab56b562220e2c200060c20e11e50e2200020a6e11e50e4b9000b90e11e801b81b8111b8110ca1e801b81b8111b8110c71e40e2c2000,0x60c20e1ae1b0ab0a0e3a00200b9020b90b96a6a0ec20b9020b90e1afd358afd26a0e4b80b8000b80fd2cf0fd2d0a6a60e410100010bb0ca6e10e46000c2c20e1,0x6f6e0c20e11e50e2a0200020a6a6a1e50e4b9000b90e11e601b81b8111b8110fd2d11e8012121112110c71e40e2c200060c22ef4002b92b9222b92202e50eab9,0xb90e12e602b82b8222b8220fd2d22e10e410100010bb0ca6e12220e2c200060c22ef011e10e4b9000b90e12e602b82b8222b8220fd2d32e11e401e70c71e1,0x2220e2c200060c20e11e50e2200020a6e11e50e6b9000b90e11e601b81b8111b8110fd2da1e801b91b9111b9110c71e40e2c200060c22ef0002e50e8b9000b90,0xe12e60220f5a2e10e410100010bb0cab56b562220e2c200060c22eefd3012e50fd1680fd1680e2fd168062e6fd2c62e1fd34bfd35000fbefd2226fd35af86660,0x602ef600bb030e23032e6fd2c82e1ca100bbc76bbcabb60600dada03fd346fd24b3cabbbbcafd31000fd2fc6fd14bfd14b60da0da0bb0da0e2da0da3bbbb33fd,0x33900fd2adfd2c93fd14b36ca100bbc76bbcabb60600a30ae1cacabbbbacaf2200adeadea030a0bb030e2303abbbb3afd33a00fd2aefd2caafd197adecafd35c,0xbbcacabbcabbde0fd19702ef600fd16a0fd16a0e2fd16a062e2b8222b82e1fd35ffd36000fd223fd2246fd16bfd16b660600d4d40fd30cfd362fd246fd2f3f,0xd30dfd368fd1c7fd2f4fd31100fd2fd6f84f8460d40d00d40d40e2d406fd336fd36af78fd25ed0b800d4b86f84f846fd363fd36400fd225fd2266f84f8466060,0xfd097fd09701e5fd31200fd2fe6fd098fd09861e50e2fd097061e2b8111b81e6fd2271e160602a202f41a2afa12a2a202a2a2a0f26220f260f2600fa10f5e00,0xf260f26afd374afd250afd36d00fd253fc2afcaaf33fd370fd37100fd228fd229f33fcafcaf33f330fca0]) z_cfg z_l8 z_n8 rfl (by decide +kernel)
def z_d9:L2:=((z_d9_0 ++ z_d9_1) ++ (z_d9_2 ++ (z_d9_3 ++ z_d9_4)))
theorem z_l9:LN true z_T 9 z_d9:=(LNa (LNa z_l9_0 z_l9_1) (LNa z_l9_2 (LNa z_l9_3 z_l9_4)))
def z_x9:=t16 z_d9
set_option maxHeartbeats 0 in
theorem z_n9:292=z_d9.length:=by decide +kernel
def z_d10:L2:=[[y0i,y1,y0,y2,y4,y3,y5],[y6,y1,y0,y2,y4,y3,y5],[ys,y1,y0,y2,y4,y3,y5],[y0r,y1,y0,y2,y4,y3,y5],[yu,y1,y0,y2,y4,y3,y5],[yd,y1,y0,y2,y4,y3,y5],[yd,y1,y0,y2,y3,y5],[yh,y1,y0,y2,y4,y3,y5],[yi,y1,y0,y2,y4,y3,y5],[yv,y1,y0,y2,y4,y3,y5],[y8,y1,y0,y2,y4,y3,y5],[y8,y1,y0,y4,y3,y5],[yr,y1,y0,y2,y4,y3,y5],[y03,y1,y0,y2,y4,y3,y5],[yp,y1,y0,y2,y4,y3,y5],[yg,y1,y0,y2,y4,y3,y5],[yV,y1,y0,y2,y4,y3,y5],[yL,y1,y0,y2,y4,y3,y5],[y1,y9,y0,y2,y4,y3,y5],[y1,ye,y0,y2,y4,y3,y5],[y1,y0,yw,y4,y3,y5],[y1,y0,y2,y00,y4,y3,y5],[y1,y0,y2,yb,y4,y3,y5],[y1,y0,y2,yb,y3,y5],[y1,y0,y2,y4,yD,y3,y5],[y1,y0,y2,y4,yA,y3,y5],[y1,y0,y2,y4,y3,yR,y5],[y1,y0,y2,y4,y3,yZ,y5],[y1,y0,y2,y4,y3,yc,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem z_l10:LN true z_T 10 z_d10:=lSF (nl:=292) (nx:=z_x9) (dH z_P 2390 101 [0x2e3b92b92fd28a2b8222fd2c02e1b8b82e1cafd2bd2e11fd2a622fcc2c222fd166fd2bc2e1c2c22ef00f702e50fd1670fd1670e2fd166062e6f4f2e1f44f4e00,0xf6ff436fd166fd1666606002f88fd2710f6efce2b9f5eb90b8faefd1c4fd295fd2c10f86d0fadb8b801fd1c0fcfcafd2be0cafd1befd1bf1fd2a5b9e00c26fcd,0xfcd6c2b9e2f71d0facf37d0faaf8af6df47f7300f726fcdfcd6b9e1f5db9e3f5eb9e6d0fb0d0f3fd0fa900f52f466fcdd06fabfaf00f3ef506fcdfcd6606012,0x1fd2721112111b91b91fd2891b8111fd2c21e1b8b8111f3611ca1c21fd095111c20fd096fd09601e5fd1c800fd1c76fd095fd09561e50e2fd096061e6fb81e7f,0x751e160602e3b92b92fd27e2b82e2b822ca222fd2b2222fd2ad2c22fd17f222c22eb12e91bbcabb1fd180f8c3f6d3fd0e63fd17f32e8f8f2e11fb1bb1bbca1bb,0x1bbfd0e6fd17ffd17ffd0e602cafd2730caca2b91b91b83fd2960ca1b8b9e00ca0fd2b30ca0fd2ac0c2cafd1590caf29c2b9e11fd1d6fd1d011bbbb1fb300f79,0xf29fd159fd159f29b9e21b9ea1e2fa001fd1d1f911fd1591f291f7a01bbca1bb1bbf290fd1590bb2cafd275bbcaca2bbca3b9bbb93fd27d1b83fd298bbca1b8b,0xbcaca111c7c2f1df1dbbf1dc7c2f6033fb51fd1f5f6111fb7bbcabbca1f4af97f98f6ff7bc7f1df1dc713311f40bbcabbca1f34fd1f03f3e3c73f1dc71cf1ca1,0xcf1fd1dd1f55fd1fa1f4cfba1f1d1c711f9af92bbca11f751c7bbf1d1f1dc7e0f1df1dc7cafd1edcafd1eacaf34caf4bcff99cacff9af92f36c7f1df1dc7f62f,0x34f34f57cff74fbccff54f90f43f89c7f1df1dc7cff34f93cff63f34f50f34c7f1df1dc7cff53fb4cff56f49c7f1dcfc7c7f1df1dc7b8e0222b92b92fd27cb82,0xb8222ca2221222fd2b4222fd29a2c22fd18d222c22e1b8e02b8e02e9b8b8fa1b8e01f11fd1d01f65f11f37f11fc4f11fd18df11b8e6fd208b8e11f64fbb1f61f,0xbc1fd18d1fc4fc4fd18dfd18dfc4223f110f9b22b9b8b9e1113f110ca110f9e0f110f860f110c23f110fd15f3c2b9e1b8e12321202f962fd15f2fd15fb9b8b9e,0xaf5db9e2b8e6f66b8e11f9f013f931313fd15f0fd15f0221fd2761122111b91b91fd27bb81b8e1111fd2b5111fd2971c21fd118111c2232fd214b8e12212212f,0xd2172fa22fd1182fc6b8e11e1fd2163f3f3fc63fd1183b8e01b8e5f48b8b8fd118b8e01e2fd1dd1e1fc6fd118fd118fc622fd222fd277fd204f5f22fd20cf9ed,0x4b9d4b9fd224fd27ab8fd236b811fd22bcaf8dca11b8e0c3c2c3e2c22d42fd219b8e0fd22fb8fd208b8b82fd22c212fd22d2fd21c2c32c3b8e0d4b8f66b8b81d,0x4fd1d11fd227d4f52d4c3e1b8e0fd234b8e0f48b8e2fd236b8e3c3b8e0c31fd22afd22e1f4cf561c31c3e2f9cfd223f94fd21ffd20dd4d4fd225fd212fd232f8,0xefd229b8e0c3e1fa3d4d4fd21afbefd233f8ffd21bfd221fa4f4ffd21dc3e1fd226d4f91d4fd228d4f46d4c3e1fd230fc1fd237fb8fbaf49c3e5b9e12b92b8af,0xd24efd299fd2c30f9b2fd245b8b801fd24bfd24dcafd2bf0cafd246fd2471fd2780fd2400fd2b60f6e0fd2790c2defd1920fd192f1ac2b92b9e22f41222f412f,0xd243a2afd2412fd24402afd2422a2f1ab9e9f71b9e22fd24c2fd2142fd24802fd219fd21a2fd1922f1afd249fd24a00fb5f57f1afd192fd192f1af1a0fd19201,0x1ca111b91b91fd2692b81e12b8222111fd2b7111fd2741c21fd17a111c22fd252a2afd2412e3112212a2a2afd17a2fd17aa21121e1fd253fd17bf47fd17bf6bf,0xd17bfd17af6b212121121fd21b2121e3f4a1e1f6bfd17afd17af6bafc5fccafd240fa5b9ab9fd255fd2682b8afd29baf5f2b8a1fd25ccaacafd2561222ac2def,0x42af42f5cc22fc2a2afd2422e2a2a22afc522f702af422f42a2fa5f962fd257fa5f79fa5fd258fa5f72fa5f5cf42f42f5c2fd25d2fa22fd259fd25e2fd21cfd2,0x1d2f422f5cfd25afd25bfd25ffd1c7f7bf89f5cf42f42f5cf5cf42f42f5cb9e12b92b82e2b8222ca2221222fd2b8222fd2652c22fd19e222c2b9e32e9fd2522e,0x2fc22e1b9ed2e6fa32e1fd266fd26700f60f62fc7fd19efd19efc7fc70fd19e02e3b92b92fd2512b82e2b8221222fd2b9222fd2642c22fd186222c22e2fd2432,0xe312e7fd1862e411fd187111fd26afd187faafd187fa7fd187fd186fa72e8fbe2e11e2fb71e1fa7fd186fd186fa72e4b9b92b922fd24ffd2502b82e2b8222ca2,0x22122f422c22fa8222c22e2fd2442e7fd2702e3fa82e4fd26bf81fb3f81fd26cf81f73f81f5bfa8fa8f5b2e6fd2212e1fd26dfd26efd26ffd1c8f97f54f5bfa8,0xfa8f5bf5bfa8fa8f5b121fd28e1211b9e11e5fd26b00fd257fd0d3fd15dfd15dfd0d3b91b91b81e2b8b9e0111fd2ba111fd23f1c21fd15d111c2b9e51b9e71e6,0xfd2261e6f401e1fd0d30fd15d002fd280fd28ffd23d20fd240b9e1d5fd282f65d5fd26afd286f8cfd253fd26c00fd258f6cf85f85f6cb9f5eb90b8fd283fd29e,0xf9ed5b801fd287ca0cafd23e1b9e00c2f85f850f85f6cc2b9e9f5eb9e3d5fd288d5fd216d5fd28100fd227fd228d5f85d5f6cfd284fd28500fd1f0f63f6cf85,0xf85f6cf6c0f8502c92fd248b8e12fd291212fd2922fd2592f142f14b8e31c9fa0c9fd281c9fa9c9f14c9f14c9b8e3c3b8e31fd290fd2931f55f531f141f14e22,0xe1b8e12b8e22e9b8e1222b92f9b2b91f11fd1d61fd282f11facf11fcbf11fd191f11b8b82b8e6fd22fb8b8fd191b8e0222ca2221222fd2bb222f5f2c22fd1912,0x22c21fd29cfd29d1fd1f5f741fd1911fcbfcbfd191fd191fcbfd266f15f15fd2491e221fd2af121e2fd2a11fb111fd26dfd29ff44fd25ad3f36f36d31e4b91fd,0x1d91b9111f151f7a11fd284f15fabf15d3f15f36d31b8111b81ecfd2301e6f1d1c21f36111c211fd2a41e1f9af92111f36111d3d3f36f36d3fd267f15f15fd24,0xa1fd29cf6411fd2a0f781fd26efd2a2f4efd25bd3f36f36d31f15f9f11f15fd1d81fd285f15faff15d3f15f36d31e2fd290fd2a31fd22afc11f361d3f9af92f1,0xd1f361d3d3f36f36d32a2a2e31221e22a2a2a2a23321bbbb13fd27fbbb9bbca3b9fd2863f8a3f073fd183321212b8bbca2b8afd2182fd291fd2b02fd22cfd233,0x2fd1832f072221fd2a1bb1bbca1bb1bbcafd2aebbcacaf77bbcaf07c2bbcacafd183bbc2f07fd183fd183f07232fd24cb8e1221221221ca22112fd2b12fd25d2,0xfd12d2fd12eb8e11e4b91ca1b9fd2883fb03fd12e3fd12d3b8e31b8b81b8e2fd234b8e41e2ca1e4ca111ca1c21ca111c2fd12efd12dfd12dfd12e2a202e2a2a2,0x2fd27022afc5af42fc52a2a2fd158020fd1580fd1580e2fd28b0b90f6e0b90fd1580f1f2fd2b12fd2172fd29202fd22dfa42b8fd294b80fd2bb2b8afd238fc0f,0xd23a2fcc2f1ffd29ffd2a200f98f90fd2a71fd2a8fd2a90ca01fb6cafb9fd1fff1ffccfccf1f222f1f060f1fc20fcc6fcc0c22f1120b8e12fd2b021202fd25e2,0x20fd2bb22fd261fd2622fd11026b8e11f11010e2fd28c0b90f860b90f1106b8e7fd236b8b8fd236c3b8e11fd2a301fd1fafb411fd2aafd2ab0ca11f8bcaf95f7,0xc1fd11016b8e060606c20fd1106fd1100c203301fd29dfbb11bbbb1fd26f00fd25fca20ca02cafd2636fd09bfd09b613011bb010e2fd28d0b90ca0b903031e2f,0xd29301fd22efd2371b8cab80ca1b83fd23bcafd23c1fd09b1611fd2a411bbcabbf1dcaf1d1bb1bb11160606c20ca6fd09b0c2]) z_cfg z_l9 z_n9 rfl (by decide +kernel)
def z_x10:=t16 z_d10
theorem z_n10:29=z_d10.length:=rfl
def z_d11:L2:=[[y1,y0,y2,y4,y3,y5]]
set_option maxHeartbeats 0 in
theorem z_l11:LN true z_T 11 z_d11:=lSF (nl:=29) (nx:=z_x10) (dH z_P 56 13 [0xf46b9b9f5db8fcef4eb8f71fa9f43f3ff47faef86f52c2e1b8b9f6db9f72b9f4fb9faab9f6eb9c2b9c2b9b8fadb8f3eb8f73facb8f50f37b8c2b8c2f88f5efab,0xf6ff70f44c2e5]) z_cfg z_l10 z_n10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem z_L:Lw true z_R z_T 12:=lSr z_B z_l11 (by decide +kernel)
def T_raw : Nat := 6124839196402419848
def wit : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := z_T) (V := 14) (p0 := 3) (p1 := 19) (p2 := 23) (p3 := 31) (by decide +kernel) (by decide +kernel) z_B (by change Lw true z_R z_T 12; exact z_L) h hlt

end PEqualNP.Outside.V_meta_127845__k14

theorem PEqualNP.Outside.V_meta_127845__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124839196402419848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124839196402419848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127845__k14.upper, PEqualNP.Outside.V_meta_127845__k14.lower⟩
