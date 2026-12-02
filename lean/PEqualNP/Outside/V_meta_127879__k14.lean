import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127879__k14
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


def y0:=0xcccccccccccccccc
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xf0f0f0f0f0f0f0f0
def y3:=0xff00ff00ff00ff00
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0xffff000000000000
def y7:=0x3030303030303030
def y8:=0xff000000ff000000
def y9:=0x8888888888888888
def ya:=0xfcfcfcfcfcfcfcfc
def yb:=0xffaaffaaffaaffaa
def yc:=0xa0a0a0a0a0a0a0a
def yd:=0xffccccccffcccccc
def ye:=0xf000f000f000f00
def yf:=0xc0c0c0c0c0c0c0c
def yg:=0x2222222222222222
def yh:=0x5500550055005500
def yi:=0xffccffccffccffcc
def yj:=0xa0a0a0a0a0a0a0a0
def yk:=0xeeeeeeeeeeeeeeee
def yl:=0xcc00cc00cc00cc00
def ym:=0xaa00aa00aa00aa
def yn:=0xfafafafafafafafa
def yo:=0x3333000033330000
def yp:=0x8a8a8a8a8a8a8a8a
def yq:=0xc0c0c0c0c0c0c0c0
def yr:=0xf000f000f000f0
def yt:=0xaa00aa00aa00aa00
def yu:=0xf0f00000f0f0
def yv:=0x4444444444444444
def yw:=0x3300330033003300
def yx:=0xfff0fff0fff0fff0
def yy:=0xf000f000f000f000
def yz:=0xcc00cc00cc00cc
def yA:=0xf0c0c0c0f0c0c0c
def yB:=0x3322332233223322
def yC:=0xffffff00ffffff00
def yD:=0xfffff0f0fffff0f0
def yE:=0xff30ff30ff30ff30
def yF:=0xbabababababababa
def yG:=0xcfcfcfcf00000000
def yH:=0x5050505050505050
def yI:=0xf0f00000f0f00000
def yJ:=0xf0f00000f0f0000
def yK:=0xffff303030303030
def yL:=0xcf00cf00cf00cf00
def yM:=0xf0a0f0a0f0a0f0a
def yN:=0xf5f0f5f0f5f0f5f0
def yO:=0xf8f8f8f8f8f8f8f8
def yP:=0xaaaa0000aaaa
def yQ:=0xaaaa0000aaaa0000
def yR:=0xffffaaaaaaaaaaaa
def yS:=0xfcf0fcf0fcf0fcf0
def yT:=0xfff0f0f0fff0f0f0
def yU:=0xf0c0c0c0f0c0c0c0
def yV:=0xf0f0f0f0f0f0
def yW:=0xc4c4c4c4c4c4c4c4
def yX:=0xffaaaaaaffaaaaaa
def yY:=0xff000000ff0000
def yZ:=0xaaaaaa00aaaaaa
def y00:=0xffffaaaaffffaaaa
def y01:=0xffffccccffffcccc
def y02:=0x7070707070707070
def y03:=0x4c4c4c4c4c4c4c4c
def y04:=0xf2f2f2f2f2f2f2f2
def y05:=0xc000c000c000c00
def y06:=0xcccc0000cccc
def y07:=0x3232323232323232
def y08:=0x5544554455445544
def y09:=0xff22ff22ff22ff22
def y0a:=0xf0f0f000f0f0f0
def y0b:=0xa2a2a2a2a2a2a2a2
def y0c:=0xa0aaa0aaa0aaa0aa
def y0d:=0xecececececececec
def y0e:=0x808080808080808
def y0f:=0xf0c0f0c0f0c0f0c
def y0g:=0xf030f030f030f030
def y0h:=0x30303000303030
def y0i:=0xcfcf0000cfcf0000
def y0j:=0xaeaeaeaeaeaeaeae
def y0k:=0x7700770077007700
def y0l:=0xc0ccc0ccc0ccc0cc
def y0m:=0x3330333033303330
def y0n:=0xee00ee00ee00ee
def y0o:=0xcf8acf8acf8acf8a
def y0p:=0xcfcfcccccfcfcccc
def y0q:=0x22aa22aa22aa22aa
def y0r:=0xe0a0e0a0e0a0e0a
def y0s:=0xeeaaeeaaeeaaeeaa
def y0t:=0xafaaafaaafaaafaa
def y0u:=0xff33ff00ff33ff00
def y0v:=0xffaaff00ffaaff00
def y0w:=0xf0c0f0c0f0c0f0c0
def y0x:=0xfffcfcfcfffcfcfc
def y0y:=0xff303030ff303030
def y0z:=0xf4f4f4f4f4f4f4f4
def y0A:=0xfaf0faf0faf0faf0
def y0B:=0xff88ff88ff88ff88
def y0C:=0xff00aa00ff00aa
def y0D:=0x8c888c888c888c88
def y0E:=0xaa22aa22aa22aa22
def y0F:=0xc0c0f0f0c0c0f0f0
def y0G:=0x3330303033303030
def y0H:=0xaaaaaaaaaaaa
def y0I:=0x5f005f005f005f00
def y0J:=0xfcccfcccfcccfccc
def y0K:=0xa8a8a8a8a8a8a8a8
def y0L:=0xcfcccfcccfcccfcc
def y0M:=0xdcdcdcdcdcdcdcdc
def y0N:=0xc8c8c8c8c8c8c8c8
def y0O:=0xcccc0000cccc0000
def y0P:=0xccfcccfcccfcccfc
def y0Q:=0xccfcfcfcccfcfcfc
def y0R:=0x7530753075307530
def y0S:=0xffaa0000ffaa0000
def y0T:=0xddccddccddccddcc
def y0U:=0xfaaafaaafaaafaaa
def y0V:=0x88aa88aa88aa88aa
def y0W:=0xc0f0c0f0c0f0c0f0
def y0X:=0xd0d0d0d0d0d0d0d0
def y0Y:=0x5454545454545454
def y0Z:=0xe0e0e0e0e0e0e0e
def y10:=0xa000a000a000a00
def y11:=0xf0a0a0a0f0a0a0a
def y12:=0x5500000055000000
def y13:=0xaa000000aa000000
def y14:=0xffeeffeeffeeffee
def y15:=0xdd00dd00dd00dd00
def y16:=0xff55f050ff55f050
def y17:=0xccf0fc00ccf0fc
def y18:=0xffccff00ffccff00
def y19:=0xff00ffaaff00ffaa
def y1a:=0xaaaaaa00aaaaaa00
def y1b:=0x3300000033000000
def y1c:=0xf0a0f0a0f0a0f0a0
def y1d:=0xff300000ff300000
def y1e:=0xfff00000fff00000
def y1f:=0xfcfcccccfcfccccc
def y1g:=0xf0f0a0a0a0a0a0a
def y1h:=0xcececececececece
def y1i:=0x44cc44cc44cc44cc
def y1j:=0x8800880088008800
def y1k:=0xf3f0f3f0f3f0f3f0
def y1l:=0xe0e0e0e0e0e0e0e0
def y1m:=0x2a2a2a2a2a2a2a2a
def y1n:=0x5550555055505550
def y1o:=0xf5f50000f5f50000
def y1p:=0xcfcecfcecfcecfce
def y1q:=0xaaf0fa00aaf0fa
def y1r:=0xcccccc00cccccc00
def y1s:=0xff44ff44ff44ff44
def y1t:=0x3333330033333300
def y1u:=0x5555000055550000
def y1v:=0x88cc88cc88cc88cc
def y1w:=0xaa88aa88aa88aa88
def y1x:=0xaa0aaa0aaa0aaa0a
def y1y:=0xf3c3c3c0f3c3c3c
def y1z:=0x3f3c3c3c3f3c3c3c
def y1A:=0xfffcccccfffccccc
def y1B:=0xcfcccccccfcccccc
def y1C:=0xcc00ff00cc00ff00
def y1D:=0xccc0ccc0ccc0ccc
def y1E:=0x30f030f030f030f0
def y1F:=0x8f888f888f888f88
def y1G:=0xb030b030b030b030
def y1H:=0x50f050f050f050f0
def y1I:=0x8c0c8c0c8c0c8c0c
def y1J:=0x8080808080808080
def y1K:=0xf500f500f500f500
def y1L:=0xfc54fc54fc54fc54
def y1M:=0xf0faf0faf0faf0fa
def y1N:=0xf0fafafaf0fafafa
def y1O:=0xf0000000f000000
def y1P:=0xdddcdddcdddcdddc
def y1Q:=0xbbbabbbabbbabbba
def y1R:=0xeecceecceecceecc
def y1S:=0x2020202020202020
def y1T:=0xfc00fc00fc00fc
def y1U:=0xffff2222ffff2222
def y1V:=0xffff00aaffff00aa
def y1W:=0x5555550055555500
def y1X:=0xffcc0000ffcc
def y1Y:=0xe0a0e0a0e0a0e0a0
def y1Z:=0x2322232223222322
def y20:=0xec00ec00ec00ec
def y21:=0xffa0ffa0ffa0ffa0
def y22:=0xcceecceecceeccee
def y23:=0xcc44cc44cc44cc44
def y24:=0xf050f050f050f050
def y25:=0xa0aaaaa0a0aaaaa
def y26:=0xfff0ff00fff0ff00
def y27:=0xf000f0f0f000f0f0
def y28:=0xee00ee00ee00ee00
def y29:=0xa8a0a8a0a8a0a8a
def y2a:=0x3030f0f03030f0f0
def y2b:=0xfffff0f0f0f0f0f0
def y2c:=0xf0f0a0a0a0a0a0a0
def y2d:=0xf3f3f0f0f3f3f0f0
def y2e:=0xb0b0b0b0b0b0b0b0
def y2f:=0xeaeaeaeaeaeaeaea
def y2g:=0x80f080f080f080f0
def y2h:=0x80cc80cc80cc80cc
def y2i:=0x7f007f007f007f00
def y2j:=0x7474747474747474
def y2k:=0xb3a0b3a0b3a0b3a0
def y2l:=0xc000c000c000c000
def y2m:=0x3f003f003f003f00
def y2n:=0xfc00fc00fc00fc00
def y2o:=0x300030003000300
def y2p:=0xf300f300f300f300
def y2q:=0xff0cff0cff0cff0c
def y2r:=0x8c8c8c8c8c8c8c8c
def y2s:=0x5d005d005d005d00
def y2t:=0xddd0ddd0ddd0ddd0
def y2u:=0xfa00fa00fa00fa
def y2v:=0xaaa0aaa0aaa0aaa
def y2w:=0xf000a000f000a00
def y2x:=0xff0a0a0aff0a0a0a
def y2y:=0xfaf0f0f0faf0f0f0
def y2z:=0xf5f0f0f0f5f0f0f0
def y2A:=0xfa00fa00fa00fa00
def y2B:=0x500050005000500
def y2C:=0xf0e0f0e0f0e0f0e
def y2D:=0xafaeafaeafaeafae
def y2E:=0xfefefefefefefefe
def y2F:=0xf5c4f5c4f5c4f5c4
def y2G:=0x302030203020302
def y2H:=0xfffcfffcfffcfffc
def y2I:=0xcc00cc44cc00cc44
def y2J:=0xf000f050f000f050
def y2K:=0x7777770077777700
def y2L:=0xeeeeee00eeeeee00
def y2M:=0xdddddd00dddddd00
def y2N:=0xbbbbbb00bbbbbb00
def y2O:=0xeeee0000eeee
def y2P:=0xff00cc00ff00cc
def y2Q:=0xfefafefafefafefa
def y2R:=0xce0ace0ace0ace0a
def y2S:=0x4044404440444044
def y2T:=0x5f4c5f4c5f4c5f4c
def y2U:=0xffc0ffc0ffc0ffc0
def y2V:=0xcc0ccc0ccc0ccc0c
def y2W:=0xee0eee0eee0eee0e
def y2X:=0xcf8acf00cf8acf00
def y2Y:=0xbaba3030baba3030
def y2Z:=0xffff3030ffff3030
def y30:=0xffff00f0ffff00f0
def y31:=0xaaa0a0a0aaa0a0a
def y32:=0xa000a000a000a0
def y33:=0x5050f0f05050f0f0
def y34:=0x8888aaaa8888aaaa
def y35:=0xaaaa0a0aaaaa0a0a
def y36:=0xaa00aaaaaa00aaaa
def y37:=0xfef2fef2fef2fef2
def y38:=0xd000d000d000d00
def y39:=0xba00ba00ba00ba
def y3a:=0x1010101010101010
def y3b:=0x30003000300030
def y3c:=0xff000000ff00
def y3d:=0xffff0a0affff0a0a
def y3e:=0xaaaaa0a0aaaaa0a0
def y3f:=0xcc00cccccc00cccc
def y3g:=0xffff303000303030
def y3h:=0xffffbabababababa
def y3i:=0x8a8a8a8a8a8a
def y3j:=0xc8c8fafac8c8fafa
def y3k:=0xcc88ffaacc88ffaa
def y3l:=0xffaaffaaffaa
def y3m:=0x3130313031303130
def y3n:=0xffff550055005500
def y3o:=0xfcfcfc00fcfcfc
def y3p:=0xcf000000cf000000
def y3q:=0x30ff000030ff0000
def y3r:=0x30ff303030ff3030
def y3s:=0xcf00cc00cf00cc00
def y3t:=0xccc0fff0ccc0fff0
def y3u:=0x33f300f033f300f0
def y3v:=0xffcfccccffcfcccc
def y3w:=0xffff00f000f000f0
def y3x:=0xffff0f000f000f00
def y3y:=0xff000f000f000f00
def y3z:=0xfafa0000fafa0000
def y3A:=0xccff0000ccff0000
def y3B:=0xa0f0a0f0a0f0a0f0
def y3C:=0xaaff0000aaff0000
def y3D:=0xf5f5f0f0f5f5f0f0
def y3E:=0xf0ff0000f0ff0000
def y3F:=0xffcc0000ffcc0000
def y3G:=0xbbbbaaaabbbbaaaa
def y3H:=0xff0f0000ff0f0000
def y3I:=0xffffff00ff00ff00
def y3J:=0xff00ff00ff00
def y3K:=0xf00ff000f00ff00
def y3L:=0xf000ff00f000ff00
def y3M:=0x7000700070007000
def y3N:=0x8f008f008f008f00
def y3O:=0x4c004c004c004c00
def y3P:=0xb300b300b300b300
def y3Q:=0x5c5c5c5c5c5c5c5c
def y3R:=0x40c040c040c040c0
def y3S:=0xf4fcf4fcf4fcf4fc
def y3T:=0xdcfcdcfcdcfcdcfc
def y3U:=0x54fc54fc54fc54fc
def y3V:=0xae0cae0cae0cae0c
def y3W:=0xba30ba30ba30ba30
def y3X:=0xa000a000a000a000
def y3Y:=0xc8c0c8c0c8c0c8c0
def y3Z:=0xfcfefcfefcfefcfe
def y40:=0xc040c040c040c04
def y41:=0xcae0cae0cae0cae
def y42:=0xf5ff0000f5ff0000
def y43:=0xf5000000f5000000
def y44:=0xa00ff000a00ff00
def y45:=0xf5f00000f5f00000
def y46:=0xafaa0000afaa0000
def y47:=0x5550505055505050
def y48:=0xafaaaaaaafaaaaaa
def y49:=0x7722772277227722
def y4a:=0x7744774477447744
def y4b:=0x7770777077707770
def y4c:=0x1110111011101110
def y4d:=0xbbb0bbb0bbb0bbb0
def y4e:=0x504050405040504
def y4f:=0xf3a2f3a2f3a2f3a2
def y4g:=0xf3f2f3f2f3f2f3f2
def y4h:=0xf5f4f5f4f5f4f5f4
def y4i:=0x888c888c888c888c
def y4j:=0x888a888a888a888a
def y4k:=0xfffafffafffafffa
def y4l:=0xff0aff0aff0aff0a
def y4m:=0x2200220022002200
def y4n:=0xeef0fe00eef0fe
def y4o:=0xcc44c040cc44c040
def y4p:=0x880c8c00880c8c
def y4q:=0x88a0a80088a0a8
def y4r:=0xaaeefafeaaeefafe
def y4s:=0x44505400445054
def y4t:=0xaa220a02aa220a02
def y4u:=0x7777707077777070
def y4v:=0x8888f8f88888f8f8
def y4w:=0xf010f010f010f010
def y4x:=0xccee00aaccee00aa
def y4y:=0x33bb00aa33bb00aa
def y4z:=0xffccaa88ffccaa88
def y4A:=0xff33aa22ff33aa22
def y4B:=0xccffcceeccffccee
def y4C:=0xf0fff0faf0fff0fa
def y4D:=0xffcc5544ffcc5544
def y4E:=0xccaaee00ccaaee
def y4F:=0xff33f030ff33f030
def y4G:=0xaa88aa00aa88aa00
def y4H:=0x5544550055445500
def y4I:=0xaa22aa00aa22aa00
def y4J:=0x5511550055115500
def y4K:=0xffff8888ffff8888
def y4L:=0xffff4444ffff4444
def y4M:=0xffaa0000ffaa
def y4N:=0xff55ff00ff55ff00
def y4O:=0xffff00ccffff00cc
def y4P:=0xff00ffccff00ffcc
def y4Q:=0x6622662266226622
def y4R:=0xa5a0a5a0a5a0a5a0
def y4S:=0xf8fcf8fcf8fcf8fc
def y4T:=0x80c080c080c080c
def y4U:=0xc4c0c4c0c4c0c4c0
def y4V:=0x5450545054505450
def y4W:=0xeaeeeaeeeaeeeaee
def y4X:=0x404040404040404
def y4Y:=0x4400440044004400
def y4Z:=0xa2a0a2a0a2a0a2a
def y50:=0x22a222a222a222a2
def y51:=0x3322330033223300
def y52:=0xf0a0f000f0a0f000
def y53:=0xaa20aa20aa20aa20
def y54:=0xcfcfcf00cfcfcf00
def y55:=0xffaaff88ffaaff88
def y56:=0xf0f05050f0f05050
def y57:=0xaaaa8888aaaa8888
def y58:=0xf0f0c0c0f0f0c0c0
def y59:=0xff00fff0ff00fff0
def y5a:=0xf0f0f000f0f0f000
def y5b:=0xee000000ee000000
def y5c:=0xf200f200f200f200
def y5d:=0xdd000000dd000000
def y5e:=0xbb00bb00bb00bb00
def y5f:=0xbbbb0000bbbb0000
def y5g:=0xcc88cc88cc88cc88
def y5h:=0xccc0ccc0ccc0ccc0
def y5i:=0xdc00dc00dc00dc
def y5j:=0xff20ff20ff20ff20
def y5k:=0xff50ff50ff50ff50
def y5l:=0xccccffccccccffcc
def y5m:=0xf000faaaf000faaa
def y5n:=0xa0a0aaaaa0a0aaaa
def y5o:=0xf070f070f070f070
def y5p:=0xaaee00ccaaee00cc
def y5q:=0xfcf00000fcf0000
def y5r:=0xff30fff0ff30fff0
def y5s:=0x88008800880088
def y5t:=0x4444cccc4444cccc
def y5u:=0xc000c000c000c0
def y5v:=0xf0fcf0fcf0fcf0fc
def y5w:=0x2222aaaa2222aaaa
def y5x:=0xc0ccccc0c0ccccc
def y5y:=0xffff323232323232
def y5z:=0xcf8a0000cf8a0000
def y5A:=0x302332203023322
def y5B:=0x3f2a0f0a3f2a0f0a
def y5C:=0xcf8acc88cf8acc88
def y5D:=0xfaaafaaafaaa
def y5E:=0xfff0aaa0aaa0aaa
def y5F:=0xf000faaafaaafaaa
def y5G:=0xffff0a0a0a0a0a0a
def y5H:=0xcdcdcdcd00000000
def y5I:=0xfafafafafafa
def y5J:=0x7373505073735050
def y5K:=0xffff505050505050
def y5L:=0x3020302030203020
def y5M:=0x3322000033220000
def y5N:=0xf0affaa0f0affaa
def y5O:=0xf0a0ffaaf0a0ffaa
def y5P:=0x7733550077335500
def y5Q:=0xf5f05500f5f05500
def y5R:=0x5f0f55005f0f5500
def y5S:=0x3131303031313030
def y5T:=0xf0cffcc0f0cffcc
def y5U:=0xf0c0ffccf0c0ffcc
def y5V:=0xf3f03300f3f03300
def y5W:=0x3f0f33003f0f3300
def y5X:=0xf333f000f333f000
def y5Y:=0x3f330f003f330f00
def y5Z:=0xfffff000f000f000
def y60:=0x3330000033300000
def y61:=0xfff0fff0fff0
def y62:=0xcfcc0000cfcc0000
def y63:=0x3033000030330000
def y64:=0xcfccffcccfccffcc
def y65:=0xcf00cc00cf00cc
def y66:=0xcfcfcccc00000000
def y67:=0xfcccffccfcccffcc
def y68:=0x3033303030333030
def y69:=0xff00fff0fff0fff0
def y6a:=0xf0f0f000f000f000
def y6b:=0xf0f0f000f000f00
def y6c:=0xf0f0fff0fff0fff0
def y6d:=0xf0f000f000f000f0
def y6e:=0xafaf0000afaf0000
def y6f:=0xddddccccddddcccc
def y6g:=0xa0a0f0f0a0a0f0f0
def y6h:=0xfcfc0000fcfc0000
def y6i:=0x303000003030000
def y6j:=0x3000300030003000
def y6k:=0x3030000030300000
def y6l:=0xf0000000f0000000
def y6m:=0xfff00000fff0000
def y6n:=0xfafaaaaafafaaaaa
def y6o:=0xafafaaaaafafaaaa
def y6p:=0xff0fff00ff0fff00
def y6q:=0xccffccccccffcccc
def y6r:=0xf0fff0f0f0fff0f0
def s0_T:=0x9a9a9a9a9a9a9a9a
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,8,16,128]
def s0_QM:List Nat:=[1,4,32,64]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,1,2,3,4]]
def s0_d_1:List (List Nat):=[[y7,y1]]
set_option maxHeartbeats 0 in
theorem s0_l_1:LN true s0_T 1 s0_d_1:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1:=t16 s0_d_1
theorem s0_n_1:1=s0_d_1.length:=rfl
def s0_d_2:List (List Nat):=[[y1,yq,y2],[y1,y0,ya],[y7,y1,y0],[y7,y1,y2],[y7,y1]]
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=1) (nx:=s0_x_1) (dH s0_P 2 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:5=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=5) (nx:=s0_x_2) (dH s0_P 5 5 [4660]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=lSr s0_B s0_l_3 (by decide +kernel)

def s1_T:=0xacacacacacacacac
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[4,8,32,128]
def s1_QM:List Nat:=[1,2,16,64]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[]
def s1_d_2:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 3:=lSr s1_B s1_l_2 (by decide +kernel)

def s2_T:=0x1a1a1a1a1a1a1a1a
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,8,16]
def s2_QM:List Nat:=[1,4,32,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0,1,2,3]]
def s2_d_1:List (List Nat):=[[y1,y2e],[y2f,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_1:LN true s2_T 1 s2_d_1:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1:=t16 s2_d_1
theorem s2_n_1:2=s2_d_1.length:=rfl
def s2_d_2:List (List Nat):=[[y1,yk,y2],[yv,y1,y2],[y1,yq,y2],[y7,y1,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=2) (nx:=s2_x_1) (dH s2_P 2 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2:=t16 s2_d_2
theorem s2_n_2:4=s2_d_2.length:=rfl
def s2_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=4) (nx:=s2_x_2) (dH s2_P 4 4 [291]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x1e1e1e1e1e1e1e1e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,16]
def s3_QM:List Nat:=[1,32,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0,1,2,3,4]]
def s3_d_1:List (List Nat):=[[yk,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_1:LN true s3_T 1 s3_d_1:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1:=t16 s3_d_1
theorem s3_n_1:1=s3_d_1.length:=rfl
def s3_d_2:List (List Nat):=[[y1,yk,y2],[y0,yk,y2],[yk,y2],[yg,y0,y2],[yv,y1,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=1) (nx:=s3_x_1) (dH s3_P 2 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2:=t16 s3_d_2
theorem s3_n_2:5=s3_d_2.length:=rfl
def s3_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=5) (nx:=s3_x_2) (dH s3_P 5 5 [4660]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0x9e9e9e9e9e9e9e9e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2,3,4,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,16,128]
def s4_QM:List Nat:=[1,32,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s4_d_1:List (List Nat):=[[y02,yk],[yH,y1h],[y7,y0j]]
set_option maxHeartbeats 0 in
theorem s4_l_1:LN true s4_T 1 s4_d_1:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1:=t16 s4_d_1
theorem s4_n_1:3=s4_d_1.length:=rfl
def s4_d_2:List (List Nat):=[[y1,y0,yO],[y02,y1,y0],[y9,yk,y2],[y1,y1h,y2],[y1,yW,y2],[yc,yH,y0],[y0j,y0,y2],[y0b,y0,y2],[yf,y7,y1]]
set_option maxHeartbeats 0 in
theorem s4_l_2:LN true s4_T 2 s4_d_2:=lSF (nl:=3) (nx:=s4_x_1) (dH s4_P 6 6 [1122816]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2:=t16 s4_d_2
theorem s4_n_2:9=s4_d_2.length:=rfl
def s4_d_3:List (List Nat):=[[y9,y1,y0,y2],[y1,y0,yk,y2],[yg,y1,y0,y2],[yv,y1,y0,y2],[yj,y1,y0,y2],[y1,y0,y2,yn],[yc,y1,y0,y2],[yH,y1,y0,y2],[y1,yq,y0,y2],[y1,y0,y2,ya],[yf,y1,y0,y2],[y7,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=9) (nx:=s4_x_2) (dH s4_P 12 12 [19792655513668]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3:=t16 s4_d_3
theorem s4_n_3:12=s4_d_3.length:=rfl
def s4_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_4:LN true s4_T 4 s4_d_4:=lSF (nl:=12) (nx:=s4_x_3) (dH s4_P 12 13 [317029647424176]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 5:=lSr s4_B s4_l_4 (by decide +kernel)

def s5_T:=0xbcbcbcbcbcbcbcbc
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[4,8,16,32,128]
def s5_QM:List Nat:=[1,2,64]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0,1,2,3]]
def s5_d_1:List (List Nat):=[[y02,y0],[y03,y2]]
set_option maxHeartbeats 0 in
theorem s5_l_1:LN true s5_T 1 s5_d_1:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1:=t16 s5_d_1
theorem s5_n_1:2=s5_d_1.length:=rfl
def s5_d_2:List (List Nat):=[[y9,y0,y2],[yv,y0,y2],[yj,y0,y2],[yH,y0,y2]]
set_option maxHeartbeats 0 in
theorem s5_l_2:LN true s5_T 2 s5_d_2:=lSF (nl:=2) (nx:=s5_x_1) (dH s5_P 2 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2:=t16 s5_d_2
theorem s5_n_2:4=s5_d_2.length:=rfl
def s5_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=4) (nx:=s5_x_2) (dH s5_P 4 4 [291]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=lSr s5_B s5_l_3 (by decide +kernel)

def s6_T:=0x6e6e6e6e6e6e6e6e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,32,64]
def s6_QM:List Nat:=[1,16,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0,1,2,3]]
def s6_d_1:List (List Nat):=[[y1,yW],[y0b,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_1:LN true s6_T 1 s6_d_1:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1:=t16 s6_d_1
theorem s6_n_1:2=s6_d_1.length:=rfl
def s6_d_2:List (List Nat):=[[yj,y1,y0],[yc,y1,y0],[y1,yq,y0],[yf,y1,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=2) (nx:=s6_x_1) (dH s6_P 2 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2:=t16 s6_d_2
theorem s6_n_2:4=s6_d_2.length:=rfl
def s6_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=4) (nx:=s6_x_2) (dH s6_P 4 4 [291]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x83fc83fc83fc83fc
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(21845,4,[1,2,3],false),(43690,5,[1,2,3],false),(50115,4,[0,1,3],false),(65280,4,[1,2,0],true)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s7_B s4_B s4_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s7_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s7_B s6_B s6_L (by decide +kernel)) (zN))))
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[]),(0,[(3,0,1)]),(2,[(3,0,1)]),(1,[(0,0,1),(3,3,2),(1,0,1)]),(1,[(3,0,1)]),(3,[(0,2,0)]),(2,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(2,0,1)]),(3,[(0,2,1)]),(1,[(1,1,2)]),(3,[(3,2,0)]),(3,[(3,2,1)]),(1,[(0,0,1),(3,3,2)]),(1,[(0,0,1),(1,0,1)]),(2,[]),(0,[]),(3,[]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[2,3,4,5,6,7,8,9,15],[0,1,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[4,8,16,32,64,128,256,512,32768]
def s7_QM:List Nat:=[1,2,1024,2048,4096,8192,16384]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 26 26 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0,2,7,18,19,20,1,3,4,6,8,29,31,9,11,26],[27,28,30,12,32,35,57,78,21,33,34,36,37,40,44,45],[47,54,55,71,77,17,39,41,42,48,49,52,53,58,59,60],[62,68,85,43,46,51,61,63,64,65,66,14,70,15,73,74],[76,79,22,23,24,25,38,50,56,67,69,72,75,5,10,13],[16,80,81,82,83,84,86,87,88]]
def s7_d_2:List (List Nat):=[[y1D,y02,y3],[y2g,ya,y3],[ye,y0k,ya],[y1E,y03,y3],[y2h,ya,y3],[yw,y0I,ya],[y2i,yq,ya]]
set_option maxHeartbeats 0 in
theorem s7_l_2:LN true s7_T 2 s7_d_2:=lSF (nl:=0) (nx:=[]) (dH s7_P 2 3 [227]) s7_cfg (LN0 true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2:=t16 s7_d_2
theorem s7_n_2:7=s7_d_2.length:=rfl
def s7_d_3:List (List Nat):=[[y02,y2,ya,y3],[y3M,y0,y2,y3],[y3N,y0,y2,y3],[y02,yq,y0,y3],[y02,y0,yy,y3],[ye,y02,y0,y3],[y2g,y0,y2,y3],[y0k,y2,ya,y3],[yf,y0k,y2,y3],[y0k,yl,y0,y2],[ye,y0k,y0,y2],[y9,yq,ya,y3],[y2j,y2,ya,y3],[y9,yy,ya,y3],[ye,y9,ya,y3],[y9,y2,y0J,y3],[y1D,y9,y2,y3],[y1F,y0,y2,y3],[y03,y0,ya,y3],[y3O,y0,y2,y3],[y3P,y0,y2,y3],[y03,yq,y2,y3],[y03,yl,y2,y3],[yw,y03,y2,y3],[y2h,y0,y2,y3],[y0I,y0,ya,y3],[y7,y0I,y0,y3],[yw,y0I,y0,y2],[y0I,y0,yy,y2],[yj,yq,ya,y3],[y3Q,y0,ya,y3],[yj,yl,ya,y3],[yw,yj,ya,y3],[yj,y0,yS,y3],[y1E,yj,y0,y3],[y2k,y0,y2,y3],[y3R,y0,y2,y3],[y1i,y0,y3S,y3],[y1i,y1G,y0,y3],[y1G,y0,y2,y3],[y1G,y0,y3],[y1H,y3T,y2,y3],[y1H,y1I,y2,y3],[y1I,y0,y2,y3],[y1I,y2,y3],[yt,yq,ya,y3],[y3U,y0,y2,y3],[y3V,y0,y2,y3],[y3W,y0,y2,y3],[y2i,yq,y0,y2],[y1J,yq,ya,y3],[y1,y2l,ya,y3],[y2m,y1,ya,y3],[y0K,yq,ya,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=7) (nx:=s7_x_2) (dH s7_P 48 68 [0x61b40b5b5b60b60e1b61b4011b00b7b7b10b10e1b11b067076006767b98b900f120]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3:=t16 s7_d_3
theorem s7_n_3:54=s7_d_3.length:=rfl
def s7_d_4:List (List Nat):=[[y02,y0,y2,y3],[y0k,y0,y2,y3],[y9,yq,y0,y2,y3],[y9,y0,y2,ya,y3],[y9,y2,ya,y3],[yf,y9,y0,y2,y3],[yf,y9,y2,y3],[y7,y9,y0,y2,y3],[y9,yl,y0,y2,y3],[yw,y9,y0,y2,y3],[y9,y0,yy,y2,y3],[ye,y9,y0,y2,y3],[y03,y0,y2,y3],[y0I,y0,y2,y3],[yj,yq,y0,y2,y3],[yj,y0,y2,ya,y3],[yj,y0,ya,y3],[yf,yj,y0,y2,y3],[y7,yj,y0,y2,y3],[y7,yj,y0,y3],[yj,yl,y0,y2,y3],[yw,yj,y0,y2,y3],[yj,y0,yy,y2,y3],[ye,yj,y0,y2,y3],[y1i,y0,y2,y3],[y1H,y0,y2,y3],[yt,yq,y0,y2,y3],[yt,y0,y2,ya,y3],[yf,yt,y0,y2,y3],[y7,yt,y0,y2,y3],[y1J,yq,y0,y2,y3],[y1,y2l,y0,y2,y3],[y2m,y1,y0,y2,y3],[y1,yq,y0,ya,y3],[y1,yq,y2,ya,y3],[y1,yq,ya,y3],[y0K,y0,y2,ya,y3],[y1,yl,y2,ya,y3],[yw,y1,y2,ya,y3],[y1,y0,yy,ya,y3],[ye,y1,y0,ya,y3],[y1,y0,y2,y2n,y3],[y2o,y1,y0,y2,y3],[y1,y0,y2,y2p,y3],[yf,y1,yl,y2,y3],[yf,yw,y1,y2,y3],[y1,y0,yL,y2,y3],[y7,y1,y0,yy,y3],[ye,y7,y1,y0,y3],[y1j,yl,y0,y2,y3],[y1,y0,y2,yS,y3],[y1E,y1,y0,y2,y3],[yw,y1,yl,y0,y2],[yw,y0V,y0,y2,y3],[y1,y0,y2,y1k,y3],[y1,y0W,y0,y2,y3],[y3X,y0,yy,y2,y3],[y1,y0,y2,y0J,y3],[y1D,y1,y0,y2,y3],[ye,y1,y0,yy,y2],[ye,y0c,y0,y2,y3],[y1,y0,y0L,y2,y3],[y1,y0l,y0,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4:LN true s7_T 4 s7_d_4:=lSF (nl:=54) (nx:=s7_x_3) (dH s7_P 303 74 [0x1b491100b5b6b0b488b7b111b5b900bebfba22c001b06c109c1a0e1b40f0b0be6acbc2108aa6166a06e086bfb20701baf130b5b7cccdcbd80b1c0c2001c3b311,0xc4d9c5c388cecfc4f0c1100dad0b8d1c6b801c57c70b3c7a0e1c30f0d0da7abbd2b206108a91e07a07e087d00c4ced3d4bbdb0cfd1d201c6f1400d5dcdddedf1,0x1f00f00d5f0ed6f0ff010011f02f020d5c80e0f10c8f0306f04071c5b0f1167f0501c910f15bc0c1ca80c7ca80f0500caf06cac8ca88c9bc001f060bbc9032d2,0x2cb0c9032c2201100122660122771f00bad301102d4010101231f02c6cc01102cd01010123]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4:=t16 s7_d_4
theorem s7_n_4:63=s7_d_4.length:=rfl
def s7_d_5:List (List Nat):=[[y9,y0,y2,y3],[yj,y0,y2,y3],[yt,y0,y2,y3],[y1,yq,y0,y2,y3],[y1,y0,y2,ya,y3],[yf,y1,y0,y2,y3],[y7,y1,y0,y2,y3],[y1,yl,y0,y2,y3],[yw,y1,y0,y2,y3],[y1,y0,yy,y2,y3],[ye,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_5:LN true s7_T 5 s7_d_5:=lSF (nl:=63) (nx:=s7_x_4) (dH s7_P 316 117 [0x1e004404b404204b5b6b0b7b1b9bebf22bac022c104404f0b1e004b804cbc2cccdd8c3c4d9b8b8c5ceb8b8cf04404f0c04404da1e0d0d1c6c7522552250f0d41,0x1bd1b6bdc2bdd0bd3b339bb22d2d3d4db330b0b70b20cccd0b20d54101b21d1b2d3d4db3393dcddb33dedff0e22d60b31e03043bd3b2322f0f6b1b96b3d8b3c,0x6b33388f01c8091e03043b23bd322f10be97c3c479c793388f03f040f114101f071bff07d9f075522bbf053c9bc5dcf01522bc0f081e0f0604223f16d6f17bc5,0xbaf08c5f0855ddc8bc252c0f090f184101f091cef0955bbf19f1a3def0322d75522d70f0a1e0f1b043f1cd6f1d22d75c1f0acff0a55dff04d7252]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5:=t16 s7_d_5
theorem s7_n_5:11=s7_d_5.length:=rfl
def s7_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_6:LN true s7_T 6 s7_d_6:=lSF (nl:=11) (nx:=s7_x_5) (dH s7_P 22 36 [0x1b41e2b51e2b61e1b0b7b1b9be55bfba55c0]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 7:=lSr s7_B s7_l_6 (by decide +kernel)

def s8_T:=0x2c2c2c2c2c2c2c2c
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[4,8,32]
def s8_QM:List Nat:=[1,2,16,64,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,2,3]]
def s8_d_1:List (List Nat):=[[y0,y1l],[y0M,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_1:LN true s8_T 1 s8_d_1:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1:=t16 s8_d_1
theorem s8_n_1:2=s8_d_1.length:=rfl
def s8_d_2:List (List Nat):=[[y0,yk,y2],[yg,y0,y2],[yj,y0,y2],[yH,y0,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_2:LN true s8_T 2 s8_d_2:=lSF (nl:=2) (nx:=s8_x_1) (dH s8_P 2 2 [1]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2:=t16 s8_d_2
theorem s8_n_2:4=s8_d_2.length:=rfl
def s8_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=4) (nx:=s8_x_2) (dH s8_P 4 4 [291]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0x1818181818181818
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[8,16]
def s9_QM:List Nat:=[1,2,4,32,64,128]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s9_d_2:List (List Nat):=[[y9,yk,y2],[y1,y0,y04],[y1,y0,y0X],[y1,y0,y0z],[y1,y2e,y0],[y1,y0d,y2],[y03,y1,y2],[y1,y0N,y2],[y07,y1,y2],[yc,yH,y0],[y0,y2f,y2],[y1m,y0,y2],[y0K,y0,y2],[y0Y,y0,y2],[yf,y7,y1]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:15=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y9,y1,y0,y2],[y1,y0,yk,y2],[yg,y1,y0,y2],[yv,y1,y0,y2],[yj,y1,y0,y2],[y1,y0,y2,yn],[yc,y1,y0,y2],[yH,y1,y0,y2],[y1,yq,y0,y2],[y1,y0,y2,ya],[yf,y1,y0,y2],[y7,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=15) (nx:=s9_x_2) (dH s9_P 18 23 [0x2345678911ab0b2b3b1b1]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3:=t16 s9_d_3
theorem s9_n_3:12=s9_d_3.length:=rfl
def s9_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_4:LN true s9_T 4 s9_d_4:=lSF (nl:=12) (nx:=s9_x_3) (dH s9_P 12 13 [38780996754096]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 5:=lSr s9_B s9_l_4 (by decide +kernel)

def s10_T:=0x8282828282828282
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,128]
def s10_QM:List Nat:=[1,4,8,16,32,64]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0,1,2,3]]
def s10_d_1:List (List Nat):=[[yc,y9],[yg,yj]]
set_option maxHeartbeats 0 in
theorem s10_l_1:LN true s10_T 1 s10_d_1:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1:=t16 s10_d_1
theorem s10_n_1:2=s10_d_1.length:=rfl
def s10_d_2:List (List Nat):=[[y9,y1,y2],[yg,y1,y2],[yj,y1,y0],[yc,y1,y0]]
set_option maxHeartbeats 0 in
theorem s10_l_2:LN true s10_T 2 s10_d_2:=lSF (nl:=2) (nx:=s10_x_1) (dH s10_P 4 4 [272]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2:=t16 s10_d_2
theorem s10_n_2:4=s10_d_2.length:=rfl
def s10_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=4) (nx:=s10_x_2) (dH s10_P 4 4 [291]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x382038203820382
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(39321,5,[0,2,3],false),(255,4,[0,1,2],false),(42405,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mEq (src:=0) (dst:=1) s11_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s11_B s10_B s10_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s11_B s9_B s9_L (by decide +kernel)) (zN)))
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(0,0,1)]),(1,[]),(0,[(1,0,1)]),(2,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,7,8,9],[0,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,128,256,512]
def s11_QM:List Nat:=[1,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 5 5 4095 4 12 4096 68736258049 0xffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[2,0,4,5,6,7,1,3,8]]
def s11_d_3:List (List Nat):=[[y1,yq,ya,y3],[y1,y0,y2,y2q],[y1,y0,y2,yE]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3:=t16 s11_d_3
theorem s11_n_3:3=s11_d_3.length:=rfl
def s11_d_4:List (List Nat):=[[y1,yq,y0,y2,y3],[y1,y0,y2,ya,y3],[yf,y1,y0,y2,y3],[y7,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_4:LN true s11_T 4 s11_d_4:=lSF (nl:=3) (nx:=s11_x_3) (dH s11_P 10 10 [219416654160]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4:=t16 s11_d_4
theorem s11_n_4:4=s11_d_4.length:=rfl
def s11_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_5:LN true s11_T 5 s11_d_5:=lSF (nl:=4) (nx:=s11_x_4) (dH s11_P 12 16 [0x1e12e10e334580e5]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 6:=lSr s11_B s11_l_5 (by decide +kernel)

def s12_T:=0x6a6a6a6a6a6a6a6a
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[]
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zN
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,8,32,64]
def s12_QM:List Nat:=[1,4,16,128]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[0,1,2,3,4]]
def s12_d_1:List (List Nat):=[[y1,yq]]
set_option maxHeartbeats 0 in
theorem s12_l_1:LN true s12_T 1 s12_d_1:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1:=t16 s12_d_1
theorem s12_n_1:1=s12_d_1.length:=rfl
def s12_d_2:List (List Nat):=[[y1,yq,y0],[y1,yq,y2],[y1,yq],[yf,y1,y0],[y7,y1,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_2:LN true s12_T 2 s12_d_2:=lSF (nl:=1) (nx:=s12_x_1) (dH s12_P 2 2 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2:=t16 s12_d_2
theorem s12_n_2:5=s12_d_2.length:=rfl
def s12_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=lSF (nl:=5) (nx:=s12_x_2) (dH s12_P 5 5 [4660]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 4:=lSr s12_B s12_l_3 (by decide +kernel)

def s13_T:=0x8686868686868686
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[1,2,7],[0,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[2,4,128]
def s13_QM:List Nat:=[1,8,16,32,64]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,2,3,6,4,5,7,8,9,10,11]]
def s13_d_1:List (List Nat):=[[y0Z,y9],[yc,y2r],[yf,yp]]
set_option maxHeartbeats 0 in
theorem s13_l_1:LN true s13_T 1 s13_d_1:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1:=t16 s13_d_1
theorem s13_n_1:3=s13_d_1.length:=rfl
def s13_d_2:List (List Nat):=[[y9,yk,y2],[y1,y0,y1l],[y0Z,y1,y0],[yc,yH,y0],[y1,y0M,y2],[y2r,y1,y2],[yf,y7,y1],[yF,y0,y2],[yp,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_2:LN true s13_T 2 s13_d_2:=lSF (nl:=3) (nx:=s13_x_1) (dH s13_P 6 6 [4386]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2:=t16 s13_d_2
theorem s13_n_2:9=s13_d_2.length:=rfl
def s13_d_3:List (List Nat):=[[y9,y1,y0,y2],[y1,y0,yk,y2],[yg,y1,y0,y2],[yv,y1,y0,y2],[yj,y1,y0,y2],[y1,y0,y2,yn],[yc,y1,y0,y2],[yH,y1,y0,y2],[y1,yq,y0,y2],[y1,y0,y2,ya],[yf,y1,y0,y2],[y7,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=9) (nx:=s13_x_2) (dH s13_P 12 12 [78205110148]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3:=t16 s13_d_3
theorem s13_n_3:12=s13_d_3.length:=rfl
def s13_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=12) (nx:=s13_x_3) (dH s13_P 12 13 [20020528192176]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 5:=lSr s13_B s13_l_4 (by decide +kernel)

def s14_T:=0x868a868a868a868a
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(3855,4,[0,1,3],false),(52428,4,[0,2,3],false),(65280,5,[0,1,2],false),(43690,4,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=0) s14_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=2) s14_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s14_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=1) s14_B s8_B s8_L (by decide +kernel)) (zN))))
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(3,1,2)]),(2,[]),(3,[(0,2,0)]),(3,[(3,1,0)]),(0,[(2,1,2)]),(1,[(1,1,2)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(0,0,1)]),(3,[]),(1,[]),(2,[(2,0,2)]),(0,[]),(2,[(2,1,2)])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,3,7,9,10,15],[0,2,4,5,6,8,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,8,128,512,1024,32768]
def s14_QM:List Nat:=[1,4,16,32,64,256,2048,4096,8192,16384]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 17 17 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,1,2,3,13,15,17,18,21,29,19,20,25,4,11,12],[14,30,22,24,26,23,27,5,6,16,28,7,8,9,10,31],[32,33,34,35,36,37,38,39]]
def s14_d_2:List (List Nat):=[[yc,y05,y9]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=0) (nx:=[]) (dH s14_P 1 1 [0]) s14_cfg (LN0 true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:1=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[ye,y1,y0,yO],[yc,yf,y9,y3],[yc,y9,yl,y2],[yc,ye,y9,y0],[y05,y9,y1,y2],[y0q,y9,yl,y2],[y9,y1,y2,yS],[y1,yW,yl,y2],[yc,y05,y1,y0],[yc,ye,y0c,y0],[yc,y1,y0l,y0],[y2s,y1,y0,y2],[y05,y1,y0l,y2],[y05,y1,y0,yS]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=1) (nx:=s14_x_2) (dH s14_P 12 12 [6622940632576]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3:=t16 s14_d_3
theorem s14_n_3:14=s14_d_3.length:=rfl
def s14_d_4:List (List Nat):=[[y1,y0,y2,yO,y3],[y0e,y1,y0,y2,y3],[yc,y9,y0,y2,y3],[yf,y9,y1,y2,y3],[y9,y1,yl,y2],[ye,y9,y1,y0,y2],[y1,yW,y0,y2,y3],[yc,yf,y1,y0,y3],[yc,y1,yl,y0,y2],[yc,ye,y1,y0],[y0b,y1,y0,y2,y3],[y05,yf,y1,y0,y2],[y05,y1,y0,y2],[y1j,y1,yl,y0,y2],[y0q,y1,yl,y0,y2],[y1,yl,y0,y2,yS],[y1,y0,y2,yS],[y05,y1,yl,y0,y2],[y10,ye,y1,y0,y2],[ye,y0c,y1,y0,y2],[y05,ye,y1,y0,y2],[ye,y1,y0l,y0,y2],[y1,y0l,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=14) (nx:=s14_x_3) (dH s14_P 113 24 [0x607ab008071122003b73aba8860b01b811b171b8ab10220011b2b9b1bbb0b22bf2bcbd01091b60810b1010e0c021b7b60e0babd00bd0e1200b6c1b600c202b9c,0x31909101bcbb901e021e0bc1]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4:=t16 s14_d_4
theorem s14_n_4:23=s14_d_4.length:=rfl
def s14_d_5:List (List Nat):=[[y9,y1,y0,y2,y3],[yc,y1,y0,y2,y3],[yf,y1,y0,y2,y3],[y1,yl,y0,y2],[ye,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_5:LN true s14_T 5 s14_d_5:=lSF (nl:=23) (nx:=s14_x_4) (dH s14_P 135 53 [0x11330670b322b33113b4a4b04b38b3e0b700711ba33b522b5ab403305b8b1b5e05b5b9733bb0011bfbe92be22beb045b801104e055b63c4348114303b102e00c,0x5c6c790e01400c8b2b2c9ca911cbcc2e0b711b205b25b90011501]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5:=t16 s14_d_5
theorem s14_n_5:5=s14_d_5.length:=rfl
def s14_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s14_l_6:LN true s14_T 6 s14_d_6:=lSF (nl:=5) (nx:=s14_x_5) (dH s14_P 19 26 [0x6b44b45b47b42e154a42b02e68]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 7:=lSr s14_B s14_l_6 (by decide +kernel)

def s15_T:=0x88fa88fa88fa88fa
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s15_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[]
def s15_d_3:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0xbebebebebebebebe
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[]
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zN
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,4,8,16,32,128]
def s16_QM:List Nat:=[1,64]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 0 0 3 6 2 4 1365 4095 s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0,1,2,3]]
def s16_d_1:List (List Nat):=[[yH,yk],[yv,yn]]
set_option maxHeartbeats 0 in
theorem s16_l_1:LN true s16_T 1 s16_d_1:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1:=t16 s16_d_1
theorem s16_n_1:2=s16_d_1.length:=rfl
def s16_d_2:List (List Nat):=[[y1,yk,y2],[yv,y1,y2],[y1,y0,yn],[yH,y1,y0]]
set_option maxHeartbeats 0 in
theorem s16_l_2:LN true s16_T 2 s16_d_2:=lSF (nl:=2) (nx:=s16_x_1) (dH s16_P 4 4 [272]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2:=t16 s16_d_2
theorem s16_n_2:4=s16_d_2.length:=rfl
def s16_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=4) (nx:=s16_x_2) (dH s16_P 4 4 [291]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 4:=lSr s16_B s16_l_3 (by decide +kernel)

def s17_T:=0x878a878a878a878a
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(3855,4,[0,3,1],false),(52428,4,[0,2,3],false),(65280,4,[2,0,1],true),(43690,4,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=0) s17_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=2) s17_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s17_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=1) s17_B s8_B s8_L (by decide +kernel)) (zN))))
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,1,2)]),(2,[(0,1,2)]),(0,[(0,0,2)]),(3,[]),(1,[(1,1,2)]),(3,[(3,1,0)]),(2,[(2,1,2)]),(1,[]),(0,[(2,0,2)]),(2,[]),(3,[(0,2,0)]),(0,[(0,2,1)]),(3,[(1,1,0)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,3,7,8,9,10,15],[0,2,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[2,8,128,256,512,1024,32768]
def s17_QM:List Nat:=[1,4,16,32,64,2048,4096,8192,16384]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 14 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[0,2,1,4,3,8,10,6,5,15,16,7,20,21,17,18],[19,22,27,29,14,23,25,28,35,43,24,26,30,31,32,33],[37,38,41,47,9,34,36,39,40,42,44,45,11,46,12,13],[48,49,50,51,52,53]]
def s17_d_3:List (List Nat):=[[ye,y1,y0,yO],[yc,ye,y9,y0],[y9,y0b,y2,y3],[y0q,y9,y2,y3],[yc,y9,yO,y3],[ye,y9,y1,yO],[yc,ye,y9,y3],[yc,ye,y9],[y9,y0c,y2,y3],[ye,y9,y0c,y2],[y1,y2t,y2],[yc,ye,y0c,y0],[y1,y3Y,y2,y3],[ye,y1,y0,y0A],[y2s,y1,y0,y2],[ye,y1,y0,yS]]
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 10 11 [142302323218]) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3:=t16 s17_d_3
theorem s17_n_3:16=s17_d_3.length:=rfl
def s17_d_4:List (List Nat):=[[y1,y0,y2,yO,y3],[y0e,y1,y0,y2,y3],[y1j,y1,y0,y2,y3],[y0k,y1,y0,y2,y3],[yc,y9,y0,y2,y3],[yf,y9,y1,y2,y3],[y9,y1,yl,y2,y3],[y9,y1,y0,y2,yx],[ye,y9,y1,y0,y2],[y9,y1,y2,yO,y3],[y0e,y9,y1,y2,y3],[y1j,y9,y1,y2,y3],[y0k,y9,y1,y2,y3],[yc,y9,y2,y3],[y9,y1,y2,yx],[ye,y9,y1,y2,y3],[ye,y9,y1,y2],[yg,y1,y2,yx],[ye,yg,y1,y2,y3],[ye,yg,y1,y2],[y1,yW,y0,y2,y3],[y10,y1,y0,y2,y3],[y1,y0,y2,y1K,y3],[yc,ye,y1,y0,y3],[yc,ye,y1,y0],[y1i,y1,y0,y2,y3],[y1,y0,y2,y0A,y3],[ye,yt,y1,y0,y2],[y0b,y1,y0,y2,y3],[y05,y1,y0,y2,y3],[y1,y0,y2,y2p,y3],[y0q,y1,y0,y2,y3],[y1,y0,y2,yS,y3],[ye,y1,yl,y0,y2],[y0c,y1,y0,y2,y3],[y1,y0l,y0,y2,y3],[y10,ye,y1,y0,y2],[ye,y0c,y1,y0,y2],[y05,ye,y1,y0,y2],[ye,y1,y0l,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=16) (nx:=s17_x_3) (dH s17_P 139 50 [0x4b9210290a013b318b902922b442b5a4b31e1423411b44e1b1b288114411413b6b11e07ba1122b54e074b2818e0b0bf2b0b022b0824227711b17100227bb79b2,0x77c02b7003b721bca22b31b800b8020b620b7701babbb82202]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4:=t16 s17_d_4
theorem s17_n_4:40=s17_d_4.length:=rfl
def s17_d_5:List (List Nat):=[[y9,y1,y0,y2,y3],[y9,y1,y2,y3],[yg,y1,y2,y3],[yc,y1,y0,y2,y3],[yt,y1,y0,y2,y3],[yf,y1,y0,y2,y3],[y1,yl,y0,y2,y3],[y1,y0,y2,yx],[ye,y1,y0,y2,y3],[ye,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s17_l_5:LN true s17_T 5 s17_d_5:=lSF (nl:=40) (nx:=s17_x_4) (dH s17_P 240 61 [0x22330b990a11b33232533b41145b54b1115b2b63534babf4bb11c043e0b7431e1341bc1b8c135325252b052553e5c9b0c2b0c3c400922ca30bd11cb3b4b73303,0xe2c5c611a22cc0cdbd03e21136c7933ce0020be11cfb55020e1a3d03b156d1110d2be022d3521126c8b2bc88c2d40e161160e1661186006bd33d5be22d610e0,0xb8c30c5c776720c8262001600d777d8d922da060b6c122c470e1c60e020e0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5:=t16 s17_d_5
theorem s17_n_5:10=s17_d_5.length:=rfl
def s17_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_6:LN true s17_T 6 s17_d_6:=lSF (nl:=10) (nx:=s17_x_5) (dH s17_P 28 36 [0xb9935a303b30b436305b50b156506b20b6ba]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 7:=lSr s17_B s17_l_6 (by decide +kernel)

def s18_T:=0x2e2e2e2e2e2e2e2e
def s18_R:List Nat:=[0,1,2]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[]
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zN
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,4,8,32]
def s18_QM:List Nat:=[1,16,64,128]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[]
def s18_d_2:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_2:LN true s18_T 2 s18_d_2:=lSF (nl:=0) (nx:=[]) (dH s18_P 0 0 []) s18_cfg (LN0 true s18_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 3:=lSr s18_B s18_l_2 (by decide +kernel)

def s19_T:=0x9898989898989898
def s19_R:List Nat:=[0,1,2]
def s19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[]
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zN
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[8,16,128]
def s19_QM:List Nat:=[1,2,4,32,64]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 0 0 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0,1,2,3]]
def s19_d_1:List (List Nat):=[[y07,y1],[y0Y,y0]]
set_option maxHeartbeats 0 in
theorem s19_l_1:LN true s19_T 1 s19_d_1:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1:=t16 s19_d_1
theorem s19_n_1:2=s19_d_1.length:=rfl
def s19_d_2:List (List Nat):=[[y1,y0,yn],[yH,y1,y0],[y1,y0,ya],[y7,y1,y0]]
set_option maxHeartbeats 0 in
theorem s19_l_2:LN true s19_T 2 s19_d_2:=lSF (nl:=2) (nx:=s19_x_1) (dH s19_P 2 2 [1]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2:=t16 s19_d_2
theorem s19_n_2:4=s19_d_2.length:=rfl
def s19_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=4) (nx:=s19_x_2) (dH s19_P 4 4 [291]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 4:=lSr s19_B s19_l_3 (by decide +kernel)

def s20_T:=0x99b099b099b099b0
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(13107,3,[2,3,0],false),(61680,4,[3,1,0],true),(3855,4,[3,0,1],false),(43605,4,[0,1,2],false),(43690,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=0) s20_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=4) s20_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s20_B s10_B s10_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s20_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=1) s20_B s1_B s1_L (by decide +kernel)) (zN)))))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(0,2,0)]),(3,[]),(4,[]),(1,[(1,1,0)]),(1,[(3,1,0)])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[16,32,128,256,2048,4096,32768]
def s20_QM:List Nat:=[1,2,4,8,64,512,1024,8192,16384]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 8 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[1,0,2,4,5,3,6,7,8,9,10,11]]
def s20_d_4:List (List Nat):=[[yg,y1,y0,y2,y3],[yt,y1,y0,y2,y3],[y1,y0,y2,y3,yi],[yw,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=lSF (nl:=0) (nx:=[]) (dH s20_P 10 10 [69343666215]) s20_cfg (LN0 true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4:=t16 s20_d_4
theorem s20_n_4:4=s20_d_4.length:=rfl
def s20_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=lSF (nl:=4) (nx:=s20_x_4) (dH s20_P 22 25 [0x14810e1943310101a1b00e120]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 6:=lSr s20_B s20_l_5 (by decide +kernel)

def s21_T:=0x2828282828282828
def s21_R:List Nat:=[0,1,2]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[]
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zN
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[8,32]
def s21_QM:List Nat:=[1,2,4,16,64,128]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 0 0 63 2 6 64 65 4095 s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[0,1,2,3]]
def s21_d_1:List (List Nat):=[[y9,yj],[yc,yg]]
set_option maxHeartbeats 0 in
theorem s21_l_1:LN true s21_T 1 s21_d_1:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1:=t16 s21_d_1
theorem s21_n_1:2=s21_d_1.length:=rfl
def s21_d_2:List (List Nat):=[[y9,y1,y2],[yg,y1,y2],[yj,y1,y0],[yc,y1,y0]]
set_option maxHeartbeats 0 in
theorem s21_l_2:LN true s21_T 2 s21_d_2:=lSF (nl:=2) (nx:=s21_x_1) (dH s21_P 4 4 [257]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2:=t16 s21_d_2
theorem s21_n_2:4=s21_d_2.length:=rfl
def s21_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=lSF (nl:=4) (nx:=s21_x_2) (dH s21_P 4 4 [291]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 4:=lSr s21_B s21_l_3 (by decide +kernel)

def s22_T:=0xae00ae00ae00ae0
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=2) s22_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s22_B s21_B s21_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s22_B s8_B s8_L (by decide +kernel)) (zN)))
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[32,64,128,512,2048]
def s22_QM:List Nat:=[1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s22_d_3:List (List Nat):=[[y2u,y1,y0,y2],[y2v,y0,y2,y3],[y1n,y0,y2,y3],[yr,ye,y1,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=0) (nx:=[]) (dH s22_P 0 0 []) s22_cfg (LN0 true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3:=t16 s22_d_3
theorem s22_n_3:4=s22_d_3.length:=rfl
def s22_d_4:List (List Nat):=[[yj,y1,y0,y2,y3],[y1,y0,y2,yn,y3],[yc,y1,y0,y2,y3],[yH,y1,y0,y2,y3],[yt,y1,y0,y2,y3],[y1,y0,y2,y3,yb],[y1,y0,yy,y2,y3],[y1,y0,y2,y3,yx],[yr,y1,y0,y2,y3],[ye,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=4) (nx:=s22_x_3) (dH s22_P 34 36 [0x1781024019a1001b0b10125012610103013]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4:=t16 s22_d_4
theorem s22_n_4:10=s22_d_4.length:=rfl
def s22_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=lSF (nl:=10) (nx:=s22_x_4) (dH s22_P 21 29 [0xe214563b2b322010e510b4b5b6b7]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 6:=lSr s22_B s22_l_5 (by decide +kernel)

def s23_T:=0x606060606060606
def s23_R:List Nat:=[0,1,2]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[]
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zN
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,4]
def s23_QM:List Nat:=[1,8,16,32,64,128]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 0 0 63 2 6 64 65 4095 s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,2,3]]
def s23_d_1:List (List Nat):=[[yn,ya],[yc,yf]]
set_option maxHeartbeats 0 in
theorem s23_l_1:LN true s23_T 1 s23_d_1:=lSF (nl:=0) (nx:=[]) (dH s23_P 0 0 []) s23_cfg (LN0 true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1:=t16 s23_d_1
theorem s23_n_1:2=s23_d_1.length:=rfl
def s23_d_2:List (List Nat):=[[y0,y2,yn],[yc,y0,y2],[y1,y2,ya],[yf,y1,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_2:LN true s23_T 2 s23_d_2:=lSF (nl:=2) (nx:=s23_x_1) (dH s23_P 4 4 [257]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2:=t16 s23_d_2
theorem s23_n_2:4=s23_d_2.length:=rfl
def s23_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=4) (nx:=s23_x_2) (dH s23_P 4 4 [291]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 4:=lSr s23_B s23_l_3 (by decide +kernel)

def s24_T:=0x8e8e8e8e8e8e8e8e
def s24_R:List Nat:=[0,1,2]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[]
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zN
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[2,4,8,128]
def s24_QM:List Nat:=[1,16,32,64]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 0 0 15 4 4 16 4369 65535 s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[]
def s24_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=lSF (nl:=0) (nx:=[]) (dH s24_P 0 0 []) s24_cfg (LN0 true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 4:=lSr s24_B s24_l_3 (by decide +kernel)

def s25_T:=0x83ec83ec83ec83ec
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[(43690,5,[1,2,3],false),(50115,4,[0,1,3],false),(13107,4,[0,3,2],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(65280,4,[1,2,0],true)]
set_option maxHeartbeats 0 in
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zC (mS (w:=1) s25_B s4_B s4_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s25_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s25_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s25_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s25_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=8) s25_B s6_B s6_L (by decide +kernel)) (zN))))))
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(2,[(0,0,2)]),(3,[]),(4,[]),(3,[(0,1,2)]),(2,[(3,1,0)]),(5,[(0,2,1)]),(1,[]),(0,[(3,0,1)]),(0,[(3,0,2)]),(2,[]),(5,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[2,3,5,6,7,8,9,15],[0,1,4,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[4,8,32,64,128,256,512,32768]
def s25_QM:List Nat:=[1,2,16,1024,2048,4096,8192,16384]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 14 14 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[5,0,3,4,8,1,14,16,15,12,6,9,2,17,18,11],[13,7,10,19,20,21]]
def s25_d_3:List (List Nat):=[[yj,y0,yL,y3],[y2k,y0,y2,y3],[yj,y0,y0J,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=0) (nx:=[]) (dH s25_P 1 1 [1]) s25_cfg (LN0 true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3:=t16 s25_d_3
theorem s25_n_3:3=s25_d_3.length:=rfl
def s25_d_4:List (List Nat):=[[y7,yj,y0,y3],[yw,yj,y0,y2,y3],[yj,y0,yy,y3],[y1,y0,yL,y2,y3],[y7,y1,y0,yy,y3],[yw,y0V,y0,y2,y3],[y1,y0W,y0,y2,y3],[y1,y0,y2,y0J,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_4:LN true s25_T 4 s25_d_4:=lSF (nl:=3) (nx:=s25_x_3) (dH s25_P 28 30 [0x115b156528350211aa7500621b6317]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4:=t16 s25_d_4
theorem s25_n_4:8=s25_d_4.length:=rfl
def s25_d_5:List (List Nat):=[[yj,y0,y2,y3],[y7,y1,y0,y2,y3],[yw,y1,y0,y2,y3],[y1,y0,yy,y2,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_5:LN true s25_T 5 s25_d_5:=lSF (nl:=8) (nx:=s25_x_4) (dH s25_P 87 105 [0x23321e03e12002062428070e131130b122b044b2b706002055b303b41e0b83344b000b9228b4242493131a07002ba2b00b340e240]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5:=t16 s25_d_5
theorem s25_n_5:4=s25_d_5.length:=rfl
def s25_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_6:LN true s25_T 6 s25_d_6:=lSF (nl:=4) (nx:=s25_x_5) (dH s25_P 17 22 [0x1e261e590089b597b20b50]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=lSr s25_B s25_l_6 (by decide +kernel)

def s26_T:=0x9ac09ac09ac09ac
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(21845,4,[1,3,2],false),(65280,4,[2,0,1],true),(3855,4,[1,0,3],false),(13107,5,[0,2,3],false),(255,3,[0,1,2],false),(52428,4,[2,3,0],true),(43690,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=0) s26_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=8) s26_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s26_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s26_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s26_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=2) s26_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=1) s26_B s18_B s18_L (by decide +kernel)) (zN)))))))
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,2),(1,0,2)]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(1,0,2)]),(1,[(1,1,0)]),(3,[]),(3,[(1,0,1)]),(4,[]),(3,[(3,0,2)]),(0,[]),(2,[(3,1,2)]),(5,[]),(1,[(1,2,0)]),(6,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[2,3,5,7,8,11],[0,1,4,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[4,8,32,128,256,2048]
def s26_QM:List Nat:=[1,2,16,64,512,1024,4096,8192,16384,32768]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[3,1,6,2,8,12,4,15,10,16,5,7,9,0,11,13],[14,17,18]]
def s26_d_3:List (List Nat):=[[y1,yN,ya,y3]]
set_option maxHeartbeats 0 in
theorem s26_l_3:LN true s26_T 3 s26_d_3:=lSF (nl:=0) (nx:=[]) (dH s26_P 1 2 [178]) s26_cfg (LN0 true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3:=t16 s26_d_3
theorem s26_n_3:1=s26_d_3.length:=rfl
def s26_d_4:List (List Nat):=[[y1,y0,y2,yN,y3],[yh,y1,y2,ya,y3]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=1) (nx:=s26_x_3) (dH s26_P 7 7 [20395782]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:2=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y1,y0,y2,yn,y3],[yh,y1,y0,y2,y3],[y1,y2,ya,y3],[ye,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=2) (nx:=s26_x_4) (dH s26_P 75 89 [0x3030e0aa002b02b0334114112b1420740318b331e19b1410e165656b4690020e15e13b54325421101410e01e0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=t16 s26_d_5
theorem s26_n_5:4=s26_d_5.length:=rfl
def s26_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s26_l_6:LN true s26_T 6 s26_d_6:=lSF (nl:=4) (nx:=s26_x_5) (dH s26_P 24 27 [0x2e10780811902b62202112011b7]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 7:=lSr s26_B s26_l_6 (by decide +kernel)

def s27_T:=0x9a409a409a409a4
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(52428,5,[2,3,0],true),(21845,4,[1,3,2],false),(255,4,[0,2,1],false),(3855,5,[1,3,0],false),(43690,4,[1,2,3],false),(13107,5,[0,2,3],false),(65280,4,[2,0,1],true)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=2) s27_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s27_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s27_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s27_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=1) s27_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s27_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=8) s27_B s16_B s16_L (by decide +kernel)) (zN)))))))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,2,1),(3,2,1),(1,4,0)]),(1,[(1,1,2),(1,0,2)]),(2,[(1,2,1),(3,0,3)]),(3,[(2,2,1),(3,2,1),(3,3,0)]),(0,[]),(2,[(2,2,1)]),(1,[(2,0,2),(3,2,1)]),(1,[(2,0,2)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(3,[(2,2,1),(3,2,1)]),(2,[(1,2,1)]),(0,[(2,2,1),(3,2,1)]),(3,[(2,2,1),(3,3,0)]),(3,[(2,2,1),(1,3,0)]),(0,[(3,2,1),(1,3,0)]),(1,[]),(3,[(0,2,1)]),(3,[(1,2,1)]),(3,[(2,2,1)]),(4,[]),(2,[]),(5,[(0,0,2),(1,3,1)]),(0,[(0,2,1)]),(5,[(0,0,2)]),(3,[(3,2,1)]),(5,[(1,0,2)]),(0,[(1,2,1)]),(4,[(2,0,1)]),(5,[(1,0,2),(3,1,3)]),(6,[]),(5,[(2,0,2),(3,0,2)]),(0,[(2,2,1)]),(5,[(2,0,2)]),(0,[(3,2,1)]),(5,[(3,0,2)]),(3,[]),(5,[(1,0,1)]),(0,[(1,2,0)]),(5,[(2,0,1)]),(0,[(2,2,0)]),(5,[]),(5,[(1,1,2)]),(0,[(1,0,1)]),(5,[(3,1,2)]),(0,[(3,0,1)])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[2,5,7,8,11],[0,1,3,4,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[4,32,128,256,2048]
def s27_QM:List Nat:=[1,2,8,16,64,512,1024,4096,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 46 46 2047 5 11 2048 17600780175361 0x7fffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[16,5,20,7,17,4,21,8,36,18,10,30,19,11,24,9],[22,46,41,47,25,34,12,15,26,27,51,52,0,2,23,50],[49,32,53,55,1,13,14,48,54,6,33,35,37,38,39,40],[56,57,58,59,61,62,42,43,44,45,3,28,29,31,60]]
def s27_d_2:List (List Nat):=[[yN,y1L]]
set_option maxHeartbeats 0 in
theorem s27_l_2:LN true s27_T 2 s27_d_2:=lSF (nl:=0) (nx:=[]) (dH s27_P 0 0 []) s27_cfg (LN0 true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2:=t16 s27_d_2
theorem s27_n_2:1=s27_d_2.length:=rfl
def s27_d_3:List (List Nat):=[[ym,yN,ya],[yh,y2,y1L]]
set_option maxHeartbeats 0 in
theorem s27_l_3:LN true s27_T 3 s27_d_3:=lSF (nl:=1) (nx:=s27_x_2) (dH s27_P 10 20 [0xc1c1c9c1b6c2dfb6c2c2]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3:=t16 s27_d_3
theorem s27_n_3:2=s27_d_3.length:=rfl
def s27_d_4:List (List Nat):=[[yf,y1,y0A,y3],[yf,yM,y1,y3],[y1,y2,y1M,y3Z,y3],[y40,y1,y2,y1M,y3],[ym,y0,y2,yN],[ym,yh,y2,ya],[ym,yf,yh,y2],[y1,y2,y1L,y3],[y41,y1,y2,y3],[y1,yN,ya,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=2) (nx:=s27_x_3) (dH s27_P 69 105 [0x551155cece3375b4e3c1ab6ac1117b27e0bbb8b2ab6aa1bb3e01bb7a1ca7c277c2b873caca55cb3cbcbbcbcc9b2c9b2b6b2bcb2bc]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:10=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[ym,y0,y2,yn,y3],[yc,y0,y2,y3,yb],[y1,y0,y2,y0A,y3],[yt,y1,y2,ya,y3],[yf,yt,y1,y2,y3],[yt,y1,y0,y2,yx],[y1,y2,ya,y3,yb],[yf,y1,y2,y3,yb],[yM,y1,y0,y2,y3],[y1,y0,y2,y1M,y3],[ym,yh,y0,y2],[ym,y1,y2,ya,y3],[ym,yf,y1,y2,y3],[ym,ye,y1,y0,y2],[y1,y0,y2,yN,y3],[yh,y1,y2,ya,y3],[yf,yh,y1,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=10) (nx:=s27_x_4) (dH s27_P 360 108 [0xaa0409b1b133b1b11221209110299aa3e203a6044b54b6b55b551e24a17e047a755c37b27c37b2771c34b21b3b51c3713114b611a41131e041b4e0ab4b9b4b,0x44411997b27b2e09bda9a9bee05be577bd9b5bdb5bd993131e0a949a9f00b83e0913b555b5291031292299f019b8b093e001ab1b1b55cc5b5c5b3533b0b119b1,0x10023bb0300303a1bb1212c412aabbbff02c0a7e0b17a775e07c6c779b17e1b2bf3c6b1b133cfcd33b5b3113b13a39c67b131331c0b1b1b0911b0b0aa121226b,0x4b1e1223932b42b46c4bcb9c8b9bcb55b551e24a1b29ab2b9c8b2b2a4b255ba77baba7b27b2bf1bab2ba1d0b51bab2191b91a1e131c0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5:=t16 s27_d_5
theorem s27_n_5:17=s27_d_5.length:=rfl
def s27_d_6:List (List Nat):=[[y1,y0,y2,yn,y3],[yc,y1,y0,y2,y3],[yt,y1,y0,y2,y3],[y1,y0,y2,y3,yb],[ym,y1,y0,y2,y3],[yh,y1,y0,y2,y3],[y1,y2,ya,y3],[yf,y1,y2,y3],[y1,y0,y2,y3,yx],[ye,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=17) (nx:=s27_x_5) (dH s27_P 436 48 [0x202004004e20220b6248e142b3252e05d1d2d1d20e04848262e0b0223003005350b3002300b03006303030e2430b830048e14d3d4d3d448483001005150b310,0xcc100410230303030e0630104c3c5b3c44166116bf41602020220b89006002e29bec0bdc796bebd62b3252e059b0969422942cd0e030030e0553500b3b7300c,0x83004002303030b630030e26d5b1c6d6cfd7b16b0b06b1b0b0b16d82e01225152b3142f03122410e020202021022006d5b9bad9d0dab91661166148845e1c5c0,0xd6d958548485e1b3b7b3b75e0b3b7b3b74884c4c7d7da4848dbdcdcdb48846bfb0e06b00b02b00b0248e146b0b06b0b3b05b0b3b05446446e24e010621260166,0x5156b366b0144dddededd488416e0d8148e1416611466446]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6:=t16 s27_d_6
theorem s27_n_6:10=s27_d_6.length:=rfl
def s27_d_7:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_7:LN true s27_T 7 s27_d_7:=lSF (nl:=10) (nx:=s27_x_6) (dH s27_P 26 41 [0xb755b78b6b88ccc5c4bf85c0b7c75b75b758cd8c8]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 8:=lSr s27_B s27_l_7 (by decide +kernel)

def s28_T:=0x9a4aca409a4aca4
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,3,11),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(84215045,4,[1,3,4],false),(855651072,5,[0,2,4],false),(255,4,[0,2,1],false),(1426085120,4,[1,4,2],false),(252645135,7,[1,3,0,4],false),(4278190080,4,[2,0,1],true),(2290649224,4,[2,3,4],false),(252641280,5,[1,3,0],false),(3422604288,4,[2,4,0],true),(52428,4,[2,3,0],true),(1431633920,4,[1,3,2],false),(3435973836,7,[4,2,3,0],true),(4278255360,7,[0,1,2,4],false),(4294901760,8,[0,1,2,3],false),(251662080,4,[1,0,4],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=0) s28_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=8) s28_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s28_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=8) s28_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s28_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=24) s28_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=3) s28_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=16) s28_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=10) s28_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=2) s28_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=16) s28_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=2) s28_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=8) s28_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=16) s28_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=8) s28_B s0_B s0_L (by decide +kernel)) (zN)))))))))))))))
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1),(0,1,3),(1,2,5)]),(1,[(2,0,1),(1,3,2)]),(5,[]),(5,[(1,1,0)]),(5,[(1,2,0)]),(1,[(1,0,2)]),(6,[(0,1,2)]),(5,[(2,2,0)]),(1,[(0,0,2),(1,3,1)]),(2,[(2,2,1)]),(1,[(1,0,2),(3,1,3)]),(7,[(0,0,1)]),(8,[]),(1,[(2,0,2)]),(9,[]),(0,[]),(4,[(0,0,1),(0,1,3)]),(1,[(1,0,1)]),(4,[(0,1,3),(1,2,4)]),(7,[]),(10,[]),(4,[(0,1,3),(3,2,4)]),(4,[(3,2,3),(3,4,1)]),(11,[(2,3,1),(0,2,0)]),(1,[(2,0,1)]),(5,[(2,1,0)]),(11,[(0,3,2),(1,4,1),(0,2,0)]),(11,[(0,3,2),(0,2,0)]),(12,[(3,0,3)]),(1,[(1,1,2)]),(1,[(0,0,2)]),(13,[(3,0,3),(2,1,2)]),(1,[(3,0,2)]),(13,[(0,0,3),(2,1,2)]),(4,[(1,1,2),(0,4,3)]),(11,[(3,1,2),(3,4,3),(0,2,0)]),(1,[(0,1,0)]),(11,[(3,1,2),(0,2,0),(1,1,5)]),(6,[]),(4,[(3,2,0)]),(13,[(3,0,1),(1,4,2)]),(4,[(1,0,2)]),(4,[(0,0,1)]),(13,[(1,0,2),(0,1,3)]),(4,[(3,2,1)]),(4,[(0,1,3)]),(12,[(1,0,2)]),(13,[(2,0,2),(3,4,1)]),(4,[(3,2,3)]),(13,[(2,0,2),(0,1,3)]),(13,[(0,0,3),(1,4,2)]),(11,[(0,3,2)]),(12,[(1,1,2)]),(13,[(0,0,3),(1,1,2)]),(13,[]),(11,[(0,2,0)]),(13,[(2,1,2),(1,4,0)]),(13,[(2,1,2),(3,4,0)]),(13,[(0,1,3),(1,0,4)]),(13,[(0,1,3),(1,4,2)]),(4,[(1,1,2)]),(12,[(2,2,0)]),(14,[]),(11,[(3,1,2),(0,2,0)]),(13,[(3,0,3)]),(13,[(0,0,3)]),(12,[(3,2,3)]),(13,[(0,0,1)]),(11,[]),(13,[(3,0,1)]),(4,[]),(13,[(1,0,2)]),(11,[(2,3,1)]),(13,[(2,0,2)]),(12,[]),(13,[(1,1,2)]),(13,[(2,1,2)]),(13,[(0,1,3)]),(13,[(3,2,3)]),(11,[(3,1,2)])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[2,5,7,10,11,13,15,18,21,23,24,27],[0,1,3,4,6,8,9,12,14,16,17,19,20,22,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[4,32,128,1024,2048,8192,32768,262144,2097152,8388608,16777216,134217728]
def s28_QM:List Nat:=[1,2,8,16,64,256,512,4096,16384,65536,131072,524288,1048576,4194304,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 84 84 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0,1,2,3,19,6,10,23,16,18,42,15,49,20,13,9],[74,22,24,11,8,55,72,58,4,78,56,21,48,7,25,28],[45,27,59,84,85,87,35,91,17,86,31,88,92,46,80,89],[33,90,93,94,98,43,44,50,69,47,100,66,77,5,14,95],[96,97,68,75,12,26,99,101,102,103,106,60,107,108,113,120],[76,79,32,36,37,52,104,105,109,110,112,114,115,116,64,117],[118,67,119,121,123,126,73,82,29,34,41,53,111,62,65,122],[124,125,127,71,81,83,30,38,39,40,51,54,57,61,63,128],[129,130,70]]
def s28_d_4:List (List Nat):=[[yf,y2w,y11,y1,y8],[y1,y0,y1N,yS,y8]]
set_option maxHeartbeats 0 in
theorem s28_l_4:LN true s28_T 4 s28_d_4:=lSF (nl:=0) (nx:=[]) (dH s28_P 4 4 [16]) s28_cfg (LN0 true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4:=t16 s28_d_4
theorem s28_n_4:2=s28_d_4.length:=rfl
def s28_d_5:List (List Nat):=[[yZ,yl,y0,y2,yn,y8],[y1,yl,y0,y2,y2x],[yc,yl,y0,y2,y8,yX],[y0,y2,y0A,y8,yX],[yt,y2,ya,y8,yX],[yf,yt,y2,y8,yX],[yf,y1,y2y,y8,y3],[yf,y11,y1,y8,y3],[yZ,yf,y12,y2,y3],[y1,y0,y2,yS,y8,yX],[yZ,y1,y0,y2,yS,y8],[y11,y1,yl,y0,y2,y8],[y1,yl,y0,y2,y1N,y8],[y2w,y11,y1,y0,y2,y8],[yZ,y0,y2,y2z,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=2) (nx:=s28_x_4) (dH s28_P 123 56 [0x2003e1bdbdf025bdbd5f0220e2c20c20e2b90b46b900b40b4b40e0b80b80060f09f09b30e2b3f09b86b8f03f03b8b80c80e2b8b80b30060b3b800b3b800b4b91,0xb0881c9bd002cd18613f03c90061050e0c80e36090029020e0220022]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5:=t16 s28_d_5
theorem s28_n_5:15=s28_d_5.length:=rfl
def s28_d_6:List (List Nat):=[[yv,y1,y0,y2,y1o,y3],[y1,yl,y0,y2,yn,y8],[y1,y0,y2,y2A,y8],[y0,y2,yn,y8,y3,yX],[yZ,y0,y2,yn,y8,y3],[y1,yW,y0,y2,y1o,y3],[y1,y0,y2,y42,y3],[y10,y1,y0,y2,y8],[y1,y0,y2,y43,y3],[y44,y1,y0,y2,y3],[yc,y1,yl,y0,y2,y8],[y1,y0,y2,y3,y2x],[yc,y0,y2,y8,y3,yX],[y1,y0,y2,y0A,y8],[yt,y1,y2,ya,y8],[yf,yt,y1,y2,y8],[yt,y1,y0,y2,y8,yX],[yt,y0,y2,y8,yX],[yZ,yt,y0,y2,y8],[yt,y1,y0,y2,y8,yT],[y1,y0,y2,y45,y3],[y1,y2,ya,y8,y3,yX],[yZ,y1,y2,ya,y8,y3],[yf,y13,y1,y2,y8,y3],[yf,y1,y2,y8,y3,yX],[yZ,yf,y1,y2,y8,y3],[yf,y12,y1,y2,y8,y3],[y0r,y1,y0,y2,y3,y4],[y0q,y1,y0,y2,y8],[y1,y0,y2,yS,y8],[y1,yl,y0,y2,y8,yX],[yZ,y1,yl,y0,y2,y8],[y1,yl,y0,y2,y8,yT],[y1,y46,y0,y2,y3],[y0c,y1,y0,y2,y8],[ye,y1,y0,y2,y8,yX],[yZ,ye,y1,y0,y2,y8],[ye,y1,y0,y8,yT],[y1,y0,y2,y2y,y8,y3],[y13,y1,y0,y2,y3,yT],[y11,y1,y0,y2,y8,y3],[y1,y0,y2,y1N,y8,y3],[yZ,y12,y0,y2,y3],[yZ,y1O,y1,y0,y2,y3],[y1,y0,y2,y2z,y8,y3],[y47,y1,y0,y2,y8,y3],[y1,y48,y0,y2,y8,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6:LN true s28_T 6 s28_d_6:=lSF (nl:=15) (nx:=s28_x_5) (dH s28_P 1407 54 [0x930e044029b02233209033494993e100663bd3bde06c833b2b2100618006b06b2166816166c03325520ed20ea102e10e920e06b66c23300c2b60c20c20202022,0x202202c2c200c20e3c20e1c830e6220e12c23030300340e044027b02233244b7b73e103030e2202020209e0402e502020202e40e510e3270eb20e62e10e2303,0xe22202200200209e0c302e532020202302ef203e52e1f0a9f0ae092e533010803011368331136235c93322003e2bdce3e0b2b27b0b2b2c6c403030e33003030,0x30b6b6f02b603c93e1f025f02503303b605053257332003c223322022023f2db6b6ce3003b600b7300f2d0ef10ca0ea102f3bc020e650eecf0070e9cf00d00e2,0x10e1cf6cf60e110e3101e10e870e6d40e7b40e020e05f17060b40e62020015160e620200ca0200202e0506d0b4d402e15e1020205050ef1020ef402e10e6d50e,0x20e1550e220e615160e02020e03030e220200200209e0c302e502020202e10226b60b90b90b9d00b96b9b4b400b9b60b90b66b96b96b9b96b9b900b9b971b90,0xe76090b90e010e0b90e2b990e1b90cd0e19b9e00f2e1090b3f2e0e2d60e0b20b30b3cb0b80e5b3b3b4b9b4e11b41b4b6b60b80b80b4d40b4b3b800b4b60b8b2b,0x80b6b8ccb8b400b4b871b40e1cd010e4b40e010e0b8cd0cdb80e2b8d10e1b80e1b8b81f181b366f18b3b3f18b8b40c3b30e0b3b3f190b80b8d10e1c3b3e00110,0x13016621022552668c4880e7110e550e710eb1e10e11181e0bdb2b2bd8088082d7d821e081e581e381e32b2bd2285b052006b46ce2232e13d72e0121212586b4,0x2215e0151b42bdbd5bdf04232201020201136833113f053bd320033c83232e13d82e09cd2252009d525353625b22e0125512129b22215e0151622bd2e1bd0202,0x6060e32002e202202e00220699f3c02e102020e7110e550ef0020e32f3df3e20e1202202b423225202e20e0b6b60202e0b6b6151802025050b60e220e020e08,0x10e220e0202cd20e0220e2220e025002ed1221d5f2ff2fd52e1525e12e15e12250e320e2f090d60610230e020e02202020011002e10e2205c30e3250e022020,0x22022016615525330e0f062210e02660e1f03b6f03b6ccf04505055b6550e8610f0530050e15020e010e025323203030e32002e202d92202e00699d102e1320,0x2302202b60e420020220220e320025006605050202d900699c361616292202022c32e40e02c31102e2551661022025e00e0251106226e0c305055050556c3650,0x5c355226b6020202202166105502e10e02e010e026b62600b62e0]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6:=t16 s28_d_6
theorem s28_n_6:47=s28_d_6.length:=rfl
def s28_d_7:List (List Nat):=[[y1,y0,y2,yO,y3,y4],[y1,y0,y2,y0z,y3,y4],[yc,yv,y1,y0,y2,y3,y4],[yc,y1,y0,yn,y3,y4],[y1,yl,y0,y2,yn,y3,y4],[y1,y0,y2,y2A,y3,y4],[y2B,y1,y0,y2,y3,y4],[y1,y0,y2,yn,y8,y3],[yc,y1,yW,y0,y2,y3,y4],[y10,y1,y0,y2,y3,y4],[y1,y0,y2,y1K,y3,y4],[yc,y1,y0,y2,y1o,y3],[y1,y0,y2,y1o,y3],[yc,y1,yl,y0,y2,y3,y4],[yc,y1,y0,y2,y8,y3],[y1,y0,y2,y0A,y3,y4],[yh,yt,y1,y0,y2,y4],[yt,y1,y2,ya,y3,y4],[yf,yt,y1,y2,y3,y4],[ye,yt,y1,y0,y2,y4],[yt,y1,y0,y2,y8],[y1,y0,y2,yN,y3,y4],[yh,y1,y2,ya,y3,y4],[yf,yh,y1,y2,y3,y4],[y1,y2,ya,y8,y3],[y1,y0j,y0,y2,y3,y4],[y0b,y1,y0,y2,y3,y4],[yf,y1,y0j,y2,y3,y4],[yf,y0b,y1,y2,y3,y4],[yf,y1,y2,y8,y3],[y1,y0,y0s,y2,y3,y4],[y0q,y1,y0,y2,y3,y4],[y1,y0,y2,yS,y3,y4],[y1,yl,y0,y2,y8],[y1,y0t,y0,y2,y3,y4],[y0c,y1,y0,y2,y3,y4],[ye,y1,y0,y2,y8],[y13,y1,y0,y2,y8,y3],[y1,y0,y2,y8,y3,yX],[yZ,y1,y0,y2,y8,y3],[y12,y1,y0,y2,y8,y3],[y1,y0,y2,y8,y3,yT],[y1O,y1,y0,y2,y8,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7:LN true s28_T 7 s28_d_7:=lSF (nl:=47) (nx:=s28_x_6) (dH s28_P 2559 77 [0x140110300300304030b00101060601141e1001e0471e001e60110101040401e001e0026505621e74144a44a43c6843aa1e14a4a1e0da1e6da71ef404da4da1e,0x5db2db5db5db21e33c4c53301160331363113e0b7db339c8c630e04403e1b7b0b0b70c603e14e03e103303030341030303303303030340303030306603e1b767,0x6030306063e30606ac03b03b0e0330d2c0010186816180866c0b0b0deac018a81c01863363321122552c0dec9c0c004040e21040102024022020204e10012821,0x2e6010401020240220202e102e002e3ce2e4a21282e012232e8363636362e142e246ac0c162ef40060603b2030b20b2b206ca0d0600300306b1c0b100168610,0x8c06c06c0c933dc60330b10b103b10b1b102650562002ce310011627e03e0c68011c603e043113e0b7f3f33b7d40303003e040e04403e1b7b0b0b7443e102301,0x2802210242e002e1702e1d603030e2202020204e102e502020202e1cc2e23e52e0123212e132e24c1c1c4c142123212e332e3123212e132ead12e272e5033033,0x9033d4034337702330332030303030340303030304e10b7e13e104040303e593c834342732233249f1ae09299223322b74223322d12e0d73301138803e01e038,0x833113c0231e032e035de33220303e3b0330d2c40c63c4b0b0f30d2c43e0c63f30d8330330138033103b102335f0403e02d1002cc310011320303030303b203f,0x50330030030c6b1c4b10c4c6c4c63d83e10b10b103303b137304040300300104010b00302040204e100148410823322b7c02022023022040202310122024505,0x2e0dcf40f0622dc2dc1e52210232202e301102010e220203010e2202064140121202020110b004040b00488084ba44a094b00b0490e24804ba141014404041e0,0x1404404048118ba8ba8bfbff41d91bfbf1bf01e20101101141e50110b004040b014104b3b00b0b3f190e11e00114040b3011014040b311f19f0b1e202e07220,0x2022422021221e12e301102010202002b002202204010e22020441401212020201101cf01100f060cc002bc0720cf010e2dff0c0f0d20cfd91f0b01cf120f0e0,0x23ea13e0123e1223324ac1c4c14313e013823322ac42e3332e0c142e031312e032f1b3e1572e0322321e06b0ac16a4b06a68686a4e069ab06b0a946466a6e0a4,0x41e04146461e0411c14c14c18a11a6a6a6bfbf1bfbf1eca1e8b3b0c1c1b3c14b0141b3cbb3b0b3b0b3cb4e1141e2b3cb4b31e1b3cb4b31e3b2b1b1b2c788c79f,0x1cf0f9bfd911bfbf1e09b1b29b21b11b1b198988c711bf87e01e541146a4c561e146461e441e04368ac56b01e5a265a56211a1ee4c54c51e30110113101e2030,0x4030b001e001e002350332011301e0004030010103030141101e5010104041e9411411a1ea44c54c541e14a4a4b0ac5e04b01e5f10f10ab0f10b0af101e14c54,0xc51e5401141e241e50110b004040b001e001e0044b00b04f4200404001010404010104041e9b11e7b2b1b1b2f11f12f1df1e1f0b1e1b2b1b2b11e2b1171e7363,0x61e326321e781e88b0688f316b01e5226585221e12f32f3221e30110113101e20304030b001e001e002350322011301e00e21101103020181101e50101040211,0xb7f1f1e481e0b0d2d2b0838e038a1e12b0b021e081e6871ef602b0b021e522b05b052211f43f131e6f1f1e0c71e0b2c9d8b22f20f2121e2f131e2bc1e2c71e2c,0x71e02f22b22e1363636a3f2362423342e16322616868613e01a16b02a27313412e0a2f2465aa572246aaf236233226a223322f23422f3322f33202201338ba03,0xe0110301010b00231012202350322030300403002302202302204e1023322b7b720302040223b7f25223232ccf002f00f2511f0021e222b12721f26f261b2b1b,0x1b22f27f1421b1b11b1b21f26122b1f28b2b1202301280221020f34020b22e3f0703030e123202e000200209e0f1102e53202f2902202302e2363b436ca3f056,0x232332e0df2f0c3352e2b46f1cb4f12625522f203352515e01582b65e0223532f275b25e2f352553e0225bc3122315102201380331030f36030b233500273100,0x1122030300d00300233232f2a002f0d3002209f0fcdf1d025522f213e0205502f3703302f1425322521282e012e0f442e0b22e3dd363636362e232f2a2e1f172,0x9699f1e62e592e2c32e0f172e3d599d5b2b1b1b22f295e022f0e5e02535e035f45b29b1d5b1925522f225e02515e01582b22552e15e02b12f282e15e22251512,0x257512e0f462e0321282e012252e379e1b2b1b1b22e1f372e2f4729e1b192e592e3b22e0b12e3]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7:=t16 s28_d_7
theorem s28_n_7:43=s28_d_7.length:=rfl
def s28_d_8:List (List Nat):=[[y9,y1,y0,y2,y3,y4],[yv,y1,y0,y2,y3,y4],[y1,y0,y2,yn,y3,y4],[yc,y1,y0,y2,y3,y4],[yt,y1,y0,y2,y3,y4],[yh,y1,y0,y2,y3,y4],[y1,y2,ya,y3,y4],[yf,y1,y0,y2,y3,y4],[yf,y1,y2,y3,y4],[y1,yl,y0,y2,y3,y4],[ye,y1,y0,y2,y3,y4],[y1,y0,y2,y8,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_8:LN true s28_T 8 s28_d_8:=lSF (nl:=43) (nx:=s28_x_7) (dH s28_P 666 19 [0x11ba1e3c81e071e871e0f381bb1e234341e13b73b711bb1ec4b74f381e5ba1e3c91e071e871e0f2b1e2bb1daacea1e1f2badba11bb1eedadbdaf2b1e34a4a4b5,0x74ca474774a4a474a4ab5e0441abaa14bad0adcaf0877a4b5ca4dc4b547474d4a141ad64f087747af08f08cc77f08dc37731f15ba3bad114cab53d731313d83f,0x17f017bc37b7f04f01f053f153ce374ca4b573e273b74b5e14f0633f15f0177f15433b54747f01d937f0131e2baba2ba11274f0b2d7472dff072dd27272dd1b,0xa3134341be1e02df2b7321baf0c1f0d41e2b71221be12f0e2b7422beddf1b12dd1dd1e23ba2ba11273f1c2d6372dfdd2f0727272f071a313a3a2df1e0be12cb3,0x21af0f1f11a1e2cb1221122cbcb22be12f0717b5b57bbbababbf0cbfbff0ff1677f16bbb5bb7bf7b57e1bbbabfbabb77baf16f1277f16bf1e0f1d1e0f1e1e2ba,0x1e871e0d31e0bb1bb117b5b571e1d377d31e1bbbb1171e871e0bb1e17e11e4f311f1fbbe01e271d37b5b57f0d11f11d377d3711b57e1d3f1317d31e1f201f211,0xe1bb1e0d2d0f06d21e12dede21e3f221e071e371e0f3911bb1ef002ded2211f39f241e22d7f00f252d6f00f2711f00ba2ba1e22772f2c27272f2c1f3af3a17b5,0xb572f0e11be227721b5b51b571e2712271e07127722bef2cf1412be1be1c7c71b1ccd9b1f28f34f29f35bef1b11bebe1c7f121f13b11c71c71f2411be1b1f36b,0x1f2ab11be1bef14bce0]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_x_8:=t16 s28_d_8
theorem s28_n_8:12=s28_d_8.length:=rfl
def s28_d_9:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s28_l_9:LN true s28_T 9 s28_d_9:=lSF (nl:=12) (nx:=s28_x_8) (dH s28_P 35 71 [0xc8bbbbc9b5cecab5d0bebed4bce1b5bbd6ccd1bbd7bbbebbbce1b5beb5d8bce2f04bce1]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 10:=lSr s28_B s28_l_9 (by decide +kernel)

def s29_T:=0x3e3e3e3e3e3e3e3e
def s29_R:List Nat:=[0,1,2]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[]
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zN
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,4,8,16,32]
def s29_QM:List Nat:=[1,64,128]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 0 0 7 5 3 8 4681 32767 s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0,1,2,3]]
def s29_d_1:List (List Nat):=[[y0,y04],[y1h,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_1:LN true s29_T 1 s29_d_1:=lSF (nl:=0) (nx:=[]) (dH s29_P 0 0 []) s29_cfg (LN0 true s29_T 0) rfl rfl (by decide +kernel)
def s29_x_1:=t16 s29_d_1
theorem s29_n_1:2=s29_d_1.length:=rfl
def s29_d_2:List (List Nat):=[[y0,yk,y2],[yg,y0,y2],[y0,y2,yn],[yc,y0,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_2:LN true s29_T 2 s29_d_2:=lSF (nl:=2) (nx:=s29_x_1) (dH s29_P 2 2 [1]) s29_cfg s29_l_1 s29_n_1 rfl (by decide +kernel)
def s29_x_2:=t16 s29_d_2
theorem s29_n_2:4=s29_d_2.length:=rfl
def s29_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_3:LN true s29_T 3 s29_d_3:=lSF (nl:=4) (nx:=s29_x_2) (dH s29_P 4 4 [291]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 4:=lSr s29_B s29_l_3 (by decide +kernel)

def s30_T:=0x8786878687868786
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(65280,4,[2,0,1],true),(255,5,[0,1,2],false),(39321,4,[0,2,3],false),(3855,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=8) s30_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s30_B s13_B s13_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) s30_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s30_B s29_B s29_L (by decide +kernel)) (zN))))
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1),(1,0,1),(2,4,2)]),(2,[(3,0,2)]),(1,[]),(0,[(3,1,2)]),(0,[(2,1,2)]),(1,[(0,0,1),(1,0,1)]),(2,[]),(3,[]),(1,[(2,0,1)]),(2,[(1,0,2)]),(1,[(3,0,1)]),(1,[(1,0,1),(2,3,2)]),(1,[(0,0,1)]),(3,[(2,0,1)]),(3,[(1,1,0)]),(3,[(2,0,2)]),(3,[(1,2,0)]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[1,2,7,8,9,10,15],[0,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[2,4,128,256,512,1024,32768]
def s30_QM:List Nat:=[1,8,16,32,64,2048,4096,8192,16384]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 24 24 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0,3,8,7,18,4,5,2,25,27,10,26,30,13,28,29],[15,17,24,31,32,9,34,59,19,6,35,36,11,39,50,54],[76,33,37,40,41,42,43,45,46,48,51,53,14,56,57,58],[60,61,63,67,16,38,44,47,49,52,55,64,68,69,70,71],[77,20,21,22,23,62,65,66,72,73,74,75,82,1,12,78],[79,80,81,83,84,85,86]]
def s30_d_2:List (List Nat):=[[y2C,y9,yk],[yc,y0f,y9],[yf,yM,y9],[y9,y1p,y2],[y9,y2D,y2],[y07,y08,y2],[yB,y0Y,y2]]
set_option maxHeartbeats 0 in
theorem s30_l_2:LN true s30_T 2 s30_d_2:=lSF (nl:=0) (nx:=[]) (dH s30_P 2 3 [227]) s30_cfg (LN0 true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2:=t16 s30_d_2
theorem s30_n_2:7=s30_d_2.length:=rfl
def s30_d_3:List (List Nat):=[[y9,yk,y2,y0B],[y9,yk,y2,yb],[y9,yk,y2,yi],[y9,y2,y2E,y3],[y0Z,y9,y2,y3],[y9,yk,y2,y14],[y9,yk,y2,yx],[y9,y2,yn,yi],[yc,y9,y2,yi],[y49,y9,y0,y2],[y9,y2,ya,yb],[yf,y9,y2,yb],[yB,y9,y0,y2],[yM,y9,y0,y2],[y4a,y9,y1,y2],[y08,y9,y1,y2],[y0f,y9,y1,y2],[y4b,y1,y0,y2],[yB,y1,yk,y2],[y08,y0,yk,y2],[y2C,y1,y0,yk],[y4c,y1,y0,y2],[y0f,yg,y1,y2],[y1,y0,y2t,y2],[yM,yv,y0,y2],[y1,y4d,y0,y2],[yM,y1,y0,yn],[y1,y0N,y2,yi],[y07,y1,y2,yi],[y08,y0,y2,yn],[y4e,y1,y0,y2],[y1,y0,y2,y2F],[yc,y08,y0,y2],[yc,y0f,y1,y0],[y0K,y0,y2,yb],[y0Y,y0,y2,yb],[yB,y1,y2,ya],[y2G,y1,y0,y2],[y1,y0,y2,y4f],[yf,yB,y1,y2],[yf,yM,y1,y0],[y1,y0,y2,y4g],[y1,y0,y1p,y2],[y0f,y1,y0,ya],[y1,y0,y2,y4h],[y1,y2D,y0,y2],[y1n,y1,y1P,y2],[y1,y0,y1P,y2],[y1,y1P,y2],[y1n,y4i,y1,y2],[y0m,y1Q,y0,y2],[y1,y1Q,y0,y2],[y1Q,y0,y2],[y0m,y4j,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3:LN true s30_T 3 s30_d_3:=lSF (nl:=7) (nx:=s30_x_2) (dH s30_P 47 63 [0xe2f127b70e080e0b0109b0010b38b75656651b4b41081b1b110b090b306050]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3:=t16 s30_d_3
theorem s30_n_3:54=s30_d_3.length:=rfl
def s30_d_4:List (List Nat):=[[y1,y0,y2,yO,y3],[y0e,y1,y0,y2,y3],[y9,y1,y0,y2,y0B],[y9,y1,yk,y2,y3],[y9,y0,yk,y2,y3],[y9,yk,y2,y3],[y9,y0,y2,yn,y3],[yc,y9,y0,y2,y3],[y9,y1,y0,y2,yb],[y9,y0,y2,yb],[y9,y1,y2,ya,y3],[yf,y9,y1,y2,y3],[y9,y1,y0,y2,yi],[y9,y1,y2,yi],[y9,y1,y0,y2,yx],[y1,y0,yk,y2,yb],[y1,y0,yk,y2,yi],[y1,y0,y2,y2E,y3],[y0Z,y1,y0,y2,y3],[y1,y0,yk,y2,y14],[y1,y0,yk,y2,yx],[y1,y0,y2,y04,y3],[yg,y1,y0,y2,yb],[yg,y1,y2,ya,y3],[yf,yg,y1,y2,y3],[yg,y1,y0,y2,yi],[yg,y1,y2,yi],[yg,y1,y0,y2,yx],[y1,y0,y2,y0z,y3],[yv,y0,y2,yn,y3],[yc,yv,y0,y2,y3],[yv,y1,y0,y2,yb],[yv,y0,y2,yb],[yv,y1,y0,y2,yi],[yv,y1,y0,y2,yx],[yc,y1,y0,yn,y3],[y1,y0,y2,yn,yb],[y1,y0N,y0,y2,y3],[y07,y1,y0,y2,y3],[y1,y0,y2,yn,yi],[y1,y0,y2,yn,y4k],[y1,y0,y1h,y2,y3],[y1,yW,y0,y2,y3],[yc,y1,y0,y2,y4l],[yc,y1,y0,y2,yb],[yc,y1,y0,y2,yi],[y1,y0,y2,ya,yb],[yf,y1,y0,y2,yb],[yB,y1,y0,y2],[yM,y1,y0,y2],[y0K,y1,y0,y2,y3],[y0Y,y1,y0,y2,y3],[yf,y1,y0,ya,y3],[y1,y0,y2,ya,yi],[y1,y0,y2,ya,y2H],[y1,y0j,y0,y2,y3],[y0b,y1,y0,y2,y3],[yf,y1,y0,y2,y2q],[yf,y1,y0,y2,yi],[y08,y1,y0,y2],[y0f,y1,y0,y2],[y1n,y1,y0,y2],[y0m,y1,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=54) (nx:=s30_x_3) (dH s30_P 304 64 [0x1011b70078be07b0be077b7be9b3b40e0beb1be9b803302b9ba8a0a5c60bbbf0e1c00c79bb03302bfc1b0a0a6da0b8b90e1c20c80c9b10085ca01b0cb601901,0x1b3f13b45cb6ca1dbb10cc010b26226601a7a016ba1166766cd0dc601225501a7a015a1155755ce0b250dd50c30101cf201deb8d0cfde0c4d1c313301011d10,0xdfb9d2d3bbd4bcd50d60f0abfd7f00ba1e0c000f0bd6c0ca77d5d711f0cd600c7cec3b5b5f0001d4201bc0d801d9d813301011d900c11e0c2f01c4c2cb77d0d2,0xf02c41100c8cdb6d3d8b600f03f04f0dccf0e11d1d1f0ff10c5ccf050011d9d9]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4:=t16 s30_d_4
theorem s30_n_4:63=s30_d_4.length:=rfl
def s30_d_5:List (List Nat):=[[y9,y1,y0,y2,y3],[y1,y0,yk,y2,y3],[yg,y1,y0,y2,y3],[yv,y1,y0,y2,y3],[y1,y0,y2,yn,y3],[yc,y1,y0,y2,y3],[y1,y0,y2,yb],[y1,y0,y2,ya,y3],[yf,y1,y0,y2,y3],[y1,y0,y2,yi],[y1,y0,y2,yx]]
set_option maxHeartbeats 0 in
theorem s30_l_5:LN true s30_T 5 s30_d_5:=lSF (nl:=63) (nx:=s30_x_4) (dH s30_P 310 118 [0x3e12b7821b0040b2119b3b433b1b8b90c60b2bbbfc00c70b2dab29b3b43e1c2bd33c8bd2c9ca21cb040bd11dbbd3b23bd3cc32130403113377cdbadccedd6c36,0xbacfba3bd3b23de32130403113377d0c4df5d25c1d3c1d4c1b1d022bc2e0d5f06d6c93f0ad7f062bc221f00040f0611228f0b3f0cbc21d8040f0711b8c42bc22,0xf01f07f02f0722b9c6c2cddfd2b5d5f01b51e0b5f03f04b540404f0db50404f0ebbdcf0fc93f10f03f0822c52e0f05f082c5221f14040f08118f153f1622c521,0xf17040f0911bfcef04f092c522f11f0922c0c7c8ddc3d3b6d7f02b640404f18b6f05f11b61e0b60404f19dadbcfd42e140404f1a2e140404f1b1e0]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5:=t16 s30_d_5
theorem s30_n_5:11=s30_d_5.length:=rfl
def s30_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s30_l_6:LN true s30_T 6 s30_d_6:=lSF (nl:=11) (nx:=s30_x_5) (dH s30_P 25 37 [0xb78b092b3b4211b11e02b8b9211c61e2bb1e0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 7:=lSr s30_B s30_l_6 (by decide +kernel)

def s31_T:=0x9bec9bec9bec9bec
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(13107,4,[3,0,2],false),(43690,4,[1,2,3],false),(61455,4,[1,0,2],false),(3855,4,[0,1,3],false),(61680,5,[0,1,3],false),(65280,4,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=1) s31_B s16_B s16_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s31_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s31_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=4) s31_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=8) s31_B s8_B s8_L (by decide +kernel)) (zN))))))
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(1,1,0),(3,0,2)]),(0,[(2,1,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(3,[(0,0,2)]),(1,[(3,0,2)]),(4,[]),(4,[(2,0,1)]),(5,[]),(1,[]),(0,[]),(5,[(0,2,0)]),(4,[(0,0,2)]),(1,[(3,0,1)]),(5,[(3,1,0)]),(4,[(3,1,2)])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[2,3,5,6,7,8,9,11,12,15],[0,1,4,10,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[4,8,32,64,128,256,512,2048,4096,32768]
def s31_QM:List Nat:=[1,2,16,1024,8192,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 18 18 63 10 6 64 0x41041041041041 0xfffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0,5,3,8,10,11,6,12,2,18,19,21,20,4,7,9],[22,23,24,26,15,1,13,25,14,27,16,28,17]]
def s31_d_2:List (List Nat):=[[y0V,y0d,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_2:LN true s31_T 2 s31_d_2:=lSF (nl:=0) (nx:=[]) (dH s31_P 1 1 [0]) s31_cfg (LN0 true s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2:=t16 s31_d_2
theorem s31_n_2:1=s31_d_2.length:=rfl
def s31_d_3:List (List Nat):=[[yt,y0,y0d,y3],[yw,y1,y0d,y3],[y0V,yj,y0,y3],[y7,y1,y1R,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_3:LN true s31_T 3 s31_d_3:=lSF (nl:=1) (nx:=s31_x_2) (dH s31_P 5 6 [637449]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3:=t16 s31_d_3
theorem s31_n_3:4=s31_d_3.length:=rfl
def s31_d_4:List (List Nat):=[[y1S,yg,y1,y0,y3],[y4m,y1,y0,y2,y3],[y1,y0,y15,y2,y3],[yg,yt,y0,y2,y3],[y1,y0,y0d,y3],[yj,yt,y0,y3],[yw,yj,y1,y0,y3],[y1,y0,y1R,y2,y3],[y7,yt,y1,y0,y3],[yp,y1,y0,y3],[y0V,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=4) (nx:=s31_x_3) (dH s31_P 43 54 [0x8820b21060e120e18092010a6696e0002e0b1ab3b06b00108e10b1]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4:=t16 s31_d_4
theorem s31_n_4:11=s31_d_4.length:=rfl
def s31_d_5:List (List Nat):=[[yg,y1,y0,y2,y3],[yj,y1,y0,y3],[yt,y1,y0,y2,y3],[y7,y1,y0,y3],[yw,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_5:LN true s31_T 5 s31_d_5:=lSF (nl:=11) (nx:=s31_x_4) (dH s31_P 120 21 [0x229113b4331a44b102205b4b05b4711301b51101e10025005b625250bb0b7440bca013b21225b056b6562442bdb81e2be1131e10770b8b9bfb90707a22c044,0x13b2100b7c1b3b3770404]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5:=t16 s31_d_5
theorem s31_n_5:5=s31_d_5.length:=rfl
def s31_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_6:LN true s31_T 6 s31_d_6:=lSF (nl:=5) (nx:=s31_x_5) (dH s31_P 26 31 [0x75951a3e01b144513e01b0744b51313]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 7:=lSr s31_B s31_l_6 (by decide +kernel)

def s32_T:=0x25e025e025e025e
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=0) s32_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) s32_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s32_B s29_B s29_L (by decide +kernel)) (zN)))
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[2,4,8,16,64,512]
def s32_QM:List Nat:=[1,32,128,256,1024,2048,4096,8192,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[1,0,2,4,3,5,6]]
def s32_d_3:List (List Nat):=[[yc,y1,ya,y3],[y1T,y1,y2,ya]]
set_option maxHeartbeats 0 in
theorem s32_l_3:LN true s32_T 3 s32_d_3:=lSF (nl:=0) (nx:=[]) (dH s32_P 0 0 []) s32_cfg (LN0 true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3:=t16 s32_d_3
theorem s32_n_3:2=s32_d_3.length:=rfl
def s32_d_4:List (List Nat):=[[y1,y0,y2,yn,y3],[yc,y1,y0,y2,y3],[y1,y2,ya,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=2) (nx:=s32_x_3) (dH s32_P 9 9 [13204726053]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4:=t16 s32_d_4
theorem s32_n_4:3=s32_d_4.length:=rfl
def s32_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_5:LN true s32_T 5 s32_d_5:=lSF (nl:=3) (nx:=s32_x_4) (dH s32_P 22 24 [0xe1135124421060010e11412]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 6:=lSr s32_B s32_l_5 (by decide +kernel)

def s33_T:=0x9a209a209a209a2
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(65280,4,[2,0,1],true),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,5,[0,3,1],false),(43690,4,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=8) s33_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s33_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s33_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) s33_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=1) s33_B s0_B s0_L (by decide +kernel)) (zN)))))
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(4,[]),(2,[(0,0,2)])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[1,5,7,8,11],[0,2,3,4,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[2,32,128,256,2048]
def s33_QM:List Nat:=[1,4,8,16,64,512,1024,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 7 7 2047 5 11 2048 17600780175361 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0,3,1,2,4,5,6,7]]
def s33_d_5:List (List Nat):=[[yt,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s33_l_5:LN true s33_T 5 s33_d_5:=lSF (nl:=0) (nx:=[]) (dH s33_P 20 21 [0x2332144150e15440604]) s33_cfg (LN0 true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5:=t16 s33_d_5
theorem s33_n_5:1=s33_d_5.length:=rfl
def s33_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s33_l_6:LN true s33_T 6 s33_d_6:=lSF (nl:=1) (nx:=s33_x_5) (dH s33_P 24 25 [0x23321e1700523121320031001]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 7:=lSr s33_B s33_l_6 (by decide +kernel)

def s34_T:=0x99ac540099ac54
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(16711935,7,[1,4,0,2],false),(2863311530,6,[1,2,3,4],false),(4042322160,7,[4,3,1,0],true),(1431655765,6,[1,2,4,3],false),(65280,3,[0,1,2],false),(252641280,4,[3,0,1],true),(252645135,7,[1,0,3,4],false),(13107,4,[2,0,3],false),(808464432,4,[4,0,3],true),(84215045,4,[1,3,4],false),(52428,4,[2,0,3],true),(3233857728,5,[3,4,0],true),(202116108,4,[4,3,0],true),(858993459,6,[2,0,3,4],false),(65535,6,[3,0,1,2],false),(5570645,4,[2,1,4],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=0) s34_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=1) s34_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=4) s34_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=0) s34_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=8) s34_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=16) s34_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s34_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=0) s34_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=4) s34_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s34_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s34_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=6) s34_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) s34_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s34_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s34_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) s34_B s29_B s29_L (by decide +kernel)) (zN))))))))))))))))
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,0),(2,3,1),(1,5,4)]),(1,[(2,1,3),(3,4,2)]),(2,[]),(3,[(1,1,2)]),(3,[(2,1,2)]),(4,[]),(5,[(2,1,0)]),(6,[(2,0,2)]),(7,[]),(0,[(2,3,1),(1,4,0),(1,5,2)]),(0,[(2,3,1),(1,4,0),(2,5,2)]),(2,[(0,3,2),(1,4,1)]),(6,[(0,1,0),(1,4,2)]),(0,[(0,2,0),(1,3,1),(3,4,5)]),(8,[]),(6,[(0,1,0)]),(0,[(0,2,0),(2,3,1),(1,5,4)]),(9,[]),(1,[(1,2,3),(3,0,4)]),(0,[(1,2,0),(3,4,3)]),(6,[(1,1,0),(2,4,2)]),(0,[(1,2,0),(2,3,1)]),(10,[]),(0,[(2,2,0),(3,4,1)]),(1,[(1,2,3),(0,0,4)]),(1,[(1,1,3)]),(6,[(3,1,0),(1,4,2)]),(5,[(1,1,0)]),(6,[(1,1,2),(3,0,3),(1,5,2)]),(0,[(3,0,1)]),(2,[(1,3,1),(3,2,0),(1,5,1)]),(5,[]),(0,[(0,0,1)]),(6,[(2,1,2),(0,0,3),(1,5,2)]),(2,[(2,3,1),(0,2,0),(1,5,1)]),(0,[(3,0,1),(1,2,4)]),(11,[(2,2,0)]),(0,[(1,3,1),(3,2,4)]),(0,[(2,3,1),(1,4,2)]),(2,[(1,3,0),(1,2,1),(0,5,4)]),(2,[(1,3,0),(2,2,1),(3,5,4)]),(0,[(1,2,1),(3,4,3)]),(2,[(0,0,1)]),(12,[]),(0,[(1,2,1),(1,4,3)]),(2,[(1,3,0),(3,1,4)]),(1,[(1,0,2),(0,3,4)]),(2,[(2,3,0),(1,2,1),(3,4,5)]),(0,[(2,2,1),(3,4,0)]),(2,[(2,3,0),(2,2,1),(1,4,5)]),(0,[(2,2,1),(1,4,0)]),(0,[(1,3,1),(3,0,4)]),(1,[(1,2,3)]),(3,[(1,3,2)]),(3,[]),(0,[(0,2,0)]),(2,[(1,1,0)]),(11,[]),(1,[]),(13,[]),(14,[]),(0,[(2,2,0)]),(0,[(3,2,0)]),(6,[(3,1,0)]),(6,[(1,1,2)]),(2,[(1,3,1),(2,3,0)]),(6,[(1,1,2),(0,0,3)]),(0,[(2,0,1)]),(2,[(1,3,1)]),(15,[]),(2,[(1,3,1),(0,2,0)]),(13,[(1,1,2)]),(0,[(1,0,1)]),(3,[(1,0,2)]),(11,[(1,2,0)]),(3,[(2,0,2)]),(1,[(2,1,3)]),(0,[(1,2,1)]),(2,[(2,3,1),(1,3,0)]),(6,[(0,0,3)]),(6,[(2,1,2),(0,0,3)]),(2,[(2,3,1)]),(2,[(2,3,1),(0,2,0)]),(2,[(1,3,0),(1,2,1)]),(1,[(1,0,2)]),(2,[(1,3,0)]),(1,[(2,0,2)]),(2,[(1,3,0),(2,2,1)]),(2,[(2,3,0),(1,4,1)]),(2,[(2,3,0),(1,2,1)]),(2,[(2,3,0)]),(2,[(2,3,0),(2,2,1)]),(6,[(3,1,3),(1,4,2)]),(2,[(3,3,0),(1,4,1)]),(6,[(0,0,3),(1,4,2)]),(2,[(0,2,0),(1,4,1)]),(0,[(1,0,1),(2,3,1)]),(0,[(2,0,1),(1,3,1)]),(0,[(2,0,1),(2,3,1)]),(0,[(3,2,1)]),(6,[]),(0,[(1,2,0)]),(0,[]),(6,[(2,1,2)]),(2,[(0,3,0)]),(2,[(3,3,0)]),(6,[(3,1,3)]),(2,[(2,2,1)]),(2,[(0,2,0)]),(0,[(1,3,1)]),(0,[(2,3,1)]),(6,[(3,2,3)]),(2,[(3,1,0)])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[2,4,6,10,11,13,15,16,19,20,23],[0,1,3,5,7,8,9,12,14,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[4,16,64,1024,2048,8192,32768,65536,524288,1048576,8388608]
def s34_QM:List Nat:=[1,2,8,32,128,256,512,4096,16384,131072,262144,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 113 113 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[5,8,3,22,6,4,31,2,1,25,54,17,7,14,29,57],[60,36,19,58,0,21,59,43,69,102,100,64,67,72,37,41],[32,27,48,52,11,20,65,12,68,81,26,56,75,15,23,53],[71,121,45,76,114,115,116,117,120,124,125,55,63,73,74,9],[113,118,129,130,131,62,135,136,137,142,143,146,148,110,119,44],[122,123,126,128,132,134,138,139,140,141,77,79,145,147,85,154],[155,160,90,170,171,173,109,127,133,144,149,150,151,156,157,159],[161,163,164,165,94,167,172,99,13,16,18,28,30,33,34,38],[51,61,66,70,78,80,82,152,153,158,88,162,166,96,97,98],[168,169,174,111,112,10,24,35,39,40,42,46,47,49,50,83],[84,86,87,89,91,92,93,95,101,103,104,105,106,107,108,175],[176,177,178]]
def s34_d_5:List (List Nat):=[[y4n,y1,y0,y3,y4],[y0,y3,y16,y4,y00],[y1q,y0,y3,y4,y00],[y1q,y1,y0,y3,y4,y01],[y06,y1,y0,y3,y16,y4],[y06,y1q,y1,y0,y3,y4],[y1,y4o,y0,y3,y16,y4],[y4p,y1,y0,y3,y16,y4],[y1,y2I,y0,y2J,y3,y4],[y4q,y17,y1,y0,y3,y4],[y17,y1,y4r,y0,y3,y4],[y4s,y17,y1,y0,y3,y4],[y17,y4t,y1,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_5:LN true s34_T 5 s34_d_5:=lSF (nl:=0) (nx:=[]) (dH s34_P 22 31 [0xb98772258045844b11f04b11f5a0f04]) s34_cfg (LN0 true s34_T 4) rfl rfl (by decide +kernel)
def s34_x_5:=t16 s34_d_5
theorem s34_n_5:13=s34_d_5.length:=rfl
def s34_d_6:List (List Nat):=[[y1,y0,y3,y0B,y4,yD],[yu,y1,y0,y3,y0B,y4],[y4u,y1,y0,y3,y4],[y4v,y1,y0,y3,y4],[y2K,y1,y0,y2,y3,y4,yC],[y2K,y1,y0,y2,y3,y4],[y0n,y1,y0,y4w,y3,y4],[yu,y0n,y1,y0,y3,y4],[y1,y1r,yk,y2,y3,y4,yC],[y1,y0,y2L,y2,y3,y4,yC],[y1,y0,y2L,y2,y3,y4],[yu,y1,y0,y3,y09,y4],[y1,y0,y2,y09,y4,yC],[yu,y1,y0,y3,y1U],[y1,y0,y2M,y2,y3,y4,yC],[y1,y0,y2M,y2,y3,y4],[y1,y0,y3,y1s,y4,yD],[yu,y1,y0,y3,y1s,y4],[y1,y0,y2,y1s,y4,yC],[y1,y2N,y0,y2,y3,y4,yC],[y1,y2N,y0,y2,y3,y4],[y1t,yv,y1,y2,y3,y4,yC],[yP,y0,y3,yb,y4,yD],[yP,yu,y0,y3,yb,y4],[yu,y1,y0,y3,yb,y4,y01],[y06,y1,y0,y3,yb,y4,yD],[y06,yu,y1,y0,y3,yb,y4],[y1,y0,y2,y0u,yb,y4],[y1,y0O,y0,y2,y3,y1V],[ym,y0,y3,y4,y00,yD],[yu,ym,y0,y3,y4,y00],[y1,y0,y4x,y2,y3,y4],[ym,y1,y0,y2,y18,y4],[yu,ym,y1,y0,y3,y4,y01],[y06,ym,y1,y0,y3,y4,yD],[y06,yu,ym,y1,y0,y3,y4],[y4y,y1,y0,y2,y3,y4],[y1,y0,y3,y16,y4],[y1q,y1,y0,y3,y4],[y1,y0,y2,y3,y4z,y4],[y1,y0,y2,y3,y4A,y4],[y0C,y1,y0,y3,y4,yD],[yu,y0C,y1,y0,y3,y4],[y0C,y1,y0,y4B,y2,y3,y4],[y0C,y1,y2I,y0,y2,y3,y4],[y0C,y1,y0,y4C,y3,y4],[y0C,y1,y0,y2J,y3,y4],[y1,y0,y3,y19,y4,yD],[yu,y1,y0,y3,y19,y4],[y1,y0,y2,y3,y4D,y4],[y4E,y1,y0,y2,y3,y4],[y1,y0,y3,y4F,y4],[y17,y1,y0,y3,y4],[y4G,y1,y0,y2,y3,y18,y4],[y4H,y1,y0,y2,y3,y18,y4],[y4I,y1,y0,y2,y3,y0u,y4],[y4J,y1,y0,y2,y3,y0u,y4],[y1a,y1,y1r,y0,y2,y3,y4],[y1t,y1a,y1,y0,y2,y3,y4],[y1W,y1,y1r,y0,y2,y3,y4],[y1t,y1W,y1,y0,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6:LN true s34_T 6 s34_d_6:=lSF (nl:=13) (nx:=s34_x_5) (dH s34_P 1049 98 [0x2e4c9101001220e1c97705c9cc1400ccc925e085b910108b9550e12e11e1f3db2b2f3d2e0152ea1e95e111d21e0f3eb0b0f3e517575ec1e92288280114774b90,0xb924b92f3f1e00b70b00b00b70ca70e4b7cab70b70e0ca0f0540b10cae00588b9055b9880e1880baf3f40e0b98282812024774b900b904b9833b0e00400b0b0,0x25e085b903b9803550e3220300b00e220220e05e14b0b041b04b04b05475575e9131314433443b702d33f5b282813084774b900b924b923e0d3092023b2b2102,0x210e1b20e2b27700b2cf1cf0400cfb2088b985810505b9880e38810e2cf0e4180e0108282820124774b900b904b981e00e0202020290c6220e3c605b058b9b9,0x5088b0b00b0b02550018484003c6144883c641f40f402020b30e0f41f41030e222020022040e36630e22020242e04d9004022542445da554e025588505404b9b,0x95528b980242007e004b1b980b90220e1c50e010e080010e11f42f420880e0f43f430e1db454512342414dc45345f064414288b92402007e004b1b980b902200,0xf5c0b6002ebd92e0c300b6f13b6ddb60b6dc0c30b60e22e0b0525588b05b0e280b05b075755858585858da558f4400f440dbf060e428283f5d1b78b933474733,0xb90b900220e02828f5e1b981e1474711b90b900220210203010e0220e07e006c4090969006006560f5f5050664060588b9030188055b988060e11b6bc300b2d6,0xf140f140b60b206b10e3f14d70f1460e3c40b00bc0d60670e4c46640e22e461003220e367705b0e0408b0b025e085b910035500b980e12828f6033f61c732b7,0x2b933474733b90b9004802882122b94774b900b90840e0f6211f631e5f4500f45b2e101101001e0b21e001e10b20b20e31b11b10f15f16dedfb1e111b100b101,0x71701e1f0400f04011011001f0401e10e2c5080020c520800b38002b302080232831c822182c82318382318d481288d431]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6:=t16 s34_d_6
theorem s34_n_6:61=s34_d_6.length:=rfl
def s34_d_7_0:List (List Nat):=[[y1,y0,y2,y3,y0B,y4],[y1,y0,y2,y3,y4,y4K],[y9,y1,y0,y3,y4,yD],[yu,y9,y1,y0,y3,y4],[y9,y1,y0,y2,y3,y4,yC],[y0n,y1,y0,y2,y3,y4],[y2O,y1,y0,y2,y3,y4],[yu,y1,y0,yk,y3,y4],[y1,y0,yk,y2,y3,y4,yC],[y1,y0,y2,y3,y09,y4],[y1,y0,y2,y3,y4,y1U],[yu,yg,y1,y0,y3,y4],[yg,y1,y0,y2,y3,y4,yC],[y1,y0,y2,y3,y1s,y4],[y1,y0,y2,y3,y4,y4L],[yv,y1,y0,y3,y4,yD],[yu,yv,y1,y0,y3,y4],[yv,y1,y0,y2,y3,y4,yC],[yP,y0,y2,y3,yb,y4],[y1,y0O,y0,y2,y3,yb,y4],[y1,y0,y2,y3,yb,y4,y01],[y06,y1,y0,y2,y3,yb,y4],[yo,y1,y0,y2,y3,yb,y4],[y1,y0,y3,yb,y4,yD],[yu,y1,y0,y3,yb,y4],[y4M,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4,y1V],[ym,y0,y2,y3,y4,y00],[ym,y1,y0O,y0,y2,y3,y4],[ym,y1,y0,y2,y3,y4,y01],[y06,ym,y1,y0,y2,y3,y4],[ym,yo,y1,y0,y2,y3,y4],[ym,y1,y0,y3,y4,yD],[yu,ym,y1,y0,y3,y4],[y1,y0,y2,y3,y0v,y4],[y1,y0,y2,y3,yi,y4,y00],[yz,y1,y0,y2,y3,y4,y00],[y1,y0,y3,y4,y00,yD],[yu,y1,y0,y3,y4,y00],[y0C,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y19,y4],[yP,y1,y0,y2,y3,yi,y4],[yP,yz,y1,y0,y2,y3,y4],[yP,y1,y0,y3,y4,yD],[yP,yu,y1,y0,y3,y4],[y1,y0,y2,y3,y4N,y4],[y06,y1,y2,y3,yi,y4],[yu,y1,y0,y3,yi,y4],[y1X,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4,y4O],[yz,y1,y2,y3,y4,y01],[yz,y1,y0,y3,y4,yD],[yu,yz,y1,y0,y3,y4],[y1,y0,y2,y3,y18,y4],[yu,y1,y0,y3,y4,y01],[y2P,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4P,y4],[y06,y1,y0,y3,y4,yD],[y06,yu,y1,y0,y3,y4],[y1,y0,y2,y3,y0u,y4],[y1,y0,y3,y4,yD,yC],[yu,y1,y0,y3,y4,yC],[y1a,y1,y0,y2,y3,y4,yC],[y1W,y1,y0,y2,y3,y4,yC]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_0:LN true s34_T 7 s34_d_7_0:=lSF (nl:=61) (nx:=s34_x_6) (dH s34_P 4269 86 [0x2a212c92cc22022a220922ab72a201c91cc11001f00110301f00b70110cc00c9ccb1070b1c970c9f05ccd902e00e2106060121212b2242a2a224221224922114,0x1141e3441e14141e04b24b24414144b147174b11b1471441e0464b7112e512e0f052e0c32e012e012e1772722b2da2212eeb21edb2c9c9b215b25e0d25db5b15,0xb15e311d21e0ccd2ccd21b225e215e0d95e0ba5e015e015515e91ea31141d0d01146100b704402121062021dcf06c81e029291e3ccc9ccc911f001e1f0002990,0x1b720b13302b710b1b6b47707caf13b1b103301060601b4339ca9b6cab7090b7909b80ca3b6cab7030b730330b700b70b6b4cadd0e242334112413342114b147,0x474b14b733463b743313314964b89b891494134314131314341346464463b443431464135885133b01bcb0b1838b13bcb0bcb0ba3b635515581811585858585e,0x131ba1e1baba833dd8ba1183e08113ba1c8131e02828331d6bb313e043d04b700b730b5434603f15f1680330683e1b0b2b0b2b71b71e0b7b7232a2b02b02202,0x2d3220922d3b72a20b03b6b0d303033d31030b1330330b0b000b0d3b0b1070b1b670b6b4b0de02e000df0f4600106060123212b0242a2a224221224922114314,0x13131434131143413346464b0434b03f1744b1474b1471344613b7464b7332e05e0b05b15e31b0e01b0e425e235e0de5e0ba5e13f175e11b55e315e513131e23,0x31e0334d034b730df03b7b304402323062023f2cf1813c8129291313e0b0b2b0b231d31e03d319b61cfb2b29b809099b8203029909b801b21b211001b6110302,0xb6b70110cfcf00cfb2cfb1070b1b270b2f07cff08001100f090f0a001060601e24b2b24b89b8914941e0243421141141e3441e14142114b24b24414144b1474b,0x1471441e0464b71141e132e01e0f071e0c31e87171b22211221292921212b2b22b2b21edb2e111b28b11f011b181588511f011e0b0f01b0f011b218135e0811f,0x8811ba81e081e05581551585858581ea3114d014110f0901b7b3044081e0068011f19f2d11c8128281e3f1ab411b0b2b0b211f0a1e1f0a2a2a2ab02b0c02b70,0x2c7b7aab89e0b0cbcbb0c700c7b800b80c6c60b000c7b000b80c6f0bb0f0c02e00e210e01280920a8f47f47c50e0c50e1c100cbcd00b0c00e3108908100bd00f,0x48f481003d50e0600b20e5c6c6c2c2f02c2e0c6c62828001313d50d50e04b24b2f03f0db0cbb0cbb6f02b70b701441bd11843bd43811c1d5288200b0cbcbb0b7,0xb74bd13834813bd3d5c2c6c6c1c1d1c1e0c6c60013130d5d504b24b2f1bf1cc1d114412089802a0c200cbcd00b0c00e0f1d0e0b300108908100bd00f03f03b,0x30e0b30e0f03f03100300d50600b20e5292922c3229e22992f0b02cd9299c300c3910301930f03f1b0cdcbcbcd2e00e1c30c30010906019cd079709c0e05c088,0xc05b0c0c0b0c0c0b000bab0b18c08b1c0e19585855ba558ba8baba58d85f0c8ba00bad818381d830f0df1c05e00e2186068142094b702410343014b107470b10,0xb70a0201099b89b894964c70090494094664c700c704404006046460e0600bd2a2a2b024202c4224220224922014664c400c40f1e44600143410340060464600,0xb147674b16b10700600f1f01090b70b82e1a2a2b0a24a099210201aab84f49f494c400c40440b844b8400c404f0e4f0f04b044b040e1c4b704b702e00c520200,0xf2e2020010033001100b2b2006f200e2f1e0e01290b82020f4af4a00c50e1c100b6ce00b0b00e0f210e0b300f4bf4bb60e2c2c213314b6b2b6b2f0246f02c214,0x41212b643242f021144c2f02c2c244292900b60b60e0b6f10b0b6b0b6b70b70c1b64223d134d1132e099200b0b6b6b0b700b7b6b6c1c113314d1b2e0d146d1c1,0x1d1464d11144c1d1c1c1440e0b6b60f22f1120200f2f2020010b30033001100b2b6006bc0e3209b800220b600b6ce00b0b00e3b6b600b30e0b6b600b60e02e33,0x2e012292e062e012e1772722cef302e7c322f0e2e5cec300b60b6f220b6e10e1c3ce0b60ceb05b05e0b05f315b15b15e3b05b0e400b0e025e335e0155c05e065,0xe015e7ba55f0f5e0ba00ba0f10f110e223212b02b022022c8220922c8b72c8b52a0131b0110013110301330110b000bdb0b1070b1bd70b5b5b0b502e0010e010,0x10b30b70100282830bd0e03f641c413e21313434d733bcb2bcb211b70b7031b5434613f65f4c08338903e0bd28821141d7f23114613144101e0890811f66f4d0,0x10bd0e0f671e1c41e5b1b2b1b2b70b701bd23212992f0e9221221e226429913131441e0434133144314419c349499f2464462e04664647274b1586856436416,0x464646955878b147585858d85f0f8551558181e03131b54461e083813314416ba868ba6f255e0029901c4201f32303f3310b1d7f4e77076f34b1b10990106020,0x1b89b8969d79c40909909606d7d76c400c4066066006c406f246f250e060602a2a2b02b022022c7220922c7b72620b0f4ff4fb0c700c7bd10301bd30660b000c,0x7b0b1070b1bd706f26b0f3502e000606001090601001331bcb2b2bcb700b7232303202bd3f50bd30023290bd303f681c713e2434cb331e0441202bd1f3621210,0x1001e1b1b2b2b1b700b7bd129121141cbf27114b01314410e0bd10f691e1c71e12e332e012e0f262e0c32292e0727262e3f0b2e612e2613131b5446114431464,0x1b5644645b05e07575b15e335e015e0f355e0ba55655b05e04b0b041b04b04b04b025e3f0c5e611313144114411331d49d49d409099d4209029909b8d4b50131,0x3103033110301330110bd00bdf6ab1070b1f6b70b5e10011010e01010b30b70213131b231b6b21b7003b73e0133bcb2b2bcc100c130030330bc00b2300b20b23,0xe000110e210e01bce113e01bcba00ba3b1030b13bc3b631331ba00ba3503053d8033011ba01bae20131300b110e210303014203490241034b7014b107470b10b,0x703010103313314664c100c10464034314100304340340060463b443030060031e14b2b24c200c20440024942014114100101441001414101400b20414100b14,0x7174b11b10700600101030b7010110101011011013010e01e1bcb2b2bcc200c201101e1bc00b201e1011b21e00e11101b701e0021901121e00130101010101e0,0x770711b2f371e1c300c30110b2e11101e0c301e1011b21e00e1b2b20b20b2b1e00b1e01f38b1e10b1e900b1e01051d801151e001301010101e2ba00ba0110110,0x1e0ba01e10e21331f39b2b2f39c5c500f21c5f5120902f3a90b5b501b2f6c1bbb21100131103013b701b51bb0c500b2f39b1070b1b270b2b5e00011010e01010,0xb30b701464641341146464614b1474b1471e1f52f0df10f5214411543451e131e341e4441e0434ba11411021901120b11101e00b111770711b1b101301010101,0xe26b6b66c200c201101e201011011066006b601e10e0101013316b2b26c100c13203023903301b21b21100131103013b70110600b23b1070b1b270b23e000110,0x303001030301421341121e0411341134114b147474b21e1f53f1bf22f53114461b244b21131e241e3441b2114461b244b241b24b147474b1451341151e04113,0x411ba411464641341146464b21e2f54f1cf11f5414641e131e241e24641e0331bcb6b6bcb30f1d0b3b3f5520902f5690b5b5013b41b4310303311030b13301b4,0x1b50b300b3bcb1070b1b670b6b4bcb50011010e01010b30b7011331c300c30b54460644662090269100304401443110301330c31060166040601146606646070,0xb14746464364164060ba64664b1070b1471331ba00ba04406506056d8100ba0b54460110301330ba10ba010110baba0013314664b700b70440c8690044606202,0xc8f2866f2966b06b06bd6e0bd6e00013314664b700b70440c8620044c8809606f3b66f2a6e3bd6e0f3c6e0]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_1:List (List Nat):=[[y1,y1r,y0,y2,y3,y4,yC],[y1t,y1,y0,y2,y3,y4,yC]]
set_option maxHeartbeats 0 in
theorem s34_l_7_1:LN true s34_T 7 s34_d_7_1:=lSF (nl:=61) (nx:=s34_x_6) (dH s34_P 100 126 [0x1c8d41d61f2866f3b004614100b70440133610044106101e16b26b21161e163c83d4004634b700104401e03f1af2966f2a3600441303106336e131b31e03b3]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7:List (List Nat):=(s34_d_7_0 ++ s34_d_7_1)
theorem s34_l_7:LN true s34_T 7 s34_d_7:=(LNa s34_l_7_0 s34_l_7_1)
def s34_x_7:=t16 s34_d_7
set_option maxHeartbeats 0 in
theorem s34_n_7:66=s34_d_7.length:=by decide +kernel
def s34_d_8:List (List Nat):=[[y9,y1,y0,y2,y3,y4],[y1,y0,yk,y2,y3,y4],[yg,y1,y0,y2,y3,y4],[yv,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yb,y4],[ym,y1,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4,y00],[yP,y1,y0,y2,y3,y4],[y1u,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yi,y4],[yz,y1,y0,y2,y3,y4],[y1,y0O,y0,y2,y3,y4],[y1,y0,y2,y3,y4,y01],[y06,y1,y0,y2,y3,y4],[yo,y1,y0,y2,y3,y4],[y1,y0,y3,y4,yD],[yu,y1,y0,y3,y4],[y1,y0,y2,y3,y4,yC],[yY,y1,y0,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8:LN true s34_T 8 s34_d_8:=lSF (nl:=66) (nx:=s34_x_7) (dH s34_P 1452 54 [0x2aa1ab82b1b2a7727b2ab1bf2b3af052aab32a1d92a1b5aab42a1a2b22d22a2a2a211b21b21b41f001e1d2b2d2b21b2dad2db11dcf001aab43a9b49b8b4bc9b6,0x9a9a939a33aab63b63b43b43e2b6b137b673b1b4b33b4b4f063b33b53b43f133b4bcb6bcb63b6b4bcdd33d6f6d32aa3ab42b1b0727b0b12b3af152aab32a3f16,0x2a3b52a3ae0b42b02b02a2a2a23b03b6b0b43b43e2b0b6b0b6b0b6b4b0de33dff4639b4b41aa1b1b2717b2b11b3b8f171b8b8b31b81f2c1b81b51a9b4aab4ab2,0xb29a9a919a11b21b21b41b41e1f0ab2f01b21b2f18f01f0711f08f0a1a9a9ac09a9b8b3ab3aa9b39b3b3a9b8af099c0cdcdc0b3bebeb3b8bb9b49b8b8b4f19f2,0xdf1af0bb3cdc0b3b8b1979b1b87c0cdf0cc0f0dcdae0b3beb3beb8b59b8b8f1b9b82b3b32aab42aabb2b1b0a7727b0ab1bfaab82aaf1c2aab52a2a2ab02b0f6e,0x2b3aab3ab32af1d2aab0ceceb0b3bebeb3f1ef0ef0ff2eb0ceb0b3b0cef21b0f10ceb3beb3be2aa2a1b42a1bb2b1b0a7727b0ab1bf2b3af222aab31ab823212b,0x2b02a2ae0b52a1a131b013131e1b0f6fb0bd1b5b5b0b511b5b51a9a969a9a9b8af1d9aab56a9b89b8b86f23f236f1ff11f2ff1fb566b5b8bb9b49b8b8b46f23,0x6f1f66f306f3166b1979b167b566b5b8b39b89b3b8f4c6aa2aa2aab42aabb2b1b0727b0b12b3af4d2aab36ab82a2a2b02b02af092aa2a6ae0b5b0f27f27b0bdf,0x24f25bdb566b5b0f27b0bdb06f32b0f336b566b59b8b81b81b41b41bb1b1b8b87717b8b8b1bf1b3b8f4e1b8b8b31aa1331a9a9a9a91a9b8aab5131313131e1f3,0xcf70f71f3c1b5e111b5b51b433b4bcb6b6bcb3bebeb3b4a3b43ab4b83f11f243b63b4b6b43b3b4b3b4b43b33b3b333b43f343b3b6bcb3b6b1373b1b673b6b4bc,0xf263b4bbb43beb333b53b43f353b41abbb81b8bba1b3b3b1b1b2bb7717b1bbb1bfb4e01bb1f501bb1b51b4b41b1b2b2b1b3bebeb31f2ff251b1b2f721bbb11b3,0xb4b4b3b4b311f361bb1b1b2b1b2b1b2f37b1f3811beb311abbb8bba1b81331f20b2b2f20c5f19f1ec51b5b511bbbb1b1b2bb7717b2bbb1bf1b3bbf511bbc5b31,0xb4b41b2f731bbb213131b4b51bb1b4c5b2f20b21b2b5e011b5c5113316b6b66c2f2df0ec216611a3b43a1b8131313b41f3631b4b51b41b41b4b46b66b616b46f,0x3a11b1373b11716611b33b43b31f551bbb41a3b81b83a1bbbb1b1b2717b2b11b33f561bb3b31b4b413316b2b26c1f1af0fc116611b21b213f341bb31bb1b41b4,0xb56b26b21b2f286f29116611ab4b81b4b4a1b4b41b1b6b47717b6b4b1bf1b3b4f3b1b4b3b31b4bb1331bcb6b6bcb3f0bf2eb31b5b5113b41b4313131b41b41b4,0xb5b3b6bcb31b6b4bcb511b5b31dab4b4f18f2bf0cf21f2bb5f30f32b57e1f2bb4f37b4b5b4f28b47e1b5f2af2bb57e2bf7b1bfb1bfb1bfbfb1bfbfb1bfb1bf7e,0xdbdddef07f12f0df10f12b5f31f33b5f12f26f38f12b5f3af29b5b5f57f12b5dcd6dff086d0d06b3bebeb3b566b5f74a6b86af75b86d0d06b3bebeb3b566b5f,0x76bb6b46bbf77b4b3d06b366f2a6f5766b1676b167b3b3b5b3b3b5e2b3e01ab5b81b8b5a1bb1b41b41bb1b1b5b57717b5b5b1bfb5b5be1b3b31331f58f59f59f,0x58b3bebeb31b5b51131313131e1b3bebeb31b5e111b3b5b5b3b3b5]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_x_8:=t16 s34_d_8
theorem s34_n_8:20=s34_d_8.length:=rfl
def s34_d_9:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_9:LN true s34_T 9 s34_d_9:=lSF (nl:=20) (nx:=s34_x_8) (dH s34_P 42 88 [0xf05d9dadbbf77bfbedcf06bef13ddd6f15bf77bfbef16debedff17f2cf18bf7bf7bf7f07bff087bef09bef19]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 10:=lSr s34_B s34_l_9 (by decide +kernel)

def s35_T:=0x8682868286828682
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[(52428,4,[0,2,3],false),(3855,4,[3,0,1],false),(255,4,[0,1,2],false),(65280,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zC (mS (w:=2) s35_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s35_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s35_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s35_B s13_B s13_L (by decide +kernel)) (zN))))
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,1),(3,0,3)]),(0,[(1,0,2),(2,3,1)]),(1,[(1,0,1),(0,3,2)]),(1,[(3,0,2),(1,1,3)]),(0,[]),(2,[(0,0,1),(2,0,2)]),(0,[(3,0,2)]),(2,[(2,0,1)]),(1,[(3,1,0)]),(2,[(0,0,2)]),(3,[(1,0,1),(2,3,2)]),(3,[(2,2,0),(3,3,1)]),(2,[(0,0,1)]),(3,[(2,0,1)]),(3,[(0,0,1)]),(0,[(1,0,2)]),(2,[(2,0,2)]),(1,[(1,0,1)]),(3,[(2,0,2)]),(1,[(3,0,2)]),(0,[(1,1,2)]),(1,[(0,2,0)]),(3,[(1,0,1)]),(3,[(2,2,0)]),(2,[]),(3,[(3,0,1)]),(1,[]),(3,[(1,0,2)]),(3,[(2,1,2)]),(0,[(3,1,2)]),(3,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[1,7,9,10,15],[0,2,3,4,5,6,8,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[2,128,512,1024,32768]
def s35_QM:List Nat:=[1,4,8,16,32,64,256,2048,4096,8192,16384]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 31 31 2047 5 11 2048 17600780175361 0x7fffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[[4,7,8,10,13,24,26,6,1,2,31,12,16,33,32,39],[42,34,35,36,37,40,45,38,41,43,44,17,18,48,46,15],[51,0,14,47,49,55,56,19,20,21,5,52,53,57,58,61],[25,27,30,3,50,54,59,60,62,63,64,65,66,28,29,9],[11,22,23,67,68]]
def s35_d_1:List (List Nat):=[[y4Q,y1Y],[y1Z,y4R]]
set_option maxHeartbeats 0 in
theorem s35_l_1:LN true s35_T 1 s35_d_1:=lSF (nl:=0) (nx:=[]) (dH s35_P 0 0 []) s35_cfg (LN0 true s35_T 0) rfl rfl (by decide +kernel)
def s35_x_1:=t16 s35_d_1
theorem s35_n_1:2=s35_d_1.length:=rfl
def s35_d_2:List (List Nat):=[[y9,y2,y2Q],[y9,y2R,y2],[yc,y1F,y0],[y0r,y9,y1],[y9,y1Y,y0s],[y0r,y9,y0s],[y0r,y9,y2],[y0r,y9],[yc,y2S,y0],[yc,y0D,y1],[yc,y0D,y0t],[yc,y0D,y0],[yc,y0D],[yc,y1Z,y0t],[y1v,y0j,y2],[y0j,y0,yN]]
set_option maxHeartbeats 0 in
theorem s35_l_2:LN true s35_T 2 s35_d_2:=lSF (nl:=2) (nx:=s35_x_1) (dH s35_P 10 13 [0xc6889a8d89b39]) s35_cfg s35_l_1 s35_n_1 rfl (by decide +kernel)
def s35_x_2:=t16 s35_d_2
theorem s35_n_2:16=s35_d_2.length:=rfl
def s35_d_3:List (List Nat):=[[y9,yl,y2,yn],[yc,yf,y9,y3],[yc,y9,yl,y2],[yc,ye,y9,y0],[y9,y1,y0s,y2],[y9,y0s,y2],[y9,y1,y2,yS],[y1F,y1,y0,y2],[ye,y1,y0,y0z],[yv,y1v,y1,y2],[yc,ye,yv,y0],[y2S,y1,y0,y2],[y1,y0,yN,yn],[y1,y0N,yl,y2],[y1,y0,y2,y2Q],[y1,y0,y2R,y2],[yc,y1,y0t,y0],[yc,y0t,y0],[yc,y1,y0l,y0],[y1,y0,y2,y4S],[y4T,y1,y0,y2],[yf,y1v,y1,y2],[yf,y1,y0,yN],[y1,y4U,y0,y2],[yh,y0j,y0,y2],[yh,y0b,y0,y2],[y1,y0,y1Y,y0s],[y0r,y1,y0,y0s],[y0r,y1,y0,y2],[y0r,y1,y0],[y4V,y1,y0,y2],[y0D,y1,y0t,y2],[y0D,y1,y0,y2],[y0D,y1,y2],[y1Z,y1,y0t,y2],[y1,y0,y4W,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3:LN true s35_T 3 s35_d_3:=lSF (nl:=16) (nx:=s35_x_2) (dH s35_P 72 115 [0xa0cfb3cfb2cf7b671b7ab8b9bca9b28b498b49a98b382ba2f04bdb5bebfb4b4c6bbc3c6bbc3b798b838b9b68bc88c6bd9f05b599ba9be9bf8d8]) s35_cfg s35_l_2 s35_n_2 rfl (by decide +kernel)
def s35_x_3:=t16 s35_d_3
theorem s35_n_3:36=s35_d_3.length:=rfl
def s35_d_4:List (List Nat):=[[yv,y9,y1,y2,y3],[y1,y0,y2,yO,y3],[y0e,y1,y0,y2,y3],[y0k,y9,y1,y0,y2],[y9,y0,y2,yn,y3],[yc,y9,y0,y2,y3],[yh,y9,y1,y0,y2],[yf,y9,y1,y2,y3],[y9,y1,yl,y2],[ye,y9,y1,y0,y2],[y1,y0,y2,y0z,y3],[y4X,y1,y0,y2,y3],[y4Y,yv,y1,y0,y2],[yv,y0,y2,yn,y3],[yc,yv,y0,y2,y3],[yv,yh,y1,y0,y2],[ye,yv,y1,y0,y2],[yc,y1,y0,yn,y3],[yh,y1,y0,y2,yn],[y1,y0N,y0,y2,y3],[y1,yl,y0,y2,yn],[y2B,y1,y0,y2,yn],[y1,yW,y0,y2,y3],[yc,y1,y0,y2,y1K],[yc,yh,y1,y0,y2],[yc,yf,y1,y0,y3],[yc,y1,yl,y0,y2],[yc,ye,y1,y0],[y1v,y1,y0,y2],[y1,y0,y2,yN],[yf,yh,y1,y0,y2],[y1,y0j,y0,y2,y3],[y0b,y1,y0,y2,y3],[y05,yf,y1,y0,y2],[y1,y0,y0s,y2],[y1,y0,y2,yS],[y1,y0t,y0,y2],[y1,y0l,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4:LN true s35_T 4 s35_d_4:=lSF (nl:=36) (nx:=s35_x_3) (dH s35_P 196 57 [0xb031313b0a0b3b2b64b02b02b300c7b043b0b7b0b8b0b0ab2b9b0bc1b0b6b413133c4bab0200bd73ba1b5b42bd0b1be3131bfabb1bf0c0be3b1133b1c0b100b,0x1b3c31b2b1c1443b122b1c8c2b1e0c9b6bd7317d9c57ba7d0be2322d1dac51e0c5cacbd0d17ca201331cb3cccdceb7c4b8c4c4714f0643c4d2bbd3dbdcb9cdbb,0xd4cdcd431e1c0c0c8c0c2dddedff00b5c03f0744f01b5ccc91143cccc]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4:=t16 s35_d_4
theorem s35_n_4:38=s35_d_4.length:=rfl
def s35_d_5:List (List Nat):=[[y9,y1,y0,y2,y3],[yv,y1,y0,y2,y3],[y1,y0,y2,yn,y3],[yc,y1,y0,y2,y3],[yh,y1,y0,y2],[yf,y1,y0,y2,y3],[y1,yl,y0,y2],[ye,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s35_l_5:LN true s35_T 5 s35_d_5:=lSF (nl:=38) (nx:=s35_x_4) (dH s35_P 223 70 [0xa02b3b221c7343b6150e0ab7b8c7b90bc0b0b400c7ba00a02bdb52be153d5341a0e0bfbbd5c300d5c8b7bf62c22e0d6c9d90b50c5d6c1c2661d6343d01522b,0x200d1c261c1343da15b8bb2c262c1ca6cbd2c1b1c16b1d34e015775db15dc152b977c32c9ca227d47b2ddb5de20e0df153f02341bc06cbf02d420e36615f0051,0x50b40e1cec5d2ce04015f0115ce0e115f0815515515f094e0baf03f03c826e0d322662]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5:=t16 s35_d_5
theorem s35_n_5:8=s35_d_5.length:=rfl
def s35_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s35_l_6:LN true s35_T 6 s35_d_6:=lSF (nl:=8) (nx:=s35_x_5) (dH s35_P 30 40 [0xa00b36b2b6654d745b760b805b904d7054d745bc]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 7:=lSr s35_B s35_l_6 (by decide +kernel)

def s36_T:=0x1efa1efa1efa1efa
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(65280,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=zC (mS (w:=0) s36_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s36_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=8) s36_B s3_B s3_L (by decide +kernel)) (zN)))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,4096]
def s36_QM:List Nat:=[1,4,256,8192,16384,32768]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[0,1,2]]
def s36_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s36_l_5:LN true s36_T 5 s36_d_5:=lSF (nl:=0) (nx:=[]) (dH s36_P 6 9 [3944637154]) s36_cfg (LN0 true s36_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 6:=lSr s36_B s36_l_5 (by decide +kernel)

def s37_T:=0x8786878a8786878a
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:List SD:=[(16711935,7,[0,1,2,4],false),(65535,7,[0,1,2,3],false),(202116108,4,[3,4,0],false),(43690,4,[3,2,1],true),(983055,4,[0,1,4],false),(65280,4,[2,0,1],true),(4294901760,7,[0,1,2,3],false),(2857740885,7,[0,1,2,4],false),(252645135,6,[3,4,0,1],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=zC (mS (w:=0) s37_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s37_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=2) s37_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s37_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s37_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=8) s37_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=16) s37_B s30_B s30_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s37_B s35_B s35_L (by decide +kernel)) (zC (mS (w:=0) s37_B s36_B s36_L (by decide +kernel)) (zN)))))))))
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,1),(1,4,2),(2,0,2)]),(2,[]),(3,[]),(1,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(1,4,2)]),(1,[(0,0,1),(2,4,2)]),(0,[(0,0,1),(2,4,2)]),(0,[(0,0,1),(1,0,2)]),(0,[(0,0,1),(2,0,2)]),(1,[(0,0,1),(2,0,2)]),(0,[(0,0,1),(1,1,2)]),(0,[(0,0,1),(2,1,2)]),(3,[(1,1,0)]),(4,[]),(5,[]),(1,[(0,0,1),(1,2,3)]),(5,[(0,1,2)]),(6,[(0,0,1),(1,2,3)]),(0,[(3,0,1),(1,4,2)]),(0,[(3,0,1),(2,0,2)]),(5,[(3,1,2)]),(6,[(3,0,1),(1,2,3)]),(0,[(1,0,2),(0,1,4)]),(0,[(2,0,2),(3,4,1)]),(0,[(1,1,2),(0,0,4)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(6,[(0,0,1)]),(0,[(1,0,1)]),(7,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(6,[(3,0,1)]),(0,[(1,0,2)]),(6,[(1,0,2)]),(0,[(2,0,2)]),(8,[]),(1,[(2,0,2)]),(6,[(2,0,2)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,1,2)]),(1,[(1,2,3)]),(6,[(1,2,3)]),(1,[]),(6,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[1,3,7,8,9,10,15,17,18,23,24,25,26,31],[0,2,4,5,6,11,12,13,14,16,19,20,21,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[2,8,128,256,512,1024,32768,131072,262144,8388608,16777216,33554432,67108864,2147483648]
def s37_QM:List Nat:=[1,4,16,32,64,2048,4096,8192,16384,65536,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 49 49 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[2,3,0,15,18,1,13,26,27,38,28,9,5,14,11,12],[37,52,54,31,49,53,41,43,8,55,33,50,51,4,6,56],[16,19,25,39,42,44,7,17,20,57,35,23,24,58,60,34],[61,36,45,46,47,48,10,21,22,29,30,32,59,62,63,64],[65,40,66]]
def s37_d_5:List (List Nat):=[[y0e,y1,y0,yO,y3,y4],[yc,y9,y0,yO,y3,y4],[yf,y9,y1,yO,y3,y4],[yc,y1,y0,yO,y3,y4],[y9,y1,yW,y2,y3,y4],[y0e,y1,yW,y2,y3,y4],[yc,y9,yW,y2,y3,y4],[y2j,y9,y1,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_5:LN true s37_T 5 s37_d_5:=lSF (nl:=0) (nx:=[]) (dH s37_P 5 6 [2425568]) s37_cfg (LN0 true s37_T 4) rfl rfl (by decide +kernel)
def s37_x_5:=t16 s37_d_5
theorem s37_n_5:8=s37_d_5.length:=rfl
def s37_d_6:List (List Nat):=[[y9,y1,y0,y2,yO,y3,y4],[y1,y0,y2,yO,y3,y4],[y0e,y9,y1,y0,y2,y3,y4],[y0e,y1,y0,y2,y3,y4],[y9,y0,y2,yn,y3,y4],[yc,y9,y1,y0,y2,y3,y4],[yc,y9,y0,y2,y3,y4],[y9,y1,y2,ya,y3,y4],[yf,y9,y1,y2,y3,y4],[y9,y1,y0,y2,yx,y4],[y1,y0,y2,y0z,y3,y4],[yc,yv,y0,y2,y3,y4],[yv,y1,y0,y2,yx,y4],[y1,y0N,y0,y2,y3,y4],[y0e,yc,y1,y0,y2,y3,y4],[yc,y1,yW,y0,y2,y3,y4],[y1,yW,y0,y2,y3,y4],[y0K,y1,y0,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6:LN true s37_T 6 s37_d_6:=lSF (nl:=8) (nx:=s37_x_5) (dH s37_P 299 38 [0xb90c000c101c20b60eab90e12b1b125c2c25b1c200bab90c300b70b902cbcb25c3c350e3cbc310e6100bd0110e010e11bdbd10e2bab6001e00e5be10b0b0100,0xc00e2b005db050e1b0b00e1c40e31b3b30e4b305105b3b30e010e010e1b4051050e0c10e2b4b40e1b4b40060e2b233b26c5c560e0600cccc0e0cc06c50e0b100,0x4c51010eb10e123325115c610e110cdcd10e6cd10060e2636b26e20e26dc0e0c600dd60e2110e2233251150e0d00110e3d0100b60b70b70e0be0e1ba0b70e223,0x3254450e5d1d10e7233254450e1c7c70e3c7c7]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6:=t16 s37_d_6
theorem s37_n_6:18=s37_d_6.length:=rfl
def s37_d_7:List (List Nat):=[[y9,y1,y0,y2,y3,y4],[y1,y0,yk,y2,y3,y4],[yg,y1,y0,y2,y3,y4],[yv,y1,y0,y2,y3,y4],[y1,y0,y2,yn,y3,y4],[yc,y1,y0,y2,y3,y4],[y1,y0,y2,ya,y3,y4],[yf,y1,y0,y2,y3,y4],[y1,y0,y2,yx,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_7:LN true s37_T 7 s37_d_7:=lSF (nl:=18) (nx:=s37_x_6) (dH s37_P 477 26 [0xe01e000b9c0c1b600b127373b12114e111010e01101bab7be0b117e01e200c40ce0b107e00181804a0107d20b1704a018147b117010e310e21e50ef8020e030,0x200180e11a0eb11de1e00070e92003df0e1220e14a0e1180e210e2b81b81e20e7b80e01f000ee1b8e01b80e0117001f01110012131e021e70e01001e0d301e1b,0xf1e20e1c60bf01101d400bfd50c6bf01d401e1bf1e1ba0011010110e21e50e11f02001100bd0cf01101d601b510b290bdcf01d601e021e03121e7cf1e00e0f03,0xb60e1f04f051e0b02b53b53b0211c84c8411b7be001d30011010b01b51e20e1b00b501c80c8f0600b290b0b50990191b5b5b01b50c40e6f070e21b3bbbbb3c9e,0x10ef2120e030200180e14a00b3bbbbb3bbbb0b60e010e620e030200180e14a0e0ce0e5b4bcbcb4cae10efb0b4bcbcb4bcbcd200d50990b233b234430e1b20303,0xd704d802e0049039b23d8b23d7]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7:=t16 s37_d_7
theorem s37_n_7:9=s37_d_7.length:=rfl
def s37_d_8:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_8:LN true s37_T 8 s37_d_8:=lSF (nl:=9) (nx:=s37_x_7) (dH s37_P 39 56 [0xb9c0c1b69bab792e18aa89bec492e18d9aada822ce2e08adaa8d92e3]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 9:=lSr s37_B s37_l_8 (by decide +kernel)

def s38_T:=0x8bfc8bfc8bfc8bfc
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=zC (mS (w:=0) s38_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s38_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s38_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s38_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s38_B s18_B s18_L (by decide +kernel)) (zN)))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1),(3,0,2)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(2,[]),(3,[]),(1,[(3,0,2)]),(0,[]),(1,[]),(4,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[4,8,16,32,64,128,256,512,2048,32768]
def s38_QM:List Nat:=[1,2,1024,4096,8192,16384]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 10 10 63 10 6 64 0x41041041041041 0xfffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[0,2,4,10,11,7,8,9,1,3,5,6,12]]
def s38_d_3:List (List Nat):=[[y1,yl,ya,y3],[yw,y1,ya,y3]]
set_option maxHeartbeats 0 in
theorem s38_l_3:LN true s38_T 3 s38_d_3:=lSF (nl:=0) (nx:=[]) (dH s38_P 3 3 [8]) s38_cfg (LN0 true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3:=t16 s38_d_3
theorem s38_n_3:2=s38_d_3.length:=rfl
def s38_d_4:List (List Nat):=[[y1,y0,ya,y3],[y1,yl,y0,y2,y3],[yw,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s38_l_4:LN true s38_T 4 s38_d_4:=lSF (nl:=2) (nx:=s38_x_3) (dH s38_P 20 22 [0xe110101923401a2310b04]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4:=t16 s38_d_4
theorem s38_n_4:3=s38_d_4.length:=rfl
def s38_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s38_l_5:LN true s38_T 5 s38_d_5:=lSF (nl:=3) (nx:=s38_x_4) (dH s38_P 27 30 [0x5101601010510162232e0477b12e1]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 6:=lSr s38_B s38_l_5 (by decide +kernel)

def s39_T:=0xeac8eac8eac8eac8
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:List SD:=[]
theorem s39_Z_ok:∀ s∈s39_Z,SP true s39_R s39_T s:=zN
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s39_tp:TP true s39_R s39_T s39_t:=mTP (cG s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:List Nat:=[8,64,128,512,2048,8192,16384,32768]
def s39_QM:List Nat:=[1,2,4,16,32,256,1024,4096]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s39_cfg:DC true s39_R s39_T s39_E s39_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s39_PM s39_QM s39_C16 s39_K16:=mDC s39_B s39_tp (by decide +kernel)
def s39_P:List (List Nat):=[]
def s39_d_3:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s39_l_3:LN true s39_T 3 s39_d_3:=lSF (nl:=0) (nx:=[]) (dH s39_P 0 0 []) s39_cfg (LN0 true s39_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 4:=lSr s39_B s39_l_3 (by decide +kernel)

def s40_T:=0xe8e8e8e8e8e8e8e8
def s40_R:List Nat:=[0,1,2]
def s40_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s40_B:bOK s40_T s40_R s40_E=true:=by decide +kernel
def s40_Z:List SD:=[]
theorem s40_Z_ok:∀ s∈s40_Z,SP true s40_R s40_T s:=zN
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s40_t:Tb:=(s40_C.map (mC true s40_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s40_tp:TP true s40_R s40_T s40_t:=mTP (cG s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM:List Nat:=[8,32,64,128]
def s40_QM:List Nat:=[1,2,4,16]
def s40_C16:=t16 s40_t.cuts
def s40_K16:=t16 (s40_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s40_cfg:DC true s40_R s40_T s40_E s40_t 0 0 15 4 4 16 4369 65535 s40_PM s40_QM s40_C16 s40_K16:=mDC s40_B s40_tp (by decide +kernel)
def s40_P:List (List Nat):=[]
def s40_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s40_l_3:LN true s40_T 3 s40_d_3:=lSF (nl:=0) (nx:=[]) (dH s40_P 0 0 []) s40_cfg (LN0 true s40_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L:Lw true s40_R s40_T 4:=lSr s40_B s40_l_3 (by decide +kernel)

def s41_T:=0x26e026e026e026e
def s41_R:List Nat:=[0,1,2,3]
def s41_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B:bOK s41_T s41_R s41_E=true:=by decide +kernel
def s41_Z:List SD:=[(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(61680,4,[0,1,3],false),(255,4,[0,1,2],false),(43605,4,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s41_Z_ok:∀ s∈s41_Z,SP true s41_R s41_T s:=zC (mS (w:=1) s41_B s40_B s40_L (by decide +kernel)) (zC (mS (w:=0) s41_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=4) s41_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s41_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s41_B s2_B s2_L (by decide +kernel)) (zN)))))
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(2,[(2,0,2)]),(3,[(0,2,1)]),(2,[(2,1,2)]),(4,[]),(2,[(1,1,2)])]
def s41_t:Tb:=(s41_C.map (mC true s41_Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp:TP true s41_R s41_T s41_t:=mTP (cG s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM:List Nat:=[2,4,8,32,64,512]
def s41_QM:List Nat:=[1,16,128,256,1024,2048,4096,8192,16384,32768]
def s41_C16:=t16 s41_t.cuts
def s41_K16:=t16 (s41_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s41_cfg:DC true s41_R s41_T s41_E s41_t 12 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s41_PM s41_QM s41_C16 s41_K16:=mDC s41_B s41_tp (by decide +kernel)
def s41_P:List (List Nat):=[[0,1,2,3,12,13,15,17,10,14,16,21,6,22,18,5],[19,20,24,41,9,4,7,23,25,26,28,29,30,31,32,35],[11,46,8,27,33,34,36,37,38,39,40,42,43,44,45,47],[48,49]]
def s41_d_2:List (List Nat):=[[y20,yg,yj],[yg,y2T,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_2:LN true s41_T 2 s41_d_2:=lSF (nl:=0) (nx:=[]) (dH s41_P 0 0 []) s41_cfg (LN0 true s41_T 1) rfl rfl (by decide +kernel)
def s41_x_2:=t16 s41_d_2
theorem s41_n_2:2=s41_d_2.length:=rfl
def s41_d_3:List (List Nat):=[[yg,y03,y2,y3],[yg,yj,y0d,y3],[yg,y03,yj,y3],[yg,yj,y3,yi],[yz,yg,yj,y3],[ym,yz,yg,y2],[y20,y1,y0,y2],[y20,yj,y1,y0],[y2T,y1,y0,y3],[yj,y0E,y0,y3],[ym,yz,yc,y0],[y1,y0,y2F,y3],[yz,y1,y0,y0w],[y4Z,y1,y0,y3],[y50,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_3:LN true s41_T 3 s41_d_3:=lSF (nl:=2) (nx:=s41_x_2) (dH s41_P 4 4 [17733]) s41_cfg s41_l_2 s41_n_2 rfl (by decide +kernel)
def s41_x_3:=t16 s41_d_3
theorem s41_n_3:15=s41_d_3.length:=rfl
def s41_d_4:List (List Nat):=[[yg,y9,y0,y2,y3],[y1,y0,y2,y3,y0B],[y9,y1,y2,y3,yi],[yz,y9,y1,y2,y3],[y1,y0,y2,y3,y09],[yg,yj,y0,y2,y3],[yg,yj,y0,y3],[ym,yg,y0,y2,y3],[yg,y1,y2,y3,yi],[yz,yg,y1,y2,y3],[y1,y0,y0d,y2,y3],[y03,y1,y0,y2,y3],[y1,y0,y2,y3,y21],[yj,y1,y0,y0d,y3],[y03,yj,y1,y0,y3],[yj,y1,y0,y3,y21],[yj,y1,y0,y3,yi],[yz,yj,y1,y0,y3],[ym,yc,y0,y3],[yc,y1,y0,y3,yi],[yz,yc,y1,y0,y3],[y1,y0,y22,y2,y3],[y1,y23,y0,y2,y3],[ym,yz,y1,y0,y2],[y1m,y1,y0,y2,y3],[y1,y0,y2,y3,y2U],[yp,y1,y0,y2,y3],[y1,y0,y2,y3,yE],[y1w,y1,y0,y2,y3],[yz,y1,y0,y2,yi],[y1,y0,y0w,y3,yi],[y1,y0,y0w,y3],[y0f,y1,y0,y3,yi],[y0E,y1,y0,y2,y3],[yz,yr,y1,y0,y2],[y1x,y1,y0,y2,y3],[y1,y0,y0P,y2,y3],[y1,y2V,y0,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_4:LN true s41_T 4 s41_d_4:=lSF (nl:=15) (nx:=s41_x_3) (dH s41_P 95 118 [0x12002242200596a37306a7103b3204ba101502b4b5029ba11b660b0ab1100bbb1b1b22bcb2032107b201101120b72b71bd11c7b71b02b90120be1]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4:=t16 s41_d_4
theorem s41_n_4:38=s41_d_4.length:=rfl
def s41_d_5:List (List Nat):=[[y9,y1,y0,y2,y3],[yg,y1,y0,y2,y3],[yj,y1,y0,y2,y3],[yj,y1,y0,y3],[yc,y1,y0,y3],[ym,y1,y0,y2,y3],[y1,yq,y0,y2,y3],[y7,y1,y0,y2,y3],[y1,y0,y2,y3,yi],[yz,y1,y0,y2,y3],[yr,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_5:LN true s41_T 5 s41_d_5:=lSF (nl:=38) (nx:=s41_x_4) (dH s41_P 227 47 [0x40e0122135830040e09640e012213a8340e17b30e0b5b6b0101b21bc001b713070e0120122112120201bd1be1c81b40e1b30e2b4bfc0b40202e50e5c10b1c2c3,0xb1308c98ca12210e0b50e0bbc130e03c410cb012121e0cc1321e12100cd121e0ce13121121219b6bfc2cf080c5c533b83e01d0d1212d223b8800d3331221b836,0xb0c0c33c4b9b93b83e0c6100d41d51d61e0212213c61e02]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5:=t16 s41_d_5
theorem s41_n_5:11=s41_d_5.length:=rfl
def s41_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_6:LN true s41_T 6 s41_d_6:=lSF (nl:=11) (nx:=s41_x_5) (dH s41_P 26 31 [0x40509602a03070b322b53b6b0332b22]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L:Lw true s41_R s41_T 7:=lSr s41_B s41_l_6 (by decide +kernel)

def s42_T:=0x99e899e899e899e8
def s42_R:List Nat:=[0,1,2,3]
def s42_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s42_B:bOK s42_T s42_R s42_E=true:=by decide +kernel
def s42_Z:List SD:=[(61680,5,[0,1,3],false),(21845,4,[2,3,1],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(13107,4,[2,3,0],false)]
set_option maxHeartbeats 0 in
theorem s42_Z_ok:∀ s∈s42_Z,SP true s42_R s42_T s:=zC (mS (w:=4) s42_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s42_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s42_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s42_B s40_B s40_L (by decide +kernel)) (zC (mS (w:=0) s42_B s8_B s8_L (by decide +kernel)) (zN)))))
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,2,0)]),(2,[]),(1,[(2,0,1)]),(3,[]),(2,[(1,0,2)]),(2,[(1,1,2)]),(1,[]),(4,[]),(0,[(1,0,1)]),(4,[(2,0,1)])]
def s42_t:Tb:=(s42_C.map (mC true s42_Z),[],[[]],[3,5,6,7,8,11,12,15],[0,1,2,4,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s42_tp:TP true s42_R s42_T s42_t:=mTP (cG s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM:List Nat:=[8,32,64,128,256,2048,4096,32768]
def s42_QM:List Nat:=[1,2,4,16,512,1024,8192,16384]
def s42_C16:=t16 s42_t.cuts
def s42_K16:=t16 (s42_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s42_cfg:DC true s42_R s42_T s42_E s42_t 11 11 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s42_PM s42_QM s42_C16 s42_K16:=mDC s42_B s42_tp (by decide +kernel)
def s42_P:List (List Nat):=[[4,0,2,1,8,3,11,7,12,14,13,6,5,9,15,17],[19,16,18,10]]
def s42_d_3:List (List Nat):=[[yr,y1,y0,y14],[y1,y0,y2W,y3],[yr,yB,y1,y0],[yr,y08,y1,y0]]
set_option maxHeartbeats 0 in
theorem s42_l_3:LN true s42_T 3 s42_d_3:=lSF (nl:=0) (nx:=[]) (dH s42_P 2 2 [17]) s42_cfg (LN0 true s42_T 2) rfl rfl (by decide +kernel)
def s42_x_3:=t16 s42_d_3
theorem s42_n_3:4=s42_d_3.length:=rfl
def s42_d_4:List (List Nat):=[[y1,y0,y1l,yk,y3],[y1,y0,y2,y3,y14],[y0n,y1,y0,y2,y3],[yr,y1,y0,yk,y3],[y1,y0,y2,yb,yi],[yB,y1,y0,y2,y3],[yr,y1,y0,yb],[y08,y1,y0,y2,y3],[yr,y1,y0,yi]]
set_option maxHeartbeats 0 in
theorem s42_l_4:LN true s42_T 4 s42_d_4:=lSF (nl:=4) (nx:=s42_x_3) (dH s42_P 31 34 [0x3162121285603ab1511506a9b0b0116900]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_x_4:=t16 s42_d_4
theorem s42_n_4:9=s42_d_4.length:=rfl
def s42_d_5:List (List Nat):=[[y1,y0,yk,y2,y3],[y1,y0,y2,y3,yb],[y1,y0,y2,y3,yi],[yr,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s42_l_5:LN true s42_T 5 s42_d_5:=lSF (nl:=9) (nx:=s42_x_4) (dH s42_P 82 101 [0x3773474336221b211208a0b293030e0b30484b600b10b4212133b30383b70040e2b00b52121042e51e0595b850b450e1b50e0]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_x_5:=t16 s42_d_5
theorem s42_n_5:4=s42_d_5.length:=rfl
def s42_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s42_l_6:LN true s42_T 6 s42_d_6:=lSF (nl:=4) (nx:=s42_x_5) (dH s42_P 20 23 [0x76741e108701e10a401e191]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L:Lw true s42_R s42_T 7:=lSr s42_B s42_l_6 (by decide +kernel)

def s43_T:=0x8b408b408b408b4
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s43_B:bOK s43_T s43_R s43_E=true:=by decide +kernel
def s43_Z:List SD:=[(52428,5,[2,3,0],true),(3855,4,[1,0,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(255,4,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem s43_Z_ok:∀ s∈s43_Z,SP true s43_R s43_T s:=zC (mS (w:=2) s43_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s43_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s43_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=1) s43_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s43_B s0_B s0_L (by decide +kernel)) (zN)))))
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[(1,1,2)]),(3,[]),(4,[]),(0,[]),(2,[])]
def s43_t:Tb:=(s43_C.map (mC true s43_Z),[],[[]],[2,4,5,7,11],[0,1,3,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s43_tp:TP true s43_R s43_T s43_t:=mTP (cG s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM:List Nat:=[4,16,32,128,2048]
def s43_QM:List Nat:=[1,2,8,64,256,512,1024,4096,8192,16384,32768]
def s43_C16:=t16 s43_t.cuts
def s43_K16:=t16 (s43_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s43_cfg:DC true s43_R s43_T s43_E s43_t 7 7 2047 5 11 2048 17600780175361 0x7fffffffffffff s43_PM s43_QM s43_C16 s43_K16:=mDC s43_B s43_tp (by decide +kernel)
def s43_P:List (List Nat):=[[0,1,3,4,5,2,6,7]]
def s43_d_5:List (List Nat):=[[y1,y0,y2,y3,yx]]
set_option maxHeartbeats 0 in
theorem s43_l_5:LN true s43_T 5 s43_d_5:=lSF (nl:=0) (nx:=[]) (dH s43_P 17 19 [0x1552520e31e031311]) s43_cfg (LN0 true s43_T 4) rfl rfl (by decide +kernel)
def s43_x_5:=t16 s43_d_5
theorem s43_n_5:1=s43_d_5.length:=rfl
def s43_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s43_l_6:LN true s43_T 6 s43_d_6:=lSF (nl:=1) (nx:=s43_x_5) (dH s43_P 26 26 [0x44002412613262104030401713]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L:Lw true s43_R s43_T 7:=lSr s43_B s43_l_6 (by decide +kernel)

def s44_T:=0x9aca32009aca32
def s44_R:List Nat:=[0,1,2,3,4]
def s44_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s44_B:bOK s44_T s44_R s44_E=true:=by decide +kernel
def s44_Z:List SD:=[(4042322160,7,[4,3,0,1],true),(202116108,4,[0,3,4],false),(858980352,4,[0,2,3],false),(1347440720,4,[4,1,3],true),(11141290,4,[2,1,4],true),(65280,3,[1,0,2],false),(16711680,4,[0,1,2],false),(65535,6,[3,1,0,2],false),(3435973836,6,[0,2,3,4],false),(858993459,7,[0,2,4,3],false),(43690,4,[2,1,3],true),(2863311530,7,[3,4,2,1],true),(21845,4,[2,1,3],false),(16711935,7,[0,4,1,2],false),(572662306,4,[2,3,4],true),(4042260480,4,[3,0,1],true),(2694881440,5,[3,4,1],true),(168430090,4,[3,4,1],true),(3342387,4,[0,2,4],false),(15728880,4,[1,0,4],true),(3233857728,4,[0,3,4],false),(4042264335,7,[0,1,3,2],false),(2863289685,7,[1,2,0,3],false)]
set_option maxHeartbeats 0 in
theorem s44_Z_ok:∀ s∈s44_Z,SP true s44_R s44_T s:=zC (mS (w:=4) s44_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=2) s44_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=16) s44_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=4) s44_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=1) s44_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) s44_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=16) s44_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s44_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=2) s44_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s44_B s41_B s41_L (by decide +kernel)) (zC (mS (w:=1) s44_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s44_B s42_B s42_L (by decide +kernel)) (zC (mS (w:=0) s44_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s44_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=1) s44_B s40_B s40_L (by decide +kernel)) (zC (mS (w:=20) s44_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=5) s44_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=1) s44_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s44_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) s44_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=6) s44_B s8_B s8_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s44_B s33_B s33_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s44_B s43_B s43_L (by decide +kernel)) (zN)))))))))))))))))))))))
def s44_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(0,2,0),(1,4,1)]),(7,[(3,1,3)]),(7,[(3,1,0)]),(7,[(0,3,0)]),(8,[(0,0,3)]),(9,[(0,0,2),(1,1,4)]),(0,[(0,2,0),(2,3,0)]),(0,[(0,2,0),(1,3,1),(2,5,0)]),(0,[(0,2,0),(2,1,0)]),(10,[]),(9,[(2,0,2),(1,1,3)]),(2,[(1,1,2)]),(9,[(1,1,3),(0,0,4)]),(0,[(1,1,0),(0,3,4)]),(11,[(3,3,2),(1,0,1),(3,4,5)]),(8,[(1,2,3)]),(12,[]),(13,[(2,0,2),(3,4,3)]),(9,[(1,0,3)]),(8,[]),(14,[]),(13,[(0,0,3)]),(15,[]),(16,[]),(8,[(2,0,2)]),(0,[(2,2,1)]),(9,[(2,0,3)]),(13,[(3,2,3)]),(17,[]),(11,[(1,3,1)]),(1,[(2,0,1)]),(9,[(2,0,3),(2,1,3)]),(0,[(0,2,0)]),(9,[(0,0,2),(1,4,3)]),(7,[]),(9,[(0,0,2)]),(13,[(0,0,1),(3,2,3)]),(0,[(1,3,1)]),(18,[]),(11,[(1,3,0)]),(0,[(0,2,0),(1,3,1)]),(1,[(0,0,2)]),(19,[]),(9,[(0,0,2),(2,1,3)]),(8,[(2,0,3)]),(13,[(2,0,1),(3,2,3)]),(1,[(2,0,2)]),(9,[(2,0,2),(2,1,3)]),(9,[(1,1,3)]),(0,[(2,3,1)]),(11,[(3,3,2)]),(11,[(3,3,2),(1,0,1)]),(8,[(3,2,3)]),(9,[(3,3,2)]),(0,[(3,1,0)]),(11,[(3,3,2),(3,0,1)]),(9,[(0,1,2)]),(20,[]),(9,[(0,1,2),(2,0,4)]),(11,[(1,0,1)]),(13,[(0,0,1)]),(9,[]),(13,[(2,0,2)]),(21,[]),(9,[(0,0,1)]),(22,[]),(11,[]),(13,[]),(9,[(2,0,2)]),(13,[(2,0,1)]),(9,[(2,1,3)])]
def s44_t:Tb:=(s44_C.map (mC true s44_Z),[],[[]],[1,4,5,9,11,14,15,17,19,20,23],[0,2,3,6,7,8,10,12,13,16,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp:TP true s44_R s44_T s44_t:=mTP (cG s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM:List Nat:=[2,16,32,512,2048,16384,32768,131072,524288,1048576,8388608]
def s44_QM:List Nat:=[1,4,8,64,128,256,1024,4096,8192,65536,262144,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s44_C16:=t16 s44_t.cuts
def s44_K16:=t16 (s44_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s44_cfg:DC true s44_R s44_T s44_E s44_t 78 78 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s44_PM s44_QM s44_C16 s44_K16:=mDC s44_B s44_tp (by decide +kernel)
def s44_P:List (List Nat):=[[1,2,3,0,4,5,6,26,8,23,25,30,16,41,35,28],[29,34,74,68,20,27,22,11,73,42,44,45,70,17,33,66],[78,12,31,82,83,49,86,87,89,60,7,10,13,15,39,79],[81,46,84,85,51,88,90,64,67,72,32,36,38,80,59,61],[91,63,77,9,14,18,37,40,48,53,57,65,92,71,93,94],[95,96,99,100,75,101,102,103,76,107,108,109,121,19,21,24],[43,47,50,52,54,55,56,58,62,69,97,98,104,105,106,110],[111,112,113,114,115,116,117,118,119,120,122,123,124,125,126,127],[128,129,130,131]]
def s44_d_5:List (List Nat):=[[y1,y0,y2X,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_5:LN true s44_T 5 s44_d_5:=lSF (nl:=0) (nx:=[]) (dH s44_P 1 1 [3]) s44_cfg (LN0 true s44_T 4) rfl rfl (by decide +kernel)
def s44_x_5:=t16 s44_d_5
theorem s44_n_5:1=s44_d_5.length:=rfl
def s44_d_6:List (List Nat):=[[y1,y0,y0X,y2,y3,y4,yC],[y7,y1,y0,y2,y3,y0v,y4],[y51,y1,y0,y2,y3,y0v,y4],[y1,y0,y52,y2,y3,y0v,y4],[y1,y2Y,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,y2Z],[y1X,yQ,y1,y0,y2,y3],[yQ,y1,y0,y2,y3,y30],[y7,y1,y0,y2,y3,y19,y4],[yP,y1,y0,y2,y3,yE,y4],[y53,y1,y0,y2,y3,yE,y4],[yu,y1,y0,y3,yE,y4],[y1,y0,y54,y2,y3,y4],[y1,y0,y2,y3,y55,y4],[y31,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_6:LN true s44_T 6 s44_d_6:=lSF (nl:=1) (nx:=s44_x_5) (dH s44_P 226 21 [0x102024254050c565cf010388105f08f0842cf320d0d01010221331033045544004bcc622110e16681d1d11e0461e081411541e1514110e155f09f091bc11005,0xe01d2d21e0411414105061510031151b1c21f0a81452f220e050e05055f0a00330500552424b9f2313b93113bb1e0033005500110112e1020252e01010030322,0x54415140e52e50ef206e1]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_x_6:=t16 s44_d_6
theorem s44_n_6:15=s44_d_6.length:=rfl
def s44_d_7:List (List Nat):=[[y1,y0,y0X,y2,y3,y4],[y1,y0,y2,y3,y09,y4],[y1,y0,y2,y3,y4,y1U],[yg,y1,y0,y2,y3,y4,yC],[y32,y1,y0,y2,y3,y4],[yj,y1,y0,y2,y3,y4,yC],[y1,y0,y24,y2,y3,y4],[y1,y0,y2,y3,y4,y1V],[yP,ym,y0,y2,y3,y4],[ym,y7,y1,y0,y2,y3,y4],[ym,y1,y0,y2,y3,y4,y01],[ym,yr,y1,y0,y2,y4],[yu,ym,y1,y0,y2,y3,y4],[y33,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y0v,y4],[y7,yQ,y1,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,yi,y4],[yr,yQ,y1,y0,y2,y3,y4],[yu,yQ,y1,y0,y2,y3],[y1,y0,y56,y2,y3,y4],[y1,y0,y2,y3,y19,y4],[yP,y7,y1,y0,y2,y3,y4],[yP,y1,y0,y2,y3,yi,y4],[yP,yr,y1,y0,y2,y3,y4],[yP,y1,y0,yI,y2,y3],[yP,yu,y1,y0,y2,y3],[yp,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yE,y4],[y1,y0,y2,y3,y4,y2Z],[yu,y7,y1,y0,y3,y4],[y7,y1,y0,y2,y3,y4,yC],[yY,y7,y1,y0,y2,y3,y4],[y1w,y1,y0,y2,y3,y4],[y1,y0,y0w,y2,y3,y4],[y1X,y1,y0,y2,y3,y4],[y57,y1,y0,y2,y3,y4],[y1,y0,y58,y2,y3,y4],[y2P,y1,y0,y2,y3,y4],[y34,y1,y0,y2,y3,y4],[y1,y0F,y0,y2,y3,y4],[y1,y0,y2,y3,y0u,y4],[y1x,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4,y30],[yu,yr,y1,y0,y3,y4],[y25,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y26,y4],[y35,y1,y0,y2,y3,y4],[y35,y0,y2,y3,y4],[y1,y0,y2,y3,y59,y4],[y1a,y1,y0,y2,y3,y4,yC],[y1a,y1,y0,y2,y3,y4],[y1,y0,y5a,y2,y3,y4],[y36,y1,y0,y2,y3,y4],[y1,y0,y27,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_7:LN true s44_T 7 s44_d_7:=lSF (nl:=15) (nx:=s44_x_6) (dH s44_P 3078 73 [0xe4302030e1202e5030e030ef4020e020e010e020e59c5f249200402202242242244214424240a0e074005004100510050a002020023002302020e0454558515,0x158100102202626121e221e24010e0710101001001100110e02020101001300131e241e260e01141bbb9b9c545541e10101e0010bb1ba14112121141ba1bb101,0x10241e0b11e00020eab40e010e080e72e50ef204545b9b91bbbb14e055451150909110109b5b04b9b942424ba0ba003034b14b1e0440e430020b4030e22002,0xe50ef803020e030e010e020020e524e11e12e2424121e221e241ec01e0042421e201310131e24141e241e02e1b42ef3042242e762e462e14554596e052e94454,0x452002c742e1002e01202001023e02002a21182b0242e3ba2455456652e1df2e2b0b02ba2e0c7c3c7c32b6b62e0b36610010b590b166116262400200464f0096,0xb16e12424c3c7559565e06f0bb32624545662e033232e93232e5b02e25b35b32425e12e9b02e45f0bf0152e1b320206240202e16242e16c76ba5245542e11001,0x3302621162e26262e1b32e05b352e00e1303002d30eb20e020e0303020e62002e50ed20e528b5b58242422cf2cf2e0422422442144246264f0c22d44554f0c1,0x5051f02056654252d502350235262e1448b2544585b28b05144144020bc2c80202e1bc2b12e31145545bc1c918581e020e021a023e02002d42b6282e1d32e011,0x21212bcbe88bc8beb322121b38f251e050e051a0bf50455425250020055c044d6f2624244114bebc1414e055bc5beb32525f0d1144558151d7502052ca0202e1,0x52b12e11bc5142e0551d815582e000f01023e02002524242e25225f2742e35b3442b0212b02b012e01c61e0c62821461641e1221223232e212212e712212b31f,0xd162e1b320e4302030e1202e21120efa020e0203010e030e220010e0611614212e34224224422442114121cb1514115011601e142526023502351121e0441e0,0x4154e01e061b0561001b3b11e1001211201001013e01001cb1b6112e21e04ccb341e2b31b112e0b0211211211d91e2b5b3221e1f2811510010bf1015141e1001,0x1c0b11155242411411d91e04141e16b32b32f0e1e041d91b11e3002b3b11212002e000f0103302524242e11d9b3142e0661e0b36b1252e35f29642e366442e,0x1e122b1123132121212212e9b12e011b111812121f0e161e064b18642e11e033131e121e43131e621e921e241e12e362e01e72e1620e0210303210022323020,0xa2e0b32e042e01212820e12002e002022b02e590e170709090020202029e1c200c20b3b30b655b6da25452b345b3cc50e1c200500c21035103507c2f2a0e0b65,0xb6b600b6a5300b63b60caf2b0cd50e05e2851515810010d1d106e11c91e221e240e1106110100100110311030606001001001300131e26141e260e4a0e4baf,0xf0eeb63e00e13e000cd0e71010e1b3b0b3b01b31e10e110e2101e1bb449b91e045541e2bb1b20101e0010bb1db1bbb5f2c211ba1b911bb1e101011a0b6b5110,0x1030313b61e081e05006f0365886002ba82180e081a083e080011889449b5b51145545f03161858cef03f04f2d1b51b5b6b688b6b61181b610e0210e12100232,0x3002e0a21242e01212820e12022022c02e4020e02407090900202020249490e44020e3b3e5030e030edc00e230a0e030e010e0800bf0e4c0e11e041e02110e11,0x1001313001e061e040e010010b5b5065561d71e1010e07101010010e0506001001e360e0110e111002323002e0f052e04221e12410e1102e102e21e12020e021,0x101c601c600202010261160e44020e36b3b36b511b5030e030e9f060e8b50e0403010e030e310e0611652645462110e1110063530e2561e15410010b5b50655,0x651150ce0e071001001010e05006010551e150e0110e111001313001e0b11e041e60e11022022b12e01e30e1101011011002020101e20e04020e79b19b11e103,0xe230e3dc0e040e0303010eb10e0dc0e51e30010b1906556121e241e10e110010011001100101e0005060013001301010e01eb0e0210e121002323002e032324,0x2e012128200200220022b02e590e140ca0909002020202494910010d2d2065561d81e221e240e1101010101100110e0506001001001300131e2614131e030e4b,0x40ef3043e00e73e00e460e16655b365b36e050e55e10e0210e121002323002e0b12e0423212123200200220022b12e580e1f100f10080b10020202028b1b1890,0xb10b1b906556925452b1456650e16050b510051005060e05006005300630660650e0585e08535151530e0110e111002323002e0b32e0422131324110e111002,0xe1002e0b02e06221e1290e110101010020201026116100102202b32621190e11010101002020102611610010b5b5065566254526451150e11010110011001010,0xe050060053006301050e051e15541313561e39b9b9b545541e141411b59551e541e1b511241e061e041e2202011202323202e0b22e04221e12412c42212e5c42,0xe11e1212121dd141e12e21124411460e44020e1b50e06b3b36d011d00ef8030b50e0303010e0300b50e210e061162e11202021202323202e0621242e0121262e,0x762e562e146646e12e54464460e440b0020f110e36e50ef803060e030e0303060060e56e2]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7:=t16 s44_d_7
theorem s44_n_7:54=s44_d_7.length:=rfl
def s44_d_8:List (List Nat):=[[yg,y1,y0,y2,y3,y4],[yj,y1,y0,y2,y3,y4],[ym,y1,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,y4],[yP,y1,y0,y2,y3,y4],[y7,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yi,y4],[y1,y0,y2,y3,y4,y01],[yo,y1,y0,y2,y3,y4],[yr,y1,y0,y2,y3,y4],[y1,y0,yI,y2,y3,y4],[yu,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4,yC],[yY,y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_8:LN true s44_T 8 s44_d_8:=lSF (nl:=54) (nx:=s44_x_7) (dH s44_P 1004 50 [0x2aa0770703030c5077d4077b4079f02079b22a07ab0a02202ba2ba29290b80e07a0a090a0020202029d5f2e93e00a07070a3b030b4b0b00c8b4b40b29b00c19b,0x200b03e3b02b02b429293e1b40f12090f1203e59c9b492b4b42a47274a2c823232d74b0b02b24d82de4b2242422df2df22b44b04b0b424bd2cb4c322cc4b7c3,0x49dac394b72b7cd292db24b7492b2de2ab2727b2a2b223232f052b4b2f112b2b2b48b0b02b12b122d32d322b12b1b1b0b22b28b0be22f13bef14bedd8b2e0be8,0xdd2f1528b22b2f1628b2e0dd82b2b21a17171a1c123132f2f1b46f301de6b41b0b01b1212e2b1bd2cb62b21b0b1b0b2121f171f18161f1911f19162f1a2b1f1b,0x11f1c26f1d11f1d6077b0077f313e1a3077f32077b4077f33077b2ab8007a3e2f0fb6b0ccb0f13b0f17b03a3e2a07ab80a07ab803b63e5f1e3b6f1fb6f20a00a,0xbfbf0b4d6b7b47f3407077b0f14d6f18d60b80e07aab4aa07077a07ab800bf0b40f350307030bf0bfae0b4b7b4b77b2077f360710010b5b506f00da6b211f00,0x7f3707077b00b80e071071b801ab21a070770b506010b50f3803070361166b407076f391aa071b0071f3a0770703030f3b071f3c071b41aa10010b1909b19b18,0x1180e110101a071ab20dc0dc010881180c8b0b00b0b3f3d0a07070a3b43e10b2caf3e0c1cab2f0700b03e1b4b7b0b7cdb4f15b0f1ab03e1b40b70f070f0703b4,0x3e6f213b4b7b4b7900b10b2b1b0b1f3f0b03e19b19b18b2b1b1f1b80a070a073e1f060f06080b503b230b4b5f400b2b5b43e8b2338b5b580c1b0c1b0bd0b0b3c,0x1f41f420a07070a3b230b46f430c16b43e010013e16b0db6b2f1611f1cb03e2f1e101010103e1f2133b23e261161c4d51c9b5b5c46c4b76b211b2f44f451b01d,0xec4b01b51f1f1b7161e2a171a176b5b76b511b5b5f46131c1b536b4b21b46b26b2b21b4b48b26b08b06f478a67876a8b263836f486b2b76b4b49b19b19b19b16,0xb1968668cef04cef206b7ce686686f04b7686686b46b26b4b2]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
def s44_x_8:=t16 s44_d_8
theorem s44_n_8:14=s44_d_8.length:=rfl
def s44_d_9:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_9:LN true s44_T 9 s44_d_9:=lSF (nl:=14) (nx:=s44_x_8) (dH s44_P 40 74 [0xb8bdc5b8d433bdb7bdf02bdd5bdc8bdb833c9b8d7b8b7b8d8b8cbb73cc3da3cd3b7dbb7f05]) s44_cfg s44_l_8 s44_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L:Lw true s44_R s44_T 10:=lSr s44_B s44_l_9 (by decide +kernel)

def s45_T:=0x9aa09aa09aa09aa
def s45_R:List Nat:=[0,1,2,3]
def s45_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s45_B:bOK s45_T s45_R s45_E=true:=by decide +kernel
def s45_Z:List SD:=[(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[2,0,1],true)]
set_option maxHeartbeats 0 in
theorem s45_Z_ok:∀ s∈s45_Z,SP true s45_R s45_T s:=zC (mS (w:=0) s45_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s45_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s45_B s16_B s16_L (by decide +kernel)) (zN)))
def s45_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s45_t:Tb:=(s45_C.map (mC true s45_Z),[],[[]],[1,3,5,7,8,11],[0,2,4,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s45_tp:TP true s45_R s45_T s45_t:=mTP (cG s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM:List Nat:=[2,8,32,128,256,2048]
def s45_QM:List Nat:=[1,4,16,64,512,1024,4096,8192,16384,32768]
def s45_C16:=t16 s45_t.cuts
def s45_K16:=t16 (s45_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s45_cfg:DC true s45_R s45_T s45_E s45_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s45_PM s45_QM s45_C16 s45_K16:=mDC s45_B s45_tp (by decide +kernel)
def s45_P:List (List Nat):=[[0,1,2]]
def s45_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s45_l_5:LN true s45_T 5 s45_d_5:=lSF (nl:=0) (nx:=[]) (dH s45_P 15 20 [0xe11e12e10010e521e22]) s45_cfg (LN0 true s45_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L:Lw true s45_R s45_T 6:=lSr s45_B s45_l_5 (by decide +kernel)

def s46_T:=0x9a2aaa209a2aaa2
def s46_R:List Nat:=[0,1,2,3,4]
def s46_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,3,11),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s46_B:bOK s46_T s46_R s46_E=true:=by decide +kernel
def s46_Z:List SD:=[(855651072,4,[0,2,4],false),(2290649224,4,[2,3,4],false),(168430090,4,[4,1,3],true),(4294901760,7,[0,1,2,3],false),(2863267840,4,[3,2,1],true),(252645135,7,[0,3,1,4],false),(4278190080,4,[2,0,1],true),(3435921408,4,[0,2,3],false),(4278255360,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s46_Z_ok:∀ s∈s46_Z,SP true s46_R s46_T s:=zC (mS (w:=8) s46_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=3) s46_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=1) s46_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=16) s46_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=17) s46_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s46_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=24) s46_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=18) s46_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=8) s46_B s45_B s45_L (by decide +kernel)) (zN)))))))))
def s46_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(0,[]),(1,[(0,1,2)]),(2,[(0,2,0)]),(3,[]),(4,[]),(3,[(2,0,1),(1,4,2),(0,1,3)]),(5,[(2,0,2),(3,4,1),(0,1,3)]),(5,[(2,0,2),(0,2,1),(0,1,3)]),(6,[]),(7,[]),(5,[(0,2,1),(2,0,4),(0,1,3)]),(5,[(1,0,2),(0,4,1)]),(1,[]),(5,[(2,0,2)]),(5,[(2,0,2),(3,4,1)]),(5,[(2,0,2),(0,2,1)]),(5,[(2,0,2),(0,1,3)]),(5,[(0,0,1),(0,1,3)]),(3,[(0,0,3)]),(5,[(0,2,1),(2,0,4)]),(3,[(0,1,3),(2,0,4)]),(5,[(0,2,1),(0,1,3)]),(5,[(0,1,3),(0,0,4)]),(5,[(0,1,3),(3,2,4)]),(3,[(0,1,3)]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(8,[]),(5,[(0,0,1)]),(5,[(3,0,1)]),(5,[(0,2,1)]),(5,[(0,1,3)]),(5,[])]
def s46_t:Tb:=(s46_C.map (mC true s46_Z),[],[[]],[1,5,7,9,11,13,15,17,21,23,24,27],[0,2,3,4,6,8,10,12,14,16,18,19,20,22,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s46_tp:TP true s46_R s46_T s46_t:=mTP (cG s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM:List Nat:=[2,32,128,512,2048,8192,32768,131072,2097152,8388608,16777216,134217728]
def s46_QM:List Nat:=[1,4,8,16,64,256,1024,4096,16384,65536,262144,524288,1048576,4194304,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s46_C16:=t16 s46_t.cuts
def s46_K16:=t16 (s46_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s46_cfg:DC true s46_R s46_T s46_E s46_t 35 35 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s46_PM s46_QM s46_C16 s46_K16:=mDC s46_B s46_tp (by decide +kernel)
def s46_P:List (List Nat):=[[1,0,2,5,3,10,4,9,13,29,14,19,18,12,17,30],[35,6,36,33,34,37,23,8,40,42,25,39,41,16,44,22],[38,43,21,45,24,27,32,7,11,15,20,26,31,46,28,47],[48,49]]
def s46_d_3:List (List Nat):=[[y1,y04,y37,y8]]
set_option maxHeartbeats 0 in
theorem s46_l_3:LN true s46_T 3 s46_d_3:=lSF (nl:=0) (nx:=[]) (dH s46_P 0 0 []) s46_cfg (LN0 true s46_T 2) rfl rfl (by decide +kernel)
def s46_x_3:=t16 s46_d_3
theorem s46_n_3:1=s46_d_3.length:=rfl
def s46_d_4:List (List Nat):=[[y1,y04,y37,y3,y4],[y1,yl,y04,y8],[y38,y1,y0,y04,y8]]
set_option maxHeartbeats 0 in
theorem s46_l_4:LN true s46_T 4 s46_d_4:=lSF (nl:=1) (nx:=s46_x_3) (dH s46_P 4 7 [190534112]) s46_cfg s46_l_3 s46_n_3 rfl (by decide +kernel)
def s46_x_4:=t16 s46_d_4
theorem s46_n_4:3=s46_d_4.length:=rfl
def s46_d_5:List (List Nat):=[[y1,y0,y28,y2,y8],[y1,y0,y5b,y2,y8,y3],[y1,yl,y04,y3,y4],[y1,y0,y5c,y04,y3,y4],[y38,y1,y0,y04,y3,y4],[y1,y0,y04,y8,y3],[y1,y0,y15,y2,y8],[yg,y1,yl,y2,y8],[y1,y0,y5d,y2,y8,y3],[y0q,y1,y0,y2,y8],[y13,y1,yl,y0,y2,y8]]
set_option maxHeartbeats 0 in
theorem s46_l_5:LN true s46_T 5 s46_d_5:=lSF (nl:=3) (nx:=s46_x_4) (dH s46_P 84 104 [0x201e0204426321b51e1b61b6b71121e021ba2121211211b71e0bab61101120cccc2611202bcb72272bc051e1cdcd32112021212]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_x_5:=t16 s46_d_5
theorem s46_n_5:11=s46_d_5.length:=rfl
def s46_d_6:List (List Nat):=[[y1,y0,y28,y2,y3,y4],[y1,y0,yk,y2,y8,y3],[y1,y0,y04,y3,y4],[y1,y0,y15,y2,y3,y4],[yg,y1,yl,y2,y3,y4],[yg,y1,y0,y2,y8,y3],[y1,y0,y0z,y3,y4],[y1,y5e,y0,y2,y4],[y1,y5f,y0,y2,y3],[yt,y1,y0,y2,y8],[y0q,y1,y0,y2,y3,y4],[y1,yl,y0,y2,y8],[y13,y1,y0,y2,y8,y3],[y12,y1,y0,y2,y8,y3],[y1b,y1,y0,y2,y8,y3]]
set_option maxHeartbeats 0 in
theorem s46_l_6:LN true s46_T 6 s46_d_6:=lSF (nl:=11) (nx:=s46_x_5) (dH s46_P 538 118 [0x3001102101050e04b2b242036630b203b50e0121e0200220e04242b727220b51010e04301252188212811252b621251a21ba1e05152125c511c05b6b655bd1b,0x651e00080101050e04cece420566505c10011505c2ba551120c20e1505be00112022b3bd224b3272c60010120c1120120200200be0e0b33010e0314242011032,0x321081001e201001104343001001011010e031424232321e1010100100110810010104343323210e03142420110100143340011001081001e10110e322004b1e,0x14b07636202204242b027e0202b10b120202474b11e00014cfcf40110c766c7110080e1c7c30010e0c3110e0be1bc2c42c827210010c410010610010c4100107,0x100bc7bcc47712214bbbb4223e02772b07bbbb22c877bb7bb3322122124242727b02e072e042244332e202c9241120bf02e10201210e27c970c970]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_x_6:=t16 s46_d_6
theorem s46_n_6:15=s46_d_6.length:=rfl
def s46_d_7:List (List Nat):=[[y9,y1,y0,y2,y3,y4],[y1,y0,yk,y2,y3,y4],[yg,y1,y0,y2,y3,y4],[yv,y1,y0,y2,y3,y4],[yt,y1,y0,y2,y3,y4],[yh,y1,y0,y2,y3,y4],[y1,yl,y0,y2,y3,y4],[yw,y1,y0,y2,y3,y4],[y1,y0,y2,y8,y3]]
set_option maxHeartbeats 0 in
theorem s46_l_7:LN true s46_T 7 s46_d_7:=lSF (nl:=15) (nx:=s46_x_6) (dH s46_P 652 119 [0x51001008100b21010101010061008030e010828201103232108100101e001001080110d033d0001001030230e24242300232322530250ca20e22024b2234ca,0x233b50e123e0263623400ca43433b70330e123325e0aba25e0b2a250e15c52536265500230308282800232320250a20c00e05052025a00a53355bd0350e03100,0x10e0d3c110e0b2a10100910100be10e06610e03c610e1304242011032321081001e2010011043430010010e2858500b1b2b4e1b1b23e0b0b03636b0b00380b13,0xb43030e03e308b40b480080080308b10909b4b133b079b0c303b00b00e2252300234d1234b233b02336263302204242330e03032320280d120e2202400943433,0x9033010030c81010e0c01c28cb80110bf778100100cb100b21001006100bf10cb100100101010100110c277bf00bfd2100100510031010e0510051010e051006,0x1010e0518282081100527210510010101001010011057750010010b7bd0b3b8b8b3d477d59c300990b8b80b8b3070d60d20090b377b8b30909b86e0]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
def s46_x_7:=t16 s46_d_7
theorem s46_n_7:9=s46_d_7.length:=rfl
def s46_d_8:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s46_l_8:LN true s46_T 8 s46_d_8:=lSF (nl:=9) (nx:=s46_x_7) (dH s46_P 33 51 [0xb5b7bac5ab9b9ac099bd6e1ab9e1ac199be6e1a9ab96e2c66e1]) s46_cfg s46_l_7 s46_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_L:Lw true s46_R s46_T 9:=lSr s46_B s46_l_8 (by decide +kernel)

def s47_T:=0x3da03da03da03da
def s47_R:List Nat:=[0,1,2,3]
def s47_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s47_B:bOK s47_T s47_R s47_E=true:=by decide +kernel
def s47_Z:List SD:=[(13107,4,[0,3,2],false),(43690,3,[3,2,1],true),(21845,4,[2,1,3],false),(255,4,[1,0,2],false),(42405,5,[0,1,3],false),(50115,4,[0,1,3],false),(3855,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s47_Z_ok:∀ s∈s47_Z,SP true s47_R s47_T s:=zC (mS (w:=0) s47_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s47_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s47_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s47_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s47_B s9_B s9_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s47_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=0) s47_B s18_B s18_L (by decide +kernel)) (zN)))))))
def s47_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[]),(2,[(1,1,0)]),(2,[(3,1,2)]),(3,[]),(3,[(3,0,2)]),(2,[]),(4,[]),(0,[]),(4,[(1,1,0)]),(5,[]),(4,[(3,1,0)]),(6,[])]
def s47_t:Tb:=(s47_C.map (mC true s47_Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s47_tp:TP true s47_R s47_T s47_t:=mTP (cG s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM:List Nat:=[2,8,16,64,128,256,512]
def s47_QM:List Nat:=[1,4,32,1024,2048,4096,8192,16384,32768]
def s47_C16:=t16 s47_t.cuts
def s47_K16:=t16 (s47_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s47_cfg:DC true s47_R s47_T s47_E s47_t 14 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s47_PM s47_QM s47_C16 s47_K16:=mDC s47_B s47_tp (by decide +kernel)
def s47_P:List (List Nat):=[[0,2,5,3,7,9,1,6,11,13,17,4,14,15,16,8],[23,35,18,19,20,21,22,24,30,31,32,33,34,38,25,26],[27,28,29,10,36,37,12,39,40,41,42,43,44]]
def s47_d_3:List (List Nat):=[[y1T,y0,y2,yb],[y0,y2,yE,yb],[yB,y2,y09,yb],[yM,yB,y2,y3]]
set_option maxHeartbeats 0 in
theorem s47_l_3:LN true s47_T 3 s47_d_3:=lSF (nl:=0) (nx:=[]) (dH s47_P 1 1 [0]) s47_cfg (LN0 true s47_T 2) rfl rfl (by decide +kernel)
def s47_x_3:=t16 s47_d_3
theorem s47_n_3:4=s47_d_3.length:=rfl
def s47_d_4:List (List Nat):=[[y0Z,y1,y0,y2,y3],[y0n,y1,y0,y2,y3],[y1,y0,yn,ya,y3],[y7,y1,y0,yn,y3],[y07,y1,y0,y2,y3],[y2u,y1,y0,y2,y3],[yB,y1,y0,y2,y3],[yB,y1,y2,y3],[yM,y1,y0,y2,y3],[y0,y2,ya,y3,yb],[y7,y0,y2,y3,yb],[y5g,y2,y3,yb],[yB,y0,y2,y3,yb],[yB,y2,y3,yb],[y0,y1c,y2,y3,yb],[yM,y0,y2,y3,yb],[ym,y0,y2,ya,y3],[ym,y7,y0,y2,y3],[y1,y2,ya,y3,yi],[y1,y0,ya,y3,yx],[yr,y1,y0,ya,y3],[y1,y0,y2,y3,y2H],[y1T,y1,y0,y2,y3],[y1,y0,y2,y3,yE],[y7,y1,y0,y3,yx],[y0f,y1,y0,y2,y3],[y1,y5h,y2,y3,yx],[y0m,y1,y0,y2,y3],[y0m,y1,y2,y3,yx],[y0m,y1,y2,y3],[y1,y0,y0P,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_l_4:LN true s47_T 4 s47_d_4:=lSF (nl:=4) (nx:=s47_x_3) (dH s47_P 49 62 [0x6130610e110b001b01b0102b1b220e31610e2b30e01ab011a207b1b2707077]) s47_cfg s47_l_3 s47_n_3 rfl (by decide +kernel)
def s47_x_4:=t16 s47_d_4
theorem s47_n_4:31=s47_d_4.length:=rfl
def s47_d_5:List (List Nat):=[[y1,y0,yk,y2,y3],[y1,y0,y2,yn,y3],[y1,y0,y2,y3,yb],[y0,y2,y3,yb],[ym,y0,y2,y3],[y1,y0,y2,ya,y3],[y7,y1,y0,y2,y3],[y1,y0,y2,y3,yi],[y1,y0,y2,y3,yx],[yr,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s47_l_5:LN true s47_T 5 s47_d_5:=lSF (nl:=31) (nx:=s47_x_4) (dH s47_P 223 21 [0x1010e0141431b41b1121b2114141e24b3a010b73121b8101404141121241e00e01510b91bab411bb310b50bc0020020c310c4c52e1c611c7224643634342426b,0xd6be6262e233b3c83131b5bd050858bf500c0c12b6c92311385002ca82acbbcbe080577c29223131bf50202e09b68cc00223131c0c20cd5b60cecfd02292e193,0x1130d1802292e0c192922]) s47_cfg s47_l_4 s47_n_4 rfl (by decide +kernel)
def s47_x_5:=t16 s47_d_5
theorem s47_n_5:10=s47_d_5.length:=rfl
def s47_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s47_l_6:LN true s47_T 6 s47_d_6:=lSF (nl:=10) (nx:=s47_x_5) (dH s47_P 26 36 [0x4b1454b24b42b3a4b725b85b92ba522bbb52]) s47_cfg s47_l_5 s47_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_L:Lw true s47_R s47_T 7:=lSr s47_B s47_l_6 (by decide +kernel)

def s48_T:=0xa9cca9cca9cca9cc
def s48_R:List Nat:=[0,1,2,3]
def s48_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s48_B:bOK s48_T s48_R s48_E=true:=by decide +kernel
def s48_Z:List SD:=[(21845,4,[1,2,3],false),(65280,4,[1,2,0],true),(13107,4,[3,0,2],false)]
set_option maxHeartbeats 0 in
theorem s48_Z_ok:∀ s∈s48_Z,SP true s48_R s48_T s:=zC (mS (w:=0) s48_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s48_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s48_B s10_B s10_L (by decide +kernel)) (zN)))
def s48_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s48_t:Tb:=(s48_C.map (mC true s48_Z),[],[[]],[2,3,6,7,8,11,13,15],[0,1,4,5,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s48_tp:TP true s48_R s48_T s48_t:=mTP (cG s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM:List Nat:=[4,8,64,128,256,2048,8192,32768]
def s48_QM:List Nat:=[1,2,16,32,512,1024,4096,16384]
def s48_C16:=t16 s48_t.cuts
def s48_K16:=t16 (s48_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s48_cfg:DC true s48_R s48_T s48_E s48_t 3 3 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s48_PM s48_QM s48_C16 s48_K16:=mDC s48_B s48_tp (by decide +kernel)
def s48_P:List (List Nat):=[[0,1,2]]
def s48_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s48_l_5:LN true s48_T 5 s48_d_5:=lSF (nl:=0) (nx:=[]) (dH s48_P 7 10 [62833701351]) s48_cfg (LN0 true s48_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_L:Lw true s48_R s48_T 6:=lSr s48_B s48_l_5 (by decide +kernel)

def s49_T:=0x29a029a029a029a
def s49_R:List Nat:=[0,1,2,3]
def s49_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s49_B:bOK s49_T s49_R s49_E=true:=by decide +kernel
def s49_Z:List SD:=[(255,4,[0,1,2],false),(43605,4,[0,2,1],false),(13107,4,[0,3,2],false),(61680,4,[3,0,1],true),(43690,3,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s49_Z_ok:∀ s∈s49_Z,SP true s49_R s49_T s:=zC (mS (w:=0) s49_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s49_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s49_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s49_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=1) s49_B s1_B s1_L (by decide +kernel)) (zN)))))
def s49_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(1,[]),(2,[(1,0,1)]),(3,[]),(4,[]),(3,[(2,1,0)]),(0,[(1,1,2)]),(3,[(1,2,0)]),(3,[(2,2,0)]),(2,[]),(0,[]),(3,[(1,1,0)]),(2,[(2,2,1)])]
def s49_t:Tb:=(s49_C.map (mC true s49_Z),[],[[]],[1,3,4,7,9],[0,2,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s49_tp:TP true s49_R s49_T s49_t:=mTP (cG s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM:List Nat:=[2,8,16,128,512]
def s49_QM:List Nat:=[1,4,32,64,256,1024,2048,4096,8192,16384,32768]
def s49_C16:=t16 s49_t.cuts
def s49_K16:=t16 (s49_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s49_cfg:DC true s49_R s49_T s49_E s49_t 13 13 2047 5 11 2048 17600780175361 0x7fffffffffffff s49_PM s49_QM s49_C16 s49_K16:=mDC s49_B s49_tp (by decide +kernel)
def s49_P:List (List Nat):=[[0,3,2,4,9,1,10,13,16,6,7,15,17,20,21,23],[26,14,18,19,22,24,25,27,30,5,29,47,8,28,33,34],[35,40,41,42,43,44,48,31,32,11,36,37,38,39,45,46],[49,50,51,52,53,54,55,56,57,58,12]]
def s49_d_2:List (List Nat):=[[y39,yg,y7]]
set_option maxHeartbeats 0 in
theorem s49_l_2:LN true s49_T 2 s49_d_2:=lSF (nl:=0) (nx:=[]) (dH s49_P 0 0 []) s49_cfg (LN0 true s49_T 1) rfl rfl (by decide +kernel)
def s49_x_2:=t16 s49_d_2
theorem s49_n_2:1=s49_d_2.length:=rfl
def s49_d_3:List (List Nat):=[[yg,y7,y1,y09],[yg,y7,y1,y15],[yg,y7,y3,yb],[ym,yg,y7,y3],[ym,yg,y2,yi],[yg,y7,yF,y3],[yg,y7,yp,y3],[y7,y1,y0d,y3],[y7,y1,y0M,y3],[y5i,y1,y0,y2],[yH,yp,y0,y3],[y7,yB,y1,y3],[y7,y1,y22,y3],[ym,y1,ya,yi],[y7,y1,y0P,y3],[y7,y1,y0,y5j],[y39,y7,y1,y0],[y3a,yp,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_l_3:LN true s49_T 3 s49_d_3:=lSF (nl:=1) (nx:=s49_x_2) (dH s49_P 5 6 [919303]) s49_cfg s49_l_2 s49_n_2 rfl (by decide +kernel)
def s49_x_3:=t16 s49_d_3
theorem s49_n_3:18=s49_d_3.length:=rfl
def s49_d_4:List (List Nat):=[[ym,y0,yk,y2,y3],[y1,y0,y1l,y2,y3],[y0n,y1,y0,y2,y3],[y1S,y1,y0,y2,y3],[y1,y0,y0X,y2,y3],[yg,y1,y0,y2,y09],[y1,y0,y2,y3,y09],[y1,y0,y2,y09],[yg,y1,y0,y15,y2],[yg,y0,y2,y3,yb],[ym,yg,y0,y2,y3],[yg,y7,y1,y2,y3],[yg,y7,y1,y3],[yg,y1,y2,y3,yi],[y1,y0,y0d,y2,y3],[y1,y0,y2,y3,y21],[y7,yj,y1,y0,y3],[yr,yj,y1,y0,y3],[y1,y0,y0M,y2,y3],[y1,y0,y2,y3,y5k],[y7,yH,y1,y0,y3],[y1,y0,ya,y3,yb],[y7,y1,y0,y3,yb],[yB,y1,y0,y2,y3],[y1,y0,y1c,y2,y3],[y1,y0,y22,y2,y3],[y1,y0,y24,y2,y3],[ym,y1,y0,ya,y3],[ym,y7,y1,y0,y3],[ym,y1,y0,y2,yi],[ym,yr,y1,y0,y2],[y1,ya,y3,yi],[yp,y1,y0,y2,y3],[y1,y0,y2,y3,yE],[y3b,y1,y0,y2,y3],[yr,y7,y1,y0,y3],[y1S,y7,y1,y0,y3],[y7,y1,yF,y0,y3],[y3a,y7,y1,y0,y3],[y7,yp,y1,y0,y3],[y7,y1,y0,y3,yE],[y3b,y7,y1,y0,y3],[y1w,y1,y0,y2,y3],[y1,y0,y0w,y2,y3],[y1x,y1,y0,y2,y3],[y1,y0,y0P,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_l_4:LN true s49_T 4 s49_d_4:=lSF (nl:=18) (nx:=s49_x_3) (dH s49_P 107 19 [0x5007225b60b0208b11103112207b600b7b8b080b1b222b20b320b92b4b322b002ba5ba0bb0b5bb2802b1b51be9b59a9a2e0b4c100a0bc20b2c20b7210bfb3bdb,0xd21b8c10e0bca00bc21]) s49_cfg s49_l_3 s49_n_3 rfl (by decide +kernel)
def s49_x_4:=t16 s49_d_4
theorem s49_n_4:46=s49_d_4.length:=rfl
def s49_d_5:List (List Nat):=[[y1,y0,yk,y2,y3],[yg,y1,y0,y2,y3],[yj,y1,y0,y2,y3],[yH,y1,y0,y2,y3],[y1,y0,y2,y3,yb],[ym,y1,y0,y2,y3],[y1,y0,ya,y3],[y7,y1,y0,y2,y3],[y7,y1,y0,y3],[y1,y0,y2,y3,yi],[yr,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s49_l_5:LN true s49_T 5 s49_d_5:=lSF (nl:=46) (nx:=s49_x_4) (dH s49_P 251 75 [0x3232e0374344b611303b002233811b10b7b8b25b3062332b9b44e0babbb54112bc82310c2501e031bf1bd112cc32310cd3031e1c33b93ce3050e0c4c52e032cf,0xd013155005d152515d2537b4bebe0550c6c7c866c924421e19c4c6914124ca2491e3833d311220d4c004babf11c321e0210e01cb0d5d6d7d81e00d9da024e0bb,0x20c5c70e042004b56c8db3534acaa42020e0dc1c0122533dd2dec020011bd16c91cb6df0110]) s49_cfg s49_l_4 s49_n_4 rfl (by decide +kernel)
def s49_x_5:=t16 s49_d_5
theorem s49_n_5:11=s49_d_5.length:=rfl
def s49_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s49_l_6:LN true s49_T 6 s49_d_6:=lSF (nl:=11) (nx:=s49_x_5) (dH s49_P 26 35 [0x47b64b01186b1b7641b81b2b34b94661b41]) s49_cfg s49_l_5 s49_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_L:Lw true s49_R s49_T 7:=lSr s49_B s49_l_6 (by decide +kernel)

def s50_T:=0x99ac9c0099ac9c
def s50_R:List Nat:=[0,1,2,3,4]
def s50_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s50_B:bOK s50_T s50_R s50_E=true:=by decide +kernel
def s50_Z:List SD:=[(65280,3,[0,1,2],false),(5570645,4,[2,4,1],false),(252645135,6,[1,0,3,4],false),(2694881440,3,[1,3,4],false),(21845,4,[1,3,2],false),(252641280,4,[3,0,1],true),(13107,4,[2,0,3],false),(255,4,[1,0,2],false),(84215045,4,[1,3,4],false),(858993459,6,[2,0,3,4],false),(808464432,4,[4,0,3],true),(2857740885,7,[2,0,1,4],false),(4042322160,6,[4,3,1,0],true),(65535,6,[0,1,3,2],false),(2863289685,7,[1,0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s50_Z_ok:∀ s∈s50_Z,SP true s50_R s50_T s:=zC (mS (w:=8) s50_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s50_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s50_B s45_B s45_L (by decide +kernel)) (zC (mS (w:=5) s50_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) s50_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=16) s50_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s50_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s50_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s50_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s50_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=4) s50_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s50_B s47_B s47_L (by decide +kernel)) (zC (mS (w:=4) s50_B s38_B s38_L (by decide +kernel)) (zC (mS (w:=0) s50_B s48_B s48_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s50_B s49_B s49_L (by decide +kernel)) (zN)))))))))))))))
def s50_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,0,1)]),(5,[]),(2,[(1,1,0)]),(6,[]),(1,[(2,0,1)]),(7,[]),(8,[]),(9,[(3,1,2)]),(8,[(1,0,1)]),(5,[(1,2,0)]),(10,[]),(2,[(1,0,2)]),(9,[]),(2,[(1,1,2)]),(9,[(1,1,2)]),(11,[(1,2,1)]),(12,[(1,2,1)]),(13,[]),(14,[(1,2,1)]),(12,[]),(11,[]),(14,[])]
def s50_t:Tb:=(s50_C.map (mC true s50_Z),[],[[]],[2,3,4,7,10,11,13,15,16,19,20,23],[0,1,5,6,8,9,12,14,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s50_tp:TP true s50_R s50_T s50_t:=mTP (cG s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM:List Nat:=[4,8,16,128,1024,2048,8192,32768,65536,524288,1048576,8388608]
def s50_QM:List Nat:=[1,2,32,64,256,512,4096,16384,131072,262144,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s50_C16:=t16 s50_t.cuts
def s50_K16:=t16 (s50_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s50_cfg:DC true s50_R s50_T s50_E s50_t 27 27 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s50_PM s50_QM s50_C16 s50_K16:=mDC s50_B s50_tp (by decide +kernel)
def s50_P:List (List Nat):=[[1,0,4,6,3,8,2,5,10,15,11,17,24,22,7,27],[16,9,31,32,33,35,36,37,38,13,14,28,29,30,34,39],[40,43,44,45,46,25,12,18,19,20,41,42,21,23,47,26]]
def s50_d_5:List (List Nat):=[[yu,y08,y1,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s50_l_5:LN true s50_T 5 s50_d_5:=lSF (nl:=0) (nx:=[]) (dH s50_P 1 1 [1]) s50_cfg (LN0 true s50_T 4) rfl rfl (by decide +kernel)
def s50_x_5:=t16 s50_d_5
theorem s50_n_5:1=s50_d_5.length:=rfl
def s50_d_6:List (List Nat):=[[y1,y0,y2,y3,y14,y4],[y0n,y1,y0,yk,y2,y3,y4],[y0n,y1,y0,y2,y3,y4],[y2O,y1,y0,yk,y2,y3,y4],[y1,y0,yk,y3,y4,yD],[yu,y1,y0,yk,y3,y4],[y1,y0,yk,y2,y3,y4,yC],[y1,y0,y1R,y2,y3,y4],[yt,y1,y0,y2,yi,y4],[y0,y2,y3,yb,y4,y00],[y1,y0,y2,y3,yb,y4,y01],[y1,y0,y3,yb,y4,yD],[yu,y1,y0,y3,yb,y4],[y1,y0,y2,y3,yi,y4,y00],[y08,y1,y0,y2,y3,yi,y4],[y08,y1,y0,y2,y3,y4],[y1,y2,y3,yi,y4,y01],[y1,y0,y3,yi,y4,yD],[yu,y1,y0,y3,yi,y4],[y3c,y1,y0,y3,yD],[y1,y0,y5l,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_l_6:LN true s50_T 6 s50_d_6:=lSF (nl:=1) (nx:=s50_x_5) (dH s50_P 371 39 [0x1010161141e50101010101014161e40101e04e124e5247114412442314e12744246b36b3442e052522b611b612211381140e110e0aa00226446011012212211,0x50cb1100bebe008e111441e201e4001e00010141e041e04174471171e141e021e0714141142a611b64121e021e0511b61e40012321411001e20e16446041510,0x13414001014b481e0bf51e251e4201e05812114179951e071e0bf51e151181e021e031914119b5518611b59181211b451e051e8221712717112276171627272,0x11727727371173e1771713011001331e16141ea]) s50_cfg s50_l_5 s50_n_5 rfl (by decide +kernel)
def s50_x_6:=t16 s50_d_6
theorem s50_n_6:21=s50_d_6.length:=rfl
def s50_d_7:List (List Nat):=[[y1,y0,yk,y2,y3,y4],[yg,y1,y0,y2,y3,y4],[yt,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yb,y4],[y1,y0,y2,y3,y4,y00],[y1,y0,y2,y3,yi,y4],[yw,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y4,y01],[y1,y0,y3,y4,yD],[yu,y1,y0,y3,y4],[y1,y0,y2,y3,y4,yC],[y3c,y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s50_l_7:LN true s50_T 7 s50_d_7:=lSF (nl:=21) (nx:=s50_x_6) (dH s50_P 649 17 [0x5004545504040e24040e0b344b30b050255246494946004b4c0c1002243c234204b3024b7b3b840b9020e2b00e0a0e060e820e020e350e95a5a0e12e10e12e,0x30e7c30e050e0a0e060e320e020ef10ae100ba0e02e10e12e30eacc0e010e310bb001a44a0110e01b415001bccd10110e019160014bdac411001e20131012040,0x4040400bb020e02004242234430c5502e34343220430242e0446434642002002004300220e1b005090b50ba11ce0e01b410cfd01c50159d15b09050150e215c6,0x5b010110b5619169919c7b5c81155151e05121313120e7b00e090e060e330e020ef0059590e2505e10e158e150e25252523232bc282e203320353e155c65e025,0x2332e23e123e12363e06332332303e00353e02b7252bd282b222d222b132b1b15c758233253392b233c928b133b1b16eeb22b8252c4282e15c858233223320b9,0x5030301101201001310383e10110133135131338011013e1136131633102101212210e110e010e01d30015001300161001030e611010e0103e1011013310110,0x13e0c933131010102]) s50_cfg s50_l_6 s50_n_6 rfl (by decide +kernel)
def s50_x_7:=t16 s50_d_7
theorem s50_n_7:12=s50_d_7.length:=rfl
def s50_d_8:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s50_l_8:LN true s50_T 8 s50_d_8:=lSF (nl:=12) (nx:=s50_x_7) (dH s50_P 42 76 [0xb0b4c0b06b1b16c1c2cacab2b7d4b26b1b06b0b8b0b9b0c3b0b26b16b16b1ba6bbb2b2bcbdb2]) s50_cfg s50_l_7 s50_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_L:Lw true s50_R s50_T 9:=lSr s50_B s50_l_8 (by decide +kernel)

def s51_T:=0xaf40af40af40af4
def s51_R:List Nat:=[0,1,2,3]
def s51_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s51_B:bOK s51_T s51_R s51_E=true:=by decide +kernel
def s51_Z:List SD:=[(52428,4,[3,2,0],true),(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s51_Z_ok:∀ s∈s51_Z,SP true s51_R s51_T s:=zC (mS (w:=2) s51_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s51_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s51_B s19_B s19_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s51_B s29_B s29_L (by decide +kernel)) (zN))))
def s51_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[])]
def s51_t:Tb:=(s51_C.map (mC true s51_Z),[],[[]],[2,4,5,6,7,9,11],[0,1,3,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s51_tp:TP true s51_R s51_T s51_t:=mTP (cG s51_Z_ok (by decide +kernel)) (by decide +kernel)
def s51_PM:List Nat:=[4,16,32,64,128,512,2048]
def s51_QM:List Nat:=[1,2,8,256,1024,4096,8192,16384,32768]
def s51_C16:=t16 s51_t.cuts
def s51_K16:=t16 (s51_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s51_cfg:DC true s51_R s51_T s51_E s51_t 5 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s51_PM s51_QM s51_C16 s51_K16:=mDC s51_B s51_tp (by decide +kernel)
def s51_P:List (List Nat):=[[0,3,1,4,2,5,6]]
def s51_d_4:List (List Nat):=[[yt,y1,y0,y2,y3],[y1,y0,y2,y3,yb]]
set_option maxHeartbeats 0 in
theorem s51_l_4:LN true s51_T 4 s51_d_4:=lSF (nl:=0) (nx:=[]) (dH s51_P 5 5 [9218]) s51_cfg (LN0 true s51_T 3) rfl rfl (by decide +kernel)
def s51_x_4:=t16 s51_d_4
theorem s51_n_4:2=s51_d_4.length:=rfl
def s51_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s51_l_5:LN true s51_T 5 s51_d_5:=lSF (nl:=2) (nx:=s51_x_4) (dH s51_P 18 23 [0xe221e356330e120e2201e1]) s51_cfg s51_l_4 s51_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s51_L:Lw true s51_R s51_T 6:=lSr s51_B s51_l_5 (by decide +kernel)

def s52_T:=0x3eee3eee3eee3eee
def s52_R:List Nat:=[0,1,2,3]
def s52_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s52_B:bOK s52_T s52_R s52_E=true:=by decide +kernel
def s52_Z:List SD:=[(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s52_Z_ok:∀ s∈s52_Z,SP true s52_R s52_T s:=zC (mS (w:=0) s52_B s12_B s12_L (by decide +kernel)) (zN)
def s52_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s52_t:Tb:=(s52_C.map (mC true s52_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s52_tp:TP true s52_R s52_T s52_t:=mTP (cG s52_Z_ok (by decide +kernel)) (by decide +kernel)
def s52_PM:List Nat:=[2,4,8,32,64,128,512,1024,2048,4096,8192]
def s52_QM:List Nat:=[1,16,256,16384,32768]
def s52_C16:=t16 s52_t.cuts
def s52_K16:=t16 (s52_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s52_cfg:DC true s52_R s52_T s52_E s52_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s52_PM s52_QM s52_C16 s52_K16:=mDC s52_B s52_tp (by decide +kernel)
def s52_P:List (List Nat):=[[0]]
def s52_d_4:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s52_l_4:LN true s52_T 4 s52_d_4:=lSF (nl:=0) (nx:=[]) (dH s52_P 2 3 [228]) s52_cfg (LN0 true s52_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_L:Lw true s52_R s52_T 5:=lSr s52_B s52_l_4 (by decide +kernel)

def s53_T:=0x2ac82ac82ac82ac8
def s53_R:List Nat:=[0,1,2,3]
def s53_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s53_B:bOK s53_T s53_R s53_E=true:=by decide +kernel
def s53_Z:List SD:=[(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s53_Z_ok:∀ s∈s53_Z,SP true s53_R s53_T s:=zC (mS (w:=1) s53_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) s53_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) s53_B s18_B s18_L (by decide +kernel)) (zN)))
def s53_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s53_t:Tb:=(s53_C.map (mC true s53_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s53_tp:TP true s53_R s53_T s53_t:=mTP (cG s53_Z_ok (by decide +kernel)) (by decide +kernel)
def s53_PM:List Nat:=[8,64,128,512,2048,8192]
def s53_QM:List Nat:=[1,2,4,16,32,256,1024,4096,16384,32768]
def s53_C16:=t16 s53_t.cuts
def s53_K16:=t16 (s53_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s53_cfg:DC true s53_R s53_T s53_E s53_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s53_PM s53_QM s53_C16 s53_K16:=mDC s53_B s53_tp (by decide +kernel)
def s53_P:List (List Nat):=[[1,0,2,5,3,4,6]]
def s53_d_3:List (List Nat):=[[y1m,yq,y0,y3],[yz,y1,yq,y3]]
set_option maxHeartbeats 0 in
theorem s53_l_3:LN true s53_T 3 s53_d_3:=lSF (nl:=0) (nx:=[]) (dH s53_P 0 0 []) s53_cfg (LN0 true s53_T 2) rfl rfl (by decide +kernel)
def s53_x_3:=t16 s53_d_3
theorem s53_n_3:2=s53_d_3.length:=rfl
def s53_d_4:List (List Nat):=[[y1,yq,y0,y3],[y1,yl,y0,y2,y3],[yz,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s53_l_4:LN true s53_T 4 s53_d_4:=lSF (nl:=2) (nx:=s53_x_3) (dH s53_P 9 9 [5654970931]) s53_cfg s53_l_3 s53_n_3 rfl (by decide +kernel)
def s53_x_4:=t16 s53_d_4
theorem s53_n_4:3=s53_d_4.length:=rfl
def s53_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s53_l_5:LN true s53_T 5 s53_d_5:=lSF (nl:=3) (nx:=s53_x_4) (dH s53_P 22 24 [0x412101014141050e132620e1]) s53_cfg s53_l_4 s53_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_L:Lw true s53_R s53_T 6:=lSr s53_B s53_l_5 (by decide +kernel)

def s54_T:=0x83cc83cc83cc83cc
def s54_R:List Nat:=[0,1,2,3]
def s54_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s54_B:bOK s54_T s54_R s54_E=true:=by decide +kernel
def s54_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(50115,4,[0,1,3],false),(65280,4,[1,2,0],true)]
set_option maxHeartbeats 0 in
theorem s54_Z_ok:∀ s∈s54_Z,SP true s54_R s54_T s:=zC (mS (w:=0) s54_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s54_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s54_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s54_B s6_B s6_L (by decide +kernel)) (zN))))
def s54_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(3,[])]
def s54_t:Tb:=(s54_C.map (mC true s54_Z),[],[[]],[2,3,6,7,8,9,15],[0,1,4,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s54_tp:TP true s54_R s54_T s54_t:=mTP (cG s54_Z_ok (by decide +kernel)) (by decide +kernel)
def s54_PM:List Nat:=[4,8,64,128,256,512,32768]
def s54_QM:List Nat:=[1,2,16,32,1024,2048,4096,8192,16384]
def s54_C16:=t16 s54_t.cuts
def s54_K16:=t16 (s54_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s54_cfg:DC true s54_R s54_T s54_E s54_t 5 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s54_PM s54_QM s54_C16 s54_K16:=mDC s54_B s54_tp (by decide +kernel)
def s54_P:List (List Nat):=[[0,4,1,3,2,5,6]]
def s54_d_4:List (List Nat):=[[y1,yq,y0,y2,y3],[y1,y0,y2,ya,y3]]
set_option maxHeartbeats 0 in
theorem s54_l_4:LN true s54_T 4 s54_d_4:=lSF (nl:=0) (nx:=[]) (dH s54_P 5 5 [9218]) s54_cfg (LN0 true s54_T 3) rfl rfl (by decide +kernel)
def s54_x_4:=t16 s54_d_4
theorem s54_n_4:2=s54_d_4.length:=rfl
def s54_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s54_l_5:LN true s54_T 5 s54_d_5:=lSF (nl:=2) (nx:=s54_x_4) (dH s54_P 15 19 [0xe220e220e2256331e7]) s54_cfg s54_l_4 s54_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s54_L:Lw true s54_R s54_T 6:=lSr s54_B s54_l_5 (by decide +kernel)

def s55_T:=0xaaaf4e40aaaf4e4
def s55_R:List Nat:=[0,1,2,3,4]
def s55_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s55_B:bOK s55_T s55_R s55_E=true:=by decide +kernel
def s55_Z:List SD:=[(251662080,4,[0,4,1],false),(808464432,3,[0,3,4],false),(2290649224,4,[2,4,3],false),(13369548,4,[4,2,0],true),(855651072,4,[0,2,4],false),(255,3,[2,1,0],false),(4027576335,6,[0,1,2,4],false),(572662306,4,[2,4,3],false),(4278255360,6,[0,1,2,4],false),(2863289685,5,[1,0,2,3],false),(858993459,6,[0,2,3,4],false),(3435973836,6,[3,4,2,0],true)]
set_option maxHeartbeats 0 in
theorem s55_Z_ok:∀ s∈s55_Z,SP true s55_R s55_T s:=zC (mS (w:=8) s55_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=4) s55_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=3) s55_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=2) s55_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s55_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s55_B s1_B s1_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s55_B s51_B s51_L (by decide +kernel)) (zC (mS (w:=1) s55_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=8) s55_B s51_B s51_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s55_B s52_B s52_L (by decide +kernel)) (zC (mS (w:=0) s55_B s53_B s53_L (by decide +kernel)) (zC (mS (w:=2) s55_B s54_B s54_L (by decide +kernel)) (zN))))))))))))
def s55_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(0,0,2)]),(3,[(1,1,0)]),(4,[]),(3,[]),(5,[]),(6,[(0,0,3)]),(7,[]),(8,[(2,0,3)]),(9,[]),(10,[(0,1,2)]),(11,[(1,2,1)]),(11,[(3,2,1)]),(11,[]),(10,[]),(8,[])]
def s55_t:Tb:=(s55_C.map (mC true s55_Z),[],[[]],[2,5,6,7,10,12,13,14,15,17,19,21,23,25,27],[0,1,3,4,8,9,11,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s55_tp:TP true s55_R s55_T s55_t:=mTP (cG s55_Z_ok (by decide +kernel)) (by decide +kernel)
def s55_PM:List Nat:=[4,32,64,128,1024,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s55_QM:List Nat:=[1,2,8,16,256,512,2048,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s55_C16:=t16 s55_t.cuts
def s55_K16:=t16 (s55_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s55_cfg:DC true s55_R s55_T s55_E s55_t 18 18 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s55_PM s55_QM s55_C16 s55_K16:=mDC s55_B s55_tp (by decide +kernel)
def s55_P:List (List Nat):=[[0,1,2,7,3,6,5,4,20,18,19,21,9,10,12,13],[22,23,15,16,8,11,14,17]]
def s55_d_4:List (List Nat):=[[y1,y0,yy,y4,y3d],[y1,y0,y5m,y2,y4],[y3e,y1,y0,yy,y4]]
set_option maxHeartbeats 0 in
theorem s55_l_4:LN true s55_T 4 s55_d_4:=lSF (nl:=0) (nx:=[]) (dH s55_P 2 2 [1]) s55_cfg (LN0 true s55_T 3) rfl rfl (by decide +kernel)
def s55_x_4:=t16 s55_d_4
theorem s55_n_4:3=s55_d_4.length:=rfl
def s55_d_5:List (List Nat):=[[y1,y0,y2,y3,y4,y3d],[yc,y1,y0,yy,y4],[yP,y1,y0,yy,y2,y4],[y1,y0,yy,y4,yD],[y3e,y1,y0,y2,y3,y4],[y5n,y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s55_l_5:LN true s55_T 5 s55_d_5:=lSF (nl:=3) (nx:=s55_x_4) (dH s55_P 42 44 [0x219001e0091410e14141a00171008100710100211821]) s55_cfg s55_l_4 s55_n_4 rfl (by decide +kernel)
def s55_x_5:=t16 s55_d_5
theorem s55_n_5:6=s55_d_5.length:=rfl
def s55_d_6:List (List Nat):=[[yc,y1,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,y4],[yP,y1,y0,y2,y3,y4],[y1,y0,yy,y2,y4],[y1,y0,y2,y3,y4,yD],[yJ,y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s55_l_6:LN true s55_T 6 s55_d_6:=lSF (nl:=6) (nx:=s55_x_5) (dH s55_P 164 72 [0x1e021e0610e3105191321010e1102100a00103212e1316011070072e332233b93212e1b11601107b20e0ba752e132e1b18b214541b30e7a034840e71451b34,0xe6b00e0b4101b5112b41e200b00e21010150e4121b61e021e0610e310500bb1310e0100]) s55_cfg s55_l_5 s55_n_5 rfl (by decide +kernel)
def s55_x_6:=t16 s55_d_6
theorem s55_n_6:6=s55_d_6.length:=rfl
def s55_d_7:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s55_l_7:LN true s55_T 7 s55_d_7:=lSF (nl:=6) (nx:=s55_x_6) (dH s55_P 46 54 [0x22b722b802905002a2820260600262b76b820b000bc00b50b65050]) s55_cfg s55_l_6 s55_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s55_L:Lw true s55_R s55_T 8:=lSr s55_B s55_l_7 (by decide +kernel)

def s56_T:=0x2ca02ca02ca02ca
def s56_R:List Nat:=[0,1,2,3]
def s56_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s56_B:bOK s56_T s56_R s56_E=true:=by decide +kernel
def s56_Z:List SD:=[(43605,5,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s56_Z_ok:∀ s∈s56_Z,SP true s56_R s56_T s:=zC (mEq (src:=0) (dst:=3) s56_B s9_B s9_L (by decide +kernel)) (zN)
def s56_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s56_t:Tb:=(s56_C.map (mC true s56_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s56_tp:TP true s56_R s56_T s56_t:=mTP (cG s56_Z_ok (by decide +kernel)) (by decide +kernel)
def s56_PM:List Nat:=[2,8,64,128,512]
def s56_QM:List Nat:=[1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s56_C16:=t16 s56_t.cuts
def s56_K16:=t16 (s56_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s56_cfg:DC true s56_R s56_T s56_E s56_t 1 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s56_PM s56_QM s56_C16 s56_K16:=mDC s56_B s56_tp (by decide +kernel)
def s56_P:List (List Nat):=[[0]]
def s56_d_4:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s56_l_4:LN true s56_T 4 s56_d_4:=lSF (nl:=0) (nx:=[]) (dH s56_P 2 3 [225]) s56_cfg (LN0 true s56_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_L:Lw true s56_R s56_T 5:=lSr s56_B s56_l_4 (by decide +kernel)

def s57_T:=0x99e099e099e099e0
def s57_R:List Nat:=[0,1,2,3]
def s57_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s57_B:bOK s57_T s57_R s57_E=true:=by decide +kernel
def s57_Z:List SD:=[(61680,5,[0,1,3],false),(3855,4,[3,0,1],false),(13107,4,[2,3,0],false),(21845,4,[2,3,1],false),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s57_Z_ok:∀ s∈s57_Z,SP true s57_R s57_T s:=zC (mS (w:=4) s57_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s57_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s57_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s57_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s57_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=2) s57_B s1_B s1_L (by decide +kernel)) (zN))))))
def s57_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(2,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(2,[(2,0,1)])]
def s57_t:Tb:=(s57_C.map (mC true s57_Z),[],[[]],[5,6,7,8,11,12,15],[0,1,2,3,4,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s57_tp:TP true s57_R s57_T s57_t:=mTP (cG s57_Z_ok (by decide +kernel)) (by decide +kernel)
def s57_PM:List Nat:=[32,64,128,256,2048,4096,32768]
def s57_QM:List Nat:=[1,2,4,8,16,512,1024,8192,16384]
def s57_C16:=t16 s57_t.cuts
def s57_K16:=t16 (s57_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s57_cfg:DC true s57_R s57_T s57_E s57_t 15 15 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s57_PM s57_QM s57_C16 s57_K16:=mDC s57_B s57_tp (by decide +kernel)
def s57_P:List (List Nat):=[[0,2,3,1,4,5,6,15,17,18,19,20,14,16,21,7],[8,9,10,11,12,13]]
def s57_d_3:List (List Nat):=[[y1,y0,y2W,y3]]
set_option maxHeartbeats 0 in
theorem s57_l_3:LN true s57_T 3 s57_d_3:=lSF (nl:=0) (nx:=[]) (dH s57_P 0 0 []) s57_cfg (LN0 true s57_T 2) rfl rfl (by decide +kernel)
def s57_x_3:=t16 s57_d_3
theorem s57_n_3:1=s57_d_3.length:=rfl
def s57_d_4:List (List Nat):=[[y1,y0,y28,y2,y3],[y0n,y1,y0,y2,y3],[yr,y1,y0,yk,y3],[yr,y1,y0,y3,yb],[yr,yh,y1,y0,y3],[yr,y1,y0,y3,yi],[yr,yw,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s57_l_4:LN true s57_T 4 s57_d_4:=lSF (nl:=1) (nx:=s57_x_3) (dH s57_P 13 15 [0x3123045376b4b5]) s57_cfg s57_l_3 s57_n_3 rfl (by decide +kernel)
def s57_x_4:=t16 s57_d_4
theorem s57_n_4:7=s57_d_4.length:=rfl
def s57_d_5:List (List Nat):=[[y1,y0,yk,y2,y3],[y1,y0,y2,y3,yb],[yh,y1,y0,y2,y3],[y1,y0,y2,y3,yi],[yw,y1,y0,y2,y3],[yr,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s57_l_5:LN true s57_T 5 s57_d_5:=lSF (nl:=7) (nx:=s57_x_4) (dH s57_P 125 18 [0x1e021e02412154330400374b24b682e04241415b79303022421541340e04332242242422b8a24241e0515b9b0303011244251350e05331151151511bab33e50e,0x686b1696ab1b0b1b3]) s57_cfg s57_l_4 s57_n_4 rfl (by decide +kernel)
def s57_x_5:=t16 s57_d_5
theorem s57_n_5:6=s57_d_5.length:=rfl
def s57_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s57_l_6:LN true s57_T 6 s57_d_6:=lSF (nl:=6) (nx:=s57_x_5) (dH s57_P 20 25 [0x17210e12b2280e1191a0e1b00]) s57_cfg s57_l_5 s57_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s57_L:Lw true s57_R s57_T 7:=lSr s57_B s57_l_6 (by decide +kernel)

def s58_T:=0x29aca32029aca32
def s58_R:List Nat:=[0,1,2,3,4]
def s58_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s58_B:bOK s58_T s58_R s58_E=true:=by decide +kernel
def s58_Z:List SD:=[(3342387,4,[0,2,4],false),(1347440720,4,[4,1,3],true),(3233857728,4,[0,3,4],false),(11141290,4,[2,1,4],true),(4278255360,5,[0,1,2,4],false),(4294901760,7,[0,1,2,3],false),(65535,6,[3,1,0,2],false),(4042322160,7,[4,3,0,1],true),(202116108,4,[0,3,4],false),(168430090,4,[1,3,4],true),(3435973836,6,[0,2,3,4],false),(2863311530,7,[3,4,2,1],true),(858980352,4,[0,3,2],false),(21845,4,[2,1,3],false),(15728880,4,[1,0,4],true),(2694881440,5,[3,4,1],true),(16711935,7,[0,4,1,2],false),(65280,3,[1,0,2],false),(16711680,4,[0,1,2],false),(4042260480,4,[3,0,1],true)]
set_option maxHeartbeats 0 in
theorem s58_Z_ok:∀ s∈s58_Z,SP true s58_R s58_T s:=zC (mS (w:=0) s58_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) s58_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=6) s58_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s58_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) s58_B s56_B s56_L (by decide +kernel)) (zC (mS (w:=16) s58_B s49_B s49_L (by decide +kernel)) (zC (mS (w:=0) s58_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=4) s58_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=2) s58_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=1) s58_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s58_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=1) s58_B s57_B s57_L (by decide +kernel)) (zC (mS (w:=16) s58_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s58_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=4) s58_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=5) s58_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s58_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=8) s58_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=16) s58_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=20) s58_B s16_B s16_L (by decide +kernel)) (zN))))))))))))))))))))
def s58_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(4,[]),(5,[(1,0,3)]),(6,[]),(7,[(0,2,0),(1,4,1)]),(8,[]),(6,[(3,1,3)]),(5,[(2,1,3),(3,4,2)]),(9,[]),(10,[(3,2,3)]),(7,[(3,1,0),(3,4,3)]),(11,[(3,3,2),(3,0,1),(3,5,3)]),(7,[(2,3,1)]),(6,[(2,1,0),(3,4,3)]),(11,[(2,3,0),(3,4,2)]),(12,[]),(5,[(0,3,2),(2,0,4)]),(11,[(3,3,2)]),(13,[]),(13,[(3,1,0)]),(14,[]),(5,[(2,2,3)]),(6,[(2,3,0)]),(5,[(2,0,1),(3,4,2)]),(5,[(2,0,1),(1,4,3)]),(13,[(0,1,0)]),(15,[(2,2,0)]),(5,[(0,0,2)]),(7,[(2,2,1)]),(6,[(0,1,3)]),(5,[(2,0,3)]),(13,[(2,0,2)]),(5,[(2,0,3),(2,2,3)]),(16,[(0,0,1)]),(17,[]),(5,[(3,1,2)]),(11,[(1,3,0)]),(7,[(0,2,0),(1,3,1)]),(5,[(1,1,3)]),(11,[(2,3,0)]),(7,[(0,2,0),(2,3,1)]),(10,[(0,0,3)]),(16,[(3,2,3)]),(10,[]),(5,[(3,1,2),(1,4,3)]),(18,[]),(7,[(3,1,0)]),(11,[(3,3,2),(3,0,1)]),(5,[(2,1,3),(2,2,3)]),(19,[]),(11,[(0,3,1)]),(7,[(0,3,0)]),(11,[(0,3,1),(1,4,0)]),(11,[(3,3,1),(1,4,0)]),(16,[(0,3,1),(2,0,4)]),(11,[(3,0,1),(3,4,3)]),(7,[]),(11,[]),(5,[(2,0,1)]),(15,[]),(16,[(0,0,3)]),(16,[]),(7,[(0,2,0)]),(5,[]),(11,[(3,3,1)]),(16,[(0,3,1)]),(11,[(3,0,1)])]
def s58_t:Tb:=(s58_C.map (mC true s58_Z),[],[[]],[1,4,5,9,11,14,15,17,19,20,23,25],[0,2,3,6,7,8,10,12,13,16,18,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s58_tp:TP true s58_R s58_T s58_t:=mTP (cG s58_Z_ok (by decide +kernel)) (by decide +kernel)
def s58_PM:List Nat:=[2,16,32,512,2048,16384,32768,131072,524288,1048576,8388608,33554432]
def s58_QM:List Nat:=[1,4,8,64,128,256,1024,4096,8192,65536,262144,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s58_C16:=t16 s58_t.cuts
def s58_K16:=t16 (s58_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s58_cfg:DC true s58_R s58_T s58_E s58_t 71 71 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s58_PM s58_QM s58_C16 s58_K16:=mDC s58_B s58_tp (by decide +kernel)
def s58_P:List (List Nat):=[[0,1,2,7,9,5,3,12,6,19,16,47,22,21,37,11],[10,4,38,67,60,65,39,24,46,61,13,30,71,72,77,84],[14,25,31,34,43,78,79,80,54,18,20,73,74,50,83,8],[26,32,33,35,75,40,76,81,82,53,85,101,70,17,23,27],[29,36,42,49,55,56,86,62,63,88,89,90,94,95,96,97],[98,102,105,115,116,121,68,15,28,41,44,45,48,51,52,57],[58,59,64,87,91,92,93,66,99,100,103,104,106,107,108,109],[110,111,112,113,114,117,118,119,120,122,123,124,125,126,127,128],[69,129,130,131,132]]
def s58_d_5:List (List Nat):=[[y1,y0,y2X,y2,y3,y4],[y29,y0E,y0,y0g,y3,y4]]
set_option maxHeartbeats 0 in
theorem s58_l_5:LN true s58_T 5 s58_d_5:=lSF (nl:=0) (nx:=[]) (dH s58_P 1 1 [0]) s58_cfg (LN0 true s58_T 4) rfl rfl (by decide +kernel)
def s58_x_5:=t16 s58_d_5
theorem s58_n_5:2=s58_d_5.length:=rfl
def s58_d_6:List (List Nat):=[[y1,y0,y5o,y3,y4],[yr,y1,y23,y0,y2,y4],[y1,yq,y0,y2,y3,y0v,y4],[y7,y1,y0,y2,y3,y0v,y4],[y1,y2Y,y0,y2,y3,y4],[y1,y5p,y0,y2,y3,y4],[yQ,y1,y0,y0g,y3,y4],[y7,y1,y3f,y2,y3,y4],[y0E,y1,y0,y0g,y2,y3,y4],[y0E,y1,y0,y0g,y3,y4],[yz,y29,y1,y0,y2,y3,y4],[yz,y29,y1,y0,y0g,y3,y4],[y5q,y1,y0,y0g,y3,y4],[yz,y25,y1,y0,y2,y3,y4],[y2a,y1,y0,y3,y5r,y4],[y31,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s58_l_6:LN true s58_T 6 s58_d_6:=lSF (nl:=2) (nx:=s58_x_5) (dH s58_P 231 38 [0xe11e10e11e10ed1e10e120e11010010610202b6b66156252c183d441b5b51e301100110055062261e00100110411402206006b6b6b4b40220477405507b477b,0x4e07b6b67b4b6b6bf0e23301c5f1c010e1b5b512164224610050e34a240e1f02b4b4f0200cec2009ce0e250201711405007027c21507e10220b4405504e0b444,0x701140040e07e30e2432931ef204e71e5cfe1]) s58_cfg s58_l_5 s58_n_5 rfl (by decide +kernel)
def s58_x_6:=t16 s58_d_6
theorem s58_n_6:16=s58_d_6.length:=rfl
def s58_d_7:List (List Nat):=[[y1J,y1,y0,y2,y3,y4],[y9,y1,y0,yO,y3,y4],[y02,y9,y1,y0,y3,y4],[y02,y1,y0,y2,y3,y4],[y02,y1,y0,y3,y4],[y1,y0,y2,y3,y0B,y4],[y5s,y1,y0,y2,y3,y4],[y9,y1,yq,y2,y3,y4],[y7,y9,y1,y2,y3,y4],[yr,y9,y1,y0,y2,y3,y4],[y1,y0,y0X,y2,y3,y4],[y1,y0,y2,y3,y09,y4],[yg,y1,yq,y2,y3,y4],[y32,y1,y0,y2,y3,y4],[yz,yj,y1,y0,y2,y3,y4],[y1,y23,y0,y2,y3,y4],[y1,y0,y24,y2,y3,y4],[ym,y1,yq,y0,y2,y3,y4],[ym,y7,y1,y0,y2,y3,y4],[ym,yr,y1,y0,y2,y4],[y5t,y1,y0,y2,y3,y4],[y33,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y0v,y4],[yQ,y1,yq,y0,y2,y3,y4],[y7,yQ,y1,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,yi,y4],[yz,yQ,y1,y0,y2,y3,y4],[yr,yQ,y1,y0,y2,y3,y4],[y1m,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y2U,y4],[y5u,y1,y0,y2,y3,y4],[yY,y1,yq,y0,y2,y3,y4],[yp,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yE,y4],[yY,y7,y1,y0,y2,y3,y4],[y1w,y1,y0,y2,y3,y4],[y1,y0,y0w,y2,y3,y4],[yz,y0E,y1,y0,y2,y3,y4],[y0E,y1,y0,y2,y3,y4],[yz,y1,y0,y5v,y3,y4],[yz,y1,y0,y0g,y2,y3,y4],[yz,y1,y0,y0g,y3,y4],[y1,y0,y0g,y2,y3,y4],[y1,y0,y0g,y3,y4],[yz,yr,y1,y0,y2,y4],[yz,y1,y0,yI,y2,y3,y4],[y5w,y1,y0,y2,y3,y4],[y2a,y1,y0,y2,y3,y4],[y2a,y1,y0,y3,y4],[y1,y0,y2,y3,y18,y4],[yr,y1,y0O,y0,y2,y3,y4],[y34,y1,y0,y2,y3,y4],[y1,y0F,y0,y2,y3,y4],[y1,y0,y2,y3,y0u,y4],[y1x,y1,y0,y2,y3,y4],[y1,y2V,y0,y2,y3,y4],[y25,y1,y0,y2,y3,y4],[y5x,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y26,y4],[y36,y1,y0,y2,y3,y4],[y1,y3f,y0,y2,y3,y4],[y1,y0,y27,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s58_l_7:LN true s58_T 7 s58_d_7:=lSF (nl:=16) (nx:=s58_x_6) (dH s58_P 3000 45 [0x10e21b20e880e030e11e10e11e10ed1e10e310e21b20e890e09010e21e10e11e10e210e9101e30e210a1e10e110e21e10010eb90e09010e61e10e91e5001e0,0x20e41e0500131e081101101e501101e1001100140e2202001e0400141e0411090b11e10140014041410410071017170e2404090b10e11e10e110e16010016160,0xefb010500b11910e750e050010e41a0e11c10e380e030e11e10e11e10ed101e10e310e1a0e410eb10e21e10e11e10010e91e10e1171e40e172027271e001e0a0,0x1e00e2101e401101e10011001e171090f030e040bc5050e01e10e310494b1010e11a00140010e0100c60d510e11010e01001e201ef3001e00121e22e61e101e0,0x510131e081e7b1f04f04b102101e101611011660e116160102002002002200220202041550541155114141e10550f1d5535e08550e01121e301101e101e001e2,0x1101e2210e220201101e1090f051e10121e001e251e081e031ef4065564e11e56565010c04c004041e0661664a1e04e022b1c7c7b12202206605504b44c0622,0x66226440e02010e3101e10e116160e310e040e880e030ef00c2091910e11e201e3d61ef1001e00121e246e14e11e101e0610161e061e361141e16e10e2102101,0xe41e20191d70106101001e0010e210e2c80b1010e01e2761e1220e02101e021e0417191b517161e30e05507c87b11e1b2110110010110710171e05a1e9c21eb,0x51e25e11615e11ef00d8f06f06d81e10e020e010e310e040e820e030e1101e10e113130ea30e13313910e11e78101e02101e101e0510161e081ef904e23e1431,0xe231e13e1161611d41d41e06116116611601616d011d16b35e0650525052838e16151541155118181e166835665e18355660661e0001221e10e02101e10d0101,0x7117b21e671e1716b776b6338b68831e07b6b611b6b61e071d92121e171b21e3716b776378e0b5331102101e021e040d1101b51e1b21e0b51171e0b5bb71e1b5,0x7b5bb99022042240550100b722121b70066daf1e161669969696e0b6b67171b7f079966b6338b68830109b7db09091e096b2691166791e097c39b3398e0933b4,0xb4022042240b75e0b30066c9f1f6b4b466996b6b6b3b7b79661e071bc5151e171b21e17f207961e0378e07331102101e10510161e2711b3b7d5c661e2660e212,0x11001e5001511001e081e030011001e30171101e2701010e220201101e1090b10e12e10e420100b77970ef8020e1102002e10e720e020e060e010e24bd0e380e,0x30e142240e17e10ed42420e117710e0d7025020e1d7020e1411490e16b100f050e0b50e28030c50e29001e10121e00101e5b210151e001e081e031121ea71e5,0x71e1b02b02b12b121e5b1e102204224055051565156b77f217020200200200210022020204025500545bd210e24242e10505535e085e022b5bff085b55b52217,0xb510b52e0b50ca4b5121b544b5900bf66b1bfbf0e05503bf8e0b533f03bfd2f220bf0c50e1b5b50b50b50010e810e010e880e030e31e10e31e10ed1e10e82010,0x2e10e17e10ef8020e820e020e32e10e2660e060e41100cbcc0e09090e342240e19b4b490e1990e250e21211001e5001511001e081e030011001e10151101e2b,0x101010e290901e101e105050e0c00e010e2abd0e390e090e1a22a0e19e10ef1050a2a20e270cb0e0210e12a0e3b40946dc64aa40ef0020204b4490e150504b44,0xa0e070e0cc0e2aa0e3b40e090e14cedd40e19b4b4ce0ef10504b4490e2220414641464427274405507b4b4700210022002400240e22020e25522004348484300,0x25e000442b4442a0505044047740550c3b4b4704040e240405504b44d3050505e0a0122015051054025101550505e20252e0050e05e102204224b7c0f23c0020,0x20202424217719403094de0404334a1a14e022388346c46b79024b004029224e2055022442b4420e21211001e5001511001e061e030011001e101cd1101e2301,0x10e230301101e30303414646410021220e44545002e01383302204427274407703e173002400240e2202002f0944003323e0230303474704400df403e104400,0x7b103e1bb30e230303030e1b1f0ab1f0a0e150e1601003e10efb0105003e10e550e050e024cd4b10e040bc5050e6204338488306100d8d5c60e11a00440e220e,0x40e020044001e10121e001e60151e0010161e031121ed31e192923323921e53e1212e01262e57e13e1202e202e102e05202021282ef5032e13e10220422405e,0xf24515651563e1020200200200220022002002042550542155213232e103505e03550e11e10121e00101e40151e001e081e031e951e571e16556b14b141e56,0x5650e06010e342240e197970e310e040e880e030e240eb42420e11e10121e001e60151e001e061e031e971e531e1f254c443e1de31e53e10e060e010e310e080,0xe820e030e142240e13e1930e240e830e132320e1b144747745e215651563e14e15e205250523e1de3545e28515e003e15e135e235e0051e20121e001e60151e0,0x10161e031e751e531e165563e1f0831e56656650e06010e3b1c5c5f260e13e10e310e040e820e030e2ca0e830e13e10e14e21464b2414f0b464e175573e1404,0x240424e45543e1435e0405e1403031383345e143e4535]) s58_cfg s58_l_6 s58_n_6 rfl (by decide +kernel)
def s58_x_7:=t16 s58_d_7
theorem s58_n_7:62=s58_d_7.length:=rfl
def s58_d_8:List (List Nat):=[[y9,y1,y0,y2,y3,y4],[yg,y1,y0,y2,y3,y4],[yj,y1,y0,y2,y3,y4],[ym,y1,y0,y2,y3,y4],[yQ,y1,y0,y2,y3,y4],[y1,yq,y0,y2,y3,y4],[y7,y1,y0,y2,y3,y4],[y1,y0,y2,y3,yi,y4],[yz,y1,y0,y2,y3,y4],[y1,y0O,y0,y2,y3,y4],[yo,y1,y0,y2,y3,y4],[yr,y1,y0,y2,y3,y4],[y1,y0,yI,y2,y3,y4],[yY,y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s58_l_8:LN true s58_T 8 s58_d_8:=lSF (nl:=62) (nx:=s58_x_7) (dH s58_P 1041 66 [0x1b0b00b2b20c11c2ab90a1d0d1d90b30db0c30b303980893b2b2b01b00b21e10b210191b20ca10b0cb0e290901cc0b1191090b11b0be2b2b21b01a1a1dc1b3b0,0xdd1b0b0b313b1818b131b02b2e0b01e2b21b21b21b22d3112b0b02b02b12b0241414141b1f0cf0cb11aa1c14b01b04f0d1b2b21b3c0f0d1c4c0b313b1818b131,0x4171b2a1a1b2171717174114f274df4b14c7441414141b1c7c7b11b3b31c36b01b06f0b1c41a1a1f286b2b213681863161611d61d611b36b26b2b31616f0e11f,0xf6556b1c8c8b16ba15f101b11c816565188133b0133f29131a131f2a133f2b133b33e01b21b211be1f2c11b21b28b281833f1111f12b3f13f14b33388b83b31,0xf1513318b813388b330c12b22f2d0b20ca22d30422407f0e0f117970aa2b0b00b30f2e0f000b3032808232b0a0a2b00e220202404242090f162b07b22b27f2f2,0xaa2b0b92b3b0f302b0bdb323bb828b03b0cb22b0742b224b2bd7f0f7f127bb72b02a2b0abd2b02b02bb24bd242bd42bb4bb2bdbbbbf170220422405500f312b2,0x2b00b2f13daf07da02020b0b30b00b30b3b3020202500f322a2b00a42420bab00505032808230c3c9b20b2f33f340b3b30f00af35ab90af36f37f38f390b0b00,0x39808930c9b00dfaac90550f1499c90a0b00b30b00b0b309090ba55f180f19a9a0505033b23f3a030b0b10b1cdb1cd0cdb103388b8308803e0ab903e0f3bf3c0,0x30f3d030b33e00b00b00e18b0808330f09f1a03388b8308b8033233b2233f3e288232a232f3f233f40233b33e092294224b1f1bb1f1b38832e1929233288b084,0x242328238835c47b25b27f415f004b05b04f424b3b35aa53bc858bc3cc4474774bcba55f107f157c674e1bcba55f184f1a4c644b35ae0b34a4abc5bc5b14473e,0xb23f43334774b17b173388b83e1b03f44334e1f454f1943388b838e03e0f463e0b33e04a4a8a8e03e0883533b2533f47533b0533f48533a533f495883e0b1f0,0x1b1f01b1d2b1f01b155b33883f16d2d2f17b355b33388b83b355b33883e0588b38]) s58_cfg s58_l_7 s58_n_7 rfl (by decide +kernel)
def s58_x_8:=t16 s58_d_8
theorem s58_n_8:14=s58_d_8.length:=rfl
def s58_d_9:List (List Nat):=[[y1,y0,y2,y3,y4]]
set_option maxHeartbeats 0 in
theorem s58_l_9:LN true s58_T 9 s58_d_9:=lSF (nl:=14) (nx:=s58_x_8) (dH s58_P 40 80 [0xc1bec2bed0b9b9bebabed1bed9beb8bedbb9b9c3bacacbbaccb8b8dcbab9ddb9d3b9b8b9bab8bac4]) s58_cfg s58_l_8 s58_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s58_L:Lw true s58_R s58_T 10:=lSr s58_B s58_l_9 (by decide +kernel)

def stop_T:=0x3003c782f582c782
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,9,25),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0x1111000011110000,4,[3,2,5],false),(0xcccc00000000,3,[2,3,0],false),(0x505000005050000,4,[3,1,5],false),(0xaa00aa00aa00aa00,7,[5,1,4,2],true),(855651072,4,[0,2,4],true),(0xff000000ff0000,6,[0,1,2,5],false),(0x1111111111111111,7,[3,4,2,5],false),(0xff000000ff000000,4,[5,1,0,2],true),(0xaaaa000000000000,4,[1,2,3],true),(255,4,[0,1,2],false),(858993459,7,[3,4,2,0],false),(65535,6,[1,2,3,0],false),(0xf0f0f0f000000000,6,[3,0,1,4],false),(65280,4,[0,2,1],true),(0xa000a000a000a000,4,[1,4,5],false),(0x5555000000000000,4,[1,2,3],true),(0x5000500050005000,4,[1,4,5],false),(0xaa000000aa0000,4,[5,1,2],true),(50529027,4,[0,3,4],false),(0xffff00000000,6,[1,2,3,0],false),(16711680,4,[0,1,2],false),(0x9999999999999999,10,[2,3,0,4,5],false),(0xffffffff00000000,10,[2,3,0,1,4],false),(0xf0f00000000,3,[3,0,1],false),(0x3333333333333333,9,[3,4,2,0,5],false),(0x303030303030303,6,[0,5,3,4],false),(572662306,4,[2,3,4],true),(0xaaaa0000aaaa0000,6,[5,1,3,2],true),(0x303000003030000,4,[0,5,3],false),(0xf000f000f000f00,4,[0,4,5,1],true),(0xcccccccc33333333,10,[3,2,0,1,4],false),(0x5555555555555555,9,[3,2,1,4,5],false),(0x5555000055550000,6,[3,2,1,5],false),(0xf0f0f0f00000000,6,[3,0,4,1],false),(0xffff0000ffff0000,9,[2,3,0,1,5],false),(0xf00ff00ff00ff00f,8,[2,0,4,5,1],false),(0xf0f0f0f00f0f0f0f,10,[3,2,0,1,4],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=16) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=34) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=16) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=9) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=8) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=16) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=24) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=49) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=36) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=8) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=13) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=48) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=12) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=17) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=32) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=16) stop_B s10_B s10_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=32) stop_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=32) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) stop_B s37_B s37_L (by decide +kernel)) (zC (mS (w:=0) stop_B s36_B s36_L (by decide +kernel)) (zC (mS (w:=1) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=17) stop_B s38_B s38_L (by decide +kernel)) (zC (mS (w:=16) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=8) stop_B s39_B s39_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=5) stop_B s44_B s44_L (by decide +kernel)) (zC (mS (w:=0) stop_B s46_B s46_L (by decide +kernel)) (zC (mS (w:=16) stop_B s45_B s45_L (by decide +kernel)) (zC (mS (w:=32) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=16) stop_B s50_B s50_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) stop_B s55_B s55_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=5) stop_B s58_B s58_L (by decide +kernel)) (zN)))))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(3,1,3),(0,2,0)]),(4,[]),(2,[(1,0,1)]),(5,[]),(6,[(0,0,1),(0,1,3)]),(3,[(3,1,3),(1,1,2),(0,2,0)]),(7,[]),(8,[]),(6,[(1,2,0),(0,0,1),(0,1,3)]),(9,[]),(10,[(3,3,0),(0,0,1)]),(5,[(3,1,2)]),(5,[(1,1,2)]),(8,[(1,0,2)]),(10,[(1,2,3),(0,0,1)]),(10,[(3,2,3),(0,0,1)]),(5,[(3,1,2),(3,4,0)]),(10,[(0,0,1),(1,2,4)]),(10,[(0,0,1),(3,2,4)]),(5,[(3,1,2),(1,4,3)]),(5,[(3,2,1)]),(10,[(0,0,1),(2,2,4),(3,2,4)]),(3,[(3,1,2),(0,2,0)]),(10,[(1,3,2)]),(3,[(0,2,0),(2,1,4)]),(11,[]),(3,[(1,1,3),(0,2,0)]),(3,[(3,1,3),(3,4,0)]),(6,[(3,2,0),(3,2,3)]),(6,[(3,2,0),(0,0,1)]),(6,[(0,0,1)]),(3,[(3,1,3),(1,1,2)]),(11,[(1,3,2)]),(11,[(1,3,2),(3,1,4)]),(12,[(1,2,3)]),(13,[]),(6,[(3,2,1),(0,4,0)]),(3,[(1,1,2),(0,2,0)]),(14,[(0,1,2)]),(15,[]),(3,[(0,2,0)]),(12,[]),(10,[(3,3,0),(1,4,2)]),(3,[(3,1,3)]),(16,[]),(6,[(1,2,0),(0,0,1)]),(10,[(3,3,0),(1,2,4),(0,0,1)]),(10,[(0,0,1),(2,2,4)]),(14,[]),(17,[]),(4,[(3,1,0)]),(10,[(3,2,3),(3,2,0)]),(10,[(3,2,3)]),(3,[(3,1,3),(0,2,0),(1,4,5)]),(18,[]),(19,[]),(10,[(0,0,1)]),(20,[]),(21,[(1,0,1),(0,5,3),(0,3,4)]),(22,[(3,3,0),(0,1,4),(1,5,4)]),(23,[]),(24,[(0,0,1),(1,2,5)]),(11,[(3,1,0)]),(18,[(0,1,2)]),(25,[(0,2,3)]),(5,[(0,2,1)]),(3,[(0,2,0),(2,3,4)]),(26,[]),(3,[(0,1,0)]),(3,[(3,1,2)]),(6,[(0,1,3)]),(11,[(1,3,1)]),(27,[]),(22,[(1,2,1),(1,3,0),(3,3,5)]),(27,[(1,1,3)]),(28,[]),(21,[(3,0,1),(1,5,2)]),(22,[(1,2,1),(3,3,0),(3,6,5)]),(6,[(2,0,2)]),(29,[]),(6,[(3,2,3)]),(30,[(1,2,0),(3,1,5)]),(6,[(3,0,1)]),(25,[(1,0,2)]),(6,[(3,2,1)]),(31,[(3,1,0),(0,3,4)]),(3,[(1,1,2)]),(27,[(1,1,2)]),(31,[(0,0,3),(0,3,4)]),(32,[]),(22,[(3,2,1),(1,5,3),(3,3,0)]),(6,[(1,0,2)]),(12,[(3,2,3)]),(31,[(1,0,1),(0,3,4)]),(22,[(3,2,1),(3,3,0),(1,6,5)]),(25,[(3,0,2)]),(22,[(3,3,0),(1,5,2)]),(33,[]),(22,[(3,3,0),(1,5,2),(0,1,4)]),(22,[(3,3,0),(3,5,2),(0,1,4)]),(22,[(3,3,0),(3,5,2),(3,1,4)]),(34,[(3,3,0),(1,5,1)]),(22,[(3,3,0),(1,5,1),(0,1,4)]),(25,[]),(22,[(3,3,0),(3,5,1),(0,1,4)]),(22,[(3,3,0),(3,5,1),(3,1,4)]),(21,[(1,0,1),(0,5,3)]),(24,[(3,2,0),(0,1,4)]),(21,[(3,0,1),(3,5,3)]),(22,[(3,3,0),(0,1,4),(1,5,6)]),(34,[(3,3,0),(1,3,1)]),(22,[(3,3,0),(0,1,4),(1,3,6)]),(22,[(3,3,0),(3,1,4),(1,6,5)]),(10,[]),(34,[(3,3,0),(1,5,4)]),(10,[(3,2,0)]),(22,[(1,3,1),(3,0,4),(1,6,3)]),(10,[(3,1,0)]),(35,[(0,2,3)]),(24,[(1,2,0),(0,5,1)]),(24,[(3,2,0),(0,5,1)]),(24,[(3,2,0),(3,5,1)]),(31,[(3,1,0),(1,5,2),(3,6,3)]),(21,[(3,0,1),(1,5,2),(0,3,4)]),(31,[(3,1,0),(1,5,2),(0,3,4)]),(22,[(3,0,4),(1,5,3),(0,6,1)]),(22,[(3,0,4),(1,5,3),(2,6,1)]),(34,[(1,3,1),(3,0,5)]),(3,[(1,1,2),(0,3,4)]),(22,[(0,1,4),(1,3,5),(0,0,6)]),(3,[(1,1,2),(2,3,4)]),(24,[(0,0,1),(3,2,5)]),(21,[(0,1,3),(1,0,5),(0,3,4)]),(34,[(1,0,1),(3,3,5)]),(3,[(2,3,2),(1,4,1)]),(31,[(0,3,4)]),(34,[(1,2,4),(2,0,4)]),(30,[(1,2,1)]),(3,[]),(22,[(1,2,0),(3,3,5)]),(6,[]),(34,[]),(22,[(3,2,0),(1,5,3)]),(22,[(1,2,1),(1,3,0)]),(22,[(1,2,1),(3,3,0)]),(30,[(1,2,0)]),(22,[(1,2,1),(3,3,1)]),(22,[(1,2,1),(3,3,5)]),(31,[(0,1,3)]),(31,[(0,0,3)]),(22,[(1,2,1),(0,1,4)]),(22,[(3,2,1),(1,5,3)]),(22,[(3,2,1),(1,3,0)]),(22,[(3,2,1),(3,3,0)]),(30,[(3,2,0)]),(22,[(3,2,1),(3,3,1)]),(3,[(0,3,2)]),(22,[(3,2,1),(0,1,4)]),(34,[(1,3,0)]),(24,[(3,2,0)]),(34,[(3,3,0)]),(24,[(0,0,1)]),(24,[(3,0,1)]),(24,[(1,2,3)]),(22,[(3,3,0),(3,5,2)]),(22,[(3,3,0),(1,5,1)]),(22,[(3,3,0),(3,5,1)]),(34,[(3,3,0),(3,5,4)]),(21,[(1,0,1)]),(30,[(1,1,0)]),(24,[(1,2,0)]),(31,[(3,1,0)]),(30,[(3,1,0)]),(24,[(1,1,2)]),(31,[(3,1,3)]),(22,[(3,3,0),(0,1,4)]),(21,[(3,1,3)]),(22,[(3,3,0),(3,1,4)]),(24,[(3,2,1)]),(34,[(1,3,1)]),(34,[(2,3,0)]),(34,[(0,3,0)]),(24,[(3,1,0)]),(22,[(0,0,1),(1,2,5)]),(22,[(0,0,1),(1,3,5)]),(35,[]),(34,[(2,0,1)]),(22,[(1,0,1),(3,3,5)]),(34,[(1,0,1)]),(22,[(2,0,1),(1,5,3)]),(22,[(3,0,1),(1,5,3)]),(31,[(3,1,0),(3,5,3)]),(31,[(0,1,3),(1,2,5)]),(31,[(0,1,3),(3,5,0)]),(22,[(3,0,4),(1,5,3)]),(3,[(2,3,2)]),(22,[]),(34,[(1,2,4)]),(34,[(2,2,4)]),(36,[(2,1,4)]),(34,[(1,0,4)]),(34,[(2,0,4)]),(22,[(1,1,4)]),(22,[(1,2,3)]),(31,[]),(22,[(1,2,0)]),(22,[(3,2,0)]),(22,[(1,2,1)]),(22,[(3,2,1)]),(24,[]),(22,[(1,3,0)]),(22,[(3,3,0)]),(30,[]),(22,[(1,3,1)]),(22,[(3,3,1)]),(21,[(0,0,1)]),(31,[(0,1,0)]),(22,[(0,0,1)]),(22,[(3,0,1)]),(22,[(1,0,1)]),(22,[(2,0,1)]),(22,[(0,1,4)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[1,7,8,9,10,14,15,17,23,24,26,28,29,30,31,33,39,40,41,42,46,47,48,49,60,61],[0,2,3,4,5,6,11,12,13,16,18,19,20,21,22,25,27,32,34,35,36,37,38,43,44,45,50,51,52,53,54,55,56,57,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[2,128,256,512,1024,16384,32768,131072,8388608,16777216,67108864,268435456,536870912,1073741824,2147483648,8589934592,549755813888,1099511627776,2199023255552,4398046511104,70368744177664,0x800000000000,281474976710656,562949953421312,0x1000000000000000,0x2000000000000000]
def stop_QM:List Nat:=[1,4,8,16,32,64,2048,4096,8192,65536,262144,524288,1048576,2097152,4194304,33554432,134217728,4294967296,17179869184,34359738368,68719476736,137438953472,274877906944,8796093022208,17592186044416,35184372088832,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 225 225 274877906943 26 38 274877906944 (oL [274877906945,0x40000000010000,4294967296,281474976711680,67108864,4398046511120,0x400000000100000,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,0x4000000001000]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[2,1,0,6,4,3,12,10,28,43,44,26,37,38,33,47],[57,116,141,100,46,5,9,106,41,14,75,15,7,144,59,52],[138,143,51,25,78,99,58,73,17,18,23,55,29,81,21,63],[42,70,35,92,20,66,212,8,13,16,19,30,36,67,72,199],[34,45,163,164,31,89,161,229,94,227,40,69,162,118,226,228],[239,247,91,225,236,237,241,270,83,207,231,230,238,243,256,266],[110,232,234,240,242,244,246,249,251,258,262,268,271,272,276,278],[181,233,248,250,255,259,307,173,235,54,254,257,64,264,267,274],[76,79,80,85,289,293,297,319,326,360,362,149,165,177,182,39],[245,252,253,260,275,88,261,279,280,284,288,290,292,294,296,304],[320,120,330,341,342,343,130,146,152,154,308,191,53,60,65,265],[269,277,82,93,263,273,281,282,285,287,299,303,305,309,311,315],[317,318,321,324,327,331,332,338,339,340,344,347,350,363,151,174],[189,22,48,50,77,86,87,286,291,295,300,301,302,104,306,310],[312,313,314,316,322,323,325,329,335,336,337,345,346,348,349,354],[355,359,361,364,365,366,367,351,220,97,283,298,328,333,334,352],[353,356,357,358,136,368,142,373,426,202,206]]
def stop_d_5:List (List Nat):=[[y1,y0o,y2,y8,yd,y6],[yA,y7,y1,yb,yd,y6],[yA,y7,yh,y1,yd,y6],[y1y,yh,y1,y0,y4,y5],[y0h,yA,yh,y1,y0,y6],[y1z,y1,y2,y3,yd,y6],[yA,y1z,y1,y3,yd,y6],[yA,y1y,y1,y0,y3,y6]]
set_option maxHeartbeats 0 in
theorem stop_l_5:LN true stop_T 5 stop_d_5:=lSF (nl:=0) (nx:=[]) (dH stop_P 3 3 [545]) stop_cfg (LN0 true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5:=t16 stop_d_5
theorem stop_n_5:8=stop_d_5.length:=rfl
def stop_d_6:List (List Nat):=[[y1,y0o,y2,y8,yd,y4,y5],[y1,y0,y0o,y2,y8,y6],[y7,y1,y2,y8,yb,yd,y6],[yA,y7,y1,yb,yd,y4,y5],[y7,y1,y2,yb,yd,y6],[y1,y0,yU,y2,yb,yd,y6],[yA,y1,y0,y2,yb,yd,y6],[y0G,y1,y0,y2,y8,yb,y6],[y1,y0,y0Q,y2,y8,yb,y6],[y0R,y1,y0,y2,y8,y6],[yA,y7,yh,y1,yd,y4,y5],[y7,yh,y1,y2,yd,y6],[yh,y1,y0,yU,y0x,y4,y5],[yh,y1,y0,yU,y2,yd,y6],[yh,y1,y0,y2,yd,y0x,y6],[y0h,yA,yh,y1,y0,y4,y5],[y0h,yh,y1,y0,y2,yd,y6],[yA,yh,y1,y0,y2,yd,y6],[yF,y0i,y2,y3,yd,y5],[yF,yG,y2,y3,yd,y4],[y7,yF,y2,y3,yd,y6],[yF,y0,y2,y8,y3,yK],[yp,y0,y2,y8,yE,y6],[yp,y0,y2,y3,y1d,y6],[yp,y0,yL,y2,y8,y6],[yp,y0i,y2,y3,yd,y5],[yp,yG,y2,y3,yd,y4],[y7,yp,y2,y3,yd,y6],[yp,y0,y2,y8,y3,yK],[y7,y1,y2,yE,yd,y6],[y1,y0,y2,y8,yE,yK],[y7,y1,y2,y3,y1A,y6],[y1,y0,y2,y3,y1d,yK],[y7,y1,yL,y2,yd,y6],[y1,y0,yL,y2,y8,yK],[y1,y0,y2,y3,y1e,yK],[y1,y0,y2,y8,y3,y3g],[y7,y1,yU,y3,yd,y6],[y1z,y1,y2,y3,yd,y4,y5],[yA,y7,y1,y2,y3,yd,y6],[yA,y1z,y1,y3,yd,y4,y5],[yA,y7,y1,y3,yd,y6],[y7,y1,y2,y3,yd,yK],[y0,y2,y8,y3,yK,y3h],[y3i,y0,y2,y8,y3,yK],[y0G,y1,y2,y3,yd,y6],[y1,y0Q,y2,y3,yd,y6],[y0a,yA,y1,y0,y3,y6],[yA,y1,y0,y2,y3,yd,y6],[y1y,y1,y0,y3,y4,y5],[yA,y1y,y1,y0,y3,y4,y5],[y0h,yA,y1,y0,y3,y6],[y1,y0,y2,y3,yd,y3g],[yA,y1,y1B,y2,y3,yd,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6:LN true stop_T 6 stop_d_6:=lSF (nl:=8) (nx:=stop_x_5) (dH stop_P 408 117 [0xf180e050050e04f18442244baf1834c12f13baba2244ba4ba34ba4e02ba2bac1ba4badc4e1baf134e1dc22baba2dc32f13bb202bbbb250e2775050fd00bfd00b,0x2f0ebae122ba34baba4644dcbadddc22dcbabaf0eddbaf142bababef14f0cfd00b2dc2c0de4f0cdc232f0ef0cbae111cd11bae111cd1e0ba1ba1e0dc1e3cdbae,0x11e50010e01e2011001e2011001e12211001e001e12211baba11ce11baba11ce1e0ba221e0df1e3ce22baba1e5001e201e24141e34baba4ba1e5001e201e241e,0x1baba1e801e04141e1bae11e5001e001ea0e01e201e221e322baba11ba1e2d9d9d3baf1ff1f122ba1e6f13f0e1e441e0f961e14bae11e97110771017117710e1,0x1e101e021e021211bbbe1e3bbc011ba12121eacfba00bbcffd018fd018bbcf1211bbf141e0f261f261e6babbf0c1e3bbde11ba1bb1e201e02ba11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6:=t16 stop_d_6
theorem stop_n_6:54=stop_d_6.length:=rfl
def stop_d_7_0:List (List Nat):=[[y07,yo,y1,y2,y3,y6],[y1,y0,y2,y3,y4,y5y],[y1,y3j,y0,y2,y3,y6],[yB,y1,y2,ya,y3,y6,y4],[y1,y0,y2,ya,y8,yb,y6],[y1,y0,y2,ya,y3,y0S,y6],[y1,y0,y0o,yG,y2,y3,y4],[y1,y0,y5z,y0o,y2,y3,y4,y5],[y1,y0,y0o,y2,y8,y4,y5],[y1,y0,y0o,y2,y3,y6,y4],[yM,y7,y1,y0,yG,y3,y4],[yM,y7,y1,y0,y3,y6,y4],[y7,y1,y2,y8,yb,yd,y4,y5],[y7,y1,y2,yb,yd,y4,y5],[y7,y1,y0,y2,y8,yb,y6],[y7,y1,y0,y2,y3,y0S,y6],[y1b,y1,y0,y2,yb,y6],[yB,yo,y1,y2,y3,y6],[y5A,y1,y0,y2,y3,y4,y5],[yB,y1,y2,y1f,y3,y4,y5],[y5B,y1,y0,y2,y3,y4,y5],[y1,y3k,y0,y2,y3,y6],[yM,yo,y1,y0,y2,y3,y6],[y1,y0,y1p,y2,y3,y6,y4],[yM,y1,y0,y1f,y3,y4,y5],[y1,y0,y5C,y2,y3,y4,y5],[y1,y0,y2,y8,yb,yd,y6],[y1,y0,yU,y2,yb,yd,y4,y5],[yA,y1,y0,y2,yb,yd,y4,y5],[y1,y0,y2,yb,yd,y6],[y0G,y1,y0,y2,y8,yb,y4,y5],[y1,y0,y2,y8,yb,yT,y6],[y1,y0,y0Q,y2,y8,yb,y4,y5],[y0a,y1,y0,y2,y8,yb,y6],[y3l,y1,y0,y2,y8,y6],[y7,y1,yG,y0T,y2,y3,y4],[y7,y1,y0T,y2,y3,y6,y4],[y7,y1,y0,yG,yN,y3,y4],[y7,y1,y0,yN,y3,y6,y4],[y3m,y1,y0,y2,y3,y6,y4],[yo,y1,y0,y2,yN,y3,y6],[yh,y1,y0,y2,ya,y8,y6],[y0R,y1,y0,yG,y2,y3,y4],[y0R,y1,y0,y2,y8,y4,y5],[y0R,y1,y0,y2,y3,y6,y4],[y7,yh,y1,y2,yd,y4,y5],[y7,yh,y1,y0,y2,y8,y6],[yh,y1,y0,yU,y2,yd,y4,y5],[yh,y1,y0,y2,yd,y0x,y4,y5],[y0h,yh,y1,y0,y2,yd,y4,y5],[yA,yh,y1,y0,y2,yd,y4,y5],[yh,y1,y0,y2,yd,y6],[y1,y0,y2,y8,y6,y3n],[y7,y1,y2,ya,y8,y3,y6],[y1,y0,y2,y8,y3,y0x,y6],[y3o,y1,y0,y2,y8,y3,y6],[yF,y0,y0i,y2,y8,y3,y5],[yF,y0,yG,y2,y8,y3,y4],[yF,y0,y2,y3,y0y,y4,y5],[y7,yF,y2,y3,yd,y4,y5],[y7,yF,y0,y2,y8,y3,y6],[yF,y0,y2,y3,y4,yK],[yp,y0,y2,y8,yE,y4,y5],[yp,y0,y2,y3,y1d,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=54) (nx:=stop_x_6) (dH stop_P 1860 5 [0x12e11200120102210101107101022c8220121212121212e00220202020c82010e1100117710011070e510011070010101cd1cd1101011b00171e070e11001100,0x11fd01b0e0117711078110102ef00c82ef0032272ec0e5c877c81e001e1011221511221e051e24112d12c1c12525c14e02020e04e1224e13bbbb34554e222442,0xe0125112021e222114151e72110e110f000e1f0904414100404e01140e04040e1110010e112010e0df0e1fd020f18fd020fd0202e15004f130020202050e0550,0x2121005404200202211441122150f13004040e0440e0f000e0f09040404040e3402e1440050e0450e1440050045040baf18366b3f0ebaba22bae0f05ba3bae1d,0x74baba4d72ba2bab3babebaf05baf05baf14ba4f0cba42005002c104220bb030055005f13004700442020c1055020204f0ef0c44054022542105112c11122151,0x51e471e04221121201e221123324343e12e04e12e2c1c82c1c1434244244242424242424ec12e112412141414221141412e1121212121212272724242442414e,0x114411441251211241212231221e701e101e0512151e32e510e02e541142edc82e642ef2042242ee4e91221233221124e0220144100f01f014e1774e75121212,0x51e341121520221e32211511b1b1bb75500f01f0155f01f0144b2b12020e0212100b2e0f5400200202211221411400f0fc12c123342c1c1525bb54e0f0e24243,0x34e03443bbbb30bb0bd2e14e2522445445de22bababbf202de32f14bbf1f2e2c1f0f2c1c14342c1c12c1f0f24424424424f0c24424e1324424e3f20bbbbf1f4e,0x42e04e720224bbf26bdbd332525d7d7bb32bb2f260303bbbb330e1bb520bbd75bb75bb2f362005002c12f36020e03250bb07050e23d70bb30e030bb00bbd7445,0xe0454e7554245e045457577d5575754554944554ed6d7d764474e274551ba1e56141611baba1e2ba151e35221511221e2ba1e051100f000e0b10b10a060e1f00,0x4b14b10e150e0c00a05002250502b12b10f06af0650b10215112211251220121e2221e1b11e0511001212337e124243366f06f062121773e12402177144c0c0,0x5c05c0c12dddd2e0525c0c1ddc12020e0c1c122dddd3c0c0347741f000e2411441140e3101001f000f00f060e1b90e322b4be0f97be500fd031f2700250e02e0,0x112200220121771122150505be0f0650f2700f060bae122ba3bae16bae066bebabebaba2e0baf3dbaddf19baba005f2700552005002c10c1220be03007700465,0x5e0002dd52250502020c1bef19c1c1dd02babaf1af21bef1af15f972de2c026de6f28f1bde232f3df28f294e023323e32243dd3342e2c12c12c12c12c1dd2c1,0x42c1c12c1f193e02c14246f21f15f1bf294dddd44dddd445757575353e05455797755455477554dd4dd43dd4334e27473e147747e143353e15e21e001151e10e,0x11101e301e1bbc0212511d91e3bbd311bb1e131251e3215221120121e02151e3bbbbc011f981e0bb11bb1e10010e011f221e101e001e1cd1e0010e01001001e0,0xf2a11cd1e4cd1e0001101101e00010212121102110211221e5ba1ba1e0f051e1c71e1f221e1f2abae111ba1e0f551e00c11e001e355115c41e0f2b1e0cd0010e,0x1e2011f551e201e10110e810e111070010101cd1cd1e0011b01e10e1100110011f2b0e01177110110101001e0010110221e0f161100202121212021202101e6,997137]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[yp,y0,y2,y3,yE,y6,y4],[yp,y0,y3p,y2,y3,y4,y5],[y3q,yp,y0,y2,y3,y4,y5],[yp,y0,yL,y2,y8,y4,y5],[yY,yp,y0,yL,y2,y4,y5],[yp,y0,yL,y2,y3,y6,y4],[yp,y0,y0i,y2,y8,y3,y5],[yp,y0,yG,y2,y8,y3,y4],[yY,yp,y0,yG,y2,y3,y4],[yp,y0,y2,y3,y0y,y4,y5],[y7,yp,y2,y3,yd,y4,y5],[y7,yp,y0,y2,y8,y3,y6],[y3r,yp,y0,y2,y3,y4,y5],[yp,y0,y2,y3,y4,yK],[y7,y1,y2,yE,yd,y4,y5],[y7,y1,y0,y2,y8,yE,y6],[y7,y1,y2,y3,y1A,y4,y5],[y7,y1,y0,y2,y3,y1d,y6],[y1,y0,y2,y3,yE,y4,yK],[y1,y0,y2,y3,y0y,y4,y5],[y7,y1,yL,y2,yd,y4,y5],[y7,y1,y0,yL,y2,y8,y6],[y1,y0,yL,y2,y3,y4,yK],[y7,y1,y0i,y2,y3,yd,y5],[y1,y0,yG,y2,y3,y0y,y4],[y7,y1,yG,y2,y3,yd,y4],[y7,y1,y0,y2,y3,y1e,y6],[y1,y0,y2,y3,yx,y4,yK],[ye,y1,y0,y2,y3,y4,yK],[y1,y0,y2,y8,y3,y0y,y6],[y0h,y1,y0,y2,y8,y3,y6],[y7,y1,y2,y8,y3,yd,y6],[y7,y1,yU,y3,yd,y4,y5],[yA,y7,y1,y2,y3,yd,y4,y5],[yA,y7,y1,y3,yd,y4,y5],[y7,y1,y2,y3,yd,y6],[y7,y1,y0,y2,y8,y3,yK],[y1,y0,y2,y8,y3,yK],[y0,y2,y3,y4,yK,y3h],[y3i,y0,y2,y3,y4,yK],[y1,y3s,y0p,y2,yi,y4,y5],[yo,y0,y2,y0U,y3,y6],[y1,y3t,y0,y2,y3,y6],[y3u,y1,y0,y2,y3,y6],[y5D,y0,y2,y3,y6,y4],[y5E,y0,y2,y3,y6,y4],[y0,y5F,y2,y3,y6,y4],[y1,y0,y2,y3,y1A,y6],[y1,y0,y2,y3,y3v,y6],[y0H,y0,y2,y3,y4,y3w],[y0,y2,y3,y4,y3x,yR],[yV,ye,y0,y2,y3,y4,yR],[y0G,y1,y2,y3,yd,y4,y5],[y1,y0,yU,y3,yT,y4,y5],[y1,y0,y2,y3,yd,yT,y6],[y1,y0Q,y2,y3,yd,y4,y5],[y0a,yA,y1,y0,y3,y4,y5],[y0a,y1,y0,y2,y3,yd,y6],[y1,y0,yU,y2,y8,y3,yd,y6],[y1,y0,yU,y2,y8,y3,y6],[yA,y1,y0,y2,y8,y3,yd,y6],[yA,y1,y0,y2,y8,y3,y6],[yA,y1,y0,y2,y3,yd,y4,y5],[y1,y0,yU,y3,y0x,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=54) (nx:=stop_x_6) (dH stop_P 1945 36 [0x2020f7101121210f710020201151f160115d5151f3720221f710202100211b42112012101e520122112201212201e30010110e01101e102e010221101e1f2c,0x1101e101011001022112020e0f3e0212100110f3e20021e0d5df1122100df1f2c01f3e0010011f381e101e001e1ce1e00221001001e0f2d11ce1e4ce1e000110,0x1101e10101e60101011001e1010020212121202120211221e5ba221e0df1e1b41e1f381e1f2d22baba11ba1e0f561e00511221e35f1611dff2c1e0f571e0ce22,0x11212011f561e1221e120122112201212201221e2001010110110e610011070010101ce1ce1e0011d01e10e1100110011f570e011d5d51101101e141be1e3b,0x21e1b2bae11e1f3f1e105110f161e001e2531e0f391e040e11e2011f3f1e201e241e131e3baba11ba1e0f231e105110f371e0015151e4f401e04001e2011f231,0xe22110e1fd0380114141040e31141f3901e041f400e1114710020212121202120211221e7be1ba1e5bae11e1f2e1e10c4110f2c1e055101e4f3a1e060e11e201,0x1f2e1e021e10e1b50414100110b50e11e0001147100f961f3a01e00011baf2211baf381e0ba11b2b21161e4cb1e06bae111c31e1001001101e241e50011001e4,0xbaf2a11baf2d1e04114b21161e361e0f721e06bae111c31e1ba1e005110fd03d1e0015151e4f581e04001e2011f231e22110e1fd03804141040e0404004041f5,0x80e1114710e3411440e010011471b500b50400f960e0bbbe2521e22121101321101e25152121e42105112c11e0011215511331e0fd03e1e0510e01e101101e44,0x1131e131e0331e131e16c1c11dcba1f0ebe1e0d4ba1e0bd1e1ba1e821e522bae01e0f2f11f41cff73f73ba1f42f74122ba1e8f14f3d1d31e3f241e0baf551baf,0x564e0134f3f1bef2e3131e03141f4311c348bac1babac1baba4f0c4dcf19ba11dc1dcc3bac31ba44bebaf2f11f42f241c3c3bac31be11414c34c31e40f2b110f,0x571e001e34f3911f96f3a1140e11e2011f431e201101140e1170104707717f300f7510141e0c311c34141e3d401040f9617010e01e247e0101cd1cd1cd1e0711,0xb01cd11717717170fd0380b510011070010770771f30007117717e11711711701070e1110e610010070101ce1ce1e0011d01e10e1100110011f750e011771101,0x101baba6161e60e1660e077003e367e160b5b50e077003e167e160e2303070603030760673e12ef0042ef0042242ec4e92ec42e542ec42ea42e004040404e20e,0xb50e765567e10e260eb7575060e270bdc4bdc405bd06556e0702060060bdbd06556e2b5660c406605060060060e165656600656e00e56e50e260e750ef306e10,0x60e2604114f0fdcb1dc4e1f0f11dc14e1144141f2341411461e14e1da11b114414411241441e041410110e7110104001010141411401e10e2110100104112014,0x41101010410ef8045540e24e20ea40e145450e3404bd4b54e277476427427474764467e1404707e564774747474747ec2044040e2bd4b56440e4677bdbd00604,0xe3bd60121e021e0221e3bbbe11b11e0f1c110011031e100bb32dc2dcd9e0d43e12bb4121bbf1c66330bb0bb11303424bb34bb41210bbd91bbd91bbc0ba12112,0x21e301e2f311e3cfba0011bbcfbbfd018f32bbbb2dcdc22bb1f311bb241124432bb11bb4418bb1bb30088baba3e16633bbbbbdbbf3200bb3bb8411d4d41421d3,0xbbbb112020e2d402121e0dad41e0044201052317010bb0e1d4e114142101d3cfbbbb1125522cf131d321e0d3442cf135201771bdcfd3e011bdd3d3cfbbbdbbf3,0x2cfcfd3e11201e0d3bbf1abb1e0f021f4411]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y1,y0,yU,y2,y3,yd,y6],[y1,y0,y2,y3,yd,y0x,y6],[y0h,yA,y1,y0,y3,y4,y5],[y0h,y1,y0,y2,y3,yd,y6],[yA,y1,y1B,y2,y3,yd,y4,y5],[yA,y1,y0,y2,y3,yd,y6],[y0G,y1,y0,y2,y8,y3,y6],[y0a,y1,y0,y2,y3,yT,y6],[y1,y0,y0Q,y2,y8,y3,y6],[yV,y0,y2,y8,y3,yR],[yV,y1,y0,y2,y8,y3,y2b],[yV,y0,y2,y3y,y3,y4,yR],[yV,y0,y2c,y3,y4,yR],[yV,y1g,y0,y2,y3,y4,yR],[yV,y1g,y0,y3,y4,yR],[y1g,y0,y2,y3,y4,y5G,yR]]
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=54) (nx:=stop_x_6) (dH stop_P 549 26 [0x2dc2dcf20f2100dada2ba4121ba3ba11baf2fdafd044d4e1113423dad31dada1da11da00dae1bbf15212dc11d91bb1e2f1c11da1e0d31bb131241e8f59f441e8,0xbabbf281e3f331121dcf0f112c111f311da214411331e2f761e04bbf1b01e0ba1bb1e4da1f3301e22ba1e0f342dcdc22f34131d324113423dada1d3d31f1ff29,0xd3e011f42f24d3cfd3cfd3d3da1da1f33d3cfd3e125121e03121141e02115511221e1f26be1e0d911f1c1e0d41be1e1da0e1303580e280bbd4030300bb3bb821,0x2510f36c01e101e0f311e1012121e242151e2da1101e104c3044044080604060c1707f100bdc340c348c34684e274c3080604060f1070bdf100e06778647e040,0x40e0450e1bd0c38040e040e04040e27b504b546060e670e37e160ef90b50e0b5bdbdb50e2b57e10e970f100e17e10e2bdb00ce0e474d0bd47064460e4bdce00d,0xce70bd0bd0e4700bd07bd77d6070707070e2707ced0d0bdd0cebde17700770e0cebdced070707d07ce7e2f10007e40702d0bd277bde172270e3bdd07d0ce7ce,0x7bdbd77070770707bd77bd7700]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=(stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:144=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y07,y1,y0,y5H,y2,y3,y4],[y07,yo,y1,y2,y3,y4,y5],[y07,y1,y0,y2,y3,y6,y4],[y1,y3j,y0,y2,y3,y4,y5],[yo,y1,y0,y2,yn,y3,y6],[y1,y0,y2,y3z,y3,y6],[y5I,y1,y0,y2,y3,y6,y4],[y1,y0,y0M,y2,y3,y6,y4],[y5J,y1,y0,y2,y3,y4,y5],[yo,yH,y1,y0,y2,y3,y6],[y1,y0,y2,y3,y6,y4,y5K],[yB,y1,y2,ya,y3,y4,y5],[y1,y0,y2,ya,y8,yb,y4,y5],[y1,y0,y2,ya,y3,y0S,y4,y5],[y1,y0,y2,ya,y3,yb,y6,y4],[y7,y1,y0,y0o,y2,y3,y4,y5],[y1,y0,y0o,y2,y3,y4,y5],[y7,y1,y0,yG,y2,y3,yb,y4],[yM,y7,y1,y0,y3,y4,y5],[y7,y1,y0,y2,y8,yb,y4,y5],[y7,y1,y0,y2,y3,y0S,y4,y5],[y7,y1,y0,y2,y3,yb,y6,y4],[y1b,y1,y0,y2,yb,y4,y5],[y1,y0,y3A,y2,yb,y4,y5],[yw,y1,y0,yI,y2,yb,y4,y5],[yJ,yw,y1,y0,y2,yb,y4,y5],[yw,y1,y0,y2,yb,y6,y4],[y5L,yB,y1,y0,y2,y3,y4,y5],[y2G,yB,y1,y0,y2,y3,y4,y5],[y5M,yB,y1,y0,y2,y3,y4,y5],[yB,yo,y1,y2,y3,y4,y5],[yB,y1,y0,yI,y2,y3,y4,y5],[yJ,yB,y1,y0,y2,y3,y4,y5],[yB,y1,y0,y2,y3,y6,y4],[y1,y0F,y0,y2,y3,yb,y4,y5],[y1,y3k,y0,y2,y3,y4,y5],[yM,yo,y1,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y3,yb,y6],[yJ,y1,y0,y1c,y3,y4,y5],[y1,y0,y1c,y2,y3,y6,y4],[y1,y0,y1p,y2,y3,y4,y5],[yM,y1,y0,yI,y3,y4,y5],[yM,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y1f,y3,yb,y4,y5],[y5N,y1,y0,y2,y3,y4,y5],[y1,y0,y0p,y2,y3,yb,y4,y5],[y1,y0,y5O,y2,y3,y4,y5],[y1,y0,y2,y8,yb,yd,y4,y5],[y1,y0,y2,yb,yd,y4,y5],[y1,y0,y2,y8,yb,yT,y4,y5],[y0a,y1,y0,y2,y8,yb,y4,y5],[y1,y0,y2,y8,yb,y6],[y1,y0,y2,y3,y0S,y6],[y3l,y1,y0,y2,y3,y6,y4],[y7,y1,y0T,y2,y3,y4,y5],[y1,y0,y0T,yI,y2,y3,y4,y5],[y1,y0,y0T,y2,y3,y6,y4],[y7,y1,y0,yN,y3,y4,y5],[y3m,y1,y0,y2,y3,y4,y5],[yo,y1,y0,y2,yN,y3,y4,y5],[y1,y0,y2,yN,y3,y6,y4],[y3B,y1,y0,y2,y3,y6,y4],[y7,y1,y3C,y0,y2,y3,y4,y5],[yh,y1,y0,y2,ya,y8,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=144) (nx:=stop_x_7) (dH stop_P 4844 122 [0x10e1b010e110b010b0a10e010e01004100610101010e010100cd0110e810011b01e0b0010e01cd1fd047cdb01101e000101cd1cd1101e00e2100110011202322,0x10200120102210101202e01011011022f03020201201021251522b001b0212b022022020202e2120e2122101101221b011c810b0f1821020220e0b0102021051,0xe02e11005100310107f1310104b010082e0023102020220cd220220202020b02012e2102012152512b0121b0202022b00f180e11001122115711922011b002e,0xf5102e002e052e032e872e042ed0e12e10e12e1c477c822d6f0e2e4c822cc20e02fd04a206082276220f0ec8c82c82c8cd27e022cd2e0cd22b5220c80c8c827c,0x82c8727c82b072b020220b07c8220b00f182c82c827727cd2e00c80c8070cd03740473047c80b074cd77cd05050e65050580850aa007bf708655667760e25060,0x7060350730780856575002b00e32020b00e020e220e250e030050e080200230e470e570e3790e9cd55b07e10e2b00eb7575090e2702252252215225522022025,0x252592b512e1100201210291219212122b522b5001b02e19315e01314171714162e11605091701122115711922911b5bf2ee02e062e032e052e842e072e5b42e,0xfd00c80b42e1070b42e1b477c82e30622c862e40e02b52c8c82c82c8b527e020c8c822c8b50c82e203c8404c83047b50c8742e30c822b5272727c82b572b5202,0xc82c827727b50c80c8070b5c877c805050070d5005050557907550e22557027b0550b5b5095597b57e20707b5727e027b505090070070e377027479577579007,0x5735573557e00e0770277021414104414401015114b4914141e5b3b3d1b3b3d1b3151d15d144d11d1b314114e1bd44bd1bdb414114bd154511b21e0b2141e041,0x4b4141141f1411f4512b42b3b3252522c0c02020e0b3e0b422b4b43bbbb3b455b462264774224422f994f0cf9942e01252d121d112021e02121e0221b101bd13,0x151e06117117116112321161e242241e6f20112d12bdcc25252424c04e02020e04424b01214f14442204b540b14a4e0554bd4b515545514a4e16226224f99f0c,0x44144141f20242c914f450e0b90e0f460b4b40550e050b90e3f47f47004f1f20e020b90e1d20b921210040b9d20220b90a0e021122141140e250502f46b35502,0x55b900b90d200b9505b90e250542b9a52b4b10b4b44b4045b954d2400d24e10255b9b100b93550200f2660202f77644f477f47744050b90e2b404b9f36005b94,0x5454f270f47f470e1f000e0f1d040470e040410e04410e04f1f0e5f1d0e040400404e014141410e54f3d0e110014e002550242ab142b1500b100a4b1b1400b95,0x9050d2b1e005505b90b20e0b204b1a04f3d4fd054050505050e25054554400d24e1b900545454f190b1a02007002b30b3220bb03005700b9f360023200d70077,0x4d72020b3220be2020b3f1af21b3b30b922502204f15002107112b311221513110117110116112321161e071e062e00210121202121e100101102201e6f281,0x12005002cc0422050510e05510e05f270047004402202020cc202505502020542121040e35f19402250f1500154151f28202014022332233b33e12e04e13342e,0x2c8c42b3c83e02e2c8242b32b324242e2424b244b232234d7d743224e334f1b233242e342242c4c42f48c44342e2424244245242424242242242424e22e04e23,0x4e532234e3224e52432e03b234342233256926b35c4f9a332f9a262e1655b2634664b2b232263e044325522f9b62e0655b2634664223b22233b4b43322b2b262,0x3263e02255225e04e12e04e33f1b224e02e2592cc55342542452e242422522424242242244554e23223454e0544224544311b12159112b311b41415241221e1f,0x451e0415101e044110010141e6514151e50251211b91415241221e34141e14414414141e6414141e32e15121171b41f9a15221e324121e0414142212421141e2,0x414141e341e0242322152412141414221242e0141e122525212b41b22125152244142124272724272e2124b244b212214114122141141b24f2921b22423121e1,0x11411f221101b11010221221e372521211f2a21411b41b21e122151b21e3b4221e2611011411025121241e0b22e0151b21e323121e0b11010221221e371bd1b,0x21e22b42112255152215510441a4014552e11414141414682e042314225225252525252542412e21f142412152512412142424224b2f29455414411221154114,0x224114bf2e0522b3202e16262e20225522332e1552e1b2f552e27242e50e12e76b2b262edf032ef80b12e002e15b32e132e872e042ef0064462e147742e34e12,0x24f2b2e2b116f7722b122b21623322112443220122141140550e0f010b2b1f01b1b10b255b24e077477d2d2404044f01f0144b24f16b242e23462624d74f1b24,0x42446482244224f2b424e02e37c82cc7224224e0342442442424244244224b044224e0f2924424e4b54e2f164e12e04e90e7b20e550e240efc0b2e10e1b277b2,0xe420020e6b277b20e820e03020ee90e520b5020e1b50e04554e20e2b50e3502030e070e040e02020e150e540e34545090e2b504b911b95f092f46b3151255b9,0xf095f095e215f09141151b1b141b14b114151e64215b1b110b931552101612121614171714a55b11b1a1411415b9141151f3711a10770b1ab1a7e0b1b200f010,0x202f01f0177f01070700500507070e27070b2f2cb20b2e2f0100f01f0177f010b2505b20b1b10470f014f0100f01f0177f017b207b20025e10242af37b1a425e,0xb13550200447e144b160202b26050500500505050590f5a50e2b1a40f194554e30bf0b2f1605505b10470440b20e0b24545b2900957b1b1f99f9a25252626e0,0xe1b2f9a2b2b5121b2f2a6604220b2b5b10b1b2f2c3553b5b2b5155b2551b2f226226477422d7d712216116b2b202757502b22b2e0f22b220275b2b10063b250,0x2006602026e047e16407070e27070e27070b4b406b2b26600667760b20600b400b207066d7006d767767b207b2020b3020050020260660e0b2e1f9b212100220,0x30500b2f3810e05510e022004400770e4b2a2200b2182020161160e420e020ef3020b2020e36b2b260e167760e220e2502030e02020e270e040ef0067760e3c,0x4b32bb23e02bbb3525bb7b3f1a2323e0bbbb3e1663bbbb30bb0b42e14e0bb34bb52e132254bb7434f2d342e2def0a2b3de3e022b3bb22def0a2e2de242b3b32b,0x3f212b3424f0a3e02b32e0d72b3424d7f0a44f0af56bbbbf57d722d74dede4bbb342e0bb224e2bbb322454bbde44fd05a4f3f2defd05a24b4b400332525bb32b,0xb2f390303bbbb3e10e133bb520e032254bb743d7f23332007002b32f40020e03250bb022007040e23bb30e030bb0e130e1d7f2e0045c15c159c1f17535c15533,0x459c1f1754f0c4f154f2df3f43f1b4554e23f23f2e395594774b2d8947354594f3a545c15c15c15e2c1535458c1854f204f28455447bf4684e13553677647743,0x353354545478785442b05e04542424e22404e0740445e02445e044785244234e05457577d55545e0445549445575754e25454ec554e074e07e1455455447f3a5,0x4454e0715b9515bab4151b111a33bab3b31351be31e3f7811f58ba115bab35bab35e215ba1ba115bab41b1b4b4b11be151e6ba55be1baba1ba11b415ba1be115,0x1f5b11f7811721272521e02121ba131e0011b411d611001b1101221221e22215131e33221e022522522152255252525252592d612e11552d6121f5b231213212,0x122322d6d601ad6a1033152e114171714132e11335531771122115411322311d6300b959050f0db1e0ad6a0350be30e2b1a0af2f050502502505b90b950e2505,0xa2b1e02b1abe55bef0600f0dab1b1abe500a00b1e2be005be5be5af790b1a0125b9515b9f0d2b31b1b110b1315a2135510be21612121614171714f06115a5b15,0xe215be1a115a1b1e01be151e6be55be1bebe1b111b115be1be1151f4211a10550e1b1601662b121662fd05f2355363677677242733f0df0d212160303e124026,0x1623221411436f74330505005005025502550530350590fd06050e2b1ab10f79a2b1ab12af423553677630303f745e003503307060e133550e02647e16433020,0x23e05353300353b13020e22020b50e020e12050e030e070e040e02020ef0090e6b50e0355367760e2b50e230e53535030e2b502107112b411011311011611221,0x5131221e171e06202122012112101022101e321201011c0b3c0c05c05c0e0b322c022c02e05252c02c02020e0b3c0223c0c0362266776c0e0ddf24c0dd]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yh,y1,y0,y2,ya,y3,y6,y4],[y7,y0R,y1,y0,y2,y3,y4,y5],[y0R,y1,y0,y2,y3,y4,y5],[y7,yh,y1,y0,yG,y2,y3,y4],[y7,yh,y1,y0,y2,y8,y4,y5],[y7,yh,y1,y0,y2,y3,y6,y4],[y5P,y1,y0,y2,y3,y4,y5],[yh,y1,y0F,y0,y2,y3,y4,y5],[yo,yh,y1,y0,y2,y3,y6],[y1,y0,y2,y5Q,y3,y4,y5],[yh,y1,y0,y2,y1f,y3,y4,y5],[y5R,y1,y0,y2,y3,y4,y5],[yh,y1,y0,y0p,y2,y3,y4,y5],[yh,y1,y0,y2,yd,y4,y5],[yh,y1,y0,y2,y8,y6],[y1,y0,y2,y3,y6,y4,y3n],[y7,y1,y0,y3D,y3,y4,y5],[y5S,y1,y0,y2,y3,y4,y5],[y7,y1,y2,ya,y8,y3,y4,y5],[y7,y1,y2,ya,y3,y6,y4],[y1,y0,y2,y8,y3,y0x,y4,y5],[y3o,y1,y0,y2,y8,y3,y4,y5],[y1,y0,y2,ya,y8,y3,y6],[y1,yF,y0,yG,y2,y3,y4],[yF,y0,yL,y2,y3,y4,y5],[yF,y0,y0i,y2,y3,y4,y5],[yF,y0,yG,y2,y3,y4],[y7,yF,y0,y2,y8,y3,y4,y5],[y7,yF,y0,y2,y3,y6,y4],[yJ,yF,y0,y2,y3,y4,y5],[yF,y0,y2,y3,y6,y4],[yp,y0,y2,y3,yE,y4,y5],[yp,y0,yL,y2,y3,y4,y5],[yp,y0,y0i,y2,y3,y4,y5],[yp,y0,yG,y2,y3,y4],[y7,yp,y0,y2,y8,y3,y4,y5],[yY,y7,yp,y0,y2,y3,y4,y5],[y7,yp,y0,y2,y3,y6,y4],[y1,y0,yG,y2,y3,yE,y4],[y7,y1,y0,y2,y8,yE,y4,y5],[y7,y1,y0,y2,y3,y1d,y4,y5],[y7,y1,y0,y2,y3,yE,y6,y4],[y1,y0,yL,yG,y2,y3,y4],[y7,y1,y0,y3p,y2,y3,y4,y5],[y7,y3q,y1,y0,y2,y3,y4,y5],[y7,y1,y0,yL,y2,y8,y4,y5],[yY,y7,y1,y0,yL,y2,y4,y5],[y7,y1,y0,yL,y2,y3,y6,y4],[y7,y1,y0,y0i,y2,y8,y3,y5],[y7,y1,y0,yG,y2,y8,y3,y4],[yY,y7,y1,y0,yG,y2,y3,y4],[y7,y1,y0,y2,y3,y1e,y4,y5],[y7,y1,y0,y2,y3,yx,y6,y4],[y7,y1,y0,y2,y3E,y3,y4,y5],[ye,y7,y1,y0,y2,y3,y6,y4],[y7,y1,y0,y2,y3,y0y,y4,y5],[y1,y0,y2,y8,y3,y0y,y4,y5],[y1,y0,y2,y3,y0y,y4,y5],[y0h,y1,y0,y2,y8,y3,y4,y5],[y7,y1,y2,y8,y3,yd,y4,y5],[y7,y1,y2,y3,yd,y4,y5],[y7,y1,y0,y2,y8,y3,y6],[y7,y3r,y1,y0,y2,y3,y4,y5],[y7,y1,y0,y2,y3,y4,yK]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=144) (nx:=stop_x_7) (dH stop_P 4545 120 [0x4421120c0b1ac0c00b55c05c01a515c0bdb5221d6c0112212e05252424d1d62020e0d1c0c0d622bdd6355347746226c0c0f24c0c0d6c00550e0b90e0b40b40e0,0x50be0e3fbefbe00f06f432b90e0202b41b11b92b00b90a002200121221411400b90e0f060b9f0d0e225b95e00b42b352b4b1b9af06200b935502be3550e02b46,0x202b46f064b47b47f06405050e25b90b950e25050b4f060be5b95bef0df0600f0df06e1050be0e2b40f06bef30005b9be5be5f06f750fbefbe010e0f00f4310,0xe0660e0f000e0f1d0d60d670e04060e1404f001f581f004b041140f000f2f0e310010e040e140f00d60e3bef3000532007002b30c0220be03002320060077006,0x6be0bee00e122022be2e0be202020b3bef1cbebe500ddf310010e05f7510e0552005002cc0c022050500770046022050251f5b152b0050f790e1221d65112212,0xe05205020205be0d6d6050f3100d602ee02e062e1332e152e842e072ef613e12e167762e33e12e362e162b45252e40e12e36e12e262e40225522332e27242e73,0x322362e43362623e124623427e024e0223d633223e0f743e0b52e0443633442e272722442242762642d62d624c824324727434434774e207070e227502750330,0x330e27070b4b40626b462663e200367760033023503030e27063e050e0233020233647e16433003e503306b221120b16056561b45156b5b42212216116252526,0x260e1fd0626e00c0223553622647746e1020e22020e06020e020e230e05020e02020e040e070ef803e10e167760ef003e10e360261b4162b450501001060b40e,0x122122161162020262060e0b46b4660022003050022004600770e233b323323e42e03223e22e2de2de22de22de2e2de262b3b32b3f1c3e0232e0326dd266f32f,0x7af44f5932236dede63322356dede633ddf33233235395353535353353353f76533c15c15c15c15353e05c159c1f175c1f24c1f3133f333e0c17c163e167763e,0x545757575e04545455797755353542554727b0554d64d64595434e23343642774276355347743e1707e00764354353e0f7653353e05532553735e03e023352e,0x292e20220210102e31010110682ef82a1152edb32e102e052e032e052e842e072ef80b12ec050b12e1011b12e1a1152e31e001131e70010010e011001e1b11,0x1b51101e301e2f341e00010e210b0310101101101e10e4110e210b5001100100b00e110a0011001bd1bd1e7bdb511f340e011b101bbbb1bbc02125b41e5bbbb1,0xcf11bb11b51e33125bb1e1221e4f5c11215221120121e0b121511221e3bbbb1bbc0d41e3bbbb11bb1e3bb1e2f5d114114c1c1d1c1c1d1c1c1151c1d151d1c11c,0x14f0c4c0f241d1c3c1c3144c3441f341c3f3411c311c34141e24e01bdda1c044c01bdc3e01131f5c1f5d13c03154513141c31c314c0c9c911a1b1114c34c310e,0x3b00e0cd0e0b00e0cd0e5f1d0e2f000e0f000e8b00e040e0b00e040e0b00e740e060e5cde10e1cdb0cdb00e5cdb0cdb00ef10505005500550b900b90e050050e,0x2505b9cdb9b955c7c70c7c70b95b95b9c4c400c4b5e10055b990e2c4c40e1c4e0cdc47c47c4cd00500b90e2c70c7b9c4005b9b95b95c4c40c4c40011010e210e,0x810e1101101cd10101c70101b51b51e0011c91e20e010e01c400150010010cdb010107ca10e210e1101101f7b0e01b511b51011010b00cd0b00cd0b000f1d00f,0xf000e1cde10b0cd0cdb0cdb0cd00b00b0cd0cdb0cdb0cdb000b0b80f000b80e1f7c00f0010b31e0011011fbf11011c4115911b9c41e0c41e0f7b1e0fd0651,0xe0f7c001001001e001e0f5e11b011001101e301e2f7d110e0d010b00e01005100c410107f9c1010cdb0101010100110e810b000110e1100100cd0cd151e4011b,0xe110b0001100115b011f7d0e011b0010e010e01cd101c710e11c70015001001cd1017100110e8100101100101c71bd1e60e110e41101001c711bd101101050,0x50b00090050505b00b050900900b0cd0cd55b0cd77cdcd0b00b0b00509070cd0e1cd5759900957b0bf0b9050e25b90b9b4025b902b9b40e2b40b40b4b40b95b9,0x5b9f0db925b952b9f0df9700c9f97f71f97f7100500b9005b902b9b40e2b40b40e0b9f7e005b9b95b95b9f5f02025b9b9ce5d5b9d55cef71f490b8b800f090f0,0x902d2f4602dfb90e2b9d20dfd20e2d20f3edf2d2f46f092dfb40b4b4f09b40dfb9d2f09dfd2f0900c9f09f3ef09f3e02b9b9dfb40e2dff600202dff9ddfcef77,0xd5dfd5f3ece00b900df0e2b40b4dff6100dff4adfb9dfb9f3ef620b8b802e30022102020202022022021202210221b42121212122022c921212e110e01f60001,0xb90010010ced01010d5b810e210220101101f9e2201b511b51021020f090ce0d00ce0e2f1d0f1d0e1cee10d0ce0ced0ced0ce00d00d0ce0ced0ced0ced000d0b,0x80b80b80e1f6300f4b109112211011fc011011f6011b9f7e11dff61112d8211f9e1e0fd0661e0f632e0021002120211f7f21b311001221e30221e0f9f1e1011f,0xa011b9110201221121010221e4051122115b911dff4a1221e1fd0671e0f4b220021201202110e0b010d02e0100f49100f621010d5fa11010ced0102e1102e302,0x20202020d02012e3102202121212122022d00e110d000112211d0d011f9f22011d00040404040e24040044004f000e14e104404ec00404404ed004b200400400,0x4400460e44b2004e060e1441109110f7e1e001101e0011be31e0fa21e0b21e0fd0691e0b20e11e0011f801e0010110221e0f641e109110f5f1e00151611011f4,0x12121131e0fa21e061e0cb1e06002021e10211f8121b011021102101e6fa3110e050e0f4904001001005053004f3b00440e3202050e040112121040e12040115,0x1f6401154151fa320201400f0004006f00006606040f0900f09004060e1446bc44664e10b54044bc4464006446e1440044660e2660e166064044644646006600,0x40060e1660046110c4110f601e1f41101be131e4cb1e06202100211a21b01e102010101e70113212115110c4110f9d1e001be131e031e061e0cb1e0620122112,0x101212101e3001e00101e10c4110f611e0beb2101101e001e131e061e0fd06b1e060e11e0011f8211010210221101e1fa41e101e101e00101e10b9110f4a1e05,0x5101e4fd06c1e060e11e0022110e0c40e0f620c005500100510e1b5f8300460e12020e0b5021210040110b520e01e0b5be1122100b50be1fa401b50110f7b110,0xf9e1e13101101e001e0b2b211661e0cb1e060e11e0011fa51e101e001e1c31e0010110f7c110f631e1cb1011011fa6110116114b211661e0f721e06001001001,0xe001e0fa711b01e4c31e0001101101e2011f7211411010101e6010101e10f00110f4b1e1cb10114411461e10e11e001e101e009110fd06d1e001513110113212,0x1161e031e061e0a1e0600202101e10211f8121b01e102101102101e6f84110e050e0fd060040e050505f25004fa800440e3202050e0402121040e050540e0501,0x54151f842020140110c4110fd06f1e001101132121141be131e031e061e0a1e06002021e10212110210112101e40114042002211250e01b5be112210e090e0f5,0xa0c00e050300b5f8500460e3b50e0400b50500a0be0b10110fbf110fc01e001bb1be1131e4fd0701e0fa6002021e10211b121b01102110211221e5bb01bbbe25,0x21e221211bb011321101101e451b22121bb1e22321151e3f8611011d90e2bb0be12bb502151001011d901d91be1bb1121b1121a1e50bb0be10bb302131001011,0xd913bb502101001be11bb16121215141717141fa211fa212109112b31e0011f41215b21133112321161e0cb1e061001001e2001101e301e2f4c1e2b31131e131,0xe0331e131e161e16b3b31f05ba1f1abe1d4ba1e0b411ba11b01e3be1e2f651e0baf5e1baf7fbab3b313f05f801bef823131b111a33161fd07111fa568161fd07,0x211fa768bab3babab3babaf05f21babef1cba11f051baba1ba11f05baf05babebaf871b11fa9b1faa1baba1ba11c3be11b31baba1be11f051e6fd071c3f8811f,0xd0711c31c10f7d59150f9fc1f171f34c3044131f861f4c13135f645915befa433141fabc3f4d1c31c34801150c100c10150105f1505f3115c30c31041f3444c3,0x11c3f65f881c31c34151e3d401050be1c3c30c310e011c31a115c34c31e05110b9110fa01e0015131e4fd0731e0f7220122112101212101221e2001e00101e00,0xe1f9c10e1fa110b50e0100f3b100f831010101010b0b00110e8100110b500100100b00b01b01e0011b51e10e1100110b50011fab0e011b5b51101101]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y1,y0,y2,y3,y4,yK],[y1,y0,y0w,y2,y3,y6,y4],[y0f,y1,y0,y2,y3,y6,y4],[y5T,y1,y0,y2,y3,y4,y5],[y1,y0p,y2,y3,yi,y4,y5],[y1,y0,y5U,y2,y3,y4,y5],[y1,y0,y2,y3,y3F,y6],[y1,y0,y2,y1k,y3,y6,y4],[y1,y0W,y0,y2,y3,y6,y4],[y1b,y1,y0,y2,y3,y6],[y1,y0,y2,y5V,y3,y4,y5],[y5W,y1,y0,y2,y3,y4,y5],[yo,y1,y3G,y0,y2,y3,y6],[yo,y1,y0,y2,y2d,y3,y6],[yo,y1,y0F,y0,y2,y3,y6],[yo,y1,y0,y2,y3,y0u,y6],[yo,y1,y1C,y0,y2,y3,y6],[y1,y1C,y0,y2,y3,y6],[y1,y0,y2,y5X,y3,y4,y5],[yo,y0,y2,y0U,y3,y4,y5],[yo,y1,y0,yy,y2,y3,y6],[y1,y3t,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y3,yx,y6],[y3u,y1,y0,y2,y3,y4,y5],[yr,yo,y1,y0,y2,y3,y6],[y5Y,y1,y0,y2,y3,y4,y5],[ye,yo,y1,y0,y2,y3,y6],[yJ,y0,y2,y0U,y3,y4,y5],[y0,y2,y0U,y3,y6,y4],[y1,y0,y2,y0J,y3,y6,y4],[y1,y0,yy,y2,yx,y6,y4],[y0,yy,y2,y3,y6,y4,yR],[y0H,y0,yy,y2,y3,y6,y4],[y1,y0,y2,y3,y6,y4,y5Z],[y60,y0m,y1,y0,y2,y3,y4,y5],[y0m,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y1A,y4,y5],[y1,y0,y2,y3,y1e,y6],[y0H,y0,y2,y3,yx,y6,y4],[yV,y1,y0,y2,y3,yx,y6,y4],[y61,y1,y0,y2,y3,y6,y4],[y1,y0,y0P,y2,y3,y6,y4],[y1,y0,y2,y3,y3v,y4,y5],[y1,y0,y2,y3,y3H,y6],[y1,y0,y2,y3,y6,y4,y3w],[y0H,yr,y0,y2,y3,y6,y4],[y1,y0,y62,y0L,y2,y3,y4,y5],[y63,y1,y0,y0L,y2,y3,y4,y5],[y1,y0,y0L,y2,y3,y6,y4],[y1,y0,y1B,y2,y3,y4,y5],[y1,y1B,y2,y3,y4,y5],[y1,y0,y2,y3,y6,y4,y3x],[ye,y0,y2,y3,y6,y4,yR],[y0H,ye,y0,y2,y3,y6,y4],[yV,ye,y1,y0,y2,y3,y6,y4],[y1,y0,y64,y2,y3,y4,y5],[y1,y0,y3s,y0p,y2,y3,y4,y5],[y65,y1,y0,y0p,y2,y3,y4,y5],[y1,y0,y66,y0p,y2,y3,y4],[y1,y0,y2,y67,y3,y4,y5],[y1,y0,y2,y3,yd,yT,y4,y5],[y0a,y1,y0,y2,y3,yd,y4,y5],[y1,y0,yU,y2,y8,y3,yd,y4,y5],[y1,y0,yU,y2,y8,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=144) (nx:=stop_x_7) (dH stop_P 4518 79 [0x7070e27070e27f890fc170b5b00b0b6b0b6b00b60c9b6b077b50fa80f850e270b0fd075f4d00fd075fd075b577b5780780e320e020e990e5203020e1b50e045,0x54e20e2b50e3502030e070e040e02020e150e84545090e2b50b125e1bd242a3cf3425e0cf35e02cf044a7b1744b16cf2cf2b264595bd5b15e24599f125b25cf5,0x4b1a4af254554e3cff254b2f25cf5e1cf4b1a4b2cfcfb14545cf95cf95b1e0b2215b251212131312cf215b2b1106315b22101612121614171714b411c7b4e16b,0x2b261cfcf16116b51b4161b21e66b2b261cfb4cf1b26116166161161b211b21ba11bae3b2b2ba6b4ba11b21baba1ba116ba1ba16fac31b2b2131833116131e2b,0x211fd0771bab2ba6ba1b11b2b11baba1ba116b2e01baba161161b2611b2161e2b211b2101100210120e71001011012131210010161b21e600100210e01502131,0x121210101710140e1100101101001611610110145c15c15c15e09559c15c15458c1854c34c3455448c34334e13553688648843353354584854686854e1bdb1b,0x1bd424542454e73e14e4245424ee34e83e14e0540424e7384244234eb3020e020ed40e52040e020e12050e040e040e040e123020e080040e04e50e240e240e54,0xe1040e2403e3c33e44383344c1c14c1c8c1c834f1b4334c88c1844c34c34e534434884e084344114b5c4bcc4124542154e1133141144141121512144141e704e,0x2134e113314114144510421312121414141414144141141411311200100212101412100210e01400150210121210141014100110e6100101100101414e01e60,0xe110010110100141141011012ef00c82e572e9c82e6c82e9b52e0c92e032e042e042e082e972e06c8c86677667762e682e582e582ef5082ef5082e1626b2b266,0x886232e042e042e08226e12ef008282e582ef5082ea62e042e032e082e042e982e00b2060806e22ea42e432e142ef5042ef5042e04e1262e264e12424e1242e0,0x42ee62e062e1332e14242e062ef6062ebb22e0b22232e062e042e962e034434664e22e6c82c824232c8f662f66422f662322323e123f662342c92c924f662432,0x42434434f66c94e22ef3202e2603032e10606232e052e842e072e33e12e30e26b4660e17575003e05353e063667e1660b5b50e077003e260e03067760e23030e,0x270603030e27073003e46f67033030660e23323602066033443346e140c804020c83f67023cc030e2403066064023b542030b5404e364640443e00436034e0b5,0x404330604e22ef5132e002e052e032e872e042ed64462e14b2b242e14e1224f8a2e26c86c84346b26b24e4648424e024f8a4e7c8e14e224e024c84ec24e024e6,0xb54e334ef202ee02e062e032e052e842e072ef6104062e10b2042e14e1224f8b2e204e02f8b024468020c80402024404420434e004e004e00c860e2b2604e904,0x40e240404404404404e704e1b540404e22ee02e062e032e052e842e072ef613e12e16e12e13e12e33e023236323c83e02423f2533424e03e0443633446e13e0,0x6e133443346e144c8f254b5c8fd05fc8344346e144b54b54e36464334e0b544664e2060e060eb30e050e360e070e73e10e167760ef513e10e4b5b50055035536,0x77630303f670e250307060e25050590fc2509003035353300353b8301140e221512d1504031d1b50b5110010014101004314131e3311b5001b0104204031bd01,0x100133154213141717141312121314411300311b530ef2090ec4554e20e2b50e29fd0790e7300a0e44545090e2b10046b544060bd4045544644b5440c4066455,0x90556e0046707440607070606565905669fc359505660060040e2950bd94545660065e26e00e06050e320e0fad020cc0e960e220b5020e34e50e260e260e070e,0x40e02020e140e94e1060e26007040e24030770740e227579027cc750bd404e2644744030364277427604030070040e377004e034434330034334533453730e0,0x33023302112151b411f0a1b11b515141e44141e041414141141e041e24141141e0255154215510441342145510421414141414681214231441159595e2154e01,0x15be141a441415e01e44114455414411bebe1154114544114a4114f02f05b1f056446f0a21512f0551bbbb141144fd07a141f814141166161e061e16446f0201,0xb112b1b11bbbb14114bb315124514bb141141612121514171714184fae1181445959595e26585458e054a4f84455448fae4684e1355368334884335335454546,0x868504040e25040254024d65e00e244045544254524e404044004004e06404040e445454400454454e054e06802042d854e0b20e24040e0504046040e64f1000,0x404e1040e14040e040e1404e2080e240425e142424e22404e0340445e00445e044785244234e05457575e245549445575754e2554eb554e074e07e1455455445,0x445447001105021512550e2505154041100110e11410415e01e04141e04114001b042104215e01414141414141423121468050414011001154114004114c9011,0xe721012001001011001014141160140110101e10e31210e010010110031012051001411410081210210104b010107a10104faf1101005050e25050e2580850b,0x540455440faf0684e105030e2804330035454540868005050e25050054004f8c50e2255025504404554e50404e024e024405040040040e347004e05545544004,0x5445544554470e0440243474802020e020ed50e22040e020e240e14f8c0e14b00e12d8020e080e14554e20e240e340e54545040e240fd07b115f091f5411c41e,0x31131e1fd07b31e031e121b11b515131e3d31b213131e031e061e451f091131121b11b515131e3fd07c1fd07d11c41e0f7731e0d41b213131e061e031e34f25,0x11fd07e5fd07f2151255b55a5e215f12e01153113341a4a143151311f121f251e03e0131f254215a91033155210141717141312121335531ab51133115411353,0x311a3d3b41c71b4d3c7f5421512c75f54b1b1a3e113316116133d3a1b1d3b11a3313e0131313131316181816d321b1e0103315321013121213141717143e1133,0x1611613313113131131b4c7b4c7ab1b1a3e56886ab1b1a3e568863e568863eb47747e1344347e0f8d77473e1727572754a4b54e63343642774276344347e0463,0xe14045707643443433433433453045373e423e02446f1266445e06e044667f8d67464b06e07676e15e1694bd4b545544644f12446c44664559665e09546e0f8e,0x46e1bd955bd94545665665e26e296556026d602660f5a040e24066960e1426f1266424e00e044676744660202660b5404e60f72066004400406040e14e166006,0x46e00440e2b5040e0503060e54b56440e047740e26f8e00a006040e34006060b511c4b221512b25b5c4bcc43e113316116133b51b51331313113131e2b2215b2,0xb1103315321013121213141717143e113316116133131131311312020e2216826b2160e016fac610060520e01e022161160e1100610e466006fd0800e02002b2,0x2b21616260320e01e022161160e160e01b2e010e3610010e44400b2fd0810e11100110e01010e81001e360010e0161b2e01101e00180a01016161101e00e010e,0x100610041010101010e210011001011bd0e221512b2503031001011601bd11003313131e5001b110b2203031001011633153213131212131417171410013113,0x131131bb30bb0bd2bb2f05d4d43e12bbb3121bbf683366330bbf69bb0b1bbb11e133033424bbbbb31bbb12bb210030036bb8bb122141143d9f6a332f05bb22bb,0x1f8f1bb2b3112443022bb1b1010bbbbb312214114bb30bb0c7baba3e366330bb0bb0b4bbfb011030330036bb8bb38fb133b311d4d41bb21cfbbbb11b5f902020,0xe42121e0b5f02b5d4110100bbb302201305231221011400bbf690e3d40b5d4d4b50e0d40d4fb200]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yA,y1,y0,y2,y8,y3,yd,y4,y5],[yA,y1,y0,y2,y8,y3,y4,y5],[y1,y0,y2,y8,y3,yd,y6],[y1,y0,yU,y2,y3,yd,y4,y5],[y1,y0,y2,y3,yd,y0x,y4,y5],[y0h,y1,y0,y2,y3,yd,y4,y5],[yA,y1,y0,y2,y3,yd,y4,y5],[y1,y0,y2,y3,yd,y6],[y0G,y1,y0,y2,y8,y3,y4,y5],[y0a,y1,y0,y2,y3,yT,y4,y5],[y1,y0,y2,y8,y3,yT,y6],[y0G,y1,y0,y2,y3,y4,y5],[y1,y0,y0Q,y2,y8,y3,y4,y5],[y0a,y1,y0,y2,y8,y3,y6],[y0,y2,y8,y3,y6,yR],[y0H,y0,y2,y8,y3,y6],[y1,y0,y2,y8,y3,y6,y2b],[yV,y1,y0,y2,y8,y3,y6],[y1,y0,y2,y8,y6,y3I],[y3J,y1,y0,y2,y8,y6],[y68,y1,y0,y2,y3,y4,y5],[yV,y1,y0,y2,y3,y4,yR],[y1,y0,y2c,y2,y3,y6,y4],[y1g,y1,y0,y2,y3,y6,y4],[yV,y0,y2,y3,y4,yR],[y0,y2c,y2,y3,y6,y4,yR],[y1g,y0,y2,y3,y6,y4,yR],[yV,y1,y0,y2,y3,y69,y6,y4],[yV,y1,y0,y2,y3y,y3,y6,y4],[y1,y0,y6a,y2,y3,y6,y4],[y6b,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y6c,y3,y6,y4],[y1,y0,y6d,y2,y3,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=144) (nx:=stop_x_7) (dH stop_P 2450 49 [0x1b31bb210311cfcfbbbb11d3fb325522cf131b4211cf13b4bbb3d322cf1035201cf232b4164114cfbdf54cfb4cfb411b4d3f6bd3cfcfb1bbb1b4bbfb0cfe2d3b,0x1cfd3cfe2d3f91cfd34114c1f0fc1f0f133f0f3c11334f2d433c1c1151c1f0f5188c1814c3141f6514331413e0431413133161e06133f6a3fb1133443f90fb21,0xf5c1f4cfb3f9118813e01441418131433151345148431141818152f052f05f56f320fd0830fd0832bab3121ba3ba11baf87f02fd044d4e1f02fd084113423f02,0xf6bb112214114f021fc4010f020b50b5d400d4b5d4d4b5c9dafc5c9dabbf7ab411bd212f05f411bb1e2f681e1f021fc41b11b1f6b1bb11bb31241101e6221e4f,0xb41121f05f0a112b311f8f1f02214f0a113311b1112321181e0cb1e08bbf44011fd085ba1bb1e40101f021fb5011bb1e7fc6112f05f0522fc7131fd0862b3113,0x423f02f02012214114f57f59f54bdf54bdfd08611fa9faacfe1f73e1f02b11b1f021fb5cfbdcfd3b4cfd3bdd3b1b1d3f6bd3fc8f6bd34c1c14c1f0fc1f0f34f3,0xf43f33c1f0fc1f0f4f0fc3c1c344c3c34c3f88434e03e1484e083443fc5fb4fc6fc84c3c34334334e0c34c344c3e1425121e031211311f41110122115b211221,0x12321141e2c7b41f39be1b41e0f6811f4111b1d411be1e3be1e2fb6110e2f020d900303030330e28060e3f98bbbbd4030330e630e16bb8bb08f4e00d9bdfd087,0xd9bde13e3f233e0bdc1bb5bbc1bd568e16d9bdd9d433f6a3e4d94bbf5cbb4d4fb66d9d963e1f4e3e868863e2f4e3383e353e053383e064bb8e0bb512c7515b42,0x1b1b110b1313d9213b4510be21612121414171714d911d9ab1b1abeb4b4be1bebe1d911d9d91b1d9b11be1d91e6beb1abe1bebe1d911d91bebe1be11d91fc911,0xa121251fd08901f40c01101e1f8f11b51012112211b111b511321511221e3f0201101e3c01e2fb7110c105050c104dafb70f4cf98403e0f4e303350533058808,0x640c40f980e3300303f2e0330880860daf98033fb13e46886033f4e3e003303308060e03383e283e04c34c348c346845544844c3445596886655648e0f4f4955,0x96894686856558458485e095958894c1c14c1f17c1f17c18c16c14f1746f178984c34c348c34684e568866446488468d8468684e0848447d54bd7bd767876474,0x774787847c1757c1754bdc34c3c348c34684e2844c34e07c344c3c3688664464847f924e27e047e14637873884474746345734578f920c105050c104c3c30c34,0x404403880863034505637f92807040e270704707707f108f4f08480c3c340c348c34684e508060406047f924840e047e14e0747445d55d55d553585458785e09,0x5594c34c348c34384e2554388347746556473568943e049334e23434343e0443847d54d57d573e14787844c34c343c34334e13e1477443e043125515b9213310,0xb1815421052153313121213141717144b911b95a5b15e21531411541b14b114151e03131e235531331411415314115131131002cc0e32020e020eb20e27cc0e0,0x70e070e870e070e7700b60e0b0bdb0f100e2b67e10ee70f100e17e10e820e0b0020ee90e520b5020e1b50e09559b577b50e2b50e350e030e0702040e02020e49,0x70e69575090e2b5002595b0550a2ce2ad0b1ace25e0b135e1bd3ce47a7cc020e0b160202a60ce505ce0a0500590590950590d050e2b1ace0d0ce559ced077d,0xcece0d00d0d00950b190077007ce007070ce5759900957b1b10b0b50b0b00b0b00f100fb8080e080cc707c50b5b6b00b6b0f10b0b6b00b608b6b077b60f100f,0x8e080e080fb970fbafbb8f4f00fd08b8f1077f10707004bdb5bd40b50bdb5bd0b59559b5b577b5e00b50b5b59559055065505bd6004b077007ccbd406070706b,0xdb590950bd90077007fb9bd00707059505bdb59575990095e27b5bf0e07050ce4d0d0bdd0ce45e0bd65e1bd6ce47fca7c577ced04b0bd67e1bf6bdb59cebdd0c,0xed0d0ce559ced077d0cece7d07d0d0cece55ce9bd955bd9ced07e0fba7fbbceb57e1bdbdb55e095ce575995795e095597d0bf7d0975570e24040e54043040e64,0xf1000404e1040e640e14e004e2080e240e3b5040e0450e040e170e67fb800b504b546060e640e147740e1776070e320e09020cc0eb60e520b5020e34554e20e2,0x60e350e030e030e040e02020e150e270e44545060e260625e162426f1266425e0635e160447373406672726645d55bdd55b1d55e245676575754b14a4554e37f,0x7246e05e1647e14677645456657657664e1bd7b17424542454e73e14e224e024ee34ea3e14e05404e00454e3384244234eb30e220e020e940e5204020e34e50e,0x240e350e040e040e040e123020e080e240040e44e1040e240]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 stop_l_8_1) (LNa stop_l_8_2 stop_l_8_3))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:225=stop_d_8.length:=by decide +kernel
def stop_d_9_0:List (List Nat):=[[y1,y0,yk,yI,y2,y3,y4,y5],[yJ,y1,y0,yk,y2,y3,y4,y5],[y1,y0,yk,y2,y3,y6,y4],[y7,y1,y0,y2,yn,y3,y4,y5],[y07,y1,y0,y2,y3,y4,y5],[yo,y1,y0,y2,yn,y3,y4,y5],[y1,y0,yI,y2,yn,y3,y4,y5],[y1,y0,y2,y3z,y3,y4,y5],[y1,y0,y2,yn,y3,y6,y4],[y1,y0,y0M,y2,y3,y4,y5],[y1,y6e,y0,y2,y3,y4,y5],[yo,yH,y1,y0,y2,y3,y4,y5],[yJ,yH,y1,y0,y2,y3,y4,y5],[yH,y1,y0,y2,y3,y6,y4],[y1,y0,y2,ya,y3,yb,y4,y5],[y7,y1,y0,y2,y3,yb,y4,y5],[yw,y1,y0,y2,yb,y4,y5],[yB,y1,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y3,yb,y4,y5],[y1,y0,y1c,y2,y3,y4,y5],[yM,y1,y0,y2,y3,y4,y5],[y1,y0,yI,y2,y3,yb,y4,y5],[yJ,y1,y0,y2,y3,yb,y4,y5],[y1,y0,y2,y8,yb,y4,y5],[y1,y0,y2,y3,y0S,y4,y5],[y1,y0,y2,y3,yb,y6,y4],[y1,y0,y0T,y2,y3,y4,y5],[y1,y0,y2,yN,y3,y4,y5],[y3B,y1,y0,y2,y3,y4,y5],[y1,y3C,y0,y2,y3,y4,y5],[yh,y1,y0,y2,ya,y3,y4,y5],[y7,yh,y1,y0,y2,y3,y4,y5],[yw,yh,y1,y0,y2,y4,y5],[yo,yh,y1,y0,y2,y3,y4,y5],[yh,y1,y0,yI,y2,y3,y4,y5],[yJ,yh,y1,y0,y2,y3,y4,y5],[yh,y1,y0,y2,y8,y4,y5],[yh,y1,y0,y2,y3,y6,y4],[y1,y0,y6f,y2,y3,y4,y5],[y1,y0,y2,y3D,y3,y4,y5],[y6g,y1,y0,y2,y3,y4,y5],[y1u,y1,y0,y2,ya,y3,y4,y5],[y7,y1u,y1,y0,y2,y3,y4,y5],[y7,y1,y2,ya,y3,y4,y5],[y1,y0,y2,y2n,y3,y4,y5],[y2o,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y6h,y3,y4,y5],[y6i,y1,y0,y2,y3,y4,y5],[y1,y0,y2,ya,y8,y3,y4,y5],[yY,y1,y0,y2,ya,y3,y4,y5],[y1,y0,y2,ya,y3,y6,y4],[y7,y1,yF,y0,y2,y3,y4,y5],[y7,yF,y0,y2,y3,y4,y5],[yF,y0,y2,y3,y4,y5],[y7,yp,y0,y2,y3,y4,y5],[y6j,y1,y0,y2,y3,y4,y5],[y7,y1,y0,y2,y3,yE,y4,y5],[y7,y1,y0,yL,y2,y3,y4,y5],[y1,y0,yL,y2,y3,y4,y5],[y6k,y1,y0,y2,y3,y4,y5],[y7,y1,y0,y0i,y2,y3,y4,y5],[y1,y0,y0i,y2,y3,y4,y5],[y7,y1,y0,yG,y2,y3,y4],[y7,y1,y0,y2,y3,yx,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0:LN true stop_T 9 stop_d_9_0:=lSF (nl:=225) (nx:=stop_x_8) (dH stop_P 7233 56 [0x20b5202b52b5b522052215202027272e2127200221bc221bc212121212e2121220815bf922bcb31508201a2a10231b22b21326202026261a2a162e01c4c7515c,0x4c41c7c71b017171b00c70c72c72e01c7011c71221c411c71bf21bf2e005152e11f9b1c72e062810591658202b32e01c705150c71c7bf1b017171b020c9202c7,0x2c7c7202027272e2127200212121212e2121201b12b110231b22b21326202026261b12b1160bd0bd1c72e0c72011bd1221c711bd1bf21bf229b0292b02b0b025,0x2525252592cc52e2cc92cc2cc2529272b022cc22cc2cc592cc59235929532b0592cc5b0282323289559b077b0bf22bfb05759922957b6bf0e290e2c500b10e3b,0x30e050e0b90e97a0e1b0fd08c0e2b00e9b90edb00e1a0b000b055b90e1b0e10e0b30eca0e0a0e8a0e0b00e1b05b150e4b30b79ca090b0b09e00ca0a0b30b0039,0x909d63080303080b0afcbaca0ab0f18b0b60b0b390b09b00b300b3009090e290b00aab0a0b099b09b7b0c600c6f13b0fcbb0e0fcb090a0e2a0b0b7009b09ab0b,0xf0e0afcb0202f0359252c90c520e12b1fd04ab120060822597658220f14c4c425c852c42b0e127e02b02b02e0b022c9220f030f03f0327f032f0372e27272c9,0x20220b67f03220c60f132c82c42b0202b00272b02e00c80c40220070b0037b20b273062e106067cb0cb76c422c8b077c87bfb0f0c27bf2b00e2b50ef20bf0ebb,0xc0b00e6a0a00c4b4b4c40e1a77a0e3d80e050e0c40e370e0b00ef30b20e030e8a0e060e1a77a0e47070e28090308070700900807070aa00b07bf7b0086b2b266,0x66776080a03080b20600a0080706037908730880b078087b060066776788f20078080b0505b009c509090990590950590c550e2ab000b0595b00f0eb0559b0,0x77b0b00bf0bff0c0cc90509070b00e235909530b0590f1f5b0098f2003093c208b05759900957aab3b39b3b39b3b099b3b399b3b39b3b39b39b39b39b39b39b3,0x9e1b3b8b4b3b5b8b3bc9b3bcb7b3bfb3c9b3b5b3b5b4b8b4ab3b0b3b3b439e1b43b58b43b53b48b5b0b4ab5ab4b0b499b4b5b4b5b4b5b4b5b4b79bf9b59b89b5,0xf26bfb8fd091b50809030807070e270700900807076b00bf680b00803080bf630968030887b008780b00b4b406b2b26600667760b2060800bf007066800bf667,0x76780780060822b4f36d46b4822092025252020e12ad4a20c4c425c852c42b3b3b5b527e02b50f03f0322b5c90f032e203c8b20b2c83062e106067cb0cb762e3,0xf0322c927272e27272b5202c82c42b3202b30272b50c80c40220070b5c422c8c477c87bfb5f2727bf2b50e0d80e6b30e0a0e3a0e050e3a0e070e5b40e0b40e3,0xb20e030e8b10e060ef90b4bdbdb40e1a77a0ef10a77bd0e4990b09f26099b009cc035909530b07f3d097b0080303080505090909c505050590c550e2b5b50955,0x9b577b5b50bf0bff270509070b50e195759900957b8bf4d1b34b3b3d1b4b3b3b4c6d1b3b3d15b3b3d15d1b3b44b3d1b4d1b4b4b3d1b3d14d1b34e0b444b4e0b9,0xb444b444c64b0b4bc4b44b04c6b4f194f994c64e4bd44bdbdb4b4bc4b14b4bdb1b4ab4bdb4bd4bdb44bd34545bd3bdb4b4bc4b1594b459bdb1b4ab4b2bd3b43b,0xdb244bd7b474e0b3b3b4f1a4b44b44e1b4f214b4b4c94b44b04b14b14b04f15f45f45f6c40b30b959050c6b3c5b4e0044035505b9300b9b85b9590059b9f28b9,0xf1b0b203030b204f47fd0937f6c074f294fd09405050b30b90b3c6c60e0b9005b95b9b90e250504b4b444b445b954c64b05b95b04c6400c64e1050b900b9b85a,0xb9ab9f220e2b4040e0b9f2a005b94545b9f550e15b94b05a4a5b04f2b0f47fd09303b3434b349934344b3b33f16434f374e2b3b34b39b7b3c693e0b333949b,0x344c64c64b044b04434c64e1b744b7f2c33f384f50f504c4434e3f2d3f50f504b3b349934b0499f56b84af57a4b843494b343f3f843bf3484b04a4a4b04b39b3,0x49b39b39b3449b39b3949b344c6f194c6c64494944c6bf4c6f394c64e0fd096b744b7f23bfbff404f45f454b74bf4e3f2ebff45fd09642b325252b32336b22b4,0x6b22f3a3d73f16254d7592366b282259465822b2f5824e127e0242e27f032c67223223e22e27242c62c624b224c622b2b64b2224c6b2f39242324324243443b2,0xc94b24b2b2f5b622647742e03d7224d74e17b2682e0b22c246464b24b2464b24f2f27b22409090b309b8b70b3b803009b80b80909090e29090b0b4bcb4b00b80,0xb4bcb40b8b599bcb500c9b5e109903990b3b43080303080b0b4a0ab4b009909b40b80e0f790b8b40b4b8b7009b59b89b5f420b8b80b1b399b13ab3b1b0af74b1,0xaab0b199b1399b1b3a3b18a3b13a8b1b0b1ab1ab1b0b49b49ab19b19e3b49b49ab1b19ab1ab1af22d299b7d2bfbff5bab1b1aab19e0b1af24b1ab1ab1ab1e0ab,0x79bf9ab1b19af43b1b1aa07070b305b290b3b2c50500bf0f930e03003e20e270704b2f30b240b20b4b403b2e03f2cb2b57b27b2b2f2360066776033036505330,0xb287b2590058b2e0f750b2b2047707640b20300b2b87b200b2ab2f240b43030b207060e03d7003d73736760e176767b27b2767b207b200b305050b3640f1c6b,0x20403e105650366b280059765800b2f310b2b26407e004070700b40b40e03003e20e27070bdbd03b2e03f38b2c97b27b2b2f40600667760b20300b2f797b100b,0x2b1b2a0b2030b4307060e03d7003d737367b2680e0b20c276767b17b1767b207b20b37b37b37bfb3f6d73b37b3b33e17337e2b3f1ab3f2a3f32f7ab33f16b377,0xbfb333d7b377d73f44f593bf77bfd733d7d777d7b2d8bf399373d773e17e3bffd099f3337bf3bfb37b37b37b3737b3378793e17393787e1b3f21b3f553b2b336,0xb07bf7b06863bf36867763b2b23687a7bf6863bf36867763379336833933837367887b078787b0788f763783845959599c5559359535334597c5575354f154f2,0xb45954f2d4b0595b04f2e4e23bf4b2f2f35539f4259599f434774b233b2599454539bff33539594b0594f345b0798f7653393c2587f6cbfb3b39b3b39b3b099b,0x3b399b39b3939b33b3339b39b393e0b3c6b4b3c6f5c339b333b333c6b3d6b3d6b4b8b4ab4ab4b83399b3b033d683e1b48d6b0b4ad6ab4b03993f5d33b4d6b4f7,0x8b43e2939d6f7b3f78f6e3b49b49ab19b199ab3b19b1b39939b79b73b4339ab1b19ab1ab1af7cab0b1ab1b0afbf3993f0d33f5eab1b1a3e2b1933a33b1e233b1,0x9e033a83e1b18b1b0b1ab1ab1b03e2b139af7d3b1a30b309090b30b0c7bc0b8c7b003303990933080303080b0c7a0ac7b0090900900909030e29090b4bcb40b8,0x3993b500c9b5e10390330e2b40b430033939b5f9c0b8b80383e28b47b47b47b473e687e13b03e083e083e083ebb03e0833f48b4b4f7e3e567763e567763edd1b,0x4b4c0b0b4b4c0c7b3b0c0b4bdb4b1ac0b1bdb4b4bcc05b43bdb4b1ac05b13bdb4b4bcc0b3b3c0c7c0b4c0c7c0b4c0b0b4b1c0b1b4b0b3d1b3d1b3b3d1b3b3d1b,0x3b3d15b3b3d15c0b3d1b4d1b3b4b3c0c0d1b3d1b3d1b3b3b4b3b3b4e0b9b4c0d1b4d1c0c6b3c0c0c6b3d6b3d6b3e0c0d1d1c0b4c0c0bdb4bdb4bdc03d15d15c0,0x3b46c03c03bd6b46bd7b47bd6c0f5fc0e0b4c0d1c0d1d6f49c0fd09bfd09bc00053b9f60b9f9d00b9b85b9530b30b959050c6b3c5b4e00b3b3035505be306030,0x30606f78fd09c7f6e07d6f616fd09d5b9b95b0b9b9c6f5c5b9b3b9b0bc00b9b9af7c5a0b90b80e05b90e1bef7e5b0b9a5ab9b005050b300b30e05b900b90e250,0x50b3b4b4b3b3b4be5b95bec6b300c6b3d6b3d6050be0e2b40b4bef4a005b9be5be5d6f620f78fd09c03e1b63e8b33393edb73e4b03e9b3e29b393e169b36b3c6,0xb3c63e16d6b363e16fd09efd09e63e553223f9e363822532625252b3233662b4662f633e1253659232636627e02633b2223c633223e0f5e3e0c92e0332e13e26,0x3e062e272722332232e27272c62c623f03233262323327263e2223677633223e56f4b23323e0b23e0f5d3e0b50503e06fc035330308003a330e2330e13e263e0,0x6070706050b3050e3330030e2707066f7f6b3060b4b4033fd09f3e10036776033033505330630677076603030330306070633003e503303353003f9f36380053,0x605050b3660fa0660b303e10535030636607e00633b23e0b43e0b4003b1330e2330e13e263e0607070e3330030e27070bdbd033b43e10036776030306030330,0x70633003e5033033bf3e9c53edb37b37b37b373e2b33e37e1b3f5fb3f4a33fa13e467763e567763e6fd0a0f803e2539533f7b533b0533f7d533f9c533533f645,0x33b053e053e09595959553535937597c553535d6f49d6f6235953367763e2f4b355367763e25353e0f80533533f6e32292292b0232b329202029292e2d528288,0x2c620292b7282e0828d52880b82a0a2d8d6329e023282323288d8b0b62ad5d8aca2b0090b702200d50882288d5d588d828d82e3092092b3232b32929292e2b12,0x82b1a20f812b02a2b02fa3292b72e2b1280880b10b108220808b1088a329e023282323288ab0b62ab1aaca2b082288b1b188d828a22b329232b32b02bc2d82b0,0x88239929c73282323282b0d5a2a8b02e20920929292e2d5282c7bc20b8292bc2e2d528090c708220808d508e02288d5d588d828d822c7c72b02c62c72b01c72,0x2b1a1b122c7bc15c7822b1a15b1822c7d81c72b41b42c72b3b31b02b11b12b02e30220221522d152d12d12b32c72b3c9212d1220221010021212e21212e00d10,0xbd1221011bdbd315d1513162e116161717161221c711d11f0b21f0b21008202d8202d81008220e0910202d810c72e010051003102e11010107cb1010682002b0,0x202b92010220f8110220b81b9201b9202001b0201a202e30220202020202002120221022021212e21210e1122101101221b911510210200b800b80b8aacaaca0,0xb40b80e2b1a0ab80b800a00b10a0b40b40e2b10ab1aa0b10b10e2b10b1ab1ab1a00b1e2f3b00b4ab1b1aaf6f0b1a0b4c7b4c7b4aab43e093b33e76aa6b5aab53,0xe0bc3b03e1bc3e46aa63e0a393e1a3e46aa63eba3e0b03ee93e0b333f1133a3eba3e0b0b4c7b4c7ab1b1a3e56b1b16ab1b1a3e56b1b163e56b1b163ebb5bcbcb,0x5b5aab568898b3686b2b2668866886b5aab56b08bc83686b2b2668bc8686886688a836b06b2b2668a8686886636968636886b068686b06e6866866889688b388,0xf0788a636968636886b068686b0b4c7b4c7ab1b1a6b2b2668866886ab1b1a6b2b26688668866b1b2668866886e786686b311b3e0b4b3b3b4b3b3191b3b491b3c,0x7c7b3b31c7c0b4f1ab3c0f5f1c0c01b311c7b3b3f08b3b31f3b1f07f3b1b01f081b01f08c01b31e6b3e01b5b4b1f02b51b1c0b4b4c01c0c01c311b41b5331b1f,0x82a1b5fa4bc1b133c031b2b4b21316131316161cb1cb16c0c9c91b4b41b01b11b11b0c0b4c9c0c91b4c011b41f0bc3f8311f0b1c31b3c0b41b4c0b31b01f511b,0x41b01b4c0b11b1c0b415b4813b1315b1813b434b4b41b4f0b1b01b11b11b04114bdb4d1bdb4d1bdb4151b4d15c04b44c0b41c0c014114e0b4441b41b9b44141e,0x64e0c044c01c0c014114c0315451316131316141b41cb141b44b4c0b4c941141f0b11f0b1b0ccccb0b5ccaaccb5b5cca9accb59ccf15ccf49b0b6b6ccb6b0ccc,0x9ccf0bb0b0b6b0b0b5f6fb5b6f6fb0b6b0b6b0e2c9b6b0c9b6b0e0b5ab5ab0ab6b5b6b0b5ab5ab53a9b59a3b0b0ab6b5b6b0b0b58a3b53a8b0b6b6b0f0bf83c9,0xc9f0bf0bae00e0b80e090e0c60e0b300c70e350e0b90e97ca0e1b0fa50e3b90e0b00e0b80e2c60e2b90e0b90e8b90e0b00e0a0e0b00e0b80e2b30e2b90e0b90e,0x8a0e0b00e2b00b055b90e1b0e10edb05b950e4b8c6c5b5b8bc0b0b00b8b9909b8fa60b80bf0bf0fa70b0b5cae00cab0b8b0f840b90b00b800c600b90b90e2b90,0xb00b0b5b8b0b0b8b0b9b0bcb000c9b0e10b90b80e2b50b0fa800b9b0b9cab0b0f850caca0b09b7b0b8b79b7b7b09e1bf9bf9b09cab0b0bcb0cab09b0b7b0bfb0,0xfd0a6b0e1b899b7b8bfbff86b0cacab0b79bf9b09cab0b0f4cbfcacab00cac6cab5b8bc0b3b30b8b8f650b8b8f870b80d80d80fa90d0b5b8b8fd0a70b8d0b8d0,0xfaa0b30b30b300b300c60c60e2b80d00b3b5b8b3b3b8b3bcb3bcb300c9b3d0b3d00b80b80e2b50d0f8800fabd0b8b8d0d0f4d0b8b8003039b70303b3c533bc03,0xb83e00303030303e0aca03e0b0b60b90b90e23030e2b9060b5b503e20036b5b5603030e2b5063003e403300b90b959050b8b9f65b4e004400b9b80059b9e0b8b,0x930b20fa20b80b204b5b8b8fd0a80b84b84f8905050b900b900505005b9005b90e250504b4b444b445b954bc4b05a5b04bc400c94e100500b9005a00b9a0e2b4,0x40e0b9fc1005b94545b9fac0e15b94b05a4a5b04f670b8b800d20b8b9fa60b90b8d2f87b5b8bcb9e090d2d20033b9b900b9b80603030606b5b8b8fd0a90b8b5,0xb86f8a0b90b900b9b900beb90d200d200b90be0e2b90b9beb0f77bcb9b0bea0d2b5b8b5d2b8beb9bcb9bebcb500c9b5e100b9abea0e2bef8b0e1befc2beb0f77,0xabeab5b000b900be0e2b50b5befc300befadbeb9beb9b5fae0b8b80d2b9d2b93e093b333d2b9d2b93e56b9d263e0f113b033d2bcd2b833f113e46b8d263e093e,0xb83eba3e0b03e1b83e26b8b863ed08089b70808b3c588bc08b8036908630880b0688ca0868b0b60bc0b50e2b2060e28060b5b506b2b26600668860b2060e280,0x66006e38068010e1fa710e1fa910c910030e0100b21006100810100b81010cbcb101068011010e210e8100101101b010101a00100c90b51b51e0011c91e20e01,0xe01f8b001b90010010b0b61010aca10e210e1101101faf0e01b511b51011010f9b0c908090b3080e2b2060e28066b00f0703680c9c906b2b2660f0706868860,0xb003080b86309680308868b0b608688ca0b00b2060800b8008066800f076e3806800f1d0b8fa5f840b80b8f1dfaab5b8bcb5cae00b0b00b8b8f890b8b8f8a080,0xfd0aa0b8080f1d0b00b80b00f1d00f1d00f290f610e1b0e10b0b5b8b0b0b8b0bcb0bcb000c90b5b00b0b8b0b8b0b600b8b80b80b80e1f8c00f8d0b90b959050b,0x8b9fd0abb1e0044035505b93ab8af110b203030b204b1ab1a0b14b84fd0ac05050b900a00505005a005b90e250504b1b144b145544b05a5b04bc400c94e100b9,0xb1ab1aa0e2b1040e0b90054545af8e0e15a4b05a4a5b04f680b1a0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1:List (List Nat):=[[ye,y7,y1,y0,y2,y3,y4,y5],[yJ,y7,y1,y0,y2,y3,y4,y5],[y7,y1,y0,y2,y8,y3,y4,y5],[yY,y7,y1,y0,y2,y3,y4,y5],[y7,y1,y0,y2,y3,y6,y4],[y1,y0,y0w,y2,y3,y4,y5],[y0f,y1,y0,y2,y3,y4,y5],[y1,y0,yI,y2,y3,yi,y4,y5],[yJ,y1,y0,y2,y3,yi,y4,y5],[y1,y0,y2,y3,y3F,y4,y5],[y1,y0,y2,y3,yi,y6,y4],[yw,y1,y0,y2,y1k,y3,y4,y5],[y1,y0,y2,y1k,y3,y4,y5],[yw,y1,y0W,y0,y2,y3,y4,y5],[y1,y0W,y0,y2,y3,y4,y5],[y1b,y1,y0,y2,y3,y4,y5],[y1,y0,y3A,y2,y3,y4,y5],[yw,y1,y0,yI,y2,y3,y4,y5],[yJ,yw,y1,y0,y2,y3,y4,y5],[yw,y1,y0,y2,y3,y6,y4],[yo,y1,y3G,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y2d,y3,y4,y5],[y1,y0,y2,y2d,y3,y4,y5],[yo,y1,y0F,y0,y2,y3,y4,y5],[y1,y0F,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y3,y0u,y4,y5],[yo,y1,y1C,y0,y2,y3,y4,y5],[y1,y1C,y0,y2,y3,y4,y5],[yo,y1,y0,yy,y2,y3,y4,y5],[yo,y1,y0,y2,y3,yx,y4,y5],[yr,yo,y1,y0,y2,y3,y4,y5],[ye,yo,y1,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y3,y6],[y0,yy,y2,y0U,y3,y4,y5],[y0,y2,y0U,y3,y4,y5],[y2v,y0,yy,y2,y3,y4,y5],[y1,y0,y2,y0J,y3,y4,y5],[ye,y1,y0,yy,y2,y4,y5],[y1,y0,y6l,y2,y3,y4,y5],[y6m,y1,y0,y2,y3,y4,y5],[y1,y0,yy,y2,yx,y4,y5],[yJ,y1,y0,yy,y2,y3,y4,y5],[y1,y0,yy,y2,y3,y6,y4],[y0m,y1,y0,y2,y3,y4,y5],[y1,y0,yI,y2,y3,yx,y4,y5],[y1,y0,y2,y3,y1e,y4,y5],[y1,y0,y2,y3,yx,y6,y4],[y1,y0,y0P,y2,y3,y4,y5],[y1,y0,y2,y3,y3H,y4,y5],[yr,yJ,y1,y0,y2,y3,y4,y5],[yr,y1,y0,y2,y3,y6,y4],[ye,y1,y0,y0L,y2,y3,y4,y5],[y1,y0,y0L,y2,y3,y4,y5],[y1O,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y3E,y3,y4,y5],[ye,y1,y0,yI,y2,y3,y4,y5],[ye,y1,y0,y2,y3,y6,y4],[y1,y0,yI,y2,y6n,y3,y4,y5],[y1,y0,y2,y1f,y3,y4,y5],[y1,y0,yI,y2,y3,y26,y4,y5],[y3K,y1,y0,yI,y2,y3,y4,y5],[y3K,y1,y0,y2,y3,y4,y5],[yJ,y1,y0,yI,y2,y3,y5],[yJ,y1,y6o,y0,y2,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1:LN true stop_T 9 stop_d_9_1:=lSF (nl:=225) (nx:=stop_x_8) (dH stop_P 6134 56 [0xaab8f3c00ab9bea00beb0abcbeaab0b1aa0e0bea0e1bef69beb0b1abeab1b00b40b89b7090b8b4f94b1e00d2a03b9909be30603030606b1ab1a0b1ab86fd0af0,0xb90b90d200a00b90be0e2b10a0d2b1e0ab1beb9b9beb500c9ab1b1a00b1a00b90e2b10b1be00bebeb1beaaf6a0b1a0100fd0b010e010e01b0101a10e11a001a0,0x1001b0101a1010e1f8610e1f5210b10e0100b21003101010101010b1a1010680110e810010110e0100a0ab51b41e60e110e41101001a11a1011011b30fa89b7,0x190f88b3f6d1f3bf0b0b3b310331f8ffb0fb110f90b81f8b3313b9fc1b2b71b2befc333161f0733131faf68161fd0b2cbcb1cb1f8c68011b30b300b3010b9b90,0x1b90b9f2a0bef4a1001011b90b31f3bb3b3f081b01f08fb2fb31b0f08bc1f08be1b31e70d4a001a0b90be1001011c30e01b9b91b01a1a1b00b90e01b9be11b9,0x1f07c3f9111f071c3150813fbc315b981303105b91b9001b01f511b91b010bea1a0e21b9f071b01a1a1b01b90b959150fabb9fd0b31b4b4044135b95915befad,0x3316131316141fd0b4cbcb1cb1f8d4801150b900b9005b905b910010115041b444b44151e6050be100101141b90e0b9041151f0711f0710cc0f859f4c090f4dc,0xcc5b5f6fb60b0b003f67909fae30b0b5fc4b6fc50b6b0b6b0b6080303080cc0b00cc00cc00f2b0f620b6b60b6b00e2b0b5f6fb0b0b6b0b6b0b6b0e20b60c9b60,0xf680f6a0b5b60b6b00e1b0b6b6b0f07f9100f07f07cae009090b3090b3090e29090e29090b0b4bcb4b0030b4bcb40b8b599bcb500c9b5e109903990b0b430803,0x3080b0b4a0ab4b009909b40e2b40b4b7009b59b89b5fb40b8b80b1b399b19ab3b1b0af11b13ab0b199b1399b1b0a3b18a3b13a8b1b0b1ab1ab1b0b49b49ab1b,0x19e2b49b49ab1b19ab1ab1af11d299b7d2f6bd2f11ab1b1aab19e0b1ab1ab1e2b79f6b9ab1b19afb5b1b1aab411c71b3b25b2b315b4e13b2e03fd09fb201b210,0xb2bf13316116141bc141b2b51b413b53b2b2131331e53e01365153310b281b25910581b2b2fc61b2b2141b21b2143b2b23b201b210b2a3b43e01b26116b2e013,0x31311616101016161b21b2161b211b211b3b2515b2b3141b2f35fc71b21b24b63e01365153316b281059165810b2fc81b2b2141b21b214b411bde23b2e03b4b2,0x1b210b2b413316116b41bd13c93b2b2131331e53b2b23b201b110b2b11b23e0b436116b2e0133131161b268101b20c216161b11b1161b211b21b3e29b393b2b,0x7b33b768898b3686393686886b3f08b3f083b2b336b08f083e163f0836868863b2b23688a8b86863f5336868863369336b033933836366886b068686b0688fb6,0x3683845959595e09559595959594599b65b25354b64b64b035b0434334e23b64b2b635539fb459599fb54b6b64b233b25b0b04594b653953954b0594b65b0b29,0x8fb653393c258b2b6f53434e034e43344334e2b84e134e034ebb4e14b34e294e23e24ef0134e43e14ea34e034ef40344c7b44ab1b1aab3494b3a93443b433c74,0xb1b144b1a4af3c4b0494b04b74e234f3c4e13e24433a33b14b1b1443494943a843e0484b04a4a4b03434e3f4e3b1a4404e03404e0a4e2034e1334e1340404ea9,0x4b34e3b5c4bcc44e23e24eb34e834e034ef113e14ed340b3090b3090bc040e24030e2b8040b04bc094b003303490943080303080b04a0a4b00b5bc40b84e200c,0x94e10340330e2b5043004e3fb70b8b803e093e0b333f083e0a3e0b83e683e0b0b3e2c4b3c433f163e46886b3f08b3f083e568863e568863e78f4f3e24c4f4844,0x83e148f48c4f48c434f3743e348844b04343484f514f514e2334384e2833483343434343e14b04348433443e24884334334e33e14103bf133013b21303146f92,0x13e01408103a13303e01310101313161316b511c416696b316b5c4bcc433f2c3e013316116141bc1416b51b5133133b531e53e013341433163141616143e6166,0x1161331311313113113e0104fb8164810331669166b3141f3516143e01334143316314161614103c7133013b2103b113303e01310101313161316b411c7b4e13,0x3f383e013316116c91b4133133c931e53e1163e26116133131131311313349334cc439334f4e334fb7433434b6434b03e0f4f43e1c24349cc4cc9cc934f2d433,0x49b6ccb643e14b64b643434b034e23343b634434b6b643e144b64343343343b632e082e082e2b32e182e082e082e052e382e072eaf032ec82e9c92e0c92e032e,0xb22e862e082ef306c8c862e167762e16776228fb92ef008822882e2b8282e082e382e082efa2626b2b262e36886232e0b22e862e082e36e1228fba2e7b12a2b,0x3292b3292b42b42e2b1282b1a2afd0b02b0232b02c22b42fd0b02e2b128e1ab1ab188228e0b1b18a329a9232823232b08b02ab1a2b082288b1b188fd0b728a2e,0x9a2e2082e188282e082e382e082ef6162e0b22e032e882e062ef300b2062e308062e16e1228fbb2e3b3292b3292e20202f3a2f632e2cb282b02bc232b008823b,0x8929b832b02323282b0b5a2a8b02b5bc20b82bc2bc2e2b5280b80b80822080b50882288cbcb88fd0b828b82ea62e062e13822582e232e142e062ef923443262e,0x262e14664262e44e12e662e062e14fca2ed92e162e062e1332e1382e162e062ef71b22e0b22232e862e062ef303e12e16e12e33e1226fd1712e33292b3232e2c,0x42c423232e2c426232c2232b0233a233b83e023232323233a233b02c92c923fd0b92332e2cb263e22236cbcb633223e5f66fd172233230069660e3303323fd17,0x336380203006a66003e6636e50c40c4020f033fd174023c6030e23030e2606023c932030b5b503e260e0306e103b23e003020203033603363c9303e00e260630,0x3e46fcc033036b2c8565b2b43e06b2b2b16b1b2b83345453366b2842594658b22b2fd1764e26b16b14e0c8f034f03c8f03c83443c824b242c8f0363364c8b24,0x4c94c94e224b2424f3c44334434e13c934b23e263364b2b244b2b23434e26b268423b22c246464b24b2464b24fd17736b2440068b2b22fd17800296b268020f0,0x30b202024c90b2420334b2b206020206064b20b24600c85650e4b2a6b200334545334e26b26b2440c8040e24030e2c8040b5404e30e0404e1034b23c930e2b20,0x43004e3b24fd17906b2043e32fd17a3323e068323f033e02323f113e0233b23e32323e263e06e196e0b43e06e0b16e0b83e6636e5c9c4d2c4c9c4d2c43e56e1c,0x9e13e263e26e13e2c93e26e13e76fd17b3e28fb98ccb6c2b68fba8fbb8f4ffca8fd171fd172b08b68cab0b0ccccb0ccf0cccf27ccf2fccf4bb0b6b6ccb6b0b0b,0x6b0b6b0b6b0b6b0b0b6b0b6b0fccfd177fd179fd17bb0b6b6b0b0b6b6b0033bc3bc030b4b4009903e20036b5b5603903b7c53e003030303033b8033b80e13b83,0x3e00e2b40603030e29063003e40330b8bcbcb8bc99b73993bc33fd174bcb8b8fd0bab899b73993b833fd17cb8e13993bf339b79b893e2939fd0bafd17d3b8fd,0xba30c40c40b73b70e23030e2c406033bc3b3030b4b403e20036b5b5603b83e003030303033b8033b83b8303e00e2b4063003e40330b4c7b4c7b4e2b3b49b4b3,0xb493b4b43b433c7b4c7b4c7b5b8b4b4b5b83e2b4b433b533c9b5e1b4b8b4ab49b4b03b4b43b533b4b5b4b5b433b49b4b033b583e1b48b5b0b4ab5ab4b03e2b43,0xb4b5fd17e3b8fd0bb303303e4ca33a3003e20c70c7003030e7b10603300b1b1030036b1b1603a0e23030e2b1063303300c40c403093b70b33c5030e23030e280,0x6033bc3b0030b5b503e2003688603b83e00330338033b003030e28063003e40330080308033b003380308030803e003e00303e0b00338030c70c70e23030e280,0x60b4b403e200368860303080030080633003e50330090900b80b80e3b1090e2b1090b4b400b1b10ab1b1ab500c9ab1b1a099ab8afd0bc0e2b10a3e00e2b10b1a,0xb1e2afd17f0b1a0e760e060e2f950e130e030e360e060e8fd17c0e0f520ef50b40b40e33e10e16e10e230e860e060030ef103e10e490903093fd17d0cc3c50,0x30e230309fd1800fd18160e233fd17e3b0030b5b503e16b5b5630303fcc0393e0033fd182033b0030303033fd17f303e00b5060e13e3003e0b83f0db349e04b3,0x499bcca4aa34b043494943fd183843fc93484b04a4a4b049f0d4f0d9a99449f0d9f0d949a44aa4abc4494944fc94f3c4e1bc44abcabca4aa4b74fc94e3fd184a,0xafd0be40c70c70b2050b4050e2b20300b1b200b2bf0e2b10604b2bcb240b20b1b103b2b23b2b5b1b2b1b2b2bc60066b1b160330365053e30b1b1046b10b16400,0x3003e20b13030b10b1060e030033636e00e16e1b1b2b1b26e0b206b20fd07a9fd06d9b79a93b2b2368898b3686393686886fd07aaaf8e3b2b236b08fd1858b06,0x863f7036868863b2b23688a3e163a36868863369336833933836366886b068686b0688fd1863683845959595e395959594599fd1875b25354a4f6845544b0595,0xb04fd1844e23f704b2fd1773fd17f3593e24afd1884b233b259945453953954b0594fd1895b0b298fd18653393c258b2aa4bc9bcb744b399bcb349b59bc99449,0xb79c9949b844994b8b54b5b84494944c94c94e2b8b5a4b0b534349494348c9343c984b04a4a4b0b544bcb5c9b5c94b5b54b74c94e3fd18ac9b8fd0c0409090e2,0xb20308090b3080800b7008060c9c903b2b236b00fd18b0b0686800bc668860b20303030b8080800b8008063309036830903836360886b008680b0688fd18c068,0x80e030e8c90e0c90e2b10e8b10e060e640e0b20e330e050e340e0b20ef803b2b230e16b1b160e330ec36360e490909090b04fd18a094b00335990b04fd18d09,0x4b008093c203098fd18c05050e25050590fd18e50e2b5404554e30f950b2fd17903593fd07930b5040e14545390095b2b8b83e0b93e0d23e6d233d2b033a3eba,0x3e0ab4b4b9b4b4b9b4b4b99b4b4b99ab1b1a3e56b1b163e0ab1e1a3e96b1b16aab1e1aa3ed66b1e1663e2a3e26b1b163ebd2f11b9f46f46b9d2b3b99f46b3b99,0xd2aab93b9b93d233b9d2aab93e0d2ae1bc33b9b933d23e1f11d2aaf12d2b0a9aabcca33b99b9b033fd18f83e1fd1908f12b0ae1f12b03ab93bc33ae23e2a3b9f,0x12fd1913afd0c13e193e0b33e1fd192fd1933e1b0b633a3e683e0b0b4c7b4c7ab1b1a3e56886ab1b1a3e568863e568863ebfd07cc4fd06fc4fd0c2aac4383e28,0x3e56886fd07caaf693b03e283e56886383e283e6868863e9b03e083ef00003bf33003e0bc3e0b5336f7033b20e0330e13e263e060c70c706090b4060b800a003,0x30e2606066bc6d2060b1b103e20036e103303e003e006306e006e00033003033030606063003e403303e093e0cc3e0fd1913e0b03393e3fd1943e0b03e5f5a9,0xf5a9f5a9a93e169fd195f5afd19663e1f25aaf6a3e16f12f2563e2fd17b3e2fd07936afd19763eca30e2b50e080e280e8b20e880e3bc0d60e6bf0b5006b2b260,0xe167760e3b30e050e0c40e370e080ef80b20e030e880e060e167760e3b5bcbcb5b5bcbcb5b5b3bc9bcb3b59fd0c3f30fd0c3f7f8c9c988cbcb8b5b8b5e0b88e0,0xb5bcb5bc88c9b58e0b5b58b5b8b5ab53b5b0b5bcb5bc8c9b588b5b58b53bc9b59bc388c93b538e0b0b5ab5a8b08c9c988cbcb88f0b88f0b80c70c706050b4050,0xe2603006b200660e2606046bc64060b4b4036636e0b26b26e0006e2033003800583e306604660664006003006b200330b43030606060e03600363636e00e16e9,0x660e03b233003e0b23e0b23369003b2330e2330e13e263e060c40c4060c40fd0c4060e23030e2606066bc6bc060b5b503e20036e1033003e1003806306e006e,0x30030330306060633003e503303e093e0b33e0fd1983e0b03e093e0b83eba3e0b0bcc4fd0c4c4b8c4fd0c4c43e56c4cb6b8bcbcb83e56cbcb63e1b83e26cb,0xcb63ed0e16060088ca08a606060600c70c70e6b206080608800b1b106b2b26688608a060606060b1060806e20e080e080e2b3080e080e380e050e380e070ef90,0x80e1b40e0b40e830e0b20e860e080e36b2b260e167760ef1067760e3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2:List (List Nat):=[[yJ,y1,y0,y0p,y2,y3,y4,y5],[y1,y0,y0p,y2,y3,y4,y5],[yJ,y1,y0,y2,y3,y6p,y4,y5],[yJ,y1,y0,y3L,y2,y3,y4,y5],[y1,y0,y3L,y2,y3,y4,y5],[y1,y0,y2,y8,y3,yd,y4,y5],[y1,y0,y2,y3,yd,y4,y5],[y1,y0,y2,y8,y3,yT,y4,y5],[y1,y0,y2,y3,yT,y4,y5],[y0a,y1,y0,y2,y8,y3,y4,y5],[y0a,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y8,y3,y6],[y1,y0,y6q,y2,y3,y4,y5],[y1,y0,y2,y6r,y3,y4,y5],[y1,y0,y27,y2,y3,y4,y5],[y1,y0,y2,y3,y6,y4,yR],[y0,y2,y3,y6,y4,yR],[y0H,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y6,y4,y2b],[yV,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y6,y4,y3I],[y3J,y1,y0,y2,y3,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2:LN true stop_T 9 stop_d_9_2:=lSF (nl:=225) (nx:=stop_x_8) (dH stop_P 2068 8 [0x10e010e01088108810100b00e018001800100181018100110e01010e810010110160010e0161b2e01101e001e10010e01003100b21010101010106810108a10e,0x210e4110100161161011010f9b0c90b3090b3090e2f1c0fa00e2a08e10ae10c9f35fc7c9f35f3588008e0aa80b0030a0cafd199309fd19a903080303088fd19b,0xb0b60aafd0c5aca0b00a0a0e2a0880088aa88f0708f070e740e060e43800580e230e140e060ef013663060e260e16e10ef8060e436360e660e060ee60e060e29,0xe2330e1380e160e060eff0b20b20e33e10e16e10e730e860e060ef503e10e4c70c703090b3030e23030e2a06033fd19c3b0030aa03e20036aa6030a03093e00,0x3030303033a033b003a0330e2a0633003e50330b311b3b3c4b3c4133f0a3b313e0f323e0b3b3191b3c4913316116b3f081b31fb213e01b313e21313133131e03,0x161e06133fd19d3fd19e13e2fd19ffd1a01f821f90fd1a1fd1a2133161163e013b3b013313181318331313e51331131313131316181816138fd1a311313b3e2f,0xab3f0a3f0af7ab33fa1b3b3f0a9b3b3f0a983388cbb38b3f08f08b3f08fb333f0ab33e288338e1cbb3883f0af0a3fd1a4b8fd1a5afd1a6b8fd1a7a83388cbcb,0x833f0a933b3b03e2cb38e03e18e0b0cbacba8b08f53c3fd1a838f533c3b4c7b4c7b4e13e0c73b43e1f443e0b4b3bb9bbb3b493e16886d4b4b4d43e0fd19d3f41,0x3e3d4b3bbf82bbb3d4fd1a93e168863e2fcd3ef1068863e2fcdb83e383e083ef9066bb8e0bb6338fd1ab3e2b4c7b4c7ab1b1a3b4b43ab3b19b1b3a983388b1b1,0x8ab1b1a3b4b43ab0b1ab1b0afd1ac83388b1b1833b1a3e288338e0b1b1833b1933a93e2b138e03e18e0b0b1ab1a8b08f7038a30b309090b30b3f02fd1ad0f90f,0x2b303e0fcd3a03e003e003030303068808660c40c40e33fd0c6003303f590330e28060f02f0203e0fd19e3b53e40036886003e0fcd3e1033033030e0308060e,0x3e383e08030e03e58fd1ae033030b309090b30b0b5bc0b8b5b003303b890933080303080b0b5a0a8b00bc0b50e2fd0c6030e2cb080b5b503bcb5380088b5b58,0x3b8033080e080b50830033cb388f9508b80c39f179f179f17939f17339f3393f8089fd1aff17fd1b08c3f83c3f913fd1a3fd1a8c33f4f39938c3c383fd1abfd,0x1ae339938fd1b1fd1b283c2c238f043ca839fd1b33fd1b4849f4844b33e149f489f48934b743e349cb44834f514f514434344334334e2b8334a334343434343e,0x43e04b0434a433443e24cbcb43434e33e14b49b49ab1b193b33e293e58b1b18ab1b1a3b03e2fd1b53e58b1b18383ea8b1b183eeb03e0a3ed090903090b3030e,0x23030e2908033bc3b0030b4b403e20038b5b5803803e003e003030303033a033b0033033030e030b4083003e40330b0b059d5b65b0d5c559d5c5595959595979,0xb079b6c55b078597bf585b0e0b6b0b6b0559b0cc77ccb0b07bf78b6b0b0595b09b69559b0b677fd1b6b087789fd1b759599fd1b8b0575895795535953597b6bf,0x7cc978535873b0b6b0b6b09b0b6b0b6b0b0b6b0b0bfb6b08b6b09b0b6fd18099fd195b0b6e0fd1b9b08bfbf8fd1ba99fd1bbb09b6b08fd1af9bffd0c889e18b6,0xfd0c8b6b6c5898bfb0ccccb0ccc5ccc5ccc5ccc5b6c5b68d8cc8b0b6b0b6b0b6b0b6b0e2d8b6b08b6fd181fd187fd18efd196b0b6b6b08d8d88b0b6b6b08fd1b,0xd8d8fd0c988b6fd0c9b07d57d57d57d57d57e0b67b67e3cc797cc79b0ab6b0b5b6b0b6b0b6b0b677b6b0b07b678b6b0b07b67b0b5b6b5ab5ab0b6b07fceb0b0,0x887788b0e177b08fd1b177fd0cb8b537973b597aa7b6fce787378730cc09090cc0b0b5b60b6b0b00b0b003fd1bc909fd1bd37fceb60803030807070e270707fd,0x1b6b6fd1b90b67b60e2b5b6b00b6b0b6b0b6b077b0b00b608b60fd1880fd1970b07fceb0b6b0080e08b077b08fd1b200fd0cc87b8b845d55d55d55e24597b657,0x535595959594b64b645954b64e23b646b64b0595b04b63553477463366fd1be59596fd1bf43b0435b0398fd1b3539585b0b07b6fd0cd433789f045358339c233,0x49334cc434b6434b0334fd1c0334fd1c14334393e0ca43e1c24347d54d57d57344347b67b643e14b64b644b64434e23343b6344347743e1434343b03e0fd1b44,860044131]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9:List (List Nat):=(stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2))
theorem stop_l_9:LN true stop_T 9 stop_d_9:=(LNa stop_l_9_0 (LNa stop_l_9_1 stop_l_9_2))
def stop_x_9:=t16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:150=stop_d_9.length:=by decide +kernel
def stop_d_10:List (List Nat):=[[y1,y0,yk,y2,y3,y4,y5],[y1,y0,y2,yn,y3,y4,y5],[yH,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y3,yb,y4,y5],[yh,y1,y0,y2,y3,y4,y5],[y1u,y1,y0,y2,y3,y4,y5],[y1,y0,y2,ya,y3,y4,y5],[y7,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y3,yi,y4,y5],[yw,y1,y0,y2,y3,y4,y5],[yo,y1,y0,y2,y3,y4,y5],[y1,y0,yy,y2,y3,y4,y5],[y1,y0,y2,y3,yx,y4,y5],[yr,y1,y0,y2,y3,y4,y5],[ye,y1,y0,y2,y3,y4,y5],[y1,y0,yI,y2,y3,y4,y5],[yJ,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y8,y3,y4,y5],[yY,y1,y0,y2,y3,y4,y5],[y1,y0,y2,y3,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=150) (nx:=stop_x_9) (dH stop_P 2005 120 [0xb3c5b6b3c5b3b6b3b6b6b39b39b39b39b39b39b39b39b3c5c5b3c6b3c6b39b3b7b3bfb3c6b3b6b3b6b3c69b7b3c69b7b3b79b7b3b79b7b3c69b7b3c69b7b3b69,0xcab3ca9b6b799b7f18bfbff13b6fcffcfb6b79bf9b69b79b6f0ebffcffcfbfc5fd0a69c59b7c5c5f1eac59b79b7b799b79b79bf9bf9c59a9c6aaf14b7b69b79b,0x6b7f0cb799b7c6bfbff20c6aafd08cac5c5b799af1fabfae29b79b79b79b7bff269b7bfc29b7ab69caaca9b6b79bf9b79a9fd0d0f36aafd0d0bf9b7b79b6bcf2,0x79b7bcb6b8c5c59b79b79b79b79b7bfc29b7bff3d9b6b8ca9cab8b6bc9c59b8c59b7c5c5f1e9e1bf9bf9c59b89b8bcbcb8bc99b7bcbfbff19bcb8b8fd0d1b899,0xb7b8bfbff1ab8e1b79bf9b79b89fd0d1f21bfb8fd0d1bfc59c59c59b7c5f1e99c5b79c59b79b7b7bf9bf9c59c59c6f15c6f28b79b79b7f1bb7b69b79b6b7f29c,0x6bfbff22c6f6cc6fd094b799b7b7f2a9b79b7b7f55f2bbfbff16fd0d2f6cf6cfd0d29c5c5b7f379bf9b7b79b79bff2c9b7bfc29b7b7b69cab7ca9b6fd0d2f38b,0xff6cfd0d2bf9b7b73b6b7f2d3b7b7b63b7b7f563b7b7f573c5c53b73c23b73f3f3b6b7ca3cab7b6c59c59c59c593c59b79c5b7bf339c59c59c6f39c6f2339b79,0x3f40c633f2ec6f6ec6fd09d3993f3a33f58fd0d3f6ef6efd0d33f5b3e0b73939fd0d3f2f3f6efd0d339b7b78b6d8f798b7d8b68b7d8f428b7d8f748b79b78b79,0xb78c5c58b68ca8ca8b6d89d89d89d89e28c59b7bfc5c289cb8c6f24c6f43b799b78bfbf88cbcb8b799b78bfbf88cbcb889bf889cb88c288c28bcc6c6bcbcc6aa,0xc6bcbcc5ab7ac5bcb7c6f15c6f39c6f0bc6f24b6aab6bcb6dbab6bcf30bcdbf30bcdbbcdbbcf0bbcdbbcaab6ab6b6bcabcabcabcae2bcf75ab7bcb7af1cbcf31,0xac2bcc2af32ab6acaacaab6f7af0bf0bf44b6aab6b6f59aafd0d5b6b8c5f33f76b7f34b8b7c6f5cc5f1ebcf30dbb8b6b6b8f5df7bb7b8b7f7cfbfb8f5ef07c2b,0x8c2f7df9cb8b6cafd0d6caf04cacab8f7eb6fd0d7bcc6c6bcb8c6f14c6c6b8c6f28c6f23c6f07c6f43b6cacab6b8b6bcf30bcb6dbbcdbbcdbbcf07bcdbbccaca,0xb6b8f5fb8f49b8f07b8f60b8cacab8f9df07f07f61b6cacab6b6f4acacafd0d6b6b69b79b79b79e0b799b79c59b79c59b7b79b79b69b79b6dbb6dbb6b6b79b6b,0x7e0dbb7b6f53b6dbb6e1b799b7b7f629b79b7b7f9ef63f53f53f4bb6fd0d8fd0d8b69b6b6b79b79b69b79b7fc09b7b7c29b7b6b69cab7ca9b6b6f7ff53fd0d8f,0xd0d8b63c5b7b73b7c6c5b7e03f5df9ffa03f1cfa1f803b6b63f643c23c23f813b6f50ca3cab6e0b7c6b6c6b7c6b73b7f1bb73f40c633b7b6b7c6b6b6dbb6db3b,0x6b7b7b6b6b7b633dbb6e13b7b73fa333f3bb6f50f50b63e2b73b6b6f6f3f50fd0d938c5f82b78b7c6c5c2e08f5efa4f838f32fa5fa68f64fa7b78b7f84fa88b6,0xb68b68ca8ca8b6b6c6c6b6c6f20c6f19c6f22c6f2e8c2c688cbcb8b6dbb6dbb6dbb6db8b6c2c2b6b6c28cbcb8f85f86f4cf658c2c288cbcb88c2c288cbcb88c2,0xb6f8788c28b6bcb7fd0dabc3c5b7b7fa9faafd0dbc5f88f1e3b7b8b7fd0dbb83b7b73fd0db33b7fd0dbb8b8b73b6bcfabbcb63f5db8bcbcb83b7bc3bc33f85bc,0xb8b8fbdb8b7b73f4dfd0dd3f893c23c23fc13b6b8ca3cab8b6b7facb7b8b73f4db833f67b8e13e2b83b7fbdf8a3b8fbd3b79b79b79a9e3c59b79c59b7b79b79b,0x79a9f3caaf5fb799b7b7b69b79b6b7f8bf3cf70f3cf86f3caafd0acb7facb79b7ab7afd0ddb7fc2af70ae29b7e09b79b79a9b7fc39b7b7c29b7ab69caaca9b6f,0xd0defadaafd0def709c59b79b79c59b6bcfae9b7bcb6b8b7fbd9b7b79b7b7c29b7b7faf9b6b8ca9cab8b6bc9b79b89b79e2b79b79b79b89b8bcbcb8bc99b7bcf,0x95bcf4cbcb8b8fd0dfb8b79b7b7fd0bcb7b8f95b8f8cb8e1b79b79b79b89fd0dff8db8b8fd0dff953c5b7b73b7f94c53b6f8ef683f1cf11b6ab7b73f4dfbd3f6,0x93c23c23f6a3b6aca3caab6f11b7f94b7f94aab73b7b73f9433b7f94aab7f11aaf493b7b73f1133f65f11aafd0af3f4dab7b7fd0bcb7f8f33ae23e2a3b7fd0dd,0xfb03afd0dd3bcf18f93bc8c5fb1b7f93c58b7b8f1ff93b8f93f2bf93f3a8c2c288cbcb88b6bcf90bcb68f5eb8bcbcb8bcf63bcfa38c2bc88cbcb8b8c2c28f89f,0xb2b78b7fb3f918fbcc28b68ca8ca8b6b8fc2b8f8fc2e0b8c28fbc8cbcb88c2c288cbcb88c288c288c5fc4b78b7f52c58b6fc5fb48f32f35b6ac2c28f69fb5b78,0xb7fc6fc78fbcc28b68ca8ca8b6f52f13f52f35f52aaf1af52f16f52f588c2c288aa8f35aaf60f35f4bf35f3b8c2c288aa8f67af8ca8fbcac2e18aa88c2c288aa,0x88c288c28f6db7f6db7f6db7f6db73c5b7b7f6dc53b73b7f37b73f5b83388cbcb8f08f7af08f9d3b6fc8fb6f08b63f643b7b7383388cbcb83f89f4efb7f4ff92,0x3f693b7b7383388cbcb83c2c23b7b73b68ca3ca8b63b7c23c23b73cb388c2fd0e0fb838c23c28c53b78b73c58b63fb98b73b68b73fba8b73fbb3b7b73b7c28b6,0x3ca8ca3b6b79b79b79b7939b793b7833889cb8f51f44f51f61399383388cbcb8399383388cbcb83b73b73b7c239388c238c23b6f0ec5b6c5f36c5f21c5f38c5f,0x2fb6fcafd171c5fd172b6c5c2c5c2b6f59b6f4ab6f7fb6f6fb6e2c2c2b6c2f87f8afadf8dfb0b6fd173fd174b6c2e1b6fccfd176b6c2fb8c2e2f04c2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10:=t16 stop_d_10
theorem stop_n_10:20=stop_d_10.length:=rfl
def stop_d_11:List (List Nat):=[[y1,y0,y2,y3,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_11:LN true stop_T 11 stop_d_11:=lSF (nl:=20) (nx:=stop_x_10) (dH stop_P 53 11 [0xf1ef18f1edbf1ef13f1ef0ef1ef14f1ef0cf1ec2c2f20f04e1dbf1fdbf26dbf36dbf27dbc2c2f3df04e1f19f1af21f15f28c2c2f1bf04e1f29c2c2f22f04e2f2,0xac2f04f04c2]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 12:=lSr stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 14986915769680214141
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [18, 15]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 8) (p2 := 12) (p3 := 28) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127879__k14

theorem PEqualNP.Outside.V_meta_127879__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14986915769680214141 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14986915769680214141 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127879__k14.upper, PEqualNP.Outside.V_meta_127879__k14.lower⟩
